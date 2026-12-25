"""START HERE — the `pastalean` command-line entry point, also reachable as `python -m pastalean`.

    pastalean translate prog.py -o prog.lean    # + compile-check; --no-check to skip
    pastalean run prog.py < input.txt
    pastalean json prog.py
    pastalean ir prog.py --stage desugar.fullSliceAssign --python
    pastalean batch example_scripts/commands -o out/
    pastalean serve --port 6789
    pastalean mcp                               # MCP server for LLM-driven verification

Each subcommand is a thin `cmd_*` wrapper. The work happens elsewhere: `api.Session` translates
(via `transpile/`), `backend.lean` compiles and runs, `server` serves. Nothing here should know
how a translation is performed.
"""

from __future__ import annotations

import argparse
import json
import logging
import shlex
import sys
from pathlib import Path

from . import prepasses
from .api import Session, TranslationResult
from .backend import lean as lean_tools
from .paths import REPO_ROOT

logger = logging.getLogger("pastalean")


def configure_logging(verbose: bool) -> None:
    logging.basicConfig(
        level=logging.DEBUG if verbose else logging.WARNING,
        format="%(levelname)s: %(message)s",
    )


def _add_translation_flags(parser: argparse.ArgumentParser) -> None:
    """Flags shared by every subcommand that translates."""
    parser.add_argument(
        "--target",
        default="command",
        choices=["command", "term"],
        help="'command' emits top-level declarations for a whole program (default); "
             "'term' emits a single expression.",
    )
    parser.add_argument(
        "--mode",
        default="both",
        choices=["prove", "run", "both"],
        help="Numeric semantics. 'prove': exact Q/R (provable; transcendentals noncomputable). "
             "'run': Float (fast, runnable). 'both' (default): emit the provable version plus a "
             "runnable twin suffixed 'rn (e.g. main'rn).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Disable the best-effort fallback (ON by default): fail hard on unsupported "
             "constructs instead of emitting pyUnsupported(...) placeholders.",
    )
    parser.add_argument(
        "--prove-asserts",
        action=argparse.BooleanOptionalAction,
        default=False,
        help="Search for a proof of each assert and splice the winning tactic over ':= by taste?'. "
             "Default: OFF — the code is emitted fast with `:= by taste?` left in place, so your "
             "editor's Lean server runs the search interactively when you open the file. Pass "
             "--prove-asserts to pre-solve the proofs during translation instead.",
    )
    parser.add_argument(
        "--heap",
        action="store_true",
        help="Opt-in reference semantics (heap monad): class instances and list/dict/set become "
             "heap-allocated refs with real Python aliasing. Default off (value semantics).",
    )


def _session_from(args, **overrides) -> Session:
    return Session(
        target=getattr(args, "target", "command"),
        mode=getattr(args, "mode", "both"),
        best_effort=not getattr(args, "strict", False),
        prove_asserts=getattr(args, "prove_asserts", False),
        heap=getattr(args, "heap", False),
        generic_element=getattr(args, "generic_element", None),
        library_namespace=getattr(args, "library_namespace", None),
        **overrides,
    )


def _warn_if_degraded(result: TranslationResult) -> None:
    if result.ok and result.unsupported:
        logger.warning(
            "%d statement(s) degraded to pyUnsupported placeholders; the Lean compiles but does "
            "not faithfully implement the Python. Re-run with --strict to see the failures.",
            len(result.unsupported),
        )


def _emit(code: str, output: str | None) -> None:
    if output and output != "-":
        Path(output).write_text(code + "\n", encoding="utf-8")
    else:
        print(code)


def _fail(result: TranslationResult) -> int:
    print(f"error: {result.error}", file=sys.stderr)
    return 1


def _report_compile(label: str, lean_code: str, timeout: float) -> int:
    """Compile `lean_code` and report on stderr, so the Lean itself stays pipeable on stdout."""
    check = lean_tools.compile_check(lean_code, timeout=timeout)
    if check.ok:
        print(f"ok: {label} compiles", file=sys.stderr)
        return 0
    print(f"compile failed: {label}", file=sys.stderr)
    for diagnostic in check.errors:
        print(f"  {diagnostic}", file=sys.stderr)
    if not check.errors:
        print(check.stderr or check.stdout, file=sys.stderr)
    return 1


# --------------------------------------------------------------------------------------------
# subcommands


# The bound element type a generic library conversion is written over. `ₚ` is the runtime's "this is
# the Python one" marker (`+ₚ`, `/ₚ`), so `αₚ` reads as the Python element type a `PyAny` stood for.
GENERIC_ELEMENT = "\u03b1\u209a"

LIBRARY_BANNER = """/-
GENERATED — do not edit. Regenerate with:

    {command}

Source: `{source}`
-/
"""


def _split_lean_module(lean_code: str, namespace: str,
                       specs_binders: str = "") -> tuple[list[str], list[str], list[str]]:
    """Split a generated library module into (preamble, definition blocks, theorem blocks).

    A block is one top-level declaration: it starts at a non-indented, non-empty line and runs to
    the next one. A block whose first line is `theorem` (or the `@[spec]` attribute that precedes
    one) states a contract; everything else defines code. `specs_binders` is appended to the
    element-type binder of the theorem half only: a contract can need assumptions the code does not.
    """
    lines = lean_code.splitlines()
    start = next(i for i, ln in enumerate(lines) if ln.startswith(f"namespace {namespace}"))
    end = max(i for i, ln in enumerate(lines) if ln.startswith(f"end {namespace}"))
    preamble, body = lines[: start + 1], lines[start + 1 : end]
    blocks: list[list[str]] = []
    for ln in body:
        if ln and not ln[0].isspace() and blocks and blocks[-1]:
            blocks.append([])
        if not blocks:
            blocks.append([])
        blocks[-1].append(ln)
    defs, thms = [], []
    for block in blocks:
        head = next((ln for ln in block if ln.strip()), "")
        text = "\n".join(block)
        if head.startswith("variable "):
            # The bound element type both halves are written over.
            defs.append(text)
            lines_ = text.split("\n")
            lines_[0] += specs_binders
            thms.append("\n".join(lines_))
        elif head.startswith(("theorem ", "@[spec]")):
            thms.append(text)
        else:
            defs.append(text)
    return preamble, defs, thms


def _splice_hand_proof(block: str, proofs: dict[str, str]) -> str:
    """Replace a generated theorem's placeholder tactics with the hand-written proof for it.

    The statement stays exactly as generated — only the script after `by` is substituted, which is
    the one part of a converted library that is written by hand.
    """
    lines = block.splitlines()
    name = next((ln.split()[1].rstrip(":") for ln in lines if ln.startswith("theorem ")), None)
    if name is None or name not in proofs:
        return block
    cut = next((i for i, ln in enumerate(lines)
                if ln.strip() == "by" or ln.rstrip().endswith(":= by")), None)
    if cut is None:
        return block
    head = lines[: cut + 1]
    if head[-1].strip() == "by":
        head[-1] = "  by"
    body = ["  " + ln if ln.strip() else ln for ln in proofs[name].strip("\n").splitlines()]
    trailing = [ln for ln in reversed(lines) if not ln.strip()]
    return "\n".join(head + body + trailing)


def _read_proof_sidecar(directory: Path) -> dict[str, str]:
    """`<dir>/<theorem>.lean` holds the tactic script for that generated theorem, and nothing else."""
    if not directory.is_dir():
        raise SystemExit(f"no such proof directory: {directory}")
    return {f.stem: f.read_text(encoding="utf-8") for f in sorted(directory.glob("*.lean"))}


def _library_target(args) -> tuple[Path, str, Path]:
    """Resolve `pastalean library <path>` to (source .py, Lean namespace, output .lean).

    A directory follows the layout every converted library uses — the Python under `cpython/`, the
    Lean beside it — so `pastalean library Libraries/heapq` needs no other argument:

        Libraries/<lib>/cpython/<lib>_core.py  ->  Libraries/<lib>/Converted.lean
                                                   namespace Libraries.<lib>.Converted

    A `.py` path instead converts that file, and then --namespace and -o are required.
    """
    path = Path(args.path)
    if path.is_dir():
        lib = path.name
        # A contracts copy wins: it is the same algorithm with `Requires`/`Ensures` added, so
        # converting it is what gives the module its specs.
        sources = [path / "cpython" / f"{lib}_core.contracts.py",
                   path / "cpython" / f"{lib}_core.py", path / "cpython" / f"{lib}.py"]
        source = next((p for p in sources if p.is_file()), None)
        if source is None:
            raise SystemExit(f"no {lib}_core.py or {lib}.py under {path / 'cpython'}")
        # The namespace mirrors the path inside the repo, so `./Libraries/heapq` and an absolute
        # path both land on `Libraries.heapq.Converted`.
        rel = path.resolve()
        rel = rel.relative_to(REPO_ROOT) if rel.is_relative_to(REPO_ROOT) else path
        namespace = args.namespace or f"{'.'.join(p for p in rel.parts if p != '.')}.Converted"
        output = Path(args.output) if args.output else path / "Converted.lean"
        return source, namespace, output
    if not path.is_file():
        raise SystemExit(f"no such file or directory: {path}")
    if not args.namespace or not args.output:
        raise SystemExit("converting a single .py needs --namespace and -o")
    return path, args.namespace, Path(args.output)


def cmd_library(args) -> int:
    """Convert a Python module into a Lean module of the `Libraries` library."""
    source, namespace, output = _library_target(args)
    args.library_namespace = namespace
    # A library is the runtime other programs are lowered onto, so it is translated STRICTLY: a
    # best-effort degradation here is a silent wrong answer at every call site, not a local gap.
    args.strict = True
    args.generic_element = GENERIC_ELEMENT if args.generic else None
    with _session_from(args) as session:
        result = session.translate_file(source)
    if not result.ok:
        return _fail(result)
    # A library is the runtime other programs are lowered onto: a placeholder in it is a silent
    # wrong answer at every call site, so refuse rather than degrade.
    if "pyUnsupported" in (result.lean_code or ""):
        print(f"refusing to write {output}: the translation degraded to pyUnsupported",
              file=sys.stderr)
        return 1
    command = " ".join(["pastalean", "library", str(args.path)]
                       + (["--namespace", namespace] if args.namespace else [])
                       + (["-o", str(output)] if args.output else [])
                       + ([] if args.generic else ["--no-generic"])
                       + (["--specs-out", str(args.specs_out)] if args.specs_out else [])
                       + [a for m in (args.specs_import or []) for a in ("--specs-import", m)]
                       + [a for b in (args.specs_binder or [])
                          for a in ("--specs-binder", shlex.quote(b))]
                       + (["--proofs", str(args.proofs)] if args.proofs else []))
    banner = LIBRARY_BANNER.format(command=command, source=source)
    if not args.specs_out:
        output.write_text(banner + "\n" + result.lean_code + "\n", encoding="utf-8")
        print(f"wrote {output} ({len(result.lean_code.splitlines())} lines)", file=sys.stderr)
        return 0
    # The contracts live in a module of their own because the proofs that discharge them are stated
    # ABOUT the definitions: they must be elaborated after this module and imported before that one,
    # which a single file cannot do.
    code, specs = _split_library_specs(result.lean_code, namespace, args, banner)
    output.write_text(code, encoding="utf-8")
    specs_out = Path(args.specs_out)
    specs_out.write_text(specs, encoding="utf-8")
    print(f"wrote {output} ({len(code.splitlines())} lines) and "
          f"{specs_out} ({len(specs.splitlines())} lines)", file=sys.stderr)
    return 0


def _split_library_specs(lean_code: str, namespace: str, args, banner: str) -> tuple[str, str]:
    """Split a converted library into its definitions and a module holding its contracts."""
    binders = "".join(" " + b for b in args.specs_binder or [])
    preamble, defs, thms = _split_lean_module(lean_code, namespace, binders)
    proofs = _read_proof_sidecar(Path(args.proofs)) if args.proofs else {}
    unused = sorted(set(proofs) - {ln.split()[1].rstrip(":") for b in thms
                                   for ln in b.splitlines() if ln.startswith("theorem ")})
    if unused:
        raise SystemExit(f"proof sidecar names no generated theorem: {', '.join(unused)}")
    thms = [_splice_hand_proof(b, proofs) for b in thms]
    specs_namespace = args.specs_namespace or namespace + "Spec"
    head = []
    for line in preamble:
        if line.startswith("import PastaLean.PyAPI"):
            # `taste?` is the placeholder closer in every generated proof, so the contracts module
            # needs the tactic even though it lives inside `Libraries`.
            head += [f"import {namespace}", "import PastaLean.PyVerify.AssertTactic"]
            head += [f"import {m}" for m in args.specs_import or []]
        elif line.startswith("open PastaLean"):
            head += [line, f"open {namespace}"]
        elif line.startswith("set_option maxHeartbeats"):
            # The code half holds definitions; this half holds the PROOFS, and a loop invariant
            # discharged by hand costs several times what elaborating a `def` does.
            head.append("set_option maxHeartbeats 4000000")
        elif line.startswith(f"namespace {namespace}"):
            head.append(f"namespace {specs_namespace}")
        else:
            head.append(line)
    code = banner + "\n" + "\n".join(preamble + defs) + f"\n\nend {namespace}\n"
    specs = banner + "\n" + "\n".join(head + thms) + f"\n\nend {specs_namespace}\n"
    return code, specs


def cmd_translate(args) -> int:
    source = prepasses.apply(args.file, args)
    with _session_from(args) as session:
        result = session.translate_file(source)
    if not result.ok:
        return _fail(result)
    _warn_if_degraded(result)
    # Emit the Lean first: when it fails to compile you want to read the code the diagnostics
    # are talking about, and stdout is where a `> prog.lean` redirect expects it.
    _emit(result.lean_code, args.output)
    if not args.check:
        return 0
    # Default (no-prove) path leaves `taste?` (an interactive proof-SEARCH tactic) in the output so
    # the editor's Lean server can run the search when the file is opened. Compile-checking the code
    # verbatim would re-run that search here — i.e. prove the very obligations left for the editor —
    # which is what makes the process appear to "hang" for up to `--timeout` seconds after the code
    # has already printed. Instead compile-check a `sorry`-substituted copy: `sorry` is a warning (not
    # an error), so genuine elaboration errors in the *rest* of the program are still caught, while
    # the proof search is skipped and the check stays fast. (--prove-asserts pre-solves `taste?` and
    # splices a concrete tactic, so its check runs the real proofs.)
    if not getattr(args, "prove_asserts", False) and "taste?" in (result.lean_code or ""):
        check_code = (result.lean_code or "").replace("by taste?", "by sorry")
        print("note: proofs left as `:= by taste?` for interactive solving in your editor; "
              "compile-checked with `sorry` in their place (fast). Pass --prove-asserts to search "
              "and splice concrete proofs now.", file=sys.stderr)
        return _report_compile(args.file, check_code, args.timeout)
    return _report_compile(args.file, result.lean_code, args.timeout)


def cmd_json(args) -> int:
    # The IR never reaches the Lean backend, so this needs no warm process.
    session = _session_from(args)
    ir = session.to_json_ir_file(args.file)
    _emit(json.dumps(ir, indent=2 if args.indent else None), args.output)
    return 0


def _ir_stage_text(entry: dict, python: bool, indent: int | None) -> str:
    """One stage's IR, rendered as the requested form."""
    if python and entry.get("python") is not None:
        return entry["python"]
    return json.dumps(entry.get("ast"), indent=indent)


def cmd_ir(args) -> int:
    """The Lean-side IR: what the backend's passes leave behind, as JSON or as Python."""
    emit = "python" if args.python else "json"
    with _session_from(args) as session:
        ir = session.to_json_ir_file(args.file)
        # --list-stages only needs the stage list, which every response carries.
        resp = session.client.ir(ir, stage=None if args.list_stages else args.stage,
                                 emit=emit, trace=args.trace and not args.list_stages)
    if not isinstance(resp, dict) or not resp.get("result"):
        error = resp.get("error", "the ir task failed") if isinstance(resp, dict) else str(resp)
        print(f"error: {error}", file=sys.stderr)
        return 1
    indent = 2 if args.indent else None
    if args.list_stages:
        _emit("\n".join(resp.get("stages") or []), args.output)
        return 0
    if args.trace:
        trace = resp.get("trace") or []
        if args.python:
            blocks = [f"# after {e.get('stage')}:\n{_ir_stage_text(e, True, indent)}" for e in trace]
            _emit("\n\n".join(blocks), args.output)
        else:
            _emit(json.dumps(trace, indent=indent), args.output)
        return 0
    _emit(_ir_stage_text(resp, args.python, indent), args.output)
    return 0


def cmd_run(args) -> int:
    # Execution only needs the runnable Float twin: the prove twin adds noncomputable declarations
    # and the prove-mode PyAny linter (whose warnings would pollute the program's stdout).
    mode = "run"
    source = prepasses.apply(args.file, args)
    with _session_from(args) as session:
        result = session.translate_file(source, mode=mode)
    if not result.ok:
        return _fail(result)
    _warn_if_degraded(result)
    if args.output:
        Path(args.output).write_text(result.lean_code + "\n", encoding="utf-8")

    stdin_text = "" if sys.stdin.isatty() else sys.stdin.read()
    run = lean_tools.run_program(result.lean_code, stdin=stdin_text, timeout=args.timeout)
    if run.stdout:
        sys.stdout.write(run.stdout)
    if run.stderr:
        sys.stderr.write(run.stderr)
    return 0 if run.ok else (run.returncode or 1)


def _batch_inputs(paths: list[str], recursive: bool) -> list[Path]:
    found: list[Path] = []
    for raw in paths:
        path = Path(raw)
        if path.is_dir():
            found.extend(sorted(path.rglob("*.py") if recursive else path.glob("*.py")))
        else:
            found.append(path)
    return found


def cmd_batch(args) -> int:
    files = _batch_inputs(args.paths, args.recursive)
    if not files:
        print("no .py files found", file=sys.stderr)
        return 1

    out_dir = Path(args.output) if args.output else None
    if out_dir:
        out_dir.mkdir(parents=True, exist_ok=True)

    tally = {"ok": 0, "degraded": 0, "convert_fail": 0, "compile_fail": 0}
    records = []

    # One warm backend for the whole batch — this is the point of `batch`.
    with _session_from(args) as session:
        for path, result in zip(files, session.translate_files(files)):
            record = {"file": str(path)}
            if not result.ok:
                tally["convert_fail"] += 1
                record["status"] = "convert_fail"
                record["error"] = result.error
            else:
                if out_dir:
                    (out_dir / f"{path.stem}.lean").write_text(result.lean_code + "\n", encoding="utf-8")
                # `degraded` also greps the emitted Lean, catching a placeholder that the
                # driver's own list missed — otherwise silently-degraded output passes as OK.
                status = "degraded" if result.degraded else "ok"
                if args.check:
                    check = lean_tools.compile_check(result.lean_code, timeout=args.timeout)
                    if not check.ok:
                        status = "compile_fail"
                        record["error"] = check.first_error()
                tally[status] += 1
                record["status"] = status
                if result.degraded:
                    record["unsupported"] = (result.unsupported
                                             or ["pyUnsupported placeholder in emitted Lean"])
                if args.emit_lean:
                    record["lean"] = result.lean_code
            records.append(record)
            if not args.quiet:
                print(f"{record['status']:>13}  {path}", flush=True)

    summary = {"total": len(files), **tally, "files": records}
    if args.summary:
        Path(args.summary).write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print(
        f"\n{len(files)} file(s): {tally['ok']} ok, {tally['degraded']} degraded, "
        f"{tally['convert_fail']} convert_fail, {tally['compile_fail']} compile_fail",
        file=sys.stderr,
    )
    return 0 if (tally["convert_fail"] == 0 and tally["compile_fail"] == 0) else 1


def cmd_serve(args) -> int:
    from .server import serve  # imported lazily: fastapi/uvicorn are an optional extra

    # Reachable from the LAN by default; --no-ip restricts it to this machine. An explicit
    # --host beats both.
    host = args.host or ("127.0.0.1" if args.no_ip else "0.0.0.0")  # noqa: S104
    serve(host=host, port=args.port, mode=args.mode, target=args.target,
          best_effort=not args.strict, prove_asserts=args.prove_asserts, heap=args.heap)
    return 0


def cmd_mcp(args) -> int:
    from .mcp_server import serve  # imported lazily: the MCP SDK is an optional extra

    serve()
    return 0


def cmd_typeinfer(args) -> int:
    from .typeinfer.cli import run

    return run(args)


def cmd_refute(args) -> int:
    """Counterexamples to the file's property functions and contracts, confirmed in all three worlds."""
    from .refute import EXPLAIN, VERDICT_ORDER, _request_session, refute_file
    from .refute import daemon

    # Through the warm daemon when one runs (the backend boot is most of a short run); otherwise run here
    # and start one for the next call.
    if _request_session() is None and getattr(args, "raw_argv", None) is not None:
        code = daemon.request(args.raw_argv)
        if code is not None:
            return code
        daemon.spawn()

    if args.float_report:
        return _float_report(args)
    if args.stdin or args.against or args.stdin_examples:
        return _refute_stdin(args)
    from .refute.obligations import collect, reads_stdin

    source = Path(args.file).read_text(encoding="utf-8")
    if not collect(source) and reads_stdin(source) and not args.equiv:
        # No contracts or properties, but a stdin program: compare the worlds on generated inputs.
        return _refute_stdin(args)
    equiv = []
    for pair in args.equiv or []:
        f, _, g = pair.partition("=")
        if not f or not g:
            print(f"error: --equiv expects f=g, got {pair!r}", file=sys.stderr)
            return 2
        equiv.append((f.strip(), g.strip()))
    tests = args.tests or 1000
    try:
        report = refute_file(args.file, seed=args.seed, time_ms=args.time, only=args.only, tests=tests,
                             equiv=equiv, smt=args.smt)
    except ValueError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if args.json:
        import dataclasses
        print(json.dumps({"error": report.error,
                          "obligations": [dataclasses.asdict(o) for o in report.obligations]}, indent=2))
    else:
        if report.error:
            print(f"error: {report.error}", file=sys.stderr)
        for o in report.obligations:
            name = o.theorem or o.name
            s = o.searches
            lean_tested = sum((s.get(w) or {}).get("tested", 0) for w in ("prov", "run"))
            stats = f"{lean_tested} Lean tests (provable + runnable twins)"
            if o.witness is None and o.verdict == "PROVED":
                print(f"{name:28} PROVED                   {EXPLAIN['PROVED']}")
                continue
            if o.witness is None:
                if o.error and not lean_tested:
                    # Nothing was searched: an error, not evidence that the property holds.
                    print(f"{name:28} search failed: {o.error[-300:]}")
                    continue
                print(f"{name:28} no counterexample: {stats}, seed {args.seed}")
                continue
            w = o.witness
            print(f"{name:28} {o.verdict:24} {o.witness_text()}")
            print(f"{'':28} {EXPLAIN[o.verdict]}")
            if w.explain and w.explain.get("sides"):
                (lt, lv), (rt, rv) = w.explain["sides"]
                print(f"{'':28} {lt} = {lv}, but {rt} = {rv}")
            if w.explain and w.explain.get("raised"):
                print(f"{'':28} {o.name}({', '.join(w.python)}) raised {w.explain['raised']}")
            elif w.explain and w.explain.get("failed"):
                call = f"{o.name}({', '.join(w.python)})"
                print(f"{'':28} {call} returned {w.explain['returned']}, breaking: "
                      + "; ".join(w.explain["failed"]))
                if o.verdict == "REFUTED":
                    print(f"{'':28} so either the code is wrong on this input or that Ensures is too strong")
            if "unavailable" in (w.prov, w.run):
                missing = "provable" if w.prov == "unavailable" else "runnable"
                print(f"{'':28} (the {missing} twin does not elaborate for this program, so it is left out)")
            print(f"{'':28} provable: {w.prov} · runnable: {w.run} · CPython: {w.py}"
                  + (f" ({w.exc})" if w.exc else "")
                  + (f" · IEEE enclosure: {w.interval}" if w.interval else "") + f" · found by {w.origin}")
            print(f"{'':28} searched: {stats}")
            if o.kernel_proof:
                print(f"{'':28} kernel-checked: theorem {name}_counterexample : ¬ type_of% @{name} := by {o.kernel_proof}")
            # Other findings on the same obligation (e.g. a fidelity bug beside a genuine refutation).
            seen = {o.verdict}
            for other in o.witnesses:
                if other.verdict and other.verdict not in seen:
                    seen.add(other.verdict)
                    shown = ", ".join(f"{n} = {v}" for n, v in zip(o.params, other.python))
                    print(f"{'':28} also {other.verdict}: {shown} ({EXPLAIN[other.verdict]})")
            confused = next((x for x in o.witnesses if x.verdict == o.verdict and x.exc == "TypeError"
                             and x.lits != w.lits), None)
            if confused is not None:
                shown = ", ".join(f"{n} = {v}" for n, v in zip(o.params, confused.python))
                print(f"{'':28} also: {shown} — a value of another type that nothing excludes; CPython raises "
                      f"TypeError (found by {confused.origin})")
    if report.error and not report.obligations:
        return 2
    return 1 if any(o.verdict in VERDICT_ORDER for o in report.obligations) else 0


def _refute_stdin(args) -> int:
    from .refute import EXPLAIN
    from .refute.stdin import refute_stdin

    examples = [Path(p).read_text(encoding="utf-8") for p in (args.stdin_examples or [])]
    against = Path(args.against).read_text(encoding="utf-8") if args.against else None
    report = refute_stdin(Path(args.file).read_text(encoding="utf-8"), against=against, examples=examples,
                          tests=args.tests or 150, seed=args.seed, negative=args.negative, heap=args.heap)
    if args.json:
        import dataclasses
        print(json.dumps(dataclasses.asdict(report), indent=2))
    else:
        if report.error:
            print(f"error: {report.error}", file=sys.stderr)
        print(f"stdin: {report.tested} well-formed inputs tested ({report.rejected} rejected: CPython raised or the input broke the format read by the program), "
              f"seed {args.seed}")
        for n in report.notes:
            print(f"note: {n}")
        if not report.findings and not report.error:
            print("no difference between CPython, the runnable twin and the provable twin"
                  + (" or the reference" if against else ""))
        for f in report.findings:
            print(f"\n{f.verdict}: {EXPLAIN.get(f.verdict, '')}" + (f" ({f.note})" if f.note else ""))
            print("  input:")
            for line in f.input.rstrip("\n").split("\n"):
                print(f"    {line}")
            for w, o in f.worlds.items():
                print(f"  {w + ':':20} {o.show()}")
    if report.error and not report.tested:
        return 2
    return 1 if report.findings else 0


def _float_report(args) -> int:
    import dataclasses

    from .refute.floatreport import float_report

    reports = float_report(Path(args.file).read_text(encoding="utf-8"), samples=args.samples, seed=args.seed)
    if args.json:
        print(json.dumps([dataclasses.asdict(r) for r in reports], indent=2))
        return 0
    if not reports:
        print("no top-level `-> float` functions")
        return 0
    print(f"{'function':24} {'samples':>7} {'enclosed':>8} {'CPy in':>7} {'rn = CPy':>8} {'rn in':>7} "
          f"{'ℚ in':>7} {'ℚ exact':>7} {'width':>6}")
    for r in reports:
        w = f"{r.median_width:.2f}" if r.median_width is not None else "–"
        print(f"{r.name:24} {r.samples:7} {r.enclosed:8} {r.pct(r.py_in, r.enclosed):>7} "
              f"{r.pct(r.run_same, r.run_compared):>8} {r.pct(r.run_in, r.run_enclosed):>7} "
              f"{r.pct(r.prov_in, r.prov_compared):>7} {r.pct(r.prov_exact, r.run_compared):>7} {w:>6}")
        if r.py_raised:
            kinds = ", ".join(f"{k} ×{n}" for k, n in r.py_raised.items())
            print(f"{'':24} CPython raised ({kinds}); the runnable twin returned a value on {r.run_silent}; "
                  f"the provable twin's total model gave a default on {r.prov_silent}")
        if r.rounding or r.unsupported:
            print(f"{'':24} {r.rounding} rounding-sensitive branches, {r.unsupported} outside the modelled operations")
        if r.error:
            print(f"{'':24} error: {r.error[:200]}")
        for o in r.outside:
            print(f"{'':24} OUTSIDE {o}")
    print("width = median enclosure width in ulps; enclosed = samples whose computation the enclosure models")
    return 1 if any(r.outside or r.run_silent for r in reports) else 0


def cmd_libraries(args) -> int:
    from .api import supported_libraries

    for name in supported_libraries():
        print(name)
    return 0


# --------------------------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    from . import __version__

    parser = argparse.ArgumentParser(
        prog="pastalean",
        description="Transpile Python to Lean 4.",
    )
    parser.add_argument("--version", action="version", version=f"pastalean {__version__}")
    parser.add_argument("-v", "--verbose", action="store_true", help="Verbose debug logging.")
    sub = parser.add_subparsers(dest="command", required=True)

    p_translate = sub.add_parser(
        "translate",
        help="Translate a Python file to Lean and compile-check it.",
        description="Emit the Lean on stdout, then type-check it with `lake env lean`. "
                    "Diagnostics go to stderr, after the code, so `translate prog.py > prog.lean` "
                    "still writes clean Lean. Exits non-zero if the Lean does not compile.",
    )
    p_translate.add_argument("file", help="Python source file.")
    p_translate.add_argument("-o", "--output", help="Write Lean here instead of stdout ('-' for stdout).")
    p_translate.add_argument(
        "--check", action=argparse.BooleanOptionalAction, default=True,
        help="Compile the generated Lean. Default: on. --no-check skips it (much faster).",
    )
    p_translate.add_argument("--timeout", type=float, default=600.0, help="Compile timeout in seconds.")
    _add_translation_flags(p_translate)
    prepasses.add_llm_flags(p_translate)
    p_translate.set_defaults(func=cmd_translate)

    p_run = sub.add_parser("run", help="Translate, compile, and execute the program's main.")
    p_run.add_argument("file", help="Python source file.")
    p_run.add_argument("-o", "--output", help="Also write the generated Lean here.")
    p_run.add_argument("--timeout", type=float, default=600.0, help="Execution timeout in seconds.")
    _add_translation_flags(p_run)
    prepasses.add_llm_flags(p_run)
    p_run.set_defaults(func=cmd_run)

    p_json = sub.add_parser("json", help="Dump the intermediate JSON IR.")
    p_json.add_argument("file", help="Python source file.")
    p_json.add_argument("-o", "--output", help="Write JSON here instead of stdout.")
    p_json.add_argument("--indent", action=argparse.BooleanOptionalAction, default=True,
                        help="Pretty-print the JSON. Default: on.")
    _add_translation_flags(p_json)
    p_json.set_defaults(func=cmd_json)

    p_ir = sub.add_parser(
        "ir",
        help="Dump the Lean-side IR, after the backend's passes.",
        description="`json` dumps the IR the Python front end builds; this dumps what the Lean "
                    "backend makes of it — generator lowering, the desugarings, SSA renaming and "
                    "type stamping. Prints the final IR by default, or the IR after one pass with "
                    "--stage. Needs a warm backend, because the passes run in Lean.",
    )
    p_ir.add_argument("file", help="Python source file.")
    p_ir.add_argument("-o", "--output", help="Write here instead of stdout.")
    p_ir.add_argument("--stage", help="The IR after this pass. Default: the final IR.")
    p_ir.add_argument("--list-stages", action="store_true",
                      help="Print the pass names, in order, and exit.")
    p_ir.add_argument("--python", action="store_true",
                      help="Render the IR as Python source instead of JSON.")
    p_ir.add_argument("--trace", action="store_true", help="Every stage, in order.")
    p_ir.add_argument("--indent", action=argparse.BooleanOptionalAction, default=True,
                      help="Pretty-print the JSON. Default: on.")
    _add_translation_flags(p_ir)
    p_ir.set_defaults(func=cmd_ir)

    p_batch = sub.add_parser("batch", help="Translate many files through one warm backend.")
    p_batch.add_argument("paths", nargs="+", help="Python files and/or directories.")
    p_batch.add_argument("-o", "--output", help="Directory to write .lean files into.")
    p_batch.add_argument("-r", "--recursive", action="store_true", help="Recurse into directories.")
    p_batch.add_argument("--check", action="store_true", help="Also compile each generated file.")
    p_batch.add_argument("--summary", help="Write a JSON summary here.")
    p_batch.add_argument("--emit-lean", action="store_true",
                         help="Include each file's generated Lean in the summary records (for an "
                              "external in-process compile-checker like `pastacheck`).")
    p_batch.add_argument("--quiet", action="store_true", help="Suppress the per-file lines.")
    p_batch.add_argument("--timeout", type=float, default=600.0, help="Per-file compile timeout.")
    _add_translation_flags(p_batch)
    p_batch.set_defaults(func=cmd_batch)

    p_serve = sub.add_parser(
        "serve",
        help="Run the HTTP translation API, reachable from the LAN.",
        description="Binds every interface and prints this machine's LAN URL. Interactive docs at "
                    "/docs, machine-readable schema at /openapi.json. There is no authentication "
                    "and POST /run executes the caller's program, so anyone who can reach the port "
                    "can run code as you — pass --no-ip to restrict it to this machine.",
    )
    p_serve.add_argument("--host", help="Explicit bind address. Overrides --no-ip.")
    p_serve.add_argument("--port", type=int, default=6789)
    p_serve.add_argument(
        "--no-ip", action="store_true",
        help="Bind localhost only, so the API is not reachable from the network.",
    )
    _add_translation_flags(p_serve)
    p_serve.set_defaults(func=cmd_serve)

    p_mcp = sub.add_parser(
        "mcp",
        help="Run the MCP server (stdio) that lets an LLM translate, prove and verify Python.",
        description="Model Context Protocol server over stdio. Tools: translate_python, check_lean, "
                    "verify_theorems, run_differential, typecheck_python, get_guide, "
                    "list_proved_examples, get_example, search_lemmas. Needs the `mcp` extra: "
                    "uv pip install -e '.[mcp]'.",
    )
    p_mcp.set_defaults(func=cmd_mcp)

    p_typeinfer = sub.add_parser(
        "typeinfer",
        help="Infer Python types with the TypeInfer engine (no Lean compile).",
        description="Run the standalone `typeinfer` engine over a Python file — or a whole directory "
                    "— and emit the inferred types for parameters, returns, local variables, and "
                    "class fields. Inference only: no code generation, no Mathlib boot, and the "
                    "engine batches/repo-infers across cores in one process. Default output is the "
                    "source with PEP 484 annotations injected. Give a DIRECTORY to cross-file-infer "
                    "the whole repo (one Lean fixpoint, imports resolved) and write an annotated copy.",
    )
    from .typeinfer.cli import add_arguments as _typeinfer_args
    _typeinfer_args(p_typeinfer)
    p_typeinfer.set_defaults(func=cmd_typeinfer)

    p_refute = sub.add_parser(
        "refute", help="Find counterexamples to property functions and contracts (CPython, runnable and provable twins).")
    p_refute.add_argument("file")
    p_refute.add_argument("--only", help="Only this function / theorem.")
    p_refute.add_argument("--seed", type=int, default=24301)
    p_refute.add_argument("--time", type=int, default=None,
                          help="Search budget per obligation, in ms (default: 4000 + tests/2).")
    p_refute.add_argument("--equiv", action="append", metavar="F=G",
                          help="Also check f(x) == g(x) on f's inputs (under f's Requires); repeatable.")
    p_refute.add_argument("--json", action="store_true", help="Machine-readable report.")

    p_refute.add_argument("--float-report", action="store_true",
                          help="Measure both twins' float functions against the IEEE enclosure instead.")
    p_refute.add_argument("--samples", type=int, default=200, help="Inputs per function for --float-report.")
    p_refute.add_argument("--stdin", action="store_true",
                          help="Compare CPython and both twins of a stdin program on generated inputs "
                               "(automatic when the file has no contracts or properties).")
    p_refute.add_argument("--against", metavar="REF.py",
                          help="A reference stdin program (e.g. brute force): find inputs where they differ.")
    p_refute.add_argument("--stdin-examples", nargs="+", metavar="IN.txt",
                          help="Example inputs to mutate instead of generating from the reading code.")
    p_refute.add_argument("--tests", type=int, default=None,
                          help="Guard-satisfying inputs per Lean search (default 1000), "
                               "or generated stdin inputs (default 150).")
    p_refute.add_argument("--negative", action="store_true", help="Generated integers may be negative.")
    p_refute.add_argument("--heap", action="store_true", help="Translate with reference semantics (stdin mode).")
    p_refute.add_argument("--smt", action="store_true",
                          help="Also ask an SMT solver (z3/cvc5, $PASTALEAN_SMT) for a model; Lean re-checks it.")
    p_refute.set_defaults(func=cmd_refute)

    p_daemon = sub.add_parser("refute-daemon")   # internal: the warm backend `refute` calls reuse
    p_daemon.set_defaults(func=lambda _args: __import__("pastalean.refute.daemon", fromlist=["serve"]).serve())

    p_library = sub.add_parser(
        "library",
        help="Convert a Python module into a Lean module of the `Libraries` library.",
        description="Translate a vendored Python module (CPython's own `heapq.py`, say) into the "
                    "Lean that `Libraries` serves to importing programs. Unlike `translate`, the "
                    "emitted module imports the runtime ALONE (`PastaLean.PyAPI`): a module inside "
                    "`Libraries` cannot import `Libraries`, nor the `PastaLean` root that imports "
                    "it, without a cycle. Refuses to write a module that degraded to "
                    "pyUnsupported.",
    )
    p_library.add_argument("path", help="A library directory (Libraries/heapq) or a single .py file.")
    p_library.add_argument("--namespace", help="Lean namespace. Default: <dir path>.Converted.")
    p_library.add_argument("-o", "--output", help="Lean file to write. Default: <dir>/Converted.lean.")
    p_library.add_argument(
        "--generic", action=argparse.BooleanOptionalAction, default=True,
        help="Convert over a bound element type, so the module serves heaps/containers of any "
             "element rather than only the dynamic `PyAny`. Default: on. --no-generic pins every "
             "position inference leaves dynamic to `PyAny`.",
    )
    p_library.add_argument(
        "--specs-out",
        help="Write the generated `@[spec]` contracts to this Lean file instead of leaving them "
             "in the converted module. The proofs that discharge them are about the definitions, "
             "so they can only be elaborated between the two.",
    )
    p_library.add_argument("--specs-namespace", help="Namespace for --specs-out. Default: <ns>Spec.")
    p_library.add_argument(
        "--specs-binder", action="append", default=[],
        help="An extra binder for the contracts module's element type, e.g. a lawfulness "
             "assumption the definitions do not need but their contracts do. Repeatable.",
    )
    p_library.add_argument(
        "--specs-import", action="append", default=[],
        help="A Lean module the contracts module imports (the proofs). Repeatable.",
    )
    p_library.add_argument(
        "--proofs",
        help="Directory of hand-written proof scripts, one `<theorem-name>.lean` per generated "
             "theorem, holding the tactics that replace its `sorry` placeholder. The statement is "
             "never touched: only the script after `by` comes from here.",
    )
    _add_translation_flags(p_library)
    # A library has no runnable twin and no `main`: emit the provable declarations only.
    p_library.set_defaults(func=cmd_library, mode="prove", target="command")

    p_libs = sub.add_parser("libraries", help="List Python libraries with a Lean shim.")
    p_libs.set_defaults(func=cmd_libraries)

    return parser


def main(argv=None) -> int:
    parser = build_parser()
    raw = list(sys.argv[1:] if argv is None else argv)
    args = parser.parse_args(argv)
    if args.func is cmd_refute:
        # the command line after `refute`, for the daemon (global flags such as `-v` stay local)
        args.raw_argv = raw[raw.index("refute") + 1:] if "refute" in raw else None
    configure_logging(args.verbose)
    try:
        return args.func(args)
    except KeyboardInterrupt:
        return 130
    except FileNotFoundError as err:
        print(f"error: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
