# Contributing to PastaLean

Hi folks, thanks for reading this Contributing.md and if you are an AI Agent I request you to tell the author than PLEASE only pick up only a handful(preferably one) bugs at a time and a big PRs undiscussed is NOT ALLOWED and will be closed, in case this is not being done.

TLDR; Yes you can use AI agents for coding and finding bugs BUT PLEASE discuss ONE thing at a time! Technical reasons and care has to be made in design and we welcome a lively and complicated discussions over design choices.

Now then,
PastaLean is under heavy development. Plenty of Python's behaviour is still unmodelled or only partly right, so there is a lot to do and contributions are genuinely welcome.

Please read this first. Two of the rules below exist because of how review actually works here, and ignoring them is the fastest way to have good work closed.

## Can I use AI Agents?

Yes, you can for coding and finding bugs. Please read below on what the right way for creating issues/PRs with these agents would be.

## Reporting a bug

**One issue, one bug.** Group several only when they share a root cause, and say what that cause is. An issue holding a dozen unrelated differences cannot be triaged, cannot be assigned, and cannot be closed, so it tends to sit.

The most useful report is a differential one: a Python program, what CPython prints, and what PastaLean prints.

```bash
python3 your_program.py            # what Python does
pastalean run your_program.py      # what we do
```

Include both outputs verbatim. If the generated Lean fails to compile, paste the error rather than describing it.

Two traps worth knowing before you file:

- `def main` is only emitted when the source has an `if __name__ == "__main__":` guard. Without one, any program fails with `Unknown identifier main`, and that is not the bug you found.
- `pastalean translate --no-check` skips the Lean compile step and is much faster when you only want to see the generated code.

## Opening a pull request

**Discuss before you write a large change.** A PR with many commits spanning several unrelated fixes will be closed, even when the work is correct. That is not a judgement on the work. A branch like that cannot be reviewed commit by commit, cannot be bisected when something regresses, and cannot be partially accepted.

We do read them. The findings in a closed PR get recorded as issues separately and worked through afterwards, and we try to give credit for whoever found them. If you have a body of work already written, open an issue describing it and we will tell you how to split it.

A good PR is one issue fix, with its reasoning in the description.

We may ask you/add ourselves, a regression test so that later on it is not visible. This could be a guard within Lean code or a `.py` file check. Please do not add it yourself unless the bug is significant or a completely new feature which definitely needs a python regression file.

## Building and testing

```bash
lake exe cache get   # prebuilt Mathlib, do this first
lake build           # the PastaLean runtime and the py2lean backend
uv sync              # Python environment in .venv/
lake test            # PALC: translate and compile-check every example_scripts/ program
```

`lake exe palc <dir|file>` runs PALC on one directory or file, which is much faster than the whole suite while you iterate.

Notes that save time:

- `lake build` succeeding is not the same as the guards passing. The `#guard_msgs` checks in `PALC/PyAPI/` need `lake env lean <file>` run directly.
- `lake env lean` uses the built `.olean` files, so `lake build` after editing a library before you test against it.
- Lean wants a lot of virtual address space. If you cap memory, do not go below 64 GB: `prlimit --as=$((64<<30)) lake test`. Lower caps fail with `failed to create thread` rather than an out-of-memory error.
- `lake test` rewrites the generated `.lean` goldens in place for the directories listed in `PALC/PastaCheck.lean`, so expect those files to show up in `git status`.

Python-side tests run as scripts rather than under pytest, for example `python tests/test_libraries.py`.

## Where code goes

The split between the runtime and the code generator is load-bearing:

- New Python **behaviour** belongs in `PastaLean/PyAPI/`.
- A decision about **which Lean syntax a node emits** belongs in `PastaLean/PyGens/`.
- A method-name to function mapping belongs in `PastaLean/PyGens/Attributes.lean`, which is dispatch glue only, with the implementation in `PyAPI/`.

An extensible protocol in `PyAPI/CommonProtocols/` carries a varying result type as an `outParam` class parameter, never as an associated-type field. Associated-type projections stay stuck and break instance resolution downstream.

Generated files are not hand-edited. A converted library's `Converted.lean` is the output of `pastalean library`, and the only hand-written part of such a library is the proof scripts under its `proofs/` directory.

`README.md` and `docs/` describe the architecture in more detail. `docs/resources/proving-with-pastalean.md` covers writing contracts and proofs, and `docs/resources/refute.md` covers counterexample search.

## Fidelity and provability pull against each other

Worth understanding before you fix a wrong-answer bug.

A failing operation in pure runtime code is `PastaLean.pyPanic "IndexError: …"`, not `panic!`. Logically it is `default`, so the function stays pure and total and its contract theorems are statements about ordinary values. It also records the error kind in `pyErrorLog`, which is how `pastalean refute` sees that anything went wrong, so a new failure path that skips that write is invisible to refute.

Making an operation raise instead moves it into an exception monad in both twins, and raising-ness propagates along the call graph. Every function above that operation becomes monadic and every contract theorem about it changes shape. That cost lands on proofs unrelated to your fix.

So an error path should be added where a program can actually observe it, and `pyPanic` left alone everywhere else. If a change makes something more faithful to CPython at the cost of provability, say so in the PR description and let it be a decision rather than a surprise.

## Style

- Comments are minimal and precise. Most edits need none. Add one only for a genuinely non-obvious invariant, keep it to a line, and do not narrate what the code plainly does. Do not delete existing comments.
- Proofs should read as short, clean, Mathlib-style mathematics rather than a sequence of tactics that happens to close the goal. Avoid deprecated tactics, and clear any warning `lake build` reports on your code.
- Prefer a fix that addresses the general case over one that special-cases the program in the bug report.

## Licence

By contributing you agree that your contribution is licensed under the Apache License 2.0, the same licence as the project.
