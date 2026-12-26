"""Lexical syntax highlighting for the documentation site.

Lean token classes follow leanprover-community/highlightjs-lean. This is used for
Python, shell transcripts, and for Lean that Verso does not elaborate; elaborated
Lean is highlighted semantically by Verso itself and never passes through here.
"""
import re


def esc(s):
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))


PY_KW = ("and as assert async await break class continue def del elif else except "
         "finally for from global if import in is lambda nonlocal not or pass raise "
         "return try while with yield match case").split()
PY_CONST = ["True", "False", "None"]
PY_BUILTIN = ("abs all any bool chr dict enumerate filter float int isinstance len list "
              "map max min open ord print range reversed set sorted str sum tuple type "
              "zip").split()

LEAN_KW = ("abbrev attribute by calc catch class deriving do else end example extends "
           "for from fun have if import in inductive instance let macro match mut "
           "namespace notation open return section show structure suffices then theorem "
           "try universe variable where while with def lemma opaque").split()
LEAN_META = "noncomputable private protected partial unsafe mutual local scoped".split()
LEAN_LITERAL = "true false none some".split()
LEAN_BUILTIN = ("ac_rfl aesop bv_decide exfalso field_simp gcongr grind linarith "
                "mvcgen nlinarith norm_num omega plausible positivity rcases rfl "
                "rintro ring rw rwa simp simpa").split()
# Tactic names that are also plausible identifiers (left, right, cases, split, intro,
# decide, apply, ...) are deliberately excluded: these pages show generated code, where
# such words are overwhelmingly variable names.
LEAN_SORRY = ["sorry", "admit"]
LEAN_DECL = "def theorem lemma abbrev instance class structure inductive".split()

_Q3D = '"' * 3
_Q3S = "'" * 3
_PY_STR = (r'[rbfu]{0,2}(?:'
           + _Q3D + r'.*?' + _Q3D + r'|'
           + _Q3S + r'.*?' + _Q3S + r'|'
           + r'"(?:\\.|[^"\\\n])*"' + r'|'
           + r"'(?:\\.|[^'\\\n])*'" + r')')

_PY_RE = re.compile(
    r'(?P<comment>\#[^\n]*)'
    r'|(?P<string>' + _PY_STR + r')'
    r'|(?P<decorator>@[A-Za-z_][\w.]*)'
    r'|(?P<number>\b\d[\d_]*(?:\.\d+)?\b)'
    r'|(?P<name>[A-Za-z_]\w*)',
    re.S)

_LEAN_RE = re.compile(
    r'(?P<doctag>/-[-!].*?-/)'
    r'|(?P<comment>--[^\n]*|/-.*?-/)'
    r'|(?P<string>"(?:\\.|[^"\\\n])*")'
    r'|(?P<meta>@\[[^\]]*\])'
    r'|(?P<number>\b\d[\d_]*\b)'
    r"|(?P<name>[A-Za-z_][A-Za-z0-9_'!?ⁿ-ₜᵢ-ᵪ]*"
    r"(?:\.[A-Za-z_][A-Za-z0-9_'!?ⁿ-ₜᵢ-ᵪ]*)*)"
    r'|(?P<symbol>:=)'
    r'|(?P<op>[-+*/%^<>=!]*[₀-₟]+'
    r'|[←-⇿∀-⋿⟦-⟯⦀-⫿λ]+)',
    re.S)


def _span(cls, txt):
    return '<span class="t-' + cls + '">' + esc(txt) + '</span>'


def _hl_python(code):
    out, i = [], 0
    for m in _PY_RE.finditer(code):
        out.append(esc(code[i:m.start()]))
        kind, txt = m.lastgroup, m.group()
        if kind == "name":
            if txt in PY_KW:
                out.append(_span("kw", txt))
            elif txt in PY_CONST:
                out.append(_span("literal", txt))
            elif txt in PY_BUILTIN:
                out.append(_span("builtin", txt))
            elif txt[0].isupper():
                out.append(_span("type", txt))
            else:
                out.append(esc(txt))
        elif kind == "decorator":
            out.append(_span("meta", txt))
        else:
            out.append(_span(kind, txt))
        i = m.end()
    out.append(esc(code[i:]))
    return "".join(out)


def _hl_lean(code):
    out, i, prev_decl = [], 0, False
    for m in _LEAN_RE.finditer(code):
        out.append(esc(code[i:m.start()]))
        kind, txt = m.lastgroup, m.group()
        if kind == "name":
            if txt in LEAN_SORRY:
                out.append(_span("sorry", txt))
            elif prev_decl:
                # the declaration's own name, as highlightjs-lean's `title`
                out.append(_span("title", txt))
            elif txt in LEAN_KW:
                out.append(_span("kw", txt))
            elif txt in LEAN_META:
                out.append(_span("meta", txt))
            elif txt in LEAN_LITERAL:
                out.append(_span("literal", txt))
            elif txt in LEAN_BUILTIN:
                out.append(_span("builtin", txt))
            elif txt[0].isupper():
                out.append(_span("type", txt))
            else:
                out.append(esc(txt))
            prev_decl = txt in LEAN_DECL
        else:
            out.append(_span(kind, txt))
            if kind not in ("comment", "doctag"):
                prev_decl = False
        i = m.end()
    out.append(esc(code[i:]))
    return "".join(out)


SH_KW = ("case do done elif else esac fi for function if in then until while "
         "export local return source").split()

_SH_STR = r'"(?:\\.|[^"\\])*"' + r"|'[^']*'"

_SH_RE = re.compile(
    r'(?P<comment>(?:(?<=\s)|(?<=\A)|(?<=\n))\#[^\n]*)'
    '|(?P<string>' + _SH_STR + ')'
    r'|(?P<meta>(?<![\w-])--?[A-Za-z0-9][\w-]*)'
    r'|(?P<symbol>\|\||&&|[|;]|[<>]+)'
    r'|(?P<name>[A-Za-z_][A-Za-z0-9_./-]*)',
    re.S)


def _hl_shell(code):
    """A shell transcript: the program being run, its flags, strings and comments."""
    out, i, at_cmd = [], 0, True
    for m in _SH_RE.finditer(code):
        gap = code[i:m.start()]
        out.append(esc(gap))
        if "\n" in gap:
            at_cmd = True
        kind, txt = m.lastgroup, m.group()
        if kind == "name":
            if txt in SH_KW:
                out.append(_span("kw", txt))
                at_cmd = True
            elif at_cmd:
                # the program being invoked, as highlightjs' `built_in`
                out.append(_span("title", txt))
                at_cmd = False
            else:
                out.append(esc(txt))
        elif kind == "symbol":
            out.append(_span("symbol", txt))
            at_cmd = txt in ("|", "||", "&&", ";")
        else:
            out.append(_span(kind, txt))
            if kind != "comment":
                at_cmd = False
        i = m.end()
    out.append(esc(code[i:]))
    return "".join(out)


_JSON_RE = re.compile(
    r'(?P<key>"(?:[^"\\]|\\.)*")\s*(?=:)'
    r'|(?P<string>"(?:[^"\\]|\\.)*")'
    r'|(?P<literal>\b(?:true|false|null)\b)'
    r'|(?P<number>-?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?)'
    r'|(?P<symbol>[{}\[\],:])')


def _hl_json(code):
    """Keys apart from string values, so a config block reads as a shape."""
    out, i = [], 0
    for m in _JSON_RE.finditer(code):
        out.append(esc(code[i:m.start()]))
        out.append(_span(m.lastgroup, m.group()))
        i = m.end()
    out.append(esc(code[i:]))
    return "".join(out)


_TOML_RE = re.compile(
    r'(?P<comment>#[^\n]*)'
    r'|(?P<symbol>^\s*\[{1,2}[^\]\n]+\]{1,2})'
    r'|(?P<key>^\s*[A-Za-z0-9_.-]+)(?=\s*=)'
    r'|(?P<string>"(?:[^"\\]|\\.)*")'
    r'|(?P<literal>\b(?:true|false)\b)'
    r'|(?P<number>\b\d+(?:\.\d+)*\b)', re.M)


def _hl_toml(code):
    """Table headers and keys apart from values, so a manifest reads as a shape."""
    out, i = [], 0
    for m in _TOML_RE.finditer(code):
        out.append(esc(code[i:m.start()]))
        g = m.lastgroup
        # The key and table patterns swallow their leading indent; keep it outside the span.
        txt = m.group()
        pad = txt[:len(txt) - len(txt.lstrip())]
        out.append(esc(pad) + _span(g, txt.lstrip()))
        i = m.end()
    out.append(esc(code[i:]))
    return "".join(out)


def highlight(code, lang):
    """Token colouring for the languages the pages actually use."""
    if lang == "python":
        return _hl_python(code)
    if lang == "lean":
        return _hl_lean(code)
    if lang == "shell":
        return _hl_shell(code)
    if lang == "json":
        return _hl_json(code)
    if lang == "toml":
        return _hl_toml(code)
    return esc(code)
