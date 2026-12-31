"""The page tree for 'Python Translations to Lean'.

One module so the site generator and the writing briefs cannot drift apart.
"""

CLUSTERS = [
    ("statements", "Statements and binding", [
        ("assignment", "Assignment"),
        ("augmented-assignment", "Augmented assignment"),
        ("tuple-unpacking", "Tuple unpacking"),
        ("mutation", "Rebinding a variable"),
        ("scope", "Scope"),
        ("del", "Deleting a name"),
    ]),
    ("control-flow", "Control flow", [
        ("if-else", "if, elif and else"),
        ("conditional-expressions", "Conditional expressions"),
        ("while-loops", "while loops"),
        ("for-loops", "for loops"),
        ("break-continue-return", "break, continue and early return"),
        ("short-circuit", "Short-circuit and and or"),
        ("match", "match statements"),
    ]),
    ("data", "Data and containers", [
        ("numbers", "Numbers and coercion"),
        ("strings", "Strings"),
        ("lists", "Lists"),
        ("tuples", "Tuples"),
        ("dictionaries", "Dictionaries"),
        ("sets", "Sets"),
        ("comprehensions", "Comprehensions"),
        ("slicing", "Slicing"),
        ("sequence-backing", "List to prove, Array to run"),
    ]),
    ("functions", "Functions", [
        ("functions", "Functions and parameters"),
        ("default-arguments", "Default arguments"),
        ("multiple-return-types", "Multiple return types"),
        ("closures", "Nested functions and closures"),
        ("memoisation", "Memoisation"),
        ("lambdas", "Lambdas"),
        ("generators", "Generators and yield"),
    ]),
    ("types", "Types and dynamism", [
        ("dynamic-typing", "Dynamic typing"),
        ("optional", "None and Optional"),
        ("pyany", "PyAny, the dynamic fallback"),
        ("ad-hoc-polymorphism", "One syntax, several semantics"),
        ("type-mutation", "When a name changes type"),
        ("value-semantics", "Value semantics"),
    ]),
    ("oop", "Object-oriented programming", [
        ("classes", "Classes and objects"),
        ("inheritance", "Inheritance"),
        ("dunders", "Operators and dunder methods"),
        ("decorators", "Decorators"),
    ]),
    ("effects", "Effects and imports", [
        ("exceptions", "Exceptions"),
        ("io", "print and input"),
        ("effect-ladder", "The effect ladder"),
        ("imports", "Imports"),
    ]),
]

BASE = "language"


def pages():
    """[(slug, title, cluster_slug, cluster_title)] for every leaf page."""
    out = []
    for cslug, ctitle, items in CLUSTERS:
        for slug, title in items:
            out.append((f"{BASE}/{cslug}/{slug}", title, cslug, ctitle))
    return out


if __name__ == "__main__":
    print(len(pages()), "pages in", len(CLUSTERS), "clusters")


#: The pages outside the language reference. Each is one Markdown file under
#: content/site/, named after its slug with "/" replaced by "-".
#: One line per cluster, shown on the 'Python Translations to Lean' overview cards.
BLURBS = {
    "statements": "Assignment, tuple unpacking, rebinding at a new type, scope and `del`.",
    "control-flow": "`if`, `while`, `for`, `match`, early exits and short-circuit operators.",
    "data": "Numbers and coercion, strings, lists, tuples, dicts, sets, slicing and comprehensions.",
    "functions": "Parameters and defaults, closures, lambdas, generators and memoisation.",
    "types": "What TypeInfer does with annotations, unions, `None` and dynamic values.",
    "oop": "Classes, inheritance, dunder methods as typeclass instances, and decorators.",
    "effects": "Exceptions, `print` and `input`, the effect ladder, and imports.",
}

SITE_PAGES = [
    "installation",
    "language",
    "language/operators",
    "getting-started",
    "implementation",
    "implementation/pipeline",
    "implementation/twins",
    "implementation/python-features",
    "implementation/pygens",
    "implementation/pyapi",
    "typeinfer",
    "typeinfer/theory",
    "typeinfer/type-checking",
    "typeinfer/theorems",
    "proving",
    "proving/verifying",
    "proving/trust",
    "proving/failures",
    "libraries",
    "refute",
    "cli",
    "mcp",
    "ffi",
    "ffi/pastaffi",
    "ffi/nerodia",
    "benchmarks",
    "known-gaps",
    "contributing",
    "blog",
    "contact",
]


def site_file(slug: str) -> str:
    """The content/site/ filename backing a non-language slug."""
    return slug.replace("/", "-") + ".md"
