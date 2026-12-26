# House style for the PastaLean manual

These pages explain how one piece of Python becomes Lean. A reader arrives knowing
Python and not necessarily knowing Lean. They leave understanding what the translation
did and why it had to be that shape.

## Shape of a page

Every page has the same three movements, in this order.

1. **A one-sentence lede.** Plain statement of the construct's fate in Lean. No
   throat-clearing, no "in this section we will".
2. **What happens.** The translation itself, in prose. Two or three short paragraphs.
3. **Example.** One Python fragment, then the Lean it actually produces.
4. **Why it is this way.** The design pressure that forced the shape: what Lean does
   not permit, what Python guarantees, what the alternative would have cost.

Use `## What happens`, `## Example`, `## Why it is this way` as the headings.

## Register

Write academic prose: measured, declarative, unhurried. Think of a well-written
textbook chapter, not a blog post and not a tutorial.

- Short sentences. One idea each. Vary the length so it does not read mechanically.
- Define every term the first time it appears on the page. Never gesture at a concept
  you have not named.
- Explain *causes*, not just facts. "Lean has no mutable top-level binding, so a module
  global becomes a value threaded through each function that touches it" is useful.
  "Globals are threaded" is not.
- Be honest about limits. If a case is unsupported or approximated, say so plainly in a
  sentence. Never oversell.

Avoid, without exception:

- Counting as rhetoric: "Python has nineteen habits", "there are five reasons". Name the
  things instead of numbering them.
- Marketing adjectives: powerful, seamless, elegant, robust, simply, just, of course.
- Sentences whose subject is the document: "This page will show", "We will now see".
- Bullet lists where a paragraph carries the argument. Lists are for genuine
  enumerations of parallel items.
- Em-dash pile-ups and rhetorical questions.

## Code

**The Lean must be real.** Never write Lean by hand and never guess at it. Produce it:

```
uv run pastalean translate <your_example.py> --no-check
```

Paste what comes back, trimmed to the declaration under discussion. If the output
surprises you, that surprise belongs in the page. If translation fails, say what fails
and why rather than inventing a success.

Keep the Python example minimal: the smallest program that exhibits the construct,
with real names, no `foo`/`bar`. Annotate parameters, since inference drives the
translation.

Fence Python as ```python and Lean as ```lean.

## Verso

The site is built with Verso, so Lean in these pages is compiled, not pasted. Write
inline references to real Lean constants as `{lean}`PastaLean.pyLen``, and they become
hover-documented links. A `#eval` in a ```lean block is evaluated at build time and its
result shown. Prefer naming a real constant to describing one.

## Length

Aim for 300 to 500 words of prose per page, plus the code. A page that needs more is
probably two pages.

## Where things live

- Page sources: `docs/_src/content/<cluster>/<slug>.md`
- The page tree: `docs/_src/topics.py`
- Published output: `docs/` (generated; never edited by hand)

Nothing under `docs/_src/` is linked from the site. It is the source the published
pages are built from.
