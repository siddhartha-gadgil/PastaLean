import re

WHITESPACE = re.compile(r"[ \t\n\r]*")
CHUNK = re.compile(r'(.*?)(["\\])')
WORD = re.compile(r"\w+")


def skip_ws(s: str, idx: int) -> int:
    # The json decoder's idiom: match the whitespace run starting at idx, take where it ended.
    return WHITESPACE.match(s, idx).end()


def scan_chunks(s: str, idx: int) -> list:
    out = []
    while idx < len(s):
        m = CHUNK.match(s, idx)
        if m is None:
            break
        out.append(m.group(1))
        idx = m.end()
    return out


if __name__ == "__main__":
    text = "   {  \"a\" :  1 }"
    print(skip_ws(text, 0), skip_ws(text, 3), skip_ws(text, 4), skip_ws(text, 100))

    # pos does NOT re-anchor ^, and endpos is where $ matches.
    print(re.compile(r"^b").match("ab", 1) is None, re.compile(r"b").match("ab", 1).group(0))
    print(re.compile(r"a$").match("abc", 0, 1).group(0), re.compile(r"b.").match("abcd", 1, 3).group(0))
    print(re.compile(r"c").search("abc", 0, 2) is None, re.compile(r"b").search("abc", 2, 3) is None)
    print(re.compile(r"ab").fullmatch("abc", 0, 2).group(0), re.compile(r"ab").fullmatch("abc") is None)

    # Both bounds clamp into [0, len] independently; a negative one is 0, not an index from the end.
    print(re.compile(r"a").match("abc", -5, 99).group(0), re.compile(r"x").match("abc", 5) is None)
    print(re.compile(r"b*").match("abbbc", 1, 3).group(0), re.compile(r"").match("abc", 3, 1).span())

    print(scan_chunks('ab"cd\\ef"', 0))
    m = WORD.search("  hello world", 2)
    if m:
        print(m.group(0), m.start(), m.end(), m.span())
