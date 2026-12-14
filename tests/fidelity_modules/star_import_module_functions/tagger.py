# A module with one function that appends to a log.
def add_tag(log: list[str], tag: str) -> int:
    log.append(tag)
    return len(log)
