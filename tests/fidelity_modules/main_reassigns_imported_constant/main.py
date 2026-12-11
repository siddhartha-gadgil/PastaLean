# Raises a limit it imported, while the module that defines it keeps its own.
import cfg
from cfg import LIMIT

if LIMIT > 50:
    LIMIT = LIMIT * 2


def main():
    print(LIMIT)
    print(cfg.LIMIT)


if __name__ == "__main__":
    main()
