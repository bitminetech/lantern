import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seen_key import write


if __name__ == "__main__":
    write(sys.argv[1], False)
