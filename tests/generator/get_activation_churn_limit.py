import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from get_activation_exit_churn_limit import write

if __name__ == "__main__":
    write(True)
