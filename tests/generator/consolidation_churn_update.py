"""Apply the shared checked queue cases to consolidation limits."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exit_churn_update import write


if __name__ == "__main__":
    write(True)
