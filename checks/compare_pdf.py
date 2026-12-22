"""Compare pdfTeX output byte for byte, allowing only its directory-dependent ID.

The final /ID must be part of the cross-reference stream named by
startxref. Both copies of the ID in each unrevised PDF must be equal.
This rule is solely for comparing local rebuilds. SHA256SUMS checks the
archived files in their entirety, including the exact ID.
"""

from pathlib import Path
import re
import sys


def stable_bytes(data):
    final = re.search(rb"\nstartxref\n(\d+)\n%%EOF\n?\Z", data)
    if not final:
        raise ValueError("missing final offset")
    start = int(final[1])
    end = data.index(b"\nstream\n", start)
    header = data[start:end]
    if b"/Type /XRef" not in header or header.count(b"/ID ") != 1:
        raise ValueError("unexpected cross-reference stream")
    match = re.search(rb"\n/ID \[<([0-9A-F]{32})> <\1>\]\n", header)
    if not match:
        raise ValueError("unexpected file identifier")
    return data[:start+match.start()]+data[start+match.end():]


def compare(a, b):
    x, y = a.read_bytes(), b.read_bytes()
    if x == y:
        print("match ", a)
    elif stable_bytes(x) == stable_bytes(y):
        print("match except for the pdfTeX trailer ID ", a)
    else:
        raise ValueError(f"PDFs differ beyond the trailer ID: {a}, {b}")


if __name__ == "__main__":
    compare(*(Path(path) for path in sys.argv[1:]))
