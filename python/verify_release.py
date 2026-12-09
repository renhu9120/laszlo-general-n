"""Check the published file hashes, using only the Python standard library.

Run from any directory: python path/to/python/verify_release.py
This checks distribution integrity, not the mathematical certificate.
"""
import hashlib
from pathlib import Path
import sys


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    failures = []
    count = 0
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, relative = line.split("  ", 1)
        path = root / relative
        count += 1
        if not path.is_file():
            failures.append(f"MISSING: {relative}")
            continue
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected:
            failures.append(f"MISMATCH: {relative}")
    if failures:
        print("\n".join(failures))
        return 1
    print(f"SHA-256 verified: {count} published files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
