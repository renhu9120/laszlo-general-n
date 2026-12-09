"""Decompress the certificate files in place: certificate/*.txt.xz -> certificate/*.txt.

Uses only the Python standard library (lzma), so it also works where the `xz` tool is missing.
usage: python decompress_certificate.py [CERTDIR]      (default: ../certificate relative to this file)
"""
import lzma
import shutil
import sys
from pathlib import Path


def main() -> None:
    cert_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "certificate"
    files = sorted(cert_dir.glob("*.txt.xz"))
    if not files:
        sys.exit(f"no *.txt.xz files in {cert_dir}")
    for src in files:
        dst = src.with_suffix("")  # strip .xz
        with lzma.open(src, "rb") as fin, open(dst, "wb") as fout:
            shutil.copyfileobj(fin, fout, length=1 << 24)
        print(f"{dst.name}: {dst.stat().st_size} bytes")
    print(f"decompressed {len(files)} files into {cert_dir}")


if __name__ == "__main__":
    main()
