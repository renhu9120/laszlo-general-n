"""Export exact positive-definiteness witnesses (delta, R) for the Gram blocks M of the degree-10 certificate.

For each block, writes H2_{r}_{name}.txt into the certificate directory:
    line 1:  e                                  (scale exponent; R = Rint / 2^e, delta = dnum / 2^(2e))
    line 2:  dnum                               (hexadecimal, positive)
    then m lines; line i (0-based) holds Rint[i][i], ..., Rint[i][m-1] in signed hexadecimal, separated by spaces.
The witness certifies  sum_{i,j} (M - R^T R - delta I)_{ij}^2 < delta^2,  hence M is positive definite.
This script also checks that inequality exactly (integer arithmetic) before writing.
usage: export_h2_witness.py CERTDIR
"""
import sys, json, time, math
from pathlib import Path
import numpy as np
import flint

E = 64
D = Path(sys.argv[1]); doc = json.load(open(D / "structure.json")); t0 = time.time()


def read_M(r, name):
    ent = []
    for line in open(D / f"M_{r}_{name}.txt"):
        p, q = line.strip().split("/"); ent.append((int(p, 16), int(q, 16)))
    return ent


def hexs(v):
    return ("-" if v < 0 else "") + format(abs(v), "x")


for r in sorted(int(x) for x in doc["levels"]):
    for name, blk in doc["levels"][str(r)]["blocks"].items():
        ent = read_M(r, name); m = len(blk["free"]); assert len(ent) == m * m
        qM = math.lcm(*[q for _, q in ent])
        Mnum = [p * (qM // q) for p, q in ent]
        Mf = np.array([float(flint.fmpq(p, q)) for p, q in ent]).reshape(m, m)
        ev = np.linalg.eigvalsh(Mf)
        assert ev[0] > 0, (r, name, ev[0])
        dnum = int(ev[0] / 2 * 2.0 ** (2 * E)); assert dnum > 0
        Rf = np.linalg.cholesky(Mf - dnum / 2.0 ** (2 * E) * np.eye(m)).T
        Rint = [[int(round(Rf[i, j] * 2.0 ** E)) if j >= i else 0 for j in range(m)] for i in range(m)]
        # exact check: Ehat = 2^(2E) qM E,  sum Ehat^2 < (qM dnum)^2
        Rm = flint.fmpz_mat(m, m, [v for row in Rint for v in row]); RtR = Rm.transpose() * Rm
        tot = 0; scale = 1 << (2 * E)
        for i in range(m):
            for j in range(m):
                e_ = Mnum[i * m + j] * scale - qM * int(RtR[i, j]) - (qM * dnum if i == j else 0)
                tot += e_ * e_
        ok = tot < (qM * dnum) ** 2
        assert ok, (r, name)
        with open(D / f"H2_{r}_{name}.txt", "w") as f:
            f.write(f"{E}\n{hexs(dnum)}\n")
            for i in range(m):
                f.write(" ".join(hexs(Rint[i][j]) for j in range(i, m)) + "\n")
        print(f"block ({r}, {name}): m {m}, delta {dnum / 2.0 ** (2 * E):.3e}, exact check passed  ({time.time() - t0:.0f}s)", flush=True)
print("all H2 witnesses written")
