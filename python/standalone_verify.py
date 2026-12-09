"""Standalone verifier of the degree-10 certificate for Laszlo's inequality  |D|^2 <= (3/2) S  (real n x n matrices),
D = A[B,C] + B[C,A] + C[A,B],  S = |A|^2 |[B,C]|^2 + |B|^2 |[C,A]|^2 + |C|^2 |[A,B]|^2.
Imports only the standard library, numpy and python-flint; reads the (decompressed) certificate directory, see docs/certificate_format.md.

Certificate.  For r = 0, 2, 4, 6: tensors F_a(A,B,C) with r free indices (explicit sums of contracted products of five
matrices), and for each block (r, shape): rational matrices g_1..g_{r-1}, a positive diagonal H = diag(s2), a rational
matrix V and a rational symmetric matrix M.  Put P = V M V^t and
    y_r[a,b,tau] = sum_blocks (d / r!) sum_{i,j} P[(a,i),(b,j)] (rho(tau) H)[i,j],     rho the homomorphism with rho(s_k) = g_k.
Claim (*):  16 |B|^4 ((3/2) S - |D|^2) = sum over the four images X in {(A,B,C), (C,B,A), transposes of both}
                                          of  sum_r sum_{a,b,tau} y_r[a,b,tau] <F_a(X), L_tau F_b(X)>,
with L the left action of S_r on the free indices.

What is checked.
 (1) exactly: g_k satisfy the Coxeter relations of S_r (so rho is a representation) and g_k^t H^-1 g_k = H^-1.
     Then y[a,b,sigma^-1 pi] = sum P[(a,i),(b,j)] ((rho(sigma)H)^t H^-1 (rho(pi)H))[i,j], so for P >= 0 the kernel
     ((a,sigma),(b,pi)) -> y[a,b,sigma^-1 pi] is positive semidefinite and each inner sum of (*) is >= 0, because
     sum_tau y[a,b,tau] <F_a, L_tau F_b> = (1/r!) sum_{sigma,pi} y[a,b,sigma^-1 pi] <L_sigma F_a, L_pi F_b>.
 (2) exactly (mode pd): every M is symmetric positive definite: M = R^t R + delta I + E with exact |E|_F < delta.
 (3) probabilistically (mode modp): the polynomial identity (*) at random points of (Z/p)^(3 n^2), default n = 10.
     A degree-10 identity between traces of words that holds for 10 x 10 matrices holds for all n; a polynomial of
     degree 10 that is nonzero modulo p vanishes at a uniform random point with probability at most 10/p.
usage: standalone_verify.py DIR rep
       standalone_verify.py DIR pd
       standalone_verify.py DIR exact [max number of primes]     (exact identity on trace monomials, by CRT)
       standalone_verify.py DIR modp [n] [points] [prime or 0 = random 20-bit prime] [seed] [inv]"""
import sys, json, time, itertools
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
D = Path(sys.argv[1]); mode = sys.argv[2]; t0 = time.time(); doc = json.load(open(D / "structure.json"))
levels = sorted(int(r) for r in doc["levels"])
def fr(s):
    p, q = s.split("/"); return Fr(int(p), int(q))
def mmul(a, b): return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
def eye(d): return [[Fr(int(i == j)) for j in range(d)] for i in range(d)]
def check_rep(r, blk):
    """exact check (1); returns the generator matrices"""
    d = blk["d"]; g = [[[fr(v) for v in row] for row in m] for m in blk["gens"]]; s2 = [fr(v) for v in blk["s2"]]; I = eye(d)
    assert len(g) == max(r - 1, 0) and all(v > 0 for v in s2)
    for k in range(r - 1):
        assert mmul(g[k], g[k]) == I
        gt_h_g = [[sum(g[k][j][i] * g[k][j][l] / s2[j] for j in range(d)) for l in range(d)] for i in range(d)]
        assert gt_h_g == [[(1 / s2[i] if i == l else Fr(0)) for l in range(d)] for i in range(d)], "form not invariant"
        for l in range(k + 1, r - 1):
            if l == k + 1: assert mmul(mmul(g[k], g[l]), g[k]) == mmul(mmul(g[l], g[k]), g[l])
            else: assert mmul(g[k], g[l]) == mmul(g[l], g[k])
    return g, s2
def all_rho(r, g, d):
    """dict tau -> rho(tau), tau a tuple, (sigma tau)(i) = sigma(tau(i)), rho(sigma tau) = rho(sigma) rho(tau)"""
    ident = tuple(range(r)); out = {ident: eye(d)}; todo = [ident]
    while todo:
        t = todo.pop()
        for k in range(r - 1):
            u = list(t); u[k], u[k + 1] = u[k + 1], u[k]; u = tuple(u)        # u = t o s_k
            if u not in out: out[u] = mmul(out[t], g[k]); todo.append(u)
    return out
def read_M(r, name):
    import flint
    ent = []
    for line in open(D / f"M_{r}_{name}.txt"):
        p, q = line.strip().split("/"); ent.append((int(p, 16), int(q, 16)))
    return ent
if mode == "rep":
    for r in levels:
        for name, blk in doc["levels"][str(r)]["blocks"].items():
            g, s2 = check_rep(r, blk); rho = all_rho(r, g, blk["d"]); nper = 1
            for k in range(2, r + 1): nper *= k
            assert len(rho) == nper
            print(f"block ({r}, {name}): dimension {blk['d']}, Coxeter relations and invariant form exact, {len(rho)} group elements", flush=True)
    print("representation checks passed"); sys.exit()
if mode == "pd":
    import flint
    ok_all = True
    for r in levels:
        nseed = len(doc["levels"][str(r)]["seeds"])
        for name, blk in doc["levels"][str(r)]["blocks"].items():
            ent = read_M(r, name); n = len(blk["free"]); assert len(ent) == n * n and len(blk["free"]) + len(blk["piv"]) == nseed * blk["d"]
            M = flint.fmpq_mat(n, n, [flint.fmpq(p, q) for p, q in ent]); assert M == M.transpose()
            Mf = np.array([float(Fr(p, q)) for p, q in ent]).reshape(n, n); ev = np.linalg.eigvalsh(Mf); ok = False; ratio = float("nan"); delta = None
            if ev[0] > 0:
                delta = Fr(float(ev[0]) / 2).limit_denominator(2 ** 80); Rf = np.linalg.cholesky(Mf - float(delta) * np.eye(n)).T
                R = flint.fmpq_mat(n, n, [flint.fmpq(*Fr(float(v)).as_integer_ratio()) for v in Rf.ravel()]); E = M - R.transpose() * R
                dq = flint.fmpq(delta.numerator, delta.denominator)
                for i in range(n): E[i, i] = E[i, i] - dq
                e2 = sum((v * v for v in E.entries()), flint.fmpq(0)); ok = e2 < dq * dq; ratio = (float(Fr(int(e2.p), int(e2.q))) ** 0.5) / float(delta)
            ok_all &= ok
            print(f"block ({r}, {name}): size {n}, delta {float(delta) if delta else 0:.3e}, |E|_F/delta {ratio:.2e}, positive definite (exact): {ok}  ({time.time()-t0:.0f}s)", flush=True)
    print("ALL BLOCKS POSITIVE DEFINITE" if ok_all else "FAILED"); sys.exit()
if mode == "exact":
    # Exact check of the identity as an identity of trace monomials (no project code, no invariant theory):
    # for every orbit K of trace monomials,  c_K := sum of +-y over the entries whose monomial lies in K  equals  t_K.
    # c_K - t_K is a rational with denominator dividing Q and |Q (c_K - t_K)| <= BND (explicit); it is shown to be
    # 0 modulo primes p_1..p_k (none dividing Q) with p_1...p_k > 2 BND, hence it is 0.
    import flint, math
    maxprimes = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    flip = lambda w: tuple((l, 1 - t) for l, t in reversed(w))
    wmemo = {}
    def canon_word(w):
        c = wmemo.get(w)
        if c is None:
            f = flip(w); c = min(min(x[i:] + x[:i] for i in range(len(w))) for x in (w, f)); wmemo[w] = c
        return c
    SW = {"A": "C", "C": "A", "B": "B"}; kmemo = {}; kid = {}
    def orbit_id(words):
        """id of the orbit (under A<->C and global transposition) of the trace monomial with the given words"""
        k0 = tuple(sorted(canon_word(w) for w in words)); i = kmemo.get(k0)
        if i is None:
            imgs = [k0]
            for sw, tr in ((1, 0), (0, 1), (1, 1)):
                imgs.append(tuple(sorted(canon_word(tuple((SW[l] if sw else l, t ^ tr) for l, t in w)) for w in k0)))
            rep = min(imgs); i = kid.setdefault(rep, len(kid)); kmemo[k0] = i
        return i
    # ---- target: 16 |B|^4 ((3/2) S - |D|^2) = sum coef * monomial;  t_K = (1/4) * sum of coef over the orbit
    W = lambda s: tuple((l, 0) for l in s)
    def norm2(poly): return [(c1 * c2, flip(w1) + w2) for c1, w1 in poly for c2, w2 in poly]
    comm = lambda x, y: [(1, W(x + y)), (-1, W(y + x))]
    bb = flip(W("B")) + W("B"); target = {}
    for x, y, z in ("ABC", "BCA", "CAB"):
        for c, w in norm2(comm(y, z)):
            k = orbit_id([bb, bb, flip(W(x)) + W(x), w]); target[k] = target.get(k, 0) + Fr(24 * c, 4)
    Dp = [(1, W("ABC")), (1, W("BCA")), (1, W("CAB")), (-1, W("ACB")), (-1, W("BAC")), (-1, W("CBA"))]
    for c, w in norm2(Dp):
        k = orbit_id([bb, bb, w]); target[k] = target.get(k, 0) - Fr(16 * c, 4)
    target = {k: v for k, v in target.items() if v}; print(f"target: {len(target)} orbits with nonzero coefficient", flush=True)
    # ---- orbit index of every (r, a, b, tau, term of a, term of b)
    def monomial(ta, tb, tau):
        la, ea, fa = ta[1], ta[2], ta[3]; lb, eb, fb = tb[1], tb[2], tb[3]; partner = [0] * 20
        for u, v in ea: partner[u] = v; partner[v] = u
        for u, v in eb: partner[10 + u] = 10 + v; partner[10 + v] = 10 + u
        for k in range(len(fb)):                                   # index k of F_b is index tau(k) of F_a
            u = fa[tau[k]]; v = 10 + fb[k]; partner[u] = v; partner[v] = u
        letters = la + lb; seen = [False] * 10; words = []
        for k0 in range(10):
            if seen[k0]: continue
            w = []; slot = 2 * k0                                  # enter letter k0 at its row slot
            while True:
                k = slot >> 1; seen[k] = True; w.append((letters[k], slot & 1)); slot = partner[slot ^ 1]
                if slot == 2 * k0: break
            words.append(tuple(w))
        return words
    perms = {}; kidx = {}; sgn = {}
    for r in levels:
        seeds = doc["levels"][str(r)]["seeds"]; N = len(seeds); perms[r] = list(itertools.permutations(range(r))); nt = len(perms[r])
        assert all(len(s) == 2 for s in seeds); kidx[r] = np.zeros((N, N, nt, 4), dtype=np.int64); sgn[r] = np.zeros((N, N, 1, 4), dtype=np.int64)
        for a in range(N):
            for b in range(N):
                for q, (ta, tb) in enumerate(itertools.product(seeds[a], seeds[b])):
                    sgn[r][a, b, 0, q] = ta[0] * tb[0]
                    for ti, tau in enumerate(perms[r]): kidx[r][a, b, ti, q] = orbit_id(monomial(ta, tb, tau))
        print(f"level {r}: monomials of {N * N * nt * 4} term pairs classified, {len(kid)} orbits so far  ({time.time()-t0:.0f}s)", flush=True)
    nk = len(kid); tvec_keys = list(target.items())
    # ---- integer data of the blocks, denominators and magnitude bounds
    lcm = lambda xs: math.lcm(*xs) if xs else 1
    blocks = []; Q = 1; ybound = Fr(0)
    for r in levels:
        lev = doc["levels"][str(r)]; N = len(lev["seeds"]); nt = len(perms[r])
        for name, blk in lev["blocks"].items():
            g, s2 = check_rep(r, blk); d = blk["d"]; rho = all_rho(r, g, d); free, piv = blk["free"], blk["piv"]; m = len(free)
            Cq = [Fr(d, nt) * rho[t][i][j] * s2[j] for i in range(d) for j in range(d) for t in perms[r]]; qC = lcm([x.denominator for x in Cq])
            Wq = [(i, c, -fr(v)) for i, c, v in blk["W"]]; qV = lcm([v.denominator for _, _, v in Wq])
            ent = read_M(r, name); qM = lcm([q for _, q in ent]); Mnum = [p * (qM // q) for p, q in ent]; assert len(ent) == m * m
            mmax = Fr(max(abs(x) for x in Mnum), qM); vmax = max([Fr(1)] + [abs(v) for _, _, v in Wq]); cmax = max(abs(x) for x in Cq)
            ybound += d * d * m * m * vmax * vmax * mmax * cmax; Q = math.lcm(Q, qM * qV * qV * qC)
            blocks.append((r, name, N, d, nt, free, piv, [(i, c, int(v * qV)) for i, c, v in Wq], qV, Mnum, qM, [int(x * qC) for x in Cq], qC))
            print(f"block ({r}, {name}) loaded: denominator of M {qM.bit_length()} bits  ({time.time()-t0:.0f}s)", flush=True)
    nent = sum(k.size for k in kidx.values()); tmax = max(abs(v) for v in target.values())
    BND = 4 * Q * (nent * ybound + tmax); need = (2 * BND).__ceil__().bit_length() + 1
    print(f"common denominator Q: {Q.bit_length()} bits; bound on |4Q(c_K - t_K)|: {need - 1} bits; orbits {nk}", flush=True)
    def is_prime(m_): return all(m_ % q for q in range(3, int(m_ ** 0.5) + 1, 2))
    p = 2 ** 31 - 1; prod_bits = 0.0; used = 0; ok_all = True
    while prod_bits <= need and used < maxprimes:
        while not is_prime(p) or Q % p == 0: p -= 2
        c = np.zeros(nk, dtype=np.int64); it = iter(blocks)
        for r in levels:
            N = len(doc["levels"][str(r)]["seeds"]); nt = len(perms[r]); tot = None
            for blk in [b_ for b_ in blocks if b_[0] == r]:
                _, name, N, d, nt, free, piv, Wn, qV, Mnum, qM, Cn, qC = blk; m = len(free); size = N * d
                V = flint.nmod_mat(size, m, p)
                for cc, f in enumerate(free): V[f, cc] = 1
                iv = pow(qV % p, -1, p)
                for i, cc, v in Wn: V[piv[i], cc] = v * iv % p
                M = flint.nmod_mat(m, m, [x % p for x in Mnum], p); Pm = V * M * V.transpose()
                ent = np.array([int(x) for x in Pm.entries()], dtype=np.int64).reshape(N, d, N, d).transpose(0, 2, 1, 3).reshape(N * N, d * d)
                scale = pow(qM % p, -1, p) * pow(qC % p, -1, p) % p
                Y = flint.nmod_mat(N * N, d * d, ent.ravel().tolist(), p) * flint.nmod_mat(d * d, nt, [x % p for x in Cn], p)
                Y = np.array([int(x) for x in Y.entries()], dtype=np.int64) * scale % p
                tot = Y if tot is None else (tot + Y) % p
            yv = np.broadcast_to(tot.reshape(N, N, nt, 1), kidx[r].shape); sg = np.broadcast_to(sgn[r], kidx[r].shape)
            for s_ in (1, -1):                                       # at most 2^22 terms below 2^31: exact in float64
                msk = sg == s_; part = np.bincount(kidx[r][msk], weights=yv[msk].astype(np.float64), minlength=nk)
                assert part.max() < 2 ** 53; c = (c + s_ * (part.astype(np.int64) % p)) % p
        for k, v in tvec_keys: c[k] = (c[k] - v.numerator % p * pow(v.denominator % p, -1, p)) % p
        bad = int(np.count_nonzero(c)); used += 1; prod_bits += math.log2(p) - 1e-9; ok_all &= bad == 0
        if bad or used % 10 == 1: print(f"prime {used}: {p}: {bad} orbits with nonzero residue; product of primes {prod_bits:.0f} of {need} bits  ({time.time()-t0:.0f}s)", flush=True)
        if bad: break
        p -= 2
    done = ok_all and prod_bits > need
    print(f"primes used: {used}, product {prod_bits:.0f} bits, required {need} bits")
    print("IDENTITY EXACT ON ALL ORBITS (Chinese remainder theorem)" if done else ("FAILED" if not ok_all else "all residues zero, but not enough primes for an exact conclusion")); sys.exit()
assert mode == "modp"
n = int(sys.argv[3]) if len(sys.argv) > 3 else 10; npts = int(sys.argv[4]) if len(sys.argv) > 4 else 1; P = int(sys.argv[5]) if len(sys.argv) > 5 else 0
seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1; use_inv = len(sys.argv) > 7 and sys.argv[7] == "inv"; rng = np.random.default_rng(seed)
def is_prime(m): return m > 1 and all(m % q for q in range(2, int(m ** 0.5) + 1))
while not is_prime(P): P = int(rng.integers(2 ** 19, 2 ** 20))
print(f"n = {n}, prime {P}, seed {seed}, convention {'tau^-1' if use_inv else 'tau'}", flush=True)
red = lambda x: x.numerator % P * pow(x.denominator % P, -1, P) % P
def mm(a, b):
    """exact product modulo P of residue matrices (float64, chunks of 4096 terms: 4096 * 2^40 < 2^53)"""
    a = a.astype(np.float64); b = b.astype(np.float64); out = np.zeros((a.shape[0], b.shape[1]))
    for c0 in range(0, a.shape[1], 4096): out = (out + a[:, c0:c0 + 4096] @ b[c0:c0 + 4096]) % P
    return out.astype(np.int64)
ym = {}; perms = {}
for r in levels:
    lev = doc["levels"][str(r)]; N = len(lev["seeds"]); perms[r] = list(itertools.permutations(range(r))); nt = len(perms[r]); tot = np.zeros((N * N, nt), dtype=np.int64)
    for name, blk in lev["blocks"].items():
        g, s2 = check_rep(r, blk); d = blk["d"]; rho = all_rho(r, g, d); free, piv = blk["free"], blk["piv"]; size = N * d
        V = np.zeros((size, len(free)), dtype=np.int64); V[free, np.arange(len(free))] = 1
        for i, c, v in blk["W"]: V[piv[i], c] = red(-fr(v))
        M = np.array([p % P * pow(q % P, -1, P) % P for p, q in read_M(r, name)], dtype=np.int64).reshape(len(free), len(free))
        Pm = mm(mm(V, M), V.T).reshape(N, d, N, d).transpose(0, 2, 1, 3).reshape(N * N, d * d); coef = red(Fr(d, nt))
        C = np.array([[coef * red(rho[t][i][j] * s2[j]) % P for t in perms[r]] for i in range(d) for j in range(d)], dtype=np.int64)
        tot = (tot + mm(Pm, C)) % P
    ym[r] = tot; print(f"level {r}: y modulo p assembled  ({time.time()-t0:.0f}s)", flush=True)
def term_tensor(letters, edges, free, mats):
    """one contracted product modulo P: letter k carries the indices 2k (row) and 2k+1 (column); output axes in the order of free"""
    partner = {}
    for a, b in edges: partner[a] = b; partner[b] = a
    cur = None; axes = []
    for k, l in enumerate(letters):
        m = mats[l]; pk = [2 * k, 2 * k + 1]; assert partner.get(pk[0]) != pk[1]
        if cur is None: cur = m.copy(); axes = pk; continue
        ca = [axes.index(partner[p]) for p in pk if partner.get(p) in axes]; cb = [i for i, p in enumerate(pk) if partner.get(p) in axes]
        cur = np.tensordot(cur, m, axes=(ca, cb)) % P                # at most n^2 terms of size < 2^40
        axes = [a for i, a in enumerate(axes) if i not in ca] + [p for i, p in enumerate(pk) if i not in cb]
    assert sorted(axes) == sorted(free)
    return np.transpose(cur, [axes.index(p) for p in free]) if free else cur
def form(mats):
    tot = 0
    for r in levels:
        seeds = doc["levels"][str(r)]["seeds"]; N = len(seeds); F = np.zeros([N] + [n] * r, dtype=np.int64)
        for a, terms in enumerate(seeds):
            for c, letters, edges, free in terms: F[a] = (F[a] + c * term_tensor(letters, edges, free, mats)) % P
        Ff = F.reshape(N, -1).astype(np.float64)
        for ti, tau in enumerate(perms[r]):
            # (L_s T)[i_1..i_r] = T[i_s(1)..i_s(r)] = transpose(T, s^-1)
            s = (list(tau) if use_inv else list(np.argsort(tau))) if r else []
            Fp = np.ascontiguousarray(np.transpose(F, [0] + [1 + int(q) for q in s]).reshape(N, -1)).astype(np.float64); G = np.zeros((N, N))
            for c0 in range(0, Ff.shape[1], 4096): G = (G + Ff[:, c0:c0 + 4096] @ Fp[:, c0:c0 + 4096].T) % P
            tot = (tot + int((ym[r][:, ti] * G.ravel().astype(np.int64) % P).sum())) % P
        print(f"    level {r} done  ({time.time()-t0:.0f}s)", flush=True)
    return tot
ok_all = True; inv2 = pow(2, -1, P)
for pt in range(npts):
    X = {l: rng.integers(0, P, size=(n, n)).astype(np.int64) for l in "ABC"}; T = {l: v.T.copy() for l, v in X.items()}
    imgs = [X, {"A": X["C"], "B": X["B"], "C": X["A"]}, T, {"A": T["C"], "B": T["B"], "C": T["A"]}]
    lhs = sum(form(m) for m in imgs) % P
    A, B, C = [X[l].astype(object) for l in "ABC"]; kk = lambda u, v: u @ v - v @ u; n2 = lambda u: int((u * u).sum())
    u, v, w = kk(B, C), kk(C, A), kk(A, B); Sv = n2(A) * n2(u) + n2(B) * n2(v) + n2(C) * n2(w); Dv = A @ u + B @ v + C @ w
    rhs = 16 * (n2(B) ** 2 % P) * ((3 * inv2 * Sv - n2(Dv)) % P) % P; ok = lhs == rhs; ok_all &= ok
    print(f"n={n} point {pt}: certificate side {lhs}, 16|B|^4((3/2)S-|D|^2) = {rhs} (mod {P}): {'EQUAL' if ok else 'DIFFERENT'}  ({time.time()-t0:.0f}s)", flush=True)
print("ALL POINTS AGREE" if ok_all else "MISMATCH")
