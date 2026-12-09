# Certificate format and trust base

## 1. What the Lean development proves

`lean/Laszlo/Proof/BlockImages.lean`:

```lean
theorem laszlo_of_certificate (c : Cert) (h : check c = true) : LaszloIneq
theorem laszloPos_of_certificate (c : Cert) (h : check c = true) : LaszloIneqPos
```

The statement is defined in `lean/Laszlo/Statement.lean`:

```lean
def frobSq (X : Sq n) : ℝ := Matrix.trace (Xᵀ * X)
def comm (X Y : Sq n) : Sq n := X * Y - Y * X
def D (A B C : Sq n) : Sq n := A * comm B C + B * comm C A + C * comm A B
def S (A B C : Sq n) : ℝ :=
  frobSq A * frobSq (comm B C) + frobSq B * frobSq (comm C A) + frobSq C * frobSq (comm A B)
def LaszloIneq : Prop :=
  ∀ (n : ℕ) (A B C : Sq n), frobSq (D A B C) ≤ (3 / 2 : ℝ) * S A B C
```

Here `Sq n = Matrix (Fin n) (Fin n) ℝ`. `LaszloIneqPos` is the same statement restricted to
`n ≥ 1`. `lean/Laszlo/Sharp.lean` proves `laszloSharp : LaszloSharp`: for every `n ≥ 2` and
every `k < 3/2` there are `A, B, C` with `k·S < ‖D‖²`. The example is `‖D‖² = 72`, `S = 48`
for three zero-padded `2 × 2` matrices.

The theorem holds for **every** value `c : Cert`. Running `lake env lean Laszlo/Proof/Axioms.lean`
shows that `laszlo_of_certificate`, `laszloPos_of_certificate` and `laszloSharp` depend only on
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## 2. Trust base

The claim "Laszlo's inequality holds with constant 3/2 for all n" rests on three things:

1. **The Lean kernel and Mathlib**, for `laszlo_of_certificate`, together with a reading of the
   definitions in `Statement.lean`.
2. **The compiled evaluation of `check`.** `laszlo_check DIR` (without flags) parses `DIR` into a
   `Cert` and evaluates exactly `Laszlo.check` on it. The verdict `ACCEPTED` (exit code 0) means
   that the Lean compiler and runtime computed `check c = true`. The kernel does not reduce
   this computation. The flag `--stages` evaluates the same component functions with timings;
   it is a diagnostic, not the verdict.
3. **The parser** (`Checker/Parse.lean`) is not part of the logical trust base, because the
   theorem holds for every `Cert`. It only determines which data are checked. Malformed input
   raises an error; no defaults are substituted.

No output of the untrusted construction is trusted: not the orbit-merging heuristic, not the
breadth-first tables of the representations, and not the numerical optimisation or rounding.
Each such output is either re-verified inside `check` or can only cause a rejection. For
example, a wrong merge hint makes two diagrams unequal under the exact comparison `sameD`, and
they then stay in different keys.

## 3. Directory `certificate/`

After decompression (`python python/decompress_certificate.py`) the directory holds 39 files:

| file | content |
|---|---|
| `structure.json` | constant, levels (seed features) and block data |
| `M_{r}_{name}.txt` | Gram matrix `M` of block `(r, name)`: `m*m` lines `p/q` (hexadecimal, row-major) |
| `H2_{r}_{name}.txt` | positive-definiteness witness of the same block |

There are 19 blocks, one for each irreducible representation `λ ⊢ r` with `r ∈ {0, 2, 4, 6}`.
The block name is the partition, written with `-`; for `r = 0` the name is empty.

### 3.1 `structure.json`

```
{ "c": [3, 2],
  "levels": { "<r>": { "seeds":  [feature, ...],
                       "blocks": { "<name>": block, ... } }, ... } }
```

* `c` must equal `[3, 2]`; otherwise the parser refuses the file.
* A *feature* is a list of exactly two terms; `check` verifies this and `r ≤ 6`.
* A *term* is `[coef, "LLLLL", [[p, q], ...], [f_0, ..., f_{r-1}]]`:
  * `coef` is an integer;
  * there are five letters from `A`, `B`, `C`;
  * edges join ports `p, q < 10`, where port `p` is index slot `p % 2` (row or column) of
    letter number `(p / 2) % 5`;
  * the free ports `f_k < 10` list the open indices of the tensor in order.
  The value of a term is the sum, over all index assignments that agree along every edge, of
  the product of the five matrix entries. It is a tensor with `r` free indices.
* A *block* is `{d, s2, gens, free, piv, W}`:
  * `d` is the dimension of the irreducible representation of `S_r`;
  * `s2` (length `d`, positive rationals) is the diagonal `H` of the invariant form;
  * `gens` are the `d × d` rational matrices `g_1, …, g_{r-1}` of the adjacent transpositions;
  * `free`, `piv` and `W` define the rational matrix `V`: row `free[c]` is the unit vector `e_c`,
    and every entry `[i, c, w]` of `W` puts `−w` at position `(piv[i], c)`. Any `V` is
    admissible: `P = V M Vᵀ` is positive semidefinite whenever `M` is.
* Rationals in JSON are decimal strings `"p/q"` with `q > 0`.

### 3.2 `M_{r}_{name}.txt`

There are `m*m` lines with `m = |free|`. Each line is `p/q` in hexadecimal, with an optional
leading `-` on `p`, in row-major order.

### 3.3 `H2_{r}_{name}.txt`

* Line 1: `e` (decimal).
* Line 2: `dnum` (hexadecimal, positive).
* Lines `3 … m+2`: row `i` of the upper-triangular integer matrix `R`, entries `j = i … m−1`,
  in signed hexadecimal, separated by spaces.

With `qM` the least common denominator of `M` and `Mnum = qM · M`, the checker verifies

```
qM > 0,  dnum > 0,
Σ_{i,j} ( Mnum_ij · 2^(2e) − qM (RᵀR)_ij − [i = j] qM · dnum )²  <  (qM · dnum)².
```

This says `‖M − R̃ᵀR̃ − δI‖_F < δ` with `R̃ = R / 2^e` and `δ = dnum / 2^(2e)`, so `M` is
positive definite (Lean lemma `quadNonneg_of_witness`).

## 4. What `check` verifies

1. Every level has two-term features and `r ≤ 6`. Every glued item and every target term has a
   key.
2. For every block:
   * the table `T(σ)`, built for all `σ ∈ S_r` (enumerated by Mathlib's `permsOfList`),
     satisfies `T(1) = I`, `T(σ s_k) = T(σ) g_k`, `T(σ)ᵀ H⁻¹ T(σ) = H⁻¹` and `H > 0`;
   * the witness inequality of §3.3 holds;
   * after scaling by the common denominator `qC`, every coefficient `(d / r!) (T(σ) H)_ij`
     is an integer.
3. The sum over all blocks of the per-key coefficients equals the target coefficient vector
   for every key. The target is `16‖B‖⁴((3/2)S − ‖D‖²)`, expanded into 48 glued terms with
   coefficients divided by 4.

A key is a normal form of a glued diagram under the group `G` of four symmetries: the
exchange `A ↔ C` and the simultaneous transpose. Membership is decided by the exact
comparison `sameD`. Every operation used to build keys preserves
`Φ(dg)(A,B,C) = Σ_{g ∈ G} value(dg)(g·(A,B,C))`. The per-key comparison therefore yields a
polynomial identity in `(A, B, C)` for every `n`. Each block contributes a nonnegative form
(block positivity, `Laszlo/Positivity.lean`), and this proves the inequality.

## 5. Reference runs

The `logs/` directory records the reference runs:

* `checker_verdict.log`: `ACCEPTED`, exit code 0, 1147 s wall time, peak working set 0.96 GB
  (one core).
* `checker_stages.log`: 31,390 keys, all 19 blocks pass, 12 keys with nonzero target
  coefficient, 0 mismatching keys.
* `tamper_gram_entry.log`: one numerator of one entry of `M_4_2-2.txt` increased by 1; result
  `REJECTED`.
* `tamper_missing_block.log`: block `(6, 3-3)` removed from `structure.json`; result
  `REJECTED`.
* `python_standalone_*.log`: runs of the independent Python verifier, which does not use Lean
  or diagram keys. The `pd` mode checks positive definiteness exactly. The `exact` mode checks
  the coefficient identity on all 31,390 trace-monomial orbits by the Chinese remainder theorem
  over 167 primes, with an explicit bound. The `modp` mode evaluates the polynomial identity at
  random points with `n = 10`.
