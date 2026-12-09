# László's norm inequality for three real matrices in every order: certificate and Lean verification

This is the supplementary material for the paper *László's norm inequality for three real
matrices in every order* by R. Hu, P. Lian and Y. Tian.

Repository: <https://github.com/renhu9120/laszlo-general-n>. Initial version: **v1.0.0**.
The paper's arXiv identifier will be added after submission. Citation metadata is in
`CITATION.cff`.

For real square matrices `A, B, C` of any order `n` let

```
D = A[B,C] + B[C,A] + C[A,B],
S = ‖A‖²‖[B,C]‖² + ‖B‖²‖[C,A]‖² + ‖C‖²‖[A,B]‖²      (Frobenius norm).
```

The paper proves `‖D‖² ≤ (3/2) S` for every `n`. The proof uses a rational sum-of-squares
certificate. This repository contains that certificate, a Lean 4 formalisation of the reduction
from the certificate to the inequality, and an independent Python verifier.

## Contents

| path | content |
|---|---|
| `certificate/` | the certificate data: `structure.json` plus 19 Gram matrices `M_*.txt.xz` and 19 positive-definiteness witnesses `H2_*.txt.xz` (xz-compressed; about 980 MB once decompressed) |
| `lean/` | Lean 4 project: the statement, the soundness theorem and the executable checker `laszlo_check` |
| `python/standalone_verify.py` | independent verifier (standard library, numpy, python-flint) |
| `python/export_h2_witness.py` | regenerates the `H2_*` witnesses from the `M_*` files and checks them exactly |
| `python/decompress_certificate.py` | decompresses `certificate/*.txt.xz` (standard library only) |
| `docs/certificate_format.md` | file format, what is checked, trust base |
| `logs/` | output of the reference runs |

## Main results

`lean/Laszlo/Proof/BlockImages.lean`:

```lean
theorem Laszlo.laszlo_of_certificate (c : Cert) (h : check c = true) : LaszloIneq
```

Here `LaszloIneq` says `∀ n (A B C : Matrix (Fin n) (Fin n) ℝ), ‖D‖_F² ≤ (3/2) S`; it is defined
in `lean/Laszlo/Statement.lean`. The theorem holds for every value of `c`. It contains no
`sorry`, and it depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The executable `laszlo_check` evaluates `check` on the data in `certificate/` and
prints `ACCEPTED`.

The final statement therefore relies on two things: the Lean kernel, and the compiled
evaluation of `check`, which the kernel does not reduce. `docs/certificate_format.md` describes
this trust base in detail.

`Laszlo.laszloSharp` proves that the constant `3/2` cannot be lowered for any `n ≥ 2`.

## Reproducing the verification

### 0. Check the downloaded files

Clone this repository, or download and extract its source archive, then run:

```
python python/verify_release.py
```

`SHA256SUMS` identifies all distributed files except itself. This checks download integrity;
the mathematical verification is performed by the commands below. The repository preserves
file bytes on checkout, including on Windows. The compressed data are stored directly in Git;
Git LFS is not required.

### 1. Decompress the certificate

```
python python/decompress_certificate.py
```

Alternatively, run `xz -dk certificate/*.xz`.

### 2. Lean (kernel-checked theorem and compiled checker)

Requirements: [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.37.0-rc1`
is pinned in `lean/lean-toolchain`, and Mathlib `v4.37.0-rc1` is pinned in
`lean/lake-manifest.json`.

```
cd lean
lake exe cache get                      # download the compiled Mathlib
lake build                              # builds and kernel-checks the library
lake env lean Laszlo/Proof/Axioms.lean  # prints the axioms of the main theorems
lake build laszlo_check
.lake/build/bin/laszlo_check ../certificate
```

The last command prints `ACCEPTED` and exits with code 0. The reference run (`logs/checker_verdict.log`)
took 1147 s on one core and had a peak working set of 0.96 GB. The option `--stages` prints
per-stage diagnostics (`logs/checker_stages.log`). Building the executable compiles parts of
Mathlib to C, which takes some time on the first build. If memory is limited, avoid running
several `lean` processes in parallel.

### 3. Independent Python verifier

Requirements: Python 3.11, numpy, python-flint (reference versions 2.4.6 and 0.9.0).

```
python python/standalone_verify.py certificate rep     # representations (exact)
python python/standalone_verify.py certificate pd      # positive definiteness (exact)
python python/standalone_verify.py certificate exact   # coefficient identity on all 31,390 orbits (CRT, exact)
python python/standalone_verify.py certificate modp 10 # identity at a random point mod p, n = 10
```

This verifier does not use the Lean code or its diagram keys; it uses its own normal form for
trace monomials. Reference outputs are in `logs/python_standalone_*.log`.

## Layout of the Lean project

| module | content |
|---|---|
| `Statement`, `Sharp` | the statement and the sharpness example |
| `Diagram`, `DiagramLemmas` | contraction diagrams, gluing, invariance under the symmetry group |
| `Positivity`, `PSD`, `Criterion` | block positivity, the PSD witness lemma, and the criterion `laszlo_of_blocks` |
| `Checker/*` | certificate data, parser, canonical keys, and the checker `check` |
| `Proof/*` | the specification of every checker component and the final theorem |
| `Main/Check.lean` | the executable `laszlo_check` |

## License

The code and data in this repository are released under the MIT License (see `LICENSE`).
Mathlib, which the Lean project downloads as a dependency, is distributed under its own
Apache-2.0 license.
