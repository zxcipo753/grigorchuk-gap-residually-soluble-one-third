# A cubic counting radius for soluble chief factors

Peiwei Wu and Qian Peng  
December 28, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Result

Let $G$ be a finitely generated group with word growth $\gamma$.
Under $\log\gamma(n)\le Cn^{1/3}$, Theorem 1 gives a basis of length
$O_C(r^2)$ in each self-centralizing minimal normal subgroup of rank
$r$ in a finite soluble quotient. Its binary products give at least
$2^r$ elements at radius $O_C(r^3)$.

Theorem 2 proves virtual nilpotence under $\log\gamma(n)=o(n^{1/3})$
for residually soluble groups, and more generally for groups in which
every finitely generated perfect normal subgroup is finite. The lower
bound from unbounded ranks holds along a sequence of radii. The
square-root gap is outside the scope of this argument.

[Read the preprint](main.pdf) or open the [self-contained LaTeX source](main.tex).
Sections 2–8 prove the finite estimate. Section 9 passes to infinite
groups. Section 10 treats the separate radius-four criterion for
cubes. Section 11 explains the count and the verification.

## Reproduce the finite checks

Run the following command from this directory with Python 3.8 or later.
The [verifier](verify.py) uses the standard library and builds its data
in memory. It needs no network connection or input files.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

A successful run ends with `PASS` and exits with status 0. A failed
check raises an exception. Selected results are listed below.

| Calculation | Expected result |
| --- | ---: |
| Subgroups in the signed four-point action with even top | 351 |
| Ordered three-cycle pairs with different fixed points | 48 |
| Normalized assignments in the full fourth-power test | 15,552 |
| Assignments meeting the square and fourth-power conditions | 7,776 |
| Successful nine-point cycle searches | 288 of 288 |
| Translation-invariant binary subspaces on nine points | 32 |
| Exact comparisons in the transition calculation | 2,004 |
| Signed words of length at most three in the algebra example | 585 |

The program also reconstructs the subgroup lattices and normal
inclusions in Section 11, counts two-coordinate pullbacks by quotient
type, and checks the dimension recurrence through 128. Its cycle
search checks the existence conclusion of Lemma 6.1. The matrix
argument in that lemma gives a direct construction. The transition
calculation uses a common estimate for eight or more binary levels.

These are finite checks. The transport and module arguments, the
induction for arbitrary tree depth and dimension, the collection
argument, and the use of classical growth theorems are justified
in the paper.

## Build and check the files

The bibliography is included in the source. With Tectonic installed, run

```sh
tectonic main.tex
```

To check the original files, run the checksum command before rebuilding
the PDF. A fresh PDF can have different creation metadata.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The manifest covers the source, PDF, verifier, this guide and the
citation metadata. It excludes the deposit metadata and the manifest
itself.

## Citation

Peiwei Wu and Qian Peng. *A cubic counting radius for soluble chief
factors*. Preprint, December 28, 2026. The [citation file](CITATION.cff)
specifies the preprint as the preferred citation for the verification
software.

## Lean 4 Stage-1 formalization archive (`v1.0.1`)

The archive `grigorchuk-gap-one-third-lean4-v101.tar.gz` accompanies this release with a Stage-1 Lean 4 formalization of the finite-group budget, cubic-radius, Frattini, and separation algebraic core (checked independently under `lake --wfail build`, `lean4checker`, and `nanoda_bin` using only standard axioms `propext`, `Classical.choice`, `Quot.sound`; global asymptotic growth and group-theoretic arguments remain in the manuscript). Full scope boundaries are documented in `LEAN_BUNDLE/SCOPE.md`.
