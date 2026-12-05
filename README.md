# sheaf-lean

Lean 4 proofs about consistency on finite graphs and finite topological spaces. Checked against mathlib.

I use sheaf cohomology to measure whether a group of AI agents agree with each other. These files
prove the mathematical facts that measurement rests on.

## What is proved

| File | Statement |
|---|---|
| `SheafLean/Ranking.lean` | A consistent ranking of a finite set exists exactly when the comparison relation has no directed cycle. |
| `SheafLean/CycleCertificate.lean` | Every coboundary sums to zero around a closed chain. So a directed cycle is a certificate that the comparison data is a nonzero class in H¹. |
| `SheafLean/Laplacian.lean` | For the weighted graph Laplacian `L = δᵀWδ`: `xᵀLx` equals the Dirichlet energy, the energy is bounded when the positions are, `ker L = ker δ = H⁰` when weights are positive, and the uniqueness half of the Hodge splitting. |
| `SheafLean/FiniteSpaces.lean` | Every open cover of the minimal open set around a point contains that set. Lemma 5.1 of my paper *Topology and Sheaf Cohomology in Finite Topological Spaces*. The formal proof showed the lemma needs no finiteness. |

Each file starts with a comment that states the setting and lists its theorems.

## One thing the formal work found

The usual slogan is "H¹ = 0 exactly when the graph has no cycle". That is loose. Take the triangle
u→v, v→x, u→x with every comparison stating a margin of 1. It has no cycle, yet the data is not a
coboundary, because `f x - f u` would have to equal both 1 and 2. The correct pair of statements is:

- a directed cycle gives a nonzero class in H¹ (`CycleCertificate.lean`);
- no directed cycle gives a ranking with strict inequalities (`Ranking.lean`).

## What is left out

- Eigenvalues of the Laplacian (the spectral gap).
- `dim ker L` equals the number of connected components. The kernel is proved to be the locally constant functions; the count is not done.
- The existence half of the Hodge splitting.

## Build

You need [elan](https://github.com/leanprover/elan). The first run downloads the mathlib cache (a few GB).

    lake exe cache get
    lake build

The build prints the axioms each main theorem depends on. They are Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and no added axiom.

`lean-toolchain` and `lake-manifest.json` pin Lean 4.35.0-rc2 and the matching mathlib revision.

## Author

Jack Widman, PhD. Apache-2.0.
