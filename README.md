# Erdős #1044 · The fixed cubic case

**GreatL** (GitHub [@itzGreatL](https://github.com/itzGreatL))

Among monic complex cubics whose roots lie in the closed unit disk, \(z^3-1\)
minimizes the maximum boundary length of a connected component of
\(\{z: |f(z)|<1\}\). Length means one-dimensional Hausdorff measure.

- [Proof manuscript (Chinese)](Cubic1044.md)
- [Lean formalization](Cubic1044Core.lean), with the theorem `Cubic1044.fixed_degree_three`

The Lean theorem uses the definitions from Formal Conjectures. Quanyu Tang's
note proves the unrestricted-degree result and includes an incomplete cubic
argument in the appendix. See the manuscript for attribution and the proof of
the cubic result. [Tang's note](https://github.com/QuanyuTang/erdos-problem-1044)

## Reproduce the Lean check

With Elan installed, run these commands from the root of this repository.
The pinned Formal Conjectures checkout specifies Lean 4.33.1 and locks Mathlib
to `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjectures/ErdosProblems/1044.lean
lake env lean ../Cubic1044Core.lean
```

The final axiom audit prints

```text
'Cubic1044.fixed_degree_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```
