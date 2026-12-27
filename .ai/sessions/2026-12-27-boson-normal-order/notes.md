# Boson normal ordering

27 Dec 2026. Awaiting review.

The existing Wick results evaluate means in special states. The new identities apply to
operators before taking a mean. The proofs use the binomial and Stirling recurrences in Mathlib,
the commutator of a finite superposition in `Bunching` and `Fock.ccr`.

The full build passed. Local Lean examples checked `x²y³`, `(yx)²`, `N³`, and the Fock vacuum
after three creations followed by three or four annihilations. These give six times the
vacuum and zero respectively.

`checked 1974 declarations; standard axioms only: true`
