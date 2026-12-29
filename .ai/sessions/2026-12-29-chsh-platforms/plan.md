# CHSH across physical platforms

[Roadmap #51](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/51)
· [Trial and locality assumptions in #43](https://github.com/TonyXTYan/physlib_QuantumMechanics/issues/43)

29 December 2026 · Proposed proof plan for batch 1. The equations below
are targets for the implementation.

## Shared calculation

For each setting pair x,y derive the four probabilities for outcomes
s,t ∈ {−1,+1}. In the ideal two-qubit case let r and q be the local
Bloch vectors, T the Pauli correlation tensor and a,b the selected axes.
Use the following identity as the first interface between proofs.

    P(s,t | x,y) = (1 + s a·r + t b·q + st aᵀTb) / 4

Prove normalisation, positivity and the two marginals from the density
matrix. Summing against st then gives E(x,y) = aᵀTb. Use the ordering
00, 01, 10, 11 with the minus sign on 11. Compare complete tables
after an explicit change of outcome labels or settings. Equal values
of S alone do not imply equal tables.

## Checks for the first implementations

| Case | Expected result |
| --- | --- |
| Maximally mixed pair | Each joint probability is 1/4 and T vanishes. |
| Product state 00 | Only Tzz is nonzero. The maximum absolute score is 2. |
| Singlet mixed with white noise, singlet weight v ∈ [0,1] | T = −vI. Strict violation for v > 1/√2, with equality to 2 at the boundary. |
| Spin singlet | Alice uses Z,X and Bob uses (Z ± X)/√2 in that order. The signed score is −2√2. |
| Polarisation singlet | Alice uses 0, π/4 and Bob uses π/8, −π/8. Doubling the analyser angles gives the spin table. |
| Circuit preparing Φ⁺ | The same real spin axes give +2√2. For uniform inputs the game win probability is (2 + √2)/4. |

For the optimal axes proof, handle a vanishing second singular value
before normalising any vector. Check the fully degenerate case separately.
The optimisation ranges over unit Bloch axes for non-degenerate projective
measurements. A restricted analyser may attain a smaller maximum.

## From ideal results to records

Keep the preparation, analyser and local readout separate. For a Ramsey
or Bragg pulse derive the phase sign from its matrix and the chosen port
labels. Compare with the existing momentum result in
[BellPulses](../../../PhyslibQuantumMechanics/Nonlocality/BellPulses.lean).

For each device give a local rule for missed detections, leakage and
multiple clicks before evaluating the recorded score. Keep every live
herald. State any extra hypotheses used to factor the readout channels.
A single processor can reproduce the target probabilities. A claim of
spacelike separation needs independent timing and geometry evidence.
