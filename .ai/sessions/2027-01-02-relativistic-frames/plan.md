# Relativistic quantum reference frames · plan

2 Jan 2027 · for issue #74 · all eight files compile without `sorry`; the pull request waits for Tony's review

A laboratory C sees the particles A and B. The proofs say what A sees in its own rest frame when A is in a superposition of velocities. Folder `PhyslibQuantumMechanics/ReferenceFrames/`.

## Part 1 · motion along one line

The state of a particle of mass `m` is square-integrable for the invariant measure `dp/E`. With `p = m c sinh η` this is `dη`, and boosts are shifts of `η`. So A sees B at the rapidity `η_B − η_A` and the laboratory at `−η_A`, which is `frameChange` for the group of rapidities.

1. `MassShell`: energy, momentum and rapidity, the invariant measure, and the link to the boosts of Physlib.
2. `RapidityFrame`: the unitary in momenta, three frames in a row, mutual time dilation, entanglement that depends on the frame, and the limit `c → ∞`.

## Part 2 · space and spin

Boosts in different directions don't commute: two of them make a boost and a turn.

3. `GroupFrame`: the change of frame for any group with an invariant measure, without commutativity. This is the case in which A carries three axes as well as a velocity.
4. `WignerRotation`: `W(Λ, u) = L(Λu)⁻¹ Λ L(u)` is a rotation, composes as a cocycle and is the identity for parallel boosts. For perpendicular boosts the angle has `cos θ = (γ₁ + γ₂)/(1 + γ₁γ₂)`.
5. `VelocitySpace`: `dᵈp/√(1 + p²)` is invariant. The proof uses the region `0 < x·x ≤ 1` of spacetime, whose volume a Lorentz transformation keeps.
6. `VelocityFrame`: the unitary to the rest frame of A in space. Three changes in a row give a Wigner rotation of all velocities and not the identity, because a velocity fixes a frame only up to a turn.
7. `SpinBoost`: the boosts of `SL(2, ℂ)` that cover `generalizedBoost`, and the Wigner rotation in `SU(2)`.
8. `SpinFrame`: the same unitary with the spin ½ of B. A fixed spin state for the laboratory is never one for A.

Left for later: the spin of A and its spin operator (equation 4 of arXiv:1811.08228), frames that carry a position as well as a velocity (the Poincaré group), interactions, time evolution, particles without mass, and how much the spin is entangled.

## What is assumed

- That A sees the others by this rule is the definition of the frame, from arXiv:1811.08228 (equation 2) and arXiv:2212.14081. It isn't derived.
- Masses are positive. There is no interaction and no time evolution, and the frame is fixed by the velocity of A and not by its position.

## Why this library

The proofs need `frameChange` from here and the Lorentz boosts from Physlib, which this library already pins. physlib_Relativity depends on neither this library nor on quantum states, so putting them there would add a dependency between the two. The fields of issues #68 to #72 don't change frames, so nothing is proved twice; the energy `√((pc)² + (mc²)²)` is shared with #71.
