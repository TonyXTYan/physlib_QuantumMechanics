# Relativistic quantum reference frames · plan

2 Jan 2027 · for issue #74 · part 1 and `GroupFrame` are drafted, not compiled yet

A laboratory C sees the particles A and B. The proofs say what A sees in its own rest frame when A is in a superposition of velocities. Folder `PhyslibQuantumMechanics/ReferenceFrames/`.

## Part 1 · motion along one line

The state of a particle of mass `m` is square-integrable for the invariant measure `dp/E`. With `p = m c sinh η` this is `dη`, and boosts are shifts of `η`. So A sees B at the rapidity `η_B − η_A` and the laboratory at `−η_A`, which is `frameChange` for the group of rapidities.

1. `MassShell`: energy, momentum and rapidity, the invariant measure, and the link to the boosts of Physlib.
2. `RapidityFrame`: the unitary in momenta, three frames in a row, mutual time dilation, entanglement that depends on the frame, and the limit `c → ∞`.

## Part 2 · space and spin

Boosts in different directions don't commute: two of them make a boost and a turn.

3. `GroupFrame`: the change of frame for any group with an invariant measure, without commutativity. This is the case in which A carries three axes as well as a velocity.
4. `MassShellSpace`: the invariant measure `d³p/E` in space and its invariance under Lorentz transformations, then the unitary to the rest frame of A with Physlib's `generalizedBoost`.
5. `WignerRotation`: `W(Λ, u) = L(Λu)⁻¹ Λ L(u)` is a rotation, composes as a cocycle and is the identity for parallel boosts. An example with perpendicular boosts where it isn't.
6. `SpinFrame`: spin ½ through `SL(2, ℂ)`. A sees the spin of B turned by an angle that depends on the momentum of A, so spin and momentum become entangled.

## What is assumed

- That A sees the others by this rule is the definition of the frame, from arXiv:1811.08228 (equation 2) and arXiv:2212.14081. It isn't derived.
- Masses are positive. There is no interaction and no time evolution, and the frame is fixed by the velocity of A and not by its position.

## Why this library

The proofs need `frameChange` from here and the Lorentz boosts from Physlib, which this library already pins. physlib_Relativity depends on neither this library nor on quantum states, so putting them there would add a dependency between the two. The fields of issues #68 to #72 don't change frames, so nothing is proved twice; the energy `√((pc)² + (mc²)²)` is shared with #71.
