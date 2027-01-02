# Quantum reference frames · plan

2 Jan 2027 · for issue #66 · all five files compile without `sorry`; the pull request waits for Tony's review

Conventions: the laboratory C sees A and B at `(a, b)`. From A, particle B is at `b − a` and the laboratory at `−a`. So `(Sψ)(b, c) = ψ(−c, b − c)`, as in equations 1 and 2 of Giacomini, Castro-Ruiz and Brukner (arXiv:1712.07207).

Files, all in `PhyslibQuantumMechanics/ReferenceFrames/`:

1. `FrameChange`: the unitary on `L²(G × G)` for a commutative group `G` with an invariant measure, its cube, and what it does to distributions of positions.
2. `Momentum`: Schwartz functions on `E × E`, positions, momenta and agreement with `FrameChange`.
3. `RelationalHamiltonian`: pair potentials, a laboratory of finite or infinite mass, and the Schrödinger equation.
4. `FrameEntanglement`: Gaussian states that are products in one frame and not in the other.
5. `EntanglementCoherence`: for a finite group, linear entropy plus coherence is the same in both frames (arXiv:2406.19448).

Left for later issues: existence of solutions that stay Schwartz functions, self-adjoint operators on their full domains, frames that move with a superposition of velocities, groups that do not commute, the perspective-neutral construction, spin and relativistic frames.

Related: `QMKitChecks/Frames.lean` in [QMKit](https://github.com/TonyXTYan/QMKit) has the change of frame on a ring of grid points, for that kit's algorithm.
