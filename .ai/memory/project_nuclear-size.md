# Nuclear charge radii from atomic spectra

Date: 2 January 2027. Status: all four files are proved in pull request #85, waiting for Tony's review. Milestone 2, issues #81 to #84.

One file each in `PhyslibQuantumMechanics/NuclearSize/`:

1. `ChargeCloud`: the lost attraction of a spherical charge, `(2π/3) n₀ ⟨r²⟩`, with error bounds (#81).
2. `LevelShift`: bounds on exact energies, hydrogen-like levels, several electrons (#82).
3. `IsotopeShift`: difference of two squared radii, hyperfine centroid, level repulsion (#83).
4. `RadiusFit`: generalised least squares and the floor set by a shared error (#84).

A nuclear charge is described by the distribution of its radius, a probability measure on `[0, ∞)`. Electron-structure and QED terms of a real spectrum are inputs, not results.
