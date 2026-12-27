# PhyslibQuantumMechanics: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
1354 theorems and 320 definitions (with structures and instances) in
66 files.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i boost docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn "Real.sqrt" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**

`AtomicPhysics/`

- [Calibration errors in a driven two-level atom](PhyslibQuantumMechanics/AtomicPhysics/Calibration.md): `PhyslibQuantumMechanics.AtomicPhysics.Calibration`, 4 theorems, 1 definition
- [From spontaneous emission to the optical Bloch equations](PhyslibQuantumMechanics/AtomicPhysics/DrivenAtom.md): `PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom`, 21 theorems, 12 definitions
- [Relaxation of a driven two-level atom](PhyslibQuantumMechanics/AtomicPhysics/OpticalBloch.md): `PhyslibQuantumMechanics.AtomicPhysics.OpticalBloch`, 10 theorems, 7 definitions
- [Rabi flopping as the zero-linewidth limit](PhyslibQuantumMechanics/AtomicPhysics/RabiLimit.md): `PhyslibQuantumMechanics.AtomicPhysics.RabiLimit`, 2 theorems, 0 definitions
- [A driven transition with shelving and repumping](PhyslibQuantumMechanics/AtomicPhysics/Shelving.md): `PhyslibQuantumMechanics.AtomicPhysics.Shelving`, 8 theorems, 5 definitions
- [The driven block of a shelved atom](PhyslibQuantumMechanics/AtomicPhysics/ShelvingBlocks.md): `PhyslibQuantumMechanics.AtomicPhysics.ShelvingBlocks`, 6 theorems, 2 definitions
- [Matching the brightness of a shelved emitter](PhyslibQuantumMechanics/AtomicPhysics/ShelvingRates.md): `PhyslibQuantumMechanics.AtomicPhysics.ShelvingRates`, 6 theorems, 2 definitions
- [Accuracy of a single exponential for shelving](PhyslibQuantumMechanics/AtomicPhysics/ShelvingRelaxation.md): `PhyslibQuantumMechanics.AtomicPhysics.ShelvingRelaxation`, 4 theorems, 0 definitions
- [Stationary population and bright rate with shelving](PhyslibQuantumMechanics/AtomicPhysics/ShelvingState.md): `PhyslibQuantumMechanics.AtomicPhysics.ShelvingState`, 9 theorems, 2 definitions
- [Persistence of the dark state](PhyslibQuantumMechanics/AtomicPhysics/ShelvingSurvival.md): `PhyslibQuantumMechanics.AtomicPhysics.ShelvingSurvival`, 4 theorems, 0 definitions
- [Integrated brightness during shelving](PhyslibQuantumMechanics/AtomicPhysics/ShelvingTransient.md): `PhyslibQuantumMechanics.AtomicPhysics.ShelvingTransient`, 7 theorems, 2 definitions
- [The transient in the integrated decay rate](PhyslibQuantumMechanics/AtomicPhysics/Transient.md): `PhyslibQuantumMechanics.AtomicPhysics.Transient`, 7 theorems, 2 definitions

`Dynamics/`

- [Bragg diffraction: from the optical lattice to two momentum states, with an error bound](PhyslibQuantumMechanics/Dynamics/BraggLadder.md): `PhyslibQuantumMechanics.Dynamics.BraggLadder`, 33 theorems, 10 definitions
- [A two-level Bragg pulse is a beam splitter with a controllable phase](PhyslibQuantumMechanics/Dynamics/BraggPulse.md): `PhyslibQuantumMechanics.Dynamics.BraggPulse`, 30 theorems, 7 definitions
- [Energy spread and the speed of change](PhyslibQuantumMechanics/Dynamics/EnergyTime.md): `PhyslibQuantumMechanics.Dynamics.EnergyTime`, 29 theorems, 4 definitions
- [Where the light potential comes from: an atom with an excited state](PhyslibQuantumMechanics/Dynamics/ExcitedState.md): `PhyslibQuantumMechanics.Dynamics.ExcitedState`, 12 theorems, 1 definition
- [A Bragg pulse from the light, the excited state and every momentum of the atom](PhyslibQuantumMechanics/Dynamics/LightLadder.md): `PhyslibQuantumMechanics.Dynamics.LightLadder`, 20 theorems, 5 definitions
- [The finite-dimensional Lindblad equation](PhyslibQuantumMechanics/Dynamics/Lindblad.md): `PhyslibQuantumMechanics.Dynamics.Lindblad`, 12 theorems, 2 definitions
- [Stability of open quantum dynamics](PhyslibQuantumMechanics/Dynamics/LindbladBounds.md): `PhyslibQuantumMechanics.Dynamics.LindbladBounds`, 6 theorems, 0 definitions
- [A quantum channel for every forward time](PhyslibQuantumMechanics/Dynamics/LindbladChannel.md): `PhyslibQuantumMechanics.Dynamics.LindbladChannel`, 5 theorems, 2 definitions
- [Sensitivity to the Hamiltonian and jumps](PhyslibQuantumMechanics/Dynamics/LindbladPerturbation.md): `PhyslibQuantumMechanics.Dynamics.LindbladPerturbation`, 6 theorems, 1 definition
- [What a detuning does to a Bragg pulse of any shape](PhyslibQuantumMechanics/Dynamics/PulseSensitivity.md): `PhyslibQuantumMechanics.Dynamics.PulseSensitivity`, 64 theorems, 14 definitions
- [Rabi oscillations of a two-level system](PhyslibQuantumMechanics/Dynamics/Rabi.md): `PhyslibQuantumMechanics.Dynamics.Rabi`, 5 theorems, 5 definitions
- [A Bragg pulse of any shape](PhyslibQuantumMechanics/Dynamics/ShapedPulse.md): `PhyslibQuantumMechanics.Dynamics.ShapedPulse`, 37 theorems, 12 definitions
- [Spin precession and the rotating frame](PhyslibQuantumMechanics/Dynamics/SpinPrecession.md): `PhyslibQuantumMechanics.Dynamics.SpinPrecession`, 24 theorems, 5 definitions
- [A linear equation of motion whose generator changes in time](PhyslibQuantumMechanics/Dynamics/TimeDependent.md): `PhyslibQuantumMechanics.Dynamics.TimeDependent`, 3 theorems, 0 definitions
- [Time evolution for a bounded Hamiltonian](PhyslibQuantumMechanics/Dynamics/TimeEvolution.md): `PhyslibQuantumMechanics.Dynamics.TimeEvolution`, 23 theorems, 4 definitions
- [The two-photon coupling of a Bragg pulse from two laser beams and an excited state](PhyslibQuantumMechanics/Dynamics/TwoBeams.md): `PhyslibQuantumMechanics.Dynamics.TwoBeams`, 13 theorems, 6 definitions

`Foundations/`

- [Early quantum theory: spectra, Compton shift, matter waves, the falling orbit](PhyslibQuantumMechanics/Foundations/EarlyQuantum.md): `PhyslibQuantumMechanics.Foundations.EarlyQuantum`, 18 theorems, 1 definition

`ManyParticles/`

- [Boson bunching and fermion antibunching to every order](PhyslibQuantumMechanics/ManyParticles/Bunching.md): `PhyslibQuantumMechanics.ManyParticles.Bunching`, 15 theorems, 3 definitions
- [Correlation functions of thermal and paired states](PhyslibQuantumMechanics/ManyParticles/Correlations.md): `PhyslibQuantumMechanics.ManyParticles.Correlations`, 55 theorems, 19 definitions
- [Fock space for bosons and fermions](PhyslibQuantumMechanics/ManyParticles/FockSpace.md): `PhyslibQuantumMechanics.ManyParticles.FockSpace`, 28 theorems, 18 definitions
- [Sums over oscillator levels as Gaussian clusters](PhyslibQuantumMechanics/ManyParticles/GaussianClusters.md): `PhyslibQuantumMechanics.ManyParticles.GaussianClusters`, 13 theorems, 4 definitions
- [Thermal and paired states of many modes](PhyslibQuantumMechanics/ManyParticles/GaussianStates.md): `PhyslibQuantumMechanics.ManyParticles.GaussianStates`, 30 theorems, 4 definitions
- [Boson and fermion modes](PhyslibQuantumMechanics/ManyParticles/Modes.md): `PhyslibQuantumMechanics.ManyParticles.Modes`, 44 theorems, 5 definitions
- [Paired states of bosons and fermions](PhyslibQuantumMechanics/ManyParticles/PairedState.md): `PhyslibQuantumMechanics.ManyParticles.PairedState`, 40 theorems, 12 definitions
- [The thermal state of free bosons and fermions](PhyslibQuantumMechanics/ManyParticles/ThermalState.md): `PhyslibQuantumMechanics.ManyParticles.ThermalState`, 44 theorems, 13 definitions
- [Two identical particles](PhyslibQuantumMechanics/ManyParticles/TwoIdentical.md): `PhyslibQuantumMechanics.ManyParticles.TwoIdentical`, 9 theorems, 2 definitions
- [Wick's theorem for thermal and paired states](PhyslibQuantumMechanics/ManyParticles/Wick.md): `PhyslibQuantumMechanics.ManyParticles.Wick`, 24 theorems, 2 definitions

`Nonlocality/`

- [A Bell test with momentum-entangled atoms and Bragg pulses](PhyslibQuantumMechanics/Nonlocality/BellPulses.md): `PhyslibQuantumMechanics.Nonlocality.BellPulses`, 25 theorems, 10 definitions
- [The CHSH inequality and Tsirelson's bound](PhyslibQuantumMechanics/Nonlocality/CHSH.md): `PhyslibQuantumMechanics.Nonlocality.CHSH`, 18 theorems, 10 definitions
- [The CHSH value of any state from its pair amplitudes](PhyslibQuantumMechanics/Nonlocality/PairAmplitudes.md): `PhyslibQuantumMechanics.Nonlocality.PairAmplitudes`, 13 theorems, 5 definitions

`OneDimension/`

- [Bound states of the finite square well](PhyslibQuantumMechanics/OneDimension/FiniteWell.md): `PhyslibQuantumMechanics.OneDimension.FiniteWell`, 21 theorems, 1 definition
- [The free Gaussian packet](PhyslibQuantumMechanics/OneDimension/GaussianPacket.md): `PhyslibQuantumMechanics.OneDimension.GaussianPacket`, 25 theorems, 6 definitions
- [The one-dimensional infinite square well](PhyslibQuantumMechanics/OneDimension/InfiniteSquareWell.md): `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWell`, 10 theorems, 3 definitions
- [Every state of the infinite square well is a sum of its levels](PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellCompleteness.md): `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellCompleteness`, 16 theorems, 3 definitions
- [Superpositions of levels in the infinite square well: beats and revivals](PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellDynamics.md): `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellDynamics`, 20 theorems, 4 definitions
- [Expanding shapes in the levels of the infinite square well](PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellExpansions.md): `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellExpansions`, 26 theorems, 4 definitions
- [Position and momentum in the infinite square well](PhyslibQuantumMechanics/OneDimension/InfiniteSquareWellMatrixElements.md): `PhyslibQuantumMechanics.OneDimension.InfiniteSquareWellMatrixElements`, 46 theorems, 4 definitions
- [Mehler's formula: the harmonic oscillator in thermal equilibrium](PhyslibQuantumMechanics/OneDimension/MehlerKernel.md): `PhyslibQuantumMechanics.OneDimension.MehlerKernel`, 20 theorems, 3 definitions
- [Averages and matrix elements of the harmonic oscillator](PhyslibQuantumMechanics/OneDimension/OscillatorLevels.md): `PhyslibQuantumMechanics.OneDimension.OscillatorLevels`, 32 theorems, 5 definitions
- [Harmonic oscillator: no other levels, moving packets, sudden changes](PhyslibQuantumMechanics/OneDimension/OscillatorPackets.md): `PhyslibQuantumMechanics.OneDimension.OscillatorPackets`, 31 theorems, 2 definitions
- [Plane waves](PhyslibQuantumMechanics/OneDimension/PlaneWaves.md): `PhyslibQuantumMechanics.OneDimension.PlaneWaves`, 14 theorems, 4 definitions
- [Flow of probability, and Ehrenfest's theorem for wave functions](PhyslibQuantumMechanics/OneDimension/ProbabilityFlow.md): `PhyslibQuantumMechanics.OneDimension.ProbabilityFlow`, 27 theorems, 10 definitions
- [Scattering from a step, a slab and a barrier](PhyslibQuantumMechanics/OneDimension/Scattering.md): `PhyslibQuantumMechanics.OneDimension.Scattering`, 24 theorems, 4 definitions
- [Means and spreads of simple shapes](PhyslibQuantumMechanics/OneDimension/SimpleShapes.md): `PhyslibQuantumMechanics.OneDimension.SimpleShapes`, 22 theorems, 0 definitions
- [Spectra of simple waves](PhyslibQuantumMechanics/OneDimension/Spectrum.md): `PhyslibQuantumMechanics.OneDimension.Spectrum`, 17 theorems, 2 definitions
- [The time-independent Schrödinger equation on a line](PhyslibQuantumMechanics/OneDimension/StationaryEquation.md): `PhyslibQuantumMechanics.OneDimension.StationaryEquation`, 29 theorems, 3 definitions
- [Uncertainty relations for wave functions on the line](PhyslibQuantumMechanics/OneDimension/Uncertainty.md): `PhyslibQuantumMechanics.OneDimension.Uncertainty`, 12 theorems, 1 definition

`Operators/`

- [Angular momentum from its commutators](PhyslibQuantumMechanics/Operators/AngularMomentum.md): `PhyslibQuantumMechanics.Operators.AngularMomentum`, 26 theorems, 4 definitions
- [Commutators and shared eigenstates](PhyslibQuantumMechanics/Operators/Commutators.md): `PhyslibQuantumMechanics.Operators.Commutators`, 12 theorems, 3 definitions

`States/`

- [Superpositions of energy eigenstates](PhyslibQuantumMechanics/States/EnergyExpansion.md): `PhyslibQuantumMechanics.States.EnergyExpansion`, 30 theorems, 2 definitions
- [Spin one half: measurement along any axis](PhyslibQuantumMechanics/States/SpinHalf.md): `PhyslibQuantumMechanics.States.SpinHalf`, 45 theorems, 11 definitions
- [Two-level Hamiltonians](PhyslibQuantumMechanics/States/TwoLevel.md): `PhyslibQuantumMechanics.States.TwoLevel`, 16 theorems, 2 definitions

`ThreeDimensions/`

- [Radial averages in hydrogen](PhyslibQuantumMechanics/ThreeDimensions/HydrogenRadial.md): `PhyslibQuantumMechanics.ThreeDimensions.HydrogenRadial`, 22 theorems, 1 definition
- [Orbital angular momentum and the first spherical harmonics](PhyslibQuantumMechanics/ThreeDimensions/OrbitalAngularMomentum.md): `PhyslibQuantumMechanics.ThreeDimensions.OrbitalAngularMomentum`, 25 theorems, 17 definitions
