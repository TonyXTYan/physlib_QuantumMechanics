# PhyslibQuantumMechanics: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
3647 theorems and 1211 definitions (with structures and instances) in
258 files.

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
- [Polarisation and branching between two Zeeman doublets](PhyslibQuantumMechanics/AtomicPhysics/Zeeman.md): `PhyslibQuantumMechanics.AtomicPhysics.Zeeman`, 18 theorems, 12 definitions
- [Exact shelving dynamics inside a four-level Zeeman atom](PhyslibQuantumMechanics/AtomicPhysics/ZeemanDynamics.md): `PhyslibQuantumMechanics.AtomicPhysics.ZeemanDynamics`, 8 theorems, 5 definitions

`Dynamics/`

- [A third particle that leaves a pair behind](PhyslibQuantumMechanics/Dynamics/AtomAndPair.md): `PhyslibQuantumMechanics.Dynamics.AtomAndPair`, 32 theorems, 9 definitions
- [Bragg diffraction: from the optical lattice to two momentum states, with an error bound](PhyslibQuantumMechanics/Dynamics/BraggLadder.md): `PhyslibQuantumMechanics.Dynamics.BraggLadder`, 33 theorems, 10 definitions
- [A two-outcome measurement on the whole Bragg ladder](PhyslibQuantumMechanics/Dynamics/BraggObservation.md): `PhyslibQuantumMechanics.Dynamics.BraggObservation`, 17 theorems, 9 definitions
- [Changing the drive phase on the infinite Bragg ladder](PhyslibQuantumMechanics/Dynamics/BraggPhase.md): `PhyslibQuantumMechanics.Dynamics.BraggPhase`, 5 theorems, 2 definitions
- [A two-level Bragg pulse is a beam splitter with a controllable phase](PhyslibQuantumMechanics/Dynamics/BraggPulse.md): `PhyslibQuantumMechanics.Dynamics.BraggPulse`, 30 theorems, 7 definitions
- [A Bragg splitter with errors in strength, phase and detuning](PhyslibQuantumMechanics/Dynamics/BraggSplitter.md): `PhyslibQuantumMechanics.Dynamics.BraggSplitter`, 8 theorems, 0 definitions
- [Interference between free modes in the Dyson remainder](PhyslibQuantumMechanics/Dynamics/CoherentRemainder.md): `PhyslibQuantumMechanics.Dynamics.CoherentRemainder`, 6 theorems, 0 definitions
- [A point contact as the limit of contacts with a cut-off](PhyslibQuantumMechanics/Dynamics/ContactCutoff.md): `PhyslibQuantumMechanics.Dynamics.ContactCutoff`, 15 theorems, 4 definitions
- [Two atoms that act on each other only where they touch](PhyslibQuantumMechanics/Dynamics/ContactForce.md): `PhyslibQuantumMechanics.Dynamics.ContactForce`, 23 theorems, 4 definitions
- [Sums over all momenta for a point contact in three dimensions](PhyslibQuantumMechanics/Dynamics/ContactIntegrals.md): `PhyslibQuantumMechanics.Dynamics.ContactIntegrals`, 15 theorems, 2 definitions
- [A motion that happens in many copies of a space at once](PhyslibQuantumMechanics/Dynamics/Copies.md): `PhyslibQuantumMechanics.Dynamics.Copies`, 32 theorems, 6 definitions
- [Choosing a momentum cutoff before the pulse](PhyslibQuantumMechanics/Dynamics/CutoffConvergence.md): `PhyslibQuantumMechanics.Dynamics.CutoffConvergence`, 4 theorems, 0 definitions
- [The Dyson series for a time-dependent Hamiltonian](PhyslibQuantumMechanics/Dynamics/Dyson.md): `PhyslibQuantumMechanics.Dynamics.Dyson`, 18 theorems, 4 definitions
- [Time ordering for a linear ramp](PhyslibQuantumMechanics/Dynamics/DysonRamp.md): `PhyslibQuantumMechanics.Dynamics.DysonRamp`, 6 theorems, 3 definitions
- [A wave as a function of its direction and its energy](PhyslibQuantumMechanics/Dynamics/EnergyRays.md): `PhyslibQuantumMechanics.Dynamics.EnergyRays`, 20 theorems, 7 definitions
- [Energy spread and the speed of change](PhyslibQuantumMechanics/Dynamics/EnergyTime.md): `PhyslibQuantumMechanics.Dynamics.EnergyTime`, 29 theorems, 4 definitions
- [Where the light potential comes from: an atom with an excited state](PhyslibQuantumMechanics/Dynamics/ExcitedState.md): `PhyslibQuantumMechanics.Dynamics.ExcitedState`, 12 theorems, 1 definition
- [A bound for each place of the other particles is a bound for the whole](PhyslibQuantumMechanics/Dynamics/FibreBound.md): `PhyslibQuantumMechanics.Dynamics.FibreBound`, 13 theorems, 2 definitions
- [A discrete state coupled to a band of constant spectral weight](PhyslibQuantumMechanics/Dynamics/FlatBand.md): `PhyslibQuantumMechanics.Dynamics.FlatBand`, 14 theorems, 6 definitions
- [A discrete state at the centre and edge of a flat band](PhyslibQuantumMechanics/Dynamics/FlatBandBounds.md): `PhyslibQuantumMechanics.Dynamics.FlatBandBounds`, 7 theorems, 1 definition
- [Motions whose generators come close to each other](PhyslibQuantumMechanics/Dynamics/FlowLimit.md): `PhyslibQuantumMechanics.Dynamics.FlowLimit`, 3 theorems, 1 definition
- [Particles that fly apart freely after a collision](PhyslibQuantumMechanics/Dynamics/FreeFlight.md): `PhyslibQuantumMechanics.Dynamics.FreeFlight`, 31 theorems, 7 definitions
- [Free waves in space, and how fast they spread](PhyslibQuantumMechanics/Dynamics/FreeWaves.md): `PhyslibQuantumMechanics.Dynamics.FreeWaves`, 24 theorems, 6 definitions
- [The full motion of a collision, its bound states, and its mean over time](PhyslibQuantumMechanics/Dynamics/FullMotion.md): `PhyslibQuantumMechanics.Dynamics.FullMotion`, 37 theorems, 7 definitions
- [Fermi's golden rule for a continuum of final energies](PhyslibQuantumMechanics/Dynamics/GoldenRule.md): `PhyslibQuantumMechanics.Dynamics.GoldenRule`, 5 theorems, 1 definition
- [The golden rule at finite time and at a band edge](PhyslibQuantumMechanics/Dynamics/GoldenRuleBounds.md): `PhyslibQuantumMechanics.Dynamics.GoldenRuleBounds`, 11 theorems, 3 definitions
- [From a monochromatic electric field to the two driving phases of a Bragg pulse](PhyslibQuantumMechanics/Dynamics/HarmonicDrive.md): `PhyslibQuantumMechanics.Dynamics.HarmonicDrive`, 7 theorems, 8 definitions
- [Transition bounds for an incoming energy eigenstate](PhyslibQuantumMechanics/Dynamics/IncomingState.md): `PhyslibQuantumMechanics.Dynamics.IncomingState`, 5 theorems, 0 definitions
- [The kinetic energy of a free wave](PhyslibQuantumMechanics/Dynamics/KineticEnergy.md): `PhyslibQuantumMechanics.Dynamics.KineticEnergy`, 8 theorems, 2 definitions
- [Cutting off the Bragg ladder](PhyslibQuantumMechanics/Dynamics/LadderCutoff.md): `PhyslibQuantumMechanics.Dynamics.LadderCutoff`, 17 theorems, 6 definitions
- [Existence on the infinite Bragg ladder](PhyslibQuantumMechanics/Dynamics/LadderExistence.md): `PhyslibQuantumMechanics.Dynamics.LadderExistence`, 9 theorems, 1 definition
- [The size of the finite ladder generator](PhyslibQuantumMechanics/Dynamics/LadderGenerator.md): `PhyslibQuantumMechanics.Dynamics.LadderGenerator`, 2 theorems, 0 definitions
- [Fixed-point rounding after a Taylor step](PhyslibQuantumMechanics/Dynamics/LadderRounding.md): `PhyslibQuantumMechanics.Dynamics.LadderRounding`, 4 theorems, 3 definitions
- [Taylor time steps for a finite Bragg ladder](PhyslibQuantumMechanics/Dynamics/LadderTimeStep.md): `PhyslibQuantumMechanics.Dynamics.LadderTimeStep`, 3 theorems, 2 definitions
- [A Bragg pulse from the light, the excited state and every momentum of the atom](PhyslibQuantumMechanics/Dynamics/LightLadder.md): `PhyslibQuantumMechanics.Dynamics.LightLadder`, 20 theorems, 5 definitions
- [Existence and uniqueness for an atom on two infinite momentum ladders](PhyslibQuantumMechanics/Dynamics/LightLadderExistence.md): `PhyslibQuantumMechanics.Dynamics.LightLadderExistence`, 4 theorems, 0 definitions
- [The finite-dimensional Lindblad equation](PhyslibQuantumMechanics/Dynamics/Lindblad.md): `PhyslibQuantumMechanics.Dynamics.Lindblad`, 12 theorems, 2 definitions
- [Stability of open quantum dynamics](PhyslibQuantumMechanics/Dynamics/LindbladBounds.md): `PhyslibQuantumMechanics.Dynamics.LindbladBounds`, 6 theorems, 0 definitions
- [A quantum channel for every forward time](PhyslibQuantumMechanics/Dynamics/LindbladChannel.md): `PhyslibQuantumMechanics.Dynamics.LindbladChannel`, 6 theorems, 2 definitions
- [Sensitivity to the Hamiltonian and jumps](PhyslibQuantumMechanics/Dynamics/LindbladPerturbation.md): `PhyslibQuantumMechanics.Dynamics.LindbladPerturbation`, 6 theorems, 1 definition
- [Any number of particles with forces of any strength](PhyslibQuantumMechanics/Dynamics/ManyParticles.md): `PhyslibQuantumMechanics.Dynamics.ManyParticles`, 53 theorems, 19 definitions
- [Time integration of a square Bragg mirror pulse](PhyslibQuantumMechanics/Dynamics/MirrorIntegration.md): `PhyslibQuantumMechanics.Dynamics.MirrorIntegration`, 5 theorems, 3 definitions
- [A resolvent estimate for a finite family of modes](PhyslibQuantumMechanics/Dynamics/ModeResolvent.md): `PhyslibQuantumMechanics.Dynamics.ModeResolvent`, 3 theorems, 1 definition
- [Comparing two finite Bragg ladders](PhyslibQuantumMechanics/Dynamics/NestedCutoff.md): `PhyslibQuantumMechanics.Dynamics.NestedCutoff`, 2 theorems, 0 definitions
- [Cancellation in the first Dyson correction](PhyslibQuantumMechanics/Dynamics/OscillatoryRemainder.md): `PhyslibQuantumMechanics.Dynamics.OscillatoryRemainder`, 12 theorems, 2 definitions
- [Waves that move out and waves that move in](PhyslibQuantumMechanics/Dynamics/OutgoingWaves.md): `PhyslibQuantumMechanics.Dynamics.OutgoingWaves`, 69 theorems, 22 definitions
- [Two particles with a point contact, with their centre of mass](PhyslibQuantumMechanics/Dynamics/PairContact.md): `PhyslibQuantumMechanics.Dynamics.PairContact`, 24 theorems, 6 definitions
- [A force between two particles acts only on their relative position](PhyslibQuantumMechanics/Dynamics/PairForce.md): `PhyslibQuantumMechanics.Dynamics.PairForce`, 12 theorems, 4 definitions
- [The free motion of two particles is that of their centre of mass and of their relative position](PhyslibQuantumMechanics/Dynamics/PairMotion.md): `PhyslibQuantumMechanics.Dynamics.PairMotion`, 22 theorems, 12 definitions
- [Phase weights from a rate bound](PhyslibQuantumMechanics/Dynamics/PhaseAverage.md): `PhyslibQuantumMechanics.Dynamics.PhaseAverage`, 5 theorems, 0 definitions
- [Phase bounds from counts in energy windows](PhyslibQuantumMechanics/Dynamics/PhaseCounting.md): `PhyslibQuantumMechanics.Dynamics.PhaseCounting`, 2 theorems, 0 definitions
- [Differences of integrated phases](PhyslibQuantumMechanics/Dynamics/PhaseDifference.md): `PhyslibQuantumMechanics.Dynamics.PhaseDifference`, 2 theorems, 0 definitions
- [Interference between integrated phases](PhyslibQuantumMechanics/Dynamics/PhaseInterference.md): `PhyslibQuantumMechanics.Dynamics.PhaseInterference`, 7 theorems, 0 definitions
- [What a detuning does to a Bragg pulse of any shape](PhyslibQuantumMechanics/Dynamics/PulseSensitivity.md): `PhyslibQuantumMechanics.Dynamics.PulseSensitivity`, 64 theorems, 14 definitions
- [Rabi oscillations of a two-level system](PhyslibQuantumMechanics/Dynamics/Rabi.md): `PhyslibQuantumMechanics.Dynamics.Rabi`, 5 theorems, 5 definitions
- [A Bragg pulse of any shape](PhyslibQuantumMechanics/Dynamics/ShapedPulse.md): `PhyslibQuantumMechanics.Dynamics.ShapedPulse`, 37 theorems, 12 definitions
- [Two atoms with a weak force of short range fly apart](PhyslibQuantumMechanics/Dynamics/ShortRangeForce.md): `PhyslibQuantumMechanics.Dynamics.ShortRangeForce`, 27 theorems, 10 definitions
- [Normalisation of the squared sinc line shape](PhyslibQuantumMechanics/Dynamics/SincIntegral.md): `PhyslibQuantumMechanics.Dynamics.SincIntegral`, 2 theorems, 0 definitions
- [Resolving the first Dyson error in the exact energy basis](PhyslibQuantumMechanics/Dynamics/SpectralDifference.md): `PhyslibQuantumMechanics.Dynamics.SpectralDifference`, 3 theorems, 0 definitions
- [A spectral estimate for the first Dyson remainder](PhyslibQuantumMechanics/Dynamics/SpectralRemainder.md): `PhyslibQuantumMechanics.Dynamics.SpectralRemainder`, 5 theorems, 0 definitions
- [The first Dyson error at large exact energy gaps](PhyslibQuantumMechanics/Dynamics/SpectralTail.md): `PhyslibQuantumMechanics.Dynamics.SpectralTail`, 2 theorems, 1 definition
- [From a source correlation to a finite-time spectral integral](PhyslibQuantumMechanics/Dynamics/SpectralWeight.md): `PhyslibQuantumMechanics.Dynamics.SpectralWeight`, 1 theorem, 0 definitions
- [A Dyson estimate from a bounded interval of energy shifts](PhyslibQuantumMechanics/Dynamics/SpectralWindow.md): `PhyslibQuantumMechanics.Dynamics.SpectralWindow`, 2 theorems, 0 definitions
- [Spin precession and the rotating frame](PhyslibQuantumMechanics/Dynamics/SpinPrecession.md): `PhyslibQuantumMechanics.Dynamics.SpinPrecession`, 24 theorems, 5 definitions
- [Stability of Schrödinger evolution](PhyslibQuantumMechanics/Dynamics/Stability.md): `PhyslibQuantumMechanics.Dynamics.Stability`, 7 theorems, 0 definitions
- [After a collision, whatever isn't bound flies apart](PhyslibQuantumMechanics/Dynamics/StrongCollision.md): `PhyslibQuantumMechanics.Dynamics.StrongCollision`, 30 theorems, 9 definitions
- [A strong force in every copy of a space](PhyslibQuantumMechanics/Dynamics/StrongCopies.md): `PhyslibQuantumMechanics.Dynamics.StrongCopies`, 13 theorems, 5 definitions
- [Two atoms with a strong force are bound or fly apart](PhyslibQuantumMechanics/Dynamics/StrongForce.md): `PhyslibQuantumMechanics.Dynamics.StrongForce`, 56 theorems, 12 definitions
- [Finite observation time at a square-root threshold](PhyslibQuantumMechanics/Dynamics/ThresholdRate.md): `PhyslibQuantumMechanics.Dynamics.ThresholdRate`, 4 theorems, 1 definition
- [A linear equation of motion whose generator changes in time](PhyslibQuantumMechanics/Dynamics/TimeDependent.md): `PhyslibQuantumMechanics.Dynamics.TimeDependent`, 4 theorems, 0 definitions
- [Time evolution for a bounded Hamiltonian](PhyslibQuantumMechanics/Dynamics/TimeEvolution.md): `PhyslibQuantumMechanics.Dynamics.TimeEvolution`, 23 theorems, 4 definitions
- [Transition probabilities under a constant perturbation](PhyslibQuantumMechanics/Dynamics/Transitions.md): `PhyslibQuantumMechanics.Dynamics.Transitions`, 14 theorems, 3 definitions
- [The two-photon coupling of a Bragg pulse from two laser beams and an excited state](PhyslibQuantumMechanics/Dynamics/TwoBeams.md): `PhyslibQuantumMechanics.Dynamics.TwoBeams`, 13 theorems, 6 definitions
- [Functions of two positions, and maps on one of the two](PhyslibQuantumMechanics/Dynamics/TwoWaves.md): `PhyslibQuantumMechanics.Dynamics.TwoWaves`, 25 theorems, 9 definitions
- [A unitary flow from the inverse of its generator](PhyslibQuantumMechanics/Dynamics/UnitaryFlow.md): `PhyslibQuantumMechanics.Dynamics.UnitaryFlow`, 22 theorems, 3 definitions
- [A weak-coupling limit for exact transition probabilities](PhyslibQuantumMechanics/Dynamics/WeakCoupling.md): `PhyslibQuantumMechanics.Dynamics.WeakCoupling`, 4 theorems, 2 definitions
- [Finite-time error in the golden rule for exact evolution](PhyslibQuantumMechanics/Dynamics/WeakCouplingBounds.md): `PhyslibQuantumMechanics.Dynamics.WeakCouplingBounds`, 3 theorems, 0 definitions
- [A state with no bound part leaves every other state again and again](PhyslibQuantumMechanics/Dynamics/WeakReturn.md): `PhyslibQuantumMechanics.Dynamics.WeakReturn`, 25 theorems, 3 definitions
- [Three particles with weak forces always fly apart](PhyslibQuantumMechanics/Dynamics/WeakTrio.md): `PhyslibQuantumMechanics.Dynamics.WeakTrio`, 63 theorems, 17 definitions

`Foundations/`

- [Early quantum theory: spectra, Compton shift, matter waves, the falling orbit](PhyslibQuantumMechanics/Foundations/EarlyQuantum.md): `PhyslibQuantumMechanics.Foundations.EarlyQuantum`, 18 theorems, 1 definition

`ManyParticles/`

- [Noise of a beat between two bosonic modes](PhyslibQuantumMechanics/ManyParticles/Beat.md): `PhyslibQuantumMechanics.ManyParticles.Beat`, 4 theorems, 2 definitions
- [Boson bunching and fermion antibunching to every order](PhyslibQuantumMechanics/ManyParticles/Bunching.md): `PhyslibQuantumMechanics.ManyParticles.Bunching`, 15 theorems, 3 definitions
- [A selected Bose–Fermi collision at finite time](PhyslibQuantumMechanics/ManyParticles/CollisionTransition.md): `PhyslibQuantumMechanics.ManyParticles.CollisionTransition`, 5 theorems, 2 definitions
- [Correlation functions of thermal and paired states](PhyslibQuantumMechanics/ManyParticles/Correlations.md): `PhyslibQuantumMechanics.ManyParticles.Correlations`, 55 theorems, 19 definitions
- [Fock space for bosons and fermions](PhyslibQuantumMechanics/ManyParticles/FockSpace.md): `PhyslibQuantumMechanics.ManyParticles.FockSpace`, 28 theorems, 18 definitions
- [Sums over oscillator levels as Gaussian clusters](PhyslibQuantumMechanics/ManyParticles/GaussianClusters.md): `PhyslibQuantumMechanics.ManyParticles.GaussianClusters`, 13 theorems, 4 definitions
- [Thermal and paired states of many modes](PhyslibQuantumMechanics/ManyParticles/GaussianStates.md): `PhyslibQuantumMechanics.ManyParticles.GaussianStates`, 30 theorems, 4 definitions
- [Bose stimulation and Pauli blocking in a two-body matrix element](PhyslibQuantumMechanics/ManyParticles/MixedCollision.md): `PhyslibQuantumMechanics.ManyParticles.MixedCollision`, 11 theorems, 4 definitions
- [Boson and fermion modes](PhyslibQuantumMechanics/ManyParticles/Modes.md): `PhyslibQuantumMechanics.ManyParticles.Modes`, 44 theorems, 5 definitions
- [Normal ordering of boson operators](PhyslibQuantumMechanics/ManyParticles/NormalOrdering.md): `PhyslibQuantumMechanics.ManyParticles.NormalOrdering`, 10 theorems, 0 definitions
- [Paired states of bosons and fermions](PhyslibQuantumMechanics/ManyParticles/PairedState.md): `PhyslibQuantumMechanics.ManyParticles.PairedState`, 40 theorems, 12 definitions
- [The thermal state of free bosons and fermions](PhyslibQuantumMechanics/ManyParticles/ThermalState.md): `PhyslibQuantumMechanics.ManyParticles.ThermalState`, 44 theorems, 13 definitions
- [Two identical particles](PhyslibQuantumMechanics/ManyParticles/TwoIdentical.md): `PhyslibQuantumMechanics.ManyParticles.TwoIdentical`, 9 theorems, 2 definitions
- [Wick's theorem for thermal and paired states](PhyslibQuantumMechanics/ManyParticles/Wick.md): `PhyslibQuantumMechanics.ManyParticles.Wick`, 24 theorems, 2 definitions

`Nonlocality/`

- [A Bell violation from two copies of a delocalised particle](PhyslibQuantumMechanics/Nonlocality/Activation.md): `PhyslibQuantumMechanics.Nonlocality.Activation`, 9 theorems, 3 definitions
- [Two delocalised excitations in four modes](PhyslibQuantumMechanics/Nonlocality/ActivationFock.md): `PhyslibQuantumMechanics.Nonlocality.ActivationFock`, 5 theorems, 17 definitions
- [Independent random phases of the two copies](PhyslibQuantumMechanics/Nonlocality/ActivationNoise.md): `PhyslibQuantumMechanics.Nonlocality.ActivationNoise`, 8 theorems, 5 definitions
- [CHSH with a partially coherent pair and deterministic trials](PhyslibQuantumMechanics/Nonlocality/ActivationScore.md): `PhyslibQuantumMechanics.Nonlocality.ActivationScore`, 9 theorems, 5 definitions
- [Local fluorescence decisions for Bell pairs](PhyslibQuantumMechanics/Nonlocality/AtomicBell.md): `PhyslibQuantumMechanics.Nonlocality.AtomicBell`, 13 theorems, 11 definitions
- [A Bell test with momentum-entangled atoms and Bragg pulses](PhyslibQuantumMechanics/Nonlocality/BellPulses.md): `PhyslibQuantumMechanics.Nonlocality.BellPulses`, 25 theorems, 10 definitions
- [Stability of coincidence correlations under amplitude errors](PhyslibQuantumMechanics/Nonlocality/BellStability.md): `PhyslibQuantumMechanics.Nonlocality.BellStability`, 8 theorems, 0 definitions
- [Contrast bounds for fixed Bragg phase scans](PhyslibQuantumMechanics/Nonlocality/BraggContrast.md): `PhyslibQuantumMechanics.Nonlocality.BraggContrast`, 5 theorems, 0 definitions
- [The exact two-atom fringe from two infinite Bragg ladders](PhyslibQuantumMechanics/Nonlocality/BraggFringe.md): `PhyslibQuantumMechanics.Nonlocality.BraggFringe`, 7 theorems, 4 definitions
- [Two Bragg observations on an entangled pair](PhyslibQuantumMechanics/Nonlocality/BraggPair.md): `PhyslibQuantumMechanics.Nonlocality.BraggPair`, 24 theorems, 11 definitions
- [The CHSH inequality and Tsirelson's bound](PhyslibQuantumMechanics/Nonlocality/CHSH.md): `PhyslibQuantumMechanics.Nonlocality.CHSH`, 18 theorems, 10 definitions
- [Sequential CHSH tests with memory](PhyslibQuantumMechanics/Nonlocality/CHSHAnytime.md): `PhyslibQuantumMechanics.Nonlocality.CHSHAnytime`, 7 theorems, 6 definitions
- [A score for trials with rare detections](PhyslibQuantumMechanics/Nonlocality/CHSHChange.md): `PhyslibQuantumMechanics.Nonlocality.CHSHChange`, 6 theorems, 1 definition
- [CHSH conditional on the past and the hidden state](PhyslibQuantumMechanics/Nonlocality/CHSHConditional.md): `PhyslibQuantumMechanics.Nonlocality.CHSHConditional`, 3 theorems, 4 definitions
- [The evidence from one CHSH trial](PhyslibQuantumMechanics/Nonlocality/CHSHFactor.md): `PhyslibQuantumMechanics.Nonlocality.CHSHFactor`, 6 theorems, 4 definitions
- [Power of a monitored Bell test](PhyslibQuantumMechanics/Nonlocality/CHSHPower.md): `PhyslibQuantumMechanics.Nonlocality.CHSHPower`, 3 theorems, 1 definition
- [Independent inputs to a Bell experiment with memory](PhyslibQuantumMechanics/Nonlocality/CHSHStream.md): `PhyslibQuantumMechanics.Nonlocality.CHSHStream`, 7 theorems, 5 definitions
- [A CHSH trial with imperfectly random settings](PhyslibQuantumMechanics/Nonlocality/CHSHTrial.md): `PhyslibQuantumMechanics.Nonlocality.CHSHTrial`, 5 theorems, 3 definitions
- [CHSH wins, setting weights and measurement independence](PhyslibQuantumMechanics/Nonlocality/CHSHWeights.md): `PhyslibQuantumMechanics.Nonlocality.CHSHWeights`, 19 theorems, 9 definitions
- [CHSH on a pair of circuit qubits](PhyslibQuantumMechanics/Nonlocality/Circuit.md): `PhyslibQuantumMechanics.Nonlocality.Circuit`, 8 theorems, 14 definitions
- [From a four-setting table to a monitored CHSH experiment](PhyslibQuantumMechanics/Nonlocality/CircuitEvidence.md): `PhyslibQuantumMechanics.Nonlocality.CircuitEvidence`, 5 theorems, 3 definitions
- [Noisy local operations and asymmetric computational readout](PhyslibQuantumMechanics/Nonlocality/CircuitNoise.md): `PhyslibQuantumMechanics.Nonlocality.CircuitNoise`, 7 theorems, 14 definitions
- [CHSH scores of noisy circuits](PhyslibQuantumMechanics/Nonlocality/CircuitReadout.md): `PhyslibQuantumMechanics.Nonlocality.CircuitReadout`, 10 theorems, 6 definitions
- [A monitored CHSH circuit with a certified shot count](PhyslibQuantumMechanics/Nonlocality/CircuitShots.md): `PhyslibQuantumMechanics.Nonlocality.CircuitShots`, 10 theorems, 1 definition
- [A two-body Bell inequality for any number of particles](PhyslibQuantumMechanics/Nonlocality/Collective.md): `PhyslibQuantumMechanics.Nonlocality.Collective`, 11 theorems, 8 definitions
- [A collective-spin witness from two-body correlations](PhyslibQuantumMechanics/Nonlocality/CollectiveSpin.md): `PhyslibQuantumMechanics.Nonlocality.CollectiveSpin`, 9 theorems, 9 definitions
- [Optimising the collective witness](PhyslibQuantumMechanics/Nonlocality/CollectiveWitness.md): `PhyslibQuantumMechanics.Nonlocality.CollectiveWitness`, 6 theorems, 0 definitions
- [Two-spin states of a symmetric preparation](PhyslibQuantumMechanics/Nonlocality/DickePair.md): `PhyslibQuantumMechanics.Nonlocality.DickePair`, 7 theorems, 6 definitions
- [A symmetric state of ten spins](PhyslibQuantumMechanics/Nonlocality/DickeTen.md): `PhyslibQuantumMechanics.Nonlocality.DickeTen`, 8 theorems, 4 definitions
- [A collective violation with CHSH-local two-spin marginals](PhyslibQuantumMechanics/Nonlocality/DickeWitness.md): `PhyslibQuantumMechanics.Nonlocality.DickeWitness`, 11 theorems, 1 definition
- [Products of conditional evidence factors](PhyslibQuantumMechanics/Nonlocality/EvidenceProcess.md): `PhyslibQuantumMechanics.Nonlocality.EvidenceProcess`, 11 theorems, 2 definitions
- [Fine's theorem for two binary settings on each side](PhyslibQuantumMechanics/Nonlocality/Fine.md): `PhyslibQuantumMechanics.Nonlocality.Fine`, 4 theorems, 0 definitions
- [The Popescu–Rohrlich box and the noisy CHSH family](PhyslibQuantumMechanics/Nonlocality/FineBoxes.md): `PhyslibQuantumMechanics.Nonlocality.FineBoxes`, 14 theorems, 3 definitions
- [Stochastic local responses and Fine's joint law](PhyslibQuantumMechanics/Nonlocality/FineHidden.md): `PhyslibQuantumMechanics.Nonlocality.FineHidden`, 4 theorems, 2 definitions
- [The binary local polytope](PhyslibQuantumMechanics/Nonlocality/FinePolytope.md): `PhyslibQuantumMechanics.Nonlocality.FinePolytope`, 4 theorems, 12 definitions
- [Optimising a fringe over a common phase shift](PhyslibQuantumMechanics/Nonlocality/Fringe.md): `PhyslibQuantumMechanics.Nonlocality.Fringe`, 12 theorems, 2 definitions
- [Gisin's theorem for pure two-qubit states](PhyslibQuantumMechanics/Nonlocality/Gisin.md): `PhyslibQuantumMechanics.Nonlocality.Gisin`, 4 theorems, 1 definition
- [Optimal CHSH measurements on a real correlation tensor](PhyslibQuantumMechanics/Nonlocality/Horodecki.md): `PhyslibQuantumMechanics.Nonlocality.Horodecki`, 9 theorems, 6 definitions
- [Trapped-ion CHSH with state-selective fluorescence](PhyslibQuantumMechanics/Nonlocality/IonBell.md): `PhyslibQuantumMechanics.Nonlocality.IonBell`, 14 theorems, 5 definitions
- [Spin measurements with the motional mode unobserved](PhyslibQuantumMechanics/Nonlocality/IonMotion.md): `PhyslibQuantumMechanics.Nonlocality.IonMotion`, 4 theorems, 4 definitions
- [Entangling two ions through one shared vibrational mode](PhyslibQuantumMechanics/Nonlocality/IonSideband.md): `PhyslibQuantumMechanics.Nonlocality.IonSideband`, 6 theorems, 5 definitions
- [Local changes of basis](PhyslibQuantumMechanics/Nonlocality/LocalAxes.md): `PhyslibQuantumMechanics.Nonlocality.LocalAxes`, 8 theorems, 3 definitions
- [A Bell test with unresolved modes](PhyslibQuantumMechanics/Nonlocality/MultimodeBell.md): `PhyslibQuantumMechanics.Nonlocality.MultimodeBell`, 23 theorems, 7 definitions
- [Exactly which quadrature fringes admit local and hybrid models?](PhyslibQuantumMechanics/Nonlocality/MultipartiteFringe.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteFringe`, 5 theorems, 1 definition
- [Greenberger–Horne–Zeilinger predictions from three local analysers](PhyslibQuantumMechanics/Nonlocality/MultipartiteGHZ.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteGHZ`, 15 theorems, 10 definitions
- [Win probabilities in the GHZ and Svetlichny games](PhyslibQuantumMechanics/Nonlocality/MultipartiteGames.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteGames`, 8 theorems, 4 definitions
- [From three-party probabilities to full correlations](PhyslibQuantumMechanics/Nonlocality/MultipartiteLaw.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteLaw`, 12 theorems, 14 definitions
- [Three stations and two notions of locality](PhyslibQuantumMechanics/Nonlocality/MultipartiteLocal.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteLocal`, 11 theorems, 12 definitions
- [Quantum upper bounds and their three-qubit realisation](PhyslibQuantumMechanics/Nonlocality/MultipartiteQuantum.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteQuantum`, 6 theorems, 7 definitions
- [Which GHZ experiments rule out which local models?](PhyslibQuantumMechanics/Nonlocality/MultipartiteTests.md): `PhyslibQuantumMechanics.Nonlocality.MultipartiteTests`, 9 theorems, 1 definition
- [Sharp visibility threshold for the swapping experiment](PhyslibQuantumMechanics/Nonlocality/Network.md): `PhyslibQuantumMechanics.Nonlocality.Network`, 11 theorems, 7 definitions
- [A Bell inequality for two independent sources](PhyslibQuantumMechanics/Nonlocality/NetworkBilocal.md): `PhyslibQuantumMechanics.Nonlocality.NetworkBilocal`, 20 theorems, 16 definitions
- [How much dependence between two sources can the swapping test tolerate?](PhyslibQuantumMechanics/Nonlocality/NetworkDependence.md): `PhyslibQuantumMechanics.Nonlocality.NetworkDependence`, 6 theorems, 2 definitions
- [Reducing measurable independent sources to four response plans per side](PhyslibQuantumMechanics/Nonlocality/NetworkReduction.md): `PhyslibQuantumMechanics.Nonlocality.NetworkReduction`, 10 theorems, 10 definitions
- [Two Bell pairs and entanglement swapping](PhyslibQuantumMechanics/Nonlocality/NetworkSwap.md): `PhyslibQuantumMechanics.Nonlocality.NetworkSwap`, 22 theorems, 8 definitions
- [The full entanglement-swapping table](PhyslibQuantumMechanics/Nonlocality/NetworkTable.md): `PhyslibQuantumMechanics.Nonlocality.NetworkTable`, 13 theorems, 4 definitions
- [Exact dependence cost of the full swapping table](PhyslibQuantumMechanics/Nonlocality/NetworkThreshold.md): `PhyslibQuantumMechanics.Nonlocality.NetworkThreshold`, 8 theorems, 3 definitions
- [When a local particle number supplies a hidden variable](PhyslibQuantumMechanics/Nonlocality/NumberLocal.md): `PhyslibQuantumMechanics.Nonlocality.NumberLocal`, 6 theorems, 1 definition
- [A delocalised particle and the NOON family](PhyslibQuantumMechanics/Nonlocality/NumberNOON.md): `PhyslibQuantumMechanics.Nonlocality.NumberNOON`, 8 theorems, 2 definitions
- [Local particle-number superselection](PhyslibQuantumMechanics/Nonlocality/NumberSSR.md): `PhyslibQuantumMechanics.Nonlocality.NumberSSR`, 8 theorems, 5 definitions
- [Born probabilities with local number sectors](PhyslibQuantumMechanics/Nonlocality/NumberTable.md): `PhyslibQuantumMechanics.Nonlocality.NumberTable`, 6 theorems, 2 definitions
- [Exact finite phase averaging](PhyslibQuantumMechanics/Nonlocality/NumberTwirl.md): `PhyslibQuantumMechanics.Nonlocality.NumberTwirl`, 6 theorems, 3 definitions
- [The CHSH value of any state from its pair amplitudes](PhyslibQuantumMechanics/Nonlocality/PairAmplitudes.md): `PhyslibQuantumMechanics.Nonlocality.PairAmplitudes`, 13 theorems, 5 definitions
- [Pure pairs and the determinant of the amplitude matrix](PhyslibQuantumMechanics/Nonlocality/PurePair.md): `PhyslibQuantumMechanics.Nonlocality.PurePair`, 8 theorems, 6 definitions
- [From a two-qubit density matrix to binary records](PhyslibQuantumMechanics/Nonlocality/QubitBorn.md): `PhyslibQuantumMechanics.Nonlocality.QubitBorn`, 24 theorems, 14 definitions
- [Ramsey analysis of two entangled internal states](PhyslibQuantumMechanics/Nonlocality/Ramsey.md): `PhyslibQuantumMechanics.Nonlocality.Ramsey`, 9 theorems, 4 definitions
- [Field tolerance of an internal-state Bell test](PhyslibQuantumMechanics/Nonlocality/RamseyField.md): `PhyslibQuantumMechanics.Nonlocality.RamseyField`, 9 theorems, 5 definitions
- [CHSH thresholds after swapping independent Werner links](PhyslibQuantumMechanics/Nonlocality/RepeaterBell.md): `PhyslibQuantumMechanics.Nonlocality.RepeaterBell`, 12 theorems, 3 definitions
- [Independent links and corrected Bell errors](PhyslibQuantumMechanics/Nonlocality/RepeaterChain.md): `PhyslibQuantumMechanics.Nonlocality.RepeaterChain`, 9 theorems, 9 definitions
- [Projective readout at the endpoints of a repeater](PhyslibQuantumMechanics/Nonlocality/RepeaterReadout.md): `PhyslibQuantumMechanics.Nonlocality.RepeaterReadout`, 8 theorems, 4 definitions
- [Bell measurements and Pauli feedforward at a repeater](PhyslibQuantumMechanics/Nonlocality/RepeaterSwap.md): `PhyslibQuantumMechanics.Nonlocality.RepeaterSwap`, 4 theorems, 2 definitions
- [Werner links and the role of independence](PhyslibQuantumMechanics/Nonlocality/RepeaterWerner.md): `PhyslibQuantumMechanics.Nonlocality.RepeaterWerner`, 6 theorems, 1 definition
- [CHSH self-testing with quantitative state and observable bounds](PhyslibQuantumMechanics/Nonlocality/Rigidity.md): `PhyslibQuantumMechanics.Nonlocality.Rigidity`, 7 theorems, 3 definitions
- [Two sums of squares for CHSH rigidity](PhyslibQuantumMechanics/Nonlocality/RigidityDeficit.md): `PhyslibQuantumMechanics.Nonlocality.RigidityDeficit`, 4 theorems, 6 definitions
- [The two extracted qubits](PhyslibQuantumMechanics/Nonlocality/RigidityQubits.md): `PhyslibQuantumMechanics.Nonlocality.RigidityQubits`, 26 theorems, 12 definitions
- [Local swap isometry from the two measured reflections](PhyslibQuantumMechanics/Nonlocality/RigiditySwap.md): `PhyslibQuantumMechanics.Nonlocality.RigiditySwap`, 13 theorems, 4 definitions
- [Exactly when pure mode entanglement can violate CHSH](PhyslibQuantumMechanics/Nonlocality/SchmidtAccess.md): `PhyslibQuantumMechanics.Nonlocality.SchmidtAccess`, 6 theorems, 1 definition
- [Analysing two Schmidt modes without discarding the others](PhyslibQuantumMechanics/Nonlocality/SchmidtBlock.md): `PhyslibQuantumMechanics.Nonlocality.SchmidtBlock`, 3 theorems, 3 definitions
- [Two coherent copies as a number reference for one another](PhyslibQuantumMechanics/Nonlocality/SchmidtCopies.md): `PhyslibQuantumMechanics.Nonlocality.SchmidtCopies`, 4 theorems, 2 definitions
- [A two-mode witness in a number-resolved Schmidt basis](PhyslibQuantumMechanics/Nonlocality/SchmidtPair.md): `PhyslibQuantumMechanics.Nonlocality.SchmidtPair`, 5 theorems, 4 definitions
- [Stern–Gerlach analysers on a pair of spins](PhyslibQuantumMechanics/Nonlocality/SpinBell.md): `PhyslibQuantumMechanics.Nonlocality.SpinBell`, 13 theorems, 10 definitions
- [Singlet projectors and Stern–Gerlach readout](PhyslibQuantumMechanics/Nonlocality/SpinTensor.md): `PhyslibQuantumMechanics.Nonlocality.SpinTensor`, 5 theorems, 3 definitions
- [Relaxation and loss of phase coherence during a superconducting qubit idle](PhyslibQuantumMechanics/Nonlocality/Transmon.md): `PhyslibQuantumMechanics.Nonlocality.Transmon`, 12 theorems, 8 definitions
- [The best plane for a pair of superconducting qubits](PhyslibQuantumMechanics/Nonlocality/TransmonAxes.md): `PhyslibQuantumMechanics.Nonlocality.TransmonAxes`, 8 theorems, 3 definitions
- [A Bell experiment with finite relaxation and coherence times](PhyslibQuantumMechanics/Nonlocality/TransmonBell.md): `PhyslibQuantumMechanics.Nonlocality.TransmonBell`, 10 theorems, 6 definitions
- [Watching a test throughout an experiment](PhyslibQuantumMechanics/Nonlocality/Ville.md): `PhyslibQuantumMechanics.Nonlocality.Ville`, 3 theorems, 0 definitions
- [White noise, Werner states and controls](PhyslibQuantumMechanics/Nonlocality/Werner.md): `PhyslibQuantumMechanics.Nonlocality.Werner`, 18 theorems, 5 definitions

`NuclearSize/`

- [The attraction lost to a nucleus of finite size](PhyslibQuantumMechanics/NuclearSize/ChargeCloud.md): `PhyslibQuantumMechanics.NuclearSize.ChargeCloud`, 20 theorems, 3 definitions
- [Isotope shifts and the difference of two charge radii](PhyslibQuantumMechanics/NuclearSize/IsotopeShift.md): `PhyslibQuantumMechanics.NuclearSize.IsotopeShift`, 13 theorems, 3 definitions
- [The size shift of atomic levels](PhyslibQuantumMechanics/NuclearSize/LevelShift.md): `PhyslibQuantumMechanics.NuclearSize.LevelShift`, 7 theorems, 3 definitions
- [Fitting charge radii to many lines](PhyslibQuantumMechanics/NuclearSize/RadiusFit.md): `PhyslibQuantumMechanics.NuclearSize.RadiusFit`, 15 theorems, 2 definitions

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
- [Summing a bound over an energy basis](PhyslibQuantumMechanics/Operators/ProjectionBound.md): `PhyslibQuantumMechanics.Operators.ProjectionBound`, 1 theorem, 0 definitions

`QuantumFields/`

- [A contact interaction in a cubic box](PhyslibQuantumMechanics/QuantumFields/ContactBox.md): `PhyslibQuantumMechanics.QuantumFields.ContactBox`, 11 theorems, 4 definitions
- [The coupling of a contact interaction depends on the cut-off](PhyslibQuantumMechanics/QuantumFields/ContactCoupling.md): `PhyslibQuantumMechanics.QuantumFields.ContactCoupling`, 14 theorems, 4 definitions
- [A point contact in the field theory of a boson and a fermion](PhyslibQuantumMechanics/QuantumFields/FieldContact.md): `PhyslibQuantumMechanics.QuantumFields.FieldContact`, 1 theorem, 0 definitions
- [Scattering in the field theory of a boson and a fermion](PhyslibQuantumMechanics/QuantumFields/FieldScattering.md): `PhyslibQuantumMechanics.QuantumFields.FieldScattering`, 12 theorems, 2 definitions
- [Field operators of two species](PhyslibQuantumMechanics/QuantumFields/Fields.md): `PhyslibQuantumMechanics.QuantumFields.Fields`, 5 theorems, 4 definitions
- [One boson and one fermion fly apart after a collision](PhyslibQuantumMechanics/QuantumFields/PairScattering.md): `PhyslibQuantumMechanics.QuantumFields.PairScattering`, 13 theorems, 3 definitions
- [One boson and one fermion, with infinitely many modes](PhyslibQuantumMechanics/QuantumFields/PairSector.md): `PhyslibQuantumMechanics.QuantumFields.PairSector`, 29 theorems, 9 definitions
- [A basis for functions of two positions](PhyslibQuantumMechanics/QuantumFields/ProductBasis.md): `PhyslibQuantumMechanics.QuantumFields.ProductBasis`, 8 theorems, 2 definitions
- [Bound pairs of relativistic particles that meet at a point](PhyslibQuantumMechanics/QuantumFields/RelativisticBoundPair.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticBoundPair`, 8 theorems, 1 definition
- [Measurements outside each other's light cones don't disturb each other](PhyslibQuantumMechanics/QuantumFields/RelativisticCausality.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticCausality`, 12 theorems, 3 definitions
- [A condensate and a cloud of fermions collide, with relativistic atoms](PhyslibQuantumMechanics/QuantumFields/RelativisticClouds.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticClouds`, 11 theorems, 5 definitions
- [A slow relativistic particle follows Schrödinger's equation](PhyslibQuantumMechanics/QuantumFields/RelativisticEnergy.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticEnergy`, 10 theorems, 1 definition
- [A free relativistic field in a box, and why it needs both of its halves](PhyslibQuantumMechanics/QuantumFields/RelativisticField.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticField`, 10 theorems, 5 definitions
- [The effective range of two relativistic particles that meet at a point](PhyslibQuantumMechanics/QuantumFields/RelativisticRange.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticRange`, 25 theorems, 6 definitions
- [Repeated collisions of two relativistic particles in a box](PhyslibQuantumMechanics/QuantumFields/RelativisticRepeated.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticRepeated`, 8 theorems, 3 definitions
- [A free relativistic field of spin ½ on a lattice, and why it needs antiparticles](PhyslibQuantumMechanics/QuantumFields/RelativisticSpinor.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticSpinor`, 13 theorems, 6 definitions
- [Light cones for particles of spin ½](PhyslibQuantumMechanics/QuantumFields/RelativisticSpinorCausality.md): `PhyslibQuantumMechanics.QuantumFields.RelativisticSpinorCausality`, 26 theorems, 12 definitions
- [Fields with infinitely many modes](PhyslibQuantumMechanics/QuantumFields/SmearedFields.md): `PhyslibQuantumMechanics.QuantumFields.SmearedFields`, 15 theorems, 7 definitions
- [Non-relativistic fields aren't local](PhyslibQuantumMechanics/QuantumFields/Spreading.md): `PhyslibQuantumMechanics.QuantumFields.Spreading`, 18 theorems, 3 definitions
- [A boson and a fermion with a force of any strength](PhyslibQuantumMechanics/QuantumFields/StrongPair.md): `PhyslibQuantumMechanics.QuantumFields.StrongPair`, 12 theorems, 3 definitions
- [One boson and one fermion in a field theory](PhyslibQuantumMechanics/QuantumFields/TwoBodySector.md): `PhyslibQuantumMechanics.QuantumFields.TwoBodySector`, 12 theorems, 4 definitions

`ReferenceFrames/`

- [Entanglement plus coherence does not depend on the frame](PhyslibQuantumMechanics/ReferenceFrames/EntanglementCoherence.md): `PhyslibQuantumMechanics.ReferenceFrames.EntanglementCoherence`, 7 theorems, 6 definitions
- [The change to the frame of a quantum particle](PhyslibQuantumMechanics/ReferenceFrames/FrameChange.md): `PhyslibQuantumMechanics.ReferenceFrames.FrameChange`, 14 theorems, 4 definitions
- [Entanglement depends on the quantum reference frame](PhyslibQuantumMechanics/ReferenceFrames/FrameEntanglement.md): `PhyslibQuantumMechanics.ReferenceFrames.FrameEntanglement`, 16 theorems, 6 definitions
- [Quantum reference frames for a group that doesn't commute](PhyslibQuantumMechanics/ReferenceFrames/GroupFrame.md): `PhyslibQuantumMechanics.ReferenceFrames.GroupFrame`, 8 theorems, 3 definitions
- [The mass shell of a relativistic particle on a line, and its rapidity](PhyslibQuantumMechanics/ReferenceFrames/MassShell.md): `PhyslibQuantumMechanics.ReferenceFrames.MassShell`, 17 theorems, 7 definitions
- [Positions and momenta in the frame of a quantum particle](PhyslibQuantumMechanics/ReferenceFrames/Momentum.md): `PhyslibQuantumMechanics.ReferenceFrames.Momentum`, 17 theorems, 7 definitions
- [The rest frame of a relativistic quantum particle on a line](PhyslibQuantumMechanics/ReferenceFrames/RapidityFrame.md): `PhyslibQuantumMechanics.ReferenceFrames.RapidityFrame`, 17 theorems, 7 definitions
- [The Hamiltonian in the frame of a quantum particle](PhyslibQuantumMechanics/ReferenceFrames/RelationalHamiltonian.md): `PhyslibQuantumMechanics.ReferenceFrames.RelationalHamiltonian`, 9 theorems, 4 definitions
- [Boosts and Wigner rotations of a spin ½](PhyslibQuantumMechanics/ReferenceFrames/SpinBoost.md): `PhyslibQuantumMechanics.ReferenceFrames.SpinBoost`, 11 theorems, 4 definitions
- [What a relativistic particle sees of the spin of another](PhyslibQuantumMechanics/ReferenceFrames/SpinFrame.md): `PhyslibQuantumMechanics.ReferenceFrames.SpinFrame`, 17 theorems, 8 definitions
- [The rest frame of a relativistic quantum particle in space](PhyslibQuantumMechanics/ReferenceFrames/VelocityFrame.md): `PhyslibQuantumMechanics.ReferenceFrames.VelocityFrame`, 13 theorems, 6 definitions
- [The invariant measure on velocities in space](PhyslibQuantumMechanics/ReferenceFrames/VelocitySpace.md): `PhyslibQuantumMechanics.ReferenceFrames.VelocitySpace`, 24 theorems, 12 definitions
- [The Wigner rotation](PhyslibQuantumMechanics/ReferenceFrames/WignerRotation.md): `PhyslibQuantumMechanics.ReferenceFrames.WignerRotation`, 36 theorems, 7 definitions

`States/`

- [Superpositions of energy eigenstates](PhyslibQuantumMechanics/States/EnergyExpansion.md): `PhyslibQuantumMechanics.States.EnergyExpansion`, 30 theorems, 2 definitions
- [Spin one half: measurement along any axis](PhyslibQuantumMechanics/States/SpinHalf.md): `PhyslibQuantumMechanics.States.SpinHalf`, 45 theorems, 11 definitions
- [Two-level Hamiltonians](PhyslibQuantumMechanics/States/TwoLevel.md): `PhyslibQuantumMechanics.States.TwoLevel`, 16 theorems, 2 definitions

`ThreeDimensions/`

- [Radial averages in hydrogen](PhyslibQuantumMechanics/ThreeDimensions/HydrogenRadial.md): `PhyslibQuantumMechanics.ThreeDimensions.HydrogenRadial`, 22 theorems, 1 definition
- [Orbital angular momentum and the first spherical harmonics](PhyslibQuantumMechanics/ThreeDimensions/OrbitalAngularMomentum.md): `PhyslibQuantumMechanics.ThreeDimensions.OrbitalAngularMomentum`, 25 theorems, 17 definitions
