# Bragg diffraction: from the optical lattice to two momentum states, with an error bound

Module `PhyslibQuantumMechanics.Dynamics.BraggLadder`, source [`PhyslibQuantumMechanics/Dynamics/BraggLadder.lean`](../../../PhyslibQuantumMechanics/Dynamics/BraggLadder.lean).

## Overview

An atom of mass `m` in the optical lattice potential `ħΩ cos(Kx + φ)` has the Hamiltonian
`-(ħ²/2m) ∂²ₓ + ħΩ cos(Kx + φ)`. On plane waves `|n⟩ = e^{i(k₀ + nK)x}` it is a ladder:

  `H |n⟩ = Eₙ |n⟩ + (ħΩ/2) (e^{iφ} |n+1⟩ + e^{-iφ} |n-1⟩)`,  `Eₙ = ħ²(k₀ + nK)²/2m`

(`latticeHam_planeWave`, exact). Near the Bragg condition `k₀ = -K/2` the states `|0⟩`, `|1⟩` are
degenerate and `|-1⟩`, `|2⟩` lie higher by `ħ²K²/m` (`8` recoil energies `ħ²k²/2m` for `K = 2k`).
Dropping every state except `|0⟩, |1⟩` gives the two-level pulse of
`PhyslibQuantumMechanics.Dynamics.BraggPulse`. Here that step is a theorem with an explicit error,
not an assumption.

## Key results

* `latticeHam_planeWave` : the lattice Hamiltonian acts on plane waves as the ladder.
* `kinetic_eq_iff`, `kinetic_braggFreq` : the Bragg condition, and the ladder energies near it,
  `Eₙ - const = ħ·braggFreq n`, with detuning `Δ = -ħKκ/m` for an atom off resonance by `κ`.
* `norm_sub_pulse_le` : **two-level reduction.** Let `ψ(t) ∈ ℓ²(ℤ)` be any solution of the full
  (infinite) ladder starting in the span of `|0⟩, |1⟩`, and let the neighbouring levels be at least
  `ħδ` away. Then for `t ≥ 0`

    `‖ψ(t) - pulse(t) ψ(0)‖ ≤ (|Ω|/δ) (1 + t √(3Ω² + Δ²)/4) ‖ψ(0)‖`.

  Here the common kinetic energy `C = ħ²(K²/4 + κ²)/(2m)` has been subtracted. The state in this
  comparison is `exp(iCt/ħ) ψ_phys(t)`. At fixed pulse area the bound is of order `|Ω|/δ`
  when `|Δ/Ω|` stays bounded, including resonance.
* `leakage_le` : the total population outside `|0⟩, |1⟩` is at most the square of that bound.
* `norm_sub_pulse_le_of_pi` : on resonance, for pulse area `|Ω| t ≤ π`, the bound is
  `(|Ω|/δ)(1 + π√3/4)`.

## Hypotheses

One-dimensional lattice at rest, with the internal excited state already eliminated (that is what
makes the light a potential `ħΩ cos(Kx + φ)`, see `PhyslibQuantumMechanics.Dynamics.ExcitedState`, and
`PhyslibQuantumMechanics.Dynamics.LightLadder` for both together); constant `Ω` and `φ` during the pulse; no
interactions between atoms; one momentum class `k₀` (each class is treated separately, with its own
`Δ`). The norm comparison uses the shifted energies. For a start on the two resonant rungs,
`LadderExistence` supplies a strong solution and `LadderCutoff` proves uniqueness.

## A. The lattice Hamiltonian on plane waves

### `PhyslibQuantumMechanics.Bragg.planeWave`

The plane wave `x ↦ e^{iqx}`.

```lean
def PhyslibQuantumMechanics.Bragg.planeWave (q x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def planeWave (q : ℝ) (x : ℝ) : ℂ := Complex.exp (I * q * x)
```

### `PhyslibQuantumMechanics.Bragg.kinetic`

Kinetic energy `ħ²q²/2m`.

```lean
def PhyslibQuantumMechanics.Bragg.kinetic (ħ m q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def kinetic (ħ m q : ℝ) : ℝ := ħ ^ 2 * q ^ 2 / (2 * m)
```

### `PhyslibQuantumMechanics.Bragg.latticeHam`

The optical-lattice Hamiltonian `-(ħ²/2m) f'' + ħΩ cos(Kx + φ) f`.

```lean
def PhyslibQuantumMechanics.Bragg.latticeHam (ħ m Ω K φ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def latticeHam (ħ m Ω K φ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv f) x +
    ((ħ * Ω * Real.cos (K * x + φ) : ℝ) : ℂ) * f x
```

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_planeWave`

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_planeWave (q x : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.Bragg.planeWave q)
    (Complex.I * ↑q * PhyslibQuantumMechanics.Bragg.planeWave q x) x
```

### `PhyslibQuantumMechanics.Bragg.deriv_deriv_planeWave`

```lean
theorem PhyslibQuantumMechanics.Bragg.deriv_deriv_planeWave (q x : ℝ) :
  deriv (deriv (PhyslibQuantumMechanics.Bragg.planeWave q)) x =
    -↑q ^ 2 * PhyslibQuantumMechanics.Bragg.planeWave q x
```

### `PhyslibQuantumMechanics.Bragg.cos_mul_planeWave`

`cos(Kx + φ)` shifts a plane wave by `±K`, with phases `e^{±iφ}`.

```lean
theorem PhyslibQuantumMechanics.Bragg.cos_mul_planeWave (K φ q x : ℝ) :
  ↑(Real.cos (K * x + φ)) * PhyslibQuantumMechanics.Bragg.planeWave q x =
    (PhyslibQuantumMechanics.Bragg.ph φ * PhyslibQuantumMechanics.Bragg.planeWave (q + K) x +
        PhyslibQuantumMechanics.Bragg.ph (-φ) * PhyslibQuantumMechanics.Bragg.planeWave (q - K) x) /
      2
```

### `PhyslibQuantumMechanics.Bragg.latticeHam_planeWave`

**The ladder.** On the plane waves `e^{i(k₀ + nK)x}` the lattice Hamiltonian is
`H|n⟩ = Eₙ|n⟩ + (ħΩ/2)(e^{iφ}|n+1⟩ + e^{-iφ}|n-1⟩)`, exactly.

```lean
theorem PhyslibQuantumMechanics.Bragg.latticeHam_planeWave (ħ m Ω K φ k₀ : ℝ) (n : ℤ) (x : ℝ) :
  PhyslibQuantumMechanics.Bragg.latticeHam ħ m Ω K φ
      (PhyslibQuantumMechanics.Bragg.planeWave (k₀ + ↑n * K)) x =
    ↑(PhyslibQuantumMechanics.Bragg.kinetic ħ m (k₀ + ↑n * K)) *
        PhyslibQuantumMechanics.Bragg.planeWave (k₀ + ↑n * K) x +
      ↑(ħ * Ω / 2) *
        (PhyslibQuantumMechanics.Bragg.ph φ *
            PhyslibQuantumMechanics.Bragg.planeWave (k₀ + ↑(n + 1) * K) x +
          PhyslibQuantumMechanics.Bragg.ph (-φ) *
            PhyslibQuantumMechanics.Bragg.planeWave (k₀ + ↑(n - 1) * K) x)
```

### `PhyslibQuantumMechanics.Bragg.kinetic_eq_iff`

**The Bragg condition**: `|k₀⟩` and `|k₀ + K⟩` have the same kinetic energy iff `k₀ = -K/2`.

```lean
theorem PhyslibQuantumMechanics.Bragg.kinetic_eq_iff {ħ m K : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hK : K ≠ 0)
  (k₀ : ℝ) :
  PhyslibQuantumMechanics.Bragg.kinetic ħ m (k₀ + K) =
      PhyslibQuantumMechanics.Bragg.kinetic ħ m k₀ ↔
    k₀ = -K / 2
```

Hypotheses:

- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`
- `hK : K ≠ 0`

### `PhyslibQuantumMechanics.Bragg.braggFreq`

Ladder frequencies near the Bragg condition, for initial wavenumber `k₀ = -K/2 + κ`, measured
from the mean of the two resonant levels: `(ħ/2m)(n(n-1)K² + (2n-1)Kκ)`.

```lean
def PhyslibQuantumMechanics.Bragg.braggFreq (ħ m K κ : ℝ) (n : ℤ) : ℝ
```

Definition:

```lean
noncomputable def braggFreq (ħ m K κ : ℝ) (n : ℤ) : ℝ :=
  ħ / (2 * m) * (n * (n - 1) * K ^ 2 + (2 * n - 1) * K * κ)
```

### `PhyslibQuantumMechanics.Bragg.dopplerDetuning`

The Doppler detuning `Δ = -ħKκ/m` of an atom off resonance by `κ`.

```lean
def PhyslibQuantumMechanics.Bragg.dopplerDetuning (ħ m K κ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def dopplerDetuning (ħ m K κ : ℝ) : ℝ := -(ħ * K * κ / m)
```

### `PhyslibQuantumMechanics.Bragg.kinetic_braggFreq`

The kinetic energies are `ħ·braggFreq n` above a constant common to all levels.

```lean
theorem PhyslibQuantumMechanics.Bragg.kinetic_braggFreq (ħ m K κ : ℝ) (n : ℤ) :
  PhyslibQuantumMechanics.Bragg.kinetic ħ m (-K / 2 + κ + ↑n * K) =
    ħ ^ 2 / (2 * m) * (K ^ 2 / 4 + κ ^ 2) + ħ * PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ n
```

### `PhyslibQuantumMechanics.Bragg.braggFreq_zero`

```lean
theorem PhyslibQuantumMechanics.Bragg.braggFreq_zero (ħ m K κ : ℝ) :
  PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ 0 =
    PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ / 2
```

### `PhyslibQuantumMechanics.Bragg.braggFreq_one`

```lean
theorem PhyslibQuantumMechanics.Bragg.braggFreq_one (ħ m K κ : ℝ) :
  PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ 1 =
    -(PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ / 2)
```

### `PhyslibQuantumMechanics.Bragg.le_abs_braggFreq_neg_one`

The lower neighbour is at least `ħK²/m - 3|Δ|/2` away (in frequency).

```lean
theorem PhyslibQuantumMechanics.Bragg.le_abs_braggFreq_neg_one (ħ m K κ : ℝ) :
  ħ * K ^ 2 / m - 3 / 2 * |PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ| ≤
    |PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ (-1)|
```

### `PhyslibQuantumMechanics.Bragg.le_abs_braggFreq_two`

The upper neighbour is at least `ħK²/m - 3|Δ|/2` away (in frequency).

```lean
theorem PhyslibQuantumMechanics.Bragg.le_abs_braggFreq_two (ħ m K κ : ℝ) :
  ħ * K ^ 2 / m - 3 / 2 * |PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ| ≤
    |PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ 2|
```

## B. A stability estimate

### `PhyslibQuantumMechanics.Bragg.norm_le_of_re_inner_le`

If `Re⟨e, e'⟩ ≤ ε‖e‖` along a differentiable curve then `‖e(t)‖ ≤ ‖e(0)‖ + εt`.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_le_of_re_inner_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {e e' : ℝ → E} {ε : ℝ} (hε : 0 ≤ ε)
  (he : ∀ (t : ℝ), HasDerivAt e (e' t) t) (h : ∀ (t : ℝ), (inner ℂ (e t) (e' t)).re ≤ ε * ‖e t‖)
  {t : ℝ} (ht : 0 ≤ t) : ‖e t‖ ≤ ‖e 0‖ + ε * t
```

Hypotheses:

- `hε : 0 ≤ ε`
- `he : ∀ (t : ℝ), HasDerivAt e (e' t) t`
- `h : ∀ (t : ℝ), (inner ℂ (e t) (e' t)).re ≤ ε * ‖e t‖`
- `ht : 0 ≤ t`

## C. The infinite ladder

### `PhyslibQuantumMechanics.Bragg.Ladder`

Square-summable amplitudes `c : ℤ → ℂ` of the plane waves `|n⟩`.

```lean
abbrev PhyslibQuantumMechanics.Bragg.Ladder : AddSubgroup (PreLp fun x => ℂ)
```

Definition:

```lean
noncomputable abbrev Ladder := lp (fun _ : ℤ => ℂ) 2
```

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution`

`ψ` solves the ladder equations
`i ψₙ' = ωₙ ψₙ + (Ω/2)(e^{iφ} ψₙ₋₁ + e^{-iφ} ψₙ₊₁)` in `ℓ²(ℤ)` (energies in units of `ħ`).

```lean
def PhyslibQuantumMechanics.Bragg.IsLadderSolution (ω : ℤ → ℝ) (Ω φ : ℝ)
  (ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder) : Prop
```

Definition:

```lean
def IsLadderSolution (ω : ℤ → ℝ) (Ω φ : ℝ) (ψ : ℝ → Ladder) : Prop :=
  ∃ η : ℝ → Ladder, ∀ t, HasDerivAt ψ (η t) t ∧ ∀ n : ℤ,
    I * η t n = (ω n : ℂ) * ψ t n + ((Ω / 2 : ℝ) : ℂ) * ph φ * ψ t (n - 1) +
      ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * ψ t (n + 1)
```

### `PhyslibQuantumMechanics.Bragg.summable_norm_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.summable_norm_sq (e : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  Summable fun n => ‖↑e n‖ ^ 2
```

### `PhyslibQuantumMechanics.Bragg.hasSum_norm_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.hasSum_norm_sq (e : ↥PhyslibQuantumMechanics.Bragg.Ladder) :
  HasSum (fun n => ‖↑e n‖ ^ 2) (‖e‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.im_inner_ladder`

The ladder Hamiltonian is symmetric: `⟨e, He⟩` is real whenever `He ∈ ℓ²`.

```lean
theorem PhyslibQuantumMechanics.Bragg.im_inner_ladder {e g : ↥PhyslibQuantumMechanics.Bragg.Ladder} {w : ℂ}
  {ω : ℤ → ℝ}
  (hg : ∀ (n : ℤ), ↑g n = ↑(ω n) * ↑e n + w * ↑e (n - 1) + (starRingEnd ℂ) w * ↑e (n + 1)) :
  (inner ℂ e g).im = 0
```

Hypotheses:

- `hg : ∀ (n : ℤ), ↑g n = ↑(ω n) * ↑e n + w * ↑e (n - 1) + (starRingEnd ℂ) w * ↑e (n + 1)`

### `PhyslibQuantumMechanics.Bragg.embed`

The amplitudes `a = (a₀, a₁)` placed in the two resonant states.

```lean
def PhyslibQuantumMechanics.Bragg.embed (a : PhyslibQuantumMechanics.Rabi.State) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def embed (a : State) : Ladder := lp.single 2 0 (a 0) + lp.single 2 1 (a 1)
```

### `PhyslibQuantumMechanics.Bragg.single_apply'`

```lean
theorem PhyslibQuantumMechanics.Bragg.single_apply' (i n : ℤ) (z : ℂ) :
  ↑(lp.single 2 i z) n = if n = i then z else 0
```

### `PhyslibQuantumMechanics.Bragg.embed_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.embed_apply (a : PhyslibQuantumMechanics.Rabi.State) (n : ℤ) :
  ↑(PhyslibQuantumMechanics.Bragg.embed a) n = (if n = 0 then a 0 else 0) + if n = 1 then a 1 else 0
```

### `PhyslibQuantumMechanics.Bragg.embed_zero_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.embed_zero_apply (a : PhyslibQuantumMechanics.Rabi.State) :
  ↑(PhyslibQuantumMechanics.Bragg.embed a) 0 = a 0
```

### `PhyslibQuantumMechanics.Bragg.embed_one_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.embed_one_apply (a : PhyslibQuantumMechanics.Rabi.State) :
  ↑(PhyslibQuantumMechanics.Bragg.embed a) 1 = a 1
```

### `PhyslibQuantumMechanics.Bragg.norm_sq_of_support`

The norm of a finitely supported ladder vector.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sq_of_support {v : ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (s : Finset ℤ) (h : ∀ n ∉ s, ↑v n = 0) : ‖v‖ ^ 2 = ∑ n ∈ s, ‖↑v n‖ ^ 2
```

Hypotheses:

- `h : ∀ n ∉ s, ↑v n = 0`

### `PhyslibQuantumMechanics.Bragg.norm_embed_sq`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_embed_sq (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.embed a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2
```

## D. The first-order dressed state and its residual

### `PhyslibQuantumMechanics.Bragg.chi`

First-order admixture of the neighbours `|-1⟩`, `|2⟩`.

```lean
def PhyslibQuantumMechanics.Bragg.chi (ω : ℤ → ℝ) (Ω φ : ℝ) (a : PhyslibQuantumMechanics.Rabi.State) :
  ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def chi (ω : ℤ → ℝ) (Ω φ : ℝ) (a : State) : Ladder :=
  lp.single 2 (-1) (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) / ω (-1)) * a 0) +
    lp.single 2 2 (-(((Ω / 2 : ℝ) : ℂ) * ph φ / ω 2) * a 1)
```

### `PhyslibQuantumMechanics.Bragg.chi_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.chi_apply (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Rabi.State) (n : ℤ) :
  ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a) n =
    (if n = -1 then -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) / ↑(ω (-1))) * a 0 else 0) +
      if n = 2 then -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ / ↑(ω 2)) * a 1 else 0
```

### `PhyslibQuantumMechanics.Bragg.norm_coef_le`

Coefficients of size `(|Ω|/2)/δ`.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_coef_le {Ω φ «δ» x : ℝ} (hδ : 0 < «δ») (hx : «δ» ≤ |x|) :
  ‖-(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ / ↑x)‖ ≤ |Ω| / (2 * «δ»)
```

Hypotheses:

- `hδ : 0 < «δ»`
- `hx : «δ» ≤ |x|`

### `PhyslibQuantumMechanics.Bragg.norm_chi_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_chi_le {ω : ℤ → ℝ} {Ω «δ» : ℝ} (φ : ℝ) (hδ : 0 < «δ»)
  (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|) (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.chi ω Ω φ a‖ ≤
    |Ω| / (2 * «δ») * ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hδ : 0 < «δ»`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`

### `PhyslibQuantumMechanics.Bragg.resid`

What is left over when the dressed state is put into the ladder equations. Here `a'` stands
for the time derivative of the two-level amplitudes `a`.

```lean
def PhyslibQuantumMechanics.Bragg.resid (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a a' : PhyslibQuantumMechanics.Rabi.State) : ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def resid (ω : ℤ → ℝ) (Ω φ : ℝ) (a a' : State) : Ladder :=
  lp.single 2 0 (-(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a (-1))) +
    lp.single 2 1 (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a 2)) +
    lp.single 2 (-1) (I * chi ω Ω φ a' (-1)) + lp.single 2 2 (I * chi ω Ω φ a' 2) +
    lp.single 2 (-2) (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * chi ω Ω φ a (-1))) +
    lp.single 2 3 (-(((Ω / 2 : ℝ) : ℂ) * ph φ * chi ω Ω φ a 2))
```

### `PhyslibQuantumMechanics.Bragg.resid_apply`

```lean
theorem PhyslibQuantumMechanics.Bragg.resid_apply (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a a' : PhyslibQuantumMechanics.Rabi.State) (n : ℤ) :
  ↑(PhyslibQuantumMechanics.Bragg.resid ω Ω φ a a') n =
    (((((if n = 0 then
                -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ *
                    ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a) (-1))
              else 0) +
              if n = 1 then
                -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) *
                    ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a) 2)
              else 0) +
            if n = -1 then Complex.I * ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a') (-1) else 0) +
          if n = 2 then Complex.I * ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a') 2 else 0) +
        if n = -2 then
          -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) *
              ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a) (-1))
        else 0) +
      if n = 3 then
        -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ *
            ↑(PhyslibQuantumMechanics.Bragg.chi ω Ω φ a) 2)
      else 0
```

### `PhyslibQuantumMechanics.Bragg.dressed_eq`

The dressed state solves the ladder equations up to `resid`.

```lean
theorem PhyslibQuantumMechanics.Bragg.dressed_eq {ω : ℤ → ℝ} {Ω Δ φ : ℝ} (h0 : ω 0 = Δ / 2)
  (h1 : ω 1 = -(Δ / 2)) (hm : ω (-1) ≠ 0) (h2 : ω 2 ≠ 0) {a a' : PhyslibQuantumMechanics.Rabi.State}
  (ha : a' = (PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.ham 1 Ω Δ φ)) a)
  (n : ℤ) :
  Complex.I *
      ↑(PhyslibQuantumMechanics.Bragg.embed a' + PhyslibQuantumMechanics.Bragg.chi ω Ω φ a') n =
    ↑(ω n) *
            ↑(PhyslibQuantumMechanics.Bragg.embed a + PhyslibQuantumMechanics.Bragg.chi ω Ω φ a) n +
          ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ *
            ↑(PhyslibQuantumMechanics.Bragg.embed a + PhyslibQuantumMechanics.Bragg.chi ω Ω φ a)
              (n - 1) +
        ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) *
          ↑(PhyslibQuantumMechanics.Bragg.embed a + PhyslibQuantumMechanics.Bragg.chi ω Ω φ a)
            (n + 1) +
      ↑(PhyslibQuantumMechanics.Bragg.resid ω Ω φ a a') n
```

Hypotheses:

- `h0 : ω 0 = Δ / 2`
- `h1 : ω 1 = -(Δ / 2)`
- `hm : ω (-1) ≠ 0`
- `h2 : ω 2 ≠ 0`
- `ha : a' = (PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.ham 1 Ω Δ φ)) a`

### `PhyslibQuantumMechanics.Bragg.norm_embed_gen_sq`

The two-level Hamiltonian stretches every vector by the factor `W/2`.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_embed_gen_sq (Ω Δ φ : ℝ)
  (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.embed
          ((PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.ham 1 Ω Δ φ))
            a)‖ ^
      2 =
    (Ω ^ 2 + Δ ^ 2) / 4 * ‖PhyslibQuantumMechanics.Bragg.embed a‖ ^ 2
```

### `PhyslibQuantumMechanics.Bragg.norm_resid_le`

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_resid_le {ω : ℤ → ℝ} {Ω «δ» : ℝ} (Δ φ : ℝ) (hδ : 0 < «δ»)
  (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|) (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.resid ω Ω φ a
        ((PhyslibQuantumMechanics.Dynamics.gen 1 (PhyslibQuantumMechanics.Bragg.ham 1 Ω Δ φ)) a)‖ ≤
    |Ω| / (2 * «δ») * (√(3 * Ω ^ 2 + Δ ^ 2) / 2) * ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hδ : 0 < «δ»`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`

## E. The two-level reduction

### `PhyslibQuantumMechanics.Bragg.hasDerivAt_embed_add_chi`

`embed` and `chi` commute with time derivatives.

```lean
theorem PhyslibQuantumMechanics.Bragg.hasDerivAt_embed_add_chi (ω : ℤ → ℝ) (Ω φ : ℝ)
  {p : ℝ → PhyslibQuantumMechanics.Rabi.State} {p' : PhyslibQuantumMechanics.Rabi.State} {t : ℝ}
  (hp : HasDerivAt p p' t) :
  HasDerivAt
    (fun s =>
      PhyslibQuantumMechanics.Bragg.embed (p s) + PhyslibQuantumMechanics.Bragg.chi ω Ω φ (p s))
    (PhyslibQuantumMechanics.Bragg.embed p' + PhyslibQuantumMechanics.Bragg.chi ω Ω φ p') t
```

Hypotheses:

- `hp : HasDerivAt p p' t`

### `PhyslibQuantumMechanics.Bragg.norm_embed_pulse`

The two-level pulse conserves the norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_embed_pulse {Ω Δ : ℝ} (φ t : ℝ) (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
  (a : PhyslibQuantumMechanics.Rabi.State) :
  ‖PhyslibQuantumMechanics.Bragg.embed ((PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec a)‖ =
    ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`

### `PhyslibQuantumMechanics.Bragg.norm_sub_pulse_le`

**Two-level reduction of Bragg diffraction.** Let `ψ` be any solution of the infinite ladder
equations that starts in the two resonant states, `ψ(0) = a₀|0⟩ + a₁|1⟩`. Let the resonant levels
be at `±Δ/2` after subtracting the common energy and the two neighbouring frequencies have magnitude at least `δ`. Then the two-level pulse is correct
up to `(|Ω|/δ)(1 + t√(3Ω² + Δ²)/4)`, in norm.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_pulse_le {ω : ℤ → ℝ} {Ω Δ φ «δ» : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
  (hδ : 0 < «δ») (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|)
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  {a : PhyslibQuantumMechanics.Rabi.State} (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a)
  {t : ℝ} (ht : 0 ≤ t) :
  ‖ψ t -
        PhyslibQuantumMechanics.Bragg.embed
          ((PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t).mulVec a)‖ ≤
    |Ω| / «δ» * (1 + t * √(3 * Ω ^ 2 + Δ ^ 2) / 4) * ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hδ : 0 < «δ»`
- `h0 : ω 0 = Δ / 2`
- `h1 : ω 1 = -(Δ / 2)`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.leakage_le`

**Leakage.** The total population outside the two resonant states is at most the square of the
bound of `norm_sub_pulse_le`.

```lean
theorem PhyslibQuantumMechanics.Bragg.leakage_le {ω : ℤ → ℝ} {Ω Δ φ «δ» : ℝ} (hW : Ω ^ 2 + Δ ^ 2 ≠ 0)
  (hδ : 0 < «δ») (h0 : ω 0 = Δ / 2) (h1 : ω 1 = -(Δ / 2)) (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|)
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  {a : PhyslibQuantumMechanics.Rabi.State} (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a)
  {t : ℝ} (ht : 0 ≤ t) :
  (∑' (n : ℤ), if n = 0 ∨ n = 1 then 0 else ‖↑(ψ t) n‖ ^ 2) ≤
    (|Ω| / «δ» * (1 + t * √(3 * Ω ^ 2 + Δ ^ 2) / 4) * ‖PhyslibQuantumMechanics.Bragg.embed a‖) ^ 2
```

Hypotheses:

- `hW : Ω ^ 2 + Δ ^ 2 ≠ 0`
- `hδ : 0 < «δ»`
- `h0 : ω 0 = Δ / 2`
- `h1 : ω 1 = -(Δ / 2)`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.norm_sub_pulse_le_of_pi`

**Resonant pulses up to a π pulse.** With `Δ = 0` and `|Ω| t ≤ π` the error of the two-level
pulse is at most `(|Ω|/δ)(1 + π√3/4)`: small when the Rabi frequency is small compared with the
distance `δ` to the neighbouring levels (Bragg regime).

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_pulse_le_of_pi {ω : ℤ → ℝ} {Ω φ «δ» : ℝ} (hΩ : Ω ≠ 0)
  (hδ : 0 < «δ») (h0 : ω 0 = 0) (h1 : ω 1 = 0) (hm : «δ» ≤ |ω (-1)|) (h2 : «δ» ≤ |ω 2|)
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  {a : PhyslibQuantumMechanics.Rabi.State} (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a)
  {t : ℝ} (ht : 0 ≤ t) (hπ : |Ω| * t ≤ Real.pi) :
  ‖ψ t -
        PhyslibQuantumMechanics.Bragg.embed
          ((PhyslibQuantumMechanics.Bragg.pulse Ω 0 φ t).mulVec a)‖ ≤
    |Ω| / «δ» * (1 + Real.pi * √3 / 4) * ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hΩ : Ω ≠ 0`
- `hδ : 0 < «δ»`
- `h0 : ω 0 = 0`
- `h1 : ω 1 = 0`
- `hm : «δ» ≤ |ω (-1)|`
- `h2 : «δ» ≤ |ω 2|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `ht : 0 ≤ t`
- `hπ : |Ω| * t ≤ Real.pi`

### `PhyslibQuantumMechanics.Bragg.norm_sub_pulse_le_bragg`

**The reduction for an atom in a lattice.** The ladder energies of an atom with initial
wavenumber `-K/2 + κ` satisfy the hypotheses of `norm_sub_pulse_le` with detuning
`Δ = -ħKκ/m` and gap `δ = ħK²/m - 3|Δ|/2`.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_pulse_le_bragg {ħ m K κ Ω φ : ℝ} (hΩ : Ω ≠ 0)
  (hδ : 0 < ħ * K ^ 2 / m - 3 / 2 * |PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ|)
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ :
    PhyslibQuantumMechanics.Bragg.IsLadderSolution (PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ)
      Ω φ ψ)
  {a : PhyslibQuantumMechanics.Rabi.State} (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a)
  {t : ℝ} (ht : 0 ≤ t) :
  ‖ψ t -
        PhyslibQuantumMechanics.Bragg.embed
          ((PhyslibQuantumMechanics.Bragg.pulse Ω
                (PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ) φ t).mulVec
            a)‖ ≤
    |Ω| / (ħ * K ^ 2 / m - 3 / 2 * |PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ|) *
        (1 + t * √(3 * Ω ^ 2 + PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ ^ 2) / 4) *
      ‖PhyslibQuantumMechanics.Bragg.embed a‖
```

Hypotheses:

- `hΩ : Ω ≠ 0`
- `hδ : 0 < ħ * K ^ 2 / m - 3 / 2 * |PhyslibQuantumMechanics.Bragg.dopplerDetuning ħ m K κ|`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution (PhyslibQuantumMechanics.Bragg.braggFreq ħ m K κ) Ω φ ψ`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.embed a`
- `ht : 0 ≤ t`
