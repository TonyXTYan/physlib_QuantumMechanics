# Cutting off the Bragg ladder

Module `PhyslibQuantumMechanics.Dynamics.LadderCutoff`, source [`PhyslibQuantumMechanics/Dynamics/LadderCutoff.lean`](../../../PhyslibQuantumMechanics/Dynamics/LadderCutoff.lean).

## Overview

For a constant nearest-neighbour drive, how much error is made by keeping only the
momentum states from `l` to `u`? Extend the finite solution by zero and put it into
the full ladder equation. Only two equations can fail, at `l - 1` and `u + 1`. Their
residuals depend on the two retained edge amplitudes, both available from the
finite calculation.

## Key results

* `IsLadderSolution.norm_sub_eq` and `IsLadderSolution.unique` give stability and
  uniqueness on the full ladder for arbitrary real diagonal frequencies.
* `isCutoffSolution_evol` gives the finite solution by a matrix exponential.
* `cutoff_eq` and `norm_cutoffResidual` give the residual and its exact norm.
* `norm_sub_cutoff_le_add` bounds the state error at `t ≥ 0` by the initial error plus
  `|Ω|/2` times the integral of `√(|a_l|² + |a_u|²)` from `0` to `t`. No gap
  assumption is needed. For matching initial states, `norm_sub_cutoff_le` gives the
  integral bound and `norm_sub_cutoff_le_of_edge_le` uses a uniform edge bound.
* `cutoff_leakage_le` bounds the total population outside the retained interval.
* `norm_sub_cutoff_le_of_deriv` also allows a smooth approximate trajectory. It adds
  the integral of the error in the finite equations to the truncation bound.

## Hypotheses

The diagonal frequencies are real, and the frequencies and drive are constant in time.
The interval of retained rungs is nonempty. A numerical calculation still needs to control
the residual between steps, rounding and the evaluation of the integrals.

## Stability for the full ladder

### `PhyslibQuantumMechanics.Bragg.re_inner_error`

The real inner product that drives the change of squared distance depends only on the residual.

```lean
theorem PhyslibQuantumMechanics.Bragg.re_inner_error {ω : ℤ → ℝ} {Ω φ : ℝ}
  {x y dx dy ρ : ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hx :
    ∀ (n : ℤ),
      Complex.I * ↑dx n =
        ↑(ω n) * ↑x n + ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ * ↑x (n - 1) +
          ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) * ↑x (n + 1))
  (hy :
    ∀ (n : ℤ),
      Complex.I * ↑dy n =
        ↑(ω n) * ↑y n + ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ * ↑y (n - 1) +
            ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) * ↑y (n + 1) +
          ↑ρ n) :
  (inner ℂ (x - y) (dx - dy)).re = -(inner ℂ (x - y) ρ).im
```

Hypotheses:

- `hx : ∀ (n : ℤ), Complex.I * ↑dx n = ↑(ω n) * ↑x n + ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ * ↑x (n - 1) + ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) * ↑x (n + 1)`
- `hy : ∀ (n : ℤ), Complex.I * ↑dy n = ↑(ω n) * ↑y n + ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ * ↑y (n - 1) + ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) * ↑y (n + 1) + ↑ρ n`

### `PhyslibQuantumMechanics.Bragg.error_sq_deriv`

Derivative of the squared ladder norm, with no division by the norm at zero.

```lean
theorem PhyslibQuantumMechanics.Bragg.error_sq_deriv {e : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  {z : ↥PhyslibQuantumMechanics.Bragg.Ladder} {s : ℝ} (h : HasDerivAt e z s) :
  HasDerivAt (fun t => ‖e t‖ ^ 2) (2 * (inner ℂ (e s) z).re) s
```

Hypotheses:

- `h : HasDerivAt e z s`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.norm_sub_eq`

Two solutions of the same full ladder equations stay the same distance apart.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.norm_sub_eq {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ χ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hχ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ χ) (t : ℝ) : ‖ψ t - χ t‖ = ‖ψ 0 - χ 0‖
```

Hypotheses:

- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hχ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ χ`

### `PhyslibQuantumMechanics.Bragg.IsLadderSolution.unique`

A differentiable solution of the infinite ladder is determined by its initial state.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsLadderSolution.unique {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ χ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (hχ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ χ) (hi : ψ 0 = χ 0) : ψ = χ
```

Hypotheses:

- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `hχ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ χ`
- `hi : ψ 0 = χ 0`

## Finite interval and zero extension

### `PhyslibQuantumMechanics.Bragg.CutoffState`

Amplitudes on the retained momentum states `l, …, u`.

```lean
abbrev PhyslibQuantumMechanics.Bragg.CutoffState (l u : ℤ) : Type
```

Definition:

```lean
abbrev CutoffState (l u : ℤ) := Set.Icc l u → ℂ
```

### `PhyslibQuantumMechanics.Bragg.cutoffEmbed`

Extend the retained amplitudes to `ℓ²(ℤ)` by zero.

```lean
def PhyslibQuantumMechanics.Bragg.cutoffEmbed {l u : ℤ} :
  PhyslibQuantumMechanics.Bragg.CutoffState l u →L[ℂ] ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def cutoffEmbed : CutoffState l u →L[ℂ] Ladder :=
  ∑ i : Set.Icc l u, (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i.val).comp
    (ContinuousLinearMap.proj i)
```

### `PhyslibQuantumMechanics.Bragg.cutoffEmbed_apply`

At each retained rung the extension agrees with the finite state. All other amplitudes vanish.

```lean
theorem PhyslibQuantumMechanics.Bragg.cutoffEmbed_apply {l u : ℤ}
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) (n : ℤ) :
  ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed a) n = if h : n ∈ Set.Icc l u then a ⟨n, h⟩ else 0
```

### `PhyslibQuantumMechanics.Bragg.cutoffHamiltonian`

The tridiagonal Hamiltonian on the retained interval, with zero exterior amplitudes.

```lean
def PhyslibQuantumMechanics.Bragg.cutoffHamiltonian {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ) :
  PhyslibQuantumMechanics.Bragg.CutoffState l u →L[ℂ] PhyslibQuantumMechanics.Bragg.CutoffState l u
```

Definition:

```lean
noncomputable def cutoffHamiltonian (ω : ℤ → ℝ) (Ω φ : ℝ) :
    CutoffState l u →L[ℂ] CutoffState l u :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a i => (ω i.val : ℂ) * a i +
        ((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a (i.val - 1) +
        ((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a (i.val + 1)
      map_add' := by
        intro a b
        funext i
        simp only [map_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c a
        funext i
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
```

### `PhyslibQuantumMechanics.Bragg.IsCutoffSolution`

The finite ladder Schrödinger equation, in frequency units.

```lean
def PhyslibQuantumMechanics.Bragg.IsCutoffSolution {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u) : Prop
```

Definition:

```lean
def IsCutoffSolution (ω : ℤ → ℝ) (Ω φ : ℝ) (a : ℝ → CutoffState l u) : Prop :=
  ∀ t, HasDerivAt a (gen 1 (cutoffHamiltonian ω Ω φ) (a t)) t
```

### `PhyslibQuantumMechanics.Bragg.isCutoffSolution_evol`

Every finite initial vector gives a solution by exponentiating the finite Hamiltonian.

```lean
theorem PhyslibQuantumMechanics.Bragg.isCutoffSolution_evol {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ fun t =>
    (PhyslibQuantumMechanics.Dynamics.evol 1 (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ)
        t)
      a
```

## The residual lives at the first omitted sites

### `PhyslibQuantumMechanics.Bragg.cutoffResidual`

The two exterior terms of `i ∂ₜ a - H a` for the zero extension.

```lean
def PhyslibQuantumMechanics.Bragg.cutoffResidual {l u : ℤ} (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) : ↥PhyslibQuantumMechanics.Bragg.Ladder
```

Definition:

```lean
noncomputable def cutoffResidual (Ω φ : ℝ) (a : CutoffState l u) : Ladder :=
  lp.single 2 (l - 1) (-(((Ω / 2 : ℝ) : ℂ) * ph (-φ) * cutoffEmbed a l)) +
    lp.single 2 (u + 1) (-(((Ω / 2 : ℝ) : ℂ) * ph φ * cutoffEmbed a u))
```

### `PhyslibQuantumMechanics.Bragg.cutoffResidual_apply`

Only the equations one rung beyond either edge receive a residual.

```lean
theorem PhyslibQuantumMechanics.Bragg.cutoffResidual_apply {l u : ℤ} (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) (n : ℤ) :
  ↑(PhyslibQuantumMechanics.Bragg.cutoffResidual Ω φ a) n =
    (if n = l - 1 then
        -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) *
            ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed a) l)
      else 0) +
      if n = u + 1 then
        -(↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ *
            ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed a) u)
      else 0
```

### `PhyslibQuantumMechanics.Bragg.cutoff_eq`

The embedded finite generator satisfies the full ladder equation with the two
exterior residuals.

```lean
theorem PhyslibQuantumMechanics.Bragg.cutoff_eq {l u : ℤ} (ω : ℤ → ℝ) (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) (n : ℤ) :
  Complex.I *
      ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed
            ((PhyslibQuantumMechanics.Dynamics.gen 1
                (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
              a))
        n =
    ↑(ω n) * ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed a) n +
          ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph φ *
            ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed a) (n - 1) +
        ↑(Ω / 2) * PhyslibQuantumMechanics.Bragg.ph (-φ) *
          ↑(PhyslibQuantumMechanics.Bragg.cutoffEmbed a) (n + 1) +
      ↑(PhyslibQuantumMechanics.Bragg.cutoffResidual Ω φ a) n
```

### `PhyslibQuantumMechanics.Bragg.edgeNorm`

Euclidean norm of the two retained edge amplitudes. For a one-site interval
the same site feeds two different exterior sites, so it contributes twice.

```lean
def PhyslibQuantumMechanics.Bragg.edgeNorm {l u : ℤ}
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) : ℝ
```

Definition:

```lean
noncomputable def edgeNorm (a : CutoffState l u) : ℝ :=
  Real.sqrt (‖cutoffEmbed a l‖ ^ 2 + ‖cutoffEmbed a u‖ ^ 2)
```

### `PhyslibQuantumMechanics.Bragg.norm_cutoffResidual`

Exact size of the defect. It is independent of the phase and the diagonal energies.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_cutoffResidual {l u : ℤ} (hlu : l ≤ u) (Ω φ : ℝ)
  (a : PhyslibQuantumMechanics.Bragg.CutoffState l u) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffResidual Ω φ a‖ =
    |Ω| / 2 * PhyslibQuantumMechanics.Bragg.edgeNorm a
```

Hypotheses:

- `hlu : l ≤ u`

### `PhyslibQuantumMechanics.Bragg.continuous_edgeNorm`

The Euclidean norm of the two edge amplitudes varies continuously with the finite state.

```lean
theorem PhyslibQuantumMechanics.Bragg.continuous_edgeNorm {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hc : Continuous a) :
  Continuous fun t => PhyslibQuantumMechanics.Bragg.edgeNorm (a t)
```

Hypotheses:

- `hc : Continuous a`

### `PhyslibQuantumMechanics.Bragg.IsCutoffSolution.continuous_edgeNorm`

The edge norm of a finite solution is continuous throughout the pulse.

```lean
theorem PhyslibQuantumMechanics.Bragg.IsCutoffSolution.continuous_edgeNorm {ω : ℤ → ℝ} {Ω φ : ℝ} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u}
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a) :
  Continuous fun t => PhyslibQuantumMechanics.Bragg.edgeNorm (a t)
```

Hypotheses:

- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`

## Integrating the error estimate

### `PhyslibQuantumMechanics.Bragg.norm_le_integral`

Smooth the norm at zero and subtract the accumulated residual. The resulting
function is nonincreasing, even where the error vanishes.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_le_integral {e e' : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  {ε : ℝ → ℝ} (hε : Continuous ε) (hn : ∀ (s : ℝ), 0 ≤ ε s) (he : ∀ (s : ℝ), HasDerivAt e (e' s) s)
  (hb : ∀ (s : ℝ), (inner ℂ (e s) (e' s)).re ≤ ε s * ‖e s‖) {t : ℝ} (ht : 0 ≤ t) :
  ‖e t‖ ≤ ‖e 0‖ + ∫ (s : ℝ) in 0..t, ε s
```

Hypotheses:

- `hε : Continuous ε`
- `hn : ∀ (s : ℝ), 0 ≤ ε s`
- `he : ∀ (s : ℝ), HasDerivAt e (e' s) s`
- `hb : ∀ (s : ℝ), (inner ℂ (e s) (e' s)).re ≤ ε s * ‖e s‖`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_of_deriv`

For a differentiable finite trajectory with continuous derivative, the error is at most
the initial mismatch plus two integrated terms. The edge amplitudes measure truncation, while
the deviation of `da` from the finite generator measures error within the retained rungs.
The latter uses the Euclidean norm via zero extension.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_of_deriv {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hlu : l ≤ u)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  {da : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (ha : ∀ (s : ℝ), HasDerivAt a (da s) s)
  (hc : Continuous da) {t : ℝ} (ht : 0 ≤ t) :
  ‖ψ t - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤
    ‖ψ 0 - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)‖ +
      ∫ (s : ℝ) in 0..t,
        |Ω| / 2 * PhyslibQuantumMechanics.Bragg.edgeNorm (a s) +
          ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed
              (da s -
                (PhyslibQuantumMechanics.Dynamics.gen 1
                    (PhyslibQuantumMechanics.Bragg.cutoffHamiltonian ω Ω φ))
                  (a s))‖
```

Hypotheses:

- `hlu : l ≤ u`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `ha : ∀ (s : ℝ), HasDerivAt a (da s) s`
- `hc : Continuous da`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_add`

**Truncation error for the Bragg ladder.** The distance between the full state
and the zero-extended finite state grows by at most `|Ω|/2` times the integrated edge norm.
The two initial states may differ.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_add {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hlu : l ≤ u)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a) {t : ℝ} (ht : 0 ≤ t) :
  ‖ψ t - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤
    ‖ψ 0 - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)‖ +
      |Ω| / 2 * ∫ (s : ℝ) in 0..t, PhyslibQuantumMechanics.Bragg.edgeNorm (a s)
```

Hypotheses:

- `hlu : l ≤ u`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le`

For identical initial states the entire error is bounded by the integrated
amplitudes at the two retained edges.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hlu : l ≤ u)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)) {t : ℝ} (ht : 0 ≤ t) :
  ‖ψ t - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤
    |Ω| / 2 * ∫ (s : ℝ) in 0..t, PhyslibQuantumMechanics.Bragg.edgeNorm (a s)
```

Hypotheses:

- `hlu : l ≤ u`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)`
- `ht : 0 ≤ t`

### `PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_of_edge_le`

If the edge norm stays below `B` during the pulse, the error is at most
`|Ω| t B / 2` for identical initial states.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_cutoff_le_of_edge_le {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hlu : l ≤ u)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)) {t B : ℝ} (ht : 0 ≤ t)
  (hB : ∀ s ∈ Set.Icc 0 t, PhyslibQuantumMechanics.Bragg.edgeNorm (a s) ≤ B) :
  ‖ψ t - PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤ |Ω| / 2 * (t * B)
```

Hypotheses:

- `hlu : l ≤ u`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)`
- `ht : 0 ≤ t`
- `hB : ∀ s ∈ Set.Icc 0 t, PhyslibQuantumMechanics.Bragg.edgeNorm (a s) ≤ B`

### `PhyslibQuantumMechanics.Bragg.cutoff_leakage_le`

The population outside the retained interval is at most the square of the
state error bound when the initial state is supported in the interval.

```lean
theorem PhyslibQuantumMechanics.Bragg.cutoff_leakage_le {ω : ℤ → ℝ} {Ω φ : ℝ}
  {ψ : ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u} (hlu : l ≤ u)
  (hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a)
  (hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)) {t : ℝ} (ht : 0 ≤ t) :
  (∑' (n : ℤ), if n ∈ Set.Icc l u then 0 else ‖↑(ψ t) n‖ ^ 2) ≤
    (|Ω| / 2 * ∫ (s : ℝ) in 0..t, PhyslibQuantumMechanics.Bragg.edgeNorm (a s)) ^ 2
```

Hypotheses:

- `hlu : l ≤ u`
- `hψ : PhyslibQuantumMechanics.Bragg.IsLadderSolution ω Ω φ ψ`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `hi : ψ 0 = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)`
- `ht : 0 ≤ t`
