# The mass shell of a relativistic particle on a line, and its rapidity

Module `PhyslibQuantumMechanics.ReferenceFrames.MassShell`, source [`PhyslibQuantumMechanics/ReferenceFrames/MassShell.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/MassShell.lean).

## Overview

A free particle of mass `m` that moves along one line has the momentum `p` and the energy
`E(p) = √((pc)² + (mc²)²)`. Its states are square-integrable for the measure `dp / E(p)`, which is the
same for every observer. With the rapidity `η`, where `p = m c sinh η`, that measure is `dη` up to a
constant, and a Lorentz boost is a shift of `η`.

## Key results

* `energy_momentum` : `E(m c sinh η) = m c² cosh η`.
* `shell`, `measurePreserving_rapidity` : **the invariant measure `c dp / E(p)` is the measure `dη`.**
* `boost_momentum`, `boost_energy` : Physlib's Lorentz boost with the velocity `tanh χ` takes the
  particle of rapidity `η` to the one of rapidity `η - χ`.
* `transport` : a bijection that keeps the measure gives a unitary between the two `L²` spaces.

## Hypotheses

The mass and the speed of light are positive. A particle without mass has no rest frame, and is not
covered.

## A. Energy, momentum and rapidity

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy`

The energy of a free particle of mass `m` and momentum `p`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy (m c p : ℝ) : ℝ
```

Definition:

```lean
noncomputable def energy (m c p : ℝ) : ℝ := √((p * c) ^ 2 + (m * c ^ 2) ^ 2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum`

The momentum of a particle of mass `m` and rapidity `η`. Its velocity is `c tanh η`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum (m c η : ℝ) : ℝ
```

Definition:

```lean
noncomputable def momentum (m c η : ℝ) : ℝ := m * c * sinh η
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity`

The rapidity of a particle of mass `m` and momentum `p`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity (m c p : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rapidity (m c p : ℝ) : ℝ := arsinh (p / (m * c))
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy_pos`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy_pos {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
  (p : ℝ) : 0 < PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy_momentum`

**Energy and rapidity**: `E = m c² cosh η`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy_momentum {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (η : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η) =
    m * c ^ 2 * Real.cosh η
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity_momentum`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity_momentum {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (η : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity m c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η) =
    η
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum_rapidity`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum_rapidity {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (p : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity m c p) =
    p
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocity_momentum`

The velocity is `c tanh η = p c² / E`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocity_momentum {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (η : ℝ) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η * c ^ 2 /
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η) =
    c * Real.tanh η
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv`

`rapidity` as a measurable equivalence from momenta to rapidities.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) : ℝ ≃ᵐ ℝ
```

Definition:

```lean
noncomputable def rapidityEquiv (hm : 0 < m) (hc : 0 < c) : ℝ ≃ᵐ ℝ where
  toFun := rapidity m c
  invFun := momentum m c
  left_inv := momentum_rapidity hm hc
  right_inv := rapidity_momentum hm hc
  measurable_toFun := (continuous_arsinh.comp (continuous_id.div_const _)).measurable
  measurable_invFun := (continuous_const.mul continuous_sinh).measurable
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv_apply {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (p : ℝ) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv hm hc) p =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity m c p
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv_symm_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv_symm_apply {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (η : ℝ) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv hm hc).symm η =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

## B. The invariant measure

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell`

**The invariant measure** `c dp / E(p)` on the momenta of a particle of mass `m`. Textbooks use
`dp / (2 E)`, which differs by a constant.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell (m c : ℝ) : MeasureTheory.Measure ℝ
```

Definition:

```lean
noncomputable def shell (m c : ℝ) : Measure ℝ :=
  volume.withDensity fun p => ENNReal.ofReal (c / energy m c p)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.hasDerivAt_rapidity`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.hasDerivAt_rapidity {m c : ℝ} (hm : 0 < m)
  (hc : 0 < c) (p : ℝ) :
  HasDerivAt (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidity m c)
    (c / PhyslibQuantumMechanics.ReferenceFrames.Relativistic.energy m c p) p
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_rapidity`

**The invariant measure is the measure `dη` on rapidities.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.measurePreserving_rapidity {m c : ℝ}
  (hm : 0 < m) (hc : 0 < c) :
  MeasureTheory.MeasurePreserving
    (⇑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rapidityEquiv hm hc))
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell m c) MeasureTheory.volume
```

Hypotheses:

- `hm : 0 < m`
- `hc : 0 < c`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instSFiniteRealShell`

```lean
instance PhyslibQuantumMechanics.ReferenceFrames.Relativistic.instSFiniteRealShell {m c : ℝ} :
  MeasureTheory.SFinite (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell m c)
```

## C. Lorentz boosts are shifts of the rapidity

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.abs_tanh_lt_one'`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.abs_tanh_lt_one' (χ : ℝ) : |Real.tanh χ| < 1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.γ_tanh`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.γ_tanh (χ : ℝ) :
  LorentzGroup.γ (Real.tanh χ) = Real.cosh χ
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boost_momentum`

**The momentum after a boost.** `P` is the energy-momentum vector `(E/c, p)`. In the frame that
moves with the velocity `c tanh χ` the momentum along that axis has the rapidity `η - χ`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boost_momentum {m c : ℝ} {d : ℕ} (i : Fin d)
  (χ η : ℝ) (P : Lorentz.Vector d) (h0 : P.val (Sum.inl 0) = m * c * Real.cosh η)
  (h1 : P.val (Sum.inr i) = PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η) :
  (LorentzGroup.boost i (Real.tanh χ) ⋯ • P).val (Sum.inr i) =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c (η - χ)
```

Hypotheses:

- `h0 : P.val (Sum.inl 0) = m * c * Real.cosh η`
- `h1 : P.val (Sum.inr i) = PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boost_energy`

The energy after a boost, `E'/c = m c cosh (η - χ)`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boost_energy {m c : ℝ} {d : ℕ} (i : Fin d)
  (χ η : ℝ) (P : Lorentz.Vector d) (h0 : P.val (Sum.inl 0) = m * c * Real.cosh η)
  (h1 : P.val (Sum.inr i) = PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η) :
  (LorentzGroup.boost i (Real.tanh χ) ⋯ • P).val (Sum.inl 0) = m * c * Real.cosh (η - χ)
```

Hypotheses:

- `h0 : P.val (Sum.inl 0) = m * c * Real.cosh η`
- `h1 : P.val (Sum.inr i) = PhyslibQuantumMechanics.ReferenceFrames.Relativistic.momentum m c η`

## D. A bijection that keeps the measure gives a unitary

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport`

The unitary `ψ ↦ ψ ∘ e⁻¹` of a bijection that takes the measure `μ` to `ν`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport.{u_1, u_2, u_3} {α : Type u_1}
  {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
  {ν : MeasureTheory.Measure β} {F : Type u_3} [NormedAddCommGroup F] [NormedSpace ℂ F] (e : α ≃ᵐ β)
  (h : MeasureTheory.MeasurePreserving (⇑e) μ ν) :
  ↥(MeasureTheory.Lp F 2 μ) ≃ₗᵢ[ℂ] ↥(MeasureTheory.Lp F 2 ν)
```

Definition:

```lean
noncomputable def transport (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) :
    Lp F 2 μ ≃ₗᵢ[ℂ] Lp F 2 ν where
  toFun := Lp.compMeasurePreservingₗᵢ ℂ e.symm (h.symm e)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := Lp.compMeasurePreserving e h
  left_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    ext1
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm (h.symm e) ψ) h,
      h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ (h.symm e))] with x h1 h2
    simpa using h1.trans h2
  right_inv ψ := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ψ) = ψ
    ext1
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e h ψ) (h.symm e),
      (h.symm e).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ h)] with x h1 h2
    simpa using h1.trans h2
  norm_map' := LinearIsometry.norm_map _
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_ae`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_ae.{u_1, u_2, u_3} {α : Type u_1}
  {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
  {ν : MeasureTheory.Measure β} {F : Type u_3} [NormedAddCommGroup F] [NormedSpace ℂ F] (e : α ≃ᵐ β)
  (h : MeasureTheory.MeasurePreserving (⇑e) μ ν) (ψ : ↥(MeasureTheory.Lp F 2 μ)) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport e h) ψ) =ᵐ[ν] fun y =>
    ↑↑ψ (e.symm y)
```

Hypotheses:

- `h : MeasureTheory.MeasurePreserving (⇑e) μ ν`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_symm_ae`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_symm_ae.{u_1, u_2, u_3}
  {α : Type u_1} {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β]
  {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β} {F : Type u_3} [NormedAddCommGroup F]
  [NormedSpace ℂ F] (e : α ≃ᵐ β) (h : MeasureTheory.MeasurePreserving (⇑e) μ ν)
  (ψ : ↥(MeasureTheory.Lp F 2 ν)) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport e h).symm ψ) =ᵐ[μ] fun x =>
    ↑↑ψ (e x)
```

Hypotheses:

- `h : MeasureTheory.MeasurePreserving (⇑e) μ ν`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_transport`

Two such unitaries in a row.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_transport.{u_1, u_2, u_3, u_4}
  {α : Type u_1} {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β]
  {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β} {F : Type u_3} [NormedAddCommGroup F]
  [NormedSpace ℂ F] {γ : Type u_4} [MeasurableSpace γ] {ρ : MeasureTheory.Measure γ} (e : α ≃ᵐ β)
  (h : MeasureTheory.MeasurePreserving (⇑e) μ ν) (e' : β ≃ᵐ γ)
  (h' : MeasureTheory.MeasurePreserving (⇑e') ν ρ)
  (h'' : MeasureTheory.MeasurePreserving (⇑(e.trans e')) μ ρ) (ψ : ↥(MeasureTheory.Lp F 2 μ)) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport e' h')
      ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport e h) ψ) =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport (e.trans e') h'') ψ
```

Hypotheses:

- `h : MeasureTheory.MeasurePreserving (⇑e) μ ν`
- `h' : MeasureTheory.MeasurePreserving (⇑e') ν ρ`
- `h'' : MeasureTheory.MeasurePreserving (⇑(e.trans e')) μ ρ`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_congr`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport_congr.{u_1, u_2, u_3} {α : Type u_1}
  {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
  {ν : MeasureTheory.Measure β} {F : Type u_3} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {e e' : α ≃ᵐ β} (he : e = e') (h : MeasureTheory.MeasurePreserving (⇑e) μ ν)
  (h' : MeasureTheory.MeasurePreserving (⇑e') μ ν) (ψ : ↥(MeasureTheory.Lp F 2 μ)) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport e h) ψ =
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.transport e' h') ψ
```

Hypotheses:

- `he : e = e'`
- `h : MeasureTheory.MeasurePreserving (⇑e) μ ν`
- `h' : MeasureTheory.MeasurePreserving (⇑e') μ ν`
