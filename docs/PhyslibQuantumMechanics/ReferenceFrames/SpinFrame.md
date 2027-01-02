# What a relativistic particle sees of the spin of another

Module `PhyslibQuantumMechanics.ReferenceFrames.SpinFrame`, source [`PhyslibQuantumMechanics/ReferenceFrames/SpinFrame.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/SpinFrame.lean).

## Overview

The laboratory sees A and B with the four-velocities `a` and `b`, and B has a spin ½. In the rest frame of A,
B has the velocity `L(a)⁻¹ b`, and its spin is turned by the Wigner rotation of the boost `L(a)⁻¹`. The turn
depends on both velocities. So in a superposition of velocities the spin of B becomes correlated with the
motion.

## Key results

* `turnB`, `turnB_eq_spinWigner` : the turn of the spin of B, a matrix of `SU(2)`.
* `spinFrame`, `spinFrame_ae` : **the unitary to the rest frame of A** for two velocities and one spin.
* `spinFrame_entangled` : **if the laboratory sees the spin of B in one fixed state, independent of all
  velocities, then A does not.** This holds for every spin state and every wave function of the
  velocities that is never zero.

## Hypotheses

Three space dimensions, positive masses. The spin of B is the one in the rest frame of B, reached by the
boost without a turn. The spin of A isn't used: in its own rest frame A keeps it. That A sees the others by
this rule is the definition of the frame.

## A. A rotation that depends on the point

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.pointwise`

The unitary on `L²` that turns the value at `x` by `U x`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.pointwise.{u_1, u_2} {X : Type u_1}
  {F : Type u_2} [MeasurableSpace X] {μ : MeasureTheory.Measure X} [NormedAddCommGroup F]
  [NormedSpace ℂ F] (U : X → F ≃ₗᵢ[ℂ] F)
  (hU : MeasureTheory.AEStronglyMeasurable (fun x => ↑↑(U x)) μ)
  (hV : MeasureTheory.AEStronglyMeasurable (fun x => ↑↑(U x).symm) μ) :
  ↥(MeasureTheory.Lp F 2 μ) ≃ₗᵢ[ℂ] ↥(MeasureTheory.Lp F 2 μ)
```

Definition:

```lean
noncomputable def pointwise (U : X → F ≃ₗᵢ[ℂ] F)
    (hU : AEStronglyMeasurable (fun x => ((U x : F ≃L[ℂ] F) : F →L[ℂ] F)) μ)
    (hV : AEStronglyMeasurable (fun x => (((U x).symm : F ≃L[ℂ] F) : F →L[ℂ] F)) μ) :
    Lp F 2 μ ≃ₗᵢ[ℂ] Lp F 2 μ where
  toFun ψ := (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _
  map_add' ψ φ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) (ψ + φ)),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) φ), Lp.coeFn_add ψ φ,
      Lp.coeFn_add ((memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _)
        ((memLp_pointwise hU (fun x v => (U x).norm_map v) φ).toLp _)] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
  map_smul' r ψ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) (r • ψ)),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ), Lp.coeFn_smul r ψ,
      Lp.coeFn_smul r ((memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul]
  invFun ψ := (memLp_pointwise hV (fun x v => (U x).symm.norm_map v) ψ).toLp _
  left_inv ψ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hV (fun x v => (U x).symm.norm_map v)
        ((memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _)),
      MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ)] with x h1 h2
    rw [h1, h2]
    exact (U x).symm_apply_apply _
  right_inv ψ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_pointwise hU (fun x v => (U x).norm_map v)
        ((memLp_pointwise hV (fun x v => (U x).symm.norm_map v) ψ).toLp _)),
      MemLp.coeFn_toLp (memLp_pointwise hV (fun x v => (U x).symm.norm_map v) ψ)] with x h1 h2
    rw [h1, h2]
    exact (U x).apply_symm_apply _
  norm_map' ψ := by
    change ‖(memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).toLp _‖ = ‖ψ‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      (memLp_pointwise hU (fun x v => (U x).norm_map v) ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (.of_forall fun x => (U x).norm_map _)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.pointwise_ae`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.pointwise_ae.{u_1, u_2} {X : Type u_1}
  {F : Type u_2} [MeasurableSpace X] {μ : MeasureTheory.Measure X} [NormedAddCommGroup F]
  [NormedSpace ℂ F] (U : X → F ≃ₗᵢ[ℂ] F)
  (hU : MeasureTheory.AEStronglyMeasurable (fun x => ↑↑(U x)) μ)
  (hV : MeasureTheory.AEStronglyMeasurable (fun x => ↑↑(U x).symm) μ)
  (ψ : ↥(MeasureTheory.Lp F 2 μ)) :
  ↑↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.pointwise U hU hV) ψ) =ᵐ[μ] fun x =>
    (U x) (↑↑ψ x)
```

Hypotheses:

- `hU : MeasureTheory.AEStronglyMeasurable (fun x => ↑↑(U x)) μ`
- `hV : MeasureTheory.AEStronglyMeasurable (fun x => ↑↑(U x).symm) μ`

## B. The turn of the spin of B

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB`

The turn of the spin of B, when the laboratory sees A at `a` and B at `b`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB (a b : ↑Lorentz.Velocity) :
  Matrix.SpecialLinearGroup (Fin 2) ℂ
```

Definition:

```lean
noncomputable def turnB (a b : Velocity 3) : SL(2, ℂ) :=
  (spinBoost ((boostTo a)⁻¹ • b))⁻¹ * (spinBoost a)⁻¹ * spinBoost b
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_eq_spinWigner`

**It is the Wigner rotation** of the boost to the rest frame of A.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_eq_spinWigner (a b : ↑Lorentz.Velocity) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost a)⁻¹ b
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_unitary`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_unitary (a b : ↑Lorentz.Velocity) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b) ∈ 𝐔[Fin 2]
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost_zero`

The spin boost to a body at rest is trivial.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost_zero :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost 0 = 1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_zero`

If A doesn't move, nothing turns.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_zero (b : ↑Lorentz.Velocity) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB 0 b = 1
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin`

The state space of a spin ½.

```lean
abbrev PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin : Type
```

Definition:

```lean
abbrev Spin := EuclideanSpace ℂ (Fin 2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSpin`

A matrix of `SU(2)` as a unitary on spin states.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSpin
  (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hM : ↑M ∈ 𝐔[Fin 2]) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin ≃ₗᵢ[ℂ]
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin
```

Definition:

```lean
noncomputable def turnSpin (M : SL(2, ℂ)) (hM : M.1 ∈ unitaryGroup (Fin 2) ℂ) : Spin ≃ₗᵢ[ℂ] Spin where
  toFun := toEuclideanCLM (𝕜 := ℂ) M.1
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := toEuclideanCLM (𝕜 := ℂ) M⁻¹.1
  left_inv v := by
    rw [← mul_apply_eq_comp, ← map_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, map_one, one_apply_eq_self]
  right_inv v := by
    rw [← mul_apply_eq_comp, ← map_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, map_one, one_apply_eq_self]
  norm_map' v := by
    have h : toEuclideanCLM (𝕜 := ℂ) M.1 ∈ unitary (Spin →L[ℂ] Spin) :=
      Unitary.map_mem (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hM
    exact (Unitary.linearIsometryEquiv ⟨_, h⟩).norm_map v
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSpin_apply`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSpin_apply
  (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hM : ↑M ∈ 𝐔[Fin 2])
  (v : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSpin M hM) v =
    (Matrix.toEuclideanCLM ↑M) v
```

Hypotheses:

- `hM : ↑M ∈ 𝐔[Fin 2]`

## C. The unitary

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_boostMatrix`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_boostMatrix :
  Continuous PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_spinBoost`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_spinBoost :
  Continuous fun u => ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost u)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_turnB`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_turnB :
  Continuous fun p => ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB p.1 p.2)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSeen`

The turn of the spin of B in terms of what A sees: B at `q.1` and the laboratory at `q.2`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSeen
  (q : ↑Lorentz.Velocity × ↑Lorentz.Velocity) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin ≃ₗᵢ[ℂ]
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin
```

Definition:

```lean
noncomputable def turnSeen (q : Velocity 3 × Velocity 3) : Spin ≃ₗᵢ[ℂ] Spin :=
  turnSpin (turnB (reverse q.2) ((boostTo q.2)⁻¹ • q.1)) (turnB_unitary _ _)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_turnSeen`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_turnSeen :
  Continuous fun q => ↑↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSeen q)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_turnSeen_symm`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.continuous_turnSeen_symm :
  Continuous fun q => ↑↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSeen q).symm
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame`

**The change to the rest frame of A**, for the velocities of A and B and the spin of B.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame :
  ↥(MeasureTheory.Lp PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3))) ≃ₗᵢ[ℂ]
    ↥(MeasureTheory.Lp PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)))
```

Definition:

```lean
noncomputable def spinFrame :
    Lp Spin 2 ((velocityMeasure 3).prod (velocityMeasure 3)) ≃ₗᵢ[ℂ]
      Lp Spin 2 ((velocityMeasure 3).prod (velocityMeasure 3)) :=
  spaceFrame.trans (pointwise turnSeen continuous_turnSeen.aestronglyMeasurable
    continuous_turnSeen_symm.aestronglyMeasurable)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame_ae`

**The formula.** The velocities change as without spin, and the spin of B is turned.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame_ae
  (ψ :
    ↥(MeasureTheory.Lp PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)))) :
  ↑↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame
          ψ) =ᵐ[(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)]
    fun q =>
    (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnSeen q)
      (↑↑ψ
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.reverse q.2,
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo q.2)⁻¹ • q.1))
```

## D. The spin becomes correlated with the motion

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross`

`v₀ w₁ - v₁ w₀`, which is zero exactly when the two spin states are parallel.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross
  (v w : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin) : ℂ
```

Definition:

```lean
def cross (v w : Spin) : ℂ := v 0 * w 1 - v 1 * w 0
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityOf`

A velocity from its components.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityOf (t x y z : ℝ)
  (h : t ^ 2 = 1 + x ^ 2 + y ^ 2 + z ^ 2) (ht : 0 < t) : ↑Lorentz.Velocity
```

Definition:

```lean
def velocityOf (t x y z : ℝ) (h : t ^ 2 = 1 + x ^ 2 + y ^ 2 + z ^ 2) (ht : 0 < t) : Velocity 3 :=
  ⟨⟨fun μ => match μ with
    | Sum.inl 0 => t
    | Sum.inr 0 => x
    | Sum.inr 1 => y
    | Sum.inr 2 => z⟩, by
    rw [Velocity.mem_iff]
    refine ⟨?_, ht⟩
    rw [minkowskiProduct_toCoord, Fin.sum_univ_three]
    dsimp only
    linarith⟩
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_inv_smul_apply`

What A sees of B, in components.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo_inv_smul_apply
  (a b : ↑Lorentz.Velocity) (μ : Fin 1 ⊕ Fin 3) :
  (↑((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b)).val 3 μ =
    (↑b).val 3 μ +
        2 * (Lorentz.Vector.minkowskiProduct ↑b) ↑a *
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest 3).val 3 μ -
      ((Lorentz.Vector.minkowskiProduct ↑b) ↑a + (↑b).val 3 (Sum.inl 0)) /
          (1 + (↑a).val 3 (Sum.inl 0)) *
        ((↑a).val 3 μ + (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.rest 3).val 3 μ)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_val`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB_val (a b w : ↑Lorentz.Velocity)
  (hw : (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b = w) :
  ∃ r,
    r ≠ 0 ∧
      ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b) =
        r •
          ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix w).adjugate *
              (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix a).adjugate *
            PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix b)
```

Hypotheses:

- `hw : (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b = w`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross_turn`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross_turn {a b w : ↑Lorentz.Velocity}
  (hw : (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b = w)
  {χ : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin}
  (h :
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross χ
        ((Matrix.toEuclideanCLM ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b))
          χ) =
      0) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross χ
      ((Matrix.toEuclideanCLM
          ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix w).adjugate *
              (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix a).adjugate *
            PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix b))
        χ) =
    0
```

Hypotheses:

- `hw : (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo a)⁻¹ • b = w`
- `h : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross χ ((Matrix.toEuclideanCLM ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b)) χ) = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.eq_zero_of_cross_turn`

**No spin state is left alone by every turn.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.eq_zero_of_cross_turn
  {χ : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin}
  (h :
    ∀ (a b : ↑Lorentz.Velocity),
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross χ
          ((Matrix.toEuclideanCLM ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b))
            χ) =
        0) :
  χ = 0
```

Hypotheses:

- `h : ∀ (a b : ↑Lorentz.Velocity), PhyslibQuantumMechanics.ReferenceFrames.Relativistic.cross χ ((Matrix.toEuclideanCLM ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.turnB a b)) χ) = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame_entangled`

**The spin of B becomes entangled with the motion.** The laboratory sees the spin of B in the state
`χ` for all velocities. For A there is no such state: no function `g` of the velocities and no spin state
`χ'` give `g ⊗ χ'`.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame_entangled
  {f : ↑Lorentz.Velocity × ↑Lorentz.Velocity → ℂ}
  (hf :
    ∀ᵐ (p :
      ↑Lorentz.Velocity ×
        ↑Lorentz.Velocity) ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure
            3).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3),
      f p ≠ 0)
  {χ : PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin} (hχ : χ ≠ 0)
  {ψ :
    ↥(MeasureTheory.Lp PhyslibQuantumMechanics.ReferenceFrames.Relativistic.Spin 2
        ((PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)))}
  (hψ :
    ↑↑ψ =ᵐ[(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
        (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)]
      fun p => f p • χ) :
  ¬∃ g χ',
      ↑↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinFrame
              ψ) =ᵐ[(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod
          (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)]
        fun q => g q • χ'
```

Hypotheses:

- `hf : ∀ᵐ (p : ↑Lorentz.Velocity × ↑Lorentz.Velocity) ∂(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3), f p ≠ 0`
- `hχ : χ ≠ 0`
- `hψ : ↑↑ψ =ᵐ[(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3).prod (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.velocityMeasure 3)] fun p => f p • χ`
