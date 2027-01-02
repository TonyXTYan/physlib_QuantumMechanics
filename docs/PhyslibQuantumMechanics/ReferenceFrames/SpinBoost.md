# Boosts and Wigner rotations of a spin ½

Module `PhyslibQuantumMechanics.ReferenceFrames.SpinBoost`, source [`PhyslibQuantumMechanics/ReferenceFrames/SpinBoost.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/SpinBoost.lean).

## Overview

A spin ½ turns under the matrices of `SL(2, ℂ)`, of which Physlib's `toLorentzGroup` is the map to Lorentz
transformations. The boost without a turn that takes a body at rest to the four-velocity `u` is the
positive matrix `(1 + u⁰ - u·σ) / √(2 (1 + u⁰))`, in the signs of Physlib. Its Wigner rotation is a matrix
of `SU(2)`, which acts on the spin in the rest frame of the body.

## Key results

* `spinBoost`, `toLorentzGroup_spinBoost` : **the spin boost, and that it covers `boostTo`.**
* `spinWigner`, `spinWigner_unitary` : **the Wigner rotation of a spin ½ is unitary.**
* `toLorentzGroup_spinWigner` : it covers the Wigner rotation in space.
* `spinWigner_mul` : the rule for two transformations in a row.

## Hypotheses

Three space dimensions, units with `c = 1`, and positive mass. The overall sign of a spin-½ rotation is
fixed here by the choice of `spinBoost`.

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix`

The matrix of a spin boost before it is normalised.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix (u : ↑Lorentz.Velocity) :
  Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def boostMatrix (u : Velocity 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨1 + u.1 (Sum.inl 0) - u.1 (Sum.inr 2), 0⟩, ⟨-u.1 (Sum.inr 0), u.1 (Sum.inr 1)⟩;
    ⟨-u.1 (Sum.inr 0), -u.1 (Sum.inr 1)⟩, ⟨1 + u.1 (Sum.inl 0) + u.1 (Sum.inr 2), 0⟩]
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm`

The normalisation `2 (1 + u⁰)`, which is the determinant.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm (u : ↑Lorentz.Velocity) : ℝ
```

Definition:

```lean
noncomputable def boostNorm (u : Velocity 3) : ℝ := 2 * (1 + u.1 (Sum.inl 0))
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm_pos`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm_pos (u : ↑Lorentz.Velocity) :
  0 < PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell_eq`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.shell_eq (u : ↑Lorentz.Velocity) :
  (↑u).val 3 (Sum.inl 0) ^ 2 =
    1 + (↑u).val 3 (Sum.inr 0) ^ 2 + (↑u).val 3 (Sum.inr 1) ^ 2 + (↑u).val 3 (Sum.inr 2) ^ 2
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.det_boostMatrix`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.det_boostMatrix (u : ↑Lorentz.Velocity) :
  (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix u).det =
    ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm u)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost`

**The spin boost**.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost (u : ↑Lorentz.Velocity) :
  Matrix.SpecialLinearGroup (Fin 2) ℂ
```

Definition:

```lean
noncomputable def spinBoost (u : Velocity 3) : SL(2, ℂ) :=
  ⟨((√(boostNorm u))⁻¹ : ℂ) • boostMatrix u, by
    have h : ((√(boostNorm u) : ℝ) : ℂ) ^ 2 = boostNorm u := by
      rw [← Complex.ofReal_pow, sq_sqrt (boostNorm_pos u).le]
    have h0 : (boostNorm u : ℂ) ≠ 0 := by exact_mod_cast (boostNorm_pos u).ne'
    rw [det_smul, det_boostMatrix, Fintype.card_fin, inv_pow, h, inv_mul_cancel₀ h0]⟩
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost_val`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost_val (u : ↑Lorentz.Velocity) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost u) =
    (↑√(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostNorm u))⁻¹ •
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostMatrix u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost_hermitian`

The spin boost is a Hermitian matrix.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost_hermitian (u : ↑Lorentz.Velocity) :
  (↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost u)).conjTranspose =
    ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost u)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toLorentzGroup_spinBoost`

**The spin boost covers the boost of velocities.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toLorentzGroup_spinBoost
  (u : ↑Lorentz.Velocity) :
  Lorentz.SL2C.toLorentzGroup (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost u) =
    ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo u)
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRestricted_spinBoost`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRestricted_spinBoost
  (u : ↑Lorentz.Velocity) :
  Lorentz.SL2C.toRestrictedLorentzGroup
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinBoost u) =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.boostTo u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner`

**The Wigner rotation of a spin ½** under `M` for a body of velocity `u`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner
  (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u : ↑Lorentz.Velocity) :
  Matrix.SpecialLinearGroup (Fin 2) ℂ
```

Definition:

```lean
noncomputable def spinWigner (M : SL(2, ℂ)) (u : Velocity 3) : SL(2, ℂ) :=
  (spinBoost (toRestrictedLorentzGroup M • u))⁻¹ * M * spinBoost u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRestricted_spinWigner`

It covers the Wigner rotation in space.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.toRestricted_spinWigner
  (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u : ↑Lorentz.Velocity) :
  Lorentz.SL2C.toRestrictedLorentzGroup
      (PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner M u) =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.wigner
      (Lorentz.SL2C.toRestrictedLorentzGroup M) u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner_mul`

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner_mul
  (M N : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u : ↑Lorentz.Velocity) :
  PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner (M * N) u =
    PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner M
        (Lorentz.SL2C.toRestrictedLorentzGroup N • u) *
      PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner N u
```

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.unitary_of_smul_zero`

A matrix that leaves a body at rest is unitary.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.unitary_of_smul_zero
  (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (h : Lorentz.SL2C.toRestrictedLorentzGroup M • 0 = 0) :
  ↑M ∈ 𝐔[Fin 2]
```

Hypotheses:

- `h : Lorentz.SL2C.toRestrictedLorentzGroup M • 0 = 0`

### `PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner_unitary`

**It is unitary.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner_unitary
  (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u : ↑Lorentz.Velocity) :
  ↑(PhyslibQuantumMechanics.ReferenceFrames.Relativistic.spinWigner M u) ∈ 𝐔[Fin 2]
```
