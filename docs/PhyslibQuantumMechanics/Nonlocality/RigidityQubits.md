# The two extracted qubits

Module `PhyslibQuantumMechanics.Nonlocality.RigidityQubits`, source [`PhyslibQuantumMechanics/Nonlocality/RigidityQubits.lean`](../../../PhyslibQuantumMechanics/Nonlocality/RigidityQubits.lean).

The four amplitudes of the two output qubits are vectors in an auxiliary
space. This is the Hilbert direct sum, written in the computational basis.
Alice reads `Z` and `X`. A fixed change of basis on Bob's qubit gives
`(Z + X) / √2` and `(Z − X) / √2`.

The only states agreeing in both the `Z` and `X` bases are Bell pairs
with an auxiliary state. The projection onto this subspace averages the
two diagonal amplitudes and sets the other two to zero.

### `PhyslibQuantumMechanics.CHSH.Rigidity.Output`

Two qubits with an auxiliary space, in the order 00, 01, 10, 11.

```lean
abbrev PhyslibQuantumMechanics.CHSH.Rigidity.Output.{u_3} (E : Type u_3) : Type u_3
```

Definition:

```lean
abbrev Output (E : Type*) := PiLp 2 (fun _ : Q2 => E)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.quad`

Assemble four amplitudes into the two-qubit output space.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.quad.{u_1} {E : Type u_1} (a b c d : E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def quad (a b c d : E) : Output E := WithLp.toLp 2 fun i =>
  ![![a, b], ![c, d]] i.1 i.2
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.quad00`

Amplitude for output 00.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.quad00.{u_1} {E : Type u_1} (a b c d : E) :
  (PhyslibQuantumMechanics.CHSH.Rigidity.quad a b c d).ofLp (0, 0) = a
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.quad01`

Amplitude for output 01.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.quad01.{u_1} {E : Type u_1} (a b c d : E) :
  (PhyslibQuantumMechanics.CHSH.Rigidity.quad a b c d).ofLp (0, 1) = b
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.quad10`

Amplitude for output 10.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.quad10.{u_1} {E : Type u_1} (a b c d : E) :
  (PhyslibQuantumMechanics.CHSH.Rigidity.quad a b c d).ofLp (1, 0) = c
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.quad11`

Amplitude for output 11.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.quad11.{u_1} {E : Type u_1} (a b c d : E) :
  (PhyslibQuantumMechanics.CHSH.Rigidity.quad a b c d).ofLp (1, 1) = d
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.output_ext`

The four amplitudes determine an output vector.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.output_ext.{u_1} {E : Type u_1}
  {u v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E} (h₀ : u.ofLp (0, 0) = v.ofLp (0, 0))
  (h₁ : u.ofLp (0, 1) = v.ofLp (0, 1)) (h₂ : u.ofLp (1, 0) = v.ofLp (1, 0))
  (h₃ : u.ofLp (1, 1) = v.ofLp (1, 1)) : u = v
```

Hypotheses:

- `h₀ : u.ofLp (0, 0) = v.ofLp (0, 0)`
- `h₁ : u.ofLp (0, 1) = v.ofLp (0, 1)`
- `h₂ : u.ofLp (1, 0) = v.ofLp (1, 0)`
- `h₃ : u.ofLp (1, 1) = v.ofLp (1, 1)`

### `PhyslibQuantumMechanics.CHSH.Rigidity.output_sq`

Squared norms add across the four outputs.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.output_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  (u : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  ‖u‖ ^ 2 = ‖u.ofLp (0, 0)‖ ^ 2 + ‖u.ofLp (0, 1)‖ ^ 2 + (‖u.ofLp (1, 0)‖ ^ 2 + ‖u.ofLp (1, 1)‖ ^ 2)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.quad_sq`

The squared norm of a freshly assembled output.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.quad_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  (a b c d : E) :
  ‖PhyslibQuantumMechanics.CHSH.Rigidity.quad a b c d‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + (‖c‖ ^ 2 + ‖d‖ ^ 2)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.map_real`

A complex linear isometry preserves multiplication by real scalars.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.map_real.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (A : E →ₗᵢ[ℂ] F) (r : ℝ) (u : E) : A (r • u) = r • A u
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.za`

Alice's Pauli Z.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.za.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def za : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (0, 0)) (v (0, 1)) (-v (1, 0)) (-v (1, 1))
  map_add' u v := by apply output_ext <;> simp [add_comm]
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.xa`

Alice's Pauli X.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.xa.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def xa : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (1, 0)) (v (1, 1)) (v (0, 0)) (v (0, 1))
  map_add' u v := by apply output_ext <;> simp
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, add_comm]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.zb`

Bob's Pauli Z.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.zb.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def zb : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (0, 0)) (-v (0, 1)) (v (1, 0)) (-v (1, 1))
  map_add' u v := by apply output_ext <;> simp [add_comm]
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.xb`

Bob's Pauli X.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.xb.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def xb : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (v (0, 1)) (v (0, 0)) (v (1, 1)) (v (1, 0))
  map_add' u v := by apply output_ext <;> simp
  map_smul' r v := by apply output_ext <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, add_comm]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.za_apply`

Alice’s Z changes the signs in the second row.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.za_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.za v =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (v.ofLp (0, 0)) (v.ofLp (0, 1)) (-v.ofLp (1, 0))
      (-v.ofLp (1, 1))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.xa_apply`

Alice’s X interchanges the two rows.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.xa_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.xa v =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (v.ofLp (1, 0)) (v.ofLp (1, 1)) (v.ofLp (0, 0))
      (v.ofLp (0, 1))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.zb_apply`

Bob’s Z changes the signs in the second column.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.zb_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.zb v =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (v.ofLp (0, 0)) (-v.ofLp (0, 1)) (v.ofLp (1, 0))
      (-v.ofLp (1, 1))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.xb_apply`

Bob’s X interchanges the two columns.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.xb_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.xb v =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (v.ofLp (0, 1)) (v.ofLp (0, 0)) (v.ofLp (1, 1))
      (v.ofLp (1, 0))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.rotate`

Change basis on Bob's qubit only, with rows (c,d) and (d,−c)
where c = cos(π/8), d = sin(π/8).

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.rotate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def rotate : Output E →ₗᵢ[ℂ] Output E where
  toFun v := quad (c • v (0, 0) + d • v (0, 1)) (d • v (0, 0) - c • v (0, 1))
    (c • v (1, 0) + d • v (1, 1)) (d • v (1, 0) - c • v (1, 1))
  map_add' u v := by apply output_ext <;> simp [smul_add] <;> abel
  map_smul' r v := by
    apply output_ext <;> simp [smul_add, smul_sub, smul_comm r c, smul_comm r d]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, rotation_norm]
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.rotate_za`

Bob’s change of basis commutes with Alice’s Z.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.rotate_za.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.rotate (PhyslibQuantumMechanics.CHSH.Rigidity.za v) =
    PhyslibQuantumMechanics.CHSH.Rigidity.za (PhyslibQuantumMechanics.CHSH.Rigidity.rotate v)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.rotate_xa`

Bob’s change of basis commutes with Alice’s X.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.rotate_xa.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.rotate (PhyslibQuantumMechanics.CHSH.Rigidity.xa v) =
    PhyslibQuantumMechanics.CHSH.Rigidity.xa (PhyslibQuantumMechanics.CHSH.Rigidity.rotate v)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.rotate_sq`

The chosen change of basis is an involution.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.rotate_sq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.rotate (PhyslibQuantumMechanics.CHSH.Rigidity.rotate v) = v
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.plus`

Bob's first ideal measurement on the output.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.plus.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def plus : Output E →ₗᵢ[ℂ] Output E := rotate.comp (zb.comp rotate)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.minus`

Bob's second ideal measurement on the output.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.minus.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Output E →ₗᵢ[ℂ]
    PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def minus : Output E →ₗᵢ[ℂ] Output E := rotate.comp (xb.comp rotate)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.rotate_zb`

Conjugating Z by the change of basis gives the first tilt.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.rotate_zb.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.rotate (PhyslibQuantumMechanics.CHSH.Rigidity.zb v) =
    PhyslibQuantumMechanics.CHSH.Rigidity.plus (PhyslibQuantumMechanics.CHSH.Rigidity.rotate v)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.rotate_xb`

Conjugating X by the change of basis gives the second tilt.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.rotate_xb.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.rotate (PhyslibQuantumMechanics.CHSH.Rigidity.xb v) =
    PhyslibQuantumMechanics.CHSH.Rigidity.minus (PhyslibQuantumMechanics.CHSH.Rigidity.rotate v)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.plus_apply`

The first tilted measurement is (Z + X)/√2.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.plus_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.plus v =
    PhyslibQuantumMechanics.CHSH.s •
      (PhyslibQuantumMechanics.CHSH.Rigidity.zb v + PhyslibQuantumMechanics.CHSH.Rigidity.xb v)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.minus_apply`

The second tilted measurement is (Z − X)/√2.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.minus_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.minus v =
    PhyslibQuantumMechanics.CHSH.s •
      (PhyslibQuantumMechanics.CHSH.Rigidity.zb v - PhyslibQuantumMechanics.CHSH.Rigidity.xb v)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.recover_zb`

The normalised sum of the two tilts gives Bob’s Z.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.recover_zb.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.s •
      (PhyslibQuantumMechanics.CHSH.Rigidity.plus v +
        PhyslibQuantumMechanics.CHSH.Rigidity.minus v) =
    PhyslibQuantumMechanics.CHSH.Rigidity.zb v
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.recover_xb`

The normalised difference of the two tilts gives Bob’s X.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.recover_xb.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  PhyslibQuantumMechanics.CHSH.s •
      (PhyslibQuantumMechanics.CHSH.Rigidity.plus v -
        PhyslibQuantumMechanics.CHSH.Rigidity.minus v) =
    PhyslibQuantumMechanics.CHSH.Rigidity.xb v
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.ideal`

Standard qubit CHSH experiment, acting trivially on the auxiliary space.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.ideal.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] :
  PhyslibQuantumMechanics.CHSH.Rigidity.Test (PhyslibQuantumMechanics.CHSH.Rigidity.Output E)
```

Definition:

```lean
def ideal : Test (Output E) where
  a := ⟨za, xa, fun _ => by apply output_ext <;> simp [za_apply],
    fun _ => by apply output_ext <;> rfl⟩
  b := ⟨plus, minus, plus_sq, minus_sq⟩
  ff v := by rw [plus_apply, plus_apply, map_real, map_add]; rfl
  fs v := by rw [minus_apply, minus_apply, map_real, map_sub]; rfl
  sf v := by rw [plus_apply, plus_apply, map_real, map_add]; rfl
  ss v := by rw [minus_apply, minus_apply, map_real, map_sub]; rfl
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.target`

A Bell pair tensor the auxiliary vector.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.target.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] : E →ₗᵢ[ℂ] PhyslibQuantumMechanics.CHSH.Rigidity.Output E
```

Definition:

```lean
def target : E →ₗᵢ[ℂ] Output E where
  toFun u := quad (s • u) 0 0 (s • u)
  map_add' u v := by apply output_ext <;> simp
  map_smul' z u := by apply output_ext <;> simp [smul_comm z s]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [output_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show s^2 = 1 / 2 by rw [sq, s_sq]]
    ring
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.target_apply`

The target has equal diagonal amplitudes and zero off the diagonal.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.target_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (u : E) :
  PhyslibQuantumMechanics.CHSH.Rigidity.target u =
    PhyslibQuantumMechanics.CHSH.Rigidity.quad (PhyslibQuantumMechanics.CHSH.s • u) 0 0
      (PhyslibQuantumMechanics.CHSH.s • u)
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.ideal_score`

With an arbitrary unit auxiliary vector the ideal experiment saturates CHSH.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.ideal_score.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {u : E} (hu : ‖u‖ = 1) :
  PhyslibQuantumMechanics.CHSH.Rigidity.ideal.score
      (PhyslibQuantumMechanics.CHSH.Rigidity.target u) =
    2 * √2
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumMechanics.CHSH.Rigidity.example_score`

Four complex amplitudes alone suffice to realise the hypotheses.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.example_score :
  ‖PhyslibQuantumMechanics.CHSH.Rigidity.target 1‖ = 1 ∧
    PhyslibQuantumMechanics.CHSH.Rigidity.ideal.score
        (PhyslibQuantumMechanics.CHSH.Rigidity.target 1) =
      2 * √2
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.auxiliary`

The amplitude along the Bell state.

```lean
def PhyslibQuantumMechanics.CHSH.Rigidity.auxiliary.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) : E
```

Definition:

```lean
def auxiliary (v : Output E) : E := s • (v (0, 0) + v (1, 1))
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.stabiliser_gap`

The sum of the two squared discrepancies controls the squared distance
to the Bell subspace. The extra term is due to the antisymmetric state.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.stabiliser_gap.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E) :
  ‖PhyslibQuantumMechanics.CHSH.Rigidity.za v - PhyslibQuantumMechanics.CHSH.Rigidity.zb v‖ ^ 2 +
      ‖PhyslibQuantumMechanics.CHSH.Rigidity.xa v - PhyslibQuantumMechanics.CHSH.Rigidity.xb v‖ ^
        2 =
    4 * (‖v‖ ^ 2 - ‖PhyslibQuantumMechanics.CHSH.Rigidity.auxiliary v‖ ^ 2) +
      2 * ‖v.ofLp (0, 1) - v.ofLp (1, 0)‖ ^ 2
```

### `PhyslibQuantumMechanics.CHSH.Rigidity.near_target`

Extract a *unit* auxiliary vector even if the Bell projection vanishes.
A given unit vector supplies a direction in that degenerate case.

```lean
theorem PhyslibQuantumMechanics.CHSH.Rigidity.near_target.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {u : E} (hu : ‖u‖ = 1)
  {v : PhyslibQuantumMechanics.CHSH.Rigidity.Output E} (hv : ‖v‖ = 1) :
  ∃ e,
    ‖e‖ = 1 ∧
      2 * ‖v - PhyslibQuantumMechanics.CHSH.Rigidity.target e‖ ^ 2 ≤
        ‖PhyslibQuantumMechanics.CHSH.Rigidity.za v - PhyslibQuantumMechanics.CHSH.Rigidity.zb v‖ ^
            2 +
          ‖PhyslibQuantumMechanics.CHSH.Rigidity.xa v -
                PhyslibQuantumMechanics.CHSH.Rigidity.xb v‖ ^
            2
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `hv : ‖v‖ = 1`
