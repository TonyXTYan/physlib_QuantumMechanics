# A third particle that leaves a pair behind

Module `PhyslibQuantumMechanics.Dynamics.AtomAndPair`, source [`PhyslibQuantumMechanics/Dynamics/AtomAndPair.lean`](../../../PhyslibQuantumMechanics/Dynamics/AtomAndPair.lean).

## Overview

`ManyParticles` shows that all particles can end up free. With three particles there are other ends:
two of them stay together, for instance as a bound pair, and the third one leaves. This file shows
that each of these ends occurs, for forces of any strength. Whatever the pair does inside and
whatever free motion the third particle has, there is exactly one collision that ends like this.

The proof uses that a free wave in three dimensions spreads over a growing volume. So the chance to
find the third particle near the pair falls off like `1/t³`, whatever the pair does meanwhile.

## Key results

* `Collision.evolve_nested` : the motion with two forces is the motion with the second one, seen
  from the motion with the first one.
* `Trio.evolve_inPair` : with its own force alone the pair moves on its own, and the third particle
  moves freely.
* `norm_meet_le` : how much the third particle still feels of the pair.
* `Trio.attracting` : an example with any strength.
* `Trio.existsUnique_end` : **each of these motions is the end of exactly one collision of the
  three**, and `Trio.existsUnique_beginning` : and the beginning of exactly one.

## Hypotheses

Three dimensions, without the motion of the centre of mass. `x` is the vector between the two
particles of the pair, and `r` the one from their centre to the third particle (Jacobi coordinates).
The rates are positive. The potential in the pair and those between the third particle and each of
the two are measurable and at most `c/(1 + r²)` for some `c > 0`, however large. `a` and `b` are the
shares of the two masses in the pair, any numbers here. It isn't proved that every motion ends in
one of these ways.

### One force inside another

### `PhyslibQuantumMechanics.Dynamics.Collision.hasDerivAt_path_apply`

The product rule for a state that moves while it is followed.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.hasDerivAt_path_apply.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PhyslibQuantumMechanics.Dynamics.Collision H) {y : ℝ → H} {y' : H} {t : ℝ}
  (hy : HasDerivAt y y' t) :
  HasDerivAt (fun s => C.path (y s) s) (C.path y' t + (C.rate t) (C.path (y t) t)) t
```

Hypotheses:

- `[CompleteSpace H]`
- `hy : HasDerivAt y y' t`

### `PhyslibQuantumMechanics.Dynamics.Collision.evolve_nested`

**The motion with two forces is the motion with the second one, seen from the motion with the
first one.** `C` has both forces, `C₁` the first one, and the free motion of `C₂` is the full motion
of `C₁`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.evolve_nested.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {C C₁ C₂ : PhyslibQuantumMechanics.Dynamics.Collision H}
  (h₁ : ∀ (t : ℝ) (x : H), (C.free t) x = (C₁.free t) x)
  (h₂ : ∀ (t : ℝ) (x : H), (C₂.free t) x = (C₁.evolve t) x)
  (hF : ∀ (x : H), C.force x = C₁.force x + C₂.force x) (t : ℝ) (x : H) :
  (C.evolve t) x = (C₂.evolve t) x
```

Hypotheses:

- `[CompleteSpace H]`
- `h₁ : ∀ (t : ℝ) (x : H), (C.free t) x = (C₁.free t) x`
- `h₂ : ∀ (t : ℝ) (x : H), (C₂.free t) x = (C₁.evolve t) x`
- `hF : ∀ (x : H), C.force x = C₁.force x + C₂.force x`

### `PhyslibQuantumMechanics.Dynamics.Collision.hasOutgoing_of_span`

It is enough to look at states that together make up the whole space.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Collision.hasOutgoing_of_span.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {C : PhyslibQuantumMechanics.Dynamics.Collision H}
  {s : Set H}
  (hs : ∀ z ∈ s, MeasureTheory.IntegrableOn (C.strength z) (Set.Ioi 0) MeasureTheory.volume)
  (hd : Dense ↑(Submodule.span ℂ s)) : C.HasOutgoing
```

Hypotheses:

- `hs : ∀ z ∈ s, MeasureTheory.IntegrableOn (C.strength z) (Set.Ioi 0) MeasureTheory.volume`
- `hd : Dense ↑(Submodule.span ℂ s)`

### How much the third particle still feels

### `PhyslibQuantumMechanics.Dynamics.evolveSmooth_eq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.evolveSmooth_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (θ : ℝ)
  (u : SchwartzMap V ℂ) (x : V) :
  (PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ u) x =
    PhyslibQuantumMechanics.QuantumFields.Spreading.evolve (Complex.I * ↑θ) u x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.norm_evolveSmooth_le`

A free wave is nowhere higher than `(π/|θ|)^(d/2)` times its integral at the start.

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_evolveSmooth_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {θ : ℝ}
  (hθ : θ ≠ 0) (g : SchwartzMap V ℂ) (x : V) :
  ‖(PhyslibQuantumMechanics.Dynamics.StrongForce.evolveSmooth θ g) x‖ ≤
    (Real.pi / |θ|) ^ (↑(Module.finrank ℝ V) / 2) * ∫ (y : V), ‖g y‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.ae_drift_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.ae_drift_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {θ : ℝ}
  (hθ : θ ≠ 0) (g : SchwartzMap V ℂ) :
  ∀ᵐ (x : V),
    ‖↑↑((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift θ) (g.toLp 2 MeasureTheory.volume)) x‖ ≤
      (Real.pi / |θ|) ^ (↑(Module.finrank ℝ V) / 2) * ∫ (y : V), ‖g y‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hθ : θ ≠ 0`

### `PhyslibQuantumMechanics.Dynamics.room`

The reach of a potential, squared and added up over the space.

```lean
def PhyslibQuantumMechanics.Dynamics.room.{u_2} (V : Type u_2) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : ℝ
```

Definition:

```lean
def room (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : ℝ := ∫ x : V, near x ^ 2
```

### `PhyslibQuantumMechanics.Dynamics.room_nonneg`

```lean
theorem PhyslibQuantumMechanics.Dynamics.room_nonneg.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
  0 ≤ PhyslibQuantumMechanics.Dynamics.room V
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.integrable_near_sq`

```lean
theorem PhyslibQuantumMechanics.Dynamics.integrable_near_sq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) :
  MeasureTheory.Integrable (fun x => PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near x ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.lintegral_near`

```lean
theorem PhyslibQuantumMechanics.Dynamics.lintegral_near.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (hV : Module.finrank ℝ V = 3) (z : V) :
  ∫⁻ (r : V), ENNReal.ofReal (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (r + z) ^ 2) =
    ENNReal.ofReal (PhyslibQuantumMechanics.Dynamics.room V)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.norm_sq_eq_lintegral`

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_sq_eq_lintegral.{u_2} {α : Type u_2} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} (f : ↥(MeasureTheory.Lp ℂ 2 μ)) :
  ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ (x : α), ‖↑↑f x‖ₑ ^ 2 ∂μ
```

### `PhyslibQuantumMechanics.Dynamics.norm_meet_le`

**What the third particle still feels of the pair**: at most its greatest height times the reach
of the forces, whatever the state `f` of the pair is.

```lean
theorem PhyslibQuantumMechanics.Dynamics.norm_meet_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {W : V × V → ℝ}
  {K : ℝ} (hK : 0 ≤ K) {a b : ℝ}
  (hW :
    ∀ (q : V × V),
      |W q| ≤
        K *
          (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (q.2 + a • q.1) +
            PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (q.2 - b • q.1)))
  (hV : Module.finrank ℝ V = 3) {M : ℝ} (mW : Measurable fun q => ↑(W q))
  (hM : ∀ (q : V × V), ‖↑(W q)‖ ≤ M) (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  {m : ℝ} (hm : 0 ≤ m) (hg : ∀ᵐ (r : V), ‖↑↑g r‖ ≤ m) :
  ‖(PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => ↑(W q)) M ⋯ hM)
        (PhyslibQuantumMechanics.QuantumFields.product f g)‖ ≤
    2 * K * √(PhyslibQuantumMechanics.Dynamics.room V) * ‖f‖ * m
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hK : 0 ≤ K`
- `hW : ∀ (q : V × V), |W q| ≤ K * (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (q.2 + a • q.1) + PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (q.2 - b • q.1))`
- `hV : Module.finrank ℝ V = 3`
- `mW : Measurable fun q => ↑(W q)`
- `hM : ∀ (q : V × V), ‖↑(W q)‖ ≤ M`
- `hm : 0 ≤ m`
- `hg : ∀ᵐ (r : V), ‖↑↑g r‖ ≤ m`

### Three particles

### `PhyslibQuantumMechanics.Dynamics.Trio`

Three particles without the motion of their centre of mass. The pair has the vector `x` between
its two particles, and `r` goes from the pair to the third particle.

```lean
structure PhyslibQuantumMechanics.Dynamics.Trio.{u_1} (V : Type u_1) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] : Type u_1
```

Definition:

```lean
structure Trio (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] where
  /-- `2π²ħ/m` for the reduced mass in the pair -/
  ratePair : ℝ
  /-- it is positive -/
  ratePair_pos : 0 < ratePair
  /-- `2π²ħ/m` for the reduced mass of the pair and the third particle -/
  rateThird : ℝ
  /-- it is positive -/
  rateThird_pos : 0 < rateThird
  /-- the potential in the pair over `ħ` -/
  within : V → ℝ
  /-- the potential between the third particle and the one at `-a x` -/
  toOne : V → ℝ
  /-- the potential between the third particle and the one at `b x` -/
  toOther : V → ℝ
  /-- the place of one particle of the pair -/
  a : ℝ
  /-- the place of the other one -/
  b : ℝ
  measurable_within : Measurable within
  measurable_toOne : Measurable toOne
  measurable_toOther : Measurable toOther
  /-- the strength of the potentials, of any size -/
  strength : ℝ
  /-- it is positive -/
  strength_pos : 0 < strength
  /-- the potentials fall off at least like `1/r²` -/
  within_le : ∀ x, |within x| ≤ strength * near x
  toOne_le : ∀ x, |toOne x| ≤ strength * near x
  toOther_le : ∀ x, |toOther x| ≤ strength * near x
```

### `PhyslibQuantumMechanics.Dynamics.Trio.attracting`

**The conditions can be met**, for any masses and any strength: an attraction `-c/(1 + r²)`
between each two particles.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.attracting.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
  (a b : ℝ) {c : ℝ} (hc : 0 < c) : PhyslibQuantumMechanics.Dynamics.Trio V
```

Definition:

```lean
def attracting {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (a b : ℝ) {c : ℝ} (hc : 0 < c) : Trio V :=
  have hm : Measurable fun x : V => -(c * near x) := (StrongForce.measurable_near.const_mul c).neg
  have hle : ∀ x : V, |-(c * near x)| ≤ c * near x := fun x => by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hc.le (near_pos x).le)]
  ⟨τ, hτ, σ, hσ, fun x => -(c * near x), fun x => -(c * near x), fun x => -(c * near x), a, b,
    hm, hm, hm, c, hc, hle, hle, hle⟩
```

### `PhyslibQuantumMechanics.Dynamics.Trio.outer`

What the third particle feels of the pair.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.outer.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V)
  (q : V × V) : ℝ
```

Definition:

```lean
def outer (q : V × V) : ℝ := P.toOne (q.2 + P.a • q.1) + P.toOther (q.2 - P.b • q.1)
```

### `PhyslibQuantumMechanics.Dynamics.Trio.measurable_outer`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.measurable_outer.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.Trio V) : Measurable fun q => ↑(P.outer q)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.Trio.outer_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.outer_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V)
  (q : V × V) :
  |P.outer q| ≤
    P.strength *
      (PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (q.2 + P.a • q.1) +
        PhyslibQuantumMechanics.Dynamics.OutgoingWaves.near (q.2 - P.b • q.1))
```

### `PhyslibQuantumMechanics.Dynamics.Trio.norm_outer_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.norm_outer_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V)
  (q : V × V) : ‖↑(P.outer q)‖ ≤ 2 * P.strength
```

### `PhyslibQuantumMechanics.Dynamics.Trio.whole`

The whole potential.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.whole.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V)
  (q : V × V) : ℝ
```

Definition:

```lean
def whole (q : V × V) : ℝ := P.within q.1 + P.outer q
```

### `PhyslibQuantumMechanics.Dynamics.Trio.measurable_whole`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.measurable_whole.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.Trio V) : Measurable fun q => ↑(P.whole q)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibQuantumMechanics.Dynamics.Trio.norm_whole_le`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.norm_whole_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V)
  (q : V × V) : ‖↑(P.whole q)‖ ≤ 3 * P.strength
```

### `PhyslibQuantumMechanics.Dynamics.Trio.pair`

The motion inside the pair.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.pair.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.Trio V) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)
```

Definition:

```lean
def pair : Collision (Wave V) :=
  StrongForce.collision P.measurable_within P.strength_pos P.within_le P.ratePair
```

### `PhyslibQuantumMechanics.Dynamics.Trio.inPair`

The three particles with the force in the pair alone.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.inPair.{u_1, u_2, u_3} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def inPair : Collision (Pair V) :=
  Collision.ofForce (pairFree u v P.ratePair P.rateThird)
    (QuantumFields.PairScattering.pairFree_add u v _ _)
    (QuantumFields.PairScattering.continuous_pairFree u v _ _)
    (onFirst (Complex.measurable_ofReal.comp P.measurable_within)
      (StrongForce.norm_potential_le P.strength_pos P.within_le))
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) P.strength_pos (norm_mult_apply_le _ _)
```

### `PhyslibQuantumMechanics.Dynamics.Trio.inPair_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.inPair_free.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ) :
  (P.inPair u v).free t =
    PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v P.ratePair P.rateThird t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.inPair_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.inPair_force.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (P.inPair u v).force x = (PhyslibQuantumMechanics.Dynamics.PairMotion.onFirst ⋯ ⋯) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.collision`

**The collision of the three particles**, with all three forces.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.collision.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def collision : Collision (Pair V) :=
  Collision.ofForce (pairFree u v P.ratePair P.rateThird)
    (QuantumFields.PairScattering.pairFree_add u v _ _)
    (QuantumFields.PairScattering.continuous_pairFree u v _ _)
    (mult (fun q => (P.whole q : ℂ)) _ P.measurable_whole.aestronglyMeasurable P.norm_whole_le)
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) (by linarith [P.strength_pos])
    (norm_mult_apply_le _ _)
```

### `PhyslibQuantumMechanics.Dynamics.Trio.collision_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.collision_free.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ) :
  (P.collision u v).free t =
    PhyslibQuantumMechanics.Dynamics.PairMotion.pairFree u v P.ratePair P.rateThird t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.collision_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.collision_force.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (P.collision u v).force x =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => ↑(P.whole q)) (3 * P.strength) ⋯ ⋯)
      x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.force_ae`

**The force multiplies the wave by the sum of the three potentials.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.force_ae.{u_1, u_2, u_3} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (ψ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ↑↑((P.collision u v).force ψ) =ᵐ[PhyslibQuantumMechanics.Dynamics.PairMotion.both V] fun q =>
    ↑(P.within q.1 + (P.toOne (q.2 + P.a • q.1) + P.toOther (q.2 - P.b • q.1))) * ↑↑ψ q
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.leaving`

The same collision, followed from the motion with the force in the pair alone.

```lean
def PhyslibQuantumMechanics.Dynamics.Trio.leaving.{u_1, u_2, u_3} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  PhyslibQuantumMechanics.Dynamics.Collision ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)
```

Definition:

```lean
def leaving : Collision (Pair V) :=
  Collision.ofForce (P.inPair u v).evolve (P.inPair u v).evolve_add (P.inPair u v).continuous_evolve
    (mult (fun q => (P.outer q : ℂ)) _ P.measurable_outer.aestronglyMeasurable P.norm_outer_le)
    (inner_mult _ _ fun _ => Complex.conj_ofReal _) (by linarith [P.strength_pos])
    (norm_mult_apply_le _ _)
```

### `PhyslibQuantumMechanics.Dynamics.Trio.leaving_free`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.leaving_free.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ) :
  (P.leaving u v).free t = (P.inPair u v).evolve t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.leaving_force`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.leaving_force.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  (P.leaving u v).force x =
    (PhyslibQuantumMechanics.Dynamics.PairMotion.mult (fun q => ↑(P.outer q)) (2 * P.strength) ⋯ ⋯)
      x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.evolve_inPair`

**With its own force alone the pair moves on its own, and the third particle moves freely.**

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.evolve_inPair.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ)
  (f g : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  ((P.inPair u v).evolve t) (PhyslibQuantumMechanics.QuantumFields.product f g) =
    PhyslibQuantumMechanics.QuantumFields.product ((P.pair.evolve t) f)
      ((PhyslibQuantumMechanics.Dynamics.FreeWaves.drift (P.rateThird * t)) g)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.evolve_collision`

Both ways to follow the three particles give the same motion.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.evolve_collision.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ)
  (x : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ((P.collision u v).evolve t) x = ((P.leaving u v).evolve t) x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.integrable_strength`

**The third particle leaves**: what it feels of the pair adds up to a finite amount over all
times, whatever the pair does.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.integrable_strength.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (hV : Module.finrank ℝ V = 3) (f : ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (g : SchwartzMap V ℂ) :
  MeasureTheory.Integrable
    ((P.leaving u v).strength
      (PhyslibQuantumMechanics.QuantumFields.product f (g.toLp 2 MeasureTheory.volume)))
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.Trio.dense_products`

Products with a smooth wave for the third particle make up the whole space.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.dense_products.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type u_2} {F : Type u_3} [Countable F]
  (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) :
  Dense
    ↑(Submodule.span ℂ
        {x |
          ∃ f g,
            x = PhyslibQuantumMechanics.QuantumFields.product f (g.toLp 2 MeasureTheory.volume)})
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.hasOutgoing`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.hasOutgoing.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (hV : Module.finrank ℝ V = 3) : (P.leaving u v).HasOutgoing
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.Trio.hasOutgoing_reverse`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.hasOutgoing_reverse.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (hV : Module.finrank ℝ V = 3) : (P.leaving u v).reverse.HasOutgoing
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.Trio.norm_evolve_sub`

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.norm_evolve_sub.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V)) (t : ℝ)
  (x φ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ‖((P.collision u v).evolve t) x - ((P.inPair u v).evolve t) φ‖ = ‖(P.leaving u v).path x t - φ‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`

### `PhyslibQuantumMechanics.Dynamics.Trio.existsUnique_end`

**The third particle can leave, whatever it leaves behind.** Take any motion where the pair
moves with its own force and the third particle moves freely. There is exactly one collision of the
three particles that ends like this, for forces of any strength. By `evolve_inPair` this motion is
`f` evolving in the pair, for instance a bound state that only turns its phase, and a free wave.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.existsUnique_end.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (hV : Module.finrank ℝ V = 3) (φ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ∃! x,
    Filter.Tendsto (fun t => ‖((P.collision u v).evolve t) x - ((P.inPair u v).evolve t) φ‖)
      Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`

### `PhyslibQuantumMechanics.Dynamics.Trio.existsUnique_beginning`

**And it can come in like this**: each of these motions is the beginning of exactly one
collision.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Trio.existsUnique_beginning.{u_1, u_2, u_3} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (P : PhyslibQuantumMechanics.Dynamics.Trio V) {B : Type u_2} {F : Type u_3}
  [Countable F] (u : HilbertBasis B ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (v : HilbertBasis F ℂ ↥(PhyslibQuantumMechanics.Dynamics.FreeWaves.Wave V))
  (hV : Module.finrank ℝ V = 3) (φ : ↥(PhyslibQuantumMechanics.Dynamics.PairMotion.Pair V)) :
  ∃! x,
    Filter.Tendsto (fun t => ‖((P.collision u v).evolve t) x - ((P.inPair u v).evolve t) φ‖)
      Filter.atBot (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `[Countable F]`
- `hV : Module.finrank ℝ V = 3`
