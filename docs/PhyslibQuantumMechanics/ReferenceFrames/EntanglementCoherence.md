# Entanglement plus coherence does not depend on the frame

Module `PhyslibQuantumMechanics.ReferenceFrames.EntanglementCoherence`, source [`PhyslibQuantumMechanics/ReferenceFrames/EntanglementCoherence.lean`](../../../PhyslibQuantumMechanics/ReferenceFrames/EntanglementCoherence.lean).

## Overview

A change of frame can turn entanglement into coherence and back. For positions in a finite
commutative group this file proves that the sum stays the same, when the entanglement is measured by
the linear entropy `1 - tr ρ²` of the body that is to become the frame, and the coherence by the sum
of `|ρ(a, a')|²` over `a ≠ a'`. This is the `l²` part of theorem 1 in Cepollaro and others,
arXiv:2406.19448.

## Key results

* `density_diag` : the laboratory is at `c` for A as often as A is at `-c` for the laboratory.
* `entropy_add_coherence` : **linear entropy plus coherence is the same in both frames.**
* `together_lab`, `together_seen` : on a group of `N` points, the maximally entangled state in which A
  and B are always at the same place has linear entropy `1 - 1/N` and coherence 0 for the laboratory.
  **For A it has linear entropy 0 and coherence `1 - 1/N`.** With `N = 2` this is the example of two
  qubits in that paper.

## Hypotheses

The group is finite and commutative. The sum rule needs no normalisation. For the entropy to be the
usual one, the state has norm 1.

### `PhyslibQuantumMechanics.ReferenceFrames.density₁`

The density matrix of the first body, `ρ(a, a') = ∑ ψ(a, b) ψ(a', b)*`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.density₁.{u_1} {G : Type u_1} [Fintype G] (ψ : G × G → ℂ)
  (a a' : G) : ℂ
```

Definition:

```lean
def density₁ (ψ : G × G → ℂ) (a a' : G) : ℂ := ∑ b, ψ (a, b) * conj (ψ (a', b))
```

### `PhyslibQuantumMechanics.ReferenceFrames.density₂`

The density matrix of the second body.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.density₂.{u_1} {G : Type u_1} [Fintype G] (ψ : G × G → ℂ)
  (c c' : G) : ℂ
```

Definition:

```lean
def density₂ (ψ : G × G → ℂ) (c c' : G) : ℂ := ∑ b, ψ (b, c) * conj (ψ (b, c'))
```

### `PhyslibQuantumMechanics.ReferenceFrames.linearEntropy`

The linear entropy `1 - tr ρ²` of a Hermitian matrix.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.linearEntropy.{u_1} {G : Type u_1} [Fintype G]
  (ρ : G → G → ℂ) : ℝ
```

Definition:

```lean
noncomputable def linearEntropy (ρ : G → G → ℂ) : ℝ := 1 - ∑ a, ∑ a', ‖ρ a a'‖ ^ 2
```

### `PhyslibQuantumMechanics.ReferenceFrames.coherence`

The coherence: the sum of `|ρ(a, a')|²` off the diagonal.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.coherence.{u_1} {G : Type u_1} [Fintype G] [DecidableEq G]
  (ρ : G → G → ℂ) : ℝ
```

Definition:

```lean
noncomputable def coherence (ρ : G → G → ℂ) : ℝ := ∑ a, ∑ a' with a' ≠ a, ‖ρ a a'‖ ^ 2
```

### `PhyslibQuantumMechanics.ReferenceFrames.entropy_add_coherence_eq`

Entropy and coherence add up to something that only the diagonal decides.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.entropy_add_coherence_eq.{u_1} {G : Type u_1} [Fintype G]
  [DecidableEq G] (ρ : G → G → ℂ) :
  PhyslibQuantumMechanics.ReferenceFrames.linearEntropy ρ +
      PhyslibQuantumMechanics.ReferenceFrames.coherence ρ =
    1 - ∑ a, ‖ρ a a‖ ^ 2
```

### `PhyslibQuantumMechanics.ReferenceFrames.seenFrom`

The state that A sees: the amplitude of `frameChange`, for a finite group.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.seenFrom.{u_1} {G : Type u_1} [AddCommGroup G]
  (ψ : G × G → ℂ) (q : G × G) : ℂ
```

Definition:

```lean
def seenFrom (ψ : G × G → ℂ) (q : G × G) : ℂ := ψ (place.symm q)
```

### `PhyslibQuantumMechanics.ReferenceFrames.density_diag`

**The laboratory is at `c` for A as often as A is at `-c` for the laboratory.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.density_diag.{u_1} {G : Type u_1} [Fintype G]
  [AddCommGroup G] (ψ : G × G → ℂ) (c : G) :
  PhyslibQuantumMechanics.ReferenceFrames.density₂
      (PhyslibQuantumMechanics.ReferenceFrames.seenFrom ψ) c c =
    PhyslibQuantumMechanics.ReferenceFrames.density₁ ψ (-c) (-c)
```

### `PhyslibQuantumMechanics.ReferenceFrames.entropy_add_coherence`

**Entanglement plus coherence does not depend on the frame.** For the laboratory it is that of
A. For A it is that of the laboratory.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.entropy_add_coherence.{u_1} {G : Type u_1} [Fintype G]
  [DecidableEq G] [AddCommGroup G] (ψ : G × G → ℂ) :
  PhyslibQuantumMechanics.ReferenceFrames.linearEntropy
        (PhyslibQuantumMechanics.ReferenceFrames.density₂
          (PhyslibQuantumMechanics.ReferenceFrames.seenFrom ψ)) +
      PhyslibQuantumMechanics.ReferenceFrames.coherence
        (PhyslibQuantumMechanics.ReferenceFrames.density₂
          (PhyslibQuantumMechanics.ReferenceFrames.seenFrom ψ)) =
    PhyslibQuantumMechanics.ReferenceFrames.linearEntropy
        (PhyslibQuantumMechanics.ReferenceFrames.density₁ ψ) +
      PhyslibQuantumMechanics.ReferenceFrames.coherence
        (PhyslibQuantumMechanics.ReferenceFrames.density₁ ψ)
```

## A maximally entangled state turns into a product with coherence

### `PhyslibQuantumMechanics.ReferenceFrames.together`

A and B always at the same place, and every place equally likely: `∑ |a a⟩ / √N` for a group of
`N` points. On two points it is the Bell state `(|00⟩ + |11⟩)/√2`.

```lean
def PhyslibQuantumMechanics.ReferenceFrames.together.{u_2} (G : Type u_2) [Fintype G] [DecidableEq G]
  (p : G × G) : ℂ
```

Definition:

```lean
noncomputable def together (G : Type*) [Fintype G] [DecidableEq G] (p : G × G) : ℂ :=
  if p.1 = p.2 then (((√(Fintype.card G))⁻¹ : ℝ) : ℂ) else 0
```

### `PhyslibQuantumMechanics.ReferenceFrames.density_together`

For the laboratory A is at a place drawn at random, with no coherence.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.density_together.{u_1} {G : Type u_1} [Fintype G]
  [DecidableEq G] [Nonempty G] (a a' : G) :
  PhyslibQuantumMechanics.ReferenceFrames.density₁
      (PhyslibQuantumMechanics.ReferenceFrames.together G) a a' =
    if a = a' then ↑(↑(Fintype.card G))⁻¹ else 0
```

Hypotheses:

- `[Nonempty G]`

### `PhyslibQuantumMechanics.ReferenceFrames.density_seen_together`

For A the laboratory is in an equal superposition of all places.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.density_seen_together.{u_1} {G : Type u_1} [Fintype G]
  [DecidableEq G] [AddCommGroup G] (c c' : G) :
  PhyslibQuantumMechanics.ReferenceFrames.density₂
      (PhyslibQuantumMechanics.ReferenceFrames.seenFrom
        (PhyslibQuantumMechanics.ReferenceFrames.together G))
      c c' =
    ↑(↑(Fintype.card G))⁻¹
```

### `PhyslibQuantumMechanics.ReferenceFrames.together_lab`

For the laboratory the state has linear entropy `1 - 1/N` and no coherence.

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.together_lab.{u_1} {G : Type u_1} [Fintype G]
  [DecidableEq G] [AddCommGroup G] :
  PhyslibQuantumMechanics.ReferenceFrames.linearEntropy
        (PhyslibQuantumMechanics.ReferenceFrames.density₁
          (PhyslibQuantumMechanics.ReferenceFrames.together G)) =
      1 - (↑(Fintype.card G))⁻¹ ∧
    PhyslibQuantumMechanics.ReferenceFrames.coherence
        (PhyslibQuantumMechanics.ReferenceFrames.density₁
          (PhyslibQuantumMechanics.ReferenceFrames.together G)) =
      0
```

### `PhyslibQuantumMechanics.ReferenceFrames.together_seen`

**For A the same state has no entanglement, and coherence `1 - 1/N`.**

```lean
theorem PhyslibQuantumMechanics.ReferenceFrames.together_seen.{u_1} {G : Type u_1} [Fintype G]
  [DecidableEq G] [AddCommGroup G] :
  PhyslibQuantumMechanics.ReferenceFrames.linearEntropy
        (PhyslibQuantumMechanics.ReferenceFrames.density₂
          (PhyslibQuantumMechanics.ReferenceFrames.seenFrom
            (PhyslibQuantumMechanics.ReferenceFrames.together G))) =
      0 ∧
    PhyslibQuantumMechanics.ReferenceFrames.coherence
        (PhyslibQuantumMechanics.ReferenceFrames.density₂
          (PhyslibQuantumMechanics.ReferenceFrames.seenFrom
            (PhyslibQuantumMechanics.ReferenceFrames.together G))) =
      1 - (↑(Fintype.card G))⁻¹
```
