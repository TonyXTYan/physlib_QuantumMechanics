# Comparing two finite Bragg ladders

Module `PhyslibQuantumMechanics.Dynamics.NestedCutoff`, source [`PhyslibQuantumMechanics/Dynamics/NestedCutoff.lean`](../../../PhyslibQuantumMechanics/Dynamics/NestedCutoff.lean).

The residual of the larger interval lies outside both intervals. It is therefore
orthogonal to the difference of the zero-extended states. Only the edge amplitudes
of the smaller interval enter `norm_sub_nested_cutoff_le`. The same orthogonality
gives conservation of the Euclidean norm in `norm_cutoff_eq`.

### `PhyslibQuantumMechanics.Bragg.norm_cutoff_eq`

A finite ladder conserves the Euclidean norm of its amplitudes at all real times.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_cutoff_eq {ω : ℤ → ℝ} {Ω φ : ℝ} {l u : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u}
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a) (t : ℝ) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ =
    ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)‖
```

Hypotheses:

- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`

### `PhyslibQuantumMechanics.Bragg.norm_sub_nested_cutoff_le`

For two nested nonempty intervals with the same initial state and constant drive,
the difference at time `t ≥ 0` is bounded by the integrated edge norm of the smaller
solution times `|Ω|/2`. Either endpoint may be shared.

```lean
theorem PhyslibQuantumMechanics.Bragg.norm_sub_nested_cutoff_le {ω : ℤ → ℝ} {Ω φ : ℝ} {l u L U : ℤ}
  {a : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState l u}
  {b : ℝ → PhyslibQuantumMechanics.Bragg.CutoffState L U} (hlu : l ≤ u) (hL : L ≤ l) (hU : u ≤ U)
  (ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a)
  (hb : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ b)
  (hi :
    PhyslibQuantumMechanics.Bragg.cutoffEmbed (b 0) =
      PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0))
  {t : ℝ} (ht : 0 ≤ t) :
  ‖PhyslibQuantumMechanics.Bragg.cutoffEmbed (b t) -
        PhyslibQuantumMechanics.Bragg.cutoffEmbed (a t)‖ ≤
    |Ω| / 2 * ∫ (s : ℝ) in 0..t, PhyslibQuantumMechanics.Bragg.edgeNorm (a s)
```

Hypotheses:

- `hlu : l ≤ u`
- `hL : L ≤ l`
- `hU : u ≤ U`
- `ha : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ a`
- `hb : PhyslibQuantumMechanics.Bragg.IsCutoffSolution ω Ω φ b`
- `hi : PhyslibQuantumMechanics.Bragg.cutoffEmbed (b 0) = PhyslibQuantumMechanics.Bragg.cutoffEmbed (a 0)`
- `ht : 0 ≤ t`
