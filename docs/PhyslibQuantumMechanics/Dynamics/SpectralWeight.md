# From a source correlation to a finite-time spectral integral

Module `PhyslibQuantumMechanics.Dynamics.SpectralWeight`, source [`PhyslibQuantumMechanics/Dynamics/SpectralWeight.lean`](../../../PhyslibQuantumMechanics/Dynamics/SpectralWeight.lean).

For a continuous Hilbert-space source `F`, suppose the two-time inner product has an
integrable spectral density `W`. Integrating this correlation over a square in time
gives the squared norm of the integrated source. Fubini's theorem applies because the
oscillating exponential has modulus one. The two time integrals then give conjugate
factors, producing the squared sinc line shape at each energy.

The spectral representation of the correlation is a hypothesis. The identity is at
finite time and uses no assumption about a transition rate or a large-time limit.

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_source_norm_sq`

**Finite-time spectral weight.** Suppose the source correlation is the Fourier integral
of an integrable density `W` at frequencies `(e - E₀) / ħ`. For positive `ħ` and nonnegative
duration, the squared norm of the time-integrated source with prefactor `-i/ħ` equals the
energy integral of the first-order line shape.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_source_norm_sq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ħ E₀ t : ℝ} {W : ℝ → ℝ}
  {F : ℝ → E} (hħ : 0 < ħ) (ht : 0 ≤ t) (hF : Continuous F)
  (hW : MeasureTheory.Integrable W MeasureTheory.volume)
  (hc :
    ∀ (s u : ℝ),
      inner ℂ (F s) (F u) =
        ∫ (e : ℝ), ↑(W e) * Complex.exp (Complex.I * ↑((e - E₀) / ħ) * (↑u - ↑s))) :
  ‖∫ (s : ℝ) in 0..t, -(Complex.I / ↑ħ) • F s‖ ^ 2 =
    ∫ (e : ℝ), PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t (e - E₀) (W e)
```

Hypotheses:

- `[CompleteSpace E]`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hF : Continuous F`
- `hW : MeasureTheory.Integrable W MeasureTheory.volume`
- `hc : ∀ (s u : ℝ), inner ℂ (F s) (F u) = ∫ (e : ℝ), ↑(W e) * Complex.exp (Complex.I * ↑((e - E₀) / ħ) * (↑u - ↑s))`
