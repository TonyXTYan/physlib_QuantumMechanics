# Normalisation of the squared sinc line shape

Module `PhyslibQuantumMechanics.Dynamics.SincIntegral`, source [`PhyslibQuantumMechanics/Dynamics/SincIntegral.lean`](../../../PhyslibQuantumMechanics/Dynamics/SincIntegral.lean).

With `Real.sinc x = sin x / x` away from zero, the integral of its square over the real
line is `π`. The proof uses the Fourier transform of a unit rectangular pulse. Convolving
the pulse with itself gives the overlap length of two unit intervals, continuous and
equal to one at the origin. Fourier inversion there fixes the normalisation.

### `PhyslibQuantumMechanics.Dynamics.Transitions.integrable_sinc_sq`

The squared sinc is integrable on the line. Combining `|sinc x| ≤ 1` and
`|x sinc x| ≤ 1` gives the integrable majorant `2 / (1 + x²)`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integrable_sinc_sq :
  MeasureTheory.Integrable (fun x => Real.sinc x ^ 2) MeasureTheory.volume
```

### `PhyslibQuantumMechanics.Dynamics.Transitions.integral_sinc_sq`

**Area of the squared sinc line shape**, with `sinc 0 = 1` and angular argument `x`.

```lean
theorem PhyslibQuantumMechanics.Dynamics.Transitions.integral_sinc_sq : ∫ (x : ℝ), Real.sinc x ^ 2 = Real.pi
```
