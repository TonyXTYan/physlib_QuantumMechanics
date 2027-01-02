/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSH

/-!
# A CHSH trial with imperfectly random settings

Fix the past and the hidden state, including any randomness used to choose
the two local response tables. Each station sees only its own setting.
The setting pair can depend on this state. If every pair still has probability
at least ℓ, a local strategy wins with probability at most 1 − ℓ.

The bound concerns the actual distribution of settings. The usual conversion
from a win probability to the unweighted CHSH expression requires uniform
settings. Every trial must have two binary outputs, so a protocol with missed
detections must specify how each station scores a miss.
-/

namespace PhyslibQuantumMechanics.CHSH

noncomputable section

/-- The outputs must agree except when both stations choose their second setting. -/
def win (x y a b : Bool) : Bool := (a ^^ b) == (x && y)

/-- Joint setting probabilities at one fixed hidden state and history. -/
structure Settings where
  /-- Probability of each setting pair. -/
  mass : Bool × Bool → ℝ
  /-- Each probability is nonnegative. -/
  nonneg : ∀ s, 0 ≤ mass s
  /-- All setting pairs together have probability one. -/
  total : ∑ s, mass s = 1

/-- Win probability for local response tables A and B. -/
def Settings.winProb (p : Settings) (A B : Bool → Bool) : ℝ :=
  ∑ s, if win s.1 s.2 (A s.1) (B s.2) then p.mass s else 0

/-- Matching at the first three setting pairs forces a match at the fourth. -/
theorem exists_loss (A B : Bool → Bool) :
    ∃ s : Bool × Bool, win s.1 s.2 (A s.1) (B s.2) = false := by
  by_contra! h
  have h₀₀ := h (false, false)
  have h₀₁ := h (false, true)
  have h₁₀ := h (true, false)
  have h₁₁ := h (true, true)
  cases ha : A false <;> cases hb : B false <;>
    cases hc : A true <;> cases hd : B true <;>
    simp [win, ha, hb, hc, hd] at h₀₀ h₀₁ h₁₀ h₁₁

/-- A local strategy loses at least the probability of one setting pair. -/
theorem Settings.winProb_le (p : Settings) (A B : Bool → Bool) {ℓ : ℝ}
    (h : ∀ s, ℓ ≤ p.mass s) : p.winProb A B ≤ 1 - ℓ := by
  obtain ⟨s, hs⟩ := exists_loss A B
  let loss (t : Bool × Bool) := p.mass t -
    (if win t.1 t.2 (A t.1) (B t.2) then p.mass t else 0)
  have hn (t) : 0 ≤ loss t := by
    unfold loss
    split <;> simp [p.nonneg]
  have hl : ℓ ≤ ∑ t, loss t := calc
    ℓ ≤ p.mass s := h s
    _ = loss s := by simp [loss, hs]
    _ ≤ ∑ t, loss t := Finset.single_le_sum (fun t _ => hn t) (Finset.mem_univ s)
  unfold loss at hl
  rw [Finset.sum_sub_distrib, p.total] at hl
  exact le_sub_comm.mp hl

/-- Uniform independent setting bits give the usual three-quarter ceiling. -/
theorem Settings.uniform_le (p : Settings) (A B : Bool → Bool)
    (h : ∀ s, p.mass s = 1 / 4) : p.winProb A B ≤ 3 / 4 := by
  exact (p.winProb_le A B (fun s => (h s).ge)).trans (by norm_num)

/-- Average over a finite hidden state at a fixed history. The response tables
and setting distribution may all vary with the state. The same lower bound
on each setting probability must hold in each state. -/
theorem mixture_winProb_le {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (p : ι → Settings) (A B : ι → Bool → Bool) {ℓ : ℝ}
    (h : ∀ i s, ℓ ≤ (p i).mass s) :
    ∑ i, w i * (p i).winProb (A i) (B i) ≤ 1 - ℓ := by
  calc
    _ ≤ ∑ i, w i * (1 - ℓ) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((p i).winProb_le (A i) (B i) (h i)) (hw i)
    _ = 1 - ℓ := by rw [← Finset.sum_mul, ht, one_mul]

/-- Sharpness at every feasible floor. Put mass ℓ on the fourth pair,
spread the rest equally and have both stations always return false. -/
theorem winProb_attained {ℓ : ℝ} (h₀ : 0 ≤ ℓ) (h₁ : ℓ ≤ 1 / 4) :
    ∃ p : Settings, (∀ s, ℓ ≤ p.mass s) ∧
      p.winProb (fun _ => false) (fun _ => false) = 1 - ℓ := by
  let w (s : Bool × Bool) := if s.1 && s.2 then ℓ else (1 - ℓ) / 3
  have hw (s) : ℓ ≤ w s := by unfold w; split <;> linarith
  have ht : ∑ s, w s = 1 := by
    simp [Fintype.sum_prod_type, w]
    ring
  refine ⟨⟨w, fun s => h₀.trans (hw s), ht⟩, hw, ?_⟩
  simp [Settings.winProb, Fintype.sum_prod_type, win, w]
  ring

end
end PhyslibQuantumMechanics.CHSH
