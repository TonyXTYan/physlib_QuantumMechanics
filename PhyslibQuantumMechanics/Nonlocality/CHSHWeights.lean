/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.FineBoxes

/-!
# CHSH wins, setting weights and measurement independence

The win rate averages four conditional win probabilities with the actual
setting weights. The signed CHSH score S uses all four pairs equally.

* `Settings.uniform_iff` characterises when the conversion to 1/2 + S/8
  holds on every local table.
* `Settings.game_diff_le` and `Settings.variation_attained` bound the
  effect of changing the weights with the output table held fixed.
  A no-signalling table attains the full total variation distance.
* `Mixture.score_le` bounds the observed score when settings are uniform
  in aggregate but depend on the hidden state. The conditional floor ℓ
  gives the sharp upper bound 4 − 8ℓ.
* `Mixture.bragg_iff` finds exactly how much setting dependence suffices
  to simulate the ideal Bragg pair, including every output probability.

All probabilities refer to complete binary trials. The mixture uses a
finite hidden state and local response tables. Its observed conditional
output table need not admit a setting-independent local model.
-/

namespace PhyslibQuantumMechanics.CHSH

noncomputable section
open Fine

/-- Probability of winning conditional on the setting pair s. -/
def chance (P : Table) (s : Bool × Bool) : ℝ :=
  ∑ a, ∑ b, if win s.1 s.2 a b then P s.1 s.2 a b else 0

/-- The win probability at any one setting pair belongs to [0,1]. -/
theorem chance_mem {P : Table} (h : Valid P) (s : Bool × Bool) :
    chance P s ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split <;> simp [h.1]
  · rw [← h.2 s.1 s.2]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split <;> simp [h.1]

namespace Settings

/-- Game win probability, using the actual distribution of setting pairs. -/
def game (p : Settings) (P : Table) : ℝ := ∑ s, p.mass s * chance P s

/-- On deterministic local tables the weighted game is the original trial score. -/
theorem game_deterministic (p : Settings) (q : Plan) :
    p.game (deterministic q) = p.winProb (answer q.1) (answer q.2) := by
  unfold game winProb
  refine Finset.sum_congr rfl fun s _ => ?_
  cases hx : answer q.1 s.1 <;> cases hy : answer q.2 s.2 <;>
    simp [chance, deterministic, hx, hy]

/-- Independent fair setting bits. -/
def uniform : Settings where
  mass _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num

/-- The usual conversion from the signed CHSH score uses uniform weights.
The output table need only be valid. -/
theorem uniform_game {P : Table} (h : Valid P) :
    uniform.game P = 1 / 2 + Fine.score P false false / 8 := by
  have ht := h.2
  simp only [Fintype.sum_bool] at ht
  simp [game, uniform, Fintype.sum_prod_type, chance, win, Fine.score, corr]
  linarith only [ht false false, ht false true, ht true false, ht true true]

/-- Total variation distance between two laws on the four setting pairs. -/
def variation (p q : Settings) : ℝ := (∑ s, |p.mass s - q.mass s|) / 2

private theorem centred (p q : Settings) (P : Table) :
    p.game P - q.game P = ∑ s, (p.mass s - q.mass s) * (chance P s - 1 / 2) := by
  simp only [game, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
    p.total, q.total]
  ring

/-- Changing the setting weights with the same conditional outputs changes
the win probability by at most the total variation distance. -/
theorem game_diff_le (p q : Settings) {P : Table} (h : Valid P) :
    |p.game P - q.game P| ≤ p.variation q := by
  rw [centred, variation, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hs := chance_mem h s
  have hl : |chance P s - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  rw [abs_mul, div_eq_mul_one_div |p.mass s - q.mass s|]
  exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)

/-- Sharp error in using the usual conversion under biased settings. -/
theorem game_bias_le (p : Settings) {P : Table} (h : Valid P) :
    |p.game P - (1 / 2 + Fine.score P false false / 8)| ≤ p.variation uniform := by
  rw [← uniform_game h]
  exact p.game_diff_le uniform h

private theorem chance_isotropic (v : ℝ) (s : Bool × Bool) :
    chance (isotropic v) s = (1 + v) / 2 := by
  rcases s with ⟨_|_, _|_⟩ <;> simp [chance, isotropic, win] <;> ring

/-- Even restricting to no-signalling tables, the variation bound is exact.
At settings gaining weight, use fair bits of the winning parity. At all
other settings use fair bits of the losing parity. -/
theorem variation_attained (p q : Settings) :
    ∃ P, Valid P ∧ NoSignalling P ∧ p.game P - q.game P = p.variation q := by
  let v (s : Bool × Bool) : ℝ := if q.mass s ≤ p.mass s then 1 else -1
  let P : Table := fun x y => isotropic (v (x, y)) x y
  have hv (s) : Valid (isotropic (v s)) := by
    rw [isotropic_valid_iff]
    unfold v
    split <;> norm_num
  have hm (x y c) := isotropic_marginals (v (x,y)) x y c
  refine ⟨P, ⟨fun x y => (hv (x,y)).1 x y, fun x y => (hv (x,y)).2 x y⟩,
    ⟨fun x y z a => (hm x y a).1.trans (hm x z a).1.symm,
      fun x z y b => (hm x y b).2.trans (hm z y b).2.symm⟩, ?_⟩
  rw [centred, variation, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : chance P s = (1 + v s) / 2 := chance_isotropic (v s) s
  rw [he]
  unfold v
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring

end Settings

/-- A local plan with a single loss, at t. The shared bit f can flip both
outputs without changing which settings win. -/
def oneLoss (t : Bool × Bool) (f : Bool) : Plan :=
  let a x := (x && !t.2) ^^ f
  let b y := (y && !t.1) ^^ (!t.1 && !t.2) ^^ f
  ((a false, a true), (b false, b true))

/-- Each of the four setting pairs can be the sole loss. -/
theorem oneLoss_win (t : Bool × Bool) (f : Bool) (s : Bool × Bool) :
    win s.1 s.2 (answer (oneLoss t f).1 s.1) (answer (oneLoss t f).2 s.2) = true ↔ s ≠ t := by
  revert t f s
  decide

/-- The actual win probability of this local plan is one minus the
weight of its losing pair. -/
theorem Settings.game_oneLoss (p : Settings) (t : Bool × Bool) (f : Bool) :
    p.game (deterministic (oneLoss t f)) = 1 - p.mass t := by
  rw [p.game_deterministic, Settings.winProb]
  have he (s : Bool × Bool) :
      (if win s.1 s.2 (answer (oneLoss t f).1 s.1) (answer (oneLoss t f).2 s.2)
        then p.mass s else 0) = p.mass s - (if s = t then p.mass s else 0) := by
    simp only [oneLoss_win]
    by_cases h : s = t <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, p.total, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- The unweighted CHSH score of each one-loss plan is two. -/
theorem oneLoss_score (t : Bool × Bool) (f : Bool) :
    Fine.score (deterministic (oneLoss t f)) false false = 2 := by
  have h := Settings.uniform_game (deterministic_law (oneLoss t f)).1
  rw [Settings.game_oneLoss] at h
  unfold Settings.uniform at h
  dsimp only at h
  linarith

/-- The conversion formula holds for every local binary table exactly
when the four setting pairs have equal probability. -/
theorem Settings.uniform_iff (p : Settings) :
    (∀ P ∈ localPolytope, p.game P = 1 / 2 + Fine.score P false false / 8) ↔
      ∀ s, p.mass s = 1 / 4 := by
  constructor
  · intro h s
    have he := h (deterministic (oneLoss s false))
      (subset_convexHull ℝ _ ⟨oneLoss s false, rfl⟩)
    rw [p.game_oneLoss, oneLoss_score] at he
    linarith
  · intro h P hp
    rw [← Settings.uniform_game (local_constraints hp).1]
    simp only [Settings.game, h, Settings.uniform]

/-- A finite hidden state drawn before the settings. It fixes both local
response tables and a conditional law for the pair of settings. -/
structure Mixture (ι : Type*) [Fintype ι] where
  /-- Hidden-state probabilities. -/
  weight : ι → ℝ
  /-- Each state has nonnegative weight. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- Total probability one. -/
  total : ∑ i, weight i = 1
  /-- Conditional distribution of the setting pair. -/
  inputs : ι → Settings
  /-- Both stations' local answers for each setting. -/
  plan : ι → Plan

namespace Mixture

variable {ι : Type*} [Fintype ι] (M : Mixture ι) {p : Settings} {P : Table}

/-- Equality of the full joint laws, before and after averaging over
the hidden variable. No division by a zero setting probability is needed. -/
def Yields (p : Settings) (P : Table) : Prop :=
  ∀ s : Bool × Bool, ∀ a b, (∑ i, M.weight i * (M.inputs i).mass s *
    deterministic (M.plan i) s.1 s.2 a b) = p.mass s * P s.1 s.2 a b

/-- Summing out both answers recovers the observed setting probabilities. -/
theorem setting_mass (h : M.Yields p P) (hv : Valid P) (s : Bool × Bool) :
    ∑ i, M.weight i * (M.inputs i).mass s = p.mass s := by
  have he := congrArg (fun f : Bool → Bool → ℝ => ∑ a, ∑ b, f a b)
    (funext fun a => funext fun b => h s a b)
  simp only [Fintype.sum_bool, ← Finset.sum_add_distrib, ← mul_add] at he
  have ht (Q : Table) (hq : Valid Q) :
      Q s.1 s.2 true true + Q s.1 s.2 true false +
        (Q s.1 s.2 false true + Q s.1 s.2 false false) = 1 := by
    simpa only [Fintype.sum_bool] using hq.2 s.1 s.2
  simp only [ht P hv, fun i => ht _ (deterministic_law (M.plan i)).1, mul_one] at he
  exact he

/-- The observed win probability is the average of the local win rates
under the corresponding conditional setting laws. -/
theorem game_eq (h : M.Yields p P) :
    p.game P = ∑ i, M.weight i *
      (M.inputs i).winProb (answer (M.plan i).1) (answer (M.plan i).2) := by
  unfold Yields at h
  simp_rw [← Settings.game_deterministic, Settings.game, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [chance, Fintype.sum_bool, mul_add, mul_ite, mul_zero, ← mul_assoc,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, h]

/-- For uniform observed settings, a conditional floor ℓ implies the
signed CHSH bound 4 − 8ℓ. It reduces to two at ℓ = 1/4. -/
theorem score_le (h : M.Yields Settings.uniform P) (hv : Valid P)
    {ℓ : ℝ} (hf : ∀ i s, ℓ ≤ (M.inputs i).mass s) :
    Fine.score P false false ≤ 4 - 8 * ℓ := by
  have he := M.game_eq h
  rw [Settings.uniform_game hv] at he
  have hl := mixture_winProb_le M.weight M.nonneg M.total M.inputs
    (fun i => answer (M.plan i).1) (fun i => answer (M.plan i).2) hf
  linarith

end Mixture

/-! ## A setting source that avoids a plan's losing pair -/

variable {ℓ : ℝ}

/-- Give setting pair t probability ℓ and split the rest equally. -/
def Settings.biased (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) (t : Bool × Bool) : Settings where
  mass s := if s = t then ℓ else (1 - ℓ) / 3
  nonneg s := by split <;> linarith [h.1, h.2]
  total := by rcases t with ⟨_|_, _|_⟩ <;> simp [Fintype.sum_prod_type] <;> ring

/-- All four probabilities respect the specified floor. -/
theorem Settings.biased_floor (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) (t s : Bool × Bool) :
    ℓ ≤ (biased h t).mass s := by
  simp only [biased]
  split <;> linarith [h.2]

/-- With the last pair sampled one time in eight, two constant answers
win seven times in eight while their unweighted CHSH score remains two. -/
theorem constant_example :
    let p := Settings.biased (ℓ := 1/8) (by norm_num) (true, true)
    let P := deterministic ((false, false), (false, false))
    (∀ s, 1 / 8 ≤ p.mass s) ∧ p.mass (true,true) = 1 / 8 ∧
      p.game P = 7 / 8 ∧ Fine.score P false false = 2 := by
  intro p P
  refine ⟨Settings.biased_floor _ _, rfl, ?_, oneLoss_score (true,true) false⟩
  change p.game (deterministic (oneLoss (true,true) false)) = _
  rw [Settings.game_oneLoss]
  norm_num [p, Settings.biased]

namespace Mixture

/-- Draw a losing pair and shared flip uniformly. Given these hidden bits,
sample settings with the least weight on this plan's losing pair. -/
def dependent (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) : Mixture ((Bool × Bool) × Bool) where
  weight _ := 1 / 8
  nonneg _ := by norm_num
  total := by norm_num
  inputs i := Settings.biased h i.1
  plan i := oneLoss i.1 i.2

/-- The setting frequencies are uniform, and every observed output cell
matches the isotropic table of visibility 1 − 2ℓ. -/
theorem dependent_yields (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (dependent h).Yields Settings.uniform (isotropic (1 - 2 * ℓ)) := by
  rintro ⟨_|_, _|_⟩ (_|_) (_|_) <;>
    simp [dependent, Settings.biased, Settings.uniform, Fintype.sum_prod_type,
      deterministic, oneLoss, answer, isotropic, win] <;> ring

/-- The score bound is sharp at every feasible conditional floor, even
with uniform observed settings and no-signalling outputs. -/
theorem attains (h : ℓ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    let M := dependent h
    let P := isotropic (1 - 2 * ℓ)
    (∀ i s, ℓ ≤ (M.inputs i).mass s) ∧ M.Yields Settings.uniform P ∧
      Valid P ∧ NoSignalling P ∧ Fine.score P false false = 4 - 8 * ℓ := by
  refine ⟨fun i => Settings.biased_floor h i.1, dependent_yields h,
    (isotropic_valid_iff _).mpr ?_, isotropic_noSignalling _, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  · simp [score_isotropic]
    ring

/-- With every conditional probability at least one eighth, the observed
settings are uniform and the score is three. No setting-independent
local mixture can reproduce this same conditional output table. -/
theorem positive_floor :
    let M := dependent (ℓ := 1 / 8) (by norm_num)
    let P := isotropic (3 / 4)
    (∀ i s, 1 / 8 ≤ (M.inputs i).mass s) ∧ (∀ s, ∑ i, M.weight i *
      (M.inputs i).mass s = 1 / 4) ∧ M.Yields Settings.uniform P ∧
      Valid P ∧ NoSignalling P ∧ Fine.score P false false = 3 ∧ P ∉ localPolytope := by
  intro M P
  have h := attains (ℓ := 1 / 8) (by norm_num)
  dsimp only at h
  rw [show (1 : ℝ) - 2 * (1 / 8) = 3 / 4 by norm_num] at h
  obtain ⟨hf, hy, hv, hn, hs⟩ := h
  refine ⟨hf, M.setting_mass hy hv, hy, hv, hn, hs.trans (by norm_num), ?_⟩
  norm_num [P, isotropic_local_iff]

/-- Exactly when a finite hidden mixture with local answers can simulate
the full ideal Bragg table at the phases in `Fine.isotropic_bragg`. The
observed setting pairs are uniform. The required conditional floor may
be as high as (2 − √2)/4. -/
theorem bragg_iff (α ℓ : ℝ) :
    (∃ (ι : Type) (_ : Fintype ι) (M : Mixture ι), (∀ i s, ℓ ≤ (M.inputs i).mass s) ∧
      M.Yields Settings.uniform (fun x y a b =>
        Bell.outProb (Bragg.splitter (if x then α + Real.pi / 2 else α))
          (Bragg.splitter (if y then 5 * Real.pi / 4 else 3 * Real.pi / 4))
          (Bell.momentumPair α) (if a then 1 else 0) (if b then 1 else 0))) ↔
      ℓ ≤ (2 - Real.sqrt 2) / 4 := by
  simp_rw [← isotropic_bragg]
  let r := (2 - Real.sqrt 2) / 4
  have h₁ : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hr : r ∈ Set.Icc (0 : ℝ) (1 / 4) := by unfold r; constructor <;> linarith
  have he : 1 - 2 * r = Real.sqrt 2 / 2 := by unfold r; ring
  have h := attains hr
  dsimp only at h
  rw [he] at h
  obtain ⟨hf, hy, hv, _, hs⟩ := h
  constructor
  · rintro ⟨ι, _, M, hl, ha⟩
    have hb := M.score_le ha hv hl
    rw [hs] at hb
    unfold r at hb
    linarith
  · intro hl
    exact ⟨_, inferInstance, dependent hr, fun i s => hl.trans (hf i s), hy⟩

end Mixture
end
end PhyslibQuantumMechanics.CHSH
