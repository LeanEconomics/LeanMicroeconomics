/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.CorrelationLimits

/-!
# Two buyers with the values 10 and 20

Krishna, *Auction Theory*, p. 153 and Problems 10.1 and 10.3.

Each buyer has the private value `10` or `20`, with equal probability. The two values are the same
with probability `q` (`sameLaw q`). The problems have `q = 2/5`; the values are independent if
`q = 1/2`.

* `problem_10_1`: the generalized VCG mechanism, with revenue `12`; `sameLaw_surplus`: the expected
  highest value is `18`.
* `cremer_mcLean_payments`: the only payments `c_i` that extract all surplus.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

/-- The signals: `0` stands for the value `10` and `1` for the value `20`. -/
abbrev TwoTypes (_ : Fin 2) : Type := Fin 2

/-- The value `10` or `20`. -/
noncomputable def tenTwenty (s : Fin 2) : ℝ := if s = 0 then 10 else 20

/-- Private values. -/
noncomputable def twoValues (i : Fin 2) (x : ∀ j, TwoTypes j) : ℝ := tenTwenty (x i)

theorem twoValues_nonneg (i x) : 0 ≤ twoValues i x := by
  unfold twoValues tenTwenty
  split_ifs <;> norm_num

/-- Both values are `10` with probability `q/2`, both are `20` with probability `q/2`, and each of
the two other pairs has probability `(1 - q)/2`. -/
noncomputable def sameLaw (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : SignalLaw TwoTypes where
  p x := if x 0 = x 1 then q / 2 else (1 - q) / 2
  nonneg x := by split_ifs <;> linarith
  total := by
    rw [sum_pairUp]
    simp only [pairUp_zero, pairUp_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    ring

/-- The profile in which buyer `i` has `s` and the other buyer has `t`. -/
def profileOf (i s t : Fin 2) : ∀ j, TwoTypes j := fun j => if j = i then s else t

theorem glue_eq_profileOf (i s : Fin 2) (y : OthersSignals TwoTypes i) (h : 1 - i ≠ i) :
    glue i s y = profileOf i s (y ⟨1 - i, h⟩) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [glue_self]
    exact (ite_eq_left rfl).symm
  · rw [glue_ne i s y ⟨j, hj⟩, profileOf, ite_eq_right hj]
    congr 2
    omega

theorem sum_others (i s : Fin 2) (f : (∀ j, TwoTypes j) → ℝ) :
    ∑ y : OthersSignals TwoTypes i, f (glue i s y) = ∑ t, f (profileOf i s t) := by
  have h : 1 - i ≠ i := by omega
  refine Fintype.sum_equiv
    { toFun := fun y => y ⟨1 - i, h⟩
      invFun := fun t _ => t
      left_inv := fun y => ?_
      right_inv := fun t => rfl } _ _ fun y => ?_
  · funext j
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 1 - i := by omega
    rfl
  · rw [glue_eq_profileOf i s y h]
    rfl

variable {q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1}

theorem sameLaw_profileOf (i s t : Fin 2) :
    (sameLaw q h0 h1).p (profileOf i s t) = if s = t then q / 2 else (1 - q) / 2 := by
  have : (profileOf i s t 0 = profileOf i s t 1) ↔ s = t := by
    revert i s t
    decide
  change (if _ then _ else _) = _
  simp only [this]

theorem sameLaw_marginal (i s : Fin 2) : (sameLaw q h0 h1).marginal i s = 1 / 2 := by
  rw [SignalLaw.marginal, sum_others i s fun x => (sameLaw q h0 h1).p x]
  simp only [sameLaw_profileOf]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring

/-- A buyer believes that the other has the same value with probability `q`. -/
theorem sameLaw_belief_sum (i s : Fin 2) (f : (∀ j, TwoTypes j) → ℝ) :
    ∑ y, (sameLaw q h0 h1).beliefs i s y * f (glue i s y) =
      ∑ t, (if s = t then q else 1 - q) * f (profileOf i s t) := by
  have h : ∀ y, (sameLaw q h0 h1).beliefs i s y * f (glue i s y) =
      (sameLaw q h0 h1).p (glue i s y) / (1 / 2) * f (glue i s y) := fun y => by
    rw [← sameLaw_marginal (h0 := h0) (h1 := h1) i s]
    rfl
  rw [Finset.sum_congr rfl fun y _ => h y,
    sum_others i s fun x => (sameLaw q h0 h1).p x / (1 / 2) * f x]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sameLaw_profileOf]
  split_ifs <;> ring

/-- Expected payoffs in the two-value environment. -/
theorem sameLaw_interim {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i, Fin 2 → B i)
    (i s : Fin 2) (b : B i) :
    interimPayoff (sameLaw q h0 h1) Γ twoValues β i s b =
      ∑ t, (if s = t then q else 1 - q) *
        outcomePayoff Γ twoValues i (Function.update (playAt β (profileOf i s t)) i b)
          (profileOf i s t) :=
  sameLaw_belief_sum i s fun x =>
    outcomePayoff Γ twoValues i (Function.update (playAt β x) i b) x

/-- Both matrices of beliefs have full rank unless the values are independent. -/
theorem sameLaw_rank (hq : q ≠ 1 / 2) (i : Fin 2) :
    ((sameLaw q h0 h1).beliefs i).rank = Fintype.card (TwoTypes i) := by
  have hm : ∀ s, 0 < (sameLaw q h0 h1).marginal i s := fun s => by
    rw [sameLaw_marginal]; norm_num
  refine (rank_two_signals (X := TwoTypes) (P := sameLaw q h0 h1) (i := i) (s := (0 : Fin 2))
    (z := (1 : Fin 2)) (Fintype.card_fin 2) zero_ne_one (hm 0) (hm 1)).2 fun h => hq ?_
  -- compare the probabilities that the other has the value `10`
  let f : (∀ j, TwoTypes j) → ℝ := fun x => if x (1 - i) = 0 then 1 else 0
  have hf : ∀ y, f (glue i (0 : Fin 2) y) = f (glue i (1 : Fin 2) y) := fun y => by
    change (if _ then _ else _) = if _ then _ else _
    rw [glue_ne i (0 : Fin 2) y ⟨1 - i, by omega⟩, glue_ne i (1 : Fin 2) y ⟨1 - i, by omega⟩]
  have h2 := sameLaw_belief_sum (h0 := h0) (h1 := h1) i 0 f
  have h3 := sameLaw_belief_sum (h0 := h0) (h1 := h1) i 1 f
  have h4 : ∀ s t : Fin 2, f (profileOf i s t) = if t = 0 then 1 else 0 := by
    intro s t
    change (if (if 1 - i = i then s else t) = 0 then (1 : ℝ) else 0) = _
    rw [ite_eq_right (by omega : ¬ 1 - i = i)]
  rw [Finset.sum_congr rfl fun y _ => by rw [h, hf], h3] at h2
  simp only [h4, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero] at h2
  linarith

/-- **The hypotheses of Proposition 10.2 can hold**: the private values `0` and `1` satisfy both
forms of the discrete single crossing condition, and with the distribution `sameLaw q`, `q ≠ 1/2`,
all matrices of beliefs have full row rank. -/
theorem proposition_10_2_instance (hq : q ≠ 1 / 2) :
    (gridValues fun _ : Fin 2 => 2).StrictCrossing ∧
      (gridValues fun _ : Fin 2 => 2).SingleCrossing ∧
      ∀ i, (SignalLaw.beliefs (X := (gridValues fun _ : Fin 2 => 2).Signal)
        (sameLaw q h0 h1) i).rank = 2 :=
  ⟨gridValues_strictCrossing _, (gridValues_strictCrossing _).singleCrossing, fun i =>
    (sameLaw_rank hq i).trans (Fintype.card_fin 2)⟩

/-- The highest value. -/
theorem iSup_twoValues (x : ∀ j, TwoTypes j) :
    ⨆ i, twoValues i x = max (tenTwenty (x 0)) (tenTwenty (x 1)) := by
  refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact le_ciSup (Finite.bddAbove_range fun i => twoValues i x) 0
  · exact le_ciSup (Finite.bddAbove_range fun i => twoValues i x) 1

/-- The expected highest value is `20 - 5 q`. -/
theorem sameLaw_surplus : surplus (sameLaw q h0 h1) twoValues = 20 - 5 * q := by
  rw [surplus, sum_pairUp]
  simp only [iSup_twoValues, sameLaw, pairUp_zero, pairUp_one, Fin.sum_univ_two, ↓reduceIte,
    zero_ne_one, one_ne_zero, tenTwenty]
  norm_num
  ring

theorem twoValues_profileOf (i s t k : Fin 2) :
    twoValues k (profileOf i s t) = if k = i then tenTwenty s else tenTwenty t := by
  unfold twoValues profileOf
  split_ifs <;> rfl

theorem update_profileOf (i s t z : Fin 2) :
    Function.update (profileOf i s t) i z = profileOf i z t := by
  revert i s t z
  decide

/-! ### Problem 10.1 -/

/-- The generalized VCG mechanism (10.2), (10.3) for two buyers with the values `10` and `20`. -/
noncomputable def twoValueVCG : Mechanism TwoTypes :=
  thresholdMechanism twoValues (equalShare twoValues)

/-- **Problem 10.1, the mechanism** (Krishna, p. 154). If the values are the same, each buyer gets
the object with probability `1/2`. Otherwise the buyer with the value `20` gets it. The winner pays
the value of the other buyer (`t` is the report of the other). -/
theorem problem_10_1_mechanism (i s t : Fin 2) :
    twoValueVCG.alloc (profileOf i s t) i = (if s = t then 1 / 2 else if s = 1 then 1 else 0) ∧
      twoValueVCG.pay (profileOf i s t) i =
        (if s = t then 1 / 2 else if s = 1 then 1 else 0) * tenTwenty t := by
  have hl : IsLeast {z | 0 < equalShare twoValues (Function.update (profileOf i s t) i z) i} t := by
    constructor
    · refine equalShare_pos_iff.2 fun k => ?_
      rw [update_profileOf, twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl]
      split_ifs <;> exact le_rfl
    · intro z hz
      have hz' := equalShare_pos_iff.1 hz (1 - i)
      rw [update_profileOf, twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl,
        ite_eq_right (by omega)] at hz'
      revert hz'
      unfold tenTwenty
      have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
      rcases h01 t with rfl | rfl <;> rcases h01 z with rfl | rfl <;> norm_num
  have ha : twoValueVCG.alloc (profileOf i s t) i =
      if s = t then 1 / 2 else if s = 1 then 1 else 0 := by
    change equalShare twoValues (profileOf i s t) i = _
    obtain ⟨e1, e2, e3⟩ := equation_10_2 twoValues (profileOf i s t) i
    split_ifs with h h'
    · have hall : ∀ k, twoValues k (profileOf i s t) = twoValues i (profileOf i s t) := by
        intro k
        rw [twoValues_profileOf, twoValues_profileOf, h]
        split_ifs <;> rfl
      rw [e3 fun k => (hall k).le, Finset.filter_true_of_mem fun k _ => hall k]
      simp
    · refine e1 fun k hk => ?_
      rw [twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl, ite_eq_right hk, h',
        show t = 0 by omega]
      norm_num [tenTwenty]
    · refine e2 ⟨1 - i, ?_⟩
      rw [twoValues_profileOf, twoValues_profileOf, ite_eq_left rfl, ite_eq_right (by omega),
        show s = 0 by omega, show t = 1 by omega]
      norm_num [tenTwenty]
  refine ⟨ha, ?_⟩
  change equalShare twoValues (profileOf i s t) i * twoValues i _ = _
  rw [pivotalSignal_eq hl, update_profileOf, twoValues_profileOf, ite_eq_left rfl]
  exact congrArg (· * tenTwenty t) ha

/-- Truth-telling is an efficient ex post equilibrium of the mechanism. -/
theorem problem_10_1_exPost : IsExPostEq twoValueVCG twoValues (truthful TwoTypes) ∧
    EfficientRule twoValues twoValueVCG.alloc := by
  have hmono : StrictMono tenTwenty := by
    intro a b hab
    rw [show a = 0 by omega, show b = 1 by omega]
    norm_num [tenTwenty]
  refine ⟨(threshold_exPost (fun x i z z' h => ?_) (sharpThresholds_equalShare
    (fun x i z h hz k hk => ?_) fun x i h => discrete_least (S := {z : Fin 2 | _})
      ⟨x i, by simpa using h⟩)).1, efficientRule_equalShare _⟩
  · simp only [twoValues, Function.update_self]
    exact hmono.monotone h
  · simp only [twoValues, Function.update_self, Function.update_of_ne hk]
    exact (h k).trans_lt (hmono hz)

theorem pairUp_eq_profileOf (a b : Fin 2) :
    pairUp (X := TwoTypes) a b = profileOf 0 a b ∧
      pairUp (X := TwoTypes) a b = profileOf 1 b a := by
  constructor <;> funext j <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl

/-- The expected revenue of a direct mechanism in the two-value environment. -/
theorem sameLaw_revenue (K : Mechanism TwoTypes) :
    revenue (sameLaw q h0 h1) K (truthful TwoTypes) = ∑ a : Fin 2, ∑ b : Fin 2,
      (if a = b then q / 2 else (1 - q) / 2) *
        (K.pay (profileOf 0 a b) 0 + K.pay (profileOf 1 b a) 1) := by
  rw [revenue, sum_pairUp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_two, playAt_truthful]
  nth_rw 2 [(pairUp_eq_profileOf a b).1]
  rw [(pairUp_eq_profileOf a b).2, ← (pairUp_eq_profileOf a b).1, (pairUp_eq_profileOf a b).2]
  rfl

/-- The generalized VCG mechanism has the expected revenue `10 + 5 q`. -/
theorem twoValueVCG_revenue :
    revenue (sameLaw q h0 h1) twoValueVCG (truthful TwoTypes) = 10 + 5 * q := by
  rw [sameLaw_revenue]
  simp only [problem_10_1_mechanism, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero,
    tenTwenty]
  ring

/-- **Problem 10.1, the revenue** (Krishna, p. 154): with `q = 2/5` the expected revenue of the
generalized VCG mechanism is `12`. The expected highest value is `18`. -/
theorem problem_10_1 (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1) :
    revenue (sameLaw (2 / 5) h0 h1) twoValueVCG (truthful TwoTypes) = 12 ∧
      surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
  rw [twoValueVCG_revenue, sameLaw_surplus]
  norm_num

/-- The payoffs in the generalized VCG mechanism: a buyer with the value `20` whose rival has `10`
gets `10`, and everybody else gets nothing. -/
theorem twoValueVCG_payoff (i s t : Fin 2) :
    outcomePayoff twoValueVCG twoValues i (profileOf i s t) (profileOf i s t) =
      if s = 1 ∧ t = 0 then 10 else 0 := by
  rw [outcomePayoff, (problem_10_1_mechanism i s t).1, (problem_10_1_mechanism i s t).2,
    twoValues_profileOf, ite_eq_left rfl]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> norm_num [tenTwenty]

/-! ### Problem 10.3 -/

/-- Expected payoffs from truth-telling in a direct mechanism. -/
theorem sameLaw_interim_truthful (K : Mechanism TwoTypes) (i s : Fin 2) :
    interimPayoff (sameLaw q h0 h1) K twoValues (truthful TwoTypes) i s s =
      ∑ t, (if s = t then q else 1 - q) *
        outcomePayoff K twoValues i (profileOf i s t) (profileOf i s t) := by
  rw [sameLaw_interim]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [playAt_truthful, update_profileOf]

/-- **The Crémer-McLean payments in the two-value environment** (Krishna, p. 152 and Problem 10.3).
If `q ≠ 1/2`, the additional payments that make all expected payoffs zero are unique: buyer `i` pays
`10 (1 - q)² / (1 - 2 q)` if the other reports `10`, and `- 10 q (1 - q) / (1 - 2 q)` if the other
reports `20`. Both grow without bound as `q` approaches `1/2`, the case of independent values. -/
theorem cremer_mcLean_payments (hq : q ≠ 1 / 2) (c : ∀ i, OthersSignals TwoTypes i → ℝ) :
    (∀ i s, interimPayoff (sameLaw q h0 h1) (withLottery twoValueVCG c) twoValues
        (truthful TwoTypes) i s s = 0) ↔
      ∀ i, c i (fun _ => (0 : Fin 2)) = 10 * (1 - q) ^ 2 / (1 - 2 * q) ∧
        c i (fun _ => (1 : Fin 2)) = -(10 * q * (1 - q) / (1 - 2 * q)) := by
  have hd : 1 - 2 * q ≠ 0 := fun h => hq (by linarith)
  have hpay : ∀ i s, interimPayoff (sameLaw q h0 h1) (withLottery twoValueVCG c) twoValues
      (truthful TwoTypes) i s s = ∑ t, (if s = t then q else 1 - q) *
        ((if s = 1 ∧ t = 0 then 10 else 0) - c i (fun _ => t)) := by
    intro i s
    rw [sameLaw_interim_truthful]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2 : (fun j : {j // j ≠ i} => profileOf i s t j) = fun _ => t :=
      funext fun j => ite_eq_right j.2
    have h3 : (withLottery twoValueVCG c).pay (profileOf i s t) i =
        twoValueVCG.pay (profileOf i s t) i + c i (fun _ => t) := by
      rw [← h2]; rfl
    rw [← twoValueVCG_payoff i s t, outcomePayoff, h3, outcomePayoff]
    simp only [withLottery]
    ring
  have hs : ∀ i, (∀ s, interimPayoff (sameLaw q h0 h1) (withLottery twoValueVCG c) twoValues
      (truthful TwoTypes) i s s = 0) ↔
        (q * -c i (fun _ => (0 : Fin 2)) + (1 - q) * -c i (fun _ => (1 : Fin 2)) = 0 ∧
          (1 - q) * (10 - c i (fun _ => (0 : Fin 2))) + q * -c i (fun _ => (1 : Fin 2)) = 0) := by
    intro i
    rw [Fin.forall_fin_two, hpay, hpay]
    simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, false_and, and_false,
      and_self, zero_sub]
  refine forall_congr' fun i => (hs i).trans ?_
  generalize c i (fun _ => (0 : Fin 2)) = a
  generalize c i (fun _ => (1 : Fin 2)) = b
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · rw [eq_div_iff hd]
      linear_combination q * e1 - (1 - q) * e2
    · rw [← neg_div, eq_div_iff hd]
      linear_combination -(1 - q) * e1 + q * e2
  · rintro ⟨rfl, rfl⟩
    have hr : (1 - 2 * q) * (1 - 2 * q)⁻¹ = 1 := mul_inv_cancel₀ hd
    simp only [div_eq_mul_inv]
    constructor
    · ring
    · linear_combination -10 * (1 - q) * hr

end Krishna.InterdependentMechanisms
