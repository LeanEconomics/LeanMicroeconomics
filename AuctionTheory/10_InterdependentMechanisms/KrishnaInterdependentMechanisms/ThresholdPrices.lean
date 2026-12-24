/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.SellingMechanisms
import KrishnaEnglishEfficiency.SecondPriceAuction

/-!
# Prices equal to the value at the smallest winning signal

Krishna, *Auction Theory*, pp. 148-151. The common part of the generalized VCG mechanism with
continuous and with discrete signals.

* `thresholdMechanism v Q`: the allocation rule is `Q`, and a buyer who gets the object pays his
  value at the smallest signal with which he would have a chance to get it, given the signals of the
  others (`pivotalSignal`).
* `threshold_exPost`: truth-telling is an ex post equilibrium, with nonnegative payoffs, if a buyer
  who has a chance to win gets the object *for sure* when his signal is higher.
* `equalShare`: the efficient rule (10.2), which gives the object to each buyer with the highest
  value with equal probability, and `efficientRule_equalShare`.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} {X : ι → Type*} [DecidableEq ι] [∀ i, LinearOrder (X i)]

open Classical in
/-- **The signal `y_i(x_{-i})`** (Krishna, p. 148): the smallest signal with which buyer `i` has a
chance to get the object, given the signals of the others. If there is none, the value does not
matter, because then `i` never gets the object; it is `x_i` by convention. -/
noncomputable def pivotalSignal (Q : (∀ j, X j) → ι → ℝ) (i : ι) (x : ∀ j, X j) : X i :=
  if h : ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y then h.choose else x i

/-- Allocate by `Q`, and let a buyer who gets the object pay his value at the smallest winning
signal. -/
noncomputable def thresholdMechanism (v : ι → (∀ j, X j) → ℝ) (Q : (∀ j, X j) → ι → ℝ) :
    Mechanism X where
  alloc := Q
  pay x i := Q x i * v i (Function.update x i (pivotalSignal Q i x))

theorem pivotalSignal_eq {Q : (∀ j, X j) → ι → ℝ} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsLeast {z | 0 < Q (Function.update x i z) i} y) : pivotalSignal Q i x = y := by
  have he : ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y := ⟨y, h⟩
  simp only [pivotalSignal, he, ↓reduceDIte]
  exact he.choose_spec.unique h

/-- The smallest winning signal does not depend on the buyer's own report, and so neither does the
price (Krishna, p. 149). -/
theorem pivotalSignal_update {Q : (∀ j, X j) → ι → ℝ} {i : ι} {x : ∀ j, X j} {y z : X i}
    (h : IsLeast {z | 0 < Q (Function.update x i z) i} y) :
    pivotalSignal Q i (Function.update x i z) = y :=
  pivotalSignal_eq (by simpa only [Function.update_idem] using h)

/-- The rule `Q` has *sharp thresholds*: `Q` consists of probabilities; the
signals with which a buyer has a chance to win have a smallest element if there are any; and with
any higher signal he wins for sure. -/
structure SharpThresholds (Q : (∀ j, X j) → ι → ℝ) : Prop where
  nonneg : ∀ x i, 0 ≤ Q x i
  le_one : ∀ x i, Q x i ≤ 1
  least : ∀ x i, 0 < Q x i → ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y
  raise : ∀ x i z, 0 < Q x i → x i < z → Q (Function.update x i z) i = 1

/-- **The payoff from the report `z`** when the signals are `x` is `Q_i(z, x_{-i})` times the
difference between the value `v_i(x)` and a price that does not depend on the report. -/
theorem threshold_payoff {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ} {x : ∀ j, X j} {i : ι}
    {y : X i} (h : IsLeast {z | 0 < Q (Function.update x i z) i} y) (z : X i) :
    outcomePayoff (thresholdMechanism v Q) v i (Function.update x i z) x =
      Q (Function.update x i z) i * (v i x - v i (Function.update x i y)) := by
  simp only [outcomePayoff, thresholdMechanism, pivotalSignal_update h, Function.update_idem]
  ring

/-- If a buyer cannot win whatever he reports, all his reports give him zero. -/
theorem threshold_payoff_zero {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ} {b x : ∀ j, X j}
    {i : ι} (h : Q b i = 0) : outcomePayoff (thresholdMechanism v Q) v i b x = 0 := by
  simp only [outcomePayoff, thresholdMechanism, h, zero_mul, sub_zero]

/-- **Truth-telling is an ex post equilibrium** of the threshold mechanism, and no buyer ever has a
negative payoff, if values are nondecreasing in the buyers' own signals and `Q` has sharp
thresholds. This is the argument for Proposition 10.1 (Krishna, pp. 149-150). -/
theorem threshold_exPost {v : ι → (∀ j, X j) → ℝ} {Q : (∀ j, X j) → ι → ℝ}
    (hv : ∀ x i, Monotone fun z => v i (Function.update x i z)) (hQ : SharpThresholds Q) :
    IsExPostEq (thresholdMechanism v Q) v (truthful X) ∧
      ∀ x i, 0 ≤ outcomePayoff (thresholdMechanism v Q) v i x x := by
  have hself : ∀ (x : ∀ j, X j) i, Function.update x i (x i) = x := fun x i =>
    Function.update_eq_self i x
  have hle : ∀ x i {z z' : X i}, 0 < Q (Function.update x i z) i → z < z' →
      Q (Function.update x i z') i = 1 := by
    intro x i z z' h hz
    have := hQ.raise (Function.update x i z) i z' h (by simpa using hz)
    rwa [Function.update_idem] at this
  -- compare any report `z` with the truth
  have key : ∀ x i, (∀ z : X i, outcomePayoff (thresholdMechanism v Q) v i (Function.update x i z) x
      ≤ outcomePayoff (thresholdMechanism v Q) v i x x) ∧
        0 ≤ outcomePayoff (thresholdMechanism v Q) v i x x := by
    intro x i
    by_cases hex : ∃ z, 0 < Q (Function.update x i z) i
    · obtain ⟨z₀, hz₀⟩ := hex
      obtain ⟨y, hy⟩ : ∃ y, IsLeast {z | 0 < Q (Function.update x i z) i} y := by
        simpa only [Function.update_idem] using hQ.least _ i hz₀
      have htrue := threshold_payoff (v := v) hy (x i)
      rw [hself] at htrue
      have hmono := hv x i
      rcases lt_trichotomy (x i) y with hlt | heq | hgt
      · -- the true signal is too low to win
        have h0 : Q x i = 0 := by
          by_contra hne
          have : 0 < Q x i := lt_of_le_of_ne (hQ.nonneg x i) (Ne.symm hne)
          rw [← hself x i] at this
          exact absurd (hy.2 this) (not_le.2 hlt)
        rw [htrue, h0, zero_mul]
        refine ⟨fun z => ?_, le_rfl⟩
        rw [threshold_payoff hy]
        have h1 := hmono hlt.le
        simp only [hself] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (hQ.nonneg _ i) (by linarith)
      · have h0 : v i x - v i (Function.update x i y) = 0 := by rw [← heq, hself, sub_self]
        rw [htrue, h0, mul_zero]
        exact ⟨fun z => by rw [threshold_payoff hy, h0, mul_zero], le_rfl⟩
      · have h1 : Q x i = 1 := by
          have := hle x i hy.1 hgt
          rwa [hself] at this
        have h2 := hmono hgt.le
        simp only [hself] at h2
        rw [htrue, h1, one_mul]
        refine ⟨fun z => ?_, by linarith⟩
        rw [threshold_payoff hy]
        have h3 := hQ.le_one (Function.update x i z) i
        nlinarith
    · push Not at hex
      have h0 : ∀ z, Q (Function.update x i z) i = 0 := fun z =>
        le_antisymm (hex z) (hQ.nonneg _ i)
      have h1 := h0 (x i)
      rw [hself] at h1
      rw [threshold_payoff_zero h1]
      exact ⟨fun z => (threshold_payoff_zero (h0 z)).le, le_rfl⟩
  refine ⟨fun x i z => ?_, fun x i => (key x i).2⟩
  rw [playAt_truthful]
  exact (key x i).1 z

/-! ### Equal division among the buyers with the highest value -/

variable [Fintype ι]

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
open Classical in
/-- **(10.2)** (Krishna, p. 148): each buyer whose value is the highest at the reported signals gets
the object with the same probability. -/
noncomputable def equalShare (v : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) (i : ι) : ℝ :=
  if ∀ k, v k x ≤ v i x then ((EnglishEfficiency.highBidders fun k => v k x).card : ℝ)⁻¹ else 0

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
/-- A buyer has a chance to get the object if and only if his value is maximal. -/
theorem equalShare_pos_iff {v : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} {i : ι} :
    0 < equalShare v x i ↔ ∀ k, v k x ≤ v i x := by
  unfold equalShare
  split_ifs with h
  · refine iff_of_true ?_ h
    have : 0 < (EnglishEfficiency.highBidders fun k => v k x).card :=
      Finset.card_pos.2 ⟨i, EnglishEfficiency.mem_highBidders.2 h⟩
    positivity
  · exact iff_of_false (lt_irrefl _) h

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
/-- Equal division among the buyers with the highest value is an efficient rule. -/
theorem efficientRule_equalShare [Nonempty ι] (v : ι → (∀ j, X j) → ℝ) :
    EfficientRule v (equalShare v) := by
  classical
  intro x
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => equalShare_pos_iff.1 hi⟩
  · unfold equalShare
    split_ifs
    · positivity
    · exact le_rfl
  · obtain ⟨m, hm⟩ := Finite.exists_max fun k => v k x
    have hc : ((EnglishEfficiency.highBidders fun k => v k x).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨m, EnglishEfficiency.mem_highBidders.2 hm⟩).ne'
    have : ∀ i, equalShare v x i = if i ∈ EnglishEfficiency.highBidders fun k => v k x then
        ((EnglishEfficiency.highBidders fun k => v k x).card : ℝ)⁻¹ else 0 := fun i => by
      simp only [equalShare, EnglishEfficiency.mem_highBidders]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

omit [DecidableEq ι] [∀ i, LinearOrder (X i)] in
/-- **(10.2)** (Krishna, p. 148): `Q*_i(x)` is `1` if `v_i(x)` exceeds all other values and `0` if
it is below another one; otherwise `i` shares equally with the others who have the highest
value. -/
theorem equation_10_2 (v : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) (i : ι) :
    ((∀ k, k ≠ i → v k x < v i x) → equalShare v x i = 1) ∧
      ((∃ k, v i x < v k x) → equalShare v x i = 0) ∧
      ((∀ k, v k x ≤ v i x) → equalShare v x i =
        1 / (Finset.univ.filter fun k => v k x = v i x).card) := by
  have : Nonempty ι := ⟨i⟩
  refine ⟨(efficientRule_equalShare v).eq_one,
    fun ⟨k, hk⟩ => (efficientRule_equalShare v).eq_zero hk, fun h => ?_⟩
  have he : (EnglishEfficiency.highBidders fun k => v k x) =
      Finset.univ.filter fun k => v k x = v i x := by
    ext k
    rw [EnglishEfficiency.mem_highBidders, Finset.mem_filter]
    exact ⟨fun hk => ⟨Finset.mem_univ k, le_antisymm (h k) (hk i)⟩, fun hk l => hk.2 ▸ h l⟩
  rw [equalShare, he, one_div]
  simp only [h, implies_true, ↓reduceIte]

/-- Equal division has sharp thresholds if a buyer with the highest value has the only highest value
when his signal is higher, and the signals with which his value is highest have a smallest
element. -/
theorem sharpThresholds_equalShare [Nonempty ι] {v : ι → (∀ j, X j) → ℝ}
    (hraise : ∀ x i z, (∀ k, v k x ≤ v i x) → x i < z → ∀ k, k ≠ i →
      v k (Function.update x i z) < v i (Function.update x i z))
    (hleast : ∀ x i, (∀ k, v k x ≤ v i x) →
      ∃ y, IsLeast {z | ∀ k, v k (Function.update x i z) ≤ v i (Function.update x i z)} y) :
    SharpThresholds (equalShare v) where
  nonneg x i := (efficientRule_equalShare v x).1.1 i
  le_one x i := (efficientRule_equalShare v).le_one x i
  least x i h := by simpa only [equalShare_pos_iff] using hleast x i (equalShare_pos_iff.1 h)
  raise x i z h hz := (efficientRule_equalShare v).eq_one (hraise x i z (equalShare_pos_iff.1 h) hz)

end Krishna.InterdependentMechanisms
