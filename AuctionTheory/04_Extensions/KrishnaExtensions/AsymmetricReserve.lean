/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricAtoms

/-!
# Problem 4.4: an asymmetric first-price auction with a reserve price

Krishna, *Auction Theory*, p. 58. The value of bidder 1 is uniform on `[0, 2]`, that of bidder 2
uniform on `[3/2, 5/2]`, and the reserve price is `1`. The strategies `β_1(x) = x/2 + 1/2` and
`β_2(x) = x/2 + 1/4` are an equilibrium (`problem_4_4`): at every value in the closed supports no
other bid is better, including bids below the reserve price, with which a bidder stays out. At the
values below `1` bidder 1 bids less than the reserve price, and stays out.
-/

namespace Krishna.Extensions

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The distributions of Problem 4.4: uniform on `[0, 2]` and uniform on `[3/2, 5/2]`. -/
def IsProblem44 (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 0 2 (fun x => x / 2) ∧ HasCdfOn (μ 1) (3 / 2) (5 / 2) fun x => x - 3 / 2

/-- The strategies of Problem 4.4: `β_1(x) = x/2 + 1/2` and `β_2(x) = x/2 + 1/4`. -/
noncomputable def problem44Bid : Fin 2 → ℝ → ℝ := ![fun x => x / 2 + 1 / 2, fun x => x / 2 + 1 / 4]

/-- Laws as in Problem 4.4 exist. -/
theorem exists_isProblem44 :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsProblem44 μ := by
  obtain ⟨μ₁, h1, h1'⟩ := exists_hasCdfOn (a := 0) (b := 2) (F := fun x => x / 2) (by norm_num)
    (by fun_prop) (fun x _ y _ hxy => div_le_div_of_nonneg_right hxy (by norm_num))
    (by norm_num) (by norm_num)
  obtain ⟨μ₂, h2, h2'⟩ := exists_hasCdfOn (a := 3 / 2) (b := 5 / 2) (F := fun x => x - 3 / 2)
    (by norm_num) (by fun_prop) (fun x _ y _ hxy => sub_le_sub_right hxy _)
    (by norm_num) (by norm_num)
  refine ⟨![μ₁, μ₂], fun i => ?_, h1', h2'⟩
  fin_cases i
  · exact h1
  · exact h2

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem problem44Bid_aemeasurable (i : Fin 2) : AEMeasurable (problem44Bid i) (μ i) := by
  fin_cases i
  · exact ((measurable_id.div_const 2).add_const _).aemeasurable
  · exact ((measurable_id.div_const 2).add_const _).aemeasurable

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The bids of bidder 1: `H_1(b) = b - 1/2` for `b ∈ [1, 3/2]`. -/
theorem problem44_cdf_one (h : IsProblem44 μ) {b : ℝ} (hb : b ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    (μ 0).real {t | problem44Bid 0 t ≤ b} = b - 1 / 2 := by
  have h1 : {t | problem44Bid 0 t ≤ b} = Set.Iic (2 * b - 1) := by
    ext t; change t / 2 + 1 / 2 ≤ b ↔ t ≤ 2 * b - 1; constructor <;> intro h <;> linarith
  rw [h1, h.1.eq ⟨by linarith [hb.1], by linarith [hb.2]⟩]; ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The bids of bidder 2: `H_2(b) = 2b - 2` for `b ∈ [1, 3/2]`. -/
theorem problem44_cdf_two (h : IsProblem44 μ) {b : ℝ} (hb : b ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    (μ 1).real {t | problem44Bid 1 t ≤ b} = 2 * b - 2 := by
  have h1 : {t | problem44Bid 1 t ≤ b} = Set.Iic (2 * b - 1 / 2) := by
    ext t; change t / 2 + 1 / 4 ≤ b ↔ t ≤ 2 * b - 1 / 2; constructor <;> intro h <;> linarith
  rw [h1, h.2.eq ⟨by linarith [hb.1], by linarith [hb.2]⟩]; ring

/-- **Problem 4.4** (Krishna, p. 58): with the reserve price `1` the strategies
`β_1(x) = x/2 + 1/2` and `β_2(x) = x/2 + 1/4` are an equilibrium of the first-price auction, at all
values in `[0, 2]` and `[3/2, 5/2]` and against all alternative bids. -/
theorem problem_4_4 (h : IsProblem44 μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 1) μ ![Set.Icc 0 2, Set.Icc (3 / 2) (5 / 2)]
      problem44Bid := by
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 1) problem44Bid_aemeasurable]
  intro i
  fin_cases i
  · intro x hx b
    change x ∈ Set.Icc (0 : ℝ) 2 at hx
    change (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 0 x b ≤
      (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 0 x (x / 2 + 1 / 2)
    -- the equilibrium payoff
    have hval : (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 0 x (x / 2 + 1 / 2) =
        if x < 1 then 0 else (x - 1) ^ 2 / 2 := by
      split_ifs with h1
      · exact firstPrice_interimPayoff_out _ _ _ (by linarith)
      rcases (not_lt.1 h1).eq_or_lt with h2 | h2
      · rw [← h2, firstPrice_interimPayoff_two problem44Bid_aemeasurable 0 1 (by norm_num)]
        norm_num
      · rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 0 x (by linarith), rival_zero,
          (win_le_cdf (problem44Bid_aemeasurable 1) _).2,
          problem44_cdf_two h ⟨by linarith, by linarith [hx.2]⟩]
        · ring
        · have h3 : {t | problem44Bid 1 t = x / 2 + 1 / 2} = {x + 1 / 2} := by
            ext t; change t / 2 + 1 / 4 = x / 2 + 1 / 2 ↔ t = x + 1 / 2
            constructor <;> intro h <;> linarith
          rw [h3]
          exact h.2.singleton (by fun_prop) (by linarith) (by linarith [hx.2])
    rw [hval]
    have hV : 0 ≤ if x < 1 then 0 else (x - 1) ^ 2 / 2 := by split_ifs <;> positivity
    rcases lt_or_ge b 1 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV
    rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 0 x hb, rival_zero]
    rcases le_or_gt b x with hbx | hbx
    · have h1 := (win_le_cdf (ν := μ 1) (problem44Bid_aemeasurable 1) b).1
      have h2 : (μ 1).real {t | problem44Bid 1 t ≤ b} ≤ 2 * b - 2 := by
        rcases le_or_gt b (3 / 2) with h3 | h3
        · exact (problem44_cdf_two h ⟨hb, h3⟩).le
        · exact measureReal_le_one.trans (by linarith)
      refine (mul_le_mul_of_nonneg_right (h1.trans h2) (sub_nonneg.2 hbx)).trans ?_
      rw [ite_eq_right (not_lt.2 (hb.trans hbx))]
      nlinarith [sq_nonneg (2 * b - x - 1)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV
  · intro x hx b
    change x ∈ Set.Icc (3 / 2 : ℝ) (5 / 2) at hx
    change (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 1 x b ≤
      (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 1 x (x / 2 + 1 / 4)
    have hval : (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 1 x (x / 2 + 1 / 4) =
        (x / 2 - 1 / 4) ^ 2 := by
      rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 1 x (by linarith [hx.1]),
        rival_one, (win_le_cdf (problem44Bid_aemeasurable 0) _).2,
        problem44_cdf_one h ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      · ring
      · have h3 : {t | problem44Bid 0 t = x / 2 + 1 / 4} = {x - 1 / 2} := by
          ext t; change t / 2 + 1 / 2 = x / 2 + 1 / 4 ↔ t = x - 1 / 2
          constructor <;> intro h <;> linarith
        rw [h3]
        exact h.1.singleton (by fun_prop) (by linarith [hx.1]) (by linarith [hx.2])
    rw [hval]
    have hV : 0 ≤ (x / 2 - 1 / 4) ^ 2 := sq_nonneg _
    rcases lt_or_ge b 1 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV
    rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 1 x hb, rival_one]
    rcases le_or_gt b x with hbx | hbx
    · have h1 := (win_le_cdf (ν := μ 0) (problem44Bid_aemeasurable 0) b).1
      have h2 : (μ 0).real {t | problem44Bid 0 t ≤ b} ≤ b - 1 / 2 := by
        rcases le_or_gt b (3 / 2) with h3 | h3
        · exact (problem44_cdf_one h ⟨hb, h3⟩).le
        · exact measureReal_le_one.trans (by linarith)
      refine (mul_le_mul_of_nonneg_right (h1.trans h2) (sub_nonneg.2 hbx)).trans ?_
      nlinarith [sq_nonneg (2 * b - x - 1 / 2)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV

end Krishna.Extensions
