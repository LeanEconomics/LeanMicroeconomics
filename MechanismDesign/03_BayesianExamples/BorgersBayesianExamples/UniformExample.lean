/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.ThresholdAuction

/-!
# Example 3.1: two buyers with uniform values

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.6, Example 3.1
(pp. 43-44). Two buyers have values uniform on `[0, 1]` (`twoUniform`).

* `example_3_1_virtual`, `equation_3_9`, `equation_3_10`, `equation_3_11`.
* `example_3_1`: a feasible auction maximises expected revenue iff the good goes to the buyer with
  the higher value, provided that this value is above `1/2`.
* `example_3_1_auctions`: the first- and second-price auctions with reserve price `1/2` maximise
  expected revenue, and those with reserve price `0` maximise expected welfare;
  `example_3_1_bids` has the bids in the first-price auctions.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01)
open Krishna.PrivateValues (secondPrice firstPrice)

/-- **(3.9)** (Börgers, p. 43): `ψ_i(θ_i) = 2 θ_i - 1`. -/
theorem equation_3_9 (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (twoUniform i).virtualValue x = 2 * x - 1 :=
  MWG.MechanismDesign.oa_uniform01_virtualValue hx

/-- **(3.10)** (Börgers, p. 43): `ψ_i(θ_i) < 0` iff `θ_i < 1/2`. -/
theorem equation_3_10 (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (twoUniform i).virtualValue x < 0 ↔ x < 1 / 2 := by
  rw [equation_3_9 i hx]
  constructor <;> intro h <;> linarith

/-- **(3.11)** (Börgers, p. 43): `ψ_1(θ_1) > ψ_2(θ_2)` iff `θ_1 > θ_2`. -/
theorem equation_3_11 {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (twoUniform 1).virtualValue y < (twoUniform 0).virtualValue x ↔ y < x := by
  rw [equation_3_9 0 hx, equation_3_9 1 hy]
  constructor <;> intro h <;> linarith

theorem uniform01_virtual_strictMonoOn :
    StrictMonoOn uniform01.virtualValue (Set.Icc uniform01.lo uniform01.hi) :=
  fun a ha b hb hab => by
    have h1 : uniform01.virtualValue a = 2 * a - 1 := equation_3_9 0 ha
    have h2 : uniform01.virtualValue b = 2 * b - 1 := equation_3_9 0 hb
    rw [h1, h2]; linarith

/-- Börgers, p. 43: Assumption 3.1 holds in Example 3.1. -/
theorem example_3_1_assumption : Assumption31 twoUniform := fun _ => uniform01_virtual_strictMonoOn

/-- The reserve price `ψ⁻¹(0)` is `1/2`. -/
theorem example_3_1_reserve : IsReserveType uniform01 (1 / 2) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine isReserveType_of_zero uniform01_virtual_strictMonoOn h ?_
  exact (equation_3_9 0 h).trans (by norm_num)

/-- **Example 3.1** (Börgers, pp. 43-44). A feasible auction maximises expected revenue iff,
outside a set of probability zero, buyer `i` gets the good if his value is above `1/2` and above the
value of the other buyer, and not otherwise, and the interim payments are (3.3). -/
theorem example_3_1 {K : DirectMechanism (Fin 2)} (hK : IsFeasibleAuction twoUniform K) :
    IsRevenueOptimal twoUniform K ↔
      (∀ᵐ θ ∂prior twoUniform,
        K.q θ 0 = (if 1 / 2 < θ 0 ∧ θ 1 < θ 0 then 1 else 0) ∧
        K.q θ 1 = if 1 / 2 < θ 1 ∧ θ 0 < θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        K.T twoUniform i x = x * K.Q twoUniform i x - ∫ s in (0 : ℝ)..x, K.Q twoUniform i s := by
  rw [proposition_3_4_iff example_3_1_assumption.isRegular hK]
  refine and_congr (eventually_congr ?_) Iff.rfl
  filter_upwards [ae_isProfile twoUniform] with θ hθ
  have h0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
  have h1 : θ 1 ∈ Set.Icc (0 : ℝ) 1 := hθ 1
  have e0 : revenueRule twoUniform θ 0 = if 1 / 2 < θ 0 ∧ θ 1 < θ 0 then 1 else 0 := by
    split_ifs with h
    · refine winnerRule_eq_one (by rw [equation_3_9 0 h0]; linarith [h.1]) fun j hj => ?_
      obtain rfl : j = 1 := by omega
      exact (equation_3_11 h0 h1).2 h.2
    · refine winnerRule_eq_zero fun h' => h ⟨?_, (equation_3_11 h0 h1).1 (h'.2 1 (by decide))⟩
      have := h'.1
      rw [equation_3_9 0 h0] at this
      linarith
  have e1 : revenueRule twoUniform θ 1 = if 1 / 2 < θ 1 ∧ θ 0 < θ 1 then 1 else 0 := by
    split_ifs with h
    · refine winnerRule_eq_one (by rw [equation_3_9 1 h1]; linarith [h.1]) fun j hj => ?_
      obtain rfl : j = 0 := by omega
      exact (equation_3_11 h1 h0).2 h.2
    · refine winnerRule_eq_zero fun h' => h ⟨?_, (equation_3_11 h1 h0).1 (h'.2 0 (by decide))⟩
      have := h'.1
      rw [equation_3_9 1 h1] at this
      linarith
  rw [← e0, ← e1]
  exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => funext fun i => by
    fin_cases i
    · exact h.1
    · exact h.2⟩

/-- Börgers, p. 43: the revenue-maximising mechanism sometimes does not sell the good. In
Example 3.1 no optimal auction sells it when both values are below `1/2`, which has positive
probability. -/
theorem example_3_1_not_sold {K : DirectMechanism (Fin 2)} (hK : IsRevenueOptimal twoUniform K) :
    ¬∀ᵐ θ ∂prior twoUniform, ¬(θ 0 < 1 / 2 ∧ θ 1 < 1 / 2 ∧ ∀ i, K.q θ i = 0) := by
  intro hc
  obtain ⟨θ, h1, -, h2, h3, h4⟩ := exists_mem_rectangle twoUniform (a := fun _ => 0)
    (b := fun _ => 1 / 2) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => by change (1 / 2 : ℝ) ≤ 1; norm_num) (hc.and ((example_3_1 hK.1).1 hK).1)
  refine h2 ⟨(h1 0).2, (h1 1).2, fun i => ?_⟩
  fin_cases i
  · exact h3.trans (ite_eq_right fun h => absurd h.1 (h1 0).2.not_gt)
  · exact h4.trans (ite_eq_right fun h => absurd h.1 (h1 1).2.not_gt)

/-- **Example 3.1**, implementation (Börgers, p. 44). The first- and the second-price auction with
reserve price `1/2` maximise expected revenue, and the first- and the second-price auction with
reserve price `0` maximise expected welfare. The bids are the equilibrium bids `firstPriceBid`, and
the true values. -/
theorem example_3_1_auctions :
    IsRevenueOptimal twoUniform
        (auctionMechanism (firstPrice (Fin 2) (1 / 2)) fun _ => firstPriceBid uniform01 2 (1 / 2)) ∧
      IsRevenueOptimal twoUniform (auctionMechanism (secondPrice (Fin 2) (1 / 2)) fun _ x => x) ∧
      IsWelfareOptimal twoUniform
        (auctionMechanism (firstPrice (Fin 2) 0) fun _ => firstPriceBid uniform01 2 0) ∧
      IsWelfareOptimal twoUniform (auctionMechanism (secondPrice (Fin 2) 0) fun _ x => x) :=
  ⟨claim_3_2_first_price_revenue (ι := Fin 2) uniform01_virtual_strictMonoOn example_3_1_reserve,
    claim_3_2_second_price_revenue uniform01_virtual_strictMonoOn example_3_1_reserve,
    claim_3_2_first_price_welfare (ι := Fin 2) (D₀ := uniform01) le_rfl,
    claim_3_2_second_price_welfare fun _ => le_rfl⟩

/-- The equilibrium bids in the first-price auctions of Example 3.1: `x / 2` without a reserve
price, and `x / 2 + 1 / (8 x)` for the values `x ≥ 1/2` with the reserve price `1/2`. -/
theorem example_3_1_bids :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, firstPriceBid uniform01 2 0 x = x / 2) ∧
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, firstPriceBid uniform01 2 (1 / 2) x = x / 2 + 1 / (8 * x) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, rivalPower uniform01 2 t = t :=
    fun t ht => by simp [rivalPower, MWG.MechanismDesign.uniform01_cdf ht]
  have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, s ≤ x →
      ∫ t in s..x, rivalPower uniform01 2 t = (x ^ 2 - s ^ 2) / 2 := fun s hs x hx hsx => by
    rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => ?_, integral_id]
    rw [Set.uIcc_of_le hsx] at ht
    exact h1 t ⟨hs.1.trans ht.1, ht.2.trans hx.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, firstPriceBid_of_le le_rfl]; norm_num
    · rw [firstPriceBid, ite_eq_right h.not_ge, h2 0 h0 x hx hx.1, h1 x hx]
      field_simp
      ring
  · intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hh.1.trans hx.1, hx.2⟩
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, firstPriceBid_of_le le_rfl]; norm_num
    · have h3 : 0 < x := by linarith
      rw [firstPriceBid, ite_eq_right h.not_ge, h2 _ hh x hx' hx.1, h1 x hx']
      field_simp
      ring

end Borgers.BayesianExamples
