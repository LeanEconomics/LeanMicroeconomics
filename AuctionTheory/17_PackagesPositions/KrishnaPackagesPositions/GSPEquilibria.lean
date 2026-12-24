/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.GeneralizedSecondPrice

/-!
# Equilibria of the generalised second-price auction: Problem 17.5

Krishna, *Auction Theory*, Problem 17.5, p. 248: three positions with `α₁ > α₂ > α₃ > 0`, and four
bidders with commonly known values `x¹ > x² > x³ > x⁴ ≥ 0`.

* `problem_17_5_a`: an equilibrium with the VCG allocation and payments.
* `problem_17_5_b_iff`: all pure equilibria, as the solutions of twelve inequalities.
* `problem_17_5_b_top`, `problem_17_5_b_inefficient`, `problem_17_5_b_not_unique`: the equilibrium
  is not unique. The highest bid can be raised at will. More importantly, there are always
  equilibria with an inefficient allocation, in which bidder 2 gets the first position and bidder
  1 the second.

The bidders are named by the ranking `e` of their values: `e 1` is the bidder with the highest
value.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℕ → ℝ}

/-- **Problem 17.5 b** (Krishna, p. 248), the highest bid: in the equilibrium of
`problem_17_5_a` the bidder with the highest value can bid any `t ≥ x¹` instead of `x¹`. The outcome
does not change. -/
theorem problem_17_5_b_top (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) {t : ℝ} (ht : x (e 1) ≤ t) {b : ι → ℝ}
    (h1 : b (e 1) = t)
    (h2 : b (e 2) = ((α 1 - α 2) * x (e 2) + (α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 1)
    (h3 : b (e 3) = ((α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 2) (h4 : b (e 4) = x (e 4)) :
    IsGSPEquilibrium α ρ x b ∧ (∀ k, 1 ≤ k → k ≤ 4 → ρ b k = e k ∧
      gspPayment α ρ b (e k) = positionPay α 3 (fun j => x (e j)) k) := by
  have h0 : α 4 = 0 := hα.zero 4 (by norm_num)
  have hα3 := hα.pos 3 (by norm_num) le_rfl
  have hs : ∀ k, k ≤ 3 → positionPay α 3 (fun j => x (e j)) k =
      (α k - α (k + 1)) * x (e (k + 1)) + positionPay α 3 (fun j => x (e j)) (k + 1) :=
    fun k hk => by rw [positionPay_eq_menu, positionPay_eq_menu, menuPrice_step hk]
  have hs4 : positionPay α 3 (fun j => x (e j)) 4 = 0 := by
    rw [positionPay_eq_menu, menuPrice_of_lt (by norm_num)]
  have p3 := hs 3 le_rfl
  have p2 := hs 2 (by norm_num)
  have p1 := hs 1 (by norm_num)
  norm_num [hs4, h0] at p1 p2 p3
  have := claim_17_gsp_vcg hα (by norm_num) (by omega) hρ hx he hinj ht (b := b) fun r hr hrN => by
    rw [hN] at hrN
    interval_cases r
    · rw [h1]; simp [vcgBid]
    · rw [h2]; simp only [vcgBid]; norm_num; rw [p1, p2, p3]; ring
    · rw [h3]; simp only [vcgBid]; norm_num; rw [p2, p3]
    · rw [h4]; simp only [vcgBid]; norm_num; rw [p3]; field_simp
  rwa [hN] at this

/-- **Problem 17.5 a** (Krishna, p. 248): with three positions, four bidders and complete
information, the bids `b¹ = x¹`, `b² = ((α₁ - α₂) x² + (α₂ - α₃) x³ + α₃ x⁴) / α₁`,
`b³ = ((α₂ - α₃) x³ + α₃ x⁴) / α₂` and `b⁴ = x⁴` are an equilibrium of the GSP. Bidder `k` gets
position `k`, and the total payments are the VCG payments (17.4). -/
theorem problem_17_5_a (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) {b : ι → ℝ} (h1 : b (e 1) = x (e 1))
    (h2 : b (e 2) = ((α 1 - α 2) * x (e 2) + (α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 1)
    (h3 : b (e 3) = ((α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 2) (h4 : b (e 4) = x (e 4)) :
    IsGSPEquilibrium α ρ x b ∧ (∀ k, 1 ≤ k → k ≤ 4 → ρ b k = e k ∧
      gspPayment α ρ b (e k) = positionPay α 3 (fun j => x (e j)) k) :=
  problem_17_5_b_top hα hN hρ hx he hinj le_rfl h1 h2 h3 h4

/-- **Problem 17.5 b** (Krishna, p. 248): *all* pure equilibria of the GSP with three positions and
four bidders. Let `y_k` and `b_k` be the value and the bid of the bidder with the `k`-th highest
bid. Nonnegative bids are an equilibrium if and only if they satisfy the following inequalities. The
bidder in each position does not want one of the other positions, or none. -/
theorem problem_17_5_b_iff (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) {y β : ℕ → ℝ} (hy : ∀ k, y k = x (ρ b k)) (hβ : ∀ k, β k = b (ρ b k)) :
    IsGSPEquilibrium α ρ x b ↔
      (0 ≤ α 1 * (y 1 - β 2) ∧ α 2 * (y 1 - β 3) ≤ α 1 * (y 1 - β 2) ∧
        α 3 * (y 1 - β 4) ≤ α 1 * (y 1 - β 2)) ∧
      (0 ≤ α 2 * (y 2 - β 3) ∧ α 1 * (y 2 - β 1) ≤ α 2 * (y 2 - β 3) ∧
        α 3 * (y 2 - β 4) ≤ α 2 * (y 2 - β 3)) ∧
      (0 ≤ α 3 * (y 3 - β 4) ∧ α 1 * (y 3 - β 1) ≤ α 3 * (y 3 - β 4) ∧
        α 2 * (y 3 - β 2) ≤ α 3 * (y 3 - β 4)) ∧
      (α 1 * (y 4 - β 1) ≤ 0 ∧ α 2 * (y 4 - β 2) ≤ 0 ∧ α 3 * (y 4 - β 3) ≤ 0) := by
  have h0 : α 4 = 0 := hα.zero 4 (by norm_num)
  rw [claim_17_gsp_nash_iff hα (by omega) hρ hx hb, hN]
  simp only [← hy, ← hβ]
  constructor
  · intro h
    have a1 := h 1 (by norm_num) (by norm_num)
    have a2 := h 2 (by norm_num) (by norm_num)
    have a3 := h 3 (by norm_num) (by norm_num)
    have a4 := h 4 (by norm_num) (by norm_num)
    have b1 := a4.2.2 1 (by norm_num) (by norm_num) (by norm_num)
    have b2 := a4.2.2 2 (by norm_num) (by norm_num) (by norm_num)
    have b3 := a4.2.2 3 (by norm_num) (by norm_num) (by norm_num)
    rw [h0, zero_mul] at b1 b2 b3
    exact ⟨⟨a1.1, a1.2.1 2 (by norm_num) (by norm_num), a1.2.1 3 (by norm_num) (by norm_num)⟩,
      ⟨a2.1, a2.2.2 1 (by norm_num) (by norm_num) (by norm_num),
        a2.2.1 3 (by norm_num) (by norm_num)⟩,
      ⟨a3.1, a3.2.2 1 (by norm_num) (by norm_num) (by norm_num),
        a3.2.2 2 (by norm_num) (by norm_num) (by norm_num)⟩, b1, b2, b3⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, d1, d2, d3⟩ k hk hk4
    interval_cases k
    · refine ⟨a1, fun m h1 h2 => ?_, fun m h1 h2 h3 => by omega⟩
      interval_cases m
      · exact a2
      · exact a3
    · refine ⟨b1, fun m h1 h2 => ?_, fun m h1 h2 h3 => ?_⟩
      · interval_cases m
        exact b3
      · interval_cases m
        exact b2
    · refine ⟨c1, fun m h1 h2 => by omega, fun m h1 h2 h3 => ?_⟩
      interval_cases m
      · exact c2
      · exact c3
    · rw [h0, zero_mul]
      refine ⟨le_rfl, fun m h1 h2 => by omega, fun m h1 h2 h3 => ?_⟩
      interval_cases m
      · exact d1
      · exact d2
      · exact d3

/-- **Problem 17.5 b** (Krishna, p. 248), inefficient equilibria: for all `α₁ > α₂ > α₃ > 0` and
`x¹ > x² > x³ > x⁴ ≥ 0` the GSP has an equilibrium in which bidder 2 gets the first position and
bidder 1 the second. For small `δ > 0` the bids are `x¹` for bidder 2, `x³ + 2 δ` for bidder 1,
`x³ + δ` for bidder 3 and `x³` for bidder 4. To get the first position bidder 1 would have to pay
his value. -/
theorem problem_17_5_b_inefficient (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) :
    ∃ b : ι → ℝ, IsGSPEquilibrium α ρ x b ∧ ρ b 1 = e 2 ∧ ρ b 2 = e 1 ∧ ρ b 3 = e 3 ∧
      ρ b 4 = e 4 ∧ ¬ IsEfficient (fun i => posValue α 3 (x i)) (posAlloc 3 (ρ b)) := by
  have hstrict : ∀ j k, 1 ≤ j → j < k → k ≤ 4 → x (e k) < x (e j) :=
    fun j k hj hjk hk => lt_of_le_of_ne (he.anti j k hj hjk.le (by omega)) fun hc => by
      have := he.inj _ _ (by omega) (by omega) hj (by omega) (hinj hc)
      omega
  have x12 := hstrict 1 2 (by norm_num) (by norm_num) (by norm_num)
  have x23 := hstrict 2 3 (by norm_num) (by norm_num) (by norm_num)
  have x34 := hstrict 3 4 (by norm_num) (by norm_num) (by norm_num)
  have hx4 := hx (e 4)
  have α12 := hα.lt_succ (k := 1) (by norm_num) (by norm_num)
  have α23 := hα.lt_succ (k := 2) (by norm_num) (by norm_num)
  have α3 := hα.pos 3 (by norm_num) le_rfl
  norm_num at α12 α23
  have hα1 : 0 < α 1 := by linarith
  have hα2 : 0 < α 2 := by linarith
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ 2 * α 1 * δ ≤ (α 1 - α 2) * (x (e 2) - x (e 3)) ∧
      α 2 * δ ≤ (α 2 - α 3) * (x (e 1) - x (e 3)) := by
    have p1 := mul_pos (sub_pos.2 α12) (sub_pos.2 x23)
    have p2 := mul_pos (sub_pos.2 α23) (sub_pos.2 (x23.trans x12))
    refine ⟨min ((α 1 - α 2) * (x (e 2) - x (e 3)) / (2 * α 1))
      ((α 2 - α 3) * (x (e 1) - x (e 3)) / α 2), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_left _ _
    · rw [mul_comm, ← le_div_iff₀ hα2]
      exact min_le_right _ _
  have hδ3 : 2 * δ < x (e 2) - x (e 3) := by
    have h1 := mul_pos hα2 (sub_pos.2 x23)
    exact lt_of_mul_lt_mul_left (a := α 1) (by linarith) hα1.le
  obtain ⟨b, hb⟩ := he.exists_bids fun r =>
    if r = 1 then x (e 3) + 2 * δ else if r = 2 then x (e 1) else if r = 3 then x (e 3) + δ
      else x (e 3)
  rw [hN] at hb
  have b1 := hb 1 (by norm_num) (by norm_num)
  have b2 := hb 2 (by norm_num) (by norm_num)
  have b3 := hb 3 (by norm_num) (by norm_num)
  have b4 := hb 4 (by norm_num) (by norm_num)
  norm_num at b1 b2 b3 b4
  let e' : ℕ → ι := fun r => e (if r = 1 then 2 else if r = 2 then 1 else r)
  have he' : IsRanking (fun _ : ι => (0 : ℝ)) e' := by
    refine ⟨fun j k hj hjN hk hkN h => ?_, fun _ _ _ _ _ => le_rfl⟩
    have := he.inj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega
  obtain ⟨hrank, hbinj⟩ := isRanking_of_strict (b := b) he' fun r hr hrN => by
    rw [hN] at hrN
    interval_cases r <;> norm_num [e', b1, b2, b3, b4] <;> linarith
  have hr : ∀ k, 1 ≤ k → k ≤ 4 → ρ b k = e' k := fun k hk hkN =>
    (hρ b).unique hbinj hrank hk (by omega)
  have r1 : ρ b 1 = e 2 := by rw [hr 1 (by norm_num) (by norm_num)]; simp [e']
  have r2 : ρ b 2 = e 1 := by rw [hr 2 (by norm_num) (by norm_num)]; simp [e']
  have r3 : ρ b 3 = e 3 := by rw [hr 3 (by norm_num) (by norm_num)]; simp [e']
  have r4 : ρ b 4 = e 4 := by rw [hr 4 (by norm_num) (by norm_num)]; simp [e']
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    obtain ⟨r, h1, h2, rfl⟩ := he.exists_rank i
    rw [hN] at h2
    interval_cases r
    · rw [b1]; linarith
    · rw [b2]; linarith
    · rw [b3]; linarith
    · rw [b4]; linarith
  refine ⟨b, ?_, r1, r2, r3, r4, fun hE => ?_⟩
  · rw [problem_17_5_b_iff hα hN hρ hx hb0 (y := fun k => x (ρ b k)) (β := fun k => b (ρ b k))
      (fun _ => rfl) fun _ => rfl]
    simp only [r1, r2, r3, r4, b1, b2, b3, b4]
    have q1 := mul_pos hα2 hδ
    have q2 := mul_pos α3 hδ
    have q3 := mul_pos hα1 hδ
    have q4 := mul_pos α3 (sub_pos.2 (x23.trans x12))
    have q5 := mul_pos α3 (sub_pos.2 x23)
    have q6 := mul_pos hα2 (sub_pos.2 x23)
    have q7 := mul_pos (sub_pos.2 α23) (sub_pos.2 x23)
    have q8 := mul_pos hα1 (sub_pos.2 (x23.trans x12))
    have q9 := mul_pos α3 (sub_pos.2 x34)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · exact mul_nonpos_of_nonneg_of_nonpos hα1.le (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos hα2.le (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos α3.le (by linarith)
  · have h1 := positions_unique hα hx hinj he (by omega) hE
    have h2 : (0 : Fin 3) ∈ (posAlloc 3 (ρ b)).1 (e 2) := by
      rw [posAlloc, mem_ofAssign]; exact r1
    rw [h1, posAlloc, mem_ofAssign] at h2
    have := he.inj 1 2 (by norm_num) (by omega) (by norm_num) (by omega) h2
    omega

/-- **Problem 17.5 b** (Krishna, p. 248): the equilibrium of the GSP is not unique. There are always
an equilibrium with the efficient and one with an inefficient allocation of the positions. -/
theorem problem_17_5_b_not_unique (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hinj : Function.Injective x) :
    ∃ b b' : ι → ℝ, IsGSPEquilibrium α ρ x b ∧ IsGSPEquilibrium α ρ x b' ∧
      IsEfficient (fun i => posValue α 3 (x i)) (posAlloc 3 (ρ b)) ∧
      ¬ IsEfficient (fun i => posValue α 3 (x i)) (posAlloc 3 (ρ b')) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, he⟩ := exists_ranking x
  obtain ⟨b', h1, -, -, -, -, h2⟩ := problem_17_5_b_inefficient hα hN hρ hx he hinj
  obtain ⟨b, hb⟩ := he.exists_bids (vcgBid α 3 (fun j => x (e j)) (x (e 1)))
  obtain ⟨h3, h4⟩ := claim_17_gsp_vcg hα (by norm_num) (by omega) hρ hx he hinj le_rfl hb
  refine ⟨b, b', h3, h1, ?_, h2⟩
  have h5 : posAlloc 3 (ρ b) = posAlloc 3 e := by
    unfold posAlloc
    congr 1
    funext a
    exact (h4 (a + 1) (by omega) (by omega)).1
  rw [h5]
  exact positions_efficient hα hx he (by omega)

end Krishna.PackagesPositions
