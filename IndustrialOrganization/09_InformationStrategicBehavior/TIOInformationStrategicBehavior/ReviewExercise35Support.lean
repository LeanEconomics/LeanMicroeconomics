/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.ReviewExercise35Dynamic

/-!
# Review Exercise 35(ii): the support of an equilibrium is finite

Tirole, Review Exercise 35(ii), p. 470. Pointwise facts about the reduced first-period problem
`re35R` that bound the number of prices an equilibrium can use.

* Three distinct (price, reputation) pairs between which BOTH types are indifferent, the low
  type doing at least as well as with its one-period best response and the worst reputation, do
  not exist (`re35_three_shared`). The two indifferences force a common index `ψ` and then pin the
  discount factor to `δ = 1` and the low type's distortion to its second-period margin, which is
  incompatible with the low type's no-deviation bound (its margin at the worst reputation is
  positive).
* Three distinct prices at the same distance from a point do not exist (`re35_three_equidist`).
* Consequently every symmetric equilibrium uses at most two shared prices
  (`review_exercise_35_ii_shared_le_two`), at most two prices played only by the high type
  (`review_exercise_35_ii_high_only_le_two`) and at most one played only by the low type, so at
  most five prices in all (`review_exercise_35_ii_support_card`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- Two (price, reputation) pairs between which both types are indifferent have the same index
`ψ`; in terms of the low type's margins, `δ (X_L(c₂) − X_L(c₁)) = 2b (p₂ − p₁)`. -/
theorem re35_shared_psi_X (hb : 0 < b) (hc : cL < cH) (m : ℝ) {p₁ p₂ c₁ c₂ : ℝ}
    (hL : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁)
    (hH : re35R a b d cL cH δ m false p₂ c₂ = re35R a b d cL cH δ m false p₁ c₁) :
    δ * (re35X a b d cL cH c₂ cL - re35X a b d cL cH c₁ cL) = 2 * b * (p₂ - p₁) := by
  have e1 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p₁ c₁
  have e2 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p₂ c₂
  have h : (cH - cL) * re35Psi a b d cL cH δ m p₂ c₂ =
      (cH - cL) * re35Psi a b d cL cH δ m p₁ c₁ := by linarith
  have hψ := mul_left_cancel₀ (by linarith : cH - cL ≠ 0) h
  have t1 := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) c₁
  have t2 := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) c₂
  have t1' : re35X a b d cL cH c₁ cH = re35X a b d cL cH c₁ cL - b * (cH - cL) := by linarith
  have t2' : re35X a b d cL cH c₂ cH = re35X a b d cL cH c₂ cL - b * (cH - cL) := by linarith
  unfold re35Psi at hψ
  rw [t1', t2'] at hψ
  linear_combination -2 * hψ

/-- The low type's indifference between two pairs, multiplied out:
`δ (X₂² − X₁²) = 4b² ((p₂ − B)² − (p₁ − B)²)`, `B = BR_L(m)`. -/
theorem re35_low_indiff_X (hb : 0 < b) (m : ℝ) {p₁ p₂ c₁ c₂ : ℝ}
    (hL : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁) :
    δ * (re35X a b d cL cH c₂ cL ^ 2 - re35X a b d cL cH c₁ cL ^ 2) =
      4 * b ^ 2 * ((p₂ - saiBR a b d cL m) ^ 2 - (p₁ - saiBR a b d cL m) ^ 2) := by
  rw [re35R_sq hb, re35R_sq hb] at hL
  simp only [saiCost, ↓reduceIte] at hL
  have h4 : δ * (re35X a b d cL cH c₂ cL ^ 2 / (4 * b)) -
      δ * (re35X a b d cL cH c₁ cL ^ 2 / (4 * b)) =
      b * ((p₂ - saiBR a b d cL m) ^ 2 - (p₁ - saiBR a b d cL m) ^ 2) := by linarith
  have e : δ * (re35X a b d cL cH c₂ cL ^ 2 - re35X a b d cL cH c₁ cL ^ 2) =
      4 * b * (δ * (re35X a b d cL cH c₂ cL ^ 2 / (4 * b)) -
        δ * (re35X a b d cL cH c₁ cL ^ 2 / (4 * b))) := by
    field_simp
  rw [e, h4]
  ring

/-- For two distinct pairs between which both types are indifferent,
`2 X_L(c₁) + (X_L(c₂) − X_L(c₁)) = 2b ((p₂ − p₁) + 2 (p₁ − BR_L(m)))`. -/
theorem re35_shared_pair (hb : 0 < b) (hc : cL < cH) (m : ℝ) {p₁ p₂ c₁ c₂ : ℝ}
    (hne : p₁ ≠ p₂)
    (hL : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁)
    (hH : re35R a b d cL cH δ m false p₂ c₂ = re35R a b d cL cH δ m false p₁ c₁) :
    2 * re35X a b d cL cH c₁ cL + (re35X a b d cL cH c₂ cL - re35X a b d cL cH c₁ cL) =
      2 * b * ((p₂ - p₁) + 2 * (p₁ - saiBR a b d cL m)) := by
  have hψ := re35_shared_psi_X hb hc m hL hH
  have hI := re35_low_indiff_X hb m hL
  have hmul : (p₂ - p₁) * (2 * b) * (2 * re35X a b d cL cH c₁ cL +
      (re35X a b d cL cH c₂ cL - re35X a b d cL cH c₁ cL) -
      2 * b * ((p₂ - p₁) + 2 * (p₁ - saiBR a b d cL m))) = 0 := by
    linear_combination hI - (re35X a b d cL cH c₁ cL + re35X a b d cL cH c₂ cL) * hψ
  rcases mul_eq_zero.1 hmul with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (by linarith : p₁ = p₂) hne
    · linarith
  · linarith

/-- **Review Exercise 35(ii)**, at most two shared prices (pointwise). There are no three distinct
prices `p₁ p₂ p₃` with reputations `c₁ c₂ c₃` between which both types are indifferent and at
which the low type does at least as well as with its one-period best response and the worst
reputation (`c_L < c_H`, nonnegative margins; no condition on `δ` or `d`). -/
theorem re35_three_shared (hb : 0 < b) (hc : cL < cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m : ℝ) {p₁ p₂ p₃ c₁ c₂ c₃ : ℝ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hL2 : re35R a b d cL cH δ m true p₂ c₂ = re35R a b d cL cH δ m true p₁ c₁)
    (hL3 : re35R a b d cL cH δ m true p₃ c₃ = re35R a b d cL cH δ m true p₁ c₁)
    (hH2 : re35R a b d cL cH δ m false p₂ c₂ = re35R a b d cL cH δ m false p₁ c₁)
    (hH3 : re35R a b d cL cH δ m false p₃ c₃ = re35R a b d cL cH δ m false p₁ c₁)
    (hB : re35R a b d cL cH δ m true (saiBR a b d cL m) cL ≤
      re35R a b d cL cH δ m true p₁ c₁) : False := by
  have E2 := re35_shared_pair hb hc m h12 hL2 hH2
  have E3 := re35_shared_pair hb hc m h13 hL3 hH3
  have P2 := re35_shared_psi_X hb hc m hL2 hH2
  have P3 := re35_shared_psi_X hb hc m hL3 hH3
  set X₁ := re35X a b d cL cH c₁ cL
  set X₂ := re35X a b d cL cH c₂ cL
  set X₃ := re35X a b d cL cH c₃ cL
  set B := saiBR a b d cL m with hBdef
  -- `δ = 1`
  have hw : X₂ - X₃ = 2 * b * (p₂ - p₃) := by linarith
  have hw0 : X₂ - X₃ ≠ 0 := by
    rw [hw]; exact mul_ne_zero (by positivity) (sub_ne_zero.2 h23)
  have hδ1 : δ = 1 := by
    have : δ * (X₂ - X₃) = 1 * (X₂ - X₃) := by linarith
    exact mul_right_cancel₀ hw0 this
  subst hδ1
  have hX1 : X₁ = 2 * b * (p₁ - B) := by linarith
  -- the low type's bound
  rw [re35R_sq hb, re35R_sq hb] at hB
  simp only [saiCost, ↓reduceIte, ← hBdef, sub_self] at hB
  have hX0 : 0 < re35X a b d cL cH cL cL := by
    rw [re35X_true_false]
    have : 0 < b * (cH - cL) := mul_pos hb (by linarith)
    linarith
  have h4b : 0 < 4 * b := by linarith
  have hsq : re35X a b d cL cH cL cL ^ 2 / (4 * b) ≤ 0 := by
    have e : X₁ ^ 2 / (4 * b) = b * (p₁ - B) ^ 2 := by rw [hX1]; field_simp; ring
    have : (0:ℝ) ^ 2 = 0 := by norm_num
    linarith
  have := div_pos (pow_pos hX0 2) h4b
  linarith

/-- Three distinct reals are never at the same distance from a point. -/
theorem re35_three_equidist {B p₁ p₂ p₃ : ℝ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (e2 : (p₂ - B) ^ 2 = (p₁ - B) ^ 2) (e3 : (p₃ - B) ^ 2 = (p₁ - B) ^ 2) : False := by
  have f2 : (p₂ - p₁) * (p₂ + p₁ - 2 * B) = 0 := by linear_combination e2
  have f3 : (p₃ - p₁) * (p₃ + p₁ - 2 * B) = 0 := by linear_combination e3
  rcases mul_eq_zero.1 f2 with h | h
  · exact h12 (by linarith)
  rcases mul_eq_zero.1 f3 with h' | h'
  · exact h13 (by linarith)
  exact h23 (by linarith)

/-- A set without three distinct elements is contained in a finset with at most two
elements. -/
theorem re35_set_le_two {T : Set ℝ}
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z → False) :
    ∃ F : Finset ℝ, F.card ≤ 2 ∧ T ⊆ ↑F := by
  classical
  by_cases hT : T = ∅
  · exact ⟨∅, by simp, by simp [hT]⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hT
  by_cases hT' : T ⊆ {x}
  · exact ⟨{x}, by simp, by simpa using hT'⟩
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.1 hT'
  have hyx' : y ≠ x := hyx
  refine ⟨{x, y}, (Finset.card_insert_le _ _).trans (by simp), fun z hz => ?_⟩
  by_contra hzF
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hzF
  exact h x hx y hy z hz (Ne.symm hyx') (Ne.symm hzF.1) (Ne.symm hzF.2)

/-- A set with at most one element is contained in a finset with at most one element. -/
theorem re35_set_le_one {T : Set ℝ} {x₀ : ℝ} (h : ∀ x ∈ T, x = x₀) :
    ∃ F : Finset ℝ, F.card ≤ 1 ∧ T ⊆ ↑F :=
  ⟨{x₀}, by simp, fun x hx => by simp [h x hx]⟩

/-- **Review Exercise 35(ii)**, support structure: a symmetric equilibrium has no three distinct
prices played by both types. -/
theorem review_exercise_35_ii_shared_le_two (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p₁ p₂ p₃ : ℝ} (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (hL1 : 0 < σ true p₁) (hL2 : 0 < σ true p₂) (hL3 : 0 < σ true p₃)
    (hH1 : 0 < σ false p₁) (hH2 : 0 < σ false p₂) (hH3 : 0 < σ false p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False := by
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hmem := re35ExpCost_mem hc.le (h.2.2.1 (saiBR a b d cL (re35MixMean S σ))).1
    (h.2.2.1 (saiBR a b d cL (re35MixMean S σ))).2
  have hB := (re35R_mono (δ := δ) hb hd hc.le hδ hm (re35MixMean S σ) true
    (saiBR a b d cL (re35MixMean S σ)) le_rfl hmem.1).trans
    (hIC true p₁ h1 hL1 (saiBR a b d cL (re35MixMean S σ)))
  exact re35_three_shared hb hc hm _ h12 h13 h23
    (re35Mix_indiff hb hd hE h2 hL2 h1 hL1) (re35Mix_indiff hb hd hE h3 hL3 h1 hL1)
    (re35Mix_indiff hb hd hE h2 hH2 h1 hH1) (re35Mix_indiff hb hd hE h3 hH3 h1 hH1) hB

/-- **Review Exercise 35(ii)**, support structure: a symmetric equilibrium has no three distinct
prices played only by the high type. -/
theorem review_exercise_35_ii_high_only_le_two (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p₁ p₂ p₃ : ℝ} (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (hL1 : σ true p₁ = 0) (hL2 : σ true p₂ = 0) (hL3 : σ true p₃ = 0)
    (hH1 : 0 < σ false p₁) (hH2 : 0 < σ false p₂) (hH3 : 0 < σ false p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False :=
  re35_three_equidist h12 h13 h23
    (review_exercise_35_ii_high_only hb hd hE h2 hL2 hH2 h1 hL1 hH1)
    (review_exercise_35_ii_high_only hb hd hE h3 hL3 hH3 h1 hL1 hH1)

/-- **Review Exercise 35(ii)**, the support of every symmetric equilibrium has at most five
prices: at most one played only by the low type, at most two only by the high type and at most
two by both (`c_L < c_H`, `δ ≥ 0`, nonnegative margins). -/
theorem review_exercise_35_ii_support_card (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) :
    (S.filter fun p => 0 < σ true p ∨ 0 < σ false p).card ≤ 5 := by
  classical
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hσ := hE.1.1
  set SL := S.filter fun p => 0 < σ true p ∧ σ false p = 0
  set SH := S.filter fun p => σ true p = 0 ∧ 0 < σ false p
  set SS := S.filter fun p => 0 < σ true p ∧ 0 < σ false p
  have hsub : (S.filter fun p => 0 < σ true p ∨ 0 < σ false p) ⊆ SL ∪ SH ∪ SS := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpS, hp⟩ := hp
    simp only [SL, SH, SS, Finset.mem_union, Finset.mem_filter]
    rcases (hσ true p).lt_or_eq with hT | hT <;> rcases (hσ false p).lt_or_eq with hF | hF
    · exact Or.inr ⟨hpS, hT, hF⟩
    · exact Or.inl (Or.inl ⟨hpS, hT, hF.symm⟩)
    · exact Or.inl (Or.inr ⟨hpS, hT.symm, hF⟩)
    · rcases hp with hp | hp <;> linarith
  have cL1 : SL.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [SL, Finset.mem_filter] at hx hy
    rw [review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hx.1 hx.2.1 hx.2.2,
      review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hy.1 hy.2.1 hy.2.2]
  have cH2 : SH.card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
    simp only [SH, Finset.mem_filter] at hx hy hz
    exact review_exercise_35_ii_high_only_le_two hb hd hE hx.1 hy.1 hz.1 hx.2.1 hy.2.1 hz.2.1
      hx.2.2 hy.2.2 hz.2.2 hxy hxz hyz
  have cS2 : SS.card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
    simp only [SS, Finset.mem_filter] at hx hy hz
    exact review_exercise_35_ii_shared_le_two hb hd hc hδ hm hE hx.1 hy.1 hz.1 hx.2.1 hy.2.1
      hz.2.1 hx.2.2 hy.2.2 hz.2.2 hxy hxz hyz
  calc _ ≤ (SL ∪ SH ∪ SS).card := Finset.card_le_card hsub
    _ ≤ (SL ∪ SH).card + SS.card := Finset.card_union_le _ _
    _ ≤ SL.card + SH.card + SS.card := by
        have := Finset.card_union_le SL SH; omega
    _ ≤ 5 := by omega

end TIO.InformationStrategicBehavior
