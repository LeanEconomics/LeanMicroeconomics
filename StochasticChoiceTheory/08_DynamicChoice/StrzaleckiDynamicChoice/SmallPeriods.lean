/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDynamicChoice.JointBlockMarschak

/-!
# Two periods with at most three alternatives

Strzalecki, *Stochastic Choice Theory*, Proposition 7.7 (p. 102; Li 2021), and the sentence before
Axiom 7.6 on what Joint Supermodularity implies after each history.

* Joint Supermodularity and Marginality imply that the choices after every history (and in each
  period) satisfy Regularity, if the other period has at least two alternatives
  (`claim_7_2_conditional_regularity`). They do not imply Supermodularity after each history, as the
  book says (`claim_7_2_conditional_supermodularity_printed_false`).
* Proposition 7.7 is true if both sets have two or three alternatives. It is false for one
  alternative in one period and three in the other (`proposition_7_7_printed_false`): then Axioms
  7.5 and 7.6 say nothing about the second period. `proposition_7_7` is the corrected statement, and
  `proposition_7_7_regular` holds for all sets with at most three alternatives.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

variable {X₁ : Type u} {X₂ : Type v}

/-! ### Regularity after each history -/

/-- **Regularity in the menu of period 2, after each choice in period 1**:
`ρ(x₁, x₂; A₁, B₂) ≤ ρ(x₁, x₂; A₁, A₂)` for `x₁ ∈ A₁` and `x₂ ∈ A₂ ⊆ B₂`. -/
def RegularAfter (ρ : JointSCF X₁ X₂) : Prop :=
  ∀ A₁ : Finset X₁, ∀ x₁ ∈ A₁, ∀ A₂ B₂ : Finset X₂, A₂ ⊆ B₂ → ∀ x₂ ∈ A₂,
    ρ.P A₁ B₂ x₁ x₂ ≤ ρ.P A₁ A₂ x₁ x₂

/-- For a dynamic stochastic choice function this is Regularity of `ρ₂(· | x₁, A₁)` after every
history with positive probability. -/
theorem regularAfter_iff (d : DynamicSCF X₁ X₂) : RegularAfter d.joint ↔
    ∀ A₁ x₁, 0 < d.first.P A₁ x₁ → Regularity (d.second A₁ x₁) := by
  constructor
  · intro h A₁ x₁ hpos A₂ B₂ hAB x₂ hx₂
    have hx₁ : x₁ ∈ A₁ := by_contra fun hx => hpos.ne' (d.first.eq_zero A₁ x₁ hx)
    exact le_of_mul_le_mul_left (h A₁ x₁ hx₁ A₂ B₂ hAB x₂ hx₂) hpos
  · intro h A₁ x₁ _ A₂ B₂ hAB x₂ hx₂
    rcases (d.first.nonneg A₁ x₁).eq_or_lt with h0 | hpos
    · change d.first.P A₁ x₁ * _ ≤ d.first.P A₁ x₁ * _
      rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h A₁ x₁ hpos A₂ B₂ hAB x₂ hx₂) hpos.le

/-- **Marginality and Joint Supermodularity imply Regularity after each history**, if there are at
least two alternatives in period 1. This is what remains of the book's remark that Axiom 7.6
"implies Supermodularity conditional on each history" (Strzalecki, p. 102). -/
theorem claim_7_2_conditional_regularity [Nontrivial X₁] {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hs : JointSupermodularity ρ) : RegularAfter ρ := by
  classical
  intro A₁ y hy A₂ B₂ hAB x₂ hx₂
  let D : Finset X₁ → X₁ → ℝ := fun C x => ρ.P C A₂ x x₂ - ρ.P C B₂ x x₂
  have hD : ∀ C C' : Finset X₁, C ⊆ C' → ∀ x ∈ C, D C' x ≤ D C x := by
    intro C C' hC x hx
    have := hs C C' hC A₂ B₂ hAB x hx x₂ hx₂
    simp only [D]
    linarith
  have hsum : ∀ C C' : Finset X₁, C.Nonempty → C'.Nonempty → ∑ x ∈ C, D C x = ∑ x ∈ C', D C' x := by
    intro C C' h h'
    simp only [D, Finset.sum_sub_distrib]
    rw [hm.2 A₂ x₂ hx₂ ⟨C, h⟩ ⟨C', h'⟩, hm.2 B₂ x₂ (hAB hx₂) ⟨C, h⟩ ⟨C', h'⟩]
  -- the case of a menu with a second element
  have key : ∀ C : Finset X₁, ∀ x ∈ C, (C.erase x).Nonempty → 0 ≤ D C x := by
    intro C x hx hne
    have h1 := hsum C (C.erase x) ⟨x, hx⟩ hne
    rw [← Finset.add_sum_erase C _ hx] at h1
    have h2 : ∑ z ∈ C.erase x, D C z ≤ ∑ z ∈ C.erase x, D (C.erase x) z :=
      Finset.sum_le_sum fun z hz => hD _ _ (Finset.erase_subset x C) z hz
    linarith
  suffices h : 0 ≤ D A₁ y by
    simp only [D] at h
    linarith
  by_cases hne : (A₁.erase y).Nonempty
  · exact key A₁ y hy hne
  · obtain ⟨z, hz⟩ := exists_ne y
    have h1 : A₁ = {y} := by
      rw [← Finset.insert_erase hy, Finset.not_nonempty_iff_eq_empty.1 hne]
      rfl
    rw [h1]
    refine (key {y, z} y (by simp) ⟨z, by simp [hz]⟩).trans (hD _ _ (by simp) y (by simp))

/-- **Joint Supermodularity and Marginality imply Regularity in each period** ("the empty history",
Strzalecki, p. 102), here in period 2, if period 1 has at least two alternatives. -/
theorem claim_7_2_marginal_regularity [Nontrivial X₁] {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hs : JointSupermodularity ρ) (A₁ : Menu X₁) : Regularity (ρ.snd A₁) := by
  intro A₂ B₂ hAB x₂ hx₂
  exact Finset.sum_le_sum fun x₁ hx₁ =>
    claim_7_2_conditional_regularity hm hs A₁.1 x₁ hx₁ A₂ B₂ hAB x₂ hx₂

/-- **Joint Supermodularity does not imply Supermodularity after each history** (Strzalecki, p. 102,
false as printed). In period 1 two alternatives are chosen with equal probability, and independently
of this in period 2 one of four alternatives is chosen with a stochastic choice function that
satisfies Regularity, but not Supermodularity. Then Marginality and Joint Supermodularity hold, but
`ρ₂` is not supermodular after any history, and the choices of period 2 alone are not either. -/
theorem claim_7_2_conditional_supermodularity_printed_false :
    ∃ d : DynamicSCF (Fin 2) (Fin 4), Marginality d.joint ∧ JointSupermodularity d.joint ∧
      (∀ A₁ : Finset (Fin 2), ∀ x₁ ∈ A₁, 0 < d.first.P A₁ x₁ ∧
        ¬ Supermodularity (d.second A₁ x₁)) ∧
      (∀ A₁ : Menu (Fin 2), ¬ Supermodularity (d.joint.snd A₁)) ∧
      ¬ JointBlockMarschak d.joint ∧ ¬ HasDRU d.joint := by
  obtain ⟨ρ₂, hr, hn, hu⟩ := claim_2_2_not_sufficient
  let ρ₁ : SCF (Fin 2) := SCF.mk' (fun A _ => (A.card : ℝ)⁻¹) (fun _ _ _ => by positivity)
    fun A hA => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')
  have h1 : ∀ A : Finset (Fin 2), ∀ x ∈ A, ρ₁.P A x = (A.card : ℝ)⁻¹ := fun A x hx =>
    SCF.mk'_apply hx
  have hsnd : ∀ A₁ : Menu (Fin 2), (productSCF ρ₁ ρ₂).joint.snd A₁ = ρ₂ := fun A₁ =>
    SCF.ext_of_mem fun A₂ x₂ _ => by
      change ∑ x₁ ∈ A₁.1, ρ₁.P A₁.1 x₁ * ρ₂.P A₂ x₂ = _
      rw [← Finset.sum_mul, ρ₁.sum_eq_one A₁.1 A₁.2, one_mul]
  have hm : Marginality (productSCF ρ₁ ρ₂).joint :=
    ⟨(productSCF ρ₁ ρ₂).firstMarginality, fun A₂ x₂ _ A₁ B₁ =>
      (congrArg (fun ρ : SCF (Fin 4) => ρ.P A₂ x₂) ((hsnd A₁).trans (hsnd B₁).symm))⟩
  have hd : ¬ HasDRU (productSCF ρ₁ ρ₂).joint := by
    rintro ⟨Ω, m, P, U₁, U₂, h⟩
    exact hu (hsnd ⟨{0}, Finset.singleton_nonempty 0⟩ ▸ (h.snd _).hasRU)
  refine ⟨productSCF ρ₁ ρ₂, hm, ?_, fun A₁ x₁ hx₁ => ⟨?_, hn⟩, fun A₁ => (hsnd A₁).symm ▸ hn,
    fun hb => hd ((claim_7_2_three_or_three (Or.inl (by simp)) _).2 ⟨hm, hb⟩), hd⟩
  · intro A₁ B₁ hA A₂ B₂ hB x₁ hx₁ x₂ hx₂
    change ρ₁.P A₁ x₁ * ρ₂.P B₂ x₂ + ρ₁.P B₁ x₁ * ρ₂.P A₂ x₂ ≤
      ρ₁.P A₁ x₁ * ρ₂.P A₂ x₂ + ρ₁.P B₁ x₁ * ρ₂.P B₂ x₂
    have h2 : ρ₁.P B₁ x₁ ≤ ρ₁.P A₁ x₁ := by
      rw [h1 A₁ x₁ hx₁, h1 B₁ x₁ (hA hx₁)]
      exact inv_anti₀ (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₁, hx₁⟩))
        (Nat.cast_le.2 (Finset.card_le_card hA))
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hr A₂ B₂ hB x₂ hx₂))]
  · change 0 < ρ₁.P A₁ x₁
    rw [h1 A₁ x₁ hx₁]
    exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₁, hx₁⟩))

/-! ### Proposition 7.7 -/

/-- With at most three alternatives, numbers with constant sums that decrease in the menu have
nonnegative Block-Marschak polynomials. -/
theorem bmPolynomial_nonneg_of_monotone {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X ≤ 3) {R : Finset X → X → ℝ} {m : ℝ} (h0 : ∀ A, ∀ x ∈ A, 0 ≤ R A x)
    (hs : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, R A x = m)
    (hr : ∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, R B x ≤ R A x) :
    ∀ A, ∀ x ∈ A, 0 ≤ bmPolynomial R x A := by
  intro A x hx
  have : Nonempty X := ⟨x⟩
  rcases exists_scf_scale h0 hs with h | ⟨hm, ρ, h⟩
  · refine (Finset.sum_eq_zero fun B hB => ?_).ge
    rw [h B x ((Finset.mem_filter.1 hB).2 hx), mul_zero]
  · rw [bmPolynomial_scale h hx]
    have h1 : Regularity ρ := fun A B hAB y hy => by
      have h2 := hr A B hAB y hy
      rw [h A y hy, h B y (hAB hy)] at h2
      exact le_of_mul_le_mul_left h2 hm
    exact mul_nonneg hm.le (theorem_2_9 ((claim_2_2_three hX ρ).2 h1) A x hx)

/-- With at most three alternatives in each period, Marginality, Joint Supermodularity and
Regularity after each choice of the other period imply the dynamic Block-Marschak axiom. -/
theorem jointBlockMarschak_of_card_le_three [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] (h₁ : Fintype.card X₁ ≤ 3) (h₂ : Fintype.card X₂ ≤ 3) {ρ : JointSCF X₁ X₂}
    (hm : Marginality ρ) (hs : JointSupermodularity ρ) (hr₁ : RegularAfter ρ.swap)
    (hr₂ : RegularAfter ρ) : JointBlockMarschak ρ := by
  intro A₁ A₂ x₁ hx₁ x₂ hx₂
  have hne : (Finset.univ : Finset X₁).Nonempty := ⟨x₁, Finset.mem_univ _⟩
  have hc : ∀ C₂, ∀ y₂ ∈ C₂, ∀ A₁ : Finset X₁, A₁.Nonempty →
      ∑ y₁ ∈ A₁, ρ.P A₁ C₂ y₁ y₂ = ∑ y₁, ρ.P Finset.univ C₂ y₁ y₂ := fun C₂ y₂ hy₂ A₁ hA₁ =>
    hm.2 C₂ y₂ hy₂ ⟨A₁, hA₁⟩ ⟨_, hne⟩
  let S : Finset X₂ → X₂ → ℝ := fun C₂ y₂ => moebiusSum (fun B₁ => ρ.P B₁ C₂ x₁ y₂) A₁
  have hS : ∀ C₂, ∀ y₂ ∈ C₂, 0 ≤ S C₂ y₂ := fun C₂ y₂ hy₂ =>
    bmPolynomial_nonneg_of_monotone h₁ (R := fun B₁ y₁ => ρ.P B₁ C₂ y₁ y₂)
      (fun _ _ _ => ρ.nonneg _ _ _ _) (hc C₂ y₂ hy₂)
      (fun A B hAB x hx => hr₁ C₂ y₂ hy₂ A B hAB x hx) A₁ x₁ hx₁
  have hSm : ∀ C₂ D₂ : Finset X₂, C₂ ⊆ D₂ → ∀ y₂ ∈ C₂, S D₂ y₂ ≤ S C₂ y₂ := by
    intro C₂ D₂ hCD y₂ hy₂
    have h := bmPolynomial_nonneg_of_monotone h₁
      (R := fun B₁ y₁ => ρ.P B₁ C₂ y₁ y₂ - ρ.P B₁ D₂ y₁ y₂)
      (m := ∑ y₁, ρ.P Finset.univ C₂ y₁ y₂ - ∑ y₁, ρ.P Finset.univ D₂ y₁ y₂)
      (fun A x hx => sub_nonneg.2 (hr₂ A x hx C₂ D₂ hCD y₂ hy₂))
      (fun A hA => by
        rw [Finset.sum_sub_distrib, hc C₂ y₂ hy₂ A hA, hc D₂ y₂ (hCD hy₂) A hA])
      (fun A B hAB x hx => by
        have := hs A B hAB C₂ D₂ hCD x hx y₂ hy₂
        linarith) A₁ x₁ hx₁
    exact sub_nonneg.1 (h.trans_eq (moebiusSum_sub _ _ _))
  have hSs : ∀ C₂ : Finset X₂, C₂.Nonempty → ∑ y₂ ∈ C₂, S C₂ y₂ = ∑ y₂, S Finset.univ y₂ := by
    intro C₂ hC₂
    simp only [S]
    rw [← moebiusSum_finsetSum, ← moebiusSum_finsetSum]
    exact moebiusSum_congr fun B₁ hB₁ =>
      hm.1 B₁ x₁ (hB₁ hx₁) ⟨C₂, hC₂⟩ ⟨_, ⟨x₂, Finset.mem_univ _⟩⟩
  exact (bmPolynomial_nonneg_of_monotone h₂ hS hSs hSm A₂ x₂ hx₂).trans_eq
    (moebiusSum_comm (fun B₁ B₂ => ρ.P B₁ B₂ x₁ x₂) A₁ A₂).symm

/-- **Proposition 7.7 with Regularity** (Strzalecki, p. 102): for all sets with at most three
alternatives, dynamic random utility is characterized by Marginality, Joint Supermodularity, and
Regularity in each period after each choice of the other period. -/
theorem proposition_7_7_regular [Fintype X₁] [Fintype X₂] (h₁ : Fintype.card X₁ ≤ 3)
    (h₂ : Fintype.card X₂ ≤ 3) (ρ : JointSCF X₁ X₂) : HasDRU ρ ↔
      Marginality ρ ∧ JointSupermodularity ρ ∧ RegularAfter ρ.swap ∧ RegularAfter ρ := by
  classical
  constructor
  · intro h
    have key : ∀ {Y₁ : Type u} {Y₂ : Type v} {τ : JointSCF Y₁ Y₂}, HasDRU τ → RegularAfter τ := by
      rintro Y₁ Y₂ τ ⟨Ω, m, P, U₁, U₂, h⟩ A₁ x₁ hx₁ A₂ B₂ hAB x₂ hx₂
      have := h.isProb
      rw [h.prob_eq _ _ _ hx₁ _ hx₂, h.prob_eq _ _ _ hx₁ _ (hAB hx₂)]
      exact measureReal_mono (Set.inter_subset_inter_right _ (claim_2_2_event_antitone U₂ hAB x₂))
    have key' : RegularAfter ρ.swap := by
      obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
      have := h.isProb
      intro A₂ x₂ hx₂ A₁ B₁ hAB x₁ hx₁
      change ρ.P B₁ A₂ x₁ x₂ ≤ ρ.P A₁ A₂ x₁ x₂
      rw [h.prob_eq _ _ _ hx₁ _ hx₂, h.prob_eq _ _ _ (hAB hx₁) _ hx₂]
      exact measureReal_mono (Set.inter_subset_inter_left _ (claim_2_2_event_antitone U₁ hAB x₁))
    exact ⟨claim_7_2_marginality h, claim_7_2_joint_supermodularity h, key', key h⟩
  · rintro ⟨hm, hs, hr₁, hr₂⟩
    exact (claim_7_2_three_or_three (Or.inl h₁) ρ).2
      ⟨hm, jointBlockMarschak_of_card_le_three h₁ h₂ hm hs hr₁ hr₂⟩

/-- With at most two alternatives in period 2, Regularity in period 2 follows from Marginality. -/
theorem regularAfter_of_card_le_two [Fintype X₂] (h₂ : Fintype.card X₂ ≤ 2) {ρ : JointSCF X₁ X₂}
    (hm : ∀ A₁ : Finset X₁, ∀ x₁ ∈ A₁, ∀ A₂ B₂ : Menu X₂,
      ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = ∑ x₂ ∈ B₂.1, ρ.P A₁ B₂.1 x₁ x₂) : RegularAfter ρ := by
  intro A₁ x₁ hx₁ A₂ B₂ hAB x₂ hx₂
  by_cases he : A₂ = B₂
  · rw [he]
  · have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hAB, he⟩)
    have h2 := B₂.card_le_univ
    have h3 := Finset.card_pos.2 ⟨x₂, hx₂⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by omega : A₂.card = 1)
    subst ha
    obtain rfl := Finset.mem_singleton.1 hx₂
    have h4 := hm A₁ x₁ hx₁ ⟨{x₂}, Finset.singleton_nonempty _⟩ ⟨B₂, ⟨x₂, hAB hx₂⟩⟩
    simp only [Finset.sum_singleton] at h4
    rw [h4]
    exact Finset.single_le_sum (f := fun y => ρ.P A₁ B₂ x₁ y) (fun y _ => ρ.nonneg _ _ _ _)
      (hAB hx₂)

/-- **Proposition 7.7, corrected** (Strzalecki, p. 102; Li 2021). Let `|X₁| ≤ 3` and `|X₂| ≤ 3`, and
exclude the case of one alternative in one period and three in the other. Then dynamic random
utility is characterized by Marginality (Axiom 7.5) and Joint Supermodularity (Axiom 7.6). -/
theorem proposition_7_7 [Fintype X₁] [Fintype X₂] (h₁ : Fintype.card X₁ ≤ 3)
    (h₂ : Fintype.card X₂ ≤ 3) (h₁₂ : Fintype.card X₁ = 1 → Fintype.card X₂ ≤ 2)
    (h₂₁ : Fintype.card X₂ = 1 → Fintype.card X₁ ≤ 2) (ρ : JointSCF X₁ X₂) :
    HasDRU ρ ↔ Marginality ρ ∧ JointSupermodularity ρ := by
  rw [proposition_7_7_regular h₁ h₂]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hm, hs⟩ => ⟨hm, hs, ?_, ?_⟩⟩
  · rcases Nat.lt_or_ge 1 (Fintype.card X₂) with h | h
    · have := Fintype.one_lt_card_iff_nontrivial.1 h
      exact claim_7_2_conditional_regularity hm.swap hs.swap
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
      · have := Fintype.card_eq_zero_iff.1 h
        exact fun _ x => isEmptyElim x
      · exact regularAfter_of_card_le_two (h₂₁ h) hm.2
  · rcases Nat.lt_or_ge 1 (Fintype.card X₁) with h | h
    · have := Fintype.one_lt_card_iff_nontrivial.1 h
      exact claim_7_2_conditional_regularity hm hs
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
      · have := Fintype.card_eq_zero_iff.1 h
        exact fun _ x => isEmptyElim x
      · exact regularAfter_of_card_le_two (h₁₂ h) hm.1

/-- **Proposition 7.7 is false as printed** (Strzalecki, p. 102) for `|X₁| = 1` and `|X₂| = 3`: then
Marginality and Joint Supermodularity hold for every pair of a trivial choice in period 1 and an
arbitrary stochastic choice function in period 2, for example one that violates Regularity. -/
theorem proposition_7_7_printed_false : ∃ ρ : JointSCF (Fin 1) (Fin 3),
    Marginality ρ ∧ JointSupermodularity ρ ∧ ¬ HasDRU ρ := by
  obtain ⟨-, -, -, hu⟩ := example_2_5_instance
  let ρ₁ : SCF (Fin 1) := SCF.mk' (fun A _ => (A.card : ℝ)⁻¹) (fun _ _ _ => by positivity)
    fun A hA => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')
  have hmenu : ∀ A : Finset (Fin 1), A.Nonempty → A = {0} := by decide
  have hsnd : ∀ A₁ : Menu (Fin 1), (productSCF ρ₁ decoyChoice).joint.snd A₁ = decoyChoice :=
    fun A₁ => SCF.ext_of_mem fun A₂ x₂ _ => by
      change ∑ x₁ ∈ A₁.1, ρ₁.P A₁.1 x₁ * decoyChoice.P A₂ x₂ = _
      rw [← Finset.sum_mul, ρ₁.sum_eq_one A₁.1 A₁.2, one_mul]
  refine ⟨(productSCF ρ₁ decoyChoice).joint, ⟨(productSCF ρ₁ _).firstMarginality,
    fun A₂ x₂ _ A₁ B₁ => ?_⟩, ?_, ?_⟩
  · exact congrArg (fun ρ : SCF (Fin 3) => ρ.P A₂ x₂) ((hsnd A₁).trans (hsnd B₁).symm)
  · intro A₁ B₁ hA A₂ B₂ _ x₁ hx₁ x₂ _
    rw [hmenu A₁ ⟨x₁, hx₁⟩, hmenu B₁ ⟨x₁, hA hx₁⟩, add_comm]
  · rintro ⟨Ω, m, P, U₁, U₂, h⟩
    exact hu (hsnd ⟨{0}, Finset.singleton_nonempty 0⟩ ▸ (h.snd _).hasRU)

/-- **An instance of Proposition 7.7** with three alternatives in the first period and two in the
second one: the population of Example 7.8. -/
theorem proposition_7_7_instance : ∃ ρ : JointSCF (Fin 3) (Fin 2), Marginality ρ ∧
    JointSupermodularity ρ ∧ HasDRU ρ := by
  obtain ⟨d, h, h1, -, h2, -⟩ := claim_7_2_axioms_instance
  exact ⟨d.joint, h1, h2, h⟩

end Strzalecki.DynamicChoice
