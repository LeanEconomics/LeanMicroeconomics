/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Tactic.NormNum
import StrzaleckiRandomUtility.DeterministicChoice

/-!
# Regularity

Strzalecki, *Stochastic Choice Theory*, Section 2.2 (pp. 20-23): Axiom 2.1 (Regularity), which for a
deterministic stochastic choice function is Sen's α; Proposition 2.2, that random utility implies
regularity; and the two kinds of violations in Examples 2.4 and 2.5. The set `X` of alternatives is
arbitrary.

Of Examples 2.4 and 2.5 only the inequalities are formalised, not the experiments. For both there is
a stochastic choice function with the numbers of the example (Example 2.5 has no numbers in the
book; those used here are ours).
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

variable {X : Type*}

/-- **Axiom 2.1, Regularity** (Strzalecki, p. 21): if `x ∈ A ⊆ B`, then `ρ(x, B) ≤ ρ(x, A)`. This is
the condition `ChoiceProbabilities.Regular` of Chambers and Echenique. -/
abbrev Regularity (ρ : SCF X) : Prop := CE.StochasticChoice.ChoiceProbabilities.Regular ρ

/-- Axiom 2.1 in the order of quantifiers of the book. -/
theorem regularity_iff (ρ : SCF X) :
    Regularity ρ ↔ ∀ (x : X) (A B : Finset X), x ∈ A → A ⊆ B → ρ.P B x ≤ ρ.P A x :=
  ⟨fun h x A B hx hAB => h A B hAB x hx, fun h A B hAB x hx => h x A B hx hAB⟩

/-! ### Deterministic choice -/

open Classical in
/-- A choice function `χ` as a stochastic choice function: `χ(A)` is chosen with probability one. -/
noncomputable def deterministicSCF (χ : ChoiceFunction X) : SCF X :=
  SCF.mk' (fun A x => if ∃ h : A.Nonempty, x = χ.choice ⟨A, h⟩ then 1 else 0)
    (fun A x _ => by split_ifs <;> norm_num) fun A hA => by
      rw [Finset.sum_eq_single_of_mem (χ.choice ⟨A, hA⟩) (χ.mem ⟨A, hA⟩)
        fun y _ hy => ite_eq_right fun ⟨_, h⟩ => hy h]
      exact ite_eq_left ⟨hA, rfl⟩

/-- The chosen alternative has probability one. -/
theorem deterministicSCF_eq_one (χ : ChoiceFunction X) (A : Menu X) {x : X}
    (hx : x = χ.choice A) : (deterministicSCF χ).P A.1 x = 1 := by
  have h : x ∈ A.1 := hx ▸ χ.mem A
  exact (SCF.mk'_apply h).trans (ite_eq_left ⟨A.2, hx⟩)

/-- All other alternatives have probability zero. -/
theorem deterministicSCF_eq_zero (χ : ChoiceFunction X) (A : Menu X) {x : X}
    (hx : x ≠ χ.choice A) : (deterministicSCF χ).P A.1 x = 0 := by
  by_cases h : x ∈ A.1
  · exact (SCF.mk'_apply h).trans (ite_eq_right fun ⟨_, he⟩ => hx he)
  · exact (deterministicSCF χ).eq_zero A.1 x h

/-- **For a deterministic choice function Regularity is Sen's α** (Strzalecki, p. 21, "why?"). -/
theorem claim_2_2_deterministic (χ : ChoiceFunction X) :
    Regularity (deterministicSCF χ) ↔ SenAlpha χ := by
  constructor
  · intro h A B hAB x hx hxB
    by_contra hne
    have h1 := h A.1 B.1 hAB x hx
    rw [deterministicSCF_eq_one χ B hxB, deterministicSCF_eq_zero χ A hne] at h1
    linarith
  · intro h A B hAB x hx
    have hA : A.Nonempty := ⟨x, hx⟩
    by_cases hxB : x = χ.choice ⟨B, hA.mono hAB⟩
    · rw [deterministicSCF_eq_one χ ⟨A, hA⟩ (h ⟨A, hA⟩ ⟨B, hA.mono hAB⟩ hAB x hx hxB)]
      exact (deterministicSCF χ).le_one B x
    · rw [deterministicSCF_eq_zero χ ⟨B, hA.mono hAB⟩ hxB]
      exact (deterministicSCF χ).nonneg A x

/-- A stochastic choice function has only the values zero and one iff it comes from a choice
function. -/
theorem claim_2_2_deterministic_iff (ρ : SCF X) :
    (∀ A x, ρ.P A x = 0 ∨ ρ.P A x = 1) ↔ ∃ χ : ChoiceFunction X, ρ = deterministicSCF χ := by
  classical
  constructor
  · intro h
    have h1 : ∀ A : Menu X, ∃ x ∈ A.1, ρ.P A.1 x = 1 := by
      intro A
      by_contra hn
      push Not at hn
      have h2 := ρ.sum_eq_one A.1 A.2
      rw [Finset.sum_eq_zero fun x hx => (h A.1 x).resolve_right (hn x hx)] at h2
      exact zero_ne_one h2
    choose c hc h1 using h1
    refine ⟨⟨c, hc⟩, SCF.ext_of_mem fun A x hx => ?_⟩
    have hA : A.Nonempty := ⟨x, hx⟩
    by_cases hxc : x = c ⟨A, hA⟩
    · rw [deterministicSCF_eq_one ⟨c, hc⟩ ⟨A, hA⟩ hxc, hxc]
      exact h1 ⟨A, hA⟩
    · rw [deterministicSCF_eq_zero ⟨c, hc⟩ ⟨A, hA⟩ hxc]
      have h2 := ρ.sum_eq_one A hA
      rw [← Finset.add_sum_erase A _ (hc ⟨A, hA⟩), h1 ⟨A, hA⟩] at h2
      have h3 := Finset.single_le_sum (f := ρ.P A) (fun y _ => ρ.nonneg A y)
        (Finset.mem_erase.2 ⟨hxc, hx⟩)
      have h4 := ρ.nonneg A x
      linarith
  · rintro ⟨χ, rfl⟩ A x
    by_cases hx : x ∈ A
    · by_cases hxc : x = χ.choice ⟨A, x, hx⟩
      · exact Or.inr (deterministicSCF_eq_one χ ⟨A, x, hx⟩ hxc)
      · exact Or.inl (deterministicSCF_eq_zero χ ⟨A, x, hx⟩ hxc)
    · exact Or.inl ((deterministicSCF χ).eq_zero A x hx)

/-! ### Random utility implies regularity -/

/-- If `x` maximizes utility on `B ⊇ A`, then it maximizes utility on `A` (Strzalecki, p. 21). -/
theorem claim_2_2_event_antitone {Ω : Type*} (U : Ω → X → ℝ) {A B : Finset X} (h : A ⊆ B) (x : X) :
    argmaxEvent U B x ⊆ argmaxEvent U A x := fun _ hω y hy => hω y (h hy)

/-- **Proposition 2.2** (Strzalecki, p. 21; Block and Marschak): a stochastic choice function with a
random utility representation satisfies Regularity. The set `X` is arbitrary. -/
theorem proposition_2_2 {ρ : SCF X} (h : HasRU ρ) : Regularity ρ := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  intro A B hAB x hx
  rw [h.prob_eq A x hx, h.prob_eq B x (hAB hx)]
  exact measureReal_mono (claim_2_2_event_antitone U hAB x)

/-- **Regularity needs nested menus** (Strzalecki, p. 21, footnote 2): on a domain `D` without two
different nested menus, for example the binary menus, all choice probabilities satisfy it. -/
theorem claim_2_2_footnote_2 :
    (∀ D : Set (Finset X), (∀ A ∈ D, ∀ B ∈ D, A ⊆ B → A = B) → ∀ r : Finset X → X → ℝ,
      ∀ A ∈ D, ∀ B ∈ D, A ⊆ B → ∀ x ∈ A, r B x ≤ r A x) ∧
    ∀ A ∈ {A : Finset X | A.card = 2}, ∀ B ∈ {A : Finset X | A.card = 2}, A ⊆ B → A = B := by
  refine ⟨fun D h r A hA B hB hAB x _ => (congrFun (congrArg r (h A hA B hB hAB)) x).ge, ?_⟩
  intro A hA B hB hAB
  exact Finset.eq_of_subset_of_card_le hAB (le_of_eq (Eq.trans hB (Eq.symm hA)))

/-! ### Violations of regularity -/

/-- One violated inequality refutes random utility (Strzalecki, p. 22): if some alternative is
chosen more often from a larger menu, then there is no random utility representation. -/
theorem claim_2_2_refutation {ρ : SCF X} {A B : Finset X} (hAB : A ⊆ B) {x : X} (hx : x ∈ A)
    (h : ρ.P A x < ρ.P B x) : ¬ Regularity ρ ∧ ¬ HasRU ρ := by
  have h1 : ¬ Regularity ρ := fun hr => absurd (hr A B hAB x hx) (not_le.2 h)
  exact ⟨h1, fun hu => h1 (proposition_2_2 hu)⟩

/-- **Example 2.4, choice overload** (Strzalecki, p. 22). The outside option `o` is available in
both menus and `A ⊆ B`; 30 per cent of the customers buy something in `A` and 3 per cent in `B`.
This violates Regularity, so there is no random utility representation. -/
theorem example_2_4 {ρ : SCF X} {A B : Finset X} (hAB : A ⊆ B) {o : X} (ho : o ∈ A)
    (hA : 1 - ρ.P A o = 30 / 100) (hB : 1 - ρ.P B o = 3 / 100) :
    ¬ Regularity ρ ∧ ¬ HasRU ρ := claim_2_2_refutation hAB ho (by linarith)

/-- The menu with the first `n` of 24 varieties of jam and the outside option `none`. -/
def jamMenu (n : ℕ) : Finset (Option (Fin 24)) :=
  insert none ((Finset.univ.filter fun i : Fin 24 => (i : ℕ) < n).map Function.Embedding.some)

/-- A stochastic choice function with the numbers of Example 2.4: with probability `1 - c` the
outside option is taken, if available, and otherwise the choice is uniform. -/
noncomputable def jamChoice : SCF (Option (Fin 24)) :=
  SCF.mk' (fun A x => if none ∈ A then
      (1 - if A.card ≤ 7 then 35 / 100 else 3125 / 100000) * (if none = x then 1 else 0) +
        (if A.card ≤ 7 then 35 / 100 else 3125 / 100000) * (A.card : ℝ)⁻¹
      else (A.card : ℝ)⁻¹)
    (fun A x _ => by
      have hc : 0 ≤ (A.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      split_ifs <;> nlinarith)
    fun A hA => by
      have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
      by_cases h : none ∈ A
      · simp only [h, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        field_simp
        ring
      · simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hc

/-- **Example 2.4 is possible**: with 6 varieties 30 per cent of the customers buy, with 24
varieties only 3 per cent. -/
theorem example_2_4_instance : (jamMenu 6).card = 7 ∧ (jamMenu 24).card = 25 ∧
    jamMenu 6 ⊆ jamMenu 24 ∧ 1 - jamChoice.P (jamMenu 6) none = 30 / 100 ∧
    1 - jamChoice.P (jamMenu 24) none = 3 / 100 ∧ ¬ Regularity jamChoice ∧ ¬ HasRU jamChoice := by
  have h1 : (jamMenu 6).card = 7 := by decide
  have h2 : (jamMenu 24).card = 25 := by decide
  have h3 : jamMenu 6 ⊆ jamMenu 24 := by decide
  have h4 : ∀ n, none ∈ jamMenu n := fun n => Finset.mem_insert_self _ _
  have h5 : 1 - jamChoice.P (jamMenu 6) none = 30 / 100 := by
    rw [jamChoice, SCF.mk'_apply (h4 6), ite_eq_left (h4 6), h1]
    norm_num
  have h6 : 1 - jamChoice.P (jamMenu 24) none = 3 / 100 := by
    rw [jamChoice, SCF.mk'_apply (h4 24), ite_eq_left (h4 24), h2]
    norm_num
  exact ⟨h1, h2, h3, h5, h6, example_2_4 h3 (h4 6) h5 h6⟩

/-- **Example 2.5, decoy effect and compromise effect** (Strzalecki, p. 22). If adding `z` to the
menu `{x, y}` raises the probability of `y`, then Regularity fails and there is no random utility
representation. In the decoy effect `z` is dominated by `y` and not by `x`; in the compromise effect
`z` makes `y` the middle option. -/
theorem example_2_5 [DecidableEq X] {ρ : SCF X} {x y z : X}
    (h : ρ.P {x, y} y < ρ.P {x, y, z} y) : ¬ Regularity ρ ∧ ¬ HasRU ρ :=
  claim_2_2_refutation (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto) (by simp) h

/-- A stochastic choice function on `{x, y, z} = {0, 1, 2}` with a menu effect: `x` and `y` are
chosen with equal probabilities from `{x, y}`, and `y` with probability `6/10` from `{x, y, z}`. -/
noncomputable def decoyChoice : SCF (Fin 3) :=
  SCF.mk' (fun A x => if A = Finset.univ then (![3 / 10, 6 / 10, 1 / 10] : Fin 3 → ℝ) x
      else (A.card : ℝ)⁻¹)
    (fun A x _ => by
      split_ifs
      · fin_cases x <;> norm_num
      · positivity)
    fun A hA => by
      by_cases h : A = Finset.univ
      · simp only [h, ite_true, Fin.sum_univ_three]
        norm_num
      · have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
        simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hc

/-- **Example 2.5 is possible.** -/
theorem example_2_5_instance : decoyChoice.P {0, 1} 1 = 5 / 10 ∧
    decoyChoice.P {0, 1, 2} 1 = 6 / 10 ∧ ¬ Regularity decoyChoice ∧ ¬ HasRU decoyChoice := by
  have h1 : decoyChoice.P {0, 1} 1 = 5 / 10 := by
    rw [decoyChoice, SCF.mk'_apply (by decide), ite_eq_right (by decide),
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  have h2 : decoyChoice.P {0, 1, 2} 1 = 6 / 10 := by
    rw [decoyChoice, SCF.mk'_apply (by decide), ite_eq_left (by decide)]
    norm_num
  exact ⟨h1, h2, example_2_5 (by rw [h1, h2]; norm_num)⟩

end Strzalecki.RandomUtility
