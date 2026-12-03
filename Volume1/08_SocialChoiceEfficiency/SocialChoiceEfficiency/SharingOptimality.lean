/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingFirstOrder
import SocialChoiceEfficiency.CommonBeliefs

/-!
# First-order characterization of efficient sharing

Kreps I, pp. 190–191. Primitive concavity and increasing utility give supporting
weights; the statewise calculus then characterizes the entire efficient frontier.
Zero total resources are allowed in the nonnegative-consumption problem.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S] [Nonempty H] [Nonempty S]

/-- The statewise multiplier and complementary marginal conditions in the text. -/
def SharingFOC (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (a : H → ℝ) (b : Prop) (x : SyndicateAllocation H S) : Prop :=
  ∀ s, (∑ h, x s h) = w s ∧ ∃ lam : ℝ, 0 ≤ lam ∧
    ∀ h, (b → a h * π h s * deriv (U h) (x s h) ≤ lam) ∧
      ((¬b ∨ 0 < x s h) → a h * π h s * deriv (U h) (x s h) = lam)

omit [Nonempty S] in
/-- Weighted optimization is equivalent to the printed statewise first-order conditions. -/
theorem sharing_optimum_iff_foc (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hUm : ∀ h, StrictMono (U h))
    (hd : ∀ h, Differentiable ℝ (U h)) (hπ : ∀ h s, 0 < π h s)
    (b : Prop) {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0)
    {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b) :
    (∀ y ∈ SharingDomain w b, SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) ↔
      SharingFOC w U π a b x := by
  change (∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) b) →
    SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) ↔ _
  rw [proposition_8_12 w U π a b hx]
  unfold SharingFOC
  apply forall_congr'
  intro s
  have hnon : (fun h => a h * π h s) ≠ 0 := by
    obtain ⟨i, hi⟩ := nonzero_weights_positive ha hne
    intro he
    have hz := congrFun he i
    exact (ne_of_gt (mul_pos hi (hπ i s))) hz
  have hc : ∀ h, 0 ≤ a h * π h s := fun h => mul_nonneg (ha h) (hπ h s).le
  change (∀ v ∈ StateFeasible (w s) b,
    (∑ h, (a h * π h s) * U h (v h)) ≤ ∑ h, (a h * π h s) * U h (x s h)) ↔ _
  by_cases hb : b
  · have he : b = True := propext ⟨fun _ => trivial, fun _ => hb⟩
    subst he
    rw [nonnegative_optimum_iff_foc U (fun h => a h * π h s) hc hnon hUc hUm hd
      (w s) (hx s)]
    simp only [true_implies, not_true_eq_false, false_or, forall_and]
  · have he : b = False := propext ⟨hb, False.elim⟩
    subst he
    rw [unrestricted_optimum_iff_foc U (fun h => a h * π h s) hc hnon hUc hUm hd
      (w s) (hx s)]
    simp only [false_implies, not_false_eq_true, true_or, true_implies, true_and]

/-- Primitive utility assumptions give the full first-order characterization of the frontier. -/
theorem sharing_efficient_iff_foc (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hUm : ∀ h, StrictMono (U h))
    (hd : ∀ h, Differentiable ℝ (U h)) (hπ : ∀ h s, 0 < π h s)
    (b : Prop) {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b) :
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h)) (SharingDomain w b) x ↔
      ∃ a : H → ℝ, (∀ h, 0 ≤ a h) ∧ a ≠ 0 ∧ SharingFOC w U π a b x := by
  rw [sharing_efficient_iff_weights w U π hUc hUm hπ b hx]
  exact exists_congr fun a => and_congr_right fun ha => and_congr_right fun hne =>
    sharing_optimum_iff_foc w U π hUc hUm hd hπ b ha hne hx

end Kreps.SocialChoiceEfficiency
