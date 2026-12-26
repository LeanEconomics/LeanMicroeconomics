/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.DominantStrategyRules
import BorgersDominantDesign.GrovesComparison
import BorgersIncentiveCompatibility.ParticipationConstraint

/-!
# Individual rationality and budget balance

Börgers, Section 7.5 (pp. 137-140).

* `proposition_7_9`: ex post individual rationality has to be checked only for the lowest type.
* `proposition_7_10`: an efficient rule has a budget balanced VCG mechanism if and only if its
  welfare is a sum of functions `fᵢ(θ₋ᵢ)`. With one agent this is false
  (`proposition_7_10_printed_false`); the book divides by `N - 1`.
* `proposition_7_10_mixed_differences`: the same condition without unknown functions.
* `claim_7_5_individually_rational_deficit`: a bound for the revenue of individually rational VCG
  mechanisms.

The bilateral trade and public goods models are in `TradeAndPublicGoods`.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]

/-! ## Individual rationality -/

/-- **Proposition 7.9** (Börgers, pp. 137-138). Let `low` be the lowest type of agent `i` and `alow`
the lowest alternative in the order `R`. A dominant strategy incentive-compatible mechanism
satisfies the ex post individual rationality constraint of agent `i` with outside option `alow` if
and only if it does so for the type `low`, for all types of the others. -/
theorem proposition_7_9 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (hIC : IsDSIC u q t) (i : ι) {R : A → A → Prop} {low : Θ i}
    {alow : A} (hlow : ∀ x, x ≠ low → IncentiveCompatibility.HigherType (u i) R x low)
    (hworst : ∀ b, b ≠ alow → R b alow) :
    IsExPostIRFor u q t i alow ↔ ∀ θ : (i : ι) → Θ i, u i alow low ≤
      u i (q (Function.update θ i low)) low - t i (Function.update θ i low) := by
  constructor
  · intro h θ
    simpa using h (Function.update θ i low)
  · intro h θ
    have := (IncentiveCompatibility.proposition_5_9 hlow hworst
      (isDSIC_iff_sections.1 hIC i θ)).2 (h θ) (θ i)
    simpa [sectionRule] using this

/-! ## Budget balance -/

variable [Fintype ι]

/-- **Text before Definition 7.8** (Börgers, p. 138): budget balance with zero sum is without loss
of generality. If the alternative `a` costs `c a`, include an equal share of the cost in the
utilities and subtract it from the transfers. This does not change incentives, and transfers that
cover the cost become transfers that add up to zero. -/
theorem claim_7_5_costs [Nonempty ι] (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (c : A → ℝ) :
    (IsDSIC (fun i a x => u i a x - c a / Fintype.card ι) q
      (fun i θ => t i θ - c (q θ) / Fintype.card ι) ↔ IsDSIC u q t) ∧
      (IsBudgetBalanced (fun i θ => t i θ - c (q θ) / Fintype.card ι) ↔
        ∀ θ, ∑ i, t i θ = c (q θ)) := by
  constructor
  · refine forall₃_congr fun θ i x => ?_
    simp only [sub_sub_sub_cancel_right]
  · refine forall_congr' fun θ => ?_
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by simp
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN, sub_eq_zero]

/-- **Displays (7.5) and (7.8)** (Börgers, pp. 138-139): the sum of the VCG payments is
`-(N - 1)` times the total utility plus the sum of the terms `τᵢ`. -/
theorem equation_7_5 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} {τ : (i : ι) → Others Θ i → ℝ}
    (hτ : ∀ i θ, t i θ = -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ i (others i θ))
    (θ : (i : ι) → Θ i) :
    ∑ i, t i θ = -((Fintype.card ι : ℝ) - 1) * ∑ i, u i (q θ) (θ i) + ∑ i, τ i (others i θ) := by
  have h : ∀ i, t i θ = u i (q θ) (θ i) - ∑ j, u j (q θ) (θ j) + τ i (others i θ) := fun i => by
    rw [hτ, sum_split_type u θ i]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Proposition 7.10** (Börgers, pp. 138-139; Holmström). Let the number of agents not be one, and
let `q` be efficient. There is a budget balanced VCG mechanism with the rule `q` if and only if
there are functions `fᵢ` of the types of the agents other than `i` such that the total utility from
`q` is `∑ᵢ fᵢ(θ₋ᵢ)`. -/
theorem proposition_7_10 (hN : Fintype.card ι ≠ 1) {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (hq : IsEfficient u q) :
    (∃ t, IsVCG u q t ∧ IsBudgetBalanced t) ↔
      ∃ f : (i : ι) → Others Θ i → ℝ, ∀ θ, ∑ i, u i (q θ) (θ i) = ∑ i, f i (others i θ) := by
  have hN' : (Fintype.card ι : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hN)
  constructor
  · rintro ⟨t, ht, hb⟩
    choose τ hτ using ht.2
    refine ⟨fun i η => τ i η / ((Fintype.card ι : ℝ) - 1), fun θ => ?_⟩
    have h := equation_7_5 hτ θ
    rw [hb θ] at h
    rw [← Finset.sum_div, eq_div_iff hN']
    linarith
  · rintro ⟨f, hf⟩
    refine ⟨_, isVCG_of_efficient hq fun i η => ((Fintype.card ι : ℝ) - 1) * f i η, fun θ => ?_⟩
    rw [equation_7_5 (τ := fun i η => ((Fintype.card ι : ℝ) - 1) * f i η) (fun _ _ => rfl) θ, hf θ,
      ← Finset.mul_sum]
    ring

/-- **Proposition 7.10** (Börgers, p. 138) is false as printed if there is only one agent: then
every efficient rule has a budget balanced VCG mechanism, without payments, but the condition
requires the maximal utility to be the same for all types. -/
theorem proposition_7_10_printed_false :
    let u : Fin 1 → Bool → ℝ → ℝ := fun _ a x => if a = true then x else x - 1
    let q : (Fin 1 → ℝ) → Bool := fun _ => true
    IsEfficient (Θ := fun _ => ℝ) u q ∧
      (∃ t, IsVCG (Θ := fun _ => ℝ) u q t ∧ IsBudgetBalanced (Θ := fun _ => ℝ) t) ∧
      ¬ ∃ f : (i : Fin 1) → Others (fun _ => ℝ) i → ℝ, ∀ θ : Fin 1 → ℝ,
        ∑ i, u i (q θ) (θ i) = ∑ i, f i (others i θ) := by
  intro u q
  have hq : IsEfficient (Θ := fun _ => ℝ) u q := fun θ a => by cases a <;> simp [u, q]
  refine ⟨hq, ⟨_, isVCG_of_efficient hq fun _ _ => 0, fun θ => ?_⟩, ?_⟩
  · simp
  · rintro ⟨f, hf⟩
    have h0 := hf fun _ => 0
    have h1 := hf (Function.update (fun _ => 0) 0 1)
    simp only [Fin.sum_univ_one, others_update, u, q, ↓reduceIte, Function.update_self] at h0 h1
    linarith

/-- **Proposition 7.10 without unknown functions.** Let the number of agents not be one and let `q`
be efficient. A budget balanced VCG mechanism with the rule `q` exists if and only if all mixed
differences of the total utility vanish: for any two type vectors `θ⁰` and `θ¹`, the alternating sum
of the total utility over the `2 ^ N` vectors composed of `θ⁰` and `θ¹` is zero. For two agents this
is `W(a, b) + W(a', b') = W(a, b') + W(a', b)`. -/
theorem proposition_7_10_mixed_differences (hN : Fintype.card ι ≠ 1)
    {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} (hq : IsEfficient u q) :
    (∃ t, IsVCG u q t ∧ IsBudgetBalanced t) ↔ ∀ θ₀ θ₁ : (i : ι) → Θ i,
      ∑ S ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ) ^ S.card *
        ∑ i, u i (q (MWG.MechanismDesign.mixProfile θ₀ θ₁ S))
          (MWG.MechanismDesign.mixProfile θ₀ θ₁ S i) = 0 := by
  classical
  rw [proposition_7_10 hN hq]
  constructor
  · rintro ⟨f, hf⟩ θ₀ θ₁
    simp only [hf]
    exact MWG.MechanismDesign.mixedDifference_eq_zero θ₀ θ₁ (fun i θ => f i (others i θ))
      fun i θ x => by simp
  · intro h
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨fun _ _ => 0, fun θ => by simp⟩
    rcases isEmpty_or_nonempty ((i : ι) → Θ i) with he | ⟨⟨θ₀⟩⟩
    · exact ⟨fun _ _ => 0, fun θ => (he.false θ).elim⟩
    let W : ((i : ι) → Θ i) → ℝ := fun θ => ∑ i, u i (q θ) (θ i)
    let mix := MWG.MechanismDesign.mixProfile (Θ := Θ) θ₀
    -- every proper subset of the agents leaves out some agent
    have hc : ∀ S : Finset ι, ∃ i, S ≠ Finset.univ → i ∉ S := by
      intro S
      by_cases hS : S = Finset.univ
      · exact ⟨Classical.arbitrary ι, fun h => absurd hS h⟩
      · obtain ⟨i, hi⟩ := not_forall.1 fun hall => hS (Finset.eq_univ_iff_forall.2 hall)
        exact ⟨i, fun _ => hi⟩
    choose c hc using hc
    let P : Finset (Finset ι) := (Finset.univ : Finset ι).powerset.erase Finset.univ
    let s : ℝ := (-1) ^ (Finset.univ : Finset ι).card
    have hs : s * s = 1 := by simp only [s]; rw [← mul_pow]; norm_num
    let V : ι → ((i : ι) → Θ i) → ℝ := fun i θ =>
      -s * ∑ S ∈ P with c S = i, (-1 : ℝ) ^ S.card * W (mix θ S)
    have hV : ∀ i θ (x : Θ i), V i (Function.update θ i x) = V i θ := by
      intro i θ x
      simp only [V]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hS, hcS⟩ := Finset.mem_filter.1 hS
      have hi : i ∉ S := hcS ▸ hc S (Finset.ne_of_mem_erase hS)
      have : mix (Function.update θ i x) S = mix θ S := by
        funext j
        simp only [mix, MWG.MechanismDesign.mixProfile]
        split_ifs with hj
        · rw [Function.update_of_ne]
          rintro rfl
          exact hi hj
        · rfl
      rw [this]
    choose f hf using fun i => (exists_others_iff i (V i)).1 (hV i)
    refine ⟨f, fun θ => ?_⟩
    simp only [← hf]
    have h1 : ∑ i, V i θ = -s * ∑ S ∈ P, (-1 : ℝ) ^ S.card * W (mix θ S) := by
      simp only [V, ← Finset.mul_sum]
      rw [Finset.sum_fiberwise]
    have h2 : s * W θ + ∑ S ∈ P, (-1 : ℝ) ^ S.card * W (mix θ S) = 0 := by
      have h3 := h θ₀ θ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self Finset.univ)] at h3
      have h4 : MWG.MechanismDesign.mixProfile θ₀ θ Finset.univ = θ := by
        funext j
        simp [MWG.MechanismDesign.mixProfile]
      rw [h4] at h3
      exact h3
    rw [h1, eq_neg_of_add_eq_zero_right h2]
    linear_combination (-(W θ)) * hs

/-- **Text at the end of Section 7.5** (Börgers, p. 140). If all dominant strategy mechanisms with
an efficient rule are VCG mechanisms (Corollary 7.1), then the condition of Proposition 7.10 is
necessary and sufficient for the existence of *any* budget balanced dominant strategy mechanism with
this rule. Stated for convex type spaces and convex continuous utilities. -/
theorem claim_7_5_any_mechanism (hN : Fintype.card ι ≠ 1) {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)] {S : (i : ι) → Set (E i)}
    (hS : ∀ i, Convex ℝ (S i)) {u : (i : ι) → A → E i → ℝ}
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a)) (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q : ((i : ι) → S i) → A} (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    (∃ t, IsDSIC (fun i a (x : S i) => u i a x) q t ∧ IsBudgetBalanced t) ↔
      ∃ f : (i : ι) → Others (fun i => S i) i → ℝ, ∀ θ,
        ∑ i, u i (q θ) (θ i) = ∑ i, f i (others i θ) := by
  rw [← proposition_7_10 hN hq]
  exact ⟨fun ⟨t, h, hb⟩ => ⟨t, corollary_7_1 hS hconv hcont h hq, hb⟩,
    fun ⟨t, h, hb⟩ => ⟨t, proposition_7_4 h, hb⟩⟩

/-- A bound for the revenue of VCG mechanisms (Börgers, p. 140, asks for general results of this
kind). Let `W θ` be the total utility from `q`. If a VCG mechanism is ex post individually rational
with outside options `aᵢ`, then for all types `xᵢ` the revenue at `θ` is at most
`∑ᵢ (W (xᵢ, θ₋ᵢ) - uᵢ(aᵢ, xᵢ)) - (N - 1) W θ`. -/
theorem claim_7_5_individually_rational_deficit {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} {a : ι → A} (h : IsVCG u q t)
    (hIR : IsExPostIR u q t a) (θ x : (i : ι) → Θ i) :
    ∑ i, t i θ ≤ ∑ i, (∑ j, u j (q (Function.update θ i (x i))) (Function.update θ i (x i) j) -
      u i (a i) (x i)) - ((Fintype.card ι : ℝ) - 1) * ∑ i, u i (q θ) (θ i) := by
  choose τ hτ using h.2
  rw [equation_7_5 hτ θ]
  have key : ∀ i, τ i (others i θ) ≤
      ∑ j, u j (q (Function.update θ i (x i))) (Function.update θ i (x i) j) -
        u i (a i) (x i) := by
    intro i
    have h1 := vcg_report_utility (hτ i) (Function.update θ i (x i)) (x i)
    have h2 := hIR i (Function.update θ i (x i))
    rw [Function.update_idem, others_update] at h1
    rw [Function.update_self] at h1 h2
    linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  linarith

end Borgers.DominantDesign
