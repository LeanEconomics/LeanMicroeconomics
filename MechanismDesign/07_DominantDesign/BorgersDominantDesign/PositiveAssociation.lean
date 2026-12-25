/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.DominantStrategyRules
import BorgersDominantDesign.VCGMechanisms
import BorgersIncentiveCompatibility.RichTypeSpaces

/-!
# Positive association of differences and affine maximisers

Börgers, Section 7.4 (pp. 134-137).

* `proposition_7_5`: weak monotonicity in every type implies positive association of differences
  (PAD); with Proposition 5.1, implementable rules satisfy PAD.
* `proposition_7_7_converse`: the easy half of Roberts' theorem. Rules which maximise
  `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over their range, with weights `kᵢ ≥ 0` that are not all zero,
  satisfy PAD.
* `proposition_7_8`: such rules are implementable if all weights are positive, with the payments
  (7.2).
* `proposition_7_8_iff`, `proposition_7_8_iff_unrestricted`: with weights `kᵢ ≥ 0` the rule is
  implementable if and only if it is implementable (on the unrestricted domain: weakly monotone) in
  the type of every agent with weight zero. These agents can only influence how ties are broken.
* `proposition_7_8_lexicographic`: ties may be broken by further criteria of the same form.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*}

/-! ## Weak monotonicity implies PAD -/

/-- **Proposition 7.5** (Börgers, p. 135). If `q` is weakly monotone in the type of every agent,
then it satisfies positive association of differences. The types are changed one agent after
the other. -/
theorem proposition_7_5 [Finite ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (h : WeaklyMonotoneInEach u q) : SatisfiesPAD u q := by
  classical
  have := Fintype.ofFinite ι
  intro θ θ' a ha hd
  have key : ∀ s : Finset ι, q (fun j => if j ∈ s then θ' j else θ j) = a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ha
    | insert i s hi ih =>
      set η : (j : ι) → Θ j := fun j => if j ∈ s then θ' j else θ j with hη
      have e1 : (fun j => if j ∈ insert i s then θ' j else θ j) = Function.update η i (θ' i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hη, hj]
      have e2 : Function.update η i (θ i) = η := by
        rw [Function.update_eq_self_iff]
        simp [hη, hi]
      rw [e1]
      by_contra hb
      have h1 := h i η (θ i) (θ' i)
      simp only [sectionRule, e2, ih] at h1
      linarith [hd i _ hb]
  simpa using key Finset.univ

/-- Implementable rules satisfy PAD: Propositions 5.1 and 7.5 (Börgers, p. 136). -/
theorem claim_7_4_pad_necessary [Finite ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} (h : DSImplementable u q) : SatisfiesPAD u q :=
  proposition_7_5 h.weaklyMonotoneInEach

/-- On the unrestricted domain, weak monotonicity in the type of every agent is necessary and
sufficient for implementability in dominant strategies: Proposition 5.7 for every agent. -/
theorem dsImplementable_iff_weaklyMonotoneInEach [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) (q : ((i : ι) → Θ i) → A) :
    DSImplementable u q ↔ WeaklyMonotoneInEach u q :=
  ⟨DSImplementable.weaklyMonotoneInEach, fun h => dsImplementable_iff_sections.2 fun i θ =>
    IncentiveCompatibility.proposition_5_7_unrestricted (hu i) (h i θ)⟩

/-! ## Flexible rules -/

/-- **Text after Definition 7.6** (Börgers, p. 135): there are flexible rules only if there are at
least three alternatives. -/
theorem claim_7_4_three_alternatives {q : ((i : ι) → Θ i) → A} (h : IsFlexible q) :
    3 ≤ ENat.card A := by
  refine le_trans h ?_
  rw [← Set.encard_univ]
  exact Set.encard_le_encard (Set.subset_univ _)

/-- A rule with three different values is flexible. -/
theorem isFlexible_of_three {q : ((i : ι) → Θ i) → A} {a b c : A} (ha : a ∈ Set.range q)
    (hb : b ∈ Set.range q) (hc : c ∈ Set.range q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsFlexible q := by
  have h3 : ({a, b, c} : Set A).encard = 3 :=
    Set.encard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  unfold IsFlexible
  rw [← h3]
  refine Set.encard_le_encard ?_
  rintro x (rfl | rfl | rfl) <;> assumption

/-- A flexible rule has two different values. -/
theorem IsFlexible.exists_ne {q : ((i : ι) → Θ i) → A} (h : IsFlexible q) (a : A) :
    ∃ b ∈ Set.range q, b ≠ a := by
  refine Set.exists_ne_of_one_lt_encard (lt_of_lt_of_le ?_ h) a
  norm_num

/-! ## Affine maximisers satisfy PAD -/

variable [Fintype ι]

/-- The difference of the weighted criterion between two alternatives. -/
theorem weightedWelfare_sub (u : (i : ι) → A → Θ i → ℝ) (k : ι → ℝ) (F : A → ℝ)
    (θ : (i : ι) → Θ i) (a b : A) :
    weightedWelfare u k F θ a - weightedWelfare u k F θ b =
      ∑ i, k i * (u i a (θ i) - u i b (θ i)) + (F a - F b) := by
  simp only [weightedWelfare, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Proposition 7.7** (Börgers, p. 136), the direction from the maximisation to PAD, for the
corrected statement. A rule which maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over its range, with weights
`kᵢ ≥ 0` that are not all zero, satisfies PAD. It need not be flexible, `A` may be infinite and the
domain may be restricted. -/
theorem proposition_7_7_converse {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {k : ι → ℝ} {F : A → ℝ} (hk : ∀ i, 0 ≤ k i) (hpos : ∃ i, 0 < k i)
    (h : IsAffineMaximizerOn u q (Set.range q) k F) : SatisfiesPAD u q := by
  rintro θ θ' _ rfl hd
  by_contra hne
  have h1 := h θ (q θ') ⟨θ', rfl⟩
  have h2 := h θ' (q θ) ⟨θ, rfl⟩
  have e1 := weightedWelfare_sub u k F θ (q θ) (q θ')
  have e2 := weightedWelfare_sub u k F θ' (q θ) (q θ')
  obtain ⟨i₀, hi₀⟩ := hpos
  have h3 : ∑ i, k i * (u i (q θ) (θ i) - u i (q θ') (θ i)) <
      ∑ i, k i * (u i (q θ) (θ' i) - u i (q θ') (θ' i)) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i _ hne).le (hk i))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hd i₀ _ hne) hi₀⟩
  linarith

/-- **Text after Proposition 7.7** (Börgers, p. 136), the example of a status quo `s`: if the bias
is `z` for `s` and zero for the other alternatives, then an alternative other than `s` is chosen
only if its weighted welfare exceeds that of `s` by at least `z`. -/
theorem claim_7_4_status_quo {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} {s : A} {z : ℝ} (hs : F s = z) (h0 : ∀ a, a ≠ s → F a = 0)
    (h : IsAffineMaximizerOn u q Set.univ k F) (θ : (i : ι) → Θ i) (hθ : q θ ≠ s) :
    ∑ i, k i * u i s (θ i) + z ≤ ∑ i, k i * u i (q θ) (θ i) := by
  have := h θ s (Set.mem_univ s)
  simp only [weightedWelfare, hs, h0 _ hθ] at this
  linarith

/-! ## Proposition 7.8 -/

variable [DecidableEq ι]

/-- **Display (7.2)** (Börgers, p. 136): the payment of agent `i` for a rule which maximises the
weighted criterion. -/
noncomputable def affineTransfer (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (k : ι → ℝ)
    (F : A → ℝ) (i : ι) (θ : (i : ι) → Θ i) : ℝ :=
  -(1 / k i) * (∑ j ∈ Finset.univ.erase i, k j * u j (q θ) (θ j) + F (q θ))

/-- **Displays (7.3) and (7.4)** (Börgers, p. 137): with the payments (7.2), the utility of agent
`i` from the report `x`, multiplied by the weight `kᵢ`, is the weighted criterion at the true
types. -/
theorem equation_7_4 (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) {k : ι → ℝ}
    (F : A → ℝ) {i : ι} (hi : k i ≠ 0) (θ : (i : ι) → Θ i) (x : Θ i) :
    k i * (u i (q (Function.update θ i x)) (θ i) -
      affineTransfer u q k F i (Function.update θ i x)) =
      weightedWelfare u k F θ (q (Function.update θ i x)) := by
  have h : ∑ j ∈ Finset.univ.erase i,
      k j * u j (q (Function.update θ i x)) (Function.update θ i x j) =
      ∑ j ∈ Finset.univ.erase i, k j * u j (q (Function.update θ i x)) (θ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [affineTransfer, h, weightedWelfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  field_simp
  ring

/-- The step from (7.4) to the conclusion (Börgers, p. 137), for one agent: with the payments (7.2)
an agent with positive weight reports the true type. -/
theorem affine_section_incentiveCompatible {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {k : ι → ℝ} {F : A → ℝ} (h : IsAffineMaximizerOn u q (Set.range q) k F) {i : ι}
    (hi : 0 < k i) (θ : (i : ι) → Θ i) (x : Θ i) :
    u i (q (Function.update θ i x)) (θ i) - affineTransfer u q k F i (Function.update θ i x) ≤
      u i (q θ) (θ i) - affineTransfer u q k F i θ := by
  have h1 := equation_7_4 u q F hi.ne' θ x
  have h2 := equation_7_4 u q F hi.ne' θ (θ i)
  rw [Function.update_eq_self] at h2
  refine le_of_mul_le_mul_left ?_ hi
  rw [h1, h2]
  exact h θ _ ⟨_, rfl⟩

/-- **Proposition 7.8** (Börgers, pp. 136-137). A rule which maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` with
positive weights `kᵢ` is dominant strategy incentive-compatible with the payments (7.2). It is
enough that the maximum is over the range of the rule. -/
theorem proposition_7_8 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 < k i) (h : IsAffineMaximizerOn u q (Set.range q) k F) :
    IsDSIC u q (affineTransfer u q k F) :=
  fun θ i x => affine_section_incentiveCompatible h (hk i) θ x

/-- **Proposition 7.8** as printed: positive weights and the maximum over all alternatives. -/
theorem proposition_7_8_printed {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 < k i) (h : IsAffineMaximizerOn u q Set.univ k F) :
    ∃ t, IsDSIC u q t :=
  ⟨_, proposition_7_8 hk fun θ a _ => h θ a (Set.mem_univ a)⟩

/-- **Proposition 7.8 with nonnegative weights.** A rule which maximises the weighted criterion over
its range is implementable if and only if it is implementable, in the sense of Chapter 5, in the
type of every agent with weight zero. Such an agent does not affect the criterion, but his report
can affect the choice among several maximisers. -/
theorem proposition_7_8_iff {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 ≤ k i) (h : IsAffineMaximizerOn u q (Set.range q) k F) :
    DSImplementable u q ↔
      ∀ i, k i = 0 → ∀ θ, IncentiveCompatibility.Implementable (u i) (sectionRule q i θ) := by
  rw [dsImplementable_iff_sections]
  refine ⟨fun H i _ => H i, fun H i θ => ?_⟩
  rcases (hk i).eq_or_lt with h0 | h0
  · exact H i h0.symm θ
  · refine ⟨sectionRule (affineTransfer u q k F i) i θ, fun x y => ?_⟩
    simpa [sectionRule] using
      affine_section_incentiveCompatible h h0 (Function.update θ i x) y

/-- **Proposition 7.8 with nonnegative weights on the unrestricted domain.** The exact condition on
the tie-breaking is weak monotonicity in the type of every agent with weight zero. -/
theorem proposition_7_8_iff_unrestricted {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} {k : ι → ℝ} {F : A → ℝ} (hk : ∀ i, 0 ≤ k i)
    (h : IsAffineMaximizerOn u q (Set.range q) k F) :
    DSImplementable u q ↔
      ∀ i, k i = 0 → ∀ θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ) :=
  (proposition_7_8_iff hk h).trans <| forall₃_congr fun i _ _ =>
    ⟨IncentiveCompatibility.proposition_5_1,
      IncentiveCompatibility.proposition_5_7_unrestricted (hu i)⟩

/-- A sufficient condition on the tie-breaking: the decision does not depend on the reports of
agents with weight zero. -/
theorem proposition_7_8_ignoring {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {k : ι → ℝ}
    {F : A → ℝ} (hk : ∀ i, 0 ≤ k i) (h : IsAffineMaximizerOn u q (Set.range q) k F)
    (h0 : ∀ i, k i = 0 → ∀ θ (x : Θ i), q (Function.update θ i x) = q θ) :
    DSImplementable u q := by
  refine (proposition_7_8_iff hk h).2 fun i hi θ => ⟨fun _ => 0, fun x y => ?_⟩
  simp only [sectionRule, h0 i hi θ]
  exact le_rfl

/-- The rule `q` maximises lexicographically, over its range, the criteria with weights `K m` and
bias `F m` for `m = 0, 1, 2, …`: criterion `m` decides among the alternatives which are as good as
the chosen one for all earlier criteria. -/
def IsLexMaximizer (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (K : ℕ → ι → ℝ)
    (F : ℕ → A → ℝ) : Prop :=
  ∀ θ, ∀ a ∈ Set.range q, ∀ m,
    (∀ l < m, weightedWelfare u (K l) (F l) θ a = weightedWelfare u (K l) (F l) θ (q θ)) →
      weightedWelfare u (K m) (F m) θ a ≤ weightedWelfare u (K m) (F m) θ (q θ)

omit [DecidableEq ι] in
/-- The first criterion of a lexicographic maximiser is maximised over the range. -/
theorem IsLexMaximizer.first {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {K : ℕ → ι → ℝ} {F : ℕ → A → ℝ} (h : IsLexMaximizer u q K F) :
    IsAffineMaximizerOn u q (Set.range q) (K 0) (F 0) :=
  fun θ a ha => h θ a ha 0 fun l hl => absurd hl (Nat.not_lt_zero l)

/-- The weighted criterion does not change with the type of an agent of weight zero. -/
theorem weightedWelfare_update_of_zero (u : (i : ι) → A → Θ i → ℝ) {k : ι → ℝ} (F : A → ℝ) {i : ι}
    (hi : k i = 0) (θ : (i : ι) → Θ i) (x : Θ i) (a : A) :
    weightedWelfare u k F (Function.update θ i x) a = weightedWelfare u k F θ a := by
  unfold weightedWelfare
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [hi]
  · rw [Function.update_of_ne hj]

/-- **Proposition 7.8 with ties broken by further criteria.** Let `q` maximise a sequence of
weighted criteria lexicographically. If the first weight of every agent which is not zero is
positive, or the decision does not depend on the report of the agent, then `q` is implementable:
agent `i` pays (7.2) for the first criterion in which he has a positive weight. -/
theorem proposition_7_8_lexicographic {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {K : ℕ → ι → ℝ} {F : ℕ → A → ℝ} (h : IsLexMaximizer u q K F)
    (hK : ∀ i, (∃ m, 0 < K m i ∧ ∀ l < m, K l i = 0) ∨
      ∀ θ (x : Θ i), q (Function.update θ i x) = q θ) : DSImplementable u q := by
  refine dsImplementable_iff_sections.2 fun i θ => ?_
  rcases hK i with ⟨m, hm, h0⟩ | hc
  · refine ⟨sectionRule (affineTransfer u q (K m) (F m) i) i θ, fun x y => ?_⟩
    set η := Function.update θ i x with hη
    have hηi : η i = x := by simp [hη]
    have hy : Function.update η i y = Function.update θ i y := by simp [hη]
    -- the reports `x` and `y` lead to alternatives which tie for the earlier criteria
    have e : ∀ l < m, ∀ a, weightedWelfare u (K l) (F l) (Function.update η i y) a =
        weightedWelfare u (K l) (F l) η a :=
      fun l hl a => weightedWelfare_update_of_zero u _ (h0 l hl) η y a
    have tie : ∀ l, l < m → weightedWelfare u (K l) (F l) η (q (Function.update η i y)) =
        weightedWelfare u (K l) (F l) η (q η) := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        intro hl
        refine le_antisymm (h η _ ⟨_, rfl⟩ l fun l' hl' => ih l' hl' (hl'.trans hl)) ?_
        have := h (Function.update η i y) (q η) ⟨_, rfl⟩ l fun l' hl' => by
          rw [e l' (hl'.trans hl), e l' (hl'.trans hl)]
          exact (ih l' hl' (hl'.trans hl)).symm
        rwa [e l hl, e l hl] at this
    have h1 := equation_7_4 u q (F m) hm.ne' η y
    have h2 := equation_7_4 u q (F m) hm.ne' η (η i)
    rw [Function.update_eq_self] at h2
    have h3 := h η _ ⟨Function.update η i y, rfl⟩ m tie
    rw [← h1, ← h2] at h3
    have h4 := le_of_mul_le_mul_left h3 hm
    rw [hy, hηi] at h4
    simpa only [sectionRule] using h4
  · refine ⟨fun _ => 0, fun x y => ?_⟩
    simp only [sectionRule, hc θ]
    exact le_rfl

end Borgers.DominantDesign
