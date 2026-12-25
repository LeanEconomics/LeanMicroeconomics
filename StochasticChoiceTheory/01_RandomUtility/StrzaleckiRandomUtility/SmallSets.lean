/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRandomUtility.AxiomsBlockMarschak

/-!
# Random utility on small sets of alternatives

Strzalecki, *Stochastic Choice Theory*, pp. 21-23 and 26: Proposition 2.3 (three alternatives:
Regularity is sufficient, with the explicit distribution of the proof), Proposition 2.7 (four
alternatives: Regularity and Supermodularity), and Proposition 2.13 (at most three alternatives: the
distribution over preferences is unique). Regularity is not sufficient for four alternatives, and
Regularity with Supermodularity is not sufficient for five.

The book proves Proposition 2.3 by hand and cites Proposition 2.7. Here both follow from Falmagne's
theorem: the polynomials `q(x, A)` with `|X \ A| ≤ 2` are nonnegative by positivity, Regularity and
Supermodularity, and `q(x, {x}) = ∑_{y ≠ x} q(y, {x, y})`.
-/

namespace Strzalecki.RandomUtility

open CE.StochasticChoice (StrictUtility blockMarschak strictlyAbove IsPreferenceDistribution)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Block-Marschak polynomials of large menus and of singletons -/

/-- `q(x, X) = ρ(x, X)`, and `q(x, X \ {a}) = ρ(x, X \ {a}) - ρ(x, X)`. -/
theorem blockMarschak_card_le_one (P : Finset X → X → ℝ) (x a : X) :
    blockMarschak P x ∅ = P Finset.univ x ∧
      blockMarschak P x {a} = P {a}ᶜ x - P Finset.univ x := by
  refine ⟨CE.StochasticChoice.blockMarschak_empty P x, ?_⟩
  rw [CE.StochasticChoice.claim_7_1_blockMarschak_singleton, Finset.compl_eq_univ_sdiff]

/-- `q(x, X \ {a, b}) = ρ(x, X \ {a, b}) - ρ(x, X \ {a}) - ρ(x, X \ {b}) + ρ(x, X)`. -/
theorem blockMarschak_pair (P : Finset X → X → ℝ) (x : X) {a b : X} (hab : a ≠ b) :
    blockMarschak P x {a, b} =
      P {a, b}ᶜ x - P {a}ᶜ x - P {b}ᶜ x + P Finset.univ x := by
  have h : ({b} : Finset X).powerset = {∅, {b}} := by
    ext C
    simp [Finset.subset_singleton_iff]
  have h1 := CE.StochasticChoice.moebius_insert (fun C => P Cᶜ x)
    (show a ∉ ({b} : Finset X) by simpa using hab)
  rw [CE.StochasticChoice.blockMarschak_eq_sum_powerset, h1, h,
    Finset.sum_pair (Finset.singleton_ne_empty b).symm,
    Finset.sum_pair (Finset.singleton_ne_empty b).symm]
  simp
  ring

/-- **The polynomials of singletons**: `q(x, {x}) = ∑_{y ≠ x} q(y, {x, y})` if `X` has another
element than `x`. Both sides are the probability that `x` is the worst alternative. -/
theorem bmPolynomial_singleton (ρ : SCF X) {x : X} (hx : ({x} : Finset X)ᶜ.Nonempty) :
    bmPolynomial ρ.P x {x} = ∑ y ∈ ({x} : Finset X)ᶜ, bmPolynomial ρ.P y {x, y} := by
  have h := CE.StochasticChoice.lemma_7_4_II ρ hx fun h => by
    have := h ▸ Finset.mem_univ x
    simp at this
  rw [compl_compl, Finset.sum_singleton] at h
  rw [bmPolynomial_eq_blockMarschak, h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bmPolynomial_eq_blockMarschak]
  congr 1
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or]

/-- Axiom 2.8 has to be checked only for menus with at least two elements. -/
theorem blockMarschakAxiom_of_two_le (ρ : SCF X)
    (h : ∀ A : Finset X, 2 ≤ A.card → ∀ x ∈ A, 0 ≤ bmPolynomial ρ.P x A) :
    BlockMarschakAxiom ρ := by
  intro A x hx
  by_cases hA : 2 ≤ A.card
  · exact h A hA x hx
  · have h1 : A = {x} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1
        (le_antisymm (by omega) (Finset.card_pos.2 ⟨x, hx⟩) : A.card = 1)
      rw [ha] at hx ⊢
      rw [Finset.mem_singleton.1 hx]
    rw [h1]
    by_cases hX : ({x} : Finset X)ᶜ.Nonempty
    · rw [bmPolynomial_singleton ρ hX]
      refine Finset.sum_nonneg fun y hy => h _ ?_ y (by simp)
      have hne : x ≠ y := fun he => by simp [he] at hy
      rw [Finset.card_pair hne]
    · have h2 : ({x} : Finset X) = Finset.univ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hX
        exact Finset.compl_eq_empty_iff _ |>.1 hX
      rw [h2, (claim_2_3_recursive ρ.P x).1]
      exact ρ.nonneg _ x

/-- **On at most four alternatives random utility is Regularity and Supermodularity.** -/
theorem hasRU_iff_of_card_le_four (hX : Fintype.card X ≤ 4) (ρ : SCF X) :
    HasRU ρ ↔ Regularity ρ ∧ Supermodularity ρ := by
  refine ⟨fun h => ⟨proposition_2_2 h, claim_2_3_supermodularity h⟩, fun ⟨hr, hs⟩ => ?_⟩
  refine (blockMarschakAxiom_iff_hasRU ρ).1 (blockMarschakAxiom_of_two_le ρ fun A hA x hx => ?_)
  have hc : Aᶜ.card ≤ 2 := by
    rw [Finset.card_compl]
    omega
  rw [bmPolynomial_eq_blockMarschak]
  interval_cases hn : Aᶜ.card
  · rw [Finset.card_eq_zero.1 hn, (blockMarschak_card_le_one ρ.P x x).1]
    exact ρ.nonneg _ x
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hn
    rw [ha, (blockMarschak_card_le_one ρ.P x a).2, ← ha, compl_compl]
    exact sub_nonneg.2 (hr A _ (Finset.subset_univ A) x hx)
  · obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 hn
    have hxA : x ∉ ({a, b} : Finset X) := by
      rw [← h]
      simpa using hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxA
    rw [h, blockMarschak_pair ρ.P x hab]
    have h1 := hs {a}ᶜ {b}ᶜ x (by simp [hxA.1, hxA.2])
    have h2 : ({a}ᶜ ∪ {b}ᶜ : Finset X) = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ,
        iff_true]
      by_contra hc
      push Not at hc
      exact hab (hc.1.symm.trans hc.2)
    have h3 : ({a}ᶜ ∩ {b}ᶜ : Finset X) = {a, b}ᶜ := by
      ext c
      simp
    rw [h2, h3] at h1
    linarith

/-! ### Three alternatives -/

omit [DecidableEq X] in
/-- **On at most three alternatives random utility is Regularity** (Strzalecki, p. 21, the text
before Proposition 2.3). -/
theorem claim_2_2_three (hX : Fintype.card X ≤ 3) (ρ : SCF X) : HasRU ρ ↔ Regularity ρ := by
  classical
  refine ⟨proposition_2_2, fun hr => ?_⟩
  refine (blockMarschakAxiom_iff_hasRU ρ).1 (blockMarschakAxiom_of_two_le ρ fun A hA x hx => ?_)
  have hc : Aᶜ.card ≤ 1 := by
    rw [Finset.card_compl]
    omega
  rw [bmPolynomial_eq_blockMarschak]
  interval_cases hn : Aᶜ.card
  · rw [Finset.card_eq_zero.1 hn, (blockMarschak_card_le_one ρ.P x x).1]
    exact ρ.nonneg _ x
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hn
    rw [ha, (blockMarschak_card_le_one ρ.P x a).2, ← ha, compl_compl]
    exact sub_nonneg.2 (hr A _ (Finset.subset_univ A) x hx)

omit [DecidableEq X] in
/-- **Proposition 2.3** (Strzalecki, p. 21; Block and Marschak): if `|X| = 3` and `ρ` satisfies
Regularity, then `ρ ∼ RU`. -/
theorem proposition_2_3 (hX : Fintype.card X = 3) {ρ : SCF X} (h : Regularity ρ) : HasRU ρ :=
  (claim_2_2_three hX.le ρ).2 h

/-- **The proof of Proposition 2.3** (Strzalecki, pp. 21-22): on three alternatives the probability
of the preference `x ≻ y ≻ z` has to be `ρ(y, {y, z}) - ρ(y, X)`. The six formulas of the book are
the six choices of `x`, `y`, `z`. -/
theorem proposition_2_3_formula (hX : Fintype.card X = 3) {ρ : SCF X} {μ : StrictUtility X → ℝ}
    (h : PreferenceRep μ ρ) {x y z : X} {o : StrictUtility X} (hxy : o y < o x) (hyz : o z < o y) :
    μ o = ρ.P {y, z} y - ρ.P Finset.univ y := by
  have h1 : y ≠ x := fun he => hxy.ne (congrArg o he)
  have h2 : z ≠ y := fun he => hyz.ne (congrArg o he)
  have h3 : z ≠ x := fun he => (hyz.trans hxy).ne (congrArg o he)
  have h4 : ({x, y, z} : Finset X) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hX, Finset.card_eq_three]
    exact ⟨x, y, z, h1.symm, h3.symm, h2.symm, rfl⟩
  have h5 : ∀ a : X, a = x ∨ a = y ∨ a = z := fun a => by
    have := h4 ▸ Finset.mem_univ a
    simpa using this
  have h6 : ({y, z} : Finset X)ᶜ = {x} := by
    ext a
    rcases h5 a with rfl | rfl | rfl <;> simp [h1, h2, h3, h1.symm, h3.symm]
  have h7 : starEvent {y, z} y = {o} := by
    ext τ
    simp only [starEvent, h6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq, Finset.mem_insert, forall_eq_or_imp, ne_eq, not_true_eq_false, false_implies]
    constructor
    · rintro ⟨h8, h9⟩
      have h9 := h9 h2
      have h10 := h9.trans h8
      refine CE.StochasticChoice.strictUtility_ext_of_lt fun a b => ?_
      rcases h5 a with rfl | rfl | rfl <;> rcases h5 b with rfl | rfl | rfl <;>
        simp [*, hyz.trans hxy, hxy.not_gt, hyz.not_gt, (hyz.trans hxy).not_gt, h8.not_gt,
          h9.not_gt, h10.not_gt]
    · rintro rfl
      exact ⟨hxy, fun _ => hyz⟩
  have h8 := equation_2_1 h (A := {y, z}) (x := y) (by simp)
  rw [h7, Finset.sum_singleton, bmPolynomial_eq_blockMarschak, h6,
    (blockMarschak_card_le_one ρ.P y x).2, ← h6, compl_compl] at h8
  exact h8

/-- **Proposition 2.3 with the explicit distribution** (Strzalecki, pp. 21-22): if `|X| = 3` and `ρ`
satisfies Regularity, then `μ(xyz) = ρ(y, {y, z}) - ρ(y, X)` for the six preferences `x ≻ y ≻ z`
defines a distribution over strict preferences that represents `ρ`. -/
theorem proposition_2_3_distribution (hX : Fintype.card X = 3) {ρ : SCF X} (h : Regularity ρ) :
    ∃ μ : StrictUtility X → ℝ, PreferenceRep μ ρ ∧ ∀ (x y z : X) (o : StrictUtility X),
      o y < o x → o z < o y → μ o = ρ.P {y, z} y - ρ.P Finset.univ y := by
  obtain ⟨μ, hμ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 (proposition_2_3 hX h)
  exact ⟨μ, hμ, fun x y z o h1 h2 => proposition_2_3_formula hX hμ h1 h2⟩

/-- **Proposition 2.13** (Strzalecki, p. 26; Block and Marschak): if `|X| ≤ 3`, then the
distribution over preferences that represents `ρ` is unique. -/
theorem proposition_2_13 (hX : Fintype.card X ≤ 3) {ρ : SCF X} {μ₁ μ₂ : StrictUtility X → ℝ}
    (h₁ : PreferenceRep μ₁ ρ) (h₂ : PreferenceRep μ₂ ρ) : μ₁ = μ₂ := by
  funext o
  by_cases hX2 : Fintype.card X ≤ 1
  · have h3 : Subsingleton X := Fintype.card_le_one_iff_subsingleton.1 hX2
    have h4 : ∀ τ : StrictUtility X, τ = o := fun τ =>
      CE.StochasticChoice.strictUtility_ext_of_lt fun x y => by simp [Subsingleton.elim x y]
    have h5 : (Finset.univ : Finset (StrictUtility X)) = {o} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ o, fun τ _ => h4 τ⟩
    have h6 := h₁.1.2
    have h7 := h₂.1.2
    rw [h5, Finset.sum_singleton] at h6 h7
    rw [h6, h7]
  · by_cases hX3 : Fintype.card X = 3
    · let x := o.symm ⟨2, by omega⟩
      let y := o.symm ⟨1, by omega⟩
      let z := o.symm ⟨0, by omega⟩
      have h3 : o y < o x := by simp [x, y]
      have h4 : o z < o y := by simp [y, z]
      rw [proposition_2_3_formula hX3 h₁ h3 h4, proposition_2_3_formula hX3 h₂ h3 h4]
    · have hX4 : Fintype.card X = 2 := by omega
      let x := o.symm ⟨1, by omega⟩
      have h3 : ∀ τ ∈ bestEvent Finset.univ x, τ = o := by
        intro τ hτ
        have h4 : ∀ σ : StrictUtility X, (∀ y, σ y ≤ σ x) → ∀ y, y ≠ x → (σ y : ℕ) = 0 := by
          intro σ hσ y hy
          have h5 : σ y < σ x := lt_of_le_of_ne (hσ y) fun he => hy (σ.injective he)
          have h6 := (σ x).isLt
          have h7 : (σ y : ℕ) < σ x := h5
          omega
        have h5 : ∀ σ : StrictUtility X, (∀ y, σ y ≤ σ x) → (σ x : ℕ) = 1 := by
          intro σ hσ
          have h6 : σ (σ.symm ⟨1, by omega⟩) ≤ σ x := hσ _
          rw [Equiv.apply_symm_apply] at h6
          have h7 : 1 ≤ (σ x : ℕ) := h6
          have h8 := (σ x).isLt
          omega
        have h6 : ∀ y, o y ≤ o x := by
          intro y
          have h7 : (o x : ℕ) = 1 := by simp [x]
          have h8 := (o y).isLt
          have : (o y : ℕ) ≤ o x := by omega
          exact this
        have h7 := fun y => mem_bestEvent.1 hτ y (Finset.mem_univ y)
        ext y
        by_cases hy : y = x
        · rw [hy, h5 τ h7, h5 o h6]
        · rw [h4 τ h7 y hy, h4 o h6 y hy]
      have h8 : o ∈ bestEvent Finset.univ x := by
        refine mem_bestEvent.2 fun y _ => ?_
        have h7 : (o x : ℕ) = 1 := by simp [x]
        have h8 := (o y).isLt
        have : (o y : ℕ) ≤ o x := by omega
        exact this
      have h9 : bestEvent Finset.univ x = {o} := Finset.eq_singleton_iff_unique_mem.2 ⟨h8, h3⟩
      have h10 := h₁.eq_sum_bestEvent (Finset.mem_univ x)
      have h11 := h₂.eq_sum_bestEvent (Finset.mem_univ x)
      rw [h9, Finset.sum_singleton] at h10 h11
      rw [← h10, ← h11]

/-! ### Four and five alternatives -/

/-- **Proposition 2.7** (Strzalecki, p. 23; Block and Marschak): if `|X| = 4`, then `ρ` satisfies
Regularity and Supermodularity iff `ρ ∼ RU`. -/
theorem proposition_2_7 (hX : Fintype.card X = 4) (ρ : SCF X) :
    Regularity ρ ∧ Supermodularity ρ ↔ HasRU ρ := (hasRU_iff_of_card_le_four hX.le ρ).symm

omit [Fintype X] [DecidableEq X] in
/-- **Regularity is not enough for four alternatives** (Strzalecki, pp. 21-23): the example of
Chambers and Echenique satisfies Regularity, but not Supermodularity, and is not random utility. -/
theorem claim_2_2_not_sufficient : ∃ ρ : SCF (Fin 4),
    Regularity ρ ∧ ¬ Supermodularity ρ ∧ ¬ HasRU ρ := by
  have h := CE.StochasticChoice.claim_7_1_regular_not_rationalizable
  have h1 : ¬ HasRU CE.StochasticChoice.regularExample := fun hu =>
    h.2.2 ((hasPreferenceRep_iff_hasRU _).2 hu)
  exact ⟨_, h.1, fun hs => h1 ((proposition_2_7 (by simp) _).1 ⟨h.1, hs⟩), h1⟩

/-- Sixty times the choice probabilities of the example with five alternatives: the uniform
distribution on every menu, but `0` is chosen from `{0, 1}` with probability `5/12`. -/
def fiveWeight (A : Finset (Fin 5)) (x : Fin 5) : ℕ :=
  if x ∉ A then 0 else if A = {0, 1} then (if x = 0 then 25 else 35) else 60 / A.card

/-- The weights sum to sixty on every menu. -/
theorem sum_fiveWeight : ∀ A : Finset (Fin 5), A.Nonempty → ∑ x ∈ A, fiveWeight A x = 60 := by
  decide +kernel

/-- The weights satisfy Regularity. -/
theorem fiveWeight_regular : ∀ A B : Finset (Fin 5), A ⊆ B → ∀ x ∈ A,
    fiveWeight B x ≤ fiveWeight A x := by decide +kernel

/-- The weights satisfy Supermodularity. -/
theorem fiveWeight_supermodular : ∀ A B : Finset (Fin 5), ∀ x ∈ A ∩ B,
    fiveWeight A x + fiveWeight B x ≤ fiveWeight (A ∪ B) x + fiveWeight (A ∩ B) x := by
  decide +kernel

/-- A stochastic choice function on five alternatives. -/
noncomputable def fiveExample : SCF (Fin 5) where
  P A x := (fiveWeight A x : ℝ) / 60
  nonneg _ _ := by positivity
  eq_zero A x hx := by simp [fiveWeight, hx]
  sum_eq_one A hA := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_fiveWeight A hA]
    norm_num

omit [Fintype X] [DecidableEq X] in
/-- **Every further alternative needs a further axiom** (Strzalecki, p. 24), first step: for five
alternatives Regularity and Supermodularity together do not imply random utility. In the example
`q(0, {0, 1}) = 5/12 - 3/3 + 3/4 - 1/5 < 0`. -/
theorem claim_2_3_five : Regularity fiveExample ∧ Supermodularity fiveExample ∧
    bmPolynomial fiveExample.P 0 {0, 1} = -1 / 30 ∧ ¬ HasRU fiveExample := by
  have h1 : bmPolynomial fiveExample.P 0 {0, 1} = -1 / 30 := by
    have h2 : ∑ B : Finset (Fin 5) with {0, 1} ⊆ B,
        (-1 : ℤ) ^ (B \ {0, 1}).card * (fiveWeight B 0 : ℤ) = -2 := by decide +kernel
    have h3 : bmPolynomial fiveExample.P 0 {0, 1} = ((∑ B : Finset (Fin 5) with {0, 1} ⊆ B,
        (-1 : ℤ) ^ (B \ {0, 1}).card * (fiveWeight B 0 : ℤ) : ℤ) : ℝ) / 60 := by
      rw [bmPolynomial, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp only [fiveExample]
      push_cast
      ring
    rw [h3, h2]
    norm_num
  refine ⟨fun A B hAB x hx => ?_, fun A B x hx => ?_, h1, fun hu => ?_⟩
  · have := fiveWeight_regular A B hAB x hx
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)
  · have h2 : (fiveWeight A x : ℝ) + fiveWeight B x ≤
        fiveWeight (A ∪ B) x + fiveWeight (A ∩ B) x := by
      exact_mod_cast fiveWeight_supermodular A B x hx
    simp only [fiveExample]
    linarith
  · have h2 := theorem_2_9 hu {0, 1} 0 (by simp)
    rw [h1] at h2
    norm_num at h2

end Strzalecki.RandomUtility
