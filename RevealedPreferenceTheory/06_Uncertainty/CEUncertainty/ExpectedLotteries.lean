/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ObjectiveData
import CEFoundations.LinearAlternative

/-!
# Expected utility and choice over lotteries

Chambers and Echenique, *Revealed Preference Theory*, Sections 8.1.1 and 8.1.2 (pp. 114-116) and the
remark on Allais in Section 8.5 (p. 127): lotteries, expected utility preferences, the independence
axiom, Example 8.1, and Theorem 8.2 with its reading in terms of compound lotteries.

The two finite relations of the data are given by an enumeration `(p i, q i)`, `i < L`, in which the
first `K` pairs are the weak and the other pairs the strict comparisons, as in the book.
-/

namespace CE.Uncertainty

open CE.Foundations

/-- The lotteries `Δ(X)` over a finite set of prizes, p. 114. -/
abbrev Lottery (X : Type*) [Fintype X] : Type _ := {p : X → ℝ // p ∈ probSimplex X}

variable {X : Type*} [Fintype X]

/-- `R` is an **expected utility preference** (Chambers-Echenique, p. 115). -/
def IsExpectedUtility (R : Lottery X → Lottery X → Prop) : Prop :=
  ∃ u : X → ℝ, ∀ p q : Lottery X, R p q ↔ ∑ x, q.1 x * u x ≤ ∑ x, p.1 x * u x

/-- The mixture `α p + (1 - α) r` with `α ∈ (0, 1]`. -/
def lotteryMix (α : Set.Ioc (0 : ℝ) 1) (p r : Lottery X) : Lottery X :=
  ⟨fun x => α * p.1 x + (1 - α) * r.1 x,
    fun x => add_nonneg (mul_nonneg α.2.1.le (p.2.1 x))
      (mul_nonneg (sub_nonneg.2 α.2.2) (r.2.1 x)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.2.2, r.2.2]
    ring⟩

/-- The **independence axiom** (p. 115). -/
def Independence (R : Lottery X → Lottery X → Prop) : Prop :=
  ∀ (p q r : Lottery X) (α : Set.Ioc (0 : ℝ) 1), R p q ↔ R (lotteryMix α p r) (lotteryMix α q r)

/-- Expected utility is linear in the lottery. -/
theorem sum_lotteryMix (α : Set.Ioc (0 : ℝ) 1) (p r : Lottery X) (u : X → ℝ) :
    ∑ x, (lotteryMix α p r).1 x * u x =
      α * ∑ x, p.1 x * u x + (1 - α) * ∑ x, r.1 x * u x := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp only [lotteryMix]; ring

/-- An expected utility preference is a preference relation, p. 115. -/
theorem IsExpectedUtility.isPreference {R : Lottery X → Lottery X → Prop}
    (h : IsExpectedUtility R) : IsPreference R := by
  obtain ⟨u, hu⟩ := h
  exact ⟨fun p q => by rw [hu, hu]; exact le_total _ _, fun p q r => by
    rw [hu, hu, hu]
    exact fun h h' => h'.trans h⟩

/-- **Claim** (p. 115): expected utility preferences satisfy the independence axiom. -/
theorem claim_8_1_independence {R : Lottery X → Lottery X → Prop} (h : IsExpectedUtility R) :
    Independence R := by
  obtain ⟨u, hu⟩ := h
  intro p q r α
  rw [hu, hu, sum_lotteryMix, sum_lotteryMix, add_le_add_iff_right, mul_le_mul_iff_right₀ α.2.1]

/-- The strict part of a relation with the independence axiom satisfies it as well. -/
theorem Independence.strict {R : Lottery X → Lottery X → Prop} (h : Independence R)
    (p q r : Lottery X) (α : Set.Ioc (0 : ℝ) 1) :
    StrictPart R p q ↔ StrictPart R (lotteryMix α p r) (lotteryMix α q r) :=
  and_congr (h p q r α) (not_congr (h q p r α))

/-! ### Example 8.1 -/

/-- The degenerate lottery on the prize `i`. -/
def sureLottery [DecidableEq X] (i : X) : Lottery X :=
  ⟨Pi.single i 1, fun x => by
    by_cases h : x = i
    · subst h; simp
    · simp [h], by simp⟩

/-- The lottery `(1/3, 1/3, 1/3)`. -/
noncomputable def uniformThree : Lottery (Fin 3) :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num⟩

/-- **Example 8.1** (Chambers-Echenique, p. 115): no expected utility preference ranks each of the
three prizes strictly above the uniform lottery. -/
theorem example_8_1 : ¬ ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    IsExpectedUtility R ∧ ∀ i, StrictPart R (sureLottery i) uniformThree := by
  rintro ⟨R, ⟨u, hu⟩, h⟩
  have key : ∀ i, ∑ x, uniformThree.1 x * u x < u i := by
    intro i
    have h1 := (hu uniformThree (sureLottery i)).not.1 (h i).2
    rw [not_le] at h1
    simpa [sureLottery, Pi.single_apply] using h1
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp only [uniformThree, Fin.sum_univ_three] at h0 h1 h2
  linarith

/-- **Example 8.1**, p. 115: the data do not refute the independence axiom alone. A complete
relation with the independence axiom agrees with the three rankings. -/
theorem example_8_1_independence : ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    CompleteRel R ∧ Independence R ∧ ∀ i, StrictPart R (sureLottery i) uniformThree := by
  let P : Lottery (Fin 3) → Lottery (Fin 3) → Prop := fun p q =>
    ∃ t : ℝ, 0 < t ∧ ∃ i, ∀ x, p.1 x - q.1 x = t * ((sureLottery i).1 x - uniformThree.1 x)
  have hasymm : ∀ p q, P p q → ¬ P q p := by
    rintro p q ⟨t, ht, i, hi⟩ ⟨s, hs, j, hj⟩
    have h1 : ∀ x, t * ((sureLottery i).1 x - uniformThree.1 x) +
        s * ((sureLottery j).1 x - uniformThree.1 x) = 0 := fun x => by
      rw [← hi, ← hj]
      ring
    have h2 := h1 i
    have h3 := h1 j
    by_cases hij : i = j
    · subst hij
      simp only [sureLottery, uniformThree, Pi.single_eq_same] at h2
      linarith
    · obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j :=
        (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j
      have h4 := h1 k
      simp only [sureLottery, uniformThree, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2] at h4
      linarith
  refine ⟨fun p q => ¬ P q p, fun p q => ?_, fun p q r α => not_congr ?_, fun i => ?_⟩
  · by_contra h
    push Not at h
    exact hasymm _ _ h.1 h.2
  · constructor
    · rintro ⟨t, ht, i, hi⟩
      refine ⟨α * t, mul_pos α.2.1 ht, i, fun x => ?_⟩
      rw [mul_assoc, ← hi x]
      simp only [lotteryMix]
      ring
    · rintro ⟨t, ht, i, hi⟩
      refine ⟨t / α, div_pos ht α.2.1, i, fun x => ?_⟩
      have h1 := hi x
      simp only [lotteryMix] at h1
      have h2 := α.2.1.ne'
      rw [div_mul_eq_mul_div, eq_div_iff h2, ← h1]
      ring
  · have h1 : P (sureLottery i) uniformThree := ⟨1, one_pos, i, fun x => by ring⟩
    exact ⟨hasymm _ _ h1, fun h => h h1⟩

/-- **Example 8.1**, p. 115: the data do not refute transitivity either. A preference relation
agrees with the three rankings. -/
theorem example_8_1_transitivity : ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    IsPreference R ∧ ∀ i, StrictPart R (sureLottery i) uniformThree := by
  classical
  refine ⟨fun p q => p = uniformThree → q = uniformThree, ⟨fun p q => ?_, fun p q r h h' hp =>
    h' (h hp)⟩, fun i => ?_⟩
  · by_cases h : q = uniformThree
    · exact Or.inl fun _ => h
    · exact Or.inr fun h' => absurd h' h
  · have hne : sureLottery i ≠ uniformThree := by
      intro h
      have := congrFun (congrArg Subtype.val h) i
      norm_num [sureLottery, uniformThree] at this
    exact ⟨fun h => absurd h hne, fun h => hne (h rfl)⟩

/-- **Example 8.1**, p. 115: the data refute the joint hypothesis of independence and transitivity,
for every relation, complete or not. -/
theorem example_8_1_joint : ¬ ∃ R : Lottery (Fin 3) → Lottery (Fin 3) → Prop,
    TransitiveRel R ∧ Independence R ∧ ∀ i, StrictPart R (sureLottery i) uniformThree := by
  rintro ⟨R, ht, hi, h⟩
  have hs := ht.quasitransitive
  let α : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let β : Set.Ioc (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩
  let γ : Set.Ioc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
  let m := uniformThree
  let e := fun i : Fin 3 => sureLottery i
  have hmm : ∀ δ : Set.Ioc (0 : ℝ) 1, lotteryMix δ m m = m := fun δ => by
    refine Subtype.ext (funext fun x => ?_)
    simp only [lotteryMix]
    ring
  have hswap : lotteryMix α m (e 1) = lotteryMix α (e 1) m := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [lotteryMix, α]
    ring
  have h1 : StrictPart R (lotteryMix α (e 0) (e 1)) m := by
    refine hs _ _ _ ((hi.strict _ _ (e 1) α).1 (h 0)) ?_
    rw [show lotteryMix α uniformThree (e 1) = lotteryMix α (e 1) m from hswap]
    have h2 := (hi.strict _ _ m α).1 (h 1)
    rwa [show lotteryMix α uniformThree m = m from hmm α] at h2
  have hmix : lotteryMix β (lotteryMix α (e 0) (e 1)) (e 2) = m := by
    refine Subtype.ext (funext fun x => ?_)
    fin_cases x <;>
      norm_num [lotteryMix, α, β, e, m, sureLottery, uniformThree, Pi.single_apply]
  have hswap2 : lotteryMix β m (e 2) = lotteryMix γ (e 2) m := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [lotteryMix, β, γ]
    ring
  have h3 := (hi.strict _ _ (e 2) β).1 h1
  rw [hmix, hswap2] at h3
  have h4 := (hi.strict _ _ m γ).1 (h 2)
  rw [show lotteryMix γ uniformThree m = m from hmm γ] at h4
  exact strictPart_irrefl _ (hs _ _ _ h3 h4)

/-! ### Theorem 8.2 -/

/-- Theorem 8.2 for a finite family of pairs in which `s i` marks the strict comparisons. -/
theorem lottery_alternative {ι : Type*} [Fintype ι] (p q : ι → Lottery X) (s : ι → Prop) :
    (∃ R, IsExpectedUtility R ∧ (∀ i, ¬ s i → R (p i) (q i)) ∧
      ∀ i, s i → StrictPart R (p i) (q i)) ↔
      ¬ ∃ lam ∈ probSimplex ι, (∃ i, s i ∧ 0 < lam i) ∧
        ∀ x, ∑ i, lam i * (p i).1 x = ∑ i, lam i * (q i).1 x := by
  have key := motzkin_marked (K := ℝ) (fun i x => (p i).1 x - (q i).1 x) s
  have hdot : ∀ (u : X → ℝ) i, (fun x => (p i).1 x - (q i).1 x) ⬝ᵥ u =
      ∑ x, (p i).1 x * u x - ∑ x, (q i).1 x * u x := fun u i => by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib]
  simp only [hdot, sub_nonneg, sub_pos] at key
  have h1 : (∃ R, IsExpectedUtility R ∧ (∀ i, ¬ s i → R (p i) (q i)) ∧
      ∀ i, s i → StrictPart R (p i) (q i)) ↔ ∃ u : X → ℝ,
        (∀ i, ¬ s i → ∑ x, (q i).1 x * u x ≤ ∑ x, (p i).1 x * u x) ∧
          ∀ i, s i → ∑ x, (q i).1 x * u x < ∑ x, (p i).1 x * u x := by
    constructor
    · rintro ⟨R, ⟨u, hu⟩, hw, hs⟩
      exact ⟨u, fun i hi => (hu _ _).1 (hw i hi), fun i hi =>
        not_le.1 ((hu _ _).not.1 (hs i hi).2)⟩
    · rintro ⟨u, hw, hs⟩
      exact ⟨fun p q => ∑ x, q.1 x * u x ≤ ∑ x, p.1 x * u x, ⟨u, fun _ _ => Iff.rfl⟩, hw,
        fun i hi => ⟨(hs i hi).le, not_le.2 (hs i hi)⟩⟩
  rw [h1, key, not_iff_not]
  constructor
  · rintro ⟨η, hη, h0, i, hi, hpos⟩
    have hS : 0 < ∑ j, η j := Finset.sum_pos' (fun j _ => hη j) ⟨i, Finset.mem_univ _, hpos⟩
    refine ⟨fun j => η j / ∑ j, η j, ⟨fun j => div_nonneg (hη j) hS.le, ?_⟩,
      ⟨i, hi, div_pos hpos hS⟩, fun x => ?_⟩
    · rw [← Finset.sum_div, div_self hS.ne']
    · have h2 := h0 x
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h2
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, h2]
  · rintro ⟨lam, hl, ⟨i, hi, hpos⟩, h0⟩
    exact ⟨lam, hl.1, fun x => by simp only [mul_sub, Finset.sum_sub_distrib, h0 x, sub_self],
      i, hi, hpos⟩

/-- **Theorem 8.2** (Chambers-Echenique, p. 115; Fishburn). Let the finite relations `W` (weak) and
`S` (strict) consist of the pairs `(p i, q i)` with `i < K` and with `K ≤ i < L`. Some expected
utility preference `R` has `W p q → R p q` and `S p q → p` strictly preferred to `q`, iff there is
no `lam ∈ Δ(L)` that gives positive weight to the strict pairs and has
`∑ lam i p i = ∑ lam i q i`. -/
theorem theorem_8_2 {K L : ℕ} (p q : Fin L → Lottery X) (W S : Lottery X → Lottery X → Prop)
    (hW : ∀ a b, W a b ↔ ∃ i : Fin L, i.val < K ∧ p i = a ∧ q i = b)
    (hS : ∀ a b, S a b ↔ ∃ i : Fin L, K ≤ i.val ∧ p i = a ∧ q i = b) :
    (∃ R, IsExpectedUtility R ∧ (∀ a b, W a b → R a b) ∧ ∀ a b, S a b → StrictPart R a b) ↔
      ¬ ∃ lam ∈ probSimplex (Fin L), 0 < ∑ i with K ≤ i.val, lam i ∧
        ∑ i, lam i • (p i).1 = ∑ i, lam i • (q i).1 := by
  have key := lottery_alternative p q fun i => K ≤ i.val
  have h1 : (∃ R, IsExpectedUtility R ∧ (∀ a b, W a b → R a b) ∧
      ∀ a b, S a b → StrictPart R a b) ↔
        ∃ R, IsExpectedUtility R ∧ (∀ i : Fin L, ¬ K ≤ i.val → R (p i) (q i)) ∧
        ∀ i : Fin L, K ≤ i.val → StrictPart R (p i) (q i) := by
    refine exists_congr fun R => and_congr_right fun _ => and_congr ⟨fun h i hi => ?_, ?_⟩
      ⟨fun h i hi => ?_, ?_⟩
    · exact h _ _ ((hW _ _).2 ⟨i, not_le.1 hi, rfl, rfl⟩)
    · rintro h a b hab
      obtain ⟨i, hi, rfl, rfl⟩ := (hW a b).1 hab
      exact h i (not_le.2 hi)
    · exact h _ _ ((hS _ _).2 ⟨i, hi, rfl, rfl⟩)
    · rintro h a b hab
      obtain ⟨i, hi, rfl, rfl⟩ := (hS a b).1 hab
      exact h i hi
  rw [h1, key]
  refine not_congr (exists_congr fun lam => and_congr_right fun hl =>
    and_congr ⟨?_, fun h => ?_⟩ ?_)
  · rintro ⟨i, hi, hpos⟩
    exact Finset.sum_pos' (fun j _ => hl.1 j) ⟨i, by simpa using hi, hpos⟩
  · obtain ⟨i, hi, hpos⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
      (by simpa using h)
    exact ⟨i, by simpa using hi, hpos⟩
  · rw [funext_iff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The condition of Theorem 8.2 holds for a dataset with one strict comparison, the first of two
prizes over the second: risk neutrality with utilities `(1, 0)` agrees with it. -/
theorem theorem_8_2_instance : ∃ R : Lottery (Fin 2) → Lottery (Fin 2) → Prop,
    IsExpectedUtility R ∧ Independence R ∧ StrictPart R (sureLottery 0) (sureLottery 1) := by
  have h : IsExpectedUtility fun p q : Lottery (Fin 2) =>
      ∑ x, q.1 x * (![1, 0] : Fin 2 → ℝ) x ≤ ∑ x, p.1 x * (![1, 0] : Fin 2 → ℝ) x :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine ⟨_, h, claim_8_1_independence h, ?_, ?_⟩ <;> simp [sureLottery, Fin.sum_univ_two]

/-- The reduced lottery of a lottery `lam` over lotteries, p. 115. -/
def compoundLottery {ι : Type*} [Fintype ι] (lam : Lottery ι) (p : ι → Lottery X) : Lottery X :=
  ⟨fun x => ∑ i, lam.1 i * (p i).1 x,
    fun x => Finset.sum_nonneg fun i _ => mul_nonneg (lam.2.1 i) ((p i).2.1 x), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (p _).2.2, mul_one, lam.2.2]⟩

/-- **Claim** (p. 115): the weights in Theorem 8.2 are a lottery over lotteries. For an expected
utility preference, if every `p i` in a compound lottery is at least as good as `q i`, and strictly
better for some `i` of positive weight, then the reduced lottery of the `p i` is strictly better
than that of the `q i`; in particular the two cannot be identical. -/
theorem claim_8_1_compound {ι : Type*} [Fintype ι] {R : Lottery X → Lottery X → Prop}
    (hR : IsExpectedUtility R) (lam : Lottery ι) {p q : ι → Lottery X}
    (hw : ∀ i, R (p i) (q i)) {i₀ : ι} (hpos : 0 < lam.1 i₀) (hs : StrictPart R (p i₀) (q i₀)) :
    StrictPart R (compoundLottery lam p) (compoundLottery lam q) ∧
      compoundLottery lam p ≠ compoundLottery lam q := by
  obtain ⟨u, hu⟩ := id hR
  have hred : ∀ r : ι → Lottery X, ∑ x, (compoundLottery lam r).1 x * u x =
      ∑ i, lam.1 i * ∑ x, (r i).1 x * u x := by
    intro r
    simp only [compoundLottery, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hlt : ∑ x, (compoundLottery lam q).1 x * u x < ∑ x, (compoundLottery lam p).1 x * u x := by
    rw [hred, hred]
    exact Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left ((hu _ _).1 (hw i)) (lam.2.1 i))
      ⟨i₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (not_le.1 ((hu _ _).not.1 hs.2)) hpos⟩
  refine ⟨⟨(hu _ _).2 hlt.le, fun h => absurd ((hu _ _).1 h) (not_le.2 hlt)⟩, fun h => ?_⟩
  rw [h] at hlt
  exact hlt.false

/-! ### The Allais paradox -/

/-- A lottery on three prizes, given by its probabilities. -/
def threeLottery (a b c : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1) : Lottery (Fin 3) :=
  ⟨![a, b, c], fun i => by fin_cases i; exacts [h.1, h.2.1, h.2.2.1], by
    simpa [Fin.sum_univ_three] using h.2.2.2⟩

/-- **Claim** (p. 127): the typical choices in the experiment of Allais violate the independence
axiom. The prizes are 0, 1 and 5 million. Preferring 1 million for sure to `(0.01, 0.89, 0.10)` and
`(0.90, 0, 0.10)` to `(0.89, 0.11, 0)` is incompatible with independence, without any other
assumption on the relation. The book does not list the lotteries; these are the usual ones. -/
theorem claim_8_5_allais {R : Lottery (Fin 3) → Lottery (Fin 3) → Prop} (hR : Independence R) :
    ¬ (StrictPart R (threeLottery 0 1 0 (by norm_num))
          (threeLottery (1 / 100) (89 / 100) (10 / 100) (by norm_num)) ∧
        StrictPart R (threeLottery (90 / 100) 0 (10 / 100) (by norm_num))
          (threeLottery (89 / 100) (11 / 100) 0 (by norm_num))) := by
  rintro ⟨h1, h2⟩
  let α : Set.Ioc (0 : ℝ) 1 := ⟨11 / 100, by norm_num, by norm_num⟩
  let g := threeLottery (1 / 11) 0 (10 / 11) (by norm_num)
  let e0 := threeLottery 1 0 0 (by norm_num)
  let e1 := threeLottery 0 1 0 (by norm_num)
  have ha : lotteryMix α e1 e1 = threeLottery 0 1 0 (by norm_num) := by
    refine Subtype.ext (funext fun x => ?_)
    fin_cases x <;> norm_num [lotteryMix, α, e1, threeLottery]
  have hb : lotteryMix α g e1 =
      threeLottery (1 / 100) (89 / 100) (10 / 100) (by norm_num) := by
    refine Subtype.ext (funext fun x => ?_)
    fin_cases x <;> norm_num [lotteryMix, α, g, e1, threeLottery]
  have hc : lotteryMix α e1 e0 = threeLottery (89 / 100) (11 / 100) 0 (by norm_num) := by
    refine Subtype.ext (funext fun x => ?_)
    fin_cases x <;> norm_num [lotteryMix, α, e0, e1, threeLottery]
  have hd : lotteryMix α g e0 = threeLottery (90 / 100) 0 (10 / 100) (by norm_num) := by
    refine Subtype.ext (funext fun x => ?_)
    fin_cases x <;> norm_num [lotteryMix, α, g, e0, threeLottery]
  rw [← ha, ← hb, ← hR.strict] at h1
  rw [← hc, ← hd, ← hR.strict] at h2
  exact h1.2 h2.1

end CE.Uncertainty
