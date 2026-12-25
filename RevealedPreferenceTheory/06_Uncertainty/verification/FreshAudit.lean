import CERationalDemand.WeakRationalization
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Fin
import CEFoundations.LinearAlternative
import CEFoundations.CyclicOrder
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import CEFoundations.IntegerAlternative
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import CEFoundations.UtilityRepresentation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Prod.Lex
import CEAbstractChoice.Definitions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import CEAbstractChoice.StrongRationalization
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# State-contingent consumption: definitions

Chambers and Echenique, *Revealed Preference Theory*, Sections 8.1.3 and 8.2.2 (pp. 116-123):
datasets of state-contingent consumption, expected utility rationalization with a known and with an
unknown probability measure, risk-neutral prices, balanced sequences, and the axioms SAREU and
SARSEU.

A dataset is a dataset of Chapter 3 whose goods are the states and whose bundles are nonnegative.
A utility function `u : ℝ₊ → ℝ` is a function on `ℝ` of which only the values on `[0, ∞)` matter.
A sequence of pairs of observed quantities is a sequence of pairs of indices
`((k, ω), (k', ω'))`, because the axioms count indices and not quantities.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

/-- The set `Δ(X)` of probability distributions over a finite set `X`, p. 114. -/
def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {μ | (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1}

/-- A dataset of state-contingent consumption (Chambers-Echenique, p. 117): bundles in `ℝ₊^Ω`
bought at strictly positive prices. -/
abbrev StateDataset (κ Ω : Type*) := Dataset κ {x : Ω → ℝ | 0 ≤ x}

/-- The utility functions over money of Section 8.1.3, p. 116: strictly increasing and concave
on `ℝ₊`. -/
structure IsRiskAverseUtility (u : ℝ → ℝ) : Prop where
  strictMono : StrictMonoOn u (Set.Ici 0)
  concave : ConcaveOn ℝ (Set.Ici 0) u

/-- Risk neutrality is an instance. -/
theorem isRiskAverseUtility_id : IsRiskAverseUtility fun z => z :=
  ⟨fun _ _ _ _ h => h, concaveOn_id (convex_Ici 0)⟩

variable {κ Ω : Type*}

/-- Expected utility `U(x) = ∑ μ_ω u(x_ω)`, p. 116. -/
def expectedUtility [Fintype Ω] (μ : Ω → ℝ) (u : ℝ → ℝ) (x : Ω → ℝ) : ℝ := ∑ ω, μ ω * u (x ω)

/-- `u` **weakly expected-utility rationalizes** the dataset for the probability measure `μ`
(p. 117). -/
def EURationalizes [Fintype Ω] (μ : Ω → ℝ) (u : ℝ → ℝ) (D : StateDataset κ Ω) : Prop :=
  IsRiskAverseUtility u ∧ D.UtilityRationalizes (expectedUtility μ u)

/-- The dataset is **weakly SEU rationalizable** (p. 122): some probability measure and some
utility function rationalize it. States of probability zero are allowed. -/
def SEURationalizable [Fintype Ω] (D : StateDataset κ Ω) : Prop :=
  ∃ μ ∈ probSimplex Ω, ∃ u, EURationalizes μ u D

/-- **Risk-neutral prices** `ρ_ω^k = p_ω^k / μ_ω`, p. 117. -/
noncomputable def riskNeutral (μ : Ω → ℝ) (D : StateDataset κ Ω) (k : κ) (ω : Ω) : ℝ :=
  D.p k ω / μ ω

/-- A sequence of pairs is **balanced** (p. 118): every observation is as often on the left as on
the right. -/
def Balanced {n : ℕ} (s : Fin n → (κ × Ω) × (κ × Ω)) : Prop :=
  ∀ k, Nat.card {i // (s i).1.1 = k} = Nat.card {i // (s i).2.1 = k}

/-- A sequence of pairs is **doubly balanced** (p. 122): it is balanced, and every state is as often
on the left as on the right. -/
def DoublyBalanced {n : ℕ} (s : Fin n → (κ × Ω) × (κ × Ω)) : Prop :=
  Balanced s ∧ ∀ ω, Nat.card {i // (s i).1.2 = ω} = Nat.card {i // (s i).2.2 = ω}

/-- In every pair consumption is larger on the left, p. 118. -/
def Descending (D : StateDataset κ Ω) {n : ℕ} (s : Fin n → (κ × Ω) × (κ × Ω)) : Prop :=
  ∀ i, D.x (s i).2.1 (s i).2.2 < D.x (s i).1.1 (s i).1.2

/-- The **Strong Axiom of Revealed Objective Expected Utility** (p. 118). -/
def SAREU (μ : Ω → ℝ) (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : Fin n → (κ × Ω) × (κ × Ω)), Balanced s → Descending D s →
    ∏ i, riskNeutral μ D (s i).1.1 (s i).1.2 / riskNeutral μ D (s i).2.1 (s i).2.2 ≤ 1

/-- The **Strong Axiom of Revealed Subjective Expected Utility** (pp. 122-123), for doubly balanced
sequences. The book's text omits this restriction, see `SARSEUPrinted`. -/
def SARSEU (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : Fin n → (κ × Ω) × (κ × Ω)), DoublyBalanced s → Descending D s →
    ∏ i, D.p (s i).1.1 (s i).1.2 / D.p (s i).2.1 (s i).2.2 ≤ 1

/-- SARSEU as printed on pp. 122-123, for all sequences, balanced or not. -/
def SARSEUPrinted (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : Fin n → (κ × Ω) × (κ × Ω)), Descending D s →
    ∏ i, D.p (s i).1.1 (s i).1.2 / D.p (s i).2.1 (s i).2.2 ≤ 1

/-- Two finite sequences in which every value occurs equally often have the same sums. -/
theorem sum_eq_of_card_eq {α : Type*} {n : ℕ} {a b : Fin n → α}
    (h : ∀ k, Nat.card {i // a i = k} = Nat.card {i // b i = k}) (f : α → ℝ) :
    ∑ i, f (a i) = ∑ i, f (b i) := by
  classical
  have hm : Finset.univ.val.map a = Finset.univ.val.map b := by
    ext k
    have key : ∀ c : Fin n → α,
        (Finset.univ.val.map c).count k = Nat.card {i // c i = k} := by
      intro c
      rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_def,
        Finset.filter_val]
      simp only [eq_comm]
    rw [key, key, h k]
  have h2 := congrArg (fun m => (Multiset.map f m).sum) hm
  simp only [Multiset.map_map] at h2
  exact h2

/-- The number of occurrences of a value as a sum of indicators. -/
theorem card_eq_sum_indicator {α : Type*} [DecidableEq α] {n : ℕ} (a : Fin n → α) (k : α) :
    (Nat.card {i // a i = k} : ℝ) = ∑ i, if a i = k then (1 : ℝ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- A product of ratios of positive numbers is at most one iff the sum of the logarithms of the
numerators is at most that of the denominators. -/
theorem prod_div_le_one_iff {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    ∏ i, a i / b i ≤ 1 ↔ ∑ i, Real.log (a i) ≤ ∑ i, Real.log (b i) := by
  rw [← Real.log_nonpos_iff (Finset.prod_nonneg fun i _ => (div_pos (ha i) (hb i)).le),
    Real.log_prod fun i _ => (div_pos (ha i) (hb i)).ne']
  simp only [fun i => Real.log_div (ha i).ne' (hb i).ne', Finset.sum_sub_distrib, sub_nonpos]

/-- Replacing two entries of a vector changes a separable sum in these two places only. -/
theorem sum_two_change [Fintype Ω] {ω ω' : Ω} (hne : ω ≠ ω') (F : Ω → ℝ → ℝ) {x y : Ω → ℝ}
    (h : ∀ i, i ≠ ω → i ≠ ω' → y i = x i) :
    ∑ i, F i (y i) - ∑ i, F i (x i) = (F ω (y ω) - F ω (x ω)) + (F ω' (y ω') - F ω' (x ω')) := by
  rw [← Finset.sum_sub_distrib]
  exact Fintype.sum_eq_add ω ω' hne fun i hi => by rw [h i hi.1 hi.2, sub_self]

/-- A vector with two new entries. -/
theorem exists_two_change {ω ω' : Ω} (hne : ω ≠ ω') (x : Ω → ℝ) (a b : ℝ) :
    ∃ y : Ω → ℝ, y ω = a ∧ y ω' = b ∧ ∀ i, i ≠ ω → i ≠ ω' → y i = x i := by
  classical
  refine ⟨Function.update (Function.update x ω a) ω' b, ?_, ?_, fun i h1 h2 => ?_⟩
  · rw [Function.update_of_ne hne, Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne h2, Function.update_of_ne h1]

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# First-order conditions for expected utility without differentiability

Chambers and Echenique, *Revealed Preference Theory*, proof of Theorem 8.3 (pp. 120-121): the two
steps between a concave rationalizing utility and multipliers with monotone marginal utilities.

The book takes the multipliers from a theorem on concave programs and an element of the
superdifferential of `u` at zero consumption. That superdifferential can be empty, for instance for
`u = √`, so the multipliers are constructed here from the smallest slope of the chords on the left
of each positive quantity (the left derivative), and a zero bundle gets a large multiplier. The
measure may have states of probability zero, which is needed in Section 8.2.2.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

/-- The infimum of the slopes of the chords from the left, that is, the left derivative of a
concave function. -/
noncomputable def firstLeftSlope (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {m | ∃ s, 0 ≤ s ∧ s < t ∧ m = (u t - u s) / (t - s)}

variable {u : ℝ → ℝ}

/-- The chord slopes on the left are bounded below by the increment on the right. -/
theorem first_slope_lower (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    u (t + 1) - u t ≤ (u t - u s) / (t - s) := by
  have h := hu.concave.slope_anti_adjacent (x := s) (y := t) (z := t + 1) hs
    (show (0 : ℝ) ≤ t + 1 by linarith) hst (by linarith)
  simpa using h

/-- The left slope is a lower bound of the chord slopes. -/
theorem firstLeftSlope_le (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    firstLeftSlope u t ≤ (u t - u s) / (t - s) := by
  refine csInf_le ⟨u (t + 1) - u t, ?_⟩ ⟨s, hs, hst, rfl⟩
  rintro _ ⟨s', hs', hst', rfl⟩
  exact first_slope_lower hu hs' hst'

/-- The left slope of a strictly increasing concave function is positive. -/
theorem firstLeftSlope_pos (hu : IsRiskAverseUtility u) {t : ℝ} (ht : 0 < t) :
    0 < firstLeftSlope u t := by
  have h1 : 0 < u (t + 1) - u t :=
    sub_pos.2 (hu.strictMono ht.le (show (0 : ℝ) ≤ t + 1 by linarith) (by linarith))
  refine h1.trans_le (le_csInf ⟨_, 0, le_rfl, ht, rfl⟩ ?_)
  rintro _ ⟨s, hs, hst, rfl⟩
  exact first_slope_lower hu hs hst

/-- A small increase below `t` is worth at least the left slope at `t`. -/
theorem firstLeftSlope_gain (hu : IsRiskAverseUtility u) {s h t : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hst : s + h ≤ t) : h * firstLeftSlope u t ≤ u (s + h) - u s := by
  have key : firstLeftSlope u t ≤ (u (s + h) - u s) / (s + h - s) := by
    rcases hst.eq_or_lt with rfl | hlt
    · exact firstLeftSlope_le hu hs (by linarith)
    · exact (firstLeftSlope_le hu (by linarith) hlt).trans
        (hu.concave.slope_anti_adjacent (x := s) (y := s + h) (z := t) hs
          (show (0 : ℝ) ≤ t by linarith) (by linarith) hlt)
  rw [add_sub_cancel_left, le_div_iff₀ hh] at key
  linarith

/-- The left slope is antitone. -/
theorem firstLeftSlope_anti (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    firstLeftSlope u t ≤ firstLeftSlope u s := by
  refine le_csInf ⟨_, 0, le_rfl, hs, rfl⟩ ?_
  rintro _ ⟨r, hr, hrs, rfl⟩
  have h := firstLeftSlope_gain hu (s := r) (h := s - r) (t := t) hr (by linarith) (by linarith)
  rw [le_div_iff₀ (by linarith)]
  rw [add_sub_cancel] at h
  linarith

/-- A small decrease at `t` costs no more than any slope above the left slope. -/
theorem firstLeftSlope_loss (hu : IsRiskAverseUtility u) {t c : ℝ} (ht : 0 < t)
    (hc : firstLeftSlope u t < c) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ t ∧ ∀ h, 0 < h → h ≤ h₀ → u t - u (t - h) ≤ c * h := by
  have hne : {m | ∃ s, 0 ≤ s ∧ s < t ∧ m = (u t - u s) / (t - s)}.Nonempty :=
    ⟨_, 0, le_rfl, ht, rfl⟩
  obtain ⟨_, ⟨s, hs, hst, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hne hc
  have h0 : 0 < t - s := by linarith
  refine ⟨t - s, h0, by linarith, fun h hh hle => ?_⟩
  have h1 := hu.concave.2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht.le)
    (show 0 ≤ h / (t - s) by positivity) (show 0 ≤ 1 - h / (t - s) from by
      rw [sub_nonneg, div_le_one h0]; exact hle) (by ring)
  have h2 : (h / (t - s)) • s + (1 - h / (t - s)) • t = t - h := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [h2] at h1
  simp only [smul_eq_mul] at h1
  have h3 : h * ((u t - u s) / (t - s)) ≤ h * c := mul_le_mul_of_nonneg_left hm.le hh.le
  have h4 : h * ((u t - u s) / (t - s)) = u t - (h / (t - s) * u s + (1 - h / (t - s)) * u t) := by
    field_simp
    ring
  linarith

variable {κ Ω : Type*} [Fintype Ω] {D : StateDataset κ Ω} {μ : Ω → ℝ}

/-- The exchange argument at an optimum: moving expenditure from a state with positive consumption
to another state is not profitable. -/
theorem first_exchange (hμ : ∀ ω, 0 ≤ μ ω) (h : EURationalizes μ u D) {k : κ} {ω ω' : Ω}
    (hx : 0 < D.x k ω) {t : ℝ} (ht : D.x k ω' < t) :
    μ ω' * firstLeftSlope u t * D.p k ω ≤ μ ω * firstLeftSlope u (D.x k ω) * D.p k ω' := by
  have hu := h.1
  have hp := D.price_pos k
  have hx0 : ∀ i, 0 ≤ D.x k i := D.mem k
  rcases eq_or_ne ω ω' with rfl | hne
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (firstLeftSlope_anti hu hx ht.le) (hμ ω)) (hp ω).le
  have key : ∀ c, firstLeftSlope u (D.x k ω) < c →
      μ ω' * firstLeftSlope u t * D.p k ω ≤ μ ω * c * D.p k ω' := by
    intro c hc
    obtain ⟨h₀, h0, h0t, hloss⟩ := firstLeftSlope_loss hu hx hc
    obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m, 0 < m ∧ m ≤ h₀ * D.p k ω ∧
        m ≤ (t - D.x k ω') * D.p k ω' :=
      ⟨min (h₀ * D.p k ω) ((t - D.x k ω') * D.p k ω'),
        lt_min (mul_pos h0 (hp ω)) (mul_pos (sub_pos.2 ht) (hp ω')), min_le_left _ _,
        min_le_right _ _⟩
    have ha : 0 < m / D.p k ω := div_pos hm0 (hp ω)
    have hb : 0 < m / D.p k ω' := div_pos hm0 (hp ω')
    have ha' : m / D.p k ω ≤ h₀ := (div_le_iff₀ (hp ω)).2 hm1
    have hb' : m / D.p k ω' ≤ t - D.x k ω' := (div_le_iff₀ (hp ω')).2 hm2
    obtain ⟨y, hy1, hy2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω - m / D.p k ω)
      (D.x k ω' + m / D.p k ω')
    have hy0 : (0 : Ω → ℝ) ≤ y := by
      intro i
      by_cases h1 : i = ω
      · subst h1
        rw [hy1]
        exact sub_nonneg.2 (ha'.trans h0t)
      · by_cases h2 : i = ω'
        · subst h2
          rw [hy2]
          exact add_nonneg (hx0 i) hb.le
        · rw [hy i h1 h2]
          exact hx0 i
    have hcost := sum_two_change hne (fun i z => D.p k i * z) hy
    have hutil := sum_two_change hne (fun i z => μ i * u z) hy
    simp only [hy1, hy2] at hcost hutil
    have hc0 : D.p k ω * (D.x k ω - m / D.p k ω) - D.p k ω * D.x k ω +
        (D.p k ω' * (D.x k ω' + m / D.p k ω') - D.p k ω' * D.x k ω') = 0 := by
      have := (hp ω).ne'
      have := (hp ω').ne'
      field_simp
      ring
    rw [hc0] at hcost
    have hopt : expectedUtility μ u y ≤ expectedUtility μ u (D.x k) :=
      h.2 k y hy0 (sub_nonpos.1 hcost.le)
    unfold expectedUtility at hopt
    have h1 := hloss _ ha ha'
    have h2 := firstLeftSlope_gain hu (hx0 ω') hb (t := t) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (hμ ω)
    have h4 := mul_le_mul_of_nonneg_left h2 (hμ ω')
    have h5 : μ ω' * (m / D.p k ω' * firstLeftSlope u t) ≤ μ ω * (c * (m / D.p k ω)) := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5
      (div_pos (mul_pos (hp ω) (hp ω')) hm0).le
    have h7 := (hp ω).ne'
    have h8 := (hp ω').ne'
    have h9 := hm0.ne'
    calc μ ω' * firstLeftSlope u t * D.p k ω
        = D.p k ω * D.p k ω' / m * (μ ω' * (m / D.p k ω' * firstLeftSlope u t)) := by
          field_simp
      _ ≤ _ := h6
      _ = μ ω * c * D.p k ω' := by field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hq : 0 < μ ω * D.p k ω' + 1 := by
    have := mul_nonneg (hμ ω) (hp ω').le
    linarith
  have h1 := key (firstLeftSlope u (D.x k ω) + ε / (μ ω * D.p k ω' + 1))
    (lt_add_of_pos_right _ (div_pos hε hq))
  have h2 : ε / (μ ω * D.p k ω' + 1) * (μ ω * D.p k ω') ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith
  nlinarith

/-- At an optimum a state of probability zero gets no consumption. -/
theorem first_null_state (hμ : μ ∈ probSimplex Ω) (h : EURationalizes μ u D) {k : κ} {ω : Ω}
    (hx : 0 < D.x k ω) : 0 < μ ω := by
  refine (hμ.1 ω).lt_of_ne fun h0 => ?_
  obtain ⟨ω', -, hω'⟩ : ∃ ω' ∈ Finset.univ, 0 < μ ω' :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by rw [hμ.2]; simp)
  have h1 := first_exchange hμ.1 h hx (ω' := ω') (t := D.x k ω' + 1) (by linarith)
  have h2 : (0 : ℝ) < D.x k ω' + 1 := by
    have : (0 : ℝ) ≤ D.x k ω' := D.mem k ω'
    linarith
  rw [← h0, zero_mul, zero_mul] at h1
  exact absurd h1 (not_le.2 (mul_pos (mul_pos hω' (firstLeftSlope_pos h.1 h2)) (D.price_pos k ω)))

/-- (I) implies (II) in Theorems 8.3 and 8.6 (p. 120), in a form that allows states of probability
zero: there are positive multipliers such that `lam k * p k ω / μ ω` is monotone in the observed
quantities. -/
theorem first_multipliers [Finite κ] (hμ : μ ∈ probSimplex Ω) (h : EURationalizes μ u D) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧ ∀ k ω k' ω', D.x k' ω' < D.x k ω →
      lam k * D.p k ω * μ ω' ≤ lam k' * D.p k' ω' * μ ω := by
  classical
  have hu := h.1
  have key : ∀ k, ∃ l : ℝ, 0 < l ∧
      (∀ ω, 0 < D.x k ω → l * D.p k ω ≤ μ ω * firstLeftSlope u (D.x k ω)) ∧
      ∀ k' ω ω', D.x k ω' < D.x k' ω → μ ω' * firstLeftSlope u (D.x k' ω) ≤ l * D.p k ω' := by
    intro k
    have hp := D.price_pos k
    by_cases hz : ∃ ω, 0 < D.x k ω
    · obtain ⟨ω₀, h0, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun ω => 0 < D.x k ω)
        (fun ω => μ ω * firstLeftSlope u (D.x k ω) / D.p k ω)
        (hz.imp fun ω hω => by simpa using hω)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 hmin
      refine ⟨_, div_pos (mul_pos (first_null_state hμ h h0) (firstLeftSlope_pos hu h0)) (hp ω₀),
        fun ω hω => (le_div_iff₀ (hp ω)).1 (hmin ω hω), fun k' ω ω' hlt => ?_⟩
      have h1 := first_exchange hμ.1 h h0 hlt
      rwa [div_mul_eq_mul_div, le_div_iff₀ (hp ω₀)]
    · push Not at hz
      obtain ⟨M, hM⟩ := (Set.finite_range fun q : κ × Ω × Ω =>
        μ q.2.2 * firstLeftSlope u (D.x q.1 q.2.1) / D.p k q.2.2).bddAbove
      refine ⟨max M 1, lt_max_of_lt_right one_pos, fun ω hω => absurd hω (not_lt.2 (hz ω)),
        fun k' ω ω' _ => ?_⟩
      exact (div_le_iff₀ (hp ω')).1 ((hM ⟨(k', ω, ω'), rfl⟩).trans (le_max_left _ _))
  choose lam hpos h1 h2 using key
  refine ⟨lam, hpos, fun k ω k' ω' hlt => ?_⟩
  have h0 : 0 < D.x k ω := lt_of_le_of_lt (D.mem k' ω') hlt
  have h3 := mul_le_mul_of_nonneg_right (h1 k ω h0) (hμ.1 ω')
  have h4 := mul_le_mul_of_nonneg_left (h2 k' k ω ω' hlt) (hμ.1 ω)
  calc _ ≤ _ := h3
    _ = μ ω * (μ ω' * firstLeftSlope u (D.x k ω)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- The construction of the utility function on pp. 120-121: positive marginal utilities `v` that
decrease in the quantities `x` are supergradients of a strictly increasing concave function. -/
theorem first_utility {ι : Type*} [Finite ι] {x v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hm : ∀ i j, x j < x i → v i ≤ v j) :
    ∃ u : ℝ → ℝ, IsRiskAverseUtility u ∧ ∀ i y, u y ≤ u (x i) + v i * (y - x i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨_, isRiskAverseUtility_id, fun i => hι.elim i⟩
  let ρ : (Unit → ℝ) → Set (Unit → ℝ) := fun z => {w | ∃ i, z = (fun _ => x i) ∧ w = fun _ => v i}
  have hcyc : CyclicallyMonotone Set.univ ρ := by
    rw [claim_1_4_one_dimension]
    rintro _ - _ - _ ⟨i, rfl, rfl⟩ _ ⟨j, rfl, rfl⟩
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · nlinarith [hm j i h]
    · rw [h]
      simp
    · nlinarith [hm i j h]
  have hfin : (⋃ z ∈ Set.univ, ρ z).Finite := by
    refine (Set.finite_range fun i => (fun _ : Unit => v i)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨z, -, i, -, rfl⟩ := hw
    exact ⟨i, rfl⟩
  have hfin2 : {z ∈ (Set.univ : Set (Unit → ℝ)) | (ρ z).Nonempty}.Finite := by
    refine (Set.finite_range fun i => (fun _ : Unit => x i)).subset ?_
    rintro z ⟨-, w, i, rfl, -⟩
    exact ⟨i, rfl⟩
  obtain ⟨i₀⟩ := id hι
  have hne : (⋃ z ∈ Set.univ, ρ z).Nonempty :=
    ⟨fun _ => v i₀, Set.mem_biUnion (Set.mem_univ fun _ => x i₀) ⟨i₀, rfl, rfl⟩⟩
  obtain ⟨U, hUc, hU⟩ := ((corollary_1_10 Set.univ_nonempty convex_univ
    (Or.inr ⟨hfin2, hne, hfin⟩)).out 1 3).1 hcyc
  have hsup : ∀ i (y : ℝ), U (fun _ => y) ≤ U (fun _ => x i) + v i * (y - x i) := by
    intro i y
    have := (hU (fun _ => y) (Set.mem_univ _)).1
      ⟨fun _ => x i, Set.mem_univ _, fun _ => v i, ⟨i, rfl, rfl⟩, rfl⟩
    simpa [dotProduct] using this
  obtain ⟨m, hm⟩ := Finite.exists_min v
  refine ⟨fun y => U fun _ => y, ⟨fun a _ b _ hab => ?_, convex_Ici 0, ?_⟩, hsup⟩
  · have h1 : U (fun _ => a) + v m * (b - a) ≤ U (fun _ => b) := by
      refine (hU (fun _ => b) (Set.mem_univ _)).2 ?_
      rintro _ ⟨_, -, _, ⟨i, rfl, rfl⟩, rfl⟩
      have h2 := hsup i a
      have h3 : v m * (b - a) ≤ v i * (b - a) :=
        mul_le_mul_of_nonneg_right (hm i) (sub_nonneg.2 hab.le)
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
      linarith
    have h2 := mul_pos (hv m) (sub_pos.2 hab)
    change U (fun _ => a) < U fun _ => b
    linarith
  · intro a _ b _ s t hs ht hst
    exact hUc.2 (Set.mem_univ fun _ => a) (Set.mem_univ fun _ => b) hs ht hst

/-- The sufficiency of the first-order conditions, p. 121: if `μ ω * v k ω = lam k * p k ω` for
supergradients `v k ω` of `u` at the observed quantities, then the dataset is rationalized. -/
theorem first_sufficient {lam : κ → ℝ} {v : κ → Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hl : ∀ k, 0 ≤ lam k) (hv : ∀ k ω, μ ω * v k ω = lam k * D.p k ω)
    (hu : IsRiskAverseUtility u)
    (hs : ∀ k ω y, 0 ≤ y → u y ≤ u (D.x k ω) + v k ω * (y - D.x k ω)) :
    EURationalizes μ u D := by
  refine ⟨hu, fun k y hy hp => ?_⟩
  have h1 : expectedUtility μ u y ≤
      ∑ ω, (μ ω * u (D.x k ω) + lam k * (D.p k ω * y ω - D.p k ω * D.x k ω)) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hs k ω (y ω) (hy ω)) (hμ ω)
    have h3 := hv k ω
    calc _ ≤ _ := h2
      _ = μ ω * u (D.x k ω) + μ ω * v k ω * (y ω - D.x k ω) := by ring
      _ = _ := by rw [h3]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h1
  have h4 : lam k * (D.p k ⬝ᵥ y - D.p k ⬝ᵥ D.x k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hl k) (sub_nonpos.2 hp)
  unfold dotProduct at h4
  unfold expectedUtility at h1 ⊢
  linarith

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expected utility with a known probability measure

Chambers and Echenique, *Revealed Preference Theory*, Section 8.1.3 (pp. 116-121): Theorem 8.3, the
equivalence of expected utility rationalization, multipliers with monotone marginal utilities, and
the axiom SAREU; Remark 8.4, the version with Afriat inequalities; SAREU as an axiom on cycles; and
the construction of the multipliers in the proof.

The proof in the book puts `λ^l = 1` for every observation that reaches the largest quantity `y_n`.
That choice does not solve the system in general (`claim_8_1_multipliers_printed_false`). The
construction works when `λ^l` is the largest product of the bounds `η` over all walks that end at
`l`, from any starting point and including the walk of length zero (`claim_8_1_multipliers`).
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*}

/-- The numbers of Theorem 8.3 (II), p. 118: positive multipliers `lam` and marginal utilities `v`
with `μ ω * v k ω = lam k * p k ω`, where marginal utility is monotone in consumption. -/
def ExpectedMultipliers (μ : Ω → ℝ) (D : StateDataset κ Ω) (lam : κ → ℝ) (v : κ → Ω → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧ (∀ k ω, 0 < v k ω) ∧ (∀ k ω, μ ω * v k ω = lam k * D.p k ω) ∧
    ∀ k ω k' ω', D.x k' ω' < D.x k ω → v k ω ≤ v k' ω'

/-- The Afriat inequalities of Remark 8.4 (p. 118) and of Theorem 8.6 (II) (p. 123). -/
def StateAfriat (μ : Ω → ℝ) (D : StateDataset κ Ω) (lam : κ → ℝ) (U : κ → Ω → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧ ∀ k l ω ω',
    U k ω' ≤ U l ω + lam l * (D.p l ω / μ ω) * (D.x k ω' - D.x l ω)

/-- SAREU written for cycles of observations (p. 118): in a cycle `s 0, …, s n = s 0` with
`x^{s i}_{a i} > x^{s (i+1)}_{b i}` the product of relative risk-neutral prices is at most one. -/
def SAREUCycles (μ : Ω → ℝ) (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : ℕ → κ) (a b : ℕ → Ω), s n = s 0 →
    (∀ i < n, D.x (s (i + 1)) (b i) < D.x (s i) (a i)) →
    ∏ i ∈ Finset.range n, riskNeutral μ D (s i) (a i) / riskNeutral μ D (s (i + 1)) (b i) ≤ 1

/-- The bounds `η(k, l)` in the proof of Theorem 8.3, p. 119: the largest ratio of risk-neutral
prices over the pairs of states with `x^k_ω > x^l_ω'`, and zero if there is none. -/
noncomputable def ratioBound (μ : Ω → ℝ) (D : StateDataset κ Ω) (k l : κ) : ℝ :=
  sSup {r | ∃ ω ω', D.x l ω' < D.x k ω ∧ r = riskNeutral μ D k ω / riskNeutral μ D l ω'}

/-- The product `η(s 0, s 1) ⋯ η(s (n-1), s n)` along a walk. -/
noncomputable def walkValue (μ : Ω → ℝ) (D : StateDataset κ Ω) (s : ℕ → κ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ratioBound μ D (s i) (s (i + 1))

variable {D : StateDataset κ Ω} {μ : Ω → ℝ}

/-- Risk-neutral prices are positive. -/
theorem riskNeutral_pos (hpos : ∀ ω, 0 < μ ω) (k : κ) (ω : Ω) : 0 < riskNeutral μ D k ω :=
  div_pos (D.price_pos k ω) (hpos ω)

/-- (II) implies (III) in Theorem 8.3, p. 120. -/
theorem ExpectedMultipliers.sareu (hpos : ∀ ω, 0 < μ ω) {lam : κ → ℝ} {v : κ → Ω → ℝ}
    (h : ExpectedMultipliers μ D lam v) : SAREU μ D := by
  obtain ⟨hl, hv, he, hm⟩ := h
  intro n s hb hd
  rw [prod_div_le_one_iff (fun i => riskNeutral_pos hpos _ _) fun i => riskNeutral_pos hpos _ _]
  have hlog : ∀ k ω, Real.log (riskNeutral μ D k ω) = Real.log (v k ω) - Real.log (lam k) := by
    intro k ω
    have h1 : riskNeutral μ D k ω = v k ω / lam k := by
      have := (hpos ω).ne'
      have := (hl k).ne'
      unfold riskNeutral
      field_simp
      linarith [he k ω]
    rw [h1, Real.log_div (hv k ω).ne' (hl k).ne']
  simp only [hlog, Finset.sum_sub_distrib]
  rw [sum_eq_of_card_eq hb fun k => Real.log (lam k)]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ =>
    Real.log_le_log (hv _ _) (hm _ _ _ _ (hd i))) _

/-- A cycle of observations gives a balanced sequence, so SAREU rules out the cycles, p. 118. -/
theorem SAREU.cycles (h : SAREU μ D) : SAREUCycles μ D := by
  classical
  intro n s a b hs hd
  have h1 := h n (fun i => ((s i, a i), (s (i + 1), b i))) (fun k => ?_) fun i => hd i i.2
  · rwa [Fin.prod_univ_eq_prod_range (fun i => riskNeutral μ D (s i) (a i) /
      riskNeutral μ D (s (i + 1)) (b i)) n] at h1
  · have h2 : (Nat.card {i : Fin n // s i = k} : ℝ) = Nat.card {i : Fin n // s (i + 1) = k} := by
      rw [card_eq_sum_indicator, card_eq_sum_indicator,
        Fin.sum_univ_eq_sum_range (fun i => if s i = k then (1 : ℝ) else 0) n,
        Fin.sum_univ_eq_sum_range (fun i => if s (i + 1) = k then (1 : ℝ) else 0) n]
      have h3 := Finset.sum_range_succ (fun i => if s i = k then (1 : ℝ) else 0) n
      have h4 := Finset.sum_range_succ' (fun i => if s i = k then (1 : ℝ) else 0) n
      rw [hs] at h3
      linarith
    exact_mod_cast h2

/-- The bounds `η` are nonnegative. -/
theorem ratioBound_nonneg (hpos : ∀ ω, 0 < μ ω) (k l : κ) : 0 ≤ ratioBound μ D k l := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ω, ω', -, rfl⟩
  exact (div_pos (riskNeutral_pos hpos _ _) (riskNeutral_pos hpos _ _)).le

/-- The set of ratios in the definition of `η` is finite. -/
theorem ratioBound_finite [Finite Ω] (μ : Ω → ℝ) (D : StateDataset κ Ω) (k l : κ) :
    {r | ∃ ω ω', D.x l ω' < D.x k ω ∧
      r = riskNeutral μ D k ω / riskNeutral μ D l ω'}.Finite := by
  refine (Set.finite_range fun q : Ω × Ω =>
    riskNeutral μ D k q.1 / riskNeutral μ D l q.2).subset ?_
  rintro _ ⟨ω, ω', -, rfl⟩
  exact ⟨(ω, ω'), rfl⟩

/-- `η(k, l)` bounds the ratios. -/
theorem le_ratioBound [Finite Ω] {k l : κ} {ω ω' : Ω} (h : D.x l ω' < D.x k ω) :
    riskNeutral μ D k ω / riskNeutral μ D l ω' ≤ ratioBound μ D k l :=
  le_csSup (ratioBound_finite μ D k l).bddAbove ⟨ω, ω', h, rfl⟩

/-- A nonzero `η(k, l)` is one of the ratios. -/
theorem ratioBound_attained [Finite Ω] {k l : κ} (h : ratioBound μ D k l ≠ 0) :
    ∃ ω ω', D.x l ω' < D.x k ω ∧
      ratioBound μ D k l = riskNeutral μ D k ω / riskNeutral μ D l ω' := by
  refine Set.Nonempty.csSup_mem ?_ (ratioBound_finite μ D k l)
  by_contra hne
  refine h ?_
  unfold ratioBound
  rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

/-- **Claim** (p. 119): SAREU implies `η(k₁, k₂) η(k₂, k₃) ⋯ η(k_m, k₁) ≤ 1`. -/
theorem claim_8_1_eta_cycle [Finite Ω] (h : SAREUCycles μ D) {n : ℕ} {s : ℕ → κ}
    (hs : s n = s 0) : walkValue μ D s n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [walkValue]
  by_cases h0 : ∃ i ∈ Finset.range n, ratioBound μ D (s i) (s (i + 1)) = 0
  · obtain ⟨i, hi, h0⟩ := h0
    exact (Finset.prod_eq_zero hi h0).le.trans zero_le_one
  · push Not at h0
    have key : ∀ i, ∃ q : Ω × Ω, i < n → D.x (s (i + 1)) q.2 < D.x (s i) q.1 ∧
        ratioBound μ D (s i) (s (i + 1)) =
          riskNeutral μ D (s i) q.1 / riskNeutral μ D (s (i + 1)) q.2 := by
      intro i
      by_cases hi : i < n
      · obtain ⟨ω, ω', h1, h2⟩ := ratioBound_attained (h0 i (Finset.mem_range.2 hi))
        exact ⟨(ω, ω'), fun _ => ⟨h1, h2⟩⟩
      · obtain ⟨ω, ω', -⟩ := ratioBound_attained (h0 0 (Finset.mem_range.2 hn))
        exact ⟨(ω, ω'), fun h => absurd h hi⟩
    choose q hq using key
    refine le_of_eq_of_le (Finset.prod_congr rfl fun i hi => (hq i (Finset.mem_range.1 hi)).2)
      (h n s (fun i => (q i).1) (fun i => (q i).2) hs fun i hi => (hq i hi).1)

/-- **Equation (8.3)** (p. 119): deleting a cycle from a walk does not decrease the product. -/
theorem claim_8_1_cycle_deletion [Finite Ω] (hpos : ∀ ω, 0 < μ ω) (h : SAREUCycles μ D)
    {s : ℕ → κ} {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hs : s i = s j) :
    walkValue μ D s m ≤ walkValue μ D s i *
      ∏ t ∈ Finset.Ico j m, ratioBound μ D (s t) (s (t + 1)) := by
  have hnn : ∀ t, 0 ≤ ratioBound μ D (s t) (s (t + 1)) := fun t => ratioBound_nonneg hpos _ _
  have h1 : ∏ t ∈ Finset.Ico i j, ratioBound μ D (s t) (s (t + 1)) ≤ 1 := by
    have h2 := claim_8_1_eta_cycle h (n := j - i) (s := fun t => s (i + t)) (by
      simp only [Nat.add_sub_cancel' hij, Nat.add_zero, hs])
    rwa [Finset.prod_Ico_eq_prod_range]
  unfold walkValue
  rw [← Finset.prod_range_mul_prod_Ico _ (hij.trans hjm), ← Finset.prod_Ico_consecutive _ hij hjm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun t _ => hnn t)
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun t _ => hnn t) h1

/-- Every walk is dominated by a walk with the same end and fewer steps than observations: the
reduction to finitely many sequences on p. 119. -/
theorem walkValue_short [Finite Ω] [Fintype κ] (hpos : ∀ ω, 0 < μ ω) (h : SAREUCycles μ D) :
    ∀ (n : ℕ) (s : ℕ → κ), ∃ (n' : ℕ) (s' : ℕ → κ), n' < Fintype.card κ ∧ s' n' = s n ∧
      walkValue μ D s n ≤ walkValue μ D s' n' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s
  by_cases hn : n < Fintype.card κ
  · exact ⟨n, s, hn, rfl, le_rfl⟩
  · obtain ⟨a, b, hab, hsab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => s i) (by simpa using by omega)
    obtain ⟨i, j, hij, hjn, hs⟩ : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ s i = s j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h1
      · exact ⟨a, b, h1, Nat.lt_succ_iff.1 b.2, hsab⟩
      · exact ⟨b, a, h1, Nat.lt_succ_iff.1 a.2, hsab.symm⟩
    let s₁ : ℕ → κ := fun t => if t ≤ i then s t else s (t + (j - i))
    obtain ⟨n', s', h1, h2, h3⟩ := ih (n - (j - i)) (by omega) s₁
    have hs₁ : ∀ t, i ≤ t → s₁ t = s (t + (j - i)) := by
      intro t ht
      rcases ht.eq_or_lt with rfl | hlt
      · simp only [s₁, le_refl, ↓reduceIte, Nat.add_sub_cancel' hij.le, hs]
      · simp only [s₁, not_le.2 hlt, ↓reduceIte]
    refine ⟨n', s', h1, ?_, ?_⟩
    · rw [h2, hs₁ _ (by omega)]
      congr 1
      omega
    · refine (claim_8_1_cycle_deletion hpos h hij.le hjn hs).trans (le_of_eq_of_le ?_ h3)
      unfold walkValue
      rw [← Finset.prod_range_mul_prod_Ico _ (show i ≤ n - (j - i) by omega)]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.1 ht
        simp only [s₁, ht'.le, Nat.succ_le_of_lt ht', ↓reduceIte]
      · rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
        refine Finset.prod_congr (by congr 1; omega) fun t _ => ?_
        rw [hs₁ _ (by omega), hs₁ _ (by omega)]
        congr 2 <;> omega

/-- The largest product over the walks that end at `l` exists, p. 119. -/
theorem exists_max_walk [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) (h : SAREUCycles μ D)
    (l : κ) : ∃ r, IsGreatest {r | ∃ (n : ℕ) (s : ℕ → κ), s n = l ∧ r = walkValue μ D s n} r := by
  classical
  cases nonempty_fintype κ
  let N := Fintype.card κ
  let e : (Fin (N + 1) → κ) → ℕ → κ := fun f t => f (Fin.ofNat (N + 1) t)
  obtain ⟨⟨n, f⟩, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun q : Fin (N + 1) × (Fin (N + 1) → κ) => e q.2 q.1 = l)
    (fun q => walkValue μ D (e q.2) q.1) ⟨(0, fun _ => l), by simp [e]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  refine ⟨walkValue μ D (e f) n, ⟨n, e f, h1, rfl⟩, ?_⟩
  rintro _ ⟨m, s, hs, rfl⟩
  obtain ⟨n', s', h3, h4, h5⟩ := walkValue_short hpos h m s
  have h6 : ∀ t ≤ N, e (fun i => s' i) t = s' t := by
    intro t ht
    simp only [e, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]
  have h7 := h2 (⟨n', Nat.lt_succ_of_lt h3⟩, fun i => s' i) (by
    rw [h6 _ h3.le, h4, hs])
  refine h5.trans (le_of_eq_of_le (Finset.prod_congr rfl fun t ht => ?_) h7)
  have ht' := Finset.mem_range.1 ht
  rw [h6 t (by omega), h6 (t + 1) (by omega)]

/-- **The construction in the proof of Theorem 8.3, corrected** (p. 119). Let `lam l` be the largest
product `η(k₁, k₂) ⋯ η(k_m, l)` over all sequences of observations that end at `l`, the empty
product included. Then `lam` and `v = lam ρ` solve the system (8.1)-(8.2). -/
theorem claim_8_1_multipliers [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω)
    (h : SAREUCycles μ D) :
    ∃ lam : κ → ℝ, (∀ l, IsGreatest
        {r | ∃ (n : ℕ) (s : ℕ → κ), s n = l ∧ r = walkValue μ D s n} (lam l)) ∧
      ExpectedMultipliers μ D lam fun k ω => lam k * riskNeutral μ D k ω := by
  choose lam hlam using fun l => exists_max_walk hpos h (D := D) l
  have hone : ∀ l, 1 ≤ lam l := fun l => (hlam l).2 ⟨0, fun _ => l, rfl, by simp [walkValue]⟩
  have hl : ∀ l, 0 < lam l := fun l => one_pos.trans_le (hone l)
  have hstep : ∀ k l, lam k * ratioBound μ D k l ≤ lam l := by
    intro k l
    obtain ⟨n, s, hs, hr⟩ := (hlam k).1
    refine (hlam l).2 ⟨n + 1, fun t => if t ≤ n then s t else l, by simp, ?_⟩
    unfold walkValue
    rw [Finset.prod_range_succ, hr, walkValue]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      simp only [ht'.le, Nat.succ_le_of_lt ht', ↓reduceIte]
    · simp [hs]
  refine ⟨lam, hlam, hl, fun k ω => mul_pos (hl k) (riskNeutral_pos hpos k ω), fun k ω => ?_,
    fun k ω k' ω' hlt => ?_⟩
  · have := (hpos ω).ne'
    unfold riskNeutral
    field_simp
  · have h1 := (mul_le_mul_of_nonneg_left (le_ratioBound (μ := μ) hlt) (hl k).le).trans
      (hstep k k')
    rwa [mul_div_assoc', div_le_iff₀ (riskNeutral_pos hpos _ _)] at h1

/-- The equivalence of (I) and (II) in Theorem 8.3, pp. 120-121. -/
theorem eu_iff_multipliers [Fintype Ω] [Finite κ] (hμ : μ ∈ probSimplex Ω)
    (hpos : ∀ ω, 0 < μ ω) :
    (∃ u, EURationalizes μ u D) ↔ ∃ lam v, ExpectedMultipliers μ D lam v := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨lam, hl, hm⟩ := first_multipliers hμ hu
    refine ⟨lam, fun k ω => lam k * D.p k ω / μ ω, hl,
      fun k ω => div_pos (mul_pos (hl k) (D.price_pos k ω)) (hpos ω),
      fun k ω => mul_div_cancel₀ _ (hpos ω).ne', fun k ω k' ω' hlt => ?_⟩
    rw [div_le_div_iff₀ (hpos ω) (hpos ω')]
    exact hm k ω k' ω' hlt
  · rintro ⟨lam, v, hl, hv, he, hm⟩
    obtain ⟨u, hu, hs⟩ := first_utility (ι := κ × Ω) (x := fun q => D.x q.1 q.2)
      (v := fun q => v q.1 q.2) (fun q => hv _ _) fun q r => hm _ _ _ _
    exact ⟨u, first_sufficient (fun ω => (hpos ω).le) (fun k => (hl k).le) he hu
      fun k ω y _ => hs (k, ω) y⟩

/-- **Theorem 8.3** (Chambers-Echenique, p. 118; Kubler, Selden and Wei). For a known probability
measure with full support the following are equivalent: (I) the dataset is weakly expected-utility
rationalizable; (II) there are `lam k > 0` and `v k ω > 0` with `μ ω * v k ω = lam k * p k ω` such
that `x k ω > x k' ω'` implies `v k ω ≤ v k' ω'`; (III) the dataset satisfies SAREU. -/
theorem theorem_8_3 [Fintype Ω] [Finite κ] (hμ : μ ∈ probSimplex Ω) (hpos : ∀ ω, 0 < μ ω) :
    [∃ u, EURationalizes μ u D, ∃ lam v, ExpectedMultipliers μ D lam v, SAREU μ D].TFAE := by
  tfae_have 1 ↔ 2 := eu_iff_multipliers hμ hpos
  tfae_have 2 → 3 := fun ⟨_, _, h⟩ => h.sareu hpos
  tfae_have 3 → 2 := fun h =>
    let ⟨lam, _, h'⟩ := claim_8_1_multipliers hpos h.cycles
    ⟨lam, _, h'⟩
  tfae_finish

/-- **Claim** (p. 118): SAREU can be written so that it rules out certain cycles. -/
theorem claim_8_1_sareu_iff_cycles [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) :
    SAREU μ D ↔ SAREUCycles μ D :=
  ⟨SAREU.cycles, fun h =>
    let ⟨_, _, h'⟩ := claim_8_1_multipliers hpos h
    h'.sareu hpos⟩

/-- **Remark 8.4** (Chambers-Echenique, p. 118): for given multipliers, marginal utilities as in
Theorem 8.3 (II) exist iff there are numbers `U k ω` that satisfy the Afriat inequalities. -/
theorem remark_8_4_multipliers [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) (lam : κ → ℝ) :
    (∃ v, ExpectedMultipliers μ D lam v) ↔ ∃ U, StateAfriat μ D lam U := by
  constructor
  · rintro ⟨v, hl, hv, he, hm⟩
    obtain ⟨u, -, hs⟩ := first_utility (ι := κ × Ω) (x := fun q => D.x q.1 q.2)
      (v := fun q => v q.1 q.2) (fun q => hv _ _) fun q r => hm _ _ _ _
    refine ⟨fun k ω => u (D.x k ω), hl, fun k l ω ω' => ?_⟩
    have h1 : lam l * (D.p l ω / μ ω) = v l ω := by
      rw [mul_div_assoc', ← he, mul_div_cancel_left₀ _ (hpos ω).ne']
    rw [h1]
    exact hs (l, ω) (D.x k ω')
  · rintro ⟨U, hl, hU⟩
    refine ⟨fun k ω => lam k * (D.p k ω / μ ω), hl,
      fun k ω => mul_pos (hl k) (div_pos (D.price_pos k ω) (hpos ω)), fun k ω => ?_,
      fun k ω k' ω' hlt => ?_⟩
    · have := (hpos ω).ne'
      field_simp
    · have h1 := hU k k' ω' ω
      have h2 := hU k' k ω ω'
      by_contra hn
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) (sub_pos.2 hlt)]

/-- **Remark 8.4** (Chambers-Echenique, p. 118): Statement (II) of Theorem 8.3 is equivalent to the
existence of a solution of the Afriat inequalities. -/
theorem remark_8_4 [Finite Ω] [Finite κ] (hpos : ∀ ω, 0 < μ ω) :
    (∃ lam v, ExpectedMultipliers μ D lam v) ↔ ∃ lam U, StateAfriat μ D lam U :=
  exists_congr (remark_8_4_multipliers hpos)

/-- In Remark 8.4 the number `U k ω` can depend on the state only through consumption: at equal
quantities the Afriat inequalities force equal numbers. -/
theorem remark_8_4_state_independent {lam : κ → ℝ} {U : κ → Ω → ℝ} (h : StateAfriat μ D lam U)
    {k l : κ} {ω ω' : Ω} (he : D.x k ω' = D.x l ω) : U k ω' = U l ω := by
  have h1 := h.2 k l ω ω'
  have h2 := h.2 l k ω' ω
  rw [he, sub_self, mul_zero, add_zero] at h1 h2
  exact le_antisymm h1 h2

/-- Two observations in which the largest quantity `5` is bought at different risk-neutral prices:
`x = (5, 5)` at `p = (5, 5)` and `x = (5, 3)` at `p = (1/2, 1)`. With probabilities `(1/2, 1/2)` the
risk-neutral prices are `(10, 10)` and `(1, 2)`. -/
noncomputable def topData : StateDataset (Fin 2) (Fin 2) where
  x := ![![5, 5], ![5, 3]]
  p := ![![5, 5], ![1 / 2, 1]]
  mem := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num
  price_pos := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num

/-- The multipliers `(1, 5)` solve the system for `topData`, so the hypotheses of Theorem 8.3 hold
for a dataset with several observations and quantities. -/
theorem topData_multipliers : ExpectedMultipliers (fun _ => 1 / 2) topData ![1, 5]
    ![![10, 10], ![5, 10]] := by
  refine ⟨fun k => ?_, fun k ω => ?_, fun k ω => ?_, fun k ω k' ω' h => ?_⟩
  · fin_cases k <;> norm_num
  · fin_cases k <;> fin_cases ω <;> norm_num
  · fin_cases k <;> fin_cases ω <;> norm_num [topData]
  · revert h
    fin_cases k <;> fin_cases ω <;> fin_cases k' <;> fin_cases ω' <;> norm_num [topData]

/-- The multipliers in the proof on p. 119 are wrong as printed: `topData` satisfies SAREU and both
of its observations reach the largest quantity, but `λ = 1` for these observations does not solve
the system (8.1)-(8.2). -/
theorem claim_8_1_multipliers_printed_false :
    ∃ (μ : Fin 2 → ℝ) (D : StateDataset (Fin 2) (Fin 2)), μ ∈ probSimplex (Fin 2) ∧
      (∀ ω, 0 < μ ω) ∧ SAREU μ D ∧ (∀ k, ∃ ω, ∀ l ω', D.x l ω' ≤ D.x k ω) ∧
      ¬ ∃ lam v, ExpectedMultipliers μ D lam v ∧
        ∀ k, (∃ ω, ∀ l ω', D.x l ω' ≤ D.x k ω) → lam k = 1 := by
  have hp : ∀ ω : Fin 2, (0 : ℝ) < (fun _ => 1 / 2 : Fin 2 → ℝ) ω := fun _ => by norm_num
  have htop : ∀ k, ∃ ω, ∀ l ω', topData.x l ω' ≤ topData.x k ω := by
    refine fun k => ⟨0, fun l ω' => ?_⟩
    fin_cases k <;> fin_cases l <;> fin_cases ω' <;> norm_num [topData]
  refine ⟨fun _ => 1 / 2, topData, ⟨fun ω => (hp ω).le, by norm_num⟩, hp,
    topData_multipliers.sareu hp, htop, ?_⟩
  rintro ⟨lam, v, ⟨-, -, he, hm⟩, hl⟩
  have h1 := hm 0 0 1 1 (by norm_num [topData])
  have h2 := he 0 0
  have h3 := he 1 1
  rw [hl _ (htop _)] at h2 h3
  norm_num [topData] at h2 h3
  linarith

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Risk aversion, state prices and the first-order calculation

Chambers and Echenique, *Revealed Preference Theory*, the text of Section 8.1.3 (pp. 116-117):
concavity as risk aversion, the footnote on state prices computed from asset prices, the first-order
condition for a differentiable utility function, and the inequalities between risk-neutral prices
that motivate SAREU. The inequalities are also derived from SAREU, without differentiability.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*}

/-- **Claim** (p. 116): concavity of `u` means that the agent is risk averse: `u` is concave on `ℝ₊`
iff for all probabilities on two states the expected quantity for sure is at least as good as the
random quantity. -/
theorem claim_8_1_risk_averse_iff (u : ℝ → ℝ) : ConcaveOn ℝ (Set.Ici 0) u ↔
    ∀ μ ∈ probSimplex (Fin 2), ∀ x : Fin 2 → ℝ, 0 ≤ x →
      expectedUtility μ u x ≤ u (∑ ω, μ ω * x ω) := by
  constructor
  · intro h μ hμ x hx
    simpa [expectedUtility] using
      h.le_map_sum (t := Finset.univ) (fun ω _ => hμ.1 ω) hμ.2 fun ω _ => hx ω
  · refine fun h => ⟨convex_Ici 0, fun a ha b hb s t hs ht hst => ?_⟩
    have h1 := h ![s, t] ⟨fun ω => by fin_cases ω; exacts [hs, ht], by simpa using hst⟩ ![a, b]
      fun ω => by fin_cases ω; exacts [ha, hb]
    simpa [expectedUtility, Fin.sum_univ_two] using h1

/-- **Claim** (p. 116): with a concave utility function the expected quantity for sure is at least
as good as the random quantity, for any finite set of states. -/
theorem claim_8_1_risk_averse [Fintype Ω] {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u)
    {μ : Ω → ℝ} (hμ : μ ∈ probSimplex Ω) {x : Ω → ℝ} (hx : 0 ≤ x) :
    expectedUtility μ u x ≤ u (∑ ω, μ ω * x ω) := by
  simpa [expectedUtility] using
    hu.le_map_sum (t := Finset.univ) (fun ω _ => hμ.1 ω) hμ.2 fun ω _ => hx ω

/-- **Footnote 1** (p. 117): if the markets are complete (every state-contingent payment is the
payment of a portfolio) and there is no arbitrage (a portfolio with nonnegative payments and
nonpositive cost has zero payments and zero cost), then the prices `q` of the assets with payments
`A j ω` determine the prices for state-contingent consumption, uniquely, and these are positive. -/
theorem claim_8_1_state_prices {J : Type*} [Fintype J] [Fintype Ω] (A : J → Ω → ℝ) (q : J → ℝ)
    (hcomplete : ∀ y : Ω → ℝ, ∃ θ : J → ℝ, ∀ ω, ∑ j, θ j * A j ω = y ω)
    (harb : ∀ θ : J → ℝ, (∀ ω, 0 ≤ ∑ j, θ j * A j ω) → ∑ j, θ j * q j ≤ 0 →
      (∀ ω, ∑ j, θ j * A j ω = 0) ∧ ∑ j, θ j * q j = 0) :
    ∃! p : Ω → ℝ, (∀ ω, 0 < p ω) ∧ ∀ j, q j = ∑ ω, A j ω * p ω := by
  classical
  choose θ hθ using fun ω : Ω => hcomplete (Pi.single ω 1)
  have hzero : ∀ φ : J → ℝ, (∀ ω, ∑ j, φ j * A j ω = 0) → ∑ j, φ j * q j = 0 := by
    intro φ h
    rcases le_total (∑ j, φ j * q j) 0 with h1 | h1
    · exact (harb φ (fun ω => (h ω).ge) h1).2
    · have h2 := (harb (fun j => -φ j) (fun ω => by simp [h ω]) (by simpa using h1)).2
      simpa using h2
  refine ⟨fun ω => ∑ j, θ ω j * q j, ⟨fun ω => ?_, fun i => ?_⟩, ?_⟩
  · by_contra hn
    have h1 := (harb (θ ω) (fun ω' => by
      rw [hθ, Pi.single_apply]
      split_ifs <;> norm_num) (not_lt.1 hn)).1 ω
    rw [hθ] at h1
    simp at h1
  · have h1 := hzero (fun j => (∑ ω, A i ω * θ ω j) - (Pi.single i 1 : J → ℝ) j) (fun ω => ?_)
    · simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul] at h1
      rw [Finset.sum_comm] at h1
      simp only [Finset.mul_sum, ← mul_assoc]
      linarith
    · simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hθ, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  · rintro p ⟨-, hp⟩
    funext ω
    simp only [hp, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hθ, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The hypotheses of the footnote hold for a riskless asset and an asset that pays in one state,
at prices `3` and `1`. The state prices are `(1, 2)`. -/
theorem claim_8_1_state_prices_instance :
    ∃! p : Fin 2 → ℝ, (∀ ω, 0 < p ω) ∧
      ∀ j, (![3, 1] : Fin 2 → ℝ) j = ∑ ω, (![![1, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) j ω * p ω := by
  refine claim_8_1_state_prices _ _ (fun y => ⟨![y 1, y 0 - y 1], fun ω => ?_⟩) fun θ h hc => ?_
  · fin_cases ω <;> simp [Fin.sum_univ_two]
  · have h0 := h 0
    have h1 := h 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, add_zero] at h0 h1 hc ⊢
    refine ⟨fun ω => ?_, by linarith⟩
    fin_cases ω <;> simp <;> linarith

variable {D : StateDataset κ Ω} {μ : Ω → ℝ}

/-- The property called downward-sloping demand (p. 117), from SAREU: within an observation the
risk-neutral price is not higher where consumption is higher. -/
theorem claim_8_1_downward_sloping (h : SAREU μ D) {k : κ} {ω ω' : Ω}
    (hx : D.x k ω' < D.x k ω) : riskNeutral μ D k ω / riskNeutral μ D k ω' ≤ 1 := by
  simpa using h.cycles 1 (fun _ => k) (fun _ => ω) (fun _ => ω') rfl fun _ _ => hx

/-- The inequality for two observations on p. 117, from SAREU. -/
theorem claim_8_1_two_pairs (h : SAREU μ D) {k k' : κ} {ω₁ ω₂ ω₃ ω₄ : Ω}
    (h1 : D.x k' ω₂ < D.x k ω₁) (h2 : D.x k ω₄ < D.x k' ω₃) :
    riskNeutral μ D k ω₁ / riskNeutral μ D k' ω₂ *
      (riskNeutral μ D k' ω₃ / riskNeutral μ D k ω₄) ≤ 1 := by
  have := h.cycles 2 (fun i => if i = 1 then k' else k) (fun i => if i = 1 then ω₃ else ω₁)
    (fun i => if i = 1 then ω₄ else ω₂) rfl (fun i hi => by
      interval_cases i
      · simpa using h1
      · simpa using h2)
  simpa [Finset.prod_range_succ, mul_div_mul_comm] using this

/-- Marginal utility of a strictly increasing concave function is positive. -/
theorem claim_deriv_pos {u : ℝ → ℝ} (hu : IsRiskAverseUtility u) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ u t) : 0 < deriv u t := by
  have h1 := hu.concave.slope_le_deriv (Set.mem_Ici.2 ht.le)
    (Set.mem_Ici.2 (show (0 : ℝ) ≤ t + 1 by linarith)) (by linarith) hd
  have h2 := hu.strictMono (Set.mem_Ici.2 ht.le)
    (Set.mem_Ici.2 (show (0 : ℝ) ≤ t + 1 by linarith)) (by linarith)
  rw [slope_def_field, add_sub_cancel_left, div_one] at h1
  linarith

/-- Marginal utility of a concave function is antitone. -/
theorem claim_deriv_anti {u : ℝ → ℝ} (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (hds : DifferentiableAt ℝ u s) (hdt : DifferentiableAt ℝ u t) :
    deriv u t ≤ deriv u s :=
  (hu.concave.deriv_le_slope (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.trans hst).le) hst hdt).trans
    (hu.concave.slope_le_deriv (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.trans hst).le) hst hds)

/-- The step from (I) to (II) in the proof of Theorem 8.3 takes an element of `∂u(0)` when
consumption is zero (p. 120). For `u = √` the zero bundle is optimal at income zero, but the
superdifferential at zero is empty. -/
theorem claim_8_1_no_supergradient_at_zero :
    ∃ (D : StateDataset (Fin 1) (Fin 1)) (u : ℝ → ℝ), EURationalizes (fun _ => 1) u D ∧
      D.x 0 0 = 0 ∧ ¬ ∃ w, ∀ y, 0 ≤ y → u y ≤ u 0 + w * (y - 0) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 1, fun _ _ => le_rfl, fun _ _ => one_pos⟩, Real.sqrt,
    ⟨⟨fun a ha b _ hab => Real.sqrt_lt_sqrt ha hab, Real.strictConcaveOn_sqrt.concaveOn⟩,
      fun k y hy h => ?_⟩, rfl, ?_⟩
  · simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, one_mul] at h
    simp only [expectedUtility, Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact Real.sqrt_le_sqrt h
  · rintro ⟨w, hw⟩
    have hq : (0 : ℝ) < 1 / (|w| + 1) := by positivity
    have h1 := hw ((1 / (|w| + 1)) ^ 2) (by positivity)
    rw [Real.sqrt_sq hq.le, Real.sqrt_zero, zero_add, sub_zero] at h1
    have h2 : w * (1 / (|w| + 1)) ^ 2 ≤ |w| * (1 / (|w| + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self w) (by positivity)
    have h3 : |w| * (1 / (|w| + 1)) ^ 2 < 1 / (|w| + 1) := by
      have h4 : |w| * (1 / (|w| + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith

/-- **The first-order condition** (p. 117): for a differentiable utility function and interior
bundles there are multipliers `lam k > 0` with `μ_ω u'(x^k_ω) = lam k p^k_ω`, that is,
`u'(x^k_ω) = lam k ρ^k_ω`. -/
theorem claim_8_1_first_order [Fintype Ω] (hpos : ∀ ω, 0 < μ ω) {u : ℝ → ℝ}
    (hu : EURationalizes μ u D) (hx : ∀ k ω, 0 < D.x k ω)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ u t) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧ (∀ k ω, μ ω * deriv u (D.x k ω) = lam k * D.p k ω) ∧
      ∀ k ω, deriv u (D.x k ω) = lam k * riskNeutral μ D k ω := by
  have key : ∀ k ω ω', μ ω * deriv u (D.x k ω) / D.p k ω =
      μ ω' * deriv u (D.x k ω') / D.p k ω' := by
    intro k ω ω'
    rcases eq_or_ne ω ω' with rfl | hne
    · rfl
    have hp := D.price_pos k
    let g : ℝ → ℝ := fun t =>
      μ ω * u (D.x k ω + t / D.p k ω) + μ ω' * u (D.x k ω' - t / D.p k ω')
    have ha : ContinuousAt (fun t : ℝ => D.x k ω + t / D.p k ω) 0 := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => D.x k ω' - t / D.p k ω') 0 := by fun_prop
    have hmax : IsLocalMax g 0 := by
      filter_upwards [ha.eventually (lt_mem_nhds (a := 0) (by simpa using hx k ω)),
        hb.eventually (lt_mem_nhds (a := 0) (by simpa using hx k ω'))] with t h1 h2
      obtain ⟨y, hy1, hy2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω + t / D.p k ω)
        (D.x k ω' - t / D.p k ω')
      have hy0 : (0 : Ω → ℝ) ≤ y := by
        intro i
        by_cases hi : i = ω
        · rw [hi, hy1]
          exact h1.le
        · by_cases hi' : i = ω'
          · rw [hi', hy2]
            exact h2.le
          · rw [hy i hi hi']
            exact D.mem k i
      have hcost := sum_two_change hne (fun i z => D.p k i * z) hy
      have hutil := sum_two_change hne (fun i z => μ i * u z) hy
      simp only [hy1, hy2] at hcost hutil
      have hc0 : D.p k ω * (D.x k ω + t / D.p k ω) - D.p k ω * D.x k ω +
          (D.p k ω' * (D.x k ω' - t / D.p k ω') - D.p k ω' * D.x k ω') = 0 := by
        have := (hp ω).ne'
        have := (hp ω').ne'
        field_simp
        ring
      rw [hc0] at hcost
      have hopt : expectedUtility μ u y ≤ expectedUtility μ u (D.x k) :=
        hu.2 k y hy0 (sub_nonpos.1 hcost.le)
      unfold expectedUtility at hopt
      simp only [g, zero_div, add_zero, sub_zero]
      linarith
    have hda : HasDerivAt (fun t : ℝ => D.x k ω + t / D.p k ω) (1 / D.p k ω) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const _).const_add _
    have hdb : HasDerivAt (fun t : ℝ => D.x k ω' - t / D.p k ω') (-(1 / D.p k ω')) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const _).const_sub _
    have h1 : HasDerivAt u (deriv u (D.x k ω)) (D.x k ω + 0 / D.p k ω) := by
      simpa using (hd _ (hx k ω)).hasDerivAt
    have h2 : HasDerivAt u (deriv u (D.x k ω')) (D.x k ω' - 0 / D.p k ω') := by
      simpa using (hd _ (hx k ω')).hasDerivAt
    have h3 := hmax.hasDerivAt_eq_zero
      (((h1.comp (0 : ℝ) hda).const_mul (μ ω)).add ((h2.comp (0 : ℝ) hdb).const_mul (μ ω')))
    rw [mul_div_assoc, mul_div_assoc]
    linear_combination h3
  have hex : ∀ k, ∃ l : ℝ, 0 < l ∧ ∀ ω, μ ω * deriv u (D.x k ω) = l * D.p k ω := by
    intro k
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
    · exact ⟨1, one_pos, fun ω => hΩ.elim ω⟩
    · refine ⟨μ ω₀ * deriv u (D.x k ω₀) / D.p k ω₀, div_pos (mul_pos (hpos ω₀)
        (claim_deriv_pos hu.1 (hx k ω₀) (hd _ (hx k ω₀)))) (D.price_pos k ω₀), fun ω => ?_⟩
      rw [← key k ω ω₀, div_mul_cancel₀ _ (D.price_pos k ω).ne']
  choose lam hl h using hex
  refine ⟨lam, hl, h, fun k ω => ?_⟩
  rw [riskNeutral, mul_div_assoc', ← h, mul_div_cancel_left₀ _ (hpos ω).ne']

/-- **The calculation on p. 117** for a differentiable utility function and interior bundles:
if `x^k_ω₁ > x^k'_ω₂` and `x^k'_ω₃ > x^k_ω₄`, then the product of the ratios of marginal utilities
is at most one, and the multipliers cancel, so that it equals the product of the ratios of
risk-neutral prices. -/
theorem claim_8_1_smooth_pairs [Fintype Ω] (hpos : ∀ ω, 0 < μ ω) {u : ℝ → ℝ}
    (hu : EURationalizes μ u D) (hx : ∀ k ω, 0 < D.x k ω)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ u t) {k k' : κ} {ω₁ ω₂ ω₃ ω₄ : Ω}
    (h1 : D.x k' ω₂ < D.x k ω₁) (h2 : D.x k ω₄ < D.x k' ω₃) :
    deriv u (D.x k ω₁) / deriv u (D.x k' ω₂) * (deriv u (D.x k' ω₃) / deriv u (D.x k ω₄)) ≤ 1 ∧
      deriv u (D.x k ω₁) / deriv u (D.x k' ω₂) * (deriv u (D.x k' ω₃) / deriv u (D.x k ω₄)) =
        riskNeutral μ D k ω₁ / riskNeutral μ D k' ω₂ *
          (riskNeutral μ D k' ω₃ / riskNeutral μ D k ω₄) := by
  have hdp : ∀ k ω, 0 < deriv u (D.x k ω) := fun k ω =>
    claim_deriv_pos hu.1 (hx k ω) (hd _ (hx k ω))
  obtain ⟨lam, hl, -, h⟩ := claim_8_1_first_order hpos hu hx hd
  constructor
  · refine (mul_le_of_le_one_left (div_pos (hdp _ _) (hdp _ _)).le ?_).trans ?_
    · exact (div_le_one (hdp _ _)).2
        (claim_deriv_anti hu.1 (hx _ _) h1 (hd _ (hx _ _)) (hd _ (hx _ _)))
    · exact (div_le_one (hdp _ _)).2
        (claim_deriv_anti hu.1 (hx _ _) h2 (hd _ (hx _ _)) (hd _ (hx _ _)))
  · have hr : ∀ k ω, riskNeutral μ D k ω ≠ 0 := fun k ω => (riskNeutral_pos hpos k ω).ne'
    have hk := (hl k).ne'
    have hk' := (hl k').ne'
    have e2 := hr k' ω₂
    have e4 := hr k ω₄
    rw [h, h, h, h]
    field_simp

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Probabilistic sophistication and Epstein's test

Chambers and Echenique, *Revealed Preference Theory*, Section 8.2.1 (pp. 121-122): first-order
stochastic dominance on a finite state space, probabilistically sophisticated preferences, and
Theorem 8.5. Also the claim of p. 122 that a subjective expected utility maximizer is
probabilistically sophisticated.

Strict dominance is dominance that does not hold in the other direction. The bundles, like the
preference, live on `ℝ₊^Ω`.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*} [Fintype Ω]

open Classical in
/-- The probability `μ {ω | a ≤ x ω}`. -/
noncomputable def upperProb (μ : Ω → ℝ) (x : Ω → ℝ) (a : ℝ) : ℝ := ∑ ω with a ≤ x ω, μ ω

/-- **First-order stochastic dominance** of `x` over `y` on the probability space `(Ω, μ)`
(footnote 2, p. 121). -/
def FirstOrderDominates (μ : Ω → ℝ) (x y : Ω → ℝ) : Prop :=
  ∀ a, upperProb μ y a ≤ upperProb μ x a

/-- Strict first-order stochastic dominance. -/
def StrictlyFirstOrderDominates (μ : Ω → ℝ) (x y : Ω → ℝ) : Prop :=
  FirstOrderDominates μ x y ∧ ¬ FirstOrderDominates μ y x

/-- Binary relations on the state-contingent bundles `ℝ₊^Ω`. -/
abbrev BundleRelation (Ω : Type*) := {x : Ω → ℝ | 0 ≤ x} → {x : Ω → ℝ | 0 ≤ x} → Prop

/-- A preference on `ℝ₊^Ω` is **probabilistically sophisticated** with the measure `μ` (p. 121):
it respects first-order stochastic dominance, weakly and strictly. -/
structure SophisticatedFor (μ : Ω → ℝ) (R : BundleRelation Ω) : Prop where
  preference : IsPreference R
  prob : μ ∈ probSimplex Ω
  weak : ∀ x y : {x : Ω → ℝ | 0 ≤ x}, FirstOrderDominates μ x y → R x y
  strict : ∀ x y : {x : Ω → ℝ | 0 ≤ x}, StrictlyFirstOrderDominates μ x y → StrictPart R x y

/-- A preference is **probabilistically sophisticated** if it is so for some probability measure
(p. 121). -/
def ProbabilisticallySophisticated (R : BundleRelation Ω) : Prop :=
  ∃ μ, SophisticatedFor μ R

variable {μ : Ω → ℝ}

omit [Fintype Ω] in
/-- An indicator sum as a sum over all states. -/
theorem upperProb_eq [Fintype Ω] (μ x : Ω → ℝ) (a : ℝ) :
    upperProb μ x a = ∑ ω, if a ≤ x ω then μ ω else 0 := by
  classical
  unfold upperProb
  rw [Finset.sum_filter]

/-- Statewise dominance implies stochastic dominance. -/
theorem firstOrderDominates_of_le (hμ : ∀ ω, 0 ≤ μ ω) {x y : Ω → ℝ} (h : y ≤ x) :
    FirstOrderDominates μ x y := by
  intro a
  rw [upperProb_eq, upperProb_eq]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (h ω)) h2
  · exact hμ ω
  · exact le_rfl

/-- Dominance is transitive. -/
theorem FirstOrderDominates.trans {x y z : Ω → ℝ} (h : FirstOrderDominates μ x y)
    (h' : FirstOrderDominates μ y z) : FirstOrderDominates μ x z := fun a => (h' a).trans (h a)

/-- Adding a positive constant in every state gives strict dominance. -/
theorem strictlyDominates_add_const (hμ : μ ∈ probSimplex Ω) (x : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictlyFirstOrderDominates μ (fun ω => x ω + ε) x := by
  classical
  refine ⟨firstOrderDominates_of_le hμ.1 fun ω => by linarith, fun h => ?_⟩
  obtain ⟨ω₀, -, h0⟩ : ∃ ω ∈ Finset.univ, 0 < μ ω :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by rw [hμ.2]; simp)
  obtain ⟨ω₁, h1, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ω => 0 < μ ω) x
    ⟨ω₀, by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 hmax
  have h2 := h (x ω₁ + ε)
  rw [upperProb_eq, upperProb_eq] at h2
  have h3 : ∑ ω, (if x ω₁ + ε ≤ x ω then μ ω else 0) = 0 := by
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h4
    · rcases (hμ.1 ω).eq_or_lt with h5 | h5
      · exact h5.symm
      · linarith [hmax ω h5]
    · rfl
  have h4 : 0 < ∑ ω, (if x ω₁ + ε ≤ x ω + ε then μ ω else 0) := by
    refine Finset.sum_pos' (fun ω _ => ?_) ⟨ω₁, Finset.mem_univ _, by simpa using h1⟩
    split_ifs
    exacts [hμ.1 ω, le_rfl]
  linarith

/-- Strictness is preserved by weak dominance below. -/
theorem StrictlyFirstOrderDominates.trans_weak {x y z : Ω → ℝ}
    (h : StrictlyFirstOrderDominates μ x y) (h' : FirstOrderDominates μ y z) :
    StrictlyFirstOrderDominates μ x z :=
  ⟨h.1.trans h', fun h2 => h.2 (h'.trans h2)⟩

/-- Exchanging consumption between two states so that the larger quantity comes to the state that is
at least as probable gives a stochastically dominating bundle, strictly if the state is more
probable, p. 122. -/
theorem dominates_swap {x y : Ω → ℝ} {ω ω' : Ω} (hne : ω ≠ ω') (h1 : y ω = x ω') (h2 : y ω' = x ω)
    (hy : ∀ i, i ≠ ω → i ≠ ω' → y i = x i) (hx : x ω < x ω') (hμ : μ ω' ≤ μ ω) :
    FirstOrderDominates μ y x ∧ (μ ω' < μ ω → StrictlyFirstOrderDominates μ y x) := by
  have key : ∀ a, upperProb μ y a - upperProb μ x a =
      if x ω < a ∧ a ≤ x ω' then μ ω - μ ω' else 0 := by
    intro a
    rw [upperProb_eq, upperProb_eq,
      sum_two_change hne (fun i z => if a ≤ z then μ i else 0) hy, h1, h2]
    split_ifs <;> first | linarith | (exfalso; grind)
  refine ⟨fun a => ?_, fun hlt => ⟨fun a => ?_, fun h => ?_⟩⟩
  · have := key a
    split_ifs at this <;> linarith
  · have := key a
    split_ifs at this <;> linarith
  · have h3 := key (x ω')
    simp only [hx, le_refl, and_self, ↓reduceIte] at h3
    linarith [h (x ω')]

variable {D : StateDataset κ Ω} {R : BundleRelation Ω}

/-- At an optimum no affordable bundle strictly dominates the demanded one. -/
theorem SophisticatedFor.not_dominated (hR : SophisticatedFor μ R) (h : D.WeaklyRationalizes R)
    {k : κ} {y : Ω → ℝ} (hy : 0 ≤ y) (hp : D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k) :
    ¬ StrictlyFirstOrderDominates μ y (D.x k) := fun hd =>
  (hR.strict ⟨y, hy⟩ ⟨D.x k, D.mem k⟩ hd).2 (h k ⟨y, hy⟩ hp)

/-- The first case in the proof of Theorem 8.5 (p. 121): if consumption is larger in state `ω'`,
which is at least as expensive, then `ω'` is at least as probable as `ω`. -/
theorem claim_8_2_reveals_weak (hR : SophisticatedFor μ R) (h : D.WeaklyRationalizes R) {k : κ}
    {ω ω' : Ω} (hp : D.p k ω ≤ D.p k ω') (hx : D.x k ω < D.x k ω') : μ ω ≤ μ ω' := by
  by_contra hn
  have hne : ω ≠ ω' := fun h => hx.ne (h ▸ rfl)
  obtain ⟨y, h1, h2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω') (D.x k ω)
  refine hR.not_dominated h (y := y) (fun i => ?_) ?_
    ((dominates_swap hne h1 h2 hy hx (not_le.1 hn).le).2 (not_le.1 hn))
  · by_cases hi : i = ω
    · rw [hi, h1]
      exact D.mem k ω'
    · by_cases hi' : i = ω'
      · rw [hi', h2]
        exact D.mem k ω
      · rw [hy i hi hi']
        exact D.mem k i
  · have h3 := sum_two_change hne (fun i z => D.p k i * z) hy
    simp only [h1, h2] at h3
    unfold dotProduct
    nlinarith

/-- **Epstein's idea** (p. 121): if prices and consumption are higher in state `ω` than in state
`ω'`, then every probabilistically sophisticated rationalization has `μ ω > μ ω'`. -/
theorem claim_8_2_reveals_strict (hR : SophisticatedFor μ R) (h : D.WeaklyRationalizes R) {k : κ}
    {ω ω' : Ω} (hp : D.p k ω' < D.p k ω) (hx : D.x k ω' < D.x k ω) : μ ω' < μ ω := by
  by_contra hn
  have hne : ω' ≠ ω := fun h => hx.ne (h ▸ rfl)
  obtain ⟨y, h1, h2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω) (D.x k ω')
  have hy0 : (0 : Ω → ℝ) ≤ y := by
    intro i
    by_cases hi : i = ω'
    · rw [hi, h1]
      exact D.mem k ω
    · by_cases hi' : i = ω
      · rw [hi', h2]
        exact D.mem k ω'
      · rw [hy i hi hi']
        exact D.mem k i
  have hcost : D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k := by
    have h3 := sum_two_change hne (fun i z => D.p k i * z) hy
    simp only [h1, h2] at h3
    unfold dotProduct
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hx)]
  have hP : 0 < ∑ i, D.p k i :=
    Finset.sum_pos (fun i _ => D.price_pos k i) ⟨ω, Finset.mem_univ _⟩
  have hε : 0 < (D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i := div_pos (sub_pos.2 hcost) hP
  refine hR.not_dominated h (y := fun i => y i + (D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i)
    (fun i => add_nonneg (hy0 i) hε.le) ?_
    ((strictlyDominates_add_const hR.prob y hε).trans_weak
      (dominates_swap hne h1 h2 hy hx (not_lt.1 hn)).1)
  refine le_of_eq ?_
  calc ∑ i, D.p k i * (y i + (D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i)
      = D.p k ⬝ᵥ y + (∑ i, D.p k i) * ((D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ y) / ∑ i, D.p k i) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, dotProduct]
    _ = D.p k ⬝ᵥ D.x k := by
        rw [mul_div_cancel₀ _ hP.ne']
        ring

/-- **Theorem 8.5** (Chambers-Echenique, p. 121; Epstein). If a dataset has observations `l`, `m`
and states `ω`, `ω'` with `p^l_ω > p^l_ω'`, `p^m_ω ≤ p^m_ω'`, `x^l_ω > x^l_ω'` and
`x^m_ω' > x^m_ω`, then no probabilistically sophisticated preference weakly rationalizes it. -/
theorem theorem_8_5 {l m : κ} {ω ω' : Ω} (hpl : D.p l ω' < D.p l ω) (hpm : D.p m ω ≤ D.p m ω')
    (hxl : D.x l ω' < D.x l ω) (hxm : D.x m ω < D.x m ω') :
    ¬ ∃ R, ProbabilisticallySophisticated R ∧ D.WeaklyRationalizes R := by
  rintro ⟨R, ⟨μ, hR⟩, h⟩
  exact absurd (claim_8_2_reveals_strict hR h hpl hxl)
    (not_lt.2 (claim_8_2_reveals_weak hR h hpm hxm))

/-- A dataset to which Epstein's test applies: `(2, 1)` at prices `(2, 1)` and `(10, 20)` at
prices `(1, 2)`. -/
def epsteinData : StateDataset (Fin 2) (Fin 2) where
  x := ![![2, 1], ![10, 20]]
  p := ![![2, 1], ![1, 2]]
  mem := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num
  price_pos := by
    intro k ω
    fin_cases k <;> fin_cases ω <;> norm_num

/-- The hypotheses of Theorem 8.5 can be satisfied. The dataset of the example satisfies the
generalized axiom of revealed preference, so the test is not implied by utility maximization. -/
theorem theorem_8_5_instance :
    epsteinData.GARP ∧
      ¬ ∃ R, ProbabilisticallySophisticated R ∧ epsteinData.WeaklyRationalizes R := by
  refine ⟨?_, theorem_8_5 (l := 0) (m := 1) (ω := 0) (ω' := 1) ?_ ?_ ?_ ?_⟩
  · rw [Dataset.garp_iff_matrixGARP]
    have ht : TransitiveRel fun k l : Fin 2 => l ≤ k := fun _ _ _ h h' => h'.trans h
    refine ht.acyclicPair.of_extends ⟨fun k l h => ?_, fun k l h => ?_⟩ <;> revert h <;>
      fin_cases k <;> fin_cases l <;>
      norm_num [epsteinData, Dataset.excess, dotProduct, Fin.sum_univ_two, StrictPart]
  all_goals norm_num [epsteinData]

/-- A strictly increasing function on a finite set of reals is a constant plus a positive
combination of the indicators of the upper half lines. -/
theorem exists_step_weights {u : ℝ → ℝ} (V : Finset ℝ) (hu : StrictMonoOn u V) :
    ∃ (c : ℝ) (w : ℝ → ℝ), (∀ v ∈ V, 0 < w v) ∧
      ∀ z ∈ V, u z = c + ∑ v ∈ V, if v ≤ z then w v else 0 := by
  classical
  induction V using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ => 1, by simp, by simp⟩
  | insert a V hlt ih =>
    obtain ⟨c, w, hw, hz⟩ := ih (hu.mono (by simp))
    have ha : a ∉ V := fun h => (hlt a h).false
    obtain ⟨c', hc', hlast⟩ : ∃ c' : ℝ, (V.Nonempty → c' = c) ∧ c' + ∑ v ∈ V, w v < u a := by
      rcases V.eq_empty_or_nonempty with rfl | hne
      · exact ⟨u a - 1, fun h => absurd h (by simp), by simp⟩
      · refine ⟨c, fun _ => rfl, ?_⟩
        have h1 := hz _ (V.max'_mem hne)
        have h2 : ∑ v ∈ V, (if v ≤ V.max' hne then w v else 0) = ∑ v ∈ V, w v :=
          Finset.sum_congr rfl fun v hv => by simp only [V.le_max' v hv, ↓reduceIte]
        rw [h2] at h1
        rw [← h1]
        exact hu (by simp [V.max'_mem hne]) (by simp) (hlt _ (V.max'_mem hne))
    have hwV : ∀ v ∈ V, Function.update w a (u a - (c' + ∑ v ∈ V, w v)) v = w v :=
      fun v hv => Function.update_of_ne (hlt v hv).ne _ _
    refine ⟨c', Function.update w a (u a - (c' + ∑ v ∈ V, w v)), fun v hv => ?_, fun z hz' => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [Function.update_self]
        linarith
      · rw [hwV v hv]
        exact hw v hv
    · rw [Finset.sum_insert ha, Function.update_self]
      rcases Finset.mem_insert.1 hz' with rfl | hzV
      · have h1 : ∑ v ∈ V, (if v ≤ z then Function.update w z (u z - (c' + ∑ v ∈ V, w v)) v
            else 0) = ∑ v ∈ V, w v :=
          Finset.sum_congr rfl fun v hv => by simp only [(hlt v hv).le, ↓reduceIte, hwV v hv]
        rw [h1]
        simp only [le_refl, ↓reduceIte]
        ring
      · have h1 : ∑ v ∈ V, (if v ≤ z then Function.update w a (u a - (c' + ∑ v ∈ V, w v)) v
            else 0) = ∑ v ∈ V, if v ≤ z then w v else 0 :=
          Finset.sum_congr rfl fun v hv => by rw [hwV v hv]
        rw [h1, hc' ⟨z, hzV⟩, hz z hzV]
        simp only [not_le.2 (hlt z hzV), ↓reduceIte, zero_add]

/-- Expected utility differences as positive combinations of differences of upper probabilities. -/
theorem expectedUtility_sub {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ici 0))
    (hμ : μ ∈ probSimplex Ω) {x y : Ω → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ (V : Finset ℝ) (w : ℝ → ℝ), (∀ v ∈ V, 0 < w v) ∧ (∀ ω, x ω ∈ V ∧ y ω ∈ V) ∧
      expectedUtility μ u x - expectedUtility μ u y =
        ∑ v ∈ V, w v * (upperProb μ x v - upperProb μ y v) := by
  classical
  let V := Finset.univ.image x ∪ Finset.univ.image y
  have hV : ∀ ω, x ω ∈ V ∧ y ω ∈ V := fun ω => by simp [V]
  obtain ⟨c, w, hw, hz⟩ := exists_step_weights V (hu.mono (by
    intro v hv
    simp only [V, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hv
    rcases hv with ⟨ω, rfl⟩ | ⟨ω, rfl⟩
    exacts [hx ω, hy ω]))
  have key : ∀ t : Ω → ℝ, (∀ ω, t ω ∈ V) →
      expectedUtility μ u t = c + ∑ v ∈ V, w v * upperProb μ t v := by
    intro t ht
    unfold expectedUtility
    have h1 : ∀ ω, μ ω * u (t ω) = μ ω * c + ∑ v ∈ V, w v * if v ≤ t ω then μ ω else 0 := by
      intro ω
      rw [hz _ (ht ω), mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    rw [Finset.sum_comm]
    simp only [upperProb_eq, Finset.mul_sum]
  refine ⟨V, w, hw, hV, ?_⟩
  rw [key x fun ω => (hV ω).1, key y fun ω => (hV ω).2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Claim** (p. 122): the subjective expected utility model is a special case of the
probabilistically sophisticated model. A preference given by expected utility with a strictly
increasing utility function is probabilistically sophisticated. -/
theorem claim_8_2_seu_sophisticated {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ici 0))
    (hμ : μ ∈ probSimplex Ω) :
    SophisticatedFor μ fun x y : {x : Ω → ℝ | 0 ≤ x} =>
      expectedUtility μ u y ≤ expectedUtility μ u x := by
  classical
  have hweak : ∀ x y : {x : Ω → ℝ | 0 ≤ x}, FirstOrderDominates μ x y →
      expectedUtility μ u y ≤ expectedUtility μ u x := by
    intro x y h
    obtain ⟨V, w, hw, -, he⟩ := expectedUtility_sub hu hμ x.2 y.2
    refine sub_nonneg.1 (he ▸ Finset.sum_nonneg fun v hv => ?_)
    exact mul_nonneg (hw v hv).le (sub_nonneg.2 (h v))
  refine ⟨⟨fun x y => le_total _ _, fun x y z h h' => h'.trans h⟩, hμ, hweak, fun x y h => ?_⟩
  refine ⟨hweak x y h.1, fun hle => h.2 fun a => ?_⟩
  obtain ⟨V, w, hw, hV, he⟩ := expectedUtility_sub hu hμ x.2 y.2
  have hterm : ∀ v ∈ V, 0 ≤ w v * (upperProb μ x v - upperProb μ y v) := fun v hv =>
    mul_nonneg (hw v hv).le (sub_nonneg.2 (h.1 v))
  have h0 : ∑ v ∈ V, w v * (upperProb μ x v - upperProb μ y v) = 0 :=
    le_antisymm (he ▸ sub_nonpos.2 hle) (Finset.sum_nonneg hterm)
  have h1 : ∀ v ∈ V, upperProb μ x v = upperProb μ y v := fun v hv => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0 v hv
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hw v hv).ne')
  rcases (V.filter fun v => a ≤ v).eq_empty_or_nonempty with hne | hne
  · have h3 : ∀ v ∈ V, ¬ a ≤ v := fun v hv h =>
      Finset.notMem_empty v (hne ▸ Finset.mem_filter.2 ⟨hv, h⟩)
    simp only [upperProb_eq, h3 _ (hV _).1, h3 _ (hV _).2, ↓reduceIte, le_refl]
  · obtain ⟨hvV, hav⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    have h3 : ∀ z ∈ V, (a ≤ z ↔ (V.filter fun v => a ≤ v).min' hne ≤ z) := fun z hz =>
      ⟨fun h => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hz, h⟩), fun h => hav.trans h⟩
    have h4 : ∀ t : Ω → ℝ, (∀ ω, t ω ∈ V) →
        upperProb μ t a = upperProb μ t ((V.filter fun v => a ≤ v).min' hne) := fun t ht => by
      simp only [upperProb_eq, h3 _ (ht _)]
    rw [h4 _ fun ω => (hV ω).1, h4 _ fun ω => (hV ω).2, h1 _ hvV]

/-- Risk neutrality with equal probabilities on two states is probabilistically sophisticated. -/
theorem sophisticated_instance : ProbabilisticallySophisticated
    fun x y : {x : Fin 2 → ℝ | 0 ≤ x} =>
      expectedUtility (fun _ : Fin 2 => 1 / 2) (fun z => z) y ≤
        expectedUtility (fun _ : Fin 2 => 1 / 2) (fun z => z) x :=
  ⟨_, claim_8_2_seu_sophisticated isRiskAverseUtility_id.strictMono
    ⟨fun _ => by norm_num, by norm_num⟩⟩

/-- **Claim** (p. 122) for datasets: a weakly SEU rationalizable dataset is weakly rationalizable by
a probabilistically sophisticated preference. -/
theorem claim_8_2_seu_sophisticated_data (h : SEURationalizable D) :
    ∃ R, ProbabilisticallySophisticated R ∧ D.WeaklyRationalizes R := by
  obtain ⟨μ, hμ, u, hu, hD⟩ := h
  exact ⟨_, ⟨μ, claim_8_2_seu_sophisticated hu.strictMono hμ⟩, fun k y hy => hD k y y.2 hy⟩

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Integer certificates for rational systems with real constants

A system `B θ ≥ c` with a rational matrix `B` and *real* constants `c` has a real solution unless
there are natural numbers `z` with `z B = 0` and `z · c > 0`. The integer certificates of Chapter 1
need rational constants. The proof of Theorem 8.6 (Chambers and Echenique, *Revealed Preference
Theory*, p. 123) needs real ones, namely logarithms of prices, and with this result the
approximation of prices by prices with rational logarithms, which the book mentions, is not needed.

Proof: real multipliers `μ` exist by the theorem of the alternative. Write them in a basis `b` over
`ℚ` of the rational vector space they span, `μ_j = ∑ q_{jt} b_t`. As `B` is rational, each column
of `q` satisfies `q B = 0`. Replacing `b` by a close rational vector preserves `μ B = 0`, the zero
multipliers, the signs of the positive ones, and the strict inequality.
-/

namespace CE.Uncertainty

open CE.Foundations

variable {ι κ : Type*} [Fintype ι]

/-- Real multipliers of a rational matrix can be replaced by natural numbers, preserving a strict
inequality with real coefficients. -/
theorem exists_nat_multipliers {B : ι → κ → ℚ} {c η : ι → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hB : ∀ k, ∑ i, η i * (B i k : ℝ) = 0) (hc : 0 < ∑ i, η i * c i) :
    ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ 0 < ∑ i, (z i : ℝ) * c i := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range η)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range η)
  let b := Module.finBasis ℚ W
  let w : ι → W := fun i => ⟨η i, Submodule.subset_span ⟨i, rfl⟩⟩
  let q : ι → Fin (Module.finrank ℚ W) → ℚ := fun i t => b.repr (w i) t
  have hq : ∀ i, η i = ∑ t, (q i t : ℝ) * (b t : ℝ) := by
    intro i
    have h1 := congrArg (Subtype.val) (b.sum_repr (w i))
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul, Rat.smul_def] at h1
    exact h1.symm
  have hcol : ∀ k t, ∑ i, q i t * B i k = 0 := by
    intro k t
    have h1 : ∑ i, B i k • w i = 0 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Rat.smul_def, Submodule.coe_zero]
      rw [← hB k]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 := congrArg (fun x => b.repr x t) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let F : (Fin (Module.finrank ℚ W) → ℝ) → ι → ℝ := fun r i => ∑ t, (q i t : ℝ) * r t
  have hF : ∀ i, Continuous fun r => F r i := fun i => by fun_prop
  let O : Set (Fin (Module.finrank ℚ W) → ℝ) :=
    {r | (∀ i, 0 < η i → 0 < F r i) ∧ 0 < ∑ i, F r i * c i}
  have hO : IsOpen O := by
    have h1 : O = (⋂ i, {r | 0 < η i → 0 < F r i}) ∩ {r | 0 < ∑ i, F r i * c i} := by
      ext r
      simp [O]
    rw [h1]
    refine (isOpen_iInter_of_finite fun i => ?_).inter
      (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ =>
        (hF i).mul continuous_const))
    by_cases hi : 0 < η i
    · simpa [hi] using isOpen_lt continuous_const (hF i)
    · simp [hi]
  have hbO : (fun t => (b t : ℝ)) ∈ O := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [F]
      rwa [← hq]
    · simp only [F, ← hq]
      exact hc
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin (Module.finrank ℚ W) =>
    Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hO ⟨_, hbO⟩
  let y : ι → ℚ := fun i => ∑ t, q i t * r t
  have hy : ∀ i, (y i : ℝ) = F (Pi.map (fun _ => ((↑) : ℚ → ℝ)) r) i := by
    intro i
    simp [y, F]
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    rcases (hη i).eq_or_lt with h0 | h0
    · have h1 : w i = 0 := Subtype.ext h0.symm
      have h2 : ∀ t, q i t = 0 := fun t => by simp [q, h1]
      simp [y, h2]
    · have h1 := hr.1 i h0
      rw [← hy] at h1
      exact_mod_cast h1.le
  obtain ⟨N, m, hN, hm⟩ := exists_int_scaling y
  have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
  have hz : ∀ i, (((m i).toNat : ℕ) : ℚ) = N * y i := by
    intro i
    have h1 : 0 ≤ m i := by
      have : (0 : ℚ) ≤ m i := hm i ▸ mul_nonneg hN'.le (hy0 i)
      exact_mod_cast this
    rw [← hm i]
    exact_mod_cast Int.toNat_of_nonneg h1
  refine ⟨fun i => (m i).toNat, fun k => ?_, ?_⟩
  · simp only [hz, mul_assoc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc ∑ i, q i t * r t * B i k = r t * ∑ i, q i t * B i k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hcol, mul_zero]
  · have h1 : ∀ i, (((m i).toNat : ℕ) : ℝ) = N * F (Pi.map (fun _ => ((↑) : ℚ → ℝ)) r) i := by
      intro i
      rw [← hy]
      exact_mod_cast hz i
    simp only [h1, mul_assoc, ← Finset.mul_sum]
    exact mul_pos (Nat.cast_pos.2 hN) hr.2

/-- **Integer certificates with real constants**: `B θ ≥ c` with rational `B` and real `c` has a
real solution iff no natural numbers `z` have `z B = 0` and `z · c > 0`. -/
theorem integer_real_affine [Fintype κ] (B : ι → κ → ℚ) (c : ι → ℝ) :
    (∃ θ : κ → ℝ, ∀ i, c i ≤ (fun k => (B i k : ℝ)) ⬝ᵥ θ) ↔
      ¬ ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ 0 < ∑ i, (z i : ℝ) * c i := by
  have key := motzkin_affine (K := ℝ) (ι := Empty) (ι'' := Empty) (fun i => i.elim)
    (fun i k => (B i k : ℝ)) (fun i => i.elim) (fun i => i.elim) c fun i => i.elim
  simp only [IsEmpty.forall_iff, true_and, and_true, Finset.univ_eq_empty, Finset.sum_empty,
    zero_add, add_zero, IsEmpty.exists_iff, false_and, or_false] at key
  rw [key, not_iff_not]
  constructor
  · rintro ⟨-, η, -, hη, hB, hc⟩
    exact exists_nat_multipliers hη hB hc
  · rintro ⟨z, hz, hc⟩
    refine ⟨fun i => i.elim, fun i => z i, fun i => i.elim, fun i => Nat.cast_nonneg _,
      fun k => ?_, hc⟩
    have := congrArg (Rat.cast : ℚ → ℝ) (hz k)
    push_cast at this
    exact this

/-- A sequence in which every index `j` occurs `z j` times. -/
theorem exists_seq_of_weights (z : ι → ℕ) :
    ∃ (n : ℕ) (s : Fin n → ι), ∀ f : ι → ℝ, ∑ i, f (s i) = ∑ j, (z j : ℝ) * f j := by
  let e := (Fintype.equivFin (Σ j, Fin (z j))).symm
  refine ⟨_, fun i => (e i).1, fun f => ?_⟩
  rw [e.sum_comp fun a => f a.1, Fintype.sum_sigma]
  simp

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subjective expected utility

Chambers and Echenique, *Revealed Preference Theory*, Section 8.2.2 (pp. 122-123): Theorem 8.6, the
equivalence of subjective expected utility rationalization, Afriat inequalities with an unknown
probability measure, and the axiom SARSEU of Echenique and Saito.

The book prints SARSEU for all sequences of pairs, although it has just defined doubly balanced
sequences. The printed axiom is not necessary (`theorem_8_6_printed_false`), nor is the axiom for
balanced sequences. Theorem 8.6 is proved for doubly balanced sequences. The book gives no proof.
Here SARSEU gives the multipliers by the theorem of the alternative: in logarithms the system is
linear, its matrix is rational, and `integer_real_affine` turns a certificate of infeasibility into
a doubly balanced sequence that violates SARSEU, without an approximation of the prices.

Also: subjective expected utility as a special case of additive separability (p. 122), which holds
for utility functions that depend on the state and fails for the definition of Section 4.2.2.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*} {D : StateDataset κ Ω}

/-- The cast of a rational indicator. -/
theorem ratCast_indicator (P : Prop) [Decidable P] :
    ((if P then (1 : ℚ) else 0 : ℚ) : ℝ) = if P then 1 else 0 := by
  split_ifs <;> simp

/-- (I) implies (III) in Theorem 8.6. States of probability zero are never bought, so they do not
occur in a doubly balanced sequence. -/
theorem sarseu_of_seu [Fintype Ω] [Finite κ] (h : SEURationalizable D) : SARSEU D := by
  obtain ⟨μ, hμ, u, hu⟩ := h
  obtain ⟨lam, hl, hm⟩ := first_multipliers hμ hu
  intro n s hb hd
  rw [prod_div_le_one_iff (fun i => D.price_pos _ _) fun i => D.price_pos _ _]
  have hleft : ∀ i, 0 < μ (s i).1.2 := fun i =>
    first_null_state hμ hu (lt_of_le_of_lt (D.mem (s i).2.1 (s i).2.2) (hd i))
  have hright : ∀ i, 0 < μ (s i).2.2 := by
    intro i
    have h1 : 0 < Nat.card {j // (s j).2.2 = (s i).2.2} :=
      Nat.card_pos_iff.2 ⟨⟨⟨i, rfl⟩⟩, inferInstance⟩
    rw [← hb.2] at h1
    obtain ⟨⟨⟨j, hj⟩⟩, -⟩ := Nat.card_pos_iff.1 h1
    exact hj ▸ hleft j
  have key : ∀ i, Real.log (lam (s i).1.1) + Real.log (D.p (s i).1.1 (s i).1.2) -
      Real.log (μ (s i).1.2) ≤ Real.log (lam (s i).2.1) + Real.log (D.p (s i).2.1 (s i).2.2) -
        Real.log (μ (s i).2.2) := by
    intro i
    have hp := D.price_pos
    have h1 := Real.log_le_log (mul_pos (mul_pos (hl _) (hp _ _)) (hright i))
      (hm _ _ _ _ (hd i))
    rw [Real.log_mul (mul_pos (hl _) (hp _ _)).ne' (hright i).ne',
      Real.log_mul (mul_pos (hl _) (hp _ _)).ne' (hleft i).ne',
      Real.log_mul (hl _).ne' (hp _ _).ne', Real.log_mul (hl _).ne' (hp _ _).ne'] at h1
    linarith
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
  have h2 := sum_eq_of_card_eq hb.1 fun k => Real.log (lam k)
  have h3 := sum_eq_of_card_eq hb.2 fun ω => Real.log (μ ω)
  linarith

/-- (III) implies (II) in Theorem 8.6: SARSEU gives a probability measure with full support and
multipliers with monotone marginal utilities. -/
theorem multipliers_of_sarseu [Fintype Ω] [Nonempty Ω] [Finite κ] (h : SARSEU D) :
    ∃ μ ∈ probSimplex Ω, (∀ ω, 0 < μ ω) ∧ ∃ lam v, ExpectedMultipliers μ D lam v := by
  classical
  cases nonempty_fintype κ
  let J := {j : (κ × Ω) × (κ × Ω) // D.x j.2.1 j.2.2 < D.x j.1.1 j.1.2}
  let B : J → κ ⊕ Ω → ℚ := fun j => Sum.elim
    (fun k => (if j.1.2.1 = k then 1 else 0) - if j.1.1.1 = k then 1 else 0)
    fun ω => (if j.1.2.2 = ω then 1 else 0) - if j.1.1.2 = ω then 1 else 0
  let c : J → ℝ := fun j =>
    Real.log (D.p j.1.1.1 j.1.1.2) - Real.log (D.p j.1.2.1 j.1.2.2)
  have hsol : ∃ θ : κ ⊕ Ω → ℝ, ∀ j, c j ≤ (fun k => (B j k : ℝ)) ⬝ᵥ θ := by
    rw [integer_real_affine]
    rintro ⟨z, hz, hc⟩
    obtain ⟨n, s, hs⟩ := exists_seq_of_weights z
    have hbal : DoublyBalanced fun i => (s i).1 := by
      constructor
      · intro k
        have h1 := congrArg (Rat.cast : ℚ → ℝ) (hz (Sum.inl k))
        simp only [B, Sum.elim_inl] at h1
        push_cast at h1
        simp only [ratCast_indicator] at h1
        rw [← hs fun j => (if j.1.2.1 = k then (1 : ℝ) else 0) - if j.1.1.1 = k then 1 else 0,
          Finset.sum_sub_distrib, ← card_eq_sum_indicator (fun i => (s i).1.2.1),
          ← card_eq_sum_indicator (fun i => (s i).1.1.1), sub_eq_zero] at h1
        exact_mod_cast h1.symm
      · intro ω
        have h1 := congrArg (Rat.cast : ℚ → ℝ) (hz (Sum.inr ω))
        simp only [B, Sum.elim_inr] at h1
        push_cast at h1
        simp only [ratCast_indicator] at h1
        rw [← hs fun j => (if j.1.2.2 = ω then (1 : ℝ) else 0) - if j.1.1.2 = ω then 1 else 0,
          Finset.sum_sub_distrib, ← card_eq_sum_indicator (fun i => (s i).1.2.2),
          ← card_eq_sum_indicator (fun i => (s i).1.1.2), sub_eq_zero] at h1
        exact_mod_cast h1.symm
    have h2 := h n _ hbal fun i => (s i).2
    rw [prod_div_le_one_iff (fun i => D.price_pos _ _) fun i => D.price_pos _ _] at h2
    rw [← hs c, Finset.sum_sub_distrib] at hc
    linarith
  obtain ⟨θ, hθ⟩ := hsol
  have hθ' : ∀ k ω k' ω', D.x k' ω' < D.x k ω →
      θ (Sum.inl k) + Real.log (D.p k ω) + θ (Sum.inr ω) ≤
        θ (Sum.inl k') + Real.log (D.p k' ω') + θ (Sum.inr ω') := by
    intro k ω k' ω' hlt
    have h1 := hθ ⟨((k, ω), (k', ω')), hlt⟩
    simp only [B, c, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h1
    push_cast at h1
    simp only [ratCast_indicator, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    linarith
  let S := ∑ ω, Real.exp (-θ (Sum.inr ω))
  have hS : 0 < S := Finset.sum_pos (fun ω _ => Real.exp_pos _) Finset.univ_nonempty
  have hμ : ∀ ω, 0 < Real.exp (-θ (Sum.inr ω)) / S := fun ω => div_pos (Real.exp_pos _) hS
  refine ⟨fun ω => Real.exp (-θ (Sum.inr ω)) / S, ⟨fun ω => (hμ ω).le, ?_⟩, hμ,
    fun k => Real.exp (θ (Sum.inl k)) / S,
    fun k ω => Real.exp (θ (Sum.inl k) + Real.log (D.p k ω) + θ (Sum.inr ω)),
    fun k => div_pos (Real.exp_pos _) hS, fun k ω => Real.exp_pos _, fun k ω => ?_,
    fun k ω k' ω' hlt => Real.exp_le_exp.2 (hθ' k ω k' ω' hlt)⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · change Real.exp (-θ (Sum.inr ω)) / S *
      Real.exp (θ (Sum.inl k) + Real.log (D.p k ω) + θ (Sum.inr ω)) =
        Real.exp (θ (Sum.inl k)) / S * D.p k ω
    rw [Real.exp_add, Real.exp_add, Real.exp_log (D.price_pos k ω), Real.exp_neg]
    have := (Real.exp_pos (θ (Sum.inr ω))).ne'
    field_simp

/-- **Theorem 8.6** (Chambers-Echenique, p. 123; Echenique and Saito), with SARSEU for doubly
balanced sequences. The following are equivalent: (I) the dataset is weakly SEU rationalizable;
(II) there are a probability measure `μ` with full support, multipliers `lam k > 0` and numbers
`U k ω` such that `U k ω' ≤ U l ω + lam l * (p l ω / μ ω) * (x k ω' - x l ω)`; (III) the dataset
satisfies SARSEU. -/
theorem theorem_8_6 [Fintype Ω] [Nonempty Ω] [Finite κ] :
    [SEURationalizable D,
      ∃ μ ∈ probSimplex Ω, (∀ ω, 0 < μ ω) ∧ ∃ lam U, StateAfriat μ D lam U,
      SARSEU D].TFAE := by
  tfae_have 1 → 3 := sarseu_of_seu
  tfae_have 3 → 2 := fun h =>
    let ⟨μ, hμ, hpos, h'⟩ := multipliers_of_sarseu h
    ⟨μ, hμ, hpos, (remark_8_4 hpos).1 h'⟩
  tfae_have 2 → 1 := fun ⟨μ, hμ, hpos, h⟩ =>
    ⟨μ, hμ, (eu_iff_multipliers hμ hpos).2 ((remark_8_4 hpos).2 h)⟩
  tfae_finish

/-- The printed axiom implies SARSEU. -/
theorem SARSEUPrinted.sarseu (h : SARSEUPrinted D) : SARSEU D := fun n s _ hd => h n s hd

/-- One observation: the bundle `(2, 1)` at prices `(2, 1)`. -/
def singleData : StateDataset (Fin 1) (Fin 2) where
  x := ![![2, 1]]
  p := ![![2, 1]]
  mem := by
    intro k ω
    fin_cases k
    fin_cases ω <;> norm_num
  price_pos := by
    intro k ω
    fin_cases k
    fin_cases ω <;> norm_num

/-- With probabilities `(2/3, 1/3)`, proportional to the prices, a risk neutral agent is indifferent
between all bundles of the same cost. -/
theorem singleData_seu : SEURationalizable singleData := by
  refine ⟨![2 / 3, 1 / 3], ⟨fun ω => ?_, ?_⟩, fun z => z, isRiskAverseUtility_id,
    fun k y _ h => ?_⟩
  · fin_cases ω <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · fin_cases k
    simp only [singleData, dotProduct, Fin.sum_univ_two, expectedUtility] at h ⊢
    norm_num at h ⊢
    linarith

/-- **Theorem 8.6 is false as printed** (pp. 122-123): one observation that is SEU rationalizable
violates the axiom that is printed as SARSEU. The sequence with the single pair `(2, 1)` has the
price ratio `2`. It is balanced, so the axiom for balanced sequences is not necessary either. -/
theorem theorem_8_6_printed_false :
    ∃ D : StateDataset (Fin 1) (Fin 2), SEURationalizable D ∧ ¬ SARSEUPrinted D ∧
      ¬ ∀ (n : ℕ) (s : Fin n → (Fin 1 × Fin 2) × (Fin 1 × Fin 2)), Balanced s → Descending D s →
        ∏ i, D.p (s i).1.1 (s i).1.2 / D.p (s i).2.1 (s i).2.2 ≤ 1 := by
  have hd : Descending singleData fun _ : Fin 1 => (((0 : Fin 1), (0 : Fin 2)), ((0 : Fin 1),
      (1 : Fin 2))) := fun i => by norm_num [singleData]
  refine ⟨singleData, singleData_seu, fun h => ?_, fun h => ?_⟩
  · have := h 1 _ hd
    norm_num [singleData] at this
  · have := h 1 _ (fun k => rfl) hd
    norm_num [singleData] at this

/-- Theorem 8.6 at work: the dataset `topData` satisfies all three statements, and the dataset
`epsteinData`, which satisfies GARP, violates all three. -/
theorem theorem_8_6_instance : SARSEU topData ∧ ¬ SARSEU epsteinData := by
  have hp : ∀ ω : Fin 2, (0 : ℝ) < (fun _ => 1 / 2 : Fin 2 → ℝ) ω := fun _ => by norm_num
  have hμ : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ probSimplex (Fin 2) :=
    ⟨fun ω => (hp ω).le, by norm_num⟩
  refine ⟨sarseu_of_seu ⟨_, hμ, (eu_iff_multipliers hμ hp).2 ⟨_, _, topData_multipliers⟩⟩,
    fun h => theorem_8_5_instance.2 (claim_8_2_seu_sophisticated_data ?_)⟩
  exact (theorem_8_6.out 1 3).2 h

/-- **Claim** (p. 127): Theorem 8.6 is Theorem 8.3 with an existential quantifier over the
probability measure, which can be taken with full support. -/
theorem claim_8_5_exists_known [Fintype Ω] [Nonempty Ω] [Finite κ] :
    SEURationalizable D ↔ ∃ μ ∈ probSimplex Ω, (∀ ω, 0 < μ ω) ∧ SAREU μ D := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hpos, lam, v, h'⟩ := multipliers_of_sarseu (sarseu_of_seu h)
    exact ⟨μ, hμ, hpos, h'.sareu hpos⟩
  · rintro ⟨μ, hμ, hpos, h⟩
    exact ⟨μ, hμ, ((theorem_8_3 hμ hpos).out 1 3).2 h⟩

/-! ### Additive separability -/

/-- A preference on `ℝ₊^Ω` is additively separable in the sense of Section 4.2.2 (p. 64): it is
represented by `∑ u(x_ω)` with one function `u` for all components. -/
def CommonAdditive [Fintype Ω] (R : BundleRelation Ω) : Prop :=
  ∃ u : ℝ → ℝ, ∀ x y : {x : Ω → ℝ | 0 ≤ x}, R x y ↔ ∑ ω, u (y.1 ω) ≤ ∑ ω, u (x.1 ω)

/-- Additive separability across states: a representation `∑ w_ω(x_ω)`. -/
def StateAdditive [Fintype Ω] (R : BundleRelation Ω) : Prop :=
  ∃ w : Ω → ℝ → ℝ, ∀ x y : {x : Ω → ℝ | 0 ≤ x}, R x y ↔ ∑ ω, w ω (y.1 ω) ≤ ∑ ω, w ω (x.1 ω)

/-- **Claim** (p. 122), corrected: subjective expected utility is a special case of additive
separability with functions that depend on the state. If all states are equally probable, it is a
special case of the model of Section 4.2.2. -/
theorem claim_8_2_seu_additive [Fintype Ω] (μ : Ω → ℝ) (u : ℝ → ℝ) :
    StateAdditive (fun x y : {x : Ω → ℝ | 0 ≤ x} =>
        expectedUtility μ u y ≤ expectedUtility μ u x) ∧
      ((∀ ω ω', μ ω = μ ω') → CommonAdditive fun x y : {x : Ω → ℝ | 0 ≤ x} =>
        expectedUtility μ u y ≤ expectedUtility μ u x) := by
  refine ⟨⟨fun ω z => μ ω * u z, fun x y => Iff.rfl⟩, fun h => ?_⟩
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨u, fun x y => by simp [expectedUtility]⟩
  · refine ⟨fun z => μ ω₀ * u z, fun x y => ?_⟩
    simp only [expectedUtility, fun ω => h ω ω₀]

/-- The claim of p. 122 is **false as printed**, for the definition of additive separability in
Section 4.2.2, where the utility function is the same for all components: risk neutrality with
probabilities `(2/3, 1/3)` is not additively separable in that sense. -/
theorem claim_8_2_additive_printed_false :
    ∃ μ ∈ probSimplex (Fin 2), ∃ u, IsRiskAverseUtility u ∧
      ¬ CommonAdditive fun x y : {x : Fin 2 → ℝ | 0 ≤ x} =>
        expectedUtility μ u y ≤ expectedUtility μ u x := by
  refine ⟨![2 / 3, 1 / 3], ⟨fun ω => ?_, by norm_num [Fin.sum_univ_two]⟩, fun z => z,
    isRiskAverseUtility_id, ?_⟩
  · fin_cases ω <;> norm_num
  · rintro ⟨u, hu⟩
    have h1 := (hu ⟨![0, 1], fun ω => by fin_cases ω <;> norm_num⟩
      ⟨![1, 0], fun ω => by fin_cases ω <;> norm_num⟩).2
      (by simp [Fin.sum_univ_two, add_comm])
    norm_num [expectedUtility, Fin.sum_univ_two] at h1

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Acts, null states and monotone preferences

Chambers and Echenique, *Revealed Preference Theory*, Section 8.3, pp. 123-124: definitions.

An act is a function `f : Ω → X` from a finite set of states to an arbitrary set of payoffs. A
payoff `x` is identified with the constant act `constAct x`, and a relation `R` on acts ranks
payoffs through constant acts (`constRank R`). Null states and monotonicity are those of p. 124:
null states are defined from the relation itself, and the strict part of monotonicity asks for a
strict improvement in a state that is not null.

The set `Δ(Ω)` of priors is `probSimplex Ω`. It is empty when `Ω` is.
-/

namespace CE.Uncertainty

open CE.Foundations

variable {Ω X : Type*}

/-- The **constant act** with payoff `x`, p. 124. -/
def constAct (Ω : Type*) {X : Type*} (x : X) : Ω → X := fun _ => x

/-- The ranking of payoffs through constant acts, p. 124. -/
def constRank (R : (Ω → X) → (Ω → X) → Prop) (x y : X) : Prop := R (constAct Ω x) (constAct Ω y)

/-- State `ω` is **null** (p. 124): `xωf ∼ yωf` for all payoffs `x, y` and all acts `f`. The act
`xωf` is `Function.update f ω x`. -/
def NullState [DecidableEq Ω] (R : (Ω → X) → (Ω → X) → Prop) (ω : Ω) : Prop :=
  ∀ (x y : X) (f : Ω → X), IndiffPart R (Function.update f ω x) (Function.update f ω y)

/-- **Monotonicity** (p. 124): an act that is at least as good state by state is at least as good,
and better if it is better in some state that is not null. -/
def MonotoneActs [DecidableEq Ω] (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∀ f g : Ω → X, (∀ ω, constRank R (f ω) (g ω)) → R f g ∧
    ((∃ ω, ¬ NullState R ω ∧ StrictPart (constRank R) (f ω) (g ω)) → StrictPart R f g)

/-- The expected utility of the act `f` for the utility `u` and the prior `p`. -/
def seuValue [Fintype Ω] (u : X → ℝ) (p : Ω → ℝ) (f : Ω → X) : ℝ := ∑ ω, u (f ω) * p ω

/-- The relation on acts given by expected utility for `u` and `p`. -/
def seuRel [Fintype Ω] (u : X → ℝ) (p : Ω → ℝ) (f g : Ω → X) : Prop :=
  seuValue u p g ≤ seuValue u p f

/-- `R` is a **subjective expected utility preference** (p. 124). -/
def IsSEUPreference [Fintype Ω] (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧ ∀ f g, R f g ↔ seuRel u p f g

variable {R : (Ω → X) → (Ω → X) → Prop}

theorem constRank_isPreference (hR : IsPreference R) : IsPreference (constRank R) :=
  ⟨fun _ _ => hR.complete _ _, fun _ _ _ => hR.trans _ _ _⟩

/-! ### Null states -/

/-- Changing the payoffs of an act in null states only is a matter of indifference. -/
theorem act_indiff_of_null [Finite Ω] [DecidableEq Ω] (hR : IsPreference R) {f g : Ω → X}
    (h : ∀ ω, ¬ NullState R ω → f ω = g ω) : IndiffPart R f g := by
  have hI := claim_1_2_indiffPart hR
  have key : ∀ S : Finset Ω, (∀ ω ∈ S, NullState R ω) →
      IndiffPart R (fun ω => if ω ∈ S then f ω else g ω) g := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => by simpa using hI.refl g
    | insert a S ha ih =>
      intro hS
      refine hI.trans _ _ _ ?_ (ih fun ω hω => hS ω (Finset.mem_insert_of_mem hω))
      have h1 := hS a (Finset.mem_insert_self a S) (f a) (g a) fun ω => if ω ∈ S then f ω else g ω
      convert h1 using 1 <;> funext ω <;> by_cases hω : ω = a
      · subst hω; simp
      · simp [hω]
      · subst hω; simp [ha]
      · simp [hω]
  classical
  cases nonempty_fintype Ω
  have h2 := key (Finset.univ.filter fun ω => NullState R ω) (by simp)
  convert h2 using 1
  funext ω
  by_cases hω : NullState R ω
  · simp [hω]
  · simp [hω, h ω hω]

/-- Every state is null exactly when the preference is indifferent between all acts. -/
theorem claim_8_3_all_null_iff [Finite Ω] [DecidableEq Ω] (hR : IsPreference R) :
    (∀ ω, NullState R ω) ↔ ∀ f g, R f g :=
  ⟨fun h _ _ => (act_indiff_of_null hR fun ω hω => absurd (h ω) hω).1,
    fun h _ _ _ _ => ⟨h _ _, h _ _⟩⟩

/-- Under monotonicity, an act that is strictly better than another is strictly better in some
state that is not null (first step of the proof of Theorem 8.7, p. 124). -/
theorem claim_8_3_exists_better_state [Finite Ω] [DecidableEq Ω] (hR : IsPreference R)
    (hm : MonotoneActs R) {f g : Ω → X} (h : StrictPart R f g) :
    ∃ ω, ¬ NullState R ω ∧ StrictPart (constRank R) (f ω) (g ω) := by
  classical
  by_contra hn
  push Not at hn
  have h1 : IndiffPart R (fun ω => if NullState R ω then f ω else g ω) g :=
    act_indiff_of_null hR fun ω hω => by simp [hω]
  refine h.2 (hR.trans _ _ _ h1.2 (hm _ _ fun ω => ?_).1)
  by_cases hω : NullState R ω
  · simpa [hω] using (constRank_isPreference hR).refl (f ω)
  · simpa [hω] using (constRank_isPreference hR).complete.not_strictPart_iff.1 (hn ω hω)

/-- Under monotonicity, if some state is not null then some payoff is strictly better than some
other one. -/
theorem claim_8_3_exists_better_payoff [Finite Ω] [DecidableEq Ω] (hR : IsPreference R)
    (hm : MonotoneActs R) {ω : Ω} (h : ¬ NullState R ω) :
    ∃ x y, StrictPart (constRank R) x y := by
  by_contra hn
  push Not at hn
  have hall : ∀ x y, constRank R x y :=
    fun x y => (constRank_isPreference hR).complete.not_strictPart_iff.1 (hn y x)
  exact h ((claim_8_3_all_null_iff hR).2 (fun f g => (hm f g fun _ => hall _ _).1) ω)

/-- An extreme case: total indifference satisfies monotonicity, and all
states are null. -/
theorem monotoneActs_total [DecidableEq Ω] :
    MonotoneActs (fun _ _ : Ω → X => True) ∧
      ∀ ω, NullState (fun _ _ : Ω → X => True) ω :=
  ⟨fun _ _ _ => ⟨trivial, fun ⟨_, _, h⟩ => absurd trivial h.2⟩, fun _ _ _ _ => ⟨trivial, trivial⟩⟩

/-! ### Subjective expected utility preferences -/

variable [Fintype Ω] {u : X → ℝ} {p : Ω → ℝ}

/-- A point mass is a prior. -/
theorem single_mem_probSimplex [DecidableEq Ω] (ω : Ω) : Pi.single ω 1 ∈ probSimplex Ω := by
  refine ⟨fun ω' => ?_, by simp⟩
  by_cases h : ω' = ω
  · subst h; simp
  · simp [h]

theorem seuRel_represents (u : X → ℝ) (p : Ω → ℝ) : Represents (seuValue u p) (seuRel u p) :=
  fun _ _ => Iff.rfl

/-- A subjective expected utility preference is a preference relation. -/
theorem IsSEUPreference.isPreference (h : IsSEUPreference R) : IsPreference R := by
  obtain ⟨u, p, -, h⟩ := h
  exact Represents.isPreference (u := seuValue u p) h

theorem seuValue_constAct (hp : p ∈ probSimplex Ω) (x : X) :
    seuValue u p (constAct Ω x) = u x := by
  simp only [seuValue, constAct]
  rw [← Finset.mul_sum, hp.2, mul_one]

/-- Subjective expected utility ranks constant acts by the utility of their payoffs. -/
theorem seuRel_constRank (hp : p ∈ probSimplex Ω) : Represents u (constRank (seuRel u p)) := by
  intro x y
  rw [constRank, seuRel, seuValue_constAct hp, seuValue_constAct hp]

theorem seuValue_update_sub [DecidableEq Ω] (ω : Ω) (x y : X) (f : Ω → X) :
    seuValue u p (Function.update f ω x) - seuValue u p (Function.update f ω y) =
      (u x - u y) * p ω := by
  rw [seuValue, seuValue, ← Finset.sum_sub_distrib, Finset.sum_eq_single ω]
  · simp [sub_mul]
  · intro b _ hb
    simp [hb]
  · exact fun h => absurd (Finset.mem_univ ω) h

/-- For subjective expected utility a state is null iff its probability is zero or the utility
function is constant. -/
theorem claim_8_3_seu_null_iff [DecidableEq Ω] (ω : Ω) :
    NullState (seuRel u p) ω ↔ p ω = 0 ∨ ∀ x y, u x = u y := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨hp, x, y, hxy⟩ := hn
    have h1 := h x y (constAct Ω x)
    have h2 := seuValue_update_sub (u := u) (p := p) ω x y (constAct Ω x)
    rw [le_antisymm h1.2 h1.1, sub_self] at h2
    exact mul_ne_zero (sub_ne_zero.2 hxy) hp h2.symm
  · intro h x y f
    have h2 := seuValue_update_sub (u := u) (p := p) ω x y f
    have h3 : (u x - u y) * p ω = 0 := by
      rcases h with h | h
      · rw [h, mul_zero]
      · rw [h x y, sub_self, zero_mul]
    rw [h3, sub_eq_zero] at h2
    exact ⟨h2.ge, h2.le⟩

theorem seuRel_monotone [DecidableEq Ω] (hp : p ∈ probSimplex Ω) :
    MonotoneActs (seuRel u p) := by
  have hc := seuRel_constRank (u := u) hp
  intro f g h
  have hle : ∀ ω ∈ Finset.univ, u (g ω) * p ω ≤ u (f ω) * p ω :=
    fun ω _ => mul_le_mul_of_nonneg_right ((hc _ _).1 (h ω)) (hp.1 ω)
  refine ⟨Finset.sum_le_sum hle, ?_⟩
  rintro ⟨ω, hω, hs⟩
  rw [claim_8_3_seu_null_iff] at hω
  push Not at hω
  refine (seuRel_represents u p).strict_iff.2 (Finset.sum_lt_sum hle ⟨ω, Finset.mem_univ ω, ?_⟩)
  exact mul_lt_mul_of_pos_right (hc.strict_iff.1 hs) (lt_of_le_of_ne (hp.1 ω) (Ne.symm hω.1))

/-- Subjective expected utility preferences satisfy monotonicity. -/
theorem claim_8_3_seu_monotone [DecidableEq Ω] (h : IsSEUPreference R) : MonotoneActs R := by
  obtain ⟨u, p, hp, h⟩ := h
  obtain rfl : R = seuRel u p := funext fun f => funext fun g => propext (h f g)
  exact seuRel_monotone hp

/-- Without states there is no subjective expected utility preference: there is no probability
measure on the empty set. -/
theorem claim_8_3_no_states [IsEmpty Ω] (R : (Ω → X) → (Ω → X) → Prop) :
    ¬ IsSEUPreference R := by
  rintro ⟨u, p, hp, -⟩
  simpa using hp.2

/-- A concrete case: two states, one of them null, payoffs on the real line. -/
theorem monotoneActs_instance : ∃ R : (Bool → ℝ) → (Bool → ℝ) → Prop, IsSEUPreference R ∧
    IsPreference R ∧ MonotoneActs R ∧ NullState R false ∧ ¬ NullState R true ∧
      StrictPart (constRank R) 1 0 := by
  have hp : (fun b : Bool => if b then (1 : ℝ) else 0) ∈ probSimplex Bool :=
    ⟨fun b => by cases b <;> simp, by simp⟩
  have hs : IsSEUPreference (seuRel (fun x : ℝ => x) fun b : Bool => if b then (1 : ℝ) else 0) :=
    ⟨_, _, hp, fun _ _ => Iff.rfl⟩
  refine ⟨_, hs, hs.isPreference, claim_8_3_seu_monotone hs, ?_, ?_, ?_⟩
  · rw [claim_8_3_seu_null_iff]
    exact Or.inl (by simp)
  · rw [claim_8_3_seu_null_iff]
    push Not
    exact ⟨by simp, 1, 0, one_ne_zero⟩
  · exact (seuRel_constRank hp).strict_iff.2 zero_lt_one

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Börgers' theorem: one choice cannot separate monotonicity from expected utility

Chambers and Echenique, *Revealed Preference Theory*, Section 8.3, pp. 124-125, and the reference
remark on p. 128: Theorem 8.7, and the stronger claim that the expected utility preference can be
chosen with the same null states and the same ranking of constant acts.

The proof here is direct instead of by induction on the number of states. Let `V` be a function of
payoffs that rises by at least one whenever a payoff of the chosen act `f*` is compared with a
strictly worse payoff, and let `L = log (|Ω| + 1)`. With `u = -exp (-L V)` and a prior proportional
to `exp (L V (f* ω))` every state contributes `-1` to the (unnormalised) utility of `f*`, and any
`g` that is worse in one state contributes less than `-|Ω|` there. For `V` one can take the number
of states whose payoff under `f*` is weakly below the given payoff, plus any function that is
weakly increasing in the ranking of payoffs. So the budget need not be finite, and the payoff set
is arbitrary.

The state space must be nonempty (`theorem_8_7_no_states`). The same null states can always be had;
the same ranking of constant acts exactly when that ranking has a utility
(`claim_8_5_same_constants_iff`), so not always when the payoff set is uncountable
(`claim_8_5_same_constants_printed_false`).
-/

namespace CE.Uncertainty

open CE.Foundations

variable {Ω X : Type*} [Fintype Ω]

/-! ### The direct construction -/

/-- The unnormalised prior: `exp (L V (f* ω))` on the states in `N`, zero elsewhere. -/
noncomputable def completeWeight (N : Set Ω) (a : Ω → ℝ) (ω : Ω) : ℝ := by
  classical exact if ω ∈ N then Real.exp (Real.log (Fintype.card Ω + 1) * a ω) else 0

theorem completeWeight_nonneg (N : Set Ω) (a : Ω → ℝ) (ω : Ω) : 0 ≤ completeWeight N a ω := by
  unfold completeWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem completeWeight_eq_zero (N : Set Ω) (a : Ω → ℝ) (ω : Ω) :
    completeWeight N a ω = 0 ↔ ω ∉ N := by
  unfold completeWeight
  split_ifs with h
  · simp [h, (Real.exp_pos _).ne']
  · simp [h]

theorem completeWeight_sum_pos {N : Set Ω} (hN : N.Nonempty) (a : Ω → ℝ) :
    0 < ∑ ω, completeWeight N a ω := by
  obtain ⟨ω, hω⟩ := hN
  refine Finset.sum_pos' (fun ω _ => completeWeight_nonneg N a ω) ⟨ω, Finset.mem_univ ω, ?_⟩
  exact lt_of_le_of_ne (completeWeight_nonneg N a ω)
    (Ne.symm fun h => (completeWeight_eq_zero N a ω).1 h hω)

/-- The numerical core: if `b` is lower than `a` by at least one at some state of `N`, the expected
value of `-exp (-L b)` is below that of `-exp (-L a)`. -/
theorem completeWeight_lt (N : Set Ω) (a b : Ω → ℝ) {ω₀ : Ω} (h₀ : ω₀ ∈ N)
    (h : b ω₀ + 1 ≤ a ω₀) :
    ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * b ω)) * completeWeight N a ω <
      ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * a ω)) * completeWeight N a ω := by
  have hK : (0 : ℝ) < Fintype.card Ω + 1 := by positivity
  have hL : 0 ≤ Real.log (Fintype.card Ω + 1) := Real.log_nonneg (by simp)
  have h1 : ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * b ω)) * completeWeight N a ω ≤
      -(Fintype.card Ω + 1 : ℝ) := by
    have h2 : -Real.exp (-(Real.log (Fintype.card Ω + 1) * b ω₀)) * completeWeight N a ω₀ ≤
        -(Fintype.card Ω + 1 : ℝ) := by
      rw [completeWeight, ite_eq_left h₀, neg_mul, ← Real.exp_add, neg_le_neg_iff]
      calc (Fintype.card Ω + 1 : ℝ) = Real.exp (Real.log (Fintype.card Ω + 1)) :=
            (Real.exp_log hK).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    refine le_trans ?_ h2
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀)]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun ω _ => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos _).le)
      (completeWeight_nonneg N a ω)
  have h3 : -(Fintype.card Ω : ℝ) ≤
      ∑ ω, -Real.exp (-(Real.log (Fintype.card Ω + 1) * a ω)) * completeWeight N a ω := by
    have : ∀ ω ∈ Finset.univ, (-1 : ℝ) ≤
        -Real.exp (-(Real.log (Fintype.card Ω + 1) * a ω)) * completeWeight N a ω := by
      intro ω _
      unfold completeWeight
      split_ifs
      · rw [neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      · simp
    calc -(Fintype.card Ω : ℝ) = ∑ _ω : Ω, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum this
  linarith

/-- The construction as a statement about expected utility: `V` ranks payoffs, and every act in `F`
other than `f*` is worse than `f*` by at least one unit of `V` in some state of `N`. Then an
increasing transform of `V` and a prior with support `N` make `f*` the unique best act of `F`. -/
theorem complete_class_core {N : Set Ω} (hN : N.Nonempty) (V : X → ℝ) (fs : Ω → X)
    (F : Set (Ω → X)) (h : ∀ g ∈ F, g ≠ fs → ∃ ω ∈ N, V (g ω) + 1 ≤ V (fs ω)) :
    ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧ (∀ ω, p ω = 0 ↔ ω ∉ N) ∧
      (∀ x y, u y ≤ u x ↔ V y ≤ V x) ∧
      ∀ g ∈ F, g ≠ fs → StrictPart (seuRel u p) fs g := by
  obtain ⟨ω₁, -⟩ := id hN
  have hL : 0 < Real.log (Fintype.card Ω + 1) := by
    refine Real.log_pos ?_
    have : 0 < Fintype.card Ω := Fintype.card_pos_iff.2 ⟨ω₁⟩
    have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast this
    linarith
  set q := completeWeight N fun ω => V (fs ω) with hq
  have hZ : 0 < ∑ ω, q ω := completeWeight_sum_pos hN _
  refine ⟨fun x => -Real.exp (-(Real.log (Fintype.card Ω + 1) * V x)),
    fun ω => q ω / ∑ ω', q ω', ⟨fun ω => div_nonneg (completeWeight_nonneg _ _ _) hZ.le, ?_⟩,
    fun ω => ?_, fun x y => ?_, fun g hg hne => ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · rw [div_eq_zero_iff, or_iff_left hZ.ne']
    exact completeWeight_eq_zero N _ ω
  · rw [neg_le_neg_iff, Real.exp_le_exp, neg_le_neg_iff, mul_le_mul_iff_right₀ hL]
  · obtain ⟨ω, hω, hlt⟩ := h g hg hne
    refine (seuRel_represents _ _).strict_iff.2 ?_
    unfold seuValue
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, ← Finset.sum_div]
    exact div_lt_div_of_pos_right
      (completeWeight_lt N (fun ω => V (fs ω)) (fun ω => V (g ω)) hω hlt) hZ

/-- The number of states whose payoff under `fs` is weakly below `x`. -/
noncomputable def payoffRank (Q : X → X → Prop) (fs : Ω → X) (x : X) : ℝ := by
  classical exact ((Finset.univ.filter fun ω => Q x (fs ω)).card : ℝ)

theorem payoffRank_mono {Q : X → X → Prop} (hQ : IsPreference Q) (fs : Ω → X) {x y : X}
    (h : Q x y) : payoffRank Q fs y ≤ payoffRank Q fs x := by
  classical
  unfold payoffRank
  refine Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact hQ.trans _ _ _ h hω

theorem payoffRank_strict {Q : X → X → Prop} (hQ : IsPreference Q) (fs : Ω → X) {x : X} {ω : Ω}
    (h : StrictPart Q (fs ω) x) : payoffRank Q fs x + 1 ≤ payoffRank Q fs (fs ω) := by
  classical
  unfold payoffRank
  have : (Finset.univ.filter fun ω' => Q x (fs ω')) ⊂
      Finset.univ.filter fun ω' => Q (fs ω) (fs ω') := by
    refine Finset.ssubset_iff_of_subset (fun ω' hω' => ?_) |>.2 ⟨ω, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
      exact hQ.trans _ _ _ h.1 hω'
    · simpa using hQ.refl _
    · simpa using h.2
  exact_mod_cast Finset.card_lt_card this

/-- The stronger induction hypothesis in the proof of Theorem 8.7 (p. 124), without its unnecessary
finiteness: only a ranking `Q` of payoffs is used, and `f*` need only be strictly better than each
other act in some state. The prior can be taken with full support. -/
theorem claim_8_3_induction_hypothesis [Nonempty Ω] {Q : X → X → Prop} (hQ : IsPreference Q)
    {G : Set (Ω → X)} {gs : Ω → X} (h : ∀ g ∈ G \ {gs}, ∃ ω, StrictPart Q (gs ω) (g ω)) :
    ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧ (∀ ω, 0 < p ω) ∧
      ∀ g ∈ G \ {gs}, seuValue u p g < seuValue u p gs := by
  obtain ⟨u, p, hp, hp0, -, hb⟩ := complete_class_core (N := Set.univ) Set.univ_nonempty
    (payoffRank Q gs) gs G fun g hg hne => by
      obtain ⟨ω, hω⟩ := h g ⟨hg, hne⟩
      exact ⟨ω, Set.mem_univ ω, payoffRank_strict hQ gs hω⟩
  refine ⟨u, p, hp, fun ω => lt_of_le_of_ne (hp.1 ω) (Ne.symm fun h0 => (hp0 ω).1 h0 trivial),
    fun g hg => (seuRel_represents u p).strict_iff.1 (hb g hg.1 hg.2)⟩

/-! ### Theorem 8.7 and the remark on p. 128 -/

variable [DecidableEq Ω] {R : (Ω → X) → (Ω → X) → Prop}

/-- The general form of Theorem 8.7 and of the remark on p. 128. Let `R` be a monotonic preference
for which `f*` is strictly better than all other acts of `F`, where `F` and the payoff set are
arbitrary, and let `w` be weakly increasing in the ranking of payoffs. Then there are `u` and `p`
whose expected utility makes `f*` the unique best act of `F`, has the same null states as `R`,
never reverses the ranking of constant acts, and is strict wherever `w` is. -/
theorem complete_class_general [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F, g ≠ fs → StrictPart R fs g)
    {w : X → ℝ} (hw : ∀ x y, constRank R x y → w y ≤ w x) :
    ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧
      (∀ g ∈ F, g ≠ fs → StrictPart (seuRel u p) fs g) ∧
      (∀ ω, NullState (seuRel u p) ω ↔ NullState R ω) ∧
      (∀ x y, constRank R x y → u y ≤ u x) ∧ ∀ x y, w y < w x → u y < u x := by
  classical
  have hQ := (constRank_isPreference hR)
  by_cases hN : ∃ ω, ¬ NullState R ω
  · obtain ⟨x₀, y₀, h₀⟩ := claim_8_3_exists_better_payoff hR hm hN.choose_spec
    let bit : X → ℝ := fun x => if constRank R x x₀ then 1 else 0
    have hbit : ∀ x y, constRank R x y → bit y ≤ bit x := by
      intro x y hxy
      simp only [bit]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hQ.trans _ _ _ hxy h1) h2
      · exact zero_le_one
      · exact le_rfl
    let V : X → ℝ := fun x => payoffRank (constRank R) fs x + bit x + w x
    have hV : ∀ x y, constRank R x y → V y ≤ V x := fun x y hxy =>
      add_le_add (add_le_add (payoffRank_mono hQ fs hxy) (hbit x y hxy)) (hw x y hxy)
    obtain ⟨u, p, hp, hp0, hu, hb⟩ := complete_class_core (N := {ω | ¬ NullState R ω}) hN V fs F
      fun g hg hne => by
        obtain ⟨ω, hω, hs⟩ := claim_8_3_exists_better_state hR hm (h g hg hne)
        refine ⟨ω, hω, ?_⟩
        have h1 := payoffRank_strict hQ fs hs
        have h2 := hbit _ _ hs.1
        have h3 := hw _ _ hs.1
        simp only [V]
        linarith
    refine ⟨u, p, hp, hb, fun ω => ?_, fun x y hxy => (hu x y).2 (hV x y hxy), fun x y hxy => ?_⟩
    · rw [claim_8_3_seu_null_iff, hp0, or_iff_left]
      · simp
      · intro hc
        have h1 : V x₀ ≤ V y₀ := (hu y₀ x₀).1 (hc x₀ y₀).le
        have h2 := payoffRank_mono hQ fs h₀.1
        have h3 := hw _ _ h₀.1
        have h4 : bit x₀ = 1 := ite_eq_left (hQ.refl x₀)
        have h5 : bit y₀ = 0 := ite_eq_right h₀.2
        simp only [V] at h1
        linarith
    · rw [← not_le, hu, not_le]
      have hyx : constRank R x y := by
        by_contra hn
        exact absurd (hw y x ((hQ.complete x y).resolve_left hn)) (not_le.2 hxy)
      have h2 := payoffRank_mono hQ fs hyx
      have h3 := hbit _ _ hyx
      simp only [V]
      linarith
  · push Not at hN
    have hall := (claim_8_3_all_null_iff hR).1 hN
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    refine ⟨fun _ => 0, Pi.single ω₀ 1, single_mem_probSimplex ω₀,
      fun g hg hne => absurd (hall g fs) (h g hg hne).2,
      fun ω => iff_of_true ((claim_8_3_seu_null_iff ω).2 (Or.inr fun _ _ => rfl)) (hN ω),
      fun _ _ _ => le_rfl, fun x y hxy => absurd (hw y x (hall _ _)) (not_le.2 hxy)⟩

/-- **Theorem 8.7** (Börgers; Chambers-Echenique, p. 124). If a monotonic preference relation ranks
`f*` strictly above all other acts of the finite set `F`, then so does some subjective expected
utility preference. -/
theorem theorem_8_7 [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R) {F : Set (Ω → X)}
    (_hF : F.Finite) {fs : Ω → X} (_hfs : fs ∈ F) (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ ∀ g ∈ F \ {fs}, StrictPart R' fs g := by
  obtain ⟨u, p, hp, hb, -⟩ := complete_class_general hR hm (F := F) (fs := fs)
    (fun g hg hne => h g ⟨hg, hne⟩) (w := fun _ => 0) fun _ _ _ => le_rfl
  exact ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2⟩

/-- Theorem 8.7 without finiteness of `F`. -/
theorem theorem_8_7_infinite [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ ∀ g ∈ F \ {fs}, StrictPart R' fs g := by
  obtain ⟨u, p, hp, hb, -⟩ := complete_class_general hR hm (F := F) (fs := fs)
    (fun g hg hne => h g ⟨hg, hne⟩) (w := fun _ => 0) fun _ _ _ => le_rfl
  exact ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2⟩

/-- **Reference to Theorem 8.7** (p. 128), null states: for arbitrary payoffs the expected utility
preference can be chosen with the same null states, and without reversing any comparison of
constant acts. -/
theorem claim_8_5_same_null_states [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ (∀ g ∈ F \ {fs}, StrictPart R' fs g) ∧
      (∀ ω, NullState R' ω ↔ NullState R ω) ∧ ∀ x y, constRank R x y → constRank R' x y := by
  obtain ⟨u, p, hp, hb, hn, hc, -⟩ := complete_class_general hR hm (F := F) (fs := fs)
    (fun g hg hne => h g ⟨hg, hne⟩) (w := fun _ => 0) fun _ _ _ => le_rfl
  exact ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2, hn,
    fun x y hxy => (seuRel_constRank hp x y).2 (hc x y hxy)⟩

/-- **Reference to Theorem 8.7** (p. 128), corrected: the expected utility preference can be chosen
with the same null states *and* the same ranking of constant acts iff that ranking has a utility
function. -/
theorem claim_8_5_same_constants_iff [Nonempty Ω] (hR : IsPreference R) (hm : MonotoneActs R)
    {F : Set (Ω → X)} {fs : Ω → X} (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    (∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ (∀ g ∈ F \ {fs}, StrictPart R' fs g) ∧
      (∀ ω, NullState R' ω ↔ NullState R ω) ∧ ∀ x y, constRank R' x y ↔ constRank R x y) ↔
      ∃ v : X → ℝ, Represents v (constRank R) := by
  constructor
  · rintro ⟨R', ⟨u, p, hp, hu⟩, -, -, hc⟩
    refine ⟨u, fun x y => ?_⟩
    rw [← hc, constRank, hu]
    exact seuRel_constRank hp x y
  · rintro ⟨v, hv⟩
    obtain ⟨u, p, hp, hb, hn, hc, hs⟩ := complete_class_general hR hm (F := F) (fs := fs)
      (fun g hg hne => h g ⟨hg, hne⟩) (w := v) fun x y => (hv x y).1
    refine ⟨_, ⟨u, p, hp, fun _ _ => Iff.rfl⟩, fun g hg => hb g hg.1 hg.2, hn, fun x y => ?_⟩
    rw [seuRel_constRank hp x y]
    refine ⟨fun hu => ?_, hc x y⟩
    by_contra hxy
    have hyx := (constRank_isPreference hR).complete.strictPart_iff.2 hxy
    exact absurd hu (not_le.2 (hs y x (hv.strict_iff.1 hyx)))

/-- **Reference to Theorem 8.7** (p. 128) for a finite or countable set of payoffs, where it holds
as printed. -/
theorem claim_8_5_same_constants [Nonempty Ω] [Countable X] (hR : IsPreference R)
    (hm : MonotoneActs R) {F : Set (Ω → X)} {fs : Ω → X}
    (h : ∀ g ∈ F \ {fs}, StrictPart R fs g) :
    ∃ R' : (Ω → X) → (Ω → X) → Prop, IsSEUPreference R' ∧ (∀ g ∈ F \ {fs}, StrictPart R' fs g) ∧
      (∀ ω, NullState R' ω ↔ NullState R ω) ∧ ∀ x y, constRank R' x y ↔ constRank R x y :=
  (claim_8_5_same_constants_iff hR hm h).2 (theorem_1_1_countable (constRank_isPreference hR))

/-! ### What fails -/

/-- The lexicographic order of the plane has no utility function. -/
theorem lexOrder_no_utility : ¬ ∃ v : ℝ ×ₗ ℝ → ℝ, Represents v fun x y => y ≤ x := by
  rintro ⟨v, hv⟩
  have hlt : ∀ x y : ℝ ×ₗ ℝ, y < x → v y < v x := fun x y hxy =>
    hv.strict_iff.1 ((strictPart_ge x y).2 hxy)
  have hq : ∀ a : ℝ, ∃ q : ℚ, v (toLex (a, 0)) < q ∧ (q : ℝ) < v (toLex (a, 1)) := fun a =>
    exists_rat_btwn (hlt _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, zero_lt_one⟩)))
  choose q hq1 hq2 using hq
  have hmono : StrictMono q := by
    intro a b hab
    have h1 : v (toLex (a, 1)) < v (toLex (b, 0)) :=
      hlt _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inl hab))
    exact_mod_cast (hq2 a).trans (h1.trans (hq1 b))
  exact not_countable (α := ℝ) hmono.injective.countable

/-- For one state, the preference on acts that compares payoffs in a linear order. -/
def lexActs (f g : Unit → ℝ ×ₗ ℝ) : Prop := g () ≤ f ()

theorem lexActs_isPreference : IsPreference lexActs :=
  ⟨fun f g => le_total (g ()) (f ()), fun _ _ _ hfg hgh => le_trans hgh hfg⟩

theorem lexActs_monotone : MonotoneActs lexActs :=
  fun _ _ h => ⟨h (), fun ⟨_, _, hs⟩ => hs⟩

/-- The remark on p. 128 is false as printed when the payoff set is uncountable: for lexicographic
payoffs the ranking of constant acts is not that of any subjective expected utility preference,
although the preference is monotonic and `f*` is strictly best in a set of two acts. -/
theorem claim_8_5_same_constants_printed_false :
    ∃ (R : (Unit → ℝ ×ₗ ℝ) → (Unit → ℝ ×ₗ ℝ) → Prop) (F : Set (Unit → ℝ ×ₗ ℝ))
      (fs : Unit → ℝ ×ₗ ℝ), IsPreference R ∧ MonotoneActs R ∧ F.Finite ∧ fs ∈ F ∧
        (F \ {fs}).Nonempty ∧ (∀ g ∈ F \ {fs}, StrictPart R fs g) ∧
        ¬ ∃ R' : (Unit → ℝ ×ₗ ℝ) → (Unit → ℝ ×ₗ ℝ) → Prop, IsSEUPreference R' ∧
          ∀ x y, constRank R' x y ↔ constRank R x y := by
  have hlt : (toLex (0, 0) : ℝ ×ₗ ℝ) < toLex (1, 0) :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inl zero_lt_one)
  refine ⟨lexActs, {fun _ => toLex (1, 0), fun _ => toLex (0, 0)}, fun _ => toLex (1, 0),
    lexActs_isPreference, lexActs_monotone, Set.toFinite _, Or.inl rfl,
    ⟨fun _ => toLex (0, 0), Or.inr rfl, fun h => hlt.ne (congrFun h ())⟩, ?_, ?_⟩
  · rintro g ⟨rfl | rfl, hg⟩
    · exact absurd rfl hg
    · exact ⟨hlt.le, not_le.2 hlt⟩
  · rintro ⟨R', ⟨u, p, hp, hu⟩, hc⟩
    refine lexOrder_no_utility ⟨u, fun x y => ?_⟩
    have h1 := hc x y
    rw [constRank, hu] at h1
    exact h1.symm.trans (seuRel_constRank hp x y)

/-- Theorem 8.7 needs a state: without states all its hypotheses can hold, but there is no
subjective expected utility preference at all. -/
theorem theorem_8_7_no_states : ∃ (R : (Empty → Bool) → (Empty → Bool) → Prop)
    (F : Set (Empty → Bool)) (fs : Empty → Bool), IsPreference R ∧ MonotoneActs R ∧ F.Finite ∧
      fs ∈ F ∧ (∀ g ∈ F \ {fs}, StrictPart R fs g) ∧
        ¬ ∃ R' : (Empty → Bool) → (Empty → Bool) → Prop, IsSEUPreference R' :=
  ⟨fun _ _ => True, Set.univ, fun e => e.elim, isPreference_true _, monotoneActs_total.1,
    Set.toFinite _, trivial, fun _ hg => absurd (Subsingleton.elim _ _) hg.2,
    fun ⟨_, h⟩ => claim_8_3_no_states _ h⟩

/-- In the last step of the proof (p. 125) the prior is said to be arbitrary. It must have full
support: for a constant `g*` and a prior that vanishes in the state where `g` is worse, no utility
function works. -/
theorem claim_8_3_arbitrary_prior_printed_false :
    ∃ (gs g : Bool → ℕ) (p : Bool → ℝ), (∀ ω ω', gs ω = gs ω') ∧ g true < gs true ∧
      p ∈ probSimplex Bool ∧ ∀ u : ℕ → ℝ, ¬ seuValue u p g < seuValue u p gs := by
  refine ⟨fun _ => 1, fun b => if b then 0 else 1, fun b => if b then 0 else 1,
    fun _ _ => rfl, by simp, ⟨fun b => by cases b <;> simp, by simp⟩, fun u => ?_⟩
  simp [seuValue]

/-- In the induction step (p. 125) large `δ` helps only if the prior `π*` on the states outside
`Ω*` has full support, which the induction hypothesis does not say. Here `g*` pays `0, 1, 1`, so
`Ω*` is the first state, `u*` is the identity, `π*` is concentrated on the second state, and `g`
pays `5, 5, -1`. The act `g` is worse than `X* = {0}` in the third state, but no `ε` and `δ` make
`g*` better than `g`. -/
theorem claim_8_3_zero_prior_printed_false (ε δ : ℝ) (_h0 : 0 < ε) (h1 : ε < 1) :
    ¬ seuValue (fun x : ℝ => if 0 ≤ x then x else x - δ) ![ε, (1 - ε) * 1, (1 - ε) * 0]
        ![5, 5, -1] <
      seuValue (fun x : ℝ => if 0 ≤ x then x else x - δ) ![ε, (1 - ε) * 1, (1 - ε) * 0]
        ![0, 1, 1] := by
  norm_num [seuValue, Fin.sum_univ_three]
  linarith

/-- A concrete case of Theorem 8.7 and the remark on p. 128: a monotonic preference on acts with
two states and three payoffs that is not an expected utility preference (`(1, 0) ≻ (0, 1)`, but
`(0, 2) ≻ (2, 0)`), and a choice from four acts. -/
theorem theorem_8_7_instance : ∃ (R : (Bool → Fin 3) → (Bool → Fin 3) → Prop)
    (F : Set (Bool → Fin 3)) (fs : Bool → Fin 3), IsPreference R ∧ MonotoneActs R ∧
      F.Finite ∧ fs ∈ F ∧ (F \ {fs}).Nonempty ∧ (∀ g ∈ F \ {fs}, StrictPart R fs g) ∧
      ¬ IsSEUPreference R := by
  let U : (Bool → Fin 3) → ℕ := fun f =>
    10 * min (f true).val (f false).val + 3 * ((f true).val + (f false).val) +
      (if f true = 1 ∧ f false = 0 then 1 else 0) + if f true = 0 ∧ f false = 2 then 1 else 0
  have hU : ∀ f g, (∀ ω, U (constAct Bool (g ω)) ≤ U (constAct Bool (f ω))) →
      U g ≤ U f ∧ ((∃ ω, U (constAct Bool (g ω)) < U (constAct Bool (f ω))) → U g < U f) := by
    decide
  refine ⟨fun f g => U g ≤ U f, {f | f = (fun _ => 1) ∨ f = (fun b => if b then 2 else 0) ∨
    f = (fun b => if b then 0 else 2) ∨ f = fun _ => 0}, fun _ => 1,
    ⟨fun f g => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩, fun f g h => ?_, Set.toFinite _,
    Or.inl rfl, ⟨fun _ => 0, by simp, by simp [funext_iff]⟩, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hU f g h
    refine ⟨h1, fun ⟨ω, _, hs⟩ => ?_⟩
    have := h2 ⟨ω, not_le.1 hs.2⟩
    exact ⟨this.le, not_le.2 this⟩
  · rintro g ⟨rfl | rfl | rfl | rfl, hg⟩
    · exact absurd rfl hg
    all_goals exact ⟨by decide, by decide⟩
  · rintro ⟨u, p, hp, h⟩
    have key : ∀ f g, U g < U f → seuValue u p g < seuValue u p f :=
      fun f g hfg => not_le.1 fun hn => absurd ((h g f).2 hn) (not_le.2 hfg)
    have h1 := key (fun b => if b then 1 else 0) (fun b => if b then 0 else 1) (by decide)
    have h2 := key (fun b => if b then 0 else 2) (fun b => if b then 2 else 0) (by decide)
    have h3 := key (constAct Bool 1) (constAct Bool 0) (by decide)
    have h4 := key (constAct Bool 2) (constAct Bool 0) (by decide)
    rw [seuValue_constAct hp, seuValue_constAct hp] at h3 h4
    simp only [seuValue, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have h5 : 0 < (u 1 - u 0) * (p true - p false) := by linarith
    have h6 : 0 < (u 2 - u 0) * (p false - p true) := by linarith
    have h7 := (pos_iff_pos_of_mul_pos h5).1 (sub_pos.2 h3)
    have h8 := (pos_iff_pos_of_mul_pos h6).1 (sub_pos.2 h4)
    linarith

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The empirical content of monotonicity

Chambers and Echenique, *Revealed Preference Theory*, Section 8.3, p. 125: with one observation
monotonicity and subjective expected utility have the same empirical content, with two they do not;
Proposition 8.8.

An observation is a set of acts `F` with a chosen act `f*`, read as `f* ≻ g` for all other `g` in
`F` (footnote 3, p. 123). In Proposition 8.8 the preference is defined on *all* acts, and it is
monotonic in the sense of p. 124; the book's proof constructs it on `F` only. `F` need not be
finite.
-/

namespace CE.Uncertainty

open CE.Foundations Relation

variable {Ω X : Type*}

/-! ### One observation as a choice function -/

/-- A single observation of choice gives a strictly best act (p. 123): `{f*}` is the set of best
acts of `F` for a preference relation iff `f*` is strictly better than every other act of `F`. -/
theorem claim_8_3_single_observation {R : (Ω → X) → (Ω → X) → Prop} (hR : IsPreference R)
    {F : Set (Ω → X)} {fs : Ω → X} (hfs : fs ∈ F) :
    {f | f ∈ F ∧ ∀ g ∈ F, R f g} = {fs} ↔ ∀ g ∈ F \ {fs}, StrictPart R fs g := by
  constructor
  · intro h g hg
    have h1 : ∀ g ∈ F, R fs g := by
      have : fs ∈ {f | f ∈ F ∧ ∀ g ∈ F, R f g} := by rw [h]; rfl
      exact this.2
    refine ⟨h1 g hg.1, fun hn => hg.2 ?_⟩
    rw [← h]
    exact ⟨hg.1, fun g' hg' => hR.trans _ _ _ hn (h1 g' hg')⟩
  · intro h
    ext f
    constructor
    · intro hf
      by_contra hne
      exact (h f ⟨hf.1, hne⟩).2 (hf.2 fs hfs)
    · rintro rfl
      refine ⟨hfs, fun g hg => ?_⟩
      by_cases hgf : g = f
      · exact hgf ▸ hR.refl g
      · exact (h g ⟨hg, hgf⟩).1

/-- After Theorem 8.7 (p. 125): with one observation the empirical content of monotonicity is that
of subjective expected utility. -/
theorem claim_8_3_same_content [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (F : Set (Ω → X))
    (fs : Ω → X) :
    (∃ R, IsPreference R ∧ MonotoneActs R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ R, IsSEUPreference R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g :=
  ⟨fun ⟨_, hR, hm, h⟩ => theorem_8_7_infinite hR hm h,
    fun ⟨_, hs, h⟩ => ⟨_, hs.isPreference, claim_8_3_seu_monotone hs, h⟩⟩

/-- The utility of the example with two observations: four times the number of good states, plus one
for `(1, 0, 0)` and for `(0, 1, 1)`. -/
def twoObsUtility (f : Fin 3 → Bool) : ℕ :=
  4 * ((f 0).toNat + (f 1).toNat + (f 2).toNat) + (if f = ![true, false, false] then 1 else 0) +
    if f = ![false, true, true] then 1 else 0

/-- With more than one observation the contents differ (p. 125). There are three states and two
payoffs. From `{(1,0,0), (0,1,0)}` the first act is chosen, from `{(0,1,1), (1,0,1)}` also the first
one. A monotonic preference explains both choices, but no subjective expected utility preference
does, although each single choice is consistent with expected utility. -/
theorem claim_8_3_two_observations :
    (∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsPreference R ∧ MonotoneActs R ∧
      StrictPart R ![true, false, false] ![false, true, false] ∧
      StrictPart R ![false, true, true] ![true, false, true]) ∧
    (¬ ∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsSEUPreference R ∧
      StrictPart R ![true, false, false] ![false, true, false] ∧
      StrictPart R ![false, true, true] ![true, false, true]) ∧
    (∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsSEUPreference R ∧
      StrictPart R ![true, false, false] ![false, true, false]) ∧
    ∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsSEUPreference R ∧
      StrictPart R ![false, true, true] ![true, false, true] := by
  have hU : ∀ f g : Fin 3 → Bool,
      (∀ ω, twoObsUtility (constAct (Fin 3) (g ω)) ≤ twoObsUtility (constAct (Fin 3) (f ω))) →
      twoObsUtility g ≤ twoObsUtility f ∧
      ((∃ ω, twoObsUtility (constAct (Fin 3) (g ω)) < twoObsUtility (constAct (Fin 3) (f ω))) →
        twoObsUtility g < twoObsUtility f) := by
    decide
  have hR : IsPreference fun f g => twoObsUtility g ≤ twoObsUtility f :=
    ⟨fun f g => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩
  have hm : MonotoneActs fun f g => twoObsUtility g ≤ twoObsUtility f := by
    intro f g h
    obtain ⟨h1, h2⟩ := hU f g h
    refine ⟨h1, fun ⟨ω, _, hs⟩ => ?_⟩
    have := h2 ⟨ω, not_le.1 hs.2⟩
    exact ⟨this.le, not_le.2 this⟩
  have h1 : StrictPart (fun f g => twoObsUtility g ≤ twoObsUtility f)
      ![true, false, false] ![false, true, false] := ⟨by decide, by decide⟩
  have h2 : StrictPart (fun f g => twoObsUtility g ≤ twoObsUtility f)
      ![false, true, true] ![true, false, true] := ⟨by decide, by decide⟩
  refine ⟨⟨_, hR, hm, h1, h2⟩, ?_, ?_, ?_⟩
  · rintro ⟨R, ⟨u, p, -, h⟩, h3, h4⟩
    have h5 : seuValue u p ![false, true, false] < seuValue u p ![true, false, false] :=
      not_le.1 fun hn => h3.2 ((h _ _).2 hn)
    have h6 : seuValue u p ![true, false, true] < seuValue u p ![false, true, true] :=
      not_le.1 fun hn => h4.2 ((h _ _).2 hn)
    simp only [seuValue, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h5 h6
    linarith
  · obtain ⟨R, hs, h⟩ := theorem_8_7_infinite hR hm
      (F := {![true, false, false], ![false, true, false]}) (fs := ![true, false, false]) (by
        rintro g ⟨rfl | rfl, hg⟩
        · exact absurd rfl hg
        · exact h1)
    exact ⟨R, hs, h _ ⟨Or.inr rfl, fun h => absurd (congrFun h 0) (by decide)⟩⟩
  · obtain ⟨R, hs, h⟩ := theorem_8_7_infinite hR hm
      (F := {![false, true, true], ![true, false, true]}) (fs := ![false, true, true]) (by
        rintro g ⟨rfl | rfl, hg⟩
        · exact absurd rfl hg
        · exact h2)
    exact ⟨R, hs, h _ ⟨Or.inr rfl, fun h => absurd (congrFun h 0) (by decide)⟩⟩

/-! ### Proposition 8.8 -/

/-- The binary relation `{(f*(ω_g), g(ω_g))}` of Proposition 8.8, for a choice `s` of states. -/
def selectionRel (F : Set (Ω → X)) (fs : Ω → X) (s : ↥(F \ {fs}) → Ω) (x y : X) : Prop :=
  ∃ g : ↥(F \ {fs}), x = fs (s g) ∧ y = g.1 (s g)

/-- Extension step of Proposition 8.8. Let `Q` be a linear order on payoffs, and let every act of
`F` other than `f*` be `Q`-worse than `f*` in some state. Then some preference on all acts ranks
constant acts as `Q` does, is strictly monotonic in every state, and has `f*` as the unique best
act of `F`. The sets of states, payoffs and acts are arbitrary. -/
theorem exists_monotone_extension {Q : X → X → Prop} (hQ : IsStrictPreference Q)
    {F : Set (Ω → X)} {fs : Ω → X}
    (h : ∀ g ∈ F \ {fs}, ∃ ω, StrictPart Q (fs ω) (g ω)) :
    ∃ R : (Ω → X) → (Ω → X) → Prop, IsPreference R ∧
      (∀ f g : Ω → X, (∀ ω, Q (f ω) (g ω)) → R f g ∧ (f ≠ g → StrictPart R f g)) ∧
      ∀ g ∈ F \ {fs}, StrictPart R fs g := by
  let D : (Ω → X) → (Ω → X) → Prop := fun f g => ∀ ω, Q (f ω) (g ω)
  let R₀ : (Ω → X) → (Ω → X) → Prop := fun f g => D f g ∨ (f = fs ∧ g ∈ F \ {fs})
  let P₀ : (Ω → X) → (Ω → X) → Prop := fun f g => (D f g ∧ f ≠ g) ∨ (f = fs ∧ g ∈ F \ {fs})
  have hDt : ∀ f g k, D f g → D g k → D f k := fun _ _ _ h1 h2 ω => hQ.trans _ _ _ (h1 ω) (h2 ω)
  have hDr : ∀ f, D f f := fun f ω => hQ.isPreference.refl _
  have hDa : ∀ f g, D f g → D g f → f = g := by
    intro f g h1 h2
    funext ω
    by_contra hne
    exact hQ.antisymm _ _ hne (h1 ω) (h2 ω)
  have hno : ∀ g ∈ F \ {fs}, ¬ D g fs := by
    intro g hg hD
    obtain ⟨ω, hω⟩ := h g hg
    exact hω.2 (hD ω)
  have hchain : ∀ f g, ReflTransGen R₀ f g → D f g ∨ (D f fs ∧ ∃ k ∈ F \ {fs}, D k g) := by
    intro f g hfg
    induction hfg with
    | refl => exact Or.inl (hDr f)
    | tail _ hbc ih =>
      rcases hbc with hbc | ⟨rfl, hc⟩
      · rcases ih with ih | ⟨h1, k, hk, h2⟩
        · exact Or.inl (hDt _ _ _ ih hbc)
        · exact Or.inr ⟨h1, k, hk, hDt _ _ _ h2 hbc⟩
      · rcases ih with ih | ⟨_, k, hk, h2⟩
        · exact Or.inr ⟨ih, _, hc, hDr _⟩
        · exact absurd h2 (hno k hk)
  have hacyc : AcyclicPair R₀ P₀ := by
    rintro f g hfg (⟨hgf, hne⟩ | ⟨rfl, hf⟩)
    · rcases hchain f g hfg with h1 | ⟨h1, k, hk, h2⟩
      · exact hne (hDa _ _ hgf h1)
      · exact hno k hk (hDt _ _ _ h2 (hDt _ _ _ hgf h1))
    · rcases hchain f g hfg with h1 | ⟨h1, -⟩
      · exact hno f hf h1
      · exact hno f hf h1
  have hop : IsOrderPair R₀ P₀ := fun f g hfg => hfg.imp And.left id
  obtain ⟨R, hR, h1, h2⟩ := (theorem_1_5 hop).2 hacyc
  exact ⟨R, hR, fun f g hD => ⟨h1 f g (Or.inl hD), fun hne => h2 f g (Or.inl ⟨hD, hne⟩)⟩,
    fun g hg => h2 fs g (Or.inr ⟨rfl, hg⟩)⟩

/-- **Proposition 8.8** (Chambers-Echenique, p. 125). There is a monotonic preference relation on
the set of all acts for which `f*` is strictly better than every other act of `F` iff states `ω_g`
can be chosen such that the relation `{(f*(ω_g), g(ω_g))}` on payoffs is acyclic. The set `F` need
not be finite. -/
theorem proposition_8_8_infinite [Finite Ω] [DecidableEq Ω] (F : Set (Ω → X)) (fs : Ω → X) :
    (∃ R, IsPreference R ∧ MonotoneActs R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ s : ↥(F \ {fs}) → Ω, AcyclicRel (selectionRel F fs s) := by
  constructor
  · rintro ⟨R, hR, hm, h⟩
    choose s _ hs using fun g : ↥(F \ {fs}) => claim_8_3_exists_better_state hR hm (h g.1 g.2)
    refine ⟨s, AcyclicPair.of_extends (constRank_isPreference hR).trans.acyclicPair ⟨?_, ?_⟩⟩
    · rintro _ _ ⟨g, rfl, rfl⟩
      exact (hs g).1
    · rintro _ _ ⟨g, rfl, rfl⟩
      exact hs g
  · rintro ⟨s, hs⟩
    obtain ⟨Q, hQ, hQs⟩ := exists_strictPreference_of_acyclicRel hs
    obtain ⟨R, hR, hD, hb⟩ := exists_monotone_extension hQ (F := F) (fs := fs)
      fun g hg => ⟨s ⟨g, hg⟩, hQs _ _ ⟨⟨g, hg⟩, rfl, rfl⟩⟩
    refine ⟨R, hR, fun f g hfg => ?_, hb⟩
    have hQR : ∀ ω, Q (f ω) (g ω) := by
      intro ω
      rcases hQ.complete (f ω) (g ω) with h1 | h1
      · exact h1
      · by_cases he : f ω = g ω
        · exact he ▸ h1
        · have h2 := (hD (constAct Ω (g ω)) (constAct Ω (f ω)) fun _ => h1).2
            fun h3 => he (congrFun h3 ω).symm
          exact absurd (hfg ω) h2.2
    refine ⟨(hD f g hQR).1, fun ⟨ω, _, hω⟩ => (hD f g hQR).2 ?_⟩
    intro h3
    rw [h3] at hω
    exact strictPart_irrefl _ hω

/-- **Proposition 8.8** as printed, with `F` finite and `f* ∈ F`. -/
theorem proposition_8_8 [Finite Ω] [DecidableEq Ω] {F : Set (Ω → X)} (_hF : F.Finite) {fs : Ω → X}
    (_hfs : fs ∈ F) :
    (∃ R, IsPreference R ∧ MonotoneActs R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ s : ↥(F \ {fs}) → Ω, AcyclicRel (selectionRel F fs s) :=
  proposition_8_8_infinite F fs

/-- Theorem 8.7 and Proposition 8.8 together: the same test characterizes a single choice by a
subjective expected utility maximizer. -/
theorem claim_8_3_seu_test [Fintype Ω] [Nonempty Ω] (F : Set (Ω → X)) (fs : Ω → X) :
    (∃ R, IsSEUPreference R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ s : ↥(F \ {fs}) → Ω, AcyclicRel (selectionRel F fs s) := by
  classical
  exact (claim_8_3_same_content F fs).symm.trans (proposition_8_8_infinite F fs)

/-- A choice that passes the test of Proposition 8.8: `(1, 1)` from `{(1, 1), (2, 0), (0, 2)}`. -/
theorem proposition_8_8_instance :
    ∃ s : ↥(({![1, 1], ![2, 0], ![0, 2]} : Set (Fin 2 → ℕ)) \ {![1, 1]}) → Fin 2,
      AcyclicRel (selectionRel _ ![1, 1] s) := by
  rw [← proposition_8_8 (Set.toFinite _) (Or.inl rfl)]
  have hp : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) :=
    ⟨fun ω => by fin_cases ω <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hs : IsSEUPreference (seuRel (fun n : ℕ => if n = 0 then (0 : ℝ) else if n = 1 then 2 else 3)
      (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := ⟨_, _, hp, fun _ _ => Iff.rfl⟩
  refine ⟨_, hs.isPreference, claim_8_3_seu_monotone hs, ?_⟩
  rintro g ⟨rfl | rfl | rfl, hg⟩
  · exact absurd rfl hg
  all_goals
    refine (seuRel_represents _ _).strict_iff.2 ?_
    norm_num [seuValue, Fin.sum_univ_two]

/-- A choice that fails the test: `(0, 1)` from `{(0, 1), (0, 0), (1, 1)}`. Each of the two
comparisons alone passes it, but the first needs `1 ≻ 0` and the second `0 ≻ 1`. -/
theorem proposition_8_8_violation :
    ¬ ∃ R : (Fin 2 → ℕ) → (Fin 2 → ℕ) → Prop, IsPreference R ∧ MonotoneActs R ∧
      ∀ g ∈ ({![0, 1], ![0, 0], ![1, 1]} : Set (Fin 2 → ℕ)) \ {![0, 1]},
        StrictPart R ![0, 1] g := by
  rintro ⟨R, hR, hm, h⟩
  have hQ := constRank_isPreference hR
  have h0 := h ![0, 0] ⟨Or.inr (Or.inl rfl), fun h => absurd (congrFun h 1) (by decide)⟩
  have h1 := h ![1, 1] ⟨Or.inr (Or.inr rfl), fun h => absurd (congrFun h 0) (by decide)⟩
  obtain ⟨ω, -, h2⟩ := claim_8_3_exists_better_state hR hm h0
  obtain ⟨ω', -, h3⟩ := claim_8_3_exists_better_state hR hm h1
  have h4 : StrictPart (constRank R) 1 0 := by
    fin_cases ω
    · exact absurd h2 (strictPart_irrefl _)
    · exact h2
  have h5 : StrictPart (constRank R) 0 1 := by
    fin_cases ω'
    · exact h3
    · exact absurd h3 (strictPart_irrefl _)
  exact strictPart_asymm _ _ h4 h5

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Act-dependent priors

Chambers and Echenique, *Revealed Preference Theory*, Section 8.4, p. 126: expected utility with a
prior that may depend on the act, maxmin expected utility as the leading case, uniform
monotonicity, and Proposition 8.9.

Proposition 8.9 is proved with a finite set of acts, as in the book, and in the general form in
which the preference is only assumed to have some utility function. It needs a state
(`proposition_8_9_no_states`), and finiteness cannot simply be dropped
(`proposition_8_9_finite_needed`).
-/

namespace CE.Uncertainty

open CE.Foundations

variable {Ω X : Type*}

/-- **Uniform monotonicity** (p. 126): `f ≽ g` whenever every payoff of `f` is at least as good as
every payoff of `g`. -/
def UniformlyMonotone (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∀ f g : Ω → X, (∀ ω ω', constRank R (f ω) (g ω')) → R f g

/-- `R` has an **act-dependent probability representation** (p. 126): expected utility for a fixed
utility function and a prior that may depend on the act. -/
def IsActDependent [Fintype Ω] (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∃ (u : X → ℝ) (p : (Ω → X) → Ω → ℝ), (∀ f, p f ∈ probSimplex Ω) ∧
    Represents (fun f => seuValue u (p f) f) R

variable {R : (Ω → X) → (Ω → X) → Prop}

/-- Monotonicity (p. 124) implies uniform monotonicity. -/
theorem claim_8_4_monotone_uniform [DecidableEq Ω] (h : MonotoneActs R) : UniformlyMonotone R :=
  fun f g hfg => (h f g fun ω => hfg ω ω).1

/-- Not every preference is uniformly monotone, so Proposition 8.9 has content: an act that pays
`1` in one state and `0` in the other cannot be strictly better than both constant acts. -/
theorem claim_8_4_uniform_violation (h : UniformlyMonotone R) (hR : IsPreference R) (x y : X)
    (f : Ω → X) (hf : ∀ ω, f ω = x ∨ f ω = y) :
    ¬ (StrictPart R f (constAct Ω x) ∧ StrictPart R f (constAct Ω y)) := by
  rintro ⟨h1, h2⟩
  have hc := constRank_isPreference hR
  rcases hc.complete x y with hxy | hxy
  · refine h1.2 (h _ _ fun ω ω' => ?_)
    rcases hf ω' with h3 | h3 <;> rw [h3]
    · exact hc.refl x
    · exact hxy
  · refine h2.2 (h _ _ fun ω ω' => ?_)
    rcases hf ω' with h3 | h3 <;> rw [h3]
    · exact hxy
    · exact hc.refl y

/-! ### Expected values lie between the worst and the best payoff -/

variable [Fintype Ω] {u : X → ℝ} {p : Ω → ℝ}

theorem seuValue_le (hp : p ∈ probSimplex Ω) {f : Ω → X} {a : ℝ} (h : ∀ ω, u (f ω) ≤ a) :
    seuValue u p f ≤ a := by
  calc seuValue u p f ≤ ∑ ω, a * p ω :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (h ω) (hp.1 ω)
    _ = a := by rw [← Finset.mul_sum, hp.2, mul_one]

theorem le_seuValue (hp : p ∈ probSimplex Ω) {f : Ω → X} {a : ℝ} (h : ∀ ω, a ≤ u (f ω)) :
    a ≤ seuValue u p f := by
  calc a = ∑ ω, a * p ω := by rw [← Finset.mul_sum, hp.2, mul_one]
    _ ≤ seuValue u p f :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (h ω) (hp.1 ω)

theorem seuValue_single [DecidableEq Ω] (f : Ω → X) (ω : Ω) :
    seuValue u (Pi.single ω 1) f = u (f ω) := by
  simp [seuValue, Pi.single_apply]

/-- Every number between the utilities of two payoffs of an act is the expected utility of the act
for some prior (the convex combination in the proof of Proposition 8.9). -/
theorem claim_8_4_convex_combination (u : X → ℝ) (f : Ω → X) {ω₁ ω₂ : Ω} {a : ℝ}
    (h1 : u (f ω₁) ≤ a) (h2 : a ≤ u (f ω₂)) : ∃ p ∈ probSimplex Ω, seuValue u p f = a := by
  classical
  rcases h1.eq_or_lt with h1 | h1
  · exact ⟨_, single_mem_probSimplex ω₁, by rw [seuValue_single, h1]⟩
  · have hd : 0 < u (f ω₂) - u (f ω₁) := by linarith
    set t := (a - u (f ω₁)) / (u (f ω₂) - u (f ω₁)) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    have hs1 := single_mem_probSimplex ω₁
    have hs2 := single_mem_probSimplex ω₂
    refine ⟨fun ω => (1 - t) * (Pi.single ω₁ 1 : Ω → ℝ) ω + t * (Pi.single ω₂ 1 : Ω → ℝ) ω,
      ⟨fun ω => add_nonneg (mul_nonneg (by linarith) (hs1.1 ω)) (mul_nonneg ht0 (hs2.1 ω)), ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1.2, hs2.2]
      ring
    · have h3 : seuValue u (fun ω => (1 - t) * (Pi.single ω₁ 1 : Ω → ℝ) ω +
          t * (Pi.single ω₂ 1 : Ω → ℝ) ω) f =
          (1 - t) * seuValue u (Pi.single ω₁ 1) f + t * seuValue u (Pi.single ω₂ 1) f := by
        simp only [seuValue, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [h3, seuValue_single, seuValue_single]
      have h4 : t * (u (f ω₂) - u (f ω₁)) = a - u (f ω₁) := div_mul_cancel₀ _ hd.ne'
      linarith

/-! ### Proposition 8.9 -/

/-- One direction of Proposition 8.9, for arbitrary payoffs. -/
theorem IsActDependent.uniformlyMonotone (h : IsActDependent R) : UniformlyMonotone R := by
  obtain ⟨u, p, hp, hu⟩ := h
  intro f g hfg
  refine (hu f g).2 (seuValue_le (hp g) fun ω' => le_seuValue (hp f) fun ω => ?_)
  have h1 := (hu _ _).1 (hfg ω ω')
  simpa only [seuValue_constAct (hp _)] using h1

theorem IsActDependent.isPreference (h : IsActDependent R) : IsPreference R := by
  obtain ⟨u, p, -, hu⟩ := h
  exact hu.isPreference

/-- **Proposition 8.9** in general form: with an arbitrary set of payoffs, a relation on acts has an
act-dependent probability representation iff it is uniformly monotone and has a utility. -/
theorem proposition_8_9_general [Nonempty Ω] :
    IsActDependent R ↔ UniformlyMonotone R ∧ ∃ U : (Ω → X) → ℝ, Represents U R := by
  constructor
  · exact fun h => ⟨h.uniformlyMonotone, let ⟨_, _, _, hu⟩ := h; ⟨_, hu⟩⟩
  · rintro ⟨hm, U, hU⟩
    have hR := hU.isPreference
    have key : ∀ f : Ω → X, ∃ p ∈ probSimplex Ω, seuValue (fun x => U (constAct Ω x)) p f = U f :=
      by
      intro f
      obtain ⟨ω₁, h1⟩ := Finite.exists_min fun ω => U (constAct Ω (f ω))
      obtain ⟨ω₂, h2⟩ := Finite.exists_max fun ω => U (constAct Ω (f ω))
      refine claim_8_4_convex_combination (fun x => U (constAct Ω x)) f (ω₁ := ω₁) (ω₂ := ω₂) ?_ ?_
      · exact (hU _ _).1 (hm f (constAct Ω (f ω₁)) fun ω _ => (hU _ _).2 (h1 ω))
      · exact (hU _ _).1 (hm (constAct Ω (f ω₂)) f fun _ ω => (hU _ _).2 (h2 ω))
    choose p hp hpU using key
    refine ⟨fun x => U (constAct Ω x), p, hp, fun f g => ?_⟩
    simp only [hpU]
    exact hU f g

/-- **Proposition 8.9** (Chambers-Echenique, p. 126). If there are finitely many acts, a preference
relation has an act-dependent probability representation iff it is uniformly monotone. -/
theorem proposition_8_9 [Nonempty Ω] [Finite (Ω → X)] (hR : IsPreference R) :
    IsActDependent R ↔ UniformlyMonotone R := by
  rw [proposition_8_9_general, and_iff_left (theorem_1_1_countable hR)]

/-- Proposition 8.9 needs a state: without states the only relation that is a preference is
uniformly monotone, but there is no prior. -/
theorem proposition_8_9_no_states : ∃ R : (Empty → Bool) → (Empty → Bool) → Prop,
    IsPreference R ∧ UniformlyMonotone R ∧ ¬ IsActDependent R := by
  refine ⟨fun _ _ => True, isPreference_true _, fun _ _ _ => trivial, ?_⟩
  rintro ⟨u, p, hp, -⟩
  simpa using (hp fun e => e.elim).2

/-- Proposition 8.9 fails for infinite sets of acts: lexicographic payoffs and one state. -/
theorem proposition_8_9_finite_needed :
    IsPreference lexActs ∧ UniformlyMonotone lexActs ∧ ¬ IsActDependent lexActs := by
  refine ⟨lexActs_isPreference, fun _ _ h => h () (), ?_⟩
  rintro ⟨u, p, -, hu⟩
  exact lexOrder_no_utility ⟨fun x => seuValue u (p (constAct Unit x)) (constAct Unit x),
    fun x y => hu (constAct Unit x) (constAct Unit y)⟩

/-! ### Maxmin expected utility -/

/-- `sel f` is a prior in `C` that minimises the expected utility of `f` over `C`, for every act
`f` (p. 126). -/
def IsMaxminSelection (u : X → ℝ) (C : Set (Ω → ℝ)) (sel : (Ω → X) → Ω → ℝ) : Prop :=
  ∀ f, sel f ∈ C ∧ ∀ q ∈ C, seuValue u (sel f) f ≤ seuValue u q f

/-- `R` is a **maxmin expected utility** preference (p. 126) for a set `C` of priors. -/
def IsMaxmin (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∃ (u : X → ℝ) (C : Set (Ω → ℝ)) (sel : (Ω → X) → Ω → ℝ), C ⊆ probSimplex Ω ∧
    IsMaxminSelection u C sel ∧ Represents (fun f => seuValue u (sel f) f) R

/-- The maxmin value of an act is its least expected utility over `C`, whatever the selection. -/
theorem claim_8_4_maxmin_value {C : Set (Ω → ℝ)} {sel : (Ω → X) → Ω → ℝ}
    (h : IsMaxminSelection u C sel) (f : Ω → X) :
    IsLeast ((fun q => seuValue u q f) '' C) (seuValue u (sel f) f) := by
  refine ⟨⟨sel f, (h f).1, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (h f).2 q hq

/-- Maxmin expected utility is a case of an act-dependent prior (p. 126). -/
theorem claim_8_4_maxmin_act_dependent (h : IsMaxmin R) : IsActDependent R := by
  obtain ⟨u, C, sel, hC, hs, hu⟩ := h
  exact ⟨u, sel, fun f => hC (hs f).1, hu⟩

/-- Subjective expected utility is the case of maxmin with one prior. -/
theorem claim_8_4_seu_maxmin (h : IsSEUPreference R) : IsMaxmin R := by
  obtain ⟨u, p, hp, h⟩ := h
  refine ⟨u, {p}, fun _ => p, by simpa using hp, fun f => ⟨rfl, ?_⟩, h⟩
  rintro _ rfl
  exact le_rfl

/-- Minimising priors exist when the set of priors is nonempty and compact. -/
theorem claim_8_4_maxmin_selection_exists (u : X → ℝ) {C : Set (Ω → ℝ)} (hC : IsCompact C)
    (hne : C.Nonempty) : ∃ sel, IsMaxminSelection u C sel := by
  have key : ∀ f : Ω → X, ∃ q ∈ C, ∀ q' ∈ C, seuValue u q f ≤ seuValue u q' f := by
    intro f
    have hcont : Continuous fun q : Ω → ℝ => seuValue u q f := by
      unfold seuValue
      fun_prop
    obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn hne hcont.continuousOn
    exact ⟨q, hq, fun q' hq' => hmin hq'⟩
  choose sel h1 h2 using key
  exact ⟨sel, fun f => ⟨h1 f, h2 f⟩⟩

/-- For an arbitrary set of priors, as the book allows, the `arg min` can be empty: two states, all
priors that give the first state positive probability, and a bet on the first state. -/
theorem claim_8_4_maxmin_needs_closed : ∃ C ⊆ probSimplex Bool, C.Nonempty ∧
    ¬ ∃ sel, IsMaxminSelection (fun x : ℝ => x) C sel := by
  refine ⟨{p | p ∈ probSimplex Bool ∧ 0 < p true}, fun p hp => hp.1,
    ⟨Pi.single true 1, single_mem_probSimplex true, by simp⟩, ?_⟩
  rintro ⟨sel, h⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h fun b => if b then 1 else 0
  set q := sel fun b => if b then 1 else 0
  rw [Fintype.sum_bool] at h2
  have h5 := h4 (fun b => if b then q true / 2 else 1 - q true / 2)
    ⟨⟨fun b => by
      have := h1 false
      cases b <;> simp <;> linarith, by simp⟩, by simpa using h3⟩
  simp [seuValue] at h5
  linarith

/-- The number of good outcomes guaranteed by an act on two states. -/
def worstOutcome (f : Bool → Bool) : ℕ := (f true && f false).toNat

/-- Maxmin with all priors on two states: acts are ranked by their worst payoff. The preference is a
maxmin preference, hence act-dependent and uniformly monotone, but it is neither monotonic in the
sense of p. 124 nor a subjective expected utility preference. So uniform monotonicity is strictly
weaker than monotonicity. -/
theorem claim_8_4_maxmin_example :
    let R : (Bool → Bool) → (Bool → Bool) → Prop := fun f g => worstOutcome g ≤ worstOutcome f
    IsMaxmin R ∧ IsActDependent R ∧ UniformlyMonotone R ∧ ¬ MonotoneActs R ∧
      ¬ IsSEUPreference R := by
  intro R
  have hv : ∀ f : Bool → Bool, seuValue (fun x : Bool => (x.toNat : ℝ))
      (if f true then Pi.single false 1 else Pi.single true 1) f = worstOutcome f := by
    intro f
    cases h : f true <;> simp [seuValue_single, worstOutcome, h]
  have hM : IsMaxmin R := by
    refine ⟨fun x : Bool => (x.toNat : ℝ), probSimplex Bool,
      fun f => if f true then Pi.single false 1 else Pi.single true 1, subset_rfl,
      fun f => ⟨?_, fun q hq => ?_⟩, fun f g => ?_⟩
    · by_cases h : f true <;> simp only [h, ite_true] <;> exact single_mem_probSimplex _
    · rw [hv]
      refine le_seuValue hq fun ω => Nat.cast_le.2 ?_
      revert ω f
      decide
    · simp only [hv, Nat.cast_le, R]
  have hn : ¬ MonotoneActs R := by
    intro h
    have h1 := (h (fun b => b) (fun _ => false) fun ω => by
      cases ω <;> simp [constRank, constAct, R, worstOutcome]).2
      ⟨true, fun h0 => ?_, by unfold StrictPart; simp [constRank, constAct, R, worstOutcome]⟩
    · exact h1.2 (by simp [R, worstOutcome])
    · have h2 := (h0 false true fun _ => true).1
      revert h2
      simp [R, worstOutcome]
  have hA := claim_8_4_maxmin_act_dependent hM
  exact ⟨hM, hA, hA.uniformlyMonotone, hn, fun h => hn (claim_8_3_seu_monotone h)⟩

end CE.Uncertainty

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choice functions on certainty inclusive domains

Chambers and Echenique, *Revealed Preference Theory*, Section 8.4, pp. 126-127: Theorem 8.10.

A choice function is defined on an arbitrary family of budgets, each a nonempty set of acts. The
family is certainty inclusive if it contains `{x, y}` for all payoffs `x, y`, identified with
constant acts; for `x = y` this is the budget `{x}`. The rationalizing preference is defined on all
acts, and uniform monotonicity refers to that preference. The sets of states and payoffs are
arbitrary: finiteness is not needed, except to pass to act-dependent priors by Proposition 8.9.

The budgets `{x}` are not needed (`theorem_8_10_distinct`), the budgets `{x, y}` are
(`theorem_8_10_needs_certainty`).
-/

namespace CE.Uncertainty

open CE.Foundations CE.AbstractChoice Relation

variable {Ω X : Type*}

/-- The budgets are **certainty inclusive** (p. 126): the choice from every pair of constant acts is
observed. -/
def CertaintyInclusive (c : ChoiceFunction (Ω → X)) : Prop :=
  ∀ x y : X, ({constAct Ω x, constAct Ω y} : Set (Ω → X)) ∈ c.budgets

/-- The relation `f ⊵ g` of p. 126 (there `≽'`): every payoff of `f` is revealed at least as good as
every payoff of `g`, as constant acts. -/
def UniformlyRevealed (c : ChoiceFunction (Ω → X)) (f g : Ω → X) : Prop :=
  ∀ ω ω', c.Revealed (constAct Ω (f ω)) (constAct Ω (g ω'))

/-- The relation `≽ᶜ ∪ ⊵` of Theorem 8.10. -/
def UniformUnion (c : ChoiceFunction (Ω → X)) (f g : Ω → X) : Prop :=
  c.Revealed f g ∨ UniformlyRevealed c f g

variable {c : ChoiceFunction (Ω → X)} {R : (Ω → X) → (Ω → X) → Prop}

theorem uniformUnion_isOrderPair (c : ChoiceFunction (Ω → X)) :
    IsOrderPair (UniformUnion c) c.StrictlyRevealed :=
  fun f g h => Or.inl (c.revealed_isOrderPair f g h)

/-- If the pair `{x, y}` of constant acts is a budget, then `x` is revealed at least as good as `y`,
or `y` is strictly revealed preferred to `x`. -/
theorem revealed_or_strict_of_pair {x y : X}
    (h : ({constAct Ω x, constAct Ω y} : Set (Ω → X)) ∈ c.budgets) :
    c.Revealed (constAct Ω x) (constAct Ω y) ∨
      c.StrictlyRevealed (constAct Ω y) (constAct Ω x) := by
  by_cases hx : constAct Ω x ∈ c.choice {constAct Ω x, constAct Ω y}
  · exact Or.inl ⟨_, h, Or.inl rfl, Or.inr rfl, hx⟩
  · obtain ⟨z, hz⟩ := c.choice_nonempty _ h
    rcases c.choice_subset _ h hz with rfl | hzy
    · exact absurd hz hx
    · have hzy' : z = constAct Ω y := hzy
      exact Or.inr ⟨_, h, Or.inr rfl, Or.inl rfl, hzy' ▸ hz, hx⟩

/-- On a certainty inclusive domain the revealed ranking of constant acts is complete; in
particular every constant act is revealed at least as good as itself, by the budget `{x}`. -/
theorem claim_8_4_constants_complete (hc : CertaintyInclusive c) :
    CompleteRel fun x y => c.Revealed (constAct Ω x) (constAct Ω y) := fun x y =>
  (revealed_or_strict_of_pair (hc x y)).imp id fun h => c.revealed_isOrderPair _ _ h

/-- Necessity in Theorem 8.10, on any domain. -/
theorem theorem_8_10_necessary (hR : IsPreference R) (hm : UniformlyMonotone R)
    (h : c.StronglyRationalizes R) : AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  have he := (theorem_2_5 hR).1 h
  refine (theorem_1_5 (uniformUnion_isOrderPair c)).1 ⟨R, hR, ?_, he.2⟩
  rintro f g (hfg | hfg)
  · exact he.1 f g hfg
  · exact hm f g fun ω ω' => he.1 _ _ (hfg ω ω')

/-- `≽ᶜ ∪ ⊵` enlarged by treating equal payoffs as comparable, whether or not `{x}` is a budget. -/
def UniformUnionRefl (c : ChoiceFunction (Ω → X)) (f g : Ω → X) : Prop :=
  c.Revealed f g ∨ ∀ ω ω', f ω = g ω' ∨ c.Revealed (constAct Ω (f ω)) (constAct Ω (g ω'))

/-- The enlargement adds only comparisons with a constant act that is never chosen. -/
theorem uniformUnionRefl_cases {f g : Ω → X} (h : UniformUnionRefl c f g) :
    UniformUnion c f g ∨ ∃ x, g = constAct Ω x ∧ ∀ k, ¬ c.Revealed (constAct Ω x) k := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · by_cases hu : UniformlyRevealed c f g
    · exact Or.inl (Or.inr hu)
    · unfold UniformlyRevealed at hu
      push Not at hu
      obtain ⟨ω, ω', hn⟩ := hu
      have he : f ω = g ω' := (h ω ω').resolve_right hn
      have hdead : ∀ k, ¬ c.Revealed (constAct Ω (f ω)) k := by
        intro k hk
        exact hn (he ▸ (claim_2_1_revealed_pair_restrictions hk).1)
      refine Or.inr ⟨f ω, funext fun ω'' => ?_, hdead⟩
      exact ((h ω ω'').resolve_right (hdead _)).symm

theorem uniformUnionRefl_acyclic (h : AcyclicPair (UniformUnion c) c.StrictlyRevealed) :
    AcyclicPair (UniformUnionRefl c) c.StrictlyRevealed := by
  have key : ∀ f g, ReflTransGen (UniformUnionRefl c) f g → ReflTransGen (UniformUnion c) f g ∨
      ∃ x, g = constAct Ω x ∧ ∀ k, ¬ c.Revealed (constAct Ω x) k := by
    intro f g hfg
    induction hfg with
    | refl => exact Or.inl ReflTransGen.refl
    | tail _ hbd ih =>
      rcases ih with ih | ⟨x, rfl, hx⟩
      · exact (uniformUnionRefl_cases hbd).imp ih.tail id
      · refine Or.inr ⟨x, funext fun ω => ?_, hx⟩
        rcases hbd with hbd | hbd
        · exact absurd hbd (hx _)
        · exact ((hbd ω ω).resolve_right (hx _)).symm
  intro f g hfg hgf
  rcases key f g hfg with h1 | ⟨x, rfl, hx⟩
  · exact h f g h1 hgf
  · exact hx _ (c.revealed_isOrderPair _ _ hgf)

/-- Theorem 8.10 when only pairs of *distinct* constant acts are known to be budgets. -/
theorem theorem_8_10_distinct
    (hc : ∀ x y : X, x ≠ y → ({constAct Ω x, constAct Ω y} : Set (Ω → X)) ∈ c.budgets) :
    (∃ R, IsPreference R ∧ UniformlyMonotone R ∧ c.StronglyRationalizes R) ↔
      AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  refine ⟨fun ⟨R, hR, hm, h⟩ => theorem_8_10_necessary hR hm h, fun h => ?_⟩
  have hop : IsOrderPair (UniformUnionRefl c) c.StrictlyRevealed :=
    fun f g hfg => Or.inl (c.revealed_isOrderPair f g hfg)
  obtain ⟨R, hR, h1, h2⟩ := (theorem_1_5 hop).2 (uniformUnionRefl_acyclic h)
  refine ⟨R, hR, fun f g hfg => h1 f g (Or.inr fun ω ω' => ?_),
    theorem_2_4 ⟨fun f g hfg => h1 f g (Or.inl hfg), h2⟩⟩
  by_cases he : f ω = g ω'
  · exact Or.inl he
  · refine Or.inr ((revealed_or_strict_of_pair (hc _ _ he)).resolve_right fun hs => ?_)
    exact (h2 _ _ hs).2 (hfg ω ω')

/-- **Theorem 8.10** (Bossert and Suzumura; Chambers-Echenique, p. 127). A choice function on a
certainty inclusive domain is strongly rationalized by a uniformly monotone preference relation iff
`⟨≽ᶜ ∪ ⊵, ≻ᶜ⟩` is acyclic. -/
theorem theorem_8_10 (hc : CertaintyInclusive c) :
    (∃ R, IsPreference R ∧ UniformlyMonotone R ∧ c.StronglyRationalizes R) ↔
      AcyclicPair (UniformUnion c) c.StrictlyRevealed :=
  theorem_8_10_distinct fun x y _ => hc x y

/-- Theorem 8.10 and Proposition 8.9 together: the testable implications of an act-dependent prior
when there are finitely many acts. -/
theorem claim_8_4_act_dependent_test [Fintype Ω] [Nonempty Ω] [Finite (Ω → X)]
    (hc : CertaintyInclusive c) :
    (∃ R, IsActDependent R ∧ c.StronglyRationalizes R) ↔
      AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  rw [← theorem_8_10 hc]
  constructor
  · exact fun ⟨R, hA, h⟩ => ⟨R, hA.isPreference, hA.uniformlyMonotone, h⟩
  · exact fun ⟨R, hR, hm, h⟩ => ⟨R, (proposition_8_9 hR).2 hm, h⟩

/-! ### Concrete choice functions: two states, two payoffs -/

/-- Budgets of constant acts, and two budgets with the act `(1, 0)`. The bet `(1, 0)` is as good as
the constant `0`. -/
abbrev certaintyTable : List (Row (Bool → Bool)) :=
  [⟨{fun _ => true}, {fun _ => true}⟩, ⟨{fun _ => false}, {fun _ => false}⟩,
    ⟨{fun _ => true, fun _ => false}, {fun _ => true}⟩,
    ⟨{fun b => b, fun _ => false}, {fun b => b, fun _ => false}⟩,
    ⟨{fun _ => true, fun b => b}, {fun _ => true}⟩]

/-- As before, but the constant `0` is chosen over the act `(1, 0)`. -/
abbrev certaintyTableBad : List (Row (Bool → Bool)) :=
  [⟨{fun _ => true}, {fun _ => true}⟩, ⟨{fun _ => false}, {fun _ => false}⟩,
    ⟨{fun _ => true, fun _ => false}, {fun _ => true}⟩,
    ⟨{fun b => b, fun _ => false}, {fun _ => false}⟩]

/-- One budget with both constant acts and `(1, 0)`, from which `(1, 0)` is chosen. -/
abbrev uncertainTable : List (Row (Bool → Bool)) :=
  [⟨{fun b => b, fun _ => true, fun _ => false}, {fun b => b}⟩]

theorem certaintyTable_valid : ValidTable certaintyTable := by decide

theorem certaintyTableBad_valid : ValidTable certaintyTableBad := by decide

theorem uncertainTable_valid : ValidTable uncertainTable := by decide

theorem certaintyInclusive_ofTable {L : List (Row (Bool → Bool))} (hL : ValidTable L)
    (h : ∀ x y : Bool, ∃ p ∈ L, p.budget = {constAct Bool x, constAct Bool y}) :
    CertaintyInclusive (ofTable L hL) := by
  intro x y
  obtain ⟨p, hp, hpb⟩ := h x y
  exact ⟨p, hp, by rw [hpb]; simp⟩

/-- A concrete case of Theorem 8.10 in which the test is passed. -/
theorem theorem_8_10_instance : ∃ c : ChoiceFunction (Bool → Bool), CertaintyInclusive c ∧
    AcyclicPair (UniformUnion c) c.StrictlyRevealed ∧
      c.StrictlyRevealed (constAct Bool true) fun b => b := by
  have hc : CertaintyInclusive (ofTable _ certaintyTable_valid) :=
    certaintyInclusive_ofTable _ (by decide)
  obtain ⟨-, hA, hm, -, -⟩ := claim_8_4_maxmin_example
  refine ⟨_, hc, (theorem_8_10 hc).1 ⟨_, hA.isPreference, hm, ?_⟩, ?_⟩
  · rw [ofTable_stronglyRationalizes]
    decide
  · rw [ofTable_strictlyRevealed]
    decide

/-- A certainty inclusive choice function that satisfies congruence, so that a preference relation
strongly rationalizes it, but fails the test of Theorem 8.10: `1 ≻ᶜ 0`, but `0 ≻ᶜ (1, 0)`. -/
theorem theorem_8_10_violation : ∃ c : ChoiceFunction (Bool → Bool), CertaintyInclusive c ∧
    c.Congruent ∧ ¬ AcyclicPair (UniformUnion c) c.StrictlyRevealed := by
  refine ⟨ofTable _ certaintyTableBad_valid, certaintyInclusive_ofTable _ (by decide), ?_, ?_⟩
  · rw [← theorem_2_6]
    refine ⟨fun f g => (if g false then 2 else if g true then 0 else 1 : ℕ) ≤
      if f false then 2 else if f true then 0 else 1,
      ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩, ?_⟩
    rw [ofTable_stronglyRationalizes]
    decide
  · intro h
    refine h (fun b => b) (fun _ => false) (ReflTransGen.single (Or.inr fun ω ω' => ?_)) ?_
    · rw [ofTable_revealed]
      revert ω ω'
      decide
    · rw [ofTable_strictlyRevealed]
      decide

/-- Theorem 8.10 fails without a certainty inclusive domain: if the act `(1, 0)` is chosen from the
set of `(1, 0)` and the two constant acts, then the pair is acyclic, but no uniformly monotone
preference relation strongly rationalizes the choice. -/
theorem theorem_8_10_needs_certainty : ∃ c : ChoiceFunction (Bool → Bool),
    AcyclicPair (UniformUnion c) c.StrictlyRevealed ∧
      ¬ ∃ R, IsPreference R ∧ UniformlyMonotone R ∧ c.StronglyRationalizes R := by
  have hr : ∀ f g, (ofTable _ uncertainTable_valid).Revealed f g → f = fun b => b := by
    intro f g h
    rw [ofTable_revealed] at h
    revert f g
    decide
  have hs : ∀ f, ¬ (ofTable _ uncertainTable_valid).StrictlyRevealed f fun b => b := by
    intro f h
    rw [ofTable_strictlyRevealed] at h
    revert f
    decide
  refine ⟨ofTable _ uncertainTable_valid, ?_, ?_⟩
  · intro f g hfg hgf
    have hf : f = fun b => b := by
      rcases ReflTransGen.cases_head hfg with rfl | ⟨k, h | h, -⟩
      · exact hr _ _ ((ofTable _ uncertainTable_valid).revealed_isOrderPair _ _ hgf)
      · exact hr _ _ h
      · exact absurd (hr _ _ (h true true)) fun h' =>
          absurd ((congrFun h' true).symm.trans (congrFun h' false)) (by decide)
    exact hs g (hf ▸ hgf)
  · rintro ⟨R, hR, hm, h⟩
    have he := (theorem_2_5 hR).1 h
    refine claim_8_4_uniform_violation hm hR true false (fun b => b)
      (fun ω => by cases ω <;> simp) ⟨he.2 _ _ ?_, he.2 _ _ ?_⟩ <;>
    · rw [ofTable_strictlyRevealed]
      decide

end CE.Uncertainty

set_option linter.style.longLine false
#print axioms CE.Uncertainty.probSimplex
#print axioms CE.Uncertainty.StateDataset
#print axioms CE.Uncertainty.IsRiskAverseUtility
#print axioms CE.Uncertainty.IsRiskAverseUtility.mk
#print axioms CE.Uncertainty.IsRiskAverseUtility.strictMono
#print axioms CE.Uncertainty.IsRiskAverseUtility.concave
#print axioms CE.Uncertainty.isRiskAverseUtility_id
#print axioms CE.Uncertainty.expectedUtility
#print axioms CE.Uncertainty.EURationalizes
#print axioms CE.Uncertainty.SEURationalizable
#print axioms CE.Uncertainty.riskNeutral
#print axioms CE.Uncertainty.Balanced
#print axioms CE.Uncertainty.DoublyBalanced
#print axioms CE.Uncertainty.Descending
#print axioms CE.Uncertainty.SAREU
#print axioms CE.Uncertainty.SARSEU
#print axioms CE.Uncertainty.SARSEUPrinted
#print axioms CE.Uncertainty.sum_eq_of_card_eq
#print axioms CE.Uncertainty.card_eq_sum_indicator
#print axioms CE.Uncertainty.prod_div_le_one_iff
#print axioms CE.Uncertainty.sum_two_change
#print axioms CE.Uncertainty.exists_two_change
#print axioms CE.Uncertainty.Lottery
#print axioms CE.Uncertainty.IsExpectedUtility
#print axioms CE.Uncertainty.lotteryMix
#print axioms CE.Uncertainty.Independence
#print axioms CE.Uncertainty.sum_lotteryMix
#print axioms CE.Uncertainty.IsExpectedUtility.isPreference
#print axioms CE.Uncertainty.claim_8_1_independence
#print axioms CE.Uncertainty.Independence.strict
#print axioms CE.Uncertainty.sureLottery
#print axioms CE.Uncertainty.uniformThree
#print axioms CE.Uncertainty.example_8_1
#print axioms CE.Uncertainty.example_8_1_independence
#print axioms CE.Uncertainty.example_8_1_transitivity
#print axioms CE.Uncertainty.example_8_1_joint
#print axioms CE.Uncertainty.lottery_alternative
#print axioms CE.Uncertainty.theorem_8_2
#print axioms CE.Uncertainty.theorem_8_2_instance
#print axioms CE.Uncertainty.compoundLottery
#print axioms CE.Uncertainty.claim_8_1_compound
#print axioms CE.Uncertainty.threeLottery
#print axioms CE.Uncertainty.claim_8_5_allais
#print axioms CE.Uncertainty.firstLeftSlope
#print axioms CE.Uncertainty.first_slope_lower
#print axioms CE.Uncertainty.firstLeftSlope_le
#print axioms CE.Uncertainty.firstLeftSlope_pos
#print axioms CE.Uncertainty.firstLeftSlope_gain
#print axioms CE.Uncertainty.firstLeftSlope_anti
#print axioms CE.Uncertainty.firstLeftSlope_loss
#print axioms CE.Uncertainty.first_exchange
#print axioms CE.Uncertainty.first_null_state
#print axioms CE.Uncertainty.first_multipliers
#print axioms CE.Uncertainty.first_utility
#print axioms CE.Uncertainty.first_sufficient
#print axioms CE.Uncertainty.ExpectedMultipliers
#print axioms CE.Uncertainty.StateAfriat
#print axioms CE.Uncertainty.SAREUCycles
#print axioms CE.Uncertainty.ratioBound
#print axioms CE.Uncertainty.walkValue
#print axioms CE.Uncertainty.riskNeutral_pos
#print axioms CE.Uncertainty.ExpectedMultipliers.sareu
#print axioms CE.Uncertainty.SAREU.cycles
#print axioms CE.Uncertainty.ratioBound_nonneg
#print axioms CE.Uncertainty.ratioBound_finite
#print axioms CE.Uncertainty.le_ratioBound
#print axioms CE.Uncertainty.ratioBound_attained
#print axioms CE.Uncertainty.claim_8_1_eta_cycle
#print axioms CE.Uncertainty.claim_8_1_cycle_deletion
#print axioms CE.Uncertainty.walkValue_short
#print axioms CE.Uncertainty.exists_max_walk
#print axioms CE.Uncertainty.claim_8_1_multipliers
#print axioms CE.Uncertainty.eu_iff_multipliers
#print axioms CE.Uncertainty.theorem_8_3
#print axioms CE.Uncertainty.claim_8_1_sareu_iff_cycles
#print axioms CE.Uncertainty.remark_8_4_multipliers
#print axioms CE.Uncertainty.remark_8_4
#print axioms CE.Uncertainty.remark_8_4_state_independent
#print axioms CE.Uncertainty.topData
#print axioms CE.Uncertainty.topData_multipliers
#print axioms CE.Uncertainty.claim_8_1_multipliers_printed_false
#print axioms CE.Uncertainty.claim_8_1_risk_averse_iff
#print axioms CE.Uncertainty.claim_8_1_risk_averse
#print axioms CE.Uncertainty.claim_8_1_state_prices
#print axioms CE.Uncertainty.claim_8_1_state_prices_instance
#print axioms CE.Uncertainty.claim_8_1_downward_sloping
#print axioms CE.Uncertainty.claim_8_1_two_pairs
#print axioms CE.Uncertainty.claim_deriv_pos
#print axioms CE.Uncertainty.claim_deriv_anti
#print axioms CE.Uncertainty.claim_8_1_no_supergradient_at_zero
#print axioms CE.Uncertainty.claim_8_1_first_order
#print axioms CE.Uncertainty.claim_8_1_smooth_pairs
#print axioms CE.Uncertainty.upperProb
#print axioms CE.Uncertainty.FirstOrderDominates
#print axioms CE.Uncertainty.StrictlyFirstOrderDominates
#print axioms CE.Uncertainty.BundleRelation
#print axioms CE.Uncertainty.SophisticatedFor
#print axioms CE.Uncertainty.SophisticatedFor.mk
#print axioms CE.Uncertainty.SophisticatedFor.preference
#print axioms CE.Uncertainty.SophisticatedFor.prob
#print axioms CE.Uncertainty.SophisticatedFor.weak
#print axioms CE.Uncertainty.SophisticatedFor.strict
#print axioms CE.Uncertainty.ProbabilisticallySophisticated
#print axioms CE.Uncertainty.upperProb_eq
#print axioms CE.Uncertainty.firstOrderDominates_of_le
#print axioms CE.Uncertainty.FirstOrderDominates.trans
#print axioms CE.Uncertainty.strictlyDominates_add_const
#print axioms CE.Uncertainty.StrictlyFirstOrderDominates.trans_weak
#print axioms CE.Uncertainty.dominates_swap
#print axioms CE.Uncertainty.SophisticatedFor.not_dominated
#print axioms CE.Uncertainty.claim_8_2_reveals_weak
#print axioms CE.Uncertainty.claim_8_2_reveals_strict
#print axioms CE.Uncertainty.theorem_8_5
#print axioms CE.Uncertainty.epsteinData
#print axioms CE.Uncertainty.theorem_8_5_instance
#print axioms CE.Uncertainty.exists_step_weights
#print axioms CE.Uncertainty.expectedUtility_sub
#print axioms CE.Uncertainty.claim_8_2_seu_sophisticated
#print axioms CE.Uncertainty.sophisticated_instance
#print axioms CE.Uncertainty.claim_8_2_seu_sophisticated_data
#print axioms CE.Uncertainty.exists_nat_multipliers
#print axioms CE.Uncertainty.integer_real_affine
#print axioms CE.Uncertainty.exists_seq_of_weights
#print axioms CE.Uncertainty.ratCast_indicator
#print axioms CE.Uncertainty.sarseu_of_seu
#print axioms CE.Uncertainty.multipliers_of_sarseu
#print axioms CE.Uncertainty.theorem_8_6
#print axioms CE.Uncertainty.SARSEUPrinted.sarseu
#print axioms CE.Uncertainty.singleData
#print axioms CE.Uncertainty.singleData_seu
#print axioms CE.Uncertainty.theorem_8_6_printed_false
#print axioms CE.Uncertainty.theorem_8_6_instance
#print axioms CE.Uncertainty.claim_8_5_exists_known
#print axioms CE.Uncertainty.CommonAdditive
#print axioms CE.Uncertainty.StateAdditive
#print axioms CE.Uncertainty.claim_8_2_seu_additive
#print axioms CE.Uncertainty.claim_8_2_additive_printed_false
#print axioms CE.Uncertainty.constAct
#print axioms CE.Uncertainty.constRank
#print axioms CE.Uncertainty.NullState
#print axioms CE.Uncertainty.MonotoneActs
#print axioms CE.Uncertainty.seuValue
#print axioms CE.Uncertainty.seuRel
#print axioms CE.Uncertainty.IsSEUPreference
#print axioms CE.Uncertainty.constRank_isPreference
#print axioms CE.Uncertainty.act_indiff_of_null
#print axioms CE.Uncertainty.claim_8_3_all_null_iff
#print axioms CE.Uncertainty.claim_8_3_exists_better_state
#print axioms CE.Uncertainty.claim_8_3_exists_better_payoff
#print axioms CE.Uncertainty.monotoneActs_total
#print axioms CE.Uncertainty.single_mem_probSimplex
#print axioms CE.Uncertainty.seuRel_represents
#print axioms CE.Uncertainty.IsSEUPreference.isPreference
#print axioms CE.Uncertainty.seuValue_constAct
#print axioms CE.Uncertainty.seuRel_constRank
#print axioms CE.Uncertainty.seuValue_update_sub
#print axioms CE.Uncertainty.claim_8_3_seu_null_iff
#print axioms CE.Uncertainty.seuRel_monotone
#print axioms CE.Uncertainty.claim_8_3_seu_monotone
#print axioms CE.Uncertainty.claim_8_3_no_states
#print axioms CE.Uncertainty.monotoneActs_instance
#print axioms CE.Uncertainty.completeWeight
#print axioms CE.Uncertainty.completeWeight_nonneg
#print axioms CE.Uncertainty.completeWeight_eq_zero
#print axioms CE.Uncertainty.completeWeight_sum_pos
#print axioms CE.Uncertainty.completeWeight_lt
#print axioms CE.Uncertainty.complete_class_core
#print axioms CE.Uncertainty.payoffRank
#print axioms CE.Uncertainty.payoffRank_mono
#print axioms CE.Uncertainty.payoffRank_strict
#print axioms CE.Uncertainty.claim_8_3_induction_hypothesis
#print axioms CE.Uncertainty.complete_class_general
#print axioms CE.Uncertainty.theorem_8_7
#print axioms CE.Uncertainty.theorem_8_7_infinite
#print axioms CE.Uncertainty.claim_8_5_same_null_states
#print axioms CE.Uncertainty.claim_8_5_same_constants_iff
#print axioms CE.Uncertainty.claim_8_5_same_constants
#print axioms CE.Uncertainty.lexOrder_no_utility
#print axioms CE.Uncertainty.lexActs
#print axioms CE.Uncertainty.lexActs_isPreference
#print axioms CE.Uncertainty.lexActs_monotone
#print axioms CE.Uncertainty.claim_8_5_same_constants_printed_false
#print axioms CE.Uncertainty.theorem_8_7_no_states
#print axioms CE.Uncertainty.claim_8_3_arbitrary_prior_printed_false
#print axioms CE.Uncertainty.claim_8_3_zero_prior_printed_false
#print axioms CE.Uncertainty.theorem_8_7_instance
#print axioms CE.Uncertainty.claim_8_3_single_observation
#print axioms CE.Uncertainty.claim_8_3_same_content
#print axioms CE.Uncertainty.twoObsUtility
#print axioms CE.Uncertainty.claim_8_3_two_observations
#print axioms CE.Uncertainty.selectionRel
#print axioms CE.Uncertainty.exists_monotone_extension
#print axioms CE.Uncertainty.proposition_8_8_infinite
#print axioms CE.Uncertainty.proposition_8_8
#print axioms CE.Uncertainty.claim_8_3_seu_test
#print axioms CE.Uncertainty.proposition_8_8_instance
#print axioms CE.Uncertainty.proposition_8_8_violation
#print axioms CE.Uncertainty.UniformlyMonotone
#print axioms CE.Uncertainty.IsActDependent
#print axioms CE.Uncertainty.claim_8_4_monotone_uniform
#print axioms CE.Uncertainty.claim_8_4_uniform_violation
#print axioms CE.Uncertainty.seuValue_le
#print axioms CE.Uncertainty.le_seuValue
#print axioms CE.Uncertainty.seuValue_single
#print axioms CE.Uncertainty.claim_8_4_convex_combination
#print axioms CE.Uncertainty.IsActDependent.uniformlyMonotone
#print axioms CE.Uncertainty.IsActDependent.isPreference
#print axioms CE.Uncertainty.proposition_8_9_general
#print axioms CE.Uncertainty.proposition_8_9
#print axioms CE.Uncertainty.proposition_8_9_no_states
#print axioms CE.Uncertainty.proposition_8_9_finite_needed
#print axioms CE.Uncertainty.IsMaxminSelection
#print axioms CE.Uncertainty.IsMaxmin
#print axioms CE.Uncertainty.claim_8_4_maxmin_value
#print axioms CE.Uncertainty.claim_8_4_maxmin_act_dependent
#print axioms CE.Uncertainty.claim_8_4_seu_maxmin
#print axioms CE.Uncertainty.claim_8_4_maxmin_selection_exists
#print axioms CE.Uncertainty.claim_8_4_maxmin_needs_closed
#print axioms CE.Uncertainty.worstOutcome
#print axioms CE.Uncertainty.claim_8_4_maxmin_example
#print axioms CE.Uncertainty.CertaintyInclusive
#print axioms CE.Uncertainty.UniformlyRevealed
#print axioms CE.Uncertainty.UniformUnion
#print axioms CE.Uncertainty.uniformUnion_isOrderPair
#print axioms CE.Uncertainty.revealed_or_strict_of_pair
#print axioms CE.Uncertainty.claim_8_4_constants_complete
#print axioms CE.Uncertainty.theorem_8_10_necessary
#print axioms CE.Uncertainty.UniformUnionRefl
#print axioms CE.Uncertainty.uniformUnionRefl_cases
#print axioms CE.Uncertainty.uniformUnionRefl_acyclic
#print axioms CE.Uncertainty.theorem_8_10_distinct
#print axioms CE.Uncertainty.theorem_8_10
#print axioms CE.Uncertainty.claim_8_4_act_dependent_test
#print axioms CE.Uncertainty.certaintyTable
#print axioms CE.Uncertainty.certaintyTableBad
#print axioms CE.Uncertainty.uncertainTable
#print axioms CE.Uncertainty.certaintyTable_valid
#print axioms CE.Uncertainty.certaintyTableBad_valid
#print axioms CE.Uncertainty.uncertainTable_valid
#print axioms CE.Uncertainty.certaintyInclusive_ofTable
#print axioms CE.Uncertainty.theorem_8_10_instance
#print axioms CE.Uncertainty.theorem_8_10_violation
#print axioms CE.Uncertainty.theorem_8_10_needs_certainty
