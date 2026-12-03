/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Production.Profit

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/ProductionProperties.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Production possibilities and profit maximization

Kreps, Chapter 9, pp. 198–204. The book permits zero-scale contractions and constant
returns. Strictly positive scaling is separately named as an auxiliary convention.
Profit and supply are the attributed local definitions in `Profit`.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Kreps p. 198: every enlargement of a feasible plan is feasible. -/
def IncreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 1 < a → a • z ∈ Z

/-- Auxiliary convention: every strictly positive contraction of a feasible plan is feasible. -/
def PositiveDecreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a < 1 → a • z ∈ Z

/-- Auxiliary convention: scaling by any strictly positive number preserves feasibility. -/
def PositiveConstantReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 < a → a • z ∈ Z

/-- Kreps p. 198: every contraction, including scale zero, of a feasible plan is feasible. -/
def DecreasingReturns (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ a : ℝ, 0 ≤ a → a < 1 → a • z ∈ Z

/-- The book's contraction convention agrees with the weak-endpoint MWG convention. -/
theorem decreasingReturns_iff (Z : Set (Fin k → ℝ)) :
    DecreasingReturns Z ↔ NonincreasingReturns Z := by
  constructor
  · intro h z hz a ha ha1
    rcases ha1.eq_or_lt with he | he
    · simpa only [he, one_smul] using hz
    · exact h z hz a ha he
  · intro h z hz a ha ha1
    exact h z hz a ha ha1.le

/-- The strict enlargement convention agrees with the weak enlargement convention. -/
theorem increasingReturns_iff (Z : Set (Fin k → ℝ)) :
    IncreasingReturns Z ↔ NondecreasingReturns Z := by
  constructor
  · intro h z hz a ha
    rcases ha.eq_or_lt with h1 | h1
    · simpa [← h1] using hz
    · exact h z hz a h1
  · intro h z hz a ha
    exact h z hz a ha.le

/-- Constant returns combine the two scale properties, including the scale-one case. -/
theorem positiveConstantReturns_iff (Z : Set (Fin k → ℝ)) :
    PositiveConstantReturns Z ↔ IncreasingReturns Z ∧ PositiveDecreasingReturns Z := by
  constructor
  · intro h
    exact ⟨fun z hz a ha => h z hz a (lt_trans zero_lt_one ha),
      fun z hz a ha _ => h z hz a ha⟩
  · rintro ⟨hi, hd⟩ z hz a ha
    rcases lt_trichotomy a 1 with h | h | h
    · exact hd z hz a ha h
    · simpa [h] using hz
    · exact hi z hz a h

/-- The book's zero-scale constant returns are equivalent to increasing and decreasing returns. -/
theorem constantReturns_iff_book (Z : Set (Fin k → ℝ)) :
    ConstantReturns Z ↔ IncreasingReturns Z ∧ DecreasingReturns Z := by
  rw [constantReturns_iff, increasingReturns_iff, decreasingReturns_iff]
  exact and_comm

/-- Zero-scale feasibility distinguishes constant returns from the positive-scale auxiliary. -/
theorem constantReturns_iff_positive_and_zero {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ConstantReturns Z ↔ PositiveConstantReturns Z ∧ (0 : Fin k → ℝ) ∈ Z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hne
    exact ⟨fun z hz a ha => h z hz a ha.le, by simpa using h z hz 0 le_rfl⟩
  · rintro ⟨h, hzero⟩ z hz a ha
    rcases ha.eq_or_lt with he | he
    · simp only [← he, zero_smul]
      exact hzero
    · exact h z hz a he

/-- Proposition 9.1: strictly positive profit under increasing returns is infinite. -/
theorem proposition_9_1 {Z : Set (Fin k → ℝ)} (hZ : IncreasingReturns Z)
    {p : Fin k → ℝ} (hprofit : 0 < profitFn Z p) : profitFn Z p = ⊤ := by
  rcases exercise_5_C_1 ((increasingReturns_iff Z).mp hZ) p with h | h
  · exact (not_le_of_gt hprofit h).elim
  · exact h

/-- Corollary 9.2: shutdown and increasing returns imply zero or infinite profit. -/
theorem corollary_9_2 {Z : Set (Fin k → ℝ)} (hZ : IncreasingReturns Z)
    (hzero : 0 ∈ Z) (p : Fin k → ℝ) : profitFn Z p = 0 ∨ profitFn Z p = ⊤ := by
  rcases exercise_5_C_1 ((increasingReturns_iff Z).mp hZ) p with h | h
  · left
    exact le_antisymm h (by simpa using le_profitFn (p := p) hzero)
  · exact Or.inr h

/-- Proposition 9.3, homogeneity at strictly positive scales, including infinite profit. -/
theorem proposition_9_3_homogeneity (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    {a : ℝ} (ha : 0 < a) : profitFn Z (a • p) = (a : EReal) * profitFn Z p :=
  proposition_5_C_1_i Z p ha

/-- The zero-price value is zero for every nonempty production set. -/
theorem profitFn_zero {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    profitFn Z 0 = 0 := by
  apply le_antisymm
  · exact profitFn_le fun _ _ => by simp
  · obtain ⟨z, hz⟩ := hne
    simpa using le_profitFn (p := 0) hz

/-- Proposition 9.3, convexity with the extended-real conventions of p. 202. -/
theorem proposition_9_3_convex (Z : Set (Fin k → ℝ)) (p q : Fin k → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    profitFn Z (a • p + (1 - a) • q) ≤
      (a : EReal) * profitFn Z p + ((1 - a : ℝ) : EReal) * profitFn Z q :=
  proposition_5_C_1_ii Z p q ha ha1

/-- The linear supporting-functional formulation of a profit subgradient, p. 203. -/
def ProfitSubgradient (Z : Set (Fin k → ℝ)) (p z : Fin k → ℝ) : Prop :=
  ((p ⬝ᵥ z : ℝ) : EReal) = profitFn Z p ∧
    ∀ q : Fin k → ℝ, StrictlyPositive q → ((q ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z q

/-- Proposition 9.3, subgradient characterization for a feasible candidate. -/
theorem proposition_9_3_subgradient {Z : Set (Fin k → ℝ)} {p z : Fin k → ℝ}
    (hz : z ∈ Z) : z ∈ supply Z p ↔ ProfitSubgradient Z p z := by
  rw [mem_supply_iff]
  exact ⟨fun h => ⟨h.2, fun _ _ => le_profitFn hz⟩, fun h => ⟨hz, h.1⟩⟩

/-- Proposition 9.4: a convex technology has a convex optimal-netput correspondence. -/
theorem proposition_9_4 {Z : Set (Fin k → ℝ)} (hZ : Convex ℝ Z)
    (p : Fin k → ℝ) : Convex ℝ (supply Z p) :=
  proposition_5_C_1_v_convex hZ p

/-- The precise one-improved-combination assumption of Proposition 9.5. -/
def ImprovedCombination (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → ∃ a : ℝ, ∃ d : Fin k → ℝ,
    0 < a ∧ a < 1 ∧ 0 ≤ d ∧ d ≠ 0 ∧ d + a • z + (1 - a) • w ∈ Z

/-- Strictly positive prices value every nonzero nonnegative vector strictly positively. -/
theorem dot_pos_of_nonneg_ne_zero {p d : Fin k → ℝ} (hp : StrictlyPositive p)
    (hd : 0 ≤ d) (hne : d ≠ 0) : 0 < p ⬝ᵥ d := by
  have hex : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => le_antisymm (h i) (hd i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hd j))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) hi⟩

/-- Proposition 9.5: the book's weak strict-convexity condition implies uniqueness. -/
theorem proposition_9_5 {Z : Set (Fin k → ℝ)} (hZ : ImprovedCombination Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : (supply Z p).Subsingleton := by
  intro z hz w hw
  by_contra hne
  obtain ⟨a, d, ha, ha1, hd, hd0, hmem⟩ := hZ z hz.1 w hw.1 hne
  have heq : p ⬝ᵥ z = p ⬝ᵥ w := le_antisymm (hw.2 z hz.1) (hz.2 w hw.1)
  have hmax := hz.2 _ hmem
  have hpos := dot_pos_of_nonneg_ne_zero hp hd hd0
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hmax
  rw [heq] at hmax
  nlinarith

/-- Proposition 9.6: optimal plans are homogeneous of degree zero in prices. -/
theorem proposition_9_6 (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    {a : ℝ} (ha : 0 < a) : supply Z (a • p) = supply Z p :=
  proposition_5_C_1_iv Z p ha

/-- Lemma 9.12: the law of supply holds between any two optimal production plans. -/
theorem lemma_9_12 {Z : Set (Fin k → ℝ)} {p q z w : Fin k → ℝ}
    (hz : z ∈ supply Z p) (hw : w ∈ supply Z q) : 0 ≤ (p - q) ⬝ᵥ (z - w) :=
  law_of_supply hz hw

/-- Corollary 9.13: an increase in one price weakly increases that good's net output. -/
theorem corollary_9_13 {Z : Set (Fin k → ℝ)} {p q z w : Fin k → ℝ}
    (hz : z ∈ supply Z p) (hw : w ∈ supply Z q) (i : Fin k)
    (hother : ∀ j, j ≠ i → p j = q j) (hi : q i < p i) : w i ≤ z i := by
  have hsum : (p - q) ⬝ᵥ (z - w) = (p i - q i) * (z i - w i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp [hother j hji]
    · simp
  have h := lemma_9_12 hz hw
  rw [hsum] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hi)).mp h)

end Kreps.ProducerConsumerSurplus.Production
