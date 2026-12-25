/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiFechnerTransitivity.Fechnerian
import StrzaleckiStochasticRisk.ComparisonTable

/-!
# Weak, moderate and strong stochastic transitivity

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (pp. 39-40), the notions of transitivity and
Examples 3.24 and 3.25.

* `StochPref`, `WST` and `SST` are the definitions of the project on stochastic choice over
  lotteries, where they are stated for an arbitrary set of alternatives. New here: `MST`, and the
  stronger forms `SSTPlus` (Axiom 3.27) and `MSTPlus` (Axiom 3.31).
* The implications are `SST⁺ ⇒ SST ⇒ MST⁺ ⇒ MST ⇒ WST`, and none can be reversed: there are
  counterexamples with three alternatives.
* Example 3.24, the Condorcet paradox, is correct. In Example 3.25, the intransitive dice, each die
  beats the next one with probability `5/9`, not `2/3`; the violation of weak transitivity remains.

All axioms use the convention `ρ(x, x) = 1/2` of the book, so the alternatives in them may coincide.
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST condorcetOrder)

variable {X : Type*}

/-! ### The axioms -/

/-- **Moderate stochastic transitivity** (Strzalecki, p. 39): if `ρ(x, y) ≥ 1/2` and
`ρ(y, z) ≥ 1/2`, then `ρ(x, z) ≥ min (ρ(x, y), ρ(y, z))`. -/
def MST (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z →
  min (ρ.binary x y) (ρ.binary y z) ≤ ρ.binary x z

/-- **Axiom 3.27, SST⁺** (Strzalecki, p. 40): strong stochastic transitivity, and if both
hypotheses `ρ(x, y) > 1/2` and `ρ(y, z) > 1/2` are strict, then so is the conclusion
`ρ(x, z) > max (ρ(x, y), ρ(y, z))`. -/
def SSTPlus (ρ : SCF X) : Prop := SST ρ ∧ ∀ x y z, 1 / 2 < ρ.binary x y → 1 / 2 < ρ.binary y z →
  max (ρ.binary x y) (ρ.binary y z) < ρ.binary x z

/-- **Axiom 3.31, MST⁺** (Strzalecki, p. 40): if `ρ(x, y) ≥ 1/2` and `ρ(y, z) ≥ 1/2`, then
`ρ(x, z) > min (ρ(x, y), ρ(y, z))` or `ρ(x, z) = ρ(x, y) = ρ(y, z)`. -/
def MSTPlus (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z →
  min (ρ.binary x y) (ρ.binary y z) < ρ.binary x z ∨
    (ρ.binary x z = ρ.binary x y ∧ ρ.binary x y = ρ.binary y z)

/-! ### Stochastic preference -/

/-- The stochastic preference is reflexive, because `ρ(x, x) = 1/2`. -/
theorem stochPref_refl (ρ : SCF X) (x : X) : StochPref ρ x x := (ρ.binary_self x).ge

/-- The stochastic preference is complete. -/
theorem stochPref_total (ρ : SCF X) (x y : X) : StochPref ρ x y ∨ StochPref ρ y x := by
  have h := ρ.binary_add x y
  unfold StochPref
  by_contra! h1
  linarith

/-- Strict stochastic preference: `¬ y ≽* x` iff `ρ(x, y) > 1/2`. -/
theorem not_stochPref_iff (ρ : SCF X) (x y : X) : ¬ StochPref ρ y x ↔ 1 / 2 < ρ.binary x y := by
  have h := ρ.binary_add x y
  unfold StochPref
  constructor <;> intro h1 <;> [rw [not_le] at h1; rw [not_le]] <;> linarith

/-- **Weak stochastic transitivity is transitivity of the stochastic preference** (Strzalecki,
p. 39): `ρ(x, y) ≥ 1/2` and `ρ(y, z) ≥ 1/2` imply `ρ(x, z) ≥ 1/2` iff `≽*` is transitive. -/
theorem claim_3_7_wst_iff_transitive (ρ : SCF X) :
    (∀ x y z, 1 / 2 ≤ ρ.binary x y → 1 / 2 ≤ ρ.binary y z → 1 / 2 ≤ ρ.binary x z) ↔
      IsTrans X (StochPref ρ) := ⟨fun h => ⟨h⟩, fun h => h.trans⟩

/-! ### Implications -/

theorem SSTPlus.sst {ρ : SCF X} (h : SSTPlus ρ) : SST ρ := h.1

/-- Strong stochastic transitivity implies MST⁺. -/
theorem claim_3_7_sst_mstPlus {ρ : SCF X} (h : SST ρ) : MSTPlus ρ := by
  intro x y z h1 h2
  have h3 := h x y z h1 h2
  rcases lt_trichotomy (ρ.binary x y) (ρ.binary y z) with h4 | h4 | h4
  · left
    rw [min_eq_left h4.le]
    exact h4.trans_le ((le_max_right _ _).trans h3)
  · rw [h4, max_self] at h3
    rw [h4, min_self]
    rcases h3.lt_or_eq with h5 | h5
    · exact Or.inl h5
    · exact Or.inr ⟨h5.symm, rfl⟩
  · left
    rw [min_eq_right h4.le]
    exact h4.trans_le ((le_max_left _ _).trans h3)

/-- MST⁺ implies moderate stochastic transitivity. -/
theorem claim_3_7_mstPlus_mst {ρ : SCF X} (h : MSTPlus ρ) : MST ρ := by
  intro x y z h1 h2
  rcases h x y z h1 h2 with h3 | ⟨h3, h4⟩
  · exact h3.le
  · rw [h3]
    exact min_le_left _ _

/-- Moderate stochastic transitivity implies weak stochastic transitivity. -/
theorem claim_3_7_mst_wst {ρ : SCF X} (h : MST ρ) : WST ρ := fun x y z h1 h2 =>
  (le_min h1 h2).trans (h x y z h1 h2)

/-- Strong stochastic transitivity implies moderate stochastic transitivity. -/
theorem claim_3_7_sst_mst {ρ : SCF X} (h : SST ρ) : MST ρ :=
  claim_3_7_mstPlus_mst (claim_3_7_sst_mstPlus h)

/-! ### None of the implications can be reversed -/

/-- The binary choice probabilities `ρ(0, 1) = p`, `ρ(1, 2) = q` and `ρ(0, 2) = r` on three
alternatives. -/
noncomputable def threeTable (p q r : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, p, r], ![1 - p, 1 / 2, q], ![1 - r, 1 - q, 1 / 2]]

/-- Every choice of `p, q, r ∈ [0, 1]` belongs to a stochastic choice function. -/
theorem exists_scf_threeTable {p q r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) :
    ∃ ρ : SCF (Fin 3), ∀ i j, ρ.binary i j = threeTable p q r i j := by
  refine exists_scf_of_binary _ (fun i j => ?_) fun i j => ?_
  · fin_cases i <;> fin_cases j <;> simp [threeTable] <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [threeTable] <;> norm_num

/-- **Strong transitivity is weaker than SST⁺** ("a slight strengthening", Strzalecki, p. 40): take
`ρ(x, y) = ρ(y, z) = ρ(x, z) = 3/5`. -/
theorem claim_3_7_sst_not_sstPlus : ∃ ρ : SCF (Fin 3), SST ρ ∧ ¬ SSTPlus ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 3 / 5) (q := 3 / 5) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1.2 0 1 2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-- MST⁺ does not imply strong transitivity: `ρ(x, y) = 3/5`, `ρ(y, z) = 4/5`,
`ρ(x, z) = 7/10`. -/
theorem claim_3_7_mstPlus_not_sst : ∃ ρ : SCF (Fin 3), MSTPlus ρ ∧ ¬ SST ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 3 / 5) (q := 4 / 5) (r := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1 0 1 2
    unfold StochPref at h2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-- **MST⁺ is slightly stronger than moderate transitivity** (Strzalecki, p. 40):
`ρ(x, y) = ρ(x, z) = 3/5` and `ρ(y, z) = 7/10`. -/
theorem claim_3_7_mst_not_mstPlus : ∃ ρ : SCF (Fin 3), MST ρ ∧ ¬ MSTPlus ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 3 / 5) (q := 7 / 10) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1 0 1 2
    unfold StochPref at h2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-- Weak transitivity does not imply moderate transitivity: `ρ(x, y) = ρ(y, z) = 4/5` and
`ρ(x, z) = 3/5`. -/
theorem claim_3_7_wst_not_mst : ∃ ρ : SCF (Fin 3), WST ρ ∧ ¬ MST ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 4 / 5) (q := 4 / 5) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, fun x y z => ?_, fun h1 => ?_⟩
  · unfold StochPref
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]
  · have h2 := h1 0 1 2
    unfold StochPref at h2
    rw [h, h, h] at h2
    norm_num [threeTable] at h2

/-! ### Example 3.24 -/

/-- The weights `1/3, 1/3, 1/3` on the orders `x ≻ y ≻ z`, `y ≻ z ≻ x`, `z ≻ x ≻ y` of Example 3.24,
with `x, y, z = 0, 1, 2`. -/
noncomputable def condorcetLaw : CE.StochasticChoice.StrictUtility (Fin 3) → ℝ :=
  mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder

/-- The three orders are the ones of the book. -/
theorem condorcetOrder_spec :
    (condorcetOrder 0 1 < condorcetOrder 0 0 ∧ condorcetOrder 0 2 < condorcetOrder 0 1) ∧
    (condorcetOrder 1 2 < condorcetOrder 1 1 ∧ condorcetOrder 1 0 < condorcetOrder 1 2) ∧
    (condorcetOrder 2 0 < condorcetOrder 2 2 ∧ condorcetOrder 2 1 < condorcetOrder 2 0) := by
  decide

/-- A stochastic choice function with the distribution `condorcetLaw` exists. -/
theorem exists_condorcet : ∃ ρ : SCF (Fin 3), PreferenceRep condorcetLaw ρ := by
  have h0 : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ => by norm_num
  have := isProbabilityMeasure_finiteLaw h0 (by norm_num)
  let U : Fin 3 → Fin 3 → ℝ := fun i x => ((condorcetOrder i x : Fin _) : ℕ)
  have hU : Measurable U := measurable_of_finite U
  have hle : ∀ i x y, U i y ≤ U i x ↔ condorcetOrder i y ≤ condorcetOrder i x := fun i x y => by
    simp only [U, Nat.cast_le, Fin.val_fin_le]
  have hp : IsProper (finiteLaw fun _ : Fin 3 => (1 / 3 : ℝ)) U := by
    refine isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he => hxy ?_
    exact (condorcetOrder i).injective
      (le_antisymm ((hle i y x).1 he.le) ((hle i x y).1 he.ge))
  have h1 := ruRep_scfOfProper _ U hU hp
  have hw : CE.StochasticChoice.IsPreferenceDistribution condorcetLaw :=
    isPreferenceDistribution_mixPreference h0 (by norm_num) _
  refine ⟨scfOfProper _ U hU hp, hw, fun A _ x hx => ?_⟩
  rw [h1.prob_eq A x hx, condorcetLaw, sum_mixPreference]
  have h2 : argmaxEvent U A x = {i | ∀ y ∈ A, condorcetOrder i y ≤ condorcetOrder i x} := by
    ext i
    exact forall₂_congr fun y _ => hle i x y
  rw [h2]
  convert finiteLaw_real_setOf h0 fun i => ∀ y ∈ A, condorcetOrder i y ≤ condorcetOrder i x

/-- **Example 3.24, the Condorcet paradox** (Strzalecki, p. 39): with weight `1/3` on each of the
orders `x ≻ y ≻ z`, `y ≻ z ≻ x`, `z ≻ x ≻ y` we have `ρ(x, y) = ρ(y, z) = ρ(z, x) = 2/3`, and weak
stochastic transitivity fails. -/
theorem example_3_24 {ρ : SCF (Fin 3)} (h : PreferenceRep condorcetLaw ρ) :
    ρ.binary 0 1 = 2 / 3 ∧ ρ.binary 1 2 = 2 / 3 ∧ ρ.binary 2 0 = 2 / 3 ∧ ¬ WST ρ := by
  have key : ∀ x y : Fin 3, x ≠ y → ρ.binary x y =
      ∑ i with ∀ z ∈ ({x, y} : Finset (Fin 3)), condorcetOrder i z ≤ condorcetOrder i x,
        (1 / 3 : ℝ) := fun x y hxy => by
    rw [ρ.binary_of_ne hxy, h.2 {x, y} trivial x (by simp), condorcetLaw, sum_mixPreference]
    congr!
  have h01 : ρ.binary 0 1 = 2 / 3 := by
    rw [key 0 1 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({0, 1} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 0).card = 2 by decide]
    norm_num
  have h12 : ρ.binary 1 2 = 2 / 3 := by
    rw [key 1 2 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({1, 2} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 1).card = 2 by decide]
    norm_num
  have h20 : ρ.binary 2 0 = 2 / 3 := by
    rw [key 2 0 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({2, 0} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 2).card = 2 by decide]
    norm_num
  refine ⟨h01, h12, h20, fun hw => ?_⟩
  have h1 : StochPref ρ 0 2 := hw 0 1 2 (by rw [StochPref, h01]; norm_num)
    (by rw [StochPref, h12]; norm_num)
  unfold StochPref at h1
  linarith [ρ.binary_add 0 2]

/-- **Random utility can violate weak stochastic transitivity** (Strzalecki, p. 39). -/
theorem claim_3_7_ru_not_wst : ∃ ρ : SCF (Fin 3), HasRU ρ ∧ ¬ WST ρ := by
  obtain ⟨ρ, h⟩ := exists_condorcet
  exact ⟨ρ, (hasPreferenceRep_iff_hasRU ρ).1 ⟨_, h⟩, (example_3_24 h).2.2.2⟩

/-! ### Example 3.25 -/

/-- The sides of the three dice `x, y, z = 0, 1, 2` of Example 3.25. -/
def diceSides : Fin 3 → Fin 6 → ℕ :=
  ![![2, 2, 4, 4, 9, 9], ![1, 1, 6, 6, 8, 8], ![3, 3, 5, 5, 7, 7]]

/-- The law of three independent throws of a fair die: weight `1/216` on each triple of sides. -/
noncomputable def diceLaw : Measure (Fin 3 → Fin 6) := finiteLaw fun _ => (1 / 216 : ℝ)

/-- The random utility of Example 3.25: the utility of a die is the number that it shows. -/
def diceUtility (ω : Fin 3 → Fin 6) (x : Fin 3) : ℝ := diceSides x (ω x)

/-- The dice never show equal numbers, so they define a stochastic choice function. -/
theorem exists_dice : ∃ ρ : SCF (Fin 3), RURep diceLaw diceUtility ρ := by
  have h0 : ∀ _ : Fin 3 → Fin 6, (0 : ℝ) ≤ 1 / 216 := fun _ => by norm_num
  have : IsProbabilityMeasure diceLaw := isProbabilityMeasure_finiteLaw h0 (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    norm_num)
  have h1 : ∀ x y : Fin 3, x ≠ y → ∀ i j, diceSides x i ≠ diceSides y j := by decide
  have hp : IsProper diceLaw diceUtility := isProper_iff.2 fun x y hxy =>
    Filter.Eventually.of_forall fun ω he => h1 x y hxy (ω x) (ω y) (Nat.cast_injective he)
  exact ⟨_, ruRep_scfOfProper _ _ (measurable_of_finite _) hp⟩

/-- **Example 3.25, the intransitive dice** (Strzalecki, p. 39), corrected: each die beats the next
one with probability `ρ(x, y) = ρ(y, z) = ρ(z, x) = 5/9`, and weak stochastic transitivity fails. -/
theorem example_3_25 {ρ : SCF (Fin 3)} (h : RURep diceLaw diceUtility ρ) :
    ρ.binary 0 1 = 5 / 9 ∧ ρ.binary 1 2 = 5 / 9 ∧ ρ.binary 2 0 = 5 / 9 ∧ ¬ WST ρ := by
  have key : ∀ x y : Fin 3, x ≠ y → ρ.binary x y = ((Finset.univ.filter
      fun ω : Fin 3 → Fin 6 => diceSides y (ω y) ≤ diceSides x (ω x)).card : ℝ) / 216 := by
    intro x y hxy
    have h2 : argmaxEvent diceUtility {x, y} x =
        {ω | diceSides y (ω y) ≤ diceSides x (ω x)} := by
      ext ω
      simp [argmaxEvent, diceUtility]
    rw [ρ.binary_of_ne hxy, h.prob_eq {x, y} x (by simp), h2, diceLaw,
      finiteLaw_real_setOf (fun _ => by norm_num), Finset.sum_const, nsmul_eq_mul]
    ring
  have h01 : ρ.binary 0 1 = 5 / 9 := by
    rw [key 0 1 (by decide), show (Finset.univ.filter fun ω : Fin 3 → Fin 6 =>
      diceSides 1 (ω 1) ≤ diceSides 0 (ω 0)).card = 120 by decide +kernel]
    norm_num
  have h12 : ρ.binary 1 2 = 5 / 9 := by
    rw [key 1 2 (by decide), show (Finset.univ.filter fun ω : Fin 3 → Fin 6 =>
      diceSides 2 (ω 2) ≤ diceSides 1 (ω 1)).card = 120 by decide +kernel]
    norm_num
  have h20 : ρ.binary 2 0 = 5 / 9 := by
    rw [key 2 0 (by decide), show (Finset.univ.filter fun ω : Fin 3 → Fin 6 =>
      diceSides 0 (ω 0) ≤ diceSides 2 (ω 2)).card = 120 by decide +kernel]
    norm_num
  refine ⟨h01, h12, h20, fun hw => ?_⟩
  have h1 : StochPref ρ 0 2 := hw 0 1 2 (by rw [StochPref, h01]; norm_num)
    (by rw [StochPref, h12]; norm_num)
  unfold StochPref at h1
  linarith [ρ.binary_add 0 2]

/-- **Example 3.25 as printed is false** (Strzalecki, p. 39): the probabilities are not `2/3`. -/
theorem example_3_25_printed_false {ρ : SCF (Fin 3)} (h : RURep diceLaw diceUtility ρ) :
    ρ.binary 0 1 ≠ 2 / 3 ∧ ρ.binary 1 2 ≠ 2 / 3 ∧ ρ.binary 2 0 ≠ 2 / 3 := by
  obtain ⟨h1, h2, h3, -⟩ := example_3_25 h
  rw [h1, h2, h3]
  norm_num

end Strzalecki.FechnerTransitivity
