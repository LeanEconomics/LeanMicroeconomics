/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.Definitions
import BorgersIncentiveCompatibility.RevenueEquivalence

/-!
# Uniqueness of the transfers

Börgers, Proposition 7.3 (p. 132): on convex type spaces with convex utilities the transfers of a
dominant strategy incentive-compatible mechanism are determined by the decision rule up to a
function of the types of the others.

The printed statement inherits the gap of Proposition 5.8: a convex function may jump at the
boundary of its domain (`proposition_7_3_printed_false`). It holds if the utilities are also
continuous in the type, for which continuity along segments suffices, or if the type spaces are
open.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} [DecidableEq ι]

/-- If for every agent the transfers in the sense of Chapter 5 are unique up to a constant, then the
transfers of a dominant strategy mechanism are unique up to functions of the types of the
others. -/
theorem transfers_unique_of_sections {Θ : ι → Type*} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ}
    (huniq : ∀ i (r : Θ i → A) (p p' : Θ i → ℝ),
      IncentiveCompatibility.IsIncentiveCompatible (u i) r p →
      (IncentiveCompatibility.IsIncentiveCompatible (u i) r p' ↔ ∃ c : ℝ, ∀ x, p' x = p x + c))
    (hIC : IsDSIC u q t) (t' : ι → ((i : ι) → Θ i) → ℝ) :
    IsDSIC u q t' ↔ ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) := by
  have h := isDSIC_iff_sections.1 hIC
  constructor
  · intro h' i
    have h' := isDSIC_iff_sections.1 h'
    obtain ⟨τ, hτ⟩ := (exists_others_iff i fun θ => t' i θ - t i θ).1 fun θ x => by
      obtain ⟨c, hc⟩ := (huniq i _ _ _ (h i θ)).1 (h' i θ)
      have h1 := hc x
      have h2 := hc (θ i)
      simp only [sectionRule, Function.update_eq_self] at h1 h2
      linarith
    exact ⟨τ, fun θ => by linarith [hτ θ]⟩
  · intro h'
    refine isDSIC_iff_sections.2 fun i θ => ?_
    obtain ⟨τ, hτ⟩ := h' i
    exact (huniq i _ _ _ (h i θ)).2 ⟨τ (others i θ), fun x => by simp [sectionRule, hτ]⟩

variable {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- **Proposition 7.3** with the weakest continuity assumption: the utilities are convex in the type
and continuous along segments in the convex type spaces. -/
theorem proposition_7_3_segment {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun r : ℝ => u i a (AffineMap.lineMap x y r)) (Set.Icc 0 1))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t) (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.proposition_5_8_segment (hS i) (hconv i) (hcont i) hp p') hIC t'

variable [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, ContinuousSMul ℝ (E i)]

/-- **Proposition 7.3** (Börgers, p. 132), corrected. Let every type space be a convex set and let
the utility of every alternative be a convex and continuous function of the type. If `(q, t)` is
dominant strategy incentive-compatible, then `(q, t')` is so if and only if for every agent `i`
there is a function `τᵢ` of the types of the others with `t'ᵢ θ = tᵢ θ + τᵢ θ₋ᵢ`. The type spaces
may lie in any topological vector spaces, not only in Euclidean ones. -/
theorem proposition_7_3 {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t) (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.proposition_5_8 (hS i) (hconv i) (hcont i) hp p') hIC t'

/-- **Proposition 7.3** as printed is true for open convex type spaces: no continuity assumption is
needed. -/
theorem proposition_7_3_isOpen {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    (hO : ∀ i, IsOpen (S i)) {u : (i : ι) → A → E i → ℝ}
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t) (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.proposition_5_8_isOpen (hS i) (hO i) (hconv i) hp p') hIC t'

omit [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)] in
/-- **Text of Section 7.2** (Börgers, p. 130), alternatives which are lotteries: with expected
utilities and convex sets of Bernoulli utilities the transfers are unique up to functions of the
types of the others. -/
theorem claim_7_2_lotteries {κ : Type*} [Fintype κ] {S : ι → Set (κ → ℝ)}
    (hS : ∀ i, Convex ℝ (S i))
    {q : ((i : ι) → S i) → IncentiveCompatibility.RichLottery κ} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i p (x : S i) => IncentiveCompatibility.richExpectedUtility p x) q t)
    (t' : ι → ((i : ι) → S i) → ℝ) :
    IsDSIC (fun i p (x : S i) => IncentiveCompatibility.richExpectedUtility p x) q t' ↔
      ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ) :=
  transfers_unique_of_sections (fun i _ _ p' hp =>
    IncentiveCompatibility.claim_5_8_lotteries (hS i) hp p') hIC t'

/-! ## The printed statement fails -/

/-- The utilities of the counterexample: agent `0` is the agent of the counterexample to
Proposition 5.8 (alternative `true` is worth one unit to type `1` and nothing to the other types),
agent `1` is indifferent between all alternatives. -/
noncomputable def jumpUtility (i : Fin 2) (a : Bool) (x : ℝ) : ℝ :=
  if i = 0 then IncentiveCompatibility.revenueJumpUtility a x else 0

theorem jumpUtility_convexOn (i : Fin 2) (a : Bool) :
    ConvexOn ℝ (Set.Icc 0 1) (jumpUtility i a) := by
  fin_cases i
  · exact IncentiveCompatibility.revenueJumpUtility_convexOn a
  · exact convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)

/-- The rule of the counterexample: alternative `true` for the type `1` of agent `0`. -/
noncomputable def jumpRule (θ : Fin 2 → Set.Icc (0 : ℝ) 1) : Bool := decide (1 ≤ (θ 0 : ℝ))

/-- The transfers of the counterexample: agent `0` pays `c` for alternative `true`. -/
noncomputable def jumpTransfer (c : ℝ) (i : Fin 2) (θ : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  if i = 0 ∧ 1 ≤ (θ 0 : ℝ) then c else 0

/-- Every price between zero and one implements the rule of the counterexample. -/
theorem jump_isDSIC {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    IsDSIC (fun i a (x : Set.Icc (0 : ℝ) 1) => jumpUtility i a x) jumpRule (jumpTransfer c) := by
  intro θ i x
  fin_cases i
  · have := IncentiveCompatibility.revenueJump_incentiveCompatible hc hc' (θ 0) x
    simpa [jumpUtility, jumpRule, jumpTransfer] using this
  · simp [jumpUtility, jumpTransfer]

/-- **Proposition 7.3** (Börgers, p. 132) is false as printed, without continuity: with two agents,
types in `[0, 1]`, two alternatives and utilities which are convex in the type, two mechanisms with
the same decision rule can differ by more than functions of the types of the others. -/
theorem proposition_7_3_printed_false :
    ¬ ∀ (A : Type) [Finite A] (S : Fin 2 → Set ℝ) (u : Fin 2 → A → ℝ → ℝ)
      (q : ((i : Fin 2) → S i) → A) (t t' : Fin 2 → ((i : Fin 2) → S i) → ℝ),
      (∀ i, Convex ℝ (S i)) → (∀ i a, ConvexOn ℝ (S i) (u i a)) →
      IsDSIC (fun i a (x : S i) => u i a x) q t →
      (IsDSIC (fun i a (x : S i) => u i a x) q t' ↔
        ∀ i, ∃ τ : Others (fun i => S i) i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ)) := by
  intro h
  obtain ⟨τ, hτ⟩ := (h Bool (fun _ => Set.Icc 0 1) jumpUtility jumpRule _ _
    (fun _ => convex_Icc 0 1) jumpUtility_convexOn (jump_isDSIC le_rfl zero_le_one)).1
    (jump_isDSIC zero_le_one le_rfl) 0
  let θ : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_rfl, zero_le_one⟩
  have h0 := hτ θ
  have h1 := hτ (Function.update θ 0 ⟨1, zero_le_one, le_rfl⟩)
  rw [others_update] at h1
  norm_num [jumpTransfer, θ] at h0 h1
  linarith

end Borgers.DominantDesign
