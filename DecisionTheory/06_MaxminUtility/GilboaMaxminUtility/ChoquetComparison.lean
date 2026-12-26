/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.EventsHedging
import GilboaMaxminUtility.CapacityCore
import GilboaMaxminUtility.MaxminTheorem
import TopkisConvexGames.CoreBasics

/-!
# Choquet expected utility and maxmin expected utility

Gilboa, *Theory of Decision under Uncertainty*, Sections 18.1 and 18.2 (pp. 225-228).

* For a convex `v` a decision maker with Choquet expected utility is the same as one who maximizes
  the minimal expected utility over the core of `v` (p. 226).
* If `v` is not convex, no set of probabilities gives the Choquet integral, and the preference has
  no maxmin representation at all, whatever the utility (p. 228). The core of `v` may be empty or
  not; both cases have an example.
* A preference with Choquet expected utility is uncertainty averse iff `v` is convex (p. 225), and
  it is uncertainty loving if `v` is concave (p. 228).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility Topkis.ConvexGames

variable {S X : Type*} [Fintype S] {R : Act S X → Act S X → Prop} {u : X → ℝ}
  {v : Finset S → ℝ}

/-! ### Convex capacities -/

/-- **The cognitive interpretation of Choquet expected utility** (Gilboa, p. 226): for a convex
`v` Choquet expected utility is maxmin expected utility over the core of `v`. -/
theorem claim_18_2_cognitive [DecidableEq S] (h : IsChoquetRep v u R) (hv : IsConvexGame v) :
    (∀ f : Act S X, choquetValue v u f = maxminValue (priorCore v) u f) ∧
      IsMaxminRep (priorCore v) u R := by
  obtain ⟨h1, h2⟩ := (claim_18_1_schmeidler h.capacity).1 hv
  exact ⟨fun f => h2 _, priorCore_isPriorSet h1, priorCore_convex v, h.nonconstant, fun f g => by
    rw [h.represents, choquetValue, choquetValue, h2, h2]; rfl⟩

/-- **Without convexity the Choquet integral is not a minimum of expected values** (Gilboa,
p. 228): if `∫ φ dv` is the infimum of the expected values over a nonempty set of probabilities,
closed or not, for every `φ`, then `v` is convex, and the closed convex hull of the set is the
core of `v`. -/
theorem claim_18_2_nonconvex [DecidableEq S] (hv : IsCapacity v) {C : Set (S → ℝ)}
    (hC : C.Nonempty) (hC' : ∀ p ∈ C, IsProbVector p) (h : ∀ φ, choquet v φ = minExp C φ) :
    IsConvexGame v ∧ convexHull ℝ (closure C) = priorCore v := by
  obtain ⟨h1, h2⟩ := footnote_123 hC hC'
  have hconv : IsConvexGame v := by
    refine isConvexGame_iff.2 ⟨hv.empty, fun A B => ?_⟩
    have h3 := minExp_superadditive h1 (fun s => if s ∈ A then 1 else 0)
      fun s => if s ∈ B then 1 else 0
    rw [h2, h2, h2, ← h, ← h, ← h, choquet_two_indicators hv.empty, choquet_indicator hv.empty,
      choquet_indicator hv.empty] at h3
    exact h3
  obtain ⟨h4, h5⟩ := (claim_18_1_schmeidler hv).1 hconv
  obtain ⟨h6, h7, h8⟩ := claim_18_2_convex_hull_closed h1
  exact ⟨hconv, eq_of_minExp_eq h6 h7 (priorCore_isPriorSet h4) (priorCore_convex v)
    fun φ => by rw [h8, h2, ← h, h5]⟩

/-- **A preference with both representations** (Gilboa, p. 228): if a preference has a Choquet
expected utility representation with `v` and a maxmin representation with `C`, then `v` is convex
and `C` is its core. So for a `v` that is not convex the preference has no maxmin representation. -/
theorem claim_18_2_both [DecidableEq S] (h : IsChoquetRep v u R) {C : Set (S → ℝ)} {u' : X → ℝ}
    (h' : IsMaxminRep C u' R) : IsConvexGame v ∧ C = priorCore v := by
  obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
    (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u') (V := u) h'.const_iff h.const_iff
  obtain rfl : u = fun x => a * u' x + b := funext hab
  have h2 := h'.affine ha b
  have key : ∀ φ, choquet v φ = minExp C φ := by
    refine eq_of_eq_on_acts h.nonconstant
      (fun φ a b ha => choquet_affine h.capacity.empty h.capacity.univ φ ha.le b)
      (fun φ a b ha => minExp_affine h2.priors φ ha.le b) fun f => ?_
    have hax := h2.axioms
    have hS := hax.nontrivial.nonempty
    obtain ⟨P, hP⟩ := exists_certainty_equivalent hax.weakOrder hax.continuity hax.monotonicity
      h2.const_iff f
    have e1 := (h2.indiff_iff _ _).1 hP
    rw [maxminValue_const h2.priors] at e1
    have e2 := le_antisymm ((h.represents _ _).1 hP.2) ((h.represents _ _).1 hP.1)
    rw [choquetValue_const h.capacity] at e2
    exact e2.trans e1.symm
  obtain ⟨h3, h4⟩ := claim_18_2_nonconvex h.capacity h2.priors.nonempty h2.priors.prob key
  refine ⟨h3, ?_⟩
  rw [← h4, h2.priors.closed.closure_eq, h2.convex.convexHull_eq]

/-- **Uncertainty aversion is convexity** (Schmeidler; Gilboa, p. 225): a preference with Choquet
expected utility satisfies the axiom Uncertainty Aversion if and only if `v` is convex. -/
theorem claim_18_1_aversion_iff_convex [DecidableEq S] (h : IsChoquetRep v u R) :
    UncertaintyAversion R ↔ IsConvexGame v := by
  constructor
  · intro hU
    have hax := h.axioms
    obtain ⟨C, u', h'⟩ := theorem_9.1 ⟨hax.weakOrder, hax.continuity,
      claim_18_3_schmeidler_cIndependence hax, hax.monotonicity, hax.nontrivial, hU⟩
    exact (claim_18_2_both h h').1
  · exact fun hv => (claim_18_2_cognitive h hv).2.axioms.uncertaintyAversion

/-- **Uncertainty liking** (Gilboa, p. 228): for a concave `v` the preference is averse to
hedging, `f ≽ a f + (1 - a) g` whenever `f ∼ g`. -/
theorem claim_18_2_uncertainty_liking [DecidableEq S] (h : IsChoquetRep v u R)
    (hv : ∀ A B : Finset S, v (A ∪ B) + v (A ∩ B) ≤ v A + v B) (f g : Act S X)
    (hfg : IndiffPart R f g) (a : Weight) : R f (Mix a f g) := by
  have e := le_antisymm ((h.represents _ _).1 hfg.2) ((h.represents _ _).1 hfg.1)
  rw [h.represents]
  obtain ⟨p, hp, hpe⟩ := (claim_18_2_concave h.capacity hv (utilityOf u (Mix a f g))).1
  have h1 := (claim_18_2_concave h.capacity hv (utilityOf u f)).2 ⟨p, hp, rfl⟩
  have h2 := (claim_18_2_concave h.capacity hv (utilityOf u g)).2 ⟨p, hp, rfl⟩
  dsimp only at hpe h1 h2
  rw [utilityOf_mix, priorMean_add p (fun s => a.val * utilityOf u f s)
    fun s => (1 - a.val) * utilityOf u g s, priorMean_smul, priorMean_smul] at hpe
  have h3 := mul_le_mul_of_nonneg_left h1 a.2.1
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a.2.2)
  change choquetValue v u (Mix a f g) ≤ _
  change choquetValue v u f = choquetValue v u g at e
  rw [choquetValue, utilityOf_mix, ← hpe]
  change _ ≤ a.val * choquetValue v u f at h3
  change _ ≤ (1 - a.val) * choquetValue v u g at h4
  rw [← e] at h4
  linarith

/-! ### Examples -/

theorem majorityGame_isCapacity : IsCapacity majorityGame := by
  refine ⟨by simp [majorityGame], fun A B hAB => ?_, by simp [majorityGame]⟩
  have := Finset.card_le_card hAB
  unfold majorityGame
  split_ifs <;> first | omega | norm_num

/-- **A non-additive probability with an empty core** (Gilboa, p. 228): on three states, `v(A) = 1`
if `A` has at least two states and `v(A) = 0` otherwise. There is no candidate for `C`, and the
Choquet preference has no maxmin representation. -/
theorem claim_18_2_empty_core : IsCapacity majorityGame ∧ priorCore majorityGame = ∅ ∧
    ¬ IsConvexGame majorityGame := by
  have h1 : priorCore majorityGame = ∅ := by
    rw [priorCore_eq_core majorityGame_isCapacity, claim_5_1_core_empty.2]
  refine ⟨majorityGame_isCapacity, h1, fun h => ?_⟩
  have := claim_18_1_shapley h
  rw [claim_5_1_core_empty.2] at this
  exact Set.not_nonempty_empty this

/-- **A non-additive probability with a nonempty core that is not convex** (Gilboa, p. 228): the
capacity `urnCapacity` of Ellsberg's urn with three colours. Its core contains the uniform
probability, but the Choquet integral is not a minimum of expected values. -/
theorem claim_18_2_nonconvex_core : IsCapacity urnCapacity ∧
    (fun _ => 1 / 3) ∈ priorCore urnCapacity ∧ ¬ IsConvexGame urnCapacity := by
  refine ⟨urnCapacity_isCapacity, ⟨⟨fun _ => by norm_num, by simp⟩, fun A => ?_⟩, fun h => ?_⟩
  · have h1 : ∀ A : Finset (Fin 3), urnWeight A ≤ 10 * A.card := by decide
    have h2 : (urnWeight A : ℝ) ≤ 10 * A.card := by exact_mod_cast h1 A
    rw [urnCapacity, probSet, Finset.sum_const, nsmul_eq_mul]
    linarith
  · have h1 := (isConvexGame_iff.1 h).2 {0} {1}
    have e1 : urnWeight {0} = 10 := by decide
    have e2 : urnWeight {1} = 6 := by decide
    have e3 : urnWeight ({0} ∪ {1}) = 15 := by decide
    have e4 : urnWeight ({0} ∩ {1}) = 0 := by decide
    simp only [urnCapacity, e1, e2, e3, e4] at h1
    norm_num at h1

/-- **Choquet expected utility is not a special case of maxmin expected utility** (Gilboa,
p. 228): the Choquet preferences of the two examples satisfy the axioms of Theorem 8, but have no
maxmin representation. -/
theorem claim_18_2_choquet_not_maxmin {v : Finset (Fin 3) → ℝ}
    (hv : v = majorityGame ∨ v = urnCapacity) :
    let R : Act (Fin 3) Bool → Act (Fin 3) Bool → Prop := fun f g =>
      choquetValue v prizeUtility g ≤ choquetValue v prizeUtility f
    SchmeidlerAxioms R ∧ ¬ MaxminAxioms R ∧
      ¬ ∃ (C : Set (Fin 3 → ℝ)) (u : Bool → ℝ), IsMaxminRep C u R := by
  intro R
  have h1 : IsCapacity v ∧ ¬ IsConvexGame v := by
    rcases hv with rfl | rfl
    · exact ⟨claim_18_2_empty_core.1, claim_18_2_empty_core.2.2⟩
    · exact ⟨claim_18_2_nonconvex_core.1, claim_18_2_nonconvex_core.2.2⟩
  obtain ⟨h2, h3⟩ := theorem_8_instance (S := Fin 3) (u := prizeUtility) h1.1
    ⟨true, false, by norm_num [prizeUtility]⟩
  have h4 : ¬ ∃ (C : Set (Fin 3 → ℝ)) (u : Bool → ℝ), IsMaxminRep C u R :=
    fun ⟨C, u, h⟩ => h1.2 (claim_18_2_both h2 h).1
  exact ⟨h3, fun h => h4 (theorem_9.1 h), h4⟩

end Gilboa.MaxminUtility
