import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact
import StrzaleckiStochasticRisk.FiniteLotteries
import CEFoundations.Relations
import ChoiceUnderUncertainty.AffineUniqueness
import ChoiceUnderUncertainty.AlternativeRepresentation
import ChoiceUnderUncertainty.MixtureRepresentation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import StrzaleckiStochasticRisk.RandomExpectedUtility
import DynamicChoice.AdditiveFlexibility
import DynamicChoice.MenuExamples
import DynamicChoice.Menus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Support
import StrzaleckiStochasticRisk.ImproperUtility
import CEFoundations.LinearAlternative
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Compact menus of lotteries

Strzalecki, *Stochastic Choice Theory*, Section 8.2.2 (p. 116): the domain of the theorem of Dekel,
Lipman and Rustichini. The set `Z` of prizes is finite, and a menu is a nonempty and compact set of
lotteries over `Z`.

* `LotteryMenu Z` is the set of these menus; `mixLM a A B` is the menu `a A + (1 - a) B`.
* `menuMax U A` is the book's `max_{p ∈ A} U(p)`. For an expected utility function the maximum is
  attained (`exists_menuMax`).
* `hullLM A` is the convex hull of a menu. It is a menu, and for some `ε ∈ (0, 1)`
  `ε A + (1 - ε) co A = co A` (`exists_mix_hull`), by Carathéodory's theorem. This is the reason why
  Independence makes a menu indifferent to its convex hull.
* `subset_hull_of_menuMax_le`: a menu that is worse for every expected utility function is contained
  in the convex hull of the other one.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk

universe u

variable {Z : Type u}

/-! ### Menus -/

/-- The vector of the probabilities of a lottery. -/
def probVec (p : Lottery Z) : Z → ℝ := fun z => p.weights z

theorem probVec_injective : Function.Injective (probVec (Z := Z)) :=
  fun _ _ h => lottery_ext fun z => congrFun h z

theorem probVec_mix (a : unitInterval) (p q : Lottery Z) :
    probVec (mix a p q) = (a : ℝ) • probVec p + (1 - (a : ℝ)) • probVec q :=
  funext fun z => mix_weights a p q z

/-- The **menus of lotteries** of Section 8.2.2 (Strzalecki, p. 116): nonempty and compact sets of
lotteries, with the Euclidean topology on the vectors of probabilities. -/
abbrev LotteryMenu (Z : Type u) [Fintype Z] :=
  {A : Set (Lottery Z) // A.Nonempty ∧ IsCompact (lotteryEquiv '' A)}

variable [Fintype Z]

/-- Compactness in terms of the vectors of probabilities. -/
theorem isCompact_image_iff (A : Set (Lottery Z)) :
    IsCompact (lotteryEquiv '' A) ↔ IsCompact (probVec '' A) := by
  rw [Subtype.isCompact_iff, Set.image_image]
  rfl

theorem isCompact_menu (A : LotteryMenu Z) : IsCompact (probVec '' A.1) :=
  (isCompact_image_iff A.1).1 A.2.2

/-- A nonempty finite set of lotteries is a menu. -/
def finLM (A : Finset (Lottery Z)) (h : A.Nonempty) : LotteryMenu Z :=
  ⟨A, h, ((Finset.finite_toSet A).image _).isCompact⟩

/-- The menu with the single lottery `p`. -/
def singleLM (p : Lottery Z) : LotteryMenu Z :=
  ⟨{p}, Set.singleton_nonempty p, by rw [Set.image_singleton]; exact isCompact_singleton⟩

/-- The union of two menus. -/
def unionLM (A B : LotteryMenu Z) : LotteryMenu Z :=
  ⟨A.1 ∪ B.1, A.2.1.mono Set.subset_union_left, by
    rw [Set.image_union]; exact A.2.2.union B.2.2⟩

/-- The **mixture of two menus** `a A + (1 - a) B = {a p + (1 - a) q : p ∈ A, q ∈ B}` (Strzalecki,
p. 116). -/
noncomputable def mixLM (a : unitInterval) (A B : LotteryMenu Z) : LotteryMenu Z :=
  ⟨Set.image2 (mix a) A.1 B.1, A.2.1.image2 B.2.1, by
    rw [isCompact_image_iff]
    have h : probVec '' Set.image2 (mix a) A.1 B.1 =
        (fun x : (Z → ℝ) × (Z → ℝ) => (a : ℝ) • x.1 + (1 - (a : ℝ)) • x.2) ''
          ((probVec '' A.1) ×ˢ (probVec '' B.1)) := by
      ext x
      constructor
      · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
        exact ⟨(probVec p, probVec q), ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, (probVec_mix a p q).symm⟩
      · rintro ⟨⟨_, _⟩, ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, rfl⟩
        exact ⟨mix a p q, ⟨p, hp, q, hq, rfl⟩, probVec_mix a p q⟩
    rw [h]
    exact ((isCompact_menu A).prod (isCompact_menu B)).image (by fun_prop)⟩

theorem mem_mixLM {a : unitInterval} {A B : LotteryMenu Z} {r : Lottery Z} :
    r ∈ (mixLM a A B).1 ↔ ∃ p ∈ A.1, ∃ q ∈ B.1, mix a p q = r := Iff.rfl

theorem mixLM_one (A B : LotteryMenu Z) : mixLM 1 A B = A := by
  refine Subtype.ext (Set.ext fun r => mem_mixLM.trans ?_)
  constructor
  · rintro ⟨p, hp, q, -, rfl⟩
    rwa [mix_one]
  · intro hr
    obtain ⟨q, hq⟩ := B.2.1
    exact ⟨r, hr, q, hq, mix_one r q⟩

/-! ### The largest expected utility in a menu -/

/-- The largest utility `max_{p ∈ A} U(p)` in the menu `A` (Strzalecki, p. 116). -/
noncomputable def menuMax (U : Lottery Z → ℝ) (A : LotteryMenu Z) : ℝ := sSup (U '' A.1)

theorem EU_eq_probVec (u : Z → ℝ) (p : Lottery Z) : EU u p = ∑ z, probVec p z * u z :=
  EU_eq_fintype u p

theorem image_EU (u : Z → ℝ) (A : LotteryMenu Z) :
    EU u '' A.1 = (fun x : Z → ℝ => ∑ z, x z * u z) '' (probVec '' A.1) := by
  rw [Set.image_image]
  exact Set.image_congr fun p _ => EU_eq_probVec u p

theorem isCompact_image_EU (u : Z → ℝ) (A : LotteryMenu Z) : IsCompact (EU u '' A.1) := by
  rw [image_EU]
  exact (isCompact_menu A).image (by fun_prop)

/-- The maximum of an expected utility function on a menu is attained. -/
theorem exists_menuMax (u : Z → ℝ) (A : LotteryMenu Z) :
    ∃ p ∈ A.1, EU u p = menuMax (EU u) A :=
  (isCompact_image_EU u A).sSup_mem (A.2.1.image _)

theorem le_menuMax (u : Z → ℝ) {A : LotteryMenu Z} {p : Lottery Z} (hp : p ∈ A.1) :
    EU u p ≤ menuMax (EU u) A :=
  le_csSup (isCompact_image_EU u A).bddAbove ⟨p, hp, rfl⟩

theorem menuMax_le_iff {u : Z → ℝ} {A : LotteryMenu Z} {c : ℝ} :
    menuMax (EU u) A ≤ c ↔ ∀ p ∈ A.1, EU u p ≤ c := by
  constructor
  · exact fun h p hp => (le_menuMax u hp).trans h
  · intro h
    obtain ⟨p, hp, he⟩ := exists_menuMax u A
    exact he ▸ h p hp

theorem menuMax_mono (u : Z → ℝ) {A B : LotteryMenu Z} (h : B.1 ⊆ A.1) :
    menuMax (EU u) B ≤ menuMax (EU u) A :=
  menuMax_le_iff.2 fun _ hp => le_menuMax u (h hp)

theorem menuMax_single (u : Z → ℝ) (p : Lottery Z) : menuMax (EU u) (singleLM p) = EU u p := by
  refine le_antisymm (menuMax_le_iff.2 ?_) (le_menuMax u (Set.mem_singleton p))
  rintro q rfl
  exact le_rfl

theorem menuMax_union (u : Z → ℝ) (A B : LotteryMenu Z) :
    menuMax (EU u) (unionLM A B) = max (menuMax (EU u) A) (menuMax (EU u) B) := by
  refine le_antisymm (menuMax_le_iff.2 ?_) (max_le (menuMax_mono u Set.subset_union_left)
    (menuMax_mono u Set.subset_union_right))
  rintro p (hp | hp)
  exacts [(le_menuMax u hp).trans (le_max_left _ _), (le_menuMax u hp).trans (le_max_right _ _)]

/-- The largest expected utility is linear in mixtures of menus. -/
theorem menuMax_mix (u : Z → ℝ) (a : unitInterval) (A B : LotteryMenu Z) :
    menuMax (EU u) (mixLM a A B) = a * menuMax (EU u) A + (1 - a) * menuMax (EU u) B := by
  have h1 : 0 ≤ 1 - (a : ℝ) := sub_nonneg.2 a.2.2
  refine le_antisymm (menuMax_le_iff.2 ?_) ?_
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    rw [EU_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_menuMax u hp) a.2.1)
      (mul_le_mul_of_nonneg_left (le_menuMax u hq) h1)
  · obtain ⟨p, hp, h2⟩ := exists_menuMax u A
    obtain ⟨q, hq, h3⟩ := exists_menuMax u B
    rw [← h2, ← h3, ← EU_mix]
    exact le_menuMax u ⟨p, hp, q, hq, rfl⟩

/-- An affine transformation of the utility. -/
theorem menuMax_affine (u : Z → ℝ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) (A : LotteryMenu Z) :
    menuMax (EU fun z => c * u z + d) A = c * menuMax (EU u) A + d := by
  refine le_antisymm (menuMax_le_iff.2 fun p hp => ?_) ?_
  · rw [EU_affine]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_menuMax u hp) hc) le_rfl
  · obtain ⟨p, hp, h⟩ := exists_menuMax u A
    rw [← h, ← EU_affine]
    exact le_menuMax _ hp

/-- The largest expected utility is a continuous function of the Bernoulli utility. -/
theorem continuous_menuMax (A : LotteryMenu Z) : Continuous fun u : Z → ℝ => menuMax (EU u) A := by
  have h := (isCompact_menu A).continuous_sSup (f := fun (u : Z → ℝ) (x : Z → ℝ) => ∑ z, x z * u z)
    (by fun_prop)
  refine h.congr fun u => ?_
  rw [menuMax, image_EU]

/-! ### The convex hull of a menu -/

/-- The set of probability vectors on a finite set. -/
def weightSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_weightSet (ι : Type*) [Fintype ι] : IsCompact (weightSet ι) := by
  have := compactSpace_probVector (Z := ι)
  have h : weightSet ι = Set.range (Subtype.val : ProbVector ι → ι → ℝ) := by
    ext w
    exact ⟨fun hw => ⟨⟨w, hw⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  rw [h]
  exact isCompact_range continuous_subtype_val

theorem convex_weightSet (ι : Type*) [Fintype ι] : Convex ℝ (weightSet ι) := by
  intro w hw v hv a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hw.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw.2, hv.2, mul_one, hab]

/-- Carathéodory's theorem with a fixed number of terms: every element of the convex hull of `K` is
a convex combination of `card Z + 1` elements of `K`. -/
theorem mem_convexHull_iff_fin {K : Set (Z → ℝ)} {x : Z → ℝ} : x ∈ convexHull ℝ K ↔
    ∃ w ∈ weightSet (Fin (Fintype.card Z + 1)), ∃ y : Fin (Fintype.card Z + 1) → Z → ℝ,
      (∀ i, y i ∈ K) ∧ ∑ i, w i • y i = x := by
  constructor
  · intro hx
    obtain ⟨ι, _, y, w, hy, hai, hw, h1, h2⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hc : Fintype.card ι ≤ Fintype.card (Fin (Fintype.card Z + 1)) := by
      have h3 := hai.card_le_finrank_succ
      have h4 := Submodule.finrank_le (vectorSpan ℝ (Set.range y))
      rw [Module.finrank_fintype_fun_eq_card] at h4
      rw [Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    have hι : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at h1
    obtain ⟨i₀⟩ := hι
    refine ⟨Function.extend e w 0, ⟨fun j => ?_, ?_⟩, Function.extend e y fun _ => y i₀,
      fun j => ?_, ?_⟩
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact (hw i).le
      · rw [Function.extend_apply' _ _ _ hj]
        exact le_rfl
    · rw [← h1]
      refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
      · exact Function.extend_apply' _ _ _ hj
      · rw [e.injective.extend_apply]
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply]
        exact hy ⟨i, rfl⟩
      · rw [Function.extend_apply' _ _ _ hj]
        exact hy ⟨i₀, rfl⟩
    · rw [← h2]
      refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
      · rw [Function.extend_apply' w _ _ hj, Pi.zero_apply, zero_smul]
      · rw [e.injective.extend_apply, e.injective.extend_apply]
  · rintro ⟨w, hw, y, hy, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
      fun i _ => subset_convexHull ℝ K (hy i)

/-- In finite dimension the convex hull of a compact set is compact. -/
theorem isCompact_convexHull_of_compact {Z : Type*} [Finite Z] {K : Set (Z → ℝ)}
    (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  have := Fintype.ofFinite Z
  have h : convexHull ℝ K = (fun x : (Fin (Fintype.card Z + 1) → ℝ) ×
      (Fin (Fintype.card Z + 1) → Z → ℝ) => ∑ i, x.1 i • x.2 i) ''
        (weightSet (Fin (Fintype.card Z + 1)) ×ˢ Set.univ.pi fun _ => K) := by
    ext x
    rw [mem_convexHull_iff_fin]
    constructor
    · rintro ⟨w, hw, y, hy, h⟩
      exact ⟨(w, y), ⟨hw, fun i _ => hy i⟩, h⟩
    · rintro ⟨⟨w, y⟩, ⟨hw, hy⟩, h⟩
      exact ⟨w, hw, y, fun i => hy i trivial, h⟩
  rw [h]
  exact ((isCompact_weightSet _).prod (isCompact_univ_pi fun _ => hK)).image (by fun_prop)

/-- The probability vectors form the set `weightSet Z`. -/
theorem range_probVec : Set.range (probVec (Z := Z)) = weightSet Z := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (lotteryEquiv p).2
  · intro hx
    exact ⟨lotteryEquiv.symm ⟨x, hx⟩,
      congrArg Subtype.val (lotteryEquiv.apply_symm_apply (⟨x, hx⟩ : ProbVector Z))⟩

omit [Fintype Z] in
/-- The convex hull of a set of probability vectors consists of probability vectors. -/
theorem image_preimage_hull [Finite Z] (A : Set (Lottery Z)) :
    probVec '' (probVec ⁻¹' convexHull ℝ (probVec '' A)) = convexHull ℝ (probVec '' A) := by
  have := Fintype.ofFinite Z
  refine Set.image_preimage_eq_of_subset ?_
  rw [range_probVec]
  refine convexHull_min ?_ (convex_weightSet Z)
  rw [← range_probVec]
  exact Set.image_subset_range _ _

/-- The **convex hull** of a menu. -/
def hullLM (A : LotteryMenu Z) : LotteryMenu Z :=
  ⟨probVec ⁻¹' convexHull ℝ (probVec '' A.1),
    A.2.1.mono fun p hp => subset_convexHull ℝ _ ⟨p, hp, rfl⟩, by
      rw [isCompact_image_iff, image_preimage_hull]
      exact isCompact_convexHull_of_compact (isCompact_menu A)⟩

theorem subset_hullLM (A : LotteryMenu Z) : A.1 ⊆ (hullLM A).1 :=
  fun p hp => subset_convexHull ℝ _ ⟨p, hp, rfl⟩

theorem mix_mem_hullLM (a : unitInterval) {A : LotteryMenu Z} {p q : Lottery Z}
    (hp : p ∈ (hullLM A).1) (hq : q ∈ (hullLM A).1) : mix a p q ∈ (hullLM A).1 := by
  change probVec (mix a p q) ∈ convexHull ℝ (probVec '' A.1)
  rw [probVec_mix]
  exact convex_convexHull ℝ _ hp hq a.2.1 (sub_nonneg.2 a.2.2) (by ring)

theorem mixLM_hull_self (a : unitInterval) (A : LotteryMenu Z) :
    mixLM a (hullLM A) (hullLM A) = hullLM A := by
  refine Subtype.ext (Set.ext fun r => mem_mixLM.trans ?_)
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact mix_mem_hullLM a hp hq
  · exact fun hr => ⟨r, hr, r, hr, mix_self a r⟩

/-- **A menu and its convex hull**: there is a weight `ε ∈ (0, 1)` with
`ε A + (1 - ε) co A = co A` for every menu `A`. By Carathéodory's theorem an element of `co A` is a
convex combination of `n = card Z + 1` elements of `A`, so one of them has weight `1 / n` or
more. -/
theorem exists_mix_hull [Nonempty Z] : ∃ a : unitInterval, 0 < (a : ℝ) ∧ (a : ℝ) < 1 ∧
    ∀ A : LotteryMenu Z, mixLM a A (hullLM A) = hullLM A := by
  have hZ : 0 < Fintype.card Z := Fintype.card_pos
  have hn : (1 : ℝ) < (Fintype.card Z + 1 : ℕ) := by exact_mod_cast Nat.lt_add_of_pos_left hZ
  have hn0 : (0 : ℝ) < (Fintype.card Z + 1 : ℕ) := one_pos.trans hn
  have ha0 : 0 < ((Fintype.card Z + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 hn0
  have ha1 : ((Fintype.card Z + 1 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
  refine ⟨⟨((Fintype.card Z + 1 : ℕ) : ℝ)⁻¹, ha0.le, ha1.le⟩, ha0, ha1, fun A => ?_⟩
  refine Subtype.ext (Set.ext fun r => mem_mixLM.trans ?_)
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact mix_mem_hullLM _ (subset_hullLM A hp) hq
  · intro hr
    obtain ⟨w, hw, y, hy, h⟩ := mem_convexHull_iff_fin.1 hr
    -- a large weight
    obtain ⟨i, hi⟩ : ∃ i, ((Fintype.card Z + 1 : ℕ) : ℝ)⁻¹ ≤ w i := by
      by_contra hne
      push Not at hne
      have h1 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
        fun i _ => hne i
      rw [hw.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn0.ne'] at h1
      exact lt_irrefl _ h1
    set a : ℝ := ((Fintype.card Z + 1 : ℕ) : ℝ)⁻¹ with ha
    have hb : 0 < 1 - a := sub_pos.2 ha1
    let w' : Fin (Fintype.card Z + 1) → ℝ := fun j => (1 - a)⁻¹ * (w j - if j = i then a else 0)
    have hw' : ∀ j, 0 ≤ w' j := by
      intro j
      refine mul_nonneg (inv_pos.2 hb).le ?_
      split_ifs with hj
      · rw [hj]
        exact sub_nonneg.2 hi
      · rw [sub_zero]
        exact hw.1 j
    have hs : ∑ j, w' j = 1 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hw.2, Finset.sum_ite_eq' Finset.univ i,
        ite_eq_left (Finset.mem_univ i), inv_mul_cancel₀ hb.ne']
    have hq : ∑ j, w' j • y j ∈ convexHull ℝ (probVec '' A.1) :=
      (convex_convexHull ℝ _).sum_mem (fun j _ => hw' j) hs fun j _ =>
        subset_convexHull ℝ _ (hy j)
    rw [← image_preimage_hull] at hq
    obtain ⟨q, hq, hqe⟩ := hq
    obtain ⟨p, hp, hpe⟩ := hy i
    refine ⟨p, hp, q, hq, probVec_injective ?_⟩
    rw [probVec_mix, hqe, hpe, ← h]
    change a • y i + (1 - a) • ∑ j, w' j • y j = ∑ j, w j • y j
    rw [Finset.smul_sum]
    have h2 : ∀ j, (1 - a) • w' j • y j = w j • y j - (if j = i then a else 0) • y j := by
      intro j
      rw [smul_smul, ← sub_smul]
      congr 1
      simp only [w']
      rw [mul_inv_cancel_left₀ hb.ne']
    simp only [h2, Finset.sum_sub_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ, ite_true]
    abel

/-- **Support functions determine the convex hull**: if every expected utility function has a larger
maximum on `A` than on `B`, then `B` is contained in the convex hull of `A`. -/
theorem subset_hull_of_menuMax_le {A B : LotteryMenu Z}
    (h : ∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) : B.1 ⊆ (hullLM A).1 := by
  classical
  intro q hq
  by_contra hne
  obtain ⟨g, c, h2, h3⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (isCompact_convexHull_of_compact (isCompact_menu A)).isClosed hne
  have hg : ∀ p : Lottery Z, EU (fun z => g (Pi.single z 1)) p = g (probVec p) := by
    intro p
    conv_rhs => rw [← Finset.univ_sum_single (probVec p), map_sum]
    rw [EU_eq_probVec]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : (Pi.single z (probVec p z) : Z → ℝ) = probVec p z • Pi.single z 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have h4 := h fun z => g (Pi.single z 1)
  obtain ⟨p, hp, he⟩ := exists_menuMax (fun z => g (Pi.single z 1)) A
  have h5 := (le_menuMax (fun z => g (Pi.single z 1)) hq).trans h4
  rw [← he, hg, hg] at h5
  exact absurd (h3.trans_le h5) (h2 _ (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)).not_gt

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Axioms for preferences over menus of lotteries, and a linear utility for menus

Strzalecki, *Stochastic Choice Theory*, Section 8.2.2 (p. 116): Preference for Flexibility
(Axiom 8.4), Menu Independence (8.8) and Archimedean Continuity (8.9) for a preference over
nonempty compact menus of lotteries, and the first half of the proof of Theorem 8.10:

* a menu is indifferent to its convex hull (`indiff_hull`);
* a menu that is worse for every expected utility function is worse (`rel_of_menuMax_le`);
* the preference is represented by a function `V` on menus that is linear in mixtures
  (`exists_linear_value`). This is the theorem of von Neumann and Morgenstern for mixture spaces, in
  the formalisation of Kreps, *Microeconomic Foundations I* (Propositions 5.4 and 5.11), applied to
  the convex set of the support functions of the menus.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk CE.Foundations

universe u

variable {Z : Type u} [Fintype Z]

/-! ### Axioms -/

/-- **Axiom 8.4, Preference for Flexibility** (Strzalecki, p. 115), for menus of lotteries: if
`A ⊇ B`, then `A ≽ B`. -/
def FlexibilityLM (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∀ A B : LotteryMenu Z, B.1 ⊆ A.1 → R A B

/-- **Axiom 8.8, Menu Independence** (Strzalecki, p. 116): if `A ≻ B`, then
`a A + (1 - a) C ≻ a B + (1 - a) C` for all menus `C` and all `a ∈ (0, 1]`. -/
def MenuIndependence (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∀ A B : LotteryMenu Z, StrictPart R A B → ∀ (C : LotteryMenu Z) (a : unitInterval),
    0 < (a : ℝ) → StrictPart R (mixLM a A C) (mixLM a B C)

/-- **Axiom 8.9, Archimedean Continuity** (Strzalecki, p. 116): if `A ≻ B ≻ C`, then there are
`a, b ∈ (0, 1)` with `a A + (1 - a) C ≻ B ≻ b A + (1 - b) C`. -/
def MenuArchimedean (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∀ A B C : LotteryMenu Z, StrictPart R A B → StrictPart R B C →
    ∃ a b : unitInterval, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ (0 < (b : ℝ) ∧ (b : ℝ) < 1) ∧
      StrictPart R (mixLM a A C) B ∧ StrictPart R B (mixLM b A C)

variable {R : LotteryMenu Z → LotteryMenu Z → Prop}

/-! ### Convex hulls -/

/-- **A menu is indifferent to its convex hull.** If `co A ≻ A`, then Independence with the common
menu `co A` gives `co A = ε co A + (1 - ε) co A ≻ ε A + (1 - ε) co A = co A`. -/
theorem indiff_hull [Nonempty Z] (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) (A : LotteryMenu Z) : IndiffPart R A (hullLM A) := by
  have h3 : R (hullLM A) A := h1 _ _ (subset_hullLM A)
  refine ⟨?_, h3⟩
  by_contra hne
  obtain ⟨a, h0, -, h4⟩ := exists_mix_hull (Z := Z)
  have h5 := h2 _ _ ⟨h3, hne⟩ (hullLM A) a h0
  rw [mixLM_hull_self, h4] at h5
  exact h5.2 h5.1

/-- **The comparison of support functions**: if every expected utility function has a larger maximum
on `A` than on `B`, then `A ≽ B`. -/
theorem rel_of_menuMax_le [Nonempty Z] (hR : IsPreference R) (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) {A B : LotteryMenu Z}
    (h : ∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) : R A B :=
  hR.trans _ _ _ (indiff_hull h1 h2 A).1 (h1 _ _ (subset_hull_of_menuMax_le h))

/-! ### The linear utility -/

/-- The support function `u ↦ max_{p ∈ A} E_p u` of a menu. -/
noncomputable def supportFn (A : LotteryMenu Z) : (Z → ℝ) → ℝ := fun u => menuMax (EU u) A

theorem supportFn_mix (a : unitInterval) (A B : LotteryMenu Z) :
    supportFn (mixLM a A B) = (a : ℝ) • supportFn A + (1 - (a : ℝ)) • supportFn B :=
  funext fun u => menuMax_mix u a A B

theorem isConvexSet_supportFn :
    Convexity.IsConvexSet ℝ (Set.range (supportFn (Z := Z))) := by
  refine Convexity.IsConvexSet.of_convexCombPair_mem ?_
  rintro a b ha hb hab _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  rw [Convexity.convexCombPair_eq_sum]
  refine ⟨mixLM ⟨a, ha, by linarith⟩ A B, ?_⟩
  rw [supportFn_mix]
  change a • _ + (1 - a) • _ = _
  rw [← hab, add_sub_cancel_left]

/-- **A linear utility for menus**: a preference over menus of lotteries that satisfies Preference
for Flexibility, Menu Independence and Archimedean Continuity is represented by a function `V` with
`V(a A + (1 - a) B) = a V(A) + (1 - a) V(B)`. -/
theorem exists_linear_value [Nonempty Z] (hR : IsPreference R) (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) (h3 : MenuArchimedean R) : ∃ V : LotteryMenu Z → ℝ,
      (∀ A B, R A B ↔ V B ≤ V A) ∧
      ∀ (a : unitInterval) (A B : LotteryMenu Z), V (mixLM a A B) = a * V A + (1 - a) * V B := by
  let S : Set ((Z → ℝ) → ℝ) := Set.range (supportFn (Z := Z))
  let _ : Convexity.ConvexSpace ℝ S := .subtype S isConvexSet_supportFn
  let e : LotteryMenu Z → S := fun A => ⟨supportFn A, A, rfl⟩
  have he : Function.Surjective e := by
    rintro ⟨_, A, rfl⟩
    exact ⟨A, rfl⟩
  have hmix : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      Kreps.ChoiceUnderUncertainty.Mix a (e A) (e B) = e (mixLM a A B) := by
    intro a A B
    refine Subtype.ext ?_
    rw [Kreps.ChoiceUnderUncertainty.Mix, Convexity.subtypeVal_convexCombPair,
      Convexity.convexCombPair_eq_sum]
    exact (supportFn_mix a A B).symm
  let r : S → S → Prop := fun f g => ∃ A B, e A = f ∧ e B = g ∧ R A B
  have hle : ∀ {A B}, e A = e B → R A B := fun {A B} h =>
    rel_of_menuMax_le hR h1 h2 fun u => (congrFun (congrArg Subtype.val h) u).ge
  have hr : ∀ A B, r (e A) (e B) ↔ R A B := by
    intro A B
    constructor
    · rintro ⟨A', B', hA, hB, h⟩
      exact hR.trans _ _ _ (hR.trans _ _ _ (hle hA.symm) h) (hle hB)
    · exact fun h => ⟨A, B, rfl, rfl, h⟩
  have hs : ∀ A B, Kreps.ChoiceUnderUncertainty.Strict r (e A) (e B) ↔ StrictPart R A B :=
    fun A B => and_congr (hr A B) (not_congr (hr B A))
  have hrat : Kreps.ChoicePreferenceUtility.Rational r := by
    constructor
    · intro f g
      obtain ⟨A, rfl⟩ := he f
      obtain ⟨B, rfl⟩ := he g
      rw [hr, hr]
      exact hR.complete A B
    · intro f g k
      obtain ⟨A, rfl⟩ := he f
      obtain ⟨B, rfl⟩ := he g
      obtain ⟨C, rfl⟩ := he k
      rw [hr, hr, hr]
      exact hR.trans A B C
  have hax := (Kreps.ChoiceUnderUncertainty.proposition_5_11 hrat).2 ⟨by
    intro f g hfg a h0 _ k
    obtain ⟨A, rfl⟩ := he f
    obtain ⟨B, rfl⟩ := he g
    obtain ⟨C, rfl⟩ := he k
    rw [hmix, hmix, hs]
    exact h2 A B ((hs A B).1 hfg) C a h0, by
    intro f g k hfg hgk
    obtain ⟨A, rfl⟩ := he f
    obtain ⟨B, rfl⟩ := he g
    obtain ⟨C, rfl⟩ := he k
    obtain ⟨a, b, ha, hb, h4, h5⟩ := h3 A B C ((hs A B).1 hfg) ((hs B C).1 hgk)
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · rw [hmix, hs]
      exact h4
    · rw [hmix, hs]
      exact h5⟩
  obtain ⟨V, hV, hV'⟩ := Kreps.ChoiceUnderUncertainty.proposition_5_4.1 ⟨hrat, hax.1, hax.2⟩
  exact ⟨fun A => V (e A), fun A B => (hr A B).symm.trans (hV _ _), fun a A B => by
    change V (e _) = _
    rw [← hmix]
    exact hV' a _ _⟩

/-- Two linear utilities for the same preference over menus are positive affine transformations of
each other. -/
theorem linear_value_unique [Nonempty Z] {V W : LotteryMenu Z → ℝ}
    (hV : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      V (mixLM a A B) = a * V A + (1 - a) * V B)
    (hW : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      W (mixLM a A B) = a * W A + (1 - a) * W B)
    (hVs : ∀ A B, supportFn A = supportFn B → V A = V B)
    (h : ∀ A B, V A ≤ V B ↔ W A ≤ W B) : ∃ c > 0, ∃ d : ℝ, ∀ A, W A = c * V A + d := by
  have hWs : ∀ A B, supportFn A = supportFn B → W A = W B := fun A B he =>
    le_antisymm ((h A B).1 (hVs A B he).le) ((h B A).1 (hVs A B he).ge)
  let S : Set ((Z → ℝ) → ℝ) := Set.range (supportFn (Z := Z))
  let _ : Convexity.ConvexSpace ℝ S := .subtype S isConvexSet_supportFn
  let e : LotteryMenu Z → S := fun A => ⟨supportFn A, A, rfl⟩
  have he : Function.Surjective e := by
    rintro ⟨_, A, rfl⟩
    exact ⟨A, rfl⟩
  have hmix : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      Kreps.ChoiceUnderUncertainty.Mix a (e A) (e B) = e (mixLM a A B) := by
    intro a A B
    refine Subtype.ext ?_
    rw [Kreps.ChoiceUnderUncertainty.Mix, Convexity.subtypeVal_convexCombPair,
      Convexity.convexCombPair_eq_sum]
    exact (supportFn_mix a A B).symm
  choose s hs using he
  have hVe : ∀ A, V (s (e A)) = V A := fun A => hVs _ _ (congrArg Subtype.val (hs (e A)))
  have hWe : ∀ A, W (s (e A)) = W A := fun A => hWs _ _ (congrArg Subtype.val (hs (e A)))
  obtain ⟨c, hc, d, h1⟩ := Kreps.ChoiceUnderUncertainty.affineInMix_unique
    (u := fun f => V (s f)) (v := fun f => W (s f))
    (fun a f g => by
      obtain ⟨A, rfl⟩ : ∃ A, e A = f := ⟨s f, hs f⟩
      obtain ⟨B, rfl⟩ : ∃ B, e B = g := ⟨s g, hs g⟩
      simp only [hmix, hVe, hV])
    (fun a f g => by
      obtain ⟨A, rfl⟩ : ∃ A, e A = f := ⟨s f, hs f⟩
      obtain ⟨B, rfl⟩ : ∃ B, e B = g := ⟨s g, hs g⟩
      simp only [hmix, hWe, hW])
    fun f g => h _ _
  exact ⟨c, hc, d, fun A => by
    have := h1 (e A)
    simp only [hVe, hWe] at this
    exact this⟩

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Normalized Bernoulli utilities as subjective states

Strzalecki, *Stochastic Choice Theory*, Section 8.2.2 (p. 116). Every nonconstant Bernoulli utility
`u` on a finite set `Z` is `u = k n + d` with `k > 0` and `n` in the compact set `normalStates Z` of
the utilities with mean zero and maximum one. The scale `k = spread u` is the difference between the
value of the menu of all sure prizes and the value of the uniform lottery, so that the constant
function one on `normalStates Z` is a difference of support functions.

* `menuMax_decomp`: `max_A E_p u = k max_A E_p n + d`.
* `prefOf_eq_iff`: two Bernoulli utilities represent the same preference over lotteries iff both are
  constant, or neither is constant and they have the same normalization.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk

universe u

variable {Z : Type u} [Fintype Z]

/-! ### The normalization -/

/-- The **normalized Bernoulli utilities**: mean zero and largest value one. -/
def normalStates (Z : Type u) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ (∀ z, u z ≤ 1) ∧ ∃ z, u z = 1}

theorem isCompact_normalStates : IsCompact (normalStates Z) := by
  have h1 : IsClosed (normalStates Z) := by
    have e : normalStates Z = {u : Z → ℝ | ∑ z, u z = 0} ∩ ((⋂ z, {u : Z → ℝ | u z ≤ 1}) ∩
        ⋃ z, {u : Z → ℝ | u z = 1}) := by
      ext u
      simp [normalStates]
    rw [e]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun z => isClosed_le (continuous_apply z) continuous_const).inter
        (isClosed_iUnion_of_finite fun z => isClosed_eq (continuous_apply z) continuous_const))
  have h0 : IsCompact (Set.Icc (fun _ : Z => -(Fintype.card Z : ℝ)) fun _ => 1) := isCompact_Icc
  refine h0.of_isClosed_subset h1 fun u hu => ⟨fun z => ?_, fun z => hu.2.1 z⟩
  classical
  have h2 := Finset.sum_erase_add Finset.univ u (Finset.mem_univ z)
  have h3 : ∑ x ∈ Finset.univ.erase z, u x ≤ ∑ _x ∈ (Finset.univ : Finset Z), (1 : ℝ) :=
    (Finset.sum_le_sum fun x _ => hu.2.1 x).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => zero_le_one)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
  have h4 := hu.1
  linarith

variable [Nonempty Z]

/-- The uniform lottery. -/
noncomputable def uniformLottery (Z : Type u) [Fintype Z] [Nonempty Z] : Lottery Z :=
  lotteryEquiv.symm ⟨fun _ => (Fintype.card Z : ℝ)⁻¹, fun _ => inv_nonneg.2 (Nat.cast_nonneg _), by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]⟩

theorem EU_uniform (u : Z → ℝ) :
    EU u (uniformLottery Z) = (Fintype.card Z : ℝ)⁻¹ * ∑ z, u z := by
  rw [EU_eq_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => rfl

/-- The menu of all sure prizes. -/
noncomputable def sureMenu (Z : Type u) [Fintype Z] [Nonempty Z] : LotteryMenu Z :=
  ⟨Set.range pointMass, Set.range_nonempty _, ((Set.finite_range _).image _).isCompact⟩

theorem menuMax_sure_le_iff {u : Z → ℝ} {c : ℝ} :
    menuMax (EU u) (sureMenu Z) ≤ c ↔ ∀ z, u z ≤ c := by
  rw [menuMax_le_iff]
  constructor
  · intro h z
    have := h _ ⟨z, rfl⟩
    rwa [EU_pointMass] at this
  · rintro h _ ⟨z, rfl⟩
    rw [EU_pointMass]
    exact h z

/-- No menu is better than the menu of all sure prizes. -/
theorem menuMax_le_sure (u : Z → ℝ) (A : LotteryMenu Z) :
    menuMax (EU u) A ≤ menuMax (EU u) (sureMenu Z) := by
  refine menuMax_le_iff.2 fun p _ => ?_
  have h := EU_mono (u := u) (v := fun _ => menuMax (EU u) (sureMenu Z)) (p := p)
    fun z _ => menuMax_sure_le_iff.1 le_rfl z
  rwa [EU_const] at h

/-- The **scale** of a Bernoulli utility: its largest value minus its mean. -/
noncomputable def spread (u : Z → ℝ) : ℝ :=
  menuMax (EU u) (sureMenu Z) - EU u (uniformLottery Z)

theorem spread_nonneg (u : Z → ℝ) : 0 ≤ spread u := by
  have h := menuMax_le_sure u (singleLM (uniformLottery Z))
  rw [menuMax_single] at h
  exact sub_nonneg.2 h

/-- The scale is zero iff the utility is constant. -/
theorem spread_eq_zero_iff {u : Z → ℝ} :
    spread u = 0 ↔ ∀ z, u z = EU u (uniformLottery Z) := by
  constructor
  · intro h
    have h1 : ∀ z, u z ≤ EU u (uniformLottery Z) := by
      rw [← menuMax_sure_le_iff]
      exact (sub_eq_zero.1 h).le
    have hc : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : ∑ z, (EU u (uniformLottery Z) - u z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, EU_uniform,
        mul_inv_cancel_left₀ hc, sub_self]
    intro z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.2 (h1 z)).1 h2 z
      (Finset.mem_univ z)
    linarith
  · intro h
    refine le_antisymm (sub_nonpos.2 ?_) (spread_nonneg u)
    exact menuMax_sure_le_iff.2 fun z => (h z).le

/-- The scale is positive iff the utility is not constant. -/
theorem spread_pos_iff {u : Z → ℝ} : 0 < spread u ↔ ∃ x y, u x ≠ u y := by
  rw [lt_iff_le_and_ne, and_iff_right (spread_nonneg u), ne_comm, Ne, spread_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    refine h fun z => ?_
    rw [show u = fun _ => u z from funext fun x => hne x z, EU_const]
  · rintro ⟨x, y, hxy⟩ h
    exact hxy ((h x).trans (h y).symm)

/-- The **normalization** of a Bernoulli utility. -/
noncomputable def normalState (u : Z → ℝ) : Z → ℝ :=
  fun z => (spread u)⁻¹ * (u z - EU u (uniformLottery Z))

theorem eq_normalState (u : Z → ℝ) :
    u = fun z => spread u * normalState u z + EU u (uniformLottery Z) := by
  funext z
  by_cases h : spread u = 0
  · rw [h, zero_mul, zero_add]
    exact spread_eq_zero_iff.1 h z
  · rw [normalState, mul_inv_cancel_left₀ h, sub_add_cancel]

/-- The largest expected utility in terms of the normalized utility. -/
theorem menuMax_decomp (u : Z → ℝ) (A : LotteryMenu Z) : menuMax (EU u) A =
    spread u * menuMax (EU (normalState u)) A + EU u (uniformLottery Z) := by
  conv_lhs => rw [eq_normalState u]
  exact menuMax_affine _ (spread_nonneg u) _ A

theorem EU_decomp (u : Z → ℝ) (p : Lottery Z) : EU u p =
    spread u * EU (normalState u) p + EU u (uniformLottery Z) := by
  conv_lhs => rw [eq_normalState u]
  exact EU_affine _ _ _ p

theorem EU_uniform_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) :
    EU u (uniformLottery Z) = 0 := by rw [EU_uniform, hu.1, mul_zero]

theorem menuMax_sure_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) :
    menuMax (EU u) (sureMenu Z) = 1 := by
  obtain ⟨z, hz⟩ := hu.2.2
  refine le_antisymm (menuMax_sure_le_iff.2 hu.2.1) ?_
  rw [← hz]
  exact menuMax_sure_le_iff.1 le_rfl z

theorem spread_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) : spread u = 1 := by
  rw [spread, menuMax_sure_of_mem hu, EU_uniform_of_mem hu, sub_zero]

theorem normalState_mem {u : Z → ℝ} (h : 0 < spread u) : normalState u ∈ normalStates Z := by
  have h1 : ∀ z, u z ≤ menuMax (EU u) (sureMenu Z) := menuMax_sure_le_iff.1 le_rfl
  refine ⟨?_, fun z => ?_, ?_⟩
  · have hc : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [normalState]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      EU_uniform, mul_inv_cancel_left₀ hc, sub_self, mul_zero]
  · rw [normalState, inv_mul_le_iff₀ h, mul_one]
    exact sub_le_sub_right (h1 z) _
  · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_menuMax u (sureMenu Z)
    refine ⟨z, ?_⟩
    rw [EU_pointMass] at hz
    rw [normalState, hz]
    exact inv_mul_cancel₀ h.ne'

theorem spread_affine (u : Z → ℝ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    spread (fun z => c * u z + d) = c * spread u := by
  rw [spread, menuMax_affine u hc, EU_affine, spread]
  ring

theorem normalState_affine (u : Z → ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    normalState (fun z => c * u z + d) = normalState u := by
  funext z
  rw [normalState, spread_affine u hc.le, EU_affine, normalState, mul_inv]
  field_simp
  ring

theorem normalState_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) : normalState u = u := by
  funext z
  rw [normalState, spread_of_mem hu, EU_uniform_of_mem hu, inv_one, one_mul, sub_zero]

/-- A comparison of support functions on the normalized utilities extends to all utilities. -/
theorem menuMax_le_of_normal {A B : LotteryMenu Z}
    (h : ∀ u ∈ normalStates Z, menuMax (EU u) B ≤ menuMax (EU u) A) (u : Z → ℝ) :
    menuMax (EU u) B ≤ menuMax (EU u) A := by
  rw [menuMax_decomp u A, menuMax_decomp u B]
  rcases (spread_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact add_le_add (mul_le_mul_of_nonneg_left (h _ (normalState_mem h0)) h0.le) le_rfl

/-! ### Measurability -/

omit [Fintype Z] [Nonempty Z] in
theorem continuous_EU (p : Lottery Z) : Continuous fun u : Z → ℝ => EU u p := by
  simp only [EU_eq_support]
  fun_prop

theorem continuous_spread : Continuous (spread (Z := Z)) :=
  (continuous_menuMax _).sub (continuous_EU _)

theorem measurable_normalState : Measurable (normalState (Z := Z)) :=
  measurable_pi_iff.2 fun z => continuous_spread.measurable.inv.mul
    ((measurable_pi_apply z).sub (continuous_EU _).measurable)

omit [Nonempty Z] in
theorem measurableSet_normalStates : MeasurableSet (normalStates Z) :=
  isCompact_normalStates.isClosed.measurableSet

/-! ### Preferences over lotteries -/

omit [Fintype Z] [Nonempty Z] in
/-- The preference over lotteries that is represented by `U`, the book's `≽_ω` for
`U = U(·, ω)` (Strzalecki, p. 116). -/
def prefOf (U : Lottery Z → ℝ) : Lottery Z → Lottery Z → Prop := fun p q => U q ≤ U p

omit [Fintype Z] [Nonempty Z] in
theorem prefOf_eq_iff_affine {u v : Z → ℝ} :
    prefOf (EU u) = prefOf (EU v) ↔ ∃ c > 0, ∃ d : ℝ, ∀ z, v z = c * u z + d := by
  constructor
  · intro h
    refine Kreps.ChoiceUnderUncertainty.proposition_5_3_unique (r := prefOf (EU u))
      (fun _ _ => Iff.rfl) ?_
    rw [h]
    exact fun _ _ => Iff.rfl
  · rintro ⟨c, hc, d, h⟩
    rw [show v = fun z => c * u z + d from funext h]
    funext p q
    simp only [prefOf, EU_affine, add_le_add_iff_right, mul_le_mul_iff_right₀ hc]

/-- Two Bernoulli utilities represent the same preference iff both are constant or they have the
same normalization. -/
theorem prefOf_eq_iff {u v : Z → ℝ} : prefOf (EU u) = prefOf (EU v) ↔
    (spread u = 0 ∧ spread v = 0) ∨
      (0 < spread u ∧ 0 < spread v ∧ normalState u = normalState v) := by
  rw [prefOf_eq_iff_affine]
  constructor
  · rintro ⟨c, hc, d, h⟩
    rw [show v = fun z => c * u z + d from funext h, spread_affine u hc.le,
      normalState_affine u hc]
    rcases (spread_nonneg u).eq_or_lt with h0 | h0
    · exact Or.inl ⟨h0.symm, by rw [← h0, mul_zero]⟩
    · exact Or.inr ⟨h0, mul_pos hc h0, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨1, one_pos, EU v (uniformLottery Z) - EU u (uniformLottery Z), fun z => ?_⟩
      rw [spread_eq_zero_iff.1 h1 z, spread_eq_zero_iff.1 h2 z]
      ring
    · refine ⟨spread v / spread u, div_pos h2 h1,
        EU v (uniformLottery Z) - spread v / spread u * EU u (uniformLottery Z), fun z => ?_⟩
      rw [congrFun (eq_normalState v) z, ← h3]
      conv_rhs => rw [congrFun (eq_normalState u) z]
      field_simp
      ring

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The measure on subjective states

The analytic part of Theorems 8.10 and 8.11 of Strzalecki, *Stochastic Choice Theory* (p. 116).

* `exists_state_measure`: a function `V` on menus of lotteries that is linear in mixtures and
  increasing in the support function has the form `V(A) = ∫ max_{p ∈ A} E_p u μ(du) + V({c})`, where
  `μ` is a finite measure on the compact set of normalized Bernoulli utilities and `c` is the
  uniform lottery. Differences of support functions form a linear space that contains the
  constants; `V` is a positive linear functional on it, which has a positive extension to all
  continuous functions (M. Riesz), and that is an integral (Riesz, Markov and Kakutani).
* `state_measure_unique`: `μ` is unique. The differences of support functions are closed under
  maxima and separate points, so that they are dense (Stone and Weierstrass).
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk MeasureTheory

universe u

variable {Z : Type u} [Fintype Z]

/-- The space of normalized utilities is compact. -/
theorem compactSpace_normalStates : CompactSpace (normalStates Z) :=
  isCompact_iff_compactSpace.1 isCompact_normalStates

/-- The support function of a menu as a continuous function on the normalized utilities. -/
noncomputable def supportC (A : LotteryMenu Z) : C(normalStates Z, ℝ) :=
  ⟨fun u => menuMax (EU u.1) A, (continuous_menuMax A).comp continuous_subtype_val⟩

theorem supportC_apply (A : LotteryMenu Z) (u : normalStates Z) :
    supportC A u = menuMax (EU u.1) A := rfl

theorem supportC_mix (a : unitInterval) (A B : LotteryMenu Z) :
    supportC (mixLM a A B) = (a : ℝ) • supportC A + (1 - (a : ℝ)) • supportC B :=
  ContinuousMap.ext fun u => menuMax_mix u.1 a A B

variable [Nonempty Z]

theorem supportC_uniform : supportC (singleLM (uniformLottery Z)) = 0 :=
  ContinuousMap.ext fun u => by
    rw [supportC_apply, menuMax_single, EU_uniform_of_mem u.2, ContinuousMap.zero_apply]

theorem supportC_sure : supportC (sureMenu Z) = 1 :=
  ContinuousMap.ext fun u => by
    rw [supportC_apply, menuMax_sure_of_mem u.2, ContinuousMap.one_apply]

/-- The linear extension of the support function to formal combinations of menus. -/
noncomputable def supportLin (Z : Type u) [Fintype Z] [Nonempty Z] :
    (LotteryMenu Z →₀ ℝ) →ₗ[ℝ] C(normalStates Z, ℝ) := Finsupp.linearCombination ℝ supportC

/-- The linear extension of `A ↦ V(A) - V({c})` to formal combinations of menus. -/
noncomputable def valueLin (V : LotteryMenu Z → ℝ) : (LotteryMenu Z →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun A => V A - V (singleLM (uniformLottery Z))

theorem supportLin_single (A : LotteryMenu Z) (t : ℝ) :
    supportLin Z (Finsupp.single A t) = t • supportC A :=
  Finsupp.linearCombination_single ℝ t A

theorem valueLin_single (V : LotteryMenu Z → ℝ) (A : LotteryMenu Z) (t : ℝ) :
    valueLin V (Finsupp.single A t) = t * (V A - V (singleLM (uniformLottery Z))) :=
  Finsupp.linearCombination_single ℝ t A

/-- Every formal combination of menus is, for the support function and for `V`, a multiple of a
difference of two menus. -/
theorem exists_difference {V : LotteryMenu Z → ℝ}
    (hV : ∀ (a : unitInterval) (A B : LotteryMenu Z), V (mixLM a A B) = a * V A + (1 - a) * V B)
    (x : LotteryMenu Z →₀ ℝ) : ∃ (N : ℝ) (A B : LotteryMenu Z), 0 < N ∧
      supportLin Z x = N • (supportC A - supportC B) ∧ valueLin V x = N * (V A - V B) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    refine ⟨1, sureMenu Z, sureMenu Z, one_pos, ?_, ?_⟩
    · rw [map_zero, sub_self, smul_zero]
    · rw [map_zero, sub_self, mul_zero]
  | add x y hx hy =>
    obtain ⟨N, A, B, hN, h1, h2⟩ := hx
    obtain ⟨M, C, D, hM, h3, h4⟩ := hy
    have hS : 0 < N + M := add_pos hN hM
    let a : unitInterval := ⟨N / (N + M), (div_pos hN hS).le,
      (div_le_one hS).2 (le_add_of_nonneg_right hM.le)⟩
    have ha : (N + M) * (a : ℝ) = N := mul_div_cancel₀ _ hS.ne'
    have hb : (N + M) * (1 - (a : ℝ)) = M := by rw [mul_sub, ha]; ring
    refine ⟨N + M, mixLM a A C, mixLM a B D, hS, ?_, ?_⟩
    · rw [map_add, h1, h3, supportC_mix, supportC_mix]
      ext u
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        smul_eq_mul]
      linear_combination (-(supportC A u - supportC B u)) * ha -
        (supportC C u - supportC D u) * hb
    · rw [map_add, h2, h4, hV, hV]
      linear_combination (-(V A - V B)) * ha - (V C - V D) * hb
  | single A t =>
    rw [supportLin_single, valueLin_single]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine ⟨-t, singleLM (uniformLottery Z), A, neg_pos.2 ht, ?_, by ring⟩
      rw [supportC_uniform, zero_sub, smul_neg, neg_smul, neg_neg]
    · refine ⟨1, A, A, one_pos, ?_, ?_⟩
      · rw [zero_smul, sub_self, smul_zero]
      · rw [zero_mul, sub_self, mul_zero]
    · refine ⟨t, A, singleLM (uniformLottery Z), ht, ?_, rfl⟩
      rw [supportC_uniform, sub_zero]

/-- **The integral representation of a linear value of menus.** If `V` is linear in mixtures of
menus and increasing in the support function, then there is a finite measure `μ` on the normalized
Bernoulli utilities with `V(A) = ∫ max_{p ∈ A} E_p u μ(du) + V({c})`. -/
theorem exists_state_measure {V : LotteryMenu Z → ℝ}
    (hV : ∀ (a : unitInterval) (A B : LotteryMenu Z), V (mixLM a A B) = a * V A + (1 - a) * V B)
    (hmono : ∀ A B : LotteryMenu Z, (∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) →
      V B ≤ V A) :
    ∃ μ : Measure (normalStates Z), IsFiniteMeasure μ ∧
      ∀ A, V A = ∫ u, menuMax (EU u.1) A ∂μ + V (singleLM (uniformLottery Z)) := by
  have := compactSpace_normalStates (Z := Z)
  -- positivity on formal combinations
  have hpos : ∀ x, 0 ≤ supportLin Z x → 0 ≤ valueLin V x := by
    intro x hx
    obtain ⟨N, A, B, hN, h1, h2⟩ := exists_difference hV x
    rw [h2]
    refine mul_nonneg hN.le (sub_nonneg.2 (hmono A B (menuMax_le_of_normal fun u hu => ?_)))
    have h3 : 0 ≤ supportLin Z x ⟨u, hu⟩ := hx ⟨u, hu⟩
    rw [h1, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] at h3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 hN)
  -- the functional on differences of support functions
  obtain ⟨s, hs⟩ := (supportLin Z).rangeRestrict.exists_rightInverse_of_surjective
    (supportLin Z).range_rangeRestrict
  have hs' : ∀ f : (supportLin Z).range, supportLin Z (s f) = f := fun f =>
    congrArg Subtype.val (LinearMap.congr_fun hs f)
  let g : C(normalStates Z, ℝ) →ₗ.[ℝ] ℝ := ⟨(supportLin Z).range, (valueLin V).comp s⟩
  have hg : ∀ x (hx : supportLin Z x ∈ (supportLin Z).range),
      valueLin V (s ⟨supportLin Z x, hx⟩) = valueLin V x := by
    intro x hx
    have h1 : supportLin Z (s ⟨supportLin Z x, hx⟩ - x) = 0 := by
      rw [map_sub, hs', sub_self]
    have h2 := hpos _ h1.ge
    have h3 := hpos (-(s ⟨supportLin Z x, hx⟩ - x)) (by rw [map_neg, h1, neg_zero])
    rw [map_sub] at h2
    rw [map_neg, map_sub] at h3
    linarith
  let P : PointedCone ℝ C(normalStates Z, ℝ) :=
    { carrier := {f | ∀ u, 0 ≤ f u}
      add_mem' := fun hf hh u => add_nonneg (hf u) (hh u)
      zero_mem' := fun _ => le_rfl
      smul_mem' := fun c _ hf u => mul_nonneg c.2 (hf u) }
  obtain ⟨L, hL1, hL2⟩ := riesz_extension P g
    (fun f hf => hpos _ (by rw [hs' f]; exact hf)) (fun f => by
      refine ⟨⟨‖f‖ • 1, ?_⟩, fun u => ?_⟩
      · exact Submodule.smul_mem _ _
          ⟨Finsupp.single (sureMenu Z) 1, by rw [supportLin_single, one_smul, supportC_sure]⟩
      · change (0 : ℝ) ≤ ‖f‖ * 1 + f u
        have h1 := (abs_le.1 (f.norm_coe_le_norm u)).1
        linarith)
  -- the measure
  let Λ : CompactlySupportedContinuousMap (normalStates Z) ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f h => L.map_add f.toContinuousMap h.toContinuousMap
      map_smul' := fun c f => L.map_smul c f.toContinuousMap } fun f hf => hL2 _ hf
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun A => ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λ
    (CompactlySupportedContinuousMap.continuousMapEquiv (supportC A))
  have h2 : L (supportC A) = V A - V (singleLM (uniformLottery Z)) := by
    have e : supportLin Z (Finsupp.single A 1) = supportC A := by
      rw [supportLin_single, one_smul]
    have h3 := hL1 ⟨supportLin Z (Finsupp.single A 1), ⟨_, rfl⟩⟩
    have h4 := hg (Finsupp.single A 1) ⟨_, rfl⟩
    rw [valueLin_single, one_mul] at h4
    rw [← e]
    exact h3.trans h4
  have h3 : ∫ u, menuMax (EU u.1) A ∂(RealRMK.rieszMeasure Λ) = L (supportC A) := h1
  rw [h3, h2, sub_add_cancel]

/-! ### Uniqueness -/

theorem supportLin_range_iff (f : C(normalStates Z, ℝ)) : f ∈ (supportLin Z).range ↔
    ∃ (N : ℝ) (A B : LotteryMenu Z), 0 < N ∧ f = N • (supportC A - supportC B) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨N, A, B, hN, h, -⟩ := exists_difference (V := fun _ => 0) (by simp) x
    exact ⟨N, A, B, hN, h⟩
  · rintro ⟨N, A, B, -, rfl⟩
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact ⟨Finsupp.single A 1, by rw [supportLin_single, one_smul]⟩
    · exact ⟨Finsupp.single B 1, by rw [supportLin_single, one_smul]⟩

/-- Enlarging the common factor of a difference of support functions. -/
theorem exists_rescale {N S : ℝ} (hN : 0 < N) (hS : N ≤ S) (A : LotteryMenu Z) :
    ∃ A' : LotteryMenu Z, ∀ u, S * supportC A' u = N * supportC A u := by
  have hS0 : 0 < S := hN.trans_le hS
  refine ⟨mixLM ⟨N / S, (div_pos hN hS0).le, (div_le_one hS0).2 hS⟩ A
    (singleLM (uniformLottery Z)), fun u => ?_⟩
  rw [supportC_mix, supportC_uniform, smul_zero, add_zero, ContinuousMap.smul_apply, smul_eq_mul]
  change S * (N / S * _) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hS0.ne']

/-- Differences of support functions are closed under maxima. -/
theorem sup_mem_range {f g : C(normalStates Z, ℝ)} (hf : f ∈ (supportLin Z).range)
    (hg : g ∈ (supportLin Z).range) : f ⊔ g ∈ (supportLin Z).range := by
  rw [supportLin_range_iff] at hf hg ⊢
  obtain ⟨N, A, B, hN, rfl⟩ := hf
  obtain ⟨M, C, D, hM, rfl⟩ := hg
  have hS : 0 < N + M := add_pos hN hM
  have h1 : N ≤ N + M := le_add_of_nonneg_right hM.le
  have h2 : M ≤ N + M := le_add_of_nonneg_left hN.le
  obtain ⟨A', hA⟩ := exists_rescale hN h1 A
  obtain ⟨B', hB⟩ := exists_rescale hN h1 B
  obtain ⟨C', hC⟩ := exists_rescale hM h2 C
  obtain ⟨D', hD⟩ := exists_rescale hM h2 D
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨2 * (N + M), unionLM (mixLM t A' D') (mixLM t C' B'), mixLM t B' D', by positivity, ?_⟩
  ext u
  have e1 : supportC (unionLM (mixLM t A' D') (mixLM t C' B')) u =
      max (1 / 2 * supportC A' u + (1 - 1 / 2) * supportC D' u)
        (1 / 2 * supportC C' u + (1 - 1 / 2) * supportC B' u) := by
    rw [supportC_apply, menuMax_union, menuMax_mix, menuMax_mix]
    rfl
  have e2 : supportC (mixLM t B' D') u =
      1 / 2 * supportC B' u + (1 - 1 / 2) * supportC D' u := by
    rw [supportC_mix]
    rfl
  simp only [ContinuousMap.sup_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul]
  rw [e1, e2, mul_sub, mul_sub, mul_sub, ← hA, ← hB, ← hC, ← hD, eq_sub_iff_add_eq,
    max_add, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * (N + M))]
  congr 1 <;> ring

/-- **Differences of support functions are dense** in the continuous functions on the normalized
utilities. -/
theorem dense_supportLin_range : closure ((supportLin Z).range : Set C(normalStates Z, ℝ)) = ⊤ := by
  have := compactSpace_normalStates (Z := Z)
  have hc : ∀ z : Z, supportC (singleLM (pointMass z)) ∈ (supportLin Z).range := fun z =>
    ⟨Finsupp.single _ 1, by rw [supportLin_single, one_smul]⟩
  have h1 : (1 : C(normalStates Z, ℝ)) ∈ (supportLin Z).range :=
    ⟨Finsupp.single (sureMenu Z) 1, by rw [supportLin_single, one_smul, supportC_sure]⟩
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, Submodule.zero_mem _⟩ (fun f hf g hg => ?_)
    (fun f hf g hg => sup_mem_range hf hg) fun φ u v => ?_
  · have h2 := Submodule.neg_mem _ (sup_mem_range (Submodule.neg_mem _ hf) (Submodule.neg_mem _ hg))
    have e : -(-f ⊔ -g) = f ⊓ g := by
      ext u
      simp only [ContinuousMap.neg_apply, ContinuousMap.sup_apply, ContinuousMap.inf_apply]
      rw [max_neg_neg, neg_neg]
    rwa [e] at h2
  · by_cases huv : u = v
    · subst huv
      refine ⟨φ u • 1, Submodule.smul_mem _ _ h1, ?_, ?_⟩ <;> simp
    · obtain ⟨z, hz⟩ := Function.ne_iff.1 fun e => huv (Subtype.ext e)
      have hz' : v.1 z - u.1 z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
      have hv : ∀ w : normalStates Z, supportC (singleLM (pointMass z)) w = w.1 z := fun w => by
        rw [supportC_apply, menuMax_single, EU_pointMass]
      refine ⟨φ u • 1 + ((φ v - φ u) / (v.1 z - u.1 z)) •
        (supportC (singleLM (pointMass z)) - u.1 z • 1), Submodule.add_mem _
          (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _
            (Submodule.sub_mem _ (hc z) (Submodule.smul_mem _ _ h1))), ?_, ?_⟩
      · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, hv, smul_eq_mul, mul_one, sub_self, mul_zero, add_zero]
      · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, hv, smul_eq_mul, mul_one]
        rw [div_mul_cancel₀ _ hz', add_sub_cancel]

omit [Nonempty Z] in
theorem integrable_supportC (μ : Measure (normalStates Z)) [IsFiniteMeasure μ]
    (A : LotteryMenu Z) : Integrable (fun u : normalStates Z => menuMax (EU u.1) A) μ := by
  have := compactSpace_normalStates (Z := Z)
  exact (BoundedContinuousFunction.mkOfCompact (supportC A)).integrable μ

/-- **Uniqueness of the measure on normalized states**: a finite measure on the normalized Bernoulli
utilities is determined by the values `∫ max_{p ∈ A} E_p u μ(du)` of the menus. -/
theorem state_measure_unique {μ ν : Measure (normalStates Z)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ A : LotteryMenu Z, ∫ u, menuMax (EU u.1) A ∂μ =
      ∫ u, menuMax (EU u.1) A ∂ν) : μ = ν := by
  have := compactSpace_normalStates (Z := Z)
  have hint : ∀ (m : Measure (normalStates Z)) [IsFiniteMeasure m] (f : C(normalStates Z, ℝ)),
      Integrable f m := fun m _ f => (BoundedContinuousFunction.mkOfCompact f).integrable m
  have hcont : ∀ (m : Measure (normalStates Z)) [IsFiniteMeasure m],
      Continuous fun f : C(normalStates Z, ℝ) => ∫ u, f u ∂m := by
    intro m _
    have h1 := (continuous_integral (μ := m) (G := ℝ)).comp
      (ContinuousMap.toLp (E := ℝ) 1 m ℝ).continuous
    refine h1.congr fun f => integral_congr_ae ?_
    exact ContinuousMap.coeFn_toLp m f
  have hcl : IsClosed {f : C(normalStates Z, ℝ) | ∫ u, f u ∂μ = ∫ u, f u ∂ν} :=
    isClosed_eq (hcont μ) (hcont ν)
  have hsub : ((supportLin Z).range : Set C(normalStates Z, ℝ)) ⊆
      {f : C(normalStates Z, ℝ) | ∫ u, f u ∂μ = ∫ u, f u ∂ν} := by
    intro f hf
    obtain ⟨N, A, B, -, rfl⟩ := (supportLin_range_iff f).1 hf
    have key : ∀ (m : Measure (normalStates Z)) [IsFiniteMeasure m],
        ∫ u, (N • (supportC A - supportC B)) u ∂m =
          N * (∫ u, menuMax (EU u.1) A ∂m - ∫ u, menuMax (EU u.1) B ∂m) := by
      intro m _
      rw [← integral_sub (integrable_supportC m A) (integrable_supportC m B),
        ← integral_const_mul]
      rfl
    change ∫ u, _ ∂μ = ∫ u, _ ∂ν
    rw [key μ, key ν, h A, h B]
  have hall : ∀ f : C(normalStates Z, ℝ), ∫ u, f u ∂μ = ∫ u, f u ∂ν := by
    intro f
    have h1 := closure_minimal hsub hcl
    rw [dense_supportLin_range] at h1
    exact h1 trivial
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hall f.toContinuousMap

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The theorem of Dekel, Lipman and Rustichini

Strzalecki, *Stochastic Choice Theory*, Definition 8.7 and Theorem 8.10 (p. 116). The set `Z` of
prizes is finite and nonempty, and preferences are defined on the nonempty and compact sets of
lotteries over `Z`.

* `DLRRep P U R`: the random expected utility `U` on the probability space `(Ω, P)` represents the
  preference `R` over menus by `V(A) = E max_{p ∈ A} U(p)`. The expectation has to exist, so that
  integrability is a part of the definition.
* `theorem_8_10`: a preference has such a representation iff it satisfies Preference for
  Flexibility, Menu Independence and Archimedean Continuity. The book refers to a paper for the
  proof; the proof here is our own (see `MenuUtility` and `StateMeasure`).
* `dlrRep_finite`: finitely many states with arbitrary utilities and probabilities always give a
  representation of some preference.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk MeasureTheory CE.Foundations

universe u

variable {Z : Type u} [Fintype Z] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Probabilities on finite sets -/

/-- The measure on a finite set with the weights `c`. -/
noncomputable def finMeasure {S : Type*} [Fintype S] [MeasurableSpace S] (c : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (c s) • Measure.dirac s

theorem finMeasure_apply {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (c : S → ℝ) (T : Set S) [DecidablePred (· ∈ T)] :
    finMeasure c T = ∑ s with s ∈ T, ENNReal.ofReal (c s) := by
  rw [finMeasure, Measure.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' s (.of_discrete), smul_eq_mul]
  by_cases h : s ∈ T <;> simp [h]

theorem isProbabilityMeasure_finMeasure {S : Type*} [Fintype S] [MeasurableSpace S] {c : S → ℝ}
    (h0 : ∀ s, 0 ≤ c s) (h1 : ∑ s, c s = 1) : IsProbabilityMeasure (finMeasure c) := by
  refine ⟨?_⟩
  rw [finMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, h1, ENNReal.ofReal_one]

theorem finMeasure_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (c : S → ℝ) (s : S) : finMeasure c {s} = ENNReal.ofReal (c s) := by
  classical
  rw [finMeasure_apply]
  simp [Finset.sum_filter]

theorem integral_finMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {c : S → ℝ} (h0 : ∀ s, 0 ≤ c s) (f : S → ℝ) :
    ∫ s, f s ∂(finMeasure c) = ∑ s, c s * f s := by
  rw [finMeasure, integral_finsetSum_measure fun s _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 s), smul_eq_mul]

/-! ### Definition 8.7 -/

variable (P : Measure Ω) (U : Ω → Lottery Z → ℝ) (R : LotteryMenu Z → LotteryMenu Z → Prop) in
/-- **Definition 8.7** (Strzalecki, p. 116): the random expected utility `U` on `(Ω, P)` is a **DLR
representation** of the preference `R` over menus of lotteries: `V(A) = E max_{p ∈ A} U(p)` is
well defined and represents `R`. As in Definition 4.12, the realized utility is an expected utility
function with probability one. -/
structure DLRRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  eu : ∀ᵐ ω ∂P, IsEUFunction (U ω)
  integrable : ∀ A : LotteryMenu Z, Integrable (fun ω => menuMax (U ω) A) P
  represents : ∀ A B : LotteryMenu Z,
    R A B ↔ ∫ ω, menuMax (U ω) B ∂P ≤ ∫ ω, menuMax (U ω) A ∂P

/-- **Definition 8.7** (Strzalecki, p. 116): `R` has a DLR representation. -/
def HasDLR (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → Lottery Z → ℝ), DLRRep P U R

variable {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {R : LotteryMenu Z → LotteryMenu Z → Prop}

/-- The random Bernoulli utility `ω ↦ (z ↦ U_ω(δ_z))` of a random expected utility. -/
noncomputable def bernoulliOf (U : Ω → Lottery Z → ℝ) : Ω → Z → ℝ := fun ω z => U ω (pointMass z)

omit [Fintype Z] in
theorem measurable_bernoulliOf (hU : Measurable U) : Measurable (bernoulliOf U) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.1 hU _

omit [Fintype Z] [MeasurableSpace Ω] in
theorem eq_EU_bernoulliOf {ω : Ω} (h : IsEUFunction (U ω)) : U ω = EU (bernoulliOf U ω) := by
  obtain ⟨u, hu⟩ := h
  have : bernoulliOf U ω = u := funext fun z => by rw [bernoulliOf, hu, EU_pointMass]
  rw [this, hu]

omit [Fintype Z] in
theorem ae_eq_EU (h : ∀ᵐ ω ∂P, IsEUFunction (U ω)) : ∀ᵐ ω ∂P, U ω = EU (bernoulliOf U ω) :=
  h.mono fun _ => eq_EU_bernoulliOf

/-- The value of a menu in a DLR representation is linear in mixtures. -/
theorem DLRRep.value_mix (h : DLRRep P U R) (a : unitInterval) (A B : LotteryMenu Z) :
    ∫ ω, menuMax (U ω) (mixLM a A B) ∂P =
      a * ∫ ω, menuMax (U ω) A ∂P + (1 - a) * ∫ ω, menuMax (U ω) B ∂P := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h.integrable A).const_mul _) ((h.integrable B).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_EU h.eu] with ω hω
  rw [hω]
  exact menuMax_mix _ a A B

/-- The value of a menu in a DLR representation is increasing in the support function. -/
theorem DLRRep.value_mono (h : DLRRep P U R) {A B : LotteryMenu Z}
    (hAB : ∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) :
    ∫ ω, menuMax (U ω) B ∂P ≤ ∫ ω, menuMax (U ω) A ∂P := by
  refine integral_mono_ae (h.integrable B) (h.integrable A) ?_
  filter_upwards [ae_eq_EU h.eu] with ω hω
  rw [hω]
  exact hAB _

/-! ### Necessity of the axioms -/

theorem DLRRep.isPreference (h : DLRRep P U R) : IsPreference R :=
  ⟨fun A B => by rw [h.represents, h.represents]; exact le_total _ _, fun A B C h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem DLRRep.strict_iff (h : DLRRep P U R) (A B : LotteryMenu Z) :
    StrictPart R A B ↔ ∫ ω, menuMax (U ω) B ∂P < ∫ ω, menuMax (U ω) A ∂P := by
  rw [h.isPreference.complete.strictPart_iff, h.represents, not_le]

/-- **Preference for Flexibility is necessary** (Strzalecki, pp. 113, 116). -/
theorem DLRRep.flexibility (h : DLRRep P U R) : FlexibilityLM R :=
  fun A B hAB => (h.represents A B).2 (h.value_mono fun u => menuMax_mono u hAB)

/-- **Menu Independence is necessary** (Strzalecki, p. 116). -/
theorem DLRRep.menuIndependence (h : DLRRep P U R) : MenuIndependence R := by
  intro A B hAB C a ha
  rw [h.strict_iff] at hAB ⊢
  rw [h.value_mix, h.value_mix, add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_left hAB ha

/-- **Archimedean Continuity is necessary** (Strzalecki, p. 116). -/
theorem DLRRep.menuArchimedean (h : DLRRep P U R) : MenuArchimedean R := by
  intro A B C hAB hBC
  rw [h.strict_iff] at hAB hBC
  set x := ∫ ω, menuMax (U ω) A ∂P with hx
  set y := ∫ ω, menuMax (U ω) B ∂P with hy
  set z := ∫ ω, menuMax (U ω) C ∂P with hz
  have hxz : 0 < x - z := by linarith
  let t : ℝ := (y - z) / (x - z)
  have ht0 : 0 < t := div_pos (by linarith) hxz
  have ht1 : t < 1 := (div_lt_one hxz).2 (by linarith)
  have ht : t * (x - z) = y - z := div_mul_cancel₀ _ hxz.ne'
  refine ⟨⟨(t + 1) / 2, by linarith, by linarith⟩, ⟨t / 2, by linarith, by linarith⟩,
    ⟨by change 0 < (t + 1) / 2; linarith, by change (t + 1) / 2 < 1; linarith⟩,
    ⟨by change 0 < t / 2; linarith, by change t / 2 < 1; linarith⟩, ?_, ?_⟩
  · rw [h.strict_iff, h.value_mix, ← hx, ← hy, ← hz]
    change y < (t + 1) / 2 * x + (1 - (t + 1) / 2) * z
    nlinarith
  · rw [h.strict_iff, h.value_mix, ← hx, ← hy, ← hz]
    change t / 2 * x + (1 - t / 2) * z < y
    nlinarith

/-! ### Theorem 8.10 -/

/-- A distribution over Bernoulli utilities for which all menus have finite value is a DLR
representation of the preference that it defines. -/
theorem dlrRep_of_bernoulli (P : Measure Ω) [hP : IsProbabilityMeasure P] {v : Ω → Z → ℝ}
    (hv : Measurable v) (hi : ∀ A : LotteryMenu Z, Integrable (fun ω => menuMax (EU (v ω)) A) P) :
    DLRRep P (fun ω => EU (v ω)) fun A B =>
      ∫ ω, menuMax (EU (v ω)) B ∂P ≤ ∫ ω, menuMax (EU (v ω)) A ∂P :=
  ⟨hP, measurable_EU hv, Filter.Eventually.of_forall fun ω => ⟨v ω, rfl⟩, hi, fun _ _ => Iff.rfl⟩

/-- **Finitely many states**: every probability on a finite set of states and every
Bernoulli utility in each state give a DLR representation. -/
theorem dlrRep_finite {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (v : S → Z → ℝ) :
    DLRRep P (fun s => EU (v s)) fun A B =>
      ∫ s, menuMax (EU (v s)) B ∂P ≤ ∫ s, menuMax (EU (v s)) A ∂P :=
  dlrRep_of_bernoulli P .of_discrete fun _ => .of_finite

/-- **Theorem 8.10, the axioms are sufficient** (Strzalecki, p. 116). -/
theorem hasDLR_of_axioms [Nonempty Z] (hR : IsPreference R) (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) (h3 : MenuArchimedean R) : HasDLR R := by
  obtain ⟨V, hV, hmix⟩ := exists_linear_value hR h1 h2 h3
  obtain ⟨μ, hμ, hint⟩ := exists_state_measure hmix fun A B h =>
    (hV A B).1 (rel_of_menuMax_le hR h1 h2 h)
  by_cases h0 : μ Set.univ = 0
  · -- all menus are indifferent
    rw [Measure.measure_univ_eq_zero] at h0
    have hc : ∀ A, V A = V (singleLM (uniformLottery Z)) := fun A => by
      rw [hint A, h0, integral_zero_measure, zero_add]
    let : MeasurableSpace PUnit.{u + 1} := ⊤
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, fun _ => EU fun _ => 0, inferInstance,
      measurable_const, Filter.Eventually.of_forall fun _ => ⟨_, rfl⟩,
      fun A => integrable_const _, fun A B => ?_⟩
    have h4 : ∀ A : LotteryMenu Z, menuMax (EU fun _ : Z => (0 : ℝ)) A = 0 := fun A => by
      obtain ⟨p, -, hp⟩ := exists_menuMax (fun _ : Z => (0 : ℝ)) A
      rw [← hp, EU_const]
    simp only [h4, hV, hc A, hc B, le_refl]
  · -- normalize the measure
    have hm : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos h0 (measure_ne_top μ _)
    have hval : ∀ A : LotteryMenu Z,
        ∫ u, menuMax (EU u.1) A ∂((μ Set.univ)⁻¹ • μ) =
          (μ Set.univ).toReal⁻¹ * ∫ u, menuMax (EU u.1) A ∂μ := fun A => by
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    refine ⟨normalStates Z, inferInstance, (μ Set.univ)⁻¹ • μ, fun u => EU u.1,
      ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top μ _)]⟩,
      measurable_EU measurable_subtype_coe, Filter.Eventually.of_forall fun u => ⟨u.1, rfl⟩,
      fun A => (integrable_supportC μ A).smul_measure (ENNReal.inv_ne_top.2 h0), fun A B => ?_⟩
    rw [hV, hval, hval, mul_le_mul_iff_right₀ (inv_pos.2 hm), hint A, hint B, add_le_add_iff_right]

/-- **Theorem 8.10** (Strzalecki, p. 116; Dekel, Lipman and Rustichini, 2001; Dekel, Lipman,
Rustichini and Sarver, 2007): for a finite nonempty set of prizes, a preference (a complete and
transitive relation) over nonempty compact sets of lotteries has a DLR representation
`V(A) = E max_{p ∈ A} U(p)`, with a random expected utility `U`, iff it satisfies Preference for
Flexibility, Menu Independence and Archimedean Continuity. -/
theorem theorem_8_10 [Nonempty Z] (hR : IsPreference R) :
    HasDLR R ↔ FlexibilityLM R ∧ MenuIndependence R ∧ MenuArchimedean R :=
  ⟨fun ⟨_, _, _, _, h⟩ => ⟨h.flexibility, h.menuIndependence, h.menuArchimedean⟩,
    fun ⟨h1, h2, h3⟩ => hasDLR_of_axioms hR h1 h2 h3⟩

/-- Completeness and transitivity are necessary as well. -/
theorem theorem_8_10_preference [Nonempty Z] : HasDLR R ↔
    IsPreference R ∧ FlexibilityLM R ∧ MenuIndependence R ∧ MenuArchimedean R :=
  ⟨fun h => by
    obtain ⟨_, _, _, _, h'⟩ := id h
    exact ⟨h'.isPreference, (theorem_8_10 h'.isPreference).1 h⟩,
    fun h => (theorem_8_10 h.1).2 h.2⟩

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preference for flexibility and the Koopmans representation

Strzalecki, *Stochastic Choice Theory*, Section 8.2.1 (pp. 114-115). The primitive is a preference
over the nonempty finite menus of a set `X`.

* `KoopmansRep` is Definition 8.3, `PreferenceForFlexibility` and `Modularity` are Axioms 8.4
  and 8.5.
* `theorem_8_6` is the theorem of Kreps (1979) for a finite set of alternatives. Sufficiency uses
  the additive representation `Kreps.DynamicChoice.problem_7_4_additive_iff` of Volume 1, whose
  finite sum is turned into an expectation. Necessity holds for all sets and all state spaces.
* `claim_8_2_dominated` is the remark on p. 114: adding items has no value iff with probability one
  each of them is dominated by an item of the menu.
* `claim_8_2_temptation`: agents who foresee their temptation, or who resist it at a cost, violate
  Preference for Flexibility (p. 115); the two agents are those of the examples in Volume 1.
* `claim_8_2_not_identified` is the remark on p. 115: neither the distribution of the utility nor
  the set of preferences is identified.
-/

namespace Strzalecki.MenusExpectations

open MeasureTheory Kreps.DynamicChoice

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → X → ℝ}
  {r : Menu X → Menu X → Prop}

variable (P U r) in
/-- **Definition 8.3** (Strzalecki, p. 115): the random utility `U` on `(Ω, P)` is a **Koopmans
representation** of the preference `r` over menus: `V(A) = E max_{x ∈ A} U(x)` is well defined and
represents `r`. -/
structure KoopmansRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  integrable : ∀ A : Menu X, Integrable (fun ω => menuValue (U ω) A) P
  represents : ∀ A B : Menu X,
    r A B ↔ ∫ ω, menuValue (U ω) B ∂P ≤ ∫ ω, menuValue (U ω) A ∂P

/-- The preference `r` **has a Koopmans representation**. -/
def HasKoopmans (r : Menu X → Menu X → Prop) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → X → ℝ), KoopmansRep P U r

/-- **Axiom 8.4, Preference for Flexibility** (Strzalecki, p. 115): if `A ⊇ B`, then `A ≽ B`. -/
def PreferenceForFlexibility (r : Menu X → Menu X → Prop) : Prop :=
  ∀ A B : Menu X, B.1 ⊆ A.1 → r A B

/-- **Axiom 8.5, Modularity** (Strzalecki, p. 115): if `A ∼ A ∪ B`, then `A ∪ C ∼ A ∪ B ∪ C`. -/
def Modularity (r : Menu X → Menu X → Prop) : Prop :=
  ∀ A B C : Menu X, Indifferent r A (menuUnion A B) →
    Indifferent r (menuUnion A C) (menuUnion (menuUnion A B) C)

theorem KoopmansRep.flexibility (h : KoopmansRep P U r) : PreferenceForFlexibility r :=
  fun A B hAB => (h.represents A B).2 (integral_mono (h.integrable B) (h.integrable A)
    fun ω => menuValue_mono (U ω) hAB)

theorem KoopmansRep.rational (h : KoopmansRep P U r) : Rational r := by
  refine ⟨fun A B => ?_, fun A B C h1 h2 => ?_⟩
  · rw [h.represents, h.represents]
    exact le_total _ _
  · rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1

/-- Adding `B` to `A` has no value iff with probability one the maximum does not change. -/
theorem KoopmansRep.indifferent_union_iff (h : KoopmansRep P U r) (A B : Menu X) :
    Indifferent r A (menuUnion A B) ↔
      ∀ᵐ ω ∂P, menuValue (U ω) A = menuValue (U ω) (menuUnion A B) := by
  have h1 : ∀ᵐ ω ∂P, menuValue (U ω) A ≤ menuValue (U ω) (menuUnion A B) :=
    Filter.Eventually.of_forall fun ω => by
      rw [menuValue_union]
      exact le_max_left _ _
  have h2 := integral_eq_iff_of_ae_le (h.integrable A) (h.integrable (menuUnion A B)) h1
  rw [Indifferent, h.represents, h.represents]
  refine Iff.trans ?_ h2
  exact ⟨fun h3 => le_antisymm h3.2 h3.1, fun h3 => ⟨h3.ge, h3.le⟩⟩

theorem KoopmansRep.modularity (h : KoopmansRep P U r) : Modularity r := by
  intro A B C h1
  rw [h.indifferent_union_iff] at h1
  have h2 : ∀ᵐ ω ∂P, menuValue (U ω) (menuUnion A C) =
      menuValue (U ω) (menuUnion (menuUnion A B) C) := by
    filter_upwards [h1] with ω h3
    rw [menuValue_union _ A C, menuValue_union _ (menuUnion A B) C, h3]
  have h3 := integral_congr_ae h2
  rw [Indifferent, h.represents, h.represents]
  exact ⟨h3.ge, h3.le⟩

/-- **When a superset is not better** (Strzalecki, p. 114): the agent is indifferent between a menu
and the menu with added items iff with probability one each added item is dominated by something
that is already in the menu. -/
theorem claim_8_2_dominated (h : KoopmansRep P U r) (A B : Menu X) :
    Indifferent r A (menuUnion A B) ↔ ∀ᵐ ω ∂P, ∀ b ∈ B.1, ∃ a ∈ A.1, U ω b ≤ U ω a := by
  rw [h.indifferent_union_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  rw [menuValue_union, left_eq_sup]
  exact (Finset.sup'_le_iff _ _).trans (forall₂_congr fun b _ => Finset.le_sup'_iff _)

/-- **Theorem 8.6** (Strzalecki, p. 115; Kreps, 1979): a preference over the menus of a finite set
satisfies Preference for Flexibility and Modularity iff it has a Koopmans representation. -/
theorem theorem_8_6 [Finite X] (hr : Rational r) :
    (PreferenceForFlexibility r ∧ Modularity r) ↔ HasKoopmans r := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : MenuFlexibility r := by
      refine ⟨fun s t => h1 t s, fun s t hst h4 v => ?_⟩
      have h5 : menuUnion s t = t := Subtype.ext (by
        classical
        exact Finset.union_eq_right.2 hst)
      have h6 := h2 s t v (by
        rw [h5]
        exact ⟨h4.2, h4.1⟩)
      rwa [h5] at h6
    obtain ⟨S, _, w, hw⟩ := (problem_7_4_additive_iff r hr).1 h3
    let _ : MeasurableSpace (Option S) := ⊤
    have _ : DiscreteMeasurableSpace (Option S) := ⟨fun _ => trivial⟩
    let c : ℝ := (Fintype.card (Option S) : ℝ)⁻¹
    have hc : 0 < c := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    let W : Option S → X → ℝ := fun o x => o.elim 0 (w x)
    have hP : IsProbabilityMeasure (finMeasure fun _ : Option S => c) :=
      isProbabilityMeasure_finMeasure (fun _ => hc.le) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    have h0 : ∀ A : Menu X, menuValue (W none) A = 0 := fun A => Finset.sup'_const A.2 0
    have hV : ∀ A : Menu X, ∫ o, menuValue (W o) A ∂(finMeasure fun _ : Option S => c) =
        c * ∑ s, menuValue (fun x => w x s) A := fun A => by
      rw [integral_finMeasure fun _ => hc.le, ← Finset.mul_sum, Fintype.sum_option, h0, zero_add]
      rfl
    refine ⟨Option S, ⊤, _, W, hP, measurable_from_top, fun A => .of_finite, fun A B => ?_⟩
    rw [hV, hV, mul_le_mul_iff_right₀ hc]
    exact hw A B
  · rintro ⟨Ω, _, P, U, h⟩
    exact ⟨h.flexibility, h.modularity⟩

/-- **Theorem 8.6** with completeness and transitivity among the axioms. -/
theorem theorem_8_6_preference [Finite X] :
    (Rational r ∧ PreferenceForFlexibility r ∧ Modularity r) ↔ HasKoopmans r := by
  constructor
  · exact fun h => (theorem_8_6 h.1).1 h.2
  · intro h
    have hr : Rational r := by
      obtain ⟨Ω, _, P, U, h⟩ := h
      exact h.rational
    exact ⟨hr, (theorem_8_6 hr).2 h⟩

/-- **Temptation** (Strzalecki, p. 115): a sophisticated agent whose preference changes between the
periods (Strotz) and an agent with costly self-control (Gul and Pesendorfer) can violate Preference
for Flexibility, because they want to exclude tempting options from the menu. The two agents are
those of `DynamicChoice.MenuExamples`. -/
theorem claim_8_2_temptation : ¬ PreferenceForFlexibility (UtilityPref changingTasteValue) ∧
    ¬ PreferenceForFlexibility (UtilityPref selfControlValue) := by
  have hsub : fishMenu.1 ⊆ fishSteak.1 := by decide
  constructor
  · intro h
    have h1 : changingTasteValue fishMenu ≤ changingTasteValue fishSteak := h _ _ hsub
    obtain ⟨h2, -, -, -, h3, -⟩ := changing_tastes_literal_values
    linarith
  · intro h
    have h1 : selfControlValue fishMenu ≤ selfControlValue fishSteak := h _ _ hsub
    obtain ⟨h2, -, -, -, h3, -⟩ := self_control_literal_values
    linarith

/-! ### Weak uniqueness -/

/-- The two cyclic utilities on three alternatives used in `claim_8_2_not_identified`. -/
def cyclicUp (s x : Fin 3) : ℕ := (x - s).val

/-- The reversed cyclic utility. -/
def cyclicDown (s x : Fin 3) : ℕ := (s - x).val

theorem menuValue_natCast (f : X → ℕ) (A : Menu X) :
    menuValue (fun x => (f x : ℝ)) A = (A.1.sup f : ℕ) := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => Nat.cast_le.2 (Finset.le_sup hx)) ?_
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup A.1 A.2 f
  rw [h]
  exact Finset.le_sup' (fun x => (f x : ℝ)) hx

theorem sum_cyclic (A : Finset (Fin 3)) :
    ∑ s, A.sup (cyclicUp s) = ∑ s, A.sup (cyclicDown s) := by
  revert A
  decide

theorem cyclic_disjoint : ∀ s t, ∃ x y, cyclicUp s x ≤ cyclicUp s y ∧
    ¬ cyclicDown t x ≤ cyclicDown t y := by decide

/-- **The Koopmans representation is not unique** (Strzalecki, p. 115): with three alternatives, two
random utilities with three equally likely states represent the same preference over menus, although
no preference over alternatives occurs in both of them. -/
theorem claim_8_2_not_identified : ∃ (P : Measure (Fin 3)) (U U' : Fin 3 → Fin 3 → ℝ)
    (r : Menu (Fin 3) → Menu (Fin 3) → Prop), KoopmansRep P U r ∧ KoopmansRep P U' r ∧
      Disjoint (Set.range fun s x y => U s y ≤ U s x) (Set.range fun s x y => U' s y ≤ U' s x) := by
  have hc : ∀ _s : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ => by norm_num
  have hP : IsProbabilityMeasure (finMeasure fun _ : Fin 3 => (1 : ℝ) / 3) :=
    isProbabilityMeasure_finMeasure hc (by norm_num)
  have hV : ∀ (f : Fin 3 → Fin 3 → ℕ) (A : Menu (Fin 3)),
      ∫ s, menuValue (fun x => (f s x : ℝ)) A ∂(finMeasure fun _ : Fin 3 => (1 : ℝ) / 3) =
        1 / 3 * ((∑ s, A.1.sup (f s) : ℕ) : ℝ) := fun f A => by
    rw [integral_finMeasure hc, ← Finset.mul_sum, Nat.cast_sum]
    simp only [menuValue_natCast]
  refine ⟨_, fun s x => (cyclicUp s x : ℝ), fun s x => (cyclicDown s x : ℝ), _,
    ⟨hP, .of_discrete, fun A => .of_finite, fun A B => Iff.rfl⟩,
    ⟨hP, .of_discrete, fun A => .of_finite, fun A B => ?_⟩, ?_⟩
  · rw [hV, hV, hV, hV, sum_cyclic, sum_cyclic]
  · rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨x, y, h1, h2⟩ := cyclic_disjoint s t
    have h3 := congrFun (congrFun ht y) x
    simp only [Nat.cast_le] at h3
    exact h2 (h3 ▸ h1)

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Bellman equation

Strzalecki, *Stochastic Choice Theory*, Section 8.1 (pp. 112-114).

In period `t` the agent chooses from the set `X t`; an alternative `x` gives the payoff `flow t x`
today and the continuation menu `next t x` of alternatives in `X (t + 1)`. In the book `X t` is the
set of all pairs of a payoff and a menu; with the two maps we also cover smaller domains, such as
the simple domain. The information of the agent is a filtration. A model with a last period is
included: after the last period there is one alternative with utility zero.

* `BellmanRep` is Definition 8.1.
* `claim_8_1_discount_not_identified` and `claim_8_1_stationary` are footnote 2: the discount factor
  is not identified, but it is under stationarity. For the second statement the choices must be rich
  enough: with lotteries over two or more prizes it holds, with two prizes and no lotteries it is
  false (`claim_8_1_stationary_printed_false`).
* `claim_8_1_simple_domain`: on the simple domain the equation holds vacuously (p. 113).
* `claim_8_1_flexibility`: preference for flexibility (p. 113).
* `example_8_2`, `example_8_2_jensen`, `example_8_2_bellman`, `example_8_2_strict`: the trip of
  Example 8.2, with the two proofs of the book.
-/

namespace Strzalecki.MenusExpectations

open MeasureTheory Kreps.DynamicChoice

universe u

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X Z : ℕ → Type*}

/-! ### The maximum over a menu -/

theorem integrable_menuValue {Y : Type*} {P : Measure Ω} {V : Ω → Y → ℝ} (A : Menu Y)
    (h : ∀ x ∈ A.1, Integrable (fun ω => V ω x) P) :
    Integrable (fun ω => menuValue (V ω) A) P := by
  have h1 : (fun ω => menuValue (V ω) A) = A.1.sup' A.2 fun x ω => V ω x := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [h1]
  exact Finset.sup'_induction A.2 (fun x ω => V ω x) (p := fun f => Integrable f P)
    (fun f hf g hg => Integrable.sup hf hg) h

theorem menuValue_const_mul {Y : Type*} {c : ℝ} (hc : 0 ≤ c) (V : Y → ℝ) (A : Menu Y) :
    menuValue (fun x => c * V x) A = c * menuValue V A := by
  obtain ⟨x, hx, h⟩ := menuValue_attained V A
  refine le_antisymm (Finset.sup'_le _ _ fun y hy =>
    mul_le_mul_of_nonneg_left (Finset.le_sup' V hy) hc) ?_
  rw [h]
  exact Finset.le_sup' (fun x => c * V x) hx

/-! ### Definition 8.1 -/

variable (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (flow : ∀ t, X t → Z t)
  (next : ∀ t, X t → Menu (X (t + 1))) (u : ∀ t, Ω → Z t → ℝ) (U : ∀ t, Ω → X t → ℝ) (δ : ℝ) in
/-- **Definition 8.1** (Strzalecki, p. 112): the random utilities `U t` satisfy the **Bellman
equation** with the random flow utilities `u t` and the discount factor `δ ∈ [0, 1]`:
`U_t(z_t, A_{t+1}) = u_t(z_t) + δ E[max_{x ∈ A_{t+1}} U_{t+1}(x) | ℱ_t]` almost surely. The
utilities of period `t` depend only on the information of period `t` and are integrable. -/
structure BellmanRep : Prop where
  discount_nonneg : 0 ≤ δ
  discount_le_one : δ ≤ 1
  adapted_flow : ∀ t z, StronglyMeasurable[ℱ t] fun ω => u t ω z
  adapted : ∀ t x, StronglyMeasurable[ℱ t] fun ω => U t ω x
  integrable : ∀ t x, Integrable (fun ω => U t ω x) P
  bellman : ∀ t x, (fun ω => U t ω x) =ᵐ[P] fun ω =>
    u t ω (flow t x) + δ * (P[fun ω => menuValue (U (t + 1) ω) (next t x) | ℱ t]) ω

variable {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {flow : ∀ t, X t → Z t}
  {next : ∀ t, X t → Menu (X (t + 1))} {u : ∀ t, Ω → Z t → ℝ} {U : ∀ t, Ω → X t → ℝ} {δ : ℝ}

theorem BellmanRep.integrable_menu (h : BellmanRep P ℱ flow next u U δ) (t : ℕ)
    (A : Menu (X t)) : Integrable (fun ω => menuValue (U t ω) A) P :=
  integrable_menuValue A fun x _ => h.integrable t x

/-- **Preference for flexibility** (Strzalecki, p. 113): with the same payoff today, a larger
continuation menu is weakly better, almost surely. -/
theorem claim_8_1_flexibility (h : BellmanRep P ℱ flow next u U δ) {t : ℕ} {x y : X t}
    (hz : flow t x = flow t y) (hA : (next t y).1 ⊆ (next t x).1) :
    ∀ᵐ ω ∂P, U t ω y ≤ U t ω x := by
  have h1 := condExp_mono (m := ℱ t) (h.integrable_menu (t + 1) (next t y))
    (h.integrable_menu (t + 1) (next t x))
    (Filter.Eventually.of_forall fun ω => menuValue_mono (U (t + 1) ω) hA)
  filter_upwards [h1, h.bellman t x, h.bellman t y] with ω h2 h3 h4
  rw [h3, h4, hz]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h2 h.discount_nonneg) _

/-- **The simple domain** (Strzalecki, p. 113): if the agent cannot affect the continuation menu,
which is a fixed menu `A (t + 1)`, then all adapted and integrable random utilities satisfy the
Bellman equation, with every discount factor. -/
theorem claim_8_1_simple_domain (A : ∀ t, Menu (X t))
    (h1 : ∀ t x, StronglyMeasurable[ℱ t] fun ω => U t ω x)
    (h2 : ∀ t x, Integrable (fun ω => U t ω x) P) (h3 : 0 ≤ δ) (h4 : δ ≤ 1) :
    ∃ u : ∀ t, Ω → X t → ℝ,
      BellmanRep P ℱ (fun _ x => x) (fun t _ => A (t + 1)) u U δ := by
  refine ⟨fun t ω x => U t ω x -
    δ * (P[fun ω => menuValue (U (t + 1) ω) (A (t + 1)) | ℱ t]) ω, h3, h4, fun t x => ?_, h1, h2,
      fun t x => Filter.Eventually.of_forall fun ω => ?_⟩
  · exact (h1 t x).sub (stronglyMeasurable_condExp.const_mul δ)
  · exact (sub_add_cancel _ _).symm

/-- **The discount factor is not identified** (Strzalecki, p. 112, footnote 2): the utilities
`(δ / δ') ^ t U_t`, which represent the same choices in every period, satisfy the Bellman equation
with the discount factor `δ'`, for every `δ' ∈ (0, 1]`. -/
theorem claim_8_1_discount_not_identified (h : BellmanRep P ℱ flow next u U δ) (hδ : 0 < δ)
    {δ' : ℝ} (h0 : 0 < δ') (h1 : δ' ≤ 1) :
    BellmanRep P ℱ flow next (fun t ω z => (δ / δ') ^ t * u t ω z)
        (fun t ω x => (δ / δ') ^ t * U t ω x) δ' ∧
      ∀ t ω x y, (δ / δ') ^ t * U t ω x ≤ (δ / δ') ^ t * U t ω y ↔ U t ω x ≤ U t ω y := by
  have hc : ∀ t, 0 < (δ / δ') ^ t := fun t => pow_pos (div_pos hδ h0) t
  refine ⟨⟨h0.le, h1, fun t z => (h.adapted_flow t z).const_mul _, fun t x =>
    (h.adapted t x).const_mul _, fun t x => (h.integrable t x).const_mul _, fun t x => ?_⟩,
      fun t ω x y => mul_le_mul_iff_right₀ (hc t)⟩
  have h2 : (fun ω => menuValue (fun y => (δ / δ') ^ (t + 1) * U (t + 1) ω y) (next t x)) =
      (δ / δ') ^ (t + 1) • fun ω => menuValue (U (t + 1) ω) (next t x) := by
    funext ω
    exact menuValue_const_mul (hc _).le _ _
  rw [h2]
  filter_upwards [h.bellman t x, condExp_smul (μ := P) ((δ / δ') ^ (t + 1))
    (fun ω => menuValue (U (t + 1) ω) (next t x)) (ℱ t)] with ω h3 h4
  rw [h3, h4, Pi.smul_apply, smul_eq_mul, pow_succ]
  field_simp

/-! ### Stationarity -/

open StochasticRisk in
/-- **The discount factor is identified under stationarity** (Strzalecki, p. 112, footnote 2). In
the deterministic two-period case with lotteries, the Bellman equation with the time-invariant flow
utility gives the utility `E u(p) + δ E u(q)` of the lottery `p` today and `q` tomorrow. If two such
utilities with nonconstant `u` represent the same preference, then the discount factors are
equal. -/
theorem claim_8_1_stationary {Y : Type u} [Finite Y] {v v' : Y → ℝ} {δ δ' : ℝ}
    (hv : ∃ x y, v x ≠ v y) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h0' : 0 ≤ δ') (h1' : δ' ≤ 1)
    (h : ∀ p q p' q' : Lottery Y, EU v p' + δ * EU v q' ≤ EU v p + δ * EU v q ↔
      EU v' p' + δ' * EU v' q' ≤ EU v' p + δ' * EU v' q) : δ = δ' := by
  have _ := Fintype.ofFinite Y
  obtain ⟨x, y, hxy⟩ : ∃ x y, v x < v y := by
    obtain ⟨x, y, hxy⟩ := hv
    rcases lt_or_gt_of_ne hxy with h2 | h2
    exacts [⟨x, y, h2⟩, ⟨y, x, h2⟩]
  have : Nonempty Y := ⟨x⟩
  have h2 : prefOf (EU v) = prefOf (EU v') := by
    funext p q
    have h3 := h p (pointMass x) q (pointMass x)
    rw [add_le_add_iff_right, add_le_add_iff_right] at h3
    exact propext h3
  obtain ⟨c, hc, d, hcd⟩ := prefOf_eq_iff_affine.1 h2
  have h3 : ∀ p : Lottery Y, EU v' p = c * EU v p + d := fun p => by
    rw [show v' = fun z => c * v z + d from funext hcd, EU_affine]
  have hD : 0 < v y - v x := sub_pos.2 hxy
  -- compare a better lottery today with a better prize tomorrow
  have key : ∀ s : unitInterval, (s : ℝ) ≤ δ ↔ (s : ℝ) ≤ δ' := by
    intro s
    have h4 := h (pointMass x) (pointMass y) (mix s (pointMass y) (pointMass x)) (pointMass x)
    simp only [h3, EU_mix, EU_pointMass] at h4
    have h5 : ∀ e : ℝ, (s : ℝ) * v y + (1 - s) * v x + e * v x ≤ v x + e * v y ↔ (s : ℝ) ≤ e :=
      fun e => by
        rw [← sub_nonneg, show v x + e * v y - ((s : ℝ) * v y + (1 - s) * v x + e * v x) =
          (e - s) * (v y - v x) by ring, mul_nonneg_iff_of_pos_right hD, sub_nonneg]
    rw [h5] at h4
    refine h4.trans ?_
    rw [← sub_nonneg, show c * v x + d + δ' * (c * v y + d) -
      (c * ((s : ℝ) * v y + (1 - s) * v x) + d + δ' * (c * v x + d)) =
        c * ((δ' - s) * (v y - v x)) by ring, mul_nonneg_iff_of_pos_left hc,
      mul_nonneg_iff_of_pos_right hD, sub_nonneg]
  exact le_antisymm ((key ⟨δ, h0, h1⟩).1 le_rfl) ((key ⟨δ', h0', h1'⟩).2 le_rfl)

/-- **Stationarity alone does not identify the discount factor** (Strzalecki, p. 112, footnote 2):
with two prizes and no lotteries, the time-invariant flow utility `(1, 0)` gives the same ranking of
the pairs of a prize today and a prize tomorrow for `δ = 1 / 3` and `δ = 1 / 2`. -/
theorem claim_8_1_stationary_printed_false : ∃ v : Bool → ℝ, v true ≠ v false ∧
    ∀ z₁ z₂ z₁' z₂', v z₁' + 1 / 3 * v z₂' ≤ v z₁ + 1 / 3 * v z₂ ↔
      v z₁' + 1 / 2 * v z₂' ≤ v z₁ + 1 / 2 * v z₂ := by
  refine ⟨fun z => if z then 1 else 0, by simp, ?_⟩
  intro z₁ z₂ z₁' z₂'
  cases z₁ <;> cases z₂ <;> cases z₁' <;> cases z₂' <;> norm_num

/-! ### Example 8.2 -/

/-- **Example 8.2 (sun glasses and rain coat)** (Strzalecki, p. 113), by monotonicity of the
conditional expectation: packing both items is at least as good as packing one of them. Here `v` is
the utility on Saturday and `m` is the information on Friday. -/
theorem example_8_2 {P : Measure Ω} {m : MeasurableSpace Ω} {v : Ω → Bool → ℝ}
    (hv : ∀ x, Integrable (fun ω => v ω x) P) : ∀ᵐ ω ∂P,
      max ((P[fun ω => v ω true | m]) ω) ((P[fun ω => v ω false | m]) ω) ≤
        (P[fun ω => max (v ω true) (v ω false) | m]) ω := by
  have hi : Integrable (fun ω => max (v ω true) (v ω false)) P := (hv true).sup (hv false)
  filter_upwards [condExp_mono (m := m) (hv true) hi
    (Filter.Eventually.of_forall fun ω => le_max_left _ _), condExp_mono (m := m) (hv false) hi
      (Filter.Eventually.of_forall fun ω => le_max_right _ _)] with ω h1 h2
  exact max_le h1 h2

/-- **Example 8.2 by the conditional Jensen inequality** (Strzalecki, p. 114), for the convex
function `max`. -/
theorem example_8_2_jensen {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {v : Ω → Bool → ℝ} (hv : ∀ x, Integrable (fun ω => v ω x) P) : ∀ᵐ ω ∂P,
      max ((P[fun ω => v ω true | m]) ω) ((P[fun ω => v ω false | m]) ω) ≤
        (P[fun ω => max (v ω true) (v ω false) | m]) ω := by
  have hi : Integrable (fun ω => max (v ω true) (v ω false)) P := (hv true).sup (hv false)
  have hconv : ConvexOn ℝ Set.univ fun w : Bool → ℝ => max (w true) (w false) :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true).convexOn convex_univ).sup
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false).convexOn convex_univ)
  have hi' : Integrable v P := Integrable.of_eval hv
  have h1 := hconv.map_condExp_le_of_finiteDimensional hm hi' hi
  have h2 : ∀ b, (fun ω => (P[v | m]) ω b) =ᵐ[P] P[fun ω => v ω b | m] := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) b).comp_condExp_comm hi'
  filter_upwards [h1, h2 true, h2 false] with ω h3 h4 h5
  rw [← h4, ← h5]
  exact h3

/-- The alternatives of the trip: menus on Friday, items on Saturday, and nothing afterwards. -/
abbrev TripAlt : ℕ → Type
  | 0 => Menu Bool
  | 1 => Bool
  | _ + 2 => Unit

/-- The menu that is available after each decision of the trip. -/
def tripNext : ∀ t, TripAlt t → Menu (TripAlt (t + 1))
  | 0 => fun A => A
  | 1 => fun _ => ⟨{()}, Finset.singleton_nonempty _⟩
  | _ + 2 => fun _ => ⟨{()}, Finset.singleton_nonempty _⟩

/-- The information of the trip: `m` on Friday and everything from Saturday on. -/
def tripFiltration {m : MeasurableSpace Ω} (hm : m ≤ mΩ) : Filtration ℕ mΩ where
  seq t := if t = 0 then m else mΩ
  mono' s t hst := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · by_cases ht : t = 0
      · rw [ht]
      · simpa [ht] using hm
    · simp [hs.ne', (hs.trans_le hst).ne']
  le' t := by
    by_cases ht : t = 0
    · simpa [ht] using hm
    · simp [ht]

/-- The flow utility of the trip: zero except for the utility `v` of the item on Saturday. -/
def tripFlow (v : Ω → Bool → ℝ) : ∀ t, Ω → TripAlt t → ℝ
  | 0 => fun _ _ => 0
  | 1 => v
  | _ + 2 => fun _ _ => 0

/-- The utility of the trip: on Friday a menu has the conditional expectation of the utility of its
best item. -/
noncomputable def tripUtility (P : Measure Ω) (m : MeasurableSpace Ω) (v : Ω → Bool → ℝ) :
    ∀ t, Ω → TripAlt t → ℝ
  | 0 => fun ω A => (P[fun ω => menuValue (v ω) A | m]) ω
  | 1 => v
  | _ + 2 => fun _ _ => 0

/-- **Example 8.2 is an instance of the Bellman equation** (Strzalecki, p. 113) with `δ = 1`: the
values of the bags are `E[v(g) | ω₁]`, `E[v(c) | ω₁]` and `E[max {v(g), v(c)} | ω₁]`. -/
theorem example_8_2_bellman (P : Measure Ω) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Bool → ℝ} (hv : ∀ x, StronglyMeasurable[mΩ] fun ω => v ω x)
    (hi : ∀ x, Integrable (fun ω => v ω x) P) :
    BellmanRep P (tripFiltration hm) (fun _ x => x) tripNext (tripFlow v)
      (tripUtility P m v) 1 := by
  have h0 : menuValue (fun _ : Unit => (0 : ℝ)) ⟨{()}, Finset.singleton_nonempty _⟩ = 0 :=
    Finset.sup'_const _ 0
  refine ⟨zero_le_one, le_rfl, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | t) z
    exacts [stronglyMeasurable_const, hv z, stronglyMeasurable_const]
  · rintro (_ | _ | t) x
    exacts [stronglyMeasurable_condExp, hv x, stronglyMeasurable_const]
  · rintro (_ | _ | t) x
    exacts [integrable_condExp, hi x, integrable_zero _ _ _]
  · rintro (_ | _ | t) x
    · refine Filter.Eventually.of_forall fun ω => ?_
      change _ = 0 + 1 * _
      rw [zero_add, one_mul]
      rfl
    · refine Filter.Eventually.of_forall fun ω => ?_
      change v ω x = v ω x + 1 * (P[fun _ => menuValue (fun _ : Unit => (0 : ℝ)) _ | _]) ω
      rw [tripNext, h0, condExp_fun_zero]
      simp
    · refine Filter.Eventually.of_forall fun ω => ?_
      change (0 : ℝ) = 0 + 1 * (P[fun _ => menuValue (fun _ : Unit => (0 : ℝ)) _ | _]) ω
      rw [tripNext, h0, condExp_fun_zero]
      simp

/-- **Example 8.2 with numbers**: if on Friday nothing is known, the two kinds of weather are
equally likely and an item is worth `1` in its weather and `0` otherwise, then each single item is
worth `1 / 2` and the bag with both items is worth `1`. -/
theorem example_8_2_strict : ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
    (v : Bool → Bool → ℝ), ∀ ω, (∀ x, (P[fun ω => v ω x | ⊥]) ω = 1 / 2) ∧
      (P[fun ω => max (v ω true) (v ω false) | ⊥]) ω = 1 := by
  have hc : ∀ _s : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hP := isProbabilityMeasure_finMeasure hc (by norm_num)
  refine ⟨finMeasure fun _ => 1 / 2, hP, fun ω x => if x = ω then 1 else 0, fun ω => ⟨fun x => ?_,
    ?_⟩⟩
  · rw [condExp_bot, integral_finMeasure hc, Fintype.sum_bool]
    cases x <;> norm_num
  · rw [condExp_bot, integral_finMeasure hc, Fintype.sum_bool]
    norm_num

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniqueness of the subjective states

Strzalecki, *Stochastic Choice Theory*, Theorem 8.11 (p. 116). The book states the result roughly
and mentions in the proof the additional assumption that all states are relevant. Our precise form:

* A preference over lotteries is *relevant* in a representation (`relevantPrefs`) if it is not the
  complete indifference and is realized with positive probability.
* `theorem_8_11`: if one of two representations of the same preference over menus has a finite state
  space, then the sets of relevant preferences coincide, and with probability one each of the two
  random utilities is constant or represents a relevant preference.
* `theorem_8_11_finite`: if both state spaces are finite and all states are relevant, then the sets
  `P(U) = {≽_ω : ω ∈ Ω}` coincide.
* `theorem_8_11_measure` and `theorem_8_11_support`: for arbitrary state spaces the measures on the
  normalized utilities (`stateMeasure`, the probability weighted by the scale of the utility) are
  proportional, so that they have the same closed support. This is the book's remark on the
  infinite case.
* `theorem_8_11_printed_false`: without relevance the sets `P(U)` differ.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk MeasureTheory CE.Foundations

universe u

variable {Z : Type u} [Fintype Z] [Nonempty Z] {Ω : Type*} [MeasurableSpace Ω]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {U : Ω → Lottery Z → ℝ}
  {P' : Measure Ω'} {U' : Ω' → Lottery Z → ℝ} {R : LotteryMenu Z → LotteryMenu Z → Prop}

/-! ### The measure on normalized utilities -/

/-- The **state measure** of a random utility: the distribution of the normalized utility, where
each state is weighted by its probability times the scale of its utility. -/
noncomputable def stateMeasure (P : Measure Ω) (U : Ω → Lottery Z → ℝ) :
    Measure (normalStates Z) :=
  Measure.comap Subtype.val ((P.withDensity fun ω =>
    ENNReal.ofReal (spread (bernoulliOf U ω))).map fun ω => normalState (bernoulliOf U ω))

theorem measurable_spread_bernoulli (hU : Measurable U) :
    Measurable fun ω => ENNReal.ofReal (spread (bernoulliOf U ω)) :=
  (continuous_spread.measurable.comp (measurable_bernoulliOf hU)).ennreal_ofReal

theorem measurable_normal_bernoulli (hU : Measurable U) :
    Measurable fun ω => normalState (bernoulliOf U ω) :=
  measurable_normalState.comp (measurable_bernoulliOf hU)

/-- States with a constant utility have weight zero. -/
theorem ae_mem_normalStates (hU : Measurable U) :
    ∀ᵐ u ∂((P.withDensity fun ω => ENNReal.ofReal (spread (bernoulliOf U ω))).map
      fun ω => normalState (bernoulliOf U ω)), u ∈ normalStates Z := by
  rw [ae_map_iff (p := fun u => u ∈ normalStates Z) (measurable_normal_bernoulli hU).aemeasurable
    measurableSet_normalStates, ae_withDensity_iff (measurable_spread_bernoulli hU)]
  refine Filter.Eventually.of_forall fun ω hω => normalState_mem ?_
  by_contra h
  exact hω (ENNReal.ofReal_eq_zero.2 (not_lt.1 h))

theorem stateMeasure_apply (hU : Measurable U) {S : Set (Z → ℝ)} (hS : MeasurableSet S) :
    stateMeasure P U {u | u.1 ∈ S} =
      ∫⁻ ω in {ω | normalState (bernoulliOf U ω) ∈ S},
        ENNReal.ofReal (spread (bernoulliOf U ω)) ∂P := by
  change _ = ∫⁻ ω in (fun ω => normalState (bernoulliOf U ω)) ⁻¹' S, _ ∂P
  rw [stateMeasure, (MeasurableEmbedding.subtype_coe measurableSet_normalStates).comap_apply,
    ← withDensity_apply _ (measurable_normal_bernoulli hU hS)]
  have h1 : (Subtype.val '' {u : normalStates Z | u.1 ∈ S}) = S ∩ normalStates Z := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.2⟩
    · exact fun hu => ⟨⟨u, hu.2⟩, hu.1, rfl⟩
  have h2 : ∀ m : Measure (Z → ℝ), (∀ᵐ u ∂m, u ∈ normalStates Z) → m (S ∩ normalStates Z) = m S :=
    fun m hm => measure_inter_conull (mem_ae_iff.1 hm)
  rw [h1, h2 _ (ae_mem_normalStates hU), Measure.map_apply (measurable_normal_bernoulli hU) hS]

/-- The null sets of the state measure: a set of normalized utilities has measure zero iff with
probability zero the utility is nonconstant and has its normalization in the set. -/
theorem stateMeasure_eq_zero_iff (hU : Measurable U) {S : Set (Z → ℝ)} (hS : MeasurableSet S) :
    stateMeasure P U {u | u.1 ∈ S} = 0 ↔
      P {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) ∈ S} = 0 := by
  rw [stateMeasure_apply hU hS]
  change ∫⁻ ω in (fun ω => normalState (bernoulliOf U ω)) ⁻¹' S, _ ∂P = 0 ↔ _
  rw [setLIntegral_eq_zero_iff (measurable_normal_bernoulli hU hS)
    (measurable_spread_bernoulli hU), measure_eq_zero_iff_ae_notMem]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  rw [ENNReal.ofReal_eq_zero]
  constructor
  · exact fun h h' => (h h'.2).not_gt h'.1
  · exact fun h h' => not_lt.1 fun h'' => h ⟨h'', h'⟩

omit [Nonempty Z] in
theorem DLRRep.integrable_EU (h : DLRRep P U R) (p : Lottery Z) :
    Integrable (fun ω => EU (bernoulliOf U ω) p) P := by
  refine (h.integrable (singleLM p)).congr ?_
  filter_upwards [ae_eq_EU h.eu] with ω hω
  rw [hω, menuMax_single, ← hω]

theorem DLRRep.integrable_spread (h : DLRRep P U R) :
    Integrable (fun ω => spread (bernoulliOf U ω)) P := by
  refine Integrable.sub ?_ (h.integrable_EU _)
  refine (h.integrable (sureMenu Z)).congr ?_
  filter_upwards [ae_eq_EU h.eu] with ω hω
  rw [← hω]

theorem DLRRep.isFiniteMeasure (h : DLRRep P U R) : IsFiniteMeasure (stateMeasure P U) := by
  refine ⟨?_⟩
  have h1 := stateMeasure_apply (P := P) h.measurable (S := Set.univ) MeasurableSet.univ
  have h2 : ({u | u.1 ∈ Set.univ} : Set (normalStates Z)) = Set.univ := by simp
  rw [h2] at h1
  rw [h1]
  exact (setLIntegral_le_lintegral _ _).trans_lt h.integrable_spread.lintegral_lt_top

/-- **The value of a menu in terms of the state measure**: up to a constant it is the integral of
the largest normalized expected utility. -/
theorem DLRRep.value_eq (h : DLRRep P U R) (A : LotteryMenu Z) :
    ∫ ω, menuMax (U ω) A ∂P = ∫ u, menuMax (EU u.1) A ∂(stateMeasure P U) +
      ∫ ω, EU (bernoulliOf U ω) (uniformLottery Z) ∂P := by
  have hm := (continuous_menuMax A).measurable
  have h1 : ∫ u, menuMax (EU u.1) A ∂(stateMeasure P U) =
      ∫ ω, spread (bernoulliOf U ω) * menuMax (EU (normalState (bernoulliOf U ω))) A ∂P := by
    rw [stateMeasure, integral_subtype_comap measurableSet_normalStates
      fun u : Z → ℝ => menuMax (EU u) A,
      Measure.restrict_eq_self_of_ae_mem (ae_mem_normalStates h.measurable),
      integral_map (measurable_normal_bernoulli h.measurable).aemeasurable
        hm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (measurable_spread_bernoulli h.measurable)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (spread_nonneg _), smul_eq_mul]
  have h2 : ∀ᵐ ω ∂P, menuMax (U ω) A =
      spread (bernoulliOf U ω) * menuMax (EU (normalState (bernoulliOf U ω))) A +
        EU (bernoulliOf U ω) (uniformLottery Z) := by
    filter_upwards [ae_eq_EU h.eu] with ω hω
    conv_lhs => rw [hω]
    exact menuMax_decomp _ A
  have h3 : Integrable (fun ω =>
      spread (bernoulliOf U ω) * menuMax (EU (normalState (bernoulliOf U ω))) A) P := by
    refine ((h.integrable A).sub (h.integrable_EU (uniformLottery Z))).congr ?_
    filter_upwards [h2] with ω hω
    rw [Pi.sub_apply, hω, add_sub_cancel_right]
  rw [h1, integral_congr_ae h2, integral_add h3 (h.integrable_EU _)]

/-! ### Theorem 8.11 -/

/-- **Theorem 8.11, arbitrary state spaces** (Strzalecki, p. 116): the state measures of two
representations of the same preference over menus are proportional. -/
theorem theorem_8_11_measure (h : DLRRep P U R) (h' : DLRRep P' U' R) :
    ∃ c : ℝ, 0 < c ∧ stateMeasure P' U' = ENNReal.ofReal c • stateMeasure P U := by
  have := h.isFiniteMeasure
  have := h'.isFiniteMeasure
  obtain ⟨c, hc, d, hcd⟩ := linear_value_unique h.value_mix h'.value_mix
    (fun A B hAB => le_antisymm (h.value_mono fun u => (congrFun hAB u).le)
      (h.value_mono fun u => (congrFun hAB u).ge))
    fun A B => (h.represents B A).symm.trans (h'.represents B A)
  refine ⟨c, hc, ?_⟩
  have : IsFiniteMeasure (ENNReal.ofReal c • stateMeasure P U) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h0 : ∀ m : Measure (normalStates Z),
      ∫ u, menuMax (EU u.1) (singleLM (uniformLottery Z)) ∂m = 0 := fun m => by
    simp only [menuMax_single, EU_uniform_of_mem (Subtype.property _), integral_zero]
  refine state_measure_unique fun A => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  have h1 := hcd A
  have h2 := hcd (singleLM (uniformLottery Z))
  rw [h.value_eq, h'.value_eq] at h1 h2
  rw [h0, h0, zero_add, zero_add] at h2
  linear_combination h1 - h2

/-- **Theorem 8.11, null events** (Strzalecki, p. 116): for two representations of the same
preference and a measurable set `S` of normalized utilities, the event that the utility is
nonconstant with its normalization in `S` has probability zero in both or in neither. -/
theorem theorem_8_11_null (h : DLRRep P U R) (h' : DLRRep P' U' R) {S : Set (Z → ℝ)}
    (hS : MeasurableSet S) :
    P {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) ∈ S} = 0 ↔
      P' {ω | 0 < spread (bernoulliOf U' ω) ∧ normalState (bernoulliOf U' ω) ∈ S} = 0 := by
  obtain ⟨c, hc, he⟩ := theorem_8_11_measure h h'
  rw [← stateMeasure_eq_zero_iff h.measurable hS, ← stateMeasure_eq_zero_iff h'.measurable hS, he,
    Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.2 hc).ne']

/-- **Theorem 8.11, the infinite case** (Strzalecki, p. 116): the closed supports of the
distributions of the normalized utilities coincide for all representations. -/
theorem theorem_8_11_support (h : DLRRep P U R) (h' : DLRRep P' U' R) :
    (stateMeasure P U).support = (stateMeasure P' U').support := by
  obtain ⟨c, hc, he⟩ := theorem_8_11_measure h h'
  ext u
  rw [he, Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  refine forall₂_congr fun S _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, CanonicallyOrderedAdd.mul_pos,
    and_iff_right (ENNReal.ofReal_pos.2 hc)]

/-- The **relevant preferences** of a random utility: the preferences over lotteries, other than
complete indifference, that are realized with positive probability. This is our precise form of the
set `P(U)` of the book (Strzalecki, p. 116) for a distribution with finite support. -/
def relevantPrefs (P : Measure Ω) (U : Ω → Lottery Z → ℝ) : Set (Lottery Z → Lottery Z → Prop) :=
  {Q | (∃ p q, ¬ Q p q) ∧ P {ω | prefOf (U ω) = Q} ≠ 0}

/-- The preference of an expected utility function is complete indifference iff its scale is
zero. -/
theorem prefOf_trivial_iff (u : Z → ℝ) : (∀ p q, prefOf (EU u) p q) ↔ spread u = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, y, hxy⟩ := spread_pos_iff.1 (lt_of_le_of_ne (spread_nonneg u) (Ne.symm hne))
    have h1 := h (pointMass x) (pointMass y)
    have h2 := h (pointMass y) (pointMass x)
    simp only [prefOf, EU_pointMass] at h1 h2
    exact hxy (le_antisymm h2 h1)
  · intro h p q
    have h1 : ∀ r : Lottery Z, EU u r = EU u (uniformLottery Z) := fun r => by
      conv_lhs => rw [show u = fun _ => EU u (uniformLottery Z) from
        funext (spread_eq_zero_iff.1 h), EU_const]
    exact ((h1 q).trans (h1 p).symm).le

theorem not_trivial_iff (u : Z → ℝ) : (∃ p q, ¬ prefOf (EU u) p q) ↔ 0 < spread u := by
  rw [(spread_nonneg u).lt_iff_ne, ne_comm, Ne, ← prefOf_trivial_iff]
  push Not
  rfl

/-- The event that a random expected utility represents the preference of a given nonconstant
utility. -/
theorem measure_prefOf_eq (heu : ∀ᵐ ω ∂P, IsEUFunction (U ω)) {u : Z → ℝ} (hu : 0 < spread u) :
    P {ω | prefOf (U ω) = prefOf (EU u)} =
      P {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) ∈
        ({normalState u} : Set (Z → ℝ))} := by
  refine measure_congr ?_
  filter_upwards [ae_eq_EU heu] with ω hω
  refine propext ?_
  change prefOf (U ω) = prefOf (EU u) ↔
    0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) = normalState u
  rw [hω, prefOf_eq_iff]
  exact ⟨fun h => h.elim (fun h' => absurd h'.2 hu.ne') fun h' => ⟨h'.1, h'.2.2⟩,
    fun h => Or.inr ⟨h.1, hu, h.2⟩⟩

theorem relevantPrefs_subset (heu : ∀ᵐ ω ∂P, IsEUFunction (U ω))
    (h : ∀ u : Z → ℝ, 0 < spread u → P' {ω | prefOf (U' ω) = prefOf (EU u)} = 0 →
      P {ω | prefOf (U ω) = prefOf (EU u)} = 0) : relevantPrefs P U ⊆ relevantPrefs P' U' := by
  rintro Q ⟨hQ, hP⟩
  refine ⟨hQ, fun h3 => hP ?_⟩
  obtain ⟨ω, hω, hE⟩ : ∃ ω, prefOf (U ω) = Q ∧ IsEUFunction (U ω) := by
    by_contra hne
    push Not at hne
    refine hP (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [heu] with ω h4 h5
    exact hne ω h5 h4
  obtain ⟨u, hu⟩ := hE
  rw [hu] at hω
  subst hω
  exact h u ((not_trivial_iff u).1 hQ) h3

/-- **Theorem 8.11** (Strzalecki, p. 116; Dekel, Lipman and Rustichini, 2001): the relevant
preferences coincide for all representations of the same preference over menus. The state spaces are
arbitrary here; for an infinite one the set of relevant preferences can be empty, see
`theorem_8_11` for the statement with a finite one. -/
theorem relevantPrefs_eq (h : DLRRep P U R) (h' : DLRRep P' U' R) :
    relevantPrefs P U = relevantPrefs P' U' := by
  have hnull : ∀ u : Z → ℝ, 0 < spread u → (P {ω | prefOf (U ω) = prefOf (EU u)} = 0 ↔
      P' {ω | prefOf (U' ω) = prefOf (EU u)} = 0) := fun u hu => by
    rw [measure_prefOf_eq h.eu hu, measure_prefOf_eq h'.eu hu]
    exact theorem_8_11_null h h' (measurableSet_singleton _)
  exact Set.Subset.antisymm (relevantPrefs_subset h.eu fun u hu => (hnull u hu).2)
    (relevantPrefs_subset h'.eu fun u hu => (hnull u hu).1)

/-- **Theorem 8.11** (Strzalecki, p. 116; Dekel, Lipman and Rustichini, 2001), our precise form: let
`(Ω, P, U)` and `(Ω', P', U')` be DLR representations of the same preference over menus, and let
`Ω` be finite. Then the sets of relevant preferences (realized with positive probability and not the
complete indifference) coincide, and with probability one the second random utility is constant or
represents one of these preferences. -/
theorem theorem_8_11 [Finite Ω] (h : DLRRep P U R) (h' : DLRRep P' U' R) :
    relevantPrefs P U = relevantPrefs P' U' ∧
      ∀ᵐ ω ∂P', (∀ p q, U' ω p = U' ω q) ∨ prefOf (U' ω) ∈ relevantPrefs P U := by
  refine ⟨relevantPrefs_eq h h', ?_⟩
  -- the finitely many normalized utilities of the first representation
  let T : Set (Z → ℝ) := {n | ∃ ω, P {ω' | 0 < spread (bernoulliOf U ω') ∧
    normalState (bernoulliOf U ω') ∈ ({n} : Set (Z → ℝ))} ≠ 0 ∧
      n = normalState (bernoulliOf U ω)}
  have hT : T.Finite := (Set.finite_range fun ω => normalState (bernoulliOf U ω)).subset (by
    rintro n ⟨ω, -, rfl⟩
    exact ⟨ω, rfl⟩)
  have h1 : P {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) ∈ Tᶜ} = 0 := by
    have hsub : {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) ∈ Tᶜ} ⊆
        ⋃ ω₀ ∈ {ω₀ : Ω | normalState (bernoulliOf U ω₀) ∉ T}, {ω | 0 < spread (bernoulliOf U ω) ∧
          normalState (bernoulliOf U ω) ∈ ({normalState (bernoulliOf U ω₀)} : Set (Z → ℝ))} :=
      fun ω hω => Set.mem_iUnion₂.2 ⟨ω, hω.2, hω.1, rfl⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).2 ?_)
    intro ω₀ hω₀
    by_contra hne
    exact hω₀ ⟨ω₀, hne, rfl⟩
  have h2 := (theorem_8_11_null h h' hT.measurableSet.compl).1 h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, ae_eq_EU h'.eu] with ω h3 h4
  rcases (spread_nonneg (bernoulliOf U' ω)).eq_or_lt with h0 | h0
  · left
    intro p q
    have h5 := (prefOf_trivial_iff (bernoulliOf U' ω)).2 h0.symm
    rw [h4]
    exact le_antisymm (h5 q p) (h5 p q)
  · right
    have h5 : normalState (bernoulliOf U' ω) ∈ T := by
      by_contra hne
      exact h3 ⟨h0, hne⟩
    obtain ⟨ω₀, h6, h7⟩ := h5
    rw [h4]
    refine ⟨(not_trivial_iff _).2 h0, ?_⟩
    rwa [measure_prefOf_eq h.eu h0]

omit [Fintype Z] [Nonempty Z] in
/-- If all states are relevant, that is, have positive probability and a nonconstant utility, then
the relevant preferences are the preferences of all states: the book's `P(U)`. -/
theorem relevantPrefs_eq_range (h : ∀ ω, P {ω} ≠ 0 ∧ ∃ p q, U ω p ≠ U ω q) :
    relevantPrefs P U = Set.range fun ω => prefOf (U ω) := by
  ext Q
  constructor
  · rintro ⟨-, h1⟩
    exact nonempty_of_measure_ne_zero h1
  · rintro ⟨ω, rfl⟩
    obtain ⟨h1, p, q, hpq⟩ := h ω
    refine ⟨?_, fun h2 => h1 (measure_mono_null (fun ω' (hω' : ω' = ω) => ?_) h2)⟩
    · rcases lt_or_gt_of_ne hpq with h3 | h3
      · exact ⟨p, q, not_le.2 h3⟩
      · exact ⟨q, p, not_le.2 h3⟩
    · exact congrArg (fun x => prefOf (U x)) hω'

/-- **Theorem 8.11 as printed, for relevant states** (Strzalecki, p. 116): if in two representations
of the same preference over menus every state has positive probability and a nonconstant utility,
then the sets `P(U) = {≽_ω : ω ∈ Ω}` coincide. The state spaces are then countable; the
book assumes that one of them is finite. -/
theorem theorem_8_11_finite (h : DLRRep P U R) (h' : DLRRep P' U' R)
    (hr : ∀ ω, P {ω} ≠ 0 ∧ ∃ p q, U ω p ≠ U ω q)
    (hr' : ∀ ω, P' {ω} ≠ 0 ∧ ∃ p q, U' ω p ≠ U' ω q) :
    (Set.range fun ω => prefOf (U ω)) = Set.range fun ω => prefOf (U' ω) := by
  rw [← relevantPrefs_eq_range hr, ← relevantPrefs_eq_range hr']
  exact relevantPrefs_eq h h'

/-- **Theorem 8.11 fails without relevance** (Strzalecki, p. 116). With two prizes, the constant
random utility `u` and the random utility that is `2 u` or zero with probability `1 / 2` each
represent the same preference over menus, but the sets `P(U)` are different: the second one contains
the complete indifference. -/
theorem theorem_8_11_printed_false : ∃ (P : Measure Bool) (U U' : Bool → Lottery Bool → ℝ)
    (R : LotteryMenu Bool → LotteryMenu Bool → Prop), DLRRep P U R ∧ DLRRep P U' R ∧
      (Set.range fun ω => prefOf (U ω)) ≠ Set.range fun ω => prefOf (U' ω) := by
  have hc : ∀ _ω : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  let P : Measure Bool := finMeasure fun _ => 1 / 2
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_finMeasure hc (by norm_num)
  let u : Bool → ℝ := fun z => if z then 1 else 0
  let v : Bool → Bool → ℝ := fun ω => if ω then fun z => 2 * u z + 0 else fun z => 0 * u z + 0
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂P = 1 / 2 * f true + 1 / 2 * f false := fun f => by
    rw [integral_finMeasure hc, Fintype.sum_bool]
  have h1 := dlrRep_finite P fun _ : Bool => u
  have h2 := dlrRep_finite P v
  refine ⟨P, _, _, _, h1, ⟨h2.isProb, h2.measurable, h2.eu, h2.integrable, fun A B => ?_⟩, ?_⟩
  · have h3 : ∀ C : LotteryMenu Bool, ∫ ω, menuMax (EU (v ω)) C ∂P =
        ∫ _ω : Bool, menuMax (EU u) C ∂P := fun C => by
      rw [hint, hint]
      simp only [v, ↓reduceIte, Bool.false_eq_true]
      rw [menuMax_affine u zero_le_two, menuMax_affine u le_rfl]
      ring
    rw [h3, h3]
  · intro h
    have h4 : prefOf (EU (v false)) ∈ Set.range fun _ : Bool => prefOf (EU u) := by
      rw [h]
      exact ⟨false, rfl⟩
    obtain ⟨_, h5⟩ := h4
    have h6 : prefOf (EU (v false)) (pointMass false) (pointMass true) := by
      simp [prefOf, EU_pointMass, v]
    rw [← h5] at h6
    simp only [prefOf, EU_pointMass, u, ↓reduceIte, Bool.false_eq_true] at h6
    norm_num at h6

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility with finitely many realizations

Strzalecki, *Stochastic Choice Theory*, Section 8.3 (p. 117), needs a random expected utility with
finitely many possible realizations that represents a stochastic choice function `ρ`.

* `definition_8_12_printed_vacuous`: under Definition 4.12, which excludes ties, no such object
  exists if there are three or more prizes, because every expected utility preference has
  indifference curves. Ahn and Sarver allow ties, which are broken in some way.
* `REUTieRep P U ρ` is our definition with an unspecified tie-breaking rule: `p` is chosen for sure
  in the states where it is the unique best element of the menu, and only in states where it is a
  best element. Random expected utility without ties, uniform tie-breaking and the tie-breakers of
  Gul and Pesendorfer are special cases (`reuTieRep_of_reuRep`,
  `reuTieRep_of_uniform`, `reuTieRep_of_tieBreaker`). As in Definition
  4.12, complete indifference has probability zero.
* `REUTieRep.prob_eq`: in a separating menu the choice frequencies are the probabilities of the
  normalized utilities. Hence these are identified by `ρ` (`REUTieRep.classProb_eq`).
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk RandomUtility MeasureTheory

universe u

/-! ### Ties are unavoidable -/

/-- **Definition 8.12 is empty as printed** (Strzalecki, p. 117): with three or more prizes, a
random expected utility in the sense of Definition 4.12, which has no ties, cannot have finitely
many realizations. -/
theorem definition_8_12_printed_vacuous {Z : Type u} {Ω : Type*} [MeasurableSpace Ω]
    (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z) {P : Measure Ω} {U : Ω → Lottery Z → ℝ}
    {ρ : SCF (Lottery Z)} (h : REURep P U ρ) : ¬ (Set.range U).Finite := by
  intro hfin
  have := h.ru.isProb
  have h1 : ∀ᵐ ω ∂P, ∀ V ∈ Set.range U, ¬ RepresentsPref (U ω) fun p q => V q ≤ V p :=
    (ae_ball_iff hfin.countable).2 fun V _ => claim_4_3_null_preference h3 h _
  obtain ⟨ω, hω⟩ := h1.exists
  exact hω _ ⟨ω, rfl⟩ fun p q => Iff.rfl

variable {Z : Type u} [Fintype Z] {Ω : Type*} [MeasurableSpace Ω] {Ω' : Type*} [MeasurableSpace Ω']
  {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {P' : Measure Ω'} {U' : Ω' → Lottery Z → ℝ}
  {ρ : SCF (Lottery Z)}

/-- The event that `p` is the unique best element of the menu `A`. -/
def bestEvent (U : Ω → Lottery Z → ℝ) (A : Finset (Lottery Z)) (p : Lottery Z) : Set Ω :=
  {ω | ∀ q ∈ A, q ≠ p → U ω q < U ω p}

variable (P U ρ) in
/-- **Random expected utility with ties** (our definition, for Definition 8.12 of Strzalecki,
p. 117): `U` is a random expected utility that is constant with probability zero, and `ρ` maximizes
it with some unspecified tie-breaking rule. So `ρ(p, A)` is at least the probability that `p` is the
unique best element of `A` and at most the probability that `p` is a best element of `A`. -/
structure REUTieRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  eu : ∀ᵐ ω ∂P, IsEUFunction (U ω)
  nonconst : ∀ᵐ ω ∂P, ∃ p q, U ω p ≠ U ω q
  lower : ∀ A : Finset (Lottery Z), ∀ p ∈ A, P.real (bestEvent U A p) ≤ ρ.P A p
  upper : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p ≤ P.real (argmaxEvent U A p)

omit [Fintype Z] in
theorem measurableSet_bestEvent (hU : Measurable U) (A : Finset (Lottery Z)) (p : Lottery Z) :
    MeasurableSet (bestEvent U A p) := by
  have h : bestEvent U A p = ⋂ q ∈ A, {ω | q ≠ p → U ω q < U ω p} := by
    ext ω
    simp [bestEvent]
  rw [h]
  refine Finset.measurableSet_biInter A fun q _ => ?_
  by_cases hq : q = p
  · simp [hq]
  · have e : {ω | q ≠ p → U ω q < U ω p} = {ω | U ω q < U ω p} := by
      ext ω
      simp [hq]
    rw [e]
    exact measurableSet_lt (measurable_pi_iff.1 hU q) (measurable_pi_iff.1 hU p)

/-! ### Special cases -/

omit [Fintype Z] in
/-- A random expected utility without ties is a special case (two or more prizes). -/
theorem reuTieRep_of_reuRep [Nontrivial Z] (h : REURep P U ρ) : REUTieRep P U ρ := by
  have := h.ru.isProb
  refine ⟨h.ru.isProb, h.ru.measurable, h.eu, ?_, fun A p hp => ?_, fun A p hp => ?_⟩
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
    exact (isProper_iff.1 h.ru.isProper _ _ (pointMass_injective.ne hxy)).mono
      fun ω hω => ⟨_, _, hω⟩
  · rw [h.ru.prob_eq A p hp, h.ru.isProper.real_argmaxEvent hp]
    rfl
  · exact (h.ru.prob_eq A p hp).le

omit [Fintype Z] in
/-- Uniform tie-breaking is a special case. -/
theorem reuTieRep_of_uniform (h : UniformTieRep P U ρ) (heu : ∀ᵐ ω ∂P, IsEUFunction (U ω))
    (hne : ∀ᵐ ω ∂P, ∃ p q, U ω p ≠ U ω q) : REUTieRep P U ρ := by
  have := h.isProb
  refine ⟨h.isProb, h.measurable, heu, hne, fun A p hp => ?_, fun A p hp => ?_⟩
  · rw [h.prob_eq A p hp, ← integral_indicator_one (measurableSet_bestEvent h.measurable A p)]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator
      (measurableSet_bestEvent h.measurable A p)) (integrable_uniformChoice h.measurable A p)
      fun ω => ?_
    by_cases hω : ω ∈ bestEvent U A p
    · have h1 : maximizers (U ω) A = {p} := by
        ext q
        rw [mem_maximizers, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, h2⟩
          by_contra hne
          exact (h2 p hp).not_gt (hω q hq hne)
        · rintro rfl
          refine ⟨hp, fun y hy => ?_⟩
          by_cases hyq : y = q
          · rw [hyq]
          · exact (hω y hy hyq).le
      rw [Set.indicator_of_mem hω]
      simp [uniformChoice, h1]
    · rw [Set.indicator_of_notMem hω]
      exact uniformChoice_nonneg _ _ _
  · rw [h.prob_eq A p hp, ← integral_indicator_one (measurableSet_argmaxEvent h.measurable A p)]
    refine integral_mono (integrable_uniformChoice h.measurable A p)
      ((integrable_const (1 : ℝ)).indicator (measurableSet_argmaxEvent h.measurable A p))
      fun ω => ?_
    by_cases hω : ω ∈ argmaxEvent U A p
    · rw [Set.indicator_of_mem hω]
      exact uniformChoice_le_one _ _ _
    · rw [Set.indicator_of_notMem hω, uniformChoice, ite_eq_right fun h' =>
        hω (mem_maximizers.1 h').2]

omit [Fintype Z] in
/-- The tie-breakers of Gul and Pesendorfer (Theorem 4.19 (ii)) are a special case: a countably
additive distribution `μ` over nonconstant Bernoulli utilities and a finitely additive
tie-breaker. -/
theorem reuTieRep_of_tieBreaker {μ : Measure (Z → ℝ)} [IsProbabilityMeasure μ]
    {t : Set (Z → ℝ) → ℝ} (h : FinAddTieBreakerRep μ.real t ρ)
    (hne : ∀ᵐ u ∂μ, ∃ x y, u x ≠ u y) : REUTieRep μ (fun u => EU u) ρ := by
  classical
  have hal := isSetAlgebra_bernoulliAlgebra Z
  have ht1 : ∀ B : Finset (Lottery Z), ∀ p ∈ B, t (bernoulliEvent B p) ≤ 1 := fun B p hp => by
    have hS := bernoulliEvent_mem hp
    have h1 := h.tie_prob.add _ hS _ (hal.compl_mem hS) disjoint_compl_right
    rw [Set.union_compl_self, h.tie_prob.univ] at h1
    have h2 := h.tie_prob.nonneg _ (hal.compl_mem hS)
    linarith
  have hB : ∀ A B : Finset (Lottery Z), MeasurableSet {u : Z → ℝ | maximizers (EU u) A = B} :=
    fun A B => measurableSet_of_mem_algebra maximizers_event_mem
  refine ⟨inferInstance, measurable_EU measurable_id, Filter.Eventually.of_forall fun u => ⟨u, rfl⟩,
    hne.mono fun u ⟨x, y, hxy⟩ => ⟨pointMass x, pointMass y, by rwa [EU_pointMass, EU_pointMass]⟩,
    fun A p hp => ?_, fun A p hp => ?_⟩
  · rw [h.prob_eq A p hp]
    have h1 : bestEvent (fun u : Z → ℝ => EU u) A p = {u | maximizers (EU u) A = {p}} := by
      ext u
      constructor
      · intro hu
        ext q
        rw [mem_maximizers, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, h2⟩
          by_contra hne
          exact (h2 p hp).not_gt (hu q hq hne)
        · rintro rfl
          refine ⟨hp, fun y hy => ?_⟩
          by_cases hyq : y = q
          · rw [hyq]
          · exact (hu y hy hyq).le
      · intro hu q hq hqp
        have h2 : p ∈ maximizers (EU u) A := hu ▸ Finset.mem_singleton_self p
        refine lt_of_le_of_ne ((mem_maximizers.1 h2).2 q hq) fun he => hqp ?_
        have h3 : q ∈ maximizers (EU u) A :=
          mem_maximizers.2 ⟨hq, fun y hy => ((mem_maximizers.1 h2).2 y hy).trans he.ge⟩
        rw [hu] at h3
        exact Finset.mem_singleton.1 h3
    have h2 : t (bernoulliEvent {p} p) = 1 := by
      have : bernoulliEvent {p} p = Set.univ := Set.eq_univ_of_forall fun u q hq => by
        rw [Finset.mem_singleton.1 hq]
      rw [this, h.tie_prob.univ]
    have h3 := Finset.single_le_sum (s := A.powerset.filter fun B => p ∈ B)
      (f := fun B => μ.real {u | maximizers (EU u) A = B} * t (bernoulliEvent B p))
      (fun B hB' => mul_nonneg measureReal_nonneg
        (h.tie_prob.nonneg _ (bernoulliEvent_mem (Finset.mem_filter.1 hB').2)))
      (a := {p}) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hp),
        Finset.mem_singleton_self p⟩)
    simp only [h2, mul_one] at h3
    rw [h1]
    refine h3.trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
    ext
    simp
  · rw [h.prob_eq A p hp]
    have h1 : ∑ B ∈ A.powerset with p ∈ B,
        μ.real {u | maximizers (EU u) A = B} * t (bernoulliEvent B p) ≤
          ∑ B ∈ A.powerset with p ∈ B, μ.real {u : Z → ℝ | maximizers (EU u) A = B} :=
      Finset.sum_le_sum fun B hB' => mul_le_of_le_one_right measureReal_nonneg
        (ht1 B p (Finset.mem_filter.1 hB').2)
    have h4 := measureReal_biUnion_finset (μ := μ) (s := A.powerset.filter fun B => p ∈ B)
      (f := fun B => {u : Z → ℝ | maximizers (EU u) A = B})
      (fun B _ C _ hBC => Set.disjoint_left.2 fun u (h2 : maximizers (EU u) A = B) h3 =>
        hBC (h2.symm.trans h3)) fun B _ => hB A B
    rw [← h4] at h1
    refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
      (h1.trans (measureReal_mono ?_))
    · ext
      simp
    · intro u hu
      obtain ⟨B, hB', hu⟩ := Set.mem_iUnion₂.1 hu
      have h2 : p ∈ maximizers (EU u) A := by
        rw [show maximizers (EU u) A = B from hu]
        exact (Finset.mem_filter.1 hB').2
      exact (mem_maximizers.1 h2).2

/-! ### Realized normalized utilities -/

variable [Nonempty Z]

/-- The event that the utility is not constant and has the normalization `n`. -/
def classEvent (U : Ω → Lottery Z → ℝ) (n : Z → ℝ) : Set Ω :=
  {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) = n}

theorem measurableSet_classEvent (hU : Measurable U) (n : Z → ℝ) :
    MeasurableSet (classEvent U n) :=
  ((continuous_spread.measurable.comp (measurable_bernoulliOf hU)) measurableSet_Ioi).inter
    (measurable_normal_bernoulli hU (measurableSet_singleton n))

omit [MeasurableSpace Ω] in
theorem mem_normalStates_of_mem_classEvent {n : Z → ℝ} {ω : Ω} (h : ω ∈ classEvent U n) :
    n ∈ normalStates Z := h.2 ▸ normalState_mem h.1

variable (P U) in
/-- The random utility has **finitely many possible realizations**, up to an event of probability
zero (Strzalecki, p. 117). -/
def FiniteRealizations : Prop := ∃ F : Set (Lottery Z → ℝ), F.Finite ∧ ∀ᵐ ω ∂P, U ω ∈ F

omit [Nonempty Z] [Fintype Z] in
theorem finiteRealizations_of_range (h : (Set.range U).Finite) : FiniteRealizations P U :=
  ⟨_, h, Filter.Eventually.of_forall fun ω => ⟨ω, rfl⟩⟩

/-- Finitely many realizations have finitely many normalizations. -/
theorem FiniteRealizations.exists_states (h : FiniteRealizations P U) : ∃ W : Set (Z → ℝ),
    W.Finite ∧ W ⊆ normalStates Z ∧
      ∀ᵐ ω ∂P, 0 < spread (bernoulliOf U ω) → normalState (bernoulliOf U ω) ∈ W := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨(fun V => normalState fun z => V (pointMass z)) '' F ∩ normalStates Z,
    (hF.image _).inter_of_left _, Set.inter_subset_right, ?_⟩
  filter_upwards [h] with ω h1 h2
  exact ⟨⟨_, h1, rfl⟩, normalState_mem h2⟩

omit [Nonempty Z] in
theorem ae_spread_pos [Nonempty Z] (heu : ∀ᵐ ω ∂P, IsEUFunction (U ω))
    (hne : ∀ᵐ ω ∂P, ∃ p q, U ω p ≠ U ω q) : ∀ᵐ ω ∂P, 0 < spread (bernoulliOf U ω) := by
  filter_upwards [ae_eq_EU heu, hne] with ω h1 ⟨p, q, h2⟩
  rw [← not_trivial_iff, ← h1]
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · exact ⟨p, q, not_le.2 h3⟩
  · exact ⟨q, p, not_le.2 h3⟩

/-! ### Separating menus -/

/-- Separating lotteries for finitely many normalized utilities. -/
theorem exists_separating {W : Set (Z → ℝ)} (hW : W.Finite) (hsub : W ⊆ normalStates Z) :
    ∃ p : W → Lottery Z, ∀ i j : W, j ≠ i → EU i.1 (p j) < EU i.1 (p i) := by
  have := hW.to_subtype
  refine claim_4_4_separating_menu (fun i : W => i.1) (fun i => ?_) fun i j hij => ?_
  · refine spread_pos_iff.1 ?_
    rw [spread_of_mem (hsub i.2)]
    exact one_pos
  · rintro ⟨k, hk, c, h⟩
    refine hij (Subtype.ext ?_)
    rw [← normalState_of_mem (hsub i.2), ← normalState_of_mem (hsub j.2),
      ← normalState_affine j.1 hk c]
    exact congrArg normalState (funext h)

/-- The comparison of two lotteries depends only on the normalized utility. -/
theorem EU_lt_iff_normal {u : Z → ℝ} (hu : 0 < spread u) (p q : Lottery Z) :
    EU u p < EU u q ↔ EU (normalState u) p < EU (normalState u) q := by
  rw [EU_decomp u p, EU_decomp u q, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hu]

variable {W : Set (Z → ℝ)} {p : W → Lottery Z}

/-- In a separating menu the unique best element reveals the normalized utility. -/
theorem separating_best_iff (hp : ∀ i j : W, j ≠ i → EU i.1 (p j) < EU i.1 (p i)) {u : Z → ℝ}
    (hu : 0 < spread u) (huW : normalState u ∈ W) (n : W) :
    ((∀ j : W, EU u (p j) ≤ EU u (p n)) ↔ normalState u = n) ∧
      (normalState u = n → ∀ j : W, j ≠ n → EU u (p j) < EU u (p n)) := by
  have h2 : normalState u = n → ∀ j : W, j ≠ n → EU u (p j) < EU u (p n) := by
    intro h j hj
    rw [EU_lt_iff_normal hu, h]
    exact hp n j hj
  refine ⟨⟨fun h => ?_, fun h j => ?_⟩, h2⟩
  · by_contra hne
    have h3 := hp ⟨normalState u, huW⟩ n fun e => hne (congrArg Subtype.val e).symm
    exact ((EU_lt_iff_normal hu _ _).2 h3).not_ge (h _)
  · by_cases hj : j = n
    · rw [hj]
    · exact (h2 h j hj).le

open Classical in
/-- **Separating menus reveal the probabilities of the normalized utilities.** -/
theorem REUTieRep.prob_eq (h : REUTieRep P U ρ) [Fintype W]
    (hW : ∀ᵐ ω ∂P, normalState (bernoulliOf U ω) ∈ W)
    (hp : ∀ i j : W, j ≠ i → EU i.1 (p j) < EU i.1 (p i)) (n : W) :
    ρ.P (Finset.univ.image p) (p n) = P.real (classEvent U n) := by
  have := h.isProb
  have hmem : ∀ j, p j ∈ Finset.univ.image p := fun j =>
    Finset.mem_image_of_mem p (Finset.mem_univ j)
  refine le_antisymm ((h.upper _ _ (hmem n)).trans (le_of_eq (measureReal_congr ?_)))
    (le_trans (le_of_eq (measureReal_congr ?_)) (h.lower _ _ (hmem n)))
  · filter_upwards [hW, ae_spread_pos h.eu h.nonconst, ae_eq_EU h.eu] with ω h1 h2 h3
    refine propext ?_
    change (∀ q ∈ Finset.univ.image p, U ω q ≤ U ω (p n)) ↔ 0 < _ ∧ _
    rw [and_iff_right h2, ← (separating_best_iff hp h2 h1 n).1, ← h3]
    exact ⟨fun h4 j => h4 _ (hmem j), fun h4 q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact h4 j⟩
  · filter_upwards [hW, ae_spread_pos h.eu h.nonconst, ae_eq_EU h.eu] with ω h1 h2 h3
    refine propext ?_
    change (0 < _ ∧ _) ↔ ∀ q ∈ Finset.univ.image p, q ≠ p n → U ω q < U ω (p n)
    rw [and_iff_right h2]
    constructor
    · intro h4 q hq hqn
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [h3]
      exact (separating_best_iff hp h2 h1 n).2 h4 j fun e => hqn (by rw [e])
    · intro h4
      refine (separating_best_iff hp h2 h1 n).1.1 fun j => ?_
      by_cases hj : p j = p n
      · rw [hj]
      · rw [← h3]
        exact (h4 _ (hmem j) hj).le

/-- **The distribution of the preferences is identified by `ρ`** (Strzalecki, p. 118, and
Theorem 4.17 for utilities without ties): two random expected utilities with finitely many
realizations that represent the same stochastic choice function give the same probability to every
normalized utility. -/
theorem REUTieRep.classProb_eq (h : REUTieRep P U ρ) (hfin : FiniteRealizations P U)
    (h' : REUTieRep P' U' ρ) (hfin' : FiniteRealizations P' U') (n : Z → ℝ) :
    P.real (classEvent U n) = P'.real (classEvent U' n) := by
  classical
  by_cases hn : n ∈ normalStates Z
  · obtain ⟨W₁, h1, h2, h3⟩ := hfin.exists_states
    obtain ⟨W₂, h4, h5, h6⟩ := hfin'.exists_states
    let W : Set (Z → ℝ) := insert n (W₁ ∪ W₂)
    have hW : W.Finite := (h1.union h4).insert n
    obtain ⟨p, hp⟩ := exists_separating hW (Set.insert_subset hn (Set.union_subset h2 h5))
    have := hW.fintype
    have h7 : ∀ᵐ ω ∂P, normalState (bernoulliOf U ω) ∈ W := by
      filter_upwards [h3, ae_spread_pos h.eu h.nonconst] with ω h8 h9
      exact Or.inr (Or.inl (h8 h9))
    have h7' : ∀ᵐ ω ∂P', normalState (bernoulliOf U' ω) ∈ W := by
      filter_upwards [h6, ae_spread_pos h'.eu h'.nonconst] with ω h8 h9
      exact Or.inr (Or.inr (h8 h9))
    rw [← h.prob_eq h7 hp ⟨n, Or.inl rfl⟩, ← h'.prob_eq h7' hp ⟨n, Or.inl rfl⟩]
  · rw [Set.eq_empty_of_forall_notMem fun ω hω => hn (mem_normalStates_of_mem_classEvent hω),
      Set.eq_empty_of_forall_notMem fun ω hω => hn (mem_normalStates_of_mem_classEvent hω),
      measureReal_empty, measureReal_empty]

/-! ### Events and integrals in terms of the normalized utilities -/

/-- An event that depends only on the normalized utility has probability zero iff all its normalized
utilities have. -/
theorem measure_states_eq_zero_iff (h : FiniteRealizations P U) (S : Set (Z → ℝ)) :
    P {ω | 0 < spread (bernoulliOf U ω) ∧ normalState (bernoulliOf U ω) ∈ S} = 0 ↔
      ∀ n ∈ S, P (classEvent U n) = 0 := by
  constructor
  · refine fun h1 n hn => measure_mono_null (fun ω hω => ?_) h1
    refine ⟨hω.1, ?_⟩
    rw [hω.2]
    exact hn
  · intro h1
    obtain ⟨W, hW, -, h2⟩ := h.exists_states
    have h3 : ∀ᵐ ω ∂P, ∀ n ∈ W ∩ S, ω ∉ classEvent U n :=
      (ae_ball_iff (hW.inter_of_left S).countable).2 fun n hn =>
        measure_eq_zero_iff_ae_notMem.1 (h1 n hn.2)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2, h3] with ω h4 h5 h6
    exact h5 _ ⟨h4 h6.1, h6.2⟩ ⟨h6.1, rfl⟩

/-- A function of the normalized utility, multiplied by a random weight that vanishes for constant
utilities, is almost surely a finite sum over the normalized utilities. -/
theorem ae_eq_sum_states {W : Finset (Z → ℝ)}
    (hW : ∀ᵐ ω ∂P, 0 < spread (bernoulliOf U ω) → normalState (bernoulliOf U ω) ∈ W)
    {f : Ω → ℝ} (h0 : ∀ᵐ ω ∂P, spread (bernoulliOf U ω) = 0 → f ω = 0) (g : (Z → ℝ) → ℝ) :
    ∀ᵐ ω ∂P, f ω * g (normalState (bernoulliOf U ω)) =
      ∑ n ∈ W, (classEvent U n).indicator f ω * g n := by
  filter_upwards [hW, h0] with ω h1 h2
  rcases (spread_nonneg (bernoulliOf U ω)).eq_or_lt with h3 | h3
  · rw [h2 h3.symm, zero_mul]
    refine (Finset.sum_eq_zero fun n _ => ?_).symm
    rw [Set.indicator_of_notMem fun h => h.1.ne h3, zero_mul]
  · rw [Finset.sum_eq_single_of_mem _ (h1 h3) fun n _ hn => ?_]
    · rw [Set.indicator_of_mem (show ω ∈ classEvent U _ from ⟨h3, rfl⟩)]
    · rw [Set.indicator_of_notMem fun h => hn h.2.symm, zero_mul]

theorem integrable_states {W : Finset (Z → ℝ)} (hU : Measurable U)
    (hW : ∀ᵐ ω ∂P, 0 < spread (bernoulliOf U ω) → normalState (bernoulliOf U ω) ∈ W)
    {f : Ω → ℝ} (hf : Integrable f P) (h0 : ∀ᵐ ω ∂P, spread (bernoulliOf U ω) = 0 → f ω = 0)
    (g : (Z → ℝ) → ℝ) :
    Integrable (fun ω => f ω * g (normalState (bernoulliOf U ω))) P :=
  (integrable_finsetSum W fun n _ =>
    (hf.indicator (measurableSet_classEvent hU n)).mul_const _).congr
    ((ae_eq_sum_states hW h0 g).mono fun _ h => h.symm)

/-- The integral of a function of the normalized utility as a finite sum. -/
theorem integral_states {W : Finset (Z → ℝ)} (hU : Measurable U)
    (hW : ∀ᵐ ω ∂P, 0 < spread (bernoulliOf U ω) → normalState (bernoulliOf U ω) ∈ W)
    {f : Ω → ℝ} (hf : Integrable f P) (h0 : ∀ᵐ ω ∂P, spread (bernoulliOf U ω) = 0 → f ω = 0)
    (g : (Z → ℝ) → ℝ) : ∫ ω, f ω * g (normalState (bernoulliOf U ω)) ∂P =
      ∑ n ∈ W, (∫ ω in classEvent U n, f ω ∂P) * g n := by
  rw [integral_congr_ae (ae_eq_sum_states hW h0 g), integral_finsetSum _ fun n _ =>
    (hf.indicator (measurableSet_classEvent hU n)).mul_const _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_mul_const, integral_indicator (measurableSet_classEvent hU n)]

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rational expectations and Sophistication

Strzalecki, *Stochastic Choice Theory*, Section 8.3 (pp. 117-118): Ahn-Sarver pairs
(Definition 8.12), Rational Expectations (Definition 8.13), Sophistication (Axiom 8.14) and the
theorem of Ahn and Sarver (Theorem 8.15). The book states the axiom and the theorem roughly. Our
precise form:

* The random expected utility of period 2 may have ties (`REUTieRep`), because Definition 4.12
  has no instance with finitely many realizations (`definition_8_12_printed_vacuous`).
* A menu is *without ties* (`WithoutTies`) if in every representation of `ρ` with finitely many
  realizations the best element of the menu is unique with probability one. This is a property of
  `ρ`; for a given representation it is enough to check that one (`withoutTies_iff`).
* In Sophistication (`Sophistication`) the menu `A` is nonempty and `p ∉ A`.
* The pair has Rational Expectations if *some* representation of it has the same distribution of the
  utility under both probabilities (`HasRationalExpectations`).
* `theorem_8_15`: an Ahn-Sarver pair has Rational Expectations iff it satisfies Sophistication.
* `theorem_8_15_printed_false`: Definition 8.13 refers to the representation at hand. With this
  reading the theorem is false: the scale of the utility can compensate for wrong beliefs.
* `claim_8_3_unforeseen` and `claim_8_3_unused`: the two directions of Sophistication (p. 118) are
  equivalent to the two inclusions between the sets of preferences that are possible in the eyes of
  the agent and those that occur.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk RandomUtility MeasureTheory CE.Foundations

universe u v w

variable {Z : Type u} [Fintype Z] {Ω : Type v} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω}
  {U : Ω → Lottery Z → ℝ} {R : LotteryMenu Z → LotteryMenu Z → Prop} {ρ : SCF (Lottery Z)}

/-! ### Definitions -/

variable (P₁ P₂ U R ρ) in
/-- A **representation of an Ahn-Sarver pair** (Definition 8.12; Strzalecki, p. 117): the random
utility `U` with finitely many realizations gives a DLR representation of the preference over menus
`R` under the belief `P₁`, and a random expected utility representation of the stochastic choice
function `ρ` (with some tie-breaking rule) under the data generating process `P₂`. -/
structure AhnSarverRep : Prop where
  dlr : DLRRep P₁ U R
  reu : REUTieRep P₂ U ρ
  finite : (Set.range U).Finite

/-- **Definition 8.12** (Strzalecki, p. 117): `(R, ρ)` is an **Ahn-Sarver pair**. -/
def IsAhnSarverPair (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ),
    AhnSarverRep P₁ P₂ U R ρ

/-- **Definition 8.13** (Strzalecki, p. 117): the pair `(R, ρ)` has **Rational Expectations** if it
has a representation in which the distribution of the utility under the belief is the same as under
the data generating process. -/
def HasRationalExpectations (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) :
    Prop :=
  ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ),
    AhnSarverRep P₁ P₂ U R ρ ∧ P₁.map U = P₂.map U

/-- With probability one the menu `B` has a unique best element. -/
def UniqueBest (P : Measure Ω) (U : Ω → Lottery Z → ℝ) (B : Finset (Lottery Z)) : Prop :=
  ∀ᵐ ω ∂P, ∃ p ∈ B, ω ∈ bestEvent U B p

/-- **Menus without ties** (our definition, for Axiom 8.14 of Strzalecki, p. 117): in every
representation of `ρ` by a distribution over Bernoulli utilities with finite support, the best
element of the menu is unique with probability one. -/
def WithoutTies (ρ : SCF (Lottery Z)) (B : Finset (Lottery Z)) : Prop :=
  ∀ μ : Measure (Z → ℝ), REUTieRep μ (fun u => EU u) ρ →
    FiniteRealizations μ (fun u : Z → ℝ => EU u) → UniqueBest μ (fun u => EU u) B

open Classical in
/-- **Axiom 8.14 (Sophistication)** (Strzalecki, p. 117): for every menu `A ∪ {p}` without ties, the
agent strictly prefers `A ∪ {p}` to `A` iff `p` is chosen from `A ∪ {p}` with positive
probability. -/
def Sophistication (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∀ (A : Finset (Lottery Z)) (hA : A.Nonempty) (p : Lottery Z), p ∉ A →
    WithoutTies ρ (insert p A) →
      (StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA) ↔
        0 < ρ.P (insert p A) p)

open Classical in
/-- One direction of Sophistication (Strzalecki, p. 118): the agent wants to add an option only if
it is chosen with positive probability. -/
def SophisticationOnlyIf (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∀ (A : Finset (Lottery Z)) (hA : A.Nonempty) (p : Lottery Z), p ∉ A →
    WithoutTies ρ (insert p A) →
      StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA) →
        0 < ρ.P (insert p A) p

open Classical in
/-- The other direction of Sophistication (Strzalecki, p. 118): the agent wants to add an option if
it is chosen with positive probability. -/
def SophisticationIf (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∀ (A : Finset (Lottery Z)) (hA : A.Nonempty) (p : Lottery Z), p ∉ A →
    WithoutTies ρ (insert p A) → 0 < ρ.P (insert p A) p →
      StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA)

/-- **A common state space is no restriction** (Strzalecki, p. 117, footnote 6): a DLR
representation and a random expected utility representation on different spaces, both with finitely
many realizations, give a representation of the pair on one space with one utility function. -/
theorem claim_8_3_common_space {Ω₁ : Type v} {Ω₂ : Type w} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂} {V₁ : Ω₁ → Lottery Z → ℝ}
    {V₂ : Ω₂ → Lottery Z → ℝ} (h₁ : DLRRep Q₁ V₁ R) (h₂ : REUTieRep Q₂ V₂ ρ)
    (hf₁ : (Set.range V₁).Finite) (hf₂ : (Set.range V₂).Finite) :
    AhnSarverRep (Q₁.map Sum.inl) (Q₂.map Sum.inr) (Sum.elim V₁ V₂) R ρ := by
  have hV : Measurable (Sum.elim V₁ V₂) := h₁.measurable.sumElim h₂.measurable
  have := h₁.isProb
  have := h₂.isProb
  have i₁ : MeasurableEmbedding (Sum.inl : Ω₁ → Ω₁ ⊕ Ω₂) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ => measurableSet_inl_image.2⟩
  have i₂ : MeasurableEmbedding (Sum.inr : Ω₂ → Ω₁ ⊕ Ω₂) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ => measurableSet_inr_image.2⟩
  refine ⟨⟨inferInstance, hV, i₁.ae_map_iff.2 h₁.eu, fun A => i₁.integrable_map_iff.2
    (h₁.integrable A), fun A B => ?_⟩, ⟨inferInstance, hV, i₂.ae_map_iff.2 h₂.eu,
      i₂.ae_map_iff.2 h₂.nonconst, fun A p hp => ?_, fun A p hp => ?_⟩, ?_⟩
  · rw [i₁.integral_map, i₁.integral_map]
    exact h₁.represents A B
  · rw [measureReal_def, i₂.map_apply]
    exact h₂.lower A p hp
  · rw [measureReal_def, i₂.map_apply]
    exact h₂.upper A p hp
  · rw [Set.Sum.elim_range]
    exact hf₁.union hf₂

/-! ### Menus without ties -/


variable [Nonempty Z]

/-- The normalized utilities for which `p` is the unique best element of `B`. -/
def bestStates (B : Finset (Lottery Z)) (p : Lottery Z) : Set (Z → ℝ) :=
  {n | ∀ q ∈ B, q ≠ p → EU n q < EU n p}

omit [MeasurableSpace Ω] in
/-- For a nonconstant utility the unique best element depends only on the normalization. -/
theorem mem_bestEvent_iff {ω : Ω} (h : U ω = EU (bernoulliOf U ω))
    (h0 : 0 < spread (bernoulliOf U ω)) (B : Finset (Lottery Z)) (p : Lottery Z) :
    ω ∈ bestEvent U B p ↔ normalState (bernoulliOf U ω) ∈ bestStates B p := by
  refine forall₃_congr fun q _ _ => ?_
  rw [h, EU_lt_iff_normal h0]

omit [MeasurableSpace Ω] in
/-- If the menu has another element, then `p` is not the unique best element for a constant
utility. -/
theorem spread_pos_of_best {ω : Ω} (h : U ω = EU (bernoulliOf U ω))
    {B : Finset (Lottery Z)} {p q : Lottery Z} (hq : q ∈ B) (hqp : q ≠ p)
    (hω : ω ∈ bestEvent U B p) : 0 < spread (bernoulliOf U ω) := by
  have h1 := hω q hq hqp
  rw [h] at h1
  exact (not_trivial_iff _).1 ⟨q, p, not_le.2 h1⟩

/-- A menu has a unique best element with probability one iff every normalized utility with positive
probability has a unique best element. -/
theorem uniqueBest_iff (h : REUTieRep P₂ U ρ) (hf : FiniteRealizations P₂ U)
    (B : Finset (Lottery Z)) :
    UniqueBest P₂ U B ↔ ∀ n, P₂ (classEvent U n) ≠ 0 → ∃ p ∈ B, n ∈ bestStates B p := by
  have h1 := measure_states_eq_zero_iff hf {n | ¬ ∃ p ∈ B, n ∈ bestStates B p}
  have h2 : (∀ n, P₂ (classEvent U n) ≠ 0 → ∃ p ∈ B, n ∈ bestStates B p) ↔
      ∀ n ∈ {n | ¬ ∃ p ∈ B, n ∈ bestStates B p}, P₂ (classEvent U n) = 0 :=
    forall_congr' fun n => not_imp_comm
  rw [h2, ← h1, measure_eq_zero_iff_ae_notMem]
  refine Filter.eventually_congr ?_
  filter_upwards [ae_eq_EU h.eu, ae_spread_pos h.eu h.nonconst] with ω h3 h4
  rw [and_iff_right h4, not_not]
  exact exists_congr fun p => and_congr_right fun _ => mem_bestEvent_iff h3 h4 B p

omit [Fintype Z] [Nonempty Z] in
theorem bernoulliOf_EU : bernoulliOf (fun u : Z → ℝ => EU u) = id := by
  funext u z
  exact EU_pointMass u z

omit [Fintype Z] [Nonempty Z] in
/-- The distribution of the Bernoulli utility is a representation, too. -/
theorem REUTieRep.map_bernoulli [Finite Z] (h : REUTieRep P₂ U ρ) :
    REUTieRep (P₂.map (bernoulliOf U)) (fun u => EU u) ρ := by
  let _ := Fintype.ofFinite Z
  have hm := measurable_bernoulliOf h.measurable
  have hE : Measurable fun u : Z → ℝ => EU u := measurable_EU measurable_id
  have := h.isProb
  refine ⟨inferInstance, hE,
    Filter.Eventually.of_forall fun u => ⟨u, rfl⟩, ?_, fun A p hp => ?_, fun A p hp => ?_⟩
  · have h1 : MeasurableSet {u : Z → ℝ | ∃ p q, EU u p ≠ EU u q} := by
      have h2 : {u : Z → ℝ | ∃ p q, EU u p ≠ EU u q} = ⋃ x, ⋃ y, {u : Z → ℝ | u x ≠ u y} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨p, q, hpq⟩
          by_contra hne
          push Not at hne
          obtain ⟨x⟩ : Nonempty Z := by
            by_contra he
            rw [not_nonempty_iff] at he
            exact hpq (by simp [EU_eq_probVec])
          have h3 : u = fun _ => u x := funext fun y => hne y x
          rw [h3, EU_const, EU_const] at hpq
          exact hpq rfl
        · rintro ⟨x, y, hxy⟩
          exact ⟨pointMass x, pointMass y, by rwa [EU_pointMass, EU_pointMass]⟩
      rw [h2]
      exact .iUnion fun x => .iUnion fun y =>
        (measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply y)).compl
    rw [ae_map_iff hm.aemeasurable h1]
    filter_upwards [ae_eq_EU h.eu, h.nonconst] with ω h3 h4
    rwa [h3] at h4
  · refine le_trans (le_of_eq ?_) (h.lower A p hp)
    rw [map_measureReal_apply hm (measurableSet_bestEvent hE A p)]
    refine measureReal_congr ?_
    filter_upwards [ae_eq_EU h.eu] with ω h3
    refine propext ?_
    change (∀ q ∈ A, q ≠ p → EU (bernoulliOf U ω) q < EU (bernoulliOf U ω) p) ↔
      ∀ q ∈ A, q ≠ p → U ω q < U ω p
    rw [← h3]
  · refine (h.upper A p hp).trans (le_of_eq ?_)
    rw [map_measureReal_apply hm (measurableSet_argmaxEvent hE A p)]
    refine measureReal_congr ?_
    filter_upwards [ae_eq_EU h.eu] with ω h3
    refine propext ?_
    change (∀ q ∈ A, U ω q ≤ U ω p) ↔
      ∀ q ∈ A, EU (bernoulliOf U ω) q ≤ EU (bernoulliOf U ω) p
    rw [← h3]

omit [Fintype Z] [Nonempty Z] in
theorem FiniteRealizations.map_bernoulli [Finite Z] (hU : Measurable U)
    (h : FiniteRealizations P₂ U) :
    FiniteRealizations (P₂.map (bernoulliOf U)) (fun u : Z → ℝ => EU u) := by
  obtain ⟨F, hF, h⟩ := h
  let G : Set (Z → ℝ) := (fun V z => V (pointMass z)) '' F
  have hG : G.Finite := hF.image _
  refine ⟨(fun u => EU u) '' G, hG.image _, ?_⟩
  have h1 : ∀ᵐ u ∂(P₂.map (bernoulliOf U)), u ∈ G :=
    (ae_map_iff (measurable_bernoulliOf hU).aemeasurable hG.measurableSet).2
      (h.mono fun ω hω => ⟨U ω, hω, rfl⟩)
  exact h1.mono fun u hu => ⟨u, hu, rfl⟩

omit [Fintype Z] in
/-- **Menus without ties**: it is enough to check one representation with finitely many
realizations. -/
theorem withoutTies_iff [Finite Z] (h : REUTieRep P₂ U ρ) (hf : FiniteRealizations P₂ U)
    (B : Finset (Lottery Z)) : WithoutTies ρ B ↔ UniqueBest P₂ U B := by
  let _ := Fintype.ofFinite Z
  have key : ∀ {μ : Measure (Z → ℝ)}, REUTieRep μ (fun u => EU u) ρ →
      FiniteRealizations μ (fun u : Z → ℝ => EU u) →
        (UniqueBest μ (fun u => EU u) B ↔ UniqueBest P₂ U B) := by
    intro μ h1 h2
    have := h.isProb
    have := h1.isProb
    rw [uniqueBest_iff h hf, uniqueBest_iff h1 h2]
    refine forall_congr' fun n => ?_
    have h3 := h.classProb_eq hf h1 h2 n
    rw [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)] at h3
    rw [h3]
  exact ⟨fun h1 => (key h.map_bernoulli (hf.map_bernoulli h.measurable)).1
    (h1 _ h.map_bernoulli (hf.map_bernoulli h.measurable)), fun h1 μ h2 h3 => (key h2 h3).2 h1⟩

/-! ### The two sides of Sophistication -/

theorem measure_best_eq_zero_iff {P : Measure Ω} (heu : ∀ᵐ ω ∂P, IsEUFunction (U ω))
    (hf : FiniteRealizations P U) {B : Finset (Lottery Z)} {p q : Lottery Z} (hq : q ∈ B)
    (hqp : q ≠ p) :
    P (bestEvent U B p) = 0 ↔ ∀ n ∈ bestStates B p, P (classEvent U n) = 0 := by
  rw [← measure_states_eq_zero_iff hf]
  refine Eq.congr_left (measure_congr ?_)
  filter_upwards [ae_eq_EU heu] with ω h1
  refine propext ?_
  constructor
  · intro h2
    have h3 := spread_pos_of_best h1 hq hqp h2
    exact ⟨h3, (mem_bestEvent_iff h1 h3 B p).1 h2⟩
  · exact fun h2 => (mem_bestEvent_iff h1 h2.1 B p).2 h2.2

open Classical in
/-- The agent strictly prefers `A ∪ {p}` to `A` iff there is a normalized utility with positive
subjective probability for which `p` is better than all elements of `A`. -/
theorem DLRRep.strict_insert_iff (h : DLRRep P₁ U R) (hf : FiniteRealizations P₁ U)
    {A : Finset (Lottery Z)} (hA : A.Nonempty) {p : Lottery Z} (hp : p ∉ A) :
    StrictPart R (finLM (insert p A) (Finset.insert_nonempty p A)) (finLM A hA) ↔
      ∃ n ∈ bestStates (insert p A) p, P₁ (classEvent U n) ≠ 0 := by
  have h1 := h.integrable (finLM A hA)
  have h2 := h.integrable (finLM (insert p A) (Finset.insert_nonempty p A))
  have h3 : ∀ u : Z → ℝ, menuMax (EU u) (finLM A hA) ≤
      menuMax (EU u) (finLM (insert p A) (Finset.insert_nonempty p A)) := fun u =>
    menuMax_mono u fun q hq => Finset.mem_insert_of_mem hq
  have hmono := h.value_mono h3
  have hle : ∀ᵐ ω ∂P₁, menuMax (U ω) (finLM A hA) ≤
      menuMax (U ω) (finLM (insert p A) (Finset.insert_nonempty p A)) := by
    filter_upwards [ae_eq_EU h.eu] with ω h4
    rw [h4]
    exact h3 _
  obtain ⟨q, hq⟩ := hA
  rw [h.strict_iff, hmono.lt_iff_ne, Ne, integral_eq_iff_of_ae_le h1 h2 hle]
  have h5 := measure_best_eq_zero_iff (B := insert p A) (p := p) h.eu hf
    (Finset.mem_insert_of_mem hq) fun h => hp (h ▸ hq)
  have h6 : (∃ n ∈ bestStates (insert p A) p, P₁ (classEvent U n) ≠ 0) ↔
      ¬ ∀ n ∈ bestStates (insert p A) p, P₁ (classEvent U n) = 0 := by
    push Not
    rfl
  rw [h6, ← h5, measure_eq_zero_iff_ae_notMem]
  refine not_congr (Filter.eventually_congr ?_)
  filter_upwards [ae_eq_EU h.eu] with ω h4
  have h7 : ω ∈ bestEvent U (insert p A) p ↔ menuMax (U ω) (finLM A ⟨q, hq⟩) < U ω p := by
    rw [h4]
    obtain ⟨r, hr, hr'⟩ := exists_menuMax (bernoulliOf U ω) (finLM A ⟨q, hq⟩)
    rw [← hr', ← h4]
    constructor
    · exact fun h8 => h8 r (Finset.mem_insert_of_mem hr) fun h => hp (h ▸ hr)
    · intro h8 s hs hsp
      refine lt_of_le_of_lt ?_ h8
      rw [h4, hr']
      exact le_menuMax _ ((Finset.mem_insert.1 hs).resolve_left hsp)
  rw [h7, not_lt]
  constructor
  · intro h8
    rw [h8, h4]
    exact le_menuMax _ (Finset.mem_insert_self p A)
  · intro h8
    refine le_antisymm (by rw [h4]; exact h3 _) ?_
    rw [h4] at h8 ⊢
    refine menuMax_le_iff.2 fun r hr => ?_
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact h8
    · exact le_menuMax _ hr

omit [Fintype Z] [Nonempty Z] in
/-- In a menu without ties, the choice frequency is the probability of being the unique best
element. -/
theorem REUTieRep.prob_of_uniqueBest (h : REUTieRep P₂ U ρ) {B : Finset (Lottery Z)}
    (hB : UniqueBest P₂ U B) {p : Lottery Z} (hp : p ∈ B) :
    ρ.P B p = P₂.real (bestEvent U B p) := by
  have := h.isProb
  refine le_antisymm ((h.upper B p hp).trans (le_of_eq (measureReal_congr ?_))) (h.lower B p hp)
  filter_upwards [hB] with ω ⟨q, hq, h1⟩
  refine propext ⟨fun h2 => ?_, fun h2 r hr => ?_⟩
  · by_cases hqp : p = q
    · rw [hqp]
      exact h1
    · exact absurd (h1 p hp hqp) (not_lt.2 (h2 q hq))
  · by_cases hrp : r = p
    · rw [hrp]
    · exact (h2 r hr hrp).le

/-- In a menu without ties an alternative is chosen with positive probability iff it is the unique
best element for some normalized utility with positive probability. -/
theorem REUTieRep.prob_pos_iff (h : REUTieRep P₂ U ρ) (hf : FiniteRealizations P₂ U)
    {B : Finset (Lottery Z)} (hB : WithoutTies ρ B) {p q : Lottery Z} (hp : p ∈ B) (hq : q ∈ B)
    (hqp : q ≠ p) : 0 < ρ.P B p ↔ ∃ n ∈ bestStates B p, P₂ (classEvent U n) ≠ 0 := by
  have := h.isProb
  rw [h.prob_of_uniqueBest ((withoutTies_iff h hf B).1 hB) hp, measureReal_def,
    ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _), pos_iff_ne_zero, Ne,
    measure_best_eq_zero_iff h.eu hf hq hqp]
  push Not
  rfl

/-- Two different normalized utilities exist as soon as there is one. -/
theorem exists_ne_normalState {n : Z → ℝ} (hn : n ∈ normalStates Z) :
    ∃ m ∈ normalStates Z, m ≠ n := by
  have h1 : 0 < spread n := (spread_of_mem hn).symm ▸ one_pos
  obtain ⟨x, y, hxy⟩ := spread_pos_iff.1 h1
  have h2 : 0 < spread fun z => -n z := spread_pos_iff.2 ⟨x, y, fun h => hxy (neg_injective h)⟩
  refine ⟨normalState fun z => -n z, normalState_mem h2, fun h => hxy ?_⟩
  have h3 := eq_normalState fun z => -n z
  rw [h] at h3
  have h4 := congrFun h3 x
  have h5 := congrFun h3 y
  have h6 : (n x - n y) * (1 + spread fun z => -n z) = 0 := by linear_combination -h4 + h5
  rcases mul_eq_zero.1 h6 with h7 | h7
  · linarith
  · linarith

open Classical in
/-- **Separating menus for Sophistication**: for every normalized utility `n` there are a nonempty
menu `A` and a lottery `p ∉ A` such that `A ∪ {p}` is without ties and `n` is the only one among
the normalized utilities with positive probability, under `P₁` or `P₂`, for which `p` is the unique
best element. -/
theorem AhnSarverRep.exists_menu (h : AhnSarverRep P₁ P₂ U R ρ) {n : Z → ℝ}
    (hn : n ∈ normalStates Z) : ∃ (A : Finset (Lottery Z)) (_ : A.Nonempty) (p : Lottery Z),
      p ∉ A ∧ WithoutTies ρ (insert p A) ∧ n ∈ bestStates (insert p A) p ∧
        ∀ m ∈ bestStates (insert p A) p, (classEvent U m).Nonempty → m = n := by
  obtain ⟨m, hm, hmn⟩ := exists_ne_normalState hn
  have hf : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  let W : Set (Z → ℝ) := insert n (insert m
    ((fun V => normalState fun z => V (pointMass z)) '' Set.range U ∩ normalStates Z))
  have hW : W.Finite := (((h.finite.image _).inter_of_left _).insert m).insert n
  have hWU : ∀ k, (classEvent U k).Nonempty → k ∈ W := by
    rintro k ⟨ω, hω⟩
    exact Or.inr (Or.inr ⟨⟨U ω, ⟨ω, rfl⟩, hω.2⟩, mem_normalStates_of_mem_classEvent hω⟩)
  obtain ⟨p, hp⟩ := exists_separating hW
    (Set.insert_subset hn (Set.insert_subset hm Set.inter_subset_right))
  have := hW.fintype
  let i : W := ⟨n, Or.inl rfl⟩
  have hinj : ∀ j : W, p j = p i → j = i := by
    intro j hj
    by_contra hne
    have h1 := hp i j hne
    rw [hj] at h1
    exact lt_irrefl _ h1
  let A : Finset (Lottery Z) := (Finset.univ.erase i).image p
  have hB : ∀ q, q ∈ insert (p i) A ↔ ∃ j, p j = q := by
    intro q
    simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · exact Or.inr ⟨j, hj, rfl⟩
  have hbest : ∀ j : W, j.1 ∈ bestStates (insert (p i) A) (p j) := by
    intro j q hq hqj
    obtain ⟨k, rfl⟩ := (hB q).1 hq
    exact hp j k fun e => hqj (by rw [e])
  refine ⟨A, ⟨p ⟨m, Or.inr (Or.inl rfl)⟩, Finset.mem_image_of_mem p (Finset.mem_erase.2
    ⟨fun e => hmn (congrArg Subtype.val e), Finset.mem_univ _⟩)⟩, p i, ?_, ?_, hbest i, ?_⟩
  · intro h1
    obtain ⟨j, hj, h2⟩ := Finset.mem_image.1 h1
    exact (Finset.mem_erase.1 hj).1 (hinj j h2)
  · rw [withoutTies_iff h.reu hf, uniqueBest_iff h.reu hf]
    intro k hk
    exact ⟨p ⟨k, hWU k (nonempty_of_measure_ne_zero hk)⟩, (hB _).2 ⟨_, rfl⟩, hbest ⟨k, _⟩⟩
  · intro k hk hk'
    by_contra hne
    let j : W := ⟨k, hWU k hk'⟩
    have hji : j ≠ i := fun e => hne (congrArg Subtype.val e)
    exact lt_asymm (hp j i hji.symm) (hk (p j) ((hB _).2 ⟨j, rfl⟩) fun e => hji (hinj j e))

/-! ### One-directional Sophistication -/

/-- **Unforeseen contingencies** (Strzalecki, p. 118): the direction
`A ∪ {p} ≻ A ⟹ ρ(p, A ∪ {p}) > 0` of Sophistication holds iff every nontrivial preference that the
agent considers possible does occur. The converse inclusion can fail: there may be preferences that
the agent does not foresee. -/
theorem claim_8_3_unforeseen (h : AhnSarverRep P₁ P₂ U R ρ) :
    SophisticationOnlyIf R ρ ↔
      ∀ n, P₁ (classEvent U n) ≠ 0 → P₂ (classEvent U n) ≠ 0 := by
  have hf₁ : FiniteRealizations P₁ U := finiteRealizations_of_range h.finite
  have hf₂ : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  classical
  constructor
  · intro h1 n hn
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hn
    obtain ⟨A, hA, p, hp, hB, h2, h3⟩ :=
      h.exists_menu (mem_normalStates_of_mem_classEvent hω)
    have h4 := h1 A hA p hp hB ((h.dlr.strict_insert_iff hf₁ hA hp).2 ⟨n, h2, hn⟩)
    obtain ⟨q, hq⟩ := hA
    obtain ⟨m, hm, h5⟩ := (h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).1 h4
    rwa [← h3 m hm (nonempty_of_measure_ne_zero h5)]
  · intro h1 A hA p hp hB h2
    obtain ⟨n, hn, h3⟩ := (h.dlr.strict_insert_iff hf₁ hA hp).1 h2
    obtain ⟨q, hq⟩ := hA
    exact (h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).2 ⟨n, hn, h1 n h3⟩

/-- **Unused options** (Strzalecki, p. 118): the direction `ρ(p, A ∪ {p}) > 0 ⟹ A ∪ {p} ≻ A` of
Sophistication holds iff the agent considers every nontrivial preference possible that does occur.
The converse inclusion can fail: the agent may imagine preferences that never occur. -/
theorem claim_8_3_unused (h : AhnSarverRep P₁ P₂ U R ρ) :
    SophisticationIf R ρ ↔
      ∀ n, P₂ (classEvent U n) ≠ 0 → P₁ (classEvent U n) ≠ 0 := by
  have hf₁ : FiniteRealizations P₁ U := finiteRealizations_of_range h.finite
  have hf₂ : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  classical
  constructor
  · intro h1 n hn
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hn
    obtain ⟨A, hA, p, hp, hB, h2, h3⟩ :=
      h.exists_menu (mem_normalStates_of_mem_classEvent hω)
    obtain ⟨q, hq⟩ := id hA
    have h4 := h1 A hA p hp hB ((h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).2 ⟨n, h2, hn⟩)
    obtain ⟨m, hm, h5⟩ := (h.dlr.strict_insert_iff hf₁ hA hp).1 h4
    rwa [← h3 m hm (nonempty_of_measure_ne_zero h5)]
  · intro h1 A hA p hp hB h2
    obtain ⟨q, hq⟩ := id hA
    obtain ⟨n, hn, h3⟩ := (h.reu.prob_pos_iff hf₂ hB (Finset.mem_insert_self p A)
      (Finset.mem_insert_of_mem hq) fun e => hp (e ▸ hq)).1 h2
    exact (h.dlr.strict_insert_iff hf₁ hA hp).2 ⟨n, hn, h1 n h3⟩

/-- Sophistication holds iff the agent considers exactly those nontrivial preferences possible that
do occur. -/
theorem sophistication_iff (h : AhnSarverRep P₁ P₂ U R ρ) :
    Sophistication R ρ ↔ ∀ n, P₁ (classEvent U n) ≠ 0 ↔ P₂ (classEvent U n) ≠ 0 := by
  constructor
  · exact fun h1 n => ⟨(claim_8_3_unforeseen h).1
      (fun A hA p hp hB => (h1 A hA p hp hB).1) n, (claim_8_3_unused h).1
        (fun A hA p hp hB => (h1 A hA p hp hB).2) n⟩
  · exact fun h1 A hA p hp hB => ⟨(claim_8_3_unforeseen h).2 (fun n => (h1 n).1) A hA p hp hB,
      (claim_8_3_unused h).2 (fun n => (h1 n).2) A hA p hp hB⟩

/-! ### Theorem 8.15 -/

/-- Rational expectations in a representation: the normalized utilities have the same probability
under both measures. -/
theorem classProb_of_map_eq (hU : Measurable U) (h : P₁.map U = P₂.map U) (n : Z → ℝ) :
    P₁ (classEvent U n) = P₂ (classEvent U n) := by
  have h1 : MeasurableSet (classEvent (id : (Lottery Z → ℝ) → Lottery Z → ℝ) n) :=
    measurableSet_classEvent measurable_id n
  have h2 : classEvent U n = U ⁻¹' classEvent id n := rfl
  rw [h2, ← Measure.map_apply hU h1, ← Measure.map_apply hU h1, h]

/-- A function of a measurable map with finitely many values is measurable. -/
theorem measurable_comp_of_finite {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f)
    (h : (Set.range f).Finite) (g : β → γ) : Measurable fun a => g (f a) := by
  intro S _
  have h1 : (fun a => g (f a)) ⁻¹' S = ⋃ b ∈ Set.range f ∩ g ⁻¹' S, f ⁻¹' {b} := by
    ext a
    simp
  rw [h1]
  exact (h.inter_of_left _).measurableSet_biUnion fun b _ => hf (measurableSet_singleton b)

/-- The utility with a new scale `a n` that depends on the normalized utility `n`. -/
noncomputable def rescaledUtility (a : (Z → ℝ) → ℝ) (U : Ω → Lottery Z → ℝ) :
    Ω → Lottery Z → ℝ := fun ω => EU fun z =>
  a (normalState (bernoulliOf U ω)) * normalState (bernoulliOf U ω) z + 0

omit [MeasurableSpace Ω] in
theorem finite_range_normal (h : (Set.range U).Finite) :
    (Set.range fun ω => normalState (bernoulliOf U ω)).Finite := by
  refine (h.image fun V => normalState fun z => V (pointMass z)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨U ω, ⟨ω, rfl⟩, rfl⟩

omit [MeasurableSpace Ω] in
theorem finite_range_rescaled (h : (Set.range U).Finite) (a : (Z → ℝ) → ℝ) :
    (Set.range (rescaledUtility a U)).Finite := by
  refine ((finite_range_normal h).image fun n => EU fun z => a n * n z + 0).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨_, ⟨ω, rfl⟩, rfl⟩

/-- Positive rescaling does not change the choices. -/
theorem REUTieRep.rescaled (h : REUTieRep P₂ U ρ) (hf : (Set.range U).Finite)
    {a : (Z → ℝ) → ℝ} (ha : ∀ n, 0 < a n) : REUTieRep P₂ (rescaledUtility a U) ρ := by
  have hcmp : ∀ᵐ ω ∂P₂, ∀ p q, rescaledUtility a U ω p < rescaledUtility a U ω q ↔
      U ω p < U ω q := by
    filter_upwards [ae_eq_EU h.eu, ae_spread_pos h.eu h.nonconst] with ω h1 h2 p q
    conv_rhs => rw [h1, EU_lt_iff_normal h2]
    rw [rescaledUtility, EU_affine, EU_affine, add_lt_add_iff_right, mul_lt_mul_iff_right₀ (ha _)]
  refine ⟨h.isProb, measurable_comp_of_finite (measurable_normal_bernoulli h.measurable)
    (finite_range_normal hf) fun n => EU fun z => a n * n z + 0,
    Filter.Eventually.of_forall fun ω => ⟨_, rfl⟩, ?_, fun A p hp => ?_, fun A p hp => ?_⟩
  · filter_upwards [hcmp, h.nonconst] with ω h1 ⟨p, q, h2⟩
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact ⟨p, q, ((h1 p q).2 h3).ne⟩
    · exact ⟨p, q, ((h1 q p).2 h3).ne'⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) (h.lower A p hp)
    filter_upwards [hcmp] with ω h1
    exact propext (forall₃_congr fun q _ _ => h1 q p)
  · refine (h.upper A p hp).trans (le_of_eq (measureReal_congr ?_))
    filter_upwards [hcmp] with ω h1
    exact propext (forall₂_congr fun q _ => not_lt.symm.trans ((not_congr (h1 p q).symm).trans
      not_lt))

theorem setIntegral_spread_pos (h : DLRRep P₁ U R) {n : Z → ℝ} (hn : P₁ (classEvent U n) ≠ 0) :
    0 < ∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P₁ := by
  have hm := measurableSet_classEvent h.measurable n
  refine lt_of_le_of_ne (integral_nonneg fun ω => spread_nonneg _) fun h0 => hn ?_
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω =>
    spread_nonneg (bernoulliOf U ω)) h.integrable_spread.integrableOn).1 h0.symm
  rw [Filter.EventuallyEq, ae_restrict_iff' hm] at h1
  refine measure_eq_zero_iff_ae_notMem.2 (h1.mono fun ω h2 h3 => ?_)
  exact h3.1.ne' (h2 h3)

open Classical in
/-- The scale that makes the belief correct: the expected scale of the utility under the belief, on
the event that the normalized utility is `n`, divided by the true probability of this event. -/
noncomputable def matchedScale (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ) (n : Z → ℝ) : ℝ :=
  if P₂ (classEvent U n) = 0 then 1
  else (∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P₁) / P₂.real (classEvent U n)

/-- The utility with the scale that makes the belief correct. -/
noncomputable def matchedUtility (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ) :
    Ω → Lottery Z → ℝ := rescaledUtility (matchedScale P₁ P₂ U) U

theorem matchedScale_pos (h : AhnSarverRep P₁ P₂ U R ρ) {n : Z → ℝ}
    (hn : P₂ (classEvent U n) ≠ 0 → P₁ (classEvent U n) ≠ 0) : 0 < matchedScale P₁ P₂ U n := by
  have := h.reu.isProb
  rw [matchedScale]
  split_ifs with h0
  · exact one_pos
  · exact div_pos (setIntegral_spread_pos h.dlr (hn h0))
      (ENNReal.toReal_pos h0 (measure_ne_top _ _))

/-- **The key step of Theorem 8.15**: if the agent considers exactly those nontrivial preferences
possible that do occur, then `matchedUtility` represents the pair with correct beliefs. -/
theorem AhnSarverRep.matched (h : AhnSarverRep P₁ P₂ U R ρ)
    (hs : ∀ n, P₁ (classEvent U n) ≠ 0 ↔ P₂ (classEvent U n) ≠ 0) :
    AhnSarverRep P₂ P₂ (matchedUtility P₁ P₂ U) R ρ := by
  have hP₂ := h.reu.isProb
  have hU := h.dlr.measurable
  have hpos : ∀ n, 0 < matchedScale P₁ P₂ U n := fun n => matchedScale_pos h (hs n).2
  have hfin := finite_range_normal h.finite
  have h' := h.reu.rescaled h.finite hpos
  -- the value of a menu under both representations
  let W : Finset (Z → ℝ) := hfin.toFinset
  have hW : ∀ ω, normalState (bernoulliOf U ω) ∈ W := fun ω => hfin.mem_toFinset.2 ⟨ω, rfl⟩
  have h0 : ∀ᵐ ω ∂P₂, spread (bernoulliOf U ω) = 0 → (1 : ℝ) = 0 := by
    filter_upwards [ae_spread_pos h.reu.eu h.reu.nonconst] with ω h1 h2
    exact absurd h2 h1.ne'
  have hval : ∀ A ω, menuMax (matchedUtility P₁ P₂ U ω) A = 1 * (fun n =>
      matchedScale P₁ P₂ U n * menuMax (EU n) A) (normalState (bernoulliOf U ω)) := by
    intro A ω
    rw [one_mul, matchedUtility, rescaledUtility, menuMax_affine _ (hpos _).le, add_zero]
  have hint : ∀ A : LotteryMenu Z,
      Integrable (fun ω => menuMax (matchedUtility P₁ P₂ U ω) A) P₂ := fun A => by
    simp only [hval]
    exact integrable_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      (integrable_const 1) h0 fun n => matchedScale P₁ P₂ U n * menuMax (EU n) A
  have hV : ∀ A : LotteryMenu Z, ∫ ω, menuMax (matchedUtility P₁ P₂ U ω) A ∂P₂ =
      ∫ ω, menuMax (U ω) A ∂P₁ - ∫ ω, EU (bernoulliOf U ω) (uniformLottery Z) ∂P₁ := by
    intro A
    have h1 : ∫ ω, menuMax (U ω) A ∂P₁ = ∫ ω, (spread (bernoulliOf U ω) *
        (fun n => menuMax (EU n) A) (normalState (bernoulliOf U ω)) +
          EU (bernoulliOf U ω) (uniformLottery Z)) ∂P₁ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_EU h.dlr.eu] with ω h1
      conv_lhs => rw [h1]
      exact menuMax_decomp _ A
    have h2 := integrable_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      h.dlr.integrable_spread (Filter.Eventually.of_forall fun _ h => h) fun n => menuMax (EU n) A
    have h3 := integral_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      h.dlr.integrable_spread (Filter.Eventually.of_forall fun _ h => h) fun n => menuMax (EU n) A
    have h4 := integral_states hU (Filter.Eventually.of_forall fun ω _ => hW ω)
      (integrable_const 1) h0 fun n => matchedScale P₁ P₂ U n * menuMax (EU n) A
    rw [h1, integral_add h2 (h.dlr.integrable_EU _), add_sub_cancel_right, h3]
    simp only [hval]
    rw [h4]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, ← mul_assoc]
    congr 1
    rw [matchedScale]
    split_ifs with h2
    · have h3 : P₁ (classEvent U n) = 0 := by
        by_contra h3
        exact (hs n).1 h3 h2
      rw [measureReal_def, h2, ENNReal.toReal_zero, zero_mul, Measure.restrict_eq_zero.2 h3,
        integral_zero_measure]
    · exact mul_div_cancel₀ _ (ENNReal.toReal_pos h2 (measure_ne_top _ _)).ne'
  refine ⟨⟨hP₂, h'.measurable, h'.eu, hint, fun A B => ?_⟩, h', finite_range_rescaled h.finite _⟩
  rw [hV, hV, h.dlr.represents, sub_le_sub_iff_right]

/-- **Theorem 8.15, necessity** (Strzalecki, p. 118; Ahn and Sarver, 2013): Rational Expectations
implies Sophistication. -/
theorem theorem_8_15_necessity (h : HasRationalExpectations.{u, w} R ρ) : Sophistication R ρ := by
  obtain ⟨Ω, _, P₁, P₂, U, h1, h2⟩ := h
  exact (sophistication_iff h1).2 fun n => by rw [classProb_of_map_eq h1.dlr.measurable h2 n]

/-- **Theorem 8.15** (Strzalecki, p. 118; Ahn and Sarver, 2013): an Ahn-Sarver pair has Rational
Expectations if and only if it satisfies Sophistication. -/
theorem theorem_8_15 (h : IsAhnSarverPair.{u, v} R ρ) :
    HasRationalExpectations.{u, v} R ρ ↔ Sophistication R ρ := by
  refine ⟨theorem_8_15_necessity, fun hs => ?_⟩
  obtain ⟨Ω, _, P₁, P₂, U, h1⟩ := h
  exact ⟨Ω, _, P₂, P₂, _, h1.matched ((sophistication_iff h1).1 hs), rfl⟩

/-! ### Examples -/

omit [Nonempty Z] in
/-- Ahn-Sarver pairs with a finite state space: nonconstant Bernoulli utilities `v s` and arbitrary
probabilities `c₁` and `c₂`. Ties are broken uniformly. -/
theorem exists_ahnSarverRep [Nonempty Z] {S : Type v} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (v : S → Z → ℝ) (hv : ∀ s, ∃ x y, v s x ≠ v s y) {c₁ c₂ : S → ℝ}
    (h₁ : ∀ s, 0 ≤ c₁ s) (h₁' : ∑ s, c₁ s = 1) (h₂ : ∀ s, 0 ≤ c₂ s) (h₂' : ∑ s, c₂ s = 1) :
    ∃ (R : LotteryMenu Z → LotteryMenu Z → Prop) (ρ : SCF (Lottery Z)),
      AhnSarverRep (finMeasure c₁) (finMeasure c₂) (fun s => EU (v s)) R ρ := by
  have := isProbabilityMeasure_finMeasure h₁ h₁'
  have := isProbabilityMeasure_finMeasure h₂ h₂'
  have h3 := dlrRep_finite (finMeasure c₁) v
  obtain ⟨ρ, hρ⟩ := claim_1_6_uniform_well_defined (finMeasure c₂) h3.measurable
  refine ⟨_, ρ, h3, reuTieRep_of_uniform hρ (Filter.Eventually.of_forall fun s => ⟨_, rfl⟩)
    (Filter.Eventually.of_forall fun s => ?_), Set.finite_range _⟩
  obtain ⟨x, y, hxy⟩ := hv s
  exact ⟨pointMass x, pointMass y, by rwa [EU_pointMass, EU_pointMass]⟩

theorem finMeasure_ne_zero_iff {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {c : S → ℝ} (T : Set S) :
    finMeasure c T ≠ 0 ↔ ∃ s ∈ T, 0 < c s := by
  classical
  rw [finMeasure_apply, Ne, Finset.sum_eq_zero_iff]
  push Not
  simp [ENNReal.ofReal_eq_zero]

/-- The utility over two prizes in which prize `s` is the better one. -/
def twoPrizes (s : Bool) : Bool → ℝ := fun z => if z = s then 1 else 0

theorem classEvent_twoPrizes (s : Bool) :
    classEvent (fun s => EU (twoPrizes s)) (normalState (twoPrizes s)) = {s} := by
  have h0 : ∀ s, 0 < spread (twoPrizes s) := fun s =>
    spread_pos_iff.2 ⟨s, !s, by cases s <;> simp [twoPrizes]⟩
  have hb : ∀ s, bernoulliOf (fun s => EU (twoPrizes s)) s = twoPrizes s := fun s => by
    funext z
    exact EU_pointMass _ z
  ext t
  change (0 < spread (bernoulliOf _ t) ∧ normalState (bernoulliOf _ t) = _) ↔ t = s
  rw [hb, and_iff_right (h0 t)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨c, hc, d, h1⟩ := prefOf_eq_iff_affine.1 (prefOf_eq_iff.2 (Or.inr ⟨h0 t, h0 s, h⟩))
  have h2 := h1 true
  have h3 := h1 false
  cases s <;> cases t <;> simp only [twoPrizes] at h2 h3 ⊢ <;> norm_num at h2 h3 <;> linarith

/-- **Theorem 8.15 fails for a given representation** (Strzalecki, pp. 117-118). If Definition 8.13
is read as a property of the representation at hand, Sophistication does not imply Rational
Expectations: with two prizes, the utilities `(1, 0)` and `(0, 1)`, the belief `(1 / 3, 2 / 3)` and
the true probabilities `(1 / 2, 1 / 2)`, Sophistication holds, but the distributions of the utility
are different. The pair has Rational Expectations with another representation. -/
theorem theorem_8_15_printed_false : ∃ (P₁ P₂ : Measure Bool) (U : Bool → Lottery Bool → ℝ)
    (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      AhnSarverRep P₁ P₂ U R ρ ∧ Sophistication R ρ ∧ P₁.map U ≠ P₂.map U ∧
        HasRationalExpectations.{0, 0} R ρ := by
  let c₁ : Bool → ℝ := fun s => if s then 1 / 3 else 2 / 3
  have hc₁ : ∀ s, 0 < c₁ s := fun s => by cases s <;> norm_num [c₁]
  obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes
    (fun s => ⟨s, !s, by cases s <;> simp [twoPrizes]⟩) (c₁ := c₁) (c₂ := fun _ => 1 / 2)
    (fun s => (hc₁ s).le) (by norm_num [c₁]) (fun _ => by norm_num) (by norm_num)
  have hs : Sophistication R ρ := (sophistication_iff h).2 fun n => by
    rw [finMeasure_ne_zero_iff, finMeasure_ne_zero_iff]
    exact exists_congr fun s => and_congr_right fun _ => ⟨fun _ => by norm_num, fun _ => hc₁ s⟩
  refine ⟨_, _, _, R, ρ, h, hs, fun he => ?_, (theorem_8_15 ⟨_, _, _, _, _, h⟩).2 hs⟩
  have h1 := classProb_of_map_eq h.dlr.measurable he (normalState (twoPrizes true))
  rw [classEvent_twoPrizes, finMeasure_singleton, finMeasure_singleton,
    ENNReal.ofReal_eq_ofReal_iff (hc₁ _).le (by norm_num)] at h1
  norm_num [c₁] at h1

/-- **Each direction of Sophistication can fail alone** (Strzalecki, p. 118): an agent who does not
foresee the second utility satisfies only the first direction, and an agent who imagines a second
utility that never occurs satisfies only the second direction. -/
theorem claim_8_3_one_direction :
    (∃ (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      IsAhnSarverPair.{0, 0} R ρ ∧ SophisticationOnlyIf R ρ ∧ ¬ SophisticationIf R ρ) ∧
    ∃ (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      IsAhnSarverPair.{0, 0} R ρ ∧ SophisticationIf R ρ ∧ ¬ SophisticationOnlyIf R ρ := by
  let c : Bool → ℝ := fun s => if s then 1 else 0
  have hc : ∀ s, 0 ≤ c s := fun s => by cases s <;> norm_num [c]
  have hc' : ∑ s, c s = 1 := by norm_num [c]
  have hv : ∀ s : Bool, ∃ x y, twoPrizes s x ≠ twoPrizes s y := fun s =>
    ⟨s, !s, by cases s <;> simp [twoPrizes]⟩
  have hd : ∀ _s : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hno : ¬ finMeasure c (classEvent (fun s => EU (twoPrizes s))
      (normalState (twoPrizes false))) ≠ 0 := by
    rw [classEvent_twoPrizes, finMeasure_ne_zero_iff]
    simp [c]
  have hyes : finMeasure (fun _ : Bool => (1 : ℝ) / 2) (classEvent (fun s => EU (twoPrizes s))
      (normalState (twoPrizes false))) ≠ 0 := by
    rw [classEvent_twoPrizes, finMeasure_ne_zero_iff]
    exact ⟨false, rfl, by norm_num⟩
  constructor
  · obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes hv hc hc' hd (by norm_num)
    refine ⟨R, ρ, ⟨_, _, _, _, _, h⟩, (claim_8_3_unforeseen h).2 fun n hn => ?_, fun h1 =>
      hno ((claim_8_3_unused h).1 h1 _ hyes)⟩
    rw [finMeasure_ne_zero_iff] at hn ⊢
    obtain ⟨s, hs, -⟩ := hn
    exact ⟨s, hs, by norm_num⟩
  · obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes hv hd (by norm_num) hc hc'
    refine ⟨R, ρ, ⟨_, _, _, _, _, h⟩, (claim_8_3_unused h).2 fun n hn => ?_, fun h1 =>
      hno ((claim_8_3_unforeseen h).1 h1 _ hyes)⟩
    rw [finMeasure_ne_zero_iff] at hn ⊢
    obtain ⟨s, hs, -⟩ := hn
    exact ⟨s, hs, by norm_num⟩

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# What is identified by each primitive

Strzalecki, *Stochastic Choice Theory*, Sections 8.2.2 and 8.3 (pp. 116-118).

* `claim_8_2_probability_not_identified`: the preference over menus alone does not identify the
  probabilities; a change of the probabilities can be undone by a change of the scales (p. 116).
* `claim_8_3_scale_state_dependent`: the stochastic choice function alone identifies the utility up
  to a positive scale `α` and a constant `β` that can both depend on the state (p. 118).
* `claim_8_3_scale`: with both primitives and Rational Expectations the probabilities are identified
  and the scale `α` does not depend on the state (p. 118, a result of Ahn and Sarver, 2013). For
  this the states have to be nonredundant: they have positive probability and different preferences.
  The general version is `claim_8_3_expected_scale`: the expected scale of the utility, given the
  preference, is identified up to one factor.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk RandomUtility MeasureTheory CE.Foundations

universe u

variable {Z : Type u} [Fintype Z] {Ω : Type*} [MeasurableSpace Ω] {Ω' : Type*} [MeasurableSpace Ω']
  {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {P' : Measure Ω'} {U' : Ω' → Lottery Z → ℝ}
  {R : LotteryMenu Z → LotteryMenu Z → Prop} {ρ : SCF (Lottery Z)}

/-- **The preference over menus does not identify the probabilities** (Strzalecki, p. 116): with
finitely many states all positive probabilities `c'` are possible, if the utilities are rescaled by
`c s / c' s`. -/
theorem claim_8_2_probability_not_identified {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {c c' : S → ℝ} (v : S → Z → ℝ) (hc : ∀ s, 0 < c s)
    (hc' : ∀ s, 0 < c' s) (h1 : ∑ s, c' s = 1)
    (h : DLRRep (finMeasure c) (fun s => EU (v s)) R) :
    DLRRep (finMeasure c') (fun s => EU fun z => c s / c' s * v s z + 0) R ∧
      ∀ s, prefOf (EU fun z => c s / c' s * v s z + 0) = prefOf (EU (v s)) := by
  have hp := isProbabilityMeasure_finMeasure (fun s => (hc' s).le) h1
  have h2 := dlrRep_finite (finMeasure c') fun s z => c s / c' s * v s z + 0
  refine ⟨⟨hp, h2.measurable, h2.eu, h2.integrable, fun A B => ?_⟩, fun s => ?_⟩
  · have h3 : ∀ A : LotteryMenu Z,
        ∫ s, menuMax (EU fun z => c s / c' s * v s z + 0) A ∂(finMeasure c') =
          ∫ s, menuMax (EU (v s)) A ∂(finMeasure c) := by
      intro A
      rw [integral_finMeasure fun s => (hc' s).le, integral_finMeasure fun s => (hc s).le]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [menuMax_affine _ (div_pos (hc s) (hc' s)).le, add_zero, ← mul_assoc,
        mul_div_cancel₀ _ (hc' s).ne']
    rw [h.represents, h3, h3]
  · funext p q
    refine propext ?_
    change EU _ q ≤ EU _ p ↔ EU _ q ≤ EU _ p
    rw [EU_affine, EU_affine, add_le_add_iff_right,
      mul_le_mul_iff_right₀ (div_pos (hc s) (hc' s))]

omit [Fintype Z] in
/-- **The stochastic choice function does not identify the scale** (Strzalecki, p. 118): the utility
in each state can be multiplied by a positive number and shifted by a constant, both depending on
the state. -/
theorem claim_8_3_scale_state_dependent (h : REUTieRep P U ρ) {α β : Ω → ℝ} (hα : Measurable α)
    (hβ : Measurable β) (h0 : ∀ ω, 0 < α ω) :
    REUTieRep P (fun ω p => α ω * U ω p + β ω) ρ := by
  have hcmp : ∀ ω p q, α ω * U ω p + β ω < α ω * U ω q + β ω ↔ U ω p < U ω q := fun ω p q => by
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ (h0 ω)]
  refine ⟨h.isProb, measurable_pi_iff.2 fun p =>
    (hα.mul (measurable_pi_iff.1 h.measurable p)).add hβ, ?_, ?_, fun A p hp => ?_,
      fun A p hp => ?_⟩
  · filter_upwards [h.eu] with ω ⟨u, hu⟩
    refine ⟨fun z => α ω * u z + β ω, ?_⟩
    funext p
    rw [EU_affine, hu]
  · filter_upwards [h.nonconst] with ω ⟨p, q, hpq⟩
    refine ⟨p, q, fun he => hpq ?_⟩
    exact mul_left_cancel₀ (h0 ω).ne' (add_right_cancel he)
  · refine le_trans (le_of_eq (congrArg P.real ?_)) (h.lower A p hp)
    ext ω
    exact forall₃_congr fun q _ _ => hcmp ω q p
  · refine (h.upper A p hp).trans (le_of_eq (congrArg P.real ?_))
    ext ω
    exact forall₂_congr fun q _ => not_lt.symm.trans ((not_congr (hcmp ω p q).symm).trans not_lt)

variable [Nonempty Z]

/-- The state measure of a single normalized utility is the expected scale on its event. -/
theorem stateMeasure_singleton (h : DLRRep P U R) (n : Z → ℝ) :
    stateMeasure P U {u | u.1 ∈ ({n} : Set (Z → ℝ))} =
      ENNReal.ofReal (∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P) := by
  have hm := measurableSet_classEvent h.measurable n
  have hm' : MeasurableSet {ω | normalState (bernoulliOf U ω) ∈ ({n} : Set (Z → ℝ))} :=
    measurable_normal_bernoulli h.measurable (measurableSet_singleton n)
  rw [stateMeasure_apply h.measurable (measurableSet_singleton n),
    ofReal_integral_eq_lintegral_ofReal h.integrable_spread.integrableOn
      (Filter.Eventually.of_forall fun ω => spread_nonneg _),
    ← lintegral_indicator hm', ← lintegral_indicator hm]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : normalState (bernoulliOf U ω) = n
  · have h3 : ω ∈ {ω | normalState (bernoulliOf U ω) ∈ ({n} : Set (Z → ℝ))} := h1
    rw [Set.indicator_of_mem h3]
    rcases (spread_nonneg (bernoulliOf U ω)).eq_or_lt with h2 | h2
    · rw [Set.indicator_of_notMem fun h' => h'.1.ne h2, ← h2, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_mem (show ω ∈ classEvent U n from ⟨h2, h1⟩)]
  · have h3 : ω ∉ {ω | normalState (bernoulliOf U ω) ∈ ({n} : Set (Z → ℝ))} := h1
    rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h' => h1 h'.2]

/-- **Identification with both primitives, general version** (Strzalecki, p. 118): for two
representations with Rational Expectations of the same pair, the probabilities of the nontrivial
preferences coincide, and there is one factor `a > 0`, the same for all preferences, that relates
the expected scales of the utility on the events with a given preference. -/
theorem claim_8_3_expected_scale (h : AhnSarverRep P P U R ρ) (h' : AhnSarverRep P' P' U' R ρ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, P'.real (classEvent U' n) = P.real (classEvent U n) ∧
      ∫ ω in classEvent U' n, spread (bernoulliOf U' ω) ∂P' =
        a * ∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P := by
  obtain ⟨a, ha, he⟩ := theorem_8_11_measure h.dlr h'.dlr
  refine ⟨a, ha, fun n => ⟨h'.reu.classProb_eq (finiteRealizations_of_range h'.finite) h.reu
    (finiteRealizations_of_range h.finite) n, ?_⟩⟩
  have h1 := stateMeasure_singleton h'.dlr n
  rw [he, Measure.smul_apply, stateMeasure_singleton h.dlr n, smul_eq_mul,
    ← ENNReal.ofReal_mul ha.le, ENNReal.ofReal_eq_ofReal_iff (mul_nonneg ha.le
      (integral_nonneg fun ω => spread_nonneg _)) (integral_nonneg fun ω => spread_nonneg _)] at h1
  exact h1.symm

/-- The states of a representation are **nonredundant**: every state has positive probability, and
different states have different preferences. -/
def Nonredundant (P : Measure Ω) (U : Ω → Lottery Z → ℝ) : Prop :=
  (∀ ω, P {ω} ≠ 0) ∧ Function.Injective fun ω => prefOf (U ω)

omit [Fintype Z] [Nonempty Z] in
theorem forall_of_ae_of_singleton {p : Ω → Prop} (h : ∀ ω, P {ω} ≠ 0) (hp : ∀ᵐ ω ∂P, p ω) (ω : Ω) :
    p ω := by
  by_contra hne
  exact h ω (measure_mono_null (Set.singleton_subset_iff.2 hne) hp)

theorem Nonredundant.classEvent_eq (hn : Nonredundant P U) (h : REUTieRep P U ρ) (ω : Ω) :
    ω ∈ classEvent U (normalState (bernoulliOf U ω)) ∧
      classEvent U (normalState (bernoulliOf U ω)) = {ω} := by
  have h1 := forall_of_ae_of_singleton hn.1 (ae_spread_pos h.eu h.nonconst)
  have h2 := forall_of_ae_of_singleton hn.1 (ae_eq_EU h.eu)
  refine ⟨⟨h1 ω, rfl⟩, ?_⟩
  ext ω'
  refine ⟨fun h3 => hn.2 ?_, fun h3 => ?_⟩
  · change prefOf (U ω') = prefOf (U ω)
    rw [h2 ω', h2 ω]
    exact prefOf_eq_iff.2 (Or.inr ⟨h1 ω', h1 ω, h3.2⟩)
  · rw [Set.mem_singleton_iff.1 h3]
    exact ⟨h1 ω, rfl⟩

/-- **With both primitives the scale is state-independent** (Strzalecki, p. 118; Ahn and Sarver,
2013). Let `(P, U)` and `(P', U')` be nonredundant representations with Rational Expectations of the
same pair `(R, ρ)`. Then there is a bijection between the states that preserves the preference and
the probability, and there is one number `α > 0` such that in all matched states
`U' = α U + β`, where only the constant `β` can depend on the state. -/
theorem claim_8_3_scale (h : AhnSarverRep P P U R ρ) (h' : AhnSarverRep P' P' U' R ρ)
    (hn : Nonredundant P U) (hn' : Nonredundant P' U') :
    ∃ (e : Ω ≃ Ω') (α : ℝ) (β : Ω → ℝ), 0 < α ∧ ∀ ω, prefOf (U' (e ω)) = prefOf (U ω) ∧
      P' {e ω} = P {ω} ∧ ∀ p, U' (e ω) p = α * U ω p + β ω := by
  have hP := h.reu.isProb
  have hP' := h'.reu.isProb
  obtain ⟨a, ha, hE⟩ := claim_8_3_expected_scale h h'
  have s1 := forall_of_ae_of_singleton hn.1 (ae_spread_pos h.reu.eu h.reu.nonconst)
  have s2 := forall_of_ae_of_singleton hn.1 (ae_eq_EU h.reu.eu)
  have s1' := forall_of_ae_of_singleton hn'.1 (ae_spread_pos h'.reu.eu h'.reu.nonconst)
  have s2' := forall_of_ae_of_singleton hn'.1 (ae_eq_EU h'.reu.eu)
  have hex : ∀ ω, ∃ ω', normalState (bernoulliOf U' ω') = normalState (bernoulliOf U ω) := by
    intro ω
    have h1 := (hE (normalState (bernoulliOf U ω))).1
    rw [(hn.classEvent_eq h.reu ω).2] at h1
    have h2 : P'.real (classEvent U' (normalState (bernoulliOf U ω))) ≠ 0 := by
      rw [h1]
      exact (ENNReal.toReal_pos (hn.1 ω) (measure_ne_top _ _)).ne'
    obtain ⟨ω', h3⟩ := nonempty_of_measure_ne_zero fun h0 => h2 (by
      rw [measureReal_def, h0, ENNReal.toReal_zero])
    exact ⟨ω', h3.2⟩
  have hex' : ∀ ω', ∃ ω, normalState (bernoulliOf U ω) = normalState (bernoulliOf U' ω') := by
    intro ω
    have h1 := (hE (normalState (bernoulliOf U' ω))).1
    rw [(hn'.classEvent_eq h'.reu ω).2] at h1
    have h2 : P.real (classEvent U (normalState (bernoulliOf U' ω))) ≠ 0 := by
      rw [← h1]
      exact (ENNReal.toReal_pos (hn'.1 ω) (measure_ne_top _ _)).ne'
    obtain ⟨ω', h3⟩ := nonempty_of_measure_ne_zero fun h0 => h2 (by
      rw [measureReal_def, h0, ENNReal.toReal_zero])
    exact ⟨ω', h3.2⟩
  have hinj : ∀ {ω₁ ω₂}, normalState (bernoulliOf U ω₁) = normalState (bernoulliOf U ω₂) →
      ω₁ = ω₂ := by
    intro ω₁ ω₂ h1
    have h2 := (hn.classEvent_eq h.reu ω₁).1
    rw [h1, (hn.classEvent_eq h.reu ω₂).2] at h2
    exact h2
  have hinj' : ∀ {ω₁ ω₂}, normalState (bernoulliOf U' ω₁) = normalState (bernoulliOf U' ω₂) →
      ω₁ = ω₂ := by
    intro ω₁ ω₂ h1
    have h2 := (hn'.classEvent_eq h'.reu ω₁).1
    rw [h1, (hn'.classEvent_eq h'.reu ω₂).2] at h2
    exact h2
  choose f hf using hex
  choose g hg using hex'
  let e : Ω ≃ Ω' := ⟨f, g, fun ω => hinj ((hg _).trans (hf ω)),
    fun ω => hinj' ((hf _).trans (hg ω))⟩
  refine ⟨e, a, fun ω => EU (bernoulliOf U' (f ω)) (uniformLottery Z) -
    a * EU (bernoulliOf U ω) (uniformLottery Z), ha, fun ω => ?_⟩
  obtain ⟨h1, h2⟩ := hE (normalState (bernoulliOf U ω))
  have h3 := (hn'.classEvent_eq h'.reu (f ω)).2
  have h4 := (hn.classEvent_eq h.reu ω).2
  have m3 := measurableSet_classEvent h'.dlr.measurable (normalState (bernoulliOf U' (f ω)))
  have m4 := measurableSet_classEvent h.dlr.measurable (normalState (bernoulliOf U ω))
  rw [hf ω] at h3 m3
  rw [h3] at m3 h1 h2
  rw [h4] at m4 h1 h2
  have h5 : P'.real {f ω} * spread (bernoulliOf U' (f ω)) =
      a * (P.real {ω} * spread (bernoulliOf U ω)) := by
    rw [setIntegral_congr_fun (g := fun _ => spread (bernoulliOf U' (f ω))) m3 fun x hx => by
      rw [Set.mem_singleton_iff.1 hx], setIntegral_congr_fun
        (g := fun _ => spread (bernoulliOf U ω)) m4 fun x hx => by
          rw [Set.mem_singleton_iff.1 hx], setIntegral_const, setIntegral_const] at h2
    exact h2
  have h6 : 0 < P.real {ω} := ENNReal.toReal_pos (hn.1 ω) (measure_ne_top _ _)
  have h7 : spread (bernoulliOf U' (f ω)) = a * spread (bernoulliOf U ω) := by
    rw [h1] at h5
    refine mul_left_cancel₀ h6.ne' ?_
    rw [h5]
    ring
  refine ⟨?_, (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1,
    fun p => ?_⟩
  · change prefOf (U' (f ω)) = prefOf (U ω)
    rw [s2, s2']
    exact prefOf_eq_iff.2 (Or.inr ⟨s1' _, s1 _, hf ω⟩)
  · change U' (f ω) p = _
    rw [s2 ω, s2' (f ω), EU_decomp (bernoulliOf U' (f ω)) p, EU_decomp (bernoulliOf U ω) p,
      hf ω, h7]
    ring

/-- A nonredundant representation with Rational Expectations: two prizes and two equally likely
states with opposite preferences. -/
theorem nonredundant_instance : ∃ (P : Measure Bool) (U : Bool → Lottery Bool → ℝ)
    (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      AhnSarverRep P P U R ρ ∧ Nonredundant P U := by
  have hd : ∀ _s : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes
    (fun s => ⟨s, !s, by cases s <;> simp [twoPrizes]⟩) hd (by norm_num) hd (by norm_num)
  refine ⟨_, _, R, ρ, h, fun s => ?_, fun s t hst => ?_⟩
  · rw [finMeasure_singleton]
    simp
  · have h1 : prefOf (EU (twoPrizes t)) (pointMass s) (pointMass t) := by
      rw [← show prefOf (EU (twoPrizes s)) = prefOf (EU (twoPrizes t)) from hst]
      simp only [prefOf, EU_pointMass, twoPrizes, ↓reduceIte]
      split_ifs <;> norm_num
    by_contra hne
    simp only [prefOf, EU_pointMass, twoPrizes, ↓reduceIte, ite_eq_right hne] at h1
    norm_num at h1

end Strzalecki.MenusExpectations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Preferences over lotteries only: the theorem of Strack and Taubinsky

Strzalecki, *Stochastic Choice Theory*, pp. 118-119. The first primitive is now only an expected
utility preference `R` over lotteries, that is, over singleton menus, and the second one is a
stochastic choice function `ρ` with a random expected utility representation with finitely many
realizations (with ties, see `REUTieRep`).

* `PreferenceReversal` is Definition 8.16; the preferences of period 2 are those that are realized
  with positive probability in the representation of `ρ` (`relevantPrefs`; they do not depend on
  the representation).
* `HasSingletonExpectations` is Rational Expectations (Definition 8.13) for preferences over
  lotteries: in some representation the preference `R` maximizes the expectation of the period 2
  utility under the true distribution.
* `theorem_8_17`: Rational Expectations holds iff there are no preference reversals. The proof uses
  Stiemke's theorem of the alternative.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk RandomUtility MeasureTheory

universe u v w

variable {Z : Type u} [Fintype Z] {Ω : Type v} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω}
  {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {R : Lottery Z → Lottery Z → Prop} {ρ : SCF (Lottery Z)}

variable (P₁ P₂ U R ρ) in
/-- The counterpart of `AhnSarverRep` for preferences over lotteries (Strzalecki, p. 118): the
preference `R` maximizes the expectation of `U` under the belief `P₁`, and `U` is a random expected
utility representation of `ρ` under `P₂`, with finitely many realizations. -/
structure SingletonRep : Prop where
  isProb : IsProbabilityMeasure P₁
  integrable : ∀ p, Integrable (fun ω => U ω p) P₁
  represents : ∀ p q, R p q ↔ ∫ ω, U ω q ∂P₁ ≤ ∫ ω, U ω p ∂P₁
  reu : REUTieRep P₂ U ρ
  finite : (Set.range U).Finite

/-- **Rational Expectations for preferences over lotteries** (Strzalecki, pp. 118-119): in some
representation the distribution of the utility is the same under the belief and under the data
generating process. -/
def HasSingletonExpectations (R : Lottery Z → Lottery Z → Prop) (ρ : SCF (Lottery Z)) : Prop :=
  ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P₁ P₂ : Measure Ω) (U : Ω → Lottery Z → ℝ),
    SingletonRep P₁ P₂ U R ρ ∧ P₁.map U = P₂.map U

/-- **Definition 8.16** (Strzalecki, p. 119): there is a **preference reversal** between the
preference `R` and the set `S` of preferences of period 2 if `p ≽ q` in period 1 and `q ≽ p` for
all preferences in `S`, with at least one of these preferences strict. -/
def PreferenceReversal (R : Lottery Z → Lottery Z → Prop)
    (S : Set (Lottery Z → Lottery Z → Prop)) : Prop :=
  ∃ p q, R p q ∧ (∀ Q ∈ S, Q q p) ∧ (¬ R q p ∨ ∃ Q ∈ S, ¬ Q p q)

variable [Nonempty Z]

/-- The relevant preferences in terms of the normalized utilities. -/
theorem mem_relevantPrefs_iff (h : REUTieRep P U ρ) {Q : Lottery Z → Lottery Z → Prop} :
    Q ∈ relevantPrefs P U ↔ ∃ n, P (classEvent U n) ≠ 0 ∧ Q = prefOf (EU n) := by
  have key : ∀ n ∈ normalStates Z, P {ω | prefOf (U ω) = prefOf (EU n)} = P (classEvent U n) := by
    intro n hn
    rw [measure_prefOf_eq h.eu ((spread_of_mem hn).symm ▸ one_pos), normalState_of_mem hn]
    rfl
  constructor
  · rintro ⟨hQ, hP⟩
    obtain ⟨ω, hω, hE⟩ : ∃ ω, prefOf (U ω) = Q ∧ U ω = EU (bernoulliOf U ω) := by
      by_contra hne
      push Not at hne
      refine hP (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [ae_eq_EU h.eu] with ω h4 h5
      exact hne ω h5 h4
    rw [hE] at hω
    subst hω
    have h1 := (not_trivial_iff _).1 hQ
    have h2 := normalState_mem h1
    have h3 : prefOf (EU (bernoulliOf U ω)) = prefOf (EU (normalState (bernoulliOf U ω))) :=
      prefOf_eq_iff.2 (Or.inr ⟨h1, (spread_of_mem h2).symm ▸ one_pos, (normalState_of_mem h2).symm⟩)
    refine ⟨_, ?_, h3⟩
    rwa [← key _ h2, ← h3]
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hn
    have h1 := mem_normalStates_of_mem_classEvent hω
    refine ⟨(not_trivial_iff _).2 ((spread_of_mem h1).symm ▸ one_pos), ?_⟩
    rwa [key n h1]

omit [Fintype Z] in
/-- The relevant preferences of period 2 are identified by `ρ`. -/
theorem relevantPrefs_eq_of_scf [Finite Z] {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {U' : Ω' → Lottery Z → ℝ} (h : REUTieRep P U ρ) (hf : FiniteRealizations P U)
    (h' : REUTieRep P' U' ρ) (hf' : FiniteRealizations P' U') :
    relevantPrefs P U = relevantPrefs P' U' := by
  let _ := Fintype.ofFinite Z
  have := h.isProb
  have := h'.isProb
  ext Q
  rw [mem_relevantPrefs_iff h, mem_relevantPrefs_iff h']
  refine exists_congr fun n => and_congr_left fun _ => not_congr ?_
  have h1 := h.classProb_eq hf h' hf' n
  rw [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)] at h1
  rw [h1]

omit [Fintype Z] [Nonempty Z] in
/-- With Rational Expectations the preference `R` maximizes the expected utility under the true
distribution. -/
theorem SingletonRep.represents_true (h : SingletonRep P₁ P₂ U R ρ) (he : P₁.map U = P₂.map U)
    (p q : Lottery Z) : R p q ↔ ∫ ω, U ω q ∂P₂ ≤ ∫ ω, U ω p ∂P₂ := by
  have h1 : ∀ p : Lottery Z, ∫ ω, U ω p ∂P₁ = ∫ ω, U ω p ∂P₂ := by
    intro p
    have h2 : ∀ P : Measure Ω, ∫ ω, U ω p ∂P = ∫ V, V p ∂(P.map U) := fun P =>
      (integral_map h.reu.measurable.aemeasurable
        (measurable_pi_apply p).aestronglyMeasurable).symm
    rw [h2 P₁, h2 P₂, he]
  rw [h.represents, h1, h1]

omit [Fintype Z] [Nonempty Z] in
theorem SingletonRep.integrable_true (h : SingletonRep P₁ P₂ U R ρ) (he : P₁.map U = P₂.map U)
    (p : Lottery Z) : Integrable (fun ω => U ω p) P₂ := by
  have h1 : Integrable (fun V : Lottery Z → ℝ => V p) (P₁.map U) :=
    (integrable_map_measure (measurable_pi_apply p).aestronglyMeasurable
      h.reu.measurable.aemeasurable).2 (h.integrable p)
  rw [he] at h1
  exact (integrable_map_measure (measurable_pi_apply p).aestronglyMeasurable
    h.reu.measurable.aemeasurable).1 h1

omit [Fintype Z] in
/-- **Theorem 8.17, necessity** (Strzalecki, p. 119): with Rational Expectations there are no
preference reversals. -/
theorem no_reversal_of_expectations [Finite Z] (h : SingletonRep P₁ P₂ U R ρ)
    (he : P₁.map U = P₂.map U) : ¬ PreferenceReversal R (relevantPrefs P₂ U) := by
  let _ := Fintype.ofFinite Z
  rintro ⟨p, q, h1, h2, h3⟩
  have hf : FiniteRealizations P₂ U := finiteRealizations_of_range h.finite
  -- almost surely `q` is weakly better in period 2
  have h4 : ∀ᵐ ω ∂P₂, U ω p ≤ U ω q := by
    have h5 := (measure_states_eq_zero_iff hf {n : Z → ℝ | EU n q < EU n p}).2 fun n hn => by
      by_contra hne
      have h6 : EU n p ≤ EU n q := h2 _ ((mem_relevantPrefs_iff h.reu).2 ⟨n, hne, rfl⟩)
      exact h6.not_gt hn
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5, ae_eq_EU h.reu.eu,
      ae_spread_pos h.reu.eu h.reu.nonconst] with ω h6 h7 h8
    rw [h7]
    exact not_lt.1 fun h9 => h6 ⟨h8, (EU_lt_iff_normal h8 q p).1 h9⟩
  have hi := h.integrable_true he
  have h5 := integral_mono_ae (hi p) (hi q) h4
  have h6 := (h.represents_true he p q).1 h1
  rcases h3 with h3 | ⟨Q, hQ, h3⟩
  · exact h3 ((h.represents_true he q p).2 h5)
  · obtain ⟨n, hn, rfl⟩ := (mem_relevantPrefs_iff h.reu).1 hQ
    have h7 := (integral_eq_iff_of_ae_le (hi p) (hi q) h4).1 (le_antisymm h5 h6)
    refine hn (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h7, ae_eq_EU h.reu.eu] with ω h8 h9 h10
    refine h3 (not_lt.1 fun h11 => ?_)
    change EU n p < EU n q at h11
    rw [← h10.2, ← EU_lt_iff_normal h10.1, ← h9, h8] at h11
    exact lt_irrefl _ h11

omit [Fintype Z] in
/-- The theorem of the alternative behind Theorem 8.17: if there is no reversal between `u` and the
finitely many utilities `n ∈ K`, then `u` is a combination of these utilities with strictly positive
weights, up to a constant. -/
theorem exists_positive_weights [Finite Z] {u : Z → ℝ} {K : Finset (Z → ℝ)}
    (h : ¬ PreferenceReversal (prefOf (EU u)) {Q | ∃ n ∈ K, Q = prefOf (EU n)}) :
    ∃ (w : (Z → ℝ) → ℝ) (d : ℝ), (∀ n, 0 < w n) ∧ ∀ z, u z = ∑ n ∈ K, w n * n z + d := by
  classical
  let _ := Fintype.ofFinite Z
  -- the rows `u`, `-n` for `n ∈ K`, and `1`, `-1`
  let B : (Unit ⊕ K) ⊕ Bool → Z → ℝ := Sum.elim (Sum.elim (fun _ => u) fun n z => -n.1 z)
    fun b _ => if b then 1 else -1
  have halt : ¬ ∃ θ : Z → ℝ, (∀ i, 0 ≤ B i ⬝ᵥ θ) ∧ ∃ i, 0 < B i ⬝ᵥ θ := by
    rintro ⟨θ, h1, i, h2⟩
    have e1 : B (Sum.inr true) ⬝ᵥ θ = ∑ z, θ z := by simp [B, dotProduct]
    have e2 : B (Sum.inr false) ⬝ᵥ θ = -∑ z, θ z := by simp [B, dotProduct]
    have e3 : ∀ n : K, B (Sum.inl (Sum.inr n)) ⬝ᵥ θ = -(n.1 ⬝ᵥ θ) := fun n => by
      simp [B, dotProduct]
    have h3 : ∑ z, θ z = 0 := le_antisymm (by
      have := h1 (Sum.inr false)
      rw [e2] at this
      linarith) (by
      have := h1 (Sum.inr true)
      rwa [e1] at this)
    obtain ⟨p, q, t, ht, hpq⟩ := exists_directions (ι := Unit) (w := fun _ => θ) fun _ => h3
    have h4 : ∀ v : Z → ℝ, EU v (p ()) - EU v q = t * (v ⬝ᵥ θ) := fun v => by
      rw [EU_eq_probVec, EU_eq_probVec, ← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← sub_mul, show probVec (p ()) z - probVec q z = t * θ z from hpq () z]
      ring
    have h5 : 0 ≤ u ⬝ᵥ θ := h1 (Sum.inl (Sum.inl ()))
    have h6 : ∀ n : K, n.1 ⬝ᵥ θ ≤ 0 := fun n => by
      have := h1 (Sum.inl (Sum.inr n))
      rw [e3] at this
      linarith
    refine h ⟨p (), q, ?_, ?_, ?_⟩
    · change EU u q ≤ EU u (p ())
      linarith [h4 u, mul_nonneg ht.le h5]
    · rintro _ ⟨n, hn, rfl⟩
      change EU n (p ()) ≤ EU n q
      linarith [h4 n, mul_nonneg ht.le (neg_nonneg.2 (h6 ⟨n, hn⟩))]
    · rcases i with (_ | n) | b
      · left
        change ¬ EU u (p ()) ≤ EU u q
        have h7 : 0 < u ⬝ᵥ θ := h2
        linarith [h4 u, mul_pos ht h7]
      · right
        refine ⟨_, ⟨n.1, n.2, rfl⟩, ?_⟩
        change ¬ EU n.1 q ≤ EU n.1 (p ())
        rw [e3] at h2
        linarith [h4 n.1, mul_pos ht h2]
      · exfalso
        cases b
        · rw [e2, h3, neg_zero] at h2
          exact lt_irrefl _ h2
        · rw [e1, h3] at h2
          exact lt_irrefl _ h2
  rw [CE.Foundations.stiemke_alternative, not_not] at halt
  obtain ⟨η, hη, h0⟩ := halt
  have hu := hη (Sum.inl (Sum.inl ()))
  refine ⟨fun n => if hn : n ∈ K then η (Sum.inl (Sum.inr ⟨n, hn⟩)) / η (Sum.inl (Sum.inl ()))
    else 1, (η (Sum.inr false) - η (Sum.inr true)) / η (Sum.inl (Sum.inl ())), fun n => ?_,
      fun z => ?_⟩
  · beta_reduce
    split_ifs with hn
    · exact div_pos (hη _) hu
    · exact one_pos
  · have h1 := h0 z
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool] at h1
    simp only [B, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib] at h1
    have h2 : ∑ n ∈ K, (if hn : n ∈ K then η (Sum.inl (Sum.inr ⟨n, hn⟩)) /
        η (Sum.inl (Sum.inl ())) else 1) * n z =
          (∑ n : K, η (Sum.inl (Sum.inr n)) * n.1 z) / η (Sum.inl (Sum.inl ())) := by
      rw [← Finset.sum_coe_sort K, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [dite_eq_left n.2]
      ring
    rw [h2, ← add_div, eq_div_iff hu.ne']
    linear_combination h1

omit [Fintype Z] in
/-- **Theorem 8.17** (Strzalecki, p. 119; Strack and Taubinsky, 2021): let `R` be an expected
utility preference over lotteries and let `ρ` have the random expected utility representation
`(P, U)` with finitely many realizations. Then `(R, ρ)` has Rational Expectations iff there is no
preference reversal between `R` and the preferences that `U` realizes with positive probability. -/
theorem theorem_8_17 [Finite Z] (hR : HasEURep R) (h : REUTieRep P U ρ)
    (hfin : (Set.range U).Finite) :
    HasSingletonExpectations.{u, v} R ρ ↔ ¬ PreferenceReversal R (relevantPrefs P U) := by
  classical
  let _ := Fintype.ofFinite Z
  constructor
  · rintro ⟨Ω', _, P₁, P₂, U', h1, h2⟩
    rw [relevantPrefs_eq_of_scf h (finiteRealizations_of_range hfin) h1.reu
      (finiteRealizations_of_range h1.finite)]
    exact no_reversal_of_expectations h1 h2
  · intro hno
    have hP := h.isProb
    obtain ⟨u, hu⟩ := hR
    have hRu : R = prefOf (EU u) := by
      funext p q
      exact propext (hu p q)
    let W : Finset (Z → ℝ) := (finite_range_normal hfin).toFinset
    have hW : ∀ ω, normalState (bernoulliOf U ω) ∈ W := fun ω =>
      (finite_range_normal hfin).mem_toFinset.2 ⟨ω, rfl⟩
    let K : Finset (Z → ℝ) := W.filter fun n => P (classEvent U n) ≠ 0
    have hK : relevantPrefs P U = {Q | ∃ n ∈ K, Q = prefOf (EU n)} := by
      ext Q
      rw [mem_relevantPrefs_iff h]
      refine exists_congr fun n => and_congr_left fun _ => ⟨fun h1 => ?_, fun h1 =>
        (Finset.mem_filter.1 h1).2⟩
      obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero h1
      exact Finset.mem_filter.2 ⟨hω.2 ▸ hW ω, h1⟩
    rw [hRu, hK] at hno
    obtain ⟨w, d, hw, hd⟩ := exists_positive_weights hno
    let a : (Z → ℝ) → ℝ := fun n =>
      if P (classEvent U n) = 0 then 1 else w n / P.real (classEvent U n)
    have ha : ∀ n, 0 < a n := fun n => by
      simp only [a]
      split_ifs with h0
      · exact one_pos
      · exact div_pos (hw n) (ENNReal.toReal_pos h0 (measure_ne_top _ _))
    have h0 : ∀ᵐ ω ∂P, spread (bernoulliOf U ω) = 0 → (1 : ℝ) = 0 := by
      filter_upwards [ae_spread_pos h.eu h.nonconst] with ω h1 h2
      exact absurd h2 h1.ne'
    have hval : ∀ p ω, rescaledUtility a U ω p =
        1 * (fun n => a n * EU n p) (normalState (bernoulliOf U ω)) := fun p ω => by
      rw [one_mul, rescaledUtility, EU_affine, add_zero]
    have hint : ∀ p, Integrable (fun ω => rescaledUtility a U ω p) P := fun p => by
      simp only [hval]
      exact integrable_states h.measurable (Filter.Eventually.of_forall fun ω _ => hW ω)
        (integrable_const 1) h0 fun n => a n * EU n p
    have hV : ∀ p, ∫ ω, rescaledUtility a U ω p ∂P = EU u p - d := by
      intro p
      have h1 := integral_states h.measurable (Filter.Eventually.of_forall fun ω _ => hW ω)
        (integrable_const 1) h0 fun n => a n * EU n p
      have h2 : EU u p = ∑ n ∈ K, w n * EU n p + d := by
        conv_lhs => rw [show u = fun z => 1 * (∑ n ∈ K, w n * n z) + d from funext fun z => by
          rw [hd z, one_mul]]
        rw [EU_affine, one_mul]
        congr 1
        simp only [EU_eq_probVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun z _ => by ring
      simp only [hval]
      rw [h1, h2, add_sub_cancel_right, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [setIntegral_const, smul_eq_mul, mul_one, ← mul_assoc]
      by_cases h3 : P (classEvent U n) = 0
      · rw [ite_eq_right (not_not.2 h3), measureReal_def, h3, ENNReal.toReal_zero, zero_mul,
          zero_mul]
      · rw [ite_eq_left h3]
        congr 1
        simp only [a, ite_eq_right h3]
        exact mul_div_cancel₀ _ (ENNReal.toReal_pos h3 (measure_ne_top _ _)).ne'
    refine ⟨Ω, _, P, P, rescaledUtility a U, ⟨hP, hint, fun p q => ?_, h.rescaled hfin ha,
      finite_range_rescaled hfin a⟩, rfl⟩
    rw [hV, hV, sub_le_sub_iff_right]
    exact hu p q

/-- **A preference reversal**: with two prizes, an agent who prefers prize `true` in period 1 but
prize `false` with probability one in period 2 violates Rational Expectations; an agent who prefers
prize `true` in both periods satisfies them. So the two sides of Theorem 8.17 are both possible. -/
theorem theorem_8_17_instances : ∃ ρ : SCF (Lottery Bool),
    ¬ HasSingletonExpectations.{0, 0} (prefOf (EU (twoPrizes true))) ρ ∧
      HasSingletonExpectations.{0, 0} (prefOf (EU (twoPrizes false))) ρ := by
  have hc : ∀ _s : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep (S := Unit) (fun _ => twoPrizes false)
    (fun _ => ⟨false, true, by simp [twoPrizes]⟩) hc (by simp) hc (by simp)
  have hS : ∀ Q ∈ relevantPrefs (finMeasure fun _ : Unit => (1 : ℝ))
      (fun _ => EU (twoPrizes false)), Q = prefOf (EU (twoPrizes false)) := by
    rintro Q ⟨-, hQ⟩
    obtain ⟨_, hω⟩ := nonempty_of_measure_ne_zero hQ
    exact hω.symm
  refine ⟨ρ, ?_, ?_⟩
  · have h1 : HasEURep (prefOf (EU (twoPrizes true))) := ⟨_, fun p q => Iff.rfl⟩
    rw [theorem_8_17 h1 h.reu h.finite, not_not]
    refine ⟨pointMass true, pointMass false, ?_, fun Q hQ => ?_, Or.inl ?_⟩
    · simp [prefOf, EU_pointMass, twoPrizes]
    · rw [hS Q hQ]
      simp [prefOf, EU_pointMass, twoPrizes]
    · simp [prefOf, EU_pointMass, twoPrizes]
  · have hP := h.reu.isProb
    refine ⟨Unit, _, _, _, _, ⟨hP, fun p => ?_, fun p q => ?_, h.reu, h.finite⟩, rfl⟩
    · exact integrable_const (EU (twoPrizes false) p)
    simp only [integral_const, probReal_univ, one_smul]
    rfl

end Strzalecki.MenusExpectations

set_option linter.style.longLine false
#print axioms Strzalecki.MenusExpectations.probVec
#print axioms Strzalecki.MenusExpectations.probVec_injective
#print axioms Strzalecki.MenusExpectations.probVec_mix
#print axioms Strzalecki.MenusExpectations.LotteryMenu
#print axioms Strzalecki.MenusExpectations.isCompact_image_iff
#print axioms Strzalecki.MenusExpectations.isCompact_menu
#print axioms Strzalecki.MenusExpectations.finLM
#print axioms Strzalecki.MenusExpectations.singleLM
#print axioms Strzalecki.MenusExpectations.unionLM
#print axioms Strzalecki.MenusExpectations.mixLM
#print axioms Strzalecki.MenusExpectations.mem_mixLM
#print axioms Strzalecki.MenusExpectations.mixLM_one
#print axioms Strzalecki.MenusExpectations.menuMax
#print axioms Strzalecki.MenusExpectations.EU_eq_probVec
#print axioms Strzalecki.MenusExpectations.image_EU
#print axioms Strzalecki.MenusExpectations.isCompact_image_EU
#print axioms Strzalecki.MenusExpectations.exists_menuMax
#print axioms Strzalecki.MenusExpectations.le_menuMax
#print axioms Strzalecki.MenusExpectations.menuMax_le_iff
#print axioms Strzalecki.MenusExpectations.menuMax_mono
#print axioms Strzalecki.MenusExpectations.menuMax_single
#print axioms Strzalecki.MenusExpectations.menuMax_union
#print axioms Strzalecki.MenusExpectations.menuMax_mix
#print axioms Strzalecki.MenusExpectations.menuMax_affine
#print axioms Strzalecki.MenusExpectations.continuous_menuMax
#print axioms Strzalecki.MenusExpectations.weightSet
#print axioms Strzalecki.MenusExpectations.isCompact_weightSet
#print axioms Strzalecki.MenusExpectations.convex_weightSet
#print axioms Strzalecki.MenusExpectations.mem_convexHull_iff_fin
#print axioms Strzalecki.MenusExpectations.isCompact_convexHull_of_compact
#print axioms Strzalecki.MenusExpectations.range_probVec
#print axioms Strzalecki.MenusExpectations.image_preimage_hull
#print axioms Strzalecki.MenusExpectations.hullLM
#print axioms Strzalecki.MenusExpectations.subset_hullLM
#print axioms Strzalecki.MenusExpectations.mix_mem_hullLM
#print axioms Strzalecki.MenusExpectations.mixLM_hull_self
#print axioms Strzalecki.MenusExpectations.exists_mix_hull
#print axioms Strzalecki.MenusExpectations.subset_hull_of_menuMax_le
#print axioms Strzalecki.MenusExpectations.FlexibilityLM
#print axioms Strzalecki.MenusExpectations.MenuIndependence
#print axioms Strzalecki.MenusExpectations.MenuArchimedean
#print axioms Strzalecki.MenusExpectations.indiff_hull
#print axioms Strzalecki.MenusExpectations.rel_of_menuMax_le
#print axioms Strzalecki.MenusExpectations.supportFn
#print axioms Strzalecki.MenusExpectations.supportFn_mix
#print axioms Strzalecki.MenusExpectations.isConvexSet_supportFn
#print axioms Strzalecki.MenusExpectations.exists_linear_value
#print axioms Strzalecki.MenusExpectations.linear_value_unique
#print axioms Strzalecki.MenusExpectations.normalStates
#print axioms Strzalecki.MenusExpectations.isCompact_normalStates
#print axioms Strzalecki.MenusExpectations.uniformLottery
#print axioms Strzalecki.MenusExpectations.EU_uniform
#print axioms Strzalecki.MenusExpectations.sureMenu
#print axioms Strzalecki.MenusExpectations.menuMax_sure_le_iff
#print axioms Strzalecki.MenusExpectations.menuMax_le_sure
#print axioms Strzalecki.MenusExpectations.spread
#print axioms Strzalecki.MenusExpectations.spread_nonneg
#print axioms Strzalecki.MenusExpectations.spread_eq_zero_iff
#print axioms Strzalecki.MenusExpectations.spread_pos_iff
#print axioms Strzalecki.MenusExpectations.normalState
#print axioms Strzalecki.MenusExpectations.eq_normalState
#print axioms Strzalecki.MenusExpectations.menuMax_decomp
#print axioms Strzalecki.MenusExpectations.EU_decomp
#print axioms Strzalecki.MenusExpectations.EU_uniform_of_mem
#print axioms Strzalecki.MenusExpectations.menuMax_sure_of_mem
#print axioms Strzalecki.MenusExpectations.spread_of_mem
#print axioms Strzalecki.MenusExpectations.normalState_mem
#print axioms Strzalecki.MenusExpectations.spread_affine
#print axioms Strzalecki.MenusExpectations.normalState_affine
#print axioms Strzalecki.MenusExpectations.normalState_of_mem
#print axioms Strzalecki.MenusExpectations.menuMax_le_of_normal
#print axioms Strzalecki.MenusExpectations.continuous_EU
#print axioms Strzalecki.MenusExpectations.continuous_spread
#print axioms Strzalecki.MenusExpectations.measurable_normalState
#print axioms Strzalecki.MenusExpectations.measurableSet_normalStates
#print axioms Strzalecki.MenusExpectations.prefOf
#print axioms Strzalecki.MenusExpectations.prefOf_eq_iff_affine
#print axioms Strzalecki.MenusExpectations.prefOf_eq_iff
#print axioms Strzalecki.MenusExpectations.compactSpace_normalStates
#print axioms Strzalecki.MenusExpectations.supportC
#print axioms Strzalecki.MenusExpectations.supportC_apply
#print axioms Strzalecki.MenusExpectations.supportC_mix
#print axioms Strzalecki.MenusExpectations.supportC_uniform
#print axioms Strzalecki.MenusExpectations.supportC_sure
#print axioms Strzalecki.MenusExpectations.supportLin
#print axioms Strzalecki.MenusExpectations.valueLin
#print axioms Strzalecki.MenusExpectations.supportLin_single
#print axioms Strzalecki.MenusExpectations.valueLin_single
#print axioms Strzalecki.MenusExpectations.exists_difference
#print axioms Strzalecki.MenusExpectations.exists_state_measure
#print axioms Strzalecki.MenusExpectations.supportLin_range_iff
#print axioms Strzalecki.MenusExpectations.exists_rescale
#print axioms Strzalecki.MenusExpectations.sup_mem_range
#print axioms Strzalecki.MenusExpectations.dense_supportLin_range
#print axioms Strzalecki.MenusExpectations.integrable_supportC
#print axioms Strzalecki.MenusExpectations.state_measure_unique
#print axioms Strzalecki.MenusExpectations.finMeasure
#print axioms Strzalecki.MenusExpectations.finMeasure_apply
#print axioms Strzalecki.MenusExpectations.isProbabilityMeasure_finMeasure
#print axioms Strzalecki.MenusExpectations.finMeasure_singleton
#print axioms Strzalecki.MenusExpectations.integral_finMeasure
#print axioms Strzalecki.MenusExpectations.DLRRep
#print axioms Strzalecki.MenusExpectations.DLRRep.mk
#print axioms Strzalecki.MenusExpectations.DLRRep.isProb
#print axioms Strzalecki.MenusExpectations.DLRRep.measurable
#print axioms Strzalecki.MenusExpectations.DLRRep.eu
#print axioms Strzalecki.MenusExpectations.DLRRep.integrable
#print axioms Strzalecki.MenusExpectations.DLRRep.represents
#print axioms Strzalecki.MenusExpectations.HasDLR
#print axioms Strzalecki.MenusExpectations.bernoulliOf
#print axioms Strzalecki.MenusExpectations.measurable_bernoulliOf
#print axioms Strzalecki.MenusExpectations.eq_EU_bernoulliOf
#print axioms Strzalecki.MenusExpectations.ae_eq_EU
#print axioms Strzalecki.MenusExpectations.DLRRep.value_mix
#print axioms Strzalecki.MenusExpectations.DLRRep.value_mono
#print axioms Strzalecki.MenusExpectations.DLRRep.isPreference
#print axioms Strzalecki.MenusExpectations.DLRRep.strict_iff
#print axioms Strzalecki.MenusExpectations.DLRRep.flexibility
#print axioms Strzalecki.MenusExpectations.DLRRep.menuIndependence
#print axioms Strzalecki.MenusExpectations.DLRRep.menuArchimedean
#print axioms Strzalecki.MenusExpectations.dlrRep_of_bernoulli
#print axioms Strzalecki.MenusExpectations.dlrRep_finite
#print axioms Strzalecki.MenusExpectations.hasDLR_of_axioms
#print axioms Strzalecki.MenusExpectations.theorem_8_10
#print axioms Strzalecki.MenusExpectations.theorem_8_10_preference
#print axioms Strzalecki.MenusExpectations.KoopmansRep
#print axioms Strzalecki.MenusExpectations.KoopmansRep.mk
#print axioms Strzalecki.MenusExpectations.KoopmansRep.isProb
#print axioms Strzalecki.MenusExpectations.KoopmansRep.measurable
#print axioms Strzalecki.MenusExpectations.KoopmansRep.integrable
#print axioms Strzalecki.MenusExpectations.KoopmansRep.represents
#print axioms Strzalecki.MenusExpectations.HasKoopmans
#print axioms Strzalecki.MenusExpectations.PreferenceForFlexibility
#print axioms Strzalecki.MenusExpectations.Modularity
#print axioms Strzalecki.MenusExpectations.KoopmansRep.flexibility
#print axioms Strzalecki.MenusExpectations.KoopmansRep.rational
#print axioms Strzalecki.MenusExpectations.KoopmansRep.indifferent_union_iff
#print axioms Strzalecki.MenusExpectations.KoopmansRep.modularity
#print axioms Strzalecki.MenusExpectations.claim_8_2_dominated
#print axioms Strzalecki.MenusExpectations.theorem_8_6
#print axioms Strzalecki.MenusExpectations.theorem_8_6_preference
#print axioms Strzalecki.MenusExpectations.claim_8_2_temptation
#print axioms Strzalecki.MenusExpectations.cyclicUp
#print axioms Strzalecki.MenusExpectations.cyclicDown
#print axioms Strzalecki.MenusExpectations.menuValue_natCast
#print axioms Strzalecki.MenusExpectations.sum_cyclic
#print axioms Strzalecki.MenusExpectations.cyclic_disjoint
#print axioms Strzalecki.MenusExpectations.claim_8_2_not_identified
#print axioms Strzalecki.MenusExpectations.integrable_menuValue
#print axioms Strzalecki.MenusExpectations.menuValue_const_mul
#print axioms Strzalecki.MenusExpectations.BellmanRep
#print axioms Strzalecki.MenusExpectations.BellmanRep.mk
#print axioms Strzalecki.MenusExpectations.BellmanRep.discount_nonneg
#print axioms Strzalecki.MenusExpectations.BellmanRep.discount_le_one
#print axioms Strzalecki.MenusExpectations.BellmanRep.adapted_flow
#print axioms Strzalecki.MenusExpectations.BellmanRep.adapted
#print axioms Strzalecki.MenusExpectations.BellmanRep.integrable
#print axioms Strzalecki.MenusExpectations.BellmanRep.bellman
#print axioms Strzalecki.MenusExpectations.BellmanRep.integrable_menu
#print axioms Strzalecki.MenusExpectations.claim_8_1_flexibility
#print axioms Strzalecki.MenusExpectations.claim_8_1_simple_domain
#print axioms Strzalecki.MenusExpectations.claim_8_1_discount_not_identified
#print axioms Strzalecki.MenusExpectations.claim_8_1_stationary
#print axioms Strzalecki.MenusExpectations.claim_8_1_stationary_printed_false
#print axioms Strzalecki.MenusExpectations.example_8_2
#print axioms Strzalecki.MenusExpectations.example_8_2_jensen
#print axioms Strzalecki.MenusExpectations.TripAlt
#print axioms Strzalecki.MenusExpectations.tripNext
#print axioms Strzalecki.MenusExpectations.tripFiltration
#print axioms Strzalecki.MenusExpectations.tripFlow
#print axioms Strzalecki.MenusExpectations.tripUtility
#print axioms Strzalecki.MenusExpectations.example_8_2_bellman
#print axioms Strzalecki.MenusExpectations.example_8_2_strict
#print axioms Strzalecki.MenusExpectations.stateMeasure
#print axioms Strzalecki.MenusExpectations.measurable_spread_bernoulli
#print axioms Strzalecki.MenusExpectations.measurable_normal_bernoulli
#print axioms Strzalecki.MenusExpectations.ae_mem_normalStates
#print axioms Strzalecki.MenusExpectations.stateMeasure_apply
#print axioms Strzalecki.MenusExpectations.stateMeasure_eq_zero_iff
#print axioms Strzalecki.MenusExpectations.DLRRep.integrable_EU
#print axioms Strzalecki.MenusExpectations.DLRRep.integrable_spread
#print axioms Strzalecki.MenusExpectations.DLRRep.isFiniteMeasure
#print axioms Strzalecki.MenusExpectations.DLRRep.value_eq
#print axioms Strzalecki.MenusExpectations.theorem_8_11_measure
#print axioms Strzalecki.MenusExpectations.theorem_8_11_null
#print axioms Strzalecki.MenusExpectations.theorem_8_11_support
#print axioms Strzalecki.MenusExpectations.relevantPrefs
#print axioms Strzalecki.MenusExpectations.prefOf_trivial_iff
#print axioms Strzalecki.MenusExpectations.not_trivial_iff
#print axioms Strzalecki.MenusExpectations.measure_prefOf_eq
#print axioms Strzalecki.MenusExpectations.relevantPrefs_subset
#print axioms Strzalecki.MenusExpectations.relevantPrefs_eq
#print axioms Strzalecki.MenusExpectations.theorem_8_11
#print axioms Strzalecki.MenusExpectations.relevantPrefs_eq_range
#print axioms Strzalecki.MenusExpectations.theorem_8_11_finite
#print axioms Strzalecki.MenusExpectations.theorem_8_11_printed_false
#print axioms Strzalecki.MenusExpectations.definition_8_12_printed_vacuous
#print axioms Strzalecki.MenusExpectations.bestEvent
#print axioms Strzalecki.MenusExpectations.REUTieRep
#print axioms Strzalecki.MenusExpectations.REUTieRep.mk
#print axioms Strzalecki.MenusExpectations.REUTieRep.isProb
#print axioms Strzalecki.MenusExpectations.REUTieRep.measurable
#print axioms Strzalecki.MenusExpectations.REUTieRep.eu
#print axioms Strzalecki.MenusExpectations.REUTieRep.nonconst
#print axioms Strzalecki.MenusExpectations.REUTieRep.lower
#print axioms Strzalecki.MenusExpectations.REUTieRep.upper
#print axioms Strzalecki.MenusExpectations.measurableSet_bestEvent
#print axioms Strzalecki.MenusExpectations.reuTieRep_of_reuRep
#print axioms Strzalecki.MenusExpectations.reuTieRep_of_uniform
#print axioms Strzalecki.MenusExpectations.reuTieRep_of_tieBreaker
#print axioms Strzalecki.MenusExpectations.classEvent
#print axioms Strzalecki.MenusExpectations.measurableSet_classEvent
#print axioms Strzalecki.MenusExpectations.mem_normalStates_of_mem_classEvent
#print axioms Strzalecki.MenusExpectations.FiniteRealizations
#print axioms Strzalecki.MenusExpectations.finiteRealizations_of_range
#print axioms Strzalecki.MenusExpectations.FiniteRealizations.exists_states
#print axioms Strzalecki.MenusExpectations.ae_spread_pos
#print axioms Strzalecki.MenusExpectations.exists_separating
#print axioms Strzalecki.MenusExpectations.EU_lt_iff_normal
#print axioms Strzalecki.MenusExpectations.separating_best_iff
#print axioms Strzalecki.MenusExpectations.REUTieRep.prob_eq
#print axioms Strzalecki.MenusExpectations.REUTieRep.classProb_eq
#print axioms Strzalecki.MenusExpectations.measure_states_eq_zero_iff
#print axioms Strzalecki.MenusExpectations.ae_eq_sum_states
#print axioms Strzalecki.MenusExpectations.integrable_states
#print axioms Strzalecki.MenusExpectations.integral_states
#print axioms Strzalecki.MenusExpectations.AhnSarverRep
#print axioms Strzalecki.MenusExpectations.AhnSarverRep.mk
#print axioms Strzalecki.MenusExpectations.AhnSarverRep.dlr
#print axioms Strzalecki.MenusExpectations.AhnSarverRep.reu
#print axioms Strzalecki.MenusExpectations.AhnSarverRep.finite
#print axioms Strzalecki.MenusExpectations.IsAhnSarverPair
#print axioms Strzalecki.MenusExpectations.HasRationalExpectations
#print axioms Strzalecki.MenusExpectations.UniqueBest
#print axioms Strzalecki.MenusExpectations.WithoutTies
#print axioms Strzalecki.MenusExpectations.Sophistication
#print axioms Strzalecki.MenusExpectations.SophisticationOnlyIf
#print axioms Strzalecki.MenusExpectations.SophisticationIf
#print axioms Strzalecki.MenusExpectations.claim_8_3_common_space
#print axioms Strzalecki.MenusExpectations.bestStates
#print axioms Strzalecki.MenusExpectations.mem_bestEvent_iff
#print axioms Strzalecki.MenusExpectations.spread_pos_of_best
#print axioms Strzalecki.MenusExpectations.uniqueBest_iff
#print axioms Strzalecki.MenusExpectations.bernoulliOf_EU
#print axioms Strzalecki.MenusExpectations.REUTieRep.map_bernoulli
#print axioms Strzalecki.MenusExpectations.FiniteRealizations.map_bernoulli
#print axioms Strzalecki.MenusExpectations.withoutTies_iff
#print axioms Strzalecki.MenusExpectations.measure_best_eq_zero_iff
#print axioms Strzalecki.MenusExpectations.DLRRep.strict_insert_iff
#print axioms Strzalecki.MenusExpectations.REUTieRep.prob_of_uniqueBest
#print axioms Strzalecki.MenusExpectations.REUTieRep.prob_pos_iff
#print axioms Strzalecki.MenusExpectations.exists_ne_normalState
#print axioms Strzalecki.MenusExpectations.AhnSarverRep.exists_menu
#print axioms Strzalecki.MenusExpectations.claim_8_3_unforeseen
#print axioms Strzalecki.MenusExpectations.claim_8_3_unused
#print axioms Strzalecki.MenusExpectations.sophistication_iff
#print axioms Strzalecki.MenusExpectations.classProb_of_map_eq
#print axioms Strzalecki.MenusExpectations.measurable_comp_of_finite
#print axioms Strzalecki.MenusExpectations.rescaledUtility
#print axioms Strzalecki.MenusExpectations.finite_range_normal
#print axioms Strzalecki.MenusExpectations.finite_range_rescaled
#print axioms Strzalecki.MenusExpectations.REUTieRep.rescaled
#print axioms Strzalecki.MenusExpectations.setIntegral_spread_pos
#print axioms Strzalecki.MenusExpectations.matchedScale
#print axioms Strzalecki.MenusExpectations.matchedUtility
#print axioms Strzalecki.MenusExpectations.matchedScale_pos
#print axioms Strzalecki.MenusExpectations.AhnSarverRep.matched
#print axioms Strzalecki.MenusExpectations.theorem_8_15_necessity
#print axioms Strzalecki.MenusExpectations.theorem_8_15
#print axioms Strzalecki.MenusExpectations.exists_ahnSarverRep
#print axioms Strzalecki.MenusExpectations.finMeasure_ne_zero_iff
#print axioms Strzalecki.MenusExpectations.twoPrizes
#print axioms Strzalecki.MenusExpectations.classEvent_twoPrizes
#print axioms Strzalecki.MenusExpectations.theorem_8_15_printed_false
#print axioms Strzalecki.MenusExpectations.claim_8_3_one_direction
#print axioms Strzalecki.MenusExpectations.claim_8_2_probability_not_identified
#print axioms Strzalecki.MenusExpectations.claim_8_3_scale_state_dependent
#print axioms Strzalecki.MenusExpectations.stateMeasure_singleton
#print axioms Strzalecki.MenusExpectations.claim_8_3_expected_scale
#print axioms Strzalecki.MenusExpectations.Nonredundant
#print axioms Strzalecki.MenusExpectations.forall_of_ae_of_singleton
#print axioms Strzalecki.MenusExpectations.Nonredundant.classEvent_eq
#print axioms Strzalecki.MenusExpectations.claim_8_3_scale
#print axioms Strzalecki.MenusExpectations.nonredundant_instance
#print axioms Strzalecki.MenusExpectations.SingletonRep
#print axioms Strzalecki.MenusExpectations.SingletonRep.mk
#print axioms Strzalecki.MenusExpectations.SingletonRep.isProb
#print axioms Strzalecki.MenusExpectations.SingletonRep.integrable
#print axioms Strzalecki.MenusExpectations.SingletonRep.represents
#print axioms Strzalecki.MenusExpectations.SingletonRep.reu
#print axioms Strzalecki.MenusExpectations.SingletonRep.finite
#print axioms Strzalecki.MenusExpectations.HasSingletonExpectations
#print axioms Strzalecki.MenusExpectations.PreferenceReversal
#print axioms Strzalecki.MenusExpectations.mem_relevantPrefs_iff
#print axioms Strzalecki.MenusExpectations.relevantPrefs_eq_of_scf
#print axioms Strzalecki.MenusExpectations.SingletonRep.represents_true
#print axioms Strzalecki.MenusExpectations.SingletonRep.integrable_true
#print axioms Strzalecki.MenusExpectations.no_reversal_of_expectations
#print axioms Strzalecki.MenusExpectations.exists_positive_weights
#print axioms Strzalecki.MenusExpectations.theorem_8_17
#print axioms Strzalecki.MenusExpectations.theorem_8_17_instances
