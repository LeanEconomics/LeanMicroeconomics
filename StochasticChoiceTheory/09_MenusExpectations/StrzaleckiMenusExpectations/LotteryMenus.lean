/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact
import StrzaleckiStochasticRisk.FiniteLotteries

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
