/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiCitedResults.Acts
import StrzaleckiStochasticRisk.TieBreakers

/-!
# Stochastic choice over acts: the axioms

Strzalecki, *Stochastic Choice Theory*, Section 5.3.2 (pp. 75-76): Regularity and the axioms of Gul
and Pesendorfer (4.14, 4.15, 4.16, 4.18) for stochastic choice functions on menus of acts, written
with mixtures of acts, and Axioms 5.16 and 5.17.

* `ActContinuity` is Axiom 4.16: continuity from menus with the Hausdorff metric to probability
  measures with the weak topology, written out with expected values of continuous functions of the
  act; `ActMixtureContinuity` is the weaker Axiom 4.18 in the same form. They need a finite set of
  prizes, as in Chapter 4.
* `LuAxioms` collects the axioms with mixture continuity, `LuAxiomsPrinted` the ones that are listed
  in Theorem 5.18, with Axiom 4.16.
* `AARep v μ ρ`: `ρ` has the Anscombe-Aumann representation `(v, μ)` **modulo ties**. This is a
  convention of this library, not the one of Lu (2016): the probability that `f` is chosen lies
  between the probability that it is the unique best act and the probability that it is a best act.
* `AARepPrinted v μ ρ` is Definition 5.15 as printed.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z : Type*}

/-! ### Menus of acts -/

open Classical in
/-- The mixture `a A + (1 - a) B` of two menus of acts. -/
noncomputable def mixActMenus (a : unitInterval) (A B : Finset (Act S Z)) : Finset (Act S Z) :=
  (A ×ˢ B).image fun x => mixAct a x.1 x.2

theorem mem_mixActMenus {a : unitInterval} {A B : Finset (Act S Z)} {h : Act S Z} :
    h ∈ mixActMenus a A B ↔ ∃ f ∈ A, ∃ g ∈ B, mixAct a f g = h := by
  classical
  simp only [mixActMenus, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq⟩, h⟩
    exact ⟨p, hp, q, hq, h⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, q, ⟨hp, hq⟩, h⟩

theorem mixAct_mem (a : unitInterval) {A B : Finset (Act S Z)} {f g : Act S Z} (hf : f ∈ A)
    (hg : g ∈ B) : mixAct a f g ∈ mixActMenus a A B := mem_mixActMenus.2 ⟨f, hf, g, hg, rfl⟩

theorem mixActMenus_nonempty (a : unitInterval) {A B : Finset (Act S Z)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (mixActMenus a A B).Nonempty := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  exact ⟨_, mixAct_mem a hf hg⟩

open Classical in
/-- The menu `A(s) = {f(s) : f ∈ A}` of constant acts (Strzalecki, p. 76). -/
noncomputable def constMenu (A : Finset (Act S Z)) (s : S) : Finset (Act S Z) :=
  A.image fun f => constAct S (f s)

theorem mem_constMenu {A : Finset (Act S Z)} {s : S} {h : Act S Z} :
    h ∈ constMenu A s ↔ ∃ f ∈ A, constAct S (f s) = h := by
  classical
  rw [constMenu, Finset.mem_image]

theorem constMenu_mem {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) (s : S) :
    constAct S (f s) ∈ constMenu A s := mem_constMenu.2 ⟨f, hf, rfl⟩

/-! ### The axioms of Gul and Pesendorfer for acts -/

/-- The probabilities of an act as a vector. -/
def actVec (f : Act S Z) : S → Z →₀ ℝ := fun s => (f s).weights

theorem actVec_injective : Function.Injective (actVec (S := S) (Z := Z)) := fun _ _ h =>
  funext fun s => lottery_ext fun z => DFunLike.congr_fun (congrFun h s) z

theorem actVec_mix (a : unitInterval) (f g : Act S Z) :
    actVec (mixAct a f g) = (a : ℝ) • actVec f + (1 - (a : ℝ)) • actVec g := by
  funext s
  ext z
  simp [actVec, mixAct, mix_weights]

/-- **Axiom 4.14, Linearity**, for acts (Strzalecki, pp. 53, 76). -/
def ActLinearity (ρ : SCF (Act S Z)) : Prop :=
  ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 → ∀ A : Finset (Act S Z), ∀ f ∈ A,
    ∀ h : Act S Z, ρ.P A f = ρ.P (mixActMenus a A {h}) (mixAct a f h)

/-- `f` is an **extreme point** of the menu `A` of acts: it is in `A` and not a convex combination
of the other acts in `A`. -/
def IsExtremeAct (A : Finset (Act S Z)) (f : Act S Z) : Prop :=
  f ∈ A ∧ actVec f ∉ convexHull ℝ (actVec '' {g : Act S Z | g ∈ A ∧ g ≠ f})

open Classical in
/-- **Axiom 4.15, Extremeness**, for acts (Strzalecki, pp. 53, 76): `ρ(ext A, A) = 1`. -/
def ActExtremeness (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), A.Nonempty → ∑ f ∈ A with IsExtremeAct A f, ρ.P A f = 1

/-- Extremeness means that acts that are not extreme points are never chosen. -/
theorem actExtremeness_iff (ρ : SCF (Act S Z)) :
    ActExtremeness ρ ↔ ∀ A : Finset (Act S Z), ∀ f ∈ A, ¬ IsExtremeAct A f → ρ.P A f = 0 := by
  classical
  constructor
  · intro h A p hp hne
    have h1 := h A ⟨p, hp⟩
    have h2 := Finset.sum_filter_add_sum_filter_not A (IsExtremeAct A) (ρ.P A)
    rw [ρ.sum_eq_one A ⟨p, hp⟩] at h2
    have h3 : ∑ p ∈ A with ¬ IsExtremeAct A p, ρ.P A p = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => ρ.nonneg A q).1 h3 p
      (Finset.mem_filter.2 ⟨hp, hne⟩)
  · intro h A hA
    rw [Finset.sum_filter_of_ne, ρ.sum_eq_one A hA]
    intro p hp hne
    by_contra h'
    exact hne (h A p hp h')

/-- The act as an element of a product of simplexes, with its usual metric. -/
noncomputable def actPoint [Fintype Z] (f : Act S Z) : S → ProbVector Z := fun s =>
  lotteryEquiv (f s)

theorem actPoint_injective [Fintype Z] : Function.Injective (actPoint (S := S) (Z := Z)) :=
  fun _ _ h => funext fun s => lotteryEquiv.injective (congrFun h s)

theorem actPoint_surjective [Fintype Z] : Function.Surjective (actPoint (S := S) (Z := Z)) :=
  fun x => ⟨fun s => lotteryEquiv.symm (x s), funext fun s => lotteryEquiv.apply_symm_apply (x s)⟩

theorem continuous_actPoint_mix [Fintype Z] (f g : Act S Z) :
    Continuous fun a : unitInterval => actPoint (mixAct a f g) := by
  refine continuous_pi fun s => ?_
  simp only [actPoint, mixAct, lotteryEquiv_mix]
  exact CE.StochasticChoice.continuous_mix _ _

/-- The expected value of the function `φ` of the chosen act, the integral with respect to
`ρ(·, A)`. -/
noncomputable def actExpect [Fintype Z] (ρ : SCF (Act S Z)) (A : Finset (Act S Z))
    (φ : (S → ProbVector Z) → ℝ) : ℝ := ∑ f ∈ A, ρ.P A f * φ (actPoint f)

/-- **Axiom 4.18, Mixture Continuity**, for acts (Strzalecki, pp. 56, 76): for all menus `A` and `B`
the function `a ↦ ρ(·, a A + (1 - a) B)` is continuous for the weak topology. -/
def ActMixtureContinuity [Fintype Z] (ρ : SCF (Act S Z)) : Prop :=
  ∀ A B : Finset (Act S Z), A.Nonempty → B.Nonempty → ∀ φ : (S → ProbVector Z) → ℝ,
    Continuous φ → Continuous fun a : unitInterval => actExpect ρ (mixActMenus a A B) φ

/-- **Axiom 4.16, Continuity**, for acts (Strzalecki, pp. 53, 76): `A ↦ ρ(·, A)` is continuous from
menus with the Hausdorff metric to probability measures with the weak topology. -/
def ActContinuity [Fintype S] [Fintype Z] (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), A.Nonempty → ∀ φ : (S → ProbVector Z) → ℝ, Continuous φ →
    ∀ ε > 0, ∃ δ > 0, ∀ B : Finset (Act S Z), B.Nonempty →
      (∀ f ∈ A, ∃ g ∈ B, dist (actPoint f) (actPoint g) < δ) →
      (∀ g ∈ B, ∃ f ∈ A, dist (actPoint f) (actPoint g) < δ) →
        |actExpect ρ B φ - actExpect ρ A φ| < ε

/-- Continuity implies Mixture Continuity (p. 56). -/
theorem ActContinuity.mixture [Fintype S] [Fintype Z] {ρ : SCF (Act S Z)} (h : ActContinuity ρ) :
    ActMixtureContinuity ρ := by
  intro A B hA hB φ hφ
  refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := h (mixActMenus t A B) (mixActMenus_nonempty t hA hB) φ hφ ε hε
  have h1 : ∀ᶠ a : unitInterval in nhds t, ∀ f ∈ A, ∀ g ∈ B,
      dist (actPoint (mixAct t f g)) (actPoint (mixAct a f g)) < δ := by
    refine (Filter.eventually_all_finset A).2 fun f _ => (Filter.eventually_all_finset B).2
      fun g _ => ?_
    have h2 := Metric.tendsto_nhds.1 ((continuous_actPoint_mix f g).tendsto t) δ hδ
    filter_upwards [h2] with a ha
    rwa [dist_comm]
  filter_upwards [h1] with a ha
  rw [Real.dist_eq]
  refine hd _ (mixActMenus_nonempty a hA hB) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hx
    exact ⟨_, mixAct_mem a hf hg, ha f hf g hg⟩
  · obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hx
    exact ⟨_, mixAct_mem t hf hg, ha f hf g hg⟩

/-! ### Axioms 5.16 and 5.17 -/

/-- **Axiom 5.16** (Strzalecki, p. 76): if `ρ(f(s), A(s)) = 1` for all states `s`, then
`ρ(f, A) = 1`. -/
def StateDominance (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), ∀ f ∈ A, (∀ s, ρ.P (constMenu A s) (constAct S (f s)) = 1) → ρ.P A f = 1

/-- **Axiom 5.17** (Strzalecki, p. 76): if `A` is a menu of constant acts, then `ρ(f, A) = 1` for
some `f ∈ A`. -/
def DeterministicTastes (ρ : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), A.Nonempty → (∀ f ∈ A, ∃ p, f = constAct S p) → ∃ f ∈ A, ρ.P A f = 1

/-- The axioms of Theorem 5.18, with Mixture Continuity (Axiom 4.18) as the continuity axiom. -/
structure LuAxioms [Fintype Z] (ρ : SCF (Act S Z)) : Prop where
  regularity : Regularity ρ
  linearity : ActLinearity ρ
  extremeness : ActExtremeness ρ
  mixtureContinuity : ActMixtureContinuity ρ
  dominance : StateDominance ρ
  tastes : DeterministicTastes ρ

/-- The axioms of Theorem 5.18 as printed, with Continuity (Axiom 4.16). -/
structure LuAxiomsPrinted [Fintype S] [Fintype Z] (ρ : SCF (Act S Z)) : Prop where
  regularity : Regularity ρ
  linearity : ActLinearity ρ
  extremeness : ActExtremeness ρ
  continuity : ActContinuity ρ
  dominance : StateDominance ρ
  tastes : DeterministicTastes ρ

theorem LuAxiomsPrinted.luAxioms [Fintype S] [Fintype Z] {ρ : SCF (Act S Z)}
    (h : LuAxiomsPrinted ρ) : LuAxioms ρ :=
  ⟨h.regularity, h.linearity, h.extremeness, h.continuity.mixture, h.dominance, h.tastes⟩

/-! ### Representations -/

variable [Fintype S]

/-- The set of beliefs at which `f` is a best act in `A`. -/
def bestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) : Set (beliefSet S) :=
  {q | ∀ g ∈ A, aaValue v q g ≤ aaValue v q f}

/-- The set of beliefs at which `f` is the unique best act in `A`. -/
def uniqueBestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) : Set (beliefSet S) :=
  {q | ∀ g ∈ A, g ≠ f → aaValue v q g < aaValue v q f}

theorem uniqueBest_subset (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) :
    uniqueBestBeliefs v A f ⊆ bestBeliefs v A f := fun q hq g hg => by
  by_cases h : g = f
  · rw [h]
  · exact (hq g hg h).le

theorem continuous_aaValue (v : Z → ℝ) (f : Act S Z) :
    Continuous fun q : beliefSet S => aaValue v q f :=
  continuous_finsetSum _ fun s _ =>
    ((continuous_apply s).comp continuous_subtype_val).mul continuous_const

theorem isClosed_bestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) :
    IsClosed (bestBeliefs v A f) := by
  simp only [bestBeliefs, Set.ofPred_forall]
  exact isClosed_biInter fun g _ => isClosed_le (continuous_aaValue v g) (continuous_aaValue v f)

theorem isOpen_uniqueBestBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (f : Act S Z) :
    IsOpen (uniqueBestBeliefs v A f) := by
  have e : uniqueBestBeliefs v A f =
      ⋂ g ∈ A, {q : beliefSet S | g ≠ f → aaValue v q g < aaValue v q f} := by
    ext q
    simp [uniqueBestBeliefs]
  rw [e]
  refine isOpen_biInter_finset fun g _ => ?_
  by_cases h : g = f
  · simp [h]
  · simpa [h] using isOpen_lt (continuous_aaValue v g) (continuous_aaValue v f)

/-- **Definition 5.15 as printed** (Strzalecki, p. 76): `ρ(f, A)` is the probability, for the
distribution over posteriors `μ`, that `f` maximizes the expected utility in `A`. -/
structure AARepPrinted (v : Z → ℝ) (μ : Measure (beliefSet S)) (ρ : SCF (Act S Z)) : Prop where
  prob : IsProbabilityMeasure μ
  eq : ∀ A : Finset (Act S Z), ∀ f ∈ A, ρ.P A f = μ.real (bestBeliefs v A f)

/-- **Anscombe-Aumann representation modulo ties**, our version of Definition 5.15 (Strzalecki,
p. 76). The convention on ties is ours and not the one of Lu (2016): nothing is required of the
choice between best acts, so `ρ(f, A)` is at least the probability that `f` is the unique best act
and at most the probability that it is a best act. The utility `v` is not constant; for constant `v`
the conditions would be empty. -/
structure AARep (v : Z → ℝ) (μ : Measure (beliefSet S)) (ρ : SCF (Act S Z)) : Prop where
  prob : IsProbabilityMeasure μ
  nonconst : ∃ x y, v x < v y
  lower : ∀ A : Finset (Act S Z), ∀ f ∈ A, μ.real (uniqueBestBeliefs v A f) ≤ ρ.P A f
  upper : ∀ A : Finset (Act S Z), ∀ f ∈ A, ρ.P A f ≤ μ.real (bestBeliefs v A f)

theorem beliefSet_nonempty [Nonempty S] : Nonempty (beliefSet S) := ⟨⟨_, (uniform_mem S).1⟩⟩

/-- With a representation, a constant act that is strictly better is chosen for sure. -/
theorem AARep.constant_one {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) [DecidableEq (Act S Z)] {p q : Lottery Z} (hpq : EU v q < EU v p) :
    ρ.P {constAct S p, constAct S q} (constAct S p) = 1 := by
  have := h.prob
  have h1 := h.lower {constAct S p, constAct S q} (constAct S p) (by simp)
  have e : uniqueBestBeliefs v {constAct S p, constAct S q} (constAct S p) = Set.univ := by
    refine Set.eq_univ_of_forall fun b g hg hne => ?_
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hg, aaValue_const v b.2.2, aaValue_const v b.2.2]
      exact hpq
  rw [e, probReal_univ] at h1
  refine le_antisymm ?_ h1
  rw [← ρ.sum_eq_one {constAct S p, constAct S q} ⟨constAct S p, by simp⟩]
  exact Finset.single_le_sum (fun g _ => ρ.nonneg _ g) (by simp)

omit [Fintype S] in
theorem actProb_le_one (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) :
    ρ.P A f ≤ 1 := by
  rw [← ρ.sum_eq_one A ⟨f, hf⟩]
  exact Finset.single_le_sum (fun g _ => ρ.nonneg _ g) hf

omit [Fintype S] in
/-- If `f` is chosen for sure, no other act is chosen. -/
theorem prob_eq_zero_of_one (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} {f g : Act S Z}
    (hf : f ∈ A) (hg : g ∈ A) (hne : g ≠ f) (h : ρ.P A f = 1) : ρ.P A g = 0 := by
  classical
  have h1 := ρ.sum_eq_one A ⟨f, hf⟩
  rw [← Finset.add_sum_erase _ _ hf, h, add_eq_left] at h1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => ρ.nonneg _ x).1 h1 g
    (Finset.mem_erase.2 ⟨hne, hg⟩)

omit [Fintype S] in
/-- If no other act is ever chosen, `f` is chosen for sure. -/
theorem prob_eq_one_of_zero (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} {f : Act S Z}
    (hf : f ∈ A) (h : ∀ g ∈ A, g ≠ f → ρ.P A g = 0) : ρ.P A f = 1 := by
  rw [← ρ.sum_eq_one A ⟨f, hf⟩]
  exact (Finset.sum_eq_single_of_mem f hf h).symm

/-! ### Convex hulls and faces -/

/-- A point of a convex hull at which a linear functional is maximal is in the convex hull of the
generators at which the functional is maximal. -/
theorem mem_convexHull_face {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) {T : Set E}
    {x : E} (hx : x ∈ convexHull ℝ T) (hT : ∀ y ∈ T, L y ≤ L x) :
    x ∈ convexHull ℝ {y | y ∈ T ∧ L y = L x} := by
  set F := convexHull ℝ {y | y ∈ T ∧ L y = L x} with hF
  have hFL : ∀ y ∈ F, L y = L x := by
    intro y hy
    have : F ⊆ {y | L y = L x} := convexHull_min (fun y hy => hy.2)
      (convex_hyperplane L.isLinear _)
    exact this hy
  have hconv : Convex ℝ ({y | L y < L x} ∪ F) := by
    intro y hy z hz a b ha hb hab
    have hle : ∀ w ∈ ({y | L y < L x} ∪ F), L w ≤ L x := by
      rintro w (hw | hw)
      exacts [le_of_lt hw, (hFL w hw).le]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_smul, zero_add, one_smul]
      exact hz
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      rw [hab, zero_smul, add_zero, one_smul]
      exact hy
    by_cases h : L y < L x ∨ L z < L x
    · left
      change L (a • y + b • z) < L x
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : L x = a * L x + b * L x := by rw [← add_mul, hab, one_mul]
      rw [h1]
      rcases h with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha')
          (mul_le_mul_of_nonneg_left (hle z hz) hb)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle y hy) ha)
          (mul_lt_mul_of_pos_left h hb')
    · push Not at h
      right
      exact convex_convexHull ℝ _ (hy.resolve_left fun h' => (not_lt.2 h.1) h')
        (hz.resolve_left fun h' => (not_lt.2 h.2) h') ha hb hab
  have hsub : T ⊆ {y | L y < L x} ∪ F := fun y hy => by
    rcases (hT y hy).lt_or_eq with h | h
    exacts [Or.inl h, Or.inr (subset_convexHull ℝ _ ⟨hy, h⟩)]
  exact (convexHull_min hsub hconv hx).resolve_left fun h => lt_irrefl (L x) h

/-- The subjective expected utility as a linear functional of the probabilities. -/
noncomputable def aaLinear (v : Z → ℝ) (q : S → ℝ) : (S → Z →₀ ℝ) →ₗ[ℝ] ℝ :=
  ∑ s, q s • (Finsupp.linearCombination ℝ v).comp (LinearMap.proj s)

theorem aaLinear_actVec (v : Z → ℝ) (q : S → ℝ) (f : Act S Z) :
    aaLinear v q (actVec f) = aaValue v q f := by
  simp only [aaLinear, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, aaValue]
  rfl

/-- A nonextreme act that maximizes a subjective expected utility is not extreme among the
maximizers. -/
theorem not_isExtremeAct_maximizers (v : Z → ℝ) (q : S → ℝ) {A : Finset (Act S Z)} {f : Act S Z}
    (hf : f ∈ maximizers (aaValue v q) A) (hne : ¬ IsExtremeAct A f) :
    ¬ IsExtremeAct (maximizers (aaValue v q) A) f := by
  obtain ⟨hfA, hmax⟩ := mem_maximizers.1 hf
  have h1 : actVec f ∈ convexHull ℝ (actVec '' {g : Act S Z | g ∈ A ∧ g ≠ f}) := by
    by_contra h
    exact hne ⟨hfA, h⟩
  intro h
  refine h.2 (convexHull_mono ?_ (mem_convexHull_face (aaLinear v q) h1 ?_))
  · rintro _ ⟨⟨g, hg, rfl⟩, h2⟩
    rw [aaLinear_actVec, aaLinear_actVec] at h2
    exact ⟨g, ⟨mem_maximizers.2 ⟨hg.1, fun k hk => (hmax k hk).trans h2.ge⟩, hg.2⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [aaLinear_actVec, aaLinear_actVec]
    exact hmax g hg.1

end Strzalecki.CitedResults
