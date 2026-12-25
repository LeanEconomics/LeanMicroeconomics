/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.RandomContinuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import StrzaleckiStochasticRisk.RandomExpectedUtility

/-!
# Lotteries over a finite set of prizes

Strzalecki, *Stochastic Choice Theory*, Sections 4.3-4.4 (pp. 53, 56): the continuity axioms, which
need a topology on lotteries, and the translation between the axioms of this chapter and those of
Chambers and Echenique, *Revealed Preference Theory*, Section 7.3.

* `ProbVector Z` is the set of probability vectors, a subset of `Z → ℝ` with its usual topology;
  `lotteryEquiv` identifies it with the set of lotteries, and `ceRule ρ` is the stochastic choice
  function on probability vectors that corresponds to `ρ`.
* `menuLaw ρ A` is `ρ(·, A)` as a Borel probability measure on probability vectors.
* `Continuity` (Axiom 4.16) is continuity from menus with the Hausdorff metric to probability
  measures with the topology of weak convergence. `MixtureContinuity` is Axiom 4.18.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} [Fintype Z]

/-! ### Probability vectors -/

/-- Probability vectors on the finite set `Z`, with the topology of `Z → ℝ`. -/
abbrev ProbVector (Z : Type*) [Fintype Z] : Type _ := CE.StochasticChoice.Lottery Z

/-- Lotteries over a finite set are the same as probability vectors. -/
noncomputable def lotteryEquiv : Lottery Z ≃ ProbVector Z where
  toFun p := ⟨fun z => p.weights z, p.weights_nonneg,
    weights_sum_eq_one (Finset.subset_univ p.weights.support)⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm x.1, fun z => x.2.1 z, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact x.2.2⟩
  left_inv p := lottery_ext fun _ => rfl
  right_inv x := Subtype.ext rfl

theorem lotteryEquiv_apply (p : Lottery Z) (z : Z) : (lotteryEquiv p).1 z = p.weights z := rfl

theorem lotteryEquiv_mix (a : unitInterval) (p q : Lottery Z) :
    lotteryEquiv (mix a p q) = CE.StochasticChoice.mix a (lotteryEquiv p) (lotteryEquiv q) := by
  refine Subtype.ext (funext fun z => ?_)
  rw [CE.StochasticChoice.mix_apply, lotteryEquiv_apply, mix_weights, lotteryEquiv_apply,
    lotteryEquiv_apply]

open Matrix in
theorem EU_eq_dot (u : Z → ℝ) (p : Lottery Z) : EU u p = u ⬝ᵥ (lotteryEquiv p).1 := by
  rw [EU_eq_fintype]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- The menu of probability vectors that corresponds to a menu of lotteries. -/
noncomputable def vecMenu (A : Finset (Lottery Z)) : Finset (ProbVector Z) :=
  A.map lotteryEquiv.toEmbedding

theorem mem_vecMenu {A : Finset (Lottery Z)} {p : Lottery Z} :
    lotteryEquiv p ∈ vecMenu A ↔ p ∈ A :=
  Finset.mem_map' lotteryEquiv.toEmbedding

theorem mem_vecMenu_iff {A : Finset (Lottery Z)} {x : ProbVector Z} :
    x ∈ vecMenu A ↔ lotteryEquiv.symm x ∈ A := by
  rw [← mem_vecMenu, Equiv.apply_symm_apply]

theorem exists_vecMenu (B : Finset (ProbVector Z)) : ∃ A, vecMenu A = B :=
  ⟨B.map lotteryEquiv.symm.toEmbedding, by ext x; simp [mem_vecMenu_iff]⟩

theorem vecMenu_nonempty {A : Finset (Lottery Z)} : (vecMenu A).Nonempty ↔ A.Nonempty :=
  Finset.map_nonempty

theorem sum_vecMenu (A : Finset (Lottery Z)) (f : ProbVector Z → ℝ) :
    ∑ x ∈ vecMenu A, f x = ∑ p ∈ A, f (lotteryEquiv p) := Finset.sum_map _ _ _

theorem vecMenu_mix (a : unitInterval) (A B : Finset (Lottery Z)) :
    vecMenu (mixMenus a A B) = CE.StochasticChoice.mixSet a (vecMenu A) (vecMenu B) := by
  ext x
  obtain ⟨r, rfl⟩ := lotteryEquiv.surjective x
  rw [mem_vecMenu, mem_mixMenus, CE.StochasticChoice.mem_mixSet]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨_, mem_vecMenu.2 hp, _, mem_vecMenu.2 hq, (lotteryEquiv_mix a p q).symm⟩
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
    rw [← lotteryEquiv_mix] at h
    exact ⟨p, mem_vecMenu.1 hx, q, mem_vecMenu.1 hy, lotteryEquiv.injective h⟩

theorem vecMenu_singleton (r : Lottery Z) : vecMenu {r} = {lotteryEquiv r} :=
  Finset.map_singleton _ _

/-- The stochastic choice function on probability vectors that corresponds to `ρ`. -/
noncomputable def ceRule (ρ : SCF (Lottery Z)) : SCF (ProbVector Z) where
  P A x := ρ.P (A.map lotteryEquiv.symm.toEmbedding) (lotteryEquiv.symm x)
  nonneg _ _ := ρ.nonneg _ _
  eq_zero A x hx := ρ.eq_zero _ _ fun h => hx ((Finset.mem_map' _).1 h)
  sum_eq_one A hA := by
    rw [← ρ.sum_eq_one _ (Finset.map_nonempty.2 hA), Finset.sum_map]
    rfl

theorem ceRule_vecMenu (ρ : SCF (Lottery Z)) (A : Finset (Lottery Z)) (p : Lottery Z) :
    (ceRule ρ).P (vecMenu A) (lotteryEquiv p) = ρ.P A p := by
  change ρ.P ((A.map _).map _) (lotteryEquiv.symm (lotteryEquiv p)) = ρ.P A p
  rw [Equiv.symm_apply_apply, Finset.map_map]
  congr 1
  ext q
  simp

theorem bernoulliEvent_eq (A : Finset (Lottery Z)) (p : Lottery Z) :
    bernoulliEvent A p = CE.StochasticChoice.optSet (vecMenu A) (lotteryEquiv p) := by
  ext u
  constructor
  · intro h x hx
    obtain ⟨q, rfl⟩ := lotteryEquiv.surjective x
    rw [← EU_eq_dot, ← EU_eq_dot]
    exact h q (mem_vecMenu.1 hx)
  · intro h q hq
    rw [EU_eq_dot, EU_eq_dot]
    exact h _ (mem_vecMenu.2 hq)

/-! ### Translation of the axioms -/

theorem regular_ceRule (ρ : SCF (Lottery Z)) : (ceRule ρ).Regular ↔ Regularity ρ := by
  constructor
  · intro h A B hAB p hp
    rw [← ceRule_vecMenu, ← ceRule_vecMenu]
    exact h _ _ (Finset.map_subset_map.2 hAB) _ (mem_vecMenu.2 hp)
  · intro h A B hAB x hx
    exact h _ _ (Finset.map_subset_map.2 hAB) _ ((Finset.mem_map' _).2 hx)

theorem linearRule_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.LinearRule (ceRule ρ) ↔ Linearity ρ := by
  constructor
  · intro h a h0 h1 A p hp r
    have := h a h0 h1 (vecMenu A) _ (mem_vecMenu.2 hp) (lotteryEquiv r)
    rw [← vecMenu_singleton, ← vecMenu_mix, ← lotteryEquiv_mix, ceRule_vecMenu,
      ceRule_vecMenu] at this
    exact this.symm
  · intro h a h0 h1 B x hx y
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    obtain ⟨r, rfl⟩ := lotteryEquiv.surjective y
    rw [← vecMenu_singleton, ← vecMenu_mix, ← lotteryEquiv_mix, ceRule_vecMenu, ceRule_vecMenu]
    exact (h a h0 h1 A p (mem_vecMenu.1 hx) r).symm

/-- The extreme points of a menu are the elements of the menu that are extreme points of its convex
hull. -/
theorem isExtremeIn_iff {A : Finset (Lottery Z)} {p : Lottery Z} (hp : p ∈ A) :
    IsExtremeIn A p ↔
      (lotteryEquiv p).1 ∈ (CE.StochasticChoice.hull (vecMenu A)).extremePoints ℝ := by
  classical
  let T : Set (Lottery Z) := {q | q ∈ A ∧ q ≠ p}
  let f : (Z →₀ ℝ) →ₗ[ℝ] (Z → ℝ) := (Finsupp.linearEquivFunOnFinite ℝ ℝ Z).toLinearMap
  have hf : Function.Injective f := (Finsupp.linearEquivFunOnFinite ℝ ℝ Z).injective
  have h1 : p.weights ∈ convexHull ℝ ((fun q : Lottery Z => q.weights) '' T) ↔
      (lotteryEquiv p).1 ∈ convexHull ℝ ((fun q : Lottery Z => (lotteryEquiv q).1) '' T) := by
    have e : (fun q : Lottery Z => (lotteryEquiv q).1) '' T =
        f '' ((fun q : Lottery Z => q.weights) '' T) := by
      rw [Set.image_image]
      rfl
    rw [e, ← f.image_convexHull]
    exact (hf.mem_set_image (a := p.weights)).symm
  change (p ∈ A ∧ p.weights ∉ _) ↔ _
  rw [h1]
  constructor
  · rintro ⟨-, h⟩
    have hfin : T.Finite := (Finset.finite_toSet A).subset fun q hq => hq.1
    obtain ⟨g, c, h2, h3⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((hfin.image _).isClosed_convexHull ℝ) h
    refine CE.StochasticChoice.extreme_of_mem_cell (mem_vecMenu.2 hp)
      (u := fun z => g (Pi.single z 1)) ?_
    have hg : ∀ x : ProbVector Z, dotProduct (fun z => g (Pi.single z 1)) x.1 = g x.1 := by
      intro x
      conv_rhs => rw [← Finset.univ_sum_single x.1, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : (Pi.single z (x.1 z) : Z → ℝ) = x.1 z • Pi.single z 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    intro y hy hne
    obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
    rw [hg, hg]
    exact (h2 _ (subset_convexHull ℝ _
      ⟨q, ⟨mem_vecMenu.1 hy, fun e => hne (by rw [e])⟩, rfl⟩)).trans h3
  · intro h
    refine ⟨hp, fun hc => ?_⟩
    rw [CE.StochasticChoice.hull,
      (convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at h
    refine h.2 (convexHull_mono ?_ hc)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨_, mem_vecMenu.2 hq.1, rfl⟩,
      fun e => hq.2 (lotteryEquiv.injective (Subtype.ext e))⟩

theorem extremeRule_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.ExtremeRule (ceRule ρ) ↔ Extremeness ρ := by
  rw [extremeness_iff]
  constructor
  · intro h A p hp hne
    rw [← ceRule_vecMenu]
    exact h.eq_zero (mem_vecMenu.2 hp) fun h' => hne ((isExtremeIn_iff hp).2 h')
  · intro h
    refine CE.StochasticChoice.extremeRule_of_eq_zero fun B x hx hne => ?_
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    rw [ceRule_vecMenu]
    exact h A p (mem_vecMenu.1 hx) fun h' => hne ((isExtremeIn_iff (mem_vecMenu.1 hx)).1 h')

/-! ### Continuity -/

/-- The choice frequencies `ρ(·, A)` as a Borel measure on probability vectors (Strzalecki,
p. 53). -/
noncomputable def menuMeasure (ρ : SCF (Lottery Z)) (A : Finset (Lottery Z)) :
    Measure (ProbVector Z) :=
  ∑ p ∈ A, ENNReal.ofReal (ρ.P A p) • Measure.dirac (lotteryEquiv p)

theorem isProbabilityMeasure_menuMeasure (ρ : SCF (Lottery Z)) {A : Finset (Lottery Z)}
    (hA : A.Nonempty) : IsProbabilityMeasure (menuMeasure ρ A) := by
  refine ⟨?_⟩
  rw [menuMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => ρ.nonneg A p, ρ.sum_eq_one A hA, ENNReal.ofReal_one]

/-- The choice frequencies `ρ(·, A)` as an element of the space of Borel probability measures on
probability vectors, with the topology of weak convergence (Strzalecki, p. 53). -/
noncomputable def menuLaw (ρ : SCF (Lottery Z)) (A : Menu (Lottery Z)) :
    ProbabilityMeasure (ProbVector Z) :=
  ⟨menuMeasure ρ A.1, isProbabilityMeasure_menuMeasure ρ A.2⟩

theorem integral_menuLaw (ρ : SCF (Lottery Z)) (A : Menu (Lottery Z)) (f : ProbVector Z → ℝ) :
    ∫ x, f x ∂(menuLaw ρ A : Measure (ProbVector Z)) =
      CE.StochasticChoice.expect (ceRule ρ) (vecMenu A.1) f := by
  change ∫ x, f x ∂(menuMeasure ρ A.1) = _
  rw [menuMeasure, integral_finsetSum_measure fun p _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
    CE.StochasticChoice.expect, sum_vecMenu]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac, ceRule_vecMenu, ENNReal.toReal_ofReal (ρ.nonneg _ _),
    smul_eq_mul]

/-- The Hausdorff distance between two menus of lotteries (Strzalecki, p. 53). -/
noncomputable def menuDist (A B : Finset (Lottery Z)) : ℝ :=
  Metric.hausdorffDist (vecMenu A : Set (ProbVector Z)) (vecMenu B : Set (ProbVector Z))

/-- **Axiom 4.16, Continuity** (Strzalecki, p. 53): the function `A ↦ ρ(·, A)`, from menus with the
Hausdorff metric to Borel probability measures with the topology of weak convergence, is
continuous. -/
def Continuity (ρ : SCF (Lottery Z)) : Prop :=
  ∀ A : Menu (Lottery Z), Filter.Tendsto (menuLaw ρ)
    (Filter.comap (fun B : Menu (Lottery Z) => menuDist A.1 B.1) (nhds 0)) (nhds (menuLaw ρ A))

/-- **Axiom 4.18, Mixture Continuity** (Strzalecki, p. 56): for all menus `A` and `B`, the function
`a ↦ ρ(·, a A + (1 - a) B)` is continuous on `[0, 1]`. -/
def MixtureContinuity (ρ : SCF (Lottery Z)) : Prop :=
  ∀ A B : Menu (Lottery Z), Continuous fun a : unitInterval =>
    menuLaw ρ ⟨mixMenus a A.1 B.1, mixMenus_nonempty a A.2 B.2⟩

theorem compactSpace_probVector : CompactSpace (ProbVector Z) := by
  have hI : IsCompact (Set.Icc (0 : Z → ℝ) 1) := isCompact_Icc
  refine isCompact_iff_compactSpace.1 (hI.of_isClosed_subset ?_ fun x hx => ⟨hx.1, fun z => ?_⟩)
  · refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    change IsClosed {x : Z → ℝ | ∀ i, 0 ≤ x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · rw [Pi.one_apply, ← hx.2]
    exact Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ z)

theorem menuDist_nonneg (A B : Finset (Lottery Z)) : 0 ≤ menuDist A B :=
  Metric.hausdorffDist_nonneg

/-- Weak convergence of choice frequencies is convergence of the expected values of continuous
functions. -/
theorem tendsto_menuLaw_iff {ι : Type*} {F : Filter ι} (ρ : SCF (Lottery Z))
    {B : ι → Menu (Lottery Z)} {A : Menu (Lottery Z)} :
    Filter.Tendsto (fun i => menuLaw ρ (B i)) F (nhds (menuLaw ρ A)) ↔
      ∀ f : ProbVector Z → ℝ, Continuous f → Filter.Tendsto
        (fun i => CE.StochasticChoice.expect (ceRule ρ) (vecMenu (B i).1) f) F
        (nhds (CE.StochasticChoice.expect (ceRule ρ) (vecMenu A.1) f)) := by
  have := compactSpace_probVector (Z := Z)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [integral_menuLaw]
  exact ⟨fun h f hf => h (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩),
    fun h f => h f f.continuous⟩

theorem setContinuous_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.SetContinuous (ceRule ρ) ↔ Continuity ρ := by
  constructor
  · intro h A
    rw [tendsto_menuLaw_iff]
    intro f hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := h _ (vecMenu_nonempty.2 A.2) f hf ε hε
    have hev : ∀ᶠ t : ℝ in nhds 0, t < δ := eventually_lt_nhds hδ
    filter_upwards [Filter.tendsto_comap.eventually hev] with B hB
    have hfin : Metric.hausdorffEDist (vecMenu A.1 : Set (ProbVector Z)) (vecMenu B.1) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (vecMenu_nonempty.2 A.2)
        (vecMenu_nonempty.2 B.2) (Finset.finite_toSet _).isBounded (Finset.finite_toSet _).isBounded
    refine hd _ (vecMenu_nonempty.2 B.2) (fun a ha => ?_) fun b hb => ?_
    · exact Metric.exists_dist_lt_of_hausdorffDist_lt ha hB hfin
    · obtain ⟨a, ha, h'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hB hfin
      exact ⟨a, ha, h'⟩
  · intro h B hB f hf ε hε
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    have h1 := (tendsto_menuLaw_iff ρ).1 (h ⟨A, vecMenu_nonempty.1 hB⟩) f hf
    have h2 := (Metric.tendsto_nhds.1 h1) ε hε
    rw [Filter.eventually_comap] at h2
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨δ / 2, half_pos hδ, fun D hD h4 h5 => ?_⟩
    obtain ⟨B, rfl⟩ := exists_vecMenu D
    refine h3 (y := menuDist A B) ?_ ⟨B, vecMenu_nonempty.1 hD⟩ rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (menuDist_nonneg A B)]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hδ).le (fun x hx => ?_)
      fun y hy => ?_) (half_lt_self hδ)
    · obtain ⟨b, hb, h6⟩ := h4 x hx
      exact ⟨b, hb, h6.le⟩
    · obtain ⟨a, ha, h6⟩ := h5 y hy
      exact ⟨a, ha, by rw [dist_comm]; exact h6.le⟩

theorem mixtureContinuous_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.MixtureContinuous (ceRule ρ) ↔ MixtureContinuity ρ := by
  constructor
  · intro h A B
    refine continuous_iff_continuousAt.2 fun t => (tendsto_menuLaw_iff ρ).2 fun f hf => ?_
    simp only [vecMenu_mix]
    exact (h _ _ (vecMenu_nonempty.2 A.2) (vecMenu_nonempty.2 B.2) f hf).continuousAt
  · intro h A' B' hA hB f hf
    obtain ⟨A, rfl⟩ := exists_vecMenu A'
    obtain ⟨B, rfl⟩ := exists_vecMenu B'
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := (tendsto_menuLaw_iff ρ).1 (continuous_iff_continuousAt.1
      (h ⟨A, vecMenu_nonempty.1 hA⟩ ⟨B, vecMenu_nonempty.1 hB⟩) t) f hf
    simp only [vecMenu_mix] at h1
    exact h1

/-- Continuity implies Mixture Continuity (Strzalecki, p. 56: Axiom 4.18 relaxes Axiom 4.16). -/
theorem claim_4_4_continuity_implies (ρ : SCF (Lottery Z)) (h : Continuity ρ) :
    MixtureContinuity ρ :=
  (mixtureContinuous_ceRule ρ).1 ((setContinuous_ceRule ρ).2 h).mixtureContinuous

/-! ### Laws with a density -/

/-- **A smooth distribution over Bernoulli utilities has no ties** (Strzalecki, p. 55): for finite
`Z`, every probability measure on `Z → ℝ` that is absolutely continuous with respect to Lebesgue
measure is the law of a random expected utility. -/
theorem claim_4_3_smooth_law {μ : Measure (Z → ℝ)} [IsProbabilityMeasure μ] (h : μ ≪ volume) :
    ∃ ρ : SCF (Lottery Z), REURep μ (fun u => EU u) ρ := by
  refine exists_reuRep μ (v := fun u => u) measurable_id fun p q hpq => ?_
  refine h.ae_le ?_
  have := CE.StochasticChoice.volume_indifference (fun e => hpq (lotteryEquiv.injective e))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with u hu he
  refine hu ?_
  rw [EU_eq_dot, EU_eq_dot] at he
  exact he

omit [Fintype Z] in
/-- **Random expected utility exists** (Strzalecki, p. 55), for every finite set of prizes, and it
can choose every extreme point of every menu with positive probability: draw the Bernoulli utility
uniformly from the unit cube. -/
theorem claim_4_3_reu_exists [Finite Z] : ∃ ρ : SCF (Lottery Z), HasREU ρ ∧
    ∀ A : Finset (Lottery Z), ∀ p, IsExtremeIn A p → 0 < ρ.P A p := by
  have := Fintype.ofFinite Z
  have h1 : IsProbabilityMeasure ((volume : Measure (Z → ℝ)).restrict (Set.Icc 0 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  obtain ⟨C, -, hC⟩ := CE.StochasticChoice.claim_7_3_uniform_instance Z
  obtain ⟨ρ, h⟩ := claim_4_3_smooth_law (μ := (volume : Measure (Z → ℝ)).restrict (Set.Icc 0 1))
    Measure.restrict_le_self.absolutelyContinuous
  refine ⟨ρ, h.hasREU, fun A p hp => ?_⟩
  obtain ⟨h2, h3⟩ := hC (vecMenu A) _ (mem_vecMenu.2 hp.1)
  have h4 := h3 ((isExtremeIn_iff hp.1).1 hp)
  rw [h2] at h4
  rw [h.ru.prob_eq A p hp.1, measureReal_def]
  change 0 < (((volume : Measure (Z → ℝ)).restrict (Set.Icc 0 1)) (bernoulliEvent A p)).toReal
  rwa [Measure.restrict_apply (measurableSet_bernoulliEvent A p), bernoulliEvent_eq]

end Strzalecki.StochasticRisk
