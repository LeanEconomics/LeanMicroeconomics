/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.TietzeExtension
import StrzaleckiCitedResults.ActChoice

/-!
# Random state-dependent utility from the axioms of Gul and Pesendorfer

Strzalecki, *Stochastic Choice Theory*, Section 5.3.2 (p. 76): for stochastic choice over acts,
Regularity and the axioms of Gul and Pesendorfer lead to a random utility that is linear in acts, so
of the form `U(f) = ∑ s, u_s(f(s))` with a random state-dependent utility `u`
(`claim_5_3_random_linear`). With Mixture Continuity the probability is finitely additive.

The proof reduces acts to lotteries. Fix a prize `z₀` and let `ActPrize S z₀` consist of one base
point and the pairs `(s, z)` with `z ≠ z₀`. The map `toAct` from lotteries over `ActPrize S z₀` to
acts is injective and linear in mixtures, and its image contains `a f + (1 - a) δ_{z₀}` for every
act `f` if `a` is small. Hence Theorem 4.19 (i) applies to the restriction of `ρ` to the image, and
Linearity gives the representation for all menus of acts.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

universe u w

variable {S : Type u} {Z : Type w} [Fintype S] [Fintype Z]

/-! ### Acts as lotteries -/

/-- A base point and the pairs of a state and a prize different from `z₀`. -/
abbrev ActPrize (S : Type*) {Z : Type*} (z₀ : Z) := Option (S × {z : Z // z ≠ z₀})

omit [Fintype S] in
/-- The lottery with given probabilities. -/
noncomputable def ofWeights (x : Z → ℝ) (h0 : ∀ z, 0 ≤ x z) (h1 : ∑ z, x z = 1) : Lottery Z :=
  lotteryEquiv.symm ⟨x, h0, h1⟩

theorem ofWeights_apply (x : Z → ℝ) (h0 : ∀ z, 0 ≤ x z) (h1 : ∑ z, x z = 1) (z : Z) :
    (ofWeights x h0 h1).weights z = x z := rfl

theorem sum_weights (p : Lottery Z) : ∑ z, p.weights z = 1 :=
  weights_sum_eq_one (Finset.subset_univ _)

variable [DecidableEq Z]

/-- The probabilities of the act `toAct p`; the base prize takes the remaining probability. -/
noncomputable def toActFun (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) (z : Z) : ℝ :=
  if h : z = z₀ then ∑ y, x y - ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)) else x (some (s, ⟨z, h⟩))

theorem toActFun_base (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) :
    toActFun z₀ x s z₀ = ∑ y, x y - ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)) := by
  simp [toActFun]

theorem toActFun_ne {z₀ : Z} (x : ActPrize S z₀ → ℝ) (s : S) (t : {z : Z // z ≠ z₀}) :
    toActFun z₀ x s t = x (some (s, t)) := by
  simp [toActFun, t.2]

theorem sum_toActFun (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) :
    ∑ z, toActFun z₀ x s z = ∑ y, x y := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ z₀, toActFun_base]
  simp only [toActFun_ne]
  exact sub_add_cancel _ _

theorem sum_state_le {z₀ : Z} {x : ActPrize S z₀ → ℝ} (h : ∀ y, 0 ≤ x y) (s : S) :
    ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)) ≤ ∑ y, x y := by
  classical
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h1 := Finset.single_le_sum (f := fun s => ∑ t : {z : Z // z ≠ z₀}, x (some (s, t)))
    (fun s _ => Finset.sum_nonneg fun t _ => h _) (Finset.mem_univ s)
  linarith [h none]

theorem toActFun_nonneg {z₀ : Z} {x : ActPrize S z₀ → ℝ} (h : ∀ y, 0 ≤ x y) (s : S) (z : Z) :
    0 ≤ toActFun z₀ x s z := by
  by_cases hz : z = z₀
  · rw [hz, toActFun_base]
    exact sub_nonneg.2 (sum_state_le h s)
  · exact (toActFun_ne x s ⟨z, hz⟩).symm ▸ h _

/-- The act of a lottery over `ActPrize S z₀`. -/
noncomputable def toAct (z₀ : Z) (p : Lottery (ActPrize S z₀)) : Act S Z := fun s =>
  ofWeights (toActFun z₀ p.weights s) (toActFun_nonneg p.weights_nonneg s)
    ((sum_toActFun z₀ _ s).trans (sum_weights p))

theorem toAct_weights (z₀ : Z) (p : Lottery (ActPrize S z₀)) (s : S) (z : Z) :
    (toAct z₀ p s).weights z = toActFun z₀ p.weights s z := rfl

theorem toActFun_combination (z₀ : Z) (a b : ℝ) (x y : ActPrize S z₀ → ℝ) (s : S) (z : Z) :
    toActFun z₀ (fun i => a * x i + b * y i) s z =
      a * toActFun z₀ x s z + b * toActFun z₀ y s z := by
  by_cases hz : z = z₀
  · rw [hz]
    simp only [toActFun_base, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · have := fun x : ActPrize S z₀ → ℝ => toActFun_ne x s ⟨z, hz⟩
    simp only at this
    rw [this, this, this]

theorem toAct_mix (z₀ : Z) (a : unitInterval) (p q : Lottery (ActPrize S z₀)) :
    toAct z₀ (mix a p q) = mixAct a (toAct z₀ p) (toAct z₀ q) := by
  refine funext fun s => lottery_ext fun z => ?_
  rw [mixAct, mix_weights, toAct_weights, toAct_weights, toAct_weights, ← toActFun_combination]
  congr 1
  exact funext fun i => mix_weights a p q i

theorem toAct_injective (z₀ : Z) : Function.Injective (toAct (S := S) z₀) := by
  classical
  intro p q h
  have h1 : ∀ i : S × {z : Z // z ≠ z₀}, p.weights (some i) = q.weights (some i) := fun i => by
    have := congrArg (fun r : Lottery Z => r.weights i.2) (congrFun h i.1)
    simp only [toAct_weights, toActFun_ne] at this
    exact this
  refine lottery_ext fun y => ?_
  rcases y with _ | i
  · have h2 := (sum_weights p).trans (sum_weights q).symm
    rw [Fintype.sum_option, Fintype.sum_option, Finset.sum_congr rfl fun i _ => h1 i] at h2
    exact add_right_cancel h2
  · exact h1 i

/-- The weight with which acts are mixed with the constant act of the base prize. -/
noncomputable def shrink (S : Type*) [Fintype S] : unitInterval :=
  ⟨((Fintype.card S : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp)⟩

omit [Fintype Z] in
theorem shrink_pos : 0 < (shrink S : ℝ) := by
  change 0 < ((Fintype.card S : ℝ) + 1)⁻¹
  positivity

theorem shrink_lt_one [Nonempty S] : (shrink S : ℝ) < 1 := by
  refine inv_lt_one_of_one_lt₀ ?_
  have : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  linarith

theorem shrink_mul_card : (shrink S : ℝ) * Fintype.card S ≤ 1 := by
  change ((Fintype.card S : ℝ) + 1)⁻¹ * _ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The probabilities of the lottery `ofAct f`. -/
noncomputable def ofActFun (z₀ : Z) (f : Act S Z) : ActPrize S z₀ → ℝ
  | none => 1 - ∑ i : S × {z : Z // z ≠ z₀}, shrink S * (f i.1).weights i.2
  | some i => shrink S * (f i.1).weights i.2

theorem ofActFun_nonneg (z₀ : Z) (f : Act S Z) (y : ActPrize S z₀) : 0 ≤ ofActFun z₀ f y := by
  classical
  rcases y with _ | i
  · refine sub_nonneg.2 ?_
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (shrink S : ℝ)) fun s _ => ?_)
      ((le_of_eq ?_).trans (shrink_mul_card (S := S)))
    · rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right shrink_pos.le ?_
      have := sum_weights (f s)
      rw [Fintype.sum_eq_add_sum_subtype_ne _ z₀] at this
      linarith [(f s).weights_nonneg z₀]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · exact mul_nonneg shrink_pos.le ((f i.1).weights_nonneg _)

/-- The lottery over `ActPrize S z₀` whose act is the mixture of `f` with the base prize. -/
noncomputable def ofAct (z₀ : Z) (f : Act S Z) : Lottery (ActPrize S z₀) :=
  ofWeights (ofActFun z₀ f) (ofActFun_nonneg z₀ f) (by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _)

theorem ofAct_weights (z₀ : Z) (f : Act S Z) (y : ActPrize S z₀) :
    (ofAct z₀ f).weights y = ofActFun z₀ f y := rfl

theorem toAct_ofAct (z₀ : Z) (f : Act S Z) :
    toAct z₀ (ofAct z₀ f) = mixAct (shrink S) f (constAct S (pointMass z₀)) := by
  classical
  refine funext fun s => lottery_ext fun z => ?_
  rw [toAct_weights, mixAct, mix_weights, pointMass_weights]
  by_cases hz : z = z₀
  · have h1 := sum_weights (f s)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ z₀] at h1
    rw [hz, toActFun_base, sum_weights]
    simp only [ofAct_weights, ofActFun, ↓reduceIte, ← Finset.mul_sum]
    have h2 : (f s).weights z₀ = 1 - ∑ t : {z : Z // z ≠ z₀}, (f s).weights t := by linarith
    rw [h2]
    ring
  · have := toActFun_ne (fun y => (ofAct z₀ f).weights y) s ⟨z, hz⟩
    simp only at this
    rw [this, ite_eq_right (Ne.symm hz), mul_zero, add_zero]
    rfl

/-! ### State-dependent utilities -/

/-- The state-dependent utility that corresponds to a utility on `ActPrize S z₀`. -/
noncomputable def stateUtility (z₀ : Z) (x : ActPrize S z₀ → ℝ) (s : S) (z : Z) : ℝ :=
  if h : z = z₀ then 0 else x (some (s, ⟨z, h⟩)) - x none

/-- The value `∑ s, u_s(f(s))` of an act for the state-dependent utility `u`. -/
noncomputable def sdValue (x : S → Z → ℝ) (f : Act S Z) : ℝ := ∑ s, EU (x s) (f s)

theorem EU_ofAct (z₀ : Z) (x : ActPrize S z₀ → ℝ) (f : Act S Z) :
    EU x (ofAct z₀ f) = x none + shrink S * sdValue (stateUtility z₀ x) f := by
  classical
  have h1 : ∀ s, EU (stateUtility z₀ x s) (f s) =
      ∑ t : {z : Z // z ≠ z₀}, (f s).weights t * (x (some (s, t)) - x none) := by
    intro s
    rw [EU_eq_fintype, Fintype.sum_eq_add_sum_subtype_ne _ z₀]
    have h2 : stateUtility z₀ x s z₀ = 0 := by simp [stateUtility]
    rw [h2, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [stateUtility, t.2]
  rw [EU_eq_fintype, Fintype.sum_option, sdValue]
  simp only [h1, ofAct_weights, ofActFun, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun i : S × {z : Z // z ≠ z₀} =>
    (shrink S : ℝ) * ((f i.1).weights i.2 * (x (some i) - x none))), sub_mul, one_mul,
    Finset.sum_mul, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype Z] [DecidableEq Z] in
/-- The event that `f` maximizes a state-dependent utility in the menu `A`. -/
def actEvent (A : Finset (Act S Z)) (f : Act S Z) : Set (S → Z → ℝ) :=
  {x | ∀ g ∈ A, sdValue x g ≤ sdValue x f}

omit [Fintype Z] [DecidableEq Z] in
/-- The algebra of sets of state-dependent utilities that is generated by the events
`actEvent A f`. -/
def actAlgebra (S Z : Type*) [Fintype S] : Set (Set (S → Z → ℝ)) :=
  generateSetAlgebra {T | ∃ (A : Finset (Act S Z)) (f : Act S Z), f ∈ A ∧ T = actEvent A f}

omit [Fintype Z] [DecidableEq Z] in
theorem actEvent_mem {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) :
    actEvent A f ∈ actAlgebra S Z := self_subset_generateSetAlgebra ⟨A, f, hf, rfl⟩

open Classical in
theorem preimage_actEvent (z₀ : Z)
    (A : Finset (Act S Z)) (f : Act S Z) :
    stateUtility z₀ ⁻¹' actEvent A f = bernoulliEvent (A.image (ofAct z₀)) (ofAct z₀ f) := by
  ext x
  simp only [Set.mem_preimage, actEvent, bernoulliEvent, Set.mem_ofPred_eq, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, EU_ofAct, add_le_add_iff_left]
  exact forall₂_congr fun g _ => (mul_le_mul_iff_right₀ shrink_pos).symm

/-! ### The restriction of a stochastic choice function -/

/-- The stochastic choice function over lotteries on `ActPrize S z₀` that is given by the acts
`toAct p`. -/
noncomputable def restrictSCF (z₀ : Z) (ρ : SCF (Act S Z)) : SCF (Lottery (ActPrize S z₀)) where
  P A p := ρ.P (A.map ⟨toAct z₀, toAct_injective z₀⟩) (toAct z₀ p)
  nonneg _ _ := ρ.nonneg _ _
  eq_zero A p hp := ρ.eq_zero _ _ fun h => hp ((Finset.mem_map' ⟨toAct z₀, toAct_injective z₀⟩).1 h)
  sum_eq_one A hA := by
    rw [← ρ.sum_eq_one _ (Finset.map_nonempty.2 hA), Finset.sum_map]
    rfl

theorem map_mixMenus (z₀ : Z) (a : unitInterval) (A B : Finset (Lottery (ActPrize S z₀))) :
    (mixMenus a A B).map ⟨toAct z₀, toAct_injective z₀⟩ =
      mixActMenus a (A.map ⟨toAct z₀, toAct_injective z₀⟩)
        (B.map ⟨toAct z₀, toAct_injective z₀⟩) := by
  ext h
  simp only [Finset.mem_map, mem_mixMenus, mem_mixActMenus, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, (toAct_mix z₀ a p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, q, hq, rfl⟩, toAct_mix z₀ a p q⟩

theorem restrictSCF_regularity (z₀ : Z) {ρ : SCF (Act S Z)} (h : Regularity ρ) :
    Regularity (restrictSCF z₀ ρ) := fun _ _ hAB _ hp =>
  h _ _ (Finset.map_subset_map.2 hAB) _ (Finset.mem_map_of_mem _ hp)

theorem restrictSCF_linearity (z₀ : Z) {ρ : SCF (Act S Z)} (h : ActLinearity ρ) :
    Linearity (restrictSCF z₀ ρ) := by
  intro a h0 h1 A p hp r
  change ρ.P _ _ = ρ.P ((mixMenus a A {r}).map _) _
  rw [map_mixMenus, toAct_mix, Finset.map_singleton]
  exact h a h0 h1 _ _ (Finset.mem_map_of_mem _ hp) _

/-- The map `toAct` as a linear map on probabilities. -/
noncomputable def toActLinear (z₀ : Z) : (ActPrize S z₀ →₀ ℝ) →ₗ[ℝ] (S → Z →₀ ℝ) where
  toFun x s := Finsupp.equivFunOnFinite.symm (toActFun z₀ x s)
  map_add' x y := by
    funext s
    ext z
    have := toActFun_combination z₀ 1 1 x y s z
    simp only [one_mul] at this
    exact this
  map_smul' c x := by
    funext s
    ext z
    have := toActFun_combination z₀ c 0 x x s z
    simp only [zero_mul, add_zero] at this
    exact this

theorem restrictSCF_extremeness (z₀ : Z) {ρ : SCF (Act S Z)} (h : ActExtremeness ρ) :
    Extremeness (restrictSCF z₀ ρ) := by
  refine (extremeness_iff _).2 fun A p hp hne => ?_
  refine (actExtremeness_iff ρ).1 h _ _ (Finset.mem_map_of_mem _ hp) fun h1 =>
    hne ⟨hp, fun h2 => ?_⟩
  refine h1.2 ?_
  have h3 := Set.mem_image_of_mem (toActLinear z₀) h2
  rw [LinearMap.image_convexHull] at h3
  refine convexHull_mono ?_ h3
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨toAct z₀ q, ⟨Finset.mem_map_of_mem _ hq.1, fun e => hq.2 (toAct_injective z₀ e)⟩, rfl⟩

theorem isClosedEmbedding_toAct (z₀ : Z) : Topology.IsClosedEmbedding
    fun x : ProbVector (ActPrize S z₀) => actPoint (toAct z₀ (lotteryEquiv.symm x)) := by
  have := compactSpace_probVector (Z := ActPrize S z₀)
  refine Continuous.isClosedEmbedding (continuous_pi fun s =>
    continuous_induced_rng.2 (continuous_pi fun z => ?_)) fun x y h =>
      lotteryEquiv.symm.injective (toAct_injective z₀ (actPoint_injective h))
  change Continuous fun x : ProbVector (ActPrize S z₀) => toActFun z₀ x.1 s z
  have hc : ∀ i, Continuous fun x : ProbVector (ActPrize S z₀) => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  by_cases hz : z = z₀
  · rw [hz]
    simp only [toActFun_base]
    exact (continuous_finsetSum _ fun i _ => hc i).sub (continuous_finsetSum _ fun t _ => hc _)
  · have := fun x : ActPrize S z₀ → ℝ => toActFun_ne x s ⟨z, hz⟩
    simp only at this
    simp only [this]
    exact hc _

theorem restrictSCF_mixtureContinuity (z₀ : Z) {ρ : SCF (Act S Z)} (h : ActMixtureContinuity ρ) :
    MixtureContinuity (restrictSCF z₀ ρ) := by
  rw [← mixtureContinuous_ceRule]
  intro A' B' hA hB φ hφ
  obtain ⟨A, rfl⟩ := exists_vecMenu A'
  obtain ⟨B, rfl⟩ := exists_vecMenu B'
  obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_extension' (isClosedEmbedding_toAct (S := S) z₀) ⟨φ, hφ⟩
  have h1 := h (A.map ⟨toAct z₀, toAct_injective z₀⟩) (B.map ⟨toAct z₀, toAct_injective z₀⟩)
    (Finset.map_nonempty.2 (vecMenu_nonempty.1 hA))
    (Finset.map_nonempty.2 (vecMenu_nonempty.1 hB)) ψ ψ.continuous
  refine h1.congr fun a => ?_
  rw [← map_mixMenus, actExpect, Finset.sum_map, ← vecMenu_mix, CE.StochasticChoice.expect,
    sum_vecMenu]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ceRule_vecMenu]
  have h2 := congrFun hψ (lotteryEquiv p)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk] at h2
  rw [← h2]
  rfl

omit [DecidableEq Z] in
/-- **The axioms of Gul and Pesendorfer lead to a random linear utility over acts** (Strzalecki,
p. 76): for finite sets of states and prizes, if a stochastic choice function over acts satisfies
Regularity, Linearity, Extremeness and Mixture Continuity, then there is a finitely additive
probability `m` over state-dependent utilities `u` such that `ρ(f, A)` is the probability that `f`
maximizes `∑ s, u_s(f(s))` in `A`. -/
theorem claim_5_3_random_linear [Nonempty S] [Nonempty Z] {ρ : SCF (Act S Z)} (h1 : Regularity ρ)
    (h2 : ActLinearity ρ) (h3 : ActExtremeness ρ) (h4 : ActMixtureContinuity ρ) :
    ∃ m : Set (S → Z → ℝ) → ℝ, CE.StochasticChoice.IsFinAddProb (actAlgebra S Z) m ∧
      ∀ A : Finset (Act S Z), ∀ f ∈ A, ρ.P A f = m (actEvent A f) := by
  classical
  let z₀ : Z := Classical.arbitrary Z
  obtain ⟨m, hm⟩ := (theorem_4_19_i (restrictSCF z₀ ρ)).2
    ⟨restrictSCF_regularity z₀ h1, restrictSCF_linearity z₀ h2, restrictSCF_extremeness z₀ h3,
      restrictSCF_mixtureContinuity z₀ h4⟩
  have hal := isSetAlgebra_bernoulliAlgebra (ActPrize S z₀)
  have hpre : ∀ T ∈ actAlgebra S Z, stateUtility z₀ ⁻¹' T ∈ bernoulliAlgebra (ActPrize S z₀) := by
    intro T hT
    induction hT using generateSetAlgebra_induction with
    | base T hT =>
      obtain ⟨A, f, hf, rfl⟩ := hT
      rw [preimage_actEvent]
      exact bernoulliEvent_mem (Finset.mem_image_of_mem _ hf)
    | empty => exact hal.empty_mem
    | compl T _ ih => exact hal.compl_mem ih
    | union T U _ _ ihT ihU => exact hal.union_mem ihT ihU
  refine ⟨fun T => m (stateUtility z₀ ⁻¹' T), ⟨fun T hT => hm.prob.nonneg _ (hpre T hT),
    hm.prob.univ, fun T hT U hU hd => hm.prob.add _ (hpre T hT) _ (hpre U hU)
      (hd.preimage _)⟩, fun A f hf => ?_⟩
  change _ = m (stateUtility z₀ ⁻¹' actEvent A f)
  rw [preimage_actEvent, ← hm.prob_eq _ _ (Finset.mem_image_of_mem _ hf)]
  change _ = ρ.P _ _
  rw [toAct_ofAct, h2 (shrink S) shrink_pos shrink_lt_one A f hf (constAct S (pointMass z₀))]
  congr 1
  ext g
  simp only [mem_mixActMenus, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, toAct_ofAct z₀ k⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (toAct_ofAct z₀ k).symm⟩

end Strzalecki.CitedResults
