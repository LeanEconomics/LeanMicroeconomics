/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import StrzaleckiCitedResults.StateDependentUtility
import StrzaleckiCitedResults.TieBreakerRepresentation
import StrzaleckiCitedResults.BeliefUniqueness

/-!
# From the axioms to a distribution over posteriors

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), sufficiency of the axioms, with our
convention on ties: if `ρ` satisfies Regularity, Linearity, Extremeness, Mixture Continuity and
Axioms 5.16 and 5.17, then it has an Anscombe-Aumann representation modulo ties, with a countably
additive distribution over posteriors (`theorem_5_18_sufficiency`).

Lu (2016) is cited in the book for this result; the proof here is our own. By
`claim_5_3_random_linear` the axioms of Gul and Pesendorfer give a finitely additive probability
over state-dependent utilities. On finitely many menus it agrees with a probability with finite
support on the compact set of normalized utilities. A limit point of these probabilities represents
`ρ` modulo ties. Axioms 5.16 and 5.17 force almost all utilities in its support to be of the form
`u_s = a_s v + b_s` with one `v` and with `a_s ≥ 0`, and `a_s / ∑ a_t` is the posterior.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

universe u w

variable {S : Type u} {Z : Type w} [Fintype S] [Fintype Z]

/-! ### Normalized state-dependent utilities -/

/-- State-dependent utilities that are zero at the prize `z₀` and have norm one. -/
def normUtilities (S : Type*) {Z : Type*} [Fintype S] [Fintype Z] (z₀ : Z) : Set (S → Z → ℝ) :=
  {x | (∀ s, x s z₀ = 0) ∧ ‖x‖ = 1}

theorem compactSpace_normUtilities (z₀ : Z) : CompactSpace (normUtilities S z₀) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_sphere (0 : S → Z → ℝ) 1).of_isClosed_subset ?_
    fun x hx => mem_sphere_zero_iff_norm.2 hx.2)
  have h : normUtilities S z₀ = (⋂ s, {x : S → Z → ℝ | x s z₀ = 0}) ∩ {x | ‖x‖ = 1} := by
    ext x
    simp [normUtilities]
  rw [h]
  exact (isClosed_iInter fun s => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq continuous_norm continuous_const)

/-- A state-dependent utility that is not constant in some state can be normalized. -/
theorem exists_normalize {z₀ : Z} {x : S → Z → ℝ} (h : ∃ s z, x s z ≠ x s z₀) :
    ∃ y : normUtilities S z₀, ∃ κ > 0, ∀ s z, y.1 s z = κ * (x s z - x s z₀) := by
  let d : S → Z → ℝ := fun s z => x s z - x s z₀
  have hd : 0 < ‖d‖ := norm_pos_iff.2 fun h0 => by
    obtain ⟨s, z, hsz⟩ := h
    exact hsz (sub_eq_zero.1 (congrFun (congrFun h0 s) z))
  refine ⟨⟨‖d‖⁻¹ • d, fun s => ?_, ?_⟩, ‖d‖⁻¹, inv_pos.2 hd, fun s z => rfl⟩
  · change ‖d‖⁻¹ * (x s z₀ - x s z₀) = 0
    rw [sub_self, mul_zero]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']

omit [Fintype Z] in
theorem sdValue_affine {x y : S → Z → ℝ} {κ : ℝ} {b : S → ℝ}
    (h : ∀ s z, y s z = κ * x s z + b s) (f : Act S Z) :
    sdValue y f = κ * sdValue x f + ∑ s, b s := by
  simp only [sdValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← EU_affine]
  congr 1
  exact funext (h s)

/-- The normalized utilities for which `f` is a best act in `A`. -/
def normBest (z₀ : Z) (A : Finset (Act S Z)) (f : Act S Z) : Set (normUtilities S z₀) :=
  {x | ∀ g ∈ A, sdValue x.1 g ≤ sdValue x.1 f}

theorem continuous_sdValue (z₀ : Z) (f : Act S Z) :
    Continuous fun x : normUtilities S z₀ => sdValue x.1 f := by
  simp only [sdValue, EU_eq_fintype]
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun z _ => ?_
  exact continuous_const.mul
    ((continuous_apply z).comp ((continuous_apply s).comp continuous_subtype_val))

theorem isClosed_normBest (z₀ : Z) (A : Finset (Act S Z)) (f : Act S Z) :
    IsClosed (normBest z₀ A f) := by
  simp only [normBest, Set.ofPred_forall]
  exact isClosed_biInter fun g _ => isClosed_le (continuous_sdValue z₀ g) (continuous_sdValue z₀ f)

theorem isOpen_normUnique (z₀ : Z) (A : Finset (Act S Z)) (f : Act S Z) :
    IsOpen {x : normUtilities S z₀ | ∀ g ∈ A, g ≠ f → sdValue x.1 g < sdValue x.1 f} := by
  have e : {x : normUtilities S z₀ | ∀ g ∈ A, g ≠ f → sdValue x.1 g < sdValue x.1 f} =
      ⋂ g ∈ A, {x : normUtilities S z₀ | g ≠ f → sdValue x.1 g < sdValue x.1 f} := by
    ext q
    simp
  rw [e]
  refine isOpen_biInter_finset fun g _ => ?_
  by_cases h : g = f
  · simp [h]
  · simpa [h] using isOpen_lt (continuous_sdValue z₀ g) (continuous_sdValue z₀ f)

/-! ### Acts that differ in one state -/

open Classical in
/-- The act that gives `p` in the state `s` and `r` in all other states. -/
noncomputable def oneStateAct (s : S) (r p : Lottery Z) : Act S Z :=
  Function.update (constAct S r) s p

omit [Fintype Z] in
theorem sdValue_oneState (x : S → Z → ℝ) (s : S) (r p q : Lottery Z) :
    sdValue x (oneStateAct s r p) - sdValue x (oneStateAct s r q) = EU (x s) p - EU (x s) q := by
  classical
  rw [sdValue, sdValue, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp [oneStateAct]
  · intro t _ ht
    simp [oneStateAct, ht]

omit [Fintype S] [Fintype Z] in
theorem oneStateAct_injective (s : S) (r : Lottery Z) : Function.Injective (oneStateAct s r) := by
  classical
  intro p q h
  simpa [oneStateAct] using congrFun h s

omit [Fintype S] in
/-- By Axiom 5.16 a preference between constant acts gives a sure choice between acts that differ in
one state. -/
theorem LuAxioms.oneState [DecidableEq (Act S Z)] {ρ : SCF (Act S Z)} (h : LuAxioms ρ)
    {p q : Lottery Z}
    (hpq : ρ.P {constAct S p, constAct S q} (constAct S p) = 1) (s : S) (r : Lottery Z) :
    ρ.P {oneStateAct s r p, oneStateAct s r q} (oneStateAct s r p) = 1 := by
  refine h.dominance _ _ (by simp) fun t => ?_
  have e : constMenu {oneStateAct s r p, oneStateAct s r q} t =
      {constAct S (oneStateAct s r p t), constAct S (oneStateAct s r q t)} := by
    ext k
    simp [mem_constMenu, eq_comm]
  rw [e]
  by_cases ht : t = s
  · rw [ht]
    simpa [oneStateAct] using hpq
  · have h1 := ρ.sum_eq_one {constAct S r} ⟨_, Finset.mem_singleton_self _⟩
    rw [Finset.sum_singleton] at h1
    simpa [oneStateAct, ht, constAct] using h1

/-! ### Finitely supported probabilities on normalized utilities -/

/-- For finitely many menus there is a probability on normalized utilities that gives `ρ`. -/
theorem exists_normalized_finite [Nonempty S] {z₀ z₁ : Z} (hz : z₁ ≠ z₀) {ρ : SCF (Act S Z)}
    (h : LuAxioms ρ) (F : Finset (Finset (Act S Z) × Act S Z)) :
    ∃ ν : ProbabilityMeasure (normUtilities S z₀), ∀ x ∈ F, x.2 ∈ x.1 →
      (ν : Measure (normUtilities S z₀)) (normBest z₀ x.1 x.2) = ENNReal.ofReal (ρ.P x.1 x.2) := by
  classical
  have : Nonempty Z := ⟨z₀⟩
  obtain ⟨m, hm, hρ⟩ := claim_5_3_random_linear h.regularity h.linearity h.extremeness
    h.mixtureContinuity
  let s₀ : S := Classical.arbitrary S
  let f₀ : Act S Z := oneStateAct s₀ (pointMass z₀) (pointMass z₀)
  let f₁ : Act S Z := oneStateAct s₀ (pointMass z₀) (pointMass z₁)
  have hne : f₀ ≠ f₁ := (oneStateAct_injective s₀ _).ne
    (pointMass_injective.ne hz.symm)
  let B : Finset (Act S Z) := {f₀, f₁}
  have h0B : f₀ ∈ B := by simp [B]
  have h1B : f₁ ∈ B := by simp [B]
  let G : Finset (Set (S → Z → ℝ)) :=
    insert (actEvent B f₀) (insert (actEvent B f₁)
      ((F.filter fun x => x.2 ∈ x.1).image fun x => actEvent x.1 x.2))
  obtain ⟨s, c, hc, hc1, hG⟩ := exists_finite_support hm isSetAlgebra_generateSetAlgebra G
    (fun T hT => by
      simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hT
      rcases hT with rfl | rfl | ⟨x, ⟨_, hx⟩, rfl⟩
      exacts [actEvent_mem h0B, actEvent_mem h1B, actEvent_mem hx])
  -- the utilities in the support are not constant
  have hnc : ∀ x ∈ s, c x ≠ 0 → ∃ s z, x s z ≠ x s z₀ := by
    intro x hx hcx
    refine ⟨s₀, z₁, fun e => hcx ?_⟩
    have h1 : ρ.P B f₀ + ρ.P B f₁ = 1 := by
      rw [← ρ.sum_eq_one B ⟨f₀, h0B⟩, Finset.sum_pair hne]
    rw [hρ B f₀ h0B, hρ B f₁ h1B, hG _ (by simp [G]), hG _ (by simp [G]), ← hc1, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    have hd : ∀ y : S → Z → ℝ, sdValue y f₀ - sdValue y f₁ = y s₀ z₀ - y s₀ z₁ := fun y => by
      rw [sdValue_oneState, EU_pointMass, EU_pointMass]
    have hB : ∀ (y : S → Z → ℝ) (f : Act S Z), y ∈ actEvent B f ↔
        sdValue y f₀ ≤ sdValue y f ∧ sdValue y f₁ ≤ sdValue y f := fun y f => by
      simp [actEvent, B]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => ?_).1 h1 x hx
    · have h3 := hd x
      rw [e, sub_self] at h3
      rw [ite_eq_left ((hB x f₀).2 ⟨le_rfl, by linarith⟩),
        ite_eq_left ((hB x f₁).2 ⟨by linarith, le_rfl⟩)] at h2
      linarith
    · have h4 := hc y hy
      rcases le_total (sdValue y f₀) (sdValue y f₁) with h5 | h5
      · rw [ite_eq_left ((hB y f₁).2 ⟨h5, le_rfl⟩)]
        split_ifs <;> linarith
      · rw [ite_eq_left ((hB y f₀).2 ⟨le_rfl, h5⟩)]
        split_ifs <;> linarith
  -- the normalization
  have hN : Nonempty (normUtilities S z₀) := by
    obtain ⟨y, -⟩ := exists_normalize (S := S) (z₀ := z₀) (x := fun _ z => if z = z₀ then 0 else 1)
      ⟨s₀, z₁, by simp [hz]⟩
    exact ⟨y⟩
  have hnorm : ∀ x : S → Z → ℝ, ∃ y : normUtilities S z₀, (∃ s z, x s z ≠ x s z₀) →
      ∃ κ > 0, ∀ s z, y.1 s z = κ * (x s z - x s z₀) := fun x => by
    by_cases hx : ∃ s z, x s z ≠ x s z₀
    · exact (exists_normalize hx).imp fun y hy _ => hy
    · exact ⟨hN.some, fun h' => absurd h' hx⟩
  choose φ hφ using hnorm
  have hiff : ∀ x ∈ s, c x ≠ 0 → ∀ (A : Finset (Act S Z)) (f : Act S Z),
      φ x ∈ normBest z₀ A f ↔ x ∈ actEvent A f := by
    intro x hx hcx A f
    obtain ⟨κ, hκ, hy⟩ := hφ x (hnc x hx hcx)
    have hy' : ∀ s z, (φ x).1 s z = κ * x s z + -(κ * x s z₀) := fun s z => by
      rw [hy]
      ring
    refine forall₂_congr fun g _ => ?_
    rw [sdValue_affine hy', sdValue_affine hy', add_le_add_iff_right, mul_le_mul_iff_right₀ hκ]
  let ν : Measure (normUtilities S z₀) :=
    ∑ x ∈ s, ENNReal.ofReal (c x) • Measure.dirac (φ x)
  have hν : ∀ T : Set (normUtilities S z₀), MeasurableSet T →
      ν T = ENNReal.ofReal (∑ x ∈ s with φ x ∈ T, c x) := by
    intro T hT
    rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun x hx => by
      split_ifs
      exacts [hc x hx, le_rfl]]
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.dirac_apply' _ hT]
    by_cases hx : φ x ∈ T
    · rw [Set.indicator_of_mem hx, ite_eq_left hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, mul_zero, ENNReal.ofReal_zero]
  have hν1 : IsProbabilityMeasure ν := ⟨by
    rw [hν _ MeasurableSet.univ]
    simp [hc1]⟩
  refine ⟨⟨ν, hν1⟩, fun x hx hxA => ?_⟩
  change ν _ = _
  rw [hν _ (isClosed_normBest z₀ x.1 x.2).measurableSet, hρ _ _ hxA, hG (actEvent x.1 x.2) (by
    simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    exact Or.inr (Or.inr ⟨x, ⟨hx, hxA⟩, rfl⟩)), Finset.sum_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hcy : c y = 0
  · simp only [hcy, ite_self]
  · simp only [hiff y hy hcy]

/-! ### The limit -/

/-- **A countably additive random state-dependent utility**, modulo ties: the axioms give a
probability measure on the normalized state-dependent utilities that represents `ρ` modulo ties. -/
theorem exists_normalized_measure [Nonempty S] {z₀ z₁ : Z} (hz : z₁ ≠ z₀) {ρ : SCF (Act S Z)}
    (h : LuAxioms ρ) : ∃ ν : Measure (normUtilities S z₀), IsProbabilityMeasure ν ∧
      ∀ A : Finset (Act S Z), ∀ f ∈ A,
        ν {x | ∀ g ∈ A, g ≠ f → sdValue x.1 g < sdValue x.1 f} ≤ ENNReal.ofReal (ρ.P A f) ∧
        ENNReal.ofReal (ρ.P A f) ≤ ν (normBest z₀ A f) := by
  classical
  have := compactSpace_normUtilities (S := S) z₀
  choose N hN using exists_normalized_finite hz h
  let U : Ultrafilter (Finset (Finset (Act S Z) × Act S Z)) := Ultrafilter.of atTop
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map N) (by simp)
  have hlim : Tendsto N U (nhds ν) := hν
  have hev : ∀ A : Finset (Act S Z), ∀ f ∈ A, ∀ᶠ i in (U : Filter _),
      (N i : Measure (normUtilities S z₀)) (normBest z₀ A f) = ENNReal.ofReal (ρ.P A f) := by
    intro A f hf
    refine (Ultrafilter.of_le (f := atTop)) ?_
    filter_upwards [eventually_ge_atTop {(A, f)}] with i hi
    exact hN i (A, f) (hi (Finset.mem_singleton_self _)) hf
  refine ⟨ν, inferInstance, fun A f hf => ⟨?_, ?_⟩⟩
  · refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
      (isOpen_normUnique z₀ A f)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hev A f hf] with i hi
    rw [← hi]
    refine measure_mono fun x hx g hg => ?_
    by_cases hgf : g = f
    exacts [hgf ▸ le_rfl, (hx g hg hgf).le]
  · refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (isClosed_normBest z₀ A f))
    refine le_limsup_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hev A f hf] with i hi
    exact hi.ge

/-! ### Sufficiency -/

/-- **Theorem 5.18, sufficiency of the axioms** (Strzalecki, p. 76), with our convention on ties:
for finite sets of states and prizes, with at least two prizes, a stochastic choice function over
acts that satisfies Regularity, Linearity, Extremeness, Mixture Continuity and Axioms 5.16 and 5.17
has an Anscombe-Aumann representation modulo ties, with a (countably additive) distribution over
posteriors. -/
theorem theorem_5_18_sufficiency [Nonempty S] [Nontrivial Z] {ρ : SCF (Act S Z)}
    (h : LuAxioms ρ) : ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)), AARep v μ ρ := by
  classical
  obtain ⟨z₁, z₀, hz⟩ := exists_pair_ne Z
  obtain ⟨ν, hν1, hν⟩ := exists_normalized_measure hz h
  -- almost all utilities are monotone in the preference over constant acts
  let T : Set (normUtilities S z₀) := {x | ∀ p q : Lottery Z,
    ρ.P {constAct S p, constAct S q} (constAct S p) = 1 → ∀ s, EU (x.1 s) q ≤ EU (x.1 s) p}
  have hT : ν Tᶜ = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨p, q, hpq, s, hs⟩ := hx
    let f : Act S Z := oneStateAct s p p
    let g : Act S Z := oneStateAct s p q
    have h1 : ρ.P {f, g} f = 1 := h.oneState hpq s p
    refine ⟨(normBest z₀ {f, g} f)ᶜ, mem_nhdsWithin_of_mem_nhds
      ((isClosed_normBest z₀ _ _).isOpen_compl.mem_nhds fun hb => ?_), ?_⟩
    · have h2 := hb g (by simp)
      have h3 := sdValue_oneState x.1 s p p q
      change sdValue x.1 f - sdValue x.1 g = _ at h3
      linarith
    · rw [prob_compl_eq_zero_iff (isClosed_normBest z₀ _ _).measurableSet]
      refine le_antisymm prob_le_one ?_
      have h2 := (hν {f, g} f (by simp)).2
      rwa [h1, ENNReal.ofReal_one] at h2
  have hTae : ∀ᵐ x ∂ν, x ∈ T := by
    rw [ae_iff]
    exact hT
  obtain ⟨x₀, hx₀⟩ := hTae.exists
  -- one of its components is the utility
  have hsome : ∀ x : normUtilities S z₀, ∃ s z, x.1 s z ≠ 0 := by
    intro x
    by_contra hn
    push Not at hn
    have h1 := x.2.2
    rw [show x.1 = 0 from funext fun s => funext (hn s), norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s₁, z₂, hs₁⟩ := hsome x₀
  let v : Z → ℝ := x₀.1 s₁
  have hv : ∃ x y, v x < v y := by
    have h0 : v z₀ = 0 := x₀.2.1 s₁
    rcases lt_or_gt_of_ne hs₁ with h1 | h1
    exacts [⟨z₂, z₀, h0.symm ▸ h1⟩, ⟨z₀, z₂, h0.symm ▸ h1⟩]
  obtain ⟨a₀, b₀, hab⟩ := id hv
  have hd : 0 < v b₀ - v a₀ := sub_pos.2 hab
  have hpref : ∀ p q : Lottery Z, EU v q < EU v p →
      ρ.P {constAct S p, constAct S q} (constAct S p) = 1 := by
    intro p q hpq
    obtain ⟨f, hf, h1⟩ := h.tastes {constAct S p, constAct S q} ⟨constAct S p, by simp⟩
      fun f hf => by
        rcases Finset.mem_insert.1 hf with rfl | hf
        exacts [⟨p, rfl⟩, ⟨q, Finset.mem_singleton.1 hf⟩]
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact h1
    · rw [Finset.mem_singleton.1 hf, Finset.pair_comm] at h1
      exact absurd (hx₀ q p h1 s₁) (not_le.2 hpq)
  -- the weights of the states
  let α : (S → Z → ℝ) → S → ℝ := fun x s => (x s b₀ - x s a₀) / (v b₀ - v a₀)
  have hα : ∀ x ∈ T, ∀ s, 0 ≤ α x.1 s ∧ ∃ b, ∀ z, x.1 s z = α x.1 s * v z + b := by
    intro x hx s
    obtain ⟨a, ha, b, hb⟩ := exists_affine_of_not_opposite hv fun p q hpq =>
      hx p q (hpref p q hpq) s
    have e : α x.1 s = a := by
      change (x.1 s b₀ - x.1 s a₀) / _ = a
      rw [hb, hb, div_eq_iff hd.ne']
      ring
    rw [e]
    exact ⟨ha, b, hb⟩
  have hαpos : ∀ x ∈ T, 0 < ∑ s, α x.1 s := by
    intro x hx
    obtain ⟨s, z, hsz⟩ := hsome x
    refine Finset.sum_pos' (fun s _ => (hα x hx s).1) ⟨s, Finset.mem_univ s,
      lt_of_le_of_ne (hα x hx s).1 fun e => hsz ?_⟩
    obtain ⟨b, hb⟩ := (hα x hx s).2
    have h1 := hb z₀
    rw [x.2.1 s, ← e, zero_mul, zero_add] at h1
    rw [hb z, ← e, ← h1, zero_mul, zero_add]
  -- the posterior
  obtain ⟨r, hr, hr'⟩ := isClosed_beliefSet.measurableSet.exists_measurable_proj
    ⟨_, (uniform_mem S).1⟩
  let θ : normUtilities S z₀ → S → ℝ := fun x s => α x.1 s / ∑ t, α x.1 t
  have hαm : ∀ s, Measurable fun x : normUtilities S z₀ => α x.1 s := fun s => by
    have h1 : ∀ z, Measurable fun x : normUtilities S z₀ => x.1 s z := fun z =>
      (measurable_pi_apply z).comp ((measurable_pi_apply s).comp measurable_subtype_coe)
    exact ((h1 b₀).sub (h1 a₀)).div_const _
  have hθ : Measurable θ := measurable_pi_iff.2 fun s =>
    (hαm s).div (Finset.measurable_fun_sum _ fun t _ => hαm t)
  have hψ : Measurable fun x => r (θ x) := hr.comp hθ
  have hval : ∀ x ∈ T, ∀ f g : Act S Z, aaValue v (r (θ x)) g ≤ aaValue v (r (θ x)) f ↔
      sdValue x.1 g ≤ sdValue x.1 f := by
    intro x hx f g
    have hS := hαpos x hx
    have h1 : θ x ∈ beliefSet S := ⟨fun s => div_nonneg (hα x hx s).1 hS.le, by
      change ∑ s, α x.1 s / _ = 1
      rw [← Finset.sum_div, div_self hS.ne']⟩
    have h2 : (r (θ x) : S → ℝ) = θ x := congrArg Subtype.val (hr' ⟨θ x, h1⟩)
    choose b hb using fun s => (hα x hx s).2
    have h3 : ∀ k : Act S Z, sdValue x.1 k =
        (∑ s, α x.1 s) * aaValue v (r (θ x)) k + ∑ s, b s := by
      intro k
      rw [h2, sdValue, aaValue, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show x.1 s = fun z => α x.1 s * v z + b s from funext (hb s), EU_affine, ← mul_assoc,
        mul_div_cancel₀ _ hS.ne']
    rw [h3, h3, add_le_add_iff_right, mul_le_mul_iff_right₀ hS]
  have hprob : IsProbabilityMeasure (ν.map fun x => r (θ x)) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 hν1
  refine ⟨v, ν.map fun x => r (θ x), hprob, hv, fun A f hf => ?_, fun A f hf => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (ρ.nonneg _ _) (le_trans ?_ (hν A f hf).1)
    rw [Measure.map_apply hψ (isOpen_uniqueBestBeliefs v A f).measurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hTae] with x hx hq g hg hne
    exact not_le.1 fun h' => absurd ((hval x hx g f).2 h') (not_le.2 (hq g hg hne))
  · refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ((hν A f hf).2.trans ?_)
    rw [Measure.map_apply hψ (isClosed_bestBeliefs v A f).measurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hTae] with x hx hq g hg
    exact (hval x hx f g).2 (hq g hg)

end Strzalecki.CitedResults
