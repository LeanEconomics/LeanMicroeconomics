/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiCitedResults.PrintedRepresentation

/-!
# Theorem 5.18 (Lu)

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), for finite sets of states and prizes.

* `theorem_5_18_printed` is the statement as printed, with Definition 5.15 as printed: Regularity
  and Axioms 4.14-4.16, 5.16 and 5.17 hold iff there is an Anscombe-Aumann representation. It is
  true, but with three or more prizes both sides are false (`theorem_5_18_printed_empty`), so it
  has content only for two prizes.
* `theorem_5_18` is the version with our convention on ties, which has content for every number of
  prizes: Mixture Continuity (Axiom 4.18) replaces Axiom 4.16, sufficiency gives a representation
  modulo ties, necessity is shown for a tie-breaker, and `μ` and `v` are unique.
* Axioms 5.16 and 5.17 do not follow from the other axioms: `claim_5_3_needs_5_16`,
  `claim_5_3_needs_5_17`.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

variable {S Z : Type*} [Fintype S] [Fintype Z] {v : Z → ℝ} {μ : Measure (beliefSet S)}
  {ρ : SCF (Act S Z)}

/-! ### Axiom 4.16 excludes ties -/

/-- **Axiom 4.16 makes a representation modulo ties a representation as printed**: a small change
of the acts makes a best act the unique best act, so by continuity a best act is chosen at least
with the probability that it is best. -/
theorem AARep.printed_of_continuity (h : AARep v μ ρ) (hc : ActContinuity ρ) :
    AARepPrinted v μ ρ := by
  classical
  have := h.prob
  refine ⟨h.prob, fun A f hf => le_antisymm (h.upper A f hf) ?_⟩
  obtain ⟨x, y, hxy⟩ := h.nonconst
  -- a test function that is one at `f` and zero at the other acts
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ g ∈ A, g ≠ f → r ≤ dist (actPoint g) (actPoint f) := by
    have h1 : IsClosed (actPoint '' {g : Act S Z | g ∈ A ∧ g ≠ f}) :=
      ((A.finite_toSet.subset fun g hg => hg.1).image _).isClosed
    obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 h1.isOpen_compl (actPoint f) (by
      rintro ⟨g, hg, e⟩
      exact hg.2 (actPoint_injective e))
    exact ⟨r, hr, fun g hg hne => not_lt.1 fun hlt => h2 hlt ⟨g, ⟨hg, hne⟩, rfl⟩⟩
  let φ : (S → ProbVector Z) → ℝ := fun p => max 0 (1 - dist p (actPoint f) / r)
  have hφ : Continuous φ := continuous_const.max
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hφA : actExpect ρ A φ = ρ.P A f := by
    rw [actExpect, Finset.sum_eq_single_of_mem f hf fun g hg hne => ?_]
    · simp [φ]
    · have h1 : 1 ≤ dist (actPoint g) (actPoint f) / r := (one_le_div hr).2 (hball g hg hne)
      have h2 : φ (actPoint g) = 0 := max_eq_left (by linarith)
      rw [h2, mul_zero]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, hd⟩ := hc A ⟨f, hf⟩ φ hφ (η / 2) (by positivity)
  -- the perturbation
  let P : unitInterval → Act S Z → Act S Z := fun a g =>
    mixAct a g (constAct S (pointMass (if g = f then y else x)))
  have hP : ∀ g, Continuous fun a => dist (actPoint g) (actPoint (P a g)) := fun g =>
    continuous_const.dist (continuous_actPoint_mix g _)
  have hopen : IsOpen {a : unitInterval | ∀ g ∈ A,
      dist (actPoint g) (actPoint (P a g)) < min δ (η / 2 * r)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun g _ => isOpen_lt (hP g) continuous_const
  obtain ⟨a, ha, ha0, ha1⟩ := exists_interior_near_one hopen (by
    intro g _
    rw [show P 1 g = g from mixAct_one g _, dist_self]
    positivity)
  have hfB : P a f ∈ A.image (P a) := Finset.mem_image_of_mem _ hf
  have h1 := hd (A.image (P a)) ⟨_, hfB⟩
    (fun g hg => ⟨_, Finset.mem_image_of_mem _ hg, (ha g hg).trans_le (min_le_left _ _)⟩)
    (fun k hk => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨g, hg, (ha g hg).trans_le (min_le_left _ _)⟩)
  rw [hφA] at h1
  -- the perturbed act is the unique best act
  have h2 : μ.real (bestBeliefs v A f) ≤ ρ.P (A.image (P a)) (P a f) := by
    refine le_trans (measureReal_mono ?_) (h.lower _ _ hfB)
    intro q hq k hk hne
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk
    have hgf : g ≠ f := fun e => hne (by rw [e])
    simp only [P, hgf, ↓reduceIte, claim_5_3_linear, aaValue_const v q.2.2, EU_pointMass]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hq g hg) ha0.le)
      (mul_lt_mul_of_pos_left hxy (sub_pos.2 ha1))
  have h3 : 1 - η / 2 ≤ φ (actPoint (P a f)) := by
    refine le_max_of_le_right (sub_le_sub_left ?_ 1)
    rw [div_le_iff₀ hr, dist_comm]
    exact ((ha f hf).trans_le (min_le_right _ _)).le
  have h4 : ρ.P (A.image (P a)) (P a f) * φ (actPoint (P a f)) ≤ actExpect ρ (A.image (P a)) φ :=
    Finset.single_le_sum (f := fun k => ρ.P (A.image (P a)) k * φ (actPoint k))
      (fun k _ => mul_nonneg (ρ.nonneg _ _) (le_max_left _ _)) hfB
  have h5 := (abs_lt.1 h1).2
  have h6 := actProb_le_one ρ hfB
  have h7 := ρ.nonneg (A.image (P a)) (P a f)
  have h8 := mul_le_mul_of_nonneg_left h3 h7
  nlinarith

/-! ### One prize -/

omit [Fintype S] [Fintype Z] in
theorem subsingleton_act [Subsingleton Z] : Subsingleton (Act S Z) := by
  have := Fintype.ofFinite Z
  exact ⟨fun f g => funext fun s => lottery_ext fun z => by
    have h : ∀ p : Lottery Z, p.weights z = 1 := fun p => by
      have h1 := sum_weights p
      rwa [Fintype.sum_eq_single z fun y hy => absurd (Subsingleton.elim y z) hy] at h1
    rw [h, h]⟩

omit [Fintype S] [Fintype Z] in
theorem prob_eq_one_of_subsingleton [Subsingleton (Act S Z)] (ρ : SCF (Act S Z))
    {A : Finset (Act S Z)} {f : Act S Z} (hf : f ∈ A) : ρ.P A f = 1 :=
  prob_eq_one_of_zero ρ hf fun g _ hne => absurd (Subsingleton.elim g f) hne

/-- With at most one act all axioms hold. -/
theorem luAxiomsPrinted_of_subsingleton [Subsingleton (Act S Z)] (ρ : SCF (Act S Z)) :
    LuAxiomsPrinted ρ := by
  have h1 := fun (A : Finset (Act S Z)) (f : Act S Z) (hf : f ∈ A) =>
    prob_eq_one_of_subsingleton ρ hf
  have h3 : ∀ (A : Finset (Act S Z)) (f : Act S Z), f ∈ A → IsExtremeAct A f := fun A f hf => by
    have e : {g : Act S Z | g ∈ A ∧ g ≠ f} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg => hg.2 (Subsingleton.elim g f)
    refine ⟨hf, ?_⟩
    rw [e, Set.image_empty, convexHull_empty]
    exact Set.notMem_empty _
  refine ⟨fun A B hAB f hf => ?_, fun a _ _ A f hf k => ?_, (actExtremeness_iff ρ).2
    fun A f hf hne => absurd (h3 A f hf) hne, fun A hA φ _ ε hε => ⟨1, one_pos, fun B hB _ _ => ?_⟩,
    fun A f hf _ => h1 A f hf, fun A hA _ => hA.imp fun f hf => ⟨hf, h1 A f hf⟩⟩
  · rw [h1 A f hf, h1 B f (hAB hf)]
  · rw [h1 A f hf, h1 _ _ (mixAct_mem a hf (Finset.mem_singleton_self k))]
  · obtain ⟨f, hf⟩ := id hA
    have h2 : ∀ D : Finset (Act S Z), D.Nonempty →
        actExpect ρ D φ = φ (actPoint f) := fun D hD => by
      have h3 : ∀ g ∈ D, ρ.P D g * φ (actPoint g) = ρ.P D g * φ (actPoint f) := fun g _ => by
        rw [Subsingleton.elim g f]
      rw [actExpect, Finset.sum_congr rfl h3, ← Finset.sum_mul, ρ.sum_eq_one D hD, one_mul]
    rw [h2 B hB, h2 A hA, sub_self, abs_zero]
    exact hε

omit [Fintype Z] in
theorem aaRepPrinted_of_subsingleton [Nonempty S] [Subsingleton (Act S Z)] (v : Z → ℝ)
    (ρ : SCF (Act S Z)) : ∃ μ : Measure (beliefSet S), AARepPrinted v μ ρ := by
  obtain ⟨q⟩ := beliefSet_nonempty (S := S)
  refine ⟨Measure.dirac q, inferInstance, fun A f hf => ?_⟩
  have e : bestBeliefs v A f = Set.univ := Set.eq_univ_of_forall fun q g _ => by
    rw [Subsingleton.elim g f]
  rw [e, probReal_univ, prob_eq_one_of_subsingleton ρ hf]

/-! ### The theorem -/

/-- **Theorem 5.18 as printed** (Strzalecki, p. 76), for finite sets of states and prizes and with
Definition 5.15 as printed: a stochastic choice function over acts satisfies Regularity, Linearity,
Extremeness, Continuity, Axiom 5.16 and Axiom 5.17 iff it has an Anscombe-Aumann representation. See
`theorem_5_18_printed_empty` for what this says with three prizes. -/
theorem theorem_5_18_printed [Nonempty S] (ρ : SCF (Act S Z)) :
    LuAxiomsPrinted ρ ↔ ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)), AARepPrinted v μ ρ := by
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · have := subsingleton_act (S := S) (Z := Z)
    exact ⟨fun _ => ⟨0, aaRepPrinted_of_subsingleton 0 ρ⟩,
      fun _ => luAxiomsPrinted_of_subsingleton ρ⟩
  · constructor
    · intro h
      obtain ⟨v, μ, h1⟩ := theorem_5_18_sufficiency h.luAxioms
      exact ⟨v, μ, h1.printed_of_continuity h.continuity⟩
    · rintro ⟨v, μ, h⟩
      obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
      have h1 := theorem_5_18_necessity (h.tieRep hτ)
      exact ⟨h1.regularity, h1.linearity, h1.extremeness, h.continuity, h1.dominance, h1.tastes⟩

omit [Fintype Z] in
/-- **Theorem 5.18 as printed, uniqueness** (Strzalecki, p. 76): if there are at least two prizes,
`μ` is unique and `v` is cardinally unique. -/
theorem theorem_5_18_printed_unique [Nonempty S] [Nontrivial Z] {v' : Z → ℝ}
    {μ' : Measure (beliefSet S)} (h : AARepPrinted v μ ρ) (h' : AARepPrinted v' μ' ρ) :
    μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b :=
  theorem_5_18_unique h.aaRep h'.aaRep

/-- The axioms as printed are consistent for two prizes: they hold for the choice function of
`definition_5_15_instance`, in which posteriors are random. -/
theorem luAxiomsPrinted_instance : ∃ ρ : SCF (Act Bool Bool), LuAxiomsPrinted ρ ∧
    AARepPrinted (fun z : Bool => if z then 1 else 0) (volume.map boolBelief) ρ := by
  obtain ⟨ρ, h⟩ := definition_5_15_instance
  exact ⟨ρ, (theorem_5_18_printed ρ).2 ⟨_, _, h⟩, h⟩

/-- **With three prizes the axioms in Theorem 5.18 are inconsistent** as printed: Axiom 4.16 with
the other axioms excludes ties, but two different lotteries are always indifferent. -/
theorem theorem_5_18_printed_empty [Nonempty S] (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z)
    (ρ : SCF (Act S Z)) : ¬ LuAxiomsPrinted ρ := fun h => by
  obtain ⟨v, μ, h1⟩ := (theorem_5_18_printed ρ).1 h
  exact definition_5_15_printed_false h3 ⟨v, μ, ρ, h1⟩

/-- **Theorem 5.18** (Strzalecki, p. 76; Lu, 2016), with **our** convention on ties, for finite sets
of states and prizes and at least two prizes.

1. If `ρ` satisfies Regularity, Linearity, Extremeness, Mixture Continuity and Axioms 5.16 and 5.17,
   then it has an Anscombe-Aumann representation modulo ties.
2. Conversely, a representation with a tie-breaker satisfies these axioms and is a representation
   modulo ties, and it exists for every nonconstant utility and every distribution over posteriors.
3. In a representation modulo ties `μ` is unique and `v` is cardinally unique. -/
theorem theorem_5_18 (S Z : Type*) [Fintype S] [Fintype Z] [Nonempty S] [Nontrivial Z] :
    (∀ ρ : SCF (Act S Z), LuAxioms ρ → ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)), AARep v μ ρ) ∧
    (∀ (v : Z → ℝ) (μ : Measure (beliefSet S)) (τ ρ : SCF (Act S Z)), AATieRep v μ τ ρ →
      LuAxioms ρ ∧ AARep v μ ρ) ∧
    (∀ (v : Z → ℝ) (μ : Measure (beliefSet S)), (∃ x y, v x < v y) → IsProbabilityMeasure μ →
      ∃ τ ρ : SCF (Act S Z), AATieRep v μ τ ρ) ∧
    ∀ (v v' : Z → ℝ) (μ μ' : Measure (beliefSet S)) (ρ : SCF (Act S Z)), AARep v μ ρ →
      AARep v' μ' ρ → μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b :=
  ⟨fun _ h => theorem_5_18_sufficiency h, fun _ _ _ _ h => ⟨theorem_5_18_necessity h, h.aaRep⟩,
    fun _ μ hv _ => exists_aaTieRep hv μ, fun _ _ _ _ _ h h' => theorem_5_18_unique h h'⟩

/-! ### Axioms 5.16 and 5.17 are needed -/

omit [Fintype S] [Fintype Z] in
/-- The average of two stochastic choice functions. -/
noncomputable def averageSCF (ρ τ : SCF (Act S Z)) : SCF (Act S Z) where
  P A f := (ρ.P A f + τ.P A f) / 2
  nonneg A f := by linarith [ρ.nonneg A f, τ.nonneg A f]
  eq_zero A f hf := by rw [ρ.eq_zero A f hf, τ.eq_zero A f hf, add_zero, zero_div]
  sum_eq_one A hA := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ρ.sum_eq_one A hA, τ.sum_eq_one A hA]
    norm_num

omit [Fintype S] in
/-- All axioms but Axiom 5.17 are preserved by averages. -/
theorem averageSCF_axioms {ρ τ : SCF (Act S Z)} (h : LuAxioms ρ) (h' : LuAxioms τ) :
    Regularity (averageSCF ρ τ) ∧ ActLinearity (averageSCF ρ τ) ∧
      ActExtremeness (averageSCF ρ τ) ∧ ActMixtureContinuity (averageSCF ρ τ) ∧
      StateDominance (averageSCF ρ τ) := by
  refine ⟨fun A B hAB f hf => ?_, fun a h0 h1 A f hf k => ?_, (actExtremeness_iff _).2
    fun A f hf hne => ?_, fun A B hA hB φ hφ => ?_, fun A f hf hs => ?_⟩
  · change (_ + _) / 2 ≤ (_ + _) / 2
    linarith [h.regularity A B hAB f hf, h'.regularity A B hAB f hf]
  · change (_ + _) / 2 = (_ + _) / 2
    rw [h.linearity a h0 h1 A f hf k, h'.linearity a h0 h1 A f hf k]
  · change (_ + _) / 2 = _
    rw [(actExtremeness_iff ρ).1 h.extremeness A f hf hne,
      (actExtremeness_iff τ).1 h'.extremeness A f hf hne, add_zero, zero_div]
  · have e : ∀ D : Finset (Act S Z), actExpect (averageSCF ρ τ) D φ =
        (actExpect ρ D φ + actExpect τ D φ) / 2 := fun D => by
      rw [actExpect, actExpect, actExpect, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      change (_ + _) / 2 * _ = _
      ring
    simp only [e]
    exact ((h.mixtureContinuity A B hA hB φ hφ).add
      (h'.mixtureContinuity A B hA hB φ hφ)).div_const 2
  · have h1 : ∀ s, ρ.P (constMenu A s) (constAct S (f s)) = 1 ∧
        τ.P (constMenu A s) (constAct S (f s)) = 1 := fun s => by
      have h2 : (_ + _) / 2 = (1 : ℝ) := hs s
      have h3 := actProb_le_one ρ (constMenu_mem hf s)
      have h4 := actProb_le_one τ (constMenu_mem hf s)
      constructor <;> linarith
    change (_ + _) / 2 = (1 : ℝ)
    rw [h.dominance A f hf fun s => (h1 s).1, h'.dominance A f hf fun s => (h1 s).2]
    norm_num

omit [Fintype S] in
/-- **Axiom 5.17 does not follow from the other axioms** (Strzalecki, p. 76): if the utility is `v`
or `-v` with probability one half each, all other axioms hold, but tastes are random. -/
theorem claim_5_3_needs_5_17 [Finite S] [Nonempty S] [Nontrivial Z] : ∃ ρ : SCF (Act S Z),
    Regularity ρ ∧ ActLinearity ρ ∧ ActExtremeness ρ ∧ ActMixtureContinuity ρ ∧
      StateDominance ρ ∧ ¬ DeterministicTastes ρ := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  let v : Z → ℝ := fun z => if z = y then 1 else 0
  have hvx : v x = 0 := ite_eq_right hxy
  have hvy : v y = 1 := ite_eq_left rfl
  obtain ⟨ρ, h⟩ := exists_tieBreaker (S := S) v
  obtain ⟨τ, h'⟩ := exists_tieBreaker (S := S) (-v)
  obtain ⟨h1, h2, h3, h4, h5⟩ := averageSCF_axioms h.axioms h'.axioms
  refine ⟨averageSCF ρ τ, h1, h2, h3, h4, h5, fun h6 => ?_⟩
  let X : Act S Z := constAct S (pointMass x)
  let Y : Act S Z := constAct S (pointMass y)
  have hX : X ∈ ({X, Y} : Finset (Act S Z)) := by simp
  have hY : Y ∈ ({X, Y} : Finset (Act S Z)) := by simp
  have e1 : ρ.P {X, Y} X = 0 := h.respects _ _ (by
    rw [EU_pointMass, EU_pointMass, hvx, hvy]
    exact one_pos) _ hY hX
  have e2 : τ.P {X, Y} Y = 0 := h'.respects _ _ (by
    rw [EU_pointMass, EU_pointMass, Pi.neg_apply, Pi.neg_apply, hvx, hvy]
    norm_num) _ hX hY
  obtain ⟨f, hf, h7⟩ := h6 {X, Y} ⟨X, hX⟩ fun f hf => by
    rcases Finset.mem_insert.1 hf with rfl | hf
    exacts [⟨_, rfl⟩, ⟨_, Finset.mem_singleton.1 hf⟩]
  have h8 : (ρ.P {X, Y} f + τ.P {X, Y} f) / 2 = 1 := h7
  have h9 := actProb_le_one ρ hf
  have h10 := actProb_le_one τ hf
  rcases Finset.mem_insert.1 hf with rfl | hf
  · linarith
  · rw [Finset.mem_singleton.1 hf] at h8 h9 h10
    linarith

/-- **Axiom 5.16 does not follow from the other axioms** (Strzalecki, p. 76): a deterministic
choice rule with a state-dependent utility satisfies all other axioms, also Axiom 5.17. -/
theorem claim_5_3_needs_5_16 : ∃ ρ : SCF (Act Bool Bool),
    Regularity ρ ∧ ActLinearity ρ ∧ ActExtremeness ρ ∧ ActMixtureContinuity ρ ∧
      DeterministicTastes ρ ∧ ¬ StateDominance ρ := by
  classical
  let v : Bool → ℝ := fun z => if z then 1 else 0
  -- twice the utility in the first state minus the utility in the second one
  let l : (Bool → Bool →₀ ℝ) →ₗ[ℝ] ℝ :=
    (2 : ℝ) • (Finsupp.linearCombination ℝ v).comp (LinearMap.proj true) -
      (Finsupp.linearCombination ℝ v).comp (LinearMap.proj false)
  have hl : ∀ f : Act Bool Bool, l (actVec f) = 2 * EU v (f true) - EU v (f false) := fun f => rfl
  have hL : Separates (l :: actList Bool v) := fun f g h =>
    separates_actList v f g fun k hk => h k (List.mem_cons_of_mem _ hk)
  refine ⟨lexSCF hL, lexSCF_regularity hL, lexSCF_linearity hL, lexSCF_extremeness hL,
    lexSCF_mixtureContinuity hL, lexSCF_tastes hL, fun h => ?_⟩
  have hv1 : EU v (pointMass true) = 1 := by rw [EU_pointMass]; rfl
  have hv0 : EU v (pointMass false) = 0 := by rw [EU_pointMass]; rfl
  let f : Act Bool Bool := fun _ => pointMass true
  let g : Act Bool Bool := fun s => pointMass s
  have hgf : g ≠ f := fun e => by
    have h1 := congrArg (EU v) (congrFun e false)
    rw [show g false = pointMass false from rfl, show f false = pointMass true from rfl, hv0,
      hv1] at h1
    exact zero_ne_one h1
  have h1 := isLexBest_of_one hL (h {f, g} f (by simp) fun s => lexSCF_one hL
    ⟨constMenu_mem (by simp) s, fun k hk hne => Or.inl ?_⟩)
  · have h2 := h1.2 g (by simp) hgf
    refine lexLT_asymm h2 (Or.inl ?_)
    rw [hl, hl]
    simp only [f, g, hv1, hv0]
    norm_num
  · obtain ⟨k', hk', rfl⟩ := mem_constMenu.1 hk
    rcases Finset.mem_insert.1 hk' with rfl | hk'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hk'] at hne ⊢
      cases s
      · rw [hl, hl]
        simp only [f, g, constAct, hv1, hv0]
        norm_num
      · exact absurd rfl hne

end Strzalecki.CitedResults
