/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiMenusExpectations.SubjectiveStates
import StrzaleckiStochasticRisk.ImproperUtility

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
