/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Support
import StrzaleckiMenusExpectations.DekelLipmanRustichini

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
