/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import StrzaleckiMenusExpectations.RationalExpectations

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
