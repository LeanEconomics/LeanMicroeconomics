/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Constructions.UnitInterval
import StrzaleckiCitedResults.LuSufficiency

/-!
# Definition 5.15 as printed

Strzalecki, *Stochastic Choice Theory*, Definition 5.15 (p. 76), without a convention on ties.

* As printed, `ρ(f, A) = μ{q : f is a best act in A}`. The probabilities of the acts in a menu add
  up to one, so ties must have probability zero. With at least three prizes two different lotteries
  are indifferent, so **no** stochastic choice function has such a representation
  (`definition_5_15_printed_false`). This is why Lu (2016) and this library need a convention.
* With two prizes there are such representations: `exists_aaRepPrinted`,
  `definition_5_15_instance`.
* A representation as printed is a representation with any tie-breaker (`AARepPrinted.tieRep`), so
  the axioms are necessary; that Axiom 4.16 is also necessary is `AARepPrinted.continuity`.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

variable {S Z : Type*} [Fintype S] {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}

/-! ### Ties have probability zero -/

/-- With a representation as printed, two different acts are indifferent with probability zero. -/
theorem AARepPrinted.tie_null (h : AARepPrinted v μ ρ) {f g : Act S Z} (hfg : f ≠ g) :
    μ {q | aaValue v q f = aaValue v q g} = 0 := by
  classical
  have := h.prob
  have hf : f ∈ ({f, g} : Finset (Act S Z)) := by simp
  have hg : g ∈ ({f, g} : Finset (Act S Z)) := by simp
  have h1 := ρ.sum_eq_one {f, g} ⟨f, hf⟩
  rw [Finset.sum_pair hfg, h.eq _ _ hf, h.eq _ _ hg] at h1
  have h2 := measureReal_union_add_inter (μ := μ) (s := bestBeliefs v {f, g} f)
    (isClosed_bestBeliefs v {f, g} g).measurableSet
  have h3 : bestBeliefs v {f, g} f ∪ bestBeliefs v {f, g} g = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    simp only [bestBeliefs, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and, and_true]
    exact le_total _ _
  rw [h3, probReal_univ, h1, add_eq_left, measureReal_eq_zero_iff] at h2
  refine measure_mono_null (fun q hq => ?_) h2
  have hq' : aaValue v q f = aaValue v q g := hq
  constructor <;> intro k hk <;> rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [le_rfl, (Finset.mem_singleton.1 hk) ▸ hq'.ge, hq'.le,
    (Finset.mem_singleton.1 hk) ▸ le_rfl]

/-- **Definition 5.15 is empty as printed if there are at least three prizes**: no stochastic choice
function over acts satisfies `ρ(f, A) = μ{q : f is a best act in A}` for all menus. Two different
lotteries with the same expected utility give two constant acts that are both chosen with
probability one. -/
theorem definition_5_15_printed_false [Nonempty S] (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z) :
    ¬ ∃ (v : Z → ℝ) (μ : Measure (beliefSet S)) (ρ : SCF (Act S Z)), AARepPrinted v μ ρ := by
  rintro ⟨v, μ, ρ, h⟩
  have := h.prob
  obtain ⟨p, q, hpq, he⟩ := claim_4_3_indifference h3 v
  have h1 := h.tie_null (constAct_injective.ne hpq : constAct S p ≠ constAct S q)
  have h2 : {b : beliefSet S | aaValue v b (constAct S p) = aaValue v b (constAct S q)} =
      Set.univ := Set.eq_univ_of_forall fun b => by
    rw [Set.mem_ofPred_eq, aaValue_const v b.2.2, aaValue_const v b.2.2, he]
  rw [h2, measure_univ] at h1
  exact one_ne_zero h1

/-- A representation modulo ties is a representation as printed if ties have probability zero. -/
theorem AARep.printed (h : AARep v μ ρ)
    (h0 : ∀ f g : Act S Z, f ≠ g → μ {q : beliefSet S | aaValue v q f = aaValue v q g} = 0) :
    AARepPrinted v μ ρ := by
  have := h.prob
  refine ⟨h.prob, fun A f hf => le_antisymm (h.upper A f hf) (le_trans ?_ (h.lower A f hf))⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h1 : ∀ᵐ q : beliefSet S ∂μ, ∀ g ∈ A, g ≠ f → aaValue v q g ≠ aaValue v q f := by
    refine (ae_ball_iff A.countable_toSet).2 fun g _ => ?_
    by_cases hgf : g = f
    · exact Eventually.of_forall fun q hne => absurd hgf hne
    · have h2 : ∀ᵐ q : beliefSet S ∂μ, aaValue v q g ≠ aaValue v q f := by
        rw [ae_iff]
        simpa using h0 g f hgf
      filter_upwards [h2] with q hq _ using hq
  filter_upwards [h1] with q hq hb g hg hne
  exact lt_of_le_of_ne (hb g hg) (hq g hg hne)

/-- If there are at least two prizes, the utility in a representation as printed is not constant.
-/
theorem AARepPrinted.nonconst [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ) :
    ∃ x y, v x < v y := by
  by_contra hn
  push Not at hn
  have := h.prob
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have h1 := h.tie_null (constAct_injective.ne (pointMass_injective.ne hxy) :
    constAct S (pointMass x) ≠ constAct S (pointMass y))
  have h2 : {b : beliefSet S | aaValue v b (constAct S (pointMass x)) =
      aaValue v b (constAct S (pointMass y))} = Set.univ := Set.eq_univ_of_forall fun b => by
    rw [Set.mem_ofPred_eq, aaValue_const v b.2.2, aaValue_const v b.2.2, EU_pointMass, EU_pointMass]
    exact le_antisymm (hn _ _) (hn _ _)
  rw [h2, measure_univ] at h1
  exact one_ne_zero h1

/-- A representation as printed is a representation modulo ties. -/
theorem AARepPrinted.aaRep [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ) :
    AARep v μ ρ := by
  have := h.prob
  exact ⟨h.prob, h.nonconst, fun A f hf => (h.eq A f hf).symm ▸
    measureReal_mono (uniqueBest_subset v A f), fun A f hf => (h.eq A f hf).le⟩

variable [Fintype Z]

/-- A representation as printed is a representation with any tie-breaker, because ties have
probability zero. -/
theorem AARepPrinted.tieRep [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ)
    {τ : SCF (Act S Z)} (hτ : IsTieBreaker v τ) : AATieRep v μ τ ρ := by
  have := h.prob
  obtain ⟨ρ', h'⟩ := exists_aaTieRep_of_tie h.nonconst μ hτ
  suffices e : ρ = ρ' by rw [e]; exact h'
  refine SCF.ext_of_mem fun A f hf => ?_
  have h1 : ∀ g ∈ A, ρ'.P A g ≤ ρ.P A g := fun g hg =>
    (h'.aaRep.upper A g hg).trans (h.eq A g hg).ge
  have h2 : ∑ g ∈ A, ρ'.P A g = ∑ g ∈ A, ρ.P A g := by
    rw [ρ.sum_eq_one A ⟨f, hf⟩, ρ'.sum_eq_one A ⟨f, hf⟩]
  exact ((Finset.sum_eq_sum_iff_of_le h1).1 h2 f hf).symm

/-! ### Axiom 4.16 -/

/-- The value of an act is Lipschitz in the probabilities, uniformly in the belief. -/
theorem abs_aaValue_sub_le (v : Z → ℝ) (q : beliefSet S) (f g : Act S Z) :
    |aaValue v q f - aaValue v q g| ≤ (∑ z, |v z|) * dist (actPoint f) (actPoint g) := by
  have h1 : ∀ s, |EU v (f s) - EU v (g s)| ≤ (∑ z, |v z|) * dist (actPoint f) (actPoint g) := by
    intro s
    rw [EU_eq_fintype, EU_eq_fintype, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : dist ((actPoint f s).1 z) ((actPoint g s).1 z) ≤ dist (actPoint f s) (actPoint g s) :=
      dist_le_pi_dist (actPoint f s).1 (actPoint g s).1 z
    exact h2.trans (dist_le_pi_dist (actPoint f) (actPoint g) s)
  rw [aaValue, aaValue, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ s ∈ Finset.univ, |q.1 s * EU v (f s) - q.1 s * EU v (g s)| ≤
      q.1 s * ((∑ z, |v z|) * dist (actPoint f) (actPoint g)) := fun s _ => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (q.2.1 s)]
    exact mul_le_mul_of_nonneg_left (h1 s) (q.2.1 s)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul, q.2.2, one_mul]

/-- The beliefs at which some act in `A` is better than all others by at least `η`. -/
def gapBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (η : ℝ) : Set (beliefSet S) :=
  {q | ∃ f ∈ A, ∀ g ∈ A, g ≠ f → aaValue v q g + η ≤ aaValue v q f}

omit [Fintype Z] in
theorem measurableSet_gapBeliefs (v : Z → ℝ) (A : Finset (Act S Z)) (η : ℝ) :
    MeasurableSet (gapBeliefs v A η) := by
  have e : gapBeliefs v A η =
      ⋃ f ∈ A, ⋂ g ∈ A, {q : beliefSet S | g ≠ f → aaValue v q g + η ≤ aaValue v q f} := by
    ext q
    simp [gapBeliefs]
  rw [e]
  refine A.measurableSet_biUnion fun f _ => A.measurableSet_biInter fun g _ => ?_
  by_cases h : g = f
  · simp [h]
  · simpa [h] using (isClosed_le ((continuous_aaValue v g).add continuous_const)
      (continuous_aaValue v f)).measurableSet

omit [Fintype Z] in
/-- If ties have probability zero, the best act is better by a small margin with a probability close
to one. -/
theorem AARepPrinted.exists_gap (h : AARepPrinted v μ ρ) {A : Finset (Act S Z)} (hA : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, μ.real (gapBeliefs v A η)ᶜ < ε := by
  have := h.prob
  have h1 : ∀ᵐ q : beliefSet S ∂μ, ∀ f ∈ A, ∀ g ∈ A, g ≠ f → aaValue v q g ≠ aaValue v q f := by
    refine (ae_ball_iff A.countable_toSet).2 fun f _ =>
      (ae_ball_iff A.countable_toSet).2 fun g _ => ?_
    by_cases hgf : g = f
    · exact Eventually.of_forall fun q hne => absurd hgf hne
    · have h2 : ∀ᵐ q : beliefSet S ∂μ, aaValue v q g ≠ aaValue v q f := by
        rw [ae_iff]
        simpa using h.tie_null hgf
      filter_upwards [h2] with q hq _ using hq
  have hanti : Antitone fun n : ℕ => (gapBeliefs v A (1 / ((n : ℝ) + 1)))ᶜ := by
    intro m n hmn
    refine Set.compl_subset_compl.2 fun q hq => ?_
    obtain ⟨f, hf, h2⟩ := hq
    exact ⟨f, hf, fun g hg hne => (add_le_add_right (Nat.one_div_le_one_div hmn) _).trans
      (h2 g hg hne)⟩
  have h2 := tendsto_measure_iInter_atTop (μ := μ)
    (fun n : ℕ => (measurableSet_gapBeliefs v A (1 / ((n : ℝ) + 1))).compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h3 : μ (⋂ n : ℕ, (gapBeliefs v A (1 / ((n : ℝ) + 1)))ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro q hq hq'
    obtain ⟨f, hf, hmax⟩ := A.exists_max_image (aaValue v q) hA
    have h4 : ∀ g ∈ A, g ≠ f → aaValue v q g < aaValue v q f := fun g hg hne =>
      lt_of_le_of_ne (hmax g hg) (hq' f hf g hg hne)
    have h5 : ∃ η > 0, ∀ g ∈ A, g ≠ f → aaValue v q g + η ≤ aaValue v q f := by
      classical
      rcases (A.erase f).eq_empty_or_nonempty with h6 | h6
      · refine ⟨1, one_pos, fun g hg hne => absurd (Finset.mem_erase.2 ⟨hne, hg⟩) ?_⟩
        rw [h6]
        exact Finset.notMem_empty g
      · obtain ⟨k, hk, hk'⟩ := (A.erase f).exists_max_image (aaValue v q) h6
        obtain ⟨hne, hkA⟩ := Finset.mem_erase.1 hk
        refine ⟨aaValue v q f - aaValue v q k, sub_pos.2 (h4 k hkA hne), fun g hg hg' => ?_⟩
        linarith [hk' g (Finset.mem_erase.2 ⟨hg', hg⟩)]
    obtain ⟨η, hη, h6⟩ := h5
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact Set.mem_iInter.1 hq n ⟨f, hf, fun g hg hne => by linarith [h6 g hg hne]⟩
  rw [h3] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn

omit [Fintype S] in
/-- An expected value is close to `c` if the function is close to `c` on the acts that are chosen.
-/
theorem abs_actExpect_sub_le (τ : SCF (Act S Z)) {A : Finset (Act S Z)} (hA : A.Nonempty)
    {φ : (S → ProbVector Z) → ℝ} {c ε : ℝ} (h : ∀ f ∈ A, |φ (actPoint f) - c| ≤ ε) :
    |actExpect τ A φ - c| ≤ ε := by
  have h1 : actExpect τ A φ - c = ∑ f ∈ A, τ.P A f * (φ (actPoint f) - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, τ.sum_eq_one A hA, one_mul]
    rfl
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ f ∈ A, |τ.P A f * (φ (actPoint f) - c)| ≤ τ.P A f * ε := fun f hf => by
    rw [abs_mul, abs_of_nonneg (τ.nonneg A f)]
    exact mul_le_mul_of_nonneg_left (h f hf) (τ.nonneg A f)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul, τ.sum_eq_one A hA, one_mul]

/-- **Axiom 4.16 is necessary** for a representation as printed. -/
theorem AARepPrinted.continuity [Nonempty S] [Nontrivial Z] (h : AARepPrinted v μ ρ) :
    ActContinuity ρ := by
  have := h.prob
  have := compactSpace_probVector (Z := Z)
  obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
  have ht := h.tieRep hτ
  intro A hA φ hφ ε hε
  obtain ⟨C, hC⟩ := exists_abs_le hφ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (actPoint hA.choose))
  obtain ⟨η, hη, hgap⟩ := h.exists_gap hA (ε := ε / (8 * (C + 1))) (by positivity)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hφ) (ε / 4) (by positivity)
  let K : ℝ := ∑ z, |v z|
  have hK : 0 ≤ K := Finset.sum_nonneg fun z _ => abs_nonneg _
  refine ⟨min δ (η / (4 * (K + 1))), lt_min hδ (by positivity), fun B hB h1 h2 => ?_⟩
  have hω : ∀ (q : beliefSet S) (f g : Act S Z),
      dist (actPoint f) (actPoint g) < min δ (η / (4 * (K + 1))) →
        |aaValue v q f - aaValue v q g| < η / 2 := by
    intro q f g hfg
    have h3 := hfg.trans_le (min_le_right _ _)
    refine (abs_aaValue_sub_le v q f g).trans_lt ?_
    calc K * dist (actPoint f) (actPoint g) ≤ (K + 1) * dist (actPoint f) (actPoint g) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (K + 1) * (η / (4 * (K + 1))) := mul_lt_mul_of_pos_left h3 (by linarith)
      _ = η / 4 := by field_simp
      _ < η / 2 := by linarith
  -- pointwise comparison
  have hpt : ∀ q : beliefSet S, |actExpect τ (maximizers (aaValue v q) B) φ -
      actExpect τ (maximizers (aaValue v q) A) φ| ≤
        ε / 4 + (gapBeliefs v A η)ᶜ.indicator (fun _ => 2 * C) q := by
    intro q
    have hMA := maximizers_nonempty (aaValue v q) hA
    have hMB := maximizers_nonempty (aaValue v q) hB
    by_cases hq : q ∈ gapBeliefs v A η
    · rw [Set.indicator_of_notMem (by simpa using hq), add_zero]
      obtain ⟨f, hf, hfg⟩ := hq
      have e : maximizers (aaValue v q) A = {f} := by
        ext g
        rw [mem_maximizers, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, h3⟩
          by_contra hne
          linarith [h3 f hf, hfg g hg hne]
        · rintro rfl
          refine ⟨hf, fun k hk => ?_⟩
          by_cases hkg : k = g
          exacts [hkg ▸ le_rfl, by linarith [hfg k hk hkg]]
      have e' : actExpect τ {f} φ = φ (actPoint f) := by
        have h3 := τ.sum_eq_one {f} ⟨f, Finset.mem_singleton_self f⟩
        rw [Finset.sum_singleton] at h3
        rw [actExpect, Finset.sum_singleton, h3, one_mul]
      rw [e, e']
      refine abs_actExpect_sub_le τ hMB fun k hk => ?_
      obtain ⟨hkB, hkmax⟩ := mem_maximizers.1 hk
      obtain ⟨g, hg, hgk⟩ := h2 k hkB
      obtain ⟨f', hf', hff'⟩ := h1 f hf
      have hgf : g = f := by
        by_contra hne
        have h3 := hfg g hg hne
        have h4 := (abs_lt.1 (hω q g k hgk)).1
        have h5 := (abs_lt.1 (hω q f f' hff')).2
        linarith [hkmax f' hf']
      rw [hgf] at hgk
      have h6 := hu (hgk.trans_le (min_le_left _ _))
      rw [dist_comm, Real.dist_eq] at h6
      exact h6.le
    · rw [Set.indicator_of_mem (by simpa using hq)]
      have h3 := abs_actExpect_le τ hMA hC
      have h4 := abs_actExpect_le τ hMB hC
      refine (abs_sub _ _).trans ?_
      linarith
  have hint : ∀ D : Finset (Act S Z), D.Nonempty →
      Integrable (fun q : beliefSet S => actExpect τ (maximizers (aaValue v q) D) φ) μ :=
    fun D hD => Integrable.of_bound
      (measurable_maximizers v D fun E => actExpect τ E φ).aestronglyMeasurable C
      (Eventually.of_forall fun q => abs_actExpect_le τ (maximizers_nonempty _ hD) hC)
  have hms := (measurableSet_gapBeliefs v A η).compl
  rw [ht.actExpect_eq, ht.actExpect_eq, ← integral_sub (hint B hB) (hint A hA)]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  refine (integral_mono ((hint B hB).sub (hint A hA)).abs ((integrable_const _).add
    ((integrable_const (2 * C)).indicator hms)) hpt).trans_lt ?_
  rw [integral_add' (integrable_const _) ((integrable_const (2 * C)).indicator hms),
    integral_indicator_const _ hms, integral_const, probReal_univ, one_smul, smul_eq_mul]
  have h7 : μ.real (gapBeliefs v A η)ᶜ * (2 * C) ≤ ε / (8 * (C + 1)) * (2 * (C + 1)) :=
    mul_le_mul hgap.le (by linarith) (by linarith) (by positivity)
  have h8 : ε / (8 * (C + 1)) * (2 * (C + 1)) = ε / 4 := by
    field_simp
    ring
  linarith

/-! ### Existence with two prizes -/

omit [Fintype Z] in
/-- **Representations as printed exist with two prizes**: if every prize is `x₀` or `x₁`, the
utility of `x₁` is larger, and `μ` gives probability zero to every set `{q : ∑ s, w(s) q(s) = 0}`
with `w ≠ 0`, then `(v, μ)` represents a stochastic choice function in the sense of Definition
5.15. -/
theorem exists_aaRepPrinted {x₀ x₁ : Z} (hZ : ∀ z, z = x₀ ∨ z = x₁) (hv : v x₀ < v x₁)
    [IsProbabilityMeasure μ] (hμ : ∀ w : S → ℝ, w ≠ 0 → μ {q | ∑ s, q.1 s * w s = 0} = 0) :
    ∃ ρ : SCF (Act S Z), AARepPrinted v μ ρ := by
  classical
  have : Finite Z := Finite.of_surjective (fun b : Bool => if b then x₁ else x₀) fun z => by
    rcases hZ z with rfl | rfl
    exacts [⟨false, by simp⟩, ⟨true, by simp⟩]
  have := Fintype.ofFinite Z
  obtain ⟨τ, ρ, h⟩ := exists_aaTieRep ⟨x₀, x₁, hv⟩ μ
  refine ⟨ρ, h.aaRep.printed fun f g hfg => ?_⟩
  have hne : x₀ ≠ x₁ := fun e => hv.ne (by rw [e])
  have hU : (Finset.univ : Finset Z) = {x₀, x₁} := by
    ext z
    simpa using hZ z
  have hEU : ∀ p : Lottery Z, EU v p = v x₀ + p.weights x₁ * (v x₁ - v x₀) := fun p => by
    have h1 := sum_weights p
    rw [hU, Finset.sum_pair hne] at h1
    rw [EU_eq_fintype, hU, Finset.sum_pair hne]
    linear_combination v x₀ * h1
  have hw : (fun s => EU v (f s) - EU v (g s)) ≠ 0 := fun e => hfg (funext fun s => by
    have h1 := congrFun e s
    simp only [hEU, Pi.zero_apply] at h1
    have h2 : (f s).weights x₁ = (g s).weights x₁ := by
      have h3 : ((f s).weights x₁ - (g s).weights x₁) * (v x₁ - v x₀) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (sub_pos.2 hv).ne')
    refine lottery_ext fun z => ?_
    rcases hZ z with rfl | rfl
    · have h3 := sum_weights (f s)
      have h4 := sum_weights (g s)
      rw [hU, Finset.sum_pair hne] at h3 h4
      linarith
    · exact h2)
  convert hμ _ hw using 2
  ext q
  simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rfl

/-- The belief over two states with probability `t` for `true`. -/
def boolBelief (t : unitInterval) : beliefSet Bool :=
  ⟨fun b => if b then (t : ℝ) else 1 - t, fun b => by
    cases b
    exacts [sub_nonneg.2 t.2.2, t.2.1], by simp⟩

theorem continuous_boolBelief : Continuous boolBelief := by
  refine continuous_induced_rng.2 (continuous_pi fun b => ?_)
  cases b
  · change Continuous fun t : unitInterval => 1 - (t : ℝ)
    fun_prop
  · exact continuous_subtype_val

/-- The distribution of `(t, 1 - t)` for uniform `t` gives probability zero to all hyperplanes. -/
theorem boolBelief_hyperplane (w : Bool → ℝ) (hw : w ≠ 0) :
    (volume.map boolBelief) {q : beliefSet Bool | ∑ s, q.1 s * w s = 0} = 0 := by
  have hc : IsClosed {q : beliefSet Bool | ∑ s, q.1 s * w s = 0} := by
    refine isClosed_eq (continuous_finsetSum _ fun s _ => ?_) continuous_const
    exact ((continuous_apply s).comp continuous_subtype_val).mul continuous_const
  rw [Measure.map_apply continuous_boolBelief.measurable hc.measurableSet]
  refine Set.Subsingleton.measure_zero (fun t ht t' ht' => ?_) _
  have h1 : (t : ℝ) * w true + (1 - t) * w false = 0 := by simpa [boolBelief] using ht
  have h2 : (t' : ℝ) * w true + (1 - t') * w false = 0 := by simpa [boolBelief] using ht'
  by_contra hne
  have h3 : ((t : ℝ) - t') * (w true - w false) = 0 := by linarith
  have h4 : w true = w false := sub_eq_zero.1
    ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => hne (Subtype.ext e)))
  have h5 : w false = 0 := by rw [h4] at h1; linarith
  exact hw (funext fun b => by cases b <;> simp [h4, h5])

/-- **An instance of Definition 5.15 as printed**: two states, two prizes with utilities `0` and
`1`, and the uniform distribution over the posterior probability of the first state. -/
theorem definition_5_15_instance : ∃ ρ : SCF (Act Bool Bool),
    AARepPrinted (fun z : Bool => if z then 1 else 0) (volume.map boolBelief) ρ := by
  have : IsProbabilityMeasure (volume.map boolBelief) :=
    (Measure.isProbabilityMeasure_map_iff continuous_boolBelief.measurable.aemeasurable).2
      inferInstance
  exact exists_aaRepPrinted (x₀ := false) (x₁ := true) (fun z => by cases z <;> simp) (by simp)
    boolBelief_hyperplane

end Strzalecki.CitedResults
