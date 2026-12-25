/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Compactness.Compact
import StrzaleckiRandomUtility.Regularity
import StrzaleckiStochasticRisk.BorelDominance
import StrzaleckiStochasticRisk.MachinaRepresentation

/-!
# Deliberate randomization

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (pp. 59-60): the text around Proposition 4.26.

* The two-lottery story of p. 59: `ρ(p, {p, q})` is the weight that maximizes `V` on the segment
  between `p` and `q` (`claim_4_7_binary`), and what quasi-concavity says about large weights on the
  better lottery (`claim_4_7_large_weight`, `claim_4_7_large_weight_printed_false`).
* `claim_4_7_exists`: every weakly continuous and strictly monotone `V` has a Machina stochastic
  choice function.
* `claim_4_7_not_regular`: the violation of Regularity of p. 60, for every continuous `V` with a
  strict interior optimum on some segment, and `claim_4_7_not_regular_instance`, a concrete `V`.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-- The preference represented by `V`. -/
def utilityPreference (V : BorelLottery a b → ℝ) (p q : BorelLottery a b) : Prop := V q ≤ V p

/-- `V` is **strictly FOSD-monotone**: strict dominance gives strictly larger values. -/
def StrictFOSDMonotone (V : BorelLottery a b → ℝ) : Prop :=
  ∀ p q, BorelStrictFOSD p q → V q < V p

theorem utilityPreference_isPreference (V : BorelLottery a b → ℝ) :
    CE.Foundations.IsPreference (utilityPreference V) :=
  ⟨fun p q => le_total (V q) (V p), fun _ _ _ h h' => le_trans h' h⟩

theorem StrictFOSDMonotone.fosdMonotone {V : BorelLottery a b → ℝ} (hV : StrictFOSDMonotone V) :
    FOSDMonotone (utilityPreference V) := by
  refine ⟨fun p q h => ?_, fun p q h => ⟨(hV p q h).le, not_le.2 (hV p q h)⟩⟩
  by_cases hpq : p = q
  · exact le_of_eq (congrArg V hpq.symm)
  · exact (hV p q (borelStrictFOSD_iff_ne.2 ⟨h, hpq⟩)).le

/-- `V` gives a Machina representation of `ρ` iff the average choice from every menu maximizes `V`
over the convex hull of the menu. -/
theorem machinaRep_utility_iff {V : BorelLottery a b → ℝ} (hV : StrictFOSDMonotone V)
    {ρ : RandomUtility.SCF (BorelLottery a b)} : MachinaRep ρ (utilityPreference V) ↔
      ∀ A : RandomUtility.Menu (BorelLottery a b), ∀ q ∈ mixtureHull A.1,
        V q ≤ V (averageChoice ρ A) :=
  ⟨fun h => h.best, fun h => ⟨utilityPreference_isPreference V, hV.fosdMonotone, h⟩⟩

/-! ### Two lotteries -/

open Classical in
/-- The average choice from `{p, q}`, `p ≠ q`, is `t p + (1 - t) q` with `t = ρ(p, {p, q})`. -/
theorem averageChoice_pair (ρ : RandomUtility.SCF (BorelLottery a b)) {p q : BorelLottery a b}
    (hpq : p ≠ q) : averageChoice ρ ⟨{p, q}, Finset.insert_nonempty _ _⟩ =
      borelMix ⟨ρ.P {p, q} p, ρ.nonneg _ _, ρ.le_one _ _⟩ p q := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_averageChoice ρ _ (borel_integrable_of_monotone hu),
    integral_borelMix _ _ _ (borel_integrable_of_monotone hu), Finset.sum_pair hpq]
  change _ = ρ.P {p, q} p * _ + (1 - ρ.P {p, q} p) * _
  rw [show 1 - ρ.P {p, q} p = ρ.P {p, q} q by linarith [ρ.pair_add hpq]]

open Classical in
/-- **The mental coin** (Strzalecki, p. 59): if `V` represents the preference in a Machina
representation of `ρ`, then `α* = ρ(p, {p, q})` maximizes `V(α p + (1 - α) q)` over `[0, 1]`. -/
theorem claim_4_7_binary {V : BorelLottery a b → ℝ} {ρ : RandomUtility.SCF (BorelLottery a b)}
    (h : MachinaRep ρ (utilityPreference V)) {p q : BorelLottery a b} (hpq : p ≠ q)
    (t : unitInterval) : V (borelMix t p q) ≤
      V (borelMix ⟨ρ.P {p, q} p, ρ.nonneg _ _, ρ.le_one _ _⟩ p q) := by
  rw [← averageChoice_pair ρ hpq]
  exact h.best _ _ (mem_mixtureHull_pair.2 ⟨t, rfl⟩)

/-- `V` is **quasi-concave**: a mixture is at least as good as the worse of the two lotteries. -/
def BorelQuasiconcave (V : BorelLottery a b → ℝ) : Prop :=
  ∀ (p q : BorelLottery a b) (t : unitInterval), min (V p) (V q) ≤ V (borelMix t p q)

theorem borelMix_borelMix_left (s t : unitInterval) (p q : BorelLottery a b) :
    borelMix s p (borelMix t p q) =
      borelMix ⟨s + (1 - s) * t, add_nonneg s.2.1 (mul_nonneg (sub_nonneg.2 s.2.2) t.2.1), by
        nlinarith [s.2.2, t.2.2, mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 t.2.2)]⟩ p q := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
    integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
    integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
  change _ = ((s : ℝ) + (1 - s) * t) * _ + (1 - ((s : ℝ) + (1 - s) * t)) * _
  ring

/-- **Large weights on the better lottery** (Strzalecki, p. 59). Let `V` be quasi-concave and
`V(p) > V(q)`. If the mixture with weight `s` on `p` is weakly better than both lotteries, then so
is every mixture with a larger weight. -/
theorem claim_4_7_large_weight {V : BorelLottery a b → ℝ} (hV : BorelQuasiconcave V)
    {p q : BorelLottery a b} (hpq : V q < V p) {s t : unitInterval} (hst : (s : ℝ) ≤ t)
    (hs : V p ≤ V (borelMix s p q)) :
    V p ≤ V (borelMix t p q) ∧ V q ≤ V (borelMix t p q) := by
  suffices h : V p ≤ V (borelMix t p q) from ⟨h, hpq.le.trans h⟩
  rcases eq_or_lt_of_le s.2.2 with h1 | h1
  · have h2 : t = s := Subtype.ext (le_antisymm (h1 ▸ t.2.2) hst)
    rwa [h2]
  · have hpos : 0 < 1 - (s : ℝ) := sub_pos.2 h1
    let r : unitInterval := ⟨(t - s) / (1 - s), div_nonneg (sub_nonneg.2 hst) hpos.le,
      (div_le_one hpos).2 (by linarith [t.2.2])⟩
    have h2 : borelMix r p (borelMix s p q) = borelMix t p q := by
      rw [borelMix_borelMix_left]
      congr 1
      refine Subtype.ext ?_
      change ((t : ℝ) - s) / (1 - s) + (1 - (t - s) / (1 - s)) * s = t
      field_simp
      ring
    rw [← h2]
    exact (le_min le_rfl hs).trans (hV p (borelMix s p q) r)

/-- The mean of a Borel lottery. -/
noncomputable def borelMean (p : BorelLottery a b) : ℝ :=
  ∫ z : Set.Icc a b, (z : ℝ) ∂(p : Measure (Set.Icc a b))

theorem borelMean_mix (t : unitInterval) (p q : BorelLottery a b) :
    borelMean (borelMix t p q) = t * borelMean p + (1 - t) * borelMean q :=
  integral_borelMix t p q (borel_integrable_of_monotone fun _ _ h => h)

/-- **"As long as `α` is large enough" fails without an interior optimum** (Strzalecki, p. 59).
Quasi-concavity and `V(p) > V(q)` alone do not make the mixture with a large weight `α < 1` on `p`
as good as `p`: for the mean, which is strictly monotone and quasi-concave, only `α = 1` does. -/
theorem claim_4_7_large_weight_printed_false (hab : a < b) :
    ∃ (V : BorelLottery a b → ℝ) (p q : BorelLottery a b), BorelQuasiconcave V ∧
      StrictFOSDMonotone V ∧ V q < V p ∧
      ∀ t : unitInterval, (t : ℝ) < 1 → V (borelMix t p q) < V p := by
  have hpq := borelPoint_strict (a := a) (b := b) (y := ⟨a, le_rfl, hab.le⟩)
    (z := ⟨b, hab.le, le_rfl⟩) (Subtype.mk_lt_mk.2 hab)
  refine ⟨borelMean, borelPoint ⟨b, hab.le, le_rfl⟩, borelPoint ⟨a, le_rfl, hab.le⟩,
    fun p q t => ?_, fun p q h => h.mean_lt, hpq.mean_lt, fun t ht => ?_⟩
  · rw [borelMean_mix]
    nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 (min_le_left (borelMean p) (borelMean q))),
      mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (min_le_right (borelMean p) (borelMean q)))]
  · have h : borelMean (borelPoint ⟨a, le_rfl, hab.le⟩ : BorelLottery a b) <
        borelMean (borelPoint ⟨b, hab.le, le_rfl⟩) := hpq.mean_lt
    rw [borelMean_mix]
    nlinarith [mul_pos (sub_pos.2 ht) (sub_pos.2 h)]

/-! ### Existence for continuous utilities -/

theorem borel_integrable_of_continuous {u : Set.Icc a b → ℝ} (hu : Continuous u)
    (p : BorelLottery a b) : Integrable u (p : Measure (Set.Icc a b)) :=
  (BoundedContinuousFunction.mkOfCompact ⟨u, hu⟩).integrable _

/-- Mixing is jointly continuous for weak convergence. -/
theorem continuous_borelMix : Continuous fun x : unitInterval × BorelLottery a b × BorelLottery a b
    => borelMix x.1 x.2.1 x.2.2 := by
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2 fun f => ?_
  have h : ∀ x : unitInterval × BorelLottery a b × BorelLottery a b,
      ∫ z, f z ∂(borelMix x.1 x.2.1 x.2.2 : Measure (Set.Icc a b)) =
        x.1 * ∫ z, f z ∂(x.2.1 : Measure (Set.Icc a b)) +
          (1 - x.1) * ∫ z, f z ∂(x.2.2 : Measure (Set.Icc a b)) := fun x =>
    integral_borelMix _ _ _ (borel_integrable_of_continuous f.continuous)
  simp only [h]
  have hf := ProbabilityMeasure.continuous_integral_continuousMap f
  have h1 : Continuous fun x : unitInterval × BorelLottery a b × BorelLottery a b => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact (h1.mul (hf.comp (continuous_fst.comp continuous_snd))).add
    ((continuous_const.sub h1).mul (hf.comp (continuous_snd.comp continuous_snd)))

/-- The convex hull of a finite set of lotteries is compact for weak convergence. -/
theorem isCompact_mixtureHull (A : Finset (BorelLottery a b)) : IsCompact (mixtureHull A) := by
  classical
  let K : Set (A → ℝ) := {w | (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1}
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)) ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · change IsClosed {w : A → ℝ | ∀ q, 0 ≤ w q}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)
      · exact isClosed_eq (continuous_finsetSum _ fun q _ => continuous_apply q) continuous_const
    · intro w hw
      refine ⟨hw.1, fun q => ?_⟩
      have h := Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ q)
      rwa [hw.2] at h
  have h0 : ∀ w : K, ∀ q ∈ A,
      0 ≤ (fun q => if h : q ∈ A then w.1 ⟨q, h⟩ else 0) q := by
    intro w q hq
    simpa only [hq, ↓reduceDIte] using w.2.1 ⟨q, hq⟩
  have hsum : ∀ (w : K) (g : BorelLottery a b → ℝ),
      ∑ q ∈ A, (if h : q ∈ A then w.1 ⟨q, h⟩ else 0) * g q = ∑ q : A, w.1 q * g q := by
    intro w g
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun q _ => by simp only [q.2, ↓reduceDIte]
  have h1 : ∀ w : K,
      ∑ q ∈ A, (fun q => if h : q ∈ A then w.1 ⟨q, h⟩ else 0) q = 1 := by
    intro w
    have h := hsum w fun _ => 1
    simp only [mul_one] at h
    exact h.trans w.2.2
  let Φ : K → BorelLottery a b := fun w =>
    ⟨weightedSum _ A, weightedSum_isProbabilityMeasure (h0 w) (h1 w)⟩
  have hΦ : Continuous Φ := by
    refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2 fun f => ?_
    have h : ∀ w, ∫ z, f z ∂(Φ w : Measure (Set.Icc a b)) =
        ∑ q : A, w.1 q * ∫ z, f z ∂(q.1 : Measure (Set.Icc a b)) := fun w =>
      (integral_weightedSum (h0 w) (borel_integrable_of_continuous f.continuous)).trans
        (hsum w fun q => ∫ z, f z ∂(q : Measure (Set.Icc a b)))
    simp only [h]
    exact continuous_finsetSum _ fun q _ =>
      ((continuous_apply q).comp continuous_subtype_val).mul continuous_const
  have hrange : mixtureHull A = Set.range Φ := by
    ext r
    constructor
    · rintro ⟨w, hw0, hw1, hw⟩
      refine ⟨⟨fun q => w q, fun q => hw0 q q.2, ?_⟩, ProbabilityMeasure.toMeasure_injective ?_⟩
      · exact (Finset.sum_coe_sort A w).trans hw1
      · rw [hw]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceDIte]
    · rintro ⟨w, rfl⟩
      exact ⟨_, h0 w, h1 w, rfl⟩
  rw [hrange]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact isCompact_range hΦ

/-- **Machina's model exists for every continuous utility** (Strzalecki, p. 59): if `V` is
continuous for weak convergence and strictly FOSD-monotone, then some stochastic choice function has
a Machina representation by `V`; in particular Rational Mixing is satisfiable. -/
theorem claim_4_7_exists {V : BorelLottery a b → ℝ} (hc : Continuous V)
    (hV : StrictFOSDMonotone V) :
    ∃ ρ : RandomUtility.SCF (BorelLottery a b), MachinaRep ρ (utilityPreference V) := by
  have h : ∀ A : RandomUtility.Menu (BorelLottery a b), ∃ r ∈ mixtureHull A.1,
      ∀ q ∈ mixtureHull A.1, V q ≤ V r := fun A =>
    (isCompact_mixtureHull A.1).exists_isMaxOn
      ⟨_, subset_mixtureHull A.2.choose_spec⟩ hc.continuousOn
  choose r hr hmax using h
  obtain ⟨ρ, hρ⟩ := exists_scf_averageChoice r hr
  refine ⟨ρ, (machinaRep_utility_iff hV).2 fun A q hq => ?_⟩
  rw [hρ A]
  exact hmax A q hq

/-! ### Regularity fails -/

theorem borelFOSD_point_left (hab : a ≤ b) (p : BorelLottery a b) :
    BorelFOSD p (borelPoint ⟨a, le_rfl, hab⟩) := by
  intro u hu
  rw [integral_borelPoint]
  have h := integral_mono (μ := (p : Measure (Set.Icc a b))) (integrable_const (u ⟨a, le_rfl, hab⟩))
    (borel_integrable_of_monotone hu p) fun z => hu z.2.1
  simpa using h

/-- **Machina's model violates Regularity** (Strzalecki, p. 60). Let `V` be continuous for weak
convergence and strictly FOSD-monotone, and suppose that on the segment between two different
lotteries `p` and `q` the unique optimum is `r* = α p + (1 - α) q` with `0 < α < 1`. Then no
stochastic choice function with a Machina representation by `V` is regular: for a lottery `r'` that
is close to `r*` and strictly dominated by it, `ρ(p, {p, q, r'}) = α > ρ(p, {p, r'})`. -/
theorem claim_4_7_not_regular {V : BorelLottery a b → ℝ} (hc : Continuous V)
    (hV : StrictFOSDMonotone V) {ρ : RandomUtility.SCF (BorelLottery a b)}
    (h : MachinaRep ρ (utilityPreference V)) {p q : BorelLottery a b} (hpq : p ≠ q)
    {α : unitInterval} (h0 : 0 < (α : ℝ)) (h1 : (α : ℝ) < 1)
    (hopt : ∀ t : unitInterval, t ≠ α → V (borelMix t p q) < V (borelMix α p q)) :
    ¬ RandomUtility.Regularity ρ := by
  classical
  intro hreg
  obtain ⟨z⟩ := p.nonempty
  have hab : a ≤ b := z.2.1.trans z.2.2
  let d : BorelLottery a b := borelPoint ⟨a, le_rfl, hab⟩
  let r := borelMix α p q
  -- the optimum strictly dominates the worst prize
  have hrd : BorelStrictFOSD r d := by
    by_cases hp : p = d
    · have hq : BorelStrictFOSD q d :=
        borelStrictFOSD_iff_ne.2 ⟨borelFOSD_point_left hab q, fun hq => hpq (hp.trans hq.symm)⟩
      have h2 := borelMix_strict_right h1 hq p
      have h3 : borelMix α p d = d := by
        rw [hp]
        exact borelMix_self _ _
      rw [h3] at h2
      exact h2
    · have hp' : BorelStrictFOSD p d := borelStrictFOSD_iff_ne.2 ⟨borelFOSD_point_left hab p, hp⟩
      exact (borelMix_strict_left h0 hp' q).trans_right fun u hu => by
        rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
        have h2 := borelFOSD_point_left hab q u hu
        have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1.le)
        change ∫ z, u z ∂(d : Measure (Set.Icc a b)) ≤ _
        change (1 - (α : ℝ)) * ∫ z, u z ∂(d : Measure (Set.Icc a b)) ≤ _ at h3
        linarith
  -- dominated lotteries near the optimum
  let r' : unitInterval → BorelLottery a b := fun e => borelMix e d r
  have hr'c : Continuous r' :=
    continuous_borelMix.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : unitInterval => (d, r)))
  have hr'0 : r' 0 = r := borelMix_zero _ _
  have hnear : ∀ᶠ e in nhds (0 : unitInterval), ∀ t ∈ Set.Icc α 1,
      V (borelMix t p (r' e)) < V (r' e) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hF : Continuous fun x : unitInterval × unitInterval => V (borelMix x.2 p (r' x.1)) :=
      hc.comp (continuous_borelMix.comp
        (continuous_snd.prodMk (continuous_const.prodMk (hr'c.comp continuous_fst))))
    have hG : Continuous fun x : unitInterval × unitInterval => V (r' x.1) :=
      hc.comp (hr'c.comp continuous_fst)
    refine hF.continuousAt.eventually_lt hG.continuousAt ?_
    change V (borelMix t p (r' 0)) < V (r' 0)
    rw [hr'0, borelMix_borelMix_left]
    refine hopt _ fun he => ?_
    have h2 : (t : ℝ) + (1 - t) * α = α := congrArg Subtype.val he
    have h3 : (α : ℝ) ≤ t := ht.1
    nlinarith [mul_pos (h0.trans_le h3) (sub_pos.2 h1)]
  obtain ⟨e, he0, he⟩ : ∃ e : unitInterval, 0 < (e : ℝ) ∧
      ∀ t ∈ Set.Icc α 1, V (borelMix t p (r' e)) < V (r' e) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have hm : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨⟨min (ε / 2) 1, hm.le, min_le_right _ _⟩, hm, hball ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |min (ε / 2) 1 - 0| < ε
    rw [sub_zero, abs_of_pos hm]
    exact (min_le_left _ _).trans_lt (by linarith)
  let s := r' e
  have hs : ∀ t ∈ Set.Icc α 1, V (borelMix t p s) < V s := he
  have hrs : BorelStrictFOSD r s := by
    have h2 := borelMix_strict_left he0 hrd r
    rwa [borelMix_self] at h2
  have hps : p ≠ s := by
    intro h2
    have h3 := hs 1 ⟨α.2.2, le_rfl⟩
    rw [borelMix_one, ← h2] at h3
    exact lt_irrefl _ h3
  -- from `{p, s}` the lottery `p` is chosen with probability below `α`
  have hlow : ρ.P {p, s} p < α := by
    by_contra hge
    have h2 := claim_4_7_binary h hps 0
    rw [borelMix_zero] at h2
    exact absurd (hs ⟨ρ.P {p, s} p, ρ.nonneg _ _, ρ.le_one _ _⟩ ⟨not_lt.1 hge, ρ.le_one _ _⟩)
      (not_lt.2 h2)
  have huniq : ∀ t : unitInterval, V r ≤ V (borelMix t p q) → t = α := fun t ht => by
    by_contra hne
    exact absurd (hopt t hne) (not_lt.2 ht)
  have hqs : q ≠ s := by
    intro h2
    have h3 := huniq _ (claim_4_7_binary h hpq α)
    have h4 : ρ.P {p, q} p = α := congrArg Subtype.val h3
    rw [h2] at h4
    exact hlow.ne h4
  -- from `{p, q, s}` the lottery `p` is chosen with probability `α`
  let A : RandomUtility.Menu (BorelLottery a b) := ⟨{p, q, s}, Finset.insert_nonempty _ _⟩
  have hpA : p ∈ mixtureHull A.1 := subset_mixtureHull (by simp [A])
  have hqA : q ∈ mixtureHull A.1 := subset_mixtureHull (by simp [A])
  have hrA : r ∈ mixtureHull A.1 := borelMix_mem_mixtureHull hpA hqA α
  have hp_not : p ∉ ({q, s} : Finset (BorelLottery a b)) := by simp [hpq, hps]
  have hsum : ρ.P A.1 p + (ρ.P A.1 q + ρ.P A.1 s) = 1 := by
    have h2 := ρ.sum_eq_one A.1 A.2
    rwa [show A.1 = insert p {q, s} from rfl, Finset.sum_insert hp_not,
      Finset.sum_pair hqs] at h2
  have havg : ∀ u : Set.Icc a b → ℝ, Monotone u →
      ∫ z, u z ∂(averageChoice ρ A : Measure (Set.Icc a b)) =
        ρ.P A.1 p * ∫ z, u z ∂(p : Measure (Set.Icc a b)) +
          (ρ.P A.1 q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) +
            ρ.P A.1 s * ∫ z, u z ∂(s : Measure (Set.Icc a b))) := by
    intro u hu
    rw [integral_averageChoice ρ A (borel_integrable_of_monotone hu),
      show ∑ q' ∈ A.1, ρ.P A.1 q' * ∫ z, u z ∂(q' : Measure (Set.Icc a b)) =
        ∑ q' ∈ insert p {q, s}, ρ.P A.1 q' * ∫ z, u z ∂(q' : Measure (Set.Icc a b)) from rfl,
      Finset.sum_insert hp_not, Finset.sum_pair hqs]
  have hP0 := ρ.nonneg A.1 p
  have hQ0 := ρ.nonneg A.1 q
  have hS0 := ρ.nonneg A.1 s
  -- moving the weight of `s` to the optimum
  let t : unitInterval := ⟨ρ.P A.1 p + ρ.P A.1 s * α, add_nonneg hP0 (mul_nonneg hS0 h0.le), by
    nlinarith [mul_nonneg hS0 (sub_nonneg.2 h1.le)]⟩
  have htA : borelMix t p q ∈ mixtureHull A.1 := borelMix_mem_mixtureHull hpA hqA t
  have hdiff : ∀ u : Set.Icc a b → ℝ, Monotone u →
      ∫ z, u z ∂(borelMix t p q : Measure (Set.Icc a b)) =
        ∫ z, u z ∂(averageChoice ρ A : Measure (Set.Icc a b)) +
          ρ.P A.1 s * (∫ z, u z ∂(r : Measure (Set.Icc a b)) -
            ∫ z, u z ∂(s : Measure (Set.Icc a b))) := by
    intro u hu
    rw [havg u hu, integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
      integral_borelMix α _ _ (borel_integrable_of_monotone hu)]
    change (ρ.P A.1 p + ρ.P A.1 s * α) * _ + (1 - (ρ.P A.1 p + ρ.P A.1 s * α)) * _ = _
    rw [show ρ.P A.1 q = 1 - ρ.P A.1 p - ρ.P A.1 s by linarith]
    ring
  have hS : ρ.P A.1 s = 0 := by
    by_contra hne
    have hpos : 0 < ρ.P A.1 s := lt_of_le_of_ne hS0 (Ne.symm hne)
    obtain ⟨h2, u, hu, h3⟩ := borelStrictFOSD_iff_lt.1 hrs
    have h4 : BorelStrictFOSD (borelMix t p q) (averageChoice ρ A) := by
      refine borelStrictFOSD_iff_lt.2 ⟨fun v hv => ?_, u, hu, ?_⟩
      · rw [hdiff v hv]
        exact le_add_of_nonneg_right (mul_nonneg hpos.le (sub_nonneg.2 (h2 v hv)))
      · rw [hdiff u hu]
        exact lt_add_of_pos_right _ (mul_pos hpos (sub_pos.2 h3))
    exact absurd (h.best A _ htA) (not_le.2 (hV _ _ h4))
  have hmix : averageChoice ρ A = borelMix t p q := borel_ext_of_integral fun u hu => by
    rw [hdiff u hu, hS, zero_mul, add_zero]
  have ht : t = α := huniq t (by
    rw [← hmix]
    exact h.best A r hrA)
  have hhigh : ρ.P A.1 p = α := by
    have h2 : ρ.P A.1 p + ρ.P A.1 s * α = α := congrArg Subtype.val ht
    rwa [hS, zero_mul, add_zero] at h2
  have h2 : ρ.P A.1 p ≤ ρ.P {p, s} p := by
    refine hreg {p, s} A.1 (fun x hx => ?_) p (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [A]
  linarith

/-! ### A concrete preference -/

/-- The second moment of a Borel lottery. -/
noncomputable def borelSecondMoment (p : BorelLottery a b) : ℝ :=
  ∫ z : Set.Icc a b, (z : ℝ) ^ 2 ∂(p : Measure (Set.Icc a b))

/-- A nonlinear utility for prizes in `[0, 1]`: the mean times the second moment. -/
noncomputable def momentUtility (p : BorelLottery 0 1) : ℝ := borelMean p * borelSecondMoment p

theorem momentUtility_continuous : Continuous momentUtility := by
  have h1 : Continuous fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) := continuous_subtype_val
  have h2 : Continuous fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) ^ 2 := h1.pow 2
  have h3 : Continuous (borelMean (a := 0) (b := 1)) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨_, h1⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
  have h4 : Continuous (borelSecondMoment (a := 0) (b := 1)) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨_, h2⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
  exact h3.mul h4

theorem monotone_sq_unit : Monotone fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) ^ 2 :=
  fun x _ hxy => pow_le_pow_left₀ x.2.1 hxy 2

theorem momentUtility_strict : StrictFOSDMonotone momentUtility := by
  intro p q h
  have h1 : borelMean q < borelMean p := h.mean_lt
  have h2 : borelSecondMoment q ≤ borelSecondMoment p := h.1 _ monotone_sq_unit
  have hq0 : 0 ≤ borelMean q := integral_nonneg fun z => z.2.1
  have hq1 : 0 ≤ borelSecondMoment q := integral_nonneg fun z => sq_nonneg _
  have hp : 0 < borelSecondMoment p := by
    -- `2 m z - m² ≤ z²` with `m` the mean
    have hid : Monotone fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) := fun _ _ hxy => hxy
    have hi := borel_integrable_of_monotone hid p
    have h3 := integral_mono (μ := (p : Measure (Set.Icc (0 : ℝ) 1)))
      ((hi.const_mul (2 * borelMean p)).sub (integrable_const (borelMean p ^ 2)))
      (borel_integrable_of_monotone monotone_sq_unit p)
      fun z => by
        change 2 * borelMean p * (z : ℝ) - borelMean p ^ 2 ≤ (z : ℝ) ^ 2
        nlinarith [sq_nonneg ((z : ℝ) - borelMean p)]
    have h4 : ∫ z : Set.Icc (0 : ℝ) 1, (2 * borelMean p * (z : ℝ) - borelMean p ^ 2)
        ∂(p : Measure (Set.Icc (0 : ℝ) 1)) = 2 * borelMean p * borelMean p - borelMean p ^ 2 := by
      rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
      simp [borelMean]
    have h5 : 2 * borelMean p * borelMean p - borelMean p ^ 2 ≤ borelSecondMoment p := h4 ▸ h3
    nlinarith [hq0.trans_lt h1]
  change borelMean q * borelSecondMoment q < borelMean p * borelSecondMoment p
  calc borelMean q * borelSecondMoment q ≤ borelMean q * borelSecondMoment p :=
        mul_le_mul_of_nonneg_left h2 hq0
    _ < _ := mul_lt_mul_of_pos_right h1 hp

/-- **A preference with a point of strict convexity** (Strzalecki, p. 60). With prizes in `[0, 1]`
and `V` the mean times the second moment, let `p` be the sure prize `1/2` and `q` the lottery that
gives `1` with probability `7/20` and `0` otherwise. The unique optimum on the segment has weight
`7/12` on `p`; some stochastic choice function has a Machina representation by `V`; and every such
function satisfies Rational Mixing and violates Regularity. -/
theorem claim_4_7_not_regular_instance :
    (∃ ρ : RandomUtility.SCF (BorelLottery 0 1), MachinaRep ρ (utilityPreference momentUtility)) ∧
    (∀ ρ : RandomUtility.SCF (BorelLottery 0 1), MachinaRep ρ (utilityPreference momentUtility) →
      RationalMixing ρ ∧ ¬ RandomUtility.Regularity ρ) ∧
    ∃ p q : BorelLottery 0 1, p ≠ q ∧ ∀ t : unitInterval, (t : ℝ) ≠ 7 / 12 →
      momentUtility (borelMix t p q) <
        momentUtility (borelMix ⟨7 / 12, by norm_num, by norm_num⟩ p q) := by
  let p : BorelLottery 0 1 := borelPoint ⟨1 / 2, by norm_num, by norm_num⟩
  let q : BorelLottery 0 1 := borelMix ⟨7 / 20, by norm_num, by norm_num⟩
    (borelPoint ⟨1, by norm_num, by norm_num⟩) (borelPoint ⟨0, by norm_num, by norm_num⟩)
  have hsq : ∀ (t : unitInterval) (x y : BorelLottery 0 1), borelSecondMoment (borelMix t x y) =
      t * borelSecondMoment x + (1 - t) * borelSecondMoment y := fun t x y =>
    integral_borelMix t x y (borel_integrable_of_monotone monotone_sq_unit)
  have hp1 : borelMean p = 1 / 2 := integral_borelPoint _ _
  have hp2 : borelSecondMoment p = 1 / 4 :=
    (integral_borelPoint _ fun z => (z : ℝ) ^ 2).trans (by norm_num)
  have hq1 : borelMean q = 7 / 20 := by
    refine (borelMean_mix _ _ _).trans ?_
    rw [borelMean, borelMean, integral_borelPoint, integral_borelPoint]
    norm_num
  have hq2 : borelSecondMoment q = 7 / 20 := by
    refine (hsq _ _ _).trans ?_
    rw [borelSecondMoment, borelSecondMoment, integral_borelPoint _ fun z => (z : ℝ) ^ 2,
      integral_borelPoint _ fun z => (z : ℝ) ^ 2]
    norm_num
  have hval : ∀ t : unitInterval, momentUtility (borelMix t p q) =
      (7 / 20 + 3 / 20 * t) * (7 / 20 - 1 / 10 * t) := by
    intro t
    rw [momentUtility, borelMean_mix, hsq, hp1, hp2, hq1, hq2]
    ring
  have hpq : p ≠ q := by
    intro h
    rw [h, hq1] at hp1
    norm_num at hp1
  have hopt : ∀ t : unitInterval, (t : ℝ) ≠ 7 / 12 → momentUtility (borelMix t p q) <
      momentUtility (borelMix ⟨7 / 12, by norm_num, by norm_num⟩ p q) := by
    intro t ht
    rw [hval, hval]
    have h : 0 < ((t : ℝ) - 7 / 12) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 ht)
    change _ < (7 / 20 + 3 / 20 * (7 / 12 : ℝ)) * (7 / 20 - 1 / 10 * (7 / 12))
    nlinarith
  refine ⟨claim_4_7_exists momentUtility_continuous momentUtility_strict, fun ρ h =>
    ⟨h.rationalMixing, claim_4_7_not_regular momentUtility_continuous momentUtility_strict h hpq
      (α := ⟨7 / 12, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) fun t ht =>
        hopt t fun he => ht (Subtype.ext he)⟩, p, q, hpq, hopt⟩

end Strzalecki.StochasticRisk
