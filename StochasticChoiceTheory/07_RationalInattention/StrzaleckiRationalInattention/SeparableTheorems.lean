/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.Separable

/-!
# Characterizations of UPS and PS costs

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (p. 91).

* `proposition_6_10`: a cost function with finite values that is Blackwell-monotone and lower
  semicontinuous for every prior is UPS iff it is indifferent to sequential learning. The book
  states this result only roughly (†); finiteness and lower semicontinuity are our conditions.
* `proposition_6_12`: under the same conditions and normalization, `c` is PS iff it is indifferent
  to randomization. The module `PriorDependence` proves that the conditions are needed
  (`proposition_6_12_printed_false`, `proposition_6_12_lsc_needed`).

The proofs are elementary. For sequential learning `-L(q)` is the cost of full information at the
belief `q`. For randomization fix the prior `p` and a small `ε > 0`; the law `probeLaw` has the
belief `q` with probability `ε` and otherwise a vertex of the simplex, and its cost is `ε D(q, p)`
plus a constant. In both cases the function obtained is convex because the cost is
Blackwell-monotone, lower semicontinuous because the cost is, and then continuous
(`continuousOn_of_convexOn_lsc`), as the simplex is a polytope.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Convex functions on the simplex -/

/-- **A convex and lower semicontinuous function on a simplex is continuous**, also on the boundary
(the case of the simplex in the theorem of Gale, Klee and Rockafellar). -/
theorem continuousOn_of_convexOn_lsc {φ : (S → ℝ) → ℝ} (h : ConvexOn ℝ (beliefSet S) φ)
    (h' : LowerSemicontinuousOn φ (beliefSet S)) : ContinuousOn φ (beliefSet S) := by
  intro q₀ hq₀
  let η : (S → ℝ) → ℝ := fun q => ∑ s, max (q₀ s - q s) 0 / q₀ s
  have hη : Continuous η := continuous_finsetSum _ fun s _ =>
    ((continuous_const.sub (continuous_apply s)).max continuous_const).div_const _
  have hη0 : η q₀ = 0 := by simp [η]
  have hnn : ∀ (q : S → ℝ) (s : S), 0 ≤ max (q₀ s - q s) 0 / q₀ s := fun q s =>
    div_nonneg (le_max_right _ _) (hq₀.1 s)
  have hηnn : ∀ q, 0 ≤ η q := fun q => Finset.sum_nonneg fun s _ => hnn q s
  let U : (S → ℝ) → ℝ := fun q =>
    (1 - η q) * φ q₀ + ∑ s, (q s - (1 - η q) * q₀ s) * φ (certainty s)
  have hU : Continuous U := ((continuous_const.sub hη).mul continuous_const).add
    (continuous_finsetSum _ fun s _ => ((continuous_apply s).sub
      ((continuous_const.sub hη).mul continuous_const)).mul continuous_const)
  have hU0 : U q₀ = φ q₀ := by simp [U, hη0]
  have hle : ∀ q ∈ beliefSet S, η q ≤ 1 → φ q ≤ U q := by
    intro q hq h1
    have h2 : ∀ s, 0 ≤ q s - (1 - η q) * q₀ s := by
      intro s
      rcases (hq₀.1 s).eq_or_lt with h3 | h3
      · rw [← h3, mul_zero, sub_zero]
        exact hq.1 s
      · have h4 : max (q₀ s - q s) 0 / q₀ s ≤ η q :=
          Finset.single_le_sum (f := fun s => max (q₀ s - q s) 0 / q₀ s) (fun s _ => hnn q s)
            (Finset.mem_univ s)
        rw [div_le_iff₀ h3] at h4
        have h5 := le_max_left (q₀ s - q s) 0
        linarith
    have h3 := h.map_sum_le (t := Finset.univ)
      (w := fun o : Option S => o.elim (1 - η q) fun s => q s - (1 - η q) * q₀ s)
      (p := fun o : Option S => o.elim q₀ fun s => certainty s) (fun o _ => by
        cases o
        · exact sub_nonneg.2 h1
        · exact h2 _) (by
        rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hq₀.2]
        ring) fun o _ => by
        cases o
        · exact hq₀
        · exact certainty_mem _
    rw [Fintype.sum_option, Fintype.sum_option] at h3
    simp only [Option.elim, smul_eq_mul] at h3
    have h4 : (1 - η q) • q₀ + ∑ s, (q s - (1 - η q) * q₀ s) • certainty s = q := by
      rw [sum_smul_certainty fun s => q s - (1 - η q) * q₀ s]
      funext s
      simp
    rwa [h4] at h3
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.2 ⟨h' q₀ hq₀, fun y hy => ?_⟩
  have h1 : ∀ᶠ q in 𝓝[beliefSet S] q₀, η q < 1 :=
    (hη.tendsto q₀).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by rw [hη0]; norm_num)
  have h2 : ∀ᶠ q in 𝓝[beliefSet S] q₀, U q < y :=
    (hU.tendsto q₀).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by rwa [hU0])
  filter_upwards [h1, h2, self_mem_nhdsWithin] with q h3 h4 hq
  exact (hle q hq h3.le).trans_lt h4

/-! ### From finite support to all laws -/

/-- If a finite and Blackwell-monotone cost that is lower semicontinuous for the prior `p` is the
integral of a continuous function `G` for all laws with finite support, then it is for all laws. -/
theorem cost_eq_of_finite {c : CostFunction S} (hfin : FiniteCost c) (hmon : BlackwellMonotone c)
    (hlsc : LscOnPriors c) {p : beliefSet S} {G : (S → ℝ) → ℝ} (hG : ContinuousOn G (beliefSet S))
    (h : ∀ (n : ℕ) (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (q : Fin n → beliefSet S),
      barycenter (finiteBeliefLaw w hw q) = p →
        (c (finiteBeliefLaw w hw q)).toReal = expect (finiteBeliefLaw w hw q) G)
    {μ : Law S} (hμ : barycenter μ = p) : (c μ).toReal = expect μ G := by
  obtain ⟨n, w, hw, q, h1, h2⟩ := exists_finite_approximation μ
  have hb : ∀ k, barycenter (finiteBeliefLaw (w k) (hw k) (q k)) = p := fun k =>
    (h1 k).barycenter_eq.symm.trans hμ
  have h3 := tendsto_law_iff.1 h2 G hG
  refine le_antisymm ?_ (le_of_tendsto' h3 fun k => ?_)
  · by_contra hlt
    obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hlt)
    have h4 : ENNReal.ofReal t < c μ := by
      rcases le_or_gt 0 t with h0 | h0
      · rwa [ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin μ)]
      · rw [ENNReal.ofReal_of_nonpos h0.le]
        by_contra h5
        rw [not_lt, le_zero_iff] at h5
        have h6 : expect μ G < 0 := ht1.trans h0
        have h7 : ∀ k, 0 ≤ expect (finiteBeliefLaw (w k) (hw k) (q k)) G := fun k => by
          rw [← h _ _ _ _ (hb k)]
          exact ENNReal.toReal_nonneg
        exact absurd (ge_of_tendsto' h3 h7) (not_le.2 h6)
    have h5 : Tendsto (fun k => finiteBeliefLaw (w k) (hw k) (q k)) atTop
        (𝓝[{μ | barycenter μ = p}] μ) :=
      tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall hb⟩
    obtain ⟨k, h6, h7⟩ := ((h5.eventually (hlsc p μ hμ _ h4)).and
      (h3.eventually_lt_const ht1)).exists
    rw [← h _ _ _ _ (hb k)] at h7
    rcases le_or_gt 0 t with h0 | h0
    · exact lt_asymm ((ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin _)).1 h6) h7
    · exact absurd (h7.trans h0) (not_lt.2 ENNReal.toReal_nonneg)
  · rw [← h _ _ _ _ (hb k)]
    exact ENNReal.toReal_mono (hfin μ) (hmon _ _ (h1 k))

/-! ### The probing law -/

open Classical in
/-- The affine projection of `Δ(S)` onto the face of the beliefs that are zero wherever `p` is: the
mass outside of the support of `p` is distributed according to `p`. -/
noncomputable def faceProj (p q : S → ℝ) (s : S) : ℝ :=
  (if p s = 0 then 0 else q s) + (∑ t, if p t = 0 then q t else 0) * p s

theorem faceProj_mem {p q : S → ℝ} (hp : p ∈ beliefSet S) (hq : q ∈ beliefSet S) :
    faceProj p q ∈ beliefSet S := by
  classical
  have h0 : 0 ≤ ∑ t, if p t = 0 then q t else 0 := Finset.sum_nonneg fun t _ => by
    split_ifs
    · exact hq.1 t
    · exact le_rfl
  refine ⟨fun s => add_nonneg ?_ (mul_nonneg h0 (hp.1 s)), ?_⟩
  · split_ifs
    · exact le_rfl
    · exact hq.1 s
  · simp only [faceProj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one, ← Finset.sum_add_distrib, ← hq.2]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · exact zero_add _
    · exact add_zero _

theorem faceProj_eq_zero {p q : S → ℝ} {s : S} (h : p s = 0) : faceProj p q s = 0 := by
  classical
  rw [faceProj, h, mul_zero, add_zero]
  exact ite_eq_left rfl

/-- The projection does not move the beliefs that are zero wherever `p` is. -/
theorem faceProj_eq_self {p q : S → ℝ} (h : ∀ s, p s = 0 → q s = 0) : faceProj p q = q := by
  classical
  funext s
  have h1 : ∑ t, (if p t = 0 then q t else 0) = 0 := Finset.sum_eq_zero fun t _ => by
    split_ifs with ht
    · exact h t ht
    · rfl
  rw [faceProj, h1, zero_mul, add_zero]
  split_ifs with hs
  · exact (h s hs).symm
  · rfl

theorem faceProj_combination (p q r : S → ℝ) (a b : ℝ) (s : S) :
    faceProj p (a • q + b • r) s = a * faceProj p q s + b * faceProj p r s := by
  classical
  have h1 : ∑ t, (if p t = 0 then (a • q + b • r) t else 0) =
      a * ∑ t, (if p t = 0 then q t else 0) + b * ∑ t, if p t = 0 then r t else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rfl
    · ring
  rw [faceProj, h1, faceProj, faceProj]
  split_ifs
  · ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem continuous_faceProj (p : S → ℝ) (s : S) : Continuous fun q => faceProj p q s := by
  classical
  have h1 : ∀ t, Continuous fun q : S → ℝ => if p t = 0 then q t else 0 := fun t => by
    split_ifs
    · exact continuous_apply t
    · exact continuous_const
  have h2 : Continuous fun q : S → ℝ => if p s = 0 then 0 else q s := by
    split_ifs
    · exact continuous_const
    · exact continuous_apply s
  exact h2.add ((continuous_finsetSum _ fun t _ => h1 t).mul continuous_const)

/-- There is `ε ∈ (0, 1]` below all positive probabilities of `p`. -/
theorem exists_probe_size (p : S → ℝ) (hp : p ∈ beliefSet S) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ s, p s ≠ 0 → ε ≤ p s := by
  classical
  let T := insert 1 ((Finset.univ.filter fun s => p s ≠ 0).image p)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hT, (Finset.lt_min'_iff _ _).2 fun x hx => ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun s hs => Finset.min'_le _ _ ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact lt_of_le_of_ne (hp.1 s) (Finset.mem_filter.1 hs).2.symm
  · exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem p (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩))

/-- The weights of the probing law. -/
noncomputable def probeWeight (p : S → ℝ) (ε : ℝ) (q : S → ℝ) (o : Option S) : ℝ :=
  o.elim ε fun s => p s - ε * faceProj p q s

theorem probeWeight_mem {p q : S → ℝ} (hp : p ∈ beliefSet S) (hq : q ∈ beliefSet S) {ε : ℝ}
    (h0 : 0 < ε) (h : ∀ s, p s ≠ 0 → ε ≤ p s) : probeWeight p ε q ∈ beliefSet (Option S) := by
  have h1 := faceProj_mem hp hq
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact h0.le
    | some s =>
      by_cases hs : p s = 0
      · simp only [probeWeight, Option.elim, faceProj_eq_zero hs, hs]
        simp
      · have h2 := mul_le_mul_of_nonneg_left (beliefSet_le_one h1 s) h0.le
        have h3 := h s hs
        simp only [probeWeight, Option.elim]
        linarith
  · rw [Fintype.sum_option]
    simp only [probeWeight, Option.elim]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1.2, hp.2]
    ring

/-- The **probing law** at the prior `p`: the belief `q` (projected to the face of `p`) has the
probability `ε`, the remaining probability is on the vertices, and the mean is `p`. -/
noncomputable def probeLaw (p : beliefSet S) (ε : ℝ) (h0 : 0 < ε)
    (h : ∀ s, (p : S → ℝ) s ≠ 0 → ε ≤ (p : S → ℝ) s) (q : beliefSet S) : Law S :=
  finiteBeliefLaw (probeWeight p ε q) (probeWeight_mem p.2 q.2 h0 h)
    fun o => o.elim ⟨faceProj p q, faceProj_mem p.2 q.2⟩ fun s => ⟨certainty s, certainty_mem s⟩

variable {p : beliefSet S} {ε : ℝ} (h0 : 0 < ε) (hε : ∀ s, (p : S → ℝ) s ≠ 0 → ε ≤ (p : S → ℝ) s)

theorem expect_probeLaw (q : beliefSet S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (probeLaw p ε h0 hε q) φ = ε * φ (faceProj p q) +
      ∑ s, ((p : S → ℝ) s - ε * faceProj p q s) * φ (certainty s) := by
  rw [probeLaw, expect_finiteBeliefLaw _ _ h, Fintype.sum_option]
  rfl

theorem barycenter_probeLaw (q : beliefSet S) : barycenter (probeLaw p ε h0 hε q) = p := by
  classical
  funext s
  rw [barycenter, expect_probeLaw h0 hε q (continuousOn_coord s)]
  simp [certainty]

theorem continuous_probeLaw : Continuous (probeLaw p ε h0 hε) := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_finiteBeliefLaw (fun o => ?_) fun o => ?_
  · cases o with
    | none => exact tendsto_const_nhds
    | some s => exact ((continuous_const.sub (continuous_const.mul ((continuous_faceProj p s).comp
        continuous_subtype_val))).tendsto q)
  · cases o with
    | none =>
      have h1 : Continuous fun q : beliefSet S =>
          (⟨faceProj p q, faceProj_mem p.2 q.2⟩ : beliefSet S) := by
        refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
        exact (continuous_faceProj p s).comp continuous_subtype_val
      exact h1.tendsto q
    | some s => exact tendsto_const_nhds

/-- A function that is obtained from the costs of the probing laws is lower semicontinuous. -/
theorem lsc_of_probe {c : CostFunction S} (hfin : FiniteCost c) (hlsc : LscOnPriors c)
    {G : (S → ℝ) → ℝ} {k : ℝ}
    (hG : ∀ q : beliefSet S, (c (probeLaw p ε h0 hε q)).toReal = ε * G q + k) :
    LowerSemicontinuousOn G (beliefSet S) := by
  have h1 : LowerSemicontinuous fun q : beliefSet S => G q := by
    intro q y hy
    have h2 : ε * y + k < (c (probeLaw p ε h0 hε q)).toReal := by
      rw [hG]
      have := mul_lt_mul_of_pos_left hy h0
      linarith
    have h3 : ∀ᶠ r in 𝓝 q, ε * y + k < (c (probeLaw p ε h0 hε r)).toReal := by
      rcases le_or_gt 0 (ε * y + k) with h4 | h4
      · rw [← ENNReal.ofReal_lt_iff_lt_toReal h4 (hfin _)] at h2
        have h5 : Tendsto (probeLaw p ε h0 hε) (𝓝 q)
            (𝓝[{μ | barycenter μ = p}] (probeLaw p ε h0 hε q)) :=
          tendsto_nhdsWithin_iff.2 ⟨(continuous_probeLaw h0 hε).tendsto q,
            Eventually.of_forall fun r => barycenter_probeLaw h0 hε r⟩
        filter_upwards [h5.eventually (hlsc p _ (barycenter_probeLaw h0 hε q) _ h2)] with r hr
        exact (ENNReal.ofReal_lt_iff_lt_toReal h4 (hfin _)).1 hr
      · exact Eventually.of_forall fun r => h4.trans_le ENNReal.toReal_nonneg
    filter_upwards [h3] with r hr
    rw [hG] at hr
    exact lt_of_mul_lt_mul_left (by linarith) h0.le
  intro q hq y hy
  have h2 := h1 ⟨q, hq⟩ y hy
  rw [nhdsWithin_eq_map_subtype_coe hq]
  exact h2

/-- A law with finite support may be indexed by the numbers below some `n`. -/
theorem exists_fin_index {I : Type*} [Fintype I] {w : I → ℝ} (hw : w ∈ beliefSet I)
    (q : I → beliefSet S) : ∃ (n : ℕ) (w' : Fin n → ℝ) (hw' : w' ∈ beliefSet (Fin n))
      (q' : Fin n → beliefSet S), finiteBeliefLaw w hw q = finiteBeliefLaw w' hw' q' ∧
        ∀ F : (S → ℝ) → ℝ, ∑ i, w i * F (q i) = ∑ j, w' j * F (q' j) := by
  let e := Fintype.equivFin I
  have h1 : ∀ F : (S → ℝ) → ℝ, ∑ i, w i * F (q i) = ∑ j, w (e.symm j) * F (q (e.symm j)) :=
    fun F => (Equiv.sum_comp e.symm fun i => w i * F (q i)).symm
  have hw' : (fun j => w (e.symm j)) ∈ beliefSet (Fin (Fintype.card I)) :=
    ⟨fun j => hw.1 _, (Equiv.sum_comp e.symm w).trans hw.2⟩
  refine ⟨_, _, hw', fun j => q (e.symm j), law_ext fun φ hφ => ?_, h1⟩
  rw [expect_finiteBeliefLaw _ _ hφ, expect_finiteBeliefLaw _ _ hφ]
  exact h1 φ

/-! ### Proposition 6.10 -/

/-- Full information is the same after every information: a law of posteriors followed by full
information is full information at the prior. -/
theorem finMix_fullLaw {I : Type*} [Fintype I] {w : I → ℝ} (hw : w ∈ beliefSet I)
    (q : I → beliefSet S) {p : beliefSet S} (h : barycenter (finiteBeliefLaw w hw q) = p) :
    finMix w hw (fun i => fullLaw (q i)) = fullLaw p := by
  refine law_ext fun φ hφ => ?_
  rw [expect_finMix hw _ hφ, expect_fullLaw p hφ]
  have h1 : ∀ s, (p : S → ℝ) s = ∑ i, w i * (q i : S → ℝ) s := fun s => by
    rw [← h]
    exact expect_finiteBeliefLaw hw q (continuousOn_coord s)
  simp only [expect_fullLaw _ hφ, h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

/-- A cost that is indifferent to sequential learning and finite is normalized. -/
theorem IndifferentToSequentialLearning.normalized {c : CostFunction S}
    (h : IndifferentToSequentialLearning c) (hfin : FiniteCost c) : Normalized c := by
  intro p
  have hw : (fun _ : Unit => (1 : ℝ)) ∈ beliefSet Unit := ⟨fun _ => zero_le_one, by simp⟩
  have h1 := h Unit inferInstance _ hw (fun _ => p) (fun _ => pointLaw p)
    fun _ => barycenter_pointLaw p
  have h2 : finiteBeliefLaw _ hw (fun _ => p) = pointLaw p := law_ext fun φ hφ => by
    rw [expect_finiteBeliefLaw hw _ hφ, expect_pointLaw p hφ]
    simp
  have h3 : finMix _ hw (fun _ : Unit => pointLaw p) = pointLaw p := h2
  rw [h2, h3] at h1
  simp only [ENNReal.ofReal_one, one_mul, Finset.univ_unique, Finset.sum_singleton] at h1
  have h4 : c (pointLaw p) + 0 = c (pointLaw p) + c (pointLaw p) := by rwa [add_zero]
  exact ((ENNReal.add_right_inj (hfin _)).1 h4).symm

open Classical in
/-- Minus the cost of full information at the belief `q`: the function `L` of Proposition 6.10. -/
noncomputable def fullCostPotential (c : CostFunction S) (q : S → ℝ) : ℝ :=
  if hq : q ∈ beliefSet S then -(c (fullLaw ⟨q, hq⟩)).toReal else 0

theorem fullCostPotential_eq (c : CostFunction S) (q : beliefSet S) :
    fullCostPotential c q = -(c (fullLaw q)).toReal := dite_eq_left q.2

/-- The representation for laws with finite support: learn something first, and then everything. -/
theorem IndifferentToSequentialLearning.toReal_finite {c : CostFunction S}
    (h : IndifferentToSequentialLearning c) (hfin : FiniteCost c) {I : Type*} [Fintype I]
    {w : I → ℝ} (hw : w ∈ beliefSet I) (q : I → beliefSet S) {p : beliefSet S}
    (hp : barycenter (finiteBeliefLaw w hw q) = p) : (c (finiteBeliefLaw w hw q)).toReal =
      ∑ i, w i * fullCostPotential c (q i) - fullCostPotential c p := by
  obtain ⟨n, w', hw', q', e1, e2⟩ := exists_fin_index hw q
  rw [e1] at hp
  have h1 := h (Fin n) inferInstance w' hw' q' (fun i => fullLaw (q' i)) fun i =>
    barycenter_fullLaw _
  have h2 := toReal_sum_mul Finset.univ w' hw'.1 fun i => hfin (fullLaw (q' i))
  rw [finMix_fullLaw hw' q' hp] at h1
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (hfin _) h2.1, h2.2] at h3
  rw [e1, e2]
  simp only [fullCostPotential_eq, mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Proposition† 6.10, the hard direction** (Strzalecki, p. 91): if `c` is finite,
Blackwell-monotone, lower semicontinuous for every prior and indifferent to sequential learning,
then it is UPS. -/
theorem isUPS_of_indifferentToSequentialLearning {c : CostFunction S} (hfin : FiniteCost c)
    (hmon : BlackwellMonotone c) (hlsc : LscOnPriors c)
    (h : IndifferentToSequentialLearning c) : IsUPS c := by
  classical
  set L := fullCostPotential c with hLdef
  have hL := fullCostPotential_eq c
  rw [← hLdef] at hL
  have hcert : ∀ s : S, L (certainty s) = 0 := by
    intro s
    have h1 : fullLaw ⟨certainty s, certainty_mem s⟩ = pointLaw ⟨certainty s, certainty_mem s⟩ :=
      law_ext fun φ hφ => by
        rw [expect_fullLaw _ hφ, expect_pointLaw _ hφ]
        simp [certainty]
    have h2 := hL ⟨certainty s, certainty_mem s⟩
    rw [h1, h.normalized hfin, ENNReal.toReal_zero, neg_zero] at h2
    exact h2
  have hconv : ConvexOn ℝ (beliefSet S) L := by
    refine ⟨convex_beliefSet S, fun x hx y hy a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have h1 := h.toReal_finite hfin (coinWeight_mem ha ha1)
      (fun t => if t then ⟨x, hx⟩ else ⟨y, hy⟩) (p := ⟨_, convex_beliefSet S hx hy ha hb hab⟩) (by
        funext s
        rw [barycenter, expect_finiteBeliefLaw _ _ (continuousOn_coord s)]
        simp [coinWeight, hb'])
    have h2 : 0 ≤ (c (finiteBeliefLaw (coinWeight a) (coinWeight_mem ha ha1)
      fun t => if t then ⟨x, hx⟩ else ⟨y, hy⟩)).toReal := ENNReal.toReal_nonneg
    rw [h1] at h2
    simp only [Fintype.sum_bool, coinWeight, ↓reduceIte, Bool.false_eq_true] at h2
    simp only [smul_eq_mul, hb']
    rw [hb'] at h2
    linarith
  have hcont : ContinuousOn L (beliefSet S) := by
    refine continuousOn_of_convexOn_lsc hconv ?_
    rcases isEmpty_or_nonempty S with hS | hS
    · intro q hq
      have h1 := hq.2
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact absurd h1 zero_ne_one
    let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
    obtain ⟨ε, h0, -, hε⟩ := exists_probe_size (u : S → ℝ) u.2
    refine lsc_of_probe (p := u) h0 hε hfin hlsc (k := -L u) fun q => ?_
    have h1 : faceProj (u : S → ℝ) q = q := faceProj_eq_self fun s hs =>
      absurd hs (uniform_mem S).2.ne'
    have h2 : (c (probeLaw u ε h0 hε q)).toReal = _ :=
      h.toReal_finite hfin _ _ (barycenter_probeLaw h0 hε q)
    rw [Fintype.sum_option] at h2
    have h3 : ∀ s : S, fullCostPotential c (certainty s) = 0 := hcert
    simp only [Option.elim, h3, mul_zero, Finset.sum_const_zero, add_zero, h1] at h2
    rw [h2]
    exact sub_eq_add_neg _ _
  refine ⟨L, hconv, hcont, fun μ => ⟨hfin μ, ?_⟩⟩
  refine cost_eq_of_finite hfin hmon hlsc (p := meanBelief μ)
    (G := fun q => L q - L (barycenter μ)) (hcont.sub continuousOn_const)
    (fun n w hw q hq => ?_) rfl
  rw [h.toReal_finite hfin hw q hq, expect_sub_const _ hcont,
    expect_finiteBeliefLaw hw q hcont]
  rfl

/-- **Proposition† 6.10** (Strzalecki, p. 91). Let `c` have finite values, be Blackwell-monotone and
be lower semicontinuous for every prior; these conditions are ours, the book states the result only
roughly. Then `c` is UPS if and only if it is indifferent to sequential learning. -/
theorem proposition_6_10 {c : CostFunction S} (hfin : FiniteCost c) (hmon : BlackwellMonotone c)
    (hlsc : LscOnPriors c) : IsUPS c ↔ IndifferentToSequentialLearning c :=
  ⟨IsUPS.indifferentToSequentialLearning,
    isUPS_of_indifferentToSequentialLearning hfin hmon hlsc⟩

/-- **Proposition† 6.10 without assumptions on `c`**: the UPS costs are exactly the finite,
Blackwell-monotone costs that are lower semicontinuous for every prior and indifferent to
sequential learning. -/
theorem proposition_6_10_characterization (c : CostFunction S) : IsUPS c ↔
    FiniteCost c ∧ BlackwellMonotone c ∧ LscOnPriors c ∧ IndifferentToSequentialLearning c := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => (proposition_6_10 h1 h2 h3).2 h4⟩
  obtain ⟨h1, h2, -, h3⟩ := h.isPS.properties
  exact ⟨h1, h2, h3, h.indifferentToSequentialLearning⟩

/-! ### Proposition 6.12 -/

theorem IndifferentToRandomization.toReal_mixLaw {c : CostFunction S}
    (h : IndifferentToRandomization c) (hfin : FiniteCost c) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {μ ν : Law S} (hb : barycenter μ = barycenter ν) :
    (c (mixLaw a h0 h1 μ ν)).toReal = a * (c μ).toReal + (1 - a) * (c ν).toReal := by
  rw [h a h0 h1 μ ν hb, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]

/-- Indifference to randomization between two experiments gives indifference to randomization
between finitely many experiments. -/
theorem IndifferentToRandomization.toReal_finMix {c : CostFunction S}
    (h : IndifferentToRandomization c) (hfin : FiniteCost c) (p : S → ℝ) : ∀ (n : ℕ)
      (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (ν : Fin n → Law S),
        (∀ i, barycenter (ν i) = p) →
          (c (finMix w hw ν)).toReal = ∑ i, w i * (c (ν i)).toReal := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have h1 := hw.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact absurd h1 zero_ne_one
  | succ n ih =>
    intro w hw ν hν
    have hs := hw.2
    rw [Fin.sum_univ_succ] at hs
    have hle : w 0 ≤ 1 := beliefSet_le_one hw 0
    rcases hle.eq_or_lt with h1 | h1
    · have h2 : ∀ i : Fin n, w i.succ = 0 := by
        have h3 : ∑ i : Fin n, w i.succ = 0 := by linarith
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw.1 _).1 h3 i
          (Finset.mem_univ i)
      have h3 : finMix w hw ν = ν 0 := law_ext fun φ hφ => by
        rw [expect_finMix hw ν hφ, Fin.sum_univ_succ]
        simp [h1, h2]
      rw [h3, Fin.sum_univ_succ]
      simp [h1, h2]
    · have h2 : 0 < 1 - w 0 := sub_pos.2 h1
      have hw' : (fun i : Fin n => w i.succ / (1 - w 0)) ∈ beliefSet (Fin n) := by
        refine ⟨fun i => div_nonneg (hw.1 _) h2.le, ?_⟩
        rw [← Finset.sum_div, div_eq_one_iff_eq h2.ne']
        linarith
      have h3 : finMix w hw ν =
          mixLaw (w 0) (hw.1 0) hle (ν 0) (finMix _ hw' fun i => ν i.succ) :=
        law_ext fun φ hφ => by
          rw [expect_finMix hw ν hφ, expect_mixLaw _ _ _ _ hφ, expect_finMix hw' _ hφ,
            Fin.sum_univ_succ, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_div_cancel₀ _ h2.ne']
      have h4 : barycenter (finMix _ hw' fun i => ν i.succ) = p := by
        funext s
        rw [barycenter_finMix]
        simp only [hν]
        rw [← Finset.sum_mul, hw'.2, one_mul]
      rw [h3, h.toReal_mixLaw hfin _ _ ((hν 0).trans h4.symm), ih _ hw' _ fun i => hν _,
        Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ h2.ne']

/-- **The representation for one prior**: the content of the hard direction of Proposition 6.12. -/
theorem exists_potential_of_randomization {c : CostFunction S} (hfin : FiniteCost c)
    (hmon : BlackwellMonotone c) (hnorm : Normalized c) (hlsc : LscOnPriors c)
    (h : IndifferentToRandomization c) (p : beliefSet S) :
    ∃ G : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) G ∧ ContinuousOn G (beliefSet S) ∧
      ∀ μ, barycenter μ = p → (c μ).toReal = expect μ G - G p := by
  classical
  obtain ⟨ε, h0, h1, hε⟩ := exists_probe_size (p : S → ℝ) p.2
  set C := (c (fullLaw p)).toReal with hC
  let G : (S → ℝ) → ℝ := fun q => if hq : q ∈ beliefSet S then
    ((c (probeLaw p ε h0 hε ⟨q, hq⟩)).toReal - (1 - ε) * C) / ε else 0
  have hG : ∀ q : beliefSet S,
      (c (probeLaw p ε h0 hε q)).toReal = ε * G q + (1 - ε) * C := fun q => by
    have h2 : G q = ((c (probeLaw p ε h0 hε q)).toReal - (1 - ε) * C) / ε := dite_eq_left q.2
    rw [h2, mul_div_cancel₀ _ h0.ne']
    ring
  have key : ∀ (n : ℕ) (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (q : Fin n → beliefSet S),
      barycenter (finiteBeliefLaw w hw q) = p →
        (c (finiteBeliefLaw w hw q)).toReal = ∑ i, w i * G (q i) := by
    intro n w hw q hq
    have hm : ∀ s, ∑ i, w i * (q i : S → ℝ) s = (p : S → ℝ) s := fun s => by
      rw [← hq]
      exact (expect_finiteBeliefLaw hw q (continuousOn_coord s)).symm
    have hproj : ∀ i, w i ≠ 0 → faceProj (p : S → ℝ) (q i) = (q i : S → ℝ) := by
      intro i hi
      refine faceProj_eq_self fun s hs => ?_
      have h2 := hm s
      rw [hs] at h2
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw.1 i)
        ((q i).2.1 s)).1 h2 i (Finset.mem_univ i)
      exact (mul_eq_zero.1 h3).resolve_left hi
    have h2 : ∀ (F : (S → ℝ) → ℝ), ∑ i, w i * F (faceProj p (q i)) = ∑ i, w i * F (q i) :=
      fun F => Finset.sum_congr rfl fun i _ => by
        by_cases hi : w i = 0
        · rw [hi, zero_mul, zero_mul]
        · rw [hproj i hi]
    have h3 : finMix w hw (fun i => probeLaw p ε h0 hε (q i)) =
        mixLaw ε h0.le h1 (finiteBeliefLaw w hw q) (fullLaw p) := by
      refine law_ext fun φ hφ => ?_
      rw [expect_finMix hw _ hφ, expect_mixLaw _ _ _ _ hφ, expect_finiteBeliefLaw hw q hφ,
        expect_fullLaw p hφ, ← h2 φ]
      simp only [expect_probeLaw h0 hε _ hφ, mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h4 : ∀ i, w i * (((p : S → ℝ) s - ε * faceProj p (q i) s) * φ (certainty s)) =
            (w i * (p : S → ℝ) s) * φ (certainty s) -
              (w i * faceProj p (q i) s) * (ε * φ (certainty s)) := fun i => by ring
        simp only [h4]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hw.2,
          h2 fun r => r s, hm]
        ring
    have h4 := h.toReal_finMix hfin p n w hw (fun i => probeLaw p ε h0 hε (q i))
      fun i => barycenter_probeLaw h0 hε _
    rw [h3, h.toReal_mixLaw hfin _ _ (hq.trans (barycenter_fullLaw p).symm)] at h4
    have h5 : ∑ i, w i * (c (probeLaw p ε h0 hε (q i))).toReal =
        ε * ∑ i, w i * G (q i) + (1 - ε) * C := by
      simp only [hG, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h5] at h4
    exact mul_left_cancel₀ h0.ne' (add_right_cancel h4)
  have hconv : ConvexOn ℝ (beliefSet S) G := by
    refine ⟨convex_beliefSet S, fun x hx y hy a b ha hb hab => ?_⟩
    have hb' : 1 - a = b := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hz := convex_beliefSet S hx hy ha hb hab
    have h2 : MoreInformative (mixLaw a ha ha1 (probeLaw p ε h0 hε ⟨x, hx⟩)
        (probeLaw p ε h0 hε ⟨y, hy⟩)) (probeLaw p ε h0 hε ⟨a • x + b • y, hz⟩) := by
      intro φ hφ hc
      rw [expect_mixLaw _ _ _ _ hc, expect_probeLaw h0 hε _ hc, expect_probeLaw h0 hε _ hc,
        expect_probeLaw h0 hε _ hc, hb']
      have h3 : faceProj p (a • x + b • y) = a • faceProj p x + b • faceProj p y :=
        funext fun s => faceProj_combination _ _ _ _ _ _
      have h4 := hφ.2 (faceProj_mem p.2 hx) (faceProj_mem p.2 hy) ha hb hab
      have h5 := mul_le_mul_of_nonneg_left h4 h0.le
      have h6 : ∑ s, ((p : S → ℝ) s - ε * faceProj p (a • x + b • y) s) * φ (certainty s) =
          a * ∑ s, ((p : S → ℝ) s - ε * faceProj p x s) * φ (certainty s) +
            b * ∑ s, ((p : S → ℝ) s - ε * faceProj p y s) * φ (certainty s) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [faceProj_combination, ← hb']
        ring
      simp only [smul_eq_mul] at h5
      dsimp only
      rw [h6, h3]
      linarith
    have h3 := ENNReal.toReal_mono (hfin _) (hmon _ _ h2)
    rw [h.toReal_mixLaw hfin _ _ ((barycenter_probeLaw h0 hε _).trans
      (barycenter_probeLaw h0 hε _).symm), hG, hG, hG, hb'] at h3
    dsimp only at h3
    have h4 : ε * G (a • x + b • y) ≤ ε * (a * G x + b * G y) := by
      have h5 : a * ((1 - ε) * C) + b * ((1 - ε) * C) = (1 - ε) * C := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact le_of_mul_le_mul_left h4 h0
  have hcont := continuousOn_of_convexOn_lsc hconv (lsc_of_probe h0 hε hfin hlsc hG)
  have hp : G p = 0 := by
    have hw : (fun _ : Fin 1 => (1 : ℝ)) ∈ beliefSet (Fin 1) := ⟨fun _ => zero_le_one, by simp⟩
    have h2 : finiteBeliefLaw _ hw (fun _ => p) = pointLaw p := law_ext fun φ hφ => by
      rw [expect_finiteBeliefLaw hw _ hφ, expect_pointLaw p hφ]
      simp
    have h3 := key 1 _ hw (fun _ => p) (by rw [h2, barycenter_pointLaw])
    rw [h2, hnorm, ENNReal.toReal_zero] at h3
    simpa using h3.symm
  refine ⟨G, hconv, hcont, fun μ hμ => ?_⟩
  rw [hp, sub_zero]
  refine cost_eq_of_finite hfin hmon hlsc hcont (fun n w hw q hq => ?_) hμ
  rw [key n w hw q hq, expect_finiteBeliefLaw hw q hcont]

/-- **Proposition 6.12** (Strzalecki, p. 91). Let `c` have finite values, be Blackwell-monotone,
normalized and lower semicontinuous for every prior. Then `c` is PS if and only if it is
indifferent to randomization. The book does not mention finiteness and lower semicontinuity here;
see `proposition_6_12_printed_false`. -/
theorem proposition_6_12 {c : CostFunction S} (hfin : FiniteCost c) (hmon : BlackwellMonotone c)
    (hnorm : Normalized c) (hlsc : LscOnPriors c) : IsPS c ↔ IndifferentToRandomization c := by
  classical
  refine ⟨IsPS.indifferentToRandomization, fun h => ?_⟩
  choose G h1 h2 h3 using exists_potential_of_randomization hfin hmon hnorm hlsc h
  let D : (S → ℝ) → (S → ℝ) → ℝ := fun q p => if hp : p ∈ beliefSet S then G ⟨p, hp⟩ q else 0
  have hD : ∀ p : beliefSet S, (fun q => D q p) = G p := fun p => funext fun q => dite_eq_left p.2
  have hD' : ∀ (p : beliefSet S) q, D q p = G p q := fun p q => dite_eq_left p.2
  refine ⟨D, fun p hp => ?_, fun μ => ⟨hfin μ, ?_⟩⟩
  · have h4 := hD ⟨p, hp⟩
    dsimp only at h4
    rw [h4]
    exact ⟨h1 _, h2 _⟩
  · have h4 : ∀ q, D q (barycenter μ) = G (meanBelief μ) q := hD' (meanBelief μ)
    simp only [h4]
    rw [expect_sub_const μ (h2 _)]
    exact h3 (meanBelief μ) μ rfl

/-- **Proposition 6.12 without assumptions on `c`**: the PS costs are exactly the finite,
Blackwell-monotone and normalized costs that are lower semicontinuous for every prior and
indifferent to randomization. -/
theorem proposition_6_12_characterization (c : CostFunction S) : IsPS c ↔
    FiniteCost c ∧ BlackwellMonotone c ∧ Normalized c ∧ LscOnPriors c ∧
      IndifferentToRandomization c := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4, h5⟩ => (proposition_6_12 h1 h2 h3 h4).2 h5⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.properties
  exact ⟨h1, h2, h3, h4, h.indifferentToRandomization⟩

end Strzalecki.RationalInattention
