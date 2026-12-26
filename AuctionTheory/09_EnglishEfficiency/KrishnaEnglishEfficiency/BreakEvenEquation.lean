/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenPath
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 9.2

Krishna, *Auction Theory*, Lemma 9.2, pp. 139-140, and Figure 9.1, p. 131.

* `lemma_9_2`: from any profile at which the bidders in `A` have the value `p₀` and nobody has a
  higher one, the break-even conditions (9.9) for `A` have a unique continuous solution, up to the
  price at which some bidder in `A` reaches his highest signal. It is differentiable, with positive
  derivatives given by `Dv_A φ' = e`. `lemma_9_2_all` is the case `A = N`, where the starting
  point is `φ(0) = 0`.
* `equation_9_10_iff`: the break-even conditions (9.10) are equivalent to the differential equation.
* `figure_9_1`: with two bidders, two iso-value curves for the same value cross at most once.

The book states Lemma 9.2 for all signals `x_{N∖A}` of the bidders who have dropped out, and all
prices from zero on. That is false (`lemma_9_2_printed_false`, in the module `LinearExamples`): the
initial condition is needed.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- Matrix inversion is continuous at nonsingular matrices. -/
theorem tendsto_matrix_inv {n α : Type*} [Fintype n] [DecidableEq n] {l : Filter α}
    {M : α → Matrix n n ℝ} {B : Matrix n n ℝ} (hB : B.det ≠ 0)
    (hM : Filter.Tendsto M l (nhds B)) : Filter.Tendsto (fun a => (M a)⁻¹) l (nhds B⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : Filter.Tendsto (fun a => (M a).det) l (nhds B.det) :=
    ((continuous_id.matrix_det).tendsto B).comp hM
  have h2 : Filter.Tendsto (fun a => (M a).adjugate) l (nhds B.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto B).comp hM
  exact (h1.inv₀ hB).smul h2

/-- **The derivative of a break-even solution** (Krishna, pp. 139-140). Let `φ` be continuous on an
interval and satisfy the break-even conditions for the bidders in `A`, the other coordinates being
constant. Where the values in `A` are maximal, `φ` is differentiable, `Dv_A φ' = e` and
`φ'_A ≫ 0`. -/
theorem breakEven_hasDeriv {V : Valuations ι} (hV : V.AverageCrossing) {A : Finset ι} {S : Set ℝ}
    {φ : ℝ → ι → ℝ} (hφ : ContinuousOn φ S) (hbox : ∀ p ∈ S, φ p ∈ V.box) {x : ι → ℝ}
    (hoff : ∀ p ∈ S, ∀ k, k ∉ A → φ p k = x k) (hbe : ∀ p ∈ S, ∀ i ∈ A, V.v i (φ p) = p) {p : ℝ}
    (hp : p ∈ S) (hmax : ∀ k, V.v k (φ p) ≤ p) :
    ∃ w : ι → ℝ, (∀ i ∈ A, 0 < w i) ∧ (∀ i ∈ A, ∑ j ∈ A, V.dv i j (φ p) * w j = 1) ∧
      HasDerivWithinAt φ w S p := by
  classical
  have hDA : DominantAverage (Matrix.of fun i j : A => V.dv i j (φ p)) :=
    dominantAverage_of_crossing hV (hbox p hp) fun l hl k => (hmax k).trans_eq (hbe p hp l hl).symm
  set B : Matrix A A ℝ := Matrix.of fun i j : A => V.dv i j (φ p) with hB
  have hdet : B.det ≠ 0 := lemma_E_1_det hDA
  obtain ⟨w, ⟨hw, hBw⟩, -⟩ := lemma_E_1 hDA
  have hwinv : w = B⁻¹.mulVec 1 := by
    rw [← hBw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  -- the matrix of partial derivatives between `p` and `q`
  have hrows : ∀ q ∈ S, ∃ ξ : ι → ι → ℝ, (∀ i, ξ i ∈ segment ℝ (φ p) (φ q)) ∧
      ∀ i, V.v i (φ q) - V.v i (φ p) = ∑ j, V.dv i j (ξ i) * (φ q j - φ p j) := by
    intro q hq
    choose ξ hξ h using fun i => V.mean_value i (hbox p hp) (hbox q hq)
    exact ⟨ξ, hξ, h⟩
  choose! ξ hξ hrow using hrows
  set M : ℝ → Matrix A A ℝ := fun q => Matrix.of fun i j : A => V.dv i j (ξ q i) with hM
  have hMlim : Filter.Tendsto M (nhdsWithin p S) (nhds B) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine (V.dv_cont i j (φ p) (hbox p hp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · refine Metric.tendsto_nhds.2 fun e he => ?_
      have h1 := (hφ p hp).eventually (Metric.ball_mem_nhds (φ p) he)
      filter_upwards [h1, self_mem_nhdsWithin] with q hq hqS
      exact (convex_ball (φ p) e).segment_subset (Metric.mem_ball_self he) hq (hξ q hqS i)
    · filter_upwards [self_mem_nhdsWithin] with q hqS
      exact V.convex_box.segment_subset (hbox p hp) (hbox q hqS) (hξ q hqS i)
  have hdetev : ∀ᶠ q in nhdsWithin p S, (M q).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto B).comp hMlim).eventually_ne hdet
  have hinv : Filter.Tendsto (fun q => (M q)⁻¹.mulVec 1) (nhdsWithin p S) (nhds w) := by
    rw [hwinv]
    have h1 := tendsto_matrix_inv hdet hMlim
    exact ((continuous_id.matrix_mulVec continuous_const).tendsto B⁻¹).comp h1
  refine ⟨fun i => if h : i ∈ A then w ⟨i, h⟩ else 0, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [hi, ↓reduceDIte]; exact hw _
  · have h1 := congrFun hBw ⟨i, hi⟩
    rw [← Finset.sum_coe_sort A]
    simpa [Matrix.mulVec, dotProduct, hB] using h1
  · refine hasDerivWithinAt_pi.2 fun i => ?_
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceDIte]
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h1 := (tendsto_pi_nhds.1 hinv ⟨i, hi⟩).mono_left
        (nhdsWithin_mono p (Set.sdiff_subset : S \ {p} ⊆ S))
      refine h1.congr' ?_
      have h2 := hdetev.filter_mono (nhdsWithin_mono p (Set.sdiff_subset : S \ {p} ⊆ S))
      filter_upwards [h2, self_mem_nhdsWithin] with q hq hqS
      have hqp : q - p ≠ 0 := sub_ne_zero.2 hqS.2
      have h3 : (M q).mulVec (fun j : A => slope (fun r => φ r j) p q) = 1 := by
        funext k
        have h4 := hrow q hqS.1 k
        rw [hbe q hqS.1 k k.2, hbe p hp k k.2,
          ← Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by
            rw [hoff q hqS.1 j hj, hoff p hp j hj, sub_self, mul_zero],
          ← Finset.sum_coe_sort A] at h4
        simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, slope_def_field, Pi.one_apply]
        rw [← div_self hqp]
        nth_rewrite 2 [h4]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [← h3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hq),
        Matrix.one_mulVec]
    · simp only [hi, ↓reduceDIte]
      refine (hasDerivWithinAt_const p S (x i)).congr (fun q hq => hoff q hq i hi) (hoff p hp i hi)

/-- **Lemma 9.2** (Krishna, p. 139), with its initial condition made explicit (cf. p. 140). Suppose
the average crossing condition holds, and at the profile `x` all bidders in `A` have the value
`p₀`, are below their highest signals, and no bidder has a higher value. Then there are a price
`P > p₀` and functions `φ_i`, constant for `i ∉ A`, with `φ(p₀) = x` and
`v_j(φ_A(p), x_{N∖A}) = p` for all `j ∈ A` and `p ∈ [p₀, P]`, such that some bidder in `A` reaches
his highest signal at `P`. For `i ∈ A` they are strictly increasing and differentiable with
`Dv_A φ_A' = e` and `φ_A' ≫ 0`. No other continuous functions have these properties. -/
theorem lemma_9_2 {V : Valuations ι} (hV : V.AverageCrossing) {A : Finset ι} (hA : A.Nonempty)
    {p₀ : ℝ} {x : ι → ℝ} (hx : x ∈ V.box) (h1 : ∀ i ∈ A, x i < V.ω i ∧ V.v i x = p₀)
    (h2 : ∀ k, V.v k x ≤ p₀) :
    ∃ P, p₀ < P ∧ ∃ φ : ℝ → ι → ℝ, φ p₀ = x ∧
      (∀ p ∈ Set.Icc p₀ P, φ p ∈ V.box ∧ (∀ k, k ∉ A → φ p k = x k) ∧
        (∀ i ∈ A, V.v i (φ p) = p) ∧ ∀ k, V.v k (φ p) ≤ p) ∧
      (∃ i ∈ A, φ P i = V.ω i) ∧
      (∀ i ∈ A, StrictMonoOn (fun p => φ p i) (Set.Icc p₀ P)) ∧
      (∀ p ∈ Set.Icc p₀ P, ∃ w : ι → ℝ, (∀ i ∈ A, 0 < w i) ∧
        (∀ i ∈ A, ∑ j ∈ A, V.dv i j (φ p) * w j = 1) ∧
        HasDerivWithinAt φ w (Set.Icc p₀ P) p) ∧
      ∀ ψ : ℝ → ι → ℝ, ContinuousOn ψ (Set.Icc p₀ P) → ψ p₀ = x →
        (∀ p ∈ Set.Icc p₀ P, ψ p ∈ V.box ∧ (∀ k, k ∉ A → ψ p k = x k) ∧
          ∀ i ∈ A, V.v i (ψ p) = p) → Set.EqOn ψ φ (Set.Icc p₀ P) := by
  classical
  have H := averageCrossing_hasBreakEvenPaths hV
  obtain ⟨a, ha⟩ := id hA
  have hp₀ : 0 ≤ p₀ := (h1 a ha).2 ▸ V.v_nonneg a hx
  set c : ι → ℝ := fun i => if i ∈ A then V.ω i else x i with hcdef
  have hcA : ∀ i ∈ A, c i = V.ω i := fun i hi => by simp [hcdef, hi]
  have hcN : ∀ i, i ∉ A → c i = x i := fun i hi => by simp [hcdef, hi]
  have hc : c ∈ V.box := by
    constructor
    · intro i
      by_cases hi : i ∈ A
      · rw [hcA i hi]; exact (V.ω_pos i).le
      · rw [hcN i hi]; exact hx.1 i
    · intro i
      by_cases hi : i ∈ A
      · rw [hcA i hi]
      · rw [hcN i hi]; exact hx.2 i
  have hstart : x = breakEvenPath V c p₀ := by
    refine breakEven_unique hV hc hp₀ ⟨hx.1, fun i => ?_, fun i => ⟨h2 i, fun hi => ?_⟩⟩
    · by_cases hi : i ∈ A
      · rw [hcA i hi]; exact hx.2 i
      · rw [hcN i hi]
    · by_cases hiA : i ∈ A
      · exact (h1 i hiA).2
      · rw [hcN i hiA] at hi; exact absurd hi (lt_irrefl _)
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image (fun i => exitTime V c i (V.ω i)) hA
  set P := exitTime V c m (V.ω m) with hP
  have hp₀P : p₀ < P := by
    rw [hP, lt_exitTime_iff H hc (hcA m hm).ge hp₀, ← hstart]
    exact (h1 m hm).1
  have hbe : ∀ p ∈ Set.Icc p₀ P, ∀ i ∈ A, V.v i (breakEvenPath V c p) = p := fun p hp i hi =>
    v_eq_of_le_exitTime H hc (hcA i hi).ge (hp₀.trans hp.1) (hp.2.trans (hmin i hi))
  have hoff : ∀ p ∈ Set.Icc p₀ P, ∀ k, k ∉ A → breakEvenPath V c p k = x k := by
    intro p hp k hk
    refine le_antisymm ?_ ?_
    · rw [← hcN k hk]; exact (breakEvenPath_spec H hc (hp₀.trans hp.1)).2.1 k
    · conv_lhs => rw [hstart]
      exact breakEvenPath_mono H hc hp₀ hp.1 k
  have hbox : ∀ p ∈ Set.Icc p₀ P, breakEvenPath V c p ∈ V.box := fun p hp =>
    breakEvenPath_mem H hc (hp₀.trans hp.1)
  have hle : ∀ p ∈ Set.Icc p₀ P, ∀ k, V.v k (breakEvenPath V c p) ≤ p := fun p hp k =>
    ((breakEvenPath_spec H hc (hp₀.trans hp.1)).2.2 k).1
  have hcont : ContinuousOn (breakEvenPath V c) (Set.Icc p₀ P) :=
    (breakEvenPath_cont H hc).mono fun p hp => hp₀.trans hp.1
  refine ⟨P, hp₀P, breakEvenPath V c, hstart.symm,
    fun p hp => ⟨hbox p hp, hoff p hp, hbe p hp, hle p hp⟩, ⟨m, hm, ?_⟩, ?_, ?_, ?_⟩
  · exact breakEvenPath_exitTime H hc (V.ω_pos m).le (hcA m hm).ge
  · intro i hi p hp q hq hpq
    refine breakEvenPath_strict hV hc (hp₀.trans hp.1) hpq ?_
    rw [hcA i hi, ← lt_exitTime_iff H hc (hcA i hi).ge (hp₀.trans hp.1)]
    exact hpq.trans_le (hq.2.trans (hmin i hi))
  · exact fun p hp => breakEven_hasDeriv hV hcont hbox hoff hbe hp (hle p hp)
  · intro ψ hψ hψ0 hψs
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (s := {r | ψ r = breakEvenPath V c r}) ?_ (hψ0.trans hstart) ?_
    · have : {r | ψ r = breakEvenPath V c r} ∩ Set.Icc p₀ P =
          Set.Icc p₀ P ∩ (fun r => (ψ r, breakEvenPath V c r)) ⁻¹' {x | x.1 = x.2} := by
        rw [Set.inter_comm]; rfl
      rw [this]
      exact (hψ.prodMk hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    · rintro r ⟨hr, hr'⟩
      have hrI := Set.Ico_subset_Icc_self hr'
      obtain ⟨ε, hε, hN⟩ := crossingNear hV (hbox r hrI) (hle r hrI)
      have e1 := (hψ r hrI).eventually (Metric.ball_mem_nhds _ hε)
      have e2 := (hcont r hrI).eventually (Metric.ball_mem_nhds _ hε)
      rw [show ψ r = breakEvenPath V c r from hr] at e1
      have hle' : nhdsWithin r (Set.Ioi r) ≤ nhdsWithin r (Set.Icc p₀ P) :=
        nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioc_mem_nhdsGT hr'.2) fun s hs =>
          ⟨hr'.1.trans hs.1.le, hs.2⟩)
      filter_upwards [e1.filter_mono hle', e2.filter_mono hle',
        hle' self_mem_nhdsWithin] with s h3 h4 hs
      have hiA : ∀ i, ψ s i ≠ breakEvenPath V c s i → i ∈ A := by
        intro i hne
        by_contra hi
        exact hne (((hψs s hs).2.1 i hi).trans (hoff s hs i hi).symm)
      refine le_antisymm (hN.le (hψs s hs).1 (hbox s hs) h3 h4 (p := s) (q := s) le_rfl ?_ ?_)
        (hN.le (hbox s hs) (hψs s hs).1 h4 h3 (p := s) (q := s) le_rfl ?_ ?_)
      · intro i hi
        exact ⟨hbe s hs i (hiA i hi.ne'), ((hψs s hs).2.2 i (hiA i hi.ne')).le,
          hbe r hrI i (hiA i hi.ne')⟩
      · intro i hi
        exact ⟨(hψs s hs).2.2 i (hiA i hi.ne), (hbe s hs i (hiA i hi.ne)).le,
          hbe r hrI i (hiA i hi.ne)⟩
      · intro i hi
        exact ⟨(hψs s hs).2.2 i (hiA i hi.ne), (hbe s hs i (hiA i hi.ne)).le,
          hbe r hrI i (hiA i hi.ne)⟩
      · intro i hi
        exact ⟨hbe s hs i (hiA i hi.ne'), ((hψs s hs).2.2 i (hiA i hi.ne')).le,
          hbe r hrI i (hiA i hi.ne')⟩

/-- **Lemma 9.2 when all bidders are active** (Krishna, (9.10), p. 139). There is a price `P > 0` at
which some bidder reaches his highest signal, and unique continuous functions `φ` with
`v(φ(p)) = p e` for `p ∈ [0, P]`. They start at `φ(0) = 0`, and are differentiable and strictly
increasing. -/
theorem lemma_9_2_all [Nonempty ι] {V : Valuations ι} (hV : V.AverageCrossing) :
    ∃ P, 0 < P ∧ ∃ φ : ℝ → ι → ℝ, φ 0 = 0 ∧
      (∀ p ∈ Set.Icc 0 P, φ p ∈ V.box ∧ ∀ i, V.v i (φ p) = p) ∧ (∃ i, φ P i = V.ω i) ∧
      (∀ i, StrictMonoOn (fun p => φ p i) (Set.Icc 0 P)) ∧
      (∀ p ∈ Set.Icc 0 P, ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
        (∀ i, ∑ j, V.dv i j (φ p) * w j = 1) ∧ HasDerivWithinAt φ w (Set.Icc 0 P) p) ∧
      ∀ ψ : ℝ → ι → ℝ, ContinuousOn ψ (Set.Icc 0 P) →
        (∀ p ∈ Set.Icc 0 P, ψ p ∈ V.box ∧ ∀ i, V.v i (ψ p) = p) →
          Set.EqOn ψ φ (Set.Icc 0 P) := by
  obtain ⟨P, hP, φ, h0, h1, ⟨i, -, hi⟩, h2, h3, h4⟩ := lemma_9_2 hV
    (Finset.univ_nonempty (α := ι)) V.zero_mem (fun i _ => ⟨V.ω_pos i, V.v_zero i⟩)
    fun k => (V.v_zero k).le
  refine ⟨P, hP, φ, h0, fun p hp => ⟨(h1 p hp).1, fun i => (h1 p hp).2.2.1 i (Finset.mem_univ i)⟩,
    ⟨i, hi⟩, fun i => h2 i (Finset.mem_univ i), fun p hp => ?_, fun ψ hψ hψs => ?_⟩
  · obtain ⟨w, hw, hw1, hw2⟩ := h3 p hp
    exact ⟨w, fun i => hw i (Finset.mem_univ i), fun i => hw1 i (Finset.mem_univ i), hw2⟩
  · refine h4 ψ hψ ?_ fun p hp => ⟨(hψs p hp).1, fun k hk => absurd (Finset.mem_univ k) hk,
      fun i _ => (hψs p hp).2 i⟩
    have h00 := hψs 0 ⟨le_rfl, hP.le⟩
    exact (breakEvenAt_zero V.omega_mem).1 ⟨h00.1.1, h00.1.2,
      fun i => ⟨(h00.2 i).le, fun _ => h00.2 i⟩⟩

/-- **The differential equation** (Krishna, p. 140). A differentiable curve `φ` of signal profiles
on `[0, P]` satisfies the break-even conditions (9.10), `v(φ(p)) = p e`, if and only if
`Dv(φ) φ' = e` and `φ(0) = 0`. -/
theorem equation_9_10_iff {V : Valuations ι} {P : ℝ} (hP : 0 < P) {φ φ' : ℝ → ι → ℝ}
    (hbox : ∀ p ∈ Set.Icc 0 P, φ p ∈ V.box)
    (hφ : ∀ p ∈ Set.Icc 0 P, HasDerivWithinAt φ (φ' p) (Set.Icc 0 P) p) :
    (∀ p ∈ Set.Icc 0 P, ∀ i, V.v i (φ p) = p) ↔
      φ 0 = 0 ∧ ∀ p ∈ Set.Icc 0 P, ∀ i, ∑ j, V.dv i j (φ p) * φ' p j = 1 := by
  have h00 : (0 : ℝ) ∈ Set.Icc 0 P := ⟨le_rfl, hP.le⟩
  have hchain : ∀ p ∈ Set.Icc 0 P, ∀ i, HasDerivWithinAt (fun q => V.v i (φ q))
      (∑ j, V.dv i j (φ p) * φ' p j) (Set.Icc 0 P) p := by
    intro p hp i
    have h := (V.hasFDeriv i (φ p) (hbox p hp)).comp_hasDerivWithinAt p (hφ p hp) hbox
    refine h.congr_deriv ?_
    simp
  constructor
  · intro h
    refine ⟨(breakEvenAt_zero V.omega_mem).1 ⟨(hbox 0 h00).1, (hbox 0 h00).2,
      fun i => ⟨(h 0 h00 i).le, fun _ => h 0 h00 i⟩⟩, fun p hp i => ?_⟩
    refine (uniqueDiffOn_Icc hP p hp).eq_deriv _ (hchain p hp i) ?_
    exact (hasDerivWithinAt_id p _).congr (fun q hq => h q hq i) (h p hp i)
  · rintro ⟨h0, h⟩ p hp i
    have hd : ∀ q ∈ Set.Icc 0 P, HasDerivWithinAt (fun q => V.v i (φ q) - q) 0 (Set.Icc 0 P) q :=
      fun q hq => ((hchain q hq i).sub (hasDerivWithinAt_id q _)).congr_deriv (by
        rw [h q hq i, sub_self])
    have := constant_of_has_deriv_right_zero (fun q hq => (hd q hq).continuousWithinAt)
      (fun q hq => (hd q (Set.Ico_subset_Icc_self hq)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hq)) p hp
    rw [h0, V.v_zero, sub_zero] at this
    linarith

/-- **Iso-value curves cross at most once** (Krishna, Figure 9.1, p. 131). With two bidders and the
single crossing condition, the curves `v_1 = p` and `v_2 = p` have at most one common point. -/
theorem figure_9_1 {V : Valuations ι} (h2 : Fintype.card ι = 2) (hV : V.SingleCrossing) {p : ℝ}
    {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxp : ∀ i, V.v i x = p)
    (hyp : ∀ i, V.v i y = p) : x = y := by
  have hV' : V.AverageCrossing := (averageCrossing_iff_singleCrossing h2).2 hV
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  have hp : 0 ≤ p := hxp i ▸ V.v_nonneg i hx
  rw [breakEven_unique hV' V.omega_mem hp ⟨hx.1, hx.2, fun i => ⟨(hxp i).le, fun _ => hxp i⟩⟩,
    breakEven_unique hV' V.omega_mem hp ⟨hy.1, hy.2, fun i => ⟨(hyp i).le, fun _ => hyp i⟩⟩]

end Krishna.EnglishEfficiency
