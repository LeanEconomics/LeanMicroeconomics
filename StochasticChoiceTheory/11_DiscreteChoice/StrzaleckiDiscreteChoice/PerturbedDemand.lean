/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import StrzaleckiDiscreteChoice.WDZCounterexamples

/-!
# Perturbed utility with varying attributes

Strzalecki, *Stochastic Choice Theory*, Section 10.8 (pp. 149-150): Definition 10.10 and the theorem
of Hofbauer and Sandholm (Theorem 10.11), which characterises the demand systems that maximise
`v · p - c(p)` over the interior of the simplex.

The printed theorem is false in the direction "if": as in Theorem 10.5, zero limit demand has to be
replaced by full limit demand (`theorem_10_11_printed_false`, `theorem_10_11`). Positive
definiteness of the Jacobian is meant on the vectors with sum zero.

The cost `c` is a function on `ℝ^X`, twice continuously differentiable on the positive orthant; only
its values on the interior of the simplex and its derivatives along the simplex matter.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] {ρ : DemandSystem X} {c : (X → ℝ) → ℝ}

/-! ### Definition 10.10 -/

/-- The vectors with positive coordinates. -/
def positiveOrthant (X : Type*) : Set (X → ℝ) := {q | ∀ x, 0 < q x}

/-- The interior of the simplex: positive probabilities with sum one. -/
def openSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {q | (∀ x, 0 < q x) ∧ ∑ x, q x = 1}

omit [Fintype X] in
/-- The orthant is open. -/
theorem isOpen_positiveOrthant [Finite X] : IsOpen (positiveOrthant X) := by
  have e : positiveOrthant X = Set.univ.pi fun _ : X => Set.Ioi (0 : ℝ) := by
    ext q
    simp [positiveOrthant]
  rw [e]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi

/-- The interior of the simplex lies in the orthant. -/
theorem openSimplex_subset : openSimplex X ⊆ positiveOrthant X := fun _ h => h.1

/-- **The cost functions of Definition 10.10** (Strzalecki, p. 149): `c` is twice continuously
differentiable, its second derivative is positive definite on the vectors with sum zero, and the
norm of its gradient along the simplex goes to infinity near the boundary of the simplex. -/
structure IsSimpleCost (c : (X → ℝ) → ℝ) : Prop where
  /-- The cost is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 c (positiveOrthant X)
  /-- The Hessian is positive definite on the vectors with sum zero. -/
  posDef : ∀ p ∈ openSimplex X, ∀ w : X → ℝ, ∑ x, w x = 0 → w ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ c) p w w
  /-- The gradient along the simplex explodes near the boundary. -/
  steep : ∀ K : ℝ, ∃ δ > 0, ∀ p ∈ openSimplex X, (∃ x, p x < δ) →
    ∃ w : X → ℝ, ∑ x, w x = 0 ∧ ‖w‖ ≤ 1 ∧ K < fderiv ℝ c p w

/-- **Definition 10.10, simple perturbed utility** (Strzalecki, p. 149): `ρ(·, v)` maximises
`v · p - c(p)` over the interior of the simplex. -/
structure SimplePURep (c : (X → ℝ) → ℝ) (ρ : DemandSystem X) : Prop where
  /-- The cost function has the properties of Definition 10.10. -/
  isCost : IsSimpleCost c
  /-- The choice probabilities are in the interior of the simplex. -/
  mem : ∀ v, ρ.P v ∈ openSimplex X
  /-- The choice probabilities are optimal. -/
  isMax : ∀ v, ∀ q ∈ openSimplex X, v ⬝ᵥ q - c q ≤ v ⬝ᵥ ρ.P v - c (ρ.P v)

/-- `ρ` has a simple perturbed utility representation. -/
def HasSimplePU (ρ : DemandSystem X) : Prop := ∃ c, SimplePURep c ρ

/-! ### Properties of simple perturbed utility -/

/-- The derivative of a coordinate sum along a line. -/
theorem hasDerivAt_dotProduct_line (v p w : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v ⬝ᵥ (p + s • w)) (v ⬝ᵥ w) t := by
  have h1 : (fun s : ℝ => v ⬝ᵥ (p + s • w)) = fun s : ℝ => v ⬝ᵥ p + s * v ⬝ᵥ w := funext fun s => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h1]
  simpa using ((hasDerivAt_id t).mul_const (v ⬝ᵥ w)).const_add (v ⬝ᵥ p)

omit [Fintype X] in
/-- The derivative of a line. -/
theorem hasDerivAt_line_id (p w : X → ℝ) (t : ℝ) [Finite X] :
    HasDerivAt (fun s : ℝ => p + s • w) w t := by
  have := Fintype.ofFinite X
  simpa using ((hasDerivAt_id t).smul_const w).const_add p

/-- Close to an interior point, moves along vectors with sum zero stay in the interior. -/
theorem eventually_mem_openSimplex {p w : X → ℝ} (hp : p ∈ openSimplex X) (hw : ∑ x, w x = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ openSimplex X := by
  have h1 : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
    simpa using (hasDerivAt_line_id p w 0).continuousAt.tendsto
  filter_upwards [h1 (isOpen_positiveOrthant.mem_nhds hp.1)] with t ht
  refine ⟨ht, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw, hp.2]
  ring

/-- The cost is differentiable. -/
theorem IsSimpleCost.hasFDerivAt (h : IsSimpleCost c) {p : X → ℝ} (hp : p ∈ positiveOrthant X) :
    HasFDerivAt c (fderiv ℝ c p) p :=
  ((h.contDiffOn.contDiffAt (isOpen_positiveOrthant.mem_nhds hp)).differentiableAt
    (by norm_num)).hasFDerivAt

/-- The derivative of the cost is differentiable. -/
theorem IsSimpleCost.hasFDerivAt_fderiv (h : IsSimpleCost c) {p : X → ℝ}
    (hp : p ∈ positiveOrthant X) :
    HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) p) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ c) p :=
    (h.contDiffOn.contDiffAt (isOpen_positiveOrthant.mem_nhds hp)).fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

/-- **The first-order condition**: along the simplex the marginal cost equals the utility. -/
theorem SimplePURep.foc (h : SimplePURep c ρ) (v : X → ℝ) {w : X → ℝ} (hw : ∑ x, w x = 0) :
    v ⬝ᵥ w = fderiv ℝ c (ρ.P v) w := by
  have hp := h.mem v
  have h1 : HasDerivAt (fun t : ℝ => v ⬝ᵥ (ρ.P v + t • w) - c (ρ.P v + t • w))
      (v ⬝ᵥ w - fderiv ℝ c (ρ.P v) w) 0 := by
    refine (hasDerivAt_dotProduct_line v _ w 0).sub ?_
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ (hasDerivAt_line_id (ρ.P v) w 0)
    simpa using h.isCost.hasFDerivAt hp.1
  have h2 : IsLocalMax (fun t : ℝ => v ⬝ᵥ (ρ.P v + t • w) - c (ρ.P v + t • w)) 0 := by
    filter_upwards [eventually_mem_openSimplex hp hw] with t ht
    simpa using h.isMax v _ ht
  exact sub_eq_zero.1 (h2.hasDerivAt_eq_zero h1)

/-- The Jacobian of `ρ` is the inverse of the Hessian of the cost, along the simplex. -/
theorem SimplePURep.second_order (h : SimplePURep c ρ) (hd : Differentiable ℝ ρ.P)
    (v u : X → ℝ) {w : X → ℝ} (hw : ∑ x, w x = 0) :
    u ⬝ᵥ w = fderiv ℝ (fderiv ℝ c) (ρ.P v) (fderiv ℝ ρ.P v u) w := by
  have h1 := hasDerivAt_line_id v u 0
  have h2 : HasDerivAt (fun t : ℝ => ρ.P (v + t • u)) (fderiv ℝ ρ.P v u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
    simpa using (hd v).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ c (ρ.P (v + t • u)))
      (fderiv ℝ (fderiv ℝ c) (ρ.P v) (fderiv ℝ ρ.P v u)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h2
    simpa using h.isCost.hasFDerivAt_fderiv (h.mem v).1
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have h5 : (fun t : ℝ => fderiv ℝ c (ρ.P (v + t • u)) w) = fun t : ℝ => w ⬝ᵥ (v + t • u) :=
    funext fun t => by rw [← h.foc _ hw, dotProduct_comm]
  rw [h5] at h4
  have h6 := (hasDerivAt_dotProduct_line w v u 0).unique h4
  rw [dotProduct_comm, h6]
  simp

/-- **Simple perturbed utility has a positive definite Jacobian** (Strzalecki, p. 145). -/
theorem SimplePURep.posDefJacobian (h : SimplePURep c ρ) (hd : Differentiable ℝ ρ.P) :
    PosDefJacobian ρ := by
  intro v w hw hne
  rw [jacobianForm, h.second_order hd v w (sum_fderiv hd v w)]
  refine h.isCost.posDef _ (h.mem v) _ (sum_fderiv hd v w) fun h0 => hne ?_
  have h1 := h.second_order hd v w hw
  rw [h0, map_zero] at h1
  exact dotProduct_self_eq_zero.1 (by simpa using h1)

/-- **Simple perturbed utility has symmetric partials** (Strzalecki, p. 145). -/
theorem SimplePURep.symmetricPartials [DecidableEq X] (h : SimplePURep c ρ)
    (hd : Differentiable ℝ ρ.P) : SymmetricPartials ρ := by
  intro v x y _
  have h1 : ∀ a b : X, sharePartial ρ a b v = fderiv ℝ (fderiv ℝ c) (ρ.P v)
      (fderiv ℝ ρ.P v (Pi.single a 1)) (fderiv ℝ ρ.P v (Pi.single b 1)) := fun a b => by
    rw [← h.second_order hd v _ (sum_fderiv hd v _), single_dotProduct, one_mul,
      sharePartial_eq hd]
  have h2 : IsSymmSndFDerivAt ℝ c (ρ.P v) :=
    (h.isCost.contDiffOn.contDiffAt
      (isOpen_positiveOrthant.mem_nhds (h.mem v).1)).isSymmSndFDerivAt (by simp)
  rw [h1, h1, h2.eq]

/-- The comparison of the optimum at a changed utility of `x` with a fixed `q`. -/
theorem SimplePURep.compare [DecidableEq X] (h : SimplePURep c ρ) (v : X → ℝ) (x : X)
    {q : X → ℝ} (hq : q ∈ openSimplex X) (s : ℝ) :
    s * (q x - ρ.P (Function.update v x (v x + s)) x) ≤
      (v ⬝ᵥ ρ.P v - c (ρ.P v)) - (v ⬝ᵥ q - c q) := by
  set p := ρ.P (Function.update v x (v x + s)) with hp
  have h1 := h.isMax (Function.update v x (v x + s)) q hq
  have h2 := h.isMax v p (h.mem _)
  have h3 : ∀ r : X → ℝ, Function.update v x (v x + s) ⬝ᵥ r = v ⬝ᵥ r + s * r x := fun r => by
    have e : Function.update v x (v x + s) = v + Pi.single x s := by
      funext y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy]
    rw [e, add_dotProduct, single_dotProduct]
  rw [← hp, h3, h3] at h1
  linarith

/-- The interior of the simplex contains points with the coordinate `x` close to any number between
zero and one. -/
theorem exists_openSimplex {x y : X} (hxy : y ≠ x) {η : ℝ} (h0 : 0 < η)
    (h1 : η < 1) : ∃ q ∈ openSimplex X, q x = η := by
  classical
  let n : ℝ := ((Finset.univ.erase x).card : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (Finset.card_pos.2 ⟨y, by simp [hxy]⟩)
  refine ⟨fun z => if z = x then η else (1 - η) / n, ⟨fun z => ?_, ?_⟩, by simp⟩
  · beta_reduce
    split_ifs
    · exact h0
    · exact div_pos (by linarith) hn
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.ne_of_mem_erase hz)]
    simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul]
    change η + n * ((1 - η) / n) = 1
    field_simp
    ring

/-- **Simple perturbed utility satisfies full limit demand.** -/
theorem SimplePURep.fullLimitDemand [DecidableEq X] (h : SimplePURep c ρ) : FullLimitDemand ρ := by
  intro v x
  by_cases hX : ∃ y, y ≠ x
  · obtain ⟨y, hy⟩ := hX
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun t =>
      (ρ.le_one _ _).trans_lt ha⟩
    obtain ⟨η, h1, h2⟩ := exists_between (max_lt ha zero_lt_one)
    obtain ⟨q, hq, hqx⟩ := exists_openSimplex hy ((le_max_right _ _).trans_lt h1) h2
    have ha' : a < η := (le_max_left _ _).trans_lt h1
    let C : ℝ := (v ⬝ᵥ ρ.P v - c (ρ.P v)) - (v ⬝ᵥ q - c q)
    filter_upwards [eventually_gt_atTop (v x + max 0 (C / (η - a)))] with t ht
    have h3 := h.compare v x hq (t - v x)
    rw [add_sub_cancel, hqx] at h3
    have h4 : 0 < t - v x := by linarith [le_max_left 0 (C / (η - a))]
    have h5 : C < (t - v x) * (η - a) := by
      rw [← div_lt_iff₀ (by linarith)]
      linarith [le_max_right 0 (C / (η - a))]
    by_contra hle
    have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_left (not_lt.1 hle) η) h4.le
    linarith
  · push Not at hX
    refine tendsto_const_nhds.congr fun t => ?_
    rw [← ρ.sum_eq_one (Function.update v x t), Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
      fun y _ hy => absurd (hX y) hy]

/-- **Simple perturbed utility satisfies zero limit demand** (Strzalecki, p. 145), if there are at
least two goods. -/
theorem SimplePURep.zeroLimitDemand [DecidableEq X] [Nontrivial X] (h : SimplePURep c ρ) :
    ZeroLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy⟩ := exists_ne x
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (ρ.nonneg _ _),
    fun a ha => ?_⟩
  obtain ⟨η, h1, h2⟩ := exists_between (lt_min ha zero_lt_one)
  obtain ⟨q, hq, hqx⟩ := exists_openSimplex hy h1 (h2.trans_le (min_le_right _ _))
  have ha' : η < a := h2.trans_le (min_le_left _ _)
  let C : ℝ := (v ⬝ᵥ ρ.P v - c (ρ.P v)) - (v ⬝ᵥ q - c q)
  filter_upwards [eventually_lt_atBot (v x - max 0 (C / (a - η)))] with t ht
  have h3 := h.compare v x hq (t - v x)
  rw [add_sub_cancel, hqx] at h3
  have h4 : 0 < v x - t := by linarith [le_max_left 0 (C / (a - η))]
  have h5 : C < (v x - t) * (a - η) := by
    rw [← div_lt_iff₀ (by linarith)]
    linarith [le_max_right 0 (C / (a - η))]
  by_contra hle
  have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_right (not_lt.1 hle) η) h4.le
  linarith

set_option maxSynthPendingDepth 3 in
/-- **The solution of the problem in Definition 10.10 is unique**: the cost function determines the
demand system. -/
theorem SimplePURep.unique (h : SimplePURep c ρ) {v q : X → ℝ} (hq : q ∈ openSimplex X)
    (hm : v ⬝ᵥ ρ.P v - c (ρ.P v) ≤ v ⬝ᵥ q - c q) : q = ρ.P v := by
  by_contra hne
  set p := ρ.P v with hp
  have hpm : p ∈ openSimplex X := h.mem v
  let w : X → ℝ := q - p
  have hw : ∑ x, w x = 0 := by
    simp only [w, Pi.sub_apply, Finset.sum_sub_distrib, hq.2, hpm.2, sub_self]
  have hw0 : w ≠ 0 := sub_ne_zero.2 hne
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • w ∈ openSimplex X := fun t ht => by
    refine ⟨fun x => ?_, ?_⟩
    · have e : (p + t • w) x = (1 - t) * p x + t * q x := by
        simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [e]
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        simpa using hpm.1 x
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hpm.1 x).le)
          (mul_pos h0 (hq.1 x))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw, hpm.2]
      ring
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => c (p + s • w) - v ⬝ᵥ (p + s • w))
      (fderiv ℝ c (p + t • w) w - v ⬝ᵥ w) t := fun t ht =>
    ((h.isCost.hasFDerivAt (hmem t ht).1).comp_hasDerivAt t (hasDerivAt_line_id p w t)).sub
      (hasDerivAt_dotProduct_line v p w t)
  have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => fderiv ℝ c (p + s • w) w)
      (fderiv ℝ (fderiv ℝ c) (p + t • w) w w) t := fun t ht => by
    have h1 := ((h.isCost.hasFDerivAt_fderiv (hmem t ht).1).comp_hasDerivAt t
      (hasDerivAt_line_id p w t)).clm_apply (hasDerivAt_const t w)
    simpa using h1
  have hmono : StrictMonoOn (fun s : ℝ => fderiv ℝ c (p + s • w) w) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hg2 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hg2 t ht').deriv]
    exact h.isCost.posDef _ (hmem t ht') w hw hw0
  have hfoc : fderiv ℝ c (p + (0 : ℝ) • w) w = v ⬝ᵥ w := by
    rw [zero_smul, add_zero]
    exact (h.foc v hw).symm
  have hinc : StrictMonoOn (fun s : ℝ => c (p + s • w) - v ⬝ᵥ (p + s • w)) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [interior_Icc] at ht
    rw [(hg t ht').deriv, ← hfoc]
    exact sub_pos.2 (hmono ⟨le_rfl, zero_le_one⟩ ht' ht.1)
  have h2 := hinc (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  have h3 : p + (1 : ℝ) • w = q := by
    rw [one_smul]
    exact add_sub_cancel p q
  simp only [zero_smul, add_zero, h3] at h2
  linarith

/-! ### Construction of the cost function -/

/-- The quadratic form of the Jacobian is positive at every vector that is not constant. -/
theorem PosDefJacobian.pos (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) (v : X → ℝ) {w : X → ℝ} (hw : ¬ ∃ k : ℝ, w = fun _ => k) :
    0 < jacobianForm ρ v w := by
  have hX : Nonempty X := ρ.nonempty 0
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let k : ℝ := (∑ x, w x) / Fintype.card X
  let u : X → ℝ := w - fun _ => k
  have h1 : ∑ x, u x = 0 := by
    simp only [u, k, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  have h2 := h v u h1 fun h0 => hw ⟨k, sub_eq_zero.1 h0⟩
  have h3 : fderiv ℝ ρ.P v u = fderiv ℝ ρ.P v w := by
    rw [map_sub, hT.fderiv_const hd, sub_zero]
  have h4 : (fun _ : X => k) ⬝ᵥ fderiv ℝ ρ.P v w = 0 := by
    rw [dotProduct, ← Finset.mul_sum, sum_fderiv hd, mul_zero]
  rwa [jacobianForm, h3, sub_dotProduct, h4, sub_zero] at h2

/-- Shares are positive if the Jacobian is positive definite. -/
theorem PosDefJacobian.share_pos (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) (v : X → ℝ) (x : X) : 0 < ρ.P v x := by
  classical
  by_cases hX : ∃ y, y ≠ x
  · obtain ⟨y, hy⟩ := hX
    let w : X → ℝ := Pi.single x 1
    have hw : ¬ ∃ k : ℝ, w = fun _ => k := fun ⟨k, hk⟩ => by
      have h1 := congrFun hk x
      have h2 := congrFun hk y
      simp only [w, Pi.single_eq_same, Pi.single_eq_of_ne hy] at h1 h2
      exact zero_ne_one (h2.trans h1.symm)
    have h1 := fun t => hasDerivAt_share_line hd v w t
    have h2 : StrictMono fun s : ℝ => ρ.P (v + s • w) ⬝ᵥ w :=
      strictMono_of_deriv_pos fun t => by
        rw [(h1 t).deriv]
        exact h.pos hT hd _ hw
    have h3 := h2 (show (-1 : ℝ) < 0 by norm_num)
    simp only [w, dotProduct_single, mul_one, zero_smul, add_zero] at h3
    exact (ρ.nonneg _ _).trans_lt h3
  · push Not at hX
    have h1 := ρ.sum_eq_one v
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => absurd (hX y) hy] at h1
    rw [h1]
    exact zero_lt_one

/-- Equal shares imply equal utilities up to a constant, if the Jacobian is positive definite. -/
theorem PosDefJacobian.eq_add_const (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) {v v' : X → ℝ} (he : ρ.P v = ρ.P v') :
    ∃ k : ℝ, v' = fun x => v x + k := by
  by_cases hw : ∃ k : ℝ, v' - v = fun _ => k
  · obtain ⟨k, hk⟩ := hw
    exact ⟨k, funext fun x => by linarith [congrFun hk x, Pi.sub_apply v' v x]⟩
  · have h2 : StrictMono fun s : ℝ => ρ.P (v + s • (v' - v)) ⬝ᵥ (v' - v) :=
      strictMono_of_deriv_pos fun t => by
        rw [(hasDerivAt_share_line hd v (v' - v) t).deriv]
        exact h.pos hT hd _ hw
    have h3 := h2 zero_lt_one
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, he, lt_irrefl] at h3

/-- The shares scaled by `exp (∑ v)`: a map from `ℝ^X` onto the positive orthant. -/
noncomputable def scaledShare (ρ : DemandSystem X) (v : X → ℝ) : X → ℝ :=
  Real.exp (∑ x, v x) • ρ.P v

/-- The sum of the scaled shares. -/
theorem sum_scaledShare (v : X → ℝ) : ∑ x, scaledShare ρ v x = Real.exp (∑ x, v x) := by
  simp only [scaledShare, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ρ.sum_eq_one, mul_one]

/-- The derivative of the scaled shares. -/
theorem hasFDerivAt_scaledShare (hd : Differentiable ℝ ρ.P) (v : X → ℝ) :
    HasFDerivAt (scaledShare ρ) (Real.exp (∑ x, v x) • fderiv ℝ ρ.P v +
      (Real.exp (∑ x, v x) • pairing (fun _ : X => (1 : ℝ))).smulRight (ρ.P v)) v := by
  have h1 : HasFDerivAt (fun v : X → ℝ => ∑ x, v x) (pairing fun _ : X => (1 : ℝ)) v := by
    have h2 := (pairing fun _ : X => (1 : ℝ)).hasFDerivAt (x := v)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [pairing_apply, dotProduct]
  exact h1.exp.smul (hd v).hasFDerivAt

/-- The derivative of the scaled shares is injective. -/
theorem scaledShare_injective_fderiv (h : PosDefJacobian ρ) (hd : Differentiable ℝ ρ.P)
    {v u : X → ℝ} (hu : fderiv ℝ (scaledShare ρ) v u = 0) : u = 0 := by
  rw [(hasFDerivAt_scaledShare hd v).fderiv] at hu
  have h1 : ∀ x, Real.exp (∑ x, v x) * fderiv ℝ ρ.P v u x +
      Real.exp (∑ x, v x) * (∑ x, u x) * ρ.P v x = 0 := fun x => by
    have h2 := congrFun hu x
    simpa [pairing_apply, dotProduct] using h2
  have h2 : ∑ x, u x = 0 := by
    have h3 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h1 x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_fderiv hd, ρ.sum_eq_one,
      Finset.sum_const_zero, mul_zero, zero_add, mul_one] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
  have h3 : fderiv ℝ ρ.P v u = 0 := funext fun x => by
    have h4 := h1 x
    rw [h2, mul_zero, zero_mul, add_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left (Real.exp_pos _).ne'
  by_contra hne
  have h4 := h v u h2 hne
  rw [jacobianForm, h3, dotProduct_zero] at h4
  exact lt_irrefl _ h4

/-- **The utilities as a function of the shares.** Under the conditions of the corrected Theorem
10.11 the scaled shares have an inverse `Ψ` on the positive orthant, which is continuously
differentiable. -/
theorem exists_inverse_share [DecidableEq X] (hC : ContDiff ℝ 1 ρ.P) (hF : FullLimitDemand ρ)
    (hT : TranslationInvariance ρ) (hP : PosDefJacobian ρ) {V : (X → ℝ) → ℝ}
    (hV : IsGradient V ρ) (hconv : ConvexOn ℝ Set.univ V) :
    ∃ Ψ : (X → ℝ) → X → ℝ, (∀ q ∈ positiveOrthant X, scaledShare ρ (Ψ q) = q) ∧
      (∀ v, Ψ (scaledShare ρ v) = v) ∧ ContDiffOn ℝ 1 Ψ (positiveOrthant X) := by
  have hX : Nonempty X := ρ.nonempty 0
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by norm_num)
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinj : Function.Injective (scaledShare ρ) := fun v v' he => by
    have h1 : Real.exp (∑ x, v x) = Real.exp (∑ x, v' x) := by
      rw [← sum_scaledShare (ρ := ρ), ← sum_scaledShare (ρ := ρ), he]
    have h2 : ρ.P v = ρ.P v' := by
      have h3 := he
      rw [scaledShare, scaledShare, h1] at h3
      exact smul_right_injective _ (Real.exp_pos _).ne' h3
    obtain ⟨k, rfl⟩ := hP.eq_add_const hT hd h2
    have h3 := Real.exp_injective h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    have h4 : k = 0 := (mul_eq_zero.1 (by linarith : (Fintype.card X : ℝ) * k = 0)).resolve_left hn
    simp [h4]
  have hsurj : ∀ q ∈ positiveOrthant X, ∃ v, scaledShare ρ v = q := fun q hq => by
    have hs : 0 < ∑ x, q x := Finset.sum_pos (fun x _ => hq x) Finset.univ_nonempty
    obtain ⟨v, hv⟩ := hV.exists_eq hconv hF (p := (∑ x, q x)⁻¹ • q)
      (fun x => mul_pos (inv_pos.2 hs) (hq x)) (by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs.ne')
    let k : ℝ := (Real.log (∑ x, q x) - ∑ x, v x) / Fintype.card X
    have h1 : ∑ x, (v x + k) = Real.log (∑ x, q x) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [k]
      field_simp
      ring
    refine ⟨fun x => v x + k, ?_⟩
    rw [scaledShare, h1, Real.exp_log hs, hT, hv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  choose! Ψ hΨ using hsurj
  have hpos : ∀ v, scaledShare ρ v ∈ positiveOrthant X := fun v x =>
    mul_pos (Real.exp_pos _) (hP.share_pos hT hd v x)
  have hleft : ∀ v, Ψ (scaledShare ρ v) = v := fun v => hinj (hΨ _ (hpos v))
  refine ⟨Ψ, hΨ, hleft, fun q hq => ContDiffAt.contDiffWithinAt ?_⟩
  have hSC : ContDiff ℝ 1 (scaledShare ρ) :=
    ((ContDiff.sum fun x _ => contDiff_apply ℝ ℝ x).exp).smul hC
  have hat : ContDiffAt ℝ 1 (scaledShare ρ) (Ψ q) := hSC.contDiffAt
  let L : (X → ℝ) ≃L[ℝ] (X → ℝ) := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ (scaledShare ρ) (Ψ q)).toLinearMap ((injective_iff_map_eq_zero _).2 fun u hu =>
      scaledShare_injective_fderiv hP hd hu)).toContinuousLinearEquiv
  have hL : HasFDerivAt (scaledShare ρ) (L : (X → ℝ) →L[ℝ] (X → ℝ)) (Ψ q) := by
    have h1 : (L : (X → ℝ) →L[ℝ] (X → ℝ)) = fderiv ℝ (scaledShare ρ) (Ψ q) := by
      ext u x
      rfl
    rw [h1]
    exact (hat.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hat.to_localInverse hL (by norm_num)
  have h2 := (hat.hasStrictFDerivAt' hL (by norm_num)).eventually_right_inverse
  rw [hΨ q hq] at h1 h2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2, isOpen_positiveOrthant.mem_nhds hq] with r hr hr'
  exact hinj ((hΨ r hr').trans hr.symm)

/-- The cost function built from the utilities `Ψ(q)` that produce the shares `q`: on the simplex it
is `Ψ(q) · q - V(Ψ(q))`, the convex conjugate of `V`. -/
noncomputable def conjugateCost (V : (X → ℝ) → ℝ) (Ψ : (X → ℝ) → X → ℝ) (q : X → ℝ) : ℝ :=
  (∑ x, q x)⁻¹ * (Ψ q ⬝ᵥ q) - V (Ψ q)

/-- The derivative of the constructed cost function. -/
theorem hasFDerivAt_conjugateCost {V : (X → ℝ) → ℝ} (hV : IsGradient V ρ) {Ψ : (X → ℝ) → X → ℝ}
    {q : X → ℝ} (hq : q ∈ positiveOrthant X) (h1 : scaledShare ρ (Ψ q) = q)
    (h2 : DifferentiableAt ℝ Ψ q) :
    HasFDerivAt (conjugateCost V Ψ) ((∑ x, q x)⁻¹ • pairing (Ψ q) -
      (((∑ x, q x) ^ 2)⁻¹ * (Ψ q ⬝ᵥ q)) • pairing (fun _ : X => (1 : ℝ))) q := by
  have hX : Nonempty X := ρ.nonempty 0
  have hs : 0 < ∑ x, q x := Finset.sum_pos (fun x _ => hq x) Finset.univ_nonempty
  have hsum : HasFDerivAt (fun v : X → ℝ => ∑ x, v x) (pairing fun _ : X => (1 : ℝ)) q := by
    refine (pairing fun _ : X => (1 : ℝ)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp [pairing_apply, dotProduct]
  have hdot : HasFDerivAt (fun r : X → ℝ => Ψ r ⬝ᵥ r)
      (pairing (Ψ q) + (pairing q).comp (fderiv ℝ Ψ q)) q := by
    have h3 : HasFDerivAt (fun r : X → ℝ => ∑ x, Ψ r x * r x) (∑ x,
        (Ψ q x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x +
          q x • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).comp
            (fderiv ℝ Ψ q))) q :=
      HasFDerivAt.fun_sum fun x _ =>
        (hasFDerivAt_pi'.1 h2.hasFDerivAt x).mul (hasFDerivAt_apply x q)
    refine h3.congr_fderiv ?_
    ext u
    simp [pairing_apply, dotProduct, Finset.sum_add_distrib]
  have hinv := (hasDerivAt_inv hs.ne').comp_hasFDerivAt q hsum
  have h3 := (hinv.mul hdot).sub ((hV (Ψ q)).comp q h2.hasFDerivAt)
  have h4 : ρ.P (Ψ q) = (∑ x, q x)⁻¹ • q := by
    have h5 := sum_scaledShare (ρ := ρ) (Ψ q)
    rw [h1] at h5
    have h6 : q = Real.exp (∑ x, Ψ q x) • ρ.P (Ψ q) := h1.symm
    rw [h5]
    generalize Ψ q = v at h6 ⊢
    rw [h6, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  refine h3.congr_fderiv ?_
  ext u
  simp only [h4, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, pairing_apply,
    smul_dotProduct, smul_eq_mul, Function.comp_apply]
  ring

set_option maxSynthPendingDepth 3 in
/-- **Sufficiency in the corrected Theorem 10.11**: the constructed cost function represents `ρ`. -/
theorem hasSimplePU_of_conditions [DecidableEq X] (hC : ContDiff ℝ 1 ρ.P)
    (hF : FullLimitDemand ρ) (hs : SymmetricPartials ρ) (hP : PosDefJacobian ρ) :
    HasSimplePU ρ := by
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by norm_num)
  have hT := hs.translationInvariance hd
  obtain ⟨V, hV⟩ := hs.exists_gradient hd
  have hconv : ConvexOn ℝ Set.univ V := (hV.convexOn_iff hd).2 (hP.posSemidef hT hd)
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_inverse_share hC hF hT hP hV hconv
  have hdΨ : ∀ q ∈ positiveOrthant X, DifferentiableAt ℝ Ψ q := fun q hq =>
    (h3.contDiffAt (isOpen_positiveOrthant.mem_nhds hq)).differentiableAt (by norm_num)
  have hX : Nonempty X := ρ.nonempty 0
  have hspos : ∀ q ∈ positiveOrthant X, 0 < ∑ x, q x := fun q hq =>
    Finset.sum_pos (fun x _ => hq x) Finset.univ_nonempty
  have hD := fun q (hq : q ∈ positiveOrthant X) =>
    hasFDerivAt_conjugateCost hV hq (h1 q hq) (hdΨ q hq)
  -- values on the simplex
  have hsum0 : ∀ p ∈ openSimplex X, ∑ x, Ψ p x = 0 ∧ ρ.P (Ψ p) = p := fun p hp => by
    have h4 := sum_scaledShare (ρ := ρ) (Ψ p)
    rw [h1 p hp.1, hp.2] at h4
    have h5 : ∑ x, Ψ p x = 0 := Real.exp_injective (by rw [← h4, Real.exp_zero])
    refine ⟨h5, ?_⟩
    have h6 := h1 p hp.1
    rwa [scaledShare, h5, Real.exp_zero, one_smul] at h6
  have hval : ∀ p ∈ openSimplex X, conjugateCost V Ψ p = Ψ p ⬝ᵥ p - V (Ψ p) := fun p hp => by
    rw [conjugateCost, hp.2, inv_one, one_mul]
  have hDs : ∀ p ∈ openSimplex X, ∀ w : X → ℝ, ∑ x, w x = 0 →
      fderiv ℝ (conjugateCost V Ψ) p w = Ψ p ⬝ᵥ w := fun p hp w hw => by
    rw [(hD p hp.1).fderiv]
    have h4 : (fun _ : X => (1 : ℝ)) ⬝ᵥ w = 0 := by simpa [dotProduct] using hw
    simp only [sub_apply, smul_apply, pairing_apply, h4, hp.2]
    simp
  have hC2 : ContDiffOn ℝ 2 (conjugateCost V Ψ) (positiveOrthant X) := by
    rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_positiveOrthant]
    refine ⟨fun q hq => (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h4 : ContDiffOn ℝ 1 (fun q : X → ℝ => ∑ x, q x) (positiveOrthant X) :=
      (ContDiff.sum fun x _ => contDiff_apply ℝ ℝ x).contDiffOn
    have h5 : ∀ x, ContDiffOn ℝ 1 (fun q => Ψ q x) (positiveOrthant X) := contDiffOn_pi.1 h3
    have h6 : ContDiffOn ℝ 1 (fun q => pairing (Ψ q)) (positiveOrthant X) := by
      unfold pairing
      exact ContDiffOn.sum fun x _ => (h5 x).smul contDiffOn_const
    have h7 : ContDiffOn ℝ 1 (fun q => Ψ q ⬝ᵥ q) (positiveOrthant X) := by
      unfold dotProduct
      exact ContDiffOn.sum fun x _ => (h5 x).mul (contDiff_apply ℝ ℝ x).contDiffOn
    refine (((h4.inv fun q hq => (hspos q hq).ne').smul h6).sub
      ((((h4.pow 2).inv fun q hq => (pow_pos (hspos q hq) 2).ne').mul h7).smul
        (contDiffOn_const (c := pairing fun _ : X => (1 : ℝ))))).congr fun q hq => ?_
    exact (hD q hq).fderiv
  refine ⟨conjugateCost V Ψ, ⟨hC2, fun p hp w hw hne => ?_, fun K => ?_⟩, fun v => ?_,
    fun v q hq => ?_⟩
  · -- the Hessian
    have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ (conjugateCost V Ψ) (p + t • w) w)
        (fderiv ℝ (fderiv ℝ (conjugateCost V Ψ)) p w w) 0 := by
      have h5 : ContDiffAt ℝ 1 (fderiv ℝ (conjugateCost V Ψ)) p :=
        (hC2.contDiffAt (isOpen_positiveOrthant.mem_nhds hp.1)).fderiv_right (by norm_num)
      have h6 : HasFDerivAt (fderiv ℝ (conjugateCost V Ψ))
          (fderiv ℝ (fderiv ℝ (conjugateCost V Ψ)) p) (p + (0 : ℝ) • w) := by
        simpa using (h5.differentiableAt (by norm_num)).hasFDerivAt
      have h7 := (h6.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_id p w 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) w)
      simpa using h7
    set u := fderiv ℝ Ψ p w with hu
    have h5 : HasDerivAt (fun t : ℝ => Ψ (p + t • w)) u 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ (hasDerivAt_line_id p w 0)
      simpa using (hdΨ p hp.1).hasFDerivAt
    have h6 : HasDerivAt (fun t : ℝ => Ψ (p + t • w) ⬝ᵥ w) (u ⬝ᵥ w) 0 := by
      unfold dotProduct
      exact HasDerivAt.fun_sum fun x _ => (hasDerivAt_pi.1 h5 x).mul_const (w x)
    have h7 : (fun t : ℝ => Ψ (p + t • w) ⬝ᵥ w) =ᶠ[𝓝 0]
        fun t => fderiv ℝ (conjugateCost V Ψ) (p + t • w) w := by
      filter_upwards [eventually_mem_openSimplex hp hw] with t ht
      exact (hDs _ ht w hw).symm
    rw [(h4.congr_of_eventuallyEq h7).unique h6]
    -- `w` is the image of `u` under the Jacobian
    have h8 : HasDerivAt (fun t : ℝ => scaledShare ρ (Ψ (p + t • w)))
        (fderiv ℝ (scaledShare ρ) (Ψ p) u) 0 := by
      have h9 : HasFDerivAt (scaledShare ρ) (fderiv ℝ (scaledShare ρ) (Ψ p))
          (Ψ (p + (0 : ℝ) • w)) := by
        simpa using (hasFDerivAt_scaledShare hd (Ψ p)).differentiableAt.hasFDerivAt
      exact h9.comp_hasDerivAt (0 : ℝ) h5
    have h9 : (fun t : ℝ => p + t • w) =ᶠ[𝓝 0] fun t => scaledShare ρ (Ψ (p + t • w)) := by
      filter_upwards [eventually_mem_openSimplex hp hw] with t ht
      exact (h1 _ ht.1).symm
    have h10 := (h8.congr_of_eventuallyEq h9).unique (hasDerivAt_line_id p w 0)
    obtain ⟨h11, h12⟩ := hsum0 p hp
    rw [(hasFDerivAt_scaledShare hd (Ψ p)).fderiv, h11, Real.exp_zero, h12] at h10
    have h13 : ∀ x, fderiv ℝ ρ.P (Ψ p) u x + (∑ x, u x) * p x = w x := fun x => by
      have h14 := congrFun h10 x
      simpa [pairing_apply, dotProduct] using h14
    have h14 : ∑ x, u x = 0 := by
      have h15 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h13 x
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fderiv hd, hp.2, hw, zero_add,
        mul_one] at h15
    have h15 : fderiv ℝ ρ.P (Ψ p) u = w := funext fun x => by
      have h16 := h13 x
      rwa [h14, zero_mul, add_zero] at h16
    rw [← h15]
    refine hP (Ψ p) u h14 fun h0 => hne ?_
    rw [← h15, h0, map_zero]
  · -- steepness
    have hcont : Continuous fun v => Finset.univ.inf' Finset.univ_nonempty (ρ.P v) :=
      Continuous.finset_inf'_apply _ fun x _ => (continuous_apply x).comp hC.continuous
    obtain ⟨v₀, -, hv₀⟩ := (isCompact_closedBall (0 : X → ℝ) (max K 0)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (le_max_right _ _)⟩ hcont.continuousOn
    refine ⟨_, (Finset.lt_inf'_iff (f := ρ.P v₀) Finset.univ_nonempty).2
      fun x _ => hP.share_pos hT hd v₀ x, fun p hp ⟨x, hx⟩ => ?_⟩
    obtain ⟨h4, h5⟩ := hsum0 p hp
    by_contra hcon
    push Not at hcon
    have h6 : ∀ y z : X, Ψ p y - Ψ p z ≤ max K 0 := fun y z => by
      by_cases hyz : y = z
      · rw [hyz, sub_self]
        exact le_max_right _ _
      · have h7 := hcon (Pi.single y 1 - Pi.single z 1) (by simp) (by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro a
          rw [Pi.sub_apply, Real.norm_eq_abs, Pi.single_apply, Pi.single_apply]
          split_ifs with h8 h9
          · exact absurd (h8.symm.trans h9) hyz
          all_goals norm_num)
        rw [hDs p hp _ (by simp), dotProduct_sub, dotProduct_single, dotProduct_single, mul_one,
          mul_one] at h7
        exact h7.trans (le_max_left _ _)
    have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    have h7 : Ψ p ∈ Metric.closedBall (0 : X → ℝ) (max K 0) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro y
      have h8 : (Fintype.card X : ℝ) * Ψ p y ≤ Fintype.card X * max K 0 := by
        have h9 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h6 y z
        rwa [Finset.sum_sub_distrib, h4, sub_zero, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h9
      have h9 : -((Fintype.card X : ℝ) * Ψ p y) ≤ Fintype.card X * max K 0 := by
        have h10 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h6 z y
        rwa [Finset.sum_sub_distrib, h4, zero_sub, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h10
      rw [← mul_neg] at h9
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_of_mul_le_mul_left h9 hn], le_of_mul_le_mul_left h8 hn⟩
    have h8 : Finset.univ.inf' Finset.univ_nonempty (ρ.P v₀) ≤
        Finset.univ.inf' Finset.univ_nonempty (ρ.P (Ψ p)) := hv₀ h7
    rw [h5] at h8
    exact absurd (h8.trans (Finset.inf'_le p (Finset.mem_univ x))) (not_le.2 hx)
  · exact ⟨hP.share_pos hT hd v, ρ.sum_eq_one v⟩
  · -- optimality
    have hsub := hV.isSubgradient hconv
    have h4 : ∀ r ∈ openSimplex X, v ⬝ᵥ r - conjugateCost V Ψ r ≤ V v := fun r hr => by
      have h5 := hsub (Ψ r) v
      rw [(hsum0 r hr).2, dotProduct_sub, dotProduct_comm r v, dotProduct_comm r (Ψ r)] at h5
      rw [hval r hr]
      linarith
    have hm : ρ.P v ∈ openSimplex X := ⟨hP.share_pos hT hd v, ρ.sum_eq_one v⟩
    obtain ⟨k, hk⟩ := hP.eq_add_const hT hd (hsum0 _ hm).2
    have h5 : V v = V (Ψ (ρ.P v)) + k := by
      conv_lhs => rw [hk]
      exact hV.add_const _ k
    have h6 : v ⬝ᵥ ρ.P v = Ψ (ρ.P v) ⬝ᵥ ρ.P v + k := by
      have h7 : v = Ψ (ρ.P v) + fun _ => k := hk
      have h8 : (fun _ : X => k) ⬝ᵥ ρ.P v = k := by
        rw [dotProduct, ← Finset.mul_sum, ρ.sum_eq_one, mul_one]
      rw [← h8, ← add_dotProduct, ← h7]
    refine (h4 q hq).trans ?_
    rw [hval _ hm, h5, h6]
    linarith

/-! ### Theorem 10.11 -/

variable [DecidableEq X]

/-- **Theorem 10.11, Hofbauer and Sandholm, corrected** (Strzalecki, p. 150). Let `ρ` be
continuously differentiable. Then `ρ` is a simple perturbed utility iff it satisfies translation
invariance, **full** limit demand and symmetric partials and its Jacobian is positive definite on
the vectors with sum zero. -/
theorem theorem_10_11 (hC : ContDiff ℝ 1 ρ.P) : HasSimplePU ρ ↔
    TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧ PosDefJacobian ρ := by
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by norm_num)
  constructor
  · rintro ⟨c, h⟩
    have h1 := h.symmetricPartials hd
    exact ⟨h1.translationInvariance hd, h.fullLimitDemand, h1, h.posDefJacobian hd⟩
  · rintro ⟨-, h2, h3, h4⟩
    exact hasSimplePU_of_conditions hC h2 h3 h4

/-- **The printed direction "only if" of Theorem 10.11** (Strzalecki, p. 150) is true for two or
more goods. -/
theorem theorem_10_11_only_if [Nontrivial X] (hC : ContDiff ℝ 1 ρ.P) (h : HasSimplePU ρ) :
    TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧ PosDefJacobian ρ := by
  obtain ⟨h1, -, h3, h4⟩ := (theorem_10_11 hC).1 h
  exact ⟨h1, h.choose_spec.zeroLimitDemand, h3, h4⟩

/-- **Theorem 10.11, "if", is false as printed for every set with three or more goods** (Strzalecki,
p. 150): some infinitely often differentiable `ρ` satisfies translation invariance, zero limit
demand, symmetric partials and positive definiteness but is not a simple perturbed utility. -/
theorem theorem_10_11_printed_false (h : 3 ≤ Fintype.card X) : ∃ ρ : DemandSystem X,
    ContDiff ℝ ⊤ ρ.P ∧ (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧
      PosDefJacobian ρ) ∧ ¬ HasSimplePU ρ := by
  obtain ⟨o⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := halfLogit_conditions o h
  exact ⟨_, h1, ⟨h2, h3, h4, claim_10_8_posDef h4 h5 (h1.differentiable (by simp))⟩,
    fun ⟨_, hr⟩ => halfLogit_not_fullLimit o _ hr.fullLimitDemand⟩

/-- **The conditions of Theorem 10.5 are stronger than those of Theorem 10.11** (Strzalecki, pp. 145
and 149): a continuously differentiable `ρ` with full limit demand, symmetric partials and gross
substitutes is a simple perturbed utility. -/
theorem claim_10_8_of_grossSubstitutes (hC : ContDiff ℝ 1 ρ.P) (hF : FullLimitDemand ρ)
    (hs : SymmetricPartials ρ) (hg : GrossSubstitutes ρ) : HasSimplePU ρ :=
  hasSimplePU_of_conditions hC hF hs
    (claim_10_8_posDef hs hg (hC.differentiable (by norm_num)))

omit [DecidableEq X] in
/-- **A simple IARU whose shocks have a continuous positive density is a simple perturbed utility**
(Strzalecki, p. 149), if it is `|X|` times continuously differentiable. -/
theorem claim_10_8_iaru {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    (h : SimpleIARURep P ε ρ) (hf : HasContinuousPositiveDensity P ε)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) : HasSimplePU ρ := by
  classical
  have hX : Nonempty X := ρ.nonempty 0
  exact claim_10_8_of_grossSubstitutes
    (hC.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero))
    h.fullLimitDemand (h.symmetricPartials (differentiable_of_card hC)) (h.strict_signs hf hC).1

omit [DecidableEq X] in
/-- **Logit is a simple perturbed utility** (Strzalecki, p. 149). -/
theorem claim_10_8_logit [Nonempty X] : HasSimplePU (logitDemand X) := by
  classical
  obtain ⟨h1, -, h3, h4, h5, -⟩ := claim_10_5_logit (X := X)
  exact claim_10_8_of_grossSubstitutes (h1.of_le le_top) h3 h4 h5

end Strzalecki.DiscreteChoice
