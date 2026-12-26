/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.RevelationPrinciple
import KrishnaMechanismDesign.VirtualValues

/-!
# The expected revenue of an incentive compatible mechanism

Krishna, *Auction Theory*, §5.2.1 and the first part of §5.2.2 (pp. 67-69).

* `DirectMechanism.revenue`: the expected revenue `∑ E[m_i(X_i)]`; `revenue_eq_integral_sum` is its
  form as the expectation of the sum of the payments.
* `claim_5_expectedPayment`: `E[m_i(X_i)] = m_i(0) + E[ψ_i(X_i) q_i(X_i)]`, for `ω_i ≤ ∞`.
* `equation_5_9`, `equation_5_12`: the expected revenue in terms of `m_i(0)` and `Q`.
* `Admissible`: the constraints of the design problem; `revenue_le`: no incentive compatible and
  individually rational mechanism has a higher expected revenue than (5.16).

The means of the values are assumed to be finite; otherwise the integrals need not exist. The
allocation rule is assumed to be jointly measurable, which is needed for the integral in (5.9).
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The environment of §5.2 has finite means. -/
theorem ofDists_finiteMeans {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    (Env.ofDists D).FiniteMeans := hD

/-- Almost surely all values are positive possible values. -/
theorem ae_posSupport (D : ι → ValueDist) :
    ∀ᵐ x ∂(Env.ofDists D).prior, ∀ i, x i ∈ posSupport (D i).ω :=
  ae_all_iff.2 fun i => (Env.ofDists D).ae_prior (i := i) (p := fun t => t ∈ posSupport (D i).ω)
    ((D i).ae_mem_openSupport.mono fun _ hx => openSupport_subset_posSupport _ hx)

omit [Fintype ι] in
theorem isProfile_of_posSupport {D : ι → ValueDist} {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) : (Env.ofDists D).IsProfile x :=
  fun i => (mem_posSupport_iff.1 (hx i)).1

variable [DecidableEq ι]

namespace DirectMechanism

/-- **p. 67** (Krishna): the expected revenue of the seller, `E[R] = ∑ E[m_i(X_i)]`. -/
noncomputable def revenue (K : DirectMechanism ι) (E : Env ι) : ℝ := ∑ i, ∫ z, K.m E i z ∂(E.μ i)

/-- The allocation rule is a measurable function of the profile of values. -/
def IsMeasurable (K : DirectMechanism ι) (E : Env ι) : Prop :=
  ∀ i, AEStronglyMeasurable (fun x => K.Q x i) E.prior

/-- If the payments are integrable, the expected revenue is the expectation of the sum of the
payments. -/
theorem revenue_eq_integral_sum {K : DirectMechanism ι} {E : Env ι}
    (hM : ∀ i, Integrable (fun x => K.M x i) E.prior) :
    K.revenue E = ∫ x, ∑ i, K.M x i ∂E.prior := by
  rw [integral_finsetSum _ fun i _ => hM i]
  exact Finset.sum_congr rfl fun i _ => (E.integral_update i (hM i)).2.symm

end DirectMechanism

/-- Two mechanisms that agree almost surely after every report of every agent have the same expected
quantities. -/
theorem DirectMechanism.congr_ae {E : Env ι} {K K' : DirectMechanism ι}
    (h : ∀ i, ∀ z ∈ E.X i, ∀ᵐ y ∂E.prior,
      K.Q (Function.update y i z) i = K'.Q (Function.update y i z) i ∧
        K.M (Function.update y i z) i = K'.M (Function.update y i z) i) :
    (K.IsRegular E → K'.IsRegular E) ∧
      (∀ i, ∀ z ∈ E.X i, K.q E i z = K'.q E i z ∧ K.m E i z = K'.m E i z ∧
        ∀ x, K.interimPayoff E i x z = K'.interimPayoff E i x z) ∧
      K.revenue E = K'.revenue E := by
  have h2 : ∀ i, ∀ z ∈ E.X i, K.m E i z = K'.m E i z := fun i z hz =>
    integral_congr_ae ((h i z hz).mono fun y hy => hy.2)
  refine ⟨fun hK => ⟨fun i z hz => (hK.allocInt i z hz).congr ((h i z hz).mono fun y hy => hy.1),
    fun i z hz => (hK.payInt i z hz).congr ((h i z hz).mono fun y hy => hy.2)⟩,
    fun i z hz => ⟨integral_congr_ae ((h i z hz).mono fun y hy => hy.1), h2 i z hz, fun x =>
      integral_congr_ae ((h i z hz).mono fun y hy => ?_)⟩, ?_⟩
  · simp only [hy.1, hy.2]
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae ((E.carried i).mono (h2 i))

omit [DecidableEq ι] in
/-- In a feasible sale every agent's probability lies in `[0, 1]`. -/
theorem saleAlloc_le_one {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (i : ι) : a i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)).trans ha.2

variable {K : DirectMechanism ι} {E : Env ι}

theorem q_mem_Icc (hK : K.IsRegular E) (hF : K.FeasibleOn E (saleAlloc ι)) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : K.q E i z ∈ Set.Icc 0 1 := by
  have := E.isProbabilityMeasure_prior
  refine ⟨DirectMechanism.q_nonneg (fun x hx => (hF x hx).1 i) hz, ?_⟩
  calc K.q E i z ≤ ∫ _, (1 : ℝ) ∂E.prior := by
        refine integral_mono_ae (hK.allocInt i z hz) (integrable_const _) ?_
        filter_upwards [E.ae_isProfile_update hz] with y hy using saleAlloc_le_one (hF _ hy) i
    _ = 1 := by simp

variable {D : ι → ValueDist}

omit [Fintype ι] [DecidableEq ι] in
theorem ofDists_zero_mem (i : ι) : (0 : ℝ) ∈ (Env.ofDists D).X i := (Env.ofDists D).lo_mem i

/-- **p. 67** (Krishna): the expected payment of a buyer in an incentive compatible mechanism is
`E[m_i(X_i)] = m_i(0) + ∫ (x_i - (1 - F_i(x_i)) / f_i(x_i)) q_i(x_i) f_i(x_i) dx_i`. The support may
be unbounded; the mean of `X_i` has to be finite. -/
theorem claim_5_expectedPayment (hK : K.IsRegular (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (hIC : K.IsIC (Env.ofDists D)) (i : ι)
    (hD : Integrable (fun x => x) (D i).law) :
    Integrable (K.m (Env.ofDists D) i) (D i).law ∧
      Integrable (fun x => virtualValue (D i) x * K.q (Env.ofDists D) i x) (D i).law ∧
      ∫ x, K.m (Env.ofDists D) i x ∂(D i).law = K.m (Env.ofDists D) i 0 +
        ∫ x, virtualValue (D i) x * K.q (Env.ofDists D) i x ∂(D i).law := by
  have := (D i).isProbabilityMeasure_law
  set E := Env.ofDists D with hE
  have hsub : openSupport (D i).ω ⊆ E.X i := openSupport_subset_closedSupport _
  have hmono : MonotoneOn (K.q E i) (openSupport (D i).ω) := (hIC.monotoneOn_q hK i).mono hsub
  have hbd : ∀ t ∈ openSupport (D i).ω, |K.q E i t| ≤ 1 := fun t ht => by
    have := q_mem_Icc hK hF (hsub ht)
    rw [abs_of_nonneg this.1]; exact this.2
  have hm : ∀ μ : Measure ℝ, AEMeasurable (K.q E i) (μ.restrict (openSupport (D i).ω)) := fun μ =>
    aemeasurable_restrict_of_monotoneOn (measurableSet_openSupport _) hmono
  have hql : AEStronglyMeasurable (K.q E i) (D i).law := by
    have := hm (D i).law
    rw [Measure.restrict_eq_self_of_ae_mem (D i).ae_mem_openSupport] at this
    exact this.aestronglyMeasurable
  have hqb : ∀ᵐ x ∂(D i).law, ‖K.q E i x‖ ≤ 1 := (D i).ae_mem_openSupport.mono hbd
  obtain ⟨h1, h2, h3⟩ := integral_primitive_law (D i) hD (hm volume).aestronglyMeasurable hbd
  have h4 : Integrable (fun x => K.q E i x * x) (D i).law := hD.bdd_mul hql hqb
  have hform : ∀ᵐ x ∂(D i).law, K.m E i x =
      K.m E i 0 + K.q E i x * x - ∫ t in (0 : ℝ)..x, K.q E i t :=
    (D i).ae_mem_openSupport.mono fun x hx =>
      DirectMechanism.equation_5_8 hK hIC (i := i) rfl (hsub hx)
  have h5 : Integrable (fun x => K.m E i 0 + K.q E i x * x) (D i).law :=
    (integrable_const _).add h4
  have h6 : (fun x => virtualValue (D i) x * K.q E i x) =
      fun x => K.q E i x * x - K.q E i x * ((1 - (D i).F x) / (D i).f x) := by
    funext x; rw [virtualValue]; ring
  refine ⟨(h5.sub h1).congr (hform.mono fun x hx => hx.symm), h6 ▸ h4.sub h2, ?_⟩
  rw [integral_congr_ae hform, integral_sub h5 h1, integral_add (integrable_const _) h4, h6,
    integral_sub h4 h2, h3]
  simp only [integral_const, probReal_univ, one_smul]
  ring

omit [DecidableEq ι] in
/-- `ψ_i(x_i) Q_i(x)` is integrable. -/
theorem integrable_virtualValue_mul (hmeas : K.IsMeasurable (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (i : ι)
    (hD : Integrable (fun x => x) (D i).law) :
    Integrable (fun x : ι → ℝ => virtualValue (D i) (x i) * K.Q x i) (Env.ofDists D).prior := by
  have := (Env.ofDists D).prob
  have h1 : Integrable (fun x : ι → ℝ => virtualValue (D i) (x i)) (Env.ofDists D).prior :=
    (measurePreserving_eval (Env.ofDists D).μ i).integrable_comp_of_integrable
      (integrable_virtualValue (D i) hD)
  refine h1.mul_bdd (c := 1) (hmeas i) ?_
  filter_upwards [(Env.ofDists D).ae_isProfile] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg ((hF x hx).1 i)]
  exact saleAlloc_le_one (hF x hx) i

/-- **(5.9)** (Krishna, pp. 67-68): the expected revenue of an incentive compatible mechanism is
`∑ m_i(0) + ∑ E[(X_i - (1 - F_i(X_i)) / f_i(X_i)) Q_i(X)]`. -/
theorem equation_5_9 (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hK : K.IsRegular (Env.ofDists D)) (hmeas : K.IsMeasurable (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (hIC : K.IsIC (Env.ofDists D)) :
    K.revenue (Env.ofDists D) = ∑ i, K.m (Env.ofDists D) i 0 +
      ∑ i, ∫ x, (x i - (1 - (D i).F (x i)) / (D i).f (x i)) * K.Q x i
        ∂(Env.ofDists D).prior := by
  rw [DirectMechanism.revenue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (claim_5_expectedPayment hK hF hIC i (hD i)).2.2.trans ?_
  congr 1
  refine Eq.trans ?_ ((Env.ofDists D).integral_update i
    (integrable_virtualValue_mul hmeas hF i (hD i))).2.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.update_self, integral_const_mul]
  rfl

/-- **(5.12)** (Krishna, p. 68): the expected revenue in terms of the virtual valuations,
`∑ m_i(0) + E[∑ ψ_i(X_i) Q_i(X)]`. -/
theorem equation_5_12 (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hK : K.IsRegular (Env.ofDists D)) (hmeas : K.IsMeasurable (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (hIC : K.IsIC (Env.ofDists D)) :
    K.revenue (Env.ofDists D) = ∑ i, K.m (Env.ofDists D) i 0 +
      ∫ x, ∑ i, virtualValue (D i) (x i) * K.Q x i ∂(Env.ofDists D).prior := by
  rw [equation_5_9 hD hK hmeas hF hIC,
    integral_finsetSum _ fun i _ => integrable_virtualValue_mul hmeas hF i (hD i)]
  rfl

/-! ### The upper bound -/

omit [DecidableEq ι] in
/-- **(5.16)** (Krishna, p. 69): `max {ψ₁(x₁), …, ψ_N(x_N), 0}`. -/
noncomputable def maxVirtual (D : ι → ValueDist) (x : ι → ℝ) : ℝ :=
  max 0 (orderStat 1 fun i => virtualValue (D i) (x i))

omit [DecidableEq ι] in
theorem maxVirtual_nonneg (D : ι → ValueDist) (x : ι → ℝ) : 0 ≤ maxVirtual D x := le_max_left _ _

omit [DecidableEq ι] in
theorem le_maxVirtual (D : ι → ValueDist) (x : ι → ℝ) (i : ι) :
    virtualValue (D i) (x i) ≤ maxVirtual D x :=
  (le_orderStat_one (fun i => virtualValue (D i) (x i)) i).trans (le_max_right _ _)

omit [DecidableEq ι] in
/-- `maxVirtual` is the least upper bound of `0` and the virtual valuations. -/
theorem maxVirtual_le {D : ι → ValueDist} {x : ι → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ i, virtualValue (D i) (x i) ≤ c) : maxVirtual D x ≤ c := by
  refine max_le h0 ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [orderStat]; simp [h0]
  · exact (orderStat_one_le_iff _ _).2 h

omit [DecidableEq ι] in
theorem integrable_maxVirtual (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    Integrable (maxVirtual D) (Env.ofDists D).prior := by
  have := (Env.ofDists D).prob
  have h : ∀ i, Integrable (fun x : ι → ℝ => virtualValue (D i) (x i)) (Env.ofDists D).prior :=
    fun i => (measurePreserving_eval (Env.ofDists D).μ i).integrable_comp_of_integrable
      (integrable_virtualValue (D i) (hD i))
  have hm : AEMeasurable (fun x : ι → ℝ => fun i => virtualValue (D i) (x i))
      (Env.ofDists D).prior := .of_eval fun i => (h i).aemeasurable
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (h i).abs)
    (aemeasurable_const.max ((measurable_orderStat 1).comp_aemeasurable hm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maxVirtual_nonneg D x)]
  exact maxVirtual_le (Finset.sum_nonneg fun i _ => abs_nonneg _) fun i =>
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |virtualValue (D i) (x i)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))

omit [DecidableEq ι] in
/-- **p. 68** (Krishna): the expression (5.13), `∑ ψ_i(x_i) Q_i(x)`, is at most
`max {ψ₁(x₁), …, ψ_N(x_N), 0}` for every feasible allocation. -/
theorem equation_5_13_le (D : ι → ValueDist) (x : ι → ℝ) {a : ι → ℝ} (ha : a ∈ saleAlloc ι) :
    ∑ i, virtualValue (D i) (x i) * a i ≤ maxVirtual D x :=
  calc ∑ i, virtualValue (D i) (x i) * a i ≤ ∑ i, maxVirtual D x * a i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_maxVirtual D x i) (ha.1 i)
    _ = maxVirtual D x * ∑ i, a i := by rw [Finset.mul_sum]
    _ ≤ maxVirtual D x := mul_le_of_le_one_right (maxVirtual_nonneg D x) ha.2

/-- **p. 68** (Krishna): the constraints of the design problem. The direct mechanism sells one
object, its expected payments exist, and it is incentive compatible and individually rational. -/
structure Admissible (D : ι → ValueDist) (K : DirectMechanism ι) : Prop where
  regular : K.IsRegular (Env.ofDists D)
  measurable : K.IsMeasurable (Env.ofDists D)
  feasible : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)
  ic : K.IsIC (Env.ofDists D)
  ir : K.IsIR (Env.ofDists D)

/-- **p. 67** (Krishna): an optimal mechanism maximises the expected revenue among all incentive
compatible and individually rational mechanisms. -/
structure IsOptimal (D : ι → ValueDist) (K : DirectMechanism ι) : Prop where
  admissible : Admissible D K
  revenue_le : ∀ K', Admissible D K' → K'.revenue (Env.ofDists D) ≤ K.revenue (Env.ofDists D)

/-- Individual rationality says that `m_i(0) ≤ 0`. -/
theorem Admissible.m_zero_le (h : Admissible D K) (i : ι) : K.m (Env.ofDists D) i 0 ≤ 0 :=
  (DirectMechanism.claim_5_ir_iff_m h.regular h.ic (fun _ => rfl)
    fun x hx => (h.feasible x hx).1).2.1 h.ir i

/-- **p. 69** (Krishna): (5.16) is an upper bound for the expected revenue of every incentive
compatible and individually rational mechanism. Regularity of the design problem is not needed. -/
theorem revenue_le (hD : ∀ i, Integrable (fun x => x) (D i).law) (h : Admissible D K) :
    K.revenue (Env.ofDists D) ≤ ∫ x, maxVirtual D x ∂(Env.ofDists D).prior := by
  rw [equation_5_12 hD h.regular h.measurable h.feasible h.ic]
  have h1 : ∑ i, K.m (Env.ofDists D) i 0 ≤ 0 := Finset.sum_nonpos fun i _ => h.m_zero_le i
  have h2 : ∫ x, ∑ i, virtualValue (D i) (x i) * K.Q x i ∂(Env.ofDists D).prior ≤
      ∫ x, maxVirtual D x ∂(Env.ofDists D).prior := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ =>
      integrable_virtualValue_mul h.measurable h.feasible i (hD i)) (integrable_maxVirtual hD) ?_
    filter_upwards [(Env.ofDists D).ae_isProfile] with x hx
      using equation_5_13_le D x (h.feasible x hx)
  linarith

end Krishna.MechanismDesign
