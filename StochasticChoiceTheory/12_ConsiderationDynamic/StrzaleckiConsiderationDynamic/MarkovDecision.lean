/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import StrzaleckiConsiderationDynamic.ShockDifferences

/-!
# Markov decision problems with shocks that are private to the agent

Strzalecki, *Stochastic Choice Theory*, Sections 12.2 and 12.4 (pp. 158-161), after Rust (1994).

* The set `X` of actions is finite, and the set `E` of observable states is an arbitrary measurable
  space. `MDP` contains the menus `A(ξ)`, the transition probabilities of `ξ`, which depend on the
  action and on `ξ`, and the distribution of the shocks conditional on `ξ`. The conditional
  independence assumption (CI) says that the next state is drawn in this way.
* The payoffs may be unbounded below, as in Example 12.1, as long as every state has an action with
  a payoff above a common bound (`IsPayoff`).
* `bellman` is the Bellman operator for the value before the shocks are known,
  `V(ξ) = E max U(x, ξ)`. For `0 ≤ δ < 1` it has exactly one bounded measurable fixed point
  (`claim_12_2_value`), which is the limit of the values for finite horizons.
* Identification: `claim_12_4_delta_not_identified` (for every transition and every distribution of
  the shocks), and for logit shocks and a known discount factor `claim_12_4_equivalent_payoffs`,
  which shows that exactly one normalisation for every state is needed.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility

universe u w

/-! ### Bounded measurable functions and contractions -/

variable {E : Type w} [MeasurableSpace E]

/-- A bounded measurable function. -/
def BddMeas (V : E → ℝ) : Prop := Measurable V ∧ ∃ C, ∀ ξ, |V ξ| ≤ C

theorem bddMeas_const (c : ℝ) : BddMeas fun _ : E => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BddMeas.add {V W : E → ℝ} (hV : BddMeas V) (hW : BddMeas W) :
    BddMeas fun ξ => V ξ + W ξ := by
  obtain ⟨hV, C, hC⟩ := hV
  obtain ⟨hW, D, hD⟩ := hW
  exact ⟨hV.add hW, C + D, fun ξ => (abs_add_le _ _).trans (add_le_add (hC ξ) (hD ξ))⟩

theorem BddMeas.const_mul {V : E → ℝ} (hV : BddMeas V) (c : ℝ) : BddMeas fun ξ => c * V ξ := by
  obtain ⟨hV, C, hC⟩ := hV
  refine ⟨hV.const_mul c, |c| * C, fun ξ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC ξ) (abs_nonneg c)

theorem BddMeas.sub {V W : E → ℝ} (hV : BddMeas V) (hW : BddMeas W) :
    BddMeas fun ξ => V ξ - W ξ := by
  have h := hV.add (hW.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem BddMeas.integrable {V : E → ℝ} (hV : BddMeas V) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable V μ := by
  obtain ⟨hm, C, hC⟩ := hV
  exact Integrable.mono' (integrable_const C) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

omit [MeasurableSpace E] in
/-- The average of a bounded function has the same bound. -/
theorem abs_average_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {C : ℝ} (h : ∀ ζ, |f ζ| ≤ C) : |∫ ζ, f ζ ∂μ| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall h)
  rwa [probReal_univ, mul_one] at h1

/-- The average of a bounded measurable function over a Markov kernel. -/
theorem BddMeas.average {V : E → ℝ} (hV : BddMeas V) (κ : Kernel E E) [IsMarkovKernel κ] :
    BddMeas fun ξ => ∫ ζ, V ζ ∂κ ξ := by
  obtain ⟨hm, C, hC⟩ := hV
  refine ⟨(hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable, C, fun ξ => ?_⟩
  exact abs_average_le (κ ξ) hC

omit [MeasurableSpace E] in
/-- A number that is bounded by all terms of a geometric sequence is zero. -/
theorem eq_zero_of_geometric {x C δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : ∀ n : ℕ, |x| ≤ C * δ ^ n) : x = 0 := by
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C
  rw [mul_zero] at h2
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h2 h) (abs_nonneg x))

/-- **A contraction on the bounded measurable functions has exactly one fixed point**, and the
iterations from zero converge to it at a geometric rate, uniformly. -/
theorem exists_bounded_fixedPoint (T : (E → ℝ) → E → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hT : ∀ V, BddMeas V → BddMeas (T V))
    (hc : ∀ V W, BddMeas V → BddMeas W → ∀ C, (∀ ξ, |V ξ - W ξ| ≤ C) →
      ∀ ξ, |T V ξ - T W ξ| ≤ δ * C) :
    ∃ V, BddMeas V ∧ T V = V ∧ (∀ W, BddMeas W → T W = W → W = V) ∧
      ∃ C, ∀ n ξ, |T^[n] (fun _ => 0) ξ - V ξ| ≤ C * δ ^ n := by
  let f : ℕ → E → ℝ := fun n => T^[n] fun _ => 0
  have hfs : ∀ n, f (n + 1) = T (f n) := fun n => Function.iterate_succ_apply' T n _
  have hf : ∀ n, BddMeas (f n) := by
    intro n
    induction n with
    | zero => exact bddMeas_const 0
    | succ n ih =>
      rw [hfs]
      exact hT _ ih
  obtain ⟨C, hC⟩ := ((hf 0).sub (hf 1)).2
  have hstep : ∀ n ξ, |f n ξ - f (n + 1) ξ| ≤ C * δ ^ n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro ξ
      rw [hfs n, hfs (n + 1), pow_succ, ← mul_assoc, mul_comm _ δ]
      exact hc _ _ (hf n) (hf (n + 1)) _ ih ξ
  have hcau : ∀ ξ, CauchySeq fun n => f n ξ := fun ξ =>
    cauchySeq_of_le_geometric δ C h1 fun n => by
      rw [Real.dist_eq]
      exact hstep n ξ
  choose V hV using fun ξ => cauchySeq_tendsto_of_complete (hcau ξ)
  let D := C / (1 - δ)
  have hD : ∀ n ξ, |f n ξ - V ξ| ≤ D * δ ^ n := by
    intro n ξ
    have h2 := dist_le_of_le_geometric_of_tendsto δ C h1 (fun n => by
      rw [Real.dist_eq]
      exact hstep n ξ) (hV ξ) n
    rw [Real.dist_eq] at h2
    exact h2.trans_eq (mul_div_right_comm _ _ _)
  have hVb : BddMeas V := by
    refine ⟨measurable_of_tendsto_metrizable (fun n => (hf n).1) (tendsto_pi_nhds.2 hV), D,
      fun ξ => ?_⟩
    have h2 := hD 0 ξ
    have h3 : f 0 ξ = 0 := rfl
    rwa [h3, zero_sub, abs_neg, pow_zero, mul_one] at h2
  refine ⟨V, hVb, ?_, fun W hW hTW => ?_, D, hD⟩
  · funext ξ
    refine sub_eq_zero.1 (eq_zero_of_geometric (C := 2 * D * δ) h0 h1 fun n => ?_)
    have h2 := hc V (f n) hVb (hf n) (D * δ ^ n) (fun ζ => by
      rw [abs_sub_comm]
      exact hD n ζ) ξ
    have h3 := hD (n + 1) ξ
    rw [hfs] at h3
    refine (abs_sub_le (T V ξ) (T (f n) ξ) (V ξ)).trans ((add_le_add h2 h3).trans_eq ?_)
    ring
  · funext ξ
    obtain ⟨B, hB⟩ := (hW.sub hVb).2
    have h2 : ∀ n ζ, |W ζ - f n ζ| ≤ (B + D) * δ ^ n := by
      intro n
      induction n with
      | zero =>
        intro ζ
        rw [pow_zero, mul_one]
        refine (abs_sub_le _ (V ζ) _).trans (add_le_add (hB ζ) ?_)
        have h3 := hD 0 ζ
        rwa [abs_sub_comm, pow_zero, mul_one] at h3
      | succ n ih =>
        intro ζ
        have h3 := hc W (f n) hW (hf n) _ ih ζ
        rw [hTW, ← hfs] at h3
        refine h3.trans_eq ?_
        ring
    refine sub_eq_zero.1 (eq_zero_of_geometric (C := B + D + D) h0 h1 fun n => ?_)
    refine (abs_sub_le _ (f n ξ) _).trans ((add_le_add (h2 n ξ) (hD n ξ)).trans_eq ?_)
    ring

/-! ### Markov decision problems -/

variable {X : Type u}

/-- A **Markov decision problem** without the payoffs (Strzalecki, p. 158): the menu `A(ξ)`, the
transition probability of the observable state for every action, and the distribution of the shocks
conditional on the observable state. -/
structure MDP (X : Type u) (E : Type w) [MeasurableSpace E] where
  menu : E → Menu X
  measurable_menu : ∀ x, MeasurableSet {ξ | x ∈ (menu ξ).1}
  trans : X → Kernel E E
  trans_markov : ∀ x, IsMarkovKernel (trans x)
  shock : Kernel E (X → ℝ)
  shock_markov : IsMarkovKernel shock

/-- The shocks have a mean, uniformly in the observable state. -/
def ShockMean (M : MDP X E) : Prop :=
  ∃ K : ℝ, ∀ ξ x, Integrable (fun e : X → ℝ => e x) (M.shock ξ) ∧ ∫ e, |e x| ∂M.shock ξ ≤ K

/-- The payoffs are measurable and bounded above, and every state has a feasible action with a
payoff above a common bound. -/
def IsPayoff (M : MDP X E) (v : X → E → ℝ) : Prop :=
  (∀ x, Measurable (v x)) ∧ ∃ K : ℝ, (∀ ξ, ∀ x ∈ (M.menu ξ).1, v x ξ ≤ K) ∧
    ∀ ξ, ∃ x ∈ (M.menu ξ).1, -K ≤ v x ξ

/-- The utility of an action without the current shock: the payoff plus the discounted expected
continuation value (Strzalecki, formula (12.3)). -/
noncomputable def meanUtility (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) (x : X) (ξ : E) :
    ℝ := v x ξ + δ * ∫ ζ, V ζ ∂M.trans x ξ

/-- The **Bellman operator** for the value before the shocks are known. -/
noncomputable def bellman (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) (ξ : E) : ℝ :=
  socialSurplus (M.shock ξ) (fun e x => meanUtility M v δ V x ξ + e x) (M.menu ξ)

/-- The function `V` solves the infinite horizon problem: it is bounded and measurable and satisfies
the Bellman equation. -/
def Solves (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) : Prop :=
  BddMeas V ∧ bellman M v δ V = V

/-- The **observed choice probability** `ρ(x, ξ)`, formula (12.2) (Strzalecki, p. 158). -/
noncomputable def mdpChoice (M : MDP X E) (v : X → E → ℝ) (δ : ℝ) (V : E → ℝ) (x : X) (ξ : E) : ℝ :=
  (M.shock ξ).real (argmaxEvent (fun e y => meanUtility M v δ V y ξ + e y) (M.menu ξ).1 x)

theorem measurable_meanUtility {M : MDP X E} {v : X → E → ℝ} (hv : ∀ x, Measurable (v x)) (δ : ℝ)
    {V : E → ℝ} (hV : BddMeas V) (x : X) : Measurable (meanUtility M v δ V x) := by
  have h0 := M.trans_markov x
  exact (hv x).add ((hV.average (M.trans x)).1.const_mul δ)

/-- The largest utility in the menu is jointly measurable in the state and the shocks. -/
theorem measurable_max [Finite X] {M : MDP X E} {f : X → E → ℝ} (hf : ∀ x, Measurable (f x)) :
    Measurable fun p : E × (X → ℝ) => (M.menu p.1).1.sup' (M.menu p.1).2
      fun x => f x p.1 + p.2 x := by
  refine measurable_of_Iic fun t => ?_
  have h1 : (fun p : E × (X → ℝ) => (M.menu p.1).1.sup' (M.menu p.1).2
      fun x => f x p.1 + p.2 x) ⁻¹' Set.Iic t =
        ⋂ x, ({p : E × (X → ℝ) | x ∈ (M.menu p.1).1}ᶜ ∪ {p | f x p.1 + p.2 x ≤ t}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact forall_congr' fun x => imp_iff_not_or
  rw [h1]
  refine MeasurableSet.iInter fun x => ?_
  refine (measurable_fst (M.measurable_menu x)).compl.union (measurableSet_le ?_ measurable_const)
  exact ((hf x).comp measurable_fst).add ((measurable_pi_apply x).comp measurable_snd)

/-- The integrability of the maximum. -/
theorem integrable_max {M : MDP X E} (hM : ShockMean M) (f : X → ℝ) (ξ : E) :
    Integrable (fun e : X → ℝ => (M.menu ξ).1.sup' (M.menu ξ).2 fun x => f x + e x)
      (M.shock ξ) := by
  have h0 := M.shock_markov
  obtain ⟨K, hK⟩ := hM
  exact claim_1_8_integrable (U := fun (e : X → ℝ) x => f x + e x) (M.menu ξ) fun x _ =>
    (integrable_const _).add (hK ξ x).1

/-- The Bellman operator maps bounded measurable functions to bounded measurable functions. -/
theorem bellman_bddMeas [Finite X] {M : MDP X E} (hM : ShockMean M) {v : X → E → ℝ}
    (hv : IsPayoff M v) (δ : ℝ) {V : E → ℝ} (hV : BddMeas V) : BddMeas (bellman M v δ V) := by
  have := Fintype.ofFinite X
  have h0 := M.shock_markov
  have hm := measurable_max (M := M) fun x => measurable_meanUtility (M := M) hv.1 δ hV x
  refine ⟨(hm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.shock)).measurable, ?_⟩
  obtain ⟨-, K, hup, hlow⟩ := hv
  obtain ⟨K', hK'⟩ := hM
  obtain ⟨C, hC⟩ := hV.2
  have hav : ∀ x ξ, |δ * ∫ ζ, V ζ ∂M.trans x ξ| ≤ |δ| * C := by
    intro x ξ
    have h1 := M.trans_markov x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_average_le _ hC) (abs_nonneg δ)
  refine ⟨K + |δ| * C + Fintype.card X * K', fun ξ => ?_⟩
  have hsum : Integrable (fun e : X → ℝ => ∑ x, |e x|) (M.shock ξ) :=
    integrable_finsetSum _ fun x _ => (hK' ξ x).1.abs
  have h1 : ∀ e : X → ℝ, |(M.menu ξ).1.sup' (M.menu ξ).2 fun x => meanUtility M v δ V x ξ + e x| ≤
      K + |δ| * C + ∑ x, |e x| := by
    intro e
    have h2 : ∀ x, |e x| ≤ ∑ y, |e y| := fun x =>
      Finset.single_le_sum (f := fun y => |e y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    refine abs_le.2 ⟨?_, Finset.sup'_le _ _ fun x hx => ?_⟩
    · obtain ⟨x, hx, hxK⟩ := hlow ξ
      refine le_trans ?_ (Finset.le_sup' (fun x => meanUtility M v δ V x ξ + e x) hx)
      have h3 := (abs_le.1 (hav x ξ)).1
      have h4 := (abs_le.1 (h2 x)).1
      simp only [meanUtility]
      linarith
    · have h3 := (abs_le.1 (hav x ξ)).2
      have h4 := (abs_le.1 (h2 x)).2
      have h5 := hup ξ x hx
      simp only [meanUtility]
      linarith
  have hg : Integrable (fun e : X → ℝ => K + |δ| * C + ∑ x, |e x|) (M.shock ξ) :=
    (integrable_const _).add hsum
  have h5 : |bellman M v δ V ξ| ≤ ∫ e : X → ℝ, (K + |δ| * C + ∑ x, |e x|) ∂M.shock ξ :=
    norm_integral_le_of_norm_le (f := fun e : X → ℝ =>
      (M.menu ξ).1.sup' (M.menu ξ).2 fun x => meanUtility M v δ V x ξ + e x) hg
        (Filter.Eventually.of_forall h1)
  refine h5.trans ?_
  have h6 := integral_add (μ := M.shock ξ) (integrable_const (K + |δ| * C)) hsum
  refine h6.le.trans ?_
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun x _ => (hK' ξ x).1.abs]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ K' fun x _ => (hK' ξ x).2).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ]

/-- The Bellman operator is a contraction with the modulus `δ`. -/
theorem bellman_contraction {M : MDP X E} (hM : ShockMean M) (v : X → E → ℝ) {δ : ℝ} (h0 : 0 ≤ δ)
    {V W : E → ℝ} (hV : BddMeas V) (hW : BddMeas W) {C : ℝ} (h : ∀ ξ, |V ξ - W ξ| ≤ C) (ξ : E) :
    |bellman M v δ V ξ - bellman M v δ W ξ| ≤ δ * C := by
  have hs := M.shock_markov
  have key : ∀ V W : E → ℝ, BddMeas V → BddMeas W → (∀ ξ, V ξ - W ξ ≤ C) →
      bellman M v δ V ξ - bellman M v δ W ξ ≤ δ * C := by
    intro V W hV hW h
    have h1 : ∀ x, meanUtility M v δ V x ξ ≤ meanUtility M v δ W x ξ + δ * C := by
      intro x
      have hx := M.trans_markov x
      have h2 : ∫ ζ, V ζ ∂M.trans x ξ ≤ ∫ ζ, W ζ ∂M.trans x ξ + C := by
        have h3 := integral_mono (hV.integrable (M.trans x ξ))
          ((hW.integrable (M.trans x ξ)).add (integrable_const C)) fun ζ => by
            have := h ζ
            simp only [Pi.add_apply]
            linarith
        refine h3.trans_eq ?_
        rw [integral_add' (hW.integrable (M.trans x ξ)) (integrable_const C), integral_const,
          probReal_univ, one_smul]
      have h4 := mul_le_mul_of_nonneg_left h2 h0
      simp only [meanUtility]
      linarith
    have h5 : bellman M v δ V ξ ≤ ∫ e, ((M.menu ξ).1.sup' (M.menu ξ).2 (fun x =>
        meanUtility M v δ W x ξ + e x) + δ * C) ∂M.shock ξ := by
      refine integral_mono (integrable_max hM _ ξ)
        ((integrable_max hM _ ξ).add (integrable_const _)) fun e => ?_
      refine Finset.sup'_le _ _ fun x hx => ?_
      have h6 := Finset.le_sup' (fun x => meanUtility M v δ W x ξ + e x) hx
      have h7 := h1 x
      linarith
    rw [integral_add (integrable_max hM _ ξ) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h5
    exact sub_le_iff_le_add'.2 h5
  refine abs_sub_le_iff.2 ⟨key V W hV hW fun ζ => (abs_le.1 (h ζ)).2, key W V hW hV fun ζ => ?_⟩
  have h1 := (abs_le.1 (h ζ)).1
  linarith

/-- **The infinite horizon problem has exactly one bounded measurable solution** (Strzalecki,
pp. 158-159), for a discount factor `0 ≤ δ < 1`, and the values of the problems with `n` periods
converge to it at the rate `δ^n`, uniformly in the state. -/
theorem claim_12_2_value [Finite X] {M : MDP X E} (hM : ShockMean M) {v : X → E → ℝ}
    (hv : IsPayoff M v) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ V, Solves M v δ V ∧ (∀ W, Solves M v δ W → W = V) ∧
      ∃ C, ∀ n ξ, |(bellman M v δ)^[n] (fun _ => 0) ξ - V ξ| ≤ C * δ ^ n := by
  obtain ⟨V, hV, hT, hu, hC⟩ := exists_bounded_fixedPoint (bellman M v δ) h0 h1
    (fun V hV => bellman_bddMeas hM hv δ hV)
    fun V W hV hW C hC ξ => bellman_contraction hM v h0 hV hW hC ξ
  exact ⟨V, ⟨hV, hT⟩, fun W hW => hu W hW.1 hW.2, hC⟩

/-- The value of the problem with `n` periods, where the payoffs may depend on the number of the
remaining periods. -/
noncomputable def finiteValue (M : MDP X E) (v : ℕ → X → E → ℝ) (δ : ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 0
  | n + 1 => bellman M (v n) δ (finiteValue M v δ n)

/-- **The value recursion for a finite horizon** (Strzalecki, p. 158) is well defined for every
discount factor: all values are bounded and measurable. -/
theorem claim_12_2_finite_value [Finite X] {M : MDP X E} (hM : ShockMean M)
    {v : ℕ → X → E → ℝ} (hv : ∀ n, IsPayoff M (v n)) (δ : ℝ) (n : ℕ) :
    BddMeas (finiteValue M v δ n) := by
  induction n with
  | zero => exact bddMeas_const 0
  | succ n ih => exact bellman_bddMeas hM (hv n) δ ih

/-- **Formula (12.3)** (Strzalecki, p. 158): for a solution `V`, the utility
`U(x, ξ, ε) = v(x, ξ) + ε(x) + δ E V` satisfies the Bellman equation of the book, where the
expectation is over the next state and over the shocks of the next period given this state. -/
theorem claim_12_2_bellman {M : MDP X E} {v : X → E → ℝ} {δ : ℝ} {V : E → ℝ}
    (h : Solves M v δ V) :
    let U : X → E → (X → ℝ) → ℝ := fun x ξ e => meanUtility M v δ V x ξ + e x
    ∀ x ξ e, U x ξ e = v x ξ + e x +
      δ * ∫ ζ, ∫ e', (M.menu ζ).1.sup' (M.menu ζ).2 (fun y => U y ζ e') ∂M.shock ζ
        ∂M.trans x ξ := by
  intro U x ξ e
  have h1 : ∀ ζ, ∫ e', (M.menu ζ).1.sup' (M.menu ζ).2 (fun y => U y ζ e') ∂M.shock ζ = V ζ :=
    fun ζ => congrFun h.2 ζ
  rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
  simp only [U, meanUtility]
  ring

/-! ### Conditional independence and histories -/

/-- **Choices do not depend on the history** (Strzalecki, p. 158): let `L` be any joint distribution
of a history `h` and the current observable state `ξ`; the history may contain the past states,
shocks and actions. By (CI) the current shocks depend on the history only through `ξ`. Then the
probability that `x` is chosen and `(h, ξ)` belongs to `S` is the integral of `ρ(x, ξ)` over `S`, so
that `ρ(x, ξ)` is the conditional probability of `x` given the history and the state. -/
theorem claim_12_2_history_independent [Finite X] {M : MDP X E} {v : X → E → ℝ}
    (hv : ∀ x, Measurable (v x)) {δ : ℝ} {V : E → ℝ} (hV : BddMeas V) {H : Type*}
    [MeasurableSpace H] (L : Measure (H × E)) [SFinite L] {S : Set (H × E)}
    (hS : MeasurableSet S) (x : X) :
    letI := M.shock_markov
    (L ⊗ₘ M.shock.comap Prod.snd measurable_snd) {q | q.1 ∈ S ∧
      q.2 ∈ argmaxEvent (fun e y => meanUtility M v δ V y q.1.2 + e y) (M.menu q.1.2).1 x} =
        ∫⁻ p in S, ENNReal.ofReal (mdpChoice M v δ V x p.2) ∂L := by
  classical
  have h0 := M.shock_markov
  have hu := fun y => measurable_meanUtility (M := M) hv δ hV y
  have hN : MeasurableSet {q : (H × E) × (X → ℝ) |
      q.2 ∈ argmaxEvent (fun e y => meanUtility M v δ V y q.1.2 + e y) (M.menu q.1.2).1 x} := by
    have h1 : {q : (H × E) × (X → ℝ) |
        q.2 ∈ argmaxEvent (fun e y => meanUtility M v δ V y q.1.2 + e y) (M.menu q.1.2).1 x} =
          ⋂ y, ({q : (H × E) × (X → ℝ) | y ∈ (M.menu q.1.2).1}ᶜ ∪
            {q | meanUtility M v δ V y q.1.2 + q.2 y ≤ meanUtility M v δ V x q.1.2 + q.2 x}) := by
      ext q
      simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      exact forall_congr' fun y => imp_iff_not_or
    have hs : Measurable fun q : (H × E) × (X → ℝ) => q.1.2 := measurable_snd.comp measurable_fst
    have hU : ∀ y, Measurable fun q : (H × E) × (X → ℝ) =>
        meanUtility M v δ V y q.1.2 + q.2 y := fun y =>
      ((hu y).comp hs).add ((measurable_pi_apply y).comp measurable_snd)
    rw [h1]
    exact MeasurableSet.iInter fun y =>
      (hs (M.measurable_menu y)).compl.union (measurableSet_le (hU y) (hU x))
  have hSq : MeasurableSet {q : (H × E) × (X → ℝ) | q.1 ∈ S} := measurable_fst hS
  refine (Measure.compProd_apply (hSq.inter hN)).trans ?_
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun p => ?_
  rw [Kernel.comap_apply]
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, mdpChoice, ofReal_measureReal]
    congr 1
    ext e
    exact and_iff_right hp
  · rw [Set.indicator_of_notMem hp]
    refine measure_mono_null (t := ∅) (fun e he => ?_) measure_empty
    exact hp he.1

/-! ### Identification -/

/-- **The discount factor is not identified** (Strzalecki, p. 160; Manski, 1993; Rust, 1994): every
discount factor `δ'` leads to the same utilities and the same choice probabilities, for the payoffs
`v̂(x, ξ) = v(x, ξ) + (δ - δ') E[max U | x, ξ]`; the book has `δ' = 0`. The transition
probabilities, the menus and the distribution of the shocks are arbitrary, and the new payoffs
satisfy the assumptions on payoffs, too. -/
theorem claim_12_4_delta_not_identified {M : MDP X E} {v : X → E → ℝ} (hv : IsPayoff M v) {δ : ℝ}
    {V : E → ℝ} (h : Solves M v δ V) (δ' : ℝ) :
    let v' : X → E → ℝ := fun x ξ => v x ξ + (δ - δ') * ∫ ζ, V ζ ∂M.trans x ξ
    IsPayoff M v' ∧ Solves M v' δ' V ∧
      (∀ x ξ, meanUtility M v' δ' V x ξ = meanUtility M v δ V x ξ) ∧
      ∀ x ξ, mdpChoice M v' δ' V x ξ = mdpChoice M v δ V x ξ := by
  intro v'
  have h1 : ∀ x ξ, meanUtility M v' δ' V x ξ = meanUtility M v δ V x ξ := by
    intro x ξ
    simp only [meanUtility, v']
    ring
  refine ⟨?_, ⟨h.1, ?_⟩, h1, fun x ξ => by simp only [mdpChoice, h1]⟩
  · obtain ⟨hm, K, hup, hlow⟩ := hv
    obtain ⟨C, hC⟩ := h.1.2
    have hav : ∀ x ξ, |(δ - δ') * ∫ ζ, V ζ ∂M.trans x ξ| ≤ |δ - δ'| * C := by
      intro x ξ
      have h1 := M.trans_markov x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_average_le _ hC) (abs_nonneg _)
    refine ⟨fun x => ?_, K + |δ - δ'| * C, fun ξ x hx => ?_, fun ξ => ?_⟩
    · have h2 := M.trans_markov x
      exact (hm x).add ((h.1.average (M.trans x)).1.const_mul _)
    · exact add_le_add (hup ξ x hx) (abs_le.1 (hav x ξ)).2
    · obtain ⟨x, hx, hK⟩ := hlow ξ
      refine ⟨x, hx, ?_⟩
      have h2 := (abs_le.1 (hav x ξ)).1
      simp only [v']
      linarith
  · refine Eq.trans ?_ h.2
    funext ξ
    simp only [bellman, h1]

/-- **A shift of the payoffs that cannot be observed** (Strzalecki, p. 161): for every bounded
measurable function `a` of the state, the payoffs `v(x, ξ) + a(ξ) - δ E[a(ξ') | x, ξ]` lead to the
value `V + a` and to the same choice probabilities, for every distribution of the shocks. So one
normalisation for every state is necessary. -/
theorem claim_12_4_shift {M : MDP X E} (hM : ShockMean M) {v v' : X → E → ℝ} {δ : ℝ} {V a : E → ℝ}
    (h : Solves M v δ V) (ha : BddMeas a)
    (hv' : ∀ ξ, ∀ x ∈ (M.menu ξ).1, v' x ξ = v x ξ + a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ) :
    Solves M v' δ (fun ξ => V ξ + a ξ) ∧
      ∀ ξ, ∀ x ∈ (M.menu ξ).1,
        mdpChoice M v' δ (fun ξ => V ξ + a ξ) x ξ = mdpChoice M v δ V x ξ := by
  have hs := M.shock_markov
  have h1 : ∀ ξ, ∀ x ∈ (M.menu ξ).1, meanUtility M v' δ (fun ξ => V ξ + a ξ) x ξ =
      meanUtility M v δ V x ξ + a ξ := by
    intro ξ x hx
    have h2 := M.trans_markov x
    simp only [meanUtility]
    rw [hv' ξ x hx, integral_add (h.1.integrable _) (ha.integrable _)]
    ring
  refine ⟨⟨h.1.add ha, ?_⟩, fun ξ x hx => ?_⟩
  · funext ξ
    have h2 : bellman M v' δ (fun ξ => V ξ + a ξ) ξ = ∫ e, ((M.menu ξ).1.sup' (M.menu ξ).2 (fun x =>
        meanUtility M v δ V x ξ + e x) + a ξ) ∂M.shock ξ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
      refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
      · have h3 := Finset.le_sup' (fun x => meanUtility M v δ V x ξ + e x) hx
        have h4 := h1 ξ x hx
        beta_reduce
        linarith
      · rw [← le_sub_iff_add_le]
        refine Finset.sup'_le _ _ fun x hx => ?_
        have h3 := Finset.le_sup' (fun x => meanUtility M v' δ (fun ξ => V ξ + a ξ) x ξ + e x) hx
        have h4 := h1 ξ x hx
        beta_reduce at h3
        linarith
    rw [h2, integral_add (integrable_max hM _ ξ) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact congrArg (· + a ξ) (congrFun h.2 ξ)
  · rw [mdpChoice, mdpChoice]
    congr 1
    ext e
    simp only [argmaxEvent, Set.mem_ofPred_eq]
    refine forall₂_congr fun y hy => ?_
    rw [h1 ξ x hx, h1 ξ y hy]
    constructor <;> intro h3 <;> linarith

/-- The shocks of **dynamic logit** (Strzalecki, p. 159): independent across actions and of the
observable state, with the TIEV distribution. -/
def IsLogitMDP (M : MDP X E) : Prop :=
  letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  ∀ ξ, M.shock ξ = iidShocks (CE.StochasticChoice.gumbelMeasure 1) X

theorem IsLogitMDP.shockMean [Finite X] {M : MDP X E} (h : IsLogitMDP M) : ShockMean M := by
  have := Fintype.ofFinite X
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine ⟨∑ x : X, ∫ e, |e x| ∂iidShocks (CE.StochasticChoice.gumbelMeasure 1) X, fun ξ x => ?_⟩
  rw [h ξ]
  exact ⟨integrable_shock integrable_gumbel x, Finset.single_le_sum
    (f := fun x : X => ∫ e, |e x| ∂iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
    (fun y _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ x)⟩

/-- **The choice probabilities of dynamic logit** (Strzalecki, p. 159). -/
theorem claim_12_2_logit_formula {M : MDP X E} (hL : IsLogitMDP M) (v : X → E → ℝ) (δ : ℝ)
    (V : E → ℝ) {ξ : E} {x : X} (hx : x ∈ (M.menu ξ).1) :
    mdpChoice M v δ V x ξ = Real.exp (meanUtility M v δ V x ξ) /
      ∑ y ∈ (M.menu ξ).1, Real.exp (meanUtility M v δ V y ξ) := by
  have hp := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have ha := CE.StochasticChoice.gumbel_noAtoms one_pos
  obtain ⟨ρ, hρ⟩ := exists_iid_rep (ν := CE.StochasticChoice.gumbelMeasure 1)
    fun y => meanUtility M v δ V y ξ
  rw [← gumbel_choice hρ hx, hρ.prob_eq _ x hx, mdpChoice, hL ξ]

/-- **The continuation value can be computed from the choice probabilities** (Strzalecki, p. 159;
Hotz and Miller, 1993), for dynamic logit: for every feasible action `x`,
`V(ξ) = u(x, ξ) - log ρ(x, ξ) + E ε`, where `u` is the utility without the shock. -/
theorem claim_12_2_hotz_miller {M : MDP X E} (hL : IsLogitMDP M) {v : X → E → ℝ} {δ : ℝ}
    {V : E → ℝ} (h : Solves M v δ V) {ξ : E} {x : X} (hx : x ∈ (M.menu ξ).1) :
    0 < mdpChoice M v δ V x ξ ∧ V ξ = meanUtility M v δ V x ξ - Real.log (mdpChoice M v δ V x ξ) +
      ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 := by
  have hS : 0 < ∑ y ∈ (M.menu ξ).1, Real.exp (meanUtility M v δ V y ξ) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) (M.menu ξ).2
  rw [claim_12_2_logit_formula hL v δ V hx]
  refine ⟨div_pos (Real.exp_pos _) hS, ?_⟩
  have h1 : V ξ = Real.log (∑ y ∈ (M.menu ξ).1, Real.exp (meanUtility M v δ V y ξ)) +
      ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 := by
    rw [← gumbel_surplus, ← hL ξ]
    exact (congrFun h.2 ξ).symm
  rw [Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp, h1]
  ring

/-- A bounded function that equals its discounted average is zero. -/
theorem eq_zero_of_discounted {M : MDP X E} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a : E → ℝ}
    (ha : BddMeas a) (h : ∀ ξ, ∃ x, a ξ = δ * ∫ ζ, a ζ ∂M.trans x ξ) (ξ : E) : a ξ = 0 := by
  obtain ⟨C, hC⟩ := ha.2
  have key : ∀ n : ℕ, ∀ ξ, |a ξ| ≤ C * δ ^ n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro ξ
      obtain ⟨x, hx⟩ := h ξ
      have h2 := M.trans_markov x
      have h3 := abs_average_le (M.trans x ξ) ih
      rw [hx, abs_mul, abs_of_nonneg h0, pow_succ, ← mul_assoc, mul_comm _ δ]
      exact mul_le_mul_of_nonneg_left h3 h0
  exact eq_zero_of_geometric h0 h1 fun n => key n ξ

/-- **What dynamic logit identifies if the discount factor is known** (Strzalecki, p. 161): two
payoff functions lead to the same choice probabilities iff they differ by a shift
`a(ξ) - δ E[a(ξ') | x, ξ]` with a bounded measurable function `a` of the state. -/
theorem claim_12_4_equivalent_payoffs [Finite X] {M : MDP X E} (hL : IsLogitMDP M)
    {v v' : X → E → ℝ} {δ : ℝ} (hv' : IsPayoff M v') (h0 : 0 ≤ δ) (h1 : δ < 1) {V V' : E → ℝ}
    (h : Solves M v δ V) (h' : Solves M v' δ V') :
    (∀ ξ, ∀ x ∈ (M.menu ξ).1, mdpChoice M v δ V x ξ = mdpChoice M v' δ V' x ξ) ↔
      ∃ a : E → ℝ, BddMeas a ∧
        ∀ ξ, ∀ x ∈ (M.menu ξ).1, v' x ξ = v x ξ + a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ := by
  constructor
  · intro heq
    refine ⟨fun ξ => V' ξ - V ξ, h'.1.sub h.1, fun ξ x hx => ?_⟩
    have h2 := M.trans_markov x
    have h3 := (claim_12_2_hotz_miller hL h hx).2
    have h4 := (claim_12_2_hotz_miller hL h' hx).2
    rw [heq ξ x hx] at h3
    rw [integral_sub (h'.1.integrable _) (h.1.integrable _)]
    simp only [meanUtility] at h3 h4
    linarith
  · rintro ⟨a, ha, hva⟩
    obtain ⟨h2, h3⟩ := claim_12_4_shift hL.shockMean h ha hva
    obtain ⟨W, -, hW, -⟩ := claim_12_2_value hL.shockMean hv' h0 h1
    intro ξ x hx
    rw [hW V' h', ← hW _ h2]
    exact (h3 ξ x hx).symm

/-- **Different shifts give different payoffs** (Strzalecki, p. 161), so that the payoffs with given
choice probabilities are described by exactly one number for every observable state: `k` normalising
assumptions are needed if there are `k` states. -/
theorem claim_12_4_count {M : MDP X E} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a b : E → ℝ}
    (ha : BddMeas a) (hb : BddMeas b)
    (h : ∀ ξ, ∀ x ∈ (M.menu ξ).1, a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ =
      b ξ - δ * ∫ ζ, b ζ ∂M.trans x ξ) : a = b := by
  funext ξ
  refine sub_eq_zero.1 (eq_zero_of_discounted (M := M) h0 h1 (ha.sub hb) (fun ζ => ?_) ξ)
  obtain ⟨x, hx⟩ := (M.menu ζ).2
  have h2 := M.trans_markov x
  refine ⟨x, ?_⟩
  rw [integral_sub (ha.integrable _) (hb.integrable _)]
  linarith [h ζ x hx]

/-- **Point identification with a reference action** (Strzalecki, p. 161), for dynamic logit and a
known discount factor: if the payoff of an action `x₀` that is always feasible is normalised to zero
for all states, then the choice probabilities determine the payoffs of all feasible actions. -/
theorem claim_12_4_reference_action [Finite X] {M : MDP X E} (hL : IsLogitMDP M)
    {v v' : X → E → ℝ} {δ : ℝ} (hv' : IsPayoff M v') (h0 : 0 ≤ δ) (h1 : δ < 1) {V V' : E → ℝ}
    (h : Solves M v δ V) (h' : Solves M v' δ V') {x₀ : X}
    (hx₀ : ∀ ξ, x₀ ∈ (M.menu ξ).1) (hn : ∀ ξ, v x₀ ξ = 0) (hn' : ∀ ξ, v' x₀ ξ = 0)
    (heq : ∀ ξ, ∀ x ∈ (M.menu ξ).1, mdpChoice M v δ V x ξ = mdpChoice M v' δ V' x ξ) :
    ∀ ξ, ∀ x ∈ (M.menu ξ).1, v x ξ = v' x ξ := by
  obtain ⟨a, ha, hva⟩ := (claim_12_4_equivalent_payoffs hL hv' h0 h1 h h').1 heq
  have h2 : ∀ ξ, a ξ = 0 := eq_zero_of_discounted (M := M) h0 h1 ha fun ξ => ⟨x₀, by
    have h3 := hva ξ x₀ (hx₀ ξ)
    rw [hn, hn'] at h3
    linarith⟩
  intro ξ x hx
  rw [hva ξ x hx]
  simp only [h2, integral_zero, mul_zero, add_zero, sub_zero]

/-- **The normalisation of a reference action is without loss of generality** (Strzalecki, p. 161):
if the payoff of `x₀` is bounded, then some payoffs with the same choice probabilities have the
payoff zero for `x₀` in all states. The distribution of the shocks is arbitrary. -/
theorem claim_12_4_normalisation {M : MDP X E} (hM : ShockMean M) {v : X → E → ℝ} {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) {V : E → ℝ} (h : Solves M v δ V) {x₀ : X} (hb : BddMeas (v x₀)) :
    ∃ (v' : X → E → ℝ) (V' : E → ℝ), Solves M v' δ V' ∧ (∀ ξ, v' x₀ ξ = 0) ∧
      ∀ ξ, ∀ x ∈ (M.menu ξ).1, mdpChoice M v' δ V' x ξ = mdpChoice M v δ V x ξ := by
  have h2 := M.trans_markov x₀
  obtain ⟨a, ha, hT, -⟩ := exists_bounded_fixedPoint
    (fun a ξ => δ * ∫ ζ, a ζ ∂M.trans x₀ ξ - v x₀ ξ) h0 h1
    (fun a ha => ((ha.average (M.trans x₀)).const_mul δ).sub hb) fun a b ha hb' C hC ξ => by
      have h3 : δ * ∫ ζ, a ζ ∂M.trans x₀ ξ - v x₀ ξ - (δ * ∫ ζ, b ζ ∂M.trans x₀ ξ - v x₀ ξ) =
          δ * ∫ ζ, (a ζ - b ζ) ∂M.trans x₀ ξ := by
        rw [integral_sub (ha.integrable _) (hb'.integrable _)]
        ring
      have h4 := abs_average_le (M.trans x₀ ξ) hC
      rw [h3, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h4 h0
  obtain ⟨h5, h6⟩ := claim_12_4_shift hM h ha
    (v' := fun x ξ => v x ξ + a ξ - δ * ∫ ζ, a ζ ∂M.trans x ξ) fun _ _ _ => rfl
  refine ⟨_, _, h5, fun ξ => ?_, h6⟩
  have h7 := congrFun hT ξ
  linarith

end Strzalecki.ConsiderationDynamic
