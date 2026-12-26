/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.ProblemTwoBuyers
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Types close to independence, and generic priors

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.6 (pp. 127-128).

* `claim_6_4_6_payment_bound`: if a report changes the expected payments of two types by different
  amounts, the size of the payments is at least the required difference of incentives divided by the
  distance of the beliefs of the two types.
* `claim_6_4_6_near_independence`: so the payments that deter a profitable lie exceed every bound
  if the prior is close enough, in Euclidean space, to one with independent types.
  `claim_6_4_6_two_buyers`: the numbers for the two buyers of Problem (a).
* `claim_6_4_6_open`, `claim_6_4_6_dense`, `claim_6_4_6_generic`: for fixed finite type spaces with
  `#Θᵢ ≤ #Θ₋ᵢ` the Crémer-McLean condition holds for a dense set of priors, and it is stable under
  small changes of the prior.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self)
open Filter Topology

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ} {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
  {t : ι → ((i : ι) → Θ i) → ℝ}

/-! ## Large payments -/

/-- The distance (sum of absolute differences) of the beliefs of two types. -/
noncomputable def beliefDistance (P : SignalLaw Θ) (i : ι) (x r : Θ i) : ℝ :=
  ∑ o, |P.beliefs i x o - P.beliefs i r o|

/-- What the type `x` of agent `i` would gain from the report `r` if `x` expected the payment that
the type `r` expects. The belief revelation scheme has to make up for this. -/
noncomputable def temptation (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (x r : Θ i) : ℝ :=
  (interimMean P i x (fun o => u i (q (glue i r o)) x) -
      interimMean P i r fun o => t i (glue i r o)) -
    (interimMean P i x (fun o => u i (q (glue i x o)) x) -
      interimMean P i x fun o => t i (glue i x o))

/-- The temptation depends only on the decision rule and the interim payments, so it is the same for
all mechanisms that are equivalent in the sense of Proposition 6.4. -/
theorem IsInterimEquivalentFin.temptation_eq {t' : ι → ((i : ι) → Θ i) → ℝ}
    (h : IsInterimEquivalentFin P q t q t') (i : ι) (x r : Θ i) :
    temptation P u q t' i x r = temptation P u q t i x r := by
  rw [temptation, temptation, h.2, h.2]

/-- **Incentives need large payments if beliefs are close** (Börgers, p. 127). In a Bayesian
incentive-compatible mechanism in which the payments of agent `i` after the report `r` are at most
`M` in absolute value, the temptation of `x` to report `r` is at most `M` times the distance of the
beliefs of `x` and `r`. -/
theorem claim_6_4_6_payment_bound (hB : IsBICFin P u q t) {i : ι} (x r : Θ i) {M : ℝ}
    (hM : ∀ o, |t i (glue i r o)| ≤ M) :
    temptation P u q t i x r ≤ M * beliefDistance P i x r := by
  have h1 := hB i x r
  rw [interimMean_sub, interimMean_sub] at h1
  have h2 : interimMean P i x (fun o => t i (glue i r o)) -
      interimMean P i r (fun o => t i (glue i r o)) ≤ M * beliefDistance P i x r := by
    rw [interimMean, interimMean, ← Finset.sum_sub_distrib, beliefDistance, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← sub_mul, mul_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM o) (abs_nonneg _)
  rw [temptation]
  linarith

/-- The belief of a type is a continuous function of the prior where the type has positive
probability. -/
theorem continuousAt_belief {p : ((i : ι) → Θ i) → ℝ} {i : ι} {x : Θ i}
    (hp : ∑ o, p (glue i x o) ≠ 0) (o : Others Θ i) :
    ContinuousAt (fun p : ((i : ι) → Θ i) → ℝ => p (glue i x o) / ∑ o, p (glue i x o)) p := by
  have h1 : Continuous fun p : ((i : ι) → Θ i) → ℝ => ∑ o, p (glue i x o) :=
    continuous_finsetSum _ fun o _ => continuous_apply _
  exact (continuous_apply _).continuousAt.div h1.continuousAt hp

/-- **Priors close to independence need large payments** (Börgers, p. 127 and note 3). Let `P₀` be a
prior with independent types that all have positive probability. For all `g > 0` and `M` there is
`δ > 0` with the following property. If the prior `P` differs from `P₀` by less than `δ` at every
type vector, then in every Bayesian incentive-compatible mechanism, some payment of every agent `i`
after every report `r` that tempts some type `x` by at least `g` is larger than `M` in absolute
value. -/
theorem claim_6_4_6_near_independence {P₀ : SignalLaw Θ} (hI : TypesIndependentFin P₀)
    (hP₀ : ∀ i x, 0 < P₀.marginal i x) {g : ℝ} (hg : 0 < g) (M : ℝ) :
    ∃ δ > 0, ∀ P : SignalLaw Θ, (∀ θ, |P.p θ - P₀.p θ| < δ) →
      ∀ (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ),
        IsBICFin P u q t → ∀ i (x r : Θ i), g ≤ temptation P u q t i x r →
          ∃ o, M < |t i (glue i r o)| := by
  let D : (Σ i, Θ i × Θ i) → (((i : ι) → Θ i) → ℝ) → ℝ := fun s p =>
    ∑ o, |p (glue s.1 s.2.1 o) / ∑ o, p (glue s.1 s.2.1 o) -
      p (glue s.1 s.2.2 o) / ∑ o, p (glue s.1 s.2.2 o)|
  have h0 : ∀ s, D s P₀.p = 0 := by
    rintro ⟨i, x, r⟩
    refine Finset.sum_eq_zero fun o _ => ?_
    change |P₀.beliefs i x o - P₀.beliefs i r o| = 0
    rw [hI, hI, sub_self, abs_zero]
  have hc : ∀ s, ContinuousAt (D s) P₀.p := by
    rintro ⟨i, x, r⟩
    refine tendsto_finsetSum _ fun o _ => ?_
    exact ((continuousAt_belief (hP₀ i x).ne' o).sub (continuousAt_belief (hP₀ i r).ne' o)).abs
  have hM : 0 < |M| + 1 := by positivity
  have hev : ∀ᶠ p in 𝓝 P₀.p, ∀ s, D s p < g / (|M| + 1) := by
    refine eventually_all.2 fun s => ?_
    have h1 := (hc s).eventually_lt_const (u := g / (|M| + 1)) (by rw [h0]; positivity)
    exact h1
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun P hP u q t hB i x r hgt => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : D ⟨i, x, r⟩ P.p < g / (|M| + 1) := h ((dist_pi_lt_iff hδ).2 hP) _
  have h2 : beliefDistance P i x r < g / (|M| + 1) := h1
  have h3 := claim_6_4_6_payment_bound hB x r (M := |M| + 1) fun o =>
    (hcon o).trans ((le_abs_self M).trans (by linarith))
  rw [lt_div_iff₀ hM] at h2
  linarith

/-- **The numbers for the two buyers of Problem (a)** (Börgers, pp. 127-129). In the mechanism of
`problem_6_a_iii` the temptation of buyer 1 with the valuation 4 to report 3 is 1 for every `ε`, the
distance of the beliefs of the two types is `8ε`, and so some payment after the report 3 is at
least `1/(8ε)` in absolute value. -/
theorem claim_6_4_6_two_buyers {ε : ℝ} (h : 0 < ε ∧ ε < 1 / 4) :
    temptation (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) 0 1 0 = 1 ∧
      beliefDistance (buyersPrior ε h) 0 1 0 = 8 * ε ∧
      ∀ M, (∀ θ, |buyersPayment ε 0 θ| ≤ M) → 1 / (8 * ε) ≤ M := by
  have h1 : temptation (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) 0 1 0 = 1 := by
    have e : ∀ x (r : Fin 2), interimMean (buyersPrior ε h) 0 x (fun o =>
        buyersUtility 0 (buyersRule (glue 0 r o)) x) = buyersValue 0 x := by
      intro x r
      have e : ∀ o : Others (fun _ : Fin 2 => Fin 2) 0,
          buyersUtility 0 (buyersRule (glue 0 r o)) x = buyersValue 0 x * 1 := fun _ => rfl
      simp only [e, mul_one]
      exact interimMean_const (buyersPrior_marginal_pos h 0 x).ne' _
    rw [temptation, e, e, buyersPayment_mean, buyersPayment_mean]
    norm_num [buyersValue]
  have h2 : beliefDistance (buyersPrior ε h) 0 1 0 = 8 * ε := by
    rw [beliefDistance, sum_otherType]
    simp only [beliefs_two, buyersPrior_marginal, buyersPrior_pair, Fin.sum_univ_two]
    norm_num
    rw [abs_of_neg (by linarith [h.1]), abs_of_pos (by linarith [h.1])]
    ring
  refine ⟨h1, h2, fun M hM => ?_⟩
  have h3 := claim_6_4_6_payment_bound (problem_6_a_iii h).1 (i := 0) 1 0 (M := M) fun o => hM _
  rw [h1, h2] at h3
  rw [div_le_iff₀ (by linarith [h.1])]
  exact h3

/-! ## Generic priors -/

/-- **The Crémer-McLean condition is stable** (Börgers, p. 128): if a prior satisfies it, so do all
priors which are close enough. -/
theorem claim_6_4_6_open (hc : CremerMcLean P) :
    ∃ δ > 0, ∀ P' : SignalLaw Θ, (∀ θ, |P'.p θ - P.p θ| < δ) → CremerMcLean P' := by
  have hpos := hc.marginal_pos
  choose z hz0 hz using fun i r => exists_beliefScheme hc i r
  let E : (i : ι) → Θ i → Θ i → (((i : ι) → Θ i) → ℝ) → ℝ := fun i x r p =>
    ∑ o, p (glue i x o) / (∑ o, p (glue i x o)) * z i r o
  have hE : ∀ i x r, ContinuousAt (E i x r) P.p := fun i x r =>
    tendsto_finsetSum _ fun o _ =>
      ((continuousAt_belief (hpos i x).ne' o).mul continuousAt_const)
  have h1 : ∀ i x, ∀ᶠ p in 𝓝 P.p, 0 < ∑ o, p (glue i x o) := by
    intro i x
    have h : Continuous fun p : ((i : ι) → Θ i) → ℝ => ∑ o, p (glue i x o) :=
      continuous_finsetSum _ fun o _ => continuous_apply _
    exact h.continuousAt.eventually_const_lt (hpos i x)
  have h2 : ∀ i x r, x ≠ r → ∀ᶠ p in 𝓝 P.p, E i r r p < E i x r p := by
    intro i x r hx
    refine (hE i r r).eventually_lt (hE i x r) ?_
    change interimMean P i r (z i r) < interimMean P i x (z i r)
    rw [hz0]
    exact hz i r x hx
  have h3 : ∀ᶠ p in 𝓝 P.p, ∀ i (x : Θ i), 0 < ∑ o, p (glue i x o) :=
    eventually_all.2 fun i => eventually_all.2 (h1 i)
  have h4 : ∀ᶠ p in 𝓝 P.p, ∀ i (x r : Θ i), x ≠ r → E i r r p < E i x r p := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun r => ?_
    by_cases hx : x = r
    · exact Eventually.of_forall fun p h => absurd hx h
    · exact (h2 i x r hx).mono fun p h _ => h
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h3.and h4)
  refine ⟨δ, hδ, fun P' hP' => ?_⟩
  obtain ⟨h5, h6⟩ := h ((dist_pi_lt_iff hδ).2 hP')
  have hpos' : ∀ i x, 0 < P'.marginal i x := h5
  refine (cremerMcLean_iff_scheme hpos').2 fun i r =>
    ⟨fun o => z i r o - interimMean P' i r (z i r), ?_, fun x hx => ?_⟩
  · rw [interimMean_sub, interimMean_const (hpos' i r).ne', sub_self]
  · rw [interimMean_sub, interimMean_const (hpos' i x).ne']
    exact sub_pos.2 (h6 i x r hx)

/-- If for each agent the joint probabilities contain a nonsingular square matrix with one row for
each type, the Crémer-McLean condition holds. -/
theorem cremerMcLean_of_det [∀ i, DecidableEq (Θ i)] (hP : ∀ i x, 0 < P.marginal i x)
    (e : (i : ι) → Θ i → Others Θ i)
    (h : ∀ i, (Matrix.of fun x y : Θ i => P.p (glue i x (e i y))).det ≠ 0) : CremerMcLean P := by
  intro i r
  rintro ⟨lam, -, hr, hl⟩
  refine h i (Matrix.exists_vecMul_eq_zero_iff.1
    ⟨fun y => (if y = r then 1 else -lam y) / P.marginal i y, fun h0 => ?_, ?_⟩)
  · have := congrFun h0 r
    simp only [↓reduceIte, Pi.zero_apply] at this
    exact (div_pos one_pos (hP i r)).ne' this
  · funext y
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 : ∀ x, (if x = r then 1 else -lam x) / P.marginal i x * P.p (glue i x (e i y)) =
        (if x = r then P.beliefs i r (e i y) else 0) - lam x * P.beliefs i x (e i y) := by
      intro x
      rw [← P.marginal_mul_beliefs]
      have := (hP i x).ne'
      by_cases hx : x = r
      · subst hx
        simp only [↓reduceIte, hr, zero_mul, sub_zero]
        field_simp
      · simp only [hx, ↓reduceIte, zero_sub]
        field_simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hl, sub_self]

/-- **Generic priors satisfy the Crémer-McLean condition** (Börgers, p. 128). Let the type spaces be
fixed and finite, and let every agent have at most as many types as there are vectors of types of
the others. Then arbitrarily close to every prior there is one of full support which satisfies the
condition. -/
theorem claim_6_4_6_dense (hcard : ∀ i, Fintype.card (Θ i) ≤ Fintype.card (Others Θ i))
    (P : SignalLaw Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P' : SignalLaw Θ, (∀ θ, 0 < P'.p θ) ∧ (∀ θ, |P'.p θ - P.p θ| < δ) ∧ CremerMcLean P' := by
  classical
  have hemb : ∀ i, ∃ e : Θ i → Others Θ i, Function.Injective e := fun i => by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hcard i)
    exact ⟨e, e.injective⟩
  choose e he using hemb
  let M : (i : ι) → (((i : ι) → Θ i) → ℝ) → Matrix (Θ i) (Θ i) ℝ := fun i p =>
    Matrix.of fun x y => p (glue i x (e i y))
  let U : ι → Set (((i : ι) → Θ i) → ℝ) := fun i => {p | (M i p).det ≠ 0}
  have hMc : ∀ i, Continuous (M i) := fun i =>
    continuous_matrix fun x y => continuous_apply _
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_ne_fun (hMc i).matrix_det continuous_const
  have hUd : ∀ i, Dense (U i) := by
    intro i p
    let w : ((i : ι) → Θ i) → ℝ := fun θ => if others i θ = e i (θ i) then 1 else 0
    let f : ℝ → ((i : ι) → Θ i) → ℝ := fun s θ => p θ + s * w θ
    have hf : Continuous f := by
      refine continuous_pi fun θ => ?_
      exact continuous_const.add (continuous_id.mul continuous_const)
    have h1 : ∀ s, M i (f s) = Matrix.scalar (Θ i) s - -M i p := by
      intro s
      ext x y
      simp only [M, f, w, Matrix.of_apply, others_glue, glue_self, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply, (he i).eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp; ring
      · simp [hxy, Ne.symm hxy]
    have h2 : ∀ s, f s ∈ U i ↔ ¬ (-M i p).charpoly.IsRoot s := by
      intro s
      simp only [U, Set.mem_ofPred_eq, h1, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have h3 : Dense {s | f s ∈ U i} := by
      have h4 : {s | f s ∈ U i} = ((-M i p).charpoly.roots.toFinset : Set ℝ)ᶜ := by
        ext s
        simp only [h2, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
      rw [h4]
      exact (Finset.countable_toSet _).dense_compl ℝ
    have h5 : f 0 ∈ closure (U i) :=
      closure_mono (Set.image_subset_iff.2 fun s hs => hs)
        (image_closure_subset_closure_image hf ⟨0, h3 0, rfl⟩)
    have h6 : f 0 = p := by funext θ; simp [f]
    rwa [h6] at h5
  have hD : Dense (⋂ i, U i) := dense_iInter_of_isOpen hUo hUd
  have hsum : Continuous fun p : ((i : ι) → Θ i) → ℝ => ∑ θ, p θ :=
    continuous_finsetSum _ fun θ _ => continuous_apply θ
  have hN : ∀ θ, ContinuousAt (fun p : ((i : ι) → Θ i) → ℝ => p θ / ∑ θ, p θ) P.p := fun θ =>
    (continuous_apply θ).continuousAt.div hsum.continuousAt (by rw [P.total]; exact one_ne_zero)
  have hV : ∀ᶠ p in 𝓝 P.p, ∀ θ, |p θ / ∑ θ, p θ - P.p θ| < δ := by
    refine eventually_all.2 fun θ => ?_
    have h1 : ContinuousAt (fun p : ((i : ι) → Θ i) → ℝ => |p θ / ∑ θ, p θ - P.p θ|) P.p :=
      ((hN θ).sub continuousAt_const).abs
    refine h1.eventually_lt_const ?_
    change |P.p θ / ∑ θ, P.p θ - P.p θ| < δ
    rw [P.total, div_one, sub_self, abs_zero]
    exact hδ
  obtain ⟨V, hVs, hVo, hPV⟩ := eventually_nhds_iff.1 hV
  let O : Set (((i : ι) → Θ i) → ℝ) := {p | ∀ θ, 0 < p θ}
  have hO : IsOpen O := by
    have : O = ⋂ θ, {p | 0 < p θ} := by ext; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun θ => isOpen_lt continuous_const (continuous_apply θ)
  have hVO : (V ∩ O).Nonempty := by
    have h1 : Continuous fun s : ℝ => fun θ => P.p θ + s :=
      continuous_pi fun θ => continuous_const.add continuous_id
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (fun θ => P.p θ + s) ∈ V := by
      refine (h1.tendsto 0).mono_left nhdsWithin_le_nhds (hVo.mem_nhds ?_)
      simpa using hPV
    obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨_, hs, fun θ => add_pos_of_nonneg_of_pos (P.nonneg θ) hs0⟩
  obtain ⟨p, ⟨hpV, hpO⟩, hpU⟩ := hD.inter_open_nonempty _ (hVo.inter hO) hVO
  have hne : Nonempty ((i : ι) → Θ i) := by
    by_contra h1
    have := not_nonempty_iff.1 h1
    simpa using P.total
  have hS : 0 < ∑ θ, p θ := Finset.sum_pos (fun θ _ => hpO θ) Finset.univ_nonempty
  let P' : SignalLaw Θ :=
    { p := fun θ => p θ / ∑ θ, p θ
      nonneg := fun θ => (div_pos (hpO θ) hS).le
      total := by rw [← Finset.sum_div, div_self hS.ne'] }
  have hP' : ∀ θ, 0 < P'.p θ := fun θ => div_pos (hpO θ) hS
  refine ⟨P', hP', hVs p hpV, cremerMcLean_of_det (marginal_pos hP') e fun i => ?_⟩
  have h1 : (Matrix.of fun x y : Θ i => P'.p (glue i x (e i y))) =
      (∑ θ, p θ)⁻¹ • M i p := by
    ext x y
    change p _ / _ = (∑ θ, p θ)⁻¹ * p _
    rw [div_eq_inv_mul]
  rw [h1, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_pos.2 hS).ne') (Set.mem_iInter.1 hpU i)

/-- **Genericity** (Börgers, p. 128): for fixed finite type spaces with `#Θᵢ ≤ #Θ₋ᵢ` for all agents,
arbitrarily close to every prior there is one of full support such that all priors in a
neighbourhood of it satisfy the Crémer-McLean condition. -/
theorem claim_6_4_6_generic (hcard : ∀ i, Fintype.card (Θ i) ≤ Fintype.card (Others Θ i))
    (P : SignalLaw Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P' : SignalLaw Θ, (∀ θ, 0 < P'.p θ) ∧ (∀ θ, |P'.p θ - P.p θ| < δ) ∧
      ∃ η > 0, ∀ R : SignalLaw Θ, (∀ θ, |R.p θ - P'.p θ| < η) → CremerMcLean R := by
  obtain ⟨P', h1, h2, h3⟩ := claim_6_4_6_dense hcard P hδ
  exact ⟨P', h1, h2, claim_6_4_6_open h3⟩

end Borgers.BayesianDesign
