/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TopkisDynamicStochastic.DecisionProcessExamples

/-!
# Decision processes in a random environment (Topkis, Subsection 3.9.2, p. 166)

The state is a pair `(e, t)`. The first component is an environment that moves as a Markov process
and is not influenced by the decisions; the second component is influenced by the decisions. No
order on the environments is used.

* `EnvironmentModel P Q K k`: the next state is drawn in two steps. The next environment `e'` has
  the distribution `Q i e`, and given `e'` the second component has the conditional distribution
  `K i x (e, t) e'`.
* `EnvironmentIncreasing`, `EnvironmentSupermodular`: the hypotheses of Lemma 3.9.4 and Theorem
  3.9.2 for each fixed environment, in terms of the conditional distributions.
* `claim_3_9_environment_value`: the version of Lemma 3.9.4.
* `claim_3_9_environment_a`, `_b`, `_c`: the versions of the parts of Theorem 3.9.2, with (c) and
  (d) together.
* `claim_3_9_environment_infinite`: the versions for the infinite horizon.
* `claim_3_9_environment_instance`: concrete data.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open ProbabilityTheory (Kernel IsMarkovKernel)

/-- The section of the set `S_i` at the environment `e`: pairs of a decision and a second component
of the state (Topkis, p. 166). -/
def environmentGraph {α E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ]
    (P : DecisionModel α (E × σ)) (i : ℕ) (e : E) : Set (α × σ) :=
  {p | (p.1, (e, p.2)) ∈ P.graph i}

variable {α E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ] (P : DecisionModel α (E × σ))
  (Q : ℕ → E → Measure E) (K : ℕ → α → E × σ → Kernel E σ) (k : ℕ)

/-- A decision process **in a random environment** (Topkis, p. 166): given the state `(e, t)` and
the decision `x` in period `i`, the next environment has the distribution `Q i e`, which depends
neither on `x` nor on `t`, and `K i x (e, t) e'` is the conditional distribution of the second
component of the next state given the next environment `e'`. -/
structure EnvironmentModel : Prop where
  environment_probability : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ e, IsProbabilityMeasure (Q i e)
  conditional_markov : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i,
    IsMarkovKernel (K i p.1 p.2)
  trans_eq : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i,
    P.trans i p.1 p.2 = (Q i p.2.1).compProd (K i p.1 p.2)

/-- The hypotheses of Lemma 3.9.4 for each fixed environment (Topkis, p. 166). -/
structure EnvironmentIncreasing [Preorder σ] : Prop where
  decisions_subset : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ e s t, (e, s) ∈ P.states i → (e, t) ∈ P.states i →
    s ≤ t → P.decisions i (e, s) ⊆ P.decisions i (e, t)
  ret_monotone : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x e,
    MonotoneOn (fun t => P.ret i x (e, t)) {t | (x, t) ∈ environmentGraph P i e}
  trans_increasing : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x e e',
    StochIncreasingOn (fun t => K i x (e, t) e') {t | (x, t) ∈ environmentGraph P i e}

/-- The hypotheses of Theorem 3.9.2 for each fixed environment (Topkis, p. 166). -/
structure EnvironmentSupermodular [Lattice α] [Lattice σ] : Prop where
  increasing : EnvironmentIncreasing P K k
  sublattice : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ e, IsSublattice (environmentGraph P i e)
  ret_supermodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ e,
    SupermodularOn (fun p : α × σ => P.ret i p.1 (e, p.2)) (environmentGraph P i e)
  trans_supermodular : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ e e',
    StochSupermodularOn (fun p : α × σ => K i p.1 (e, p.2) e') (environmentGraph P i e)

/-! ### Expectations in two steps -/

/-- If four families of conditional distributions satisfy `a(S) + b(S) ≤ c(S) + d(S)` for each
increasing set and each environment, then the same inequality holds for the expectations of a
function that is increasing in the second component of the state for each environment. -/
theorem environment_integral_le {E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {Q : Measure E} [IsProbabilityMeasure Q] {a b c d : Kernel E σ} [IsMarkovKernel a]
    [IsMarkovKernel b] [IsMarkovKernel c] [IsMarkovKernel d]
    (hS : ∀ e, ∀ ⦃S : Set σ⦄, IsUpperSet S → MeasurableSet S →
      (a e).real S + (b e).real S ≤ (c e).real S + (d e).real S)
    {D : Set (E × σ)} (hD : MeasurableSet D) (ha : Q.compProd a Dᶜ = 0)
    (hb : Q.compProd b Dᶜ = 0) (hc : Q.compProd c Dᶜ = 0) (hd : Q.compProd d Dᶜ = 0)
    {V : E × σ → ℝ} (hmono : ∀ e, MonotoneOn (fun t => V (e, t)) {t | (e, t) ∈ D})
    (hm : Measurable fun p : D => V p) (hVa : Integrable V (Q.compProd a))
    (hVb : Integrable V (Q.compProd b)) (hVc : Integrable V (Q.compProd c))
    (hVd : Integrable V (Q.compProd d)) :
    ∫ w, V w ∂Q.compProd a + ∫ w, V w ∂Q.compProd b ≤
      ∫ w, V w ∂Q.compProd c + ∫ w, V w ∂Q.compProd d := by
  have hsupp : ∀ (κ : Kernel E σ) [IsMarkovKernel κ], Q.compProd κ Dᶜ = 0 →
      ∀ᵐ e ∂Q, κ e {t | (e, t) ∈ D}ᶜ = 0 := fun κ _ h =>
    Measure.ae_ae_of_ae_compProd (p := fun p => p ∈ D) (mem_ae_iff.2 h)
  have hinn : ∀ (κ : Kernel E σ) [IsMarkovKernel κ], Integrable V (Q.compProd κ) →
      (∀ᵐ e ∂Q, Integrable (fun t => V (e, t)) (κ e)) ∧
        Integrable (fun e => ∫ t, V (e, t) ∂κ e) Q := fun κ _ h =>
    ⟨((Measure.integrable_compProd_iff h.aestronglyMeasurable).1 h).1,
      h.integral_compProd⟩
  have key : ∀ᵐ e ∂Q, ∫ t, V (e, t) ∂a e + ∫ t, V (e, t) ∂b e ≤
      ∫ t, V (e, t) ∂c e + ∫ t, V (e, t) ∂d e := by
    filter_upwards [hsupp a ha, hsupp b hb, hsupp c hc, hsupp d hd, (hinn a hVa).1, (hinn b hVb).1,
      (hinn c hVc).1, (hinn d hVd).1] with e sa sb sc sd ia ib ic id
    have hDe : MeasurableSet {t | (e, t) ∈ D} := measurable_prodMk_left hD
    have hme : Measurable fun t : {t | (e, t) ∈ D} => V (e, t) :=
      hm.comp (((measurable_const (a := e)).prodMk measurable_subtype_coe).subtype_mk
        (h := fun t : {t | (e, t) ∈ D} => t.2))
    -- the four distributions, indexed by the lattice `{0, 1}²`
    let μ : Bool × Bool → Measure σ := fun j =>
      bif j.1 then (bif j.2 then c e else b e) else bif j.2 then a e else d e
    have h := corollary_3_9_1_b_support (μ := μ) (T := Set.univ)
      ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
      (by rintro ⟨_ | _, _ | _⟩ - <;> dsimp only [μ, cond] <;> infer_instance) hDe
      (by rintro ⟨_ | _, _ | _⟩ - <;> assumption)
      (by
        intro S hU hSm
        have h0 := hS e hU hSm
        rintro ⟨_ | _, _ | _⟩ - ⟨_ | _, _ | _⟩ - <;>
          simp only [μ, Prod.mk_sup_mk, Prod.mk_inf_mk, Bool.sup_eq_bor, Bool.inf_eq_band,
            Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true, cond] <;> linarith)
      (hmono e) hme (by rintro ⟨_ | _, _ | _⟩ - <;> assumption)
    exact h (x := (false, true)) trivial (y := (true, false)) trivial
  rw [Measure.integral_compProd hVa, Measure.integral_compProd hVb, Measure.integral_compProd hVc,
    Measure.integral_compProd hVd, ← integral_add (hinn a hVa).2 (hinn b hVb).2,
    ← integral_add (hinn c hVc).2 (hinn d hVd).2]
  exact integral_mono_ae ((hinn a hVa).2.add (hinn b hVb).2) ((hinn c hVc).2.add (hinn d hVd).2) key

/-- The expectation of a function that is increasing in the second component for each environment is
increasing in the second component of the present state. -/
theorem environment_monotone_step {α E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E} {K : ℕ → α → E × σ → Kernel E σ}
    {k : ℕ} (hP : IsRegular P k) (hE : EnvironmentModel P Q K k)
    (hI : EnvironmentIncreasing P K k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) {V : E × σ → ℝ}
    (hmono : ∀ e, MonotoneOn (fun t => V (e, t)) {t | (e, t) ∈ P.states (i + 1)})
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) (x : α) (e : E) :
    MonotoneOn (fun t => P.ret i x (e, t) + P.γ * ∫ w, V w ∂P.trans i x (e, t))
      {t | (x, t) ∈ environmentGraph P i e} := by
  intro s hs t ht hst
  have := hE.environment_probability h1 h2 e
  have := hE.conditional_markov h1 h2 (x, (e, s)) hs
  have := hE.conditional_markov h1 h2 (x, (e, t)) ht
  have es := hE.trans_eq h1 h2 (x, (e, s)) hs
  have et := hE.trans_eq h1 h2 (x, (e, t)) ht
  have ss := hP.support h1 h2 (x, (e, s)) hs
  have st := hP.support h1 h2 (x, (e, t)) ht
  have is := hint (x, (e, s)) hs
  have it := hint (x, (e, t)) ht
  dsimp only at es et ss st is it
  have h := hI.ret_monotone h1 h2.le x e hs ht hst
  dsimp only at h ⊢
  rw [es] at ss is ⊢
  rw [et] at st it ⊢
  have h3 := environment_integral_le (Q := Q i e)
    (fun e' S hU hSm => add_le_add (hI.trans_increasing h1 h2 x e e' hU hSm hs ht hst)
      (le_refl ((K i x (e, t) e').real S)))
    (hP.measurable_states (i := i + 1) (by omega) (by omega)) ss st st st hmono hm is it it it
  exact add_le_add h (mul_le_mul_of_nonneg_left (by linarith) hP.γ_nonneg)

/-- The induction for the version of Lemma 3.9.4 in a random environment. -/
theorem environment_value_monotone {α E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E} {K : ℕ → α → E × σ → Kernel E σ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hE : EnvironmentModel P Q K k)
    (hI : EnvironmentIncreasing P K k) : ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ e,
      MonotoneOn (fun t => P.value n i (e, t)) {t | (e, t) ∈ P.states i} := by
  have hmax : ∀ {n i : ℕ}, 1 ≤ i → i + n = k → ∀ e,
      (∀ x, MonotoneOn (fun t => P.postValue n i x (e, t)) {t | (x, t) ∈ environmentGraph P i e}) →
      MonotoneOn (fun t => P.value n i (e, t)) {t | (e, t) ∈ P.states i} := by
    intro n i h1 h2 e hG s hs t ht hst
    obtain ⟨⟨x, hx, he⟩, -⟩ := value_isGreatest hP h1 (by omega) hs
    have hxt := hI.decisions_subset h1 (by omega) e s t hs ht hst hx
    dsimp only at he ⊢
    rw [← he]
    exact (hG x (show (x, (e, s)) ∈ P.graph i from ⟨hs, hx⟩)
      (show (x, (e, t)) ∈ P.graph i from ⟨ht, hxt⟩) hst).trans
      ((value_isGreatest hP h1 (by omega) ht).2 ⟨x, hxt, rfl⟩)
  intro n
  induction n with
  | zero => exact fun h1 h2 e => hmax h1 h2 e fun x => hI.ret_monotone h1 (by omega) x e
  | succ n ih =>
    exact fun h1 h2 e => hmax h1 h2 e fun x =>
      environment_monotone_step hP hE hI h1 (by omega) (ih (by omega) (by omega))
        (hm (by omega) (by omega)) (fun p hp => value_integrable hP hm h1 h2 hp) x e

/-- **Lemma 3.9.4 in a random environment** (Topkis, p. 166): under its hypotheses for each fixed
environment, `f_i(e, t)` is increasing in `t` for each environment `e`. -/
theorem claim_3_9_environment_value {α E σ : Type*} [MeasurableSpace E] [TopologicalSpace σ]
    [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Preorder σ] [OrderClosedTopology σ]
    {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E} {K : ℕ → α → E × σ → Kernel E σ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hE : EnvironmentModel P Q K k)
    (hI : EnvironmentIncreasing P K k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) (e : E) :
    MonotoneOn (fun t => P.f k i (e, t)) {t | (e, t) ∈ P.states i} :=
  environment_value_monotone hP hm hE hI (k - i) h1 (by omega) e

/-- One step of the backward induction: the return plus the expected value of a function that is
increasing in the second component for each environment is supermodular in `(x, t)` for each
environment. -/
theorem environment_supermodular_step {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h3 : i < k) {V : E × σ → ℝ}
    (hmono : ∀ e, MonotoneOn (fun t => V (e, t)) {t | (e, t) ∈ P.states (i + 1)})
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) (e : E) :
    SupermodularOn (fun p : α × σ => P.ret i p.1 (e, p.2) +
      P.γ * ∫ w, V w ∂P.trans i p.1 (e, p.2)) (environmentGraph P i e) := by
  intro p hp q hq
  have hj := (hS.sublattice h1 h3.le e).supClosed hp hq
  have hi := (hS.sublattice h1 h3.le e).infClosed hp hq
  have h := hS.ret_supermodular h1 h3.le e hp hq
  have := hE.environment_probability h1 h3 e
  have := hE.conditional_markov h1 h3 (p.1, (e, p.2)) hp
  have := hE.conditional_markov h1 h3 (q.1, (e, q.2)) hq
  have := hE.conditional_markov h1 h3 ((p ⊔ q).1, (e, (p ⊔ q).2)) hj
  have := hE.conditional_markov h1 h3 ((p ⊓ q).1, (e, (p ⊓ q).2)) hi
  have hall : ∀ r ∈ environmentGraph P i e,
      P.trans i r.1 (e, r.2) = (Q i e).compProd (K i r.1 (e, r.2)) ∧
        (Q i e).compProd (K i r.1 (e, r.2)) (P.states (i + 1))ᶜ = 0 ∧
        Integrable V ((Q i e).compProd (K i r.1 (e, r.2))) := by
    intro r hr
    have he := hE.trans_eq h1 h3 (r.1, (e, r.2)) hr
    have hs := hP.support h1 h3 (r.1, (e, r.2)) hr
    have hn := hint (r.1, (e, r.2)) hr
    dsimp only at he hs hn
    rw [he] at hs hn
    exact ⟨he, hs, hn⟩
  have hV := environment_integral_le (Q := Q i e)
    (fun e' S hU hSm => hS.trans_supermodular h1 h3 e e' hU hSm hp hq)
    (hP.measurable_states (i := i + 1) (by omega) (by omega)) (hall p hp).2.1 (hall q hq).2.1
    (hall _ hj).2.1 (hall _ hi).2.1
    hmono hm (hall p hp).2.2 (hall q hq).2.2
    (hall _ hj).2.2 (hall _ hi).2.2
  have h4 := mul_le_mul_of_nonneg_left hV hP.γ_nonneg
  dsimp only at h ⊢
  rw [(hall p hp).1, (hall q hq).1, (hall _ hj).1, (hall _ hi).1]
  linarith

/-- **Theorem 3.9.2(a) in a random environment** (Topkis, p. 166): for each environment `e` the
function `g_i(x, (e, t))` is supermodular in `(x, t)`. -/
theorem claim_3_9_environment_a {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) (e : E) :
    SupermodularOn (fun p : α × σ => P.g k i p.1 (e, p.2)) (environmentGraph P i e) := by
  rcases h2.eq_or_lt with rfl | h3
  · simp only [(equation_3_9_2 P i _ _).1]
    exact hS.ret_supermodular h1 le_rfl e
  simp only [(equation_3_9_2 P k _ _).2 i h3]
  exact environment_supermodular_step hP hE hS h1 h3
    (claim_3_9_environment_value hP hm hE hS.increasing (by omega) (by omega))
    (measurableValues_iff.1 hm (i + 1) (by omega) (by omega))
    (fun r hr => value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hr) e

/-- The section of `environmentGraph` at a second component is the set of feasible decisions. -/
theorem sectionAt_environmentGraph {α E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ]
    (P : DecisionModel α (E × σ)) {i : ℕ} {e : E} {t : σ} (ht : (e, t) ∈ P.states i) :
    sectionAt (environmentGraph P i e) t = P.decisions i (e, t) :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-- Maximization of a function that is supermodular in `(x, t)` for the environment `e`: the maximum
is supermodular in `t`, and the set of maximizers is increasing in `t`, with increasing greatest and
least elements. -/
theorem environment_maximum {α E σ : Type*} [Lattice α] [MeasurableSpace E] [MeasurableSpace σ]
    [Lattice σ] {P : DecisionModel α (E × σ)} {k : ℕ} (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) {e : E} (hsub : IsSublattice (environmentGraph P i e)) {G : α → E × σ → ℝ}
    (hG : SupermodularOn (fun p : α × σ => G p.1 (e, p.2)) (environmentGraph P i e))
    {V : E × σ → ℝ} (hV : ∀ s ∈ P.states i,
      IsGreatest ((fun x => G x s) '' P.decisions i s) (V s)) :
    SupermodularOn (fun t => V (e, t)) {t | (e, t) ∈ P.states i} ∧
      IncreasingCorrOn (fun t => optimalSolutions G (P.decisions i) (e, t))
        {t | (e, t) ∈ P.states i} ∧
      IncreasingExtremes (fun t => optimalSolutions G (P.decisions i) (e, t))
        {t | (e, t) ∈ P.states i} := by
  constructor
  · have himg : Prod.snd '' environmentGraph P i e = {t | (e, t) ∈ P.states i} := by
      ext t
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp.1
      · intro ht
        obtain ⟨x, hx⟩ := hP.nonempty h1 h2 _ ht
        exact ⟨(x, t), ⟨ht, hx⟩, rfl⟩
    have h := theorem_2_7_6_max hsub hG (g := fun t => V (e, t)) fun t ht => by
      rw [himg] at ht
      rw [sectionAt_environmentGraph P ht]
      exact hV _ ht
    rwa [himg] at h
  have h : IncreasingCorrOn
      (optimalSolutions (fun x t => G x (e, t)) fun t => P.decisions i (e, t))
      (solvableSet (fun x t => G x (e, t)) (fun t => P.decisions i (e, t))
        {t | (e, t) ∈ P.states i}) := by
    intro s hs t ht hst
    have h3 := theorem_2_8_2 (f := fun x t => G x (e, t)) hsub hG
      (show (optimalSolutions _ (sectionAt (environmentGraph P i e)) s).Nonempty by
        rw [optimalSolutions, sectionAt_environmentGraph P hs.1]
        exact hs.2)
      (show (optimalSolutions _ (sectionAt (environmentGraph P i e)) t).Nonempty by
        rw [optimalSolutions, sectionAt_environmentGraph P ht.1]
        exact ht.2) hst
    rwa [optimalSolutions, optimalSolutions, sectionAt_environmentGraph P hs.1,
      sectionAt_environmentGraph P ht.1] at h3
  exact ⟨problems_increasing_solvable_iff.1 h,
    extremes_of_finite h (fun t ht => hP.nonempty h1 h2 _ ht) fun t ht => hP.finite h1 h2 _ ht⟩

/-- **Theorem 3.9.2(b) in a random environment** (Topkis, p. 166): for each environment `e` the
function `f_i(e, t)` is supermodular in `t`. -/
theorem claim_3_9_environment_b {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) (e : E) :
    SupermodularOn (fun t => P.f k i (e, t)) {t | (e, t) ∈ P.states i} :=
  (environment_maximum hP h1 h2 (hS.sublattice h1 h2 e)
    (claim_3_9_environment_a hP hm hE hS h1 h2 e) fun _ hs => equation_3_9_1 hP h1 h2 hs).1

/-- **Theorem 3.9.2(c) and (d) in a random environment** (Topkis, p. 166): for each fixed
environment `e`, the set of optimal decisions is increasing in `t`, there are a greatest and a
least optimal decision for each `t`, and both are increasing in `t`. -/
theorem claim_3_9_environment_c {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {P : DecisionModel α (E × σ)} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k)
    (hE : EnvironmentModel P Q K k) (hS : EnvironmentSupermodular P K k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) (e : E) :
    IncreasingCorrOn (fun t => optimalDecisions P k i (e, t)) {t | (e, t) ∈ P.states i} ∧
      IncreasingExtremes (fun t => optimalDecisions P k i (e, t)) {t | (e, t) ∈ P.states i} :=
  (environment_maximum hP h1 h2 (hS.sublattice h1 h2 e)
    (claim_3_9_environment_a hP hm hE hS h1 h2 e) fun _ hs => equation_3_9_1 hP h1 h2 hs).2

/-- **The infinite horizon in a random environment** (Topkis, p. 166): for a stationary process with
`γ < 1` that satisfies the hypotheses of Theorem 3.9.2 for each fixed environment, the value over an
infinite horizon is increasing and supermodular in `t` for each environment `e`, and the set of
optimal decisions is increasing in `t`, with increasing greatest and least elements. -/
theorem claim_3_9_environment_infinite {α E σ : Type*} [Lattice α] [MeasurableSpace E]
    [TopologicalSpace σ] [PolishSpace σ] [MeasurableSpace σ] [BorelSpace σ] [Lattice σ]
    [OrderClosedTopology σ] {T : Set (E × σ)} {X : E × σ → Set α} {r : α → E × σ → ℝ}
    {F : α → E × σ → Measure (E × σ)} {γ : ℝ} {Q : ℕ → E → Measure E}
    {K : ℕ → α → E × σ → Kernel E σ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hE : ∀ k, EnvironmentModel (stationaryModel T X r F γ) Q K k)
    (hS : ∀ k, EnvironmentSupermodular (stationaryModel T X r F γ) K k) (e : E) :
    MonotoneOn (fun t => stationaryLimit T X r F γ (e, t)) {t | (e, t) ∈ T} ∧
      SupermodularOn (fun t => stationaryLimit T X r F γ (e, t)) {t | (e, t) ∈ T} ∧
      IncreasingCorrOn (fun t => optimalSolutions (stationaryPost T X r F γ) X (e, t))
        {t | (e, t) ∈ T} ∧
      IncreasingExtremes (fun t => optimalSolutions (stationaryPost T X r F γ) X (e, t))
        {t | (e, t) ∈ T} := by
  have hmono : ∀ e, MonotoneOn (fun t => stationaryLimit T X r F γ (e, t)) {t | (e, t) ∈ T} :=
    fun e s hs t ht hst => le_of_tendsto_of_tendsto' (stationary_tendsto hP hm hγ hs)
      (stationary_tendsto hP hm hγ ht) fun n => environment_value_monotone (hP (1 + n)) (hm _)
        (hE _) (hS _).increasing n le_rfl rfl e hs ht hst
  have h := environment_supermodular_step (hP 2) (hE 2) (hS 2) (i := 1) le_rfl (by omega) hmono
    (stationaryLimit_measurable hP hm hγ)
    (fun p hp => stationaryLimit_integrable hP hm hγ hp.1 hp.2) e
  exact ⟨hmono e, environment_maximum (hP 1) (i := 1) le_rfl le_rfl
    ((hS 1).sublattice le_rfl le_rfl e) (G := stationaryPost T X r F γ) h
    fun _ hs => equation_3_9_4 hP hm hγ hs⟩

/-! ### Concrete data -/

/-- The distribution of the next environment in the example: a good environment (`true`) persists,
and a bad one turns good with probability `1/2`. -/
noncomputable def exampleEnvironment (e : Bool) : Measure Bool :=
  if e then Measure.dirac true else
    (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

/-- The probability of high sales in the example: that of `example_3_9_3_instance` in a good
environment and half as much in a bad one. -/
noncomputable def environmentProb (x t : ℝ) (e : Bool) : ℝ :=
  (if e then 1 else 1 / 2) * advertisingProb x t

/-- The conditional distribution of sales in the example. -/
noncomputable def exampleConditional (x : ℝ) (s : Bool × ℝ) : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun e => bernoulliLaw (1 - environmentProb x s.2 e)

/-- Advertising in a random environment: the decision `x` is `-1` or `0`, sales are `0` or `1`, and
the return is `x + 3 t`, plus `1` in a good environment. -/
noncomputable def environmentExample : DecisionModel ℝ (Bool × ℝ) where
  states _ := Set.univ ×ˢ {0, 1}
  decisions _ _ := {-1, 0}
  ret _ x s := x + 3 * s.2 + if s.1 then 1 else 0
  trans _ x s := (exampleEnvironment s.1).compProd (exampleConditional x s)
  γ := 1 / 2

/-- The example is a stationary process, so that `claim_3_9_environment_infinite` applies to it. -/
theorem environmentExample_stationary : environmentExample =
    stationaryModel (environmentExample.states 0) (environmentExample.decisions 0)
      (environmentExample.ret 0) (environmentExample.trans 0) (1 / 2) := rfl

/-- The conditional distributions of the example satisfy the assumptions for each environment. -/
theorem environmentExample_family (e : Bool) : IsSalesFamily {0, 1} {0, 1} {-1, 0}
    fun x t => bernoulliLaw (1 - environmentProb x t e) := by
  have hc : (0 : ℝ) ≤ (if e then 1 else 1 / 2) ∧ (if e then (1 : ℝ) else 1 / 2) ≤ 1 := by
    cases e <;> norm_num
  have hform : ∀ x t : ℝ, environmentProb x t e = (if e then (1 : ℝ) else 1 / 2) * (1 / 4) +
      (if e then (1 : ℝ) else 1 / 2) * (-1 / 4) * x + (if e then (1 : ℝ) else 1 / 2) * (1 / 2) * t +
      (if e then (1 : ℝ) else 1 / 2) * (1 / 4) * (x * t) := fun x t => by
    rw [environmentProb, advertisingProb]
    ring
  have hp : ∀ x ∈ ({-1, 0} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
      advertisingProb x t ∈ Set.Icc (0 : ℝ) 1 := by
    rintro x (rfl | rfl) t (rfl | rfl) <;> norm_num [advertisingProb]
  refine twoPoint_family (Set.toFinite _).measurableSet (Set.toFinite _) (by simp) (by simp)
    (by simp) (fun x hx t ht => ?_) (fun x _ => ?_) (fun x hx s _ t _ hst => ?_) ?_
  · exact ⟨mul_nonneg hc.1 (hp x hx t ht).1,
      (mul_le_mul_of_nonneg_right hc.2 (hp x hx t ht).1).trans
        ((one_mul _).trans_le (hp x hx t ht).2)⟩
  · unfold environmentProb advertisingProb
    fun_prop
  · refine mul_le_mul_of_nonneg_left ?_ hc.1
    rcases hx with rfl | rfl <;> simp only [advertisingProb] <;> linarith
  · simp only [hform]
    exact sales_bilinear_supermodular (mul_nonneg hc.1 (by norm_num)) _

/-- The sections of the example at each environment. -/
theorem environmentExample_graph (i : ℕ) (e : Bool) :
    environmentGraph environmentExample i e = {-1, 0} ×ˢ {0, 1} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨trivial, h.2⟩, h.1⟩⟩

/-- **An instance of a decision process in a random environment** (Topkis, p. 166), for each number
of periods: the distribution of the next environment depends on the present one, and the conditional
distribution of sales depends on the next environment, on past sales and on the decision. -/
theorem claim_3_9_environment_instance (k : ℕ) : IsRegular environmentExample k ∧
    MeasurableValues environmentExample k ∧
    EnvironmentModel environmentExample (fun _ => exampleEnvironment)
      (fun _ => exampleConditional) k ∧
    EnvironmentSupermodular environmentExample (fun _ => exampleConditional) k := by
  have hprobE : ∀ e, IsProbabilityMeasure (exampleEnvironment e) := by
    rintro (_ | _)
    · refine ⟨?_⟩
      simp [exampleEnvironment, ENNReal.inv_two_add_inv_two]
    · simp only [exampleEnvironment, ↓reduceIte]
      infer_instance
  have hprobK : ∀ x ∈ ({-1, 0} : Set ℝ), ∀ s ∈ Set.univ ×ˢ ({0, 1} : Set ℝ),
      IsMarkovKernel (exampleConditional x s) := fun x hx s hs =>
    ⟨fun e => (environmentExample_family e).probability x hx s.2 hs.2⟩
  have hD : MeasurableSet (Set.univ ×ˢ ({0, 1} : Set ℝ) : Set (Bool × ℝ)) :=
    MeasurableSet.univ.prod (Set.toFinite _).measurableSet
  refine ⟨⟨by norm_num [environmentExample], fun i _ _ => hD,
    fun i _ _ t _ => Set.toFinite ({-1, 0} : Set ℝ),
    fun i _ _ t _ => ⟨0, by simp [environmentExample]⟩, fun i _ _ => ⟨5, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, e, t⟩ ⟨⟨-, ht⟩, hx⟩
    have h1 : |x| ≤ 1 := by rcases hx with rfl | rfl <;> norm_num
    have h2 : |3 * t| ≤ 3 := by rcases ht with rfl | rfl <;> norm_num
    have h3 : |if e then (1 : ℝ) else 0| ≤ 1 := by cases e <;> norm_num
    refine (abs_add_three x (3 * t) _).trans ?_
    linarith
  · rintro i _ _ ⟨x, s⟩ ⟨hs, hx⟩
    have := hprobE s.1
    have := hprobK x hx s hs
    simp only [environmentExample]
    infer_instance
  · rintro i _ _ ⟨x, s⟩ ⟨hs, hx⟩
    have := hprobE s.1
    have := hprobK x hx s hs
    simp only [environmentExample]
    rw [Measure.compProd_apply hD.compl]
    refine (lintegral_congr fun e => ?_).trans lintegral_zero
    exact measure_mono_null (fun w hw hw' => hw ⟨trivial, hw'⟩)
      ((environmentExample_family e).support x hx s.2 hs.2)
  · intro n i _ _
    have : Finite (environmentExample.states i) :=
      (Set.finite_univ.prod (Set.toFinite ({0, 1} : Set ℝ))).to_subtype
    exact measurable_of_finite _
  · exact ⟨fun _ _ _ => hprobE, fun _ _ _ p hp => hprobK p.1 hp.2 p.2 hp.1,
      fun _ _ _ _ _ => rfl⟩
  · refine ⟨⟨fun _ _ _ _ _ _ _ _ _ => subset_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i _ _ x e s _ t _ hst
      simp only [environmentExample]
      linarith
    · intro i _ _ x e e' S hU hSm s hs t ht hst
      exact (environmentExample_family e').increasing x hs.2 hU hSm hs.1.2 ht.1.2 hst
    · intro i _ _ e
      rw [environmentExample_graph]
      exact sales_isSublattice _ _
    · intro i _ _ e
      have h := sales_bilinear_supermodular (a := if e then 1 else 0) (b := 1) (c := 3) (d := 0)
        le_rfl (environmentGraph environmentExample i e)
      have he : (fun p : ℝ × ℝ => environmentExample.ret i p.1 (e, p.2)) =
          fun p => (if e then 1 else 0) + 1 * p.1 + 3 * p.2 + 0 * (p.1 * p.2) := by
        ext p
        simp only [environmentExample]
        ring
      rw [he]
      exact h
    · intro i _ _ e e'
      rw [environmentExample_graph]
      exact (environmentExample_family e').supermodular

end Topkis.DynamicStochastic
