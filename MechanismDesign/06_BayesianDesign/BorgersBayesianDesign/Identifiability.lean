/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.CremerMcLean

/-!
# Identifiability

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.5, Definition 6.8
(pp. 126-127).

* `Reproducible P Q`: every belief under `Q` is a combination, with nonnegative weights, of the
  beliefs of the same agent under `P`. `Identifiable` (Definition 6.8): only `P` itself, among the
  distributions of full support, is reproducible from `P`.
* `reproducible_iff_joint`: the same in terms of joint probabilities.
* `claim_6_4_5_randomized_reports`: the interpretation on pp. 126-127 through randomised reports.
* `identifiable_iff_all`: if `P` has full support, the restriction to alternative distributions of
  full support is immaterial.
* `independent_identifiable`: independent types satisfy the condition.
* `identifiable_two_agents_iff`: with two agents it is satisfied *only* by independent types.
  `cremerMcLean_identifiable_two_agents`: so with two agents the assumptions of Proposition 6.6
  contradict each other, unless every agent has one type.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne glue_eta sum_glue pairUp
  pairUp_zero pairUp_one sum_pairUp)

variable {ι : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P Q : SignalLaw Θ}

/-- Every belief under `Q` is a combination, with nonnegative weights, of beliefs of the same agent
under `P`. This is the relation that Definition 6.8 (Börgers, p. 126) excludes. -/
def Reproducible (P Q : SignalLaw Θ) : Prop :=
  ∀ i (x : Θ i), ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧
    ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o

/-- **Definition 6.8** (Börgers, p. 126). For every distribution `Q ≠ P` with `Q(θ) > 0` for all `θ`
there are an agent `i` and a type `x` such that for every collection of nonnegative coefficients
`lam` the belief `Q(· ∣ x)` differs from `∑ y, lam y P(· ∣ y)` at some `θ₋ᵢ`. -/
def Identifiable (P : SignalLaw Θ) : Prop :=
  ∀ Q : SignalLaw Θ, Q.p ≠ P.p → (∀ θ, 0 < Q.p θ) → ∃ i, ∃ x : Θ i, ∀ lam : Θ i → ℝ,
    (∀ y, 0 ≤ lam y) → ∃ o, Q.beliefs i x o ≠ ∑ y, lam y * P.beliefs i y o

/-- Definition 6.8 as uniqueness: only `P` is reproducible from `P`. -/
theorem identifiable_iff :
    Identifiable P ↔ ∀ Q : SignalLaw Θ, (∀ θ, 0 < Q.p θ) → Reproducible P Q → Q.p = P.p := by
  constructor
  · intro h Q hQ hR
    by_contra hne
    obtain ⟨i, x, h1⟩ := h Q hne hQ
    obtain ⟨lam, h0, h2⟩ := hR i x
    obtain ⟨o, ho⟩ := h1 lam h0
    exact ho (h2 o)
  · intro h Q hne hQ
    by_contra hc
    push Not at hc
    exact hne (h Q hQ hc)

/-- Reproducibility in terms of the joint probabilities. -/
theorem reproducible_iff_joint (hP : ∀ i x, 0 < P.marginal i x) (hQ : ∀ i x, 0 < Q.marginal i x) :
    Reproducible P Q ↔ ∀ i (r : Θ i), ∃ c : Θ i → ℝ, (∀ x, 0 ≤ c x) ∧
      ∀ o, Q.p (glue i r o) = ∑ x, c x * P.p (glue i x o) := by
  refine forall₂_congr fun i r => ⟨?_, ?_⟩
  · rintro ⟨lam, h0, h⟩
    refine ⟨fun x => Q.marginal i r * lam x / P.marginal i x,
      fun x => div_nonneg (mul_nonneg (hQ i r).le (h0 x)) (hP i x).le, fun o => ?_⟩
    rw [← Q.marginal_mul_beliefs, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← P.marginal_mul_beliefs]
    have := (hP i x).ne'
    field_simp
  · rintro ⟨c, h0, h⟩
    refine ⟨fun x => c x * P.marginal i x / Q.marginal i r,
      fun x => div_nonneg (mul_nonneg (h0 x) (hP i x).le) (hQ i r).le, fun o => ?_⟩
    have h1 : Q.beliefs i r o = Q.p (glue i r o) / Q.marginal i r := rfl
    rw [h1, h, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← P.marginal_mul_beliefs]
    ring

/-- If the beliefs of `Q` are combinations of the beliefs of `P`, the weights add up to one. -/
theorem sum_weights_eq_one' (hP : ∀ i x, 0 < P.marginal i x) {i : ι} {x : Θ i}
    (hQ : 0 < Q.marginal i x) {lam : Θ i → ℝ}
    (h : ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o) : ∑ y, lam y = 1 := by
  have h1 := Q.sum_beliefs hQ.ne'
  simp only [h] at h1
  rw [Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, P.sum_beliefs (hP i y).ne', mul_one]

/-- **The interpretation of Definition 6.8** (Börgers, pp. 126-127). `Q` is reproducible from `P` if
and only if every type `x` of every agent `i` can randomise over reports, with probabilities `lam`,
in a way that makes the conditional distribution of the others' types that `P` assigns to the
random report equal to the distribution under `Q`. -/
theorem claim_6_4_5_randomized_reports (hP : ∀ i x, 0 < P.marginal i x)
    (hQ : ∀ i x, 0 < Q.marginal i x) :
    Reproducible P Q ↔ ∀ i (x : Θ i), ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧ ∑ y, lam y = 1 ∧
      ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o := by
  refine forall₂_congr fun i x => ⟨?_, ?_⟩
  · rintro ⟨lam, h0, h⟩
    exact ⟨lam, h0, sum_weights_eq_one' hP (hQ i x) h, h⟩
  · rintro ⟨lam, h0, -, h⟩
    exact ⟨lam, h0, h⟩

/-- **The restriction to full support in Definition 6.8 is immaterial** if `P` has full support:
if a distribution whose types all have positive probability is reproducible from an identifiable
`P`, it is `P`, because its mixture with `P` has full support. -/
theorem identifiable_iff_all (hP : ∀ θ, 0 < P.p θ) :
    Identifiable P ↔ ∀ Q : SignalLaw Θ, (∀ i x, 0 < Q.marginal i x) → Reproducible P Q →
      Q.p = P.p := by
  rw [identifiable_iff]
  refine ⟨fun h Q hQ hR => ?_, fun h Q hQ hR => h Q (marginal_pos hQ) hR⟩
  let R : SignalLaw Θ :=
    { p := fun θ => (P.p θ + Q.p θ) / 2
      nonneg := fun θ => by linarith [P.nonneg θ, Q.nonneg θ]
      total := by rw [← Finset.sum_div, Finset.sum_add_distrib, P.total, Q.total]; norm_num }
  have hRp : ∀ θ, 0 < R.p θ := fun θ => by
    change 0 < (P.p θ + Q.p θ) / 2
    linarith [hP θ, Q.nonneg θ]
  have hR1 : Reproducible P R := by
    classical
    rw [reproducible_iff_joint (marginal_pos hP) (marginal_pos hRp)]
    intro i r
    obtain ⟨c, h0, hc⟩ := (reproducible_iff_joint (marginal_pos hP) hQ).1 hR i r
    refine ⟨fun x => (c x + if x = r then 1 else 0) / 2, fun x => ?_, fun o => ?_⟩
    · have := h0 x
      dsimp only
      split_ifs <;> linarith
    · change (P.p _ + Q.p _) / 2 = _
      rw [hc]
      simp only [add_div, add_mul, Finset.sum_add_distrib, ite_div, zero_div, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_div]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · ring
  have h1 := h R hRp hR1
  funext θ
  have h2 := congrFun h1 θ
  change (P.p θ + Q.p θ) / 2 = P.p θ at h2
  linarith

/-! ## Independent types -/

/-- If all types of an agent have the same beliefs, for every agent, the types are independent. -/
theorem independent_of_beliefs_eq (h : ∀ i (x y : Θ i) o, P.beliefs i x o = P.beliefs i y o) :
    TypesIndependentFin P := by
  intro i x o
  have h1 : ∀ r, P.p (glue i r o) = P.marginal i r * P.beliefs i x o := fun r => by
    rw [h i x r, P.marginal_mul_beliefs]
  simp only [h1]
  rw [← Finset.sum_mul]
  have h2 : ∑ r, P.marginal i r = 1 := by
    rw [← P.total, sum_glue i]
    rfl
  rw [h2, one_mul]

theorem sum_marginal (P : SignalLaw Θ) (i : ι) : ∑ r, P.marginal i r = 1 := by
  rw [← P.total, sum_glue i]
  rfl

/-- **Independent types are identifiable** if there are at least two agents and every type has
positive probability. -/
theorem independent_identifiable [Nontrivial ι] (hP : ∀ i x, 0 < P.marginal i x)
    (hI : TypesIndependentFin P) : Identifiable P := by
  classical
  rw [identifiable_iff]
  intro Q hQ hR
  have h1 : ∀ i (x : Θ i) o, Q.p (glue i x o) = Q.marginal i x * ∑ r, P.p (glue i r o) := by
    intro i x o
    obtain ⟨lam, -, h⟩ := hR i x
    have h2 := sum_weights_eq_one' hP (marginal_pos hQ i x) h
    simp only [hI i] at h
    rw [← Q.marginal_mul_beliefs, h, ← Finset.sum_mul, h2, one_mul]
  have h3 : ∀ i (x : Θ i), Q.marginal i x = P.marginal i x := by
    intro i x
    have hm : ∀ R : SignalLaw Θ, R.marginal i x = ∑ θ, if θ i = x then R.p θ else 0 := by
      intro R
      rw [sum_glue i]
      simp only [glue_self]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp [SignalLaw.marginal]
    obtain ⟨j, hj⟩ := exists_ne i
    rw [hm, hm, sum_glue j, sum_glue j, Finset.sum_comm,
      Finset.sum_comm (γ := Θ j)]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h4 : ∀ y, glue j y o i = o ⟨i, hj.symm⟩ := fun y => glue_ne j y o ⟨i, hj.symm⟩
    simp only [h4, h1]
    split_ifs
    · rw [← Finset.sum_mul, sum_marginal, one_mul]
    · simp
  funext θ
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  rw [← glue_others i θ, h1, h3, ← hI i (θ i), P.marginal_mul_beliefs]

/-! ## Two agents -/

/-- For two agents, `θ` is given by the types `a` and `b`. -/
theorem glue_zero_pairUp {Θ : Fin 2 → Type*} (a : Θ 0) (o : Others Θ 0) :
    glue 0 a o = pairUp a (o ⟨1, by decide⟩) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact glue_self 0 a o
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact glue_ne 0 a o ⟨1, by decide⟩

theorem glue_one_pairUp {Θ : Fin 2 → Type*} (b : Θ 1) (o : Others Θ 1) :
    glue 1 b o = pairUp (o ⟨0, by decide⟩) b := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact glue_ne 1 b o ⟨0, by decide⟩
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact glue_self 1 b o

theorem marginal_zero_pairUp {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (P : SignalLaw Θ)
    (a : Θ 0) : P.marginal 0 a = ∑ b, P.p (pairUp a b) := by
  classical
  have h := sum_glue 0 fun θ : (j : Fin 2) → Θ j => if θ 0 = a then P.p θ else 0
  rw [sum_pairUp] at h
  simp only [glue_self, pairUp_zero] at h
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp),
    Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)] at h
  simpa [SignalLaw.marginal] using h.symm

theorem marginal_one_pairUp {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (P : SignalLaw Θ)
    (b : Θ 1) : P.marginal 1 b = ∑ a, P.p (pairUp a b) := by
  classical
  have h := sum_glue 1 fun θ : (j : Fin 2) → Θ j => if θ 1 = b then P.p θ else 0
  rw [sum_pairUp] at h
  simp only [glue_self, pairUp_one] at h
  rw [Finset.sum_comm, Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp),
    Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)] at h
  simpa [SignalLaw.marginal] using h.symm

/-- **With two agents identifiability is independence.** For a prior of full support Definition 6.8
(Börgers, p. 126) holds if and only if the types are independent. If the beliefs of a type `a` of
agent 1 and of a type `b` of agent 2 are multiplied, the product distribution is reproducible: every
type of agent 1 could report `a`, and every type of agent 2 could report `b`. -/
theorem identifiable_two_agents_iff {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] {P : SignalLaw Θ}
    (hP : ∀ θ, 0 < P.p θ) : Identifiable P ↔ TypesIndependentFin P := by
  classical
  have hm := marginal_pos hP
  refine ⟨fun h => ?_, independent_identifiable hm⟩
  rw [identifiable_iff] at h
  have key : ∀ (a x : Θ 0) (b y : Θ 1), P.p (pairUp x y) =
      P.p (pairUp a y) / P.marginal 0 a * (P.p (pairUp x b) / P.marginal 1 b) := by
    intro a x b y
    let R : SignalLaw Θ :=
      { p := fun θ => P.p (pairUp a (θ 1)) / P.marginal 0 a *
          (P.p (pairUp (θ 0) b) / P.marginal 1 b)
        nonneg := fun θ => mul_nonneg (div_nonneg (P.nonneg _) (hm 0 a).le)
          (div_nonneg (P.nonneg _) (hm 1 b).le)
        total := by
          rw [sum_pairUp]
          simp only [pairUp_zero, pairUp_one]
          simp only [← Finset.sum_mul, ← Finset.sum_div]
          rw [← marginal_zero_pairUp, div_self (hm 0 a).ne']
          simp only [one_mul]
          rw [← Finset.sum_div, ← marginal_one_pairUp, div_self (hm 1 b).ne'] }
    have hR : ∀ θ, 0 < R.p θ := fun θ =>
      mul_pos (div_pos (hP _) (hm 0 a)) (div_pos (hP _) (hm 1 b))
    have h1 : Reproducible P R := by
      rw [reproducible_iff_joint hm (marginal_pos hR), Fin.forall_fin_two]
      constructor
      · intro r
        refine ⟨fun x => if x = a then P.p (pairUp r b) / P.marginal 1 b / P.marginal 0 a else 0,
          fun x => ?_, fun o => ?_⟩
        · dsimp only
          split_ifs
          exacts [div_nonneg (div_nonneg (P.nonneg _) (hm 1 b).le) (hm 0 a).le, le_rfl]
        · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            glue_zero_pairUp]
          change P.p (pairUp a (o ⟨1, by decide⟩)) / P.marginal 0 a *
            (P.p (pairUp r b) / P.marginal 1 b) = _
          ring
      · intro r
        refine ⟨fun y => if y = b then P.p (pairUp a r) / P.marginal 0 a / P.marginal 1 b else 0,
          fun x => ?_, fun o => ?_⟩
        · dsimp only
          split_ifs
          exacts [div_nonneg (div_nonneg (P.nonneg _) (hm 0 a).le) (hm 1 b).le, le_rfl]
        · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            glue_one_pairUp]
          change P.p (pairUp a r) / P.marginal 0 a *
            (P.p (pairUp (o ⟨0, by decide⟩) b) / P.marginal 1 b) = _
          ring
    exact (congrFun (h R hR h1) (pairUp x y)).symm
  have k0 : ∀ (x : Θ 0) (b : Θ 1), P.p (pairUp x b) / P.marginal 1 b = P.marginal 0 x := by
    intro x b
    rw [marginal_zero_pairUp P x, Finset.sum_congr rfl fun y _ => key x x b y, ← Finset.sum_mul,
      ← Finset.sum_div, ← marginal_zero_pairUp, div_self (hm 0 x).ne', one_mul]
  have k1 : ∀ (a : Θ 0) (y : Θ 1), P.p (pairUp a y) / P.marginal 0 a = P.marginal 1 y := by
    intro a y
    have h2 := (div_eq_iff (hm 1 y).ne').1 (k0 a y)
    rw [h2, mul_comm, mul_div_assoc, div_self (hm 0 a).ne', mul_one]
  refine independent_of_beliefs_eq ?_
  rw [Fin.forall_fin_two]
  constructor
  · intro x y o
    change P.p (glue 0 x o) / P.marginal 0 x = P.p (glue 0 y o) / P.marginal 0 y
    rw [glue_zero_pairUp, glue_zero_pairUp, k1, k1]
  · intro x y o
    change P.p (glue 1 x o) / P.marginal 1 x = P.p (glue 1 y o) / P.marginal 1 y
    rw [glue_one_pairUp, glue_one_pairUp, k0, k0]

/-- **With two agents Proposition 6.6 is empty** (Börgers, p. 127): if a prior of full support
satisfies the Crémer-McLean and the identifiability condition, both agents have only one type. -/
theorem cremerMcLean_identifiable_two_agents {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]
    {P : SignalLaw Θ} (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P) (hI : Identifiable P)
    (i : Fin 2) : Subsingleton (Θ i) := by
  refine ⟨fun x y => ?_⟩
  by_contra hne
  exact claim_6_4_independent_violates ((identifiable_two_agents_iff hP).1 hI) hne hc

end Borgers.BayesianDesign
