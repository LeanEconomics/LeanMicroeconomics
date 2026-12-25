/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.Definitions
import BorgersBayesianDesign.FarkasAlternative
import KrishnaInterdependentMechanisms.ConvexIndependence

/-!
# Correlated types: the theorem of Crémer and McLean

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 6.4.1-6.4.3 (pp. 119-124).
Every agent has finitely many types.

* `CremerMcLean` (Definition 6.7): no belief `μ(· ∣ θᵢ)` is a combination with nonnegative weights
  of the beliefs of the other types of agent `i`. It implies that every type has positive
  probability (`CremerMcLean.marginal_pos`). `claim_6_4_convex_hull`, `claim_6_4_rank`,
  `claim_6_4_identical`, `claim_6_4_independent_violates`: the remarks on pp. 120-121.
* `exists_beliefScheme`: payments with expectation zero after a truthful report and positive
  expectation after every false report, from Farkas's alternative as on pp. 123-124.
* `scheme_isBIC`: a large multiple of payments that reward the truth strictly overrides all other
  incentives.
* `proposition_6_4`: for every decision rule and all payments there is a Bayesian
  incentive-compatible mechanism with the same rule and the same interim expected payments.
  `proposition_6_4_converse`: the condition is also necessary for this.
* `claim_6_4_interim_payments_free`, `claim_6_4_revenue_equivalence_fails`: with correlated types
  the decision rule does not determine the interim payments.
* `claim_6_4_full_extraction`: the auctioneer extracts the whole surplus (p. 121).
* `claim_6_4_individual_rationality`: individual rationality is preserved (p. 126).
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne ConvexlyIndependent
  convexlyIndependent_of_rank marginal_pos_of_rank alloc_value_le)
open Krishna.MechanismDesign (saleAlloc)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ} {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
  {t : ι → ((i : ι) → Θ i) → ℝ}

/-- **Definition 6.7** (Börgers, p. 120). The prior satisfies the Crémer-McLean condition: there are
no agent `i`, type `x` and nonnegative weights on the *other* types of `i` (the weight of `x` is
zero) for which the belief of `x` is the weighted sum of the beliefs of the other types. -/
def CremerMcLean (P : SignalLaw Θ) : Prop :=
  ∀ i (x : Θ i), ¬ ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧ lam x = 0 ∧
    ∀ o, P.beliefs i x o = ∑ y, lam y * P.beliefs i y o

/-- Definition 6.7 with weights that are defined on `Θᵢ \ {θᵢ}` only, as printed (Börgers,
p. 120). -/
theorem cremerMcLean_iff_subtype [∀ i, DecidableEq (Θ i)] :
    CremerMcLean P ↔ ∀ i (x : Θ i), ¬ ∃ lam : {y // y ≠ x} → ℝ, (∀ y, 0 ≤ lam y) ∧
      ∀ o, P.beliefs i x o = ∑ y, lam y * P.beliefs i y o := by
  refine forall₂_congr fun i x => not_congr ⟨?_, ?_⟩
  · rintro ⟨lam, h0, hx, h⟩
    refine ⟨fun y => lam y, fun y => h0 y, fun o => ?_⟩
    rw [h o, ← Finset.sum_erase Finset.univ (a := x) (by rw [hx, zero_mul])]
    exact (Finset.sum_subtype (Finset.univ.erase x) (by simp)
      fun y => lam y * P.beliefs i y o)
  · rintro ⟨lam, h0, h⟩
    refine ⟨fun y => if hy : y ≠ x then lam ⟨y, hy⟩ else 0, fun y => ?_, by simp, fun o => ?_⟩
    · dsimp only
      split_ifs
      exacts [h0 _, le_rfl]
    · rw [h o, ← Finset.sum_erase Finset.univ (a := x) (by simp)]
      rw [Finset.sum_subtype (Finset.univ.erase x) (p := fun y => y ≠ x) (by simp)]
      exact Finset.sum_congr rfl fun y _ => by simp [y.2]

/-- Under the Crémer-McLean condition every type of every agent has positive probability: the belief
of a type of probability zero would be the zero vector. -/
theorem CremerMcLean.marginal_pos (h : CremerMcLean P) (i : ι) (x : Θ i) : 0 < P.marginal i x := by
  refine lt_of_le_of_ne (P.marginal_nonneg i x) fun h0 => h i x ⟨fun _ => 0, fun _ => le_rfl, rfl,
    fun o => ?_⟩
  change P.p (glue i x o) / P.marginal i x = _
  rw [← h0, div_zero]
  simp

/-- If a belief is a weighted sum of beliefs, the weights add up to one. -/
theorem sum_weights_eq_one (hP : ∀ i x, 0 < P.marginal i x) {i : ι} {x : Θ i} {lam : Θ i → ℝ}
    (h : ∀ o, P.beliefs i x o = ∑ y, lam y * P.beliefs i y o) : ∑ y, lam y = 1 := by
  have h1 := P.sum_beliefs (hP i x).ne'
  simp only [h] at h1
  rw [Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, P.sum_beliefs (hP i y).ne', mul_one]

/-- The weights apply to all expectations. -/
theorem interimMean_of_weights {Q : SignalLaw Θ} {i : ι} {x : Θ i} {lam : Θ i → ℝ}
    (h : ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o) (f : Others Θ i → ℝ) :
    interimMean Q i x f = ∑ y, lam y * interimMean P i y f := by
  simp only [interimMean, h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun o _ => by ring

/-- **Meaning of the condition** (Börgers, pp. 120-121): if every type has positive probability, the
Crémer-McLean condition says that no belief is in the convex hull of the beliefs of the other types
of the same agent. -/
theorem claim_6_4_convex_hull (hP : ∀ i x, 0 < P.marginal i x) :
    CremerMcLean P ↔ ∀ i, ConvexlyIndependent P i := by
  constructor
  · intro h i x hx
    let C : Set (Others Θ i → ℝ) := {b | ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧ lam x = 0 ∧
      ∑ y, lam y = 1 ∧ ∀ o, b o = ∑ y, lam y * P.beliefs i y o}
    have hC : Convex ℝ C := by
      rintro b ⟨l, h1, h2, h3, h4⟩ b' ⟨l', h1', h2', h3', h4'⟩ a a' ha ha' haa
      refine ⟨fun y => a * l y + a' * l' y,
        fun y => add_nonneg (mul_nonneg ha (h1 y)) (mul_nonneg ha' (h1' y)), by simp [h2, h2'], ?_,
        fun o => ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h3', mul_one, mul_one,
          haa]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, h4', Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    have hsub : P.beliefs i '' {z | z ≠ x} ⊆ C := by
      classical
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨fun y => if y = z then 1 else 0, fun y => by dsimp only; split_ifs <;> norm_num,
        by simp [Ne.symm hz], by simp, fun o => by simp⟩
    obtain ⟨l, h1, h2, -, h4⟩ := convexHull_min hsub hC hx
    exact h i x ⟨l, h1, h2, h4⟩
  · rintro h i x ⟨l, h1, h2, h3⟩
    refine h i x ?_
    classical
    have h4 := sum_weights_eq_one hP h3
    have h5 : P.beliefs i x = ∑ y ∈ Finset.univ.erase x, l y • P.beliefs i y := by
      funext o
      rw [h3 o, Finset.sum_apply, ← Finset.sum_erase Finset.univ (a := x) (by rw [h2, zero_mul])]
      rfl
    rw [h5]
    refine (convex_convexHull ℝ _).sum_mem (fun y _ => h1 y) ?_ fun y hy =>
      subset_convexHull ℝ _ ⟨y, Finset.ne_of_mem_erase hy, rfl⟩
    rw [Finset.sum_erase _ h2, h4]

/-- **Full rank is sufficient** (Börgers, p. 121): if the rank of the beliefs of each agent is the
number of types of the agent, the Crémer-McLean condition holds. -/
theorem claim_6_4_rank (h : ∀ i, (P.beliefs i).rank = Fintype.card (Θ i)) : CremerMcLean P :=
  (claim_6_4_convex_hull fun i x => marginal_pos_of_rank (h i) x).2 fun i =>
    convexlyIndependent_of_rank (h i)

/-- **Equal beliefs violate the condition** (Börgers, p. 121). -/
theorem claim_6_4_identical {i : ι} {x y : Θ i} (hxy : x ≠ y)
    (h : ∀ o, P.beliefs i x o = P.beliefs i y o) : ¬ CremerMcLean P := by
  classical
  intro hc
  exact hc i x ⟨fun z => if z = y then 1 else 0, fun z => by dsimp only; split_ifs <;> norm_num,
    by simp [hxy], fun o => by simp [h o]⟩

/-- **Independent types violate the condition** (Börgers, p. 121) as soon as one agent has two
types. -/
theorem claim_6_4_independent_violates (hI : TypesIndependentFin P) {i : ι} {x y : Θ i}
    (hxy : x ≠ y) : ¬ CremerMcLean P :=
  claim_6_4_identical hxy fun o => by rw [hI, hI]

/-- Under the Crémer-McLean condition an agent's beliefs identify the type (Börgers, pp. 122 and
127-128: "a one-to-one relation between an agent's preferences and an agent's beliefs"), so the
utility function of the agent is a function of the beliefs. -/
theorem claim_6_4_beliefs_injective (h : CremerMcLean P) (i : ι) :
    Function.Injective (P.beliefs i) ∧
      ∀ v : A → Θ i → ℝ, ∃ φ : (Others Θ i → ℝ) → A → ℝ, ∀ x a, v a x = φ (P.beliefs i x) a := by
  have hinj : Function.Injective (P.beliefs i) := fun x y hxy => by
    by_contra hne
    exact claim_6_4_identical hne (fun o => congrFun hxy o) h
  refine ⟨hinj, fun v => ⟨Function.extend (P.beliefs i) (fun x a => v a x) 0, fun x a => ?_⟩⟩
  rw [hinj.extend_apply]

/-! ## Belief revelation -/

/-- **The belief revelation scheme** (Börgers, pp. 123-124), for the report `r` of agent `i`. Under
the Crémer-McLean condition there are payments `z(θ₋ᵢ)` whose expected value is zero for the type
`r` and positive for all other types. -/
theorem exists_beliefScheme (h : CremerMcLean P) (i : ι) (r : Θ i) :
    ∃ z : Others Θ i → ℝ, interimMean P i r z = 0 ∧ ∀ x, x ≠ r → 0 < interimMean P i x z := by
  classical
  let M : Matrix (Others Θ i) {y // y ≠ r} ℝ := fun o y => P.beliefs i y o
  rcases Xor.or (proposition_6_5 M (P.beliefs i r)) with ⟨x, hx, hxb⟩ | ⟨y, hy, hyb⟩
  · refine absurd ⟨x, hx, fun o => ?_⟩ (cremerMcLean_iff_subtype.1 h i r)
    rw [← hxb]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · have h1 : interimMean P i r y < 0 := by
      refine lt_of_eq_of_lt ?_ hyb
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    have h2 : ∀ x, x ≠ r → 0 ≤ interimMean P i x y := by
      intro x hx
      refine (hy ⟨x, hx⟩).trans_eq ?_
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    refine ⟨fun o => y o - interimMean P i r y, ?_, fun x hx => ?_⟩
    · rw [interimMean_sub, interimMean_const (h.marginal_pos i r).ne', sub_self]
    · rw [interimMean_sub, interimMean_const (h.marginal_pos i x).ne']
      linarith [h2 x hx]

/-- The Crémer-McLean condition holds if and only if the belief revelation schemes of pp. 123-124
exist for all agents and all reports. -/
theorem cremerMcLean_iff_scheme (hP : ∀ i x, 0 < P.marginal i x) :
    CremerMcLean P ↔ ∀ i (r : Θ i), ∃ z : Others Θ i → ℝ, interimMean P i r z = 0 ∧
      ∀ x, x ≠ r → 0 < interimMean P i x z := by
  refine ⟨exists_beliefScheme, fun h i r => ?_⟩
  rintro ⟨lam, h0, hr, hl⟩
  obtain ⟨z, hz0, hz⟩ := h i r
  have h1 := interimMean_of_weights hl z
  have h2 : ∀ y ∈ Finset.univ, 0 ≤ lam y * interimMean P i y z := by
    intro y _
    by_cases hy : y = r
    · rw [hy, hr, zero_mul]
    · exact mul_nonneg (h0 y) (hz y hy).le
  rw [hz0] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1.symm
  have h4 : ∀ y, lam y = 0 := by
    intro y
    by_cases hy : y = r
    · rw [hy, hr]
    · exact (mul_eq_zero.1 (h3 y (Finset.mem_univ y))).resolve_right (hz y hy).ne'
  have h5 := sum_weights_eq_one hP hl
  simp [h4] at h5

/-- Payments to which `c` times the scheme `z` has been added. The scheme depends on the own report
and the reports of the others. -/
def addScheme (t : ι → ((i : ι) → Θ i) → ℝ) (c : ℝ) (z : (i : ι) → Θ i → Others Θ i → ℝ) :
    ι → ((i : ι) → Θ i) → ℝ := fun i θ => t i θ + c * z i (θ i) (others i θ)

omit [∀ i, Fintype (Θ i)] [Fintype ι] in
theorem addScheme_glue (c : ℝ) (z : (i : ι) → Θ i → Others Θ i → ℝ) (i : ι) (r : Θ i)
    (o : Others Θ i) : addScheme t c z i (glue i r o) = t i (glue i r o) + c * z i r o := by
  simp only [addScheme, glue_self, others_glue]

/-- Every false report costs a type expected utility. -/
def IsStrictBICFin (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i (x r : Θ i), r ≠ x →
    interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) <
      interimMean P i x fun o => u i (q (glue i x o)) x - t i (glue i x o)

/-- **Strong incentives for the truth override all others** (Börgers, pp. 122-124). If the scheme
`z` makes every false report strictly more expensive than the truth, there is a constant `c₀` such
that adding `c z` to the payments of any mechanism makes it Bayesian incentive-compatible for
`c ≥ c₀`, and strictly so for `c > c₀`. -/
theorem scheme_isBIC {z : (i : ι) → Θ i → Others Θ i → ℝ}
    (hz : ∀ i x r, r ≠ x → interimMean P i x (z i x) < interimMean P i x (z i r))
    (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ c, c₀ ≤ c → IsBICFin P u q (addScheme t c z)) ∧
      ∀ c, c₀ < c → IsStrictBICFin P u q (addScheme t c z) := by
  let gain : (Σ i, Θ i × Θ i) → ℝ := fun s =>
    interimMean P s.1 s.2.1
        (fun o => u s.1 (q (glue s.1 s.2.2 o)) s.2.1 - t s.1 (glue s.1 s.2.2 o)) -
      interimMean P s.1 s.2.1
        (fun o => u s.1 (q (glue s.1 s.2.1 o)) s.2.1 - t s.1 (glue s.1 s.2.1 o))
  let cost : (Σ i, Θ i × Θ i) → ℝ := fun s =>
    interimMean P s.1 s.2.1 (z s.1 s.2.2) - interimMean P s.1 s.2.1 (z s.1 s.2.1)
  have hle : ∀ s, |gain s| / |cost s| ≤ ∑ s, |gain s| / |cost s| := fun s =>
    Finset.single_le_sum (f := fun s => |gain s| / |cost s|)
      (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ s)
  have hcost : ∀ i x r, r ≠ x → 0 < cost ⟨i, x, r⟩ := fun i x r h => sub_pos.2 (hz i x r h)
  have hval : ∀ c i (x r : Θ i),
      interimMean P i x (fun o => u i (q (glue i r o)) x - addScheme t c z i (glue i r o)) =
      interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) -
        c * interimMean P i x (z i r) := by
    intro c i x r
    rw [← interimMean_const_mul, ← interimMean_sub]
    simp only [addScheme_glue]
    congr 1
    funext o
    ring
  have hgc : ∀ c i x r, r ≠ x → ∑ s, |gain s| / |cost s| ≤ c →
      gain ⟨i, x, r⟩ ≤ c * cost ⟨i, x, r⟩ := by
    intro c i x r h hc
    have h1 := (hle ⟨i, x, r⟩).trans hc
    rw [abs_of_pos (hcost i x r h), div_le_iff₀ (hcost i x r h)] at h1
    exact (le_abs_self _).trans h1
  refine ⟨∑ s, |gain s| / |cost s|, Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _)
    (abs_nonneg _), fun c hc i x r => ?_, fun c hc i x r h => ?_⟩
  · by_cases h : r = x
    · rw [h]
    · have := hgc c i x r h hc
      rw [hval, hval]
      simp only [gain, cost] at this
      linarith
  · obtain ⟨c', hc', hcc⟩ := exists_between hc
    have h1 := hgc c' i x r h hc'.le
    have h2 := mul_lt_mul_of_pos_right hcc (hcost i x r h)
    rw [hval, hval]
    simp only [gain, cost] at h1 h2
    linarith

/-- **Proposition 6.4** (Crémer and McLean; Börgers, p. 121), with the construction of the proof.
Let the prior satisfy the Crémer-McLean condition. There is a scheme `z` of additional payments, the
same for all mechanisms, with expected value zero for truthful agents, such that for every direct
mechanism `(q, t)` and all sufficiently large `c` the mechanism `(q, t + c z)` is Bayesian
incentive-compatible, has the same decision rule and has the same interim expected payments. -/
theorem proposition_6_4_scheme (h : CremerMcLean P) :
    ∃ z : (i : ι) → Θ i → Others Θ i → ℝ, (∀ i x, interimMean P i x (z i x) = 0) ∧
      (∀ i x r, r ≠ x → 0 < interimMean P i x (z i r)) ∧
      ∀ (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ),
        (∀ c, IsInterimEquivalentFin P q t q (addScheme t c z)) ∧
        ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ c, c₀ ≤ c → IsBICFin P u q (addScheme t c z)) ∧
          ∀ c, c₀ < c → IsStrictBICFin P u q (addScheme t c z) := by
  choose z hz0 hz using fun i r => exists_beliefScheme h i r
  refine ⟨z, hz0, fun i x r hr => hz i r x hr.symm, fun u q t => ⟨fun c => ⟨rfl, fun i x => ?_⟩,
    scheme_isBIC (fun i x r hr => by rw [hz0]; exact hz i r x hr.symm) u q t⟩⟩
  simp only [addScheme_glue]
  rw [interimMean_add, interimMean_const_mul, hz0, mul_zero, add_zero]

/-- **Proposition 6.4** (Crémer and McLean; Börgers, p. 121). Suppose that the prior satisfies the
Crémer-McLean condition. For every direct mechanism `(q, t)` there are payments `t'` such that
`(q, t')` is Bayesian incentive-compatible, with the same decision rule and the same interim
expected payments. Nothing is assumed about the alternatives, the utilities, `q` and `t`; every type
has positive probability by the condition itself. -/
theorem proposition_6_4 (h : CremerMcLean P) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' := by
  obtain ⟨z, -, -, hz⟩ := proposition_6_4_scheme (A := A) h
  obtain ⟨h1, c₀, -, h2, -⟩ := hz u q t
  exact ⟨_, h1 c₀, h2 c₀ le_rfl⟩

/-- **The Crémer-McLean condition is necessary** for the conclusion of Proposition 6.4, already with
two alternatives. Suppose that it fails for the type `r` of agent `i`. If all other types of `i` get
one unit from being taken for `r`, a payment that keeps them away costs `r` something in
expectation. -/
theorem proposition_6_4_converse (hP : ∀ i x, 0 < P.marginal i x) :
    CremerMcLean P ↔ ∀ (u : (i : ι) → Bool → Θ i → ℝ) (q : ((i : ι) → Θ i) → Bool)
      (t : ι → ((i : ι) → Θ i) → ℝ), ∃ t' : ι → ((i : ι) → Θ i) → ℝ,
        IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' := by
  classical
  refine ⟨fun h u q t => proposition_6_4 h u q t, fun h i r => ?_⟩
  rintro ⟨lam, h0, hr, hl⟩
  obtain ⟨t', ⟨-, h1⟩, h2⟩ := h (fun _ a _ => if a then 1 else 0) (fun θ => decide (θ i = r))
    (fun _ _ => 0)
  have hm0 : ∀ y, interimMean P i y (fun o => t' i (glue i y o)) = 0 := by
    intro y
    rw [h1, interimMean_const (hP i y).ne']
  have h3 : ∀ y, y ≠ r → 1 ≤ interimMean P i y fun o => t' i (glue i r o) := by
    intro y hy
    have h4 := h2 i y r
    simp only [glue_self, decide_true, ↓reduceIte, hy, decide_false, Bool.false_eq_true] at h4
    rw [interimMean_sub, interimMean_sub, interimMean_const (hP i y).ne',
      interimMean_const (hP i y).ne', hm0] at h4
    linarith
  have h5 := interimMean_of_weights hl fun o => t' i (glue i r o)
  rw [hm0] at h5
  have h6 : ∑ y, lam y ≤ ∑ y, lam y * interimMean P i y fun o => t' i (glue i r o) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y = r
    · rw [hy, hr, zero_mul]
    · exact le_mul_of_one_le_right (h0 y) (h3 y hy)
  rw [← h5, sum_weights_eq_one hP hl] at h6
  norm_num at h6

/-! ## Consequences -/

/-- **Interim payments are free** (Börgers, pp. 114 and 121): under the Crémer-McLean condition
every decision rule together with arbitrary interim expected payments `T i x` belongs to a Bayesian
incentive-compatible mechanism. -/
theorem claim_6_4_interim_payments_free (h : CremerMcLean P) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (T : (i : ι) → Θ i → ℝ) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsBICFin P u q t ∧
      ∀ i x, interimMean P i x (fun o => t i (glue i x o)) = T i x := by
  obtain ⟨t, h1, h2⟩ := proposition_6_4 h u q fun i θ => T i (θ i)
  refine ⟨t, h2, fun i x => ?_⟩
  rw [h1.2]
  simp only [glue_self]
  exact interimMean_const (h.marginal_pos i x).ne' _

/-- **Failure of revenue equivalence** (Börgers, Section 6.4.2, p. 120): under the Crémer-McLean
condition, if agent `i` has two types, every decision rule is incentive-compatible with two payment
rules whose interim expectations differ by more than an additive constant. -/
theorem claim_6_4_revenue_equivalence_fails (h : CremerMcLean P) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) {i : ι} {x y : Θ i} (hxy : x ≠ y) :
    ∃ t t' : ι → ((i : ι) → Θ i) → ℝ, IsBICFin P u q t ∧ IsBICFin P u q t' ∧
      ¬ ∃ τ : ℝ, ∀ z, interimMean P i z (fun o => t' i (glue i z o)) =
        interimMean P i z (fun o => t i (glue i z o)) + τ := by
  classical
  obtain ⟨t, h1, h2⟩ := claim_6_4_interim_payments_free h u q fun _ _ => 0
  obtain ⟨t', h1', h2'⟩ := claim_6_4_interim_payments_free h u q
    (Function.update (fun _ _ => 0) i fun z => if z = x then 1 else 0)
  refine ⟨t, t', h1, h1', ?_⟩
  rintro ⟨τ, hτ⟩
  have e1 := hτ x
  have e2 := hτ y
  rw [h2, h2'] at e1 e2
  simp only [Function.update_self, ↓reduceIte, hxy.symm] at e1 e2
  linarith

/-- **Individual rationality** (Börgers, p. 126): under the Crémer-McLean condition every
individually rational direct mechanism has an interim equivalent one that is Bayesian
incentive-compatible and individually rational. -/
theorem claim_6_4_individual_rationality (h : CremerMcLean P) {w : (i : ι) → Θ i → ℝ}
    (hIR : IsIRFin P u q t w) : ∃ t' : ι → ((i : ι) → Θ i) → ℝ,
      IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧ IsIRFin P u q t' w := by
  obtain ⟨t', h1, h2⟩ := proposition_6_4 h u q t
  exact ⟨t', h1, h2, (h1.isIRFin_iff w).2 hIR⟩

/-- The auctioneer's expected revenue. -/
def expectedRevenue (P : SignalLaw Θ) (t : ι → ((i : ι) → Θ i) → ℝ) : ℝ :=
  ∑ θ, P.p θ * ∑ i, t i θ

/-- The expected highest valuation. -/
noncomputable def expectedSurplus (P : SignalLaw Θ) (v : (i : ι) → Θ i → ℝ) : ℝ :=
  ∑ θ, P.p θ * ⨆ i, v i (θ i)

/-- In an auction with individually rational payments the expected revenue is at most the expected
highest valuation, whether the mechanism is incentive-compatible or not (Börgers, p. 121). -/
theorem revenue_le_expectedSurplus {v : (i : ι) → Θ i → ℝ} (hv : ∀ i x, 0 ≤ v i x)
    {q : ((i : ι) → Θ i) → ι → ℝ} (hq : ∀ θ, q θ ∈ saleAlloc ι) {t : ι → ((i : ι) → Θ i) → ℝ}
    (hIR : IsIRFin P (fun i a x => v i x * a i) q t fun _ _ => 0) :
    expectedRevenue P t ≤ expectedSurplus P v := by
  have h1 : ∀ i, 0 ≤ ∑ θ, P.p θ * (v i (θ i) * q θ i - t i θ) := by
    intro i
    rw [sum_prior_eq i]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (P.marginal_nonneg i x) ?_
    simpa only [glue_self] using hIR i x
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_comm] at h2
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub] at h2
  have h3 : ∑ θ, P.p θ * ∑ i, v i (θ i) * q θ i ≤ expectedSurplus P v := by
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg θ)
    refine le_trans (le_of_eq ?_) (alloc_value_le (v := fun i θ => v i (θ i)) (x := θ)
      (fun i => hv i _) (hq θ))
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold expectedRevenue
  linarith

/-- If the interim payments are those of the rule by which every agent pays the value of what he
gets, every type has expected utility zero, and an efficient rule earns the expected highest
valuation. -/
theorem full_extraction_of_equivalent {v : (i : ι) → Θ i → ℝ} {q : ((i : ι) → Θ i) → ι → ℝ}
    {t : ι → ((i : ι) → Θ i) → ℝ}
    (h1 : IsInterimEquivalentFin P q (fun i θ => v i (θ i) * q θ i) q t)
    (heff : ∀ θ, ∑ i, v i (θ i) * q θ i = ⨆ i, v i (θ i)) :
    (∀ i x, interimMean P i x (fun o => v i x * q (glue i x o) i - t i (glue i x o)) = 0) ∧
      expectedRevenue P t = expectedSurplus P v := by
  constructor
  · intro i x
    rw [interimMean_sub, h1.2]
    simp only [glue_self, sub_self]
  · have e : expectedRevenue P t = ∑ i, ∑ θ, P.p θ * t i θ := by
      simp only [expectedRevenue, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e]
    simp only [h1.expected_payment]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.mul_sum, heff]

/-- **Full extraction of the surplus** (Börgers, p. 121). In the single unit auction with valuations
`v i x ≥ 0`, let `q` give the good to agents with the highest valuation. Under the Crémer-McLean
condition there are payments for which `q` is Bayesian incentive-compatible, all agents have interim
expected utility zero, and the expected revenue is the expected highest valuation, the revenue of an
auctioneer who observes the valuations. No individually rational mechanism earns more. -/
theorem claim_6_4_full_extraction (h : CremerMcLean P) {v : (i : ι) → Θ i → ℝ}
    (hv : ∀ i x, 0 ≤ v i x) {q : ((i : ι) → Θ i) → ι → ℝ} (hq : ∀ θ, q θ ∈ saleAlloc ι)
    (heff : ∀ θ, ∑ i, v i (θ i) * q θ i = ⨆ i, v i (θ i)) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsBICFin P (fun i a x => v i x * a i) q t ∧
      (∀ i x, interimMean P i x (fun o => v i x * q (glue i x o) i - t i (glue i x o)) = 0) ∧
      IsIRFin P (fun i a x => v i x * a i) q t (fun _ _ => 0) ∧
      expectedRevenue P t = expectedSurplus P v ∧
      (∀ (q' : ((i : ι) → Θ i) → ι → ℝ) (t' : ι → ((i : ι) → Θ i) → ℝ),
        (∀ θ, q' θ ∈ saleAlloc ι) →
        IsIRFin P (fun i a x => v i x * a i) q' t' (fun _ _ => 0) →
          expectedRevenue P t' ≤ expectedRevenue P t) ∧
      IsGreatest {R | ∃ (q' : ((i : ι) → Θ i) → ι → ℝ) (t' : ι → ((i : ι) → Θ i) → ℝ),
        (∀ θ, q' θ ∈ saleAlloc ι) ∧ IsBICFin P (fun i a x => v i x * a i) q' t' ∧
        IsIRFin P (fun i a x => v i x * a i) q' t' (fun _ _ => 0) ∧ R = expectedRevenue P t'}
        (expectedRevenue P t) := by
  obtain ⟨t, h1, h2⟩ := proposition_6_4 h (fun i a x => v i x * a i) q
    fun i θ => v i (θ i) * q θ i
  obtain ⟨h3, h4⟩ := full_extraction_of_equivalent h1 heff
  have h5 : IsIRFin P (fun i a x => v i x * a i) q t fun _ _ => 0 := fun i x => (h3 i x).ge
  refine ⟨t, h2, h3, h5, h4, fun q' t' hq' hIR =>
    (revenue_le_expectedSurplus hv hq' hIR).trans_eq h4.symm, ⟨q, t, hq, h2, h5, rfl⟩, ?_⟩
  rintro _ ⟨q', t', hq', -, hIR, rfl⟩
  exact (revenue_le_expectedSurplus hv hq' hIR).trans_eq h4.symm

omit [DecidableEq ι] [∀ i, Fintype (Θ i)] in
/-- An allocation rule as in `claim_6_4_full_extraction` exists. -/
theorem exists_efficient_allocation [Nonempty ι] (v : (i : ι) → Θ i → ℝ) :
    ∃ q : ((i : ι) → Θ i) → ι → ℝ, (∀ θ, q θ ∈ saleAlloc ι) ∧
      ∀ θ, ∑ i, v i (θ i) * q θ i = ⨆ i, v i (θ i) := by
  classical
  choose k hk using fun θ : (i : ι) → Θ i => Finite.exists_max fun i => v i (θ i)
  refine ⟨fun θ i => if i = k θ then 1 else 0, fun θ => ⟨fun i => ?_, ?_⟩, fun θ => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact le_antisymm (le_ciSup (Finite.bddAbove_range fun i => v i (θ i)) _) (ciSup_le (hk θ))

end Borgers.BayesianDesign
