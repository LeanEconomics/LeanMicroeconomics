/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.CremerMcLean
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Eliciting beliefs with the logarithmic scoring rule

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.3 (pp. 122-123).

* `claim_6_4_log_rule`: a subject who pays `k - ln π(ω)` after announcing the probabilities `π`
  minimises the expected payment (6.3) subject to (6.4) by announcing the true probabilities, and
  only by this.
* `equation_6_6`, `equation_6_6_solution`: the derivative of the Lagrange function (6.5), and the
  only solution of the first-order conditions.
* `claim_6_4_log_mechanism`: adding `c (k - ln μ(θ₋ᵢ ∣ θᵢ))` to the payments of any mechanism makes
  it Bayesian incentive-compatible for large `c`, as soon as different types have different beliefs;
  the Crémer-McLean condition is not needed.
* `claim_6_4_log_interim_payments`: this changes the interim payments, by `c` times `k` plus the
  entropy of the belief.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne)

/-! ## The scoring rule -/

/-- The expected payment (6.3) (Börgers, p. 122) of a subject with the beliefs `b` who announces the
probabilities `p`. -/
noncomputable def logPayment {Ω : Type*} [Fintype Ω] (k : ℝ) (b p : Ω → ℝ) : ℝ :=
  ∑ ω, (k - Real.log (p ω)) * b ω

/-- **The logarithmic scoring rule** (Börgers, pp. 122-123). Let `b` be the true probabilities. For
every announcement `p` the expected payment is at least that of the truthful announcement, with
equality only for `p = b`. Announcements which give probability zero to an event with `b ω > 0` are
excluded: they lead to an infinite expected payment. -/
theorem claim_6_4_log_rule {Ω : Type*} [Fintype Ω] (k : ℝ) {b p : Ω → ℝ} (hb : ∀ ω, 0 ≤ b ω)
    (hb1 : ∑ ω, b ω = 1) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hbp : ∀ ω, 0 < b ω → 0 < p ω) :
    logPayment k b b ≤ logPayment k b p ∧ (logPayment k b p = logPayment k b b → p = b) := by
  have hdiff : logPayment k b p - logPayment k b b =
      ∑ ω, (p ω - b ω - b ω * (Real.log (p ω) - Real.log (b ω))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hb1, sub_self, zero_sub, logPayment,
      logPayment, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hterm : ∀ ω, 0 ≤ p ω - b ω - b ω * (Real.log (p ω) - Real.log (b ω)) ∧
      (p ω - b ω - b ω * (Real.log (p ω) - Real.log (b ω)) = 0 → p ω = b ω) := by
    intro ω
    rcases (hb ω).eq_or_lt with h | h
    · rw [← h]
      simp only [sub_zero, zero_mul, imp_self, and_true]
      exact hp ω
    · have h1 := hbp ω h
      have h2 : 0 < p ω / b ω := div_pos h1 h
      have e : b ω * (p ω / b ω) = p ω := mul_div_cancel₀ _ h.ne'
      rw [← Real.log_div h1.ne' h.ne']
      constructor
      · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) h.le
        rw [mul_sub, e, mul_one] at this
        linarith
      · intro h3
        by_contra hne
        have h4 : p ω / b ω ≠ 1 := fun h5 => hne ((div_eq_one_iff_eq h.ne').1 h5)
        have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos h2 h4) h
        rw [mul_sub, e, mul_one] at this
        linarith
  have h0 := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => (hterm ω).1
  refine ⟨by linarith, fun h => ?_⟩
  rw [h, sub_self] at hdiff
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => (hterm ω).1).1 hdiff.symm
  exact funext fun ω => (hterm ω).2 (h1 ω (Finset.mem_univ ω))

/-- The Lagrange function (6.5) (Börgers, p. 122), with multiplier `l`. -/
noncomputable def logLagrangian {Ω : Type*} [Fintype Ω] (k l : ℝ) (b p : Ω → ℝ) : ℝ :=
  logPayment k b p + l * (∑ ω, p ω - 1)

/-- **(6.6)** (Börgers, p. 123): the partial derivative of the Lagrange function with respect to the
announced probability of `ω` is `-b(ω)/p(ω) + l`. -/
theorem equation_6_6 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (k l : ℝ) (b p : Ω → ℝ) (ω : Ω)
    (hp : p ω ≠ 0) :
    HasDerivAt (fun s => logLagrangian k l b (Function.update p ω s)) (-(b ω / p ω) + l) (p ω) := by
  have h1 : ∀ s, logLagrangian k l b (Function.update p ω s) =
      ((k - Real.log s) * b ω + ∑ x ∈ Finset.univ.erase ω, (k - Real.log (p x)) * b x) +
        l * (s + ∑ x ∈ Finset.univ.erase ω, p x - 1) := by
    intro s
    unfold logLagrangian logPayment
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω), ← Finset.add_sum_erase _
      (fun x => Function.update p ω s x) (Finset.mem_univ ω), Function.update_self]
    have e1 : ∑ x ∈ Finset.univ.erase ω, (k - Real.log (Function.update p ω s x)) * b x =
        ∑ x ∈ Finset.univ.erase ω, (k - Real.log (p x)) * b x :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have e2 : ∑ x ∈ Finset.univ.erase ω, Function.update p ω s x =
        ∑ x ∈ Finset.univ.erase ω, p x :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [e1, e2]
  simp only [h1]
  have h2 := ((((Real.hasDerivAt_log hp).const_sub k).mul_const (b ω)).add_const
    (∑ x ∈ Finset.univ.erase ω, (k - Real.log (p x)) * b x)).add
    ((((hasDerivAt_id (p ω)).add_const (∑ x ∈ Finset.univ.erase ω, p x)).sub_const 1).const_mul l)
  refine h2.congr_deriv ?_
  rw [mul_one, neg_mul, div_eq_inv_mul]

/-- **The solution of the first-order conditions** (Börgers, p. 123): if (6.6) holds for all `ω`
with some multiplier, the announcement is proportional to the true probabilities and hence equal to
them. -/
theorem equation_6_6_solution {Ω : Type*} [Fintype Ω] {l : ℝ} {b p : Ω → ℝ}
    (hb1 : ∑ ω, b ω = 1) (hp : ∀ ω, p ω ≠ 0) (hp1 : ∑ ω, p ω = 1)
    (h : ∀ ω, -(b ω / p ω) + l = 0) : p = b ∧ l = 1 := by
  have h1 : ∀ ω, b ω = l * p ω := fun ω => by
    have := h ω
    rw [← div_eq_iff (hp ω)]
    linarith
  have h2 : l = 1 := by
    simp only [h1] at hb1
    rwa [← Finset.mul_sum, hp1, mul_one] at hb1
  exact ⟨funext fun ω => by rw [h1, h2, one_mul], h2⟩

/-! ## Mechanisms with the scoring rule -/

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ}

/-- The additional payments `k - ln μ(θ₋ᵢ ∣ θᵢ)` (Börgers, p. 123). -/
noncomputable def logScheme (P : SignalLaw Θ) (k : ℝ) (i : ι) (r : Θ i) (o : Others Θ i) : ℝ :=
  k - Real.log (P.beliefs i r o)

theorem beliefs_pos (hP : ∀ θ, 0 < P.p θ) (i : ι) (x : Θ i) (o : Others Θ i) :
    0 < P.beliefs i x o := div_pos (hP _) (marginal_pos hP i x)

/-- With the logarithmic scheme every report of beliefs other than the own ones is strictly more
expensive than the truth. -/
theorem logScheme_strict (hP : ∀ θ, 0 < P.p θ)
    (hb : ∀ i, Function.Injective (P.beliefs i)) (k : ℝ) (i : ι) (x r : Θ i) (h : r ≠ x) :
    interimMean P i x (logScheme P k i x) < interimMean P i x (logScheme P k i r) := by
  have e : ∀ y, interimMean P i x (logScheme P k i y) =
      logPayment k (P.beliefs i x) (P.beliefs i y) := fun y =>
    Finset.sum_congr rfl fun o _ => mul_comm _ _
  have h1 := claim_6_4_log_rule k (P.beliefs_nonneg i x)
    (P.sum_beliefs (marginal_pos hP i x).ne') (P.beliefs_nonneg i r)
    (P.sum_beliefs (marginal_pos hP i r).ne') fun o _ => beliefs_pos hP i r o
  rw [e, e]
  exact lt_of_le_of_ne h1.1 fun h2 => h (hb i (h1.2 h2.symm))

/-- **Belief revelation without the Crémer-McLean condition** (Börgers, pp. 122-123). Let every type
vector have positive probability and let different types of an agent have different beliefs. For
every direct mechanism `(q, t)` and every constant `k` the mechanism with the payments
`tᵢ(θ) + c (k - ln μ(θ₋ᵢ ∣ θᵢ))` is Bayesian incentive-compatible if `c` is large enough. -/
theorem claim_6_4_log_mechanism (hP : ∀ θ, 0 < P.p θ)
    (hb : ∀ i, Function.Injective (P.beliefs i)) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (k : ℝ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ c, c₀ ≤ c → IsBICFin P u q (addScheme t c (logScheme P k))) ∧
      ∀ c, c₀ < c → IsStrictBICFin P u q (addScheme t c (logScheme P k)) :=
  scheme_isBIC (logScheme_strict hP hb k) u q t

/-- **The scheme alters the interim payments** (Börgers, p. 123): they change by `c (k + H)`, where
`H` is the entropy of the belief of the type. So if two types of an agent have beliefs with
different entropies, no constants `k` and `c > 0` leave the interim payments unchanged. -/
theorem claim_6_4_log_interim_payments (hP : ∀ θ, 0 < P.p θ) (t : ι → ((i : ι) → Θ i) → ℝ)
    (k c : ℝ) (i : ι) (x : Θ i) :
    interimMean P i x (fun o => addScheme t c (logScheme P k) i (glue i x o)) =
      interimMean P i x (fun o => t i (glue i x o)) +
        c * (k + ∑ o, Real.negMulLog (P.beliefs i x o)) := by
  simp only [addScheme_glue]
  rw [interimMean_add, interimMean_const_mul]
  congr 2
  have e : ∀ o, P.beliefs i x o * logScheme P k i x o =
      P.beliefs i x o * k + Real.negMulLog (P.beliefs i x o) := by
    intro o
    rw [logScheme, Real.negMulLog]
    ring
  rw [interimMean, Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, ← Finset.sum_mul,
    P.sum_beliefs (marginal_pos hP i x).ne', one_mul]

/-- If two types of agent `i` have beliefs with different entropies, the logarithmic scheme changes
the interim payment of one of them, whatever the constants `k` and `c > 0`. -/
theorem claim_6_4_log_alters_payments (hP : ∀ θ, 0 < P.p θ) (t : ι → ((i : ι) → Θ i) → ℝ)
    (k : ℝ) {c : ℝ} (hc : 0 < c) {i : ι} {x y : Θ i}
    (hxy : ∑ o, Real.negMulLog (P.beliefs i x o) ≠ ∑ o, Real.negMulLog (P.beliefs i y o)) :
    ¬ ∀ z, interimMean P i z (fun o => addScheme t c (logScheme P k) i (glue i z o)) =
      interimMean P i z fun o => t i (glue i z o) := by
  intro h
  have h1 := h x
  have h2 := h y
  rw [claim_6_4_log_interim_payments hP] at h1 h2
  have h3 := (mul_eq_zero.1 (add_eq_left.1 h1)).resolve_left hc.ne'
  have h4 := (mul_eq_zero.1 (add_eq_left.1 h2)).resolve_left hc.ne'
  exact hxy (by linarith)

end Borgers.BayesianDesign
