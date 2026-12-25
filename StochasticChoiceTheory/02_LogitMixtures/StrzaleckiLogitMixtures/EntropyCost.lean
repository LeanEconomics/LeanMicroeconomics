/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import StrzaleckiLogitMixtures.LuceLogit

/-!
# Logit and the entropy cost

Strzalecki, *Stochastic Choice Theory*, Definitions 3.34 and 3.35 and Proposition 3.36
(pp. 41-42): logit is the perturbed utility model whose cost is the negative entropy.

* The probability vectors on `X` are functions with finite support, so that `X` may be infinite; for
  a finite set `X` the entropy is the sum of the book (`entropy_eq_sum`).
* `proposition_3_36_noise` is the version with a noise parameter `lam`: the cost is `-lam H`, and
  the optimal value is `lam log ∑ exp(v(x)/lam)`, the log-sum expression of (3.2).
-/

namespace Strzalecki.LogitMixtures

open Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-- `p` belongs to `Δ(A)`: it is a probability vector on `X` that is concentrated on `A`. -/
structure IsProbOn (A : Finset X) (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  eq_zero : ∀ x ∉ A, p x = 0
  sum_eq_one : ∑ x ∈ A, p x = 1

theorem isProbOn_scf (ρ : SCF X) {A : Finset X} (hA : A.Nonempty) : IsProbOn A (ρ.P A) :=
  ⟨ρ.nonneg A, ρ.eq_zero A, ρ.sum_eq_one A hA⟩

/-- **Definition 3.34, perturbed utility** (Strzalecki, p. 41): for every menu `A` the probability
vector `ρ(·, A)` maximizes `∑_{x ∈ A} v(x) p(x) - c(p)` over `Δ(A)`. The cost `c` has values in
`(-∞, ∞]`. -/
structure PURep (v : X → ℝ) (c : (X → ℝ) → EReal) (ρ : SCF X) : Prop where
  cost_ne_bot : ∀ p, c p ≠ ⊥
  isMax : ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p →
    ((∑ x ∈ A, v x * p x : ℝ) : EReal) - c p ≤ ((∑ x ∈ A, v x * ρ.P A x : ℝ) : EReal) - c (ρ.P A)

/-- **Definition 3.35, entropy** (Strzalecki, p. 41): `H(p) = -∑ p(x) log p(x)`, with
`0 log 0 = 0`. The sum is over the (finite) support of `p`. -/
noncomputable def entropy (p : X → ℝ) : ℝ := ∑ᶠ x, Real.negMulLog (p x)

/-- The entropy for a finite set `X`, as in the book. -/
theorem entropy_eq_sum [Fintype X] (p : X → ℝ) : entropy p = -∑ x, p x * Real.log (p x) := by
  rw [entropy, finsum_eq_sum_of_fintype, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => neg_mul _ _

theorem IsProbOn.entropy_eq {A : Finset X} {p : X → ℝ} (h : IsProbOn A p) :
    entropy p = ∑ x ∈ A, Real.negMulLog (p x) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_contra hxA
  exact hx (by simp only [h.eq_zero x hxA, Real.negMulLog_zero])

/-- The inequality `q log s - q log q ≤ s - q`, with equality only for `q = s`. -/
theorem gibbs_term {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    q * Real.log s + Real.negMulLog q ≤ s - q ∧
      (q ≠ s → q * Real.log s + Real.negMulLog q < s - q) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp only [zero_mul, Real.negMulLog_zero, add_zero, sub_zero]
    exact ⟨hs.le, fun _ => hs⟩
  have h1 : q * Real.log s + Real.negMulLog q = q * Real.log (s / q) := by
    rw [Real.log_div hs.ne' hq.ne', Real.negMulLog]
    ring
  have h2 : s - q = q * (s / q - 1) := by field_simp
  rw [h1, h2]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs hq)) hq.le,
    fun hne => mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hs hq) fun h => ?_) hq⟩
  exact hne ((div_eq_one_iff_eq hq.ne').1 h).symm

/-- **The log-sum formula is the maximum of utility plus entropy**: for `p ∈ Δ(A)`,
`∑ v p + lam H(p) ≤ lam log ∑ exp(v/lam)`, with equality iff `p` is the logit distribution. -/
theorem entropy_bound {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) {A : Finset X} (hA : A.Nonempty)
    {p : X → ℝ} (hp : IsProbOn A p) :
    ∑ x ∈ A, v x * p x + lam * entropy p ≤ lam * Real.log (∑ x ∈ A, Real.exp (v x / lam)) ∧
      (∑ x ∈ A, v x * p x + lam * entropy p = lam * Real.log (∑ x ∈ A, Real.exp (v x / lam)) ↔
        ∀ x ∈ A, p x = softmax (fun y => v y / lam) A x) := by
  let s := softmax (fun y => v y / lam) A
  let Z := ∑ x ∈ A, Real.exp (v x / lam)
  have hZ : 0 < Z := softmax_den_pos (fun y => v y / lam) hA
  have hs : ∀ x ∈ A, 0 < s x := fun x hx => softmax_pos _ hx
  have hlog : ∀ x ∈ A, Real.log (s x) = v x / lam - Real.log Z := fun x _ => by
    change Real.log (Real.exp (v x / lam) / Z) = _
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hsum : ∑ x ∈ A, (p x * Real.log (s x) + Real.negMulLog (p x)) =
      (∑ x ∈ A, v x * p x + lam * entropy p - lam * Real.log Z) / lam := by
    have h1 : ∑ x ∈ A, p x * Real.log (s x) = (∑ x ∈ A, v x * p x) / lam - Real.log Z := by
      calc ∑ x ∈ A, p x * Real.log (s x)
          = ∑ x ∈ A, (v x * p x / lam - p x * Real.log Z) :=
            Finset.sum_congr rfl fun x hx => by rw [hlog x hx]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hp.sum_eq_one,
              one_mul]
    rw [Finset.sum_add_distrib, h1, hp.entropy_eq]
    field_simp
    ring
  have hzero : ∑ x ∈ A, (s x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_softmax _ hA, hp.sum_eq_one, sub_self]
  have hle : ∀ x ∈ A, p x * Real.log (s x) + Real.negMulLog (p x) ≤ s x - p x :=
    fun x hx => (gibbs_term (hp.nonneg x) (hs x hx)).1
  have h1 := Finset.sum_le_sum hle
  rw [hsum, hzero, div_le_iff₀ hlam, zero_mul] at h1
  refine ⟨by linarith, fun heq x hx => ?_, fun h => ?_⟩
  · by_contra hne
    have h2 := Finset.sum_lt_sum hle ⟨x, hx, (gibbs_term (hp.nonneg x) (hs x hx)).2 hne⟩
    rw [hsum, hzero, div_lt_iff₀ hlam, zero_mul] at h2
    linarith
  · have h2 : ∑ x ∈ A, (p x * Real.log (s x) + Real.negMulLog (p x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [h x hx, Real.negMulLog]
      ring
    rw [hsum, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · linarith
    · exact absurd h2 hlam.ne'

/-- **Proposition 3.36 with a noise parameter**: `ρ` is logit with utility `v` and noise parameter
`lam > 0` iff `ρ` is the perturbed utility model with utility `v` and cost `-lam H`; the highest
value is then `lam log ∑ exp(v(x)/lam)`. -/
theorem proposition_3_36_noise {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (ρ : SCF X) :
    (HasLogit lam v ρ ↔ PURep v (fun p => ((-(lam * entropy p) : ℝ) : EReal)) ρ) ∧
      (HasLogit lam v ρ → ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, v x * ρ.P A x +
        lam * entropy (ρ.P A) = lam * Real.log (∑ x ∈ A, Real.exp (v x / lam))) := by
  have key : ∀ A : Finset X, A.Nonempty → HasLogit lam v ρ → ∑ x ∈ A, v x * ρ.P A x +
      lam * entropy (ρ.P A) = lam * Real.log (∑ x ∈ A, Real.exp (v x / lam)) := fun A hA h =>
    (entropy_bound hlam v hA (isProbOn_scf ρ hA)).2.2 ((equation_3_1 hlam v ρ).1 h A)
  refine ⟨⟨fun h => ⟨fun p => EReal.coe_ne_bot _, fun A hA p hp => ?_⟩, fun h => ?_⟩,
    fun h A hA => key A hA h⟩
  · rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, sub_neg_eq_add,
      key A hA h]
    exact (entropy_bound hlam v hA hp).1
  · refine (equation_3_1 hlam v ρ).2 fun A x hx => ?_
    have hA : A.Nonempty := ⟨x, hx⟩
    obtain ⟨τ, hτ⟩ := claim_3_1_logit_exists hlam v
    have h1 := h.isMax A hA (τ.P A) (isProbOn_scf τ hA)
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, sub_neg_eq_add,
      (entropy_bound hlam v hA (isProbOn_scf τ hA)).2.2 ((equation_3_1 hlam v τ).1 hτ A)] at h1
    have h2 := entropy_bound hlam v hA (isProbOn_scf ρ hA)
    exact h2.2.1 (le_antisymm h2.1 h1) x hx

/-- **Proposition 3.36** (Rockafellar; Anderson, de Palma and Thisse; Strzalecki, p. 42): `ρ` has a
logit representation with utility `v` iff `ρ` has a perturbed utility representation with utility
`v` and cost `-H`, the negative entropy. The set `X` is arbitrary. -/
theorem proposition_3_36 (v : X → ℝ) (ρ : SCF X) :
    HasLogit 1 v ρ ↔ PURep v (fun p => ((-entropy p : ℝ) : EReal)) ρ := by
  have h := (proposition_3_36_noise one_pos v ρ).1
  simpa only [one_mul] using h

/-- Perturbed utility models with the entropy cost exist for every `v`. -/
theorem claim_3_8_entropy_instance (v : X → ℝ) :
    ∃ ρ : SCF X, PURep v (fun p => ((-entropy p : ℝ) : EReal)) ρ :=
  (claim_3_1_logit_exists one_pos v).imp fun ρ h => (proposition_3_36 v ρ).1 h

/-- **The uniform distribution has the highest entropy** (Strzalecki, p. 41): for `p ∈ Δ(A)` the
entropy is at most `log |A|`, with equality iff `p` is uniform on `A`. -/
theorem claim_3_8_uniform {A : Finset X} (hA : A.Nonempty) {p : X → ℝ} (hp : IsProbOn A p) :
    entropy p ≤ Real.log A.card ∧ (entropy p = Real.log A.card ↔ ∀ x ∈ A, p x = 1 / A.card) := by
  have h := entropy_bound one_pos (fun _ => 0) hA hp
  simpa only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, div_one, Real.exp_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, softmax] using h

end Strzalecki.LogitMixtures
