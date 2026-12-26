/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import StrzaleckiDiscreteChoice.AttributeChoice
import StrzaleckiLogitMixtures.NestedGEV

/-!
# Conditions on demand systems

Strzalecki, *Stochastic Choice Theory*, Sections 10.5 and 10.8 (pp. 143-150): the conditions (i)-(v)
of Theorem 10.5 (translation invariance, zero limit demand, symmetric partials, gross substitutes,
alternating signs of the partials), cyclic monotonicity (Definition 10.6) and positive
definiteness of the Jacobian, together with the calculus of partial derivatives that they need.

* `mixedPartial f [x₁, …, x_k]` of `Strzalecki.LogitMixtures` is `∂^k f / ∂v_{x₁} ⋯ ∂v_{x_k}`.
* *Full limit demand*, `ρ(x, v) → 1` as `v_x → ∞`, is not in the book. It is what has to replace
  condition (ii), see `theorem_10_5_printed_false_if`.
* The weak forms of (iv) and (v) have `≤` in place of `<`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology Strzalecki.LogitMixtures

variable {X : Type*} [DecidableEq X]

/-! ### Partial derivatives -/

/-- The derivative along a coordinate is the Fréchet derivative at a unit vector. -/
theorem hasDerivAt_update_comp [Finite X] {f : (X → ℝ) → ℝ} {v : X → ℝ} {y : X} {a : ℝ}
    (h : DifferentiableAt ℝ f (Function.update v y a)) :
    HasDerivAt (fun s => f (Function.update v y s))
      (fderiv ℝ f (Function.update v y a) (Pi.single y 1)) a := by
  have := Fintype.ofFinite X
  exact h.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_update v y a)

/-- The partial derivative in terms of the Fréchet derivative. -/
theorem mixedPartial_cons_eq [Finite X] {f : (X → ℝ) → ℝ} {l : List X}
    (h : Differentiable ℝ (mixedPartial f l)) (y : X) (v : X → ℝ) :
    mixedPartial f (y :: l) v = fderiv ℝ (mixedPartial f l) v (Pi.single y 1) := by
  have h1 := hasDerivAt_update_comp (v := v) (y := y) (a := v y) (h _)
  rw [Function.update_eq_self] at h1
  exact h1.deriv

variable [Fintype X]

/-- A function with `|l| + k` continuous derivatives has mixed partial derivatives along `l` with
`k` continuous derivatives. -/
theorem contDiff_mixedPartial {f : (X → ℝ) → ℝ} : ∀ (l : List X) (k : ℕ),
    ContDiff ℝ ((l.length + k : ℕ) : ℕ∞) f → ContDiff ℝ (k : ℕ∞) (mixedPartial f l)
  | [], k, h => by simpa [mixedPartial] using h
  | y :: l, k, h => by
    have h1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (mixedPartial f l) :=
      contDiff_mixedPartial l (k + 1) (by
        have e : (y :: l).length + k = l.length + (k + 1) := by simp; omega
        rwa [e] at h)
    have h2 : Differentiable ℝ (mixedPartial f l) := h1.differentiable (by simp)
    rw [show mixedPartial f (y :: l) = fun v => fderiv ℝ (mixedPartial f l) v (Pi.single y 1) from
      funext fun v => mixedPartial_cons_eq h2 y v]
    exact (h1.fderiv_right (m := (k : ℕ∞)) (by norm_cast)).clm_apply contDiff_const

/-- The mixed partial derivative along `y :: l` is a derivative of the one along `l`. -/
theorem hasDerivAt_mixedPartial {f : (X → ℝ) → ℝ} {l : List X} {y : X}
    (h : ContDiff ℝ (((y :: l).length : ℕ) : ℕ∞) f) (v : X → ℝ) (a : ℝ) :
    HasDerivAt (fun s => mixedPartial f l (Function.update v y s))
      (mixedPartial f (y :: l) (Function.update v y a)) a := by
  have h1 : Differentiable ℝ (mixedPartial f l) :=
    (contDiff_mixedPartial l 1 (by simpa using h)).differentiable (by simp)
  rw [mixedPartial_cons_eq h1]
  exact hasDerivAt_update_comp (h1 _)

omit [Fintype X] in
/-- Fixing a coordinate commutes with partial derivatives along the other ones. -/
theorem mixedPartial_update {f : (X → ℝ) → ℝ} {y : X} (a : ℝ) : ∀ (l : List X), y ∉ l →
    ∀ v, mixedPartial (fun w => f (Function.update w y a)) l v =
      mixedPartial f l (Function.update v y a)
  | [], _, v => rfl
  | x :: l, h, v => by
    have hx : x ≠ y := fun e => h (e ▸ List.mem_cons_self)
    have hl : y ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp only [mixedPartial, mixedPartial_update a l hl, Function.update_of_ne hx]
    simp only [Function.update_comm hx]

/-- Mixed partial derivatives of a difference. -/
theorem mixedPartial_sub {f g : (X → ℝ) → ℝ} : ∀ (l : List X), ContDiff ℝ ((l.length : ℕ) : ℕ∞) f →
    ContDiff ℝ ((l.length : ℕ) : ℕ∞) g → ∀ v,
      mixedPartial (fun w => f w - g w) l v = mixedPartial f l v - mixedPartial g l v
  | [], _, _, _ => rfl
  | x :: l, hf, hg, v => by
    have hle : ((l.length : ℕ) : ℕ∞) ≤ (((x :: l).length : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_succ _
    have ih := mixedPartial_sub l (hf.of_le (by exact_mod_cast hle))
      (hg.of_le (by exact_mod_cast hle))
    have h1 := (hasDerivAt_mixedPartial hf v (v x)).sub (hasDerivAt_mixedPartial hg v (v x))
    rw [Function.update_eq_self] at h1
    rw [← h1.deriv]
    exact congrArg (fun F => deriv F (v x)) (funext fun a => ih _)

/-- Mixed partial derivatives of a linear combination. -/
theorem mixedPartial_linear {f g : (X → ℝ) → ℝ} (α β : ℝ) : ∀ (l : List X),
    ContDiff ℝ ((l.length : ℕ) : ℕ∞) f → ContDiff ℝ ((l.length : ℕ) : ℕ∞) g → ∀ v,
      mixedPartial (fun w => α * f w + β * g w) l v =
        α * mixedPartial f l v + β * mixedPartial g l v
  | [], _, _, _ => rfl
  | x :: l, hf, hg, v => by
    have hle : ((l.length : ℕ) : ℕ∞) ≤ (((x :: l).length : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_succ _
    have ih := mixedPartial_linear α β l (hf.of_le (by exact_mod_cast hle))
      (hg.of_le (by exact_mod_cast hle))
    have h1 := ((hasDerivAt_mixedPartial hf v (v x)).const_mul α).add
      ((hasDerivAt_mixedPartial hg v (v x)).const_mul β)
    rw [Function.update_eq_self] at h1
    rw [← h1.deriv]
    exact congrArg (fun F => deriv F (v x)) (funext fun a => ih _)

/-! ### The conditions of Theorem 10.5 -/

variable (ρ : DemandSystem X)

omit [DecidableEq X] in
/-- **Condition (i) of Theorem 10.5, translation invariance** (Strzalecki, p. 143):
`ρ(v + k) = ρ(v)`. -/
def TranslationInvariance : Prop := ∀ (v : X → ℝ) (k : ℝ), ρ.P (fun x => v x + k) = ρ.P v

/-- **Condition (ii) of Theorem 10.5, zero limit demand** (Strzalecki, p. 143): `ρ(x, v) → 0` as
`v_x → -∞` and the other utilities are fixed. -/
def ZeroLimitDemand : Prop :=
  ∀ (v : X → ℝ) (x : X), Tendsto (fun t => ρ.P (Function.update v x t) x) atBot (𝓝 0)

/-- **Full limit demand** (our condition): `ρ(x, v) → 1` as `v_x → ∞` and the other utilities are
fixed. -/
def FullLimitDemand : Prop :=
  ∀ (v : X → ℝ) (x : X), Tendsto (fun t => ρ.P (Function.update v x t) x) atTop (𝓝 1)

/-- The partial derivative `∂ρ_x / ∂v_y (v)` (Strzalecki, p. 143). -/
noncomputable def sharePartial (x y : X) (v : X → ℝ) : ℝ :=
  deriv (fun a => ρ.P (Function.update v y a) x) (v y)

/-- **Condition (iii) of Theorem 10.5, symmetric partials** (Strzalecki, p. 143). -/
def SymmetricPartials : Prop :=
  ∀ (v : X → ℝ) (x y : X), x ≠ y → sharePartial ρ x y v = sharePartial ρ y x v

/-- **Condition (iv) of Theorem 10.5, gross substitutes** (Strzalecki, p. 143). -/
def GrossSubstitutes : Prop := ∀ (v : X → ℝ) (x y : X), x ≠ y → sharePartial ρ x y v < 0

/-- **Condition (v) of Theorem 10.5, alternating signs of the partials** (Strzalecki, p. 143), for
all distinct `x₀, x₁, …, x_k` with `2 ≤ k ≤ |X| - 1`. -/
def AlternatingSigns : Prop := ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup →
  2 ≤ l.length → l.length ≤ Fintype.card X - 1 →
    0 < (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v

/-- Gross substitutes with a weak inequality. -/
def WeakGrossSubstitutes : Prop := ∀ (v : X → ℝ) (x y : X), x ≠ y → sharePartial ρ x y v ≤ 0

/-- Alternating signs with weak inequalities. -/
def WeakAlternatingSigns : Prop := ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup →
  2 ≤ l.length → l.length ≤ Fintype.card X - 1 →
    0 ≤ (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v

/-- The weighted sum `w · J w` with the Jacobian `J` of `ρ` at `v` is the derivative of `w · ρ` in
the direction `w`. -/
noncomputable def jacobianForm (v w : X → ℝ) : ℝ := w ⬝ᵥ fderiv ℝ ρ.P v w

omit [DecidableEq X] in
/-- The Jacobian of `ρ` is **positive semi-definite** (Strzalecki, p. 144). -/
def PosSemidefJacobian : Prop := ∀ v w : X → ℝ, 0 ≤ jacobianForm ρ v w

omit [DecidableEq X] in
/-- The Jacobian of `ρ` is **positive definite** on the vectors with sum zero (Theorem 10.11). By
translation invariance the constant vectors are always in its kernel, so it cannot be positive
definite on all of `ℝ^X`. -/
def PosDefJacobian : Prop := ∀ v w : X → ℝ, ∑ x, w x = 0 → w ≠ 0 → 0 < jacobianForm ρ v w

omit [DecidableEq X] in
/-- **Definition 10.6, cyclic monotonicity** (Strzalecki, p. 144): `∑ᵢ ⟨ρ(vᵢ), vᵢ - vᵢ₊₁⟩ ≥ 0` for
every finite cycle `v₀, …, v_{k-1}, v_k = v₀`. -/
def CyclicMonotonicity : Prop := ∀ (k : ℕ) (v : ℕ → X → ℝ), v k = v 0 →
  0 ≤ ∑ i ∈ Finset.range k, ρ.P (v i) ⬝ᵥ (v i - v (i + 1))

variable {ρ}

/-- The first mixed partial is the partial derivative. -/
theorem mixedPartial_singleton (x y : X) (v : X → ℝ) :
    mixedPartial (fun w => ρ.P w x) [y] v = sharePartial ρ x y v := rfl

/-- Conditions (iv) and (v) together: all mixed partial derivatives of the share of `x₀` along
distinct other goods have the sign `(-1)^k`, for all `k ≥ 1`. -/
theorem signs_iff : GrossSubstitutes ρ ∧ AlternatingSigns ρ ↔
    ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup → l ≠ [] →
      0 < (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v := by
  constructor
  · rintro ⟨h1, h2⟩ v x₀ l hl hne
    match l, hl, hne with
    | [y], hl, _ =>
      have h3 := h1 v x₀ y (by simpa using hl)
      rw [mixedPartial_singleton]
      simpa using h3
    | y :: z :: l, hl, _ =>
      refine h2 v x₀ _ hl (by simp) ?_
      have h3 := hl.length_le_card
      simp only [List.length_cons] at h3 ⊢
      omega
  · intro h
    refine ⟨fun v x y hxy => ?_, fun v x₀ l hl h2 _ => h v x₀ l hl fun e => by simp [e] at h2⟩
    have h1 := h v x [y] (by simpa using hxy) (by simp)
    rw [mixedPartial_singleton] at h1
    simpa using h1

/-- The weak forms of (iv) and (v) together. -/
theorem weak_signs_iff : WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ ↔
    ∀ (v : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup → l ≠ [] →
      0 ≤ (-1) ^ l.length * mixedPartial (fun w => ρ.P w x₀) l v := by
  constructor
  · rintro ⟨h1, h2⟩ v x₀ l hl hne
    match l, hl, hne with
    | [y], hl, _ =>
      have h3 := h1 v x₀ y (by simpa using hl)
      rw [mixedPartial_singleton]
      simpa using h3
    | y :: z :: l, hl, _ =>
      refine h2 v x₀ _ hl (by simp) ?_
      have h3 := hl.length_le_card
      simp only [List.length_cons] at h3 ⊢
      omega
  · intro h
    refine ⟨fun v x y hxy => ?_, fun v x₀ l hl h2 _ => h v x₀ l hl fun e => by simp [e] at h2⟩
    have h1 := h v x [y] (by simpa using hxy) (by simp)
    rw [mixedPartial_singleton] at h1
    simpa using h1

/-- The strict conditions imply the weak ones. -/
theorem GrossSubstitutes.weak (h : GrossSubstitutes ρ) : WeakGrossSubstitutes ρ :=
  fun v x y hxy => (h v x y hxy).le

/-- The strict conditions imply the weak ones. -/
theorem AlternatingSigns.weak (h : AlternatingSigns ρ) : WeakAlternatingSigns ρ :=
  fun v x₀ l h1 h2 h3 => (h v x₀ l h1 h2 h3).le

omit [DecidableEq X] in
/-- A single share is as smooth as the demand system. -/
theorem contDiff_share {n : WithTop ℕ∞} (h : ContDiff ℝ n ρ.P) (x : X) :
    ContDiff ℝ n fun v => ρ.P v x := contDiff_pi.1 h x

/-- The entries of the Jacobian. -/
theorem sharePartial_eq (h : Differentiable ℝ ρ.P) (x y : X) (v : X → ℝ) :
    sharePartial ρ x y v = fderiv ℝ ρ.P v (Pi.single y 1) x := by
  have h1 : HasDerivAt (fun a => ρ.P (Function.update v y a))
      (fderiv ℝ ρ.P (Function.update v y (v y)) (Pi.single y 1)) (v y) :=
    (h _).hasFDerivAt.comp_hasDerivAt (v y) (hasDerivAt_update v y (v y))
  rw [Function.update_eq_self] at h1
  exact (hasDerivAt_pi.1 h1 x).deriv

/-- The Jacobian applied to a vector is a sum of partial derivatives. -/
theorem fderiv_eq_sum (h : Differentiable ℝ ρ.P) (v w : X → ℝ) (x : X) :
    fderiv ℝ ρ.P v w x = ∑ y, w y * sharePartial ρ x y v := by
  have h1 : w = ∑ y, w y • (Pi.single y 1 : X → ℝ) := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun y _ => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, sharePartial_eq h]

/-- The quadratic form of the Jacobian is `∑_{x, y} w_x w_y ∂ρ_x/∂v_y`. -/
theorem jacobianForm_eq (h : Differentiable ℝ ρ.P) (v w : X → ℝ) :
    jacobianForm ρ v w = ∑ x, ∑ y, w x * w y * sharePartial ρ x y v := by
  simp only [jacobianForm, dotProduct, fderiv_eq_sum h, Finset.mul_sum, mul_assoc]

omit [DecidableEq X] in
/-- The Jacobian maps into the vectors with sum zero, because the shares sum to one. -/
theorem sum_fderiv (h : Differentiable ℝ ρ.P) (v w : X → ℝ) : ∑ x, fderiv ℝ ρ.P v w x = 0 := by
  have h1 : HasFDerivAt (fun v => ∑ x, ρ.P v x)
      (∑ x, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).comp (fderiv ℝ ρ.P v)) v :=
    HasFDerivAt.fun_sum fun x _ => hasFDerivAt_pi'.1 (h v).hasFDerivAt x
  have h2 : (fun v => ∑ x, ρ.P v x) = fun _ => 1 := funext ρ.sum_eq_one
  rw [h2] at h1
  have h3 := congrArg (fun L => L w) (h1.unique (hasFDerivAt_const 1 v))
  simpa using h3

omit [DecidableEq X] in
/-- With translation invariance the row sums of the Jacobian are zero. -/
theorem TranslationInvariance.fderiv_const (hT : TranslationInvariance ρ)
    (h : Differentiable ℝ ρ.P) (v : X → ℝ) (k : ℝ) : fderiv ℝ ρ.P v (fun _ => k) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • (fun _ : X => k)) (fun _ => k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : X => k)).const_add v
  have h2 : HasFDerivAt ρ.P (fderiv ℝ ρ.P v) (v + (0 : ℝ) • (fun _ : X => k)) := by
    simpa using (h v).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (ρ.P ∘ fun t : ℝ => v + t • (fun _ : X => k)) = fun _ => ρ.P v :=
    funext fun t => hT v (t * k)
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

end Strzalecki.DiscreteChoice
