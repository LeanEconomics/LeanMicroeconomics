/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The multiproduct monopolist

Tirole, §1.1.2, pp. 69-72.

The firm sells goods `i ∈ ι` at prices `p`, with demands `Dᵢ(p)` and cost `C(q)`, and
maximises `∑ pᵢDᵢ(p) − C(D(p))`.

* `eq_1_6`: the first-order condition (1.6), for a cost with a Fréchet derivative.
* `eq_1_6_separable`, `claim_1_1_2_1_a`: with separable costs, the Lerner formula
  `Lᵢ = 1/εᵢᵢ − ∑_{j≠i} (pⱼ − Cⱼ')Dⱼεᵢⱼ/(Rᵢεᵢᵢ)`.
* `claim_1_1_2_1_b`, `claim_1_1_2_1_c`: the sign of `Lᵢ − 1/εᵢᵢ` is that of
  `∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ`: substitutes with nonnegative margins elsewhere (one positive)
  give `Lᵢ > 1/εᵢᵢ`; complements with such margins give `Lᵢ < 1/εᵢᵢ` (correction 3: the text
  omits the sign of the other margins).
* `exercise_1_5`: perfect complements reduce (1.6) to the single-market formula.
* `claim_1_1_2_1_d`, `claim_1_1_2_1_e`: the goodwill application (second-period Lerner index equals
  the inverse elasticity; first-period price below the static monopoly price).
-/

namespace TIO.Monopoly

open Set Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiproduct monopolist's profit `∑ᵢ pᵢDᵢ(p) − C(D₁(p), …, Dₙ(p))` (Tirole, p. 70). -/
def multiProfit (D : ι → (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j, p j * D j p - C (fun j => D j p)

omit [Fintype ι] in
/-- The derivative of the revenue term `pⱼDⱼ` when only `pᵢ` varies. -/
theorem hasDerivAt_revenue_update {D : ι → (ι → ℝ) → ℝ} {p : ι → ℝ} {i j : ι} {dD : ℝ}
    (hD : HasDerivAt (fun t => D j (Function.update p i t)) dD (p i)) :
    HasDerivAt (fun t => Function.update p i t j * D j (Function.update p i t))
      (if j = i then D j p + p i * dD else p j * dD) (p i) := by
  by_cases hji : j = i
  · subst hji
    have h := (hasDerivAt_id (p j)).mul hD
    simp only [id, one_mul, Function.update_eq_self] at h
    simp only [Function.update_self, ↓reduceIte]
    exact h
  · have h := hD.const_mul (p j)
    simp only [hji, ↓reduceIte]
    refine (h.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall (fun t => by simp [Function.update_of_ne hji])

/-- **Equation (1.6)** (Tirole, §1.1.2, p. 70). If the price vector `p` maximises profit
locally in the price `pᵢ`, demands are differentiable in `pᵢ` with `∂Dⱼ/∂pᵢ = dDⱼ`, and the cost
is differentiable at `D(p)` with partial derivatives `∂C/∂qⱼ = C'(eⱼ)`, then
`(Dᵢ + pᵢ∂Dᵢ/∂pᵢ) + ∑_{j≠i} pⱼ∂Dⱼ/∂pᵢ = ∑ⱼ (∂C/∂qⱼ)(∂Dⱼ/∂pᵢ)`. -/
theorem eq_1_6 {D : ι → (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ} {p : ι → ℝ} {i : ι} {dD : ι → ℝ}
    {C' : (ι → ℝ) →L[ℝ] ℝ}
    (hopt : IsLocalMax (fun t => multiProfit D C (Function.update p i t)) (p i))
    (hD : ∀ j, HasDerivAt (fun t => D j (Function.update p i t)) (dD j) (p i))
    (hC : HasFDerivAt C C' (fun j => D j p)) :
    (D i p + p i * dD i) + ∑ j ∈ univ.erase i, p j * dD j =
      ∑ j, C' (Pi.single j 1) * dD j := by
  have hrev : HasDerivAt (fun t => ∑ j, Function.update p i t j * D j (Function.update p i t))
      (∑ j, if j = i then D j p + p i * dD j else p j * dD j) (p i) := by
    have := HasDerivAt.fun_sum (u := univ) (fun j _ => hasDerivAt_revenue_update (hD j))
    simpa using this
  have hvec : HasDerivAt (fun t => fun j => D j (Function.update p i t)) dD (p i) :=
    hasDerivAt_pi.2 hD
  have hC' : HasFDerivAt C C' (fun j => D j (Function.update p i (p i))) := by
    simpa using hC
  have hcost := hC'.comp_hasDerivAt (p i) hvec
  have htot := hrev.sub hcost
  have h0 := hopt.hasDerivAt_eq_zero htot
  have hlin : C' dD = ∑ j, C' (Pi.single j 1) * dD j := by
    conv_lhs => rw [pi_eq_sum_univ' dD]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  have hsplit : (∑ j, if j = i then D j p + p i * dD j else p j * dD j) =
      (D i p + p i * dD i) + ∑ j ∈ univ.erase i, p j * dD j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp [Finset.ne_of_mem_erase hj]
  rw [← hlin, ← hsplit]
  linarith

/-- **Equation (1.6) with separable costs** (Tirole, §1.1.2.1, p. 70). With
`C(q) = ∑ⱼ Cⱼ(qⱼ)`, the first-order condition in `pᵢ` reads
`Dᵢ + (pᵢ − Cᵢ')∂Dᵢ/∂pᵢ + ∑_{j≠i} (pⱼ − Cⱼ')∂Dⱼ/∂pᵢ = 0`. -/
theorem eq_1_6_separable {D : ι → (ι → ℝ) → ℝ} {Cs : ι → ℝ → ℝ} {p : ι → ℝ} {i : ι}
    {dD MC : ι → ℝ}
    (hopt : IsLocalMax (fun t => multiProfit D (fun q => ∑ j, Cs j (q j))
      (Function.update p i t)) (p i))
    (hD : ∀ j, HasDerivAt (fun t => D j (Function.update p i t)) (dD j) (p i))
    (hC : ∀ j, HasDerivAt (Cs j) (MC j) (D j p)) :
    D i p + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0 := by
  have hrev : HasDerivAt (fun t => ∑ j, Function.update p i t j * D j (Function.update p i t))
      (∑ j, if j = i then D j p + p i * dD j else p j * dD j) (p i) := by
    have := HasDerivAt.fun_sum (u := univ) (fun j _ => hasDerivAt_revenue_update (hD j))
    simpa using this
  have hcost : HasDerivAt (fun t => ∑ j, Cs j (D j (Function.update p i t)))
      (∑ j, MC j * dD j) (p i) := by
    have := HasDerivAt.fun_sum (u := univ) (fun j _ =>
      (show HasDerivAt (Cs j) (MC j) (D j (Function.update p i (p i))) by simpa using hC j).comp
        (p i) (hD j))
    simpa using this
  have h0 := hopt.hasDerivAt_eq_zero (hrev.sub hcost)
  have hsplit : (∑ j, if j = i then D j p + p i * dD j else p j * dD j) =
      (D i p + p i * dD i) + ∑ j ∈ univ.erase i, p j * dD j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp [Finset.ne_of_mem_erase hj]
  have hsplit2 : ∑ j, MC j * dD j = MC i * dD i + ∑ j ∈ univ.erase i, MC j * dD j :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  have hsub : ∑ j ∈ univ.erase i, (p j - MC j) * dD j =
      ∑ j ∈ univ.erase i, p j * dD j - ∑ j ∈ univ.erase i, MC j * dD j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit] at h0
  rw [hsplit2] at h0
  rw [hsub]
  linarith

/-- The own elasticity `εᵢᵢ = −(∂Dᵢ/∂pᵢ)(pᵢ/Dᵢ)` and cross elasticity
`εᵢⱼ = −(∂Dⱼ/∂pᵢ)(pᵢ/Dⱼ)` (Tirole, p. 70). -/
noncomputable def crossElasticity (dDji pi Dj : ℝ) : ℝ := -dDji * (pi / Dj)

/-- **Claim** (Tirole, §1.1.2.1, p. 70): "after some algebraic manipulation, equation 1.6
becomes" `(pᵢ − Cᵢ')/pᵢ = 1/εᵢᵢ − ∑_{j≠i} (pⱼ − Cⱼ')Dⱼεᵢⱼ/(Rᵢεᵢᵢ)`, with `Rᵢ = pᵢDᵢ`. -/
theorem claim_1_1_2_1_a {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i) (hDi : 0 < Dv i)
    (hdi : dD i ≠ 0) (hDj : ∀ j, Dv j ≠ 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0) :
    (p i - MC i) / p i = 1 / crossElasticity (dD i) (p i) (Dv i) -
      ∑ j ∈ univ.erase i, (p j - MC j) * Dv j * crossElasticity (dD j) (p i) (Dv j) /
        (p i * Dv i * crossElasticity (dD i) (p i) (Dv i)) := by
  unfold crossElasticity
  have hterm : ∀ j ∈ univ.erase i, (p j - MC j) * Dv j * (-dD j * (p i / Dv j)) /
      (p i * Dv i * (-dD i * (p i / Dv i))) = (p j - MC j) * dD j / (p i * dD i) := by
    intro j _
    have := hDj j
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hpi : p i ≠ 0 := hp.ne'
  have hD : Dv i ≠ 0 := hDi.ne'
  have h1 : 1 / (-dD i * (p i / Dv i)) = -Dv i / (p i * dD i) := by field_simp
  have h2 : (p i - MC i) / p i = (p i - MC i) * dD i / (p i * dD i) := by field_simp
  rw [h1, h2, div_sub_div_same]
  congr 1
  linarith

/-- The first-order condition with separable costs, rearranged:
`Lᵢ = 1/εᵢᵢ + (−∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ)/(pᵢ∂Dᵢ/∂pᵢ)`. -/
theorem lerner_sub_inverse_elasticity {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i)
    (hDi : 0 < Dv i) (hdi : dD i ≠ 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0) :
    (p i - MC i) / p i = 1 / crossElasticity (dD i) (p i) (Dv i) +
      (-∑ j ∈ univ.erase i, (p j - MC j) * dD j) / (p i * dD i) := by
  unfold crossElasticity
  have hpi : p i ≠ 0 := hp.ne'
  have hD : Dv i ≠ 0 := hDi.ne'
  have h1 : 1 / (-dD i * (p i / Dv i)) = -Dv i / (p i * dD i) := by field_simp
  have h2 : (p i - MC i) / p i = (p i - MC i) * dD i / (p i * dD i) := by field_simp
  rw [h1, h2, ← add_div]
  congr 1
  linarith

/-- **Claim** (Tirole, §1.1.2.1, p. 70), the sign of the bias. Under the first-order condition,
`Lᵢ − 1/εᵢᵢ = −∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ / (pᵢ ∂Dᵢ/∂pᵢ)`; with `∂Dᵢ/∂pᵢ < 0`, it has the sign
of `∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ`. Substitutes (`∂Dⱼ/∂pᵢ > 0`) with nonnegative margins on the other
goods, one of them positive, give a Lerner index above the inverse own elasticity. -/
theorem claim_1_1_2_1_b {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i) (hDi : 0 < Dv i)
    (hdi : dD i < 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0)
    (hsub : ∀ j ∈ univ.erase i, 0 < dD j) (hmarg : ∀ j ∈ univ.erase i, MC j ≤ p j)
    (hone : ∃ j ∈ univ.erase i, MC j < p j) :
    1 / crossElasticity (dD i) (p i) (Dv i) < (p i - MC i) / p i := by
  have hS : 0 < ∑ j ∈ univ.erase i, (p j - MC j) * dD j := by
    obtain ⟨k, hk, hlt⟩ := hone
    apply Finset.sum_pos' (fun j hj => mul_nonneg (sub_nonneg.2 (hmarg j hj)) (hsub j hj).le)
    exact ⟨k, hk, mul_pos (sub_pos.2 hlt) (hsub k hk)⟩
  rw [lerner_sub_inverse_elasticity hp hDi hdi.ne hfoc]
  have : 0 < (-∑ j ∈ univ.erase i, (p j - MC j) * dD j) / (p i * dD i) :=
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hp hdi)
  linarith

/-- **Claim** (Tirole, §1.1.2.1, p. 70), complements. With `∂Dⱼ/∂pᵢ < 0` for `j ≠ i` and
nonnegative margins on the other goods, one positive, the inverse own elasticity exceeds the
Lerner index. -/
theorem claim_1_1_2_1_c {Dv dD MC p : ι → ℝ} {i : ι} (hp : 0 < p i) (hDi : 0 < Dv i)
    (hdi : dD i < 0)
    (hfoc : Dv i + (p i - MC i) * dD i + ∑ j ∈ univ.erase i, (p j - MC j) * dD j = 0)
    (hcomp : ∀ j ∈ univ.erase i, dD j < 0) (hmarg : ∀ j ∈ univ.erase i, MC j ≤ p j)
    (hone : ∃ j ∈ univ.erase i, MC j < p j) :
    (p i - MC i) / p i < 1 / crossElasticity (dD i) (p i) (Dv i) := by
  have hS : ∑ j ∈ univ.erase i, (p j - MC j) * dD j < 0 := by
    obtain ⟨k, hk, hlt⟩ := hone
    have := Finset.sum_pos' (s := univ.erase i) (f := fun j => (p j - MC j) * -dD j)
      (fun j hj => mul_nonneg (sub_nonneg.2 (hmarg j hj)) (by linarith [hcomp j hj]))
      ⟨k, hk, mul_pos (sub_pos.2 hlt) (by linarith [hcomp k hk])⟩
    simp only [mul_neg, Finset.sum_neg_distrib] at this
    linarith
  rw [lerner_sub_inverse_elasticity hp hDi hdi.ne hfoc]
  have : (-∑ j ∈ univ.erase i, (p j - MC j) * dD j) / (p i * dD i) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hp hdi)
  linarith

/-- An instance of the substitutes hypotheses: two goods, `pᵢ = 1`, demands `1/2`, slopes
`∂D₀/∂p₀ = −1`, `∂D₁/∂p₀ = 1/2`, marginal costs `0` and `1/2`; the first-order condition holds
and the Lerner index `1` exceeds `1/ε₀₀ = 1/2`. -/
theorem claim_1_1_2_1_b_instance :
    (1 / 2 : ℝ) + (1 - 0) * (-1) + ∑ j ∈ (univ : Finset (Fin 2)).erase 0,
      ((fun _ => (1 : ℝ)) j - (![0, 1 / 2] : Fin 2 → ℝ) j) * (![-1, 1] : Fin 2 → ℝ) j = 0 ∧
    1 / crossElasticity (-1) 1 (1 / 2) < (1 - 0) / 1 := by
  refine ⟨?_, ?_⟩
  · rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide]
    simp
    norm_num
  · unfold crossElasticity; norm_num

/-! ### Exercise 1.5 -/

/-- **Exercise 1.5** (Tirole, p. 71; Answers, p. 89). Nuts and bolts are perfect complements:
`Dᵢ(p₁, p₂) = D(p₁ + p₂)`. Then (1.6) for either good reduces to the monopoly-pricing formula
of a single composite market with price `P = p₁ + p₂` and cost `C̃(q) = C(q, q)`:
`D(P) + P D'(P) = (∂C/∂q₁ + ∂C/∂q₂) D'(P)`; the profit is the composite profit. -/
theorem exercise_1_5 {D : ℝ → ℝ} {C : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ} {i : Fin 2} {D' : ℝ}
    {C' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hopt : IsLocalMax (fun t => multiProfit (fun _ x => D (x 0 + x 1)) C
      (Function.update p i t)) (p i))
    (hD : HasDerivAt D D' (p 0 + p 1)) (hC : HasFDerivAt C C' (fun _ => D (p 0 + p 1))) :
    D (p 0 + p 1) + (p 0 + p 1) * D' =
        (C' (Pi.single 0 1) + C' (Pi.single 1 1)) * D' ∧
      ∀ x : Fin 2 → ℝ, multiProfit (fun _ y => D (y 0 + y 1)) C x =
        priceProfit D (fun q => C (fun _ => q)) (x 0 + x 1) := by
  refine ⟨?_, fun x => ?_⟩
  · have hDj : ∀ j : Fin 2, HasDerivAt (fun t => (fun _ x => D (x 0 + x 1)) j
        (Function.update p i t)) D' (p i) := by
      intro j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have h := hD.comp_add_const (p 0) (p 1)
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
        simp
      · have h := hD.comp_const_add (p 0) (p 1)
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
        simp
    have h := eq_1_6 hopt hDj hC
    rw [Fin.sum_univ_two] at h
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide] at h
      simp at h
      linarith
    · rw [show (univ : Finset (Fin 2)).erase 1 = {0} by decide] at h
      simp at h
      linarith
  · unfold multiProfit priceProfit
    rw [Fin.sum_univ_two]
    ring

/-! ### Intertemporal pricing and goodwill (application, p. 71) -/

/-- The two-period goodwill profit `p₁D₁(p₁) − C₁(D₁(p₁)) + δ(p₂D₂(p₂, p₁) − C₂(D₂(p₂, p₁)))`
(Tirole, p. 71). -/
def goodwillProfit (D₁ C₁ C₂ : ℝ → ℝ) (D₂ : ℝ → ℝ → ℝ) (δ p₁ p₂ : ℝ) : ℝ :=
  p₁ * D₁ p₁ - C₁ (D₁ p₁) + δ * (p₂ * D₂ p₂ p₁ - C₂ (D₂ p₂ p₁))

/-- **Claim** (Tirole, p. 71). At an optimum `(p₁, p₂)` the monopolist charges, in the second
period, the monopoly price conditional on the goodwill accumulated in the first: the
second-period Lerner index equals the inverse of the second-period elasticity. -/
theorem claim_1_1_2_1_d {D₁ C₁ C₂ : ℝ → ℝ} {D₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₂ c₂ : ℝ} (hδ : 0 < δ)
    (hp₂ : 0 < p₂)
    (hopt : ∀ x y, 0 < x → 0 < y → goodwillProfit D₁ C₁ C₂ D₂ δ x y ≤
      goodwillProfit D₁ C₁ C₂ D₂ δ p₁ p₂) (hp₁ : 0 < p₁)
    (hD : HasDerivAt (fun x => D₂ x p₁) d₂ p₂) (hC : HasDerivAt C₂ c₂ (D₂ p₂ p₁))
    (hd : d₂ < 0) (hpos : 0 < D₂ p₂ p₁) :
    (p₂ - c₂) / p₂ = 1 / elasticity d₂ (D₂ p₂ p₁) p₂ := by
  have hm : IsMonopolyPrice (fun x => D₂ x p₁) C₂ p₂ := by
    refine ⟨hp₂, fun y hy => ?_⟩
    have := hopt p₁ y hp₁ hy
    unfold goodwillProfit at this
    unfold priceProfit
    have h2 : δ * (y * D₂ y p₁ - C₂ (D₂ y p₁)) ≤ δ * (p₂ * D₂ p₂ p₁ - C₂ (D₂ p₂ p₁)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hδ
  exact eq_1_1 hm hD hC hd hpos

/-- **Claim** (Tirole, p. 71). In the first period the goodwill monopolist charges less than the
static monopoly price. Precisely: at an interior optimum with second-period margin
`p₂ > C₂'` and goodwill `∂D₂/∂p₁ < 0`, the derivative `S'(p₁)` of the static profit
`S = p₁D₁ − C₁(D₁)` is positive; so if `S'` is strictly decreasing (static profit strictly
concave), `p₁` is below any static monopoly price `p₁ˢ` (with `S'(p₁ˢ) = 0`). -/
theorem claim_1_1_2_1_e {D₁ C₁ C₂ : ℝ → ℝ} {D₂ : ℝ → ℝ → ℝ} {δ p₁ p₂ d₁ c₁ e₂ c₂ : ℝ}
    {S' : ℝ → ℝ} {ps : ℝ} (hδ : 0 < δ) (hp₁ : 0 < p₁)
    (hopt : ∀ x, 0 < x → goodwillProfit D₁ C₁ C₂ D₂ δ x p₂ ≤
      goodwillProfit D₁ C₁ C₂ D₂ δ p₁ p₂)
    (hD₁ : HasDerivAt D₁ d₁ p₁) (hC₁ : HasDerivAt C₁ c₁ (D₁ p₁))
    (hD₂ : HasDerivAt (fun x => D₂ p₂ x) e₂ p₁) (hC₂ : HasDerivAt C₂ c₂ (D₂ p₂ p₁))
    (hgood : e₂ < 0) (hmarg : c₂ < p₂)
    (hS : ∀ x, HasDerivAt (priceProfit D₁ C₁) (S' x) x) (hS' : StrictAnti S')
    (hps : S' ps = 0) :
    0 < S' p₁ ∧ p₁ < ps := by
  have hd1 : HasDerivAt (priceProfit D₁ C₁) (D₁ p₁ + p₁ * d₁ - c₁ * d₁) p₁ :=
    hasDerivAt_priceProfit hD₁ hC₁
  have hsec : HasDerivAt (fun x => p₂ * D₂ p₂ x - C₂ (D₂ p₂ x)) (p₂ * e₂ - c₂ * e₂) p₁ :=
    (hD₂.const_mul p₂).sub (hC₂.comp p₁ hD₂)
  have htot : HasDerivAt (fun x => goodwillProfit D₁ C₁ C₂ D₂ δ x p₂)
      ((D₁ p₁ + p₁ * d₁ - c₁ * d₁) + δ * (p₂ * e₂ - c₂ * e₂)) p₁ := by
    have := hd1.add (hsec.const_mul δ)
    unfold goodwillProfit
    exact this
  have hmax : IsLocalMax (fun x => goodwillProfit D₁ C₁ C₂ D₂ δ x p₂) p₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hp₁) (fun x hx => hopt x hx)
  have h0 := hmax.hasDerivAt_eq_zero htot
  have hSp : S' p₁ = D₁ p₁ + p₁ * d₁ - c₁ * d₁ := (hS p₁).unique hd1
  have hpos : 0 < S' p₁ := by
    rw [hSp]
    have : δ * ((p₂ - c₂) * e₂) < 0 :=
      mul_neg_of_pos_of_neg hδ (mul_neg_of_pos_of_neg (by linarith) hgood)
    nlinarith
  refine ⟨hpos, ?_⟩
  by_contra hle
  push Not at hle
  have := hS'.antitone hle
  linarith

end TIO.Monopoly
