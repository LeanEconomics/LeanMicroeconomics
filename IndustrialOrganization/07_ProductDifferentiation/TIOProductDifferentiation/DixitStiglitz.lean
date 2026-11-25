/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import TIOProductSelection.ProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# A symmetric model of monopolistic competition (Dixit–Stiglitz)

Tirole, *The Theory of Industrial Organization*, §7.5.2, pp. 298-299. (Printed p. 300, the end
of §7.5.2, is not in the source copy; everything on it is OPEN.)

A representative consumer has utility `U(q₀, (Σᵢ qᵢ^ρ)^{1/ρ})` (the CES index is Chapter 2's
`TIO.ProductSelection.cesIndex`), budget `q₀ + Σ pᵢqᵢ ≤ I`; each potential producer has fixed
cost `f` and marginal cost `c`. `U : ℝ × ℝ → ℝ` is differentiable at the relevant point with
derivative `L`; its partial derivatives are `U₁ = L(1, 0)`, `U₂ = L(0, 1)`.

* `ds_concave_rho_le_one`: concavity of `U` requires `ρ ≤ 1` (via Chapter 2's
  `claim_2_1_4_a`).
* `eq_7_18`: at an interior optimum of `U(I − Σ pⱼqⱼ, (Σ qⱼ^ρ)^{1/ρ})`,
  `U₁pᵢ = U₂(Σ qⱼ^ρ)^{1/ρ−1}qᵢ^{ρ−1}`.
* `claim_7_5_h`: holding `U₁, U₂, Σ qⱼ^ρ` fixed (the large-`n` approximation), (7.18) is the
  demand `qᵢ = k pᵢ^{−1/(1−ρ)}`; `claim_7_5_h_elasticity`: its elasticity is `1/(1 − ρ)`.
* `eq_7_19`: for `0 < ρ < 1`, `p = c/ρ` maximises `(p − c)k p^{−1/(1−ρ)}` over all `p > 0`
  (Chapter 1's `IsMonopolyPrice`) and is the only maximiser; `claim_7_5_i`: the Lerner rule
  `p(1 − 1/ε) = c`; `claim_7_5_i_substitutability`: the price falls with `ρ`.
* `eq_7_20` (zero profit: `qᶜ = ρf/(c(1 − ρ))`), `eq_7_21` (from (7.18) at the symmetric
  free-entry point: `cU₁ = n^{1/ρ−1}ρU₂` at `(I − ncq/ρ, n^{1/ρ}q)`).
* `claim_7_5_k`: the first-best first-order conditions in `q` and `n`;
  `claim_7_5_k_quantity`: they give `q* = ρf/(c(1 − ρ)) = qᶜ`.
* `claim_7_5_l` (definition of the rate of appropriability `μ(q) = pq/S(q) = S'(q)q/S(q)`)
  and `footnote_7_40` (`μ ≡ ρ` for `S(q) = q^ρ`, so `μ' = 0`, and `qᶜ = q*`).

Departures (docs/corrections.md): the "large `n`" approximation is formalised as holding
`U₁, U₂, Σ qⱼ^ρ` fixed; `U` is defined on all of `ℝ × ℝ` and the consumer's optimum is taken
over positive bundles after substituting the budget; `n` is a positive real in the planner's
problem. In the scan, the signs in the Lerner rule and in (7.20) are hidden by the binding
line; the minus sign (the only one consistent with (7.19)) is used.
-/

namespace TIO.ProductDifferentiation

open TIO.ProductSelection TIO.Monopoly

/-- A linear functional on `ℝ × ℝ` in terms of the two partial derivatives. -/
theorem ds_L_apply (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-! ### The model (p. 298) -/

/-- **Claim** (Tirole, §7.5.2, p. 298). "We assume `U` to be concave, which, in particular,
requires that `ρ ≤ 1`": with at least two differentiated goods and `U` strictly increasing in
its second argument, if `q ↦ U(q₀, (Σ qᵢ^ρ)^{1/ρ})` is concave on the nonnegative orthant then
`ρ ≤ 1` (Chapter 2's `claim_2_1_4_a`). -/
theorem ds_concave_rho_le_one {n : ℕ} {ρ : ℝ} {a b : Fin n} (hab : a ≠ b) (U : ℝ × ℝ → ℝ)
    (hU : ∀ q₀, StrictMono (fun Q => U (q₀, Q))) (q₀ : ℝ)
    (hconc : ConcaveOn ℝ {q : Fin n → ℝ | ∀ i, 0 ≤ q i} (fun q => U (q₀, cesIndex ρ q))) :
    ρ ≤ 1 := by
  by_contra h
  push Not at h
  exact claim_2_1_4_a h hab (fun x Q => U (x, Q)) hU q₀ hconc.quasiconcaveOn

/-- The consumer's utility after substituting the budget constraint:
`U(I − Σ pⱼqⱼ, (Σ qⱼ^ρ)^{1/ρ})` (Tirole, §7.5.2, p. 298). -/
noncomputable def dsUtility {n : ℕ} (U : ℝ × ℝ → ℝ) (I ρ : ℝ) (p q : Fin n → ℝ) : ℝ :=
  U (I - ∑ j, p j * q j, cesIndex ρ q)

/-! ### The consumer's first-order condition (p. 298) -/

/-- **Equation (7.18)** (Tirole, §7.5.2, p. 298). If the bundle `q ≫ 0` maximises
`U(I − Σ pⱼqⱼ, (Σ qⱼ^ρ)^{1/ρ})` over positive bundles (`ρ ≠ 0`) and `U` is differentiable there,
then `U₁pᵢ = U₂(Σⱼ qⱼ^ρ)^{1/ρ−1}qᵢ^{ρ−1}` for every good `i`. -/
theorem eq_7_18 {n : ℕ} {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {I ρ : ℝ} {p q : Fin n → ℝ}
    (hρ : ρ ≠ 0) (hq : ∀ j, 0 < q j)
    (hmax : ∀ q' : Fin n → ℝ, (∀ j, 0 < q' j) → dsUtility U I ρ p q' ≤ dsUtility U I ρ p q)
    (hU : HasFDerivAt U L (I - ∑ j, p j * q j, cesIndex ρ q)) (i : Fin n) :
    L (1, 0) * p i = L (0, 1) * (∑ j, q j ^ ρ) ^ (1 / ρ - 1) * q i ^ (ρ - 1) := by
  classical
  set R := ∑ j ∈ Finset.univ \ {i}, q j ^ ρ with hR
  set M := ∑ j ∈ Finset.univ \ {i}, p j * q j with hM
  have hupd1 : ∀ t : ℝ, ∑ j, (Function.update q i t j) ^ ρ = t ^ ρ + R := by
    intro t
    have : (fun j => (Function.update q i t j) ^ ρ) = Function.update (fun j => q j ^ ρ) i
        (t ^ ρ) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hupd2 : ∀ t : ℝ, ∑ j, p j * Function.update q i t j = p i * t + M := by
    intro t
    have : (fun j => p j * Function.update q i t j) = Function.update (fun j => p j * q j) i
        (p i * t) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hS : ∑ j, q j ^ ρ = q i ^ ρ + R := by
    have := hupd1 (q i); rwa [Function.update_eq_self] at this
  have hPQ : ∑ j, p j * q j = p i * q i + M := by
    have := hupd2 (q i); rwa [Function.update_eq_self] at this
  have hRnn : 0 ≤ R := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hq j).le _
  have hqi := hq i
  have hpos : 0 < q i ^ ρ + R := by have := Real.rpow_pos_of_pos hqi ρ; linarith
  -- the utility along the `i`-th coordinate
  set γ : ℝ → ℝ × ℝ := fun t => (I - (p i * t + M), (t ^ ρ + R) ^ (1 / ρ)) with hγ
  have hg : ∀ t, dsUtility U I ρ p (Function.update q i t) = U (γ t) := by
    intro t
    simp only [dsUtility, cesIndex, hγ, hupd1, hupd2]
  have hγq : γ (q i) = (I - ∑ j, p j * q j, cesIndex ρ q) := by
    simp only [hγ, cesIndex, hS, hPQ]
  have hd1 : HasDerivAt (fun t => I - (p i * t + M)) (-p i) (q i) := by
    have := ((hasDerivAt_id (q i)).const_mul (p i)).add_const M |>.const_sub I
    simpa using this
  have hd2 : HasDerivAt (fun t => (t ^ ρ + R) ^ (1 / ρ))
      (ρ * q i ^ (ρ - 1) * (1 / ρ) * (q i ^ ρ + R) ^ (1 / ρ - 1)) (q i) :=
    ((Real.hasDerivAt_rpow_const (Or.inl hqi.ne')).add_const R).rpow_const (Or.inl hpos.ne')
  have hdγ := hd1.prodMk hd2
  rw [← hγq] at hU
  have hcomp := hU.comp_hasDerivAt (q i) hdγ
  have hmaxloc : IsLocalMax (fun t => U (γ t)) (q i) := by
    filter_upwards [Ioi_mem_nhds hqi] with t ht
    rw [← hg, ← hg, Function.update_eq_self]
    apply hmax
    intro j
    by_cases h : j = i
    · subst h; simpa using ht
    · rw [Function.update_of_ne h]; exact hq j
  have h0 := hmaxloc.hasDerivAt_eq_zero hcomp
  rw [ds_L_apply] at h0
  rw [hS]
  have : ρ * q i ^ (ρ - 1) * (1 / ρ) = q i ^ (ρ - 1) := by field_simp
  rw [this] at h0
  linarith

/-! ### The large-`n` demand (p. 299) -/

/-- **Claim** (Tirole, §7.5.2, p. 299). Holding `U₁ > 0`, `U₂ > 0` and `S = Σⱼ qⱼ^ρ > 0`
fixed (for `n` large a change of `qᵢ` has little effect on them), the first-order condition
(7.18) for good `i` (`ρ < 1`) is equivalent to the constant-elasticity demand
`qᵢ = k pᵢ^{−1/(1−ρ)}` with `k = (U₂S^{1/ρ−1}/U₁)^{1/(1−ρ)} > 0`. -/
theorem claim_7_5_h {U₁ U₂ S ρ p q : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hS : 0 < S)
    (hρ : ρ < 1) (hp : 0 < p) (hq : 0 < q) :
    (U₁ * p = U₂ * S ^ (1 / ρ - 1) * q ^ (ρ - 1) ↔
      q = (U₂ * S ^ (1 / ρ - 1) / U₁) ^ (1 / (1 - ρ)) * p ^ (-(1 / (1 - ρ)))) ∧
    0 < (U₂ * S ^ (1 / ρ - 1) / U₁) ^ (1 / (1 - ρ)) := by
  set K := U₂ * S ^ (1 / ρ - 1) with hK
  have hKpos : 0 < K := mul_pos hU₂ (Real.rpow_pos_of_pos hS _)
  set k := (K / U₁) ^ (1 / (1 - ρ)) with hk
  have hkpos : 0 < k := Real.rpow_pos_of_pos (div_pos hKpos hU₁) _
  have hne : ρ - 1 ≠ 0 := by linarith
  have h1ρ : (1 : ℝ) - ρ ≠ 0 := by linarith
  -- the candidate demand satisfies `K q^{ρ−1} = U₁ p`
  have hcand : K * (k * p ^ (-(1 / (1 - ρ)))) ^ (ρ - 1) = U₁ * p := by
    rw [Real.mul_rpow hkpos.le (Real.rpow_nonneg hp.le _), hk, ← Real.rpow_mul
      (div_pos hKpos hU₁).le, ← Real.rpow_mul hp.le]
    have e1 : 1 / (1 - ρ) * (ρ - 1) = -1 := by field_simp; ring
    have e2 : -(1 / (1 - ρ)) * (ρ - 1) = 1 := by field_simp; ring
    rw [e1, e2, Real.rpow_neg_one, Real.rpow_one]
    field_simp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hkpos⟩
  · have hc := Real.rpow_pos_of_pos (mul_pos hkpos (Real.rpow_pos_of_pos hp
      (-(1 / (1 - ρ))))) (ρ - 1)
    have heq : q ^ (ρ - 1) = (k * p ^ (-(1 / (1 - ρ)))) ^ (ρ - 1) := by
      have : K * q ^ (ρ - 1) = K * (k * p ^ (-(1 / (1 - ρ)))) ^ (ρ - 1) := by
        rw [hcand]; linarith
      exact mul_left_cancel₀ hKpos.ne' this
    have := congrArg (fun x => x ^ (ρ - 1)⁻¹) heq
    rwa [Real.rpow_rpow_inv hq.le hne, Real.rpow_rpow_inv
      (mul_pos hkpos (Real.rpow_pos_of_pos hp _)).le hne] at this
  · rw [h, ← hcand]

/-- **Claim** (Tirole, §7.5.2, p. 299). The demand `q = k p^{−1/(1−ρ)}` (`k > 0`, `p > 0`)
has elasticity `εᵢ = −(∂qᵢ/∂pᵢ)/(qᵢ/pᵢ) = 1/(1 − ρ)` (Chapter 1's `elasticity`). -/
theorem claim_7_5_h_elasticity {k ρ p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    HasDerivAt (fun x => k * x ^ (-(1 / (1 - ρ))))
        (k * (-(1 / (1 - ρ)) * p ^ (-(1 / (1 - ρ)) - 1))) p ∧
      elasticity (k * (-(1 / (1 - ρ)) * p ^ (-(1 / (1 - ρ)) - 1)))
        (k * p ^ (-(1 / (1 - ρ)))) p = 1 / (1 - ρ) :=
  ⟨hasDerivAt_constElast hp, elasticity_constElast hk hp⟩

/-! ### Pricing and free entry (p. 299) -/

/-- **Equation (7.19)** (Tirole, §7.5.2, p. 299). For `0 < ρ < 1`, `c > 0`, `k > 0`, the
entrant's price `p = c/ρ` maximises `(p − c)k p^{−1/(1−ρ)}` over all `p > 0` (the fixed cost
`f` does not affect the maximiser), and it is the only maximiser. -/
theorem eq_7_19 {k c ρ : ℝ} (hk : 0 < k) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsMonopolyPrice (fun x => k * x ^ (-(1 / (1 - ρ)))) (fun q => c * q) (c / ρ) ∧
      ∀ pm, IsMonopolyPrice (fun x => k * x ^ (-(1 / (1 - ρ)))) (fun q => c * q) pm →
        pm = c / ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  set e := 1 / (1 - ρ) with he
  have hepos : 0 < e := by positivity
  refine ⟨⟨div_pos hc hρ0, fun p hp => ?_⟩, fun pm hm => ?_⟩
  · set P := c / ρ with hP
    have hPpos : 0 < P := div_pos hc hρ0
    simp only [priceProfit]
    set t := p / P with ht
    have htpos : 0 < t := div_pos hp hPpos
    have hpt : p = t * P := by rw [ht]; field_simp
    have hpow : p ^ (-e) = (t ^ e)⁻¹ * P ^ (-e) := by
      rw [hpt, Real.mul_rpow htpos.le hPpos.le, Real.rpow_neg htpos.le]
    have hte : 0 < t ^ e := Real.rpow_pos_of_pos htpos e
    have hbern : 1 + e * (t - 1) ≤ t ^ e := by
      have := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ t - 1)
        (by rw [he, le_div_iff₀ h1ρ]; linarith : (1 : ℝ) ≤ e)
      simpa using this
    have hcP : c = ρ * P := by rw [hP]; field_simp
    have key : p - c ≤ (P - c) * t ^ e := by
      have h2 : (P - c) * (1 + e * (t - 1)) = p - c := by
        rw [hpt, hcP, he]; field_simp; ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left hbern (by rw [hcP]; nlinarith)
    have hPe : 0 < P ^ (-e) := Real.rpow_pos_of_pos hPpos _
    rw [hpow]
    have : (p - c) * (t ^ e)⁻¹ ≤ P - c := by
      rw [← div_eq_mul_inv, div_le_iff₀ hte]; exact key
    have hfin : k * ((p - c) * (t ^ e)⁻¹) * P ^ (-e) ≤ k * (P - c) * P ^ (-e) := by
      have := mul_le_mul_of_nonneg_left this hk.le
      exact mul_le_mul_of_nonneg_right this hPe.le
    calc p * (k * ((t ^ e)⁻¹ * P ^ (-e))) - c * (k * ((t ^ e)⁻¹ * P ^ (-e)))
        = k * ((p - c) * (t ^ e)⁻¹) * P ^ (-e) := by ring
      _ ≤ k * (P - c) * P ^ (-e) := hfin
      _ = P * (k * P ^ (-e)) - c * (k * P ^ (-e)) := by ring
  · have hC : HasDerivAt (fun q => c * q) c (k * pm ^ (-e)) := by
      simpa using (hasDerivAt_id (k * pm ^ (-e))).const_mul c
    have h := claim_1_1_1_1_b hk hepos hm hC
    have hp := hm.1
    rw [he, one_div_one_div] at h
    field_simp at h
    rw [eq_div_iff hρ0.ne']
    linarith

/-- **Claim** (Tirole, §7.5.2, p. 299). The Lerner rule `pᵢ(1 − 1/εᵢ) = c` (Chapter 1), with
`εᵢ = 1/(1 − ρ)`, holds at every profit-maximising price of the entrant (`k > 0`, `c > 0`,
`0 < ρ < 1`). -/
theorem claim_7_5_i {k c ρ pm : ℝ} (hk : 0 < k) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hm : IsMonopolyPrice (fun x => k * x ^ (-(1 / (1 - ρ)))) (fun q => c * q) pm) :
    pm * (1 - 1 / (1 / (1 - ρ))) = c := by
  rw [(eq_7_19 hk hc hρ0 hρ1).2 pm hm, one_div_one_div]
  field_simp
  ring

/-- **Claim** (Tirole, §7.5.2, p. 299). "The less substitutable are the differentiated
products, the higher the price": `ρ ↦ c/ρ` is strictly decreasing on `(0, 1)` for `c > 0`. -/
theorem claim_7_5_i_substitutability {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun ρ : ℝ => c / ρ) (Set.Ioo 0 1) :=
  fun _ ha _ _ hab => div_lt_div_of_pos_left hc ha.1 hab

/-- **Equation (7.20)** (Tirole, §7.5.2, p. 299). The zero-profit condition at the symmetric
output `q`, `(c/ρ − c)q = f`, holds iff `q = qᶜ = ρf/(c(1 − ρ))` (`c > 0`, `0 < ρ < 1`). -/
theorem eq_7_20 {c ρ f q : ℝ} (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (c / ρ - c) * q = f ↔ q = ρ * f / (c * (1 - ρ)) := by
  have h1ρ : (1 : ℝ) - ρ ≠ 0 := by linarith
  rw [eq_div_iff (mul_ne_zero hc.ne' h1ρ)]
  constructor <;> intro h
  · rw [← h]; field_simp
  · field_simp; linarith

/-- The symmetric configuration: all `n` goods at output `q` and price `c/ρ` give the
arguments `(I − ncq/ρ, n^{1/ρ}q)` of `U` and `Σⱼ qⱼ^ρ = nq^ρ` (Tirole, p. 299). -/
theorem ds_symmetric_point {n : ℕ} {I c ρ q : ℝ} (hρ : ρ ≠ 0) (hq : 0 < q) :
    (I - ∑ _j : Fin n, c / ρ * q, cesIndex ρ (fun _ : Fin n => q)) =
        (I - n * c * q / ρ, (n : ℝ) ^ (1 / ρ) * q) ∧
      ∑ _j : Fin n, q ^ ρ = n * q ^ ρ := by
  have hsum : ∑ _j : Fin n, q ^ ρ = n * q ^ ρ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ _j : Fin n, c / ρ * q = n * c * q / ρ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hces : cesIndex ρ (fun _ : Fin n => q) = (n : ℝ) ^ (1 / ρ) * q := by
    rw [cesIndex, hsum, Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hq.le _), one_div,
      Real.rpow_rpow_inv hq.le hρ]
  rw [hsum2, hces]
  exact ⟨rfl, hsum⟩

/-- **Equation (7.21)** (Tirole, §7.5.2, p. 299). At the symmetric free-entry configuration
(`n ≥ 1` goods, each at output `q > 0` and price `c/ρ`), if this bundle is the consumer's
optimum and `U` is differentiable at `(I − ncq/ρ, n^{1/ρ}q)`, then (7.18) becomes
`U₁c/ρ = U₂q^{ρ−1}(nq^ρ)^{1/ρ−1}`, i.e. `cU₁ = n^{1/ρ−1}ρU₂` (with `U_h` evaluated at
`(I − ncq/ρ, n^{1/ρ}q)`). -/
theorem eq_7_21 {n : ℕ} (hn : 0 < n) {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {I c ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : 0 < q)
    (hmax : ∀ q' : Fin n → ℝ, (∀ j, 0 < q' j) →
      dsUtility U I ρ (fun _ : Fin n => c / ρ) q' ≤
        dsUtility U I ρ (fun _ : Fin n => c / ρ) (fun _ : Fin n => q))
    (hU : HasFDerivAt U L (I - n * c * q / ρ, (n : ℝ) ^ (1 / ρ) * q)) :
    L (1, 0) * (c / ρ) = L (0, 1) * q ^ (ρ - 1) * (n * q ^ ρ) ^ (1 / ρ - 1) ∧
      c * L (1, 0) = (n : ℝ) ^ (1 / ρ - 1) * ρ * L (0, 1) := by
  obtain ⟨hpt, hsum⟩ := ds_symmetric_point (n := n) (I := I) (c := c) hρ hq
  rw [← hpt] at hU
  have h := eq_7_18 hρ (fun _ => hq) hmax hU ⟨0, hn⟩
  rw [hsum] at h
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsimp : (n * q ^ ρ) ^ (1 / ρ - 1) * q ^ (ρ - 1) = (n : ℝ) ^ (1 / ρ - 1) := by
    rw [Real.mul_rpow hnpos.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
      mul_assoc, ← Real.rpow_add hq]
    have : ρ * (1 / ρ - 1) + (ρ - 1) = 0 := by field_simp; ring
    rw [this, Real.rpow_zero, mul_one]
  refine ⟨by rw [h]; ring, ?_⟩
  have h2 : L (1, 0) * (c / ρ) = L (0, 1) * (n : ℝ) ^ (1 / ρ - 1) := by
    rw [h, ← hsimp]; ring
  have h3 : c * L (1, 0) = ρ * (L (1, 0) * (c / ρ)) := by field_simp
  rw [h3, h2]; ring

/-! ### The first best (p. 299) -/

/-- The planner's objective: marginal-cost pricing, fixed costs `nf` financed by a lump-sum
tax, `n` goods at output `q`: `U(I − nf − ncq, qn^{1/ρ})` (Tirole, §7.5.2, p. 299). -/
noncomputable def dsWelfare (U : ℝ × ℝ → ℝ) (I f c ρ q n : ℝ) : ℝ :=
  U (I - n * f - n * c * q, q * n ^ (1 / ρ))

/-- **Claim** (Tirole, §7.5.2, p. 299), the first best. If `(q*, n*)` (`q* > 0`, `n* > 0`,
`n` treated as a continuous variable) maximises `U(I − nf − ncq, qn^{1/ρ})` and `U` is
differentiable there, the two first-order conditions hold:
`−ncU₁ + n^{1/ρ}U₂ = 0` (in `q`) and `−(f + cq)U₁ + (1/ρ)n^{1/ρ−1}qU₂ = 0` (in `n`). -/
theorem claim_7_5_k {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {I f c ρ q n : ℝ} (hq : 0 < q)
    (hn : 0 < n)
    (hmax : ∀ q' n', 0 < q' → 0 < n' → dsWelfare U I f c ρ q' n' ≤ dsWelfare U I f c ρ q n)
    (hU : HasFDerivAt U L (I - n * f - n * c * q, q * n ^ (1 / ρ))) :
    -(n * c) * L (1, 0) + n ^ (1 / ρ) * L (0, 1) = 0 ∧
      -(f + c * q) * L (1, 0) + 1 / ρ * n ^ (1 / ρ - 1) * q * L (0, 1) = 0 := by
  constructor
  · have hd1 : HasDerivAt (fun t => I - n * f - n * c * t) (-(n * c)) q := by
      simpa using ((hasDerivAt_id q).const_mul (n * c)).const_sub (I - n * f)
    have hd2 : HasDerivAt (fun t => t * n ^ (1 / ρ)) (n ^ (1 / ρ)) q := by
      simpa using (hasDerivAt_id q).mul_const (n ^ (1 / ρ))
    have hcomp := hU.comp_hasDerivAt q (hd1.prodMk hd2)
    have hloc : IsLocalMax (fun t => U (I - n * f - n * c * t, t * n ^ (1 / ρ))) q := by
      filter_upwards [Ioi_mem_nhds hq] with t ht
      exact hmax t n ht hn
    have h0 := hloc.hasDerivAt_eq_zero hcomp
    rw [ds_L_apply] at h0
    exact h0
  · have hd1 : HasDerivAt (fun t => I - t * f - t * c * q) (-(f + c * q)) n := by
      have := ((hasDerivAt_const n I).sub ((hasDerivAt_id' n).mul_const f)).sub
        (((hasDerivAt_id' n).mul_const c).mul_const q)
      convert this using 1
      ring
    have hd2 : HasDerivAt (fun t => q * t ^ (1 / ρ)) (q * (1 / ρ * n ^ (1 / ρ - 1))) n :=
      (Real.hasDerivAt_rpow_const (Or.inl hn.ne')).const_mul q
    have hcomp := hU.comp_hasDerivAt n (hd1.prodMk hd2)
    have hloc : IsLocalMax (fun t => U (I - t * f - t * c * q, q * t ^ (1 / ρ))) n := by
      filter_upwards [Ioi_mem_nhds hn] with t ht
      exact hmax q t hq ht
    have h0 := hloc.hasDerivAt_eq_zero hcomp
    rw [ds_L_apply] at h0
    linarith

/-- **Claim** (Tirole, §7.5.2, p. 299), solving the first best's two equations: if
`U₁ ≠ 0`, `c > 0` and `0 < ρ < 1`, the first-order conditions of `claim_7_5_k` give
`q* = ρf/(c(1 − ρ))`, the free-entry output `qᶜ` of (7.20). -/
theorem claim_7_5_k_quantity {U₁ U₂ f c ρ q n : ℝ} (hn : 0 < n) (hU₁ : U₁ ≠ 0) (hc : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq_foc : -(n * c) * U₁ + n ^ (1 / ρ) * U₂ = 0)
    (hn_foc : -(f + c * q) * U₁ + 1 / ρ * n ^ (1 / ρ - 1) * q * U₂ = 0) :
    q = ρ * f / (c * (1 - ρ)) := by
  rw [Real.rpow_sub_one hn.ne'] at hn_foc
  have h1 : n ^ (1 / ρ) / n * U₂ = c * U₁ := by
    field_simp; linarith
  have h2 : (f + c * q) * U₁ = 1 / ρ * q * (c * U₁) := by
    rw [← h1]; linarith
  have h3 : f + c * q = 1 / ρ * q * c := by
    apply mul_right_cancel₀ hU₁; linarith
  rw [← eq_7_20 hc hρ0 hρ1]
  field_simp at h3 ⊢
  linarith

/-! ### The rate of appropriability (p. 299) -/

/-- Dixit and Stiglitz's rate of appropriability of the surplus by the firm,
`μ(q) = S'(q)q/S(q)` (Tirole, §7.5.2, p. 299). -/
noncomputable def dsAppropriability (S : ℝ → ℝ) (q : ℝ) : ℝ := deriv S q * q / S q

/-- **Claim** (Tirole, §7.5.2, p. 299). The ratio of the firm's revenue `pq` to the gross
surplus `S(q)` generated by the product is `μ(q) = pq/S(q) = S'(q)q/S(q)` when the price
equals the marginal surplus, `p = S'(q)`. (The comparison of `qᶜ` and `q*` according to the
sign of `μ'` is cited from Dixit and Stiglitz and continues on p. 300: OPEN.) -/
theorem claim_7_5_l {S : ℝ → ℝ} {p q : ℝ} (hp : p = deriv S q) :
    p * q / S q = dsAppropriability S q := by
  rw [hp, dsAppropriability]

/-- **Footnote 40** (Tirole, p. 299). For the utility function used above (`S(q) = q^ρ`),
`μ(q) = ρ` for every `q > 0`, so `μ'(q) = 0`; and then `qᶜ = q*`: the first-best output (from
the first-order conditions of `claim_7_5_k`) equals the free-entry output (7.20). -/
theorem footnote_7_40 {ρ : ℝ} :
    (∀ q, 0 < q → dsAppropriability (fun x => x ^ ρ) q = ρ) ∧
    (∀ q, 0 < q → HasDerivAt (dsAppropriability (fun x => x ^ ρ)) 0 q) ∧
    ∀ {U₁ U₂ f c q n : ℝ}, 0 < n → U₁ ≠ 0 → 0 < c → 0 < ρ → ρ < 1 →
      -(n * c) * U₁ + n ^ (1 / ρ) * U₂ = 0 →
      -(f + c * q) * U₁ + 1 / ρ * n ^ (1 / ρ - 1) * q * U₂ = 0 →
      (c / ρ - c) * q = f := by
  have hmu : ∀ q, 0 < q → dsAppropriability (fun x => x ^ ρ) q = ρ := by
    intro q hq
    rw [dsAppropriability, (Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hq.ne')).deriv,
      Real.rpow_sub_one hq.ne']
    have := Real.rpow_pos_of_pos hq ρ
    field_simp
  refine ⟨hmu, fun q hq => ?_, fun hn hU₁ hc hρ0 hρ1 h1 h2 => ?_⟩
  · apply (hasDerivAt_const q ρ).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with x hx
    exact hmu x hx
  · exact (eq_7_20 hc hρ0 hρ1).2 (claim_7_5_k_quantity hn hU₁ hc hρ0 hρ1 h1 h2)

end TIO.ProductDifferentiation
