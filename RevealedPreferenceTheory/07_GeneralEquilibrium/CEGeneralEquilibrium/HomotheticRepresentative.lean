/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.HomotheticMantel
import Mathlib.Analysis.MeanInequalities

/-!
# Proportional endowments and the representative consumer

Chambers and Echenique, *Revealed Preference Theory*, chapter references of Chapter 9, p. 141: when
endowments "are exactly proportional (and preferences homothetic) we know that the economy admits a
representative consumer". We prove this (`claim_9_2_representative`) for preferences represented by
nonnegative utilities homogeneous of degree one. Consumer `i` owns `αᵢ ω`, and the representative
consumer owns `ω` and has the utility

`U(x) = sup {∏ᵢ uᵢ(yᵢ) ^ αᵢ : yᵢ ≥ 0, ∑ᵢ yᵢ = x}` (`repUtility`).

`claim_9_2_representative_instance` gives economies that satisfy the hypotheses at all `p ≫ 0`: the
consumers of Remark 9.5 with proportional endowments.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The utility `sup {∏ᵢ uᵢ(yᵢ) ^ αᵢ : yᵢ ≥ 0, ∑ᵢ yᵢ = x}` of the representative consumer. -/
noncomputable def repUtility (u : I → (Fin n → ℝ) → ℝ) (α : I → ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup {r | ∃ y : I → Fin n → ℝ, (∀ i, y i ∈ nonnegOrthant n) ∧ ∑ i, y i = x ∧
    r = ∏ i, u i (y i) ^ α i}

/-- **Proportional endowments give a representative consumer** (Chambers-Echenique, p. 141). Suppose
that the preferences of the consumers are represented by nonnegative utilities homogeneous of degree
one, and that `ωⁱ = αᵢ ω` with `αᵢ > 0`, `∑ᵢ αᵢ = 1`. At every `p ≫ 0` where demand is
single-valued, aggregate demand `ω + Z(p)` is a best bundle, at the income `p · ω`, for the consumer
with the utility `repUtility u α`, which does not depend on `p` or on `ω`. -/
theorem claim_9_2_representative [Nonempty I] {E : Economy I n} {u : I → (Fin n → ℝ) → ℝ}
    (hu : ∀ i, Represents (fun x : nonnegOrthant n => u i x) (E.pref i))
    (hu0 : ∀ i, ∀ x ∈ nonnegOrthant n, 0 ≤ u i x)
    (huh : ∀ i, ∀ x ∈ nonnegOrthant n, ∀ t : ℝ, 0 ≤ t → u i (t • x) = t * u i x)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) (hα1 : ∑ i, α i = 1) {ω : Fin n → ℝ}
    (hω : ω ∈ nonnegOrthant n) (hω0 : ω ≠ 0) (hE : ∀ i, E.endow i = α i • ω) {p : Fin n → ℝ}
    (hp : StrictlyPositive p) (hs : E.SingleValuedAt p) :
    ω + E.excess p ∈
      demandSet (fun x y : nonnegOrthant n => repUtility u α y ≤ repUtility u α x) p (p ⬝ᵥ ω) := by
  classical
  set M := p ⬝ᵥ ω
  have hM : 0 < M := lt_of_le_of_ne (dot_nonneg_of_nonneg (fun l => (hp l).le) hω)
    fun h => hω0 (eq_zero_of_dot_nonpos hp hω h.symm.le)
  have hinc : ∀ i, p ⬝ᵥ E.endow i = α i * M := fun i => by
    rw [hE i, dotProduct_smul, smul_eq_mul]
  set d : I → Fin n → ℝ := fun i => demandFn (E.pref i) p (α i * M) with hd
  have hdm : ∀ i, d i ∈ demandSet (E.pref i) p (α i * M) := fun i => by
    have h1 := hs i
    rw [hinc i] at h1
    rw [demandFn_mem h1]
    exact Set.mem_singleton _
  have hsum : ω + E.excess p = ∑ i, d i := by
    simp only [Economy.excess, indivExcess, hinc, Finset.sum_sub_distrib]
    have : ∑ i, E.endow i = ω := by
      simp only [hE, ← Finset.sum_smul, hα1, one_smul]
    rw [this, add_sub_cancel]
  -- the bound given by the indirect utilities
  have hind : ∀ i, ∀ y ∈ nonnegOrthant n, u i y ≤ p ⬝ᵥ y / (α i * M) * u i (d i) := by
    intro i y hy
    have hiM := mul_pos (hα i) hM
    obtain ⟨hd0, -, hbest⟩ := hdm i
    rcases (dot_nonneg_of_nonneg (fun l => (hp l).le) hy).eq_or_lt with h | h
    · obtain rfl := eq_zero_of_dot_nonpos hp hy h.symm.le
      have h1 := huh i 0 hy 0 le_rfl
      rw [smul_zero, zero_mul] at h1
      rw [h1, dotProduct_zero, zero_div, zero_mul]
    · have ht : 0 < α i * M / p ⬝ᵥ y := div_pos hiM h
      have h1 : (α i * M / p ⬝ᵥ y) • y ∈ nonnegOrthant n := fun l => mul_nonneg ht.le (hy l)
      have h2 := (hu i _ _).1 (hbest ⟨_, h1⟩ (by
        change p ⬝ᵥ ((α i * M / p ⬝ᵥ y) • y) ≤ α i * M
        rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne']))
      change u i ((α i * M / p ⬝ᵥ y) • y) ≤ u i (d i) at h2
      rw [huh i y hy _ ht.le, div_mul_eq_mul_div, div_le_iff₀ h] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hiM]
      linarith
  set V := ∏ i, u i (d i) ^ α i with hV
  have hV0 : 0 ≤ V := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu0 i _ (hdm i).1) _
  have hbound : ∀ y : I → Fin n → ℝ, (∀ i, y i ∈ nonnegOrthant n) → p ⬝ᵥ (∑ i, y i) ≤ M →
      ∏ i, u i (y i) ^ α i ≤ V := by
    intro y hy hyM
    have h0 : ∀ i, 0 ≤ p ⬝ᵥ y i / (α i * M) := fun i =>
      div_nonneg (dot_nonneg_of_nonneg (fun l => (hp l).le) (hy i)) (mul_pos (hα i) hM).le
    have h1 : ∏ i, u i (y i) ^ α i ≤ ∏ i, (p ⬝ᵥ y i / (α i * M) * u i (d i)) ^ α i :=
      Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hu0 i _ (hy i)) _)
        fun i _ => Real.rpow_le_rpow (hu0 i _ (hy i)) (hind i _ (hy i)) (hα i).le
    have h2 : ∏ i, (p ⬝ᵥ y i / (α i * M) * u i (d i)) ^ α i =
        (∏ i, (p ⬝ᵥ y i / (α i * M)) ^ α i) * V := by
      rw [hV, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (h0 i) (hu0 i _ (hdm i).1)
    have h3 := Real.geom_mean_le_arith_mean_weighted Finset.univ α
      (fun i => p ⬝ᵥ y i / (α i * M)) (fun i _ => (hα i).le) hα1 fun i _ => h0 i
    have h4 : ∑ i, α i * (p ⬝ᵥ y i / (α i * M)) = p ⬝ᵥ (∑ i, y i) / M := by
      rw [dotProduct_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hα i).ne'
      field_simp
    have h5 : ∏ i, (p ⬝ᵥ y i / (α i * M)) ^ α i ≤ 1 :=
      h3.trans (h4.le.trans ((div_le_one hM).2 hyM))
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right h5 hV0
      _ = V := one_mul V
  have hdM : p ⬝ᵥ (∑ i, d i) ≤ M := by
    rw [dotProduct_sum]
    calc ∑ i, p ⬝ᵥ d i ≤ ∑ i, α i * M := Finset.sum_le_sum fun i _ => (hdm i).2.1
      _ = M := by rw [← Finset.sum_mul, hα1, one_mul]
  rw [hsum]
  refine ⟨fun l => ?_, hdM, fun y hy => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => (hdm i).1 l
  · have h1 : V ≤ repUtility u α (∑ i, d i) := by
      refine le_csSup ⟨V, ?_⟩ ⟨d, fun i => (hdm i).1, rfl, rfl⟩
      rintro _ ⟨y, hy, hyd, rfl⟩
      exact hbound y hy (hyd ▸ hdM)
    refine le_trans (csSup_le ?_ ?_) h1
    · obtain ⟨i₀⟩ := ‹Nonempty I›
      refine ⟨_, fun i => if i = i₀ then (y : Fin n → ℝ) else 0, fun i => ?_, by simp, rfl⟩
      dsimp only
      split_ifs
      · exact y.2
      · exact fun _ => le_rfl
    · rintro _ ⟨w, hw, hwy, rfl⟩
      exact hbound w hw (by rw [hwy]; exact hy)

/-- The hypotheses of `claim_9_2_representative` on preferences hold for every economy of dual
consumers over normalized prices: `dualUtility` is nonnegative and homogeneous of degree one. -/
theorem claim_9_2_representative_dual {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (hQS : Q ⊆ priceSimplex n) {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q) :
    (∀ x ∈ nonnegOrthant n, 0 ≤ dualUtility Q g x) ∧
      ∀ x ∈ nonnegOrthant n, ∀ t : ℝ, 0 ≤ t →
        dualUtility Q g (t • x) = t * dualUtility Q g x := by
  refine ⟨fun x hx => ?_, fun x _ t ht => dualUtility_smul hQ hne hg ht x⟩
  obtain ⟨-, -, h2⟩ := dualUtility_spec hQ hne hg
  obtain ⟨q, hq, he⟩ := h2 x
  rw [he]
  exact mul_nonneg (dot_nonneg_of_nonneg (hQS hq).1 hx) (Real.exp_pos _).le

/-- **Instances of `claim_9_2_representative`**: the consumers of Remark 9.5 with arbitrary
proportional endowments `αᵢ ω`. Demand is single-valued at every `p ≫ 0`. -/
theorem claim_9_2_representative_instance (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {ω : Fin n → ℝ} (hω : ω ∈ nonnegOrthant n) (hω0 : ω ≠ 0) :
    ∃ (E : Economy (Fin n) n) (u : Fin n → (Fin n → ℝ) → ℝ),
      (∀ i, Represents (fun x : nonnegOrthant n => u i x) (E.pref i)) ∧
        (∀ i, ∀ x ∈ nonnegOrthant n, 0 ≤ u i x) ∧
          (∀ i, ∀ x ∈ nonnegOrthant n, ∀ t : ℝ, 0 ≤ t → u i (t • x) = t * u i x) ∧
            (∀ i, HomotheticRegular (E.pref i)) ∧ (∀ i, E.endow i = α i • ω) ∧
              ∀ p, StrictlyPositive p → E.SingleValuedAt p := by
  obtain ⟨hA, hA1, -⟩ := mantelMatrix_spec n
  have hones : StrictlyPositive (fun _ : Fin n => (1 : ℝ)) := fun _ => one_pos
  have hne : (priceSimplex n).Nonempty :=
    ⟨_, priceSimplexInt_subset (normalize_simplex hn hones).2⟩
  have hg := fun i : Fin n => mantelBase_continuousOn_simplex hA fun l => mantelMatrix n l i
  have hrep := fun i => claim_9_2_representative_dual priceSimplex_isCompact hne le_rfl (hg i)
  refine ⟨⟨fun i x y =>
      dualUtility (priceSimplex n) (mantelBase (mantelMatrix n) fun l => mantelMatrix n l i) y ≤
        dualUtility (priceSimplex n) (mantelBase (mantelMatrix n) fun l => mantelMatrix n l i) x,
      fun i => α i • ω, fun i l => mul_nonneg (hα i).le (hω l)⟩,
    fun i => dualUtility (priceSimplex n) (mantelBase (mantelMatrix n) fun l => mantelMatrix n l i),
    fun i _ _ => Iff.rfl, fun i => (hrep i).1, fun i => (hrep i).2,
    fun i => dualUtility_regular priceSimplex_isCompact hne le_rfl (hg i), fun _ => rfl,
    fun p hp i => ?_⟩
  have hM : 0 < p ⬝ᵥ ω := lt_of_le_of_ne (dot_nonneg_of_nonneg (fun l => (hp l).le) hω)
    fun h => hω0 (eq_zero_of_dot_nonpos hp hω h.symm.le)
  obtain ⟨E, h1, -, h3, h4⟩ := remark_9_5 hn hA hA1 (div_pos (mul_pos (hα i) hM) (hp i))
  obtain ⟨x, hx⟩ := (h4 p hp).1 i
  have h5 : E.pref i = _ := funext fun x => funext fun y => propext (h1 i x y)
  refine ⟨x, ?_⟩
  rw [h3 i, h5, dotProduct_smul, dotProduct_single_one, smul_eq_mul,
    div_mul_cancel₀ _ (hp i).ne'] at hx
  change demandSet _ p (p ⬝ᵥ α i • ω) = {x}
  rw [dotProduct_smul, smul_eq_mul]
  exact hx

end CE.GeneralEquilibrium
