/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.HomotheticMantel
import Mathlib.Analysis.Convex.Continuous

/-!
# Consumers with a prescribed demand at all strictly positive prices

An auxiliary module for the theorem of Mas-Colell (1977) cited by Chambers and Echenique,
*Revealed Preference Theory*, pp. 132 and 141. In the Sonnenschein-Mantel-Debreu theorem demand is
prescribed only on a compact set of prices. Here it is prescribed at all prices `p ≫ 0`.

Let `g` be a function on `int Δ` that tends to infinity at the boundary, and let `-X(p)` be the
gradient of `g` along the simplex, with `p · X(p) = 1` and `exp (g(p) - g(q)) ≤ q · X(p)`. The dual
utility `U(x) = min_q (q · x) exp (g(q))` is continuous, strictly quasiconcave and strictly
increasing on `ℝⁿ₊₊`, but need not be so on the boundary of `ℝⁿ₊`. We give the consumer the
utility `x ↦ U(x + s)` on `ℝⁿ₊` with some `s ≫ 0`: these preferences are regular on all of `ℝⁿ₊`
(`shiftedDual_regular`). If the demand `(p · Ω) X(p)` for `U` is at least `s`, then the consumer
with endowment `Ω - s` has at `p` the excess demand `(p · Ω) X(p) - Ω` (`shiftedDual_excess`).
-/

namespace CE.CitedResults

open CE.Foundations CE.GeneralEquilibrium MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-- The function `g` on `int Δ` tends to infinity at the boundary. -/
def BlowsUpAtBoundary (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ ε > 0, ∀ q ∈ priceSimplexInt n, (∃ l, q l < ε) → M ≤ g q

/-- The data of a dual consumer: `g` is continuous on `int Δ` and tends to infinity at the
boundary, its gradient along the simplex is `-X`, and `X` supports `exp (-g)`. -/
structure DualConsumer (g : (Fin n → ℝ) → ℝ) (X : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  continuous : ContinuousOn g (priceSimplexInt n)
  blowsUp : BlowsUpAtBoundary g
  hasDeriv : ∀ p ∈ priceSimplexInt n, ∀ v : Fin n → ℝ, ∑ l, v l = 0 →
    HasDerivAt (fun t : ℝ => g (p + t • v)) (-(v ⬝ᵥ X p)) 0
  cost : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ X p = 1
  support : ∀ p ∈ priceSimplexInt n, ∀ q ∈ priceSimplexInt n, Real.exp (g p - g q) ≤ q ⬝ᵥ X p

variable {g : (Fin n → ℝ) → ℝ} {X : (Fin n → ℝ) → Fin n → ℝ}

theorem simplexInt_nonempty (hn : 0 < n) : (priceSimplexInt n).Nonempty :=
  ⟨_, (normalize_simplex hn (p := fun _ => 1) fun _ => one_pos).2⟩

theorem dot_pos_of_pos (hn : 0 < n) {p x : Fin n → ℝ} (hp : StrictlyPositive p)
    (hx : StrictlyPositive x) : 0 < p ⬝ᵥ x :=
  Finset.sum_pos (fun l _ => mul_pos (hp l) (hx l)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- For `x ≫ 0` the minimum in the definition of the dual utility is attained. -/
theorem DualConsumer.attained (hn : 0 < n) (h : DualConsumer g X) {x : Fin n → ℝ}
    (hx : StrictlyPositive x) : ∃ q ∈ priceSimplexInt n,
      dualUtility (priceSimplexInt n) g x = q ⬝ᵥ x * Real.exp (g q) ∧
        ∀ r ∈ priceSimplexInt n, q ⬝ᵥ x * Real.exp (g q) ≤ r ⬝ᵥ x * Real.exp (g r) := by
  obtain ⟨b, hb⟩ := simplexInt_nonempty hn
  obtain ⟨m, hm, hmx⟩ := exists_pos_le_all hx
  obtain ⟨m', hm', hmb⟩ := exists_pos_le_all hb.1
  have hv : 0 < b ⬝ᵥ x * Real.exp (g b) := mul_pos (dot_pos_of_pos hn hb.1 hx) (Real.exp_pos _)
  set v := b ⬝ᵥ x * Real.exp (g b)
  obtain ⟨ε, hε, hbl⟩ := h.blowsUp (Real.log (v / m))
  have hε' : 0 < min ε m' := lt_min hε hm'
  have hQ := simplexAtLeast_isCompact (n := n) hε'
  have hQS : simplexAtLeast n (min ε m') ⊆ priceSimplexInt n := simplexAtLeast_subset hε'
  have hbQ : b ∈ simplexAtLeast n (min ε m') := ⟨fun l => (min_le_right _ _).trans (hmb l), hb.2⟩
  have hc : ContinuousOn (fun q => q ⬝ᵥ x * Real.exp (g q)) (simplexAtLeast n (min ε m')) := by
    refine ContinuousOn.mul (Continuous.continuousOn ?_)
      (Real.continuous_exp.comp_continuousOn (h.continuous.mono hQS))
    unfold dotProduct
    fun_prop
  obtain ⟨q, hq, hmin⟩ := hQ.exists_isMinOn ⟨b, hbQ⟩ hc
  have hall : ∀ r ∈ priceSimplexInt n, q ⬝ᵥ x * Real.exp (g q) ≤ r ⬝ᵥ x * Real.exp (g r) := by
    intro r hr
    by_cases hrQ : r ∈ simplexAtLeast n (min ε m')
    · exact hmin hrQ
    · refine (hmin hbQ).trans ?_
      have h1 : ∃ l, r l < ε := by
        by_contra hcon
        push Not at hcon
        exact hrQ ⟨fun l => (min_le_left _ _).trans (hcon l), hr.2⟩
      have h2 := Real.exp_le_exp.2 (hbl r hr h1)
      rw [Real.exp_log (div_pos hv hm)] at h2
      have h3 : m ≤ r ⬝ᵥ x := by
        calc m = ∑ l, r l * m := by rw [← Finset.sum_mul, hr.2, one_mul]
          _ ≤ r ⬝ᵥ x := Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hmx l) (hr.1 l).le
      calc v = m * (v / m) := by field_simp
        _ ≤ r ⬝ᵥ x * Real.exp (g r) := mul_le_mul h3 h2 (div_pos hv hm).le (hm.le.trans h3)
  refine ⟨q, hQS hq, IsLeast.csInf_eq ⟨⟨q, hQS hq, rfl⟩, ?_⟩, hall⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hall r hr

/-- At a minimizer the bundle is proportional to `X(q)`. -/
theorem DualConsumer.eq_of_minimizer (h : DualConsumer g X) {q Y : Fin n → ℝ}
    (hq : q ∈ priceSimplexInt n)
    (hmin : ∀ r ∈ priceSimplexInt n, q ⬝ᵥ Y * Real.exp (g q) ≤ r ⬝ᵥ Y * Real.exp (g r)) :
    Y = (q ⬝ᵥ Y) • X q := by
  have hdir : ∀ v : Fin n → ℝ, ∑ l, v l = 0 → v ⬝ᵥ Y = (q ⬝ᵥ Y) * (v ⬝ᵥ X q) := by
    intro v hv
    have h1 : HasDerivAt (fun t : ℝ => (q + t • v) ⬝ᵥ Y) (v ⬝ᵥ Y) 0 := by
      have h2 := (hasDerivAt_mul_const (x := (0 : ℝ)) (v ⬝ᵥ Y)).const_add (q ⬝ᵥ Y)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [add_dotProduct, smul_dotProduct]
    have h3 := h1.fun_mul (h.hasDeriv q hq v hv).exp
    have hloc : IsLocalMin (fun t : ℝ => (q + t • v) ⬝ᵥ Y * Real.exp (g (q + t • v))) 0 := by
      have hc : Continuous fun t : ℝ => q + t • v := by fun_prop
      have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), StrictlyPositive (q + t • v) :=
        (isOpen_strictlyPositive.preimage hc).mem_nhds (by
          rw [Set.mem_preimage, zero_smul, add_zero]
          exact hq.1)
      filter_upwards [h4] with t ht
      have h5 := hmin (q + t • v) ⟨ht, by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hv, mul_zero, add_zero, hq.2]⟩
      simpa using h5
    have h6 := hloc.hasDerivAt_eq_zero h3
    simp only [zero_smul, add_zero] at h6
    have h7 : Real.exp (g q) * (v ⬝ᵥ Y - (q ⬝ᵥ Y) * (v ⬝ᵥ X q)) = 0 := by linarith
    have h8 := (mul_eq_zero.1 h7).resolve_left (Real.exp_pos _).ne'
    linarith
  funext j
  have h5 := hdir (Pi.single j 1 - q) (by simp [Finset.sum_sub_distrib, hq.2])
  simp only [sub_dotProduct, single_dotProduct, one_mul, h.cost q hq] at h5
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

theorem DualConsumer.concave (hn : 0 < n) (h : DualConsumer g X) :
    ConcaveOn ℝ {x | StrictlyPositive x} (dualUtility (priceSimplexInt n) g) := by
  have hconv : Convex ℝ {x : Fin n → ℝ | StrictlyPositive x} := by
    have : {x : Fin n → ℝ | StrictlyPositive x} = Set.univ.pi fun _ => Set.Ioi 0 := by
      ext x
      simp [StrictlyPositive]
    rw [this]
    exact convex_pi fun _ _ => convex_Ioi 0
  refine ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨q, hq, he, -⟩ := h.attained hn (hconv hx hy ha hb hab)
  obtain ⟨q₁, -, e₁, h₁⟩ := h.attained hn hx
  obtain ⟨q₂, -, e₂, h₂⟩ := h.attained hn hy
  have h3 := mul_le_mul_of_nonneg_left (h₁ q hq) ha
  have h4 := mul_le_mul_of_nonneg_left (h₂ q hq) hb
  rw [he, e₁, e₂, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  linarith

theorem DualConsumer.strictMono (hn : 0 < n) (h : DualConsumer g X) {x y : Fin n → ℝ}
    (hx : StrictlyPositive x) (hy : StrictlyPositive y) (hxy : x < y) :
    dualUtility (priceSimplexInt n) g x < dualUtility (priceSimplexInt n) g y := by
  obtain ⟨q, hq, he, -⟩ := h.attained hn hy
  obtain ⟨q₁, -, e₁, h₁⟩ := h.attained hn hx
  obtain ⟨hle, k, hk⟩ := Pi.lt_def.1 hxy
  have h4 : q ⬝ᵥ x < q ⬝ᵥ y :=
    Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (hle l) (hq.1 l).le)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hk (hq.1 k)⟩
  rw [he, e₁]
  exact (h₁ q hq).trans_lt (mul_lt_mul_of_pos_right h4 (Real.exp_pos _))

theorem DualConsumer.strictQuasiconcave (hn : 0 < n) (h : DualConsumer g X) {x y : Fin n → ℝ}
    (hx : StrictlyPositive x) (hy : StrictlyPositive y) (hxy : x ≠ y) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) :
    min (dualUtility (priceSimplexInt n) g x) (dualUtility (priceSimplexInt n) g y) <
      dualUtility (priceSimplexInt n) g (t • x + (1 - t) • y) := by
  have h1' : 0 < 1 - t := sub_pos.2 h1
  have hw : StrictlyPositive (t • x + (1 - t) • y) := fun l =>
    add_pos (mul_pos h0 (hx l)) (mul_pos h1' (hy l))
  obtain ⟨q, hq, he, -⟩ := h.attained hn hw
  obtain ⟨q₁, -, e₁, h₁⟩ := h.attained hn hx
  obtain ⟨q₂, -, e₂, h₂⟩ := h.attained hn hy
  have a1 := h₁ q hq
  have a2 := h₂ q hq
  rw [← e₁] at a1 h₁
  rw [← e₂] at a2 h₂
  set u := dualUtility (priceSimplexInt n) g x
  set v := dualUtility (priceSimplexInt n) g y
  have hval : dualUtility (priceSimplexInt n) g (t • x + (1 - t) • y) =
      t * (q ⬝ᵥ x * Real.exp (g q)) + (1 - t) * (q ⬝ᵥ y * Real.exp (g q)) := by
    rw [he, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [hval]
  have m1 := min_le_left u v
  have m2 := min_le_right u v
  by_contra hcon
  push Not at hcon
  have b1 := mul_le_mul_of_nonneg_left (m1.trans a1) h0.le
  have b2 := mul_le_mul_of_nonneg_left (m2.trans a2) h1'.le
  have c1 : q ⬝ᵥ x * Real.exp (g q) = min u v := by nlinarith
  have c2 : q ⬝ᵥ y * Real.exp (g q) = min u v := by nlinarith
  have d1 := h.eq_of_minimizer hq (Y := x) fun r hr => by
    rw [c1]
    exact m1.trans (h₁ r hr)
  have d2 := h.eq_of_minimizer hq (Y := y) fun r hr => by
    rw [c2]
    exact m2.trans (h₂ r hr)
  have : q ⬝ᵥ x = q ⬝ᵥ y := mul_right_cancel₀ (Real.exp_pos _).ne' (c1.trans c2.symm)
  exact hxy (d1.trans ((congrArg (· • X q) this).trans d2.symm))

/-- The preference on `ℝⁿ₊` with the utility `x ↦ U(x + s)`. -/
def shiftedDual (g : (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) : Pref n := fun x y =>
  dualUtility (priceSimplexInt n) g ((y : Fin n → ℝ) + s) ≤
    dualUtility (priceSimplexInt n) g ((x : Fin n → ℝ) + s)

/-- For `s ≫ 0` the preference is continuous, strictly convex and strictly monotonic on `ℝⁿ₊`. -/
theorem shiftedDual_regular (hn : 0 < n) (h : DualConsumer g X) {s : Fin n → ℝ}
    (hs : StrictlyPositive s) : RegularPref (shiftedDual g s) := by
  have hpos : ∀ x ∈ nonnegOrthant n, StrictlyPositive (x + s) := fun x hx l =>
    add_pos_of_nonneg_of_pos (hx l) (hs l)
  refine regularPref_of_utility (u := fun x => dualUtility (priceSimplexInt n) g (x + s)) hn ?_
    ⟨convex_Ici 0, fun y hy z hz hyz t h0 h1 => ?_⟩ fun x hx y hy hxy =>
      h.strictMono hn (hpos x hx) (hpos y hy) (add_lt_add_left hxy s)
  · exact ((h.concave hn).continuousOn isOpen_strictlyPositive).comp
      (Continuous.continuousOn (by fun_prop)) hpos
  · have e : t • y + (1 - t) • z + s = t • (y + s) + (1 - t) • (z + s) := by module
    simp only [e]
    exact h.strictQuasiconcave hn (hpos y hy) (hpos z hz) (fun he => hyz (add_right_cancel he))
      h0 h1

/-- **Excess demand of the shifted consumer.** With the endowment `Ω - s ≥ 0` the excess demand at
`p ∈ int Δ` is `(p · Ω) X(p) - Ω`, provided that `(p · Ω) X(p) ≥ s`. -/
theorem shiftedDual_excess (hn : 0 < n) (h : DualConsumer g X) {s Ω : Fin n → ℝ}
    (hs : StrictlyPositive s) (hΩ : Ω - s ∈ nonnegOrthant n) {p : Fin n → ℝ}
    (hp : p ∈ priceSimplexInt n) (hX : ∀ l, s l ≤ (p ⬝ᵥ Ω) * X p l) :
    indivExcess (shiftedDual g s) (Ω - s) p = (p ⬝ᵥ Ω) • X p - Ω := by
  have hR := shiftedDual_regular hn h hs
  set x := (p ⬝ᵥ Ω) • X p - s with hx
  have hx0 : x ∈ nonnegOrthant n := fun l => sub_nonneg.2 (hX l)
  have hxs : x + s = (p ⬝ᵥ Ω) • X p := sub_add_cancel _ _
  have hΩ0 : StrictlyPositive Ω := fun l => (hs l).trans_le (sub_nonneg.1 (hΩ l))
  have hinc := dot_pos_of_pos hn hp.1 hΩ0
  have hmem : x ∈ demandSet (shiftedDual g s) p (p ⬝ᵥ (Ω - s)) := by
    refine ⟨hx0, ?_, fun y hy => ?_⟩
    · rw [hx, dotProduct_sub, dotProduct_sub, dotProduct_smul, h.cost p hp, smul_eq_mul, mul_one]
    · change dualUtility _ g ((y : Fin n → ℝ) + s) ≤ dualUtility _ g (x + s)
      obtain ⟨q₁, -, e₁, h₁⟩ := h.attained hn (x := (y : Fin n → ℝ) + s) fun l =>
        add_pos_of_nonneg_of_pos (y.2 l) (hs l)
      obtain ⟨q, hq, e, -⟩ := h.attained hn (x := x + s) fun l =>
        add_pos_of_nonneg_of_pos (hx0 l) (hs l)
      rw [e₁, e]
      refine (h₁ p hp).trans ?_
      have h2 : p ⬝ᵥ ((y : Fin n → ℝ) + s) ≤ p ⬝ᵥ Ω := by
        rw [dotProduct_sub] at hy
        rw [dotProduct_add]
        linarith
      have h3 := mul_le_mul_of_nonneg_right (h.support p hp q hq) (Real.exp_pos (g q)).le
      rw [← Real.exp_add, sub_add_cancel] at h3
      calc p ⬝ᵥ ((y : Fin n → ℝ) + s) * Real.exp (g p) ≤ p ⬝ᵥ Ω * Real.exp (g p) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ p ⬝ᵥ Ω * (q ⬝ᵥ X p * Real.exp (g q)) := mul_le_mul_of_nonneg_left h3 hinc.le
        _ = q ⬝ᵥ (x + s) * Real.exp (g q) := by
            rw [hxs, dotProduct_smul, smul_eq_mul, mul_assoc]
  obtain ⟨x', hx'⟩ := claim_9_0_demand_well_defined hR.isPreference hR.continuous
    hR.strictlyConvex hp.1 (dot_nonneg_of_nonneg (fun l => (hp.1 l).le) hΩ)
  have : x = x' := by
    rw [hx'] at hmem
    exact hmem
  refine indivExcess_of_eq (hx'.trans ?_)
  rw [← this, hx]
  congr 1
  abel

end CE.CitedResults
