/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.GrossComplements
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gross substitutes

Chambers and Echenique, *Revealed Preference Theory*, Section 4.2.4 (pp. 67-69): gross substitutes
for two goods, the argument of Figure 4.4, and Theorem 4.9 (Chambers, Echenique and Shmaya, 2011),
which the book states without proof.

The proof is our own. At income one, gross substitutes say that the expenditure `s = p₁ d₁(p)` on
good 1 falls in `p₁` and rises in `p₂` (`gross_substitutes_iff_share`). Every function `s` with
values in `[0, 1]` and this property comes from a demand function that satisfies the weak axiom,
hence from a rational one. The condition of the theorem says that the observed expenditures have
the property, and finitely many values with it are interpolated by a smooth function with it
(`gross_smooth_share`).

"Increases" is read as weakly increases, as the book's "weakly decreasing" for complements;
"smooth" is infinitely often differentiable on the strictly positive prices.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand
open scoped ContDiff

/-- **Gross substitutes** (p. 67) for two goods at income one: demand for each good is weakly
increasing in the price of the other good. -/
def GrossSubstitutes (d : (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ p q : Fin 2 → ℝ, (∀ n, 0 < p n) → (∀ n, 0 < q n) → ∀ i j : Fin 2, i ≠ j →
    p i = q i → p j ≤ q j → d p i ≤ d q i

/-- Gross substitutes at one income and at all incomes are the same (p. 67). -/
theorem claim_4_2_4_substitutes_income (d : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    GrossSubstitutes d ↔ ∀ m : ℝ, 0 ≤ m →
      GrossSubstitutes fun p => if m = 0 then 0 else d (m⁻¹ • p) := by
  constructor
  · intro h m hm p q hp hq i j hij h1 h2
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · simp only [hm.ne', ↓reduceIte]
      have hm' := inv_pos.2 hm
      refine h _ _ (fun n => mul_pos hm' (hp n)) (fun n => mul_pos hm' (hq n)) i j hij ?_ ?_
      · simp [h1]
      · exact mul_le_mul_of_nonneg_left h2 hm'.le
  · intro h
    simpa using h 1 zero_le_one

/-- A function of two prices that falls in the first and rises in the second. -/
def ShareMonotone (P : Set (Fin 2 → ℝ)) (s : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p 0 ≤ q 0 → q 1 ≤ p 1 → s q ≤ s p

/-- Gross substitutes in terms of the expenditure on good 1. -/
theorem gross_substitutes_iff_share {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d) :
    GrossSubstitutes d ↔ ShareMonotone {p | ∀ i, 0 < p i} fun p => p 0 * d p 0 := by
  have hb : ∀ p, (∀ i, 0 < p i) → p 0 * d p 0 + p 1 * d p 1 = 1 := by
    intro p hp
    have := (he p hp).2
    rwa [dotProduct, Fin.sum_univ_two] at this
  constructor
  · intro h p hp q hq h0 h1
    have hr : ∀ i, 0 < (![q 0, p 1] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i
      exacts [hq 0, hp 1]
    have e1 : d p 1 ≤ d ![q 0, p 1] 1 := h p _ hp hr 1 0 (by decide) rfl h0
    have e2 : d q 0 ≤ d ![q 0, p 1] 0 := h q _ hq hr 0 1 (by decide) rfl h1
    have e3 := hb _ hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e3
    have e4 := mul_le_mul_of_nonneg_left e1 (hp 1).le
    have e5 := mul_le_mul_of_nonneg_left e2 (hq 0).le
    have e6 := hb p hp
    simp only
    linarith
  · intro h p q hp hq i j hij h1 h2
    have ep := hb p hp
    have eq := hb q hq
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by lia
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h q hq p hp h1.ge h2
      simp only [h1] at this
      exact le_of_mul_le_mul_left this (hq 0)
    · have := h p hp q hq h2 h1.ge
      simp only at this
      rw [h1] at ep
      exact le_of_mul_le_mul_left (by linarith) (hq 1)

/-! ### Necessity: the argument of Figure 4.4 -/

/-- **The argument of Figure 4.4** (Chambers-Echenique, pp. 68-69). Let good 1 be cheaper at `p` and
good 2 at `q`, and let `r = (p₁, q₂)` be the dotted prices. Gross substitutes put the demand at `r`
on the segment with at most `d₁(p)` of good 1 and on the segment with at most `d₂(q)` of good 2;
since it is on the budget line, the segments meet, `1 ≤ p₁ d₁(p) + q₂ d₂(q)`. -/
theorem claim_4_2_4_segments {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d)
    (hs : GrossSubstitutes d) {p q : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h0 : p 0 ≤ q 0) (h1 : q 1 ≤ p 1) :
    d ![p 0, q 1] 0 ≤ d p 0 ∧ d ![p 0, q 1] 1 ≤ d q 1 ∧ 1 ≤ p 0 * d p 0 + q 1 * d q 1 := by
  have hr : ∀ i, 0 < (![p 0, q 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    exacts [hp 0, hq 1]
  have e1 : d ![p 0, q 1] 0 ≤ d p 0 := hs _ p hr hp 0 1 (by decide) rfl h1
  have e2 : d ![p 0, q 1] 1 ≤ d q 1 := hs _ q hr hq 1 0 (by decide) rfl h0
  have e3 := (he _ hr).2
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e3
  have e4 := mul_le_mul_of_nonneg_left e1 (hp 0).le
  have e5 := mul_le_mul_of_nonneg_left e2 (hq 1).le
  exact ⟨e1, e2, by linarith⟩

variable {κ : Type*}

/-- The condition of Theorem 4.9 (p. 69). -/
def GrossSubstitutesCondition (D : Dataset κ (Orthant (Fin 2))) : Prop :=
  ∀ k l, D.p k 0 ≤ D.p l 0 → D.p l 1 ≤ D.p k 1 → D.p l 0 * D.x l 0 ≤ D.p k 0 * D.x k 0

/-- Necessity in Theorem 4.9. Only the budget identity of the demand function is used, not that it
is rational or smooth, and the number of observations is arbitrary. -/
theorem theorem_4_9_necessity (D : Dataset κ (Orthant (Fin 2))) {d : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (he : ExhaustsIncome d) (hs : GrossSubstitutes d) (hd : ∀ k, d (D.p k) = D.x k) :
    GrossSubstitutesCondition D := by
  intro k l h0 h1
  have := (gross_substitutes_iff_share he).1 hs _ (D.price_pos k) _ (D.price_pos l) h0 h1
  simpa only [hd] using this

/-! ### Demand functions from expenditures -/

/-- The demand function with the expenditure `s p` on good 1. -/
noncomputable def shareDemand (s : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![s p / p 0, (1 - s p) / p 1]

/-- The two expenditures. -/
theorem shareDemand_spend (s : (Fin 2 → ℝ) → ℝ) {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    p 0 * shareDemand s p 0 = s p ∧ p 1 * shareDemand s p 1 = 1 - s p := by
  have h0 := (hp 0).ne'
  have h1 := (hp 1).ne'
  constructor <;> simp only [shareDemand, Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp

/-- It spends the income. -/
theorem shareDemand_exhausts {s : (Fin 2 → ℝ) → ℝ} (h0 : ∀ p, 0 ≤ s p) (h1 : ∀ p, s p ≤ 1) :
    ExhaustsIncome (shareDemand s) := by
  intro p hp
  obtain ⟨a, b⟩ := shareDemand_spend s hp
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg (h0 p) (hp 0).le
    · exact div_nonneg (sub_nonneg.2 (h1 p)) (hp 1).le
  · rw [dotProduct, Fin.sum_univ_two, a, b]
    ring

/-- The weak axiom in terms of expenditures: if `σ`, `τ` are the expenditures on good 1 at `p`, `q`
and both bundles are affordable at both prices, then not `p₁ < q₁` and `q₂ < p₂`. -/
theorem gross_share_weak {p₀ p₁ q₀ q₁ x₀ x₁ y₀ y₁ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁)
    (h0 : p₀ < q₀) (h1 : q₁ < p₁) (hx : p₀ * x₀ + p₁ * x₁ = 1) (hy : q₀ * y₀ + q₁ * y₁ = 1)
    (hs : q₀ * y₀ ≤ p₀ * x₀) (a1 : p₀ * y₀ + p₁ * y₁ ≤ 1) (a2 : q₀ * x₀ + q₁ * x₁ ≤ 1)
    (hp0 : 0 < p₀) (hq1 : 0 < q₁) : False := by
  have hq0 : 0 < q₀ := hp0.trans h0
  have b0 : y₀ ≤ x₀ := by
    refine le_of_mul_le_mul_left (hs.trans ?_) hq0
    exact mul_le_mul_of_nonneg_right h0.le hx0
  have b1 : x₁ ≤ y₁ := by
    refine le_of_mul_le_mul_left (a := q₁) ?_ hq1
    have := mul_le_mul_of_nonneg_right h1.le hx1
    linarith
  have c0 := mul_le_mul_of_nonneg_right h0.le (sub_nonneg.2 b0)
  have c1 := mul_le_mul_of_nonneg_right h1.le (sub_nonneg.2 b1)
  -- all inequalities are equalities, so the bundles agree
  have d0 : (q₀ - p₀) * (x₀ - y₀) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 b0))
    linarith
  have d1 : (p₁ - q₁) * (y₁ - x₁) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 b1))
    linarith
  have e0 : x₀ = y₀ := by
    linarith [(mul_eq_zero.1 d0).resolve_left (sub_pos.2 h0).ne']
  have e1 : y₁ = x₁ := by
    linarith [(mul_eq_zero.1 d1).resolve_left (sub_pos.2 h1).ne']
  subst e0 e1
  have f0 : (q₀ - p₀) * x₀ = 0 := by
    refine le_antisymm (by linarith) (mul_nonneg (sub_nonneg.2 h0.le) hx0)
  have f1 : x₀ = 0 := (mul_eq_zero.1 f0).resolve_left (sub_pos.2 h0).ne'
  subst f1
  have g1 : (p₁ - q₁) * y₁ = 0 := by linarith
  have g2 : y₁ = 0 := (mul_eq_zero.1 g1).resolve_left (sub_pos.2 h1).ne'
  subst g2
  linarith

/-- **Gross substitutes alone give rationality**: a demand function of two goods that spends the
income and has gross substitutes is rational. -/
theorem gross_substitutes_rational {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d)
    (hs : GrossSubstitutes d) : RationalDemand d := by
  refine (gross_rational_iff_weakAxiom d).2 ⟨he, ?_⟩
  have hm := (gross_substitutes_iff_share he).1 hs
  have hb : ∀ p, (∀ i, 0 < p i) → p 0 * d p 0 + p 1 * d p 1 = 1 := by
    intro p hp
    have := (he p hp).2
    rwa [dotProduct, Fin.sum_univ_two] at this
  -- the case of comparable prices
  have key : ∀ p q, (∀ i, 0 < p i) → (∀ i, 0 < q i) → p 0 ≤ q 0 → p 1 ≤ q 1 →
      q 0 * d p 0 + q 1 * d p 1 ≤ 1 → d p = d q := by
    intro p q hp hq h0 h1 a2
    have x0 : 0 ≤ d p 0 := (he p hp).1 0
    have x1 : 0 ≤ d p 1 := (he p hp).1 1
    have y0 : 0 ≤ d q 0 := (he q hq).1 0
    have y1 : 0 ≤ d q 1 := (he q hq).1 1
    have ep := hb p hp
    have eq := hb q hq
    have g0 := mul_nonneg (sub_nonneg.2 h0) x0
    have g1 := mul_nonneg (sub_nonneg.2 h1) x1
    have f0 : (q 0 - p 0) * d p 0 = 0 := by linarith
    have f1 : (q 1 - p 1) * d p 1 = 0 := by linarith
    have hout : d p 0 = d q 0 ∧ d p 1 = d q 1 := by
      rcases mul_eq_zero.1 f0 with z0 | z0 <;> rcases mul_eq_zero.1 f1 with z1 | z1
      · have : p = q := by
          funext i
          fin_cases i
          exacts [(sub_eq_zero.1 z0).symm, (sub_eq_zero.1 z1).symm]
        rw [this]
        exact ⟨rfl, rfl⟩
      · -- all is spent on good 1, and `q` has the same price of good 1
        have z0 := sub_eq_zero.1 z0
        have := hm q hq p hp z0.le h1
        simp only at this
        rw [z1] at ep ⊢
        have h2 : q 1 * d q 1 = 0 :=
          le_antisymm (by linarith) (mul_nonneg (hq 1).le y1)
        have h3 := (mul_eq_zero.1 h2).resolve_left (hq 1).ne'
        rw [h3] at eq ⊢
        rw [z0] at eq
        exact ⟨mul_left_cancel₀ (hp 0).ne' (by linarith), rfl⟩
      · have z1 := sub_eq_zero.1 z1
        have := hm p hp q hq h0 z1.le
        simp only at this
        rw [z0] at ep this ⊢
        have h2 : q 0 * d q 0 = 0 :=
          le_antisymm (by linarith) (mul_nonneg (hq 0).le y0)
        have h3 := (mul_eq_zero.1 h2).resolve_left (hq 0).ne'
        rw [h3] at eq ⊢
        rw [z1] at eq
        exact ⟨rfl, mul_left_cancel₀ (hp 1).ne' (by linarith)⟩
      · rw [z0, z1] at ep
        norm_num at ep
    funext i
    fin_cases i
    exacts [hout.1, hout.2]
  intro p q hp hq a1 a2
  rw [dotProduct, Fin.sum_univ_two] at a1 a2
  have x0 : 0 ≤ d p 0 := (he p hp).1 0
  have x1 : 0 ≤ d p 1 := (he p hp).1 1
  have y0 : 0 ≤ d q 0 := (he q hq).1 0
  have y1 : 0 ≤ d q 1 := (he q hq).1 1
  rcases le_or_gt (p 0) (q 0) with h0 | h0 <;> rcases le_or_gt (p 1) (q 1) with h1 | h1
  · exact key p q hp hq h0 h1 a2
  · rcases h0.eq_or_lt with h0' | h0'
    · exact (key q p hq hp h0'.ge h1.le a1).symm
    · exact (gross_share_weak x0 x1 h0' h1 (hb p hp) (hb q hq) (hm p hp q hq h0 h1.le) a1 a2
        (hp 0) (hq 1)).elim
  · rcases h1.eq_or_lt with h1' | h1'
    · exact (key q p hq hp h0.le h1'.ge a1).symm
    · exact (gross_share_weak y0 y1 h0 h1' (hb q hq) (hb p hp) (hm q hq p hp h0.le h1) a2 a1
        (hq 0) (hp 1)).elim
  · exact (key q p hq hp h0.le h1.le a1).symm

/-! ### Smooth interpolation -/

/-- One smooth step: if the price vector `a` is not weakly below `b` in good 1 and weakly above it
in good 2, a smooth function with the monotonicity of expenditures is one at `b`, zero at `a`. -/
theorem gross_smooth_step {a b : Fin 2 → ℝ} (h : ¬ (a 0 ≤ b 0 ∧ b 1 ≤ a 1)) :
    ∃ g : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ShareMonotone Set.univ g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ p, g p ≤ 1) ∧ g b = 1 ∧ g a = 0 := by
  by_cases h0 : a 0 ≤ b 0
  · have h1 : a 1 < b 1 := not_le.1 fun h1 => h ⟨h0, h1⟩
    have h2 : 0 < b 1 - a 1 := sub_pos.2 h1
    refine ⟨fun p => Real.smoothTransition ((p 1 - a 1) / (b 1 - a 1)), ?_, ?_,
      fun p => Real.smoothTransition.nonneg _, fun p => Real.smoothTransition.le_one _, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · intro p _ q _ _ hq
      exact Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) h2.le)
    · exact Real.smoothTransition.one_of_one_le (div_self h2.ne').ge
    · simp
  · have h1 : b 0 < a 0 := not_le.1 h0
    have h2 : 0 < a 0 - b 0 := sub_pos.2 h1
    refine ⟨fun p => Real.smoothTransition ((a 0 - p 0) / (a 0 - b 0)), ?_, ?_,
      fun p => Real.smoothTransition.nonneg _, fun p => Real.smoothTransition.le_one _, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · intro p _ q _ hq _
      exact Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) h2.le)
    · exact Real.smoothTransition.one_of_one_le (div_self h2.ne').ge
    · simp

/-- A smooth step that is one at `b` and zero at finitely many other price vectors. -/
theorem gross_smooth_steps {A : Type*} (P : A → Fin 2 → ℝ) (b : Fin 2 → ℝ) (S : Finset A)
    (h : ∀ a ∈ S, ¬ (P a 0 ≤ b 0 ∧ b 1 ≤ P a 1)) :
    ∃ g : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ShareMonotone Set.univ g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ p, g p ≤ 1) ∧ g b = 1 ∧ ∀ a ∈ S, g (P a) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, contDiff_const, fun _ _ _ _ _ _ => le_rfl, fun _ => zero_le_one,
      fun _ => le_rfl, rfl, by simp⟩
  | insert a S _ ih =>
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := gross_smooth_step (h a (Finset.mem_insert_self a S))
    refine ⟨fun p => f p * g p, f1.mul g1, ?_, fun p => mul_nonneg (f3 p) (g3 p),
      fun p => (mul_le_of_le_one_left (g3 p) (f4 p)).trans (g4 p), by simp [f5, g5], ?_⟩
    · intro p hp q hq h0 h1
      exact mul_le_mul (f2 p hp q hq h0 h1) (g2 p hp q hq h0 h1) (g3 q) (f3 p)
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simp [f6]
      · simp [g6 c hc]

/-- **Smooth monotone interpolation.** Finitely many nonnegative values that fall in the first and
rise in the second price are interpolated by a smooth function with the same property, which stays
between zero and the largest value. The induction adds the values in increasing order: a new
largest value `v` turns `f` into `f + (v - f) g`, where `g` is a smooth step. -/
theorem gross_smooth_share {A : Type*} (P : A → Fin 2 → ℝ) (v : A → ℝ) (S : Finset A)
    (hv : ∀ a ∈ S, 0 ≤ v a)
    (h : ∀ a ∈ S, ∀ b ∈ S, P a 0 ≤ P b 0 → P b 1 ≤ P a 1 → v b ≤ v a) :
    ∃ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ ShareMonotone Set.univ f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ M, 0 ≤ M → (∀ a ∈ S, v a ≤ M) → ∀ p, f p ≤ M) ∧ ∀ a ∈ S, f (P a) = v a := by
  classical
  induction S using Finset.induction_on_max_value v with
  | empty =>
    exact ⟨fun _ => 0, contDiff_const, fun _ _ _ _ _ _ => le_rfl, fun _ => le_rfl,
      fun _ hM _ _ => hM, by simp⟩
  | insert a S _ hmax ih =>
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := ih (fun b hb => hv b (Finset.mem_insert_of_mem hb))
      fun b hb c hc => h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    have ha := Finset.mem_insert_self a S
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := gross_smooth_steps P (P a) (S.filter fun b => v b < v a)
      (by
        intro b hb hle
        rw [Finset.mem_filter] at hb
        exact (h b (Finset.mem_insert_of_mem hb.1) a ha hle.1 hle.2).not_gt hb.2)
    have hfa := f4 (v a) (hv a ha) hmax
    refine ⟨fun p => f p + (v a - f p) * g p, f1.add ((contDiff_const.sub f1).mul g1), ?_, ?_, ?_,
      ?_⟩
    · intro p hp q hq h0 h1
      have e1 := mul_nonneg (sub_nonneg.2 (g4 q)) (sub_nonneg.2 (f2 p hp q hq h0 h1))
      have e2 := mul_nonneg (sub_nonneg.2 (g2 p hp q hq h0 h1)) (sub_nonneg.2 (hfa p))
      simp only
      linarith
    · exact fun p => add_nonneg (f3 p) (mul_nonneg (sub_nonneg.2 (hfa p)) (g3 p))
    · intro M _ hM p
      have e1 := mul_nonneg (sub_nonneg.2 (g4 p)) (sub_nonneg.2 (hfa p))
      have := hM a ha
      simp only
      linarith
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · simp [g5]
      · simp only [f5 b hb]
        rcases (hmax b hb).eq_or_lt with he | hlt
        · rw [he]
          ring
        · rw [g6 b (Finset.mem_filter.2 ⟨hb, hlt⟩)]
          ring

/-! ### Theorem 4.9 -/

/-- Sufficiency in Theorem 4.9. -/
theorem theorem_4_9_sufficiency [Finite κ] (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (hc : GrossSubstitutesCondition D) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
      ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧ ∀ k, d (D.p k) = D.x k := by
  have := Fintype.ofFinite κ
  have hb : ∀ k, D.p k 0 * D.x k 0 + D.p k 1 * D.x k 1 = 1 := by
    intro k
    have := h k
    rwa [dotProduct, Fin.sum_univ_two] at this
  have hx : ∀ k i, 0 ≤ D.x k i := D.mem
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := gross_smooth_share D.p (fun k => D.p k 0 * D.x k 0)
    Finset.univ (fun k _ => mul_nonneg (D.price_pos k 0).le (hx k 0)) fun k _ l _ => hc k l
  have s6 := s4 1 zero_le_one fun k _ => by
    linarith [hb k, mul_nonneg (D.price_pos k 1).le (hx k 1)]
  have he := shareDemand_exhausts s3 s6
  have hs : GrossSubstitutes (shareDemand s) := by
    refine (gross_substitutes_iff_share he).2 fun p hp q hq h0 h1 => ?_
    simp only [(shareDemand_spend s hp).1, (shareDemand_spend s hq).1]
    exact s2 p trivial q trivial h0 h1
  refine ⟨shareDemand s, gross_substitutes_rational he hs, ?_, hs, fun k => ?_⟩
  · refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact s1.contDiffOn.div (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn fun p hp => (hp 0).ne'
    · exact (contDiff_const.sub s1).contDiffOn.div (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffOn
        fun p hp => (hp 1).ne'
  · obtain ⟨a, b⟩ := shareDemand_spend s (D.price_pos k)
    rw [s5 k (Finset.mem_univ k)] at a b
    have h0 : shareDemand s (D.p k) 0 = D.x k 0 := mul_left_cancel₀ (D.price_pos k 0).ne' a
    have h1 : shareDemand s (D.p k) 1 = D.x k 1 :=
      mul_left_cancel₀ (D.price_pos k 1).ne' (by linarith [hb k])
    funext i
    fin_cases i
    exacts [h0, h1]

/-- **Theorem 4.9** (Chambers-Echenique, p. 69; Chambers, Echenique and Shmaya). For two goods and
finitely many observations with incomes equal to one there is a smooth and rational demand function
with gross substitutes that contains the data iff, whenever `p^k_1 ≤ p^l_1` and `p^l_2 ≤ p^k_2`,
`p^l_1 x^l_1 ≤ p^k_1 x^k_1`. -/
theorem theorem_4_9 [Finite κ] (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    (∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
      ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧ ∀ k, d (D.p k) = D.x k) ↔
    ∀ k l, D.p k 0 ≤ D.p l 0 → D.p l 1 ≤ D.p k 1 → D.p l 0 * D.x l 0 ≤ D.p k 0 * D.x k 0 :=
  ⟨fun ⟨_, hr, _, hs, hd⟩ => theorem_4_9_necessity D hr.exhausts hs hd,
    theorem_4_9_sufficiency D h⟩

/-- **"Smoothness comes for free"** (Chambers-Echenique, p. 69): if a rational demand function with
gross substitutes contains the finite data, a smooth one does. -/
theorem claim_4_2_4_smooth_free [Finite κ] (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1)
    (hd : ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧ GrossSubstitutes d ∧
      ∀ k, d (D.p k) = D.x k) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
      ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧ ∀ k, d (D.p k) = D.x k := by
  obtain ⟨d, hr, hs, hd⟩ := hd
  exact theorem_4_9_sufficiency D h (theorem_4_9_necessity D hr.exhausts hs hd)

/-! ### The example of Figure 4.4 -/

/-- The data of Figure 4.4, with numbers: prices `(1/4, 1)` and `(1, 1/4)`, bundles `(8/5, 3/5)` and
`(3/5, 8/5)`. -/
noncomputable def figure_4_4 : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1 / 4, 1] ![1, 1 / 4] ![8 / 5, 3 / 5] ![3 / 5, 8 / 5]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **Figure 4.4** (Chambers-Echenique, pp. 68-69): the data satisfy the weak axiom and extend to a
rational demand function, but no demand function with gross substitutes contains them. -/
theorem claim_4_2_4_figure_4_4 : (∀ k, figure_4_4.p k ⬝ᵥ figure_4_4.x k = 1) ∧ figure_4_4.WARP ∧
    (∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ ∀ k, d (figure_4_4.p k) = figure_4_4.x k) ∧
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      ExhaustsIncome d ∧ GrossSubstitutes d ∧ ∀ k, d (figure_4_4.p k) = figure_4_4.x k := by
  have h0 : ∀ k, figure_4_4.p k ⬝ᵥ figure_4_4.x k = 1 := by
    intro k
    cases k <;> norm_num [figure_4_4, grossPair, dotProduct, Fin.sum_univ_two]
  have hs : figure_4_4.SARP := by
    refine sarp_of_strictWarp_two_goods _ fun k l h1 h2 => ?_
    cases k <;> cases l <;>
      first
        | exact absurd rfl h2
        | norm_num [figure_4_4, grossPair, dotProduct, Fin.sum_univ_two] at h1
  refine ⟨h0, hs.garp.warp, claim_4_2_4_extension _ h0 hs, ?_⟩
  rintro ⟨d, he, hg, hd⟩
  have := theorem_4_9_necessity _ he hg hd false true
  norm_num [figure_4_4, grossPair] at this

/-- An instance of Theorem 4.9: prices `(1/2, 1/2)` and `(1, 1/2)`, bundles `(1, 1)` and
`(1/4, 3/2)`. -/
theorem theorem_4_9_instance : ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, RationalDemand d ∧
    ContDiffOn ℝ ∞ d {p | ∀ i, 0 < p i} ∧ GrossSubstitutes d ∧
      d ![1 / 2, 1 / 2] = ![1, 1] ∧ d ![1, 1 / 2] = ![1 / 4, 3 / 2] := by
  let D : Dataset Bool (Orthant (Fin 2)) :=
    grossPair ![1 / 2, 1 / 2] ![1, 1 / 2] ![1, 1] ![1 / 4, 3 / 2]
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
  obtain ⟨d, h1, h2, h3, h4⟩ := theorem_4_9_sufficiency D
    (by intro k; cases k <;> norm_num [D, grossPair, dotProduct, Fin.sum_univ_two])
    (by intro k l; cases k <;> cases l <;> norm_num [D, grossPair])
  exact ⟨d, h1, h2, h3, h4 false, h4 true⟩

end CE.DemandProduction
