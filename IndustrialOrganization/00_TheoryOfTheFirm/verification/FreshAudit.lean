import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import MWGPrincipalAgent.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import MWGPrincipalAgent.HANecessity
import MWGPrincipalAgent.RiskAverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import MWGPrincipalAgent.ExampleHA
import MWGMechanismDesign.MyersonSatterthwaite
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm as a loophole for the exercise of monopoly power

Tirole, *The Theory of the Firm*, §1.1, p. 17.

The section is mostly verbal. Its two precise claims are formalized:

* `claim_1_1_a`: under an intermediate price control below the shadow price, appropriable rents
  `(shadow price - legal price) × quantity` exist; the regulated supplier cannot collect them, an
  integrated supplier-buyer can.
* `claim_1_1_b`: a sales (turnover) tax levied on every transaction is avoided at the intermediate
  stage by integration, while a value-added tax is neutral with respect to integration.
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §1.1, p. 17, "Intermediate Price Controls"). If the legal price `p̄` of the
intermediate good is below the buyers' shadow price `s`, the quantity `q > 0` traded carries rents
`(s - p̄) q > 0`: the supplier's revenue `p̄ q` falls short of the value `s q` that an integrated
supplier-buyer appropriates through internal (unobservable) transactions. -/
theorem claim_1_1_a {s pbar q : ℝ} (hs : pbar < s) (hq : 0 < q) :
    0 < (s - pbar) * q ∧ pbar * q < s * q :=
  ⟨mul_pos (sub_pos.2 hs) hq, mul_lt_mul_of_pos_right hs hq⟩

/-- The total sales (turnover) tax at rate `t` paid on a product sold at the intermediate stage at
price `p₁` and at the final stage at price `p₂`: each transaction between separate firms is
taxed; an internal transaction of an integrated firm is not. -/
def salesTax (t p₁ p₂ : ℝ) (integrated : Bool) : ℝ :=
  if integrated then t * p₂ else t * p₁ + t * p₂

/-- The total value-added tax at rate `t`: the tax base at each stage is the value added. -/
def valueAddedTax (t p₁ p₂ : ℝ) (integrated : Bool) : ℝ :=
  if integrated then t * p₂ else t * (p₁ - 0) + t * (p₂ - p₁)

/-- **Claim** (Tirole, §1.1, p. 17). "The internalization of transactions avoids the payment of
such a tax at the intermediate stage": with a positive sales tax and intermediate price,
integration strictly lowers the tax bill (by `t p₁`). A value-added tax is neutral with respect
to the integration decision. -/
theorem claim_1_1_b {t p₁ : ℝ} (ht : 0 < t) (hp : 0 < p₁) (p₂ : ℝ) :
    salesTax t p₁ p₂ true < salesTax t p₁ p₂ false ∧
      salesTax t p₁ p₂ false - salesTax t p₁ p₂ true = t * p₁ ∧
      valueAddedTax t p₁ p₂ true = valueAddedTax t p₁ p₂ false := by
  simp only [salesTax, valueAddedTax, ↓reduceIte, Bool.false_eq_true]
  refine ⟨by nlinarith, by ring, by ring⟩

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm as a static synergy: returns to scale and scope

Tirole, *The Theory of the Firm*, §1.2, pp. 18-21, with footnotes 15-17.

A single-product cost function is `C(q) = F + ∫₀^q C'(x) dx` for `q > 0` and `C(0) = 0`. We write
the integral as a variable cost `V` with `V(0) = 0`, continuous on `[0, ∞)` and with derivative
`C'` on `(0, ∞)` (this is the integral form by the fundamental theorem of calculus).

* `footnote_15`: strictly decreasing marginal cost implies strictly decreasing average cost.
* `footnote_16`: strictly decreasing average cost implies strict subadditivity.
* `figure_2a`, `claim_1_2_a`: the first converse is false (`C = F + cq`).
* `claim_1_2_b`: the second converse is false (Tirole cites Baumol et al.; our own
  counterexample `C(q) = 1 + q⁸/(1 + q⁸)`, twice differentiable).
* `figure_2b`: `C = F + aq²` has a U-shaped average cost with minimum at the most efficient
  scale `√(F/a)`, where marginal and average cost meet.
* `claim_1_2_c`, `footnote_17`: natural monopoly and natural duopoly.
* `claim_1_2_d`, `claim_1_2_e`: the multiproduct definition, its single-product special case,
  and economies of scope.
* `claim_1_2_f`: a firm that may operate any number of independent divisions has a subadditive
  cost function (p. 21).

Departures (docs/corrections.md): the printed definitions of strict subadditivity
(single- and multiproduct) are unsatisfiable for a one-element tuple; we require at least two
nonzero outputs (`printed_subadditivity_impossible`).
-/

namespace TIO.TheoryOfTheFirm

/-- The single-product cost function of §1.2 (Tirole, p. 19): `C(q) = F + V(q)` for `q > 0`
and `C(0) = 0`, where `V(q) = ∫₀^q C'(x) dx` is the variable cost. -/
noncomputable def costOf (F : ℝ) (V : ℝ → ℝ) (q : ℝ) : ℝ := if 0 < q then F + V q else 0

/-- **Definition** (Tirole, §1.2, p. 19). Average cost is strictly decreasing:
`C(q₂)/q₂ < C(q₁)/q₁` whenever `0 < q₁ < q₂`. -/
def ACStrictAnti (C : ℝ → ℝ) : Prop :=
  ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < q₂ → C q₂ / q₂ < C q₁ / q₁

/-- **Definition** (Tirole, §1.2, p. 19), corrected: strict subadditivity,
`∑ C(qᵢ) > C(∑ qᵢ)` for every tuple of at least two positive outputs. -/
def StrictSubadditive (C : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ), 2 ≤ n → (∀ i, 0 < q i) → C (∑ i, q i) < ∑ i, C (q i)

/-- The printed definition of strict subadditivity, "for any `n`-tuple of outputs". -/
def PrintedStrictSubadditive (C : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ), C (∑ i, q i) < ∑ i, C (q i)

/-- **Correction** (Tirole, §1.2, p. 19). The printed definition can never hold: a one-element
tuple gives `C(q₁) > C(q₁)`. -/
theorem printed_subadditivity_impossible (C : ℝ → ℝ) : ¬ PrintedStrictSubadditive C := by
  intro h
  have := h 1 (fun _ => 1)
  simp at this

/-- **Footnote 15** (Tirole, p. 19). If marginal cost is strictly decreasing on `(0, ∞)` and
`F ≥ 0`, average cost is strictly decreasing. -/
theorem footnote_15 {F : ℝ} (hF : 0 ≤ F) {V m : ℝ → ℝ} (hV0 : V 0 = 0)
    (hVc : ContinuousOn V (Set.Ici 0)) (hVd : ∀ q, 0 < q → HasDerivAt V (m q) q)
    (hm : StrictAntiOn m (Set.Ioi 0)) : ACStrictAnti (costOf F V) := by
  intro q₁ q₂ h₁ h₁₂
  have h₂ : 0 < q₂ := h₁.trans h₁₂
  have hderiv : Set.EqOn (deriv V) m (Set.Ioi 0) := fun q hq => (hVd q hq).deriv
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hconc : StrictConcaveOn ℝ (Set.Ici 0) V := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hVc ?_
    rw [hint]
    intro a ha b hb hab
    rw [hderiv ha, hderiv hb]
    exact hm ha hb hab
  have key := hconc.secant_strict_mono (a := 0) (x := q₁) (y := q₂) (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 h₁.le) (Set.mem_Ici.2 h₂.le) h₁.ne' h₂.ne' h₁₂
  simp only [hV0, sub_zero] at key
  have hF' : F / q₂ ≤ F / q₁ := div_le_div_of_nonneg_left hF h₁ h₁₂.le
  unfold costOf
  simp only [h₁, h₂, ↓reduceIte, add_div]
  linarith

/-- **Footnote 16** (Tirole, p. 19). Strictly decreasing average cost implies strict
subadditivity: for `q = ∑ qᵢ`, `C(qᵢ)/qᵢ > C(q)/q`, so `∑ C(qᵢ) > ∑ qᵢ C(q)/q = C(q)`. -/
theorem footnote_16 {C : ℝ → ℝ} (hC : ACStrictAnti C) : StrictSubadditive C := by
  intro n q hn hq
  set Q := ∑ i, q i with hQ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hQpos : 0 < Q := Finset.sum_pos (fun i _ => hq i) hne
  have hlt : ∀ i, q i < Q := by
    intro i
    have h0 : (⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩ : Fin n) ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp only at this
      split_ifs at this with h' <;> omega
    have hrest : 0 < ∑ k ∈ Finset.univ.erase i, q k :=
      Finset.sum_pos (fun k _ => hq k) ⟨_, Finset.mem_erase.2 ⟨h0, Finset.mem_univ _⟩⟩
    have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    rw [hQ]
    linarith
  have key : ∀ i, q i * (C Q / Q) < C (q i) := by
    intro i
    have := hC (q i) Q (hq i) (hlt i)
    rw [lt_div_iff₀ (hq i)] at this
    linarith [mul_comm (C Q / Q) (q i)]
  calc C Q = ∑ i, q i * (C Q / Q) := by
          rw [← Finset.sum_mul, ← hQ]; field_simp
    _ < ∑ i, C (q i) := Finset.sum_lt_sum_of_nonempty hne (fun i _ => key i)

/-- **Figure 2a** (Tirole, p. 19). The cost function `C(q) = F + cq` with `F > 0` has strictly
decreasing average cost and constant marginal cost `c`. -/
theorem figure_2a {F : ℝ} (hF : 0 < F) (c : ℝ) :
    ACStrictAnti (costOf F (fun q => c * q)) ∧
      ∀ q, HasDerivAt (fun q => F + c * q) c q := by
  refine ⟨?_, fun q => by simpa using ((hasDerivAt_id q).const_mul c).const_add F⟩
  intro q₁ q₂ h₁ h₁₂
  have h₂ : 0 < q₂ := h₁.trans h₁₂
  unfold costOf
  simp only [h₁, h₂, ↓reduceIte, add_div, mul_div_assoc, div_self h₁.ne', div_self h₂.ne']
  have : F / q₂ < F / q₁ := div_lt_div_of_pos_left hF h₁ h₁₂
  linarith

/-- **Claim** (Tirole, §1.2, p. 19): the converse of footnote 15 is false. With `F > 0` and
constant marginal cost, average cost is strictly decreasing although marginal cost is not. -/
theorem claim_1_2_a : ∃ (F : ℝ) (V m : ℝ → ℝ), 0 ≤ F ∧ V 0 = 0 ∧
    ContinuousOn V (Set.Ici 0) ∧ (∀ q, 0 < q → HasDerivAt V (m q) q) ∧
    ACStrictAnti (costOf F V) ∧ ¬ StrictAntiOn m (Set.Ioi 0) := by
  refine ⟨1, fun q => q, fun _ => 1, zero_le_one, rfl, continuousOn_id,
    fun q _ => hasDerivAt_id q, ?_, ?_⟩
  · simpa using (figure_2a one_pos 1).1
  · intro h
    have := h (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
    exact lt_irrefl _ this

/-- The variable cost `q⁸/(1 + q⁸)` of the counterexample `claim_1_2_b`. -/
noncomputable def tofVarCost (q : ℝ) : ℝ := q ^ 8 / (1 + q ^ 8)

/-- **Claim** (Tirole, §1.2, p. 19): the converse of footnote 16 is false (Tirole cites
Baumol et al. 1982, Proposition 2A1). The cost function `C(q) = 1 + q⁸/(1 + q⁸)` for `q > 0`,
`C(0) = 0`, is twice continuously differentiable away from zero and strictly subadditive, but its
average cost rises between `q = 9/10` and `q = 11/10`. -/
theorem claim_1_2_b :
    ContDiff ℝ 2 tofVarCost ∧ tofVarCost 0 = 0 ∧ StrictSubadditive (costOf 1 tofVarCost) ∧
      ¬ ACStrictAnti (costOf 1 tofVarCost) := by
  have hden : ∀ q : ℝ, 1 + q ^ 8 ≠ 0 := fun q => by positivity
  refine ⟨?_, by simp [tofVarCost], ?_, ?_⟩
  · unfold tofVarCost
    exact (contDiff_id.pow 8).div (contDiff_const.add (contDiff_id.pow 8)) hden
  · intro n q hn hq
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hQ : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) hne
    have hlt : ∀ x : ℝ, tofVarCost x < 1 := fun x => by
      unfold tofVarCost; rw [div_lt_one (by positivity)]; linarith
    have hpos : ∀ x : ℝ, 0 < x → 0 < tofVarCost x := fun x hx => by
      unfold tofVarCost; positivity
    unfold costOf
    simp only [hQ, ↓reduceIte]
    have h1 : ∀ i, 1 < (if 0 < q i then 1 + tofVarCost (q i) else 0) := fun i => by
      simp only [hq i, ↓reduceIte]; linarith [hpos _ (hq i)]
    calc 1 + tofVarCost (∑ i, q i) < 2 := by linarith [hlt (∑ i, q i)]
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact_mod_cast hn
      _ ≤ ∑ i, (if 0 < q i then 1 + tofVarCost (q i) else 0) :=
          Finset.sum_le_sum (fun i _ => (h1 i).le)
  · intro h
    have := h (9 / 10) (11 / 10) (by norm_num) (by norm_num)
    unfold costOf tofVarCost at this
    norm_num at this

/-- **Figure 2b** (Tirole, p. 19). For `C(q) = F + aq²` with `F, a > 0` the average cost
`F/q + aq` is strictly decreasing below the most efficient scale `MES = √(F/a)` and strictly
increasing above it, and marginal cost `2aq` equals average cost at `MES`. -/
theorem figure_2b {F a : ℝ} (hF : 0 < F) (ha : 0 < a) :
    let mes := Real.sqrt (F / a)
    let ac := fun q : ℝ => costOf F (fun q => a * q ^ 2) q / q
    (∀ q₁ q₂, 0 < q₁ → q₁ < q₂ → q₂ ≤ mes → ac q₂ < ac q₁) ∧
      (∀ q₁ q₂, mes ≤ q₁ → q₁ < q₂ → ac q₁ < ac q₂) ∧ 2 * a * mes = ac mes := by
  intro mes ac
  have hmes : 0 < mes := Real.sqrt_pos.2 (div_pos hF ha)
  have hsq : mes ^ 2 = F / a := Real.sq_sqrt (div_pos hF ha).le
  have hac : ∀ q, 0 < q → ac q = F / q + a * q := by
    intro q hq
    simp only [ac, costOf, hq, ↓reduceIte]
    field_simp
  have key : ∀ q₁ q₂, 0 < q₁ → 0 < q₂ →
      ac q₂ - ac q₁ = (q₂ - q₁) * (a * q₁ * q₂ - F) / (q₁ * q₂) := by
    intro q₁ q₂ h₁ h₂
    rw [hac q₁ h₁, hac q₂ h₂]
    field_simp
    ring
  have hF' : F = a * mes ^ 2 := by rw [hsq]; field_simp
  refine ⟨fun q₁ q₂ h₁ h₁₂ h₂m => ?_, fun q₁ q₂ h₁m h₁₂ => ?_, ?_⟩
  · have h₂ : 0 < q₂ := h₁.trans h₁₂
    have hprod : a * q₁ * q₂ < F := by
      rw [hF']
      have : q₁ * q₂ < mes * mes :=
        calc q₁ * q₂ ≤ q₁ * mes := mul_le_mul_of_nonneg_left h₂m h₁.le
          _ < mes * mes := mul_lt_mul_of_pos_right (h₁₂.trans_le h₂m) hmes
      nlinarith
    have := key q₁ q₂ h₁ h₂
    have hneg : (q₂ - q₁) * (a * q₁ * q₂ - F) / (q₁ * q₂) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos h₁ h₂)
    linarith
  · have h₁ : 0 < q₁ := hmes.trans_le h₁m
    have h₂ : 0 < q₂ := h₁.trans h₁₂
    have hprod : F < a * q₁ * q₂ := by
      rw [hF']
      have : mes * mes < q₁ * q₂ :=
        calc mes * mes ≤ q₁ * mes := mul_le_mul_of_nonneg_right h₁m hmes.le
          _ < q₁ * q₂ := mul_lt_mul_of_pos_left (h₁m.trans_lt h₁₂) h₁
      nlinarith
    have := key q₁ q₂ h₁ h₂
    have hpos : 0 < (q₂ - q₁) * (a * q₁ * q₂ - F) / (q₁ * q₂) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos h₁ h₂)
    linarith
  · rw [hac mes hmes, hF']
    field_simp
    ring

/-- **Definition** (Tirole, §1.2, p. 20). An industry is a natural monopoly if one firm is
viable but two are not: `Π(1) > 0 > Π(2)`. -/
def NaturalMonopoly (profit : ℕ → ℝ) : Prop := 0 < profit 1 ∧ profit 2 < 0

/-- **Footnote 17** (Tirole, p. 20). A natural duopoly: `Π(2) > 0 > Π(3)`. -/
def NaturalDuopoly (profit : ℕ → ℝ) : Prop := 0 < profit 2 ∧ profit 3 < 0

/-- **Claim** (Tirole, §1.2, p. 20). If per-firm profit `Π(n)` decreases with `n`, a natural
monopoly is an industry in which one firm is viable "but not two or more". -/
theorem claim_1_2_c {profit : ℕ → ℝ} (hanti : Antitone profit) (h : NaturalMonopoly profit) :
    0 < profit 1 ∧ ∀ n, 2 ≤ n → profit n < 0 :=
  ⟨h.1, fun _ hn => (hanti hn).trans_lt h.2⟩

/-- **Footnote 17** (Tirole, p. 20). With decreasing per-firm profit, in a natural duopoly two
firms are viable but no larger number is. -/
theorem footnote_17 {profit : ℕ → ℝ} (hanti : Antitone profit) (h : NaturalDuopoly profit) :
    0 < profit 2 ∧ 0 < profit 1 ∧ ∀ n, 3 ≤ n → profit n < 0 :=
  ⟨h.1, h.1.trans_le (hanti (by norm_num)), fun _ hn => (hanti hn).trans_lt h.2⟩

/-- **Definition** (Tirole, §1.2, p. 20), corrected: a multiproduct cost function on
`ℝᵐ` is strictly subadditive if `∑ C(qⁱ) > C(∑ qⁱ)` for every tuple of at least two nonzero
nonnegative production plans. (The printed condition `∑ qⁱ ≠ 0` admits one-element tuples, for
which the inequality is impossible.) -/
def StrictSubadditiveM {m : ℕ} (C : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (q : Fin n → Fin m → ℝ), 2 ≤ n → (∀ i, 0 ≤ q i) → (∀ i, q i ≠ 0) →
    C (∑ i, q i) < ∑ i, C (q i)

/-- **Claim** (Tirole, §1.2, p. 20): the multiproduct definition "applies to the single-product
cost function as a special case (let the `m` goods be homogeneous)". If the `m` goods are the same
good, `C_m(q) = C(∑ⱼ qⱼ)`, then `C_m` is strictly subadditive exactly when `C` is. -/
theorem claim_1_2_d {m : ℕ} (hm : 0 < m) (C : ℝ → ℝ) :
    StrictSubadditiveM (fun q : Fin m → ℝ => C (∑ j, q j)) ↔ StrictSubadditive C := by
  constructor
  · intro h n q hn hq
    let e : Fin m := ⟨0, hm⟩
    have := h n (fun i => Pi.single e (q i)) hn
      (fun i => by
        intro j
        by_cases hj : j = e
        · subst hj; simp [(hq i).le]
        · simp [hj])
      (fun i hi => by
        exact (hq i).ne' (by simpa using congrFun hi e))
    simpa [Finset.sum_apply, Pi.single_apply, Finset.sum_comm (γ := Fin m)] using this
  · intro h n q hn hq0 hqne
    have hpos : ∀ i, 0 < ∑ j, q i j := by
      intro i
      have hnn : ∀ j, 0 ≤ q i j := fun j => hq0 i j
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hnn j) (fun h0 => hqne i ?_)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 h0.symm
      exact funext fun j => hall j (Finset.mem_univ j)
    have := h n (fun i => ∑ j, q i j) hn hpos
    simpa [Finset.sum_apply, Finset.sum_comm (γ := Fin m)] using this

/-- **Claim** (Tirole, §1.2, p. 20): strict subadditivity gives economies of scope,
`C(q₁, 0) + C(0, q₂) > C(q₁, q₂)` (stand-alone costs exceed the joint cost) for `q₁, q₂ > 0`. -/
theorem claim_1_2_e {C : (Fin 2 → ℝ) → ℝ} (hC : StrictSubadditiveM C) {q₁ q₂ : ℝ}
    (h₁ : 0 < q₁) (h₂ : 0 < q₂) : C ![q₁, q₂] < C ![q₁, 0] + C ![0, q₂] := by
  have := hC 2 ![![q₁, 0], ![0, q₂]] le_rfl
    (fun i => by
      intro j
      fin_cases i <;> fin_cases j <;> simp [h₁.le, h₂.le])
    (fun i hi => by
      fin_cases i
      · exact h₁.ne' (by simpa using congrFun hi 0)
      · exact h₂.ne' (by simpa using congrFun hi 1))
  have hsum : (∑ i, ![![q₁, 0], ![0, q₂]] i) = ![q₁, q₂] := by
    funext j; fin_cases j <;> simp
  simpa [hsum, Fin.sum_univ_two] using this

/-- The costs at which output `q` can be produced by independent divisions ("quasi-firms") with
positive outputs, each with cost function `C` (Tirole, §1.2, p. 21). -/
def divisionCosts (C : ℝ → ℝ) (q : ℝ) : Set ℝ :=
  {s | ∃ l : List ℝ, (∀ x ∈ l, 0 < x) ∧ l.sum = q ∧ s = (l.map C).sum}

/-- The cost function of a firm that may organize production of `q` in any number of independent
divisions. -/
noncomputable def firmCost (C : ℝ → ℝ) (q : ℝ) : ℝ := sInf (divisionCosts C q)

/-- Division costs are nonnegative when `C` is. -/
theorem divisionCosts_nonneg {C : ℝ → ℝ} (hC : ∀ q, 0 ≤ C q) {q s : ℝ}
    (hs : s ∈ divisionCosts C q) : 0 ≤ s := by
  obtain ⟨l, -, -, rfl⟩ := hs
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact hC y)

/-- **Claim** (Tirole, §1.2, p. 21). "If producing `q₁ + q₂` were to cost more than producing
`q₁` and `q₂` separately, a firm … could set up two independent divisions": the cost function of
a firm with divisions never exceeds `C` and is subadditive, so it exhibits no diseconomies of
scale of this kind. -/
theorem claim_1_2_f {C : ℝ → ℝ} (hC : ∀ q, 0 ≤ C q) :
    (∀ q, 0 < q → firmCost C q ≤ C q) ∧
      ∀ q₁ q₂, 0 < q₁ → 0 < q₂ → firmCost C (q₁ + q₂) ≤ firmCost C q₁ + firmCost C q₂ := by
  have hbdd : ∀ q, BddBelow (divisionCosts C q) :=
    fun q => ⟨0, fun s hs => divisionCosts_nonneg hC hs⟩
  have hmem : ∀ q, 0 < q → C q ∈ divisionCosts C q :=
    fun q hq => ⟨[q], by simpa using hq, by simp, by simp⟩
  have hne : ∀ q, 0 < q → (divisionCosts C q).Nonempty := fun q hq => ⟨_, hmem q hq⟩
  refine ⟨fun q hq => csInf_le (hbdd q) (hmem q hq), fun q₁ q₂ h₁ h₂ => ?_⟩
  have step : ∀ s₁ ∈ divisionCosts C q₁, ∀ s₂ ∈ divisionCosts C q₂,
      firmCost C (q₁ + q₂) ≤ s₁ + s₂ := by
    rintro s₁ ⟨l₁, hp₁, hs₁, rfl⟩ s₂ ⟨l₂, hp₂, hs₂, rfl⟩
    refine csInf_le (hbdd _) ⟨l₁ ++ l₂, ?_, by simp [hs₁, hs₂], by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp₁ x hx
    · exact hp₂ x hx
  have h1 : ∀ s₂ ∈ divisionCosts C q₂, firmCost C (q₁ + q₂) - s₂ ≤ firmCost C q₁ :=
    fun s₂ hs₂ => le_csInf (hne q₁ h₁) (fun s₁ hs₁ => by linarith [step s₁ hs₁ s₂ hs₂])
  have h2 : firmCost C (q₁ + q₂) - firmCost C q₁ ≤ firmCost C q₂ :=
    le_csInf (hne q₂ h₂) (fun s₂ hs₂ => by linarith [h1 s₂ hs₂])
  linarith

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bilateral monopoly pricing and the ex post volume of trade

Tirole, *The Theory of the Firm*, §1.3, pp. 22-24, with footnotes 25 and 26.

A supplier with cost `c` and a buyer with value `v` may trade one unit at date 2.

* `claim_1_3_a`: under symmetric information bargaining is efficient (a price in `(c, v)` is a
  Pareto improvement when `v > c`; trade hurts one party when `v < c`).
* `eq_1`: the first-order condition (1) of the supplier's take-it-or-leave-it offer when the
  buyer's value has distribution `F` with density `f` on `[v̲, v̄]`.
* `claim_1_3_b`: at a solution of (1) the price exceeds cost and efficient trades are lost with
  positive probability ("the volume of trade is suboptimal").
* `hazard_hasDerivAt`, `footnote_25`, `footnote_25_counterexample`: footnote 25 as printed
  ("the local second-order condition is satisfied if and only if the hazard rate is increasing")
  is false; the true statement is that, given (1), the local second-order condition holds iff
  `h'(p) ≥ -h(p)²`, so an increasing hazard rate is sufficient but not necessary.
* `footnote_26_efficient`, `footnote_26_inefficient`: when it is common knowledge that there are
  gains from trade (`v̲ > c`), the supplier's optimal offer may or may not be efficient.
* `claim_1_3_c`: giving the price decision to the informed buyer (`c` known) yields efficient
  trade; the buyer offers `p = c`. This is also the fixed-price contract of p. 24.
* `claim_1_3_d`, `claim_1_3_e`: the rigid norm (trade at a fixed price whatever `v` and `c`) is
  efficient iff the parties are ex ante certain that there are gains from trade, and it can then
  be strictly superior to giving one party the right to choose the price.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- **Claim** (Tirole, §1.3, p. 22). Bargaining under symmetric information is efficient: if
`v > c`, every price in `(c, v)` leaves both parties a strictly positive surplus, so both prefer
it to no trade; if `v < c`, any trade at any price gives one party a negative surplus. -/
theorem claim_1_3_a {v c : ℝ} :
    (c < v → ∀ p, c < p → p < v → 0 < v - p ∧ 0 < p - c) ∧
      (v < c → ∀ p, v - p < 0 ∨ p - c < 0) := by
  refine ⟨fun _ p h1 h2 => ⟨by linarith, by linarith⟩, fun h p => ?_⟩
  rcases lt_or_ge (v - p) 0 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- The supplier's expected profit `(p - c)[1 - F(p)]` from a take-it-or-leave-it offer `p` when
the buyer accepts iff `v ≥ p` (Tirole, p. 22). It is monopoly profit for demand
`D(p) = 1 - F(p)` (p. 23). -/
def tiolProfit (F : ℝ → ℝ) (c p : ℝ) : ℝ := (p - c) * (1 - F p)

/-- **Equation (1)** (Tirole, §1.3, p. 22). If `F` has density `f` on `(v̲, v̄)` and the offer
`p ∈ (v̲, v̄)` maximizes the supplier's expected profit over `[v̲, v̄]`, then
`1 - F(p) - (p - c) f(p) = 0`. -/
theorem eq_1 {F f : ℝ → ℝ} {vl vh c p : ℝ}
    (hF : ∀ x ∈ Set.Ioo vl vh, HasDerivAt F (f x) x) (hp : p ∈ Set.Ioo vl vh)
    (hmax : ∀ p' ∈ Set.Icc vl vh, tiolProfit F c p' ≤ tiolProfit F c p) :
    1 - F p - (p - c) * f p = 0 := by
  have hd : HasDerivAt (tiolProfit F c) (1 * (1 - F p) + (p - c) * (0 - f p)) p :=
    ((hasDerivAt_id p).sub_const c).mul ((hasDerivAt_const p 1).sub (hF p hp))
  have hloc : IsLocalMax (tiolProfit F c) p :=
    Filter.eventually_of_mem (Icc_mem_nhds hp.1 hp.2) hmax
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **Claim** (Tirole, §1.3, p. 23). Let `v̲ < c`. At a price `p` satisfying (1) with `F(p) < 1`
and `f(p) > 0`, the price exceeds cost, `p > c`; if moreover `F` is strictly increasing on
`[v̲, v̄]` and `p ≤ v̄`, the efficient trades with `c ≤ v < p` are lost with positive probability
`F(p) - F(c) > 0`. -/
theorem claim_1_3_b {F f : ℝ → ℝ} {vl vh c p : ℝ} (hfoc : 1 - F p - (p - c) * f p = 0)
    (hF1 : F p < 1) (hf : 0 < f p) (hvc : vl < c) (hpv : p ≤ vh)
    (hmono : StrictMonoOn F (Set.Icc vl vh)) : c < p ∧ 0 < F p - F c := by
  have hpc : c < p := by
    by_contra h
    replace h := not_lt.mp h
    have : (p - c) * f p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hf.le
    linarith
  refine ⟨hpc, sub_pos.2 (hmono ⟨hvc.le, (hpc.le.trans hpv)⟩ ⟨hvc.le.trans hpc.le, hpv⟩ hpc)⟩

/-- The derivative of the hazard rate `h = f/(1 - F)`:
`h' = (f'(1 - F) + f²)/(1 - F)²` (Tirole, footnote 25, p. 22). -/
theorem hazard_hasDerivAt {F f : ℝ → ℝ} {p df : ℝ} (hF : HasDerivAt F (f p) p)
    (hf : HasDerivAt f df p) (h1 : F p ≠ 1) :
    HasDerivAt (fun x => f x / (1 - F x)) ((df * (1 - F p) + f p ^ 2) / (1 - F p) ^ 2) p := by
  have hden : (1 - F p) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hd : HasDerivAt (fun x => 1 - F x) (0 - f p) p := (hasDerivAt_const p (1 : ℝ)).sub hF
  have := hf.div hd hden
  convert this using 1
  ring

/-- **Footnote 25** (Tirole, p. 22), corrected. Suppose (1) holds at `p`, with `F(p) < 1`,
`f(p) > 0` and `f'(p) = df`. The local second-order condition `-2f(p) - (p - c)f'(p) ≤ 0` holds
if and only if the hazard rate `h = f/(1 - F)` satisfies `h'(p) ≥ -h(p)²`. In particular a
nondecreasing hazard rate (`h'(p) ≥ 0`) gives the strict second-order condition. -/
theorem footnote_25 {Fp fp df c p : ℝ} (hfoc : 1 - Fp - (p - c) * fp = 0) (hF1 : Fp < 1)
    (hf : 0 < fp) :
    (-2 * fp - (p - c) * df ≤ 0 ↔
        -(fp / (1 - Fp)) ^ 2 ≤ (df * (1 - Fp) + fp ^ 2) / (1 - Fp) ^ 2) ∧
      (0 ≤ (df * (1 - Fp) + fp ^ 2) / (1 - Fp) ^ 2 → -2 * fp - (p - c) * df < 0) := by
  have hS : 0 < 1 - Fp := by linarith
  have hpc : p - c = (1 - Fp) / fp := by field_simp; linarith
  rw [hpc]
  have hS2 : 0 < (1 - Fp) ^ 2 := by positivity
  constructor
  · rw [neg_le, ← neg_div, div_pow, div_le_div_iff_of_pos_right hS2]
    constructor
    · intro h
      have : -2 * fp * fp - (1 - Fp) * df ≤ 0 := by
        have := mul_le_mul_of_nonneg_right h hf.le
        rw [show (-2 * fp - (1 - Fp) / fp * df) * fp = -2 * fp * fp - (1 - Fp) * df by
          field_simp] at this
        linarith
      nlinarith
    · intro h
      have h' : -2 * fp * fp - (1 - Fp) * df ≤ 0 := by nlinarith
      have : (-2 * fp - (1 - Fp) / fp * df) * fp ≤ 0 := by
        rw [show (-2 * fp - (1 - Fp) / fp * df) * fp = -2 * fp * fp - (1 - Fp) * df by
          field_simp]
        exact h'
      exact nonpos_of_mul_nonpos_left this hf
  · intro h
    have h1 : 0 ≤ df * (1 - Fp) + fp ^ 2 := by
      have := mul_le_mul_of_nonneg_right h hS2.le
      rwa [div_mul_cancel₀ _ hS2.ne', zero_mul] at this
    have : (-2 * fp - (1 - Fp) / fp * df) * fp < 0 := by
      rw [show (-2 * fp - (1 - Fp) / fp * df) * fp = -2 * fp * fp - (1 - Fp) * df by
        field_simp]
      nlinarith
    exact neg_of_mul_neg_left this hf.le

/-- The distribution function on `[0, 3]` of the counterexample to footnote 25:
`F(x) = 1 - (16/(1 + x)² - 1)/15`. -/
noncomputable def fn25F (x : ℝ) : ℝ := 1 - (16 * ((1 + x) ^ 2)⁻¹ - 1) / 15

/-- Its density `f(x) = 32/(15(1 + x)³)`. -/
noncomputable def fn25f (x : ℝ) : ℝ := 32 / 15 * ((1 + x) ^ 3)⁻¹

/-- `F' = f` on `x > -1`. -/
theorem fn25F_hasDerivAt {x : ℝ} (hx : -1 < x) : HasDerivAt fn25F (fn25f x) x := by
  have h0 : (1 + x) ≠ 0 := by linarith
  have hpow : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + x) ^ 1 * 1) x :=
    ((hasDerivAt_id x).const_add 1).pow 2
  have hinv := hpow.inv (pow_ne_zero 2 h0)
  have := ((hinv.const_mul 16).sub_const 1).div_const 15
  have := (hasDerivAt_const x (1 : ℝ)).sub this
  unfold fn25F fn25f
  convert this using 1
  field_simp
  ring

/-- `f' = -32/(5(1 + x)⁴)` on `x > -1`. -/
theorem fn25f_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt fn25f (-32 / 5 * ((1 + x) ^ 4)⁻¹) x := by
  have h0 : (1 + x) ≠ 0 := by linarith
  have hpow : HasDerivAt (fun y => (1 + y) ^ 3) (3 * (1 + x) ^ 2 * 1) x :=
    ((hasDerivAt_id x).const_add 1).pow 3
  have := (hpow.inv (pow_ne_zero 3 h0)).const_mul (32 / 15)
  unfold fn25f
  convert this using 1
  field_simp
  ring

/-- **Footnote 25** (Tirole, p. 22): counterexample to the printed "only if". The distribution
`fn25F` on `[0, 3]` has `F(0) = 0`, `F(3) = 1` and a positive density on `[0, 3]`. With cost
`c = 1/4` (so `v̲ < c < v̄`), the price `p = 1` satisfies the first-order condition (1) and the
local second-order condition strictly, yet the hazard rate is strictly decreasing at `p`. -/
theorem footnote_25_counterexample :
    fn25F 0 = 0 ∧ fn25F 3 = 1 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 3, 0 < fn25f x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 3, HasDerivAt fn25F (fn25f x) x) ∧
      1 - fn25F 1 - (1 - 1 / 4) * fn25f 1 = 0 ∧
      -2 * fn25f 1 - (1 - 1 / 4) * (-32 / 5 * ((1 + 1) ^ 4)⁻¹) < 0 ∧
      HasDerivAt (fun x => fn25f x / (1 - fn25F x)) (-2 / 9) 1 := by
  refine ⟨by norm_num [fn25F], by norm_num [fn25F], fun x hx => ?_,
    fun x hx => fn25F_hasDerivAt (by linarith [hx.1]), by norm_num [fn25F, fn25f],
    by norm_num [fn25f], ?_⟩
  · have : 0 < 1 + x := by linarith [hx.1]
    unfold fn25f; positivity
  · have h := hazard_hasDerivAt (fn25F_hasDerivAt (by norm_num : (-1 : ℝ) < 1))
      (fn25f_hasDerivAt (by norm_num : (-1 : ℝ) < 1)) (by norm_num [fn25F])
    convert h using 1
    norm_num [fn25F, fn25f]

/-- The probability `P(v ≥ p)` that a buyer with value uniform on `[a, b]` accepts the price
`p`. -/
noncomputable def uniformSurvival (a b p : ℝ) : ℝ :=
  if p ≤ a then 1 else if p ≤ b then (b - p) / (b - a) else 0

/-- **Footnote 26** (Tirole, p. 23), first case. Value uniform on `[2, 3]`, cost `c = 1/2 < v̲`:
the price `p = 2 = v̲` maximizes `(p - c) P(v ≥ p)`, and at it trade always occurs, so the
volume of trade is efficient. -/
theorem footnote_26_efficient :
    (∀ p, (p - 1 / 2) * uniformSurvival 2 3 p ≤ (2 - 1 / 2) * uniformSurvival 2 3 2) ∧
      uniformSurvival 2 3 2 = 1 := by
  refine ⟨fun p => ?_, by norm_num [uniformSurvival]⟩
  unfold uniformSurvival
  norm_num
  split_ifs with h1 h2
  · linarith
  · nlinarith [not_le.mp h1]
  · linarith

/-- **Footnote 26** (Tirole, p. 23), second case. Value uniform on `[1, 2]`, cost
`c = 1/2 < v̲`: gains from trade are certain, yet every optimal price exceeds `v̲ = 1`, so the
buyer refuses with positive probability `1 - P(v ≥ p) > 0`: the volume of trade is inefficient. -/
theorem footnote_26_inefficient {p : ℝ}
    (hp : ∀ p', (p' - 1 / 2) * uniformSurvival 1 2 p' ≤ (p - 1 / 2) * uniformSurvival 1 2 p) :
    1 < p ∧ 0 < 1 - uniformSurvival 1 2 p := by
  have h54 := hp (5 / 4)
  have hval : (5 / 4 - 1 / 2) * uniformSurvival 1 2 (5 / 4) = 9 / 16 := by
    norm_num [uniformSurvival]
  rw [hval] at h54
  unfold uniformSurvival at h54 ⊢
  split_ifs at h54 ⊢ with h1 h2
  · linarith
  · norm_num at h54 ⊢
    constructor <;> nlinarith
  · norm_num at h54

/-- **Claim** (Tirole, §1.3, p. 23, "Contracting"). If `c` is known and the informed buyer has
the right to choose the price, then for every value `v ≥ c` the offer `p = c` maximizes the
buyer's payoff `(v - p) 1{p ≥ c}` given that the supplier accepts exactly the prices `p ≥ c`, and
trade occurs exactly when `v ≥ c`: no inefficiency arises, and the buyer appropriates all the
gains. (This is also the fixed-price contract of p. 24: the buyer picks the quantity at price
`c`.) -/
theorem claim_1_3_c {v c : ℝ} (hv : c ≤ v) :
    (∀ p, (if c ≤ p then v - p else 0) ≤ (if c ≤ c then v - c else 0)) ∧
      (if c ≤ c then v - c else 0) = v - c := by
  refine ⟨fun p => ?_, by simp⟩
  simp only [le_refl, ↓reduceIte]
  split_ifs with h
  · linarith
  · linarith

/-- **Claim** (Tirole, §1.3, p. 24). The rigid norm (always trade at an agreed price) attains the
efficient expected surplus `E[max(v - c, 0)]` if and only if the parties are ex ante certain that
there are gains from trade (`v ≥ c` almost surely). Here `(v, c)` has any joint distribution `P`
with integrable `v - c`. -/
theorem claim_1_3_d (P : Measure (ℝ × ℝ)) (hint : Integrable (fun z : ℝ × ℝ => z.1 - z.2) P) :
    ∫ z, (z.1 - z.2) ∂P = ∫ z, max (z.1 - z.2) 0 ∂P ↔ ∀ᵐ z ∂P, z.2 ≤ z.1 := by
  have hmax : Integrable (fun z : ℝ × ℝ => max (z.1 - z.2) 0) P := hint.pos_part
  have hdiff : Integrable (fun z : ℝ × ℝ => max (z.1 - z.2) 0 - (z.1 - z.2)) P :=
    hmax.sub hint
  have hnn : 0 ≤ᵐ[P] fun z : ℝ × ℝ => max (z.1 - z.2) 0 - (z.1 - z.2) :=
    Filter.Eventually.of_forall fun z => by
      simp only [Pi.zero_apply]
      linarith [le_max_left (z.1 - z.2) 0]
  rw [eq_comm, ← sub_eq_zero, ← integral_sub hmax hint, integral_eq_zero_iff_of_nonneg_ae hnn hdiff]
  constructor
  · intro h
    filter_upwards [h] with z hz
    simp only [Pi.zero_apply] at hz
    have : 0 ≤ z.1 - z.2 := by
      have := le_max_right (z.1 - z.2) 0
      linarith
    linarith
  · intro h
    filter_upwards [h] with z hz
    simp only [Pi.zero_apply]
    rw [max_eq_left (by linarith)]
    ring

/-- **Claim** (Tirole, §1.3, p. 24): when the parties are ex ante certain of gains from trade,
"the rigid norm is generally strictly superior to giving either party the right to choose the
price". In the example of `footnote_26_inefficient` (value uniform on `[1, 2]`, cost `1/2`) the
rigid norm trades with probability one, while at every optimal take-it-or-leave-it price of the
supplier trade fails with positive probability although `v > c` always. -/
theorem claim_1_3_e {p : ℝ}
    (hp : ∀ p', (p' - 1 / 2) * uniformSurvival 1 2 p' ≤ (p - 1 / 2) * uniformSurvival 1 2 p) :
    uniformSurvival 1 2 p < 1 := by
  linarith [(footnote_26_inefficient hp).2]

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The expected-externality mechanism (footnote 29)

Tirole, *The Theory of the Firm*, §1.3, footnote 29, p. 24 (Arrow 1979; d'Aspremont and
Gérard-Varet 1979).

The buyer's value `v` and the supplier's cost `c` are independent, with distributions `μ_v` and
`μ_c` (Tirole: densities `f` on `[v̲, v̄]` and `g` on `[c̲, c̄]`; any probability measures with
integrable values are allowed here). The parties announce `ṽ`, `c̃` to a third party; trade occurs
iff `ṽ ≥ c̃`, and the buyer pays the supplier
`p(ṽ, c̃) = ∫_{c̲}^{ṽ} w g(w) dw - ∫_{v̲}^{c̃} b f(b) db + constant`,
unconditionally on trade. Truth-telling is a Bayesian equilibrium (`footnote_29_buyer`,
`footnote_29_seller`), so the mechanism is efficient (`footnote_29_efficient`), and it is
budget-balanced by construction.

For general measures the two integrals are `A(ṽ) = E_c[c 1{c ≤ ṽ}]` and `B(c̃) = E_v[v 1{v < c̃}]`
(the strict inequality matters only for atoms). The payoffs are interim expected payoffs; the
expectation `E_c B(c)` (resp. `E_v A(v)`) of the term of the payment that does not depend on a
party's own announcement enters as a constant `EB` (resp. `EA`).
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- `A(ṽ) = ∫_{c̲}^{ṽ} w g(w) dw = E_c[c 1{c ≤ ṽ}]`. -/
noncomputable def agvA (μc : Measure ℝ) (vt : ℝ) : ℝ := ∫ c, (if c ≤ vt then c else 0) ∂μc

/-- `B(c̃) = ∫_{v̲}^{c̃} b f(b) db = E_v[v 1{v < c̃}]`. -/
noncomputable def agvB (μv : Measure ℝ) (ct : ℝ) : ℝ := ∫ v, (if v < ct then v else 0) ∂μv

/-- The buyer's interim expected payoff when his value is `v`, he announces `ṽ` and the supplier
reports truthfully: `v P(c ≤ ṽ) - E_c p(ṽ, c) = v P(c ≤ ṽ) - A(ṽ) + E_c B(c) - k`. -/
noncomputable def agvBuyer (μc : Measure ℝ) (EB k v vt : ℝ) : ℝ :=
  v * (∫ c, (if c ≤ vt then (1 : ℝ) else 0) ∂μc) - (agvA μc vt - EB + k)

/-- The supplier's interim expected payoff when his cost is `c`, he announces `c̃` and the buyer
reports truthfully: `E_v p(v, c̃) - c P(v ≥ c̃) = E_v A(v) - B(c̃) + k - c P(v ≥ c̃)`. -/
noncomputable def agvSeller (μv : Measure ℝ) (EA k c ct : ℝ) : ℝ :=
  EA - agvB μv ct + k - c * ∫ v, (if ct ≤ v then (1 : ℝ) else 0) ∂μv

/-- **Footnote 29** (Tirole, p. 24): truth-telling is optimal for the buyer. For every value `v`
and announcement `ṽ`, `agvBuyer v ṽ ≤ agvBuyer v v`: the buyer's payoff, up to a constant, is
`E_c[(v - c) 1{c ≤ ṽ}]`, which is maximized by trading exactly when `c ≤ v`. -/
theorem footnote_29_buyer {μc : Measure ℝ} [IsProbabilityMeasure μc]
    (hc : Integrable (fun c : ℝ => c) μc) (EB k v vt : ℝ) :
    agvBuyer μc EB k v vt ≤ agvBuyer μc EB k v v := by
  have hint1 : ∀ t : ℝ, Integrable (fun c : ℝ => if c ≤ t then (1 : ℝ) else 0) μc := by
    intro t
    refine (integrable_const (1 : ℝ)).mono ?_ (Filter.Eventually.of_forall fun c => ?_)
    · exact (Measurable.ite measurableSet_Iic measurable_const
        measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hint2 : ∀ t : ℝ, Integrable (fun c : ℝ => if c ≤ t then c else 0) μc := by
    intro t
    refine hc.mono ?_ (Filter.Eventually.of_forall fun c => ?_)
    · exact (Measurable.ite measurableSet_Iic measurable_id measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have key : ∀ t, agvBuyer μc EB k v t =
      (∫ c, (if c ≤ t then v - c else 0) ∂μc) + EB - k := by
    intro t
    have : (fun c : ℝ => if c ≤ t then v - c else 0) =
        fun c => v * (if c ≤ t then (1 : ℝ) else 0) - (if c ≤ t then c else 0) := by
      funext c; split_ifs <;> ring
    unfold agvBuyer agvA
    rw [this, integral_sub ((hint1 t).const_mul v) (hint2 t), integral_const_mul]
    ring
  rw [key, key]
  have hi : ∀ t, Integrable (fun c : ℝ => if c ≤ t then v - c else 0) μc := by
    intro t
    have : (fun c : ℝ => if c ≤ t then v - c else 0) =
        fun c => v * (if c ≤ t then (1 : ℝ) else 0) - (if c ≤ t then c else 0) := by
      funext c; split_ifs <;> ring
    rw [this]; exact ((hint1 t).const_mul v).sub (hint2 t)
  have : (∫ c, (if c ≤ vt then v - c else 0) ∂μc) ≤ ∫ c, (if c ≤ v then v - c else 0) ∂μc := by
    refine integral_mono (hi vt) (hi v) fun c => ?_
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith [not_le.mp h2]
    · linarith
    · exact le_rfl
  linarith

/-- **Footnote 29** (Tirole, p. 24): truth-telling is optimal for the supplier. For every cost `c`
and announcement `c̃`, `agvSeller c c̃ ≤ agvSeller c c`: up to a constant his payoff is
`-E_v[v 1{v < c̃} + c 1{v ≥ c̃}]`, and `v 1{v < c̃} + c 1{v ≥ c̃} ≥ min(v, c)`, with equality
for `c̃ = c`. -/
theorem footnote_29_seller {μv : Measure ℝ} [IsProbabilityMeasure μv]
    (hv : Integrable (fun v : ℝ => v) μv) (EA k c ct : ℝ) :
    agvSeller μv EA k c ct ≤ agvSeller μv EA k c c := by
  have hint1 : ∀ t : ℝ, Integrable (fun v : ℝ => if t ≤ v then (1 : ℝ) else 0) μv := by
    intro t
    refine (integrable_const (1 : ℝ)).mono ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Measurable.ite measurableSet_Ici measurable_const
        measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hint2 : ∀ t : ℝ, Integrable (fun v : ℝ => if v < t then v else 0) μv := by
    intro t
    refine hv.mono ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Measurable.ite measurableSet_Iio measurable_id measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have key : ∀ t, agvSeller μv EA k c t =
      EA + k - ∫ v, (if v < t then v else c) ∂μv := by
    intro t
    unfold agvSeller agvB
    have hsplit : (fun v : ℝ => if v < t then v else c) =
        fun v => (if v < t then v else 0) + c * (if t ≤ v then (1 : ℝ) else 0) := by
      funext v
      by_cases h : v < t
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hsplit, integral_add (hint2 t) ((hint1 t).const_mul c), integral_const_mul]
    ring
  rw [key, key]
  have hi : ∀ t, Integrable (fun v : ℝ => if v < t then v else c) μv := by
    intro t
    have hsplit : (fun v : ℝ => if v < t then v else c) =
        fun v => (if v < t then v else 0) + c * (if t ≤ v then (1 : ℝ) else 0) := by
      funext v
      by_cases h : v < t
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hsplit]; exact (hint2 t).add ((hint1 t).const_mul c)
  have : (∫ v, (if v < c then v else c) ∂μv) ≤ ∫ v, (if v < ct then v else c) ∂μv := by
    refine integral_mono (hi c) (hi ct) fun v => ?_
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith [not_lt.mp h2]
    · linarith [not_lt.mp h1]
    · exact le_rfl
  linarith

/-- **Footnote 29** (Tirole, p. 24): "it is efficient if the parties tell the truth": with
truthful announcements trade occurs iff `v ≥ c`, which yields every pair of types the efficient
surplus `max(v - c, 0)`; and the transfers balance (the buyer's payment is the supplier's
receipt). -/
theorem footnote_29_efficient (μc μv : Measure ℝ) (k v c : ℝ) :
    (if c ≤ v then v - c else 0) = max (v - c) 0 ∧
      (agvA μc v - agvB μv c + k) - (agvA μc v - agvB μv c + k) = 0 := by
  refine ⟨?_, sub_self _⟩
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_le.mp h])).symm

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Specific investment and the hold-up problem

Tirole, *The Theory of the Firm*, §1.3, pp. 24-26, with footnote 33.

* `claim_1_3_f`: the numerical example (`v = 3`, investment `I = 2` lowers cost from above `3` to
  `0`, Nash bargaining): the supplier does not invest although investing is socially desirable.
* `claim_1_3_g`: the Nash bargaining price `p(I) = [c(I) + v]/2` splits the gains evenly and the
  supplier's profit is `v/2 - c(I)/2 - I`.
* `claim_1_3_h`, `claim_1_3_i`: privately and socially optimal investments satisfy
  `-c'(I) = 2` and `-c'(I) = 1`; since `c` is convex, the privately optimal investment is
  strictly smaller ("the actual investment is suboptimal"). `holdUpExample` is an instance.
* Outside opportunities (p. 25): `claim_1_3_j` (the bargaining price and the supplier's payoff),
  `claim_1_3_k` (the first-order condition `-[c'(I) + λc'(λI)] = 2`; `λ = 1` gives `p = v` and
  the social optimum, `λ = 0` the no-outside-opportunity case), `claim_1_3_l` (outside
  opportunities raise the incentive to invest), `claim_1_3_m` (under a curvature condition the
  investment increases with `λ`; precise version of "as long as the curvature of the cost function
  is not too high"), with instance `claim_1_3_m_instance`.
* `claim_1_3_n`: a price fixed in advance ("no matter what") restores the social optimum.
* `claim_1_3_o`, `footnote_33`: when `v` and `c` are random but become common knowledge, the
  sequential authority mechanism in which the supplier chooses the price is efficient.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- The Nash bargaining price (Tirole, p. 25): gains from trade `v - c` are split evenly. -/
noncomputable def nashPrice (v c : ℝ) : ℝ := (v + c) / 2

/-- **Claim** (Tirole, §1.3, pp. 24-25). The numerical hold-up example: `v = 3`; investing
`I = 2` gives cost `0`, not investing gives a cost `c_h > 3`. Under Nash bargaining the price is
`1.5` when `c = 0`, so investing yields the supplier `-2 + 1.5 < 0`, while not investing yields
`0` (no gains from trade, no trade); yet investment yields net social gains `3 - 2 > 0`. -/
theorem claim_1_3_f {ch : ℝ} (hch : 3 < ch) :
    nashPrice 3 0 = 3 / 2 ∧ nashPrice 3 0 - 0 - 2 < 0 ∧ 3 - ch < 0 ∧ 0 < (3 - 0) - 2 := by
  refine ⟨by norm_num [nashPrice], by norm_num [nashPrice], by linarith, by norm_num⟩

/-- **Claim** (Tirole, §1.3, p. 25). The Nash price `p(I) = [c(I) + v]/2` satisfies
`v - p(I) = p(I) - c(I)`, and the supplier's profit is `p(I) - c(I) - I = v/2 - c(I)/2 - I`. -/
theorem claim_1_3_g (v cI I : ℝ) :
    v - nashPrice v cI = nashPrice v cI - cI ∧
      nashPrice v cI - cI - I = v / 2 - cI / 2 - I := by
  unfold nashPrice; constructor <;> ring

/-- An interior maximizer on an open set satisfies the first-order condition. -/
theorem holdUp_foc {g : ℝ → ℝ} {g' : ℝ} {D : Set ℝ} (hD : IsOpen D) {I : ℝ} (hI : I ∈ D)
    (hg : HasDerivAt g g' I) (hmax : ∀ J ∈ D, g J ≤ g I) : g' = 0 := by
  have h : IsLocalMax g I := Filter.eventually_of_mem (hD.mem_nhds hI) hmax
  exact h.hasDerivAt_eq_zero hg

/-- **Claim** (Tirole, §1.3, p. 25). If the investment `I ∈ D` (an open set of investment levels)
maximizes the supplier's profit `v/2 - c(I)/2 - I` over `D`, then `-c'(I) = 2`; if it maximizes
the social surplus `v - c(I) - I`, then `-c'(I) = 1`. -/
theorem claim_1_3_h {c dc : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hc : ∀ I ∈ D, HasDerivAt c (dc I) I) (v : ℝ) :
    (∀ I ∈ D, (∀ J ∈ D, v / 2 - c J / 2 - J ≤ v / 2 - c I / 2 - I) → -dc I = 2) ∧
      (∀ I ∈ D, (∀ J ∈ D, v - c J - J ≤ v - c I - I) → -dc I = 1) := by
  constructor
  · intro I hI hmax
    have hd : HasDerivAt (fun J => v / 2 - c J / 2 - J) (0 - dc I / 2 - 1) I :=
      (((hasDerivAt_const I (v / 2)).sub ((hc I hI).div_const 2)).sub (hasDerivAt_id I))
    have := holdUp_foc hD hI hd hmax
    linarith
  · intro I hI hmax
    have hd : HasDerivAt (fun J => v - c J - J) (0 - dc I - 1) I :=
      ((hasDerivAt_const I v).sub (hc I hI)).sub (hasDerivAt_id I)
    have := holdUp_foc hD hI hd hmax
    linarith

/-- **Claim** (Tirole, §1.3, p. 25). "Because `c` is convex (`-c'` is decreasing), the actual
(privately optimal) investment is suboptimal": if `c'` is strictly increasing on `D`, the private
and social optima `I_p`, `I_s ∈ D` satisfy `I_p < I_s`. -/
theorem claim_1_3_i {c dc : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hc : ∀ I ∈ D, HasDerivAt c (dc I) I) (hconv : StrictMonoOn dc D) (v : ℝ) {Ip Is : ℝ}
    (hIp : Ip ∈ D) (hIs : Is ∈ D)
    (hp : ∀ J ∈ D, v / 2 - c J / 2 - J ≤ v / 2 - c Ip / 2 - Ip)
    (hs : ∀ J ∈ D, v - c J - J ≤ v - c Is - Is) : Ip < Is := by
  have h1 := (claim_1_3_h hD hc v).1 Ip hIp hp
  have h2 := (claim_1_3_h hD hc v).2 Is hIs hs
  by_contra h
  have := hconv.monotoneOn hIs hIp (not_lt.mp h)
  linarith

/-- **Instance** of the hold-up model (Tirole, §1.3, p. 25): `v = 4`, `c(I) = 4e^{-I}` (decreasing
and strictly convex, `v ≥ c(0)`). The private optimum is `log 2` and the social optimum is
`log 4`, so the hypotheses of `claim_1_3_i` are met and `log 2 < log 4`. -/
theorem holdUpExample :
    (∀ J, 4 / 2 - 4 * Real.exp (-J) / 2 - J ≤
        4 / 2 - 4 * Real.exp (-Real.log 2) / 2 - Real.log 2) ∧
      (∀ J, 4 - 4 * Real.exp (-J) - J ≤ 4 - 4 * Real.exp (-Real.log 4) - Real.log 4) ∧
      Real.log 2 < Real.log 4 := by
  have key : ∀ a J : ℝ, 0 < a → a * Real.exp (-J) ≥ 1 - J + Real.log a := by
    intro a J ha
    have h := Real.add_one_le_exp (Real.log a - J)
    rw [Real.exp_sub, Real.exp_log ha] at h
    rw [Real.exp_neg, ← div_eq_mul_inv]
    linarith
  have e2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e4 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨fun J => ?_, fun J => ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · rw [e2]
    have := key 2 J (by norm_num)
    linarith
  · rw [e4]
    have := key 4 J (by norm_num)
    linarith

/-- The bargaining price with outside opportunities (Tirole, p. 25): the supplier's outside
payoff is `v - c(λI)`, and `v - p = [p - c(I)] - [v - c(λI)]`. -/
noncomputable def outsidePrice (v cI cLI : ℝ) : ℝ := v + (cI - cLI) / 2

/-- **Claim** (Tirole, §1.3, p. 25). The price `p = v + [c(I) - c(λI)]/2` is the unique solution of
`v - p = [p - c(I)] - [v - c(λI)]`, and the supplier's intertemporal payoff is
`p - c(I) - I = v - [c(I) + c(λI)]/2 - I`. -/
theorem claim_1_3_j (v cI cLI I : ℝ) :
    (∀ p, v - p = (p - cI) - (v - cLI) ↔ p = outsidePrice v cI cLI) ∧
      outsidePrice v cI cLI - cI - I = v - (cI + cLI) / 2 - I := by
  unfold outsidePrice
  refine ⟨fun p => ⟨fun h => by linarith, fun h => by rw [h]; ring⟩, by ring⟩

/-- **Claim** (Tirole, §1.3, p. 25). If `I ∈ D` maximizes the supplier's payoff
`v - [c(I) + c(λI)]/2 - I` over the open set `D` (with `c` differentiable at `I` and `λI`), then
`-[c'(I) + λc'(λI)] = 2`. With `λ = 1` the price is `v` and the condition is the social
`-c'(I) = 1`; with `λ = 0` it is the condition `-c'(I) = 2` without outside opportunities. -/
theorem claim_1_3_k {c dc : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {lam I v : ℝ} (hI : I ∈ D)
    (hcI : HasDerivAt c (dc I) I) (hcL : HasDerivAt c (dc (lam * I)) (lam * I))
    (hmax : ∀ J ∈ D, v - (c J + c (lam * J)) / 2 - J ≤ v - (c I + c (lam * I)) / 2 - I) :
    -(dc I + lam * dc (lam * I)) = 2 ∧
      (lam = 1 → outsidePrice v (c I) (c (lam * I)) = v ∧ -dc I = 1) ∧
      (lam = 0 → -dc I = 2) := by
  have hcomp : HasDerivAt (fun J => c (lam * J)) (dc (lam * I) * lam) I := by
    have hmul : HasDerivAt (fun x => lam * x) (lam * 1) I := (hasDerivAt_id' I).const_mul lam
    have := hcL.comp I hmul
    rw [mul_one] at this
    exact this
  have hd : HasDerivAt (fun J => v - (c J + c (lam * J)) / 2 - J)
      (0 - (dc I + dc (lam * I) * lam) / 2 - 1) I :=
    ((hasDerivAt_const I v).sub ((hcI.add hcomp).div_const 2)).sub (hasDerivAt_id I)
  have h0 := holdUp_foc hD hI hd hmax
  have hfoc : -(dc I + lam * dc (lam * I)) = 2 := by linarith
  refine ⟨hfoc, fun h1 => ?_, fun h0' => ?_⟩
  · subst h1
    refine ⟨by simp [outsidePrice], ?_⟩
    simp only [one_mul] at hfoc
    linarith
  · subst h0'
    simpa using hfoc

/-- **Claim** (Tirole, §1.3, p. 25). "The supplier has a higher incentive to invest than in the
absence of outside opportunities": with `c' < 0` and strictly increasing on `D`, if `I₀` solves
`-c'(I₀) = 2` and `I_λ` solves `-[c'(I_λ) + λc'(λI_λ)] = 2` with `λ > 0` (all points in `D`), then
`I₀ < I_λ`. -/
theorem claim_1_3_l {dc : ℝ → ℝ} {D : Set ℝ} (hneg : ∀ x ∈ D, dc x < 0)
    (hconv : StrictMonoOn dc D) {lam I₀ Il : ℝ} (hlam : 0 < lam) (h₀ : I₀ ∈ D) (hl : Il ∈ D)
    (hlI : lam * Il ∈ D) (hfoc₀ : -dc I₀ = 2) (hfocl : -(dc Il + lam * dc (lam * Il)) = 2) :
    I₀ < Il := by
  have : lam * dc (lam * Il) < 0 := mul_neg_of_pos_of_neg hlam (hneg _ hlI)
  by_contra h
  have := hconv.monotoneOn hl h₀ (not_lt.mp h)
  linarith

/-- **Claim** (Tirole, §1.3, p. 25), made precise. "For `λ` in `(0, 1)`, as long as the curvature
of the cost function is not too high, the investment increases with `λ`." Let `0 < λ₁ < λ₂`,
`c'` strictly increasing on `D`, and `Iᵢ` solve the first-order condition at `λᵢ`. If
`λ ↦ λc'(λI₁)` is lower at `λ₂` than at `λ₁` (the curvature condition: its derivative is
`c'(λI) + λI c''(λI) < 0`, i.e. `λI c''(λI) < -c'(λI)`), then `I₁ < I₂`. -/
theorem claim_1_3_m {dc : ℝ → ℝ} {D : Set ℝ} (hconv : StrictMonoOn dc D) {l₁ l₂ I₁ I₂ : ℝ}
    (hl₂ : 0 < l₂) (h₁ : I₁ ∈ D) (h₂ : I₂ ∈ D) (h₁' : l₂ * I₁ ∈ D) (h₂' : l₂ * I₂ ∈ D)
    (hfoc₁ : -(dc I₁ + l₁ * dc (l₁ * I₁)) = 2) (hfoc₂ : -(dc I₂ + l₂ * dc (l₂ * I₂)) = 2)
    (hcurv : l₂ * dc (l₂ * I₁) < l₁ * dc (l₁ * I₁)) : I₁ < I₂ := by
  by_contra h
  replace h := not_lt.mp h
  have a1 := hconv.monotoneOn h₂ h₁ h
  have a2 := hconv.monotoneOn h₂' h₁' (mul_le_mul_of_nonneg_left h hl₂.le)
  have a3 : l₂ * dc (l₂ * I₂) ≤ l₂ * dc (l₂ * I₁) := mul_le_mul_of_nonneg_left a2 hl₂.le
  linarith

/-- **Instance** of `claim_1_3_m` (Tirole, §1.3, p. 25): `c(I) = 4 - 4I + I²/2` on
`D = (0, 4)` (so `c' = I - 4 < 0`, `c'' = 1 > 0`), `λ₁ = 1/4`, `λ₂ = 1/2`. The first-order
conditions give `I₁ = 48/17 < I₂ = 16/5`, and the curvature condition holds. -/
theorem claim_1_3_m_instance :
    let dc : ℝ → ℝ := fun I => I - 4
    StrictMonoOn dc (Set.Ioo 0 4) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 4, dc x < 0) ∧
      -(dc (48 / 17) + 1 / 4 * dc (1 / 4 * (48 / 17))) = 2 ∧
      -(dc (16 / 5) + 1 / 2 * dc (1 / 2 * (16 / 5))) = 2 ∧
      1 / 2 * dc (1 / 2 * (48 / 17)) < 1 / 4 * dc (1 / 4 * (48 / 17)) ∧
      (48 / 17 : ℝ) ∈ Set.Ioo 0 4 ∧ (16 / 5 : ℝ) ∈ Set.Ioo 0 4 ∧
      (1 / 2 * (48 / 17) : ℝ) ∈ Set.Ioo 0 4 ∧ (1 / 2 * (16 / 5) : ℝ) ∈ Set.Ioo 0 4 ∧
      (48 / 17 : ℝ) < 16 / 5 := by
  intro dc
  refine ⟨fun x _ y _ hxy => by simp only [dc]; linarith, fun x hx => by
    simp only [dc]; linarith [hx.2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [dc, Set.mem_Ioo]

/-- **Claim** (Tirole, §1.3, p. 26). With a price `p̄` fixed in advance and trade "no matter
what", the supplier's payoff `p̄ - c(I) - I` and the social surplus `v - c(I) - I` differ by a
constant, so they have the same maximizers: the dependence of `p` on `I` is eliminated and the
investment is socially optimal. -/
theorem claim_1_3_n (c : ℝ → ℝ) (v pbar I : ℝ) :
    (∀ J, pbar - c J - J ≤ pbar - c I - I) ↔ (∀ J, v - c J - J ≤ v - c I - I) :=
  ⟨fun h J => by linarith [h J], fun h J => by linarith [h J]⟩

/-- **Claim** (Tirole, §1.3, p. 26). Ex post, when `v` and `c` are common knowledge and the
supplier chooses the price (the buyer accepts iff `p ≤ v`), offering `p = v` is optimal and
yields the supplier `max(v - c, 0)`, all the gains from trade. -/
theorem claim_1_3_o (v c : ℝ) :
    (∀ p, (if p ≤ v then p - c else 0) ≤ max (v - c) 0) ∧
      (if v ≤ v then v - c else 0) = v - c := by
  refine ⟨fun p => ?_, by simp⟩
  split_ifs with h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

/-- **Footnote 33** (Tirole, p. 26). Let the distribution `P I` of `(v, c)` depend on the
supplier's investment `I`. Under the supplier-authority mechanism (`p(v, c) = v` whenever
`v ≥ c`), the supplier's program
`max_I ∫∫_{v ≥ c} [p(v, c) - c] dP_I - I` coincides with the social program
`max_I E_I[max(v - c, 0)] - I`; hence the supplier chooses the socially optimal investment. -/
theorem footnote_33 (P : ℝ → Measure (ℝ × ℝ)) (I : ℝ) :
    (∫ z, (if z.2 ≤ z.1 then z.1 - z.2 else 0) ∂(P I)) - I =
      (∫ z, max (z.1 - z.2) 0 ∂(P I)) - I := by
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_le.mp h])).symm

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 1: quality-enhancing specific investment

Tirole, *The Theory of the Firm*, Exercise 1, pp. 26-27 (answer p. 55).

The supplier's ex ante investment `I ≥ 0` raises the buyer's value to `v(I) = 3I - I²/2`. The
production cost is a constant `c < 1/2`; the supplier's surplus is `p - c - I`.

* `exercise_1_i`: the efficient investment is `I* = 2` (unique).
* `exercise_1_ii`: with ex post Nash bargaining the supplier invests `I = 1` (unique optimum,
  profitable since `c < 1/2`), which is suboptimal; the investment confers on the buyer a positive
  externality (half of the marginal gains).
* `exercise_1_iii`, `exercise_1_iii_sell`: if the buyer has the right to buy at a given price
  `p`, the supplier invests efficiently if and only if `p = v(2) = 4`; if the supplier has the
  right (obligation-free option) to sell at a given price, investment is nil.
* `exercise_1_iv`: if the supplier chooses the price ex post, investment is efficient.
-/

namespace TIO.TheoryOfTheFirm

/-- The buyer's ex post value `v(I) = 3I - I²/2` in Exercise 1 (Tirole, p. 26). -/
noncomputable def ex1Value (I : ℝ) : ℝ := 3 * I - I ^ 2 / 2

/-- **Exercise 1(i)** (Tirole, p. 26). The efficient investment maximizes `v(I) - c - I`; it is
`I* = 2`, the unique maximizer. -/
theorem exercise_1_i (c : ℝ) :
    (∀ I, ex1Value I - c - I ≤ ex1Value 2 - c - 2) ∧
      ∀ I, ex1Value I - c - I = ex1Value 2 - c - 2 → I = 2 := by
  have key : ∀ I, ex1Value I - c - I = ex1Value 2 - c - 2 - (I - 2) ^ 2 / 2 := by
    intro I; unfold ex1Value; ring
  refine ⟨fun I => by rw [key I]; nlinarith [sq_nonneg (I - 2)], fun I h => ?_⟩
  rw [key I] at h
  have : (I - 2) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The supplier's payoff under ex post Nash bargaining (Tirole, Exercise 1(ii)): if
`v(I) ≥ c` the parties trade at `p = [v(I) + c]/2`, otherwise there is no trade; the investment
`I` is sunk. -/
noncomputable def ex1NashPayoff (c I : ℝ) : ℝ :=
  if c ≤ ex1Value I then (ex1Value I + c) / 2 - c - I else -I

/-- **Exercise 1(ii)** (Tirole, pp. 26, 55). Under ex post Nash bargaining the supplier's unique
optimal investment on `I ≥ 0` is `I = 1 < I* = 2`, with profit `1/4 - c/2 > 0` (investing is
profitable because `c < 1/2`). The investment confers a positive externality on the buyer, whose
surplus `v(I) - p(I) = [v(I) - c]/2` rises by half of the marginal value: it is strictly
increasing in `I` on `[0, 3]`. -/
theorem exercise_1_ii {c : ℝ} (hc : c < 1 / 2) :
    (∀ I, 0 ≤ I → ex1NashPayoff c I ≤ ex1NashPayoff c 1) ∧
      (∀ I, 0 ≤ I → ex1NashPayoff c I = ex1NashPayoff c 1 → I = 1) ∧
      ex1NashPayoff c 1 = 1 / 4 - c / 2 ∧ 0 < ex1NashPayoff c 1 ∧ (1 : ℝ) < 2 ∧
      StrictMonoOn (fun I => ex1Value I - (ex1Value I + c) / 2) (Set.Icc 0 3) := by
  have h1 : ex1NashPayoff c 1 = 1 / 4 - c / 2 := by
    have hle : c ≤ 3 * 1 - 1 ^ 2 / 2 := by norm_num; linarith
    unfold ex1NashPayoff ex1Value
    simp only [hle, ↓reduceIte]
    ring
  have key : ∀ I, (ex1Value I + c) / 2 - c - I = 1 / 4 - c / 2 - (I - 1) ^ 2 / 4 := by
    intro I; unfold ex1Value; ring
  refine ⟨fun I hI => ?_, fun I hI h => ?_, h1, by rw [h1]; linarith, by norm_num, ?_⟩
  · rw [h1]
    unfold ex1NashPayoff
    split_ifs
    · rw [key]; nlinarith [sq_nonneg (I - 1)]
    · linarith
  · rw [h1] at h
    unfold ex1NashPayoff at h
    split_ifs at h
    · rw [key] at h
      have : (I - 1) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · linarith
  · intro x hx y hy hxy
    simp only [ex1Value]
    nlinarith [hx.1, hy.2]

/-- The supplier's payoff when the buyer has the right to buy at the price `p` fixed ex ante
(Tirole, Exercise 1(iii)): the buyer buys iff `v(I) ≥ p`. -/
noncomputable def ex1OptionPayoff (p c I : ℝ) : ℝ := if p ≤ ex1Value I then p - c - I else -I

/-- **Exercise 1(iii)** (Tirole, pp. 26-27, 55). If the buyer has the right to buy at a given
price `p > c`, the efficient investment `I* = 2` is an optimal choice of the supplier (over
`I ≥ 0`) if and only if `p = v(2) = 4`; it then yields the supplier `2 - c > 0`. (For `p < 4`
the supplier invests less than `2` or nothing; Tirole's answer omits the case `p > 4`, in which
`I = 2` is not optimal either.) -/
theorem exercise_1_iii {p c : ℝ} (hpc : c < p) (hc : c < 1 / 2) :
    (∀ I, 0 ≤ I → ex1OptionPayoff p c I ≤ ex1OptionPayoff p c 2) ↔ p = 4 := by
  have hv2 : ex1Value 2 = 4 := by norm_num [ex1Value]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- an investment slightly below `2` already triggers the purchase
      set δ := min 1 ((4 - p) / 2) with hδ
      have hδpos : 0 < δ := lt_min one_pos (by linarith)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ (4 - p) / 2 := min_le_right _ _
      have hbuy : p ≤ ex1Value (2 - δ) := by
        unfold ex1Value; nlinarith
      have := h (2 - δ) (by linarith)
      unfold ex1OptionPayoff at this
      rw [hv2] at this
      simp only [hbuy, hlt.le, ↓reduceIte] at this
      linarith
    · have := h 0 le_rfl
      unfold ex1OptionPayoff at this
      rw [hv2] at this
      simp only [not_le.mpr hgt, ↓reduceIte] at this
      have h0 : ex1Value 0 = 0 := by norm_num [ex1Value]
      rw [h0] at this
      split_ifs at this <;> linarith
  · rintro rfl I hI
    unfold ex1OptionPayoff
    rw [hv2]
    simp only [le_refl, ↓reduceIte]
    split_ifs with h
    · -- buying requires `v(I) ≥ 4`, which forces `I ≥ 2`
      have : 2 ≤ I := by
        unfold ex1Value at h; nlinarith [sq_nonneg (I - 2)]
      linarith
    · linarith

/-- **Exercise 1(iii)** (Tirole, pp. 27, 55), second part. If the supplier has the right to sell
at a given price `p` (the buyer must buy), the supplier's payoff `p - c - I` does not depend on
the value created, and investment is nil: `I = 0` is the unique optimum on `I ≥ 0`. -/
theorem exercise_1_iii_sell (p c : ℝ) :
    (∀ I, 0 ≤ I → p - c - I ≤ p - c - 0) ∧ ∀ I, 0 ≤ I → p - c - I = p - c - 0 → I = 0 :=
  ⟨fun I hI => by linarith, fun I _ h => by linarith⟩

/-- **Exercise 1(iv)** (Tirole, pp. 27, 55). If the supplier chooses the price ex post, he offers
`p = v(I)` (optimal against a buyer who accepts iff `p ≤ v(I)`) and his payoff is
`v(I) - c - I`, so he chooses the efficient investment `I* = 2`. -/
theorem exercise_1_iv (c : ℝ) :
    (∀ I q, (if q ≤ ex1Value I then q - c else 0) ≤ max (ex1Value I - c) 0) ∧
      ∀ I, ex1Value I - c - I ≤ ex1Value 2 - c - 2 := by
  refine ⟨fun I q => ?_, (exercise_1_i c).1⟩
  split_ifs with h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The firm as an incomplete contract: authority

Tirole, *The Theory of the Firm*, §1.4, pp. 30-33 (the Grossman-Hart-Moore analysis).

* `claim_1_4_a`: authority changes the status quo of renegotiation. With Nash bargaining over
  the gains from moving from party 1's preferred decision `d₁*` to the efficient decision `d*`,
  the final payoffs are `Bᵢ = Bᵢ(d₁*) + ½[B₁(d*) + B₂(d*) - B₁(d₁*) - B₂(d₁*)]`.
* `claim_1_4_b`: party 1 benefits from having authority: `B₁(d₁*) - B₂(d₁*) ≥ B₁(d₂*) - B₂(d₂*)`,
  and hence party 1's final payoff is at least as high under its own authority.
* The example (pp. 31-33): the buyer invests `x` (the probability that a quality improvement worth
  `v` to him is valuable, at cost `x²/2`); the supplier's cost of the improvement is `c > 0`.
  `claim_1_4_c` (social optimum `x* = v - c`, `W* = (v - c)²/2`), `claim_1_4_d` (unconstrained
  bargaining: `x^B = x*/2`, `W^B = 3W*/4`), `claim_1_4_e` (supplier control is equivalent to
  bargaining), `claim_1_4_f` (buyer control: `x^BC = v - c/2 > x*`,
  `W^BC = ½(v - c/2)(v - 3c/2)`; the buyer overinvests), and `claim_1_4_g` (with `c = 0` buyer
  control is efficient and supplier control is not; with `v = c > 0` supplier control is optimal
  and buyer control yields a negative joint surplus).
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §1.4, pp. 30-31). With authority to party 1, the transfer `t` from party 2
to party 1 that splits the renegotiation gains evenly,
`[B₁(d*) + t] - B₁(d₁*) = [B₂(d*) - t] - B₂(d₁*)`, gives the final payoffs
`B₁(d*) + t = B₁(d₁*) + ½[…]` and `B₂(d*) - t = B₂(d₁*) + ½[…]`. Decisions range over an
arbitrary type `δ` (Tirole's set `D`). -/
theorem claim_1_4_a {δ : Type*} (B₁ B₂ : δ → ℝ) (d1 dstar : δ) (t : ℝ)
    (ht : (B₁ dstar + t) - B₁ d1 = (B₂ dstar - t) - B₂ d1) :
    B₁ dstar + t = B₁ d1 + (B₁ dstar + B₂ dstar - B₁ d1 - B₂ d1) / 2 ∧
      B₂ dstar - t = B₂ d1 + (B₁ dstar + B₂ dstar - B₁ d1 - B₂ d1) / 2 := by
  constructor <;> linarith

/-- **Claim** (Tirole, §1.4, p. 31). "Party 1 benefits from having authority": if `d₁*`
maximizes `B₁` and `d₂*` maximizes `B₂`, then `B₁(d₁*) - B₂(d₁*) ≥ B₁(d₂*) - B₂(d₂*)`; therefore,
for any efficient `d*`, party 1's final payoff after renegotiation is at least as high when it
holds authority (status quo `d₁*`) as when party 2 does (status quo `d₂*`). -/
theorem claim_1_4_b {δ : Type*} (B₁ B₂ : δ → ℝ) {d1 d2 : δ} (h1 : ∀ d, B₁ d ≤ B₁ d1)
    (h2 : ∀ d, B₂ d ≤ B₂ d2) (dstar : δ) :
    B₁ d2 - B₂ d2 ≤ B₁ d1 - B₂ d1 ∧
      B₁ d2 + (B₁ dstar + B₂ dstar - B₁ d2 - B₂ d2) / 2 ≤
        B₁ d1 + (B₁ dstar + B₂ dstar - B₁ d1 - B₂ d1) / 2 := by
  have a := h1 d2
  have b := h2 d1
  constructor <;> linarith

/-- The expected joint surplus `W(x) = x(v - c) - x²/2` when the buyer invests `x` and the
improvement is made exactly when it is efficient (Tirole, p. 32). -/
noncomputable def ghmSurplus (v c x : ℝ) : ℝ := x * (v - c) - x ^ 2 / 2

/-- **Claim** (Tirole, §1.4, p. 32). The social optimum: `x* = v - c` uniquely maximizes
`W(x) = x(v - c) - x²/2`, and `W* = (v - c)²/2`. -/
theorem claim_1_4_c (v c : ℝ) :
    (∀ x, ghmSurplus v c x ≤ ghmSurplus v c (v - c)) ∧
      (∀ x, ghmSurplus v c x = ghmSurplus v c (v - c) → x = v - c) ∧
      ghmSurplus v c (v - c) = (v - c) ^ 2 / 2 := by
  have key : ∀ x, ghmSurplus v c x = (v - c) ^ 2 / 2 - (x - (v - c)) ^ 2 / 2 := by
    intro x; unfold ghmSurplus; ring
  have hstar : ghmSurplus v c (v - c) = (v - c) ^ 2 / 2 := by rw [key]; ring
  refine ⟨fun x => by rw [key x, hstar]; nlinarith [sq_nonneg (x - (v - c))], fun x h => ?_,
    hstar⟩
  rw [key x, hstar] at h
  have : (x - (v - c)) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The buyer's expected payoff under unconstrained bargaining (Tirole, p. 32): trade iff
`v > c`, each party gets `(v - c)/2`. -/
noncomputable def ghmBargainPayoff (v c x : ℝ) : ℝ := x * (v - c) / 2 - x ^ 2 / 2

/-- **Claim** (Tirole, §1.4, p. 32). Under unconstrained bargaining the buyer's unique optimal
investment is `x^B = (v - c)/2 = x*/2`, and the joint surplus is
`W^B = 3(v - c)²/8 = 3W*/4`: underinvestment. -/
theorem claim_1_4_d (v c : ℝ) :
    (∀ x, ghmBargainPayoff v c x ≤ ghmBargainPayoff v c ((v - c) / 2)) ∧
      (∀ x, ghmBargainPayoff v c x = ghmBargainPayoff v c ((v - c) / 2) → x = (v - c) / 2) ∧
      ghmSurplus v c ((v - c) / 2) = 3 * (v - c) ^ 2 / 8 ∧
      ghmSurplus v c ((v - c) / 2) = 3 / 4 * ghmSurplus v c (v - c) := by
  have key : ∀ x, ghmBargainPayoff v c x = (v - c) ^ 2 / 8 - (x - (v - c) / 2) ^ 2 / 2 := by
    intro x; unfold ghmBargainPayoff; ring
  have hB : ghmBargainPayoff v c ((v - c) / 2) = (v - c) ^ 2 / 8 := by rw [key]; ring
  refine ⟨fun x => by rw [key x, hB]; nlinarith [sq_nonneg (x - (v - c) / 2)],
    fun x h => ?_, by unfold ghmSurplus; ring, by unfold ghmSurplus; ring⟩
  rw [key x, hB] at h
  have : (x - (v - c) / 2) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The buyer's ex post payoff in the state where the improvement is worth `val ∈ {0, v}` to him
under supplier control (Tirole, p. 32): the status quo is "no improvement" (the less costly
action for the supplier); if `val > c` the parties renegotiate and split `val - c` evenly. -/
noncomputable def ghmSCExPost (c val : ℝ) : ℝ := if c < val then (val - c) / 2 else 0

/-- The buyer's ex post payoff under unconstrained bargaining: trade (the improvement) iff
`val > c`, with an even split. -/
noncomputable def ghmBargainExPost (c val : ℝ) : ℝ := if c < val then (val - c) / 2 else 0

/-- **Claim** (Tirole, §1.4, p. 32). Supplier control is equivalent to unconstrained bargaining:
the status quo is the same, so the buyer's ex post payoff, and hence his investment and the joint
surplus, are the same (`x^SC = x^B`, `W^SC = W^B`). With `v > c` the buyer's expected payoff is
the bargaining payoff `x(v - c)/2 - x²/2`. -/
theorem claim_1_4_e {v c : ℝ} (hvc : c < v) (hc : 0 < c) (x : ℝ) :
    ghmSCExPost c = ghmBargainExPost c ∧
      x * ghmSCExPost c v + (1 - x) * ghmSCExPost c 0 - x ^ 2 / 2 = ghmBargainPayoff v c x := by
  refine ⟨rfl, ?_⟩
  unfold ghmSCExPost ghmBargainPayoff
  simp only [hvc, ↓reduceIte, not_lt.mpr hc.le]
  ring

/-- The buyer's expected payoff under buyer control (Tirole, p. 32): with value `v` he imposes the
improvement and gets `v`; with value `0` the status quo (improvement) is inefficient and
renegotiation splits the saving `c`, so he gets `c/2`. -/
noncomputable def ghmBCPayoff (v c x : ℝ) : ℝ := x * v + (1 - x) * (c / 2) - x ^ 2 / 2

/-- **Claim** (Tirole, §1.4, pp. 32-33). Under buyer control the buyer's unique optimal
investment is `x^BC = v - c/2`, which exceeds `x* = v - c` when `c > 0` (overinvestment: he does
not internalize the production cost), and the joint surplus is
`W^BC = ½(v - c/2)(v - 3c/2)`. -/
theorem claim_1_4_f (v c : ℝ) :
    (∀ x, ghmBCPayoff v c x ≤ ghmBCPayoff v c (v - c / 2)) ∧
      (∀ x, ghmBCPayoff v c x = ghmBCPayoff v c (v - c / 2) → x = v - c / 2) ∧
      (0 < c → v - c < v - c / 2) ∧
      ghmSurplus v c (v - c / 2) = (v - c / 2) * (v - 3 * c / 2) / 2 := by
  have key : ∀ x, ghmBCPayoff v c x =
      ghmBCPayoff v c (v - c / 2) - (x - (v - c / 2)) ^ 2 / 2 := by
    intro x; unfold ghmBCPayoff; ring
  refine ⟨fun x => by rw [key x]; nlinarith [sq_nonneg (x - (v - c / 2))], fun x h => ?_,
    fun hc => by linarith, by unfold ghmSurplus; ring⟩
  rw [key x] at h
  have : (x - (v - c / 2)) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Claim** (Tirole, §1.4, p. 33). "It may be optimal to give the authority to the buyer or to
the supplier." When `c = 0` (and `v > 0`) buyer control is socially efficient (`x^BC = x*`) while
supplier control is not (`W^SC < W*`). When `v = c > 0` no investment is optimal and supplier
control (or bargaining) attains it (`W^SC = W* = 0`), whereas buyer control encourages investment
and yields a negative joint surplus. -/
theorem claim_1_4_g :
    (∀ v : ℝ, 0 < v → v - 0 / 2 = v - 0 ∧
        ghmSurplus v 0 ((v - 0) / 2) < ghmSurplus v 0 (v - 0)) ∧
      ∀ c : ℝ, 0 < c → ghmSurplus c c (c - c) = 0 ∧ ghmSurplus c c ((c - c) / 2) = 0 ∧
        0 < c - c / 2 ∧ ghmSurplus c c (c - c / 2) < 0 := by
  refine ⟨fun v hv => ⟨by ring, ?_⟩, fun c hc => ⟨by simp [ghmSurplus], by simp [ghmSurplus],
    by linarith, ?_⟩⟩
  · unfold ghmSurplus; nlinarith
  · unfold ghmSurplus; nlinarith

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The basic incentive problem: optimal risk sharing and Example 1

Tirole, *The Theory of the Firm*, §2.1, pp. 35-39, with footnotes 64-66 and 69-72.

* `claim_2_1_a`: optimal risk sharing with a finite number of profit levels: at an efficient
  contract the strictly risk-averse party is fully insured (`u'(wᵢ) = 1/λ` forces a constant
  wage; we prove directly that any non-constant contract is dominated).
* Example 1 (two profit levels `Π₁ < Π₂`, two efforts; the manager's utility is `u(w - Φ)` when he
  works and `u(w)` when he shirks): `claim_2_1_b` (observable effort: optimal insurance, the wage
  bills `w₀` and `w₀ + Φ`), `eq_2` (high effort is optimal iff `(x - y)(Π₂ - Π₁) > Φ`),
  `footnote_65` (the incentive constraint (3) forces `w₂ > w₁`), `footnote_66` (Figure 3: under
  (4') the expected wage bill exceeds `w₀ + Φ`; weakly for concave `u`, strictly for strictly
  concave `u`), `claim_2_1_c` (the full-information wage induces low effort under
  unobservability).
* `claim_2_1_d` (CARA utility): both constraints (3) and (4) bind at an optimum, the corrected
  version of "it is easily seen that both constraints are binding" (see docs/corrections.md).
* `claim_2_1_e`: an instance in which (2) holds but the shareholders prefer low effort when effort
  is unobservable.
* `claim_2_1_f`: observable but unverifiable performance with many agents: committing to pay `w₂`
  to a fixed number of agents makes the total bill independent of the principal's reports.
* `claim_2_1_g`, `claim_2_1_h`: limited punishment `wᵢ ≥ w₀`: the participation constraint is
  slack (managerial rent); with CARA utility the optimal contract is `w₁ = w₀` with (3) binding.
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §2.1, p. 36). Optimal risk sharing. Let profit take the values `Πᵢ` with
probabilities `pᵢ > 0`, the shareholders be risk neutral, and the manager's utility `u` be
continuous, strictly increasing and strictly concave (fn. 64). If the wages `wᵢ` maximize
`∑ pᵢ (Πᵢ - wᵢ)` subject to `∑ pᵢ u(wᵢ) ≥ U₀`, then the manager is fully insured: all `wᵢ` are
equal (the first-order condition `u'(wᵢ) = 1/λ`). -/
theorem claim_2_1_a {n : ℕ} {prob prof : Fin n → ℝ} (hp : ∀ i, 0 < prob i)
    (hp1 : ∑ i, prob i = 1) {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    (hconc : StrictConcaveOn ℝ Set.univ u) {U₀ : ℝ} {w : Fin n → ℝ}
    (hw : U₀ ≤ ∑ i, prob i * u (w i))
    (hopt : ∀ w' : Fin n → ℝ, U₀ ≤ ∑ i, prob i * u (w' i) →
      ∑ i, prob i * (prof i - w' i) ≤ ∑ i, prob i * (prof i - w i)) :
    ∀ i j, w i = w j := by
  by_contra hne
  push Not at hne
  obtain ⟨j, k, hjk⟩ := hne
  set m := ∑ i, prob i * w i with hm
  set U := ∑ i, prob i * u (w i) with hU
  have hjensen : U < u m := by
    have := (hconc.lt_map_sum_iff_of_pos (t := Finset.univ) (w := prob) (p := w)
      (fun i _ => hp i) hp1 (fun i _ => Set.mem_univ _)).2
      ⟨j, Finset.mem_univ _, k, Finset.mem_univ _, hjk⟩
    simpa [smul_eq_mul] using this
  -- the minimum wage gives utility below `U`
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ w ⟨j, Finset.mem_univ _⟩
  have hlow : u (w i₀) ≤ U := by
    calc u (w i₀) = ∑ i, prob i * u (w i₀) := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ U := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hmono.monotone (hi₀ i (Finset.mem_univ _))) (hp i).le
  have hle : w i₀ ≤ m := by
    by_contra h
    exact absurd (hmono (not_le.mp h)) (not_lt.mpr (hlow.trans hjensen.le))
  obtain ⟨c, hc, huc⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlow, hjensen.le⟩
  have hcm : c < m := lt_of_le_of_ne hc.2 (fun h => by rw [h] at huc; linarith)
  have hfeas : U₀ ≤ ∑ i, prob i * u ((fun _ => c) i) := by
    simp only
    rw [← Finset.sum_mul, hp1, one_mul, huc]
    exact hw
  have := hopt (fun _ => c) hfeas
  have e1 : ∑ i, prob i * (prof i - (fun _ => c) i) = ∑ i, prob i * prof i - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have e2 : ∑ i, prob i * (prof i - w i) = ∑ i, prob i * prof i - m := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm]
  rw [e1, e2] at this
  linarith

/-- The manager's incentive constraint (3) of Example 1 (Tirole, p. 37): working (`Π₂` with
probability `x`, disutility `Φ` in money) is preferred to shirking (`Π₂` with probability `y`). -/
def Ex1IC (u : ℝ → ℝ) (x y Φ w₁ w₂ : ℝ) : Prop :=
  y * u w₂ + (1 - y) * u w₁ ≤ x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ)

/-- The participation constraint (4) of Example 1 (Tirole, p. 37). -/
def Ex1PC (u : ℝ → ℝ) (x Φ w₀ w₁ w₂ : ℝ) : Prop :=
  u w₀ ≤ x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ)

/-- **Claim** (Tirole, §2.1, p. 37). With observable effort the contract calls for full insurance.
For any wages satisfying the participation constraint at effort level "work",
`x u(w₂ - Φ) + (1 - x) u(w₁ - Φ) ≥ u(w₀)`, the expected wage is at least `w₀ + Φ` (attained by
`w₁ = w₂ = w₀ + Φ`); at "shirk", `y u(w₂) + (1 - y) u(w₁) ≥ u(w₀)` forces an expected wage at
least `w₀` (attained by `w₁ = w₂ = w₀`). Here `u` is strictly increasing and concave. -/
theorem claim_2_1_b {u : ℝ → ℝ} (hmono : StrictMono u) (hconc : ConcaveOn ℝ Set.univ u)
    {x Φ w₀ w₁ w₂ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (u w₀ ≤ x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) → w₀ + Φ ≤ x * w₂ + (1 - x) * w₁) ∧
      (u w₀ ≤ x * u w₂ + (1 - x) * u w₁ → w₀ ≤ x * w₂ + (1 - x) * w₁) := by
  have jensen : ∀ a b : ℝ, x * u a + (1 - x) * u b ≤ u (x * a + (1 - x) * b) := fun a b =>
    hconc.2 (Set.mem_univ a) (Set.mem_univ b) hx0 (by linarith) (by ring)
  constructor
  · intro h
    have := jensen (w₂ - Φ) (w₁ - Φ)
    have h2 := hmono.le_iff_le.1 (h.trans this)
    linarith
  · intro h
    exact hmono.le_iff_le.1 (h.trans (jensen w₂ w₁))

/-- **Equation (2)** (Tirole, §2.1, p. 37). With observable effort, demanding high effort (profit
`xΠ₂ + (1 - x)Π₁ - (w₀ + Φ)`) is strictly better than demanding low effort (profit
`yΠ₂ + (1 - y)Π₁ - w₀`) if and only if `(x - y)(Π₂ - Π₁) > Φ`. -/
theorem eq_2 (x y P₁ P₂ Φ w₀ : ℝ) :
    y * P₂ + (1 - y) * P₁ - w₀ < x * P₂ + (1 - x) * P₁ - (w₀ + Φ) ↔ Φ < (x - y) * (P₂ - P₁) := by
  constructor <;> intro h <;> linarith

/-- **Footnote 65** (Tirole, p. 37). Equation (3) implies `w₂ > w₁`: if `w₂ ≤ w₁`, the left side
of (3) is below `x u(w₂) + (1 - x) u(w₁)` (`Φ > 0`, `u` strictly increasing), which is at most the
right side since `x > y`. -/
theorem footnote_65 {u : ℝ → ℝ} (hmono : StrictMono u) {x y Φ w₁ w₂ : ℝ} (hxy : y < x)
    (hx1 : x < 1) (hx0 : 0 < x) (hΦ : 0 < Φ) (hIC : Ex1IC u x y Φ w₁ w₂) : w₁ < w₂ := by
  by_contra h
  replace h := not_lt.mp h
  have a1 : u (w₂ - Φ) < u w₂ := hmono (by linarith)
  have a2 : u (w₁ - Φ) < u w₁ := hmono (by linarith)
  have a3 : u w₂ ≤ u w₁ := hmono.monotone h
  unfold Ex1IC at hIC
  nlinarith

/-- **Footnote 66 and Figure 3** (Tirole, p. 37). Under (4') the expected wage bill
`x w₂ + (1 - x) w₁` is at least `w₀ + Φ` for concave `u`, and strictly exceeds it if `u` is
strictly concave and `w₁ ≠ w₂` (which (3) guarantees, `footnote_65`). Tirole states the strict
inequality under concavity alone (docs/corrections.md). -/
theorem footnote_66 {u : ℝ → ℝ} (hmono : StrictMono u) {x Φ w₀ w₁ w₂ : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (h4 : x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) = u w₀) :
    (ConcaveOn ℝ Set.univ u → w₀ + Φ ≤ x * w₂ + (1 - x) * w₁) ∧
      (StrictConcaveOn ℝ Set.univ u → w₁ ≠ w₂ → w₀ + Φ < x * w₂ + (1 - x) * w₁) := by
  constructor
  · intro hconc
    exact (claim_2_1_b hmono hconc hx0.le hx1.le).1 h4.ge
  · intro hsc hne
    have := hsc.2 (Set.mem_univ (w₂ - Φ)) (Set.mem_univ (w₁ - Φ)) (by
      intro h; apply hne; linarith) hx0 (by linarith : (0 : ℝ) < 1 - x) (by ring)
    simp only [smul_eq_mul] at this
    rw [h4] at this
    have := hmono.lt_iff_lt.1 this
    linarith

/-- **Claim** (Tirole, §2.1, p. 37). Under unobservability the full-information wage for low effort,
`w₁ = w₂ = w₀`, still induces low effort (the manager strictly prefers shirking, `Φ > 0`) and
satisfies his participation constraint: the shareholders do not suffer from unobservability when
they want low effort. -/
theorem claim_2_1_c {u : ℝ → ℝ} (hmono : StrictMono u) {x Φ w₀ : ℝ} (hΦ : 0 < Φ) :
    x * u (w₀ - Φ) + (1 - x) * u (w₀ - Φ) < u w₀ := by
  have := hmono (show w₀ - Φ < w₀ by linarith)
  linarith

/-- Constant absolute risk aversion: `u(w) = -e^{-rw}`. -/
noncomputable def cara (r w : ℝ) : ℝ := -Real.exp (-(r * w))

/-- Under CARA, `u(w - k) = e^{rk} u(w)`. -/
theorem cara_sub (r w k : ℝ) : cara r (w - k) = Real.exp (r * k) * cara r w := by
  unfold cara
  rw [mul_neg, ← Real.exp_add]
  congr 2
  ring

/-- CARA utility is strictly increasing for `r > 0`. -/
theorem cara_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (cara r) := by
  intro a b hab
  unfold cara
  have : Real.exp (-(r * b)) < Real.exp (-(r * a)) :=
    Real.exp_lt_exp.2 (by nlinarith)
  linarith

/-- CARA utility is negative. -/
theorem cara_neg (r w : ℝ) : cara r w < 0 := by
  unfold cara; linarith [Real.exp_pos (-(r * w))]

/-- The inverse of CARA utility: `cara r (caraInv r V) = V` for `V < 0`. -/
noncomputable def caraInv (r V : ℝ) : ℝ := -Real.log (-V) / r

theorem cara_caraInv {r V : ℝ} (hr : 0 < r) (hV : V < 0) : cara r (caraInv r V) = V := by
  unfold cara caraInv
  rw [show -(r * (-Real.log (-V) / r)) = Real.log (-V) by field_simp, Real.exp_log (by linarith)]
  ring

theorem caraInv_cara {r : ℝ} (hr : 0 < r) (w : ℝ) : caraInv r (cara r w) = w := by
  unfold cara caraInv
  rw [neg_neg, Real.log_exp]
  field_simp

/-- **Claim** (Tirole, §2.1, p. 37), corrected. "Both constraints are binding": proved for
constant absolute risk aversion `u(w) = -e^{-rw}`, `r > 0`. If the wages `(w₁, w₂)` minimize the
expected wage bill `x w₂ + (1 - x) w₁` subject to (3) and (4) (with `0 < y < x < 1`, `Φ > 0`),
then (3) and (4) hold with equality. The participation constraint binds because lowering both
wages by the same amount preserves (3) exactly under CARA; the incentive constraint binds because
moving the utility levels `u(wᵢ - Φ)` towards their mean preserves (4) and lowers the bill
(Jensen). -/
theorem claim_2_1_d {r x y Φ w₀ w₁ w₂ : ℝ} (hr : 0 < r) (hy : 0 < y) (hxy : y < x) (hx1 : x < 1)
    (hΦ : 0 < Φ) (hIC : Ex1IC (cara r) x y Φ w₁ w₂) (hPC : Ex1PC (cara r) x Φ w₀ w₁ w₂)
    (hopt : ∀ v₁ v₂, Ex1IC (cara r) x y Φ v₁ v₂ → Ex1PC (cara r) x Φ w₀ v₁ v₂ →
      x * w₂ + (1 - x) * w₁ ≤ x * v₂ + (1 - x) * v₁) :
    x * cara r (w₂ - Φ) + (1 - x) * cara r (w₁ - Φ) = cara r w₀ ∧
      y * cara r w₂ + (1 - y) * cara r w₁ = x * cara r (w₂ - Φ) + (1 - x) * cara r (w₁ - Φ) := by
  have hx0 : 0 < x := hy.trans hxy
  unfold Ex1IC at hIC hopt
  unfold Ex1PC at hPC hopt
  set A := Real.exp (r * Φ) with hA
  have hA1 : 1 < A := by
    have := Real.add_one_le_exp (r * Φ)
    have : 0 < r * Φ := by positivity
    linarith
  -- utility levels `Vᵢ = u(wᵢ - Φ)`; `u(wᵢ) = Vᵢ / A`
  set V₁ := cara r (w₁ - Φ) with hV₁
  set V₂ := cara r (w₂ - Φ) with hV₂
  have hu₁ : cara r w₁ = V₁ / A := by
    rw [hV₁, cara_sub, ← hA]; field_simp
  have hu₂ : cara r w₂ = V₂ / A := by
    rw [hV₂, cara_sub, ← hA]; field_simp
  have hV₁n : V₁ < 0 := cara_neg _ _
  have hV₂n : V₂ < 0 := cara_neg _ _
  set L := x * V₂ + (1 - x) * V₁ with hL
  have hLn : L < 0 := by nlinarith
  rw [hu₁, hu₂] at hIC
  refine ⟨?_, ?_⟩
  · -- participation binds: shift both wages down by `δ = log(u(w₀)/L)/r`
    by_contra hne
    have hlt : cara r w₀ < L := lt_of_le_of_ne hPC (Ne.symm hne)
    have hu0 : cara r w₀ < 0 := cara_neg _ _
    have hq : 1 < cara r w₀ / L := by rw [one_lt_div_of_neg hLn]; exact hlt
    set δ := Real.log (cara r w₀ / L) / r with hδ
    have hδpos : 0 < δ := div_pos (Real.log_pos hq) hr
    have hexp : Real.exp (r * δ) = cara r w₀ / L := by
      rw [hδ, mul_div_cancel₀ _ hr.ne', Real.exp_log (by linarith)]
    have hshift : ∀ w, cara r (w - δ) = (cara r w₀ / L) * cara r w := by
      intro w; rw [cara_sub, hexp]
    have hshiftΦ : ∀ w, cara r (w - δ - Φ) = (cara r w₀ / L) * cara r (w - Φ) := by
      intro w; rw [show w - δ - Φ = (w - Φ) - δ by ring, hshift]
    have hk : 0 < cara r w₀ / L := by linarith
    have := hopt (w₁ - δ) (w₂ - δ) (by
        rw [hshift, hshift, hshiftΦ, hshiftΦ, hu₁, hu₂]
        nlinarith [mul_le_mul_of_nonneg_left hIC hk.le]) (by
        rw [hshiftΦ, hshiftΦ]
        have : cara r w₀ / L * L = cara r w₀ := div_mul_cancel₀ _ hLn.ne
        nlinarith)
    linarith
  · -- incentive constraint binds: contract the utility levels towards their mean
    by_contra hne
    rw [hu₁, hu₂] at hne
    have hslack : y * (V₂ / A) + (1 - y) * (V₁ / A) < L := lt_of_le_of_ne hIC hne
    have hw : w₁ < w₂ := footnote_65 (cara_strictMono hr) hxy hx1 hx0 hΦ (by
      unfold Ex1IC; rw [hu₁, hu₂]; exact hIC)
    have hVne : V₁ ≠ V₂ := by
      intro h
      have := (cara_strictMono hr).injective h
      linarith
    -- `g(t) = L - [(1 - t) Y + t L]/A`, affine, with `g(0) > 0` and `g(1) < 0`
    set Y := y * V₂ + (1 - y) * V₁ with hY
    have hg0 : 0 < L - Y / A := by
      have : Y / A = y * (V₂ / A) + (1 - y) * (V₁ / A) := by rw [hY]; field_simp
      linarith
    have hg1 : L - L / A < 0 := by
      have : L / A > L := by rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; nlinarith
      linarith
    set t := (L - Y / A) / ((L - Y / A) - (L - L / A)) with ht
    have hden : 0 < (L - Y / A) - (L - L / A) := by linarith
    have ht0 : 0 < t := div_pos hg0 hden
    have ht1 : t < 1 := by rw [div_lt_one hden]; linarith
    have hgt : L - ((1 - t) * Y + t * L) / A = 0 := by
      have : L - ((1 - t) * Y + t * L) / A = (1 - t) * (L - Y / A) + t * (L - L / A) := by
        field_simp; ring
      have h' : t * ((L - Y / A) - (L - L / A)) = L - Y / A := div_mul_cancel₀ _ hden.ne'
      rw [this]
      linear_combination (-1 : ℝ) * h'
    -- the new utility levels and wages
    set V₁' := (1 - t) * V₁ + t * L with hV₁'
    set V₂' := (1 - t) * V₂ + t * L with hV₂'
    have hV₁'n : V₁' < 0 := by nlinarith
    have hV₂'n : V₂' < 0 := by nlinarith
    have hmean : x * V₂' + (1 - x) * V₁' = L := by rw [hV₁', hV₂', hL]; ring
    have hmeanY : y * V₂' + (1 - y) * V₁' = (1 - t) * Y + t * L := by
      rw [hV₁', hV₂', hY]; ring
    set v₁ := caraInv r V₁' + Φ
    set v₂ := caraInv r V₂' + Φ
    have hc₁ : cara r (v₁ - Φ) = V₁' := by simp only [v₁, add_sub_cancel_right];
                                           exact cara_caraInv hr hV₁'n
    have hc₂ : cara r (v₂ - Φ) = V₂' := by simp only [v₂, add_sub_cancel_right];
                                           exact cara_caraInv hr hV₂'n
    have hc₁' : cara r v₁ = V₁' / A := by
      rw [← hc₁, cara_sub, ← hA]; field_simp
    have hc₂' : cara r v₂ = V₂' / A := by
      rw [← hc₂, cara_sub, ← hA]; field_simp
    have hfeasIC : y * cara r v₂ + (1 - y) * cara r v₁ ≤
        x * cara r (v₂ - Φ) + (1 - x) * cara r (v₁ - Φ) := by
      rw [hc₁, hc₂, hc₁', hc₂', hmean]
      have : y * (V₂' / A) + (1 - y) * (V₁' / A) = ((1 - t) * Y + t * L) / A := by
        rw [← hmeanY]; field_simp
      linarith
    have hfeasPC : cara r w₀ ≤ x * cara r (v₂ - Φ) + (1 - x) * cara r (v₁ - Φ) := by
      rw [hc₁, hc₂, hmean]; exact hPC
    have hle := hopt v₁ v₂ hfeasIC hfeasPC
    -- but the new bill is strictly lower (concavity of `log`)
    have hw₁ : w₁ = caraInv r V₁ + Φ := by rw [hV₁, caraInv_cara hr]; ring
    have hw₂ : w₂ = caraInv r V₂ + Φ := by rw [hV₂, caraInv_cara hr]; ring
    have hconc := strictConcaveOn_log_Ioi
    have hpos : ∀ V, V < 0 → (-V) ∈ Set.Ioi (0 : ℝ) := fun V hV => by
      simp only [Set.mem_Ioi]; linarith
    -- weak concavity for the moved levels, strict Jensen for the mean
    have k₁ : (1 - t) * Real.log (-V₁) + t * Real.log (-L) ≤ Real.log (-V₁') := by
      have := hconc.concaveOn.2 (hpos V₁ hV₁n) (hpos L hLn) (show (0 : ℝ) ≤ 1 - t by linarith)
        ht0.le (show (1 - t) + t = 1 by ring)
      simp only [smul_eq_mul] at this
      rw [hV₁']
      convert this using 2; ring
    have k₂ : (1 - t) * Real.log (-V₂) + t * Real.log (-L) ≤ Real.log (-V₂') := by
      have := hconc.concaveOn.2 (hpos V₂ hV₂n) (hpos L hLn) (show (0 : ℝ) ≤ 1 - t by linarith)
        ht0.le (show (1 - t) + t = 1 by ring)
      simp only [smul_eq_mul] at this
      rw [hV₂']
      convert this using 2; ring
    have k₃ : x * Real.log (-V₂) + (1 - x) * Real.log (-V₁) < Real.log (-L) := by
      have := hconc.2 (hpos V₂ hV₂n) (hpos V₁ hV₁n) (by intro h; apply hVne; linarith) hx0
        (by linarith : (0 : ℝ) < 1 - x) (show x + (1 - x) = 1 by ring)
      simp only [smul_eq_mul] at this
      rw [hL]
      convert this using 2; ring
    have hbill : x * v₂ + (1 - x) * v₁ < x * w₂ + (1 - x) * w₁ := by
      have m₁ := mul_le_mul_of_nonneg_left k₁ (show (0 : ℝ) ≤ 1 - x by linarith)
      have m₂ := mul_le_mul_of_nonneg_left k₂ hx0.le
      have m₃ := mul_lt_mul_of_pos_left k₃ ht0
      have key : x * Real.log (-V₂) + (1 - x) * Real.log (-V₁) <
          x * Real.log (-V₂') + (1 - x) * Real.log (-V₁') := by
        linarith
      have hdiv : (x * Real.log (-V₂) + (1 - x) * Real.log (-V₁)) / r <
          (x * Real.log (-V₂') + (1 - x) * Real.log (-V₁')) / r :=
        div_lt_div_of_pos_right key hr
      have ev : x * v₂ + (1 - x) * v₁ =
          Φ - (x * Real.log (-V₂') + (1 - x) * Real.log (-V₁')) / r := by
        simp only [v₁, v₂, caraInv]; ring
      have ew : x * w₂ + (1 - x) * w₁ =
          Φ - (x * Real.log (-V₂) + (1 - x) * Real.log (-V₁)) / r := by
        rw [hw₁, hw₂]; simp only [caraInv]; ring
      rw [ev, ew]
      linarith
    linarith

/-- In the CARA instance of `claim_2_1_e` (`u(w) = -e^{-w}`, `Φ = log 2`, `x = 3/4`, `y = 1/4`,
`w₀ = 0`), every wage pair satisfying (3) and (4) has `3w₂ + w₁ ≥ log(256/5)`. -/
theorem ex1_cara_bound {w₁ w₂ : ℝ} (hIC : Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) w₁ w₂)
    (hPC : Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 w₁ w₂) : Real.log (256 / 5) ≤ 3 * w₂ + w₁ := by
  have hsub : ∀ w, cara 1 (w - Real.log 2) = 2 * cara 1 w := by
    intro w; rw [cara_sub, one_mul, Real.exp_log (by norm_num)]
  unfold Ex1IC at hIC
  unfold Ex1PC at hPC
  rw [hsub, hsub] at hIC hPC
  set a := Real.exp (-w₂) with ha
  set b := Real.exp (-w₁) with hb
  have hca : cara 1 w₂ = -a := by simp [cara, ha]
  have hcb : cara 1 w₁ = -b := by simp [cara, hb]
  have hc0 : cara 1 0 = -1 := by simp [cara]
  rw [hca, hcb] at hIC hPC
  rw [hc0] at hPC
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hIC' : 5 * a ≤ b := by linarith
  have hPC' : 3 * a + b ≤ 2 := by linarith
  have ha4 : a ≤ 1 / 4 := by linarith
  have hpoly : a ^ 3 * b ≤ 5 / 256 := by
    have h1 : a ^ 3 * b ≤ a ^ 3 * (2 - 3 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : a ^ 3 * (2 - 3 * a) ≤ 5 / 256 := by
      have hfac : 5 / 256 - a ^ 3 * (2 - 3 * a) =
          (1 / 4 - a) * (5 / 64 + 5 / 16 * a + 5 / 4 * a ^ 2 - 3 * a ^ 3) := by ring
      have hq : 0 < 5 / 64 + 5 / 16 * a + 5 / 4 * a ^ 2 - 3 * a ^ 3 := by
        have : a ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ ha0.le ha4 3
        nlinarith [sq_nonneg a]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 4 - a by linarith) hq.le]
    linarith
  have hlog : Real.log (a ^ 3 * b) ≤ Real.log (5 / 256) :=
    Real.log_le_log (by positivity) hpoly
  have hsplit : Real.log (a ^ 3 * b) = -(3 * w₂) - w₁ := by
    rw [Real.log_mul (by positivity) hb0.ne', Real.log_pow, ha, hb, Real.log_exp, Real.log_exp]
    push_cast; ring
  have hinv : Real.log (256 / 5) = -Real.log (5 / 256) := by
    rw [← Real.log_inv]; norm_num
  rw [hsplit] at hlog
  linarith

/-- **Claim** (Tirole, §2.1, pp. 37-38). "The shareholders may be happier with the low effort under
unobservability even if equation 2 is satisfied." Instance: `u(w) = -e^{-w}`, `Φ = log 2`,
`x = 3/4`, `y = 1/4`, `w₀ = 0`, `Π₁ = 0`, `Π₂ = 3/2`. Equation (2) holds, `(x - y)(Π₂ - Π₁) =
3/4 > log 2`; the full-information wage `w₀` induces low effort and satisfies participation; but
every wage pair satisfying (3) and (4) gives the shareholders strictly less than low effort does. -/
theorem claim_2_1_e :
    Real.log 2 < (3 / 4 - 1 / 4) * (3 / 2 - 0) ∧
      1 / 4 * cara 1 0 + (1 - 1 / 4) * cara 1 0 >
        3 / 4 * cara 1 (0 - Real.log 2) + (1 - 3 / 4) * cara 1 (0 - Real.log 2) ∧
      ∀ w₁ w₂, Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) w₁ w₂ →
        Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 w₁ w₂ →
        3 / 4 * (3 / 2 - w₂) + (1 - 3 / 4) * (0 - w₁) < 1 / 4 * (3 / 2) + (1 - 1 / 4) * 0 - 0 := by
  have hl2 : Real.log 2 < 3 / 4 := by
    have := Real.log_two_lt_d9; linarith
  have hsub : ∀ w, cara 1 (w - Real.log 2) = 2 * cara 1 w := by
    intro w; rw [cara_sub, one_mul, Real.exp_log (by norm_num)]
  refine ⟨by linarith, ?_, fun w₁ w₂ hIC hPC => ?_⟩
  · rw [hsub]
    have := cara_neg 1 0
    linarith
  have hb := ex1_cara_bound hIC hPC
  have he3 : Real.exp 3 < 256 / 5 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ he h0.le (by norm_num)
      _ < 256 / 5 := by norm_num
  have h3 : 3 < Real.log (256 / 5) := by
    have := Real.log_lt_log (Real.exp_pos 3) he3
    rwa [Real.log_exp] at this
  linarith

/-- **Instance** of `claim_2_1_d` (Tirole, §2.1, p. 37). In the CARA example of `claim_2_1_e` the
wages `w₁ = -log(5/4)`, `w₂ = log 4` satisfy (3) and (4) with equality and minimize the expected
wage bill among all wage pairs satisfying (3) and (4). -/
theorem claim_2_1_d_instance :
    Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) (-Real.log (5 / 4)) (Real.log 4) ∧
      Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 (-Real.log (5 / 4)) (Real.log 4) ∧
      ∀ v₁ v₂, Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) v₁ v₂ →
        Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 v₁ v₂ →
        3 / 4 * Real.log 4 + (1 - 3 / 4) * -Real.log (5 / 4) ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁ := by
  have hsub : ∀ w, cara 1 (w - Real.log 2) = 2 * cara 1 w := by
    intro w; rw [cara_sub, one_mul, Real.exp_log (by norm_num)]
  have h4 : cara 1 (Real.log 4) = -(1 / 4) := by
    simp only [cara, one_mul]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h54 : cara 1 (-Real.log (5 / 4)) = -(5 / 4) := by
    simp only [cara, one_mul, neg_neg]; rw [Real.exp_log (by norm_num)]
  have hc0 : cara 1 0 = -1 := by simp [cara]
  refine ⟨?_, ?_, fun v₁ v₂ hIC hPC => ?_⟩
  · unfold Ex1IC; rw [hsub, hsub, h4, h54]; norm_num
  · unfold Ex1PC; rw [hsub, hsub, h4, h54, hc0]; norm_num
  · have := ex1_cara_bound hIC hPC
    have hval : 3 * Real.log 4 + -Real.log (5 / 4) = Real.log (256 / 5) := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_inv, ← Real.log_mul (by positivity)
        (by norm_num)]
      norm_num
    linarith

/-- **Claim** (Tirole, §2.1, pp. 38-39). Observable but unverifiable performance with many agents:
under the commitment "I will pay `w₂` to `k` of my `N` agents and `w₁` to the rest", the total
wage bill `k w₂ + (N - k) w₁` does not depend on which agents the principal announces as most
productive, so he has no incentive to misrepresent performances. (With a single agent and
`w₁ < w₂`, by contrast, he gains `w₂ - w₁ > 0` by reporting low profit.) -/
theorem claim_2_1_f {N k : ℕ} (w₁ w₂ : ℝ) (s : Fin N → Bool)
    (hs : (Finset.univ.filter fun i => s i = true).card = k) (hk : k ≤ N) :
    ∑ i, (if s i = true then w₂ else w₁) = k * w₂ + (N - k : ℕ) * w₁ := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hs, nsmul_eq_mul, nsmul_eq_mul]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin N => s i = true)
  simp only [Finset.card_univ, Fintype.card_fin, hs] at this
  rw [show (Finset.univ.filter fun i => ¬ s i = true).card = N - k by omega]

/-- **Claim** (Tirole, §2.1, p. 39). Limited punishment, `wᵢ ≥ w₀`: since (3) forces `w₂ > w₁ ≥ w₀`
and the manager can always choose not to work, his expected utility is at least
`y u(w₂) + (1 - y) u(w₁) > u(w₀)`: the participation constraint is not binding and the manager
enjoys a rent. -/
theorem claim_2_1_g {u : ℝ → ℝ} (hmono : StrictMono u) {x y Φ w₀ w₁ w₂ : ℝ} (hy : 0 < y)
    (hxy : y < x) (hx1 : x < 1) (hΦ : 0 < Φ) (hIC : Ex1IC u x y Φ w₁ w₂) (hw₁ : w₀ ≤ w₁) :
    u w₀ < y * u w₂ + (1 - y) * u w₁ ∧ u w₀ < x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) := by
  have h12 := footnote_65 hmono hxy hx1 (hy.trans hxy) hΦ hIC
  have a1 : u w₀ < u w₂ := hmono (by linarith)
  have a2 : u w₀ ≤ u w₁ := hmono.monotone hw₁
  have : u w₀ < y * u w₂ + (1 - y) * u w₁ := by nlinarith
  exact ⟨this, this.trans_le hIC⟩

/-- **Claim** (Tirole, §2.1, p. 39), with CARA utility `u(w) = -e^{-rw}`: under limited punishment
`wᵢ ≥ w₀`, write `A = e^{rΦ}`, `a = Ax - y` and `b = (1 - y) - (1 - x)A`. If `b ≤ 0` no wage pair
satisfies (3). If `b > 0`, (3) is `w₂ - w₁ ≥ D = log(a/b)/r > 0`, and the unique cost-minimizing
contract is `w₁ = w₀`, `w₂ = w₀ + D`: "`w₁` is equal to `w₀`, and `w₂` is then given by
equation 3'". -/
theorem claim_2_1_h {r x y Φ w₀ : ℝ} (hr : 0 < r) (hy : 0 < y) (hxy : y < x) (hx1 : x < 1)
    (hΦ : 0 < Φ) :
    let A := Real.exp (r * Φ)
    let a := A * x - y
    let b := (1 - y) - (1 - x) * A
    let D := Real.log (a / b) / r
    (b ≤ 0 → ∀ w₁ w₂, ¬ Ex1IC (cara r) x y Φ w₁ w₂) ∧
      (0 < b → 0 < D ∧ Ex1IC (cara r) x y Φ w₀ (w₀ + D) ∧
        (∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ → w₀ ≤ w₁ →
          x * (w₀ + D) + (1 - x) * w₀ ≤ x * w₂ + (1 - x) * w₁) ∧
        (∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ → w₀ ≤ w₁ →
          x * w₂ + (1 - x) * w₁ = x * (w₀ + D) + (1 - x) * w₀ → w₁ = w₀ ∧ w₂ = w₀ + D)) := by
  intro A a b D
  have hA1 : 1 < A := by
    have := Real.add_one_le_exp (r * Φ)
    have : 0 < r * Φ := by positivity
    linarith
  have hx0 : 0 < x := hy.trans hxy
  have ha : 0 < a := by simp only [a]; nlinarith
  have hab : a - b = A - 1 := by simp only [a, b]; ring
  -- (3) in exponential form: `a e^{-r w₂} ≤ b e^{-r w₁}`
  have hIC : ∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ ↔
      a * Real.exp (-(r * w₂)) ≤ b * Real.exp (-(r * w₁)) := by
    intro w₁ w₂
    unfold Ex1IC
    rw [cara_sub, cara_sub]
    simp only [cara, a, b, A]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun hb w₁ w₂ h => ?_, fun hb => ?_⟩
  · have := (hIC w₁ w₂).1 h
    have : 0 < a * Real.exp (-(r * w₂)) := mul_pos ha (Real.exp_pos _)
    have : b * Real.exp (-(r * w₁)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (Real.exp_pos _).le
    linarith
  have hratio : 1 < a / b := by rw [one_lt_div hb]; linarith
  have hD : 0 < D := div_pos (Real.log_pos hratio) hr
  -- (3) is `w₂ - w₁ ≥ D`
  have hIC' : ∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ ↔ D ≤ w₂ - w₁ := by
    intro w₁ w₂
    rw [hIC]
    have hab' : 0 < a / b := by linarith
    rw [show a * Real.exp (-(r * w₂)) ≤ b * Real.exp (-(r * w₁)) ↔
        a / b ≤ Real.exp (r * (w₂ - w₁)) by
      rw [div_le_iff₀ hb, show r * (w₂ - w₁) = -(r * w₁) - -(r * w₂) by ring, Real.exp_sub,
        div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
      constructor <;> intro h <;> linarith]
    rw [← Real.log_le_iff_le_exp hab', div_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  refine ⟨hD, (hIC' _ _).2 (by linarith), fun w₁ w₂ h hw => ?_, fun w₁ w₂ h hw heq => ?_⟩
  · have := (hIC' w₁ w₂).1 h
    nlinarith
  · have := (hIC' w₁ w₂).1 h
    have h1 : w₁ = w₀ := by nlinarith
    refine ⟨h1, ?_⟩
    subst h1
    nlinarith

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 2: linear incentive schemes

Tirole, *The Theory of the Firm*, §2.1, Example 2, pp. 39-40, with footnote 75.

The manager chooses effort `e ∈ ℝ`; gross profit is `Π = e + ε` with `E ε = 0`; the manager's
utility is `u(w - Re²/2)`. The noise `ε` has an arbitrary distribution `μ` with bounded support
`|ε| ≤ M` (an assumption added to differentiate under the expectation; docs/corrections.md).

* `claim_2_1_i`: with observable effort the optimal effort is `e* = 1/R`, with profit
  `1/(2R) - w₀ ≥ 0` iff `w₀ ≤ 1/(2R)`.
* `claim_2_1_j`: under a linear scheme `w = a + bΠ` the manager chooses `e = b/R` (uniquely);
  his expected utility is `E u(a + b²/2R + bε)`, the shareholders' expected profit is
  `Πᵉ = b(1 - b)/R - a`, and `b = 1` gives `e = e*`.
* `eq_6`: at an optimal linear scheme the participation constraint binds (equation (6)) and `b`
  maximizes the left side of (6).
* `eq_7`: hence the first-order condition (7), `(E u')(1 - b)/R + E(u'ε) = 0`.
* `claim_2_1_k`: a risk-neutral manager gets `b = 1` (residual claimancy).
* `claim_2_1_l`: a strictly risk-averse manager gets `0 < b < 1` (profit sharing), provided `ε`
  is not degenerate.
* `ex2_instance_eq6`: an instance of the program, with its optimum.
* `claim_2_4_b` (§2.4, p. 50): the induced effort `b/R` is below `e*` (X-inefficiency).
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- Continuous functions of a noise with bounded support are integrable. -/
theorem ex2_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}
    (hM : ∀ᵐ ε ∂μ, |ε| ≤ M) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [hM] with ε hε
  exact hC ε (Set.mem_Icc.2 (abs_le.1 hε))

/-- A differentiable concave function has an antitone derivative. -/
theorem ex2_deriv_antitone {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hconc : ConcaveOn ℝ Set.univ u) : Antitone du := by
  intro x y hxy
  rcases hxy.lt_or_eq with h | h
  · have h1 := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ x) (Set.mem_univ y)
      (hu x).hasDerivWithinAt
    have h2 := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ y) (Set.mem_univ x)
      (hu y).hasDerivWithinAt
    nlinarith
  · rw [h]

/-- The manager's expected utility `E u(a + b²/2R + bε)` under the linear scheme `w = a + bΠ`,
given his optimal effort `e = b/R` (Tirole, p. 40). -/
noncomputable def ex2EU (μ : Measure ℝ) (u : ℝ → ℝ) (R a b : ℝ) : ℝ :=
  ∫ ε, u (a + b ^ 2 / (2 * R) + b * ε) ∂μ

/-- The shareholders' expected net profit `Πᵉ = b(1 - b)/R - a` (Tirole, p. 40). -/
noncomputable def ex2Profit (R a b : ℝ) : ℝ := b * (1 - b) / R - a

/-- The left side of (6): `E u(-Πᵉ + b/R - b²/2R + bε)` (Tirole, p. 40). -/
noncomputable def ex2Phi (μ : Measure ℝ) (u : ℝ → ℝ) (R P b : ℝ) : ℝ :=
  ∫ ε, u (-P + b / R - b ^ 2 / (2 * R) + b * ε) ∂μ

/-- Substituting `a` into the participation constraint (Tirole, p. 40). -/
theorem ex2EU_eq_phi (μ : Measure ℝ) (u : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) (a b : ℝ) :
    ex2EU μ u R a b = ex2Phi μ u R (ex2Profit R a b) b := by
  unfold ex2EU ex2Phi ex2Profit
  congr 1; funext ε; congr 1; field_simp; ring

/-- **Claim** (Tirole, §2.1, p. 40). With observable effort and a fixed wage
`w̄ = w₀ + Re²/2` (the participation constraint), the shareholders' expected profit
`e - w₀ - Re²/2` is uniquely maximized at `e* = 1/R`, where it equals `1/(2R) - w₀`; this is
nonnegative exactly when `w₀ ≤ 1/(2R)`. -/
theorem claim_2_1_i {R : ℝ} (hR : 0 < R) (w₀ : ℝ) :
    (∀ e, e - w₀ - R * e ^ 2 / 2 ≤ 1 / R - w₀ - R * (1 / R) ^ 2 / 2) ∧
      (∀ e, e - w₀ - R * e ^ 2 / 2 = 1 / R - w₀ - R * (1 / R) ^ 2 / 2 → e = 1 / R) ∧
      1 / R - w₀ - R * (1 / R) ^ 2 / 2 = 1 / (2 * R) - w₀ ∧
      (0 ≤ 1 / (2 * R) - w₀ ↔ w₀ ≤ 1 / (2 * R)) := by
  have key : ∀ e, e - w₀ - R * e ^ 2 / 2 = 1 / (2 * R) - w₀ - R * (e - 1 / R) ^ 2 / 2 := by
    intro e; field_simp; ring
  have hv : 1 / R - w₀ - R * (1 / R) ^ 2 / 2 = 1 / (2 * R) - w₀ := by field_simp; ring
  refine ⟨fun e => ?_, fun e he => ?_, hv, sub_nonneg⟩
  · rw [key, hv]; nlinarith [sq_nonneg (e - 1 / R)]
  · rw [key, hv] at he
    have h0 : R * (e - 1 / R) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h0).resolve_left hR.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

/-- **Claim** (Tirole, §2.1, p. 40). Under the linear scheme `w(Π) = a + bΠ` the manager's expected
utility `E u(a + b(e + ε) - Re²/2)` is uniquely maximized at `e = b/R` ("effort grows with the slope
of the incentive scheme"), where it equals `E u(a + b²/2R + bε)`; the shareholders' expected net
profit is then `Πᵉ = E(e + ε - a - be - bε) = b(1 - b)/R - a`; and `b = 1` gives `e = e* = 1/R`. -/
theorem claim_2_1_j {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    (hmean : ∫ ε, ε ∂μ = 0) {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    (∀ e, ∫ ε, u (a + b * (e + ε) - R * e ^ 2 / 2) ∂μ ≤
        ∫ ε, u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2) ∂μ) ∧
      (∀ e, e ≠ b / R → ∫ ε, u (a + b * (e + ε) - R * e ^ 2 / 2) ∂μ <
        ∫ ε, u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2) ∂μ) ∧
      ∫ ε, u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2) ∂μ = ex2EU μ u R a b ∧
      ∫ ε, (b / R + ε - (a + b * (b / R + ε))) ∂μ = ex2Profit R a b ∧
      (b = 1 → b / R = 1 / R) := by
  have hint : ∀ c d : ℝ, Integrable (fun ε => u (c + d * ε)) μ := fun c d =>
    ex2_integrable hM (hcont.comp (by fun_prop))
  have hpt : ∀ e ε : ℝ, a + b * (e + ε) - R * e ^ 2 / 2 =
      (a + b ^ 2 / (2 * R) + b * ε) - R * (e - b / R) ^ 2 / 2 := by
    intro e ε; field_simp; ring
  have hopt : ∀ ε : ℝ, a + b * (b / R + ε) - R * (b / R) ^ 2 / 2 = a + b ^ 2 / (2 * R) + b * ε := by
    intro ε; field_simp; ring
  have heq : (fun ε => u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2)) =
      fun ε => u (a + b ^ 2 / (2 * R) + b * ε) := by funext ε; rw [hopt]
  refine ⟨fun e => ?_, fun e he => ?_, by rw [heq]; rfl, ?_, fun h => by rw [h]⟩
  · rw [heq]
    refine integral_mono ?_ (hint _ _) (fun ε => hmono.monotone ?_)
    · have : (fun ε => u (a + b * (e + ε) - R * e ^ 2 / 2)) =
          fun ε => u ((a + b * e - R * e ^ 2 / 2) + b * ε) := by funext ε; ring_nf
      rw [this]; exact hint _ _
    · rw [hpt]; nlinarith [sq_nonneg (e - b / R)]
  · rw [heq]
    have hi1 : Integrable (fun ε => u (a + b * (e + ε) - R * e ^ 2 / 2)) μ := by
      have : (fun ε => u (a + b * (e + ε) - R * e ^ 2 / 2)) =
          fun ε => u ((a + b * e - R * e ^ 2 / 2) + b * ε) := by funext ε; ring_nf
      rw [this]; exact hint _ _
    have hsq : 0 < R * (e - b / R) ^ 2 / 2 := by
      have : 0 < (e - b / R) ^ 2 := by positivity
      positivity
    rw [← sub_pos, ← integral_sub (hint _ _) hi1]
    have hpos : ∀ ε, 0 < u (a + b ^ 2 / (2 * R) + b * ε) - u (a + b * (e + ε) - R * e ^ 2 / 2) :=
      fun ε => sub_pos.2 (hmono (by rw [hpt]; linarith))
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ε => (hpos ε).le)
      ((hint _ _).sub hi1)]
    have : Function.support (fun ε => u (a + b ^ 2 / (2 * R) + b * ε) -
        u (a + b * (e + ε) - R * e ^ 2 / 2)) = Set.univ :=
      Set.eq_univ_of_forall fun ε => (hpos ε).ne'
    rw [this, measure_univ]; exact one_pos
  · have hi : Integrable (fun ε : ℝ => ε) μ := ex2_integrable hM continuous_id
    have : (fun ε => b / R + ε - (a + b * (b / R + ε))) =
        fun ε => (b / R - a - b * (b / R)) + (1 - b) * ε := by funext ε; ring
    rw [this, integral_add (integrable_const _) (hi.const_mul _), integral_const,
      integral_const_mul, hmean]
    simp only [probReal_univ, smul_eq_mul, one_mul, ex2Profit]
    field_simp
    ring

/-- Lowering the intercept by `δ ∈ [0, 1]` costs the manager at most `δ u'(c - 1 - |b|M)` in
expected utility (concavity). -/
theorem ex2_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hconc : ConcaveOn ℝ Set.univ u)
    (c b δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ ε, u (c + b * ε) ∂μ - δ * du (c - 1 - |b| * M) ≤ ∫ ε, u (c - δ + b * ε) ∂μ := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hint : ∀ c' : ℝ, Integrable (fun ε => u (c' + b * ε)) μ := fun c' =>
    ex2_integrable hM (hcont.comp (by fun_prop))
  have hanti := ex2_deriv_antitone hu hconc
  have e0 : ∫ ε, (u (c + b * ε) - δ * du (c - 1 - |b| * M)) ∂μ =
      ∫ ε, u (c + b * ε) ∂μ - δ * du (c - 1 - |b| * M) := by
    rw [integral_sub (hint c) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← e0]
  refine integral_mono_ae ((hint c).sub (integrable_const _)) (hint (c - δ)) ?_
  filter_upwards [hM] with ε hε
  have ht := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ (c - δ + b * ε))
    (Set.mem_univ (c + b * ε)) (hu (c - δ + b * ε)).hasDerivWithinAt
  have hbe : -(|b| * M) ≤ b * ε := by
    have := abs_mul b ε ▸ (mul_le_mul_of_nonneg_left hε (abs_nonneg b))
    linarith [neg_abs_le (b * ε)]
  have hd : du (c - δ + b * ε) ≤ du (c - 1 - |b| * M) := hanti (by linarith)
  have : du (c - δ + b * ε) * δ ≤ du (c - 1 - |b| * M) * δ := mul_le_mul_of_nonneg_right hd hδ0
  have e : c + b * ε - (c - δ + b * ε) = δ := by ring
  rw [e] at ht
  linarith

/-- If the participation constraint is slack at `(a, b)`, a strictly lower intercept still
satisfies it. -/
theorem ex2_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hconc : ConcaveOn ℝ Set.univ u)
    (hdu : ∀ x, 0 < du x) {R a b T : ℝ} (h : T < ex2EU μ u R a b) :
    ∃ a', a' < a ∧ T ≤ ex2EU μ u R a' b := by
  set K := du (a + b ^ 2 / (2 * R) - 1 - |b| * M) with hK
  have hKpos : 0 < K := hdu _
  set δ := min 1 ((ex2EU μ u R a b - T) / K) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos (by linarith) hKpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * K ≤ ex2EU μ u R a b - T := by
    have := min_le_right 1 ((ex2EU μ u R a b - T) / K)
    rw [← hδ] at this
    calc δ * K ≤ (ex2EU μ u R a b - T) / K * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = _ := div_mul_cancel₀ _ hKpos.ne'
  refine ⟨a - δ, by linarith, ?_⟩
  have := ex2_shift hM hu hconc (a + b ^ 2 / (2 * R)) b δ hδpos.le hδ1
  unfold ex2EU at *
  have e : (fun ε => u (a - δ + b ^ 2 / (2 * R) + b * ε)) =
      fun ε => u (a + b ^ 2 / (2 * R) - δ + b * ε) := by funext ε; ring_nf
  rw [e]
  rw [← hK] at this
  linarith

/-- **Equation (6)** (Tirole, §2.1, p. 40). Let `(a, b)` maximize the shareholders' expected
profit `Πᵉ = b(1 - b)/R - a` subject to the participation constraint `E u(a + b²/2R + bε) ≥ u(w₀)`.
Then the participation constraint binds,
`E u(-Πᵉ + b/R - b²/2R + bε) = u(w₀)`, and `b` maximizes the left side of (6) at the optimal
level `Πᵉ`. -/
theorem eq_6 {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hconc : ConcaveOn ℝ Set.univ u)
    (hdu : ∀ x, 0 < du x) {R w₀ a b : ℝ} (hR : 0 < R) (hfeas : u w₀ ≤ ex2EU μ u R a b)
    (hopt : ∀ a' b', u w₀ ≤ ex2EU μ u R a' b' → ex2Profit R a' b' ≤ ex2Profit R a b) :
    ex2Phi μ u R (ex2Profit R a b) b = u w₀ ∧
      ∀ b', ex2Phi μ u R (ex2Profit R a b) b' ≤ ex2Phi μ u R (ex2Profit R a b) b := by
  have hbind : ex2EU μ u R a b = u w₀ := by
    by_contra hne
    obtain ⟨a', ha', hf⟩ := ex2_lower hM hu hconc hdu (lt_of_le_of_ne hfeas (Ne.symm hne))
    have := hopt a' b hf
    unfold ex2Profit at this
    linarith
  refine ⟨by rw [← ex2EU_eq_phi μ u hR.ne', hbind], fun b' => ?_⟩
  rw [← ex2EU_eq_phi μ u hR.ne', hbind]
  set P := ex2Profit R a b
  set a' := b' * (1 - b') / R - P with ha'
  have hP : ex2Profit R a' b' = P := by simp only [ex2Profit, ha']; ring
  have hphi : ex2Phi μ u R P b' = ex2EU μ u R a' b' := by
    rw [ex2EU_eq_phi μ u hR.ne', hP]
  by_contra hlt
  push Not at hlt
  rw [hphi] at hlt
  obtain ⟨a'', ha'', hf⟩ := ex2_lower hM hu hconc hdu hlt
  have := hopt a'' b' hf
  have h2 : ex2Profit R a' b' < ex2Profit R a'' b' := by unfold ex2Profit; linarith
  rw [hP] at h2
  linarith

/-- **Equation (7)** (Tirole, §2.1, p. 40). If `b` maximizes the left side of (6),
`φ(b') = E u(-P + b'/R - b'²/2R + b'ε)`, with `u'` continuous, then
`(E u')(1 - b)/R + E(u'ε) = 0`, the derivatives `u'` being evaluated at
`-P + b/R - b²/2R + bε`. -/
theorem eq_7 {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hdc : Continuous du) {R P b : ℝ}
    (hR : 0 < R) (hmax : ∀ b', ex2Phi μ u R P b' ≤ ex2Phi μ u R P b) :
    (∫ ε, du (-P + b / R - b ^ 2 / (2 * R) + b * ε) ∂μ) * ((1 - b) / R) +
      ∫ ε, du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ε ∂μ = 0 := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  set F : ℝ → ℝ → ℝ := fun b' ε => u (-P + b' / R - b' ^ 2 / (2 * R) + b' * ε) with hF
  set F' : ℝ → ℝ → ℝ := fun b' ε =>
    du (-P + b' / R - b' ^ 2 / (2 * R) + b' * ε) * (1 / R - b' / R + ε) with hF'
  have hFc : ∀ b', Continuous (F b') := fun b' => hcont.comp (by fun_prop)
  have hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    simp only [hF']
    exact (hdc.comp (by fun_prop)).mul (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall b 1).prod (isCompact_Icc (a := -M) (b := M))
    ).exists_bound_of_continuousOn hF'c.continuousOn
  have hderiv : ∀ ε b', HasDerivAt (fun b'' => F b'' ε) (F' b' ε) b' := by
    intro ε b'
    have hin : HasDerivAt (fun b'' => -P + b'' / R - b'' ^ 2 / (2 * R) + b'' * ε)
        (1 / R - b' / R + ε) b' := by
      have := ((((hasDerivAt_id' b').div_const R).const_add (-P)).sub
        (((hasDerivAt_id' b').pow 2).div_const (2 * R))).add ((hasDerivAt_id' b').mul_const ε)
      convert this using 1
      push_cast
      field_simp
    exact (hu _).comp b' hin
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := b)
    (F' := F') (bound := fun _ => C) (Metric.ball_mem_nhds b one_pos)
    (Filter.Eventually.of_forall fun b' => (hFc b').aestronglyMeasurable)
    (ex2_integrable hM (hFc b))
    (hF'c.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [hM] with ε hε
      intro b' hb'
      exact hC (b', ε) ⟨Metric.ball_subset_closedBall hb', Set.mem_Icc.2 (abs_le.1 hε)⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun ε b' _ => hderiv ε b')
  have hloc : IsLocalMax (fun b' => ∫ ε, F b' ε ∂μ) b :=
    Filter.Eventually.of_forall fun b' => hmax b'
  have h0 := hloc.hasDerivAt_eq_zero key.2
  have hg : Integrable (fun ε => du (-P + b / R - b ^ 2 / (2 * R) + b * ε)) μ :=
    ex2_integrable hM (hdc.comp (by fun_prop))
  have hgε : Integrable (fun ε => du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ε) μ :=
    ex2_integrable hM ((hdc.comp (by fun_prop)).mul continuous_id)
  have hsplit : (fun ε => F' b ε) = fun ε =>
      du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ((1 - b) / R) +
        du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ε := by
    funext ε; simp only [hF']; field_simp
  rw [hsplit, integral_add (hg.mul_const _) hgε, integral_mul_const] at h0
  exact h0

/-- **Claim** (Tirole, §2.1, p. 40). "If the manager is risk-neutral, `u'` is a constant
independent of `ε`, and equation 7 yields `b = 1`." -/
theorem claim_2_1_k {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmean : ∫ ε, ε ∂μ = 0)
    {k R b : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (h7 : (∫ _ε, k ∂μ) * ((1 - b) / R) + ∫ ε, k * ε ∂μ = 0) : b = 1 := by
  rw [integral_const, integral_const_mul, hmean, probReal_univ] at h7
  simp only [one_smul, mul_zero, add_zero] at h7
  have := (mul_eq_zero.1 h7).resolve_left hk
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · exact absurd h hR.ne'

/-- **Claim** (Tirole, §2.1, p. 40). "If `u` is strictly concave, `b` lies between `0` and `1`":
if (7) holds at `b`, `u' > 0` is continuous and strictly decreasing, `E ε = 0`, and `ε` is not
degenerate (`P(ε ≠ 0) > 0`; needed to exclude `b = 1`), then `0 < b < 1`. The proof is Tirole's:
for `b ≤ 0` the marginal utility is nondecreasing in `ε`, so `E(u'ε) ≥ 0`, and the first term is
positive; for `b ≥ 1` both terms are nonpositive and the covariance is negative. -/
theorem claim_2_1_l {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    (hmean : ∫ ε, ε ∂μ = 0) (hnd : 0 < μ {ε | ε ≠ 0}) {du : ℝ → ℝ} (hdc : Continuous du)
    (hdu : ∀ x, 0 < du x) (hsa : StrictAnti du) {R k b : ℝ} (hR : 0 < R)
    (h7 : (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) + ∫ ε, du (k + b * ε) * ε ∂μ = 0) :
    0 < b ∧ b < 1 := by
  have hg : Integrable (fun ε => du (k + b * ε)) μ := ex2_integrable hM (hdc.comp (by fun_prop))
  have hgε : Integrable (fun ε => du (k + b * ε) * ε) μ :=
    ex2_integrable hM ((hdc.comp (by fun_prop)).mul continuous_id)
  have hid : Integrable (fun ε : ℝ => ε) μ := ex2_integrable hM continuous_id
  -- `E[u' ε] = E[(u'(k + bε) - u'(k)) ε]` since `E ε = 0`
  have hcov : ∫ ε, du (k + b * ε) * ε ∂μ = ∫ ε, (du (k + b * ε) - du k) * ε ∂μ := by
    have : (fun ε => (du (k + b * ε) - du k) * ε) = fun ε => du (k + b * ε) * ε - du k * ε := by
      funext ε; ring
    rw [this, integral_sub hgε (hid.const_mul _), integral_const_mul, hmean, mul_zero, sub_zero]
  have hcovi : Integrable (fun ε => (du (k + b * ε) - du k) * ε) μ := by
    have : (fun ε => (du (k + b * ε) - du k) * ε) = fun ε => du (k + b * ε) * ε - du k * ε := by
      funext ε; ring
    rw [this]; exact hgε.sub (hid.const_mul _)
  have hEpos : 0 < ∫ ε, du (k + b * ε) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ε =>
      (hdu _).le) hg]
    have : Function.support (fun ε => du (k + b * ε)) = Set.univ :=
      Set.eq_univ_of_forall fun ε => (hdu _).ne'
    rw [this, measure_univ]; exact one_pos
  constructor
  · by_contra hb
    replace hb := not_lt.mp hb
    have hnn : ∀ ε, 0 ≤ (du (k + b * ε) - du k) * ε := by
      intro ε
      rcases le_or_gt ε 0 with he | he
      · have : du (k + b * ε) - du k ≤ 0 := by
          have := hsa.antitone (show k ≤ k + b * ε by nlinarith); linarith
        nlinarith
      · have : 0 ≤ du (k + b * ε) - du k := by
          have := hsa.antitone (show k + b * ε ≤ k by nlinarith); linarith
        nlinarith
    have h1 : 0 ≤ ∫ ε, du (k + b * ε) * ε ∂μ := by
      rw [hcov]; exact integral_nonneg hnn
    have h2 : 0 < (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) :=
      mul_pos hEpos (div_pos (by linarith) hR)
    linarith
  · by_contra hb
    replace hb := not_lt.mp hb
    have hb0 : 0 < b := by linarith
    have hneg : ∀ ε, ε ≠ 0 → (du (k + b * ε) - du k) * ε < 0 := by
      intro ε he
      rcases lt_or_gt_of_ne he with he | he
      · have : 0 < du (k + b * ε) - du k := by
          have := hsa (show k + b * ε < k by nlinarith); linarith
        nlinarith
      · have : du (k + b * ε) - du k < 0 := by
          have := hsa (show k < k + b * ε by nlinarith); linarith
        nlinarith
    have hneg' : ∀ ε, 0 ≤ -((du (k + b * ε) - du k) * ε) := by
      intro ε
      rcases eq_or_ne ε 0 with he | he
      · rw [he]; simp
      · linarith [hneg ε he]
    have h1 : ∫ ε, du (k + b * ε) * ε ∂μ < 0 := by
      rw [hcov]
      have hpos : 0 < ∫ ε, -((du (k + b * ε) - du k) * ε) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hneg')
          hcovi.neg]
        refine hnd.trans_le (measure_mono fun ε he => ?_)
        simp only [Function.mem_support]
        have := hneg ε he
        linarith
      rw [integral_neg] at hpos
      linarith
    have h2 : (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hEpos.le (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hR.le)
    linarith

/-- **Instance** of `eq_6` and `eq_7` (Tirole, §2.1, p. 40): with a degenerate noise (`μ = δ₀`),
CARA utility `u(w) = -e^{-w}`, `R = 1` and `w₀ = 0`, the contract `a = -1/2`, `b = 1` is optimal:
it satisfies the participation constraint and maximizes `Πᵉ` subject to it. -/
theorem ex2_instance_eq6 :
    cara 1 0 ≤ ex2EU (Measure.dirac 0) (cara 1) 1 (-1 / 2) 1 ∧
      ∀ a' b', cara 1 0 ≤ ex2EU (Measure.dirac 0) (cara 1) 1 a' b' →
        ex2Profit 1 a' b' ≤ ex2Profit 1 (-1 / 2) 1 := by
  have hd : ∀ a' b', ex2EU (Measure.dirac 0) (cara 1) 1 a' b' = cara 1 (a' + b' ^ 2 / 2) := by
    intro a' b'
    unfold ex2EU
    rw [integral_dirac]
    norm_num
  refine ⟨by rw [hd]; norm_num, fun a' b' h => ?_⟩
  rw [hd] at h
  have := (cara_strictMono one_pos).le_iff_le.1 h
  unfold ex2Profit
  nlinarith [sq_nonneg (b' - 1)]

/-- **Claim** (Tirole, §2.4, p. 50). "If the manager is risk-averse, the effort `e` induced by
the optimal wage structure differs from `e*`": in Example 2, at a slope `b` satisfying (7) with a
strictly risk-averse manager and nondegenerate noise, the induced effort `b/R` is strictly below
the full-information effort `e* = 1/R` (X-inefficiency). -/
theorem claim_2_4_b {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    (hmean : ∫ ε, ε ∂μ = 0) (hnd : 0 < μ {ε | ε ≠ 0}) {du : ℝ → ℝ} (hdc : Continuous du)
    (hdu : ∀ x, 0 < du x) (hsa : StrictAnti du) {R k b : ℝ} (hR : 0 < R)
    (h7 : (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) + ∫ ε, du (k + b * ε) * ε ∂μ = 0) :
    b / R < 1 / R :=
  div_lt_div_of_pos_right (claim_2_1_l hM hmean hnd hdc hdu hsa hR h7).2 hR

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Yardstick competition and Exercise 2 (sole versus dual sourcing)

Tirole, *The Theory of the Firm*, §2.2, pp. 41-42, with footnote 78, and Exercise 2
(pp. 41-42, answer pp. 55-56).

* Yardstick competition in Example 1 with perfectly correlated technologies: `claim_2_2_a`
  (both managers working is an equilibrium of the game the contract induces, at the
  full-information wage `w₀ + Φ`), `footnote_78` (both shirking is also an equilibrium).
* Exercise 2: a project costs `C = β - e`, `β ∈ [β̲, β̄]`; the manager has utility
  `u(w) - Φ(e)`, `u = -∞` below the subsistence wage `w̄` and `ū + λ(w - w̄)` above it, with
  `λ ≤ Φ'`, and he is infinitely risk averse over `β` (max-min). `U₀ = ū - Φ(e*)`.
  `exercise_2_i` (full information: `w = w̄`, `e = e*`, cost `w̄ + Eβ - e*`), `exercise_2_ii`
  (asymmetric information: the cost-target contract is optimal, cost `w̄ + β̄ - e*`), and
  `exercise_2_iii` (two managers: the yardstick contract attains the full-information cost
  `2w̄ + Eβ - e*`; dual sourcing is preferred iff `w̄ ≤ β̄ - Eβ`).

Effort is real-valued (the mimicking efforts of the answer can be negative); `Φ` is strictly
convex (`Φ'' > 0`).
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- **Claim** (Tirole, §2.2, p. 41). Yardstick competition in Example 1 with perfectly correlated
technologies. The contract pays `w₀ + Φ` to a manager whose profit is at least the other's, and a
punishment wage `P` to a manager whose profit is lower. If the other manager works, working gives
`u(w₀)` (profits are always equal), while shirking gives the full-information wage without effort
when profits coincide (probability `1 - (x - y)`) and `P` when the other's profit is higher
(probability `x - y`). If `P` is low enough ("heavily fined"), both managers working is an
equilibrium, and each receives the full-information wage `w₀ + Φ`; with `u` unbounded below such a
`P` exists. -/
theorem claim_2_2_a {u : ℝ → ℝ} {x y Φ w₀ : ℝ} (hxy : y < x) :
    (∀ P, (1 - (x - y)) * u (w₀ + Φ) + (x - y) * u P ≤ u w₀ →
        (1 - (x - y)) * u (w₀ + Φ) + (x - y) * u P ≤ u (w₀ + Φ - Φ)) ∧
      ((∀ m, ∃ P, u P < m) →
        ∃ P, (1 - (x - y)) * u (w₀ + Φ) + (x - y) * u P ≤ u w₀) := by
  refine ⟨fun P h => by rwa [add_sub_cancel_right], fun hunb => ?_⟩
  obtain ⟨P, hP⟩ := hunb ((u w₀ - (1 - (x - y)) * u (w₀ + Φ)) / (x - y))
  refine ⟨P, ?_⟩
  have hd : 0 < x - y := by linarith
  rw [lt_div_iff₀ hd] at hP
  linarith

/-- **Footnote 78** (Tirole, p. 41). "With our formulation, both not working is also an
equilibrium": if the other manager shirks, shirking yields `u(w₀ + Φ)` (profits always equal),
whereas working yields the high profit or the same profit, hence the wage `w₀ + Φ` minus the effort
cost, `u(w₀) < u(w₀ + Φ)`. -/
theorem footnote_78 {u : ℝ → ℝ} (hmono : StrictMono u) {Φ w₀ : ℝ} (hΦ : 0 < Φ) :
    u (w₀ + Φ - Φ) < u (w₀ + Φ) := by
  rw [add_sub_cancel_right]; exact hmono (by linarith)

/-- The cost bound behind Exercise 2: a wage `w ≥ w̄` and an effort `e` that give the manager at
least `U₀ = ū - Φ(e*)` (with `λ ≤ Φ'(e*)`, `Φ` convex) satisfy `w - e ≥ w̄ - e*`. -/
theorem ex2s_pointwise {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hconv : ConvexOn ℝ Set.univ Φ) {lam wbar ubar estar : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ dΦ estar) {w e : ℝ} (hw : wbar ≤ w)
    (hIR : ubar - Φ estar ≤ ubar + lam * (w - wbar) - Φ e) : wbar - estar ≤ w - e := by
  rcases le_or_gt estar e with he | he
  · have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex hconv (Set.mem_univ estar)
      (Set.mem_univ e) (hΦ estar).hasDerivWithinAt
    have : lam * (e - estar) ≤ dΦ estar * (e - estar) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    have : lam * (e - estar) ≤ lam * (w - wbar) := by linarith
    have := le_of_mul_le_mul_left this hlam
    linarith
  · linarith

/-- **Exercise 2(i)** (Tirole, pp. 41-42, 55). With full information (`β` and/or `e` observable),
the principal chooses a state-contingent wage `w(β) ≥ w̄` and effort `e(β)` giving the manager at
least `U₀` in every state. Every such arrangement has expected cost
`E[w(β) + β - e(β)] ≥ w̄ + Eβ - e*`, attained by `w = w̄`, `e = e*` for all `β` (this needs only
`λ ≤ Φ'(e*)`). The distribution `μ` of `β` is any probability measure on `[β̲, β̄]`. -/
theorem exercise_2_i {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hconv : ConvexOn ℝ Set.univ Φ) {lam wbar ubar estar βl βh : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ dΦ estar) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ β ∂μ, β ∈ Set.Icc βl βh) (hβ : Integrable (fun β : ℝ => β) μ)
    {w e : ℝ → ℝ}
    (hw : ∀ β ∈ Set.Icc βl βh, wbar ≤ w β)
    (hIR : ∀ β ∈ Set.Icc βl βh, ubar - Φ estar ≤ ubar + lam * (w β - wbar) - Φ (e β))
    (hint : Integrable (fun β => w β + β - e β) μ) :
    wbar + (∫ β, β ∂μ) - estar ≤ ∫ β, (w β + β - e β) ∂μ ∧
      ∫ β, (wbar + β - estar) ∂μ = wbar + (∫ β, β ∂μ) - estar ∧
      ubar - Φ estar ≤ ubar + lam * (wbar - wbar) - Φ estar := by
  have hconst : ∫ β, (wbar + β - estar) ∂μ = wbar + (∫ β, β ∂μ) - estar := by
    have e : (fun β => wbar + β - estar) = fun β => (wbar - estar) + β := by
      funext β; ring
    rw [e, integral_add (integrable_const _) hβ, integral_const, probReal_univ, one_smul]
    ring
  refine ⟨?_, hconst, by simp⟩
  rw [← hconst]
  refine integral_mono_ae (((integrable_const _).add hβ).sub (integrable_const _)) hint ?_
  filter_upwards [hsupp] with β hb
  have := ex2s_pointwise hΦ hconv hlam hle (hw β hb) (hIR β hb)
  linarith

/-- Strict convexity on four points: if `p₁ < p₂ < p₄` and `p₁ + p₄ = p₂ + p₃`, then
`Φ(p₂) + Φ(p₃) < Φ(p₁) + Φ(p₄)`. -/
theorem ex2s_four {Φ : ℝ → ℝ} (hsc : StrictConvexOn ℝ Set.univ Φ) {p₁ p₂ p₃ p₄ : ℝ}
    (h12 : p₁ < p₂) (h24 : p₂ < p₄)
    (hsum : p₁ + p₄ = p₂ + p₃) : Φ p₂ + Φ p₃ < Φ p₁ + Φ p₄ := by
  have hd : 0 < p₄ - p₁ := by linarith
  set t := (p₄ - p₂) / (p₄ - p₁) with ht
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : t < 1 := by rw [div_lt_one hd]; linarith
  have hp2 : t * p₁ + (1 - t) * p₄ = p₂ := by
    rw [ht]; field_simp; ring
  have hp3 : (1 - t) * p₁ + t * p₄ = p₃ := by
    have : (1 - t) * p₁ + t * p₄ = p₁ + p₄ - (t * p₁ + (1 - t) * p₄) := by ring
    rw [this, hp2]; linarith
  have a1 := hsc.2 (Set.mem_univ p₁) (Set.mem_univ p₄) (by linarith : p₁ ≠ p₄) ht0
    (by linarith : (0 : ℝ) < 1 - t) (by ring)
  have a2 := hsc.2 (Set.mem_univ p₁) (Set.mem_univ p₄) (by linarith : p₁ ≠ p₄)
    (by linarith : (0 : ℝ) < 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at a1 a2
  rw [hp2] at a1
  rw [hp3] at a2
  linarith

/-- The manager's best response in Exercise 2(ii): in state `β` the effort `e(β)` reaches a cost
with wage at least `w̄` (finite utility) and maximizes `λ w(β - e) - Φ(e)` among such efforts. -/
def Ex2sBestResponse (Φ w : ℝ → ℝ) (lam wbar β eβ : ℝ) : Prop :=
  wbar ≤ w (β - eβ) ∧ ∀ e', wbar ≤ w (β - e') → lam * w (β - e') - Φ e' ≤ lam * w (β - eβ) - Φ eβ

/-- **Exercise 2(ii)** (Tirole, p. 42, answer pp. 55-56). Under asymmetric information the wage
depends on the realized cost `C` only. Let the effort rule `e(·)` be the manager's best response in
every state `β ∈ [β̲, β̄]` and satisfy his (max-min) participation constraint
`min_β [ū + λ(w(C(β)) - w̄) - Φ(e(β))] ≥ U₀`. Then the principal's cost `w(C(β)) + C(β)` is at least
its value in the worst state `β̄`, which is at least `w̄ + β̄ - e*`; hence the expected cost is at
least `w̄ + β̄ - e*`. The contract `w = w̄` if `C ≤ β̄ - e*`, `w < w̄` otherwise, attains it: the
manager's best response is `e(β) = β - β̄ + e*`, he gets at least `U₀`, and the cost is
`w̄ + β̄ - e*` in every state. -/
theorem exercise_2_ii {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hsc : StrictConvexOn ℝ Set.univ Φ) {lam wbar ubar estar βl βh : ℝ} (hlam : 0 < lam)
    (hle : ∀ e, lam ≤ dΦ e) (hβlh : βl ≤ βh) :
    (∀ (w e : ℝ → ℝ), (∀ β ∈ Set.Icc βl βh, Ex2sBestResponse Φ w lam wbar β (e β)) →
        (∀ β ∈ Set.Icc βl βh, ubar - Φ estar ≤ ubar + lam * (w (β - e β) - wbar) - Φ (e β)) →
        ∀ β ∈ Set.Icc βl βh, wbar + βh - estar ≤ w (βh - e βh) + (βh - e βh) ∧
          w (βh - e βh) + (βh - e βh) ≤ w (β - e β) + (β - e β)) ∧
      (let wt : ℝ → ℝ := fun C => if C ≤ βh - estar then wbar else wbar - 1
       ∀ β ∈ Set.Icc βl βh, Ex2sBestResponse Φ wt lam wbar β (β - βh + estar) ∧
         ubar - Φ estar ≤ ubar + lam * (wt (β - (β - βh + estar)) - wbar) -
           Φ (β - βh + estar) ∧
         wt (β - (β - βh + estar)) + (β - (β - βh + estar)) = wbar + βh - estar) := by
  have hconv := hsc.convexOn
  -- `Φ` is increasing
  have hdpos : ∀ e, 0 < dΦ e := fun e => hlam.trans_le (hle e)
  have hmono : StrictMono Φ := strictMono_of_hasDerivAt_pos hΦ hdpos
  constructor
  · intro w e hBR hIR β hβ
    have hβh : βh ∈ Set.Icc βl βh := ⟨hβlh, le_rfl⟩
    obtain ⟨hwβ, hBRβ⟩ := hBR β hβ
    obtain ⟨hwh, hBRh⟩ := hBR βh hβh
    set a := βh - e βh with ha
    set c := β - e β with hc
    refine ⟨?_, ?_⟩
    · have := ex2s_pointwise hΦ hconv hlam (hle estar) hwh (hIR βh hβh)
      linarith
    -- single crossing: `C(β) ≤ C(β̄)`
    have hca : c ≤ a := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hβlt : β < βh := by
        rcases hβ.2.lt_or_eq with h | h
        · exact h
        · exfalso; subst h; linarith
      have i1 := hBRβ (β - a) (by rw [show β - (β - a) = a by ring]; exact hwh)
      have i2 := hBRh (βh - c) (by rw [show βh - (βh - c) = c by ring]; exact hwβ)
      rw [show β - (β - a) = a by ring] at i1
      rw [show βh - (βh - c) = c by ring] at i2
      have e1 : e β = β - c := by rw [hc]; ring
      have e2 : e βh = βh - a := by rw [ha]; ring
      rw [e1] at i1
      rw [e2] at i2
      have := ex2s_four hsc (p₁ := β - c) (p₂ := β - a) (p₃ := βh - c) (p₄ := βh - a)
        (by linarith) (by linarith) (by ring)
      linarith
    -- mimicking `C(β̄)` in state `β`
    have i1 := hBRβ (β - a) (by rw [show β - (β - a) = a by ring]; exact hwh)
    rw [show β - (β - a) = a by ring] at i1
    have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex hconv (Set.mem_univ (β - a))
      (Set.mem_univ (e β)) (hΦ (β - a)).hasDerivWithinAt
    have hge : 0 ≤ e β - (β - a) := by rw [hc] at hca; linarith
    have : lam * (e β - (β - a)) ≤ dΦ (β - a) * (e β - (β - a)) :=
      mul_le_mul_of_nonneg_right (hle _) hge
    have hfin : lam * (e β - (β - a)) ≤ lam * (w c - w a) := by linarith
    have := le_of_mul_le_mul_left hfin hlam
    have e1 : e β = β - c := by rw [hc]; ring
    rw [e1] at this
    linarith
  · intro wt β hβ
    have hC : β - (β - βh + estar) = βh - estar := by ring
    refine ⟨⟨?_, fun e' he' => ?_⟩, ?_, ?_⟩
    · simp only [wt, hC, le_refl, ↓reduceIte]
    · simp only [wt] at he' ⊢
      rw [hC]
      simp only [le_refl, ↓reduceIte]
      split_ifs at he' ⊢ with h
      · have : β - βh + estar ≤ e' := by linarith
        have := hmono.monotone this
        linarith
      · linarith
    · simp only [wt, hC, le_refl, ↓reduceIte, sub_self, mul_zero, add_zero]
      have := hmono.monotone (show β - βh + estar ≤ estar by linarith [hβ.2])
      linarith
    · simp only [wt, hC, le_refl, ↓reduceIte]
      ring

/-- **Exercise 2(iii)** (Tirole, p. 42, answer p. 56). Two managers face the same `β`; the
principal's gross cost is `min(C₁, C₂)` with `Cᵢ = β - eᵢ`. Under the yardstick contract
`w(Cᵢ, Cⱼ) = w̄` if `Cᵢ = Cⱼ`, `< w̄` (here `w̄ - 1`) if `Cᵢ > Cⱼ`, and
`w̄ + Φ'(e*)(Cⱼ - Cᵢ)/λ` if `Cᵢ < Cⱼ`:
(a) if the other manager exerts `e*`, effort `e*` is a best response (it maximizes
`ū + λ(w - w̄) - Φ(e)` over the efforts with `w ≥ w̄`) and yields exactly `U₀`;
(b) in every state the principal's cost is `2w̄ + β - e*`;
(c) no arrangement (even with full information) giving both managers `w ≥ w̄` and at least `U₀`
costs less in any state;
(d) dual sourcing (cost `2w̄ + Eβ - e*`) is preferred to sole sourcing (`w̄ + β̄ - e*`) iff
`w̄ ≤ β̄ - Eβ`. -/
theorem exercise_2_iii {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hconv : ConvexOn ℝ Set.univ Φ) {lam wbar ubar estar : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ dΦ estar) :
    let wy : ℝ → ℝ → ℝ := fun Ci Cj =>
      if Ci = Cj then wbar else if Cj < Ci then wbar - 1 else wbar + dΦ estar * (Cj - Ci) / lam
    (∀ β e, wbar ≤ wy (β - e) (β - estar) →
        ubar + lam * (wy (β - e) (β - estar) - wbar) - Φ e ≤
          ubar + lam * (wy (β - estar) (β - estar) - wbar) - Φ estar) ∧
      (∀ β, ubar + lam * (wy (β - estar) (β - estar) - wbar) - Φ estar = ubar - Φ estar) ∧
      (∀ β, wy (β - estar) (β - estar) + wy (β - estar) (β - estar) +
        min (β - estar) (β - estar) = 2 * wbar + β - estar) ∧
      (∀ β w₁ w₂ e₁ e₂, wbar ≤ w₁ → wbar ≤ w₂ →
        ubar - Φ estar ≤ ubar + lam * (w₁ - wbar) - Φ e₁ →
        ubar - Φ estar ≤ ubar + lam * (w₂ - wbar) - Φ e₂ →
        2 * wbar + β - estar ≤ w₁ + w₂ + min (β - e₁) (β - e₂)) ∧
      (∀ Eβ βh : ℝ, 2 * wbar + Eβ - estar ≤ wbar + βh - estar ↔ wbar ≤ βh - Eβ) := by
  intro wy
  refine ⟨fun β e hw => ?_, fun β => by simp [wy], fun β => by simp [wy]; ring,
    fun β w₁ w₂ e₁ e₂ h1 h2 hi1 hi2 => ?_, fun Eβ βh => by constructor <;> intro h <;> linarith⟩
  · simp only [wy, ↓reduceIte] at hw ⊢
    split_ifs at hw ⊢ with h₁ h₂
    · have : e = estar := by linarith
      rw [this]
    · linarith
    · -- `e > e*`: the reward is linear in `e - e*`, and `Φ` lies above its tangent
      have hgt : estar < e := by
        have hne : e ≠ estar := fun h => h₁ (by rw [h])
        have : estar ≤ e := by linarith [not_lt.mp h₂]
        exact lt_of_le_of_ne this (Ne.symm hne)
      have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex hconv (Set.mem_univ estar)
        (Set.mem_univ e) (hΦ estar).hasDerivWithinAt
      have e1 : lam * (wbar + dΦ estar * (β - estar - (β - e)) / lam - wbar) =
          dΦ estar * (e - estar) := by field_simp; ring
      rw [e1]
      linarith
  · have p1 := ex2s_pointwise hΦ hconv hlam hle h1 hi1
    have p2 := ex2s_pointwise hΦ hconv hlam hle h2 hi2
    rcases le_total e₁ e₂ with h | h
    · rw [min_eq_right (by linarith)]; linarith
    · rw [min_eq_left (by linarith)]; linarith

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limits to discretion: takeovers, supervision; profit maximization and the market

Tirole, *The Theory of the Firm*, §2.2, pp. 42-45 (takeovers, supervision; footnote 87) and §2.4,
p. 50.

* `claim_2_2_b`: the Grossman-Hart free-rider problem, as printed: a non-pivotal shareholder
  tenders only if the tender price is at least the post-raid value, so the raider cannot both buy
  shares and make a profit on them; with any positive takeover cost no raid is profitable.
* `claim_2_2_c`: dilution rewards the raider; `claim_2_2_d`: a large shareholder gains on his own
  shares even if the others free-ride, but internalizes only his share of the value increase, so
  his incentive to take over the firm may be too small.
* `claim_2_2_e`: team production with equal sharing (`50¢` per dollar) leads each employee to
  underprovide effort; `claim_2_2_f` (Holmström): efficient incentives with linear sharing rules
  require a marginal share of `$1` for each of the `n ≥ 2` employees, so the budget must be broken;
  `footnote_87`: the employees would then collude to expand production.
* `claim_2_4_a`: separability of internal organization and the output decision: the expected
  profit `P(q)q - (E c̃)q - E w(c̃)` and `P(q)q - (E c̃)q` have the same maximizers, so the firm is
  observationally equivalent to a monopoly with cost `c̃`.
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §2.2, p. 43). The free-rider problem of Grossman and Hart (1980). A small
(non-pivotal) shareholder compares the tender price `p` with the post-raid value `v₁` of a share he
keeps; he tenders only if `p ≥ v₁`. Hence any fraction `f ≥ 0` of shares the raider acquires gives
him a profit `f(v₁ - p) ≤ 0` on them: "he cannot both buy the shares and make a profit on them".
With a takeover cost `K > 0` (information gathering), every raid that acquires shares loses
money. -/
theorem claim_2_2_b {v₁ p f K : ℝ} (htender : 0 < f → v₁ ≤ p) (hf : 0 ≤ f) (hK : 0 < K) :
    f * (v₁ - p) ≤ 0 ∧ f * (v₁ - p) - K < 0 := by
  have : f * (v₁ - p) ≤ 0 := by
    rcases hf.lt_or_eq with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos hf (by linarith [htender h])
    · rw [← h, zero_mul]
  exact ⟨this, by linarith⟩

/-- **Claim** (Tirole, §2.2, p. 43). Dilution: if after a successful raid the raider can divert `φ`
per share from minority shareholders, a minority share is worth `v₁ - φ`, small shareholders tender
at `p = v₁ - φ`, and the raider earns `fφ` on a fraction `f` of the shares: dilution "is tantamount
to a reward to the raider, and encourages takeovers". -/
theorem claim_2_2_c {v₁ φ f K : ℝ} (hφ : 0 < φ) (hf : 0 < f) (hK : K < f * φ) :
    v₁ - φ ≤ v₁ - φ ∧ 0 < f * (v₁ - (v₁ - φ)) ∧ 0 < f * (v₁ - (v₁ - φ)) - K := by
  refine ⟨le_rfl, by rw [sub_sub_cancel]; positivity, by rw [sub_sub_cancel]; linarith⟩

/-- **Claim** (Tirole, §2.2, p. 43). A large shareholder with stake `α` who raises the value of the
firm from `v₀` to `v₁` at cost `K` gains `α(v₁ - v₀) - K` even if the other shareholders free-ride
(he makes no profit on purchased shares). He internalizes only the increase in the value of his
own shares: whenever `α(v₁ - v₀) < K ≤ v₁ - v₀`, the takeover is socially worthwhile but he does
not undertake it ("their incentive … may be too small"). -/
theorem claim_2_2_d {α v₀ v₁ K : ℝ} (hα : α < 1) (hv : v₀ < v₁) :
    α * (v₁ - v₀) < v₁ - v₀ ∧
      (α * (v₁ - v₀) < K → K ≤ v₁ - v₀ → α * (v₁ - v₀) - K < 0 ∧ 0 ≤ (v₁ - v₀) - K) := by
  refine ⟨by nlinarith, fun h1 h2 => ⟨by linarith, by linarith⟩⟩

/-- **Claim** (Tirole, §2.2, p. 45). Team production with equal sharing: when two employees share
every extra dollar equally, each receives only `50¢` for each dollar he generates. With output
`e` from effort cost `e²/2`, his privately optimal effort is `1/2`, while the efficient effort is
`1`: the free-rider problem leads each to contribute too little. -/
theorem claim_2_2_e :
    (∀ e : ℝ, e / 2 - e ^ 2 / 2 ≤ 1 / 2 / 2 - (1 / 2) ^ 2 / 2) ∧
      (∀ e : ℝ, e - e ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2) ∧ (1 / 2 : ℝ) < 1 := by
  refine ⟨fun e => by nlinarith [sq_nonneg (e - 1 / 2)], fun e => by nlinarith [sq_nonneg (e - 1)],
    by norm_num⟩

/-- **Claim** (Tirole, §2.2, p. 45), Holmström's budget-breaking argument with linear sharing
rules. Suppose employee `i` receives `sᵢ Y + tᵢ` of the team's output `Y = ∑ eⱼ` and has effort cost
`eᵢ²/2`. He chooses the efficient effort `1` only if `sᵢ = 1` ("if a decision yields one extra
dollar to the firm …, the employee must receive that extra dollar"). Then the marginal distribution
of profits is `∑ sᵢ = n`, which exceeds the marginal output `1` when `n ≥ 2`: the budget constraint
`∑ wᵢ = Y` must be broken by a source. -/
theorem claim_2_2_f {n : ℕ} (hn : 2 ≤ n) (s : Fin n → ℝ)
    (heff : ∀ i, ∀ e : ℝ, s i * e - e ^ 2 / 2 ≤ s i * 1 - 1 ^ 2 / 2) :
    (∀ i, s i = 1) ∧ 1 < ∑ i, s i := by
  have hs : ∀ i, s i = 1 := by
    intro i
    have := heff i (s i)
    nlinarith [sq_nonneg (s i - 1)]
  refine ⟨hs, ?_⟩
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : 1 < n)

/-- **Footnote 87** (Tirole, p. 45). With a source paying each of the two employees `$1` for every
extra dollar, the employees "have an incentive to get together to expand production beyond its
noncooperative level": jointly they maximize `2(e₁ + e₂) - e₁²/2 - e₂²/2`, whose optimum `eᵢ = 2`
exceeds the noncooperative effort `1`. -/
theorem footnote_87 :
    (∀ e₁ e₂ : ℝ, 2 * (e₁ + e₂) - e₁ ^ 2 / 2 - e₂ ^ 2 / 2 ≤ 2 * (2 + 2) - 2 ^ 2 / 2 - 2 ^ 2 / 2) ∧
      (∀ e : ℝ, 1 * e - e ^ 2 / 2 ≤ 1 * 1 - 1 ^ 2 / 2) ∧ (1 : ℝ) < 2 := by
  refine ⟨fun e₁ e₂ => by nlinarith [sq_nonneg (e₁ - 2), sq_nonneg (e₂ - 2)],
    fun e => by nlinarith [sq_nonneg (e - 1)], by norm_num⟩

/-- **Claim** (Tirole, §2.4, p. 50). Given the optimal wage structure and the effort it induces,
the shareholders' expected profit is `E Π = P(q)q - (E c̃)q - E w(c̃)`. The choice of `q` does not
affect the managerial-control problem, so `q` maximizes `E Π` iff it maximizes `P(q)q - (E c̃)q`:
for an outside observer the firm behaves like a monopoly without X-inefficiency whose cost has the
distribution of `c̃`. -/
theorem claim_2_4_a (P : ℝ → ℝ) (Ec Ew q : ℝ) :
    (∀ q', P q' * q' - Ec * q' - Ew ≤ P q * q - Ec * q - Ew) ↔
      (∀ q', P q' * q' - Ec * q' ≤ P q * q - Ec * q) :=
  ⟨fun h q' => by linarith [h q'], fun h q' => by linarith [h q']⟩

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supplementary section: the principal-agent relationship

Tirole, *The Theory of the Firm*, §3, pp. 51-54, with footnotes 103-104.

Tirole's parametrized-distribution formulation (profit with density `f(Π; e)`) is MWG's
hidden-action model `HAModel` (MWG Ch. 14), whose definitions we use; profits have a density with
respect to an arbitrary measure `ν` (Tirole: Lebesgue measure on `[Π̲, Π̄]`).

* `footnote_103`: with observable effort the risk-neutral shareholders give the manager full
  insurance (MWG, Proposition 14.B.1 and its uniqueness).
* `claim_3_a`: with fewer observables the shareholders can expect at most their full-information
  profit.
* `claim_3_b`: a risk-neutral manager (`U = w - Φ(e)`): the participation constraint binds, and
  selling the firm at `p = EΠ(e*) - Φ(e*) - U₀` attains the full-information profit (MWG,
  Proposition 14.B.2).
* `claim_3_c`, `footnote_104`: an infinitely risk-averse manager chooses the lowest effort when
  the support of profit does not move with effort; with a moving support, a penalty below the
  presumed lower bound implements any effort.
* `eq_10`: the manager's first-order condition.
* `eq_12`: the pointwise first-order condition `1/u'(w(Π)) = λ + η f_e/f` characterizes the
  maximizer of the Lagrangian integrand; `claim_3_d`: the second-order condition in `w(Π)` holds.
* `claim_3_e`: the multipliers are strictly positive ("as can easily be shown"), when the induced
  effort has `Φ'(e) > 0`.
* `eq_12'`, `claim_3_f`: two efforts: (12') with `λ, η > 0` at every optimal scheme (MWG,
  Lemma 14.B.1), and the optimal wage is increasing iff the likelihood ratio is decreasing.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory MWG.PrincipalAgent

/-- **Footnote 103** (Tirole, p. 52). Fix the effort `e` (observable). The risk-neutral
shareholders maximize `E[Π - w(Π)]` subject to `E Ũ(w(Π)) ≥ U₀`, i.e. minimize the expected wage:
the constant wage `w̄` with `Ũ(w̄) = U₀` (here `v(w̄) = ū + g(e)`) is optimal, and if `Ũ` is
strictly concave every optimal scheme equals it almost everywhere ("the wage is independent of
profit").
-/
theorem footnote_103 {ε : Type*} {M : HAModel ε} (hM : M.Standing)
    (hsc : StrictConcaveOn ℝ Set.univ M.v) {e : ε} {wbar : ℝ}
    (hwbar : M.v wbar = M.ubar + M.g e) :
    M.IsCostMin e (fun _ => wbar) ∧ ∀ w, M.IsCostMin e w → ∀ᵐ x ∂M.ν, w x = wbar :=
  ⟨HAModel.ha_fixed_wage_costMin hM hwbar, fun _ hw => HAModel.ha_costMin_unique hM hsc hw hwbar⟩

/-- **Claim** (Tirole, §3, p. 52). "Because the contract is contingent on fewer variables, the
shareholders have less control and therefore can expect, at most, their expected full-information
profit": every effort and scheme feasible when only profit is observed gives at most the profit of
an optimal full-information contract. -/
theorem claim_3_a {ε : Type*} {M : HAModel ε} {e₀ e : ε} {w₀ w : ℝ → ℝ}
    (hobs : M.IsObsOptimal e₀ w₀) (h : M.HAFeasible e w) : M.OP e w ≤ M.OP e₀ w₀ :=
  hobs.2 e w (HAModel.ha_value_le_obs h)

/-- **Claim** (Tirole, §3, p. 52). A risk-neutral manager, `U(w, e) = w - Φ(e)`. Every contract
giving him at least `U₀` yields the shareholders at most `EΠ(e) - Φ(e) - U₀` ("the individual
rationality constraint … can easily be shown to be binding"), hence at most the full-information
profit `EΠ(e*) - Φ(e*) - U₀`. Selling the firm at `p = EΠ(e*) - Φ(e*) - U₀` (wage `w(Π) = Π - p`)
is accepted (his payoff is exactly `U₀`), induces `e*`, and gives the shareholders exactly the
full-information profit. -/
theorem claim_3_b {ε : Type*} {M : HAModel ε} (hM : M.Standing) (hv : ∀ w, M.v w = w)
    {estar : ε} (hmax : ∀ e, M.GP e - M.g e - M.ubar ≤ M.GP estar - M.g estar - M.ubar) :
    (∀ e w, M.ObsFeasible e w → M.OP e w ≤ M.GP e - M.g e - M.ubar ∧
        (M.OP e w = M.GP e - M.g e - M.ubar ↔ M.EU e w = M.ubar)) ∧
      let p := M.GP estar - M.g estar - M.ubar
      M.IsHAOptimal estar (fun x => x - p) ∧ M.EU estar (fun x => x - p) = M.ubar ∧
        M.OP estar (fun x => x - p) = p := by
  refine ⟨fun e w hw => ?_, HAModel.proposition_14_B_2 hM hv hmax⟩
  have hOP := HAModel.ha_OP_eq hM hw.1 e
  have hEV : M.EV e w = M.EW e w := by
    unfold HAModel.EV HAModel.EW; simp only [hv]
  have hEU : M.EU e w = M.EW e w - M.g e := by unfold HAModel.EU; rw [hEV]
  have h2 := hw.2
  rw [hEU] at h2
  rw [hOP, hEU]
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

/-- The lexicographic preference of an infinitely income-risk-averse manager (Tirole, p. 53): the
pair (minimum wage `m₁`, effort `e₁`) is strictly preferred to (`m₂`, `e₂`) iff `m₁ > m₂`, or
`m₁ = m₂` and `e₁ < e₂`. -/
def LexPrefers (m₁ e₁ m₂ e₂ : ℝ) : Prop := m₂ < m₁ ∨ (m₁ = m₂ ∧ e₁ < e₂)

/-- **Claim** (Tirole, §3, p. 53). An infinitely income-risk-averse manager facing a scheme `w`
when the support `S` of profit does not depend on effort: his lowest possible wage
`inf w(S)` is effort-independent, so he strictly prefers the lowest effort `e̲` to any higher
effort. No incentive can be given; the shareholders pay a constant wage. -/
theorem claim_3_c (w : ℝ → ℝ) (S : Set ℝ) {el e : ℝ} (he : el < e) :
    LexPrefers (sInf (w '' S)) el (sInf (w '' S)) e :=
  Or.inr ⟨rfl, he⟩

/-- **Footnote 104** (Tirole, p. 53). A moving support: the support of profit under effort `e` is
`[Π̲(e), Π̄]` with `Π̲` strictly increasing. The scheme paying `w̄` when `Π ≥ Π̲(e₀)` and a penalty
`P < w̄` otherwise gives minimum wage `w̄` under every `e ≥ e₀` and `P` under every `e < e₀`; an
infinitely risk-averse manager therefore strictly prefers `e₀` to every other effort ("a moving
support is basically equivalent to full information"). -/
theorem footnote_104 {Pl : ℝ → ℝ} (hPl : StrictMono Pl) {Pbar wbar P e₀ : ℝ} (hP : P < wbar)
    (hsupp : ∀ e, Pl e ≤ Pbar) :
    let w : ℝ → ℝ := fun x => if Pl e₀ ≤ x then wbar else P
    (∀ e, e₀ ≤ e → sInf (w '' Set.Icc (Pl e) Pbar) = wbar) ∧
      (∀ e, e < e₀ → sInf (w '' Set.Icc (Pl e) Pbar) = P) ∧
      ∀ e, e ≠ e₀ → LexPrefers wbar e₀ (sInf (w '' Set.Icc (Pl e) Pbar)) e := by
  intro w
  have hge : ∀ e, e₀ ≤ e → w '' Set.Icc (Pl e) Pbar = {wbar} := by
    intro e he
    ext z
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨x, ⟨hx1, -⟩, rfl⟩
      simp only [(hPl.monotone he).trans hx1, ↓reduceIte]
    · rintro rfl
      exact ⟨Pl e, ⟨le_rfl, hsupp e⟩, by simp only [hPl.monotone he, ↓reduceIte]⟩
  have hlt : ∀ e, e < e₀ → sInf (w '' Set.Icc (Pl e) Pbar) = P := by
    intro e he
    have hmem : P ∈ w '' Set.Icc (Pl e) Pbar :=
      ⟨Pl e, ⟨le_rfl, hsupp e⟩, by simp only [w, not_le.mpr (hPl he), ↓reduceIte]⟩
    refine le_antisymm (csInf_le ⟨P, ?_⟩ hmem) (le_csInf ⟨P, hmem⟩ ?_)
    · rintro z ⟨x, -, rfl⟩
      simp only [w]; split_ifs <;> linarith
    · rintro z ⟨x, -, rfl⟩
      simp only [w]; split_ifs <;> linarith
  refine ⟨fun e he => by rw [hge e he, csInf_singleton], hlt, fun e hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hlt e h]; exact Or.inl hP
  · rw [hge e h.le, csInf_singleton]; exact Or.inr ⟨rfl, h⟩

/-- **Equation (10)** (Tirole, §3, p. 53). If the manager's expected utility of income
`E(e) = ∫ u(w(Π)) f(Π; e) dΠ` has derivative `∫ u(w(Π)) f_e(Π; e) dΠ` at an effort `e` that
maximizes `E(e) - Φ(e)` over an open set of efforts, then
`∫ u(w(Π)) f_e(Π; e) dΠ - Φ'(e) = 0`. -/
theorem eq_10 {ν : Measure ℝ} {u w : ℝ → ℝ} {f fe : ℝ → ℝ → ℝ} {Φ dΦ : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) {e : ℝ} (he : e ∈ D)
    (hdiff : HasDerivAt (fun e' => ∫ x, u (w x) * f x e' ∂ν) (∫ x, u (w x) * fe x e ∂ν) e)
    (hΦ : HasDerivAt Φ (dΦ e) e)
    (hmax : ∀ e' ∈ D, (∫ x, u (w x) * f x e' ∂ν) - Φ e' ≤ (∫ x, u (w x) * f x e ∂ν) - Φ e) :
    (∫ x, u (w x) * fe x e ∂ν) - dΦ e = 0 := by
  have hloc : IsLocalMax (fun e' => (∫ x, u (w x) * f x e' ∂ν) - Φ e') e :=
    Filter.eventually_of_mem (hD.mem_nhds he) hmax
  exact hloc.hasDerivAt_eq_zero (hdiff.sub hΦ)

/-- The Lagrangian integrand of §3 at a profit level with density `f`, derivative `f_e`, as a
function of the wage `w` there (Tirole, p. 53). -/
noncomputable def laIntegrand (u : ℝ → ℝ) (prof f fe lam eta Φe dΦe U₀ w : ℝ) : ℝ :=
  (prof - w) * f + lam * (u w - Φe - U₀) * f + eta * (u w * fe - dΦe * f)

/-- **Equation (12)** (Tirole, §3, p. 53). At a profit level where `f(Π; e) > 0`, the wage `w₀`
maximizes the Lagrangian integrand over all wages if and only if
`1/u'(w₀) = λ + η f_e(Π; e)/f(Π; e)` (for `u` differentiable, `u' > 0`, `u` concave). -/
theorem eq_12 {u du : ℝ → ℝ} (hu : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w)
    (hconc : ConcaveOn ℝ Set.univ u) {prof f fe lam eta Φe dΦe U₀ : ℝ} (hf : 0 < f) (w₀ : ℝ) :
    (∀ w, laIntegrand u prof f fe lam eta Φe dΦe U₀ w ≤
        laIntegrand u prof f fe lam eta Φe dΦe U₀ w₀) ↔ 1 / du w₀ = lam + eta * (fe / f) := by
  have hderiv : HasDerivAt (laIntegrand u prof f fe lam eta Φe dΦe U₀)
      (-f + (lam * f + eta * fe) * du w₀) w₀ := by
    have h1 := ((hasDerivAt_const w₀ prof).sub (hasDerivAt_id w₀)).mul_const f
    have h2 := ((((hu w₀).sub_const Φe).sub_const U₀).const_mul lam).mul_const f
    have h3 := (((hu w₀).mul_const fe).sub_const (dΦe * f)).const_mul eta
    unfold laIntegrand
    convert (h1.add h2).add h3 using 1
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  constructor
  · intro hmax
    have hloc : IsLocalMax (laIntegrand u prof f fe lam eta Φe dΦe U₀) w₀ :=
      Filter.Eventually.of_forall hmax
    have h0 := hloc.hasDerivAt_eq_zero hderiv
    have hd := hdu w₀
    field_simp
    have : (lam * f + eta * fe) * du w₀ = f := by linarith
    nlinarith [this]
  · intro hfoc w
    have hd := hdu w₀
    have hk : lam * f + eta * fe = f / du w₀ := by
      have : lam + eta * (fe / f) = 1 / du w₀ := hfoc.symm
      field_simp at this ⊢
      linarith
    have hkpos : 0 ≤ lam * f + eta * fe := by rw [hk]; positivity
    have ht := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ w₀) (Set.mem_univ w)
      (hu w₀).hasDerivWithinAt
    have key : laIntegrand u prof f fe lam eta Φe dΦe U₀ w - laIntegrand u prof f fe lam eta Φe dΦe
        U₀ w₀ = -(w - w₀) * f + (lam * f + eta * fe) * (u w - u w₀) := by
      unfold laIntegrand; ring
    have : (lam * f + eta * fe) * (u w - u w₀) ≤ (lam * f + eta * fe) * (du w₀ * (w - w₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos
    have e2 : (lam * f + eta * fe) * (du w₀ * (w - w₀)) = f * (w - w₀) := by
      rw [hk]; field_simp
    linarith

/-- **Claim** (Tirole, §3, p. 53): the second-order condition for the choice of `w(Π)`. If (12)
holds at `w₀` (with `f > 0`, `u' > 0`) and `u''(w₀) < 0`, the coefficient `λf + ηf_e = f/u'(w₀)` is
positive, so the second derivative `(λf + ηf_e)u''(w₀)` of the Lagrangian integrand is negative. -/
theorem claim_3_d {du : ℝ → ℝ} {f fe lam eta w₀ d2u : ℝ} (hf : 0 < f) (hdu : 0 < du w₀)
    (hd2 : d2u < 0) (hfoc : 1 / du w₀ = lam + eta * (fe / f)) :
    0 < lam * f + eta * fe ∧ (lam * f + eta * fe) * d2u < 0 := by
  have hk : lam * f + eta * fe = f / du w₀ := by
    have : lam + eta * (fe / f) = 1 / du w₀ := hfoc.symm
    field_simp at this ⊢
    linarith
  have hpos : 0 < lam * f + eta * fe := by rw [hk]; positivity
  exact ⟨hpos, mul_neg_of_pos_of_neg hpos hd2⟩

/-- **Equation (12')** (Tirole, §3, p. 54). Two efforts `e_L`, `e_H`: at every optimal scheme for
inducing `e_H` (strict first-order stochastic dominance, `Φ(e_H) > Φ(e_L)`, `u'` strictly
decreasing) there are `λ, η > 0` with `1/u'(w(Π)) = λ + η(1 - f_L(Π)/f_H(Π))` almost everywhere
(MWG, Lemma 14.B.1 and (14.B.10)). -/
theorem eq_12' {ε : Type*} {M : HAModel ε} (hM : M.Standing) {eL eH : ε}
    (hE : ∀ e, e = eL ∨ e = eH) (hfosd : M.FOSD eH eL) (hg : M.g eL < M.g eH)
    (hda : StrictAnti M.dv) {w : ℝ → ℝ} (hw : M.IsHACostMin eH w) :
    ∃ lam eta : ℝ, 0 < lam ∧ 0 < eta ∧
      ∀ᵐ x ∂M.ν, 1 / M.dv (w x) = lam + eta * (1 - M.f eL x / M.f eH x) :=
  HAModel.lemma_14_B_1_every hM hE hfosd hg hda hw

/-- **Claim** (Tirole, §3, p. 54). "The optimal wage function is increasing with the realized
profit if the likelihood ratio is decreasing" (and conversely): under (12') with `η > 0` and `u'`
strictly decreasing, `w` is nondecreasing iff `f_L/f_H` is nonincreasing (MWG, p. 485). -/
theorem claim_3_f {ε : Type*} {M : HAModel ε} (hda : StrictAnti M.dv)
    (hdv : ∀ w, 0 < M.dv w) {eL eH : ε} {w : ℝ → ℝ} {lam eta : ℝ} (heta : 0 < eta)
    (hfoc : ∀ x, 1 / M.dv (w x) = lam + eta * (1 - M.f eL x / M.f eH x)) :
    Monotone w ↔ Antitone fun x => M.f eL x / M.f eH x :=
  HAModel.ha_monotone_iff_mlrp hda hdv heta hfoc

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Supplementary section, continued: multipliers, the first-order approach, signals

Tirole, *The Theory of the Firm*, §3, pp. 53-55, with footnote 105.

* `claim_3_e`: in (12) the multipliers are strictly positive, `λ > 0` and `η > 0`, when the
  induced effort has `Φ'(e) > 0` ("as can easily be shown").
* `footnote_105`: integration by parts writes the manager's objective as
  `-∫ u'(w)w' F(Π; e) dΠ - Φ(e) + constant`, which is concave in `e` when `w' ≥ 0`, `F` is convex in
  `e` and `Φ` is convex.
* `eq_13`, `eq_14`: an extra signal `s` leaves the wage structure unchanged iff
  `g_e/g = f_e/f` (13), which, integrated over `e`, is equivalent to the factorization
  `g(Π, s; e) = m(Π, e) n(Π, s)` (14).
* `claim_3_g`: with two profit levels (and two efforts, separable utility), an optimal scheme
  inducing high effort has `0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- **Claim** (Tirole, §3, p. 53): "`λ` and `η` are … strictly positive, as can easily be shown".
Let profit have density `f > 0` (w.r.t. `ν`) at the induced effort `e`, with `∫ f = 1` and
`∫ f_e = 0`; let the manager's first-order condition (10) hold with `Φ'(e) > 0`,
`∫ u(w) f_e = Φ'(e)`; and let (12), `1/u'(w(Π)) = λ + η f_e/f`, hold almost everywhere, with `u`
strictly increasing and `u' > 0` strictly decreasing. Then `λ > 0` and `η > 0`. (`λ` is the
expectation of `1/u'`; if `η ≤ 0`, `w` would move against `f_e/f` and `∫ u(w) f_e ≤ 0`.) -/
theorem claim_3_e {ν : Measure ℝ} {u du w f fe : ℝ → ℝ} (hmono : StrictMono u)
    (hdu : ∀ y, 0 < du y) (hsa : StrictAnti du) (hf : ∀ x, 0 < f x)
    (hf1 : ∫ x, f x ∂ν = 1) (hfe0 : ∫ x, fe x ∂ν = 0) (hfi : Integrable f ν)
    (hfei : Integrable fe ν) (hufe : Integrable (fun x => u (w x) * fe x) ν) {lam eta dΦe : ℝ}
    (hdΦ : 0 < dΦe) (h10 : ∫ x, u (w x) * fe x ∂ν = dΦe)
    (h12 : ∀ᵐ x ∂ν, 1 / du (w x) = lam + eta * (fe x / f x)) : 0 < lam ∧ 0 < eta := by
  have hν : ν ≠ 0 := by
    intro h; rw [h, integral_zero_measure] at hf1; exact zero_ne_one hf1
  have hνu : 0 < ν Set.univ := by
    rw [pos_iff_ne_zero]; intro h; exact hν (Measure.measure_univ_eq_zero.1 h)
  set B : ℝ → ℝ := fun y => 1 / du y with hB
  have hBmono : StrictMono B := fun a b hab => one_div_lt_one_div_of_lt (hdu b) (hsa hab)
  -- `(B(w) - λ) f = η f_e` almost everywhere
  have hg : ∀ᵐ x ∂ν, (B (w x) - lam) * f x = eta * fe x := by
    filter_upwards [h12] with x hx
    simp only [hB, hx]
    field_simp [(hf x).ne']
    ring
  have hgi : Integrable (fun x => (B (w x) - lam) * f x) ν :=
    (hfei.const_mul eta).congr (hg.mono fun x hx => hx.symm)
  have hg0 : ∫ x, (B (w x) - lam) * f x ∂ν = 0 := by
    rw [integral_congr_ae hg, integral_const_mul, hfe0, mul_zero]
  constructor
  · -- `λ = ∫ (1/u'(w)) f > 0`
    have hBi : Integrable (fun x => B (w x) * f x) ν := by
      have : (fun x => B (w x) * f x) = fun x => (B (w x) - lam) * f x + lam * f x := by
        funext x; ring
      rw [this]; exact hgi.add (hfi.const_mul lam)
    have hlam : ∫ x, B (w x) * f x ∂ν = lam := by
      have : (fun x => B (w x) * f x) = fun x => (B (w x) - lam) * f x + lam * f x := by
        funext x; ring
      rw [this, integral_add hgi (hfi.const_mul lam), hg0, integral_const_mul, hf1]; ring
    have hBpos : ∀ x, 0 < B (w x) * f x := fun x => mul_pos (one_div_pos.2 (hdu _)) (hf x)
    rw [← hlam, integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (hBpos x).le) hBi]
    have : Function.support (fun x => B (w x) * f x) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hBpos x).ne'
    rw [this]; exact hνu
  · by_contra heta
    replace heta := not_lt.mp heta
    -- if `f_e = 0` a.e., (10) fails
    have hzero : (∀ᵐ x ∂ν, fe x = 0) → False := by
      intro h
      have h0 : (fun x => u (w x) * fe x) =ᵐ[ν] fun _ => (0 : ℝ) :=
        h.mono fun x hx => by simp only [hx, mul_zero]
      have : ∫ x, u (w x) * fe x ∂ν = 0 := by
        rw [integral_congr_ae h0, integral_zero]
      linarith
    rcases heta.lt_or_eq with hneg | hz
    · -- `η < 0`
      have hη : eta ≠ 0 := hneg.ne
      -- constant-sign cases force `g = 0` a.e.
      have hconst : (∀ x, 0 ≤ (B (w x) - lam) * f x) ∨ (∀ x, (B (w x) - lam) * f x ≤ 0) →
          False := by
        intro hc
        apply hzero
        have hgz : ∀ᵐ x ∂ν, (B (w x) - lam) * f x = 0 := by
          rcases hc with hc | hc
          · exact (integral_eq_zero_iff_of_nonneg (fun x => hc x) hgi).1 hg0
          · have hn : ∫ x, -((B (w x) - lam) * f x) ∂ν = 0 := by rw [integral_neg, hg0, neg_zero]
            have := (integral_eq_zero_iff_of_nonneg (fun x => by
              change (0 : ℝ) ≤ -((B (w x) - lam) * f x); linarith [hc x]) hgi.neg).1 hn
            filter_upwards [this] with x hx
            simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hx
            exact hx
        filter_upwards [hgz, hg] with x h1 h2
        rw [h1] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_left hη
      set S := {y | B y ≤ lam} with hS
      -- a threshold `c` with `(u(w) - c)(B(w) - λ) ≥ 0` everywhere
      obtain ⟨c, hc⟩ : ∃ c, ∀ x, 0 ≤ (u (w x) - c) * (B (w x) - lam) := by
        by_cases hne : S.Nonempty
        · by_cases hbdd : BddAbove S
          · refine ⟨u (sSup S), fun x => ?_⟩
            rcases le_or_gt (B (w x)) lam with hx | hx
            · have : w x ≤ sSup S := le_csSup hbdd hx
              have := hmono.monotone this
              nlinarith
            · have : sSup S ≤ w x := by
                refine csSup_le hne fun y hy => ?_
                by_contra hlt
                replace hlt := not_le.mp hlt
                have := hBmono hlt
                have hy' : B y ≤ lam := hy
                linarith
              have := hmono.monotone this
              nlinarith
          · exfalso
            apply hconst
            right
            intro x
            rw [not_bddAbove_iff] at hbdd
            obtain ⟨z, hz, hlt⟩ := hbdd (w x)
            have := hBmono hlt
            have hz' : B z ≤ lam := hz
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf x).le
        · exfalso
          apply hconst
          left
          intro x
          have : lam < B (w x) := by
            by_contra h
            exact hne ⟨w x, not_lt.mp h⟩
          exact mul_nonneg (by linarith) (hf x).le
      -- hence `∫ u(w)(B(w) - λ) f ≥ 0`, i.e. `η ∫ u(w) f_e ≥ 0`
      have hui : Integrable (fun x => u (w x) * ((B (w x) - lam) * f x)) ν :=
        (hufe.const_mul eta).congr (hg.mono fun x hx => by
          simp only [hx]; ring)
      have hge : 0 ≤ ∫ x, u (w x) * ((B (w x) - lam) * f x) ∂ν := by
        have h1 : ∫ x, u (w x) * ((B (w x) - lam) * f x) ∂ν =
            ∫ x, (u (w x) - c) * ((B (w x) - lam) * f x) ∂ν := by
          have : (fun x => (u (w x) - c) * ((B (w x) - lam) * f x)) =
              fun x => u (w x) * ((B (w x) - lam) * f x) - c * ((B (w x) - lam) * f x) := by
            funext x; ring
          rw [this, integral_sub hui (hgi.const_mul c), integral_const_mul, hg0, mul_zero,
            sub_zero]
        rw [h1]
        refine integral_nonneg fun x => ?_
        change 0 ≤ (u (w x) - c) * ((B (w x) - lam) * f x)
        rw [← mul_assoc]
        exact mul_nonneg (hc x) (hf x).le
      have heq : ∫ x, u (w x) * ((B (w x) - lam) * f x) ∂ν = eta * dΦe := by
        rw [← h10, ← integral_const_mul]
        refine integral_congr_ae (hg.mono fun x hx => ?_)
        simp only [hx]; ring
      rw [heq] at hge
      nlinarith
    · -- `η = 0`: then `w` is a.e. constant and `∫ u(w) f_e = 0`
      apply hzero
      have hB0 : ∀ᵐ x ∂ν, B (w x) = lam := by
        filter_upwards [hg] with x hx
        rw [hz, zero_mul] at hx
        have := (mul_eq_zero.1 hx).resolve_right (hf x).ne'
        linarith
      have : (ae ν).NeBot := ae_neBot.2 hν
      obtain ⟨x₀, hx₀⟩ := hB0.exists
      have hw : ∀ᵐ x ∂ν, w x = w x₀ := by
        filter_upwards [hB0] with x hx
        exact hBmono.injective (hx.trans hx₀.symm)
      have hw' : (fun x => u (w x) * fe x) =ᵐ[ν] fun x => u (w x₀) * fe x :=
        hw.mono fun x hx => by simp only [hx]
      have : ∫ x, u (w x) * fe x ∂ν = 0 := by
        rw [integral_congr_ae hw', integral_const_mul, hfe0, mul_zero]
      exfalso
      linarith

/-- **Footnote 105** (Tirole, p. 54). On `[Π̲, Π̄]` let `U = u ∘ w` have derivative `U' = u'(w)w'`
and let `F(·; e)` have density `f(·; e)`, with `F(Π̲; e) = 0`, `F(Π̄; e) = 1`. Integration by parts
gives `∫ u(w) f(·; e) - Φ(e) = -∫ u'(w)w' F(·; e) - Φ(e) + U(Π̄)`, the constant being independent of
`e`. If `U' ≥ 0` (`w' ≥ 0`), `F(Π; ·)` is convex for every `Π` (`F_ee ≥ 0`) and `Φ` is convex
(`Φ'' ≥ 0`), the manager's objective is concave in `e`. -/
theorem footnote_105 {a b : ℝ} (hab : a ≤ b) {U dU Φ : ℝ → ℝ} {F f : ℝ → ℝ → ℝ}
    (hU : ∀ x ∈ Set.uIcc a b, HasDerivAt U (dU x) x)
    (hF : ∀ e, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => F y e) (f x e) x)
    (hdUi : IntervalIntegrable dU volume a b) (hfi : ∀ e, IntervalIntegrable (fun x => f x e)
      volume a b)
    (hFa : ∀ e, F a e = 0) (hFb : ∀ e, F b e = 1)
    (hprodi : ∀ e, IntervalIntegrable (fun x => dU x * F x e) volume a b)
    (hdU : ∀ x ∈ Set.Icc a b, 0 ≤ dU x) (hFconv : ∀ x, ConvexOn ℝ Set.univ (F x))
    (hΦ : ConvexOn ℝ Set.univ Φ) :
    (∀ e, (∫ x in a..b, U x * f x e) - Φ e = -(∫ x in a..b, dU x * F x e) - Φ e + U b) ∧
      ConcaveOn ℝ Set.univ fun e => (∫ x in a..b, U x * f x e) - Φ e := by
  have hibp : ∀ e, (∫ x in a..b, U x * f x e) = U b - ∫ x in a..b, dU x * F x e := by
    intro e
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hU (hF e) hdUi (hfi e), hFa, hFb]
    ring
  have hid : ∀ e, (∫ x in a..b, U x * f x e) - Φ e = -(∫ x in a..b, dU x * F x e) - Φ e + U b := by
    intro e; rw [hibp]; ring
  refine ⟨hid, ?_⟩
  have hconc : ConcaveOn ℝ Set.univ fun e => -(∫ x in a..b, dU x * F x e) := by
    refine ⟨convex_univ, fun e₁ _ e₂ _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    have hmono : (∫ x in a..b, dU x * F x (s * e₁ + t * e₂)) ≤
        ∫ x in a..b, (s * (dU x * F x e₁) + t * (dU x * F x e₂)) := by
      refine intervalIntegral.integral_mono_on hab (hprodi _)
        (((hprodi e₁).const_mul s).add ((hprodi e₂).const_mul t)) fun x hx => ?_
      have := (hFconv x).2 (Set.mem_univ e₁) (Set.mem_univ e₂) hs ht hst
      simp only [smul_eq_mul] at this
      have := mul_le_mul_of_nonneg_left this (hdU x hx)
      linarith
    rw [intervalIntegral.integral_add ((hprodi e₁).const_mul s) ((hprodi e₂).const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    linarith
  have := (hconc.sub hΦ).add_const (U b)
  have heq : (fun e => (∫ x in a..b, U x * f x e) - Φ e) =
      (fun e => -(∫ x in a..b, dU x * F x e)) - Φ + fun _ => U b := by
    funext e
    simp only [Pi.add_apply, Pi.sub_apply]
    exact hid e
  rw [heq]
  exact this

/-- **Equation (14) ⟹ (13)** (Tirole, §3, p. 54). If `g(Π, s; e) = m(Π, e)n(Π, s)` with
`m > 0`, `n > 0`, then `g_e/g = m_e/m`; and the marginal density `f(Π; e) = m(Π, e)N(Π)` with
`N = ∫ n(Π, s) ds > 0` has `f_e/f = m_e/m`. Hence (13) holds: the wage depends only on `Π`.
(Stated at a fixed `(Π, s)`, as functions of `e`.) -/
theorem eq_14 {m : ℝ → ℝ} {dm e n N : ℝ} (hm : HasDerivAt m dm e) (hm0 : 0 < m e)
    (hn : 0 < n) (hN : 0 < N) :
    HasDerivAt (fun e' => m e' * n) (dm * n) e ∧ HasDerivAt (fun e' => m e' * N) (dm * N) e ∧
      dm * n / (m e * n) = dm * N / (m e * N) := by
  refine ⟨hm.mul_const n, hm.mul_const N, ?_⟩
  field_simp

/-- **Equation (13) ⟹ (14)** (Tirole, §3, p. 54): "equation 13, if integrated with respect to
`e`, is equivalent to the existence of two functions `m` and `n` such that `g = mn`". At a fixed
`(Π, s)`, if `g(e) > 0` and `f(e) > 0` are differentiable with `g'/g = f'/f` for every `e`, then
`g(e) = f(e) n` for a constant `n` (so (14) holds with `m = f`). Moreover (12'') and (12) give the
same wage iff (13) holds (for `η ≠ 0`). -/
theorem eq_13 {g f dg df : ℝ → ℝ} (hg : ∀ e, HasDerivAt g (dg e) e)
    (hf : ∀ e, HasDerivAt f (df e) e) (hg0 : ∀ e, 0 < g e) (hf0 : ∀ e, 0 < f e)
    (h13 : ∀ e, dg e / g e = df e / f e) :
    (∃ n, ∀ e, g e = f e * n) ∧
      ∀ lam eta e : ℝ, eta ≠ 0 → (lam + eta * (dg e / g e) = lam + eta * (df e / f e) ↔
        dg e / g e = df e / f e) := by
  refine ⟨?_, fun lam eta e heta => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  · have hq : ∀ e, HasDerivAt (fun e' => g e' / f e') 0 e := by
      intro e
      have := (hg e).div (hf e) (hf0 e).ne'
      convert this using 1
      have h := h13 e
      field_simp [(hg0 e).ne', (hf0 e).ne'] at h ⊢
      linarith
    have hconst := is_const_of_deriv_eq_zero (fun e => (hq e).differentiableAt)
      (fun e => (hq e).deriv)
    refine ⟨g 0 / f 0, fun e => ?_⟩
    have := hconst e 0
    field_simp [(hf0 e).ne', (hf0 0).ne'] at this ⊢
    linarith
  · have := add_left_cancel h
    exact mul_left_cancel₀ heta this

/-- **Claim** (Tirole, §3, p. 55). "Only when there are two possible profit levels, `Π₁` and
`Π₂`, does one necessarily have `0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`." Two profit levels `Π₁ < Π₂`, two
efforts with probabilities `x > y` of `Π₂` and disutilities `Φ > 0` and `0`, separable utility
`u(w) - Φ(e)` with `u` continuous, strictly increasing and strictly concave. Let `(w₁, w₂)`
minimize the expected wage among schemes satisfying the incentive and participation constraints
for high effort, and suppose inducing high effort is optimal for the shareholders (it does at
least as well as low effort at the cheapest wage `w_L`, `u(w_L) = U₀`). Then
`0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`. -/
theorem claim_3_g {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ Set.univ u) {x y Φ U₀ P₁ P₂ wL w₁ w₂ : ℝ} (hy : 0 < y)
    (hxy : y < x) (hx1 : x < 1) (hΦ : 0 < Φ) (hP : P₁ < P₂) (hwL : u wL = U₀)
    (hIC : y * u w₂ + (1 - y) * u w₁ ≤ x * u w₂ + (1 - x) * u w₁ - Φ)
    (hPC : U₀ ≤ x * u w₂ + (1 - x) * u w₁ - Φ)
    (hmin : ∀ v₁ v₂, y * u v₂ + (1 - y) * u v₁ ≤ x * u v₂ + (1 - x) * u v₁ - Φ →
      U₀ ≤ x * u v₂ + (1 - x) * u v₁ - Φ → x * w₂ + (1 - x) * w₁ ≤ x * v₂ + (1 - x) * v₁)
    (hhigh : y * P₂ + (1 - y) * P₁ - wL ≤ x * (P₂ - w₂) + (1 - x) * (P₁ - w₁)) :
    0 < (w₂ - w₁) / (P₂ - P₁) ∧ (w₂ - w₁) / (P₂ - P₁) < 1 := by
  have hx0 : 0 < x := hy.trans hxy
  have hw : w₁ < w₂ := by
    by_contra h
    have := hmono.monotone (not_lt.mp h)
    nlinarith
  -- the incentive constraint binds
  have hbind : y * u w₂ + (1 - y) * u w₁ = x * u w₂ + (1 - x) * u w₁ - Φ := by
    by_contra hne
    have hslack := lt_of_le_of_ne hIC hne
    set Ubar := x * u w₂ + (1 - x) * u w₁ with hUbar
    have hlo : u w₁ ≤ Ubar := by
      have := hmono hw; rw [hUbar]; nlinarith
    have hhi : Ubar ≤ u w₂ := by
      have := hmono hw; rw [hUbar]; nlinarith
    obtain ⟨c, hc, huc⟩ := intermediate_value_Icc hw.le hcont.continuousOn ⟨hlo, hhi⟩
    have hjen : Ubar < u (x * w₂ + (1 - x) * w₁) := by
      have := hsc.2 (Set.mem_univ w₂) (Set.mem_univ w₁) hw.ne' hx0 (by linarith : 0 < 1 - x)
        (by ring)
      simpa [smul_eq_mul] using this
    have hcm : c < x * w₂ + (1 - x) * w₁ := by
      rw [← huc] at hjen; exact hmono.lt_iff_lt.1 hjen
    set G : ℝ → ℝ := fun t => x * u ((1 - t) * w₂ + t * c) + (1 - x) * u ((1 - t) * w₁ + t * c)
      - Φ - (y * u ((1 - t) * w₂ + t * c) + (1 - y) * u ((1 - t) * w₁ + t * c)) with hG
    have hGc : Continuous G := by simp only [hG]; fun_prop
    have hG0 : 0 < G 0 := by simp only [hG]; norm_num; linarith
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < G t ∧ t ∈ Set.Ioo (0 : ℝ) 1 :=
      ((hGc.continuousAt.eventually (lt_mem_nhds hG0)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT one_pos)
    obtain ⟨t, hGt, ht⟩ := hev.exists
    have hconc := hsc.concaveOn
    have hcv : ∀ w, (1 - t) * u w + t * u c ≤ u ((1 - t) * w + t * c) := by
      intro w
      have := hconc.2 (Set.mem_univ w) (Set.mem_univ c) (by linarith [ht.2] : 0 ≤ 1 - t)
        ht.1.le (by ring)
      simpa [smul_eq_mul] using this
    have hPCt : U₀ ≤ x * u ((1 - t) * w₂ + t * c) + (1 - x) * u ((1 - t) * w₁ + t * c) - Φ := by
      have a1 := mul_le_mul_of_nonneg_left (hcv w₂) hx0.le
      have a2 := mul_le_mul_of_nonneg_left (hcv w₁) (by linarith : (0 : ℝ) ≤ 1 - x)
      have : x * ((1 - t) * u w₂ + t * u c) + (1 - x) * ((1 - t) * u w₁ + t * u c) = Ubar := by
        rw [huc, hUbar]; ring
      linarith
    have hICt : y * u ((1 - t) * w₂ + t * c) + (1 - y) * u ((1 - t) * w₁ + t * c) ≤
        x * u ((1 - t) * w₂ + t * c) + (1 - x) * u ((1 - t) * w₁ + t * c) - Φ := by
      simp only [hG] at hGt; linarith
    have := hmin _ _ hICt hPCt
    have hcost : x * ((1 - t) * w₂ + t * c) + (1 - x) * ((1 - t) * w₁ + t * c) =
        (1 - t) * (x * w₂ + (1 - x) * w₁) + t * c := by ring
    rw [hcost] at this
    nlinarith [ht.1]
  -- the low-effort expected wage under the scheme exceeds `w_L` (Jensen)
  have hjen : y * u w₂ + (1 - y) * u w₁ < u (y * w₂ + (1 - y) * w₁) := by
    have := hsc.2 (Set.mem_univ w₂) (Set.mem_univ w₁) hw.ne' hy (by linarith : 0 < 1 - y)
      (by ring)
    simpa [smul_eq_mul] using this
  have hyw : wL < y * w₂ + (1 - y) * w₁ := by
    apply hmono.lt_iff_lt.1
    rw [hwL]; linarith
  have hd : 0 < P₂ - P₁ := by linarith
  constructor
  · exact div_pos (by linarith) hd
  · rw [div_lt_one hd]
    nlinarith

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 1 [0] and 2 [0, 4]

Tirole, *The Theory of Industrial Organization*, Review Exercises, p. 461.

* Review Exercise 1 [0]: (i) and (iv) are verbal (definition; discussion of alternative
  rationales and empirical tests); `review_exercise_1_ii` (with ex post bargaining over the
  gains from trade, a relationship-specific investment is below the efficient level),
  `review_exercise_1_iii` (when both parties invest, both underinvest).
* Review Exercise 2 [0, 4]: monopoly manufacturer with cost `q²/2`, monopoly retailer facing
  `q = a - p` (`a = 1`; `a = 2` after the retailer's investment). `review_exercise_2_i`
  (integrated profit `1/6`), `review_exercise_2_ii` (linear tariff: `p_w = 3/5`, `Πᵐ = 1/10`,
  `Πʳ = 1/25`), `review_exercise_2_iii` (two-part tariff: `Πᵐ = 1/6`, `Πʳ = 0`),
  `review_exercise_2_iv` (the retailer invests under a linear tariff iff `ε < 3/25`),
  `review_exercise_2_v` (it does not invest under a two-part tariff, and the manufacturer then
  earns less, `1/6 < 2/5`, than under a linear tariff).
-/

namespace TIO.TheoryOfTheFirm

/-- **Review Exercise 1(ii)** (Tirole, p. 461). A two-period model: the supplier invests `I ∈ D`
ex ante, creating ex post gains from trade `S(I)`; with no ex ante price, the ex post price splits
the gains, giving the supplier a share `α ∈ (0, 1)`. Every private optimum `I_p` (maximizing
`αS(I) - I`) is at most every efficient investment `I_s` (maximizing `S(I) - I`); if moreover `D` is
open and `S` is differentiable at `I_p`, then `I_p < I_s`: underinvestment. -/
theorem review_exercise_1_ii {S : ℝ → ℝ} {D : Set ℝ} {α Ip Is : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hIp : Ip ∈ D) (hIs : Is ∈ D) (hp : ∀ J ∈ D, α * S J - J ≤ α * S Ip - Ip)
    (hs : ∀ J ∈ D, S J - J ≤ S Is - Is) :
    Ip ≤ Is ∧ (IsOpen D → ∀ dS, HasDerivAt S dS Ip → Ip < Is) := by
  have hle : Ip ≤ Is := by
    by_contra h
    replace h := not_le.mp h
    have a1 := hp Is hIs
    have a2 := hs Ip hIp
    have hpos : 0 < S Ip - S Is := by nlinarith
    nlinarith
  refine ⟨hle, fun hD dS hd => lt_of_le_of_ne hle fun heq => ?_⟩
  have hloc1 : IsLocalMax (fun J => α * S J - J) Ip :=
    Filter.eventually_of_mem (hD.mem_nhds hIp) hp
  have hloc2 : IsLocalMax (fun J => S J - J) Ip :=
    Filter.eventually_of_mem (hD.mem_nhds hIp) (fun J hJ => heq ▸ hs J hJ)
  have h1 := hloc1.hasDerivAt_eq_zero ((hd.const_mul α).sub (hasDerivAt_id Ip))
  have h2 := hloc2.hasDerivAt_eq_zero (hd.sub (hasDerivAt_id Ip))
  have : dS = 1 := by linarith
  rw [this] at h1
  linarith

/-- **Review Exercise 1(iii)** (Tirole, p. 461). Both parties invest: the supplier's investment
`I` lowers cost `C(I)`, the buyer's `J` raises value `V(J)`, and ex post bargaining gives the
supplier a share `α ∈ (0, 1)` of `V(J) - C(I)` and the buyer `1 - α`. At any equilibrium `(I*, J*)`
of the investment game (each investment a best response) and any efficient pair `(I_s, J_s)`
(maximizing `V(J) - C(I) - I - J`), both parties underinvest weakly: `I* ≤ I_s`, `J* ≤ J_s`. -/
theorem review_exercise_1_iii {C V : ℝ → ℝ} {α Ie Je Is Js : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hI : ∀ I, α * (V Je - C I) - I ≤ α * (V Je - C Ie) - Ie)
    (hJ : ∀ J, (1 - α) * (V J - C Ie) - J ≤ (1 - α) * (V Je - C Ie) - Je)
    (hs : ∀ I J, V J - C I - I - J ≤ V Js - C Is - Is - Js) : Ie ≤ Is ∧ Je ≤ Js := by
  constructor
  · have := (review_exercise_1_ii (S := fun I => -C I) (D := Set.univ) hα0 hα1 (Set.mem_univ Ie)
      (Set.mem_univ Is) (fun I _ => by have := hI I; nlinarith)
      (fun I _ => by have := hs I Js; linarith)).1
    exact this
  · exact (review_exercise_1_ii (S := fun J => V J) (D := Set.univ) (α := 1 - α)
      (by linarith) (by linarith) (Set.mem_univ Je) (Set.mem_univ Js)
      (fun J _ => by have := hJ J; nlinarith)
      (fun J _ => by have := hs Is J; linarith)).1

/-- **Review Exercise 2(i)** (Tirole, p. 461). Under vertical integration the aggregate profit
`(1 - q)q - q²/2` is maximized at `q = 1/3`, where it equals `1/6`. -/
theorem review_exercise_2_i :
    (∀ q : ℝ, (1 - q) * q - q ^ 2 / 2 ≤ 1 / 6) ∧
      (1 - 1 / 3) * (1 / 3 : ℝ) - (1 / 3) ^ 2 / 2 = 1 / 6 :=
  ⟨fun q => by nlinarith [sq_nonneg (q - 1 / 3)], by norm_num⟩

/-- **Review Exercise 2(ii)** (Tirole, p. 461), for demand `q = a - p`. Under a linear tariff
`T(q) = p_w q` the retailer's unique best response is `q = (a - p_w)/2`; the manufacturer's profit
`p_w(a - p_w)/2 - (a - p_w)²/8` is uniquely maximized at `p_w = 3a/5`, with `Πᵐ = a²/10` and
`Πʳ = a²/25` (with `a = 1`: `1/10` and `1/25`). -/
theorem review_exercise_2_ii (a pw : ℝ) :
    (∀ q, (a - q - pw) * q ≤ (a - (a - pw) / 2 - pw) * ((a - pw) / 2)) ∧
      (∀ p, p * ((a - p) / 2) - ((a - p) / 2) ^ 2 / 2 ≤ a ^ 2 / 10) ∧
      (∀ p, p * ((a - p) / 2) - ((a - p) / 2) ^ 2 / 2 = a ^ 2 / 10 → p = 3 * a / 5) ∧
      3 * a / 5 * ((a - 3 * a / 5) / 2) - ((a - 3 * a / 5) / 2) ^ 2 / 2 = a ^ 2 / 10 ∧
      (a - (a - 3 * a / 5) / 2 - 3 * a / 5) * ((a - 3 * a / 5) / 2) = a ^ 2 / 25 := by
  have key : ∀ p, p * ((a - p) / 2) - ((a - p) / 2) ^ 2 / 2 =
      a ^ 2 / 10 - 5 / 8 * (p - 3 * a / 5) ^ 2 := fun p => by ring
  refine ⟨fun q => by nlinarith [sq_nonneg (q - (a - pw) / 2)],
    fun p => by rw [key]; nlinarith [sq_nonneg (p - 3 * a / 5)], fun p h => ?_,
    by ring, by ring⟩
  rw [key] at h
  have : (p - 3 * a / 5) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Review Exercise 2(iii)** (Tirole, p. 461), for demand `q = a - p`. With a two-part tariff
`T(q) = A + p_w q`, `p_w = a/3` and `A = a²/9`, the retailer chooses `q = a/3`, earns zero, and the
manufacturer earns the integrated profit `a²/6`; no tariff accepted by the retailer (retailer
profit `≥ 0`) gives the manufacturer more (with `a = 1`: `Πᵐ = 1/6`, `Πʳ = 0`). -/
theorem review_exercise_2_iii (a : ℝ) :
    (∀ q, (a - q - a / 3) * q ≤ (a - a / 3 - a / 3) * (a / 3)) ∧
      (a - a / 3 - a / 3) * (a / 3) - a ^ 2 / 9 = 0 ∧
      a ^ 2 / 9 + a / 3 * (a / 3) - (a / 3) ^ 2 / 2 = a ^ 2 / 6 ∧
      ∀ A pw q, 0 ≤ (a - q - pw) * q - A → A + pw * q - q ^ 2 / 2 ≤ a ^ 2 / 6 := by
  refine ⟨fun q => by nlinarith [sq_nonneg (q - a / 3)], by ring, by ring,
    fun A pw q h => by nlinarith [sq_nonneg (q - a / 3)]⟩

/-- **Review Exercise 2(iv)** (Tirole, p. 461). Under a linear tariff chosen after the investment
is observed, the retailer earns `a²/25`: `1/25` without investment and `4/25 - ε` with it (demand
`2 - p`). It invests iff `ε < 3/25`, in particular for `ε` small. -/
theorem review_exercise_2_iv (ε : ℝ) : (1 : ℝ) ^ 2 / 25 < 2 ^ 2 / 25 - ε ↔ ε < 3 / 25 := by
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- **Review Exercise 2(v)** (Tirole, p. 461). Under a two-part tariff the retailer earns zero
whatever the demand, so with `ε > 0` it does not invest (`0 - ε < 0`); the manufacturer then earns
`1/6`, less than the `2²/10 = 2/5` it earns under a linear tariff when the retailer invests
(`ε < 3/25`). The manufacturer prefers to be unable to extract the retailer's investment rent. -/
theorem review_exercise_2_v {ε : ℝ} (hε : 0 < ε) : 0 - ε < 0 ∧ (1 : ℝ) ^ 2 / 6 < 2 ^ 2 / 10 :=
  ⟨by linarith, by norm_num⟩

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 1: "both constraints are binding" fails for general concave `u`

Tirole, *The Theory of the Firm*, §2.1, Example 1, pp. 36-37 and 39.

"It is easily seen that, in the maximization of the shareholders' profits with respect to
equations 3 and 4, both constraints are binding" (p. 37). Under the book's hypotheses (`u`
increasing and concave with `lim_{w → -∞} u'(w) = +∞`, `Φ > 0`, `0 < y < x < 1`) this is false.

* `ex1u`: the utility `u(w) = w + 3 min(0, 1 - e^{-w})` (linear for `w ≥ 0`, `w + 3 - 3e^{-w}` for
  `w ≤ 0`): continuous, strictly increasing, concave, with `u'(w) = 1 + 3e^{-w} → +∞` as
  `w → -∞` (`ex1u_book_hypotheses`).
* `claim_2_1_d_false`: with `x = 3/4`, `y = 1/4`, `Φ = 2`, `w₀ = 0`, the wages `w₁ = 2`, `w₂ = 6`
  minimize the expected wage bill subject to (3) and (4) (indeed subject to (3) alone), and the
  participation constraint (4) is slack: the manager gets `3 > u(w₀) = 0`. Lowering `w₁` pushes
  `w₁ - Φ` into the steep region of `u`, where it hurts the working manager more than the
  shirking one, so the argument of p. 39 ("reduce `w₁` a bit; this would not impair incentives")
  fails.
* `claim_2_1_d_false_ic`: with the same `u` and `w₀ = 10`, the wages `w₁ = 6`, `w₂ = 14` are
  optimal and the incentive constraint (3) is slack (`u` is linear where these wages lie: the
  book's "concave" must be strict for (3) to bind).

The corrected statements: `claim_2_1_d` (constant absolute risk aversion: both constraints bind)
and `claim_2_1_d_ic` (for every continuous, strictly increasing, strictly concave `u` the
incentive constraint (3) binds; instance `claim_2_1_d_ic_instance`).
-/

namespace TIO.TheoryOfTheFirm

open Filter

/-- The utility of the counterexample: `u(w) = w + 3 min(0, 1 - e^{-w})`. -/
noncomputable def ex1u (w : ℝ) : ℝ := w + 3 * min 0 (1 - Real.exp (-w))

theorem ex1u_of_nonneg {w : ℝ} (hw : 0 ≤ w) : ex1u w = w := by
  have : 0 ≤ 1 - Real.exp (-w) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hw)
    linarith
  simp [ex1u, min_eq_left this]

theorem ex1u_of_nonpos {w : ℝ} (hw : w ≤ 0) : ex1u w = w + 3 - 3 * Real.exp (-w) := by
  have : 1 - Real.exp (-w) ≤ 0 := by
    have := Real.one_le_exp_iff.2 (neg_nonneg.2 hw)
    linarith
  rw [ex1u, min_eq_right this]
  ring

/-- `u(w) ≤ w`. -/
theorem ex1u_le (w : ℝ) : ex1u w ≤ w := by
  have : min 0 (1 - Real.exp (-w)) ≤ 0 := min_le_left _ _
  unfold ex1u
  linarith

/-- The slope of `u` is at least `1`: `t - s ≤ u(t) - u(s)` for `s ≤ t`. -/
theorem ex1u_sub_ge {s t : ℝ} (hst : s ≤ t) : t - s ≤ ex1u t - ex1u s := by
  have h : min 0 (1 - Real.exp (-s)) ≤ min 0 (1 - Real.exp (-t)) := by
    refine min_le_min le_rfl ?_
    have := Real.exp_le_exp.2 (neg_le_neg hst)
    linarith
  unfold ex1u
  linarith

theorem ex1u_strictMono : StrictMono ex1u := fun s t hst => by
  have := ex1u_sub_ge hst.le
  linarith

theorem ex1u_concave : ConcaveOn ℝ Set.univ ex1u := by
  have h1 : ConcaveOn ℝ Set.univ fun w : ℝ => -Real.exp (-w) + 1 :=
    MWG.PrincipalAgent.exA_strictConcave.concaveOn.add_const 1
  have h2 : ConcaveOn ℝ Set.univ ((fun _ : ℝ => (0 : ℝ)) ⊓ fun w : ℝ => -Real.exp (-w) + 1) :=
    (concaveOn_const 0 convex_univ).inf h1
  have h3 := (concaveOn_id (𝕜 := ℝ) convex_univ).add (h2.smul (show (0 : ℝ) ≤ 3 by norm_num))
  convert h3 using 1
  funext w
  simp only [ex1u, Pi.add_apply, id, Pi.inf_apply, smul_eq_mul]
  rw [show 1 - Real.exp (-w) = -Real.exp (-w) + 1 by ring]

/-- For `w < 0`, `u'(w) = 1 + 3e^{-w}`. -/
theorem ex1u_hasDerivAt {w : ℝ} (hw : w < 0) :
    HasDerivAt ex1u (1 + 3 * Real.exp (-w)) w := by
  have hd : HasDerivAt (fun w => w + 3 - 3 * Real.exp (-w)) (1 + 3 * Real.exp (-w)) w := by
    have := (((hasDerivAt_id w).add_const 3).sub
      (((hasDerivAt_neg w).exp).const_mul 3))
    convert this using 1
    · funext z
      simp only [Pi.sub_apply, id]
    · ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hw] with z hz
  exact ex1u_of_nonpos (le_of_lt hz)

/-- The hypotheses of Example 1 (Tirole, p. 36) hold for `ex1u`: `u` is continuous, strictly
increasing and concave, and `lim_{w → -∞} u'(w) = +∞`. -/
theorem ex1u_book_hypotheses :
    Continuous ex1u ∧ StrictMono ex1u ∧ ConcaveOn ℝ Set.univ ex1u ∧
      Tendsto (deriv ex1u) atBot atTop := by
  refine ⟨?_, ex1u_strictMono, ex1u_concave, ?_⟩
  · unfold ex1u
    fun_prop
  · have heq : (fun w => 1 + 3 * Real.exp (-w)) =ᶠ[atBot] deriv ex1u := by
      filter_upwards [eventually_lt_atBot 0] with w hw
      exact (ex1u_hasDerivAt hw).deriv.symm
    refine Tendsto.congr' heq ?_
    refine tendsto_atTop_add_const_left _ 1 ?_
    exact (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop
      (by norm_num)

/-- The key inequality of the counterexample: `9u(a + 2) - 3u(a) + 2a ≥ 18` for every `a`. -/
theorem ex1u_key (a : ℝ) : 18 ≤ 9 * ex1u (a + 2) - 3 * ex1u a + 2 * a := by
  rcases le_or_gt 0 a with ha | ha
  · rw [ex1u_of_nonneg ha, ex1u_of_nonneg (by linarith)]
    linarith
  rcases le_or_gt (-2) a with ha2 | ha2
  · rw [ex1u_of_nonneg (by linarith), ex1u_of_nonpos ha.le]
    have := Real.add_one_le_exp (-a)
    linarith
  · rw [ex1u_of_nonpos (by linarith), ex1u_of_nonpos ha.le]
    have hE := Real.add_one_le_exp (-(a + 2))
    have he1 := Real.add_one_le_exp 1
    have hsplit : Real.exp (-a) = Real.exp 1 * Real.exp 1 * Real.exp (-(a + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have hE0 := Real.exp_pos (-(a + 2))
    have he2 : 4 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    rw [hsplit]
    nlinarith

/-- In the counterexample, every wage pair satisfying the incentive constraint (3) costs at least
`5`: `x v₂ + (1 - x) v₁ ≥ 5` for `x = 3/4`, `y = 1/4`, `Φ = 2`. -/
theorem ex1u_cost_bound {v₁ v₂ : ℝ} (hIC : Ex1IC ex1u (3 / 4) (1 / 4) 2 v₁ v₂) :
    5 ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁ := by
  unfold Ex1IC at hIC
  have h1 := ex1u_sub_ge (show v₂ - 2 ≤ v₂ by linarith)
  have h2 := ex1u_le (v₂ - 2)
  have h3 := ex1u_key (v₁ - 2)
  rw [show v₁ - 2 + 2 = v₁ by ring] at h3
  nlinarith

/-- **Claim** (Tirole, §2.1, Example 1, p. 37), counterexample. "Both constraints are binding"
is false for a general increasing concave `u` with `lim_{w → -∞} u'(w) = +∞`. With
`u = ex1u`, `x = 3/4`, `y = 1/4`, `Φ = 2` and `w₀ = 0`: the wages `w₁ = 2`, `w₂ = 6` satisfy
(3) and (4), minimize the expected wage bill `x w₂ + (1 - x) w₁` over all wages satisfying (3)
and (4), and leave the participation constraint (4) slack (`u(w₀) = 0 < 3`); (3) binds. -/
theorem claim_2_1_d_false :
    Ex1IC ex1u (3 / 4) (1 / 4) 2 2 6 ∧ Ex1PC ex1u (3 / 4) 2 0 2 6 ∧
      (∀ v₁ v₂, Ex1IC ex1u (3 / 4) (1 / 4) 2 v₁ v₂ → Ex1PC ex1u (3 / 4) 2 0 v₁ v₂ →
        3 / 4 * 6 + (1 - 3 / 4) * 2 ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁) ∧
      ex1u 0 < 3 / 4 * ex1u (6 - 2) + (1 - 3 / 4) * ex1u (2 - 2) ∧
      1 / 4 * ex1u 6 + (1 - 1 / 4) * ex1u 2 =
        3 / 4 * ex1u (6 - 2) + (1 - 3 / 4) * ex1u (2 - 2) := by
  have e0 : ex1u 0 = 0 := ex1u_of_nonneg le_rfl
  have e2 : ex1u 2 = 2 := ex1u_of_nonneg (by norm_num)
  have e4 : ex1u 4 = 4 := ex1u_of_nonneg (by norm_num)
  have e6 : ex1u 6 = 6 := ex1u_of_nonneg (by norm_num)
  have s1 : (6 : ℝ) - 2 = 4 := by norm_num
  have s2 : (2 : ℝ) - 2 = 0 := by norm_num
  refine ⟨?_, ?_, fun v₁ v₂ hIC _ => ?_, ?_, ?_⟩
  · unfold Ex1IC; rw [s1, s2, e0, e4, e2, e6]; norm_num
  · unfold Ex1PC; rw [s1, s2, e0, e4]; norm_num
  · have := ex1u_cost_bound hIC
    linarith
  · rw [s1, s2, e0, e4]; norm_num
  · rw [s1, s2, e0, e4, e2, e6]; norm_num

/-- **Claim** (Tirole, §2.1, Example 1, p. 37), second counterexample: with merely concave `u` the
incentive constraint need not bind either. With `u = ex1u`, `x = 3/4`, `y = 1/4`, `Φ = 2` and
`w₀ = 10`, the wages `w₁ = 6`, `w₂ = 14` minimize the expected wage bill subject to (3) and (4),
(4) binds, and (3) holds strictly. -/
theorem claim_2_1_d_false_ic :
    Ex1IC ex1u (3 / 4) (1 / 4) 2 6 14 ∧ Ex1PC ex1u (3 / 4) 2 10 6 14 ∧
      (∀ v₁ v₂, Ex1IC ex1u (3 / 4) (1 / 4) 2 v₁ v₂ → Ex1PC ex1u (3 / 4) 2 10 v₁ v₂ →
        3 / 4 * 14 + (1 - 3 / 4) * 6 ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁) ∧
      1 / 4 * ex1u 14 + (1 - 1 / 4) * ex1u 6 <
        3 / 4 * ex1u (14 - 2) + (1 - 3 / 4) * ex1u (6 - 2) := by
  have e4 : ex1u 4 = 4 := ex1u_of_nonneg (by norm_num)
  have e6 : ex1u 6 = 6 := ex1u_of_nonneg (by norm_num)
  have e10 : ex1u 10 = 10 := ex1u_of_nonneg (by norm_num)
  have e12 : ex1u 12 = 12 := ex1u_of_nonneg (by norm_num)
  have e14 : ex1u 14 = 14 := ex1u_of_nonneg (by norm_num)
  have s1 : (14 : ℝ) - 2 = 12 := by norm_num
  have s2 : (6 : ℝ) - 2 = 4 := by norm_num
  refine ⟨?_, ?_, fun v₁ v₂ _ hPC => ?_, ?_⟩
  · unfold Ex1IC; rw [s1, s2, e4, e6, e12, e14]; norm_num
  · unfold Ex1PC; rw [s1, s2, e4, e10, e12]; norm_num
  · unfold Ex1PC at hPC
    rw [e10] at hPC
    have := ex1u_le (v₂ - 2)
    have := ex1u_le (v₁ - 2)
    nlinarith
  · rw [s1, s2, e4, e6, e12, e14]; norm_num

/-- **Claim** (Tirole, §2.1, Example 1, p. 37), the part that holds in general: for a continuous,
strictly increasing and strictly concave `u` (with `0 < y < x < 1`, `Φ > 0`), the incentive
constraint (3) binds at every wage pair minimizing the expected wage bill subject to (3) and (4).
If (3) were slack, moving both wages towards the expected wage and lowering them slightly would
keep (4) (strict Jensen), keep (3) (continuity) and lower the bill. -/
theorem claim_2_1_d_ic {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ Set.univ u) {x y Φ w₀ w₁ w₂ : ℝ} (hy : 0 < y) (hxy : y < x)
    (hx1 : x < 1) (hΦ : 0 < Φ) (hIC : Ex1IC u x y Φ w₁ w₂) (hPC : Ex1PC u x Φ w₀ w₁ w₂)
    (hopt : ∀ v₁ v₂, Ex1IC u x y Φ v₁ v₂ → Ex1PC u x Φ w₀ v₁ v₂ →
      x * w₂ + (1 - x) * w₁ ≤ x * v₂ + (1 - x) * v₁) :
    y * u w₂ + (1 - y) * u w₁ = x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) := by
  have hx0 : 0 < x := hy.trans hxy
  unfold Ex1IC at hIC hopt
  unfold Ex1PC at hPC hopt
  refine le_antisymm hIC (not_lt.1 fun hslack => ?_)
  -- the wages differ
  have hne : w₁ - Φ ≠ w₂ - Φ := by
    intro h
    have h12 : w₁ = w₂ := by linarith
    rw [h12] at hslack
    have := hmono (show w₂ - Φ < w₂ by linarith)
    nlinarith
  set m := x * w₂ + (1 - x) * w₁ with hm
  set W₀ := x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) with hW₀
  -- strict Jensen: `u(m - Φ) > W₀`
  have hJ : W₀ < u (m - Φ) := by
    have := hsc.2 (Set.mem_univ (w₂ - Φ)) (Set.mem_univ (w₁ - Φ)) (Ne.symm hne) hx0
      (by linarith : 0 < 1 - x) (by ring)
    simp only [smul_eq_mul] at this
    rw [show x * (w₂ - Φ) + (1 - x) * (w₁ - Φ) = m - Φ by rw [hm]; ring] at this
    exact this
  -- a cut `κ > 0` keeping `u(m - Φ - κ) > W₀`
  obtain ⟨κ, hκ, hκu⟩ : ∃ κ > 0, W₀ < u (m - Φ - κ) := by
    have hev : ∀ᶠ t in nhds (m - Φ), W₀ < u t :=
      (hcont.tendsto (m - Φ)).eventually (lt_mem_nhds hJ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, by positivity, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- the perturbed wages `zᵢ(s) = (1 - s) wᵢ + s (m - κ)`
  set z : ℝ → ℝ × ℝ := fun s => ((1 - s) * w₁ + s * (m - κ), (1 - s) * w₂ + s * (m - κ))
    with hz
  set G : ℝ → ℝ := fun s => x * u ((z s).2 - Φ) + (1 - x) * u ((z s).1 - Φ) -
    (y * u (z s).2 + (1 - y) * u (z s).1) with hG
  have hGc : Continuous G := by
    simp only [hG, hz]
    fun_prop
  have hG0 : 0 < G 0 := by
    simp only [hG, hz]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith
  have hev : ∀ᶠ s in nhdsWithin 0 (Set.Ioo 0 1), 0 < G s :=
    nhdsWithin_le_nhds ((hGc.tendsto 0).eventually (lt_mem_nhds hG0))
  have hne' : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hGs, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨hs0, hs1⟩ := hs
  -- participation still holds
  have hconc := hsc.concaveOn
  have hmix : ∀ a : ℝ, (1 - s) * u (a - Φ) + s * u (m - Φ - κ) ≤
      u ((1 - s) * a + s * (m - κ) - Φ) := by
    intro a
    have := hconc.2 (Set.mem_univ (a - Φ)) (Set.mem_univ (m - Φ - κ)) (by linarith : 0 ≤ 1 - s)
      hs0.le (by ring)
    simp only [smul_eq_mul] at this
    rw [show (1 - s) * (a - Φ) + s * (m - Φ - κ) = (1 - s) * a + s * (m - κ) - Φ by ring] at this
    exact this
  have hP : Ex1PC u x Φ w₀ (z s).1 (z s).2 := by
    unfold Ex1PC
    simp only [hz]
    have h1 := hmix w₁
    have h2 := hmix w₂
    have : W₀ ≤ x * u ((1 - s) * w₂ + s * (m - κ) - Φ) +
        (1 - x) * u ((1 - s) * w₁ + s * (m - κ) - Φ) := by
      nlinarith
    linarith
  have hI : Ex1IC u x y Φ (z s).1 (z s).2 := by
    unfold Ex1IC
    simp only [hG] at hGs
    linarith
  have := hopt _ _ hI hP
  simp only [hz] at this
  nlinarith

/-- An instance of the hypotheses of `claim_2_1_d_ic`: CARA utility `u(w) = -e^{-w}` with the
optimal wages of `claim_2_1_d_instance`. -/
theorem claim_2_1_d_ic_instance :
    Continuous (cara 1) ∧ StrictMono (cara 1) ∧ StrictConcaveOn ℝ Set.univ (cara 1) ∧
      Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) (-Real.log (5 / 4)) (Real.log 4) ∧
      Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 (-Real.log (5 / 4)) (Real.log 4) ∧
      ∀ v₁ v₂, Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) v₁ v₂ →
        Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 v₁ v₂ →
        3 / 4 * Real.log 4 + (1 - 3 / 4) * -Real.log (5 / 4) ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁ := by
  have heq : cara 1 = fun w => -Real.exp (-w) := by
    funext w; simp [cara]
  refine ⟨?_, cara_strictMono one_pos, ?_, claim_2_1_d_instance⟩
  · rw [heq]; fun_prop
  · rw [heq]; exact MWG.PrincipalAgent.exA_strictConcave

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Grossman-Hart: with three profit levels the wage slope need not lie in `[0, 1]`

Tirole, *The Theory of the Firm*, §3, pp. 54-55.

"A reasonable prediction would be that a `$1` increase in profit results in an increase in the
manager's wage of between `$0` and `$1`. However, this need not hold. Even for a separable utility
function … Only when there are two possible profit levels … does one necessarily have
`0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`."

A finite model with three profit levels `Π = (0, 4, 8)`, two efforts (`true` = high, `false` =
low), probabilities `(1/4, 1/2, 1/4)` (high) and `(1/2, 1/4, 1/4)` (low), separable utility
`u(w) - Φ(e)` with `u(w) = -e^{-w}`, `Φ(high) = 3/20`, `Φ(low) = 0`, and reservation utility
`U₀ = -29/40`. The likelihoods are MWG's Figure 14.B.1 example `exA` (relabelled profit levels).

* `gh_costMin`: the scheme `w = (0, log (5/2), log 2)` is the cheapest way to induce high effort,
  by a bridge (`ghStep`, `gh_EU_bridge`, `gh_EW_bridge`) to MWG's `exA_optimal`.
* `claim_3_h`: inducing high effort with `w` is optimal for the shareholders (among all efforts
  and all schemes satisfying incentive compatibility and participation), and between the second
  and third profit levels a `$1` increase in profit LOWERS the wage:
  `(w₃ - w₂)/(Π₃ - Π₂) = (log 2 - log (5/2))/4 < 0`. (Two-level slope: `claim_3_g`.)
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory MWG.PrincipalAgent

/-- The probabilities of the three profit levels under high (`true`) and low (`false`) effort. -/
noncomputable def ghProb (e : Bool) : Fin 3 → ℝ :=
  if e then ![1 / 4, 1 / 2, 1 / 4] else ![1 / 2, 1 / 4, 1 / 4]

/-- The three profit levels `Π₁ < Π₂ < Π₃`. -/
def ghProfit : Fin 3 → ℝ := ![0, 4, 8]

/-- The manager's expected utility `∑ pᵢ(e) u(wᵢ) - Φ(e)`, `u(w) = -e^{-w}`. -/
noncomputable def ghEU (e : Bool) (w : Fin 3 → ℝ) : ℝ :=
  ∑ i, ghProb e i * -Real.exp (-w i) - if e then 3 / 20 else 0

/-- Incentive compatibility and participation (`U₀ = -29/40`) for inducing `e` with `w`. -/
def GHFeasible (e : Bool) (w : Fin 3 → ℝ) : Prop :=
  -29 / 40 ≤ ghEU e w ∧ ∀ e', ghEU e' w ≤ ghEU e w

/-- The shareholders' expected profit `∑ pᵢ(e)(Πᵢ - wᵢ)`. -/
noncomputable def ghValue (e : Bool) (w : Fin 3 → ℝ) : ℝ := ∑ i, ghProb e i * (ghProfit i - w i)

/-- The optimal scheme for high effort: `w = (0, log (5/2), log 2)`. -/
noncomputable def ghW : Fin 3 → ℝ := ![0, Real.log (5 / 2), Real.log 2]

/-- A wage vector as a step function on MWG's profit points `0, 1, 2`. -/
noncomputable def ghStep (w : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  if x < 1 / 2 then w 0 else if x < 3 / 2 then w 1 else w 2

theorem ghStep_adm (w : Fin 3 → ℝ) : exA.Adm (ghStep w) :=
  ⟨Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const), fun _ => ⟨dmeas_integrable _ _, dmeas_integrable _ _⟩⟩

theorem ghStep_pts (w : Fin 3 → ℝ) :
    ghStep w 0 = w 0 ∧ ghStep w 1 = w 1 ∧ ghStep w 2 = w 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ghStep]

/-- Bridge: MWG's expected utility of the step function is `ghEU`. -/
theorem gh_EU_bridge (e : Bool) (w : Fin 3 → ℝ) : exA.EU e (ghStep w) = ghEU e w := by
  have hc : exA.EU e (ghStep w) = ∫ x, -Real.exp (-ghStep w x) * exF e x ∂dmeas exPts -
      (if e then 3 / 20 else 0) := rfl
  obtain ⟨h0, h1, h2⟩ := ghStep_pts w
  rw [hc, exA_integral, h0, h1, h2, ghEU, Fin.sum_univ_three]
  cases e <;> simp [exF, ghProb] <;> ring

/-- Bridge: MWG's expected wage of the step function is `∑ pᵢ(e) wᵢ`. -/
theorem gh_EW_bridge (e : Bool) (w : Fin 3 → ℝ) :
    exA.EW e (ghStep w) = ∑ i, ghProb e i * w i := by
  have hc : exA.EW e (ghStep w) = ∫ x, ghStep w x * exF e x ∂dmeas exPts := rfl
  obtain ⟨h0, h1, h2⟩ := ghStep_pts w
  rw [hc, exA_integral, h0, h1, h2, Fin.sum_univ_three]
  cases e <;> simp [exF, ghProb] <;> ring

theorem ghStep_ghW : ghStep ghW = exW := by
  funext x
  simp [ghStep, ghW, exW]

/-- `w = (0, log (5/2), log 2)` minimizes the expected wage among schemes that induce high
effort and satisfy participation (bridge to MWG's `exA_optimal`, Figure 14.B.1). -/
theorem gh_costMin : GHFeasible true ghW ∧
    ∀ w, GHFeasible true w → ∑ i, ghProb true i * ghW i ≤ ∑ i, ghProb true i * w i := by
  obtain ⟨⟨⟨_, hpart⟩, hic⟩, hmin⟩ := exA_optimal
  rw [← ghStep_ghW] at hpart hic hmin
  refine ⟨⟨?_, fun e' => ?_⟩, fun w hw => ?_⟩
  · rw [← gh_EU_bridge]; exact hpart
  · rw [← gh_EU_bridge, ← gh_EU_bridge]; exact hic e'
  · rw [← gh_EW_bridge, ← gh_EW_bridge]
    refine hmin (ghStep w) ⟨⟨ghStep_adm w, ?_⟩, fun e' => ?_⟩
    · rw [gh_EU_bridge]; exact hw.1
    · rw [gh_EU_bridge, gh_EU_bridge]; exact hw.2 e'

/-- **Claim** (Tirole, §3, pp. 54-55; Grossman and Hart 1983). "A `$1` increase in profit results
in an increase in the manager's wage of between `$0` and `$1`" need not hold with three profit
levels, even with separable utility. In the model above, the shareholders' optimum is to induce
high effort with `w = (0, log (5/2), log 2)`: it is feasible and every feasible pair (effort,
scheme) gives them at most as much expected profit. Yet the wage falls between the second and
third profit levels: `(w₃ - w₂)/(Π₃ - Π₂) < 0`. -/
theorem claim_3_h : GHFeasible true ghW ∧
    (∀ e w, GHFeasible e w → ghValue e w ≤ ghValue true ghW) ∧
    (ghW 2 - ghW 1) / (ghProfit 2 - ghProfit 1) < 0 := by
  obtain ⟨hfeas, hmin⟩ := gh_costMin
  have hl1 : Real.log (5 / 2) ≤ 5 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hl2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hval : ghValue true ghW = 4 - (1 / 2 * Real.log (5 / 2) + 1 / 4 * Real.log 2) := by
    simp [ghValue, ghProb, ghProfit, ghW, Fin.sum_univ_three]
    ring
  refine ⟨hfeas, fun e w hw => ?_, ?_⟩
  · cases e
    · -- low effort: participation forces an expected wage of at least `11/40`
      have hp := hw.1
      simp only [ghEU, ghProb, Fin.sum_univ_three] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hp
      have e0 := Real.add_one_le_exp (-w 0)
      have e1 := Real.add_one_le_exp (-w 1)
      have e2 := Real.add_one_le_exp (-w 2)
      rw [hval]
      simp only [ghValue, ghProb, ghProfit, Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      nlinarith
    · have h := hmin w hw
      have hs : ∀ v : Fin 3 → ℝ, ghValue true v = 4 - ∑ i, ghProb true i * v i := by
        intro v
        simp [ghValue, ghProb, ghProfit, Fin.sum_univ_three]
        ring
      rw [hs, hs]
      linarith
  · have : Real.log 2 < Real.log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    simp only [ghW, ghProfit, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    apply div_neg_of_neg_of_pos <;> norm_num
    linarith

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Footnote 28: the Myerson-Satterthwaite theorem in Tirole's bilateral trade setting

Tirole, *The Theory of the Firm*, §1.3, p. 23, Remark and footnote 28.

A supplier with private cost `c ∈ [c̲, c̄]` (distribution `G`) and a buyer with private value
`v ∈ [v̲, v̄]` (distribution `F`), independent. A bargaining process is, by the revelation
principle, a direct mechanism: on announcements `(ĉ, v̂)` trade occurs with probability
`q(ĉ, v̂) ∈ [0, 1]` and the buyer pays the supplier `p(ĉ, v̂)`. The supplier's profit is `p - cq`
and the buyer's `vq - p`; a single payment `p` means that the budget balances. Types are stored as
`θ = (θ₀, θ₁) = (c, v)`, with prior `∏ᵢ μᵢ`.

* `footnote_28` (alias `myerson_satterthwaite`): if supports overlap
  (`(c̲, c̄) ∩ (v̲, v̄) ≠ ∅`) no direct mechanism is incentive compatible
  (`MSIncentive`), gives every type a nonnegative expected surplus ("the parties are free not
  to trade", `MSParticipation`) and trades efficiently (`MSEfficient`: trade when `v > c`, not
  when `v < c`). Proved by the bridge `ms_bridge` to MWG's `proposition_23_E_1_general`
  (seller `0` with `y₀ = 1 - q`, `t₀ = p`; buyer `1` with `y₁ = q`, `t₁ = -p`), for arbitrary
  distributions putting positive mass on every open subinterval of the supports;
  `footnote_28_densities` is the case of positive densities (MWG's `TypeDensity`), and
  `footnote_28_instance` gives an instance of the distributional hypotheses (uniform types).
* `footnote_28_needs_gains`: the overlap cannot be weakened to Tirole's "there is some probability
  that `v < c`" (`c̄ > v̲`): when `v̄ ≤ c̲` the no-trade mechanism is efficient, incentive
  compatible and individually rational (correction: gains from trade must also be possible,
  `v̄ > c̲`; then by MWG's `footnote_23_41` the two conditions are the overlap).

* `footnote_28_envelope`: the envelope bounds of the footnote's sketch, `V(v) ≥ ∫_{v̲}^{v} Q_B` and
  `C(c) ≥ ∫_c^{c̄} Q_S` with the interim trade probabilities `Q_B` (`msQB`) and `Q_S` (`msQS`),
  which are Tirole's `G` and `1 - F` under efficient trade with atomless distributions (via
  MWG's `proposition_23_D_2`).

The last step of the sketch (an integration by parts showing `∫ V f + ∫ C g > W`) is replaced
by MWG's comparison argument (`ms_core`), which needs no densities.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory Function MWG.MechanismDesign

/-- The supplier's interim expected profit (Tirole, fn. 28): his cost is `c`, he announces `ĉ`,
and the buyer's value is drawn from the prior: `E_v[p(ĉ, v) - c q(ĉ, v)]`. -/
noncomputable def msSupplierProfit (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ)
    (c ch : ℝ) : ℝ :=
  ∫ θ, (p (update θ 0 ch) - c * q (update θ 0 ch)) ∂P

/-- The buyer's interim expected profit (Tirole, fn. 28): his value is `v`, he announces `v̂`:
`E_c[v q(c, v̂) - p(c, v̂)]`. -/
noncomputable def msBuyerProfit (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ)
    (v vh : ℝ) : ℝ :=
  ∫ θ, (v * q (update θ 1 vh) - p (update θ 1 vh)) ∂P

/-- Bayesian incentive compatibility of the bargaining mechanism `(q, p)`: no type of either party
gains by announcing another type. -/
def MSIncentive (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ) (lo hi : Fin 2 → ℝ) :
    Prop :=
  (∀ c ∈ Set.Icc (lo 0) (hi 0), ∀ ch ∈ Set.Icc (lo 0) (hi 0),
      msSupplierProfit P q p c ch ≤ msSupplierProfit P q p c c) ∧
    ∀ v ∈ Set.Icc (lo 1) (hi 1), ∀ vh ∈ Set.Icc (lo 1) (hi 1),
      msBuyerProfit P q p v vh ≤ msBuyerProfit P q p v v

/-- "The parties are free not to trade (i.e., can guarantee themselves a zero surplus by quitting
the bargaining process)": every type has a nonnegative expected profit, `C(c) ≥ 0`, `V(v) ≥ 0`. -/
def MSParticipation (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ) (lo hi : Fin 2 → ℝ) :
    Prop :=
  (∀ c ∈ Set.Icc (lo 0) (hi 0), 0 ≤ msSupplierProfit P q p c c) ∧
    ∀ v ∈ Set.Icc (lo 1) (hi 1), 0 ≤ msBuyerProfit P q p v v

/-- Efficient trade: `q` is a probability, trade occurs when `v > c` and not when `v < c` (ties
are left free; Tirole trades iff `v ≥ c`, a special case). -/
def MSEfficient (lo hi : Fin 2 → ℝ) (q : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ θ, InTypes lo hi θ → 0 ≤ q θ ∧ q θ ≤ 1 ∧ (θ 0 < θ 1 → q θ = 1) ∧ (θ 1 < θ 0 → q θ = 0)

/-- MWG's allocation for the mechanism `(q, p)`: the supplier keeps the good with probability
`1 - q`, the buyer gets it with probability `q`. -/
def msY (q : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ => ![1 - q θ, q θ]

/-- MWG's transfers for the mechanism `(q, p)`: the supplier receives `p`, the buyer pays `p`. -/
def msT (p : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ => ![p θ, -p θ]

/-- The supplier's MWG utility is his cost plus his profit:
`c(1 - q) + p = c + (p - cq)`. -/
theorem ms_linU_seller (q p : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) (c : ℝ) :
    linU allocV 0 (msY q θ, msT p θ) c = c + (p θ - c * q θ) := by
  simp only [linU, allocV, msY, msT, Matrix.cons_val_zero]
  ring

/-- The buyer's MWG utility is his profit `vq - p`. -/
theorem ms_linU_buyer (q p : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) (v : ℝ) :
    linU allocV 1 (msY q θ, msT p θ) v = v * q θ - p θ := by
  simp only [linU, allocV, msY, msT, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The supplier's expected MWG utility when he announces `a` is `c + C(c, a)`. -/
theorem ms_seller_integral {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P]
    {q p : (Fin 2 → ℝ) → ℝ} {a : ℝ} (hq : Integrable (fun θ => q (update θ 0 a)) P)
    (hp : Integrable (fun θ => p (update θ 0 a)) P) (c : ℝ) :
    ∫ θ, linU allocV 0 (msY q (update θ 0 a), msT p (update θ 0 a)) c ∂P =
      c + msSupplierProfit P q p c a := by
  simp only [ms_linU_seller, msSupplierProfit]
  have hI : Integrable (fun θ => p (update θ 0 a) - c * q (update θ 0 a)) P :=
    hp.sub (hq.const_mul c)
  rw [integral_add (integrable_const c) hI]
  simp

/-- The buyer's expected MWG utility when he announces `a` is `V(v, a)`. -/
theorem ms_buyer_integral (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ) (a v : ℝ) :
    ∫ θ, linU allocV 1 (msY q (update θ 1 a), msT p (update θ 1 a)) v ∂P =
      msBuyerProfit P q p v a := by
  simp only [ms_linU_buyer, msBuyerProfit]

/-- **Bridge** to MWG's bilateral trade setting. For a probability prior `P` and a mechanism whose
interim expectations exist, the MWG translations of the conditions of footnote 28 hold:
the supplier's expected MWG utility is `c + C`, the buyer's is `V`; hence incentive
compatibility, participation and budget balance carry over (efficiency: `ms_bridge_eff`). -/
theorem ms_bridge {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P] {lo hi : Fin 2 → ℝ}
    {q p : (Fin 2 → ℝ) → ℝ}
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i), Integrable (fun θ => q (update θ i a)) P ∧
      Integrable (fun θ => p (update θ i a)) P)
    (hic : MSIncentive P q p lo hi) (hpart : MSParticipation P q p lo hi) :
    InterimIntegrable P allocV (msY q) (msT p) lo hi ∧ BudgetBalancedOn lo hi (msT p) ∧
      BayesianICOn P allocV (msY q) (msT p) lo hi ∧ InterimIR P (msY q) (msT p) lo hi := by
  have hS : ∀ a ∈ Set.Icc (lo 0) (hi 0), ∀ c : ℝ,
      ∫ θ, linU allocV 0 (msY q (update θ 0 a), msT p (update θ 0 a)) c ∂P =
        c + msSupplierProfit P q p c a := fun a ha c =>
    ms_seller_integral (hint 0 a ha).1 (hint 0 a ha).2 c
  have hB := ms_buyer_integral P q p
  have hInt : InterimIntegrable P allocV (msY q) (msT p) lo hi := by
    intro i a ha
    fin_cases i
    · refine ⟨?_, ?_⟩
      · simp only [allocV, msY]
        exact (integrable_const 1).sub (hint 0 a ha).1
      · simp only [msT]
        exact (hint 0 a ha).2
    · refine ⟨?_, ?_⟩
      · simp only [allocV, msY]
        exact (hint 1 a ha).1
      · simp only [msT]
        exact (hint 1 a ha).2.neg
  refine ⟨hInt, ?_, ?_, ?_⟩
  · intro θ _
    simp only [msT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro i θi hθi θh hθh
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hS θh hθh θi, hS θi hθi θi]
      linarith [hic.1 θi hθi θh hθh]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hB θh θi, hB θi θi]
      exact hic.2 θi hθi θh hθh
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h := eq_23_D_10 (hInt 0 x hx).1 (hInt 0 x hx).2 x
      rw [hS x hx x] at h
      change x ≤ x * interimBenefit P allocV (msY q) 0 x + interimTransfer P (msT p) 0 x
      linarith [hpart.1 x hx]
    · have h := eq_23_D_10 (hInt 1 x hx).1 (hInt 1 x hx).2 x
      rw [hB x x] at h
      change 0 ≤ x * interimBenefit P allocV (msY q) 1 x + interimTransfer P (msT p) 1 x
      linarith [hpart.2 x hx]

/-- **Bridge**, efficiency: Tirole's efficient trade is MWG's ex post efficiency of `msY q`. -/
theorem ms_bridge_eff {lo hi : Fin 2 → ℝ} {q : (Fin 2 → ℝ) → ℝ} (heff : MSEfficient lo hi q) :
    ExPostEfficientTrade lo hi (msY q) := by
  intro θ hθ
  obtain ⟨h0, h1, h2, h3⟩ := heff θ hθ
  simp only [msY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by ring, h0, h1, h2, h3⟩

/-- The buyer's interim probability of trade when he announces `s`, `E_c[q(c, s)]`; with
efficient trade and an atomless cost distribution it is `G(s)`. -/
noncomputable def msQB (P : Measure (Fin 2 → ℝ)) (q : (Fin 2 → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ θ, q (update θ 1 s) ∂P

/-- The supplier's interim probability of trade when he announces `s`, `E_v[q(s, v)]`; with
efficient trade and an atomless value distribution it is `1 - F(s)`. -/
noncomputable def msQS (P : Measure (Fin 2 → ℝ)) (q : (Fin 2 → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ θ, q (update θ 0 s) ∂P

/-- **Footnote 28** (Tirole, p. 23), the envelope bounds of the sketch. In an incentive compatible
mechanism that guarantees nonnegative surpluses, the buyer's expected profit satisfies
`V(v) ≥ ∫_{v̲}^{v} Q_B` and the supplier's `C(c) ≥ ∫_c^{c̄} Q_S`, where `Q_B`, `Q_S` are the interim
trade probabilities (Tirole's `G(v)` and `1 - F(c)` under efficient trade with atomless
distributions: "`V̇(v) = G(v)`", "`Ċ(c) = -[1 - F(c)]`", "`V(v̲) ≥ 0` and `C(c̄) ≥ 0`"). Via MWG's
Proposition 23.D.2 (`proposition_23_D_2`). -/
theorem footnote_28_envelope {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P]
    {lo hi : Fin 2 → ℝ} {q p : (Fin 2 → ℝ) → ℝ}
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i), Integrable (fun θ => q (update θ i a)) P ∧
      Integrable (fun θ => p (update θ i a)) P)
    (hic : MSIncentive P q p lo hi) (hpart : MSParticipation P q p lo hi) :
    (∀ v ∈ Set.Icc (lo 1) (hi 1), ∫ s in (lo 1)..v, msQB P q s ≤ msBuyerProfit P q p v v) ∧
      ∀ c ∈ Set.Icc (lo 0) (hi 0), ∫ s in c..(hi 0), msQS P q s ≤ msSupplierProfit P q p c c := by
  obtain ⟨hInt, -, hBIC, -⟩ := ms_bridge hint hic hpart
  have hD := (proposition_23_D_2 hInt).1 hBIC
  have hUS : ∀ c ∈ Set.Icc (lo 0) (hi 0),
      interimU P allocV (msY q) (msT p) 0 c = c + msSupplierProfit P q p c c := by
    intro c hc
    rw [interimU, ← eq_23_D_10 (hInt 0 c hc).1 (hInt 0 c hc).2 c]
    exact ms_seller_integral (hint 0 c hc).1 (hint 0 c hc).2 c
  have hUB : ∀ v ∈ Set.Icc (lo 1) (hi 1),
      interimU P allocV (msY q) (msT p) 1 v = msBuyerProfit P q p v v := by
    intro v hv
    rw [interimU, ← eq_23_D_10 (hInt 1 v hv).1 (hInt 1 v hv).2 v]
    exact ms_buyer_integral P q p v v
  refine ⟨fun v hv => ?_, fun c hc => ?_⟩
  · have hlo : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hv.1.trans hv.2⟩
    have h := (hD 1).2 v hv
    rw [hUB v hv, hUB (lo 1) hlo] at h
    have hb : (∫ s in (lo 1)..v, interimBenefit P allocV (msY q) 1 s) =
        ∫ s in (lo 1)..v, msQB P q s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [interimBenefit, allocV, msY, msQB]
    rw [hb] at h
    linarith [hpart.2 (lo 1) hlo]
  · have hhi : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hc.1.trans hc.2, le_rfl⟩
    have h1 := (hD 0).2 c hc
    have h2 := (hD 0).2 (hi 0) hhi
    rw [hUS c hc] at h1
    rw [hUS (hi 0) hhi] at h2
    set b := interimBenefit P allocV (msY q) 0 with hbdef
    have hmono : MonotoneOn b (Set.uIcc (lo 0) (hi 0)) := by
      rw [Set.uIcc_of_le (hc.1.trans hc.2)]; exact (hD 0).1
    have hii : IntervalIntegrable b MeasureTheory.volume (lo 0) (hi 0) :=
      hmono.intervalIntegrable
    have hii' : IntervalIntegrable b MeasureTheory.volume c (hi 0) :=
      hii.mono_set (by
        rw [Set.uIcc_of_le hc.2, Set.uIcc_of_le (hc.1.trans hc.2)]
        exact Set.Icc_subset_Icc hc.1 le_rfl)
    have hsplit : (∫ s in (lo 0)..(hi 0), b s) - ∫ s in (lo 0)..c, b s =
        ∫ s in c..(hi 0), b s :=
      intervalIntegral.integral_interval_sub_left hii (hii.mono_set (by
        rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le (hc.1.trans hc.2)]
        exact Set.Icc_subset_Icc le_rfl hc.2))
    have hQ : (∫ s in c..(hi 0), msQS P q s) = ∫ s in c..(hi 0), (1 - b s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hc.2] at hs
      have hs' : s ∈ Set.Icc (lo 0) (hi 0) := ⟨hc.1.trans hs.1, hs.2⟩
      simp only [hbdef, interimBenefit, allocV, msY, msQS, Matrix.cons_val_zero]
      rw [integral_sub (integrable_const 1) (hint 0 s hs').1]
      simp
    rw [hQ, intervalIntegral.integral_sub intervalIntegrable_const hii',
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith [hpart.1 (hi 0) hhi]

/-- **Footnote 28** (Tirole, §1.3, p. 23), the Myerson-Satterthwaite theorem. The supplier's
cost `c` and the buyer's value `v` are independent (`c ~ μ₀`, `v ~ μ₁`) with supports in
`[c̲, c̄]` and `[v̲, v̄]` and positive probability of every open subinterval; gains from trade are
possible but not certain, `(c̲, c̄) ∩ (v̲, v̄) ≠ ∅`. Then no bargaining mechanism `(q, p)` (with
measurable `q` and existing interim expectations) is incentive compatible, guarantees every type
a nonnegative expected surplus, and trades efficiently. Bridge to MWG's
`proposition_23_E_1_general`. -/
theorem footnote_28 (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {lo hi : Fin 2 → ℝ} (hsupp : ∀ i, μ i (Set.Icc (lo i) (hi i))ᶜ = 0)
    (hpos : ∀ i, ∀ a b, lo i ≤ a → a < b → b ≤ hi i → 0 < μ i (Set.Ioo a b))
    (hov : (Set.Ioo (lo 0) (hi 0) ∩ Set.Ioo (lo 1) (hi 1)).Nonempty)
    {q p : (Fin 2 → ℝ) → ℝ} (hqm : Measurable q) (hp : Integrable p (Measure.pi μ))
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i),
      Integrable (fun θ => q (update θ i a)) (Measure.pi μ) ∧
        Integrable (fun θ => p (update θ i a)) (Measure.pi μ))
    (hic : MSIncentive (Measure.pi μ) q p lo hi)
    (hpart : MSParticipation (Measure.pi μ) q p lo hi) (heff : MSEfficient lo hi q) : False := by
  obtain ⟨hI, hBB, hBIC, hIR⟩ := ms_bridge hint hic hpart
  have hE := ms_bridge_eff heff
  have hym : Measurable (msY q) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · simp only [msY, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact measurable_const.sub hqm
    · simp only [msY, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hqm
  have ht : ∀ i, Integrable (fun θ => msT p θ i) (Measure.pi μ) := by
    intro i
    fin_cases i
    · simp only [msT, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact hp
    · simp only [msT, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hp.neg
  exact proposition_23_E_1_general μ hsupp hpos hov hym hI ht hE hBB hBIC hIR

/-- **Footnote 28** (Tirole, p. 23), alias: the Myerson-Satterthwaite theorem. -/
theorem myerson_satterthwaite (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {lo hi : Fin 2 → ℝ} (hsupp : ∀ i, μ i (Set.Icc (lo i) (hi i))ᶜ = 0)
    (hpos : ∀ i, ∀ a b, lo i ≤ a → a < b → b ≤ hi i → 0 < μ i (Set.Ioo a b))
    (hov : (Set.Ioo (lo 0) (hi 0) ∩ Set.Ioo (lo 1) (hi 1)).Nonempty)
    {q p : (Fin 2 → ℝ) → ℝ} (hqm : Measurable q) (hp : Integrable p (Measure.pi μ))
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i),
      Integrable (fun θ => q (update θ i a)) (Measure.pi μ) ∧
        Integrable (fun θ => p (update θ i a)) (Measure.pi μ))
    (hic : MSIncentive (Measure.pi μ) q p lo hi)
    (hpart : MSParticipation (Measure.pi μ) q p lo hi) (heff : MSEfficient lo hi q) : False :=
  footnote_28 μ hsupp hpos hov hqm hp hint hic hpart heff

/-- **Footnote 28** (Tirole, p. 23) with Tirole's distributional assumptions: `G` and `F` have
strictly positive densities `g` and `f` on `[c̲, c̄]` and `[v̲, v̄]` (MWG's `TypeDensity`), and the
supports overlap. Then no efficient, incentive compatible, individually rational bargaining
mechanism exists. -/
theorem footnote_28_densities (D : Fin 2 → TypeDensity)
    (hov : (Set.Ioo (D 0).lo (D 0).hi ∩ Set.Ioo (D 1).lo (D 1).hi).Nonempty)
    {q p : (Fin 2 → ℝ) → ℝ} (hqm : Measurable q)
    (hp : Integrable p (Measure.pi fun j => (D j).measure))
    (hint : ∀ i, ∀ a ∈ Set.Icc (D i).lo (D i).hi,
      Integrable (fun θ => q (update θ i a)) (Measure.pi fun j => (D j).measure) ∧
        Integrable (fun θ => p (update θ i a)) (Measure.pi fun j => (D j).measure))
    (hic : MSIncentive (Measure.pi fun j => (D j).measure) q p (fun i => (D i).lo)
      fun i => (D i).hi)
    (hpart : MSParticipation (Measure.pi fun j => (D j).measure) q p (fun i => (D i).lo)
      fun i => (D i).hi)
    (heff : MSEfficient (fun i => (D i).lo) (fun i => (D i).hi) q) : False := by
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  exact footnote_28 (fun j => (D j).measure) (fun i => (D i).measure_compl_Icc)
    (fun i _ _ ha hab hb => (D i).measure_Ioo_pos ha hab hb) hov hqm hp hint hic hpart heff

/-- An instance of the distributional hypotheses of `footnote_28`: cost and value uniform on
`[0, 1]` (MWG's `ms_unif_hyps`); here the supports overlap and there is some probability that
`v < c`. -/
theorem footnote_28_instance :
    (∀ i : Fin 2, uniform01.measure (Set.Icc ((fun _ => (0 : ℝ)) i) ((fun _ => (1 : ℝ)) i))ᶜ
      = 0) ∧
    (∀ i : Fin 2, ∀ a b, (fun _ => (0 : ℝ)) i ≤ a → a < b → b ≤ (fun _ => (1 : ℝ)) i →
      0 < uniform01.measure (Set.Ioo a b)) ∧
    (Set.Ioo ((fun _ : Fin 2 => (0 : ℝ)) 0) ((fun _ : Fin 2 => (1 : ℝ)) 0) ∩
      Set.Ioo ((fun _ : Fin 2 => (0 : ℝ)) 1) ((fun _ : Fin 2 => (1 : ℝ)) 1)).Nonempty :=
  ms_unif_hyps

/-- **Footnote 28** (Tirole, p. 23), correction. "Strictly exceeds `W` if `c̄ > v̲`": the condition
"there is some probability that `v < c`" alone does not give the impossibility. If `v̄ ≤ c̲` (so
`c̄ > v̲` whenever the intervals are nondegenerate) the no-trade mechanism `q = 0`, `p = 0` is
efficient, incentive compatible and individually rational, for every prior. Gains from trade
must also be possible (`v̄ > c̲`). -/
theorem footnote_28_needs_gains (P : Measure (Fin 2 → ℝ)) {lo hi : Fin 2 → ℝ}
    (hno : hi 1 ≤ lo 0) :
    MSIncentive P (fun _ => 0) (fun _ => 0) lo hi ∧
      MSParticipation P (fun _ => 0) (fun _ => 0) lo hi ∧ MSEfficient lo hi (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩, ⟨fun _ _ => ?_, fun _ _ => ?_⟩,
    fun θ hθ => ⟨le_rfl, zero_le_one, fun h => ?_, fun _ => rfl⟩⟩
  · simp [msSupplierProfit]
  · simp [msBuyerProfit]
  · simp [msSupplierProfit]
  · simp [msBuyerProfit]
  · exact absurd ((hθ 1).2.trans (hno.trans (hθ 0).1)) (not_le.2 h)

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Validity of the first-order approach under MLRP and CDFC (Rogerson)

Tirole, *The Theory of the Firm*, §3, p. 54, with footnote 105.

"The following conditions are sufficient for the first-order approach to be valid (and, in
particular, for equation 12 or 12' to describe the optimal compensation scheme): Monotonic
likelihood-ratio property: `f_e/f` increases with `Π`. Convexity of the distribution function:
`F_ee ≥ 0`."

Finite version (profit levels `Π₀ < … < Π_{n-1}`, indexed by `i < n`; effort `e ∈ [a, b]`):
probabilities `pᵢ(e) > 0` at the induced effort `e*`, differentiable, summing to one on `[a, b]`;
MLRP `p'ᵢ(e*)/pᵢ(e*)` nondecreasing in `i`; CDFC: every cumulative probability
`F_k(e) = ∑_{i < k} pᵢ(e)` is convex on `[a, b]`; `u' > 0` strictly decreasing; `Φ` convex with
`Φ'(e*) > 0`.

* `rogerson_foa` (alias `claim_3_i`): if `w` satisfies the conditions of the first-order approach
  at an interior `e*` (the manager's first-order condition (10), participation, and (12),
  `1/u'(wᵢ) = λ + η p'ᵢ/pᵢ` with `λ ≥ 0` and complementary slackness), then `η > 0`, the wage is
  nondecreasing in profit, `e*` maximizes the manager's expected utility on `[a, b]` (the
  first-order condition is sufficient), and `w` is a cheapest scheme among all schemes that
  satisfy participation and the true incentive constraint, i.e. it solves the true program.
* `rog_cheb` (weighted Chebyshev sum inequality) and summation by parts are the two steps.
* `rogerson_instance`: two profit levels, `p₁(e) = e` on `[1/4, 3/4]`, `u(w) = -e^{-w}`,
  `Φ(e) = e²/2`, `e* = 1/2`, `w = (0, log 2)`, `λ = 3/2`, `η = 1/4`.

Departures: the existence of the multipliers in (12) at a solution of the relaxed program is not
re-proved here (MWG's `foa_necessary` proves it in the measure-theoretic model); we prove that
any scheme satisfying the first-order conditions solves the true program. `Φ'(e*) > 0` is assumed
(as in `claim_3_e`).
-/

namespace TIO.TheoryOfTheFirm

open Finset

/-- Weighted Chebyshev sum inequality: if `r` and `h` are oppositely ordered on `range n` and the
weights are nonnegative, `(∑ q)(∑ q r h) ≤ (∑ q r)(∑ q h)`. -/
theorem rog_cheb {n : ℕ} (q r h : ℕ → ℝ) (hq : ∀ i < n, 0 ≤ q i)
    (hopp : ∀ i < n, ∀ j < n, (r i - r j) * (h i - h j) ≤ 0) :
    (∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) ≤
      (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i) := by
  have hdouble : ∑ i ∈ range n, ∑ j ∈ range n, q i * q j * ((r i - r j) * (h i - h j)) ≤ 0 := by
    refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
    rw [mem_range] at hi hj
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq i hi) (hq j hj)) (hopp i hi j hj)
  have hexp : ∑ i ∈ range n, ∑ j ∈ range n, q i * q j * ((r i - r j) * (h i - h j)) =
      2 * ((∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) -
        (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i)) := by
    have e1 : (∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * (q j * r j * h j) := sum_mul_sum _ _ _ _
    have e2 : (∑ i ∈ range n, q i * r i * h i) * (∑ i ∈ range n, q i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * r i * h i * q j := sum_mul_sum _ _ _ _
    have e3 : (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * r i * (q j * h j) := sum_mul_sum _ _ _ _
    have e4 : (∑ i ∈ range n, q i * h i) * (∑ i ∈ range n, q i * r i) =
        ∑ i ∈ range n, ∑ j ∈ range n, q i * h i * (q j * r j) := sum_mul_sum _ _ _ _
    have : 2 * ((∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) -
        (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i)) =
        (∑ i ∈ range n, q i * r i * h i) * (∑ i ∈ range n, q i) +
          (∑ i ∈ range n, q i) * (∑ i ∈ range n, q i * r i * h i) -
          (∑ i ∈ range n, q i * r i) * (∑ i ∈ range n, q i * h i) -
          (∑ i ∈ range n, q i * h i) * (∑ i ∈ range n, q i * r i) := by ring
    rw [this, e1, e2, e3, e4, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- **Claim** (Tirole, §3, p. 54; Mirrlees 1975, Grossman-Hart 1983, Rogerson 1985): validity of
the first-order approach under the monotone likelihood ratio property and the convexity of the
distribution function, for finitely many profit levels. Let `w` satisfy, at an interior effort
`e* ∈ (a, b)`, the manager's first-order condition `∑ p'ᵢ(e*) u(wᵢ) = Φ'(e*)` (10), participation,
and (12), `1/u'(wᵢ) = λ + η p'ᵢ(e*)/pᵢ(e*)` with `λ ≥ 0` and complementary slackness. Then
(i) `η > 0`; (ii) `w` is nondecreasing in profit; (iii) `w` is feasible in the true program:
participation holds and `e*` maximizes the manager's expected utility `∑ pᵢ(e) u(wᵢ) - Φ(e)` over
`[a, b]`; (iv) every scheme `w'` satisfying participation
and the true incentive constraint at `e*` costs at least as much: `w` solves the true program. -/
theorem rogerson_foa {n : ℕ} {a b es : ℝ} (hes : es ∈ Set.Ioo a b) {p dp : ℕ → ℝ → ℝ}
    (hpd : ∀ i e, HasDerivAt (p i) (dp i e) e) (hpos : ∀ i < n, 0 < p i es)
    (hsum : ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e = 1)
    (hmlrp : ∀ i j, i ≤ j → j < n → dp i es / p i es ≤ dp j es / p j es)
    (hcdfc : ∀ k ≤ n, ConvexOn ℝ (Set.Icc a b) fun e => ∑ i ∈ range k, p i e)
    {u du : ℝ → ℝ} (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w)
    (hsa : StrictAnti du) {Φ : ℝ → ℝ} {dΦ : ℝ} (hΦc : ConvexOn ℝ (Set.Icc a b) Φ)
    (hΦd : HasDerivAt Φ dΦ es) (hdΦ : 0 < dΦ) {w : ℕ → ℝ} {lam eta Ubar : ℝ} (hlam : 0 ≤ lam)
    (h12 : ∀ i < n, 1 / du (w i) = lam + eta * (dp i es / p i es))
    (hfoc : ∑ i ∈ range n, dp i es * u (w i) = dΦ)
    (hpc : Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es)
    (hcs : lam * (∑ i ∈ range n, p i es * u (w i) - Φ es - Ubar) = 0) :
    0 < eta ∧ (∀ i j, i ≤ j → j < n → w i ≤ w j) ∧
      (Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es ∧
        ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w i) - Φ es) ∧
      ∀ w' : ℕ → ℝ, Ubar ≤ ∑ i ∈ range n, p i es * u (w' i) - Φ es →
        (∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w' i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w' i) - Φ es) →
        ∑ i ∈ range n, p i es * w i ≤ ∑ i ∈ range n, p i es * w' i := by
  have hesI : es ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hes
  have hnhds : Set.Icc a b ∈ nhds es := Icc_mem_nhds hes.1 hes.2
  have humono : StrictMono u := strictMono_of_hasDerivAt_pos hud hdu
  -- `∑ p'ᵢ(e*) = 0`
  have hdp0 : ∑ i ∈ range n, dp i es = 0 := by
    have h1 : HasDerivAt (fun e => ∑ i ∈ range n, p i e) (∑ i ∈ range n, dp i es) es :=
      HasDerivAt.fun_sum fun i _ => hpd i es
    have h2 : HasDerivAt (fun e => ∑ i ∈ range n, p i e) 0 es := by
      refine (hasDerivAt_const es (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with e he using hsum e he
    exact h1.unique h2
  have hpr : ∀ i < n, p i es * (dp i es / p i es) = dp i es := fun i hi => by
    field_simp [(hpos i hi).ne']
  -- the inverse marginal utility is strictly increasing in the wage
  have hinv : ∀ i j, 1 / du (w i) ≤ 1 / du (w j) → w i ≤ w j := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have := one_div_lt_one_div_of_lt (hdu (w i)) (hsa hlt)
    linarith
  -- (i) `η > 0`
  have heta : 0 < eta := by
    by_contra hneg
    push Not at hneg
    have hanti : ∀ i j, i ≤ j → j < n → w j ≤ w i := by
      intro i j hij hj
      refine hinv j i ?_
      rw [h12 j hj, h12 i (lt_of_le_of_lt hij hj)]
      have := hmlrp i j hij hj
      nlinarith
    have hc := rog_cheb (n := n) (fun i => p i es) (fun i => dp i es / p i es)
      (fun i => u (w i)) (fun i hi => (hpos i hi).le) (by
        intro i hi j hj
        rcases le_total i j with hij | hji
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmlrp i j hij hj))
            (sub_nonneg.2 (humono.monotone (hanti i j hij hj)))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmlrp j i hji hi))
            (sub_nonpos.2 (humono.monotone (hanti j i hji hi))))
    have e1 : ∑ i ∈ range n, p i es * (dp i es / p i es) = 0 := by
      rw [← hdp0]
      exact sum_congr rfl fun i hi => hpr i (mem_range.1 hi)
    have e2 : ∑ i ∈ range n, p i es * (dp i es / p i es) * u (w i) =
        ∑ i ∈ range n, dp i es * u (w i) :=
      sum_congr rfl fun i hi => by rw [hpr i (mem_range.1 hi)]
    rw [hsum es hesI, e1, e2, hfoc] at hc
    linarith
  -- (ii) monotone wages
  have hmono : ∀ i j, i ≤ j → j < n → w i ≤ w j := by
    intro i j hij hj
    refine hinv i j ?_
    rw [h12 j hj, h12 i (lt_of_le_of_lt hij hj)]
    have := hmlrp i j hij hj
    nlinarith
  -- (iii) the first-order condition is sufficient
  have hglob : ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w i) - Φ e ≤
      ∑ i ∈ range n, p i es * u (w i) - Φ es := by
    intro e he
    set g : ℕ → ℝ := fun i => p i e - p i es - (e - es) * dp i es with hg
    have hpart : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, g i := by
      intro k hk
      have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex (hcdfc k hk) hesI he
        (HasDerivAt.fun_sum (u := range k) fun i _ => hpd i es).hasDerivWithinAt
      simp only [hg, sum_sub_distrib, ← mul_sum]
      linarith
    have hpartn : ∑ i ∈ range n, g i = 0 := by
      simp only [hg, sum_sub_distrib, ← mul_sum, hsum e he, hsum es hesI, hdp0]
      ring
    have habel : ∑ i ∈ range n, u (w i) * g i ≤ 0 := by
      have := sum_range_by_parts (fun i => u (w i)) g (n := n)
      simp only [smul_eq_mul] at this
      rw [this, hpartn, mul_zero, zero_sub, neg_nonpos]
      refine sum_nonneg fun i hi => ?_
      rw [mem_range] at hi
      exact mul_nonneg (sub_nonneg.2 (humono.monotone (hmono i (i + 1) (by omega) (by omega))))
        (hpart (i + 1) (by omega))
    have hsplit : ∑ i ∈ range n, p i e * u (w i) = ∑ i ∈ range n, p i es * u (w i) +
        (e - es) * ∑ i ∈ range n, dp i es * u (w i) + ∑ i ∈ range n, u (w i) * g i := by
      simp only [hg, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    have hΦt := MWG.PrincipalAgent.tpa_tangent_ge_convex hΦc hesI he hΦd.hasDerivWithinAt
    rw [hsplit, hfoc]
    nlinarith
  refine ⟨heta, hmono, ⟨hpc, hglob⟩, fun w' hpc' hic' => ?_⟩
  -- (iv) any scheme meeting the true constraints satisfies the first-order condition
  have hfoc' : ∑ i ∈ range n, dp i es * u (w' i) = dΦ := by
    have hd : HasDerivAt (fun e => ∑ i ∈ range n, p i e * u (w' i) - Φ e)
        (∑ i ∈ range n, dp i es * u (w' i) - dΦ) es :=
      (HasDerivAt.fun_sum fun i _ => (hpd i es).mul_const (u (w' i))).sub hΦd
    have hmax : IsLocalMax (fun e => ∑ i ∈ range n, p i e * u (w' i) - Φ e) es := by
      filter_upwards [hnhds] with e he using hic' e he
    have := hmax.hasDerivAt_eq_zero hd
    linarith
  have hconc : ConcaveOn ℝ Set.univ u := by
    have hderiv : deriv u = du := funext fun w => (hud w).deriv
    refine (StrictAnti.strictConcaveOn_univ_of_deriv
      (continuous_iff_continuousAt.2 fun w => (hud w).continuousAt) ?_).concaveOn
    rw [hderiv]; exact hsa
  have hpt : ∀ i < n, lam * (p i es * (u (w' i) - u (w i))) +
      eta * (dp i es * (u (w' i) - u (w i))) ≤ p i es * w' i - p i es * w i := by
    intro i hi
    have ht := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ (w i))
      (Set.mem_univ (w' i)) (hud (w i)).hasDerivWithinAt
    have hd := hdu (w i)
    have hp := hpos i hi
    have hq : (u (w' i) - u (w i)) * (1 / du (w i)) ≤ w' i - w i := by
      rw [mul_one_div, div_le_iff₀ hd]
      linarith
    rw [h12 i hi] at hq
    have e1 : p i es * ((u (w' i) - u (w i)) * (lam + eta * (dp i es / p i es))) =
        lam * (p i es * (u (w' i) - u (w i))) +
          eta * (p i es * (dp i es / p i es) * (u (w' i) - u (w i))) := by ring
    rw [hpr i hi] at e1
    rw [← e1, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hq hp.le
  have hsumpt := sum_le_sum fun i hi => hpt i (mem_range.1 hi)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib] at hsumpt
  simp only [mul_sub, sum_sub_distrib] at hsumpt
  rw [hfoc, hfoc'] at hsumpt
  have : 0 ≤ lam * (∑ i ∈ range n, p i es * u (w' i) - Φ es - Ubar) :=
    mul_nonneg hlam (by linarith)
  nlinarith

/-- **Claim** (Tirole, §3, p. 54), alias of `rogerson_foa`. -/
theorem claim_3_i {n : ℕ} {a b es : ℝ} (hes : es ∈ Set.Ioo a b) {p dp : ℕ → ℝ → ℝ}
    (hpd : ∀ i e, HasDerivAt (p i) (dp i e) e) (hpos : ∀ i < n, 0 < p i es)
    (hsum : ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e = 1)
    (hmlrp : ∀ i j, i ≤ j → j < n → dp i es / p i es ≤ dp j es / p j es)
    (hcdfc : ∀ k ≤ n, ConvexOn ℝ (Set.Icc a b) fun e => ∑ i ∈ range k, p i e)
    {u du : ℝ → ℝ} (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w)
    (hsa : StrictAnti du) {Φ : ℝ → ℝ} {dΦ : ℝ} (hΦc : ConvexOn ℝ (Set.Icc a b) Φ)
    (hΦd : HasDerivAt Φ dΦ es) (hdΦ : 0 < dΦ) {w : ℕ → ℝ} {lam eta Ubar : ℝ} (hlam : 0 ≤ lam)
    (h12 : ∀ i < n, 1 / du (w i) = lam + eta * (dp i es / p i es))
    (hfoc : ∑ i ∈ range n, dp i es * u (w i) = dΦ)
    (hpc : Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es)
    (hcs : lam * (∑ i ∈ range n, p i es * u (w i) - Φ es - Ubar) = 0) :
    0 < eta ∧ (∀ i j, i ≤ j → j < n → w i ≤ w j) ∧
      (Ubar ≤ ∑ i ∈ range n, p i es * u (w i) - Φ es ∧
        ∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w i) - Φ es) ∧
      ∀ w' : ℕ → ℝ, Ubar ≤ ∑ i ∈ range n, p i es * u (w' i) - Φ es →
        (∀ e ∈ Set.Icc a b, ∑ i ∈ range n, p i e * u (w' i) - Φ e ≤
          ∑ i ∈ range n, p i es * u (w' i) - Φ es) →
        ∑ i ∈ range n, p i es * w i ≤ ∑ i ∈ range n, p i es * w' i :=
  rogerson_foa hes hpd hpos hsum hmlrp hcdfc hud hdu hsa hΦc hΦd hdΦ hlam h12 hfoc hpc hcs

/-- The probabilities of the instance: `p₀(e) = 1 - e`, `pᵢ(e) = e` for `i ≥ 1` (only `i < 2`
matters). -/
noncomputable def rogP (i : ℕ) (e : ℝ) : ℝ := if i = 0 then 1 - e else e

/-- Their derivatives. -/
noncomputable def rogDP (i : ℕ) (_e : ℝ) : ℝ := if i = 0 then -1 else 1

/-- The wages of the instance: `w₀ = 0`, `w₁ = log 2`. -/
noncomputable def rogW (i : ℕ) : ℝ := if i = 0 then 0 else Real.log 2

/-- An instance of all hypotheses of `rogerson_foa`: two profit levels, `p₁(e) = e` on
`[1/4, 3/4]`, `u(w) = -e^{-w}`, `Φ(e) = e²/2`, `e* = 1/2`, `w = (0, log 2)`, `λ = 3/2`,
`η = 1/4`, `U₀ = -7/8`; hence `w` solves the true program. -/
theorem rogerson_instance :
    ∀ w' : ℕ → ℝ, -7 / 8 ≤ ∑ i ∈ range 2, rogP i (1 / 2) * -Real.exp (-w' i) - (1 / 2) ^ 2 / 2 →
      (∀ e ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∑ i ∈ range 2, rogP i e * -Real.exp (-w' i) - e ^ 2 / 2 ≤
        ∑ i ∈ range 2, rogP i (1 / 2) * -Real.exp (-w' i) - (1 / 2) ^ 2 / 2) →
      ∑ i ∈ range 2, rogP i (1 / 2) * rogW i ≤ ∑ i ∈ range 2, rogP i (1 / 2) * w' i := by
  have hl : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hl' : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hpd : ∀ i e, HasDerivAt (rogP i) (rogDP i e) e := by
    intro i e
    unfold rogP rogDP
    split_ifs
    · simpa using (hasDerivAt_id e).const_sub 1
    · exact hasDerivAt_id e
  have hud : ∀ w, HasDerivAt (fun w => -Real.exp (-w)) (Real.exp (-w)) w := fun w => by
    have := (hasDerivAt_neg w).exp.neg
    convert this using 1
    ring
  have hΦd : HasDerivAt (fun e : ℝ => e ^ 2 / 2) (1 / 2) (1 / 2) := by
    have := (hasDerivAt_pow 2 (1 / 2 : ℝ)).div_const 2
    convert this using 1
    norm_num
  have hΦc : ConvexOn ℝ (Set.Icc (1 / 4 : ℝ) (3 / 4)) fun e : ℝ => e ^ 2 / 2 := by
    have h := ((even_two (α := ℕ)).convexOn_pow (𝕜 := ℝ)).subset (Set.subset_univ _)
      (convex_Icc (1 / 4 : ℝ) (3 / 4))
    have h2 := h.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert h2 using 1
    funext e
    simp only [smul_eq_mul]
    ring
  have hcdfc : ∀ k ≤ 2, ConvexOn ℝ (Set.Icc (1 / 4 : ℝ) (3 / 4))
      fun e => ∑ i ∈ range k, rogP i e := by
    intro k hk
    interval_cases k
    · simpa using convexOn_const (0 : ℝ) (convex_Icc (1 / 4 : ℝ) (3 / 4))
    · simp only [range_one, sum_singleton, rogP, ↓reduceIte]
      exact (convexOn_const (1 : ℝ) (convex_Icc _ _)).sub (concaveOn_id (convex_Icc _ _))
    · have : (fun e => ∑ i ∈ range 2, rogP i e) = fun _ => (1 : ℝ) := by
        funext e
        simp [sum_range_succ, rogP]
      rw [this]
      exact convexOn_const _ (convex_Icc _ _)
  intro w' hpc' hic'
  refine (rogerson_foa (n := 2) (a := 1 / 4) (b := 3 / 4) (es := 1 / 2) (by norm_num) hpd
    ?_ ?_ ?_ hcdfc hud (fun w => Real.exp_pos _)
    (fun x y hxy => Real.exp_lt_exp.2 (neg_lt_neg hxy)) hΦc hΦd (by norm_num)
    (w := rogW) (lam := 3 / 2) (eta := 1 / 4) (Ubar := -7 / 8) (by norm_num) ?_ ?_ ?_ ?_).2.2.2
    w' hpc' hic'
  · intro i hi
    interval_cases i <;> norm_num [rogP]
  · intro e _
    simp [sum_range_succ, rogP]
  · intro i j hij hj
    interval_cases j <;> interval_cases i <;> norm_num [rogP, rogDP]
  · intro i hi
    interval_cases i <;> norm_num [rogP, rogDP, rogW, hl', hl]
  · simp [sum_range_succ, rogDP, rogW, hl]
    norm_num
  · simp [sum_range_succ, rogP, rogW, hl]
    norm_num
  · simp [sum_range_succ, rogP, rogW, hl]
    norm_num

end TIO.TheoryOfTheFirm

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signals: the Holmström-Shavell informativeness theorem, finite version

Tirole, *The Theory of the Firm*, §3, p. 54 (after (14)), and the Remark of §2.2, p. 42.

Profit (the agent's own performance) `i < n` and an extra signal `j < k` (the price of inputs, the
performance of other firms, …) have joint probabilities `g(e)ᵢⱼ` under effort `e`; a scheme
`w(i, j)` gives the manager `∑ᵢⱼ g(e)ᵢⱼ u(w(i, j)) - Φ(e)` (`sigEU`) and costs the shareholders
`∑ᵢⱼ g(e*)ᵢⱼ w(i, j)` (`sigCost`) at the induced effort `e*`. The signal is *uninformative*
(`SigUninformative`, the finite form of (13)-(14)) when the likelihood ratio
`g(e)ᵢⱼ / g(e*)ᵢⱼ` does not depend on `j`.

"The optimal incentive scheme uses the extra information `s` if and only if `s` is informative
about `e` given that `Π` is already available":

* `holmstrom_shavell_if`: if the signal is uninformative, every scheme can be replaced by one
  that ignores the signal, gives the manager the same expected utility under every effort, and
  costs no more (strictly less if the scheme used the signal and `u` is strictly concave);
  `holmstrom_shavell_if_optimal`: every optimal scheme ignores the signal. Any set of efforts.
* `holmstrom_shavell_only_if`: two efforts (high `true`, low `false`, `Φ(low) < Φ(high)`); if the
  signal is informative at some profit level, every feasible scheme that ignores the signal can
  be strictly improved (a perturbation along which the cost falls at first order while the
  participation and incentive constraints improve); `holmstrom_shavell_only_if_optimal`: every
  optimal scheme uses the signal.

The many-agents Remark (p. 42; Baiman-Demski, Holmström): "an agent's optimal wage structure
depends only on his performance if and only if performances are independent". Here `i` is the
agent's performance and `j` the other agent's, whose distribution `r` is unaffected by the agent's
effort.

* `claim_2_2_remark_if`: independent performances, `g(e)ᵢⱼ = p(e)ᵢ rⱼ`: every optimal wage depends
  only on own performance.
* `claim_2_2_remark_only_if`: two performance levels, two efforts that change the distribution of
  own performance: if performances are dependent, the other's performance is informative, so
  every optimal wage depends on it.
* `claim_2_2_remark_counterexample`: with three performance levels the "only if" fails:
  performances are dependent, the other's performance is uninformative, and every optimal wage
  ignores it (correction).
-/

namespace TIO.TheoryOfTheFirm

open Finset Filter Topology

/-- The manager's expected utility `∑ᵢⱼ g(e)ᵢⱼ u(w(i, j)) - Φ(e)`. -/
noncomputable def sigEU {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (Φ : ε → ℝ)
    (u : ℝ → ℝ) (e : ε) (w : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, g e i j * u (w i j) - Φ e

/-- The expected wage `∑ᵢⱼ g(e)ᵢⱼ w(i, j)`. -/
noncomputable def sigCost {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (e : ε)
    (w : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, g e i j * w i j

/-- The scheme `w` induces `e*` (incentive compatibility) and gives the manager at least `U₀`. -/
def SigFeasible {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (Φ : ε → ℝ) (u : ℝ → ℝ)
    (U₀ : ℝ) (es : ε) (w : Fin n → Fin k → ℝ) : Prop :=
  U₀ ≤ sigEU g Φ u es w ∧ ∀ e, sigEU g Φ u e w ≤ sigEU g Φ u es w

/-- The signal is uninformative about effort given profit: the likelihood ratio
`g(e)ᵢⱼ / g(e*)ᵢⱼ` does not depend on `j` (cross-multiplied). -/
def SigUninformative {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (es : ε) : Prop :=
  ∀ e i j j', g e i j * g es i j' = g e i j' * g es i j

/-- **Holmström-Shavell, "if"** (Tirole, §3, p. 54). If the signal is uninformative, any scheme
`w` can be replaced by a scheme `w̄(i)` that ignores the signal, gives the manager the same
expected utility under every effort (so it is feasible whenever `w` is), and costs no more at
`e*`; strictly less if `u` is strictly concave and `w` depends on the signal. Here `u(w̄(i))` is
the conditional expectation of `u(w(i, ·))` given profit `i`. -/
theorem holmstrom_shavell_if {ε : Type*} {n k : ℕ} (hk : 0 < k) {g : ε → Fin n → Fin k → ℝ}
    {Φ : ε → ℝ} {u : ℝ → ℝ} {es : ε} (hpos : ∀ i j, 0 < g es i j)
    (hun : SigUninformative g es) (hu : Continuous u) (hmono : StrictMono u)
    (hconc : ConcaveOn ℝ Set.univ u) (w : Fin n → Fin k → ℝ) :
    ∃ wbar : Fin n → ℝ, (∀ e, sigEU g Φ u e (fun i _ => wbar i) = sigEU g Φ u e w) ∧
      sigCost g es (fun i _ => wbar i) ≤ sigCost g es w ∧
      (StrictConcaveOn ℝ Set.univ u → (∃ i j j', w i j ≠ w i j') →
        sigCost g es (fun i _ => wbar i) < sigCost g es w) := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  set m : Fin n → ℝ := fun i => ∑ j, g es i j with hm
  have hm0 : ∀ i, 0 < m i := fun i => sum_pos (fun j _ => hpos i j) hne
  set V : Fin n → ℝ := fun i => (∑ j, g es i j * u (w i j)) / m i with hV
  -- `V i` lies between the utilities of the smallest and the largest wage
  have hex : ∀ i, ∃ c, u c = V i := by
    intro i
    obtain ⟨jl, _, hjl⟩ := exists_min_image univ (w i) hne
    obtain ⟨jh, _, hjh⟩ := exists_max_image univ (w i) hne
    have hle : w i jl ≤ w i jh := hjl jh (mem_univ _)
    have h1 : u (w i jl) ≤ V i := by
      change u (w i jl) ≤ (∑ j, g es i j * u (w i j)) / m i
      rw [le_div_iff₀ (hm0 i)]
      change u (w i jl) * ∑ j, g es i j ≤ _
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hmono.monotone (hjl j (mem_univ _))) (hpos i j).le
    have h2 : V i ≤ u (w i jh) := by
      change (∑ j, g es i j * u (w i j)) / m i ≤ u (w i jh)
      rw [div_le_iff₀ (hm0 i)]
      change _ ≤ u (w i jh) * ∑ j, g es i j
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_comm (u (w i jh))]
      exact mul_le_mul_of_nonneg_left (hmono.monotone (hjh j (mem_univ _))) (hpos i j).le
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hu.continuousOn ⟨h1, h2⟩
    exact ⟨c, hc⟩
  choose wbar hwbar using hex
  -- the cost: Jensen given profit
  have hq : ∀ i, ∑ j, g es i j / m i = 1 := fun i => by
    rw [← sum_div, div_self (hm0 i).ne']
  have hVq : ∀ i, V i = ∑ j, g es i j / m i * u (w i j) := fun i => by
    change (∑ j, g es i j * u (w i j)) / m i = _
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  have hcost_i : ∀ i, ∑ j, g es i j * wbar i = m i * wbar i := fun i => by rw [← sum_mul]
  have hjensen : ∀ i, wbar i ≤ ∑ j, g es i j / m i * w i j := by
    intro i
    have := hconc.le_map_sum (t := univ) (w := fun j => g es i j / m i) (p := w i)
      (fun j _ => div_nonneg (hpos i j).le (hm0 i).le) (hq i) (fun j _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    rw [← hVq i, ← hwbar i] at this
    exact hmono.le_iff_le.1 this
  have hpt : ∀ i, ∑ j, g es i j * wbar i ≤ ∑ j, g es i j * w i j := by
    intro i
    rw [hcost_i]
    have h := mul_le_mul_of_nonneg_left (hjensen i) (hm0 i).le
    rw [mul_sum] at h
    refine h.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    field_simp [(hm0 i).ne']
  refine ⟨wbar, fun e => ?_, sum_le_sum fun i _ => hpt i, fun hsc ⟨i₀, j, j', hjj⟩ => ?_⟩
  · -- the same expected utility under every effort
    unfold sigEU
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have key : (∑ j, g e i j) * (∑ j', g es i j' * u (w i j')) =
        m i * ∑ j', g e i j' * u (w i j') := by
      rw [hm, sum_mul_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
      have := hun e i j j'
      linear_combination u (w i j') * this
    rw [← sum_mul, hwbar i, hV]
    field_simp [(hm0 i).ne']
    linarith [key]
  · unfold sigCost
    refine sum_lt_sum (fun i _ => hpt i) ⟨i₀, mem_univ _, ?_⟩
    have hs : wbar i₀ < ∑ j, g es i₀ j / m i₀ * w i₀ j := by
      have := (hsc.lt_map_sum_iff_of_pos (t := univ) (w := fun j => g es i₀ j / m i₀)
        (p := w i₀) (fun j _ => div_pos (hpos i₀ j) (hm0 i₀)) (hq i₀)
        (fun j _ => Set.mem_univ _)).2 ⟨j, mem_univ _, j', mem_univ _, hjj⟩
      simp only [smul_eq_mul] at this
      rw [← hVq i₀, ← hwbar i₀] at this
      exact hmono.lt_iff_lt.1 this
    rw [hcost_i]
    have h := mul_lt_mul_of_pos_left hs (hm0 i₀)
    rw [mul_sum] at h
    refine h.trans_le (le_of_eq (sum_congr rfl fun j _ => ?_))
    field_simp [(hm0 i₀).ne']

/-- **Holmström-Shavell, "if"** (Tirole, §3, p. 54), for optimal schemes: if the signal is
uninformative and `u` is strictly concave, every cheapest feasible scheme ignores the signal. -/
theorem holmstrom_shavell_if_optimal {ε : Type*} {n k : ℕ} (hk : 0 < k)
    {g : ε → Fin n → Fin k → ℝ} {Φ : ε → ℝ} {u : ℝ → ℝ} {U₀ : ℝ} {es : ε}
    (hpos : ∀ i j, 0 < g es i j) (hun : SigUninformative g es) (hu : Continuous u)
    (hmono : StrictMono u) (hsc : StrictConcaveOn ℝ Set.univ u) {w : Fin n → Fin k → ℝ}
    (hw : SigFeasible g Φ u U₀ es w)
    (hopt : ∀ w', SigFeasible g Φ u U₀ es w' → sigCost g es w ≤ sigCost g es w') :
    ∀ i j j', w i j = w i j' := by
  obtain ⟨wbar, heu, -, hlt⟩ := holmstrom_shavell_if hk hpos hun hu hmono hsc.concaveOn w (Φ := Φ)
  by_contra h
  push Not at h
  have hfeas : SigFeasible g Φ u U₀ es (fun i _ => wbar i) := by
    refine ⟨?_, fun e => ?_⟩
    · rw [heu]; exact hw.1
    · rw [heu, heu]; exact hw.2 e
  have := hopt _ hfeas
  have := hlt hsc h
  linarith

/-- A bump at the cell `(i', j')`. -/
noncomputable def sigBump {n k : ℕ} (i' : Fin n) (j' : Fin k) (x : ℝ) : Fin n → Fin k → ℝ :=
  fun i j => if i = i' then (if j = j' then x else 0) else 0

theorem sig_sum_bump {n k : ℕ} (c : Fin n → Fin k → ℝ) (i' : Fin n) (j' : Fin k) (x : ℝ) :
    ∑ i, ∑ j, c i j * sigBump i' j' x i j = c i' j' * x := by
  simp [sigBump, mul_ite, sum_ite_eq']

/-- A function with positive derivative at `0` increases to the right of `0`. -/
theorem sig_eventually_gt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hpos : 0 < f') :
    ∀ᶠ t in 𝓝[>] 0, f 0 < f t := by
  have hs := hf.tendsto_slope_zero_right
  filter_upwards [hs.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : (0 : ℝ) < t := htp
  have := (mul_pos_iff_of_pos_left (inv_pos.2 htp')).1 ht
  linarith

/-- The derivative of `t ↦ ∑ᵢⱼ cᵢⱼ u(w̄ᵢ + t aᵢⱼ)` at `0`. -/
theorem sig_hasDerivAt {n k : ℕ} {u du : ℝ → ℝ} (hud : ∀ w, HasDerivAt u (du w) w)
    (c : Fin n → Fin k → ℝ) (wbar : Fin n → ℝ) (a : Fin n → Fin k → ℝ) :
    HasDerivAt (fun t => ∑ i, ∑ j, c i j * u (wbar i + t * a i j))
      (∑ i, ∑ j, c i j * (du (wbar i) * a i j)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  refine HasDerivAt.const_mul (c i j) ?_
  have hl : HasDerivAt (fun t : ℝ => wbar i + t * a i j) (a i j) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (a i j)).const_add (wbar i)).congr_deriv (one_mul _)
  have h2 : HasDerivAt u (du (wbar i)) (wbar i + 0 * a i j) := by simpa using hud (wbar i)
  exact h2.comp 0 hl

/-- **Holmström-Shavell, "only if"** (Tirole, §3, p. 54), two efforts. High effort `true` is
induced, `Φ(false) < Φ(true)`, probabilities are positive and sum to one, `u' > 0` is strictly
decreasing. If the signal is informative at some profit level `i₀` (the likelihood ratio
`g(false)/g(true)` differs at two signals), then every feasible scheme `w̄(i)` that ignores the
signal is strictly more expensive than some other feasible scheme. -/
theorem holmstrom_shavell_only_if {n k : ℕ} {g : Bool → Fin n → Fin k → ℝ} {Φ : Bool → ℝ}
    {u du : ℝ → ℝ} {U₀ : ℝ} (hpos : ∀ e i j, 0 < g e i j)
    (hsum : ∀ e, ∑ i, ∑ j, g e i j = 1) (hΦ : Φ false < Φ true)
    (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w) (hsa : StrictAnti du)
    {i₀ : Fin n} {j₁ j₂ : Fin k}
    (hinf : g false i₀ j₁ * g true i₀ j₂ ≠ g false i₀ j₂ * g true i₀ j₁) {wbar : Fin n → ℝ}
    (hfeas : SigFeasible g Φ u U₀ true fun i _ => wbar i) :
    ∃ w', SigFeasible g Φ u U₀ true w' ∧ sigCost g true w' < sigCost g true fun i _ => wbar i := by
  have humono : StrictMono u := strictMono_of_hasDerivAt_pos hud hdu
  -- orient the two signals: `ρ(ja) < ρ(jb)` with `ρ = g(false)/g(true)` at `i₀`
  obtain ⟨ja, jb, hab⟩ : ∃ ja jb : Fin k,
      g false i₀ ja / g true i₀ ja < g false i₀ jb / g true i₀ jb := by
    rcases lt_or_gt_of_ne hinf with h | h
    · refine ⟨j₁, j₂, ?_⟩
      rw [div_lt_div_iff₀ (hpos _ _ _) (hpos _ _ _)]; linarith
    · refine ⟨j₂, j₁, ?_⟩
      rw [div_lt_div_iff₀ (hpos _ _ _) (hpos _ _ _)]; linarith
  -- the scheme is not constant in profit
  obtain ⟨ilo, ihi, hlohi⟩ : ∃ ilo ihi, wbar ilo < wbar ihi := by
    by_contra hc
    push Not at hc
    have hconst : ∀ i, wbar i = wbar i₀ := fun i => le_antisymm (hc i₀ i) (hc i i₀)
    have hE : ∀ e, sigEU g Φ u e (fun i _ => wbar i) = u (wbar i₀) - Φ e := by
      intro e
      unfold sigEU
      have : ∑ i, ∑ j, g e i j * u (wbar i) = ∑ i, ∑ j, g e i j * u (wbar i₀) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hconst i]
      rw [this]
      simp only [← sum_mul, hsum e, one_mul]
    have := hfeas.2 false
    rw [hE, hE] at this
    linarith
  set κ : Fin n → ℝ := fun i => du (wbar i) with hκ
  have hκ0 : ∀ i, 0 < κ i := fun i => hdu _
  set ρa := g false i₀ ja / g true i₀ ja with hρa
  set ρb := g false i₀ jb / g true i₀ jb with hρb
  set ρlo := g false ilo j₁ / g true ilo j₁ with hρlo
  set ρhi := g false ihi j₁ / g true ihi j₁ with hρhi
  set δ := ρb - ρa with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Δ := ρhi - ρlo
  set γ := 1 / κ ihi - 1 / κ ilo with hγ
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos]
    exact one_div_lt_one_div_of_lt (hκ0 ihi) (hsa hlohi)
  set K := ∑ i, ∑ j, g true i j * (1 / κ i) with hK
  have hK0 : 0 < K := by
    refine sum_pos (fun i _ => sum_pos (fun j _ => mul_pos (hpos _ _ _)
      (one_div_pos.2 (hκ0 i))) ?_) ?_
    · exact ⟨j₁, mem_univ _⟩
    · exact ⟨i₀, mem_univ _⟩
  set c := δ / (2 * (|Δ| + 1)) with hc
  have hc0 : 0 < c := div_pos hδ0 (by positivity)
  set ζ := c * γ / (2 * K) with hζ
  have hζ0 : 0 < ζ := div_pos (mul_pos hc0 hγ0) (by positivity)
  -- the direction
  set a : Fin n → Fin k → ℝ := fun i j =>
    sigBump i₀ ja (1 / (g true i₀ ja * κ i₀)) i j - sigBump i₀ jb (1 / (g true i₀ jb * κ i₀)) i j +
      c * (sigBump ilo j₁ (1 / (g true ilo j₁ * κ ilo)) i j -
        sigBump ihi j₁ (1 / (g true ihi j₁ * κ ihi)) i j) + ζ * (1 / κ i) with ha
  have hlin : ∀ C : Fin n → Fin k → ℝ, ∑ i, ∑ j, C i j * a i j =
      C i₀ ja * (1 / (g true i₀ ja * κ i₀)) - C i₀ jb * (1 / (g true i₀ jb * κ i₀)) +
        c * (C ilo j₁ * (1 / (g true ilo j₁ * κ ilo)) -
          C ihi j₁ * (1 / (g true ihi j₁ * κ ihi))) + ζ * ∑ i, ∑ j, C i j * (1 / κ i) := by
    intro C
    have hpt : ∀ i j, C i j * a i j =
        C i j * sigBump i₀ ja (1 / (g true i₀ ja * κ i₀)) i j -
          C i j * sigBump i₀ jb (1 / (g true i₀ jb * κ i₀)) i j +
          c * (C i j * sigBump ilo j₁ (1 / (g true ilo j₁ * κ ilo)) i j -
            C i j * sigBump ihi j₁ (1 / (g true ihi j₁ * κ ihi)) i j) +
          ζ * (C i j * (1 / κ i)) := by
      intro i j
      simp only [ha]
      ring
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sig_sum_bump]
  -- first-order effects
  have hP : ∑ i, ∑ j, g true i j * (κ i * a i j) = ζ := by
    have := hlin fun i j => g true i j * κ i
    simp only [mul_assoc] at this ⊢
    rw [this]
    have hs : ∑ i, ∑ j, g true i j * (κ i * (1 / κ i)) = 1 := by
      have e : ∀ i j, g true i j * (κ i * (1 / κ i)) = g true i j := fun i j => by
        field_simp [(hκ0 i).ne']
      simp only [e]
      exact hsum true
    rw [hs]
    field_simp [(hpos true i₀ ja).ne', (hpos true i₀ jb).ne', (hpos true ilo j₁).ne',
      (hpos true ihi j₁).ne', (hκ0 i₀).ne', (hκ0 ilo).ne', (hκ0 ihi).ne']
    ring
  have hL : ∑ i, ∑ j, g false i j * (κ i * a i j) = ρa - ρb + c * (ρlo - ρhi) + ζ := by
    have := hlin fun i j => g false i j * κ i
    simp only [mul_assoc] at this ⊢
    rw [this]
    have hs : ∑ i, ∑ j, g false i j * (κ i * (1 / κ i)) = 1 := by
      have e : ∀ i j, g false i j * (κ i * (1 / κ i)) = g false i j := fun i j => by
        field_simp [(hκ0 i).ne']
      simp only [e]
      exact hsum false
    rw [hs, hρa, hρb, hρlo, hρhi]
    field_simp [(hpos true i₀ ja).ne', (hpos true i₀ jb).ne', (hpos true ilo j₁).ne',
      (hpos true ihi j₁).ne', (hκ0 i₀).ne', (hκ0 ilo).ne', (hκ0 ihi).ne']
  have hC : ∑ i, ∑ j, g true i j * a i j = -(c * γ) + ζ * K := by
    rw [hlin, hγ, hK]
    field_simp [(hpos true i₀ ja).ne', (hpos true i₀ jb).ne', (hpos true ilo j₁).ne',
      (hpos true ihi j₁).ne', (hκ0 i₀).ne', (hκ0 ilo).ne', (hκ0 ihi).ne']
    ring
  -- signs
  have hICd : 0 < ζ - (ρa - ρb + c * (ρlo - ρhi) + ζ) := by
    have h1 : c * |Δ| ≤ δ / 2 := by
      rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg Δ]
    have h2 : -(c * |Δ|) ≤ c * Δ := by
      have := neg_abs_le Δ
      nlinarith
    have h3 : c * (ρlo - ρhi) = -(c * Δ) := by ring
    rw [h3]
    linarith
  have hCd : -(c * γ) + ζ * K < 0 := by
    have : ζ * K = c * γ / 2 := by rw [hζ]; field_simp
    rw [this]
    linarith [mul_pos hc0 hγ0]
  -- the perturbed schemes
  set W : ℝ → Fin n → Fin k → ℝ := fun t i j => wbar i + t * a i j with hW
  have hW0 : W 0 = fun i _ => wbar i := by
    funext i j; simp [hW]
  have dP := sig_hasDerivAt hud (g true) wbar a
  have dL := sig_hasDerivAt hud (g false) wbar a
  have dC : HasDerivAt (fun t => ∑ i, ∑ j, g true i j * W t i j)
      (∑ i, ∑ j, g true i j * a i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine HasDerivAt.const_mul _ ?_
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (a i j)).const_add (wbar i)).congr_deriv
      (one_mul _)
  have e1 := sig_eventually_gt dP (by rw [hP]; exact hζ0)
  have e2 := sig_eventually_gt (dP.sub dL)
    (by rw [hP, hL]; exact hICd)
  have e3 := sig_eventually_gt dC.neg (by rw [hC]; linarith)
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  simp only [Pi.sub_apply, Pi.neg_apply, hW, zero_mul, add_zero] at h1 h2 h3
  have hf1 : U₀ ≤ ∑ i, ∑ j, g true i j * u (wbar i) - Φ true := hfeas.1
  have hf2 : ∑ i, ∑ j, g false i j * u (wbar i) - Φ false ≤
      ∑ i, ∑ j, g true i j * u (wbar i) - Φ true := hfeas.2 false
  refine ⟨W t, ⟨?_, fun e => ?_⟩, ?_⟩
  · change U₀ ≤ ∑ i, ∑ j, g true i j * u (wbar i + t * a i j) - Φ true
    linarith
  · cases e
    · change ∑ i, ∑ j, g false i j * u (wbar i + t * a i j) - Φ false ≤
        ∑ i, ∑ j, g true i j * u (wbar i + t * a i j) - Φ true
      linarith
    · exact le_rfl
  · change ∑ i, ∑ j, g true i j * (wbar i + t * a i j) < ∑ i, ∑ j, g true i j * wbar i
    linarith

/-- **Holmström-Shavell, "only if"** (Tirole, §3, p. 54), for optimal schemes: if the signal is
informative, no cheapest feasible scheme ignores it. -/
theorem holmstrom_shavell_only_if_optimal {n k : ℕ} {g : Bool → Fin n → Fin k → ℝ}
    {Φ : Bool → ℝ} {u du : ℝ → ℝ} {U₀ : ℝ} (hpos : ∀ e i j, 0 < g e i j)
    (hsum : ∀ e, ∑ i, ∑ j, g e i j = 1) (hΦ : Φ false < Φ true)
    (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w) (hsa : StrictAnti du)
    {i₀ : Fin n} {j₁ j₂ : Fin k}
    (hinf : g false i₀ j₁ * g true i₀ j₂ ≠ g false i₀ j₂ * g true i₀ j₁)
    {w : Fin n → Fin k → ℝ} (hw : SigFeasible g Φ u U₀ true w)
    (hopt : ∀ w', SigFeasible g Φ u U₀ true w' → sigCost g true w ≤ sigCost g true w') :
    ∃ i j j', w i j ≠ w i j' := by
  by_contra h
  push Not at h
  have hw' : w = fun i _ => w i j₁ := funext fun i => funext fun j => h i j j₁
  rw [hw'] at hw hopt
  obtain ⟨w', hf, hlt⟩ := holmstrom_shavell_only_if hpos hsum hΦ hud hdu hsa hinf hw
  linarith [hopt w' hf]

/-- **Remark** (Tirole, §2.2, p. 42), "if": when the agent's performance `i` and the other agent's
performance `j` are independent, `g(e)ᵢⱼ = p(e)ᵢ rⱼ` (the other's performance is unaffected by
this agent's effort), every optimal wage structure depends only on the agent's own performance. -/
theorem claim_2_2_remark_if {ε : Type*} {n k : ℕ} (hk : 0 < k) {p : ε → Fin n → ℝ}
    {r : Fin k → ℝ} {Φ : ε → ℝ} {u : ℝ → ℝ} {U₀ : ℝ} {es : ε} (hp : ∀ i, 0 < p es i)
    (hr : ∀ j, 0 < r j) (hu : Continuous u) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ Set.univ u) {w : Fin n → Fin k → ℝ}
    (hw : SigFeasible (fun e i j => p e i * r j) Φ u U₀ es w)
    (hopt : ∀ w', SigFeasible (fun e i j => p e i * r j) Φ u U₀ es w' →
      sigCost (fun e i j => p e i * r j) es w ≤ sigCost (fun e i j => p e i * r j) es w') :
    ∀ i j j', w i j = w i j' :=
  holmstrom_shavell_if_optimal hk (fun i j => mul_pos (hp i) (hr j))
    (fun _ _ _ _ => by ring) hu hmono hsc hw hopt

/-- With two own-performance levels, if the other agent's performance has a distribution `r`
unaffected by effort, effort changes the distribution of own performance, and performances are
dependent under high effort, then the other's performance is informative. -/
theorem claim_2_2_remark_informative {k : ℕ} {g : Bool → Fin 2 → Fin k → ℝ}
    (hpos : ∀ e i j, 0 < g e i j) (hmarg : ∀ j, g true 0 j + g true 1 j = g false 0 j + g false 1 j)
    (hown : ∑ j, g true 0 j ≠ ∑ j, g false 0 j) {j₁ j₂ : Fin k}
    (hdep : g true 0 j₁ * g true 1 j₂ ≠ g true 0 j₂ * g true 1 j₁) :
    ∃ i j j', g false i j * g true i j' ≠ g false i j' * g true i j := by
  by_contra h
  push Not at h
  set P0 := ∑ j, g true 0 j
  set P1 := ∑ j, g true 1 j
  set Q0 := ∑ j, g false 0 j
  set Q1 := ∑ j, g false 1 j
  have hP1 : 0 < P1 := sum_pos (fun j _ => hpos _ _ _) ⟨j₁, mem_univ _⟩
  -- summing the uninformativeness identities over `j'`
  have hrow : ∀ i j, g false i j * (∑ j', g true i j') = (∑ j', g false i j') * g true i j := by
    intro i j
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j' _ => by linarith [h i j j']
  have htot : P0 + P1 = Q0 + Q1 := by
    simp only [P0, P1, Q0, Q1, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hmarg j
  have hD : P0 - Q0 ≠ 0 := sub_ne_zero.2 hown
  have hprop : ∀ j, g true 0 j * P1 = g true 1 j * P0 := by
    intro j
    have h0 : g false 0 j * P0 = Q0 * g true 0 j := hrow 0 j
    have h1 : g false 1 j * P1 = Q1 * g true 1 j := hrow 1 j
    have hm := hmarg j
    have : (g true 0 j * P1 - g true 1 j * P0) * (P0 - Q0) = 0 := by
      linear_combination (P0 * P1) * hm + P1 * h0 + P0 * h1 - (g true 1 j * P0) * htot
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hD
  apply hdep
  have a1 := hprop j₁
  have a2 := hprop j₂
  have : (g true 0 j₁ * g true 1 j₂) * P1 = (g true 0 j₂ * g true 1 j₁) * P1 := by
    linear_combination g true 1 j₂ * a1 - g true 1 j₁ * a2
  exact mul_right_cancel₀ hP1.ne' this

/-- **Remark** (Tirole, §2.2, p. 42), "only if", for two own-performance levels and two efforts:
if the other agent's performance has a distribution unaffected by this agent's effort, effort
changes the distribution of own performance, and the performances are dependent, then every
optimal wage structure depends on the other agent's performance. -/
theorem claim_2_2_remark_only_if {k : ℕ} {g : Bool → Fin 2 → Fin k → ℝ} {Φ : Bool → ℝ}
    {u du : ℝ → ℝ} {U₀ : ℝ} (hpos : ∀ e i j, 0 < g e i j)
    (hsum : ∀ e, ∑ i, ∑ j, g e i j = 1) (hΦ : Φ false < Φ true)
    (hmarg : ∀ j, g true 0 j + g true 1 j = g false 0 j + g false 1 j)
    (hown : ∑ j, g true 0 j ≠ ∑ j, g false 0 j) {j₁ j₂ : Fin k}
    (hdep : g true 0 j₁ * g true 1 j₂ ≠ g true 0 j₂ * g true 1 j₁)
    (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w) (hsa : StrictAnti du)
    {w : Fin 2 → Fin k → ℝ} (hw : SigFeasible g Φ u U₀ true w)
    (hopt : ∀ w', SigFeasible g Φ u U₀ true w' → sigCost g true w ≤ sigCost g true w') :
    ∃ i j j', w i j ≠ w i j' := by
  obtain ⟨i, j, j', hne⟩ := claim_2_2_remark_informative hpos hmarg hown hdep
  exact holmstrom_shavell_only_if_optimal hpos hsum hΦ hud hdu hsa (i₀ := i) (j₁ := j)
    (j₂ := j') (by intro h; exact hne (by linarith)) hw hopt

/-- The joint distributions of the counterexample: three own-performance levels, two levels of
the other agent's performance. High effort: rows `(1/8, 1/8), (1/8, 1/8), (1/8, 3/8)`; low effort:
`(3/16, 3/16), (1/16, 1/16), (1/8, 3/8)`. -/
noncomputable def sigCex (e : Bool) : Fin 3 → Fin 2 → ℝ :=
  if e then ![![1 / 8, 1 / 8], ![1 / 8, 1 / 8], ![1 / 8, 3 / 8]]
  else ![![3 / 16, 3 / 16], ![1 / 16, 1 / 16], ![1 / 8, 3 / 8]]

/-- **Remark** (Tirole, §2.2, p. 42), counterexample to "only if" with three performance levels.
In `sigCex` the probabilities are positive and sum to one, the other agent's performance has the
same distribution `(3/8, 5/8)` under both efforts, effort changes the distribution of own
performance, and the performances are dependent; yet the other's performance is uninformative,
so (for strictly concave `u`) every optimal wage depends only on own performance. -/
theorem claim_2_2_remark_counterexample :
    (∀ e i j, 0 < sigCex e i j) ∧ (∀ e, ∑ i, ∑ j, sigCex e i j = 1) ∧
      (∀ j, ∑ i, sigCex true i j = ∑ i, sigCex false i j) ∧
      ∑ j, sigCex true 0 j ≠ ∑ j, sigCex false 0 j ∧
      sigCex true 0 0 * sigCex true 2 1 ≠ sigCex true 0 1 * sigCex true 2 0 ∧
      SigUninformative sigCex true ∧
      ∀ {Φ : Bool → ℝ} {u : ℝ → ℝ} {U₀ : ℝ}, Continuous u → StrictMono u →
        StrictConcaveOn ℝ Set.univ u → ∀ w, SigFeasible sigCex Φ u U₀ true w →
        (∀ w', SigFeasible sigCex Φ u U₀ true w' → sigCost sigCex true w ≤ sigCost sigCex true w') →
        ∀ i j j', w i j = w i j' := by
  have hun : SigUninformative sigCex true := by
    intro e i j j'
    cases e <;> fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [sigCex]
  have hpos : ∀ e i j, 0 < sigCex e i j := by
    intro e i j
    cases e <;> fin_cases i <;> fin_cases j <;> norm_num [sigCex]
  refine ⟨hpos, ?_, ?_, ?_, ?_, hun, fun hu hmono hsc w hw hopt =>
    holmstrom_shavell_if_optimal (by norm_num) (hpos true) hun hu hmono hsc hw hopt⟩
  · intro e
    cases e <;> simp [sigCex, Fin.sum_univ_succ] <;> norm_num
  · intro j
    fin_cases j <;> simp [sigCex, Fin.sum_univ_succ] <;> norm_num
  · simp [sigCex, Fin.sum_univ_succ]; norm_num
  · simp [sigCex]; norm_num

/-- `u(w) = -e^{-w}` has derivative `e^{-w}`. -/
theorem sig_negexp_hasDerivAt (w : ℝ) :
    HasDerivAt (fun w => -Real.exp (-w)) (Real.exp (-w)) w := by
  have := (hasDerivAt_neg w).exp.neg
  convert this using 1
  ring

/-- The informative example: high effort rows `(1/8, 1/8), (3/8, 3/8)`; low effort rows
`(1/4, 3/8), (1/4, 1/8)`. -/
noncomputable def sigInf (e : Bool) : Fin 2 → Fin 2 → ℝ :=
  if e then ![![1 / 8, 1 / 8], ![3 / 8, 3 / 8]] else ![![1 / 4, 3 / 8], ![1 / 4, 1 / 8]]

/-- An instance of the hypotheses of `holmstrom_shavell_only_if`: in `sigInf` the signal is
informative at profit level `0`; with `u(w) = -e^{-w}`, `Φ(true) = 1/10`, `Φ(false) = 0` and
`U₀ = -1`, the scheme `w̄ = (0, log 2)` that ignores the signal is feasible; hence it can be
strictly improved by a scheme that uses the signal. -/
theorem holmstrom_shavell_instance :
    ∃ w', SigFeasible sigInf (fun e => if e then 1 / 10 else 0) (fun w => -Real.exp (-w)) (-1)
      true w' ∧ sigCost sigInf true w' <
        sigCost sigInf true fun i _ => (![0, Real.log 2] : Fin 2 → ℝ) i := by
  have hl : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hpos : ∀ e i j, 0 < sigInf e i j := by
    intro e i j
    cases e <;> fin_cases i <;> fin_cases j <;> norm_num [sigInf]
  refine holmstrom_shavell_only_if (du := fun w => Real.exp (-w)) hpos ?_ (by norm_num)
    sig_negexp_hasDerivAt (fun w => Real.exp_pos _)
    (fun x y hxy => Real.exp_lt_exp.2 (neg_lt_neg hxy)) (i₀ := 0) (j₁ := 0) (j₂ := 1)
    (by norm_num [sigInf]) ⟨?_, fun e => ?_⟩
  · intro e
    cases e <;> simp [sigInf, Fin.sum_univ_succ] <;> norm_num
  · simp [sigEU, sigInf, Fin.sum_univ_succ, hl]
    norm_num
  · cases e
    · simp [sigEU, sigInf, Fin.sum_univ_succ, hl]
      norm_num
    · exact le_rfl

/-- An instance of the hypotheses of `holmstrom_shavell_if` (and of `claim_2_2_remark_if`):
independent performances `g(e)ᵢⱼ = p(e)ᵢ/2`, with `u(w) = -e^{-w}`; the signal-dependent scheme
`w(i, j) = j` is strictly improved by a scheme that ignores the signal. -/
theorem holmstrom_shavell_if_instance :
    ∃ wbar : Fin 2 → ℝ, (∀ e, sigEU (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
        (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2))
        (fun e => if e then 1 / 10 else 0) (fun w => -Real.exp (-w)) e (fun i _ => wbar i) =
      sigEU (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
        (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2))
        (fun e => if e then 1 / 10 else 0) (fun w => -Real.exp (-w)) e (fun _ j => (j : ℝ))) ∧
      sigCost (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
        (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2)) true
          (fun i _ => wbar i) <
        sigCost (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
          (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2)) true
          (fun _ j => (j : ℝ)) := by
  have hsc : StrictConcaveOn ℝ Set.univ fun w : ℝ => -Real.exp (-w) := by
    have hd : deriv (fun w : ℝ => -Real.exp (-w)) = fun w => Real.exp (-w) := by
      funext w
      exact (sig_negexp_hasDerivAt w).deriv
    refine StrictAnti.strictConcaveOn_univ_of_deriv (by fun_prop) ?_
    rw [hd]
    exact fun a b hab => Real.exp_lt_exp.2 (neg_lt_neg hab)
  obtain ⟨wbar, heu, -, hlt⟩ := holmstrom_shavell_if (by norm_num)
    (g := fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
      (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2))
    (es := true) (by intro i j; fin_cases i <;> norm_num) (fun _ _ _ _ => by ring)
    (by fun_prop) (fun x y hxy => by simpa using Real.exp_lt_exp.2 (neg_lt_neg hxy))
    hsc.concaveOn (Φ := fun e => if e then 1 / 10 else 0) fun _ j => (j : ℝ)
  exact ⟨wbar, heu, hlt hsc ⟨0, 0, 1, by norm_num⟩⟩

end TIO.TheoryOfTheFirm

set_option linter.style.longLine false
#print axioms TIO.TheoryOfTheFirm.claim_1_1_a
#print axioms TIO.TheoryOfTheFirm.salesTax
#print axioms TIO.TheoryOfTheFirm.valueAddedTax
#print axioms TIO.TheoryOfTheFirm.claim_1_1_b
#print axioms TIO.TheoryOfTheFirm.costOf
#print axioms TIO.TheoryOfTheFirm.ACStrictAnti
#print axioms TIO.TheoryOfTheFirm.StrictSubadditive
#print axioms TIO.TheoryOfTheFirm.PrintedStrictSubadditive
#print axioms TIO.TheoryOfTheFirm.printed_subadditivity_impossible
#print axioms TIO.TheoryOfTheFirm.footnote_15
#print axioms TIO.TheoryOfTheFirm.footnote_16
#print axioms TIO.TheoryOfTheFirm.figure_2a
#print axioms TIO.TheoryOfTheFirm.claim_1_2_a
#print axioms TIO.TheoryOfTheFirm.tofVarCost
#print axioms TIO.TheoryOfTheFirm.claim_1_2_b
#print axioms TIO.TheoryOfTheFirm.figure_2b
#print axioms TIO.TheoryOfTheFirm.NaturalMonopoly
#print axioms TIO.TheoryOfTheFirm.NaturalDuopoly
#print axioms TIO.TheoryOfTheFirm.claim_1_2_c
#print axioms TIO.TheoryOfTheFirm.footnote_17
#print axioms TIO.TheoryOfTheFirm.StrictSubadditiveM
#print axioms TIO.TheoryOfTheFirm.claim_1_2_d
#print axioms TIO.TheoryOfTheFirm.claim_1_2_e
#print axioms TIO.TheoryOfTheFirm.divisionCosts
#print axioms TIO.TheoryOfTheFirm.firmCost
#print axioms TIO.TheoryOfTheFirm.divisionCosts_nonneg
#print axioms TIO.TheoryOfTheFirm.claim_1_2_f
#print axioms TIO.TheoryOfTheFirm.claim_1_3_a
#print axioms TIO.TheoryOfTheFirm.tiolProfit
#print axioms TIO.TheoryOfTheFirm.eq_1
#print axioms TIO.TheoryOfTheFirm.claim_1_3_b
#print axioms TIO.TheoryOfTheFirm.hazard_hasDerivAt
#print axioms TIO.TheoryOfTheFirm.footnote_25
#print axioms TIO.TheoryOfTheFirm.fn25F
#print axioms TIO.TheoryOfTheFirm.fn25f
#print axioms TIO.TheoryOfTheFirm.fn25F_hasDerivAt
#print axioms TIO.TheoryOfTheFirm.fn25f_hasDerivAt
#print axioms TIO.TheoryOfTheFirm.footnote_25_counterexample
#print axioms TIO.TheoryOfTheFirm.uniformSurvival
#print axioms TIO.TheoryOfTheFirm.footnote_26_efficient
#print axioms TIO.TheoryOfTheFirm.footnote_26_inefficient
#print axioms TIO.TheoryOfTheFirm.claim_1_3_c
#print axioms TIO.TheoryOfTheFirm.claim_1_3_d
#print axioms TIO.TheoryOfTheFirm.claim_1_3_e
#print axioms TIO.TheoryOfTheFirm.agvA
#print axioms TIO.TheoryOfTheFirm.agvB
#print axioms TIO.TheoryOfTheFirm.agvBuyer
#print axioms TIO.TheoryOfTheFirm.agvSeller
#print axioms TIO.TheoryOfTheFirm.footnote_29_buyer
#print axioms TIO.TheoryOfTheFirm.footnote_29_seller
#print axioms TIO.TheoryOfTheFirm.footnote_29_efficient
#print axioms TIO.TheoryOfTheFirm.nashPrice
#print axioms TIO.TheoryOfTheFirm.claim_1_3_f
#print axioms TIO.TheoryOfTheFirm.claim_1_3_g
#print axioms TIO.TheoryOfTheFirm.holdUp_foc
#print axioms TIO.TheoryOfTheFirm.claim_1_3_h
#print axioms TIO.TheoryOfTheFirm.claim_1_3_i
#print axioms TIO.TheoryOfTheFirm.holdUpExample
#print axioms TIO.TheoryOfTheFirm.outsidePrice
#print axioms TIO.TheoryOfTheFirm.claim_1_3_j
#print axioms TIO.TheoryOfTheFirm.claim_1_3_k
#print axioms TIO.TheoryOfTheFirm.claim_1_3_l
#print axioms TIO.TheoryOfTheFirm.claim_1_3_m
#print axioms TIO.TheoryOfTheFirm.claim_1_3_m_instance
#print axioms TIO.TheoryOfTheFirm.claim_1_3_n
#print axioms TIO.TheoryOfTheFirm.claim_1_3_o
#print axioms TIO.TheoryOfTheFirm.footnote_33
#print axioms TIO.TheoryOfTheFirm.ex1Value
#print axioms TIO.TheoryOfTheFirm.exercise_1_i
#print axioms TIO.TheoryOfTheFirm.ex1NashPayoff
#print axioms TIO.TheoryOfTheFirm.exercise_1_ii
#print axioms TIO.TheoryOfTheFirm.ex1OptionPayoff
#print axioms TIO.TheoryOfTheFirm.exercise_1_iii
#print axioms TIO.TheoryOfTheFirm.exercise_1_iii_sell
#print axioms TIO.TheoryOfTheFirm.exercise_1_iv
#print axioms TIO.TheoryOfTheFirm.claim_1_4_a
#print axioms TIO.TheoryOfTheFirm.claim_1_4_b
#print axioms TIO.TheoryOfTheFirm.ghmSurplus
#print axioms TIO.TheoryOfTheFirm.claim_1_4_c
#print axioms TIO.TheoryOfTheFirm.ghmBargainPayoff
#print axioms TIO.TheoryOfTheFirm.claim_1_4_d
#print axioms TIO.TheoryOfTheFirm.ghmSCExPost
#print axioms TIO.TheoryOfTheFirm.ghmBargainExPost
#print axioms TIO.TheoryOfTheFirm.claim_1_4_e
#print axioms TIO.TheoryOfTheFirm.ghmBCPayoff
#print axioms TIO.TheoryOfTheFirm.claim_1_4_f
#print axioms TIO.TheoryOfTheFirm.claim_1_4_g
#print axioms TIO.TheoryOfTheFirm.claim_2_1_a
#print axioms TIO.TheoryOfTheFirm.Ex1IC
#print axioms TIO.TheoryOfTheFirm.Ex1PC
#print axioms TIO.TheoryOfTheFirm.claim_2_1_b
#print axioms TIO.TheoryOfTheFirm.eq_2
#print axioms TIO.TheoryOfTheFirm.footnote_65
#print axioms TIO.TheoryOfTheFirm.footnote_66
#print axioms TIO.TheoryOfTheFirm.claim_2_1_c
#print axioms TIO.TheoryOfTheFirm.cara
#print axioms TIO.TheoryOfTheFirm.cara_sub
#print axioms TIO.TheoryOfTheFirm.cara_strictMono
#print axioms TIO.TheoryOfTheFirm.cara_neg
#print axioms TIO.TheoryOfTheFirm.caraInv
#print axioms TIO.TheoryOfTheFirm.cara_caraInv
#print axioms TIO.TheoryOfTheFirm.caraInv_cara
#print axioms TIO.TheoryOfTheFirm.claim_2_1_d
#print axioms TIO.TheoryOfTheFirm.ex1_cara_bound
#print axioms TIO.TheoryOfTheFirm.claim_2_1_e
#print axioms TIO.TheoryOfTheFirm.claim_2_1_d_instance
#print axioms TIO.TheoryOfTheFirm.claim_2_1_f
#print axioms TIO.TheoryOfTheFirm.claim_2_1_g
#print axioms TIO.TheoryOfTheFirm.claim_2_1_h
#print axioms TIO.TheoryOfTheFirm.ex2_integrable
#print axioms TIO.TheoryOfTheFirm.ex2_deriv_antitone
#print axioms TIO.TheoryOfTheFirm.ex2EU
#print axioms TIO.TheoryOfTheFirm.ex2Profit
#print axioms TIO.TheoryOfTheFirm.ex2Phi
#print axioms TIO.TheoryOfTheFirm.ex2EU_eq_phi
#print axioms TIO.TheoryOfTheFirm.claim_2_1_i
#print axioms TIO.TheoryOfTheFirm.claim_2_1_j
#print axioms TIO.TheoryOfTheFirm.ex2_shift
#print axioms TIO.TheoryOfTheFirm.ex2_lower
#print axioms TIO.TheoryOfTheFirm.eq_6
#print axioms TIO.TheoryOfTheFirm.eq_7
#print axioms TIO.TheoryOfTheFirm.claim_2_1_k
#print axioms TIO.TheoryOfTheFirm.claim_2_1_l
#print axioms TIO.TheoryOfTheFirm.ex2_instance_eq6
#print axioms TIO.TheoryOfTheFirm.claim_2_4_b
#print axioms TIO.TheoryOfTheFirm.claim_2_2_a
#print axioms TIO.TheoryOfTheFirm.footnote_78
#print axioms TIO.TheoryOfTheFirm.ex2s_pointwise
#print axioms TIO.TheoryOfTheFirm.exercise_2_i
#print axioms TIO.TheoryOfTheFirm.ex2s_four
#print axioms TIO.TheoryOfTheFirm.Ex2sBestResponse
#print axioms TIO.TheoryOfTheFirm.exercise_2_ii
#print axioms TIO.TheoryOfTheFirm.exercise_2_iii
#print axioms TIO.TheoryOfTheFirm.claim_2_2_b
#print axioms TIO.TheoryOfTheFirm.claim_2_2_c
#print axioms TIO.TheoryOfTheFirm.claim_2_2_d
#print axioms TIO.TheoryOfTheFirm.claim_2_2_e
#print axioms TIO.TheoryOfTheFirm.claim_2_2_f
#print axioms TIO.TheoryOfTheFirm.footnote_87
#print axioms TIO.TheoryOfTheFirm.claim_2_4_a
#print axioms TIO.TheoryOfTheFirm.footnote_103
#print axioms TIO.TheoryOfTheFirm.claim_3_a
#print axioms TIO.TheoryOfTheFirm.claim_3_b
#print axioms TIO.TheoryOfTheFirm.LexPrefers
#print axioms TIO.TheoryOfTheFirm.claim_3_c
#print axioms TIO.TheoryOfTheFirm.footnote_104
#print axioms TIO.TheoryOfTheFirm.eq_10
#print axioms TIO.TheoryOfTheFirm.laIntegrand
#print axioms TIO.TheoryOfTheFirm.eq_12
#print axioms TIO.TheoryOfTheFirm.claim_3_d
#print axioms TIO.TheoryOfTheFirm.eq_12'
#print axioms TIO.TheoryOfTheFirm.claim_3_f
#print axioms TIO.TheoryOfTheFirm.claim_3_e
#print axioms TIO.TheoryOfTheFirm.footnote_105
#print axioms TIO.TheoryOfTheFirm.eq_14
#print axioms TIO.TheoryOfTheFirm.eq_13
#print axioms TIO.TheoryOfTheFirm.claim_3_g
#print axioms TIO.TheoryOfTheFirm.review_exercise_1_ii
#print axioms TIO.TheoryOfTheFirm.review_exercise_1_iii
#print axioms TIO.TheoryOfTheFirm.review_exercise_2_i
#print axioms TIO.TheoryOfTheFirm.review_exercise_2_ii
#print axioms TIO.TheoryOfTheFirm.review_exercise_2_iii
#print axioms TIO.TheoryOfTheFirm.review_exercise_2_iv
#print axioms TIO.TheoryOfTheFirm.review_exercise_2_v
#print axioms TIO.TheoryOfTheFirm.ex1u
#print axioms TIO.TheoryOfTheFirm.ex1u_of_nonneg
#print axioms TIO.TheoryOfTheFirm.ex1u_of_nonpos
#print axioms TIO.TheoryOfTheFirm.ex1u_le
#print axioms TIO.TheoryOfTheFirm.ex1u_sub_ge
#print axioms TIO.TheoryOfTheFirm.ex1u_strictMono
#print axioms TIO.TheoryOfTheFirm.ex1u_concave
#print axioms TIO.TheoryOfTheFirm.ex1u_hasDerivAt
#print axioms TIO.TheoryOfTheFirm.ex1u_book_hypotheses
#print axioms TIO.TheoryOfTheFirm.ex1u_key
#print axioms TIO.TheoryOfTheFirm.ex1u_cost_bound
#print axioms TIO.TheoryOfTheFirm.claim_2_1_d_false
#print axioms TIO.TheoryOfTheFirm.claim_2_1_d_false_ic
#print axioms TIO.TheoryOfTheFirm.claim_2_1_d_ic
#print axioms TIO.TheoryOfTheFirm.claim_2_1_d_ic_instance
#print axioms TIO.TheoryOfTheFirm.ghProb
#print axioms TIO.TheoryOfTheFirm.ghProfit
#print axioms TIO.TheoryOfTheFirm.ghEU
#print axioms TIO.TheoryOfTheFirm.GHFeasible
#print axioms TIO.TheoryOfTheFirm.ghValue
#print axioms TIO.TheoryOfTheFirm.ghW
#print axioms TIO.TheoryOfTheFirm.ghStep
#print axioms TIO.TheoryOfTheFirm.ghStep_adm
#print axioms TIO.TheoryOfTheFirm.ghStep_pts
#print axioms TIO.TheoryOfTheFirm.gh_EU_bridge
#print axioms TIO.TheoryOfTheFirm.gh_EW_bridge
#print axioms TIO.TheoryOfTheFirm.ghStep_ghW
#print axioms TIO.TheoryOfTheFirm.gh_costMin
#print axioms TIO.TheoryOfTheFirm.claim_3_h
#print axioms TIO.TheoryOfTheFirm.msSupplierProfit
#print axioms TIO.TheoryOfTheFirm.msBuyerProfit
#print axioms TIO.TheoryOfTheFirm.MSIncentive
#print axioms TIO.TheoryOfTheFirm.MSParticipation
#print axioms TIO.TheoryOfTheFirm.MSEfficient
#print axioms TIO.TheoryOfTheFirm.msY
#print axioms TIO.TheoryOfTheFirm.msT
#print axioms TIO.TheoryOfTheFirm.ms_linU_seller
#print axioms TIO.TheoryOfTheFirm.ms_linU_buyer
#print axioms TIO.TheoryOfTheFirm.ms_seller_integral
#print axioms TIO.TheoryOfTheFirm.ms_buyer_integral
#print axioms TIO.TheoryOfTheFirm.ms_bridge
#print axioms TIO.TheoryOfTheFirm.ms_bridge_eff
#print axioms TIO.TheoryOfTheFirm.msQB
#print axioms TIO.TheoryOfTheFirm.msQS
#print axioms TIO.TheoryOfTheFirm.footnote_28_envelope
#print axioms TIO.TheoryOfTheFirm.footnote_28
#print axioms TIO.TheoryOfTheFirm.myerson_satterthwaite
#print axioms TIO.TheoryOfTheFirm.footnote_28_densities
#print axioms TIO.TheoryOfTheFirm.footnote_28_instance
#print axioms TIO.TheoryOfTheFirm.footnote_28_needs_gains
#print axioms TIO.TheoryOfTheFirm.rog_cheb
#print axioms TIO.TheoryOfTheFirm.rogerson_foa
#print axioms TIO.TheoryOfTheFirm.claim_3_i
#print axioms TIO.TheoryOfTheFirm.rogP
#print axioms TIO.TheoryOfTheFirm.rogDP
#print axioms TIO.TheoryOfTheFirm.rogW
#print axioms TIO.TheoryOfTheFirm.rogerson_instance
#print axioms TIO.TheoryOfTheFirm.sigEU
#print axioms TIO.TheoryOfTheFirm.sigCost
#print axioms TIO.TheoryOfTheFirm.SigFeasible
#print axioms TIO.TheoryOfTheFirm.SigUninformative
#print axioms TIO.TheoryOfTheFirm.holmstrom_shavell_if
#print axioms TIO.TheoryOfTheFirm.holmstrom_shavell_if_optimal
#print axioms TIO.TheoryOfTheFirm.sigBump
#print axioms TIO.TheoryOfTheFirm.sig_sum_bump
#print axioms TIO.TheoryOfTheFirm.sig_eventually_gt
#print axioms TIO.TheoryOfTheFirm.sig_hasDerivAt
#print axioms TIO.TheoryOfTheFirm.holmstrom_shavell_only_if
#print axioms TIO.TheoryOfTheFirm.holmstrom_shavell_only_if_optimal
#print axioms TIO.TheoryOfTheFirm.claim_2_2_remark_if
#print axioms TIO.TheoryOfTheFirm.claim_2_2_remark_informative
#print axioms TIO.TheoryOfTheFirm.claim_2_2_remark_only_if
#print axioms TIO.TheoryOfTheFirm.sigCex
#print axioms TIO.TheoryOfTheFirm.claim_2_2_remark_counterexample
#print axioms TIO.TheoryOfTheFirm.sig_negexp_hasDerivAt
#print axioms TIO.TheoryOfTheFirm.sigInf
#print axioms TIO.TheoryOfTheFirm.holmstrom_shavell_instance
#print axioms TIO.TheoryOfTheFirm.holmstrom_shavell_if_instance
