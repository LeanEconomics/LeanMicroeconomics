/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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
