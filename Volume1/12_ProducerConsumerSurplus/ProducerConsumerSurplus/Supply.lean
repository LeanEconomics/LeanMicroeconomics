/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.ClassicalDemand.WelfareBasic

/-!
# Supply when a single price varies

Kreps I, Proposition 12.2 and the discussion on pp. 290–292. Supply includes every
profit-maximizing netput vector. The monotonicity statement compares every selection
at the two prices and therefore applies to multivalued supply.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Profit-maximizing netput vectors at prices `p`, as in Chapter 9. -/
def ProfitSupply (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ Y ∧ ∀ w ∈ Y, p ⬝ᵥ w ≤ p ⬝ᵥ z}

/-- Hold every price except that of good `i` fixed. -/
def PriceLine (p : Fin k → ℝ) (i : Fin k) (t : ℝ) : Fin k → ℝ := Function.update p i t

/-- The change in revenue along a price line depends only on the chosen good. -/
theorem priceLine_dot_sub (p : Fin k → ℝ) (i : Fin k) (s t : ℝ) (z : Fin k → ℝ) :
    PriceLine p i s ⬝ᵥ z - PriceLine p i t ⬝ᵥ z = (s - t) * z i := by
  have h : PriceLine p i s - PriceLine p i t = Pi.single i (s - t) := by
    ext j
    by_cases hj : j = i <;> simp [PriceLine, hj]
  rw [← sub_dotProduct, h, single_dotProduct]

/-- **Proposition 12.2, individual firm:** every higher-price supply is weakly larger. -/
theorem proposition_12_2_firm {Y : Set (Fin k → ℝ)} (p : Fin k → ℝ) (i : Fin k)
    {a b : ℝ} (hab : a < b) {z w : Fin k → ℝ}
    (hz : z ∈ ProfitSupply Y (PriceLine p i a))
    (hw : w ∈ ProfitSupply Y (PriceLine p i b)) : z i ≤ w i := by
  have h₁ := hz.2 w hw.1
  have h₂ := hw.2 z hz.1
  have hz' := priceLine_dot_sub p i b a z
  have hw' := priceLine_dot_sub p i b a w
  nlinarith

/-- **Proposition 12.2, industry:** summing all firms preserves the strong supply ordering. -/
theorem proposition_12_2_industry {F : Type*} [Fintype F]
    (Y : F → Set (Fin k → ℝ)) (p : Fin k → ℝ) (i : Fin k) {a b : ℝ} (hab : a < b)
    {z w : F → (Fin k → ℝ)} (hz : ∀ f, z f ∈ ProfitSupply (Y f) (PriceLine p i a))
    (hw : ∀ f, w f ∈ ProfitSupply (Y f) (PriceLine p i b)) :
    ∑ f, z f i ≤ ∑ f, w f i :=
  Finset.sum_le_sum fun f _ => proposition_12_2_firm p i hab (hz f) (hw f)

/-- If two endpoint prices share an output, every intermediate-price output equals it
(Kreps I, p. 292). -/
theorem intermediate_supply_eq {Y : Set (Fin k → ℝ)} (p : Fin k → ℝ) (i : Fin k)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) {x y z : Fin k → ℝ}
    (hx : x ∈ ProfitSupply Y (PriceLine p i a))
    (hy : y ∈ ProfitSupply Y (PriceLine p i b))
    (hz : z ∈ ProfitSupply Y (PriceLine p i c)) (heq : x i = z i) : y i = x i := by
  have hxy := proposition_12_2_firm p i hab hx hy
  have hyz := proposition_12_2_firm p i hbc hy hz
  exact le_antisymm (heq ▸ hyz) hxy

/-- **Proposition 12.10(a):** every higher-price Hicksian demand is weakly smaller. -/
theorem proposition_12_10a (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin k)
    (v : ℝ) {a b : ℝ} (hab : a < b) {x y : Fin k → ℝ}
    (hx : x ∈ hicksianDemand u (PriceLine p i a) v)
    (hy : y ∈ hicksianDemand u (PriceLine p i b) v) : y i ≤ x i := by
  have h₁ := hx.2 y hy.1
  have h₂ := hy.2 x hx.1
  have hx' := priceLine_dot_sub p i b a x
  have hy' := priceLine_dot_sub p i b a y
  nlinarith

end Kreps.ProducerConsumerSurplus
