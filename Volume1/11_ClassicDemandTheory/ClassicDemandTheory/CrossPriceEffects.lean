/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Slutsky

/-!
# Hicksian and Marshallian substitutes and complements

Kreps I, §11.6, pp. 283–284. Definitions use the derivatives of the actual
demand functions. Locally unique Hicksian demand has symmetric cross effects,
including their magnitudes. The primitive-demand Slutsky equation then identifies
the income effect responsible for differences between the uncompensated cross
effects, and gives exact sign thresholds.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A positive cross-price derivative of Hicksian demand defines compensated substitutes. -/
def HicksianSubstitutes {k : ℕ} (h : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) (i j : Fin k) : Prop := 0 < jacobian (fderiv ℝ h p) i j

/-- A negative cross-price derivative of Hicksian demand defines compensated complements. -/
def HicksianComplements {k : ℕ} (h : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) (i j : Fin k) : Prop := jacobian (fderiv ℝ h p) i j < 0

/-- A positive uncompensated cross-price derivative defines gross substitutes. -/
def MarshallianSubstitutes {k : ℕ} (d : DemandFunction k)
    (p : Fin k → ℝ) (y : ℝ) (i j : Fin k) : Prop :=
  0 < priceEffect (fderiv ℝ (Function.uncurry d) (p, y)) i j

/-- A negative uncompensated cross-price derivative defines gross complements. -/
def MarshallianComplements {k : ℕ} (d : DemandFunction k)
    (p : Fin k → ℝ) (y : ℝ) (i j : Fin k) : Prop :=
  priceEffect (fderiv ℝ (Function.uncurry d) (p, y)) i j < 0

/-- Actual Hicksian cross derivatives agree in magnitude, and both compensated sign relations
are symmetric. -/
theorem hicksian_cross_symmetry {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {v : ℝ} {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q v = {h q})
    (hD : DifferentiableAt ℝ h p) (i j : Fin k) :
    jacobian (fderiv ℝ h p) i j = jacobian (fderiv ℝ h p) j i ∧
      (HicksianSubstitutes h p i j ↔ HicksianSubstitutes h p j i) ∧
      (HicksianComplements h p i j ↔ HicksianComplements h p j i) := by
  have he := hicksian_derivative_symmetric hu hp hh hD.hasFDerivAt i j
  exact ⟨he, by unfold HicksianSubstitutes; rw [he],
    by unfold HicksianComplements; rw [he]⟩

/-- The difference between actual uncompensated cross effects is exactly their difference in
income effects. -/
theorem cross_price_income_decomposition {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, y),
      walrasianDemand u q.1 q.2 = {d q.1 q.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    (hD : DifferentiableAt ℝ (Function.uncurry d) (p, y)) (i j : Fin k) :
    let D := fderiv ℝ (Function.uncurry d) (p, y)
    let H := jacobian (fderiv ℝ h p)
    priceEffect D i j = H i j - wealthEffect D i * d p y j ∧
      priceEffect D i j - priceEffect D j i =
        wealthEffect D j * d p y i - wealthEffect D i * d p y j := by
  dsimp only
  have he := (slutsky_equation_local hu hl hpy hd hh hD.hasFDerivAt).fderiv
  have hm := congrArg jacobian he
  rw [jacobian_slutsky_comp] at hm
  have hs := (proposition_11_12 hu hl hpy hd hh hD.hasFDerivAt).2 i j
  rw [hm]
  simp only [slutskyMatrix, Matrix.of_apply] at hs ⊢
  constructor <;> linarith

/-- Gross substitution or complementarity depends on the compensated cross effect relative to
the income effect. -/
theorem cross_price_sign_threshold {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, y),
      walrasianDemand u q.1 q.2 = {d q.1 q.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    (hD : DifferentiableAt ℝ (Function.uncurry d) (p, y)) (i j : Fin k) :
    let income := wealthEffect (fderiv ℝ (Function.uncurry d) (p, y)) i * d p y j
    (MarshallianSubstitutes d p y i j ↔ income < jacobian (fderiv ℝ h p) i j) ∧
      (MarshallianComplements d p y i j ↔ jacobian (fderiv ℝ h p) i j < income) := by
  dsimp only
  unfold MarshallianSubstitutes MarshallianComplements
  rw [(cross_price_income_decomposition hu hl hpy hd hh hD i j).1]
  exact ⟨sub_pos, sub_neg⟩

end Kreps.ClassicDemandTheory
