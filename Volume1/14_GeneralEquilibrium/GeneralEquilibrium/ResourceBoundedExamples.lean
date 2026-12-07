/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ResourceBoundedExistence
import GeneralEquilibrium.CorrespondenceCounterexample

/-!
# The closed-consumption qualification in Proposition 14.10

Kreps I, pp. 345–346. Two consumers on the strict positive orthant value different goods
and each own `(1,1)`. These convex open consumption sets satisfy the literal assumptions,
but there is no equilibrium. A one-good closed-orthant economy supplies an explicit witness
to the corrected primitive theorem. The resource-condition examples use the same coordinates.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- Commodity bundles with every coordinate strictly positive. -/
def strictPositiveBundles (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 < x i}

/-- The strict orthant is open. -/
theorem strictPositiveBundles_open (k : ℕ) : IsOpen (strictPositiveBundles k) := by
  have heq : strictPositiveBundles k = ⋂ i, {x : Fin k → ℝ | 0 < x i} := by
    ext x
    simp [strictPositiveBundles]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The strict orthant is convex despite not being closed. -/
theorem strictPositiveBundles_convex (k : ℕ) : Convex ℝ (strictPositiveBundles k) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  rcases lt_or_eq_of_le ha with ha | hzero
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i).le)
  · have hb1 : b = 1 := by linarith
    simp only [← hzero, hb1, zero_mul, one_mul, zero_add]
    exact hy i

/-- Two consumers each value their own indexed good and must consume both goods positively. -/
def strictExchangeEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => strictPositiveBundles 2
  utility := fun h x => x h
  endowment := fun _ _ => 1
  endowment_mem := fun _ _ => zero_lt_one
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Each consumer's preferred good is strictly desirable on the actual open domain. -/
theorem strictExchange_desirable (h : Fin 2) :
    StrictlyDesirableGood (strictExchangeEconomy.consumption h)
      (strictExchangeEconomy.utility h) h := by
  intro x hx t ht
  constructor
  · intro j
    change 0 < x j + t * (Pi.single h (1 : ℝ) : Fin 2 → ℝ) j
    exact add_pos_of_pos_of_nonneg (hx j)
      (mul_nonneg ht.le (by by_cases hj : j = h <;> simp [hj]))
  · change x h < x h + t * (Pi.single h (1 : ℝ) : Fin 2 → ℝ) h
    simpa using ht

/-- Every literal primitive assumption of 14.10 holds in the open-domain example.
Closedness of consumption sets, needed by the proof but not printed, is deliberately absent. -/
theorem strictExchange_literal_assumptions :
    (∀ h, Convex ℝ (strictExchangeEconomy.consumption h) ∧
      strictExchangeEconomy.consumption h ⊆ Set.Ici 0 ∧
      strictExchangeEconomy.endowment h ∈ interior (strictExchangeEconomy.consumption h) ∧
      ContinuousOn (strictExchangeEconomy.utility h) (strictExchangeEconomy.consumption h) ∧
      QuasiconcaveOn ℝ (strictExchangeEconomy.consumption h) (strictExchangeEconomy.utility h) ∧
      SemiStrictImprovement (strictExchangeEconomy.consumption h)
        (strictExchangeEconomy.utility h)) ∧
    (∀ f, IsClosed (strictExchangeEconomy.production f) ∧
      Convex ℝ (strictExchangeEconomy.production f) ∧ 0 ∈ strictExchangeEconomy.production f) ∧
    (∃ B : ℝ, ∀ z : Empty → Fin 2 → ℝ,
      (∀ f, z f ∈ strictExchangeEconomy.production f) →
      (∀ i, 0 ≤ (∑ h, strictExchangeEconomy.endowment h i) + ∑ f, z f i) →
      ∀ f, euclideanBundleNorm (z f) ≤ B) := by
  refine ⟨?_, (fun f => nomatch f), pureExchange_resource_bound strictExchangeEconomy⟩
  intro h
  refine ⟨strictPositiveBundles_convex 2, (fun x hx i => (hx i).le), ?_,
    (continuous_apply h).continuousOn, ?_, ?_⟩
  · change (fun _ : Fin 2 => (1 : ℝ)) ∈ interior (strictPositiveBundles 2)
    rw [(strictPositiveBundles_open 2).interior_eq]
    exact strictExchangeEconomy.endowment_mem h
  · change QuasiconcaveOn ℝ (strictPositiveBundles 2) (fun x => x h)
    simpa only [single_dotProduct, one_mul] using
      dotProduct_quasiconcave (strictPositiveBundles_convex 2)
        (Pi.single h (1 : ℝ) : Fin 2 → ℝ)
  · change SemiStrictImprovement (strictPositiveBundles 2) (fun x => x h)
    simpa only [single_dotProduct, one_mul] using
      linearPayoff_semistrict (strictPositiveBundles 2) (Pi.single h (1 : ℝ) : Fin 2 → ℝ)

/-- The literal Proposition 14.10 is false without closed consumption sets: every
strictly positive bundle admits an affordable strict improvement for one of these consumers. -/
theorem proposition_14_10_open_consumption_counterexample :
    ¬ ∃ p x z, WalrasianEquilibrium strictExchangeEconomy p x z := by
  rintro ⟨p, x, z, hW⟩
  have hp : ∀ i, 0 < p i := fun i => proposition_14_5_part1 hW (strictExchange_desirable i)
  let c := x 0
  have hc : ∀ i, 0 < c i := hW.consumption_mem 0
  let d : ℝ := p 1 * c 1 / (2 * p 0)
  have hd : 0 < d := div_pos (mul_pos (hp 1) (hc 1)) (mul_pos (by norm_num) (hp 0))
  let y : Fin 2 → ℝ := ![c 0 + d, c 1 / 2]
  have hy : y ∈ strictExchangeEconomy.consumption 0 := by
    intro i
    fin_cases i
    · change 0 < c 0 + d
      exact add_pos (hc 0) hd
    · change 0 < c 1 / 2
      exact div_pos (hc 1) (by norm_num)
  have hcost : p ⬝ᵥ y = p ⬝ᵥ c := by
    simp only [dotProduct, Fin.sum_univ_two, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    dsimp [d]
    field_simp [(hp 0).ne']
    ring
  have hbudget : p ⬝ᵥ y ≤ wealth strictExchangeEconomy p z 0 := by
    rw [hcost]
    exact hW.budget 0
  have hopt := hW.consumer_optimal 0 y hy hbudget
  change c 0 + d ≤ c 0 at hopt
  linarith

/-- The one-good closed-orthant economy satisfies every corrected primitive hypothesis. -/
theorem oneGood_resourceBoundedHyp : ResourceBoundedEconomyHyp (oneGoodEconomy 1 zero_le_one) := by
  constructor
  · intro h; exact isClosed_Ici
  · intro h; exact convex_Ici 0
  · intro h; exact Set.Subset.rfl
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    have hpos : (fun _ : Fin 1 => (1 : ℝ)) ∈ strictPositiveBundles 1 := fun _ => zero_lt_one
    exact Filter.mem_of_superset ((strictPositiveBundles_open 1).mem_nhds hpos)
      (fun x hx i => (hx i).le)
  · intro h; exact (continuous_apply 0).continuousOn
  · intro h
    change QuasiconcaveOn ℝ (Set.Ici (0 : Fin 1 → ℝ)) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      dotProduct_quasiconcave (convex_Ici (0 : Fin 1 → ℝ)) (fun _ => 1)
  · intro h
    change SemiStrictImprovement (Set.Ici (0 : Fin 1 → ℝ)) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      linearPayoff_semistrict (Set.Ici (0 : Fin 1 → ℝ)) (fun _ => 1)
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · exact pureExchange_resource_bound _

/-- Applying the corrected theorem to its explicit primitive witness produces equilibrium. -/
theorem oneGood_resourceBounded_equilibrium :
    ∃ p ∈ priceSimplex 1, ∃ x z, WalrasianEquilibrium (oneGoodEconomy 1 zero_le_one) p x z :=
  proposition_14_10_closed_consumption oneGood_resourceBoundedHyp (by norm_num)

end Kreps.GeneralEquilibrium
