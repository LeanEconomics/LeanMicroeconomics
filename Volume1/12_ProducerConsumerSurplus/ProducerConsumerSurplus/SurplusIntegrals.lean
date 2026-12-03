/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.CountableExceptions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Signed surplus changes and aggregation

Kreps I, Definition 12.5, equation (12.2), and the aggregation discussions on pp. 295
and 304. Producer surplus integrates from old to new price; consumer surplus reverses
the limits. Countably many multivalued prices do not affect either integral.

The final theorem isolates the countable-exception form of the fundamental theorem of
calculus needed for Corollary 12.4 and Proposition 12.10(d). Its analytic hypotheses
are explicit; `HicksianIntegrals` and `ProducerEnvelope` supply the economic applications.
-/

namespace Kreps.ProducerConsumerSurplus

open MeasureTheory
open scoped Interval

/-- **Definition 12.5:** producer surplus change, with old and new prices in that order. -/
noncomputable def ProducerSurplusChange (supply : ℝ → ℝ) (oldPrice newPrice : ℝ) : ℝ :=
  ∫ t in oldPrice..newPrice, supply t

/-- **Equation (12.2):** consumer surplus change at fixed income. -/
noncomputable def ConsumerSurplusChange (demand : ℝ → ℝ) (oldPrice newPrice : ℝ) : ℝ :=
  ∫ t in newPrice..oldPrice, demand t

/-- Reversing a price change reverses producer surplus. -/
theorem producerSurplusChange_reverse (s : ℝ → ℝ) (a b : ℝ) :
    ProducerSurplusChange s b a = -ProducerSurplusChange s a b :=
  intervalIntegral.integral_symm a b

/-- Reversing a price change reverses consumer surplus. -/
theorem consumerSurplusChange_reverse (d : ℝ → ℝ) (a b : ℝ) :
    ConsumerSurplusChange d b a = -ConsumerSurplusChange d a b :=
  intervalIntegral.integral_symm b a

/-- Producer surplus aggregates over any finite set of firms (p. 295). -/
theorem producerSurplusChange_sum {F : Type*} [Fintype F] (s : F → ℝ → ℝ) (a b : ℝ)
    (hi : ∀ f, IntervalIntegrable (s f) volume a b) :
    ProducerSurplusChange (fun t => ∑ f, s f t) a b =
      ∑ f, ProducerSurplusChange (s f) a b := by
  exact intervalIntegral.integral_finsetSum (fun f _ => hi f)

/-- Consumer surplus aggregates over any finite set of consumers (p. 304). -/
theorem consumerSurplusChange_sum {H : Type*} [Fintype H] (d : H → ℝ → ℝ) (a b : ℝ)
    (hi : ∀ h, IntervalIntegrable (d h) volume b a) :
    ConsumerSurplusChange (fun t => ∑ h, d h t) a b =
      ∑ h, ConsumerSurplusChange (d h) a b := by
  exact intervalIntegral.integral_finsetSum (fun h _ => hi h)

/-- Values at countably many exceptional prices may be arbitrary, even outside the
correspondence, without changing the integral (Kreps I, pp. 294–295 and 298). -/
theorem integral_congr_off_countable {E : Set ℝ} (hc : E.Countable)
    (f g : ℝ → ℝ) (a b : ℝ)
    (heq : ∀ t ∈ Set.uIoc a b, t ∉ E → f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hc.ae_notMem volume] with t ht
  exact fun hi => heq t hi ht

/-- Choices at countably many multivalued prices cannot change the integral. -/
theorem integral_selections_eq (S : ℝ → Set ℝ)
    (hc : {t | ∃ x ∈ S t, ∃ y ∈ S t, x < y}.Countable)
    (f g : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ t ∈ Set.uIoc a b, f t ∈ S t)
    (hg : ∀ t ∈ Set.uIoc a b, g t ∈ S t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hc.ae_notMem volume] with t ht
  intro ht'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ht ⟨f t, hf t ht', g t, hg t ht', hlt⟩
  · exact ht ⟨g t, hg t ht', f t, hf t ht', hgt⟩

/-- Every selection of firm supply gives the same producer surplus. -/
theorem producerSurplusChange_selection_independent {k : ℕ}
    (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) (i : Fin k) (s r : ℝ → ℝ) (a b : ℝ)
    (hs : ∀ t ∈ Set.uIoc a b, s t ∈ OutputSupply Y p i t)
    (hr : ∀ t ∈ Set.uIoc a b, r t ∈ OutputSupply Y p i t) :
    ProducerSurplusChange s a b = ProducerSurplusChange r a b :=
  integral_selections_eq _ (supply_countable_exceptions Y p i) s r a b hs hr

/-- Every selection of Hicksian quantities gives the same compensated-demand integral. -/
theorem hicksian_integral_selection_independent {k : ℕ}
    (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin k) (v : ℝ)
    (h g : ℝ → ℝ) (a b : ℝ)
    (hh : ∀ t ∈ Set.uIoc a b, h t ∈ HicksianGood u p i v t)
    (hg : ∀ t ∈ Set.uIoc a b, g t ∈ HicksianGood u p i v t) :
    (∫ t in a..b, h t) = ∫ t in a..b, g t :=
  integral_selections_eq _ (proposition_12_10b u p i v) h g a b hh hg

/-- The analytic FTC step permits countably many exceptional prices, as in pp. 293 and 298.
This is a supporting lemma, not a primitive-assumption proof of either economic result. -/
theorem surplus_integral_of_countable_exceptions (value quantity : ℝ → ℝ) (a b : ℝ)
    {E : Set ℝ} (hc : E.Countable) (hv : ContinuousOn value (Set.uIcc a b))
    (hd : ∀ t ∈ Set.Ioo (min a b) (max a b) \ E, HasDerivAt value (quantity t) t)
    (hi : IntervalIntegrable quantity volume a b) :
    (∫ t in a..b, quantity t) = value b - value a :=
  integral_eq_of_hasDerivAt_off_countable value quantity hc hv hd hi

end Kreps.ProducerConsumerSurplus
