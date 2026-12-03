/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.QuantityContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The scalar Slutsky comparison and global inferiority

Kreps I, pp. 301–303. Only the selected good's Hicksian quantity is locally unique.
The Marshallian quantity is a differentiable local selection. The chain argument is
adapted from Chapter 11, `LocalDemand.slutsky_equation_local`, at commit `1ebcd70`;
the scalar envelope here removes its unnecessary full-bundle uniqueness assumptions.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- At zero income the only demanded quantity of any good is zero. -/
theorem marshallianGood_zero (u : (Fin k → ℝ) → ℝ) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : MarshallianGood u i p 0 = {0} := by
  have hz : (0 : Fin k → ℝ) ∈ walrasianDemand u p 0 := by
    refine ⟨zero_mem_budgetSet p le_rfl, ?_⟩
    intro x hx
    have hx0 : x = 0 := by
      exact Set.mem_singleton_iff.mp ((budgetSet_zero_wealth hp) ▸ hx)
    simp [hx0]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      exact Set.mem_singleton_iff.mp ((budgetSet_zero_wealth hp) ▸ hx.1)
    simp [hx0]
  · intro hq
    exact ⟨0, hz, by simpa using hq.symm⟩

/-- The matching Hicksian quantity at the zero bundle's utility is also zero. -/
theorem hicksianQuantity_zero {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (i : Fin k)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) : HicksianQuantity u i p (u 0) = {0} := by
  have h := marshallianGood_eq_hicksianQuantity hu hl i hp (y := 0) le_rfl
  rw [exp_indirectUtility_zero_wealth u hp] at h
  rw [← h, marshallianGood_zero u i hp]

/-- **Observation, p. 301:** globally inferior demand can only be zero demand.
This correspondence version does not need differentiability or bundle uniqueness. -/
theorem globally_inferior_zero {u : (Fin k → ℝ) → ℝ} (i : Fin k)
    {P : Set (Fin k → ℝ)} (hI : InferiorGoodOn u i P (fun _ => Set.Ici 0))
    {p : Fin k → ℝ} (hpP : p ∈ P) (hp : StrictlyPositive p)
    {y q : ℝ} (hy : 0 ≤ y) (hq : q ∈ MarshallianGood u i p y) : q = 0 := by
  have hn : 0 ≤ q := by obtain ⟨x, hx, rfl⟩ := hq; exact hx.1.1 i
  rcases hy.eq_or_lt with rfl | hy
  · simpa [marshallianGood_zero u i hp] using hq
  · have hz : (0 : ℝ) ∈ MarshallianGood u i p 0 := by
      rw [marshallianGood_zero u i hp]; rfl
    exact le_antisymm (hI p hpP 0 (by simp)
      y (by simpa using hy.le) hy 0 hz q hq) hn

/-- The selected quantity is nonnegative, because it comes from an actual feasible bundle. -/
theorem marshallianGood_nonneg {u : (Fin k → ℝ) → ℝ} {i : Fin k}
    {p : Fin k → ℝ} {y q : ℝ} (hq : q ∈ MarshallianGood u i p y) : 0 ≤ q := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact hx.1.1 i

/-- **Slutsky equation, pp. 302–303:** the derivative of compensated demand is the
own-price derivative plus demanded quantity times the income derivative. All uniqueness
assumptions concern this good alone; no convexity of preferences is required. -/
theorem projected_slutsky {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hd : ∀ᶠ z in 𝓝 (t, y), d z ∈ MarshallianGood u i (PriceLine p i z.1) z.2)
    (hh : ∀ᶠ s in 𝓝 t,
      HicksianGood u p i (indirectUtility u (PriceLine p i t) y) s = {h s})
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt d D (t, y)) :
    HasDerivAt h (D (1, 0) + d (t, y) * D (0, 1)) t := by
  have hr := representsOn_utilityPref (nonnegOrthant k) u
  have hp0 := priceLine_positive hp i ht
  set v := indirectUtility u (PriceLine p i t) y with hv
  have hd0 := hd.self_of_nhds
  have hmatch : d (t, y) = h t := by
    have hm := marshallianGood_eq_hicksianQuantity hu hl i hp0 hy.le
    change MarshallianGood u i (PriceLine p i t) y = HicksianGood u p i v t at hm
    rw [hm, hh.self_of_nhds] at hd0
    exact hd0
  have hv0 : u 0 < v := relations_indirectUtility_gt_zero hr hu hl hp0 hy
  obtain ⟨x, hx, _⟩ := hd0
  have hne : ∃ z ∈ nonnegOrthant k, v ≤ u z :=
    ⟨x, hx.1.1, (indirectUtility_eq_of_mem hx).le⟩
  have he := proposition_12_10c hu hp i v ht hh.self_of_nhds
  have heq : expenditure u (PriceLine p i t) v = y :=
    equation_3_E_1_left hr hu hl hp0 hy.le
  have hpair := (hasDerivAt_id t).prodMk he
  have hd' : HasFDerivAt d D (t, expenditure u (PriceLine p i t) v) := by
    rw [heq]; exact hD
  have hc := hd'.comp_hasDerivAt t hpair
  have hnear : (fun s => d (s, expenditure u (PriceLine p i s) v)) =ᶠ[𝓝 t] h := by
    have htend : Tendsto (fun s => (s, expenditure u (PriceLine p i s) v))
        (𝓝 t) (𝓝 (t, y)) := by rw [← heq]; exact hpair.continuousAt.tendsto
    filter_upwards [htend.eventually hd, hh, Ioi_mem_nhds ht] with s hds hhs hs
    have hm := equation_3_E_4_left hr hu hl (priceLine_positive hp i hs) hv0 hne
    change d (s, expenditure u (PriceLine p i s) v) ∈
      (fun z => z i) '' walrasianDemand u (PriceLine p i s)
        (expenditure u (PriceLine p i s) v) at hds
    rw [← hm] at hds
    change d (s, expenditure u (PriceLine p i s) v) ∈ HicksianGood u p i v s at hds
    rw [hhs] at hds
    exact hds
  have hsplit : ((1 : ℝ), h t) = (1, 0) + d (t, y) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [hmatch]
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hc
  exact hc.congr_of_eventuallyEq hnear.symm

/-- A local monotone income slice gives a nonnegative income partial derivative. -/
theorem income_partial_nonneg {d : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    {t y : ℝ} (hD : HasFDerivAt d D (t, y))
    {S : Set ℝ} (hS : S ∈ 𝓝 y) (hmono : MonotoneOn (fun w => d (t, w)) S) :
    0 ≤ D (0, 1) := by
  have hp := (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have hd := hD.comp_hasDerivAt y hp
  have hn := hmono.derivWithin_nonneg (x := y)
  rw [derivWithin_of_mem_nhds hS] at hn
  have he : deriv (fun w => d (t, w)) y = D (0, 1) := hd.deriv
  rwa [he] at hn

/-- Locally unique Hicksian quantity has a nonpositive own-price derivative whenever
that derivative exists; differentiability is not assumed to establish antitonicity. -/
theorem hicksian_quantity_deriv_nonpos (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (i : Fin k) (v : ℝ) {t : ℝ} {h : ℝ → ℝ}
    (hh : ∀ᶠ s in 𝓝 t, HicksianGood u p i v s = {h s}) : deriv h t ≤ 0 := by
  let S := {s | HicksianGood u p i v s = {h s}}
  have hS : S ∈ 𝓝 t := hh
  have ha : AntitoneOn h S := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · have hma : h a ∈ HicksianGood u p i v a := by rw [ha]; rfl
      have hmb : h b ∈ HicksianGood u p i v b := by rw [hb]; rfl
      obtain ⟨x, hx, hxa⟩ := hma
      obtain ⟨z, hz, hzb⟩ := hmb
      rw [← hxa, ← hzb]
      exact proposition_12_10a u p i v hab hx hz
  have hd := ha.derivWithin_nonpos (x := t)
  rwa [derivWithin_of_mem_nhds hS] at hd

/-- **Slope comparison, pp. 302–303:** for a normal good the Marshallian own-price
slope is at most the Hicksian own-price slope. The normality assumption is local in income. -/
theorem normal_good_slope_comparison {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k)
    {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hd : ∀ᶠ z in 𝓝 (t, y), d z ∈ MarshallianGood u i (PriceLine p i z.1) z.2)
    (hh : ∀ᶠ s in 𝓝 t,
      HicksianGood u p i (indirectUtility u (PriceLine p i t) y) s = {h s})
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt d D (t, y))
    {S : Set ℝ} (hS : S ∈ 𝓝 y) (hn : MonotoneOn (fun w => d (t, w)) S) :
    D (1, 0) ≤ deriv h t ∧ deriv h t ≤ 0 := by
  refine ⟨?_, hicksian_quantity_deriv_nonpos u p i _ hh⟩
  rw [(projected_slutsky hu hl hp i ht hy hd hh hD).deriv]
  exact le_add_of_nonneg_right
    (mul_nonneg (marshallianGood_nonneg hd.self_of_nhds) (income_partial_nonneg hD hS hn))

end Kreps.ProducerConsumerSurplus
