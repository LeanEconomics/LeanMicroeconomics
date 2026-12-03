/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.BoundedBudgetContinuity

/-!
# Corrected continuity of the equilibrium correspondence

Kreps I, Proposition 14.14 and Problem 14.11, pp. 354, 357. Closed consumption and
production sets, continuous utility and strict budget feasibility at the limit give
the asserted sequential limit result. On the nonnegative orthant, positive limiting
wealth supplies strict feasibility. Normalization alone does not ensure this condition.

The companion-sequence proof generalizes this chapter's `linearBudget_companion` to
independently varying price and wealth sequences; the economic application allows
endowments and equilibrium production profits to vary simultaneously.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- Strict feasibility gives companion budgets when both prices and wealth vary. -/
theorem budgetSequence_companion {k : ℕ} {X : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ} {ws : ℕ → ℝ} {w : ℝ}
    (hplim : Tendsto ps atTop (𝓝 p)) (hwlim : Tendsto ws atTop (𝓝 w))
    {y : Fin k → ℝ} (hy : y ∈ X) (hbudget : p ⬝ᵥ y ≤ w)
    (hslater : ∃ x ∈ X, p ⬝ᵥ x < w) :
    ∃ ys : ℕ → Fin k → ℝ, (∀ᶠ n in atTop, ys n ∈ X ∧ ps n ⬝ᵥ ys n ≤ ws n) ∧
      Tendsto ys atTop (𝓝 y) := by
  obtain ⟨x, hx, hstrict⟩ := hslater
  have hcy : Tendsto (fun n => ps n ⬝ᵥ y) atTop (𝓝 (p ⬝ᵥ y)) :=
    ((show Continuous (fun q => q ⬝ᵥ y) by fun_prop).tendsto p).comp hplim
  have hcx : Tendsto (fun n => ps n ⬝ᵥ x) atTop (𝓝 (p ⬝ᵥ x)) :=
    ((show Continuous (fun q => q ⬝ᵥ x) by fun_prop).tendsto p).comp hplim
  rcases lt_or_eq_of_le hbudget with hylt | hyeq
  · refine ⟨fun _ => y, ?_, tendsto_const_nhds⟩
    have he := (hwlim.sub hcy).eventually (lt_mem_nhds (sub_pos.mpr hylt))
    exact he.mono fun n hn => ⟨hy, (sub_pos.mp hn).le⟩
  · let t : ℕ → ℝ := fun n => max 0 (ps n ⬝ᵥ y - ws n) / (ps n ⬝ᵥ y - ps n ⬝ᵥ x)
    have hden : 0 < p ⬝ᵥ y - p ⬝ᵥ x := by rw [hyeq]; exact sub_pos.mpr hstrict
    have htlim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have hn := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hcy.sub hwlim)
      have ht := hn.div (hcy.sub hcx) hden.ne'
      convert ht using 1
      simp only [hyeq, sub_self, max_self, zero_div]
    have hdpos := (hcy.sub hcx).eventually (lt_mem_nhds hden)
    have hxcheap := (hwlim.sub hcx).eventually (lt_mem_nhds (sub_pos.mpr hstrict))
    refine ⟨fun n => (1 - t n) • y + t n • x, ?_, ?_⟩
    · filter_upwards [hdpos, hxcheap] with n hnD hnC
      have ht0 : 0 ≤ t n := div_nonneg (le_max_left _ _) hnD.le
      have ht1 : t n ≤ 1 := (div_le_one hnD).mpr (max_le hnD.le (by linarith))
      have htprod : t n * (ps n ⬝ᵥ y - ps n ⬝ᵥ x) =
          max 0 (ps n ⬝ᵥ y - ws n) := div_mul_cancel₀ _ hnD.ne'
      refine ⟨hX hy hx (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      change (1 - t n) * (ps n ⬝ᵥ y) + t n * (ps n ⬝ᵥ x) ≤ ws n
      have hmax := le_max_right 0 (ps n ⬝ᵥ y - ws n)
      nlinarith
    · have h1 : Tendsto (fun n => (1 : ℝ) - t n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub htlim
      have h2 := (h1.smul (tendsto_const_nhds (x := y))).add
        (htlim.smul (tendsto_const_nhds (x := x)))
      simpa only [one_smul, zero_smul, add_zero] using h2

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Vary only household endowments, keeping consumers, firms and ownership shares fixed. -/
def withEndowment (E : Economy H F k) (e : H → Fin k → ℝ)
    (he : ∀ h, e h ∈ E.consumption h) : Economy H F k :=
  { E with endowment := e, endowment_mem := he }

/-- Wealth is continuous jointly in endowments, prices and production plans. -/
theorem wealth_endowment_tendsto (E : Economy H F k)
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hzlim : Tendsto zs atTop (𝓝 z)) (h : H) :
    Tendsto (fun n => wealth (withEndowment E (es n) (hes n)) (ps n) (zs n) h) atTop
      (𝓝 (wealth (withEndowment E e he) p z h)) := by
  change Tendsto (fun n => ps n ⬝ᵥ es n h + ∑ f, E.share h f * (ps n ⬝ᵥ zs n f)) atTop
    (𝓝 (p ⬝ᵥ e h + ∑ f, E.share h f * (p ⬝ᵥ z f)))
  have hc : Continuous (fun s : (H → Fin k → ℝ) × (Fin k → ℝ) × (F → Fin k → ℝ) =>
      s.2.1 ⬝ᵥ s.1 h + ∑ f, E.share h f * (s.2.1 ⬝ᵥ s.2.2 f)) := by fun_prop
  simpa only [Function.comp_def] using
    (hc.tendsto (e, p, z)).comp (helim.prodMk_nhds (hplim.prodMk_nhds hzlim))

/-- Corrected Proposition 14.14: equilibrium limits remain equilibria when each limiting
budget has a strictly affordable bundle. No compactness, nonsatiation or convexity of
preferences is required, and prices need not be normalized for this qualified statement. -/
theorem equilibrium_limit_of_strict_budget (E : Economy H F k)
    (hXc : ∀ h, IsClosed (E.consumption h)) (hXv : ∀ h, Convex ℝ (E.consumption h))
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hZc : ∀ f, IsClosed (E.production f))
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {xs : ℕ → H → Fin k → ℝ} {x : H → Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hxlim : Tendsto xs atTop (𝓝 x)) (hzlim : Tendsto zs atTop (𝓝 z))
    (hW : ∀ n, WalrasianEquilibrium (withEndowment E (es n) (hes n)) (ps n) (xs n) (zs n))
    (hstrict : ∀ h, ∃ y ∈ E.consumption h,
      p ⬝ᵥ y < wealth (withEndowment E e he) p z h) :
    WalrasianEquilibrium (withEndowment E e he) p x z := by
  have hxl : ∀ h, Tendsto (fun n => xs n h) atTop (𝓝 (x h)) :=
    fun h => ((continuous_apply h).tendsto x).comp hxlim
  have hzl : ∀ f, Tendsto (fun n => zs n f) atTop (𝓝 (z f)) :=
    fun f => ((continuous_apply f).tendsto z).comp hzlim
  have hxm : ∀ h, x h ∈ E.consumption h := fun h => (hXc h).mem_of_tendsto (hxl h)
    (Eventually.of_forall fun n => (hW n).consumption_mem h)
  have hwm := wealth_endowment_tendsto E hes he helim hplim hzlim
  have hdot : Continuous (fun s : (Fin k → ℝ) × (Fin k → ℝ) => s.1 ⬝ᵥ s.2) := by
    fun_prop
  constructor
  · exact hxm
  · intro h
    exact le_of_tendsto_of_tendsto ((hdot.tendsto (p, x h)).comp
      (hplim.prodMk_nhds (hxl h))) (hwm h)
      (Eventually.of_forall fun n => (hW n).budget h)
  · intro h y hy hb
    obtain ⟨ys, hys, hyslim⟩ := budgetSequence_companion (hXv h) hplim (hwm h) hy hb (hstrict h)
    have huys := (huc h y hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hyslim, hys.mono fun _ hn => hn.1⟩)
    have huxs := (huc h (x h) (hxm h)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxl h,
        Eventually.of_forall fun n => (hW n).consumption_mem h⟩)
    apply le_of_tendsto_of_tendsto huys huxs
    exact hys.mono fun n hn => (hW n).consumer_optimal h (ys n) hn.1 hn.2
  · intro f
    exact (hZc f).mem_of_tendsto (hzl f)
      (Eventually.of_forall fun n => (hW n).production_mem f)
  · intro f y hy
    have hleft := (hdot.tendsto (p, y)).comp (hplim.prodMk_nhds tendsto_const_nhds)
    have hright := (hdot.tendsto (p, z f)).comp (hplim.prodMk_nhds (hzl f))
    exact le_of_tendsto_of_tendsto hleft hright
      (Eventually.of_forall fun n => (hW n).firm_optimal f y hy)
  · intro i
    have hleft : Continuous (fun a : H → Fin k → ℝ => ∑ h, a h i) := by fun_prop
    have hright : Continuous (fun a : (H → Fin k → ℝ) × (F → Fin k → ℝ) =>
        (∑ h, a.1 h i) + ∑ f, a.2 f i) := by fun_prop
    exact le_of_tendsto_of_tendsto ((hleft.tendsto x).comp hxlim)
      ((hright.tendsto (e, z)).comp (helim.prodMk_nhds hzlim))
      (Eventually.of_forall fun n => (hW n).clearing i)

/-- On the source's orthant domains, positive limiting wealth supplies the missing
strict-feasibility condition and hence the corrected equilibrium-correspondence limit. -/
theorem proposition_14_14_positive_wealth (E : Economy H F k)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hZc : ∀ f, IsClosed (E.production f))
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {xs : ℕ → H → Fin k → ℝ} {x : H → Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hxlim : Tendsto xs atTop (𝓝 x)) (hzlim : Tendsto zs atTop (𝓝 z))
    (hW : ∀ n, WalrasianEquilibrium (withEndowment E (es n) (hes n)) (ps n) (xs n) (zs n))
    (hwealth : ∀ h, 0 < wealth (withEndowment E e he) p z h) :
    WalrasianEquilibrium (withEndowment E e he) p x z := by
  apply equilibrium_limit_of_strict_budget E
    (fun h => hX h ▸ isClosed_Ici) (fun h => hX h ▸ convex_Ici 0) huc hZc
    hes he helim hplim hxlim hzlim hW
  intro h
  exact ⟨0, hX h ▸ Set.self_mem_Ici, by simpa only [dotProduct_zero] using hwealth h⟩

/-- A primitive sufficient condition for the corrected limit result: strictly positive
limiting endowments and feasible zero production imply positive wealth at a nonzero
nonnegative limit price. Profit nonnegativity is derived from the equilibrium sequence. -/
theorem proposition_14_14_positive_endowments (E : Economy H F k)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hZc : ∀ f, IsClosed (E.production f)) (hZzero : ∀ f, (0 : Fin k → ℝ) ∈ E.production f)
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {xs : ℕ → H → Fin k → ℝ} {x : H → Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hxlim : Tendsto xs atTop (𝓝 x)) (hzlim : Tendsto zs atTop (𝓝 z))
    (hW : ∀ n, WalrasianEquilibrium (withEndowment E (es n) (hes n)) (ps n) (xs n) (zs n))
    (hepos : ∀ h i, 0 < e h i) (hpnonneg : ∀ i, 0 ≤ p i) (hpne : p ≠ 0) :
    WalrasianEquilibrium (withEndowment E e he) p x z := by
  apply proposition_14_14_positive_wealth E hX huc hZc hes he helim hplim hxlim hzlim hW
  intro h
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra hn
    push Not at hn
    exact hpne (funext fun i => le_antisymm (hn i) (hpnonneg i))
  have hendowment : 0 < p ⬝ᵥ e h := Finset.sum_pos'
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hpnonneg j) (hepos h j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hepos h i)⟩
  have hprofits : ∀ f, 0 ≤ p ⬝ᵥ z f := by
    intro f
    have hc : Continuous (fun s : (Fin k → ℝ) × (F → Fin k → ℝ) => s.1 ⬝ᵥ s.2 f) := by
      fun_prop
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hc.tendsto (p, z)).comp (hplim.prodMk_nhds hzlim))
    exact Eventually.of_forall fun n => by
      change 0 ≤ ps n ⬝ᵥ zs n f
      simpa only [dotProduct_zero] using (hW n).firm_optimal f 0 (hZzero f)
  exact add_pos_of_pos_of_nonneg hendowment (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (hprofits f))

/-- With a continuous excess-demand function, the set of its zeros is closed relative
to its domain, including the open simplex used in the chapter's equilibrium-set discussion. -/
theorem excessDemand_zero_set_closed {k : ℕ} {S : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ} (hc : ContinuousOn z S) :
    IsClosed {p : S | z p = 0} :=
  isClosed_eq hc.domRestrict continuous_const

end Kreps.GeneralEquilibrium
