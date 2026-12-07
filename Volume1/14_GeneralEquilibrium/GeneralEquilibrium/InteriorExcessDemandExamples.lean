/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.InteriorExcessDemand

/-!
# Function specialization and a nonvacuous boundary-divergence example

Kreps I, Proposition 14.12, pp. 349–351. Continuous excess-demand functions are the
singleton-valued case. The ratio function `qᵢ/pᵢ - 1`, for any fixed interior price `q`,
satisfies every assumption in every positive commodity dimension and vanishes exactly at `q`.
This verifies consistency of the hypotheses; it does not assert an economic realization.
The separate price correspondence specifically requested in Problem 14.9 is not used here.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- A continuous function has an upper-semicontinuous singleton correspondence on its domain. -/
theorem continuousOn_singleton_upper {k : ℕ} {S : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ} (hc : ContinuousOn z S) :
    UpperSemicontinuousCorrespondence S (fun p => {z p}) := by
  intro xs ys x y hxs hx hys hxl hyl
  have heq : ys = fun n => z (xs n) := funext fun n => Set.mem_singleton_iff.mp (hys n)
  rw [heq] at hyl
  have hz := (hc x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxl, Eventually.of_forall hxs⟩)
  exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hyl hz)

/-- The continuous-function specialization of Proposition 14.12. This conclusion also
appears in Problem 14.9, whose requested alternative map is a separate construction. -/
theorem interior_excessDemand_function_exists {k : ℕ} (hk : 0 < k)
    {z : (Fin k → ℝ) → Fin k → ℝ}
    (hc : ContinuousOn z (openPriceSimplex k))
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ i, B ≤ z p i)
    (hd : ∀ (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
      (∀ n, p n ∈ openPriceSimplex k) → Tendsto p atTop (𝓝 p₀) →
      (¬ ∀ i, 0 < p₀ i) → Tendsto (fun n => euclideanBundleNorm (z (p n))) atTop atTop) :
    ∃ p ∈ openPriceSimplex k, z p = 0 := by
  have hb' : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ v ∈ ({z p} : Set _), ∀ i, B ≤ v i := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun p hp v hv => Set.mem_singleton_iff.mp hv ▸ hB p hp⟩
  have hd' : ExcessDemandBoundaryDivergence (fun p => {z p}) := by
    intro p v p₀ hp hv hlim hn
    have heq : v = fun n => z (p n) := funext fun n => Set.mem_singleton_iff.mp (hv n)
    rw [heq]
    exact hd p p₀ hp hlim hn
  obtain ⟨p, hp, hz⟩ := proposition_14_12 hk (continuousOn_singleton_upper hc)
    (fun p _ => Set.singleton_nonempty (z p)) (fun p _ => convex_singleton (z p))
    (fun p hp v hv => Set.mem_singleton_iff.mp hv ▸ hw p hp) hb' hd'
  exact ⟨p, hp, (Set.mem_singleton_iff.mp hz).symm⟩

/-- A family with a prescribed unique interior equilibrium and divergence at the boundary. -/
noncomputable def ratioExcessDemand {k : ℕ} (q p : Fin k → ℝ) : Fin k → ℝ :=
  fun i => q i / p i - 1

/-- Equal positive prices give an explicit interior target in every positive dimension. -/
theorem uniformPrice_mem {k : ℕ} (hk : 0 < k) :
    (fun _ : Fin k => (1 : ℝ) / k) ∈ openPriceSimplex k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun _ => div_pos zero_lt_one hkpos, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Ratio excess demand is continuous on the full open simplex. -/
theorem ratioExcessDemand_continuous {k : ℕ} (q : Fin k → ℝ) :
    ContinuousOn (ratioExcessDemand q) (openPriceSimplex k) := by
  apply continuousOn_pi.mpr
  intro i
  exact (continuousOn_const.div (continuous_apply i).continuousOn
    (fun p hp => (hp.1 i).ne')).sub continuousOn_const

/-- The ratio function satisfies Walras' law exactly at normalized prices. -/
theorem ratioExcessDemand_walras {k : ℕ} {q p : Fin k → ℝ}
    (hq : q ∈ priceSimplex k) (hp : p ∈ openPriceSimplex k) :
    p ⬝ᵥ ratioExcessDemand q p = 0 := by
  have heq : ∀ i, p i * ratioExcessDemand q p i = q i - p i := by
    intro i
    unfold ratioExcessDemand
    field_simp [(hp.1 i).ne']
  simp only [dotProduct, heq, Finset.sum_sub_distrib, hq.2, hp.2, sub_self]

/-- The coordinate lower bound is uniform over the entire open simplex. -/
theorem ratioExcessDemand_lower {k : ℕ} {q p : Fin k → ℝ}
    (hq : q ∈ priceSimplex k) (hp : p ∈ openPriceSimplex k) (i : Fin k) :
    -1 ≤ ratioExcessDemand q p i := by
  have h := div_nonneg (hq.1 i) (hp.1 i).le
  dsimp [ratioExcessDemand]
  linarith

/-- Every approach to a boundary price makes the ratio function's norm diverge. -/
theorem ratioExcessDemand_boundary {k : ℕ} {q : Fin k → ℝ}
    (hq : q ∈ openPriceSimplex k) (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ)
    (hp : ∀ n, p n ∈ openPriceSimplex k) (hlim : Tendsto p atTop (𝓝 p₀))
    (hn : ¬ ∀ i, 0 < p₀ i) :
    Tendsto (fun n => euclideanBundleNorm (ratioExcessDemand q (p n))) atTop atTop := by
  obtain ⟨i, hi⟩ : ∃ i, p₀ i ≤ 0 := by simpa only [not_forall, not_lt] using hn
  have hp₀ : p₀ ∈ priceSimplex k := (priceSimplex_isClosed k).mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨fun j => (hp n).1 j |>.le, (hp n).2⟩)
  have hz : p₀ i = 0 := le_antisymm hi (hp₀.1 i)
  have hilim : Tendsto (fun n => p n i) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hz, Function.comp_def] using ((continuous_apply i).tendsto p₀).comp hlim
  have hright : Tendsto (fun n => p n i) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hilim, Eventually.of_forall fun n => (hp n).1 i⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hright
  have hdiv := Filter.Tendsto.const_mul_atTop (hq.1 i) hinv
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [tendsto_atTop.mp hdiv (M + 1)] with n hn
  simp only [Function.comp_apply] at hn
  have hle : ratioExcessDemand q (p n) i ≤ euclideanBundleNorm (ratioExcessDemand q (p n)) :=
    (le_abs_self _).trans (coordinate_abs_le_euclideanBundleNorm _ i)
  dsimp [ratioExcessDemand] at hle
  rw [div_eq_mul_inv] at hle
  linarith

/-- The ratio construction has exactly the chosen price as its zero on the open simplex. -/
theorem ratioExcessDemand_zero_iff {k : ℕ} {q p : Fin k → ℝ}
    (hp : p ∈ openPriceSimplex k) : ratioExcessDemand q p = 0 ↔ p = q := by
  constructor
  · intro hz
    ext i
    have hi := congrFun hz i
    change q i / p i - 1 = 0 at hi
    exact ((div_eq_one_iff_eq (hp.1 i).ne').mp (by linarith)).symm
  · rintro rfl
    ext i
    simp [ratioExcessDemand, (hp.1 i).ne']

/-- Every interior target price supplies a full nonvacuous instance of Proposition 14.12. -/
theorem ratioExcessDemand_existence {k : ℕ} (hk : 0 < k) {q : Fin k → ℝ}
    (hq : q ∈ openPriceSimplex k) :
    ∃ p ∈ openPriceSimplex k, ratioExcessDemand q p = 0 := by
  have hqc : q ∈ priceSimplex k := ⟨fun i => (hq.1 i).le, hq.2⟩
  exact interior_excessDemand_function_exists hk (ratioExcessDemand_continuous q)
    (fun p hp => ratioExcessDemand_walras hqc hp)
    ⟨-1, fun p hp i => ratioExcessDemand_lower hqc hp i⟩ (ratioExcessDemand_boundary hq)

end Kreps.GeneralEquilibrium
