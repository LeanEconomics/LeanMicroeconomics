/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.InteriorExcessDemandExamples

/-!
# The literal boundary price correspondence

Kreps I, Problem 14.9, pp. 356–357. In the interior, new prices put positive weight
only on greatest excess demands. On the boundary, positive weight is restricted to
goods with zero current price. The boundary-divergence condition makes this precise
piecewise correspondence upper semicontinuous; Kakutani produces an interior zero.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- Boundary prices put positive weight only on currently free goods. -/
def zeroPriceSupport {k : ℕ} (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {q | q ∈ priceSimplex k ∧ ∀ i, 0 < q i → p i = 0}

/-- The exact two-branch price correspondence specified in Problem 14.9. -/
noncomputable def boundaryPriceMap {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Set (Fin k → ℝ) := by
  classical
  exact if p ∈ openPriceSimplex k then auctioneerPrices (z p) else zeroPriceSupport p

/-- The map's values always consist of normalized nonnegative prices. -/
theorem boundaryPriceMap_subset {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : boundaryPriceMap z p ⊆ priceSimplex k := by
  intro q hq
  unfold boundaryPriceMap at hq
  split_ifs at hq <;> exact hq.1

/-- Boundary support is convex, including mixtures whose weights are zero. -/
theorem zeroPriceSupport_convex {k : ℕ} (p : Fin k → ℝ) :
    Convex ℝ (zeroPriceSupport p) := by
  intro q hq r hr a b ha hb hab
  refine ⟨priceSimplex_convex k hq.1 hr.1 ha hb hab, fun i hi => ?_⟩
  by_contra hn
  have hqi : q i = 0 := le_antisymm (le_of_not_gt fun h => hn (hq.2 i h)) (hq.1.1 i)
  have hri : r i = 0 := le_antisymm (le_of_not_gt fun h => hn (hr.2 i h)) (hr.1.1 i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqi, hri, mul_zero, add_zero,
    lt_self_iff_false] at hi

/-- A boundary price has a zero coordinate, which supplies a vertex in its support set. -/
theorem zeroPriceSupport_nonempty {k : ℕ} {p : Fin k → ℝ}
    (hp : p ∈ priceSimplex k) (hn : p ∉ openPriceSimplex k) :
    (zeroPriceSupport p).Nonempty := by
  have hnpos : ¬ ∀ i, 0 < p i := fun h => hn ⟨h, hp.2⟩
  obtain ⟨i, hi⟩ : ∃ i, p i ≤ 0 := by simpa only [not_forall, not_lt] using hnpos
  have hz : p i = 0 := le_antisymm hi (hp.1 i)
  refine ⟨Pi.single i 1, priceSimplex_vertex i, fun j hj => ?_⟩
  by_cases hji : j = i
  · simpa only [hji] using hz
  · simp [hji] at hj

/-- The exact price map is nonempty-valued on the closed simplex. -/
theorem boundaryPriceMap_nonempty {k : ℕ} (hk : 0 < k)
    (z : (Fin k → ℝ) → Fin k → ℝ) {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) :
    (boundaryPriceMap z p).Nonempty := by
  unfold boundaryPriceMap
  split_ifs with h
  · exact auctioneerPrices_nonempty hk _
  · exact zeroPriceSupport_nonempty hp h

/-- The exact price map is convex-valued. -/
theorem boundaryPriceMap_convex {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Convex ℝ (boundaryPriceMap z p) := by
  unfold boundaryPriceMap
  split_ifs
  · exact auctioneerPrices_convex _
  · exact zeroPriceSupport_convex _

/-- Only the coordinate whose price stays positive is needed for this demand bound. -/
theorem excessDemand_coordinate_bound {k : ℕ} {p v : Fin k → ℝ} {δ L : ℝ}
    (hp : p ∈ priceSimplex k) (hδ : 0 < δ) (hL : 0 ≤ L) (i : Fin k)
    (hpi : δ ≤ p i) (hlower : ∀ j, -L ≤ v j) (hw : p ⬝ᵥ v = 0) :
    v i ≤ L / δ := by
  have hsum : ∑ j, p j * (v j + L) = L := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
    change p ⬝ᵥ v + L = L
    rw [hw, zero_add]
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * (v j + L) :=
    fun j _ => mul_nonneg (hp.1 j) (by linarith [hlower j])
  have hi := Finset.single_le_sum hnon (Finset.mem_univ i)
  rw [hsum] at hi
  have hf := mul_le_mul_of_nonneg_right hpi (show 0 ≤ v i + L by linarith [hlower i])
  apply (le_div_iff₀ hδ).mpr
  nlinarith [mul_nonneg hδ.le hL]

/-- Upper semicontinuity of the literal map: positive limiting current prices cannot
receive positive new weight at a boundary limit, because that would bound every demand. -/
theorem boundaryPriceMap_upper {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hc : ContinuousOn z (openPriceSimplex k))
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ i, B ≤ z p i)
    (hd : ∀ (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
      (∀ n, p n ∈ openPriceSimplex k) → Tendsto p atTop (𝓝 p₀) →
      (¬ ∀ i, 0 < p₀ i) → Tendsto (fun n => euclideanBundleNorm (z (p n))) atTop atTop) :
    UpperSemicontinuousCorrespondence (priceSimplex k) (boundaryPriceMap z) := by
  intro p q p₀ q₀ hp hp₀ hq hplim hqlim
  have hq₀ : q₀ ∈ priceSimplex k := (priceSimplex_isClosed k).mem_of_tendsto hqlim
    (Eventually.of_forall fun n => boundaryPriceMap_subset z _ (hq n))
  by_cases hopen : p₀ ∈ openPriceSimplex k
  · have hevent : ∀ᶠ n in atTop, p n ∈ openPriceSimplex k := by
      have hpos : ∀ i, ∀ᶠ n in atTop, 0 < p n i := fun i =>
        (((continuous_apply i).tendsto p₀).comp hplim).eventually
          (eventually_gt_nhds (hopen.1 i))
      filter_upwards [Filter.eventually_all.mpr hpos] with n hn
      exact ⟨hn, (hp n).2⟩
    have hzlim := (hc p₀ hopen).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hplim, hevent⟩)
    have hmax : q₀ ∈ auctioneerPrices (z p₀) :=
      (auctioneerPrices_closedGraph k).mem_of_tendsto (hzlim.prodMk_nhds hqlim) (by
        filter_upwards [hevent] with n hn
        simpa only [boundaryPriceMap, ite_eq_left hn, Function.comp_apply] using hq n)
    simpa only [boundaryPriceMap, ite_eq_left hopen] using hmax
  · simp only [boundaryPriceMap, ite_eq_right hopen]
    refine ⟨hq₀, fun i hqi => ?_⟩
    by_contra hpi
    have hpipos : 0 < p₀ i := lt_of_le_of_ne (hp₀.1 i) (Ne.symm hpi)
    let δ := p₀ i / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδp : δ < p₀ i := by dsimp [δ]; linarith
    have hpevent : ∀ᶠ n in atTop, δ < p n i :=
      (((continuous_apply i).tendsto p₀).comp hplim).eventually (eventually_gt_nhds hδp)
    have hqevent : ∀ᶠ n in atTop, 0 < q n i :=
      (((continuous_apply i).tendsto q₀).comp hqlim).eventually (eventually_gt_nhds hqi)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpevent.and hqevent)
    have htail : ∀ n, δ < p (n + N) i ∧ 0 < q (n + N) i :=
      fun n => hN (n + N) (Nat.le_add_left _ _)
    have htailopen : ∀ n, p (n + N) ∈ openPriceSimplex k := by
      intro n
      by_contra hn
      have hzero : p (n + N) i = 0 := by
        have hsupport : q (n + N) ∈ zeroPriceSupport (p (n + N)) := by
          simpa only [boundaryPriceMap, ite_eq_right hn] using hq (n + N)
        exact hsupport.2 i (htail n).2
      linarith [(htail n).1]
    have htailmax : ∀ n, q (n + N) ∈ auctioneerPrices (z (p (n + N))) := by
      intro n
      simpa only [boundaryPriceMap, ite_eq_left (htailopen n)] using hq (n + N)
    obtain ⟨B, hB⟩ := hb
    let L : ℝ := max (-B) 0
    have hL : 0 ≤ L := le_max_right _ _
    have hlower : ∀ n j, -L ≤ z (p (n + N)) j := by
      intro n j
      have hBL : -B ≤ L := le_max_left _ _
      linarith [hB _ (htailopen n) j]
    have hupper : ∀ n j, z (p (n + N)) j ≤ L / δ := by
      intro n j
      have hj := (auctioneerPrices_iff_maximal_support.mp (htailmax n)).2 i (htail n).2 j
      exact hj.trans (excessDemand_coordinate_bound (hp (n + N)) hδ hL i
        (htail n).1.le (hlower n) (hw _ (htailopen n)))
    let K : Set (Fin k → ℝ) := Set.Icc (fun _ => -L) (fun _ => L / δ)
    have hKne : K.Nonempty := ⟨0, fun _ => by simpa using neg_nonpos.mpr hL,
      fun _ => by simpa using div_nonneg hL hδ.le⟩
    obtain ⟨v, _, hmax⟩ := (isCompact_Icc : IsCompact K).exists_isMaxOn hKne
      (euclideanBundleNorm_continuous k).continuousOn
    have hbounded : ∀ n, euclideanBundleNorm (z (p (n + N))) ≤ euclideanBundleNorm v :=
      fun n => hmax ⟨hlower n, hupper n⟩
    have hnotpos : ¬ ∀ j, 0 < p₀ j := fun hj => hopen ⟨hj, hp₀.2⟩
    have hdiv := hd (fun n => p (n + N)) p₀ htailopen
      (hplim.comp (tendsto_add_atTop_nat N)) hnotpos
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hdiv (euclideanBundleNorm v + 1)).exists
    linarith [hbounded n]

/-- Every fixed point of the literal map is interior and has zero excess demand. -/
theorem boundaryPriceMap_fixedPoint {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) (hfix : p ∈ boundaryPriceMap z p) :
    p ∈ openPriceSimplex k ∧ z p = 0 := by
  have hopen : p ∈ openPriceSimplex k := by
    by_contra hn
    have hs : p ∈ zeroPriceSupport p := by
      simpa only [boundaryPriceMap, ite_eq_right hn] using hfix
    have hz : ∀ i, p i = 0 := fun i =>
      le_antisymm (le_of_not_gt fun hi => (ne_of_gt hi) (hs.2 i hi)) (hp.1 i)
    have hsum := hp.2
    simp only [hz, Finset.sum_const_zero] at hsum
    norm_num at hsum
  have hm : p ∈ auctioneerPrices (z p) := by
    simpa only [boundaryPriceMap, ite_eq_left hopen] using hfix
  refine ⟨hopen, nonpositive_excessDemand_eq_zero hopen.1 (hw p hopen) (fun i => ?_)⟩
  simpa only [hw p hopen] using coordinate_le_auctioneer_value hm i

/-- Problem 14.9: Kakutani applied to the specified interior/boundary price map gives
an interior zero of excess demand, with all map properties derived above. -/
theorem problem_14_9 {k : ℕ} (hk : 0 < k) {z : (Fin k → ℝ) → Fin k → ℝ}
    (hc : ContinuousOn z (openPriceSimplex k))
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ i, B ≤ z p i)
    (hd : ∀ (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
      (∀ n, p n ∈ openPriceSimplex k) → Tendsto p atTop (𝓝 p₀) →
      (¬ ∀ i, 0 < p₀ i) → Tendsto (fun n => euclideanBundleNorm (z (p n))) atTop atTop) :
    ∃ p ∈ openPriceSimplex k, z p = 0 := by
  obtain ⟨p, hp, hfix⟩ := proposition_A8_3 (priceSimplex_nonempty hk)
    (priceSimplex_isCompact k) (priceSimplex_convex k) (boundaryPriceMap_upper hc hw hb hd)
    (fun p hp => boundaryPriceMap_nonempty hk z hp) (fun p _ => boundaryPriceMap_convex z p)
    (fun p _ => boundaryPriceMap_subset z p)
  exact ⟨p, boundaryPriceMap_fixedPoint hw hp hfix⟩

end Kreps.GeneralEquilibrium
