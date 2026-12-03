/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExcessDemandExistence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Truncated prices and interior excess-demand existence

Kreps I, Proposition 14.12, pp. 349–351. Positive truncations of the simplex admit
Kakutani fixed points. Walras' law and the common lower bound give a common bound on
their excess demands. The boundary-divergence hypothesis then puts their limit inside
the simplex, where upper semicontinuity and the auctioneer's optimality give zero demand.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- The affine parametrization of the simplex with every price at least `ε`. -/
def trimmedPrice {k : ℕ} (ε : ℝ) (q : Fin k → ℝ) : Fin k → ℝ :=
  fun i => ε + (1 - k * ε) * q i

/-- A positive truncation below `1/k` puts every simplex price in the open simplex. -/
theorem trimmedPrice_mem {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hkε : k * ε < 1)
    {q : Fin k → ℝ} (hq : q ∈ priceSimplex k) :
    trimmedPrice ε q ∈ openPriceSimplex k ∧ ∀ i, ε ≤ trimmedPrice ε q i := by
  have hl : ∀ i, ε ≤ trimmedPrice ε q i := fun i =>
    le_add_of_nonneg_right (mul_nonneg (by linarith) (hq.1 i))
  refine ⟨⟨fun i => hε.trans_le (hl i), ?_⟩, hl⟩
  simp only [trimmedPrice, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hq.2]
  ring

/-- The value at trimmed prices separates the floor and the auctioneer's residual weight. -/
theorem trimmedPrice_value {k : ℕ} (ε : ℝ) (q v : Fin k → ℝ) :
    trimmedPrice ε q ⬝ᵥ v = ε * ∑ i, v i + (1 - k * ε) * (q ⬝ᵥ v) := by
  simp only [dotProduct, trimmedPrice, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- Walras' law bounds each demand above on a simplex with prices bounded away from zero. -/
theorem excessDemand_upper_of_price_floor {k : ℕ} {p v : Fin k → ℝ} {ε L : ℝ}
    (hp : p ∈ priceSimplex k) (hε : 0 < ε) (hL : 0 ≤ L)
    (hfloor : ∀ i, ε ≤ p i) (hlower : ∀ i, -L ≤ v i) (hw : p ⬝ᵥ v = 0) :
    ∀ i, v i ≤ L / ε := by
  have hsum : ∑ j, p j * (v j + L) = L := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
    change p ⬝ᵥ v + L = L
    rw [hw, zero_add]
  intro i
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * (v j + L) :=
    fun j _ => mul_nonneg (hp.1 j) (by linarith [hlower j])
  have hi := Finset.single_le_sum hnon (Finset.mem_univ i)
  rw [hsum] at hi
  have hf := mul_le_mul_of_nonneg_right (hfloor i) (show 0 ≤ v i + L by
    linarith [hlower i])
  apply (le_div_iff₀ hε).mpr
  nlinarith [mul_nonneg hε.le hL]

/-- The truncated product map retains the auctioneer's closed-simplex coordinate. -/
def trimmedProductMap {k : ℕ} (ε : ℝ) (Z : (Fin k → ℝ) → Set (Fin k → ℝ))
    (s : (Fin k → ℝ) × (Fin k → ℝ)) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  auctioneerPrices s.2 ×ˢ Z (trimmedPrice ε s.1)

/-- At every positive truncation there is an excess demand whose maximizing residual
price generates its own actual price; all Kakutani hypotheses follow from the primitives. -/
theorem trimmed_excessDemand_fixedPoint {k : ℕ} (hk : 0 < k) {ε L : ℝ}
    (hε : 0 < ε) (hkε : k * ε < 1) (hL : 0 ≤ L)
    {Z : (Fin k → ℝ) → Set (Fin k → ℝ)}
    (hu : UpperSemicontinuousCorrespondence (openPriceSimplex k) Z)
    (hne : ∀ p ∈ openPriceSimplex k, (Z p).Nonempty)
    (hv : ∀ p ∈ openPriceSimplex k, Convex ℝ (Z p))
    (hw : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, p ⬝ᵥ v = 0)
    (hlower : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, ∀ i, -L ≤ v i) :
    ∃ q v, q ∈ auctioneerPrices v ∧ v ∈ Z (trimmedPrice ε q) := by
  let B : Set (Fin k → ℝ) := Set.Icc (fun _ => -L) (fun _ => L / ε)
  let S := priceSimplex k ×ˢ B
  have hBc : IsCompact B := isCompact_Icc
  have hBv : Convex ℝ B := convex_Icc _ _
  have hBne : B.Nonempty := ⟨0, fun _ => by simpa using neg_nonpos.mpr hL,
    fun _ => by simpa using div_nonneg hL hε.le⟩
  have hSc : IsCompact S := (priceSimplex_isCompact k).prod hBc
  have hSv : Convex ℝ S := (priceSimplex_convex k).prod hBv
  have hSne : S.Nonempty := (priceSimplex_nonempty hk).prod hBne
  have ht : ∀ q ∈ priceSimplex k, trimmedPrice ε q ∈ openPriceSimplex k :=
    fun q hq => (trimmedPrice_mem hε hkε hq).1
  have hc : Continuous (trimmedPrice (k := k) ε) := by unfold trimmedPrice; fun_prop
  have hZB : ∀ q ∈ priceSimplex k, Z (trimmedPrice ε q) ⊆ B := by
    intro q hq v hv
    have hp := ht q hq
    exact ⟨hlower _ hp v hv, excessDemand_upper_of_price_floor
      ⟨fun i => (hp.1 i).le, hp.2⟩ hε hL (trimmedPrice_mem hε hkε hq).2
      (hlower _ hp v hv) (hw _ hp v hv)⟩
  have hgraph : IsClosed (FixedPoint.graphOn S (trimmedProductMap ε Z)) := by
    refine IsSeqClosed.isClosed fun s a hs ha => ?_
    have hin : a.1 ∈ S := hSc.isClosed.mem_of_tendsto ((continuous_fst.tendsto a).comp ha)
      (Eventually.of_forall fun n => (hs n).1)
    have hprice : a.2.1 ∈ auctioneerPrices a.1.2 := by
      have hproj : Continuous (fun w : ((Fin k → ℝ) × (Fin k → ℝ)) ×
          ((Fin k → ℝ) × (Fin k → ℝ)) => (w.1.2, w.2.1)) := by fun_prop
      exact (auctioneerPrices_closedGraph k).mem_of_tendsto ((hproj.tendsto a).comp ha)
        (Eventually.of_forall fun n => (hs n).2.1)
    have hpp := (hc.tendsto a.1.1).comp
      (((continuous_fst.comp continuous_fst).tendsto a).comp ha)
    have hvv : Tendsto (fun n => (s n).2.2) atTop (𝓝 a.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto a).comp ha
    exact ⟨hin, hprice, hu _ _ _ _ (fun n => ht _ (hs n).1.1) (ht _ hin.1)
      (fun n => (hs n).2.2) hpp hvv⟩
  obtain ⟨s, hs, hfix⟩ := FixedPoint.kakutani (F := trimmedProductMap ε Z) hSc hSv hSne
    (fun s hs => (auctioneerPrices_nonempty hk s.2).prod (hne _ (ht _ hs.1)))
    (fun s hs => (auctioneerPrices_convex s.2).prod (hv _ (ht _ hs.1)))
    (fun s hs y hy => ⟨hy.1.1, hZB s.1 hs.1 hy.2⟩) hgraph
  exact ⟨s.1, s.2, hfix⟩

/-- For sufficiently small price floors, fixed points have a common demand bound,
independent of the truncation. This strengthens the bound used in the book's limit step. -/
theorem trimmed_fixedPoint_bound {k : ℕ} {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hkε : k * ε ≤ 1 / 2) {q v : Fin k → ℝ} (hq : q ∈ auctioneerPrices v)
    (hlower : ∀ i, -L ≤ v i) (hw : trimmedPrice ε q ⬝ᵥ v = 0) :
    ∀ i, v i ≤ L := by
  have hsum : -(k : ℝ) * L ≤ ∑ i, v i := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlower i)
  rw [trimmedPrice_value] at hw
  have hm := mul_le_mul_of_nonneg_left hsum hε
  have hhalf : (k : ℝ) * ε * L ≤ (1 - k * ε) * L := by nlinarith
  have hval : (1 - k * ε) * (q ⬝ᵥ v) ≤ (1 - k * ε) * L := by nlinarith
  have hv : q ⬝ᵥ v ≤ L := (mul_le_mul_iff_right₀ (by linarith : 0 < 1 - k * ε)).mp hval
  exact fun i => (coordinate_le_auctioneer_value hq i).trans hv

/-- Euclidean length of a commodity vector through its canonical `ℓ²` realization. -/
noncomputable def euclideanBundleNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ‖(PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm v‖

/-- Euclidean length is continuous for the standard finite-coordinate topology. -/
theorem euclideanBundleNorm_continuous (k : ℕ) :
    Continuous (euclideanBundleNorm (k := k)) :=
  (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous.norm

/-- Each coordinate's absolute value is bounded by the Euclidean length. -/
theorem coordinate_abs_le_euclideanBundleNorm {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    |v i| ≤ euclideanBundleNorm v := by
  exact PiLp.norm_apply_le ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm v) i

/-- The boundary hypothesis of Proposition 14.12, quantified over every selection of
excess demands along every interior-price sequence with a nonpositive-coordinate limit. -/
def ExcessDemandBoundaryDivergence {k : ℕ}
    (Z : (Fin k → ℝ) → Set (Fin k → ℝ)) : Prop :=
  ∀ (p v : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
    (∀ n, p n ∈ openPriceSimplex k) → (∀ n, v n ∈ Z (p n)) →
    Tendsto p atTop (𝓝 p₀) → (¬ ∀ i, 0 < p₀ i) →
    Tendsto (fun n => euclideanBundleNorm (v n)) atTop atTop

/-- Proposition 14.12: a nonempty convex upper-semicontinuous excess-demand correspondence
on the open simplex, with Walras' law, a uniform lower bound and boundary divergence,
has zero excess demand at an interior price. No equilibrium or bounded selection is assumed. -/
theorem proposition_14_12 {k : ℕ} (hk : 0 < k)
    {Z : (Fin k → ℝ) → Set (Fin k → ℝ)}
    (hu : UpperSemicontinuousCorrespondence (openPriceSimplex k) Z)
    (hne : ∀ p ∈ openPriceSimplex k, (Z p).Nonempty)
    (hv : ∀ p ∈ openPriceSimplex k, Convex ℝ (Z p))
    (hw : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, p ⬝ᵥ v = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, ∀ i, B ≤ v i)
    (hboundary : ExcessDemandBoundaryDivergence Z) :
    ∃ p ∈ openPriceSimplex k, (0 : Fin k → ℝ) ∈ Z p := by
  obtain ⟨B, hB⟩ := hb
  let L : ℝ := max (-B) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hlower : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, ∀ i, -L ≤ v i := by
    intro p hp v hv i
    have hBL : -B ≤ L := le_max_left _ _
    linarith [hB p hp v hv i]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let ε : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) * (1 / (2 * k))
  have hεpos : ∀ n, 0 < ε n := fun n =>
    mul_pos (one_div_pos.mpr (by positivity)) (one_div_pos.mpr (by positivity))
  have hεhalf : ∀ n, k * ε n ≤ 1 / 2 := by
    intro n
    have heq : k * ε n = (1 / ((n : ℝ) + 1)) / 2 := by
      dsimp [ε]
      field_simp
    rw [heq]
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / (2 * (k : ℝ)))
  have hex : ∀ n, ∃ q v, q ∈ auctioneerPrices v ∧ v ∈ Z (trimmedPrice (ε n) q) :=
    fun n => trimmed_excessDemand_fixedPoint hk (hεpos n) (by linarith [hεhalf n])
      hL hu hne hv hw hlower
  choose q v hq hv using hex
  have hp : ∀ n, trimmedPrice (ε n) (q n) ∈ openPriceSimplex k := fun n =>
    (trimmedPrice_mem (hεpos n) (by linarith [hεhalf n]) (hq n).1).1
  have hvbounds : ∀ n, v n ∈ Set.Icc (fun _ => -L) (fun _ => L) := by
    intro n
    exact ⟨hlower _ (hp n) _ (hv n), trimmed_fixedPoint_bound (hεpos n).le hL
      (hεhalf n) (hq n) (hlower _ (hp n) _ (hv n)) (hw _ (hp n) _ (hv n))⟩
  have hcompact := (priceSimplex_isCompact k).prod
    (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin k => -L) (fun _ => L)))
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n => show (q n, v n) ∈ priceSimplex k ×ˢ
      Set.Icc (fun _ => -L) (fun _ => L) from ⟨(hq n).1, hvbounds n⟩)
  have hqlim : Tendsto (fun n => q (φ n)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hlim
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hlim
  have hplim : Tendsto (fun n => trimmedPrice (ε (φ n)) (q (φ n))) atTop (𝓝 a.1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he := hεlim.comp hφ.tendsto_atTop
    have hi := ((continuous_apply i).tendsto a.1).comp hqlim
    have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hck : Tendsto (fun _ : ℕ => (k : ℝ)) atTop (𝓝 (k : ℝ)) := tendsto_const_nhds
    simpa only [trimmedPrice, Function.comp_apply, mul_zero, sub_zero, one_mul, zero_add] using
      he.add ((hc1.sub (hck.mul he)).mul hi)
  have hapos : ∀ i, 0 < a.1 i := by
    by_contra hn
    have hdiv := hboundary _ _ a.1 (fun n => hp (φ n)) (fun n => hv (φ n)) hplim hn
    exact not_tendsto_atTop_of_tendsto_nhds
      ((euclideanBundleNorm_continuous k).tendsto a.2 |>.comp hvlim) hdiv
  have haopen : a.1 ∈ openPriceSimplex k := ⟨hapos, ha.1.2⟩
  have hmem : a.2 ∈ Z a.1 := hu _ _ _ _ (fun n => hp (φ n)) haopen
    (fun n => hv (φ n)) hplim hvlim
  have hamax : a.1 ∈ auctioneerPrices a.2 := by
    exact (auctioneerPrices_closedGraph k).mem_of_tendsto (hvlim.prodMk_nhds hqlim)
      (Eventually.of_forall fun n => hq (φ n))
  have hwzero := hw _ haopen _ hmem
  have hnon : ∀ i, a.2 i ≤ 0 := fun i => by
    simpa only [hwzero] using coordinate_le_auctioneer_value hamax i
  have hzero := nonpositive_excessDemand_eq_zero hapos hwzero hnon
  exact ⟨a.1, haopen, hzero ▸ hmem⟩

end Kreps.GeneralEquilibrium
