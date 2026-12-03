/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.EquilibriumSets
import GeneralEquilibrium.Appendix8

/-!
# Existence with a bounded excess-demand correspondence

Kreps I, Proposition 14.11 (Debreu–Gale–Kuhn–Nikaido), pp. 348–349.
The product correspondence combines excess demand with the auctioneer's maximizers on the
closed price simplex. Compactness, convexity, nonemptiness and the closed graph are derived;
Kakutani then supplies the fixed point. Only the weak Walras inequality is assumed.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- The nonnegative unit price simplex is closed. -/
theorem priceSimplex_isClosed (k : ℕ) : IsClosed (priceSimplex k) := by
  have heq : priceSimplex k = (⋂ i, {p : Fin k → ℝ | 0 ≤ p i}) ∩
      {p | ∑ i, p i = 1} := by
    ext p
    simp [priceSimplex]
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Every simplex coordinate lies between zero and one. -/
theorem priceSimplex_subset_cube {k : ℕ} : priceSimplex k ⊆ Set.Icc 0 1 := by
  intro p hp
  refine ⟨hp.1, fun i => ?_⟩
  change p i ≤ (1 : ℝ)
  have h := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  simpa only [hp.2] using h

/-- The price simplex is compact. -/
theorem priceSimplex_isCompact (k : ℕ) : IsCompact (priceSimplex k) :=
  isCompact_Icc.of_isClosed_subset (priceSimplex_isClosed k) priceSimplex_subset_cube

/-- The price simplex is convex. -/
theorem priceSimplex_convex (k : ℕ) : Convex ℝ (priceSimplex k) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- A positive number of commodities makes the unit simplex nonempty. -/
theorem priceSimplex_nonempty {k : ℕ} (hk : 0 < k) : (priceSimplex k).Nonempty :=
  ⟨Pi.single ⟨0, hk⟩ 1, priceSimplex_vertex _⟩

/-- Prices that maximize the value of a specified excess-demand vector. -/
def auctioneerPrices {k : ℕ} (v : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {p | p ∈ priceSimplex k ∧ ∀ q ∈ priceSimplex k, q ⬝ᵥ v ≤ p ⬝ᵥ v}

/-- The auctioneer has a maximizing price at every excess-demand vector. -/
theorem auctioneerPrices_nonempty {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    (auctioneerPrices v).Nonempty := by
  have hc : ContinuousOn (fun p => p ⬝ᵥ v) (priceSimplex k) := by fun_prop
  obtain ⟨p, hp, hm⟩ :=
    (priceSimplex_isCompact k).exists_isMaxOn (priceSimplex_nonempty hk) hc
  exact ⟨p, hp, hm⟩

/-- The auctioneer's maximizing price set is convex. -/
theorem auctioneerPrices_convex {k : ℕ} (v : Fin k → ℝ) :
    Convex ℝ (auctioneerPrices v) := by
  intro p hp q hq a b ha hb hab
  refine ⟨priceSimplex_convex k hp.1 hq.1 ha hb hab, fun r hr => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hp.2 r hr) ha
  have h2 := mul_le_mul_of_nonneg_left (hq.2 r hr) hb
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
  change r ⬝ᵥ v ≤ a * (p ⬝ᵥ v) + b * (q ⬝ᵥ v)
  calc r ⬝ᵥ v = (a + b) * (r ⬝ᵥ v) := by rw [hab, one_mul]
    _ = a * (r ⬝ᵥ v) + b * (r ⬝ᵥ v) := add_mul _ _ _
    _ ≤ a * (p ⬝ᵥ v) + b * (q ⬝ᵥ v) := add_le_add h1 h2

/-- Each excess-demand coordinate is at most the auctioneer's maximized value. -/
theorem coordinate_le_auctioneer_value {k : ℕ} {p v : Fin k → ℝ}
    (hp : p ∈ auctioneerPrices v) (i : Fin k) : v i ≤ p ⬝ᵥ v := by
  simpa only [single_dotProduct, one_mul] using hp.2 _ (priceSimplex_vertex i)

/-- The auctioneer characterization used literally in Debreu's proof: positive price can
be placed only on a largest excess-demand coordinate. -/
theorem auctioneerPrices_iff_maximal_support {k : ℕ} {p v : Fin k → ℝ} :
    p ∈ auctioneerPrices v ↔
      p ∈ priceSimplex k ∧ ∀ i, 0 < p i → ∀ j, v j ≤ v i := by
  constructor
  · intro hp
    refine ⟨hp.1, fun i hpi j => ?_⟩
    have hnon : ∀ l ∈ Finset.univ, 0 ≤ p l * (p ⬝ᵥ v - v l) :=
      fun l _ => mul_nonneg (hp.1.1 l) (sub_nonneg.mpr (coordinate_le_auctioneer_value hp l))
    have hsum : ∑ l, p l * (p ⬝ᵥ v - v l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.2, one_mul]
      exact sub_self _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsum i (Finset.mem_univ i)
    have heq : p ⬝ᵥ v = v i := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hpi.ne')
    exact heq ▸ coordinate_le_auctioneer_value hp j
  · rintro ⟨hp, hs⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra hn
      push Not at hn
      have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hn i)
      rw [hp.2] at hz
      exact (not_le_of_gt zero_lt_one) hz
    have heq : ∀ j, p j * v j = p j * v i := by
      intro j
      by_cases hj : p j = 0
      · simp [hj]
      · rw [le_antisymm (hs i hi j) (hs j (lt_of_le_of_ne (hp.1 j) (Ne.symm hj)) i)]
    have hpval : p ⬝ᵥ v = v i := by
      simp only [dotProduct, heq, ← Finset.sum_mul, hp.2, one_mul]
    refine ⟨hp, fun q hq => ?_⟩
    rw [hpval]
    calc q ⬝ᵥ v ≤ ∑ j, q j * v i :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs i hi j) (hq.1 j)
      _ = v i := by rw [← Finset.sum_mul, hq.2, one_mul]

/-- The auctioneer correspondence has closed graph. -/
theorem auctioneerPrices_closedGraph (k : ℕ) :
    IsClosed {vp : (Fin k → ℝ) × (Fin k → ℝ) | vp.2 ∈ auctioneerPrices vp.1} := by
  refine IsSeqClosed.isClosed fun s a hs ha => ?_
  have hp := (continuous_snd.tendsto a).comp ha
  refine ⟨(priceSimplex_isClosed k).mem_of_tendsto hp
    (Eventually.of_forall fun n => (hs n).1), fun q hq => ?_⟩
  have hleft : Continuous (fun w : (Fin k → ℝ) × (Fin k → ℝ) => q ⬝ᵥ w.1) := by
    fun_prop
  have hright : Continuous (fun w : (Fin k → ℝ) × (Fin k → ℝ) => w.2 ⬝ᵥ w.1) := by
    fun_prop
  exact le_of_tendsto_of_tendsto ((hleft.tendsto a).comp ha) ((hright.tendsto a).comp ha)
    (Eventually.of_forall fun n => (hs n).2 q hq)

/-- Debreu's product correspondence: new prices maximize current excess demand, while new
excess demand belongs to the correspondence at current prices (pp. 348–349). -/
def debreuProductMap {k : ℕ} (Z : (Fin k → ℝ) → Set (Fin k → ℝ))
    (s : (Fin k → ℝ) × (Fin k → ℝ)) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  auctioneerPrices s.2 ×ˢ Z s.1

/-- Proposition 14.11: a uniformly bounded, nonempty convex-valued upper-semicontinuous
excess-demand correspondence satisfying weak Walras' law has a nonpositive excess demand
at some price in the closed simplex. The commodity dimension is positive. -/
theorem proposition_14_11 {k : ℕ} (hk : 0 < k)
    {Z : (Fin k → ℝ) → Set (Fin k → ℝ)}
    (hu : UpperSemicontinuousCorrespondence (priceSimplex k) Z)
    (hne : ∀ p ∈ priceSimplex k, (Z p).Nonempty)
    (hv : ∀ p ∈ priceSimplex k, Convex ℝ (Z p))
    (hw : ∀ p ∈ priceSimplex k, ∀ v ∈ Z p, p ⬝ᵥ v ≤ 0)
    (hb : ∃ R : ℝ, ∀ p ∈ priceSimplex k, ∀ v ∈ Z p, ‖v‖ ≤ R) :
    ∃ p ∈ priceSimplex k, ∃ v ∈ Z p, ∀ i, v i ≤ 0 := by
  obtain ⟨R, hR⟩ := hb
  let B : Set (Fin k → ℝ) := Metric.closedBall 0 (max R 0)
  let S := priceSimplex k ×ˢ B
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBv : Convex ℝ B := convex_closedBall _ _
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  have hSc : IsCompact S := (priceSimplex_isCompact k).prod hBc
  have hSv : Convex ℝ S := (priceSimplex_convex k).prod hBv
  have hSne : S.Nonempty := (priceSimplex_nonempty hk).prod hBne
  have hZB : ∀ p ∈ priceSimplex k, Z p ⊆ B := by
    intro p hp v hv
    exact mem_closedBall_zero_iff.mpr ((hR p hp v hv).trans (le_max_left R 0))
  have hgraph : IsClosed (FixedPoint.graphOn S (debreuProductMap Z)) := by
    refine IsSeqClosed.isClosed fun s a hs ha => ?_
    have hin : a.1 ∈ S := hSc.isClosed.mem_of_tendsto ((continuous_fst.tendsto a).comp ha)
      (Eventually.of_forall fun n => (hs n).1)
    have hprice : a.2.1 ∈ auctioneerPrices a.1.2 := by
      have hc : Continuous (fun w : ((Fin k → ℝ) × (Fin k → ℝ)) ×
          ((Fin k → ℝ) × (Fin k → ℝ)) => (w.1.2, w.2.1)) := by fun_prop
      exact (auctioneerPrices_closedGraph k).mem_of_tendsto ((hc.tendsto a).comp ha)
        (Eventually.of_forall fun n => (hs n).2.1)
    have hpp : Tendsto (fun n => (s n).1.1) atTop (𝓝 a.1.1) :=
      ((continuous_fst.comp continuous_fst).tendsto a).comp ha
    have hvv : Tendsto (fun n => (s n).2.2) atTop (𝓝 a.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto a).comp ha
    exact ⟨hin, hprice, hu _ _ _ _ (fun n => (hs n).1.1) hin.1
      (fun n => (hs n).2.2) hpp hvv⟩
  obtain ⟨s, hs, hfix⟩ := FixedPoint.kakutani (F := debreuProductMap Z) hSc hSv hSne
    (fun s hs => (auctioneerPrices_nonempty hk s.2).prod (hne s.1 hs.1))
    (fun s hs => (auctioneerPrices_convex s.2).prod (hv s.1 hs.1))
    (fun s hs y hy => ⟨hy.1.1, hZB s.1 hs.1 hy.2⟩) hgraph
  exact ⟨s.1, hs.1, s.2, hfix.2, fun i =>
    (coordinate_le_auctioneer_value hfix.1 i).trans (hw s.1 hs.1 s.2 hfix.2)⟩

end Kreps.GeneralEquilibrium
