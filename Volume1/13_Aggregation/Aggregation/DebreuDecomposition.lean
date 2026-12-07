/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ExcessDemand
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Debreu's preliminary decomposition

Kreps I, Problem 13.6, p. 328. The normalized price region has Euclidean norm one
and coordinates at least a positive epsilon. Compactness gives a constant positive
shift of every excess-demand coordinate. The prescribed components sum to the
original excess demand, satisfy Walras' law, and satisfy strict two-price revealed
preference for distinct normalized prices. The diagonal case disproves the literal
unqualified strict conclusion in part (c). This preliminary construction does not
establish the strict-convex-preference realization in Theorem 13.8.
-/

namespace Kreps.Aggregation
open Filter Topology
open scoped BigOperators

/-- Problem 13.6: the closed, Euclidean-normalized positive-price region. -/
def DebreuPriceRegion (k : ℕ) (ε : ℝ) : Set (Fin k → ℝ) :=
  {p | p ⬝ᵥ p = 1 ∧ ∀ i, ε ≤ p i}

/-- The dot-product normalization is exactly Euclidean unit norm, not the function supremum
norm. -/
theorem debreu_normalization_euclidean {k : ℕ} (p : Fin k → ℝ) :
    p ⬝ᵥ p = 1 ↔ ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  have he := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 p)
  simp only [pow_two] at he
  change ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin k))‖ *
    ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin k))‖ = p ⬝ᵥ p at he
  constructor
  · intro hp; nlinarith [norm_nonneg (WithLp.toLp 2 p)]
  · intro hp; rw [hp] at he; norm_num at he; exact he.symm

/-- A positive coordinate floor makes the normalized price region compact. -/
theorem debreuPriceRegion_compact {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsCompact (DebreuPriceRegion k ε) := by
  have hc : IsClosed (DebreuPriceRegion k ε) := by
    have he : IsClosed {p : Fin k → ℝ | p ⬝ᵥ p = 1} :=
      isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
    have hi : IsClosed {p : Fin k → ℝ | ∀ i, ε ≤ p i} := by
      have h := isClosed_iInter fun i : Fin k => isClosed_le
        (continuous_const : Continuous (fun _ : Fin k → ℝ => ε)) (continuous_apply i)
      convert h using 1
      ext p
      simp
    exact he.inter hi
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : Fin k → ℝ) 1)) hc
  intro p hp
  refine ⟨fun i => (hε.le.trans (hp.2 i)), fun i => ?_⟩
  have hi : p i * p i ≤ p ⬝ᵥ p :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (p j)) (Finset.mem_univ i)
  rw [hp.1] at hi
  change p i ≤ 1
  nlinarith

/-- Continuity on the compact price region supplies a constant shift making all coefficients
positive. -/
theorem debreu_positive_coefficients {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : (Fin k → ℝ) → Fin k → ℝ} (hz : ContinuousOn z (DebreuPriceRegion k ε)) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ DebreuPriceRegion k ε, ∀ i, 0 < z p i + a * p i := by
  obtain ⟨C, hC⟩ := (debreuPriceRegion_compact hε).exists_bound_of_continuousOn hz
  let R := max C 0
  have hR : 0 ≤ R := le_max_right _ _
  refine ⟨(R + 1) / ε, div_pos (by linarith) hε, ?_⟩
  intro p hp i
  have hb : |z p i| ≤ R := (norm_le_pi_norm (z p) i).trans ((hC p hp).trans (le_max_left _ _))
  have hm := mul_le_mul_of_nonneg_left (hp.2 i) (div_pos (by linarith : 0 < R + 1) hε).le
  rw [div_mul_cancel₀ _ hε.ne'] at hm
  linarith [(abs_le.mp hb).1]

/-- Problem 13.6: the prescribed coordinate component of excess demand. -/
noncomputable def debreuComponent {k : ℕ} (z p : Fin k → ℝ) (a : ℝ) (h : Fin k) :
    Fin k → ℝ := (z h + a * p h) • (Pi.single h 1 - p h • p)

/-- Continuous excess demand and shift give continuous coordinate components. -/
theorem debreu_component_continuous {k : ℕ} {S : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ} {a : (Fin k → ℝ) → ℝ}
    (hz : ContinuousOn z S) (ha : ContinuousOn a S) (h : Fin k) :
    ContinuousOn (fun p => debreuComponent (z p) p (a p) h) S := by
  unfold debreuComponent
  exact ((continuous_apply h).comp_continuousOn hz |>.add
    (ha.mul ((continuous_apply h).continuousOn))).smul
      (continuousOn_const.sub (((continuous_apply h).continuousOn).smul continuousOn_id))

/-- Problem 13.6(a): the coordinate components sum to the original Walras-law vector. -/
theorem problem_13_6a {k : ℕ} {p z : Fin k → ℝ} {a : ℝ}
    (hn : p ⬝ᵥ p = 1) (hw : p ⬝ᵥ z = 0) :
    ∑ h, debreuComponent z p a h = z := by
  ext i
  simp only [debreuComponent, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hsum : ∑ h, (z h + a * p h) * p h = a := by
    calc
      _ = p ⬝ᵥ z + a * (p ⬝ᵥ p) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = a := by rw [hn, hw]; ring
  calc
    (∑ h, (z h + a * p h) * ((Pi.single h 1 : Fin k → ℝ) i - p h * p i)) =
        (∑ h, (z h + a * p h) * (Pi.single h 1 : Fin k → ℝ) i) -
          (∑ h, (z h + a * p h) * p h) * p i := by
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = z i := by simp [Pi.single_apply, mul_ite, hsum]

/-- Problem 13.6(b): each coordinate component separately satisfies Walras' law. -/
theorem problem_13_6b {k : ℕ} {p : Fin k → ℝ} (hn : p ⬝ᵥ p = 1)
    (z : Fin k → ℝ) (a : ℝ) (h : Fin k) : p ⬝ᵥ debreuComponent z p a h = 0 := by
  simp [debreuComponent, dotProduct_smul, dotProduct_sub, hn]

/-- Distinct Euclidean unit vectors have dot product strictly below one. -/
theorem unit_price_dot_lt_one {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hne : p ≠ q) : p ⬝ᵥ q < 1 := by
  have hs : 0 < ∑ i, (p i - q i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have he : (∑ i, (p i - q i) ^ 2) = p ⬝ᵥ p + q ⬝ᵥ q - 2 * (p ⬝ᵥ q) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, hp, hq] at hs
  linarith

/-- Problem 13.6(c), corrected: distinct normalized prices satisfy strict revealed preference. -/
theorem problem_13_6c {k : ℕ} {p q z w : Fin k → ℝ} {a b : ℝ} (h : Fin k)
    (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hne : p ≠ q)
    (hpp : 0 < p h) (hqp : 0 < q h)
    (hz : 0 < z h + a * p h) (hw : 0 < w h + b * q h)
    (haff : q ⬝ᵥ debreuComponent z p a h ≤ 0) :
    0 < p ⬝ᵥ debreuComponent w q b h := by
  have hd := unit_price_dot_lt_one hp hq hne
  have he : q h ≤ p h * (p ⬝ᵥ q) := by
    simp only [debreuComponent, dotProduct_smul, dotProduct_sub, dotProduct_single,
      mul_one, smul_eq_mul] at haff
    rw [dotProduct_comm q p] at haff
    nlinarith
  have hqplt : q h < p h := he.trans_lt (mul_lt_of_lt_one_right hpp hd)
  have hs : 0 < p h - q h * (p ⬝ᵥ q) := by
    have hlt := mul_lt_of_lt_one_right hqp hd
    linarith
  simpa only [debreuComponent, dotProduct_smul, dotProduct_sub, dotProduct_single,
    mul_one, smul_eq_mul] using mul_pos hw hs

/-- At identical prices Walras' law contradicts the printed strict conclusion of Problem
13.6(c). -/
theorem problem_13_6c_needs_distinct_prices {k : ℕ} {p : Fin k → ℝ}
    (hp : p ⬝ᵥ p = 1) (z : Fin k → ℝ) (a : ℝ) (h : Fin k) :
    p ⬝ᵥ debreuComponent z p a h ≤ 0 ∧ ¬ 0 < p ⬝ᵥ debreuComponent z p a h := by
  rw [problem_13_6b hp]
  exact ⟨le_rfl, lt_irrefl _⟩

/-- The prescribed component sells every other good at strictly positive prices. -/
theorem debreu_component_other_negative {k : ℕ} {p z : Fin k → ℝ} {a : ℝ}
    {h j : Fin k} (hj : j ≠ h) (hhp : 0 < p h) (hjp : 0 < p j)
    (hc : 0 < z h + a * p h) : debreuComponent z p a h j < 0 := by
  simp only [debreuComponent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Pi.single_eq_of_ne hj, zero_sub]
  exact mul_neg_of_pos_of_neg hc (neg_neg_of_pos (mul_pos hhp hjp))

/-- The component buys its own good when another price coordinate is nonzero. -/
theorem debreu_component_own_positive {k : ℕ} {p z : Fin k → ℝ} {a : ℝ}
    (hn : p ⬝ᵥ p = 1) (h : Fin k) (hc : 0 < z h + a * p h)
    (hother : ∃ j, j ≠ h ∧ p j ≠ 0) : 0 < debreuComponent z p a h h := by
  classical
  obtain ⟨j, hj, hjp⟩ := hother
  have hs : 0 < ∑ i ∈ Finset.univ.erase h, p i * p i :=
    Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, mul_self_pos.mpr hjp⟩
  have he := Finset.add_sum_erase Finset.univ (fun i => p i * p i) (Finset.mem_univ h)
  change p h * p h + (∑ i ∈ Finset.univ.erase h, p i * p i) = p ⬝ᵥ p at he
  rw [hn] at he
  simp only [debreuComponent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same]
  exact mul_pos hc (by linarith)

/-- Problem 13.6, assembled: primitive continuity and Walras' law yield the prescribed
decomposition and corrected revealed preference. -/
theorem problem_13_6 {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : (Fin k → ℝ) → Fin k → ℝ} (hz : ContinuousOn z (DebreuPriceRegion k ε))
    (hW : ∀ p ∈ DebreuPriceRegion k ε, p ⬝ᵥ z p = 0) :
    ∃ a : ℝ, 0 < a ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∀ h, 0 < z p h + a * p h) ∧
      (∀ h, ContinuousOn (fun p => debreuComponent (z p) p a h) (DebreuPriceRegion k ε)) ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∑ h, debreuComponent (z p) p a h = z p) ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∀ h, p ⬝ᵥ debreuComponent (z p) p a h = 0) ∧
      (∀ p ∈ DebreuPriceRegion k ε, ∀ q ∈ DebreuPriceRegion k ε, p ≠ q → ∀ h,
        q ⬝ᵥ debreuComponent (z p) p a h ≤ 0 →
          0 < p ⬝ᵥ debreuComponent (z q) q a h) := by
  obtain ⟨a, ha, hc⟩ := debreu_positive_coefficients hε hz
  refine ⟨a, ha, hc, fun h => debreu_component_continuous hz continuousOn_const h,
    fun p hp => problem_13_6a hp.1 (hW p hp),
    fun p hp h => problem_13_6b hp.1 (z p) a h, ?_⟩
  intro p hp q hq hne h hAff
  exact problem_13_6c h hp.1 hq.1 hne (hε.trans_le (hp.2 h))
    (hε.trans_le (hq.2 h)) (hc p hp h) (hc q hq h) hAff

end Kreps.Aggregation
