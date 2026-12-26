/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.MaxminTheorem

/-!
# Cones of utility differences

Tools for the unanimity representation of Section 18.6 of Gilboa, *Theory of Decision under
Uncertainty*. For a relation on acts that satisfies Independence, `f ≽ g` only depends on the
direction of the difference of the utility vectors, so the relation is given by a convex cone of
functions on `S`.

* `closed_cone_priors`: a closed convex cone that contains the nonnegative functions but not the
  constant `-1` consists of the functions with nonnegative expected value for all priors in a
  closed convex set.
* `open_cone_priors`: the same for an open monotone cone and positive expected values.
* `prefCone u R`: the cone of a relation, and its properties under Independence.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-! ### Cones and priors -/

/-- The priors for which all functions of a set have nonnegative expected values. -/
def dualPriors [Fintype S] (K : Set (S → ℝ)) : Set (S → ℝ) :=
  {p | IsProbVector p ∧ ∀ φ ∈ K, 0 ≤ priorMean p φ}

theorem dualPriors_closed_convex [Fintype S] (K : Set (S → ℝ)) :
    IsClosed (dualPriors K) ∧ Convex ℝ (dualPriors K) := by
  constructor
  · have e : dualPriors K = {p | IsProbVector p} ∩ ⋂ φ ∈ K, {p | 0 ≤ priorMean p φ} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [e]
    exact isClosed_isProbVector.inter (isClosed_iInter fun φ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (priorMean_continuous φ))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, fun φ hφ => ?_⟩
    rw [priorMean_combo]
    exact add_nonneg (mul_nonneg ha (hp' φ hφ)) (mul_nonneg hb (hq' φ hφ))

/-- Nonnegative weights that are not all zero are normalized to a probability. -/
theorem normalize_weights [Fintype S] {w : S → ℝ} (h0 : ∀ s, 0 ≤ w s) (h1 : 0 < ∑ s, w s) :
    IsProbVector (fun s => w s / ∑ t, w t) ∧
      ∀ φ, priorMean (fun s => w s / ∑ t, w t) φ = (∑ s, φ s * w s) / ∑ t, w t := by
  refine ⟨⟨fun s => div_nonneg (h0 s) h1.le, ?_⟩, fun φ => ?_⟩
  · rw [← Finset.sum_div, div_self h1.ne']
  · rw [priorMean, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- **Closed cones**: a closed convex cone of functions that contains all nonnegative functions and
does not contain the constant `-1` is the set of functions with nonnegative expected value for all
priors in a nonempty closed convex set. -/
theorem closed_cone_priors [Fintype S] {K : Set (S → ℝ)}
    (hadd : ∀ φ ∈ K, ∀ ψ ∈ K, φ + ψ ∈ K) (hsmul : ∀ a : ℝ, 0 < a → ∀ φ ∈ K, a • φ ∈ K)
    (hpos : ∀ φ : S → ℝ, (∀ s, 0 ≤ φ s) → φ ∈ K) (hcl : IsClosed K)
    (hne : (fun _ => -1 : S → ℝ) ∉ K) : IsPriorSet (dualPriors K) ∧
      ∀ φ, φ ∈ K ↔ ∀ p ∈ dualPriors K, 0 ≤ priorMean p φ := by
  classical
  have hconv : Convex ℝ K := convex_iff_forall_pos.2 fun φ hφ ψ hψ a b ha hb _ =>
    hadd _ (hsmul a ha φ hφ) _ (hsmul b hb ψ hψ)
  have key : ∀ φ₀ ∉ K, ∃ p ∈ dualPriors K, priorMean p φ₀ < 0 := by
    intro φ₀ h0
    obtain ⟨g, c, h1, h2⟩ := geometric_hahn_banach_point_closed hconv hcl h0
    obtain ⟨w, hw⟩ := exists_weights g.toLinearMap
    have hw' : ∀ φ, g φ = ∑ s, φ s * w s := hw
    have hc : c < 0 := by simpa using h2 0 (hpos 0 fun _ => le_rfl)
    have h3 : ∀ φ ∈ K, 0 ≤ g φ := by
      intro φ hφ
      by_contra hn
      have hn' := not_le.1 hn
      have h4 := h2 _ (hsmul (c / g φ) (div_pos_of_neg_of_neg hc hn') φ hφ)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn'.ne] at h4
      exact lt_irrefl _ h4
    have hw0 : ∀ s, 0 ≤ w s := fun s => by
      have h4 := h3 (Pi.single s 1) (hpos _ fun t => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num)
      rw [hw'] at h4
      simpa [Pi.single_apply] using h4
    have hW : 0 < ∑ s, w s := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hw0 s) fun h => ?_
      have h4 : ∀ s, w s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hw0 s).1 h.symm s (Finset.mem_univ s)
      rw [hw'] at h1
      simp only [h4, mul_zero, Finset.sum_const_zero] at h1
      linarith
    obtain ⟨h4, h5⟩ := normalize_weights hw0 hW
    refine ⟨_, ⟨h4, fun φ hφ => ?_⟩, ?_⟩
    · rw [h5, ← hw']
      exact div_nonneg (h3 φ hφ) hW.le
    · rw [h5, ← hw']
      exact div_neg_of_neg_of_pos (h1.trans hc) hW
  obtain ⟨p, hp, -⟩ := key _ hne
  refine ⟨⟨⟨p, hp⟩, (dualPriors_closed_convex K).1, fun p hp => hp.1⟩, fun φ =>
    ⟨fun hφ p hp => hp.2 φ hφ, fun h => ?_⟩⟩
  by_contra hn
  obtain ⟨q, hq, hq'⟩ := key φ hn
  exact absurd (h q hq) (not_le.2 hq')

/-- **Open cones**: a convex cone of functions that is upward closed, contains the constant `1`,
does not contain `0` and contains with every function a uniformly smaller one is the set of
functions with positive expected value for all priors in a nonempty closed convex set. -/
theorem open_cone_priors [Fintype S] {K : Set (S → ℝ)}
    (hadd : ∀ φ ∈ K, ∀ ψ ∈ K, φ + ψ ∈ K) (hsmul : ∀ a : ℝ, 0 < a → ∀ φ ∈ K, a • φ ∈ K)
    (hmono : ∀ φ ∈ K, ∀ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → ψ ∈ K)
    (hone : (fun _ => 1 : S → ℝ) ∈ K) (hzero : (0 : S → ℝ) ∉ K)
    (hopen : ∀ φ ∈ K, ∃ e > 0, (fun s => φ s - e) ∈ K) : IsPriorSet (dualPriors K) ∧
      ∀ φ, φ ∈ K ↔ ∀ p ∈ dualPriors K, 0 < priorMean p φ := by
  classical
  have hconv : Convex ℝ K := convex_iff_forall_pos.2 fun φ hφ ψ hψ a b ha hb _ =>
    hadd _ (hsmul a ha φ hφ) _ (hsmul b hb ψ hψ)
  have hop : IsOpen K := by
    refine Metric.isOpen_iff.2 fun φ hφ => ?_
    obtain ⟨e, he, h⟩ := hopen φ hφ
    refine ⟨e, he, fun ψ hψ => hmono _ h ψ fun s => ?_⟩
    have h1 := (dist_le_pi_dist ψ φ s).trans_lt hψ
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have key : ∀ φ₀ ∉ K, ∃ p ∈ dualPriors K, priorMean p φ₀ ≤ 0 := by
    intro φ₀ h0
    obtain ⟨g, h1⟩ := geometric_hahn_banach_point_open hconv hop h0
    obtain ⟨w, hw⟩ := exists_weights g.toLinearMap
    have hw' : ∀ φ, g φ = ∑ s, φ s * w s := hw
    have h2 : ∀ φ ∈ K, ∀ a : ℝ, 0 < a → g φ₀ < a * g φ := fun φ hφ a ha => by
      have := h1 _ (hsmul a ha φ hφ)
      rwa [map_smul, smul_eq_mul] at this
    have h3 : ∀ φ ∈ K, 0 ≤ g φ := by
      intro φ hφ
      by_contra hn
      have hn' := neg_pos.2 (not_le.1 hn)
      have h4 := h2 φ hφ ((|g φ₀| + 1) / -g φ) (div_pos (by positivity) hn')
      have h5 : (|g φ₀| + 1) / -g φ * g φ = -(|g φ₀| + 1) := by
        have : g φ ≠ 0 := (not_le.1 hn).ne
        field_simp
      rw [h5] at h4
      linarith [neg_abs_le (g φ₀)]
    have h4 : g φ₀ ≤ 0 := by
      by_contra hn
      have hn' := not_le.1 hn
      have h5 := h2 _ hone 1 one_pos
      rw [one_mul] at h5
      have h6 := hn'.trans h5
      have h7 := h2 _ hone (g φ₀ / g fun _ => 1) (div_pos hn' h6)
      rw [div_mul_cancel₀ _ h6.ne'] at h7
      exact lt_irrefl _ h7
    have h1w : g (fun _ => 1) = ∑ s, w s := by simp [hw']
    have hw0 : ∀ s, 0 ≤ w s := by
      intro s
      by_contra hn
      have hn' := not_le.1 hn
      have hs := h3 _ hone
      rw [h1w] at hs
      let W : ℝ := ∑ s, w s
      have hW : 0 < W + 1 := add_pos_of_nonneg_of_pos hs one_pos
      have he : 0 < -w s / (2 * (W + 1)) := div_pos (neg_pos.2 hn') (by linarith)
      have h5 := h3 (fun t => (Pi.single s 1 : S → ℝ) t + -w s / (2 * (W + 1)))
        (hmono _ (hsmul _ he _ hone) _ fun t => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply]
          split_ifs <;> linarith)
      rw [hw'] at h5
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h5
      have h6 : -w s / (2 * (W + 1)) * W ≤ -w s / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
        nlinarith
      change 0 ≤ w s + -w s / (2 * (W + 1)) * W at h5
      linarith
    have hW : 0 < ∑ s, w s := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hw0 s) fun h => ?_
      have h5 : ∀ s, w s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hw0 s).1 h.symm s (Finset.mem_univ s)
      have h6 := h1 _ hone
      rw [hw', hw'] at h6
      simp only [h5, mul_zero, lt_self_iff_false] at h6
    obtain ⟨h5, h6⟩ := normalize_weights hw0 hW
    refine ⟨_, ⟨h5, fun φ hφ => ?_⟩, ?_⟩
    · rw [h6, ← hw']
      exact div_nonneg (h3 φ hφ) hW.le
    · rw [h6, ← hw']
      exact div_nonpos_of_nonpos_of_nonneg h4 hW.le
  obtain ⟨p, hp, -⟩ := key _ hzero
  refine ⟨⟨⟨p, hp⟩, (dualPriors_closed_convex K).1, fun p hp => hp.1⟩, fun φ =>
    ⟨fun hφ p hp => ?_, fun h => ?_⟩⟩
  · obtain ⟨e, he, h1⟩ := hopen φ hφ
    have h2 := hp.2 _ h1
    have h3 := priorMean_affine hp.1 φ 1 (-e)
    simp only [one_mul, ← sub_eq_add_neg] at h3
    rw [h3] at h2
    linarith
  · by_contra hn
    obtain ⟨q, hq, hq'⟩ := key φ hn
    exact absurd (h q hq) (not_lt.2 hq')

/-! ### Weights near the end points -/

/-- An open set of weights that contains `1` contains a weight in `(0, 1)`. -/
theorem exists_weight_near_one {U : Set Weight} (hU : IsOpen U) (h : (1 : Weight) ∈ U) :
    ∃ a ∈ U, 0 < a.val ∧ a.val < 1 := by
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hU 1 h
  have h1 := lt_min he one_pos
  have h2 := min_le_right e 1
  have h3 := min_le_left e 1
  refine ⟨⟨1 - min e 1 / 2, by linarith, by linarith⟩, hs ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |1 - min e 1 / 2 - 1| < e
    rw [abs_lt]
    constructor <;> linarith
  · dsimp only
    linarith
  · dsimp only
    linarith

/-- An open set of weights that contains `0` contains a weight in `(0, 1)`. -/
theorem exists_weight_near_zero {U : Set Weight} (hU : IsOpen U) (h : (0 : Weight) ∈ U) :
    ∃ a ∈ U, 0 < a.val ∧ a.val < 1 := by
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hU 0 h
  have h1 := lt_min he one_pos
  have h2 := min_le_right e 1
  have h3 := min_le_left e 1
  refine ⟨⟨min e 1 / 2, by linarith, by linarith⟩, hs ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |min e 1 / 2 - 0| < e
    rw [abs_lt]
    constructor <;> linarith
  · dsimp only
    linarith
  · dsimp only
    linarith

/-! ### The cone of a relation on acts -/

/-- The cone of the utility differences `k (u ∘ f - u ∘ g)` with `f ≽ g`. -/
def prefCone (u : X → ℝ) (R : Act S X → Act S X → Prop) : Set (S → ℝ) :=
  {φ | ∃ (k : ℝ) (f g : Act S X), 0 < k ∧ R f g ∧
    ∀ s, φ s = k * (utilityOf u f s - utilityOf u g s)}

variable {R : Act S X → Act S X → Prop} {u : X → ℝ}

theorem prefCone_smul {φ : S → ℝ} (h : φ ∈ prefCone u R) {a : ℝ} (ha : 0 < a) :
    a • φ ∈ prefCone u R := by
  obtain ⟨k, f, g, hk, hR, e⟩ := h
  exact ⟨a * k, f, g, mul_pos ha hk, hR, fun s => by
    rw [Pi.smul_apply, smul_eq_mul, e, mul_assoc]⟩

/-- **The cone determines the relation**: under Independence, and if acts with the same utility
vectors can be exchanged, `f ≽ g` iff the difference of the utility vectors is in the cone. -/
theorem prefCone_mem_iff (hI : ActIndependence R)
    (hE : ∀ f f' g g' : Act S X, utilityOf u f = utilityOf u f' → utilityOf u g = utilityOf u g' →
      R f g → R f' g') (f g : Act S X) :
    (fun s => utilityOf u f s - utilityOf u g s) ∈ prefCone u R ↔ R f g := by
  refine ⟨?_, fun h => ⟨1, f, g, one_pos, h, fun s => (one_mul _).symm⟩⟩
  rintro ⟨k, f', g', hk, hR, e⟩
  -- `a f + (1 - a) g'` and `a g + (1 - a) f'` have the same utility for `a = 1 / (1 + k)`
  have h1 : 0 < 1 + k := by linarith
  let a : Weight := ⟨1 / (1 + k), by positivity, (div_le_one h1).2 (by linarith)⟩
  have ha0 : 0 < a.val := one_div_pos.2 h1
  have ha1 : a.val < 1 := (div_lt_one h1).2 (by linarith)
  have hb0 : 0 < (Complement a).val := sub_pos.2 ha1
  have hb1 : (Complement a).val < 1 := sub_lt_self _ ha0
  have h2 : R (Mix a g f') (Mix a g g') := by
    rw [mix_swap a g f', mix_swap a g g']
    exact (hI f' g' g (Complement a) hb0 hb1).1 hR
  refine (hI f g g' a ha0 ha1).2 (hE _ _ _ _ ?_ rfl h2)
  rw [utilityOf_mix, utilityOf_mix]
  funext s
  have h3 := e s
  have h4 : 1 - a.val = k * a.val := by
    simp only [a]
    field_simp
    ring
  rw [h4]
  have h5 : utilityOf u f s = utilityOf u g s + k * (utilityOf u f' s - utilityOf u g' s) := by
    linarith
  rw [h5]
  ring

/-- Under Independence and transitivity the cone is closed under addition. -/
theorem prefCone_add (hI : ActIndependence R) (hT : TransitiveRel R) {φ ψ : S → ℝ}
    (h1 : φ ∈ prefCone u R) (h2 : ψ ∈ prefCone u R) : φ + ψ ∈ prefCone u R := by
  obtain ⟨k, f, g, hk, hR, e⟩ := h1
  obtain ⟨l, f', g', hl, hR', e'⟩ := h2
  have h1 : 0 < k + l := add_pos hk hl
  let a : Weight := ⟨k / (k + l), by positivity, (div_le_one h1).2 (by linarith)⟩
  have ha0 : 0 < a.val := div_pos hk h1
  have ha1 : a.val < 1 := (div_lt_one h1).2 (by linarith)
  have h3 : R (Mix a g f') (Mix a g g') := by
    rw [mix_swap a g f', mix_swap a g g']
    exact (hI f' g' g (Complement a) (sub_pos.2 ha1) (sub_lt_self _ ha0)).1 hR'
  refine ⟨k + l, Mix a f f', Mix a g g', h1, hT _ _ _ ((hI f g f' a ha0 ha1).1 hR) h3,
    fun s => ?_⟩
  rw [utilityOf_mix, utilityOf_mix, Pi.add_apply, e, e']
  simp only [a]
  field_simp
  ring

/-- Every function is a utility difference between an act and a constant act, up to scale; the
constant act can be chosen strictly between the constant acts of two outcomes. -/
theorem exists_act_difference [Finite S] {x y : X} (hxy : u y < u x) (φ ψ : S → ℝ) :
    ∃ (k : ℝ) (f g : Act S X) (P : SimpleLottery X), 0 < k ∧
      (∀ s, utilityOf u f s = k * φ s + ExpectedUtility u P) ∧
      (∀ s, utilityOf u g s = k * ψ s + ExpectedUtility u P) ∧
      u y < ExpectedUtility u P ∧ ExpectedUtility u P < u x := by
  obtain ⟨M, hM, hφ, hψ, -⟩ := exists_common_bound φ ψ 0
  obtain ⟨f, hf⟩ := exists_act_utility u x y hM hφ
  obtain ⟨g, hg⟩ := exists_act_utility u x y hM hψ
  obtain ⟨P, hP⟩ := exists_lottery_utility u x y (M := 1) (t := 0) one_pos (by simp)
  have hP' : ExpectedUtility u P = (u x + u y) / 2 := by rw [hP]; ring
  refine ⟨(u x - u y) / (2 * M), f, g, P, div_pos (sub_pos.2 hxy) (by linarith), fun s => ?_,
    fun s => ?_, ?_, ?_⟩
  · rw [hP', hf]
  · rw [hP', hg]
  · rw [hP']
    linarith
  · rw [hP']
    linarith

/-- Membership in the cone as a comparison of an act with a constant act. -/
theorem prefCone_mem_iff_const (hI : ActIndependence R)
    (hE : ∀ f f' g g' : Act S X, utilityOf u f = utilityOf u f' → utilityOf u g = utilityOf u g' →
      R f g → R f' g') {φ : S → ℝ} {k : ℝ} (hk : 0 < k) {f : Act S X} {P : SimpleLottery X}
    (hf : ∀ s, utilityOf u f s = k * φ s + ExpectedUtility u P) :
    φ ∈ prefCone u R ↔ R f (constAct S P) := by
  rw [← prefCone_mem_iff hI hE]
  have e : (fun s => utilityOf u f s - utilityOf u (constAct S P) s) = k • φ := by
    funext s
    rw [hf, Pi.smul_apply, smul_eq_mul]
    exact add_sub_cancel_right _ _
  rw [e]
  refine ⟨fun h => prefCone_smul h hk, fun h => ?_⟩
  have := prefCone_smul h (inv_pos.2 hk)
  rwa [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at this

end Gilboa.MaxminUtility
