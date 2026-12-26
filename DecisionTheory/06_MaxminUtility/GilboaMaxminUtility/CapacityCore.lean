/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.Comonotonicity
import GilboaMaxminUtility.Priors
import TopkisConvexGames.CoreGreedy

/-!
# Convex games and the core

Gilboa, *Theory of Decision under Uncertainty*, Section 18.1 (pp. 225-226).

* Convexity of a set function is equivalent to increasing marginal contributions of coalitions.
* `priorCore v` is the core of a non-additive probability `v`, the set of probabilities `p` with
  `p(A) ≥ v(A)` for all events `A`. For a capacity it is the core of the game `v` in the sense of
  `Supermodularity/08_ConvexGames`.
* Shapley: a convex game has a nonempty core.
* Schmeidler (1986): `v` is convex iff its core is nonempty and the Choquet integral of every
  function is its minimal expected value over the core. This is stated for games with `v(∅) = 0`,
  whose core may contain vectors with negative components, and for capacities.
* For a concave `v` the Choquet integral is a maximum over the probabilities below `v` (p. 228).
-/

namespace Gilboa.MaxminUtility

open Gilboa.ChoquetUtility Topkis.ConvexGames

variable {S : Type*}

/-- **Convexity as increasing marginal contributions** (Gilboa, p. 225): `v(A) + v(B) ≤ v(A ∪ B) +
v(A ∩ B)` for all events iff `v(T ∪ W) - v(T) ≥ v(R ∪ W) - v(R)` whenever `R ⊆ T` and `W` is
disjoint from `T`. -/
theorem claim_18_1_marginal [DecidableEq S] {v : Finset S → ℝ} :
    (∀ A B : Finset S, v A + v B ≤ v (A ∪ B) + v (A ∩ B)) ↔
      ∀ W R T : Finset S, R ⊆ T → Disjoint W T → v (R ∪ W) - v R ≤ v (T ∪ W) - v T := by
  constructor
  · intro h W R T hRT hWT
    have h1 := h T (R ∪ W)
    have e1 : T ∪ (R ∪ W) = T ∪ W := by
      rw [← Finset.union_assoc, Finset.union_eq_left.2 hRT]
    have e2 : T ∩ (R ∪ W) = R := by
      rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.2 hRT,
        Finset.disjoint_iff_inter_eq_empty.1 hWT.symm, Finset.union_empty]
    rw [e1, e2] at h1
    linarith
  · intro h A B
    have h1 := h (B \ A) (A ∩ B) A Finset.inter_subset_left Finset.sdiff_disjoint
    have e1 : A ∩ B ∪ B \ A = B := by
      ext s
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [e1, Finset.union_sdiff_self_eq_union] at h1
    linarith

/-- Convex games in the sense of Topkis are the set functions with `v(∅) = 0` that satisfy the
inequality of p. 225. -/
theorem isConvexGame_iff [DecidableEq S] {v : Finset S → ℝ} : IsConvexGame v ↔
    v ∅ = 0 ∧ ∀ A B : Finset S, v A + v B ≤ v (A ∪ B) + v (A ∩ B) :=
  ⟨fun h => ⟨h.empty, convexGame_union_inter h⟩, fun h => ⟨h.1, fun A _ B _ => h.2 A B⟩⟩

variable [Fintype S]

/-- The **core** of a non-additive probability (Gilboa, p. 225): the probabilities `p` with
`p(A) ≥ v(A)` for every event `A`. -/
def priorCore (v : Finset S → ℝ) : Set (S → ℝ) :=
  {p | IsProbVector p ∧ ∀ A : Finset S, v A ≤ probSet p A}

/-- For a capacity the core is the core of the game: nonnegativity follows from `v ≥ 0`, and
`p(S) = v(S)` is `p(S) = 1`. -/
theorem priorCore_eq_core {v : Finset S → ℝ} (h : IsCapacity v) : priorCore v = core v := by
  ext p
  rw [mem_core, h.univ]
  refine ⟨fun hp => ⟨hp.1.total, hp.2⟩, fun hp => ⟨⟨fun s => ?_, hp.1⟩, hp.2⟩⟩
  have := hp.2 {s}
  rw [Finset.sum_singleton] at this
  exact (h.mem_Icc {s}).1.trans this

theorem priorCore_isPriorSet {v : Finset S → ℝ} (h : (priorCore v).Nonempty) :
    IsPriorSet (priorCore v) := by
  refine ⟨h, ?_, fun p hp => hp.1⟩
  have e : priorCore v = {p | IsProbVector p} ∩ ⋂ A : Finset S, {p | v A ≤ probSet p A} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [e]
  refine isClosed_isProbVector.inter (isClosed_iInter fun A => isClosed_le continuous_const ?_)
  unfold probSet
  fun_prop

theorem priorCore_convex (v : Finset S → ℝ) : Convex ℝ (priorCore v) := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
  refine ⟨isProbVector_combo hp hq ha hb hab, fun A => ?_⟩
  have e : probSet (a • p + b • q) A = a * probSet p A + b * probSet q A := by
    simp only [probSet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hp' A) ha
  have h2 := mul_le_mul_of_nonneg_left (hq' A) hb
  have h3 : v A = a * v A + b * v A := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Shapley: a convex game has a nonempty core** (Gilboa, p. 225). -/
theorem claim_18_1_shapley [DecidableEq S] {v : Finset S → ℝ} (h : IsConvexGame v) :
    (core v).Nonempty := theorem_5_2_1_b h

/-- The Choquet integral of the sum of two indicator functions. -/
theorem choquet_two_indicators [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0)
    (A B : Finset S) : choquet v (fun s => (if s ∈ A then 1 else 0) + if s ∈ B then 1 else 0) =
      v (A ∪ B) + v (A ∩ B) := by
  have e : (fun s => (if s ∈ A then (1 : ℝ) else 0) + if s ∈ B then 1 else 0) =
      fun s => (if s ∈ A ∪ B then 1 else 0) + if s ∈ A ∩ B then 1 else 0 := by
    funext s
    by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B <;> simp [h1, h2]
  have hc : Comonotonic (fun s => if s ∈ A ∪ B then (1 : ℝ) else 0)
      fun s => if s ∈ A ∩ B then (1 : ℝ) else 0 := by
    rintro ⟨s, t, h1, h2⟩
    by_cases ht : t ∈ A ∩ B
    · have : t ∈ A ∪ B := Finset.mem_union_left _ (Finset.mem_inter.1 ht).1
      simp only [this, ↓reduceIte] at h1
      split_ifs at h1 <;> norm_num at h1
    · simp only [ht, ↓reduceIte] at h2
      split_ifs at h2 <;> norm_num at h2
  rw [e, claim_16_3_comonotonic_additive h0 hc, choquet_indicator h0, choquet_indicator h0]

/-- The Choquet integral with respect to a convex game is the least total weight over the core. -/
theorem choquet_isLeast_core [DecidableEq S] {v : Finset S → ℝ} (h : IsConvexGame v)
    (φ : S → ℝ) : IsLeast ((fun p => priorMean p φ) '' core v) (choquet v φ) := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm φ
  rw [choquet_eq_greedy h.empty hπ]
  refine ⟨⟨_, theorem_5_2_1_a h π, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 := core_weighted_max h.empty (r := fun s => -φ s) (π := π)
    (fun i j hij => neg_le_neg (hπ hij)) hp
  simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h1
  exact h1

/-- **Schmeidler (1986)** (Gilboa, p. 226), for games with `v(∅) = 0`: `v` is convex if and only if
its core is nonempty and `∫ φ dv = min_{p ∈ Core(v)} ∫ φ dp` for every `φ : S → ℝ`. -/
theorem claim_18_1_schmeidler_game [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) :
    IsConvexGame v ↔ (core v).Nonempty ∧
      ∀ φ, IsLeast ((fun p => priorMean p φ) '' core v) (choquet v φ) := by
  refine ⟨fun h => ⟨claim_18_1_shapley h, choquet_isLeast_core h⟩, fun ⟨_, h⟩ => ?_⟩
  refine isConvexGame_iff.2 ⟨h0, fun A B => ?_⟩
  obtain ⟨p, hp, e⟩ := (h fun s => (if s ∈ A then 1 else 0) + if s ∈ B then 1 else 0).1
  dsimp only at e
  rw [choquet_two_indicators h0, priorMean_add p (fun s => if s ∈ A then 1 else 0)
    fun s => if s ∈ B then 1 else 0, priorMean_indicator, priorMean_indicator] at e
  rw [← e]
  exact add_le_add ((mem_core.1 hp).2 A) ((mem_core.1 hp).2 B)

/-- **Schmeidler (1986)** (Gilboa, p. 226), for a non-additive probability: `v` is convex if and
only if (i) its core is nonempty and (ii) the Choquet integral of every `φ : S → ℝ` is the minimal
expected value of `φ` over the core. -/
theorem claim_18_1_schmeidler [DecidableEq S] {v : Finset S → ℝ} (hv : IsCapacity v) :
    IsConvexGame v ↔ (priorCore v).Nonempty ∧ ∀ φ, choquet v φ = minExp (priorCore v) φ := by
  rw [claim_18_1_schmeidler_game hv.empty, ← priorCore_eq_core hv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ => (h2 φ).csInf_eq.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ => by
      rw [h2]
      exact claim_18_2_min_attained (priorCore_isPriorSet h1) φ⟩

/-! ### Concave set functions -/

/-- The Choquet integral is odd in the set function. -/
theorem choquet_neg_set {v : Finset S → ℝ} (h0 : v ∅ = 0) (φ : S → ℝ) :
    choquet (fun A => -v A) φ = -choquet v φ := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm φ
  rw [choquet_eq_greedy h0 hπ, choquet_eq_greedy (by simp [h0]) hπ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [greedy]
  ring

/-- **Concave non-additive probabilities** (Gilboa, p. 228): if `v(A ∪ B) + v(A ∩ B) ≤ v(A) + v(B)`
for all events, the Choquet integral is the maximal expected value over the probabilities that are
nowhere above `v`. -/
theorem claim_18_2_concave [DecidableEq S] {v : Finset S → ℝ} (hv : IsCapacity v)
    (h : ∀ A B : Finset S, v (A ∪ B) + v (A ∩ B) ≤ v A + v B) (φ : S → ℝ) :
    IsGreatest ((fun p => priorMean p φ) '' {p | IsProbVector p ∧ ∀ A, probSet p A ≤ v A})
      (choquet v φ) := by
  have h1 : IsConvexGame fun A => -v A :=
    isConvexGame_iff.2 ⟨by simp [hv.empty], fun A B => by linarith [h A B]⟩
  have h2 := choquet_isLeast_core h1 φ
  rw [choquet_neg_set hv.empty] at h2
  have hneg : ∀ p : S → ℝ, priorMean (-p) φ = -priorMean p φ := fun p => by
    simp [priorMean]
  constructor
  · obtain ⟨q, hq, e⟩ := h2.1
    rw [mem_core] at hq
    have hq2 : ∀ A : Finset S, probSet (-q) A ≤ v A := fun A => by
      have := hq.2 A
      simp only [probSet, Pi.neg_apply, Finset.sum_neg_distrib]
      linarith
    have hq1 : ∑ s, (-q) s = 1 := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, hq.1, hv.univ, neg_neg]
    refine ⟨-q, ⟨⟨fun s => ?_, hq1⟩, hq2⟩, ?_⟩
    · have h3 := hq2 (Finset.univ.erase s)
      have h4 := (hv.mem_Icc (Finset.univ.erase s)).2
      have h5 := Finset.add_sum_erase Finset.univ (-q) (Finset.mem_univ s)
      rw [probSet] at h3
      linarith
    · dsimp only at e ⊢
      rw [hneg, e, neg_neg]
  · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    have h3 : -p ∈ core fun A => -v A := by
      rw [mem_core]
      refine ⟨by simp only [Pi.neg_apply, Finset.sum_neg_distrib, hp.total, hv.univ],
        fun A => ?_⟩
      have := hp' A
      simp only [probSet] at this
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      linarith
    have h4 := h2.2 ⟨-p, h3, rfl⟩
    dsimp only at h4 ⊢
    rw [hneg] at h4
    linarith

end Gilboa.MaxminUtility
