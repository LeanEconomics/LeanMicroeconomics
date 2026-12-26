/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.ChoquetComparison

/-!
# Sets of probabilities that are not cores

Gilboa, *Theory of Decision under Uncertainty*, Section 18.2 (pp. 227-228), on three states.

* `C₁ = {2 p₁ ≥ p₂}` is given by one linear inequality, but it is not the core of any set
  function.
* `C₂` is a disc around `(1/2, 1/2, 0)`. It cannot be described by finitely many linear
  inequalities, weak or strict, so it is not a core. As printed, with a strict inequality, `C₂` is
  not closed; the statements are proved for both versions.
* `C₃` is the set where the sum of the squared distances to `(1/2, 1/2, 0)` and `(0, 1/2, 1/2)` is
  below a bound. This sum is never below `1/4`, so with the printed bound `.1` the set is empty.
  For bounds between `1/4` and `3/8`, for example `.3`, it is a disc and the claims hold.

The states `1, 2, 3` of the book are `0, 1, 2` here.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility Topkis.ConvexGames

/-! ### Sets described by finitely many inequalities -/

variable {S : Type*} [Fintype S]

/-- A set of probabilities that is **described by finitely many linear inequalities**, weak ones
`∫ φ dp ≥ c` for `(φ, c) ∈ W` and strict ones `∫ φ dp > c` for `(φ, c) ∈ W'`
(Gilboa, p. 228). -/
def FinitelyDescribed (C : Set (S → ℝ)) : Prop :=
  ∃ W W' : Finset ((S → ℝ) × ℝ), C = {p | IsProbVector p ∧ (∀ i ∈ W, i.2 ≤ priorMean p i.1) ∧
    ∀ i ∈ W', i.2 < priorMean p i.1}

/-- The core of any set function is described by finitely many inequalities, one for each
event. -/
theorem priorCore_finitelyDescribed (v : Finset S → ℝ) : FinitelyDescribed (priorCore v) := by
  classical
  refine ⟨Finset.univ.image fun A : Finset S => (fun s => if s ∈ A then 1 else 0, v A), ∅, ?_⟩
  ext p
  simp only [priorCore, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.notMem_empty, false_imp_iff, implies_true, and_true]
  refine and_congr_right fun _ => ⟨?_, fun h A => ?_⟩
  · rintro h _ ⟨A, rfl⟩
    rw [priorMean_indicator]
    exact h A
  · have := h _ ⟨A, rfl⟩
    rwa [priorMean_indicator] at this

/-- **A criterion**: if for every `n` there are `n` probabilities outside `C` such that all
midpoints of two different ones are in `C`, then finitely many inequalities do not describe `C`.
Two of the points would violate the same inequality, and then their midpoint violates it. -/
theorem not_finitelyDescribed {C : Set (S → ℝ)} (h : ∀ n : ℕ, ∃ x : Fin n → S → ℝ,
    (∀ i, IsProbVector (x i) ∧ x i ∉ C) ∧
      ∀ i j, i ≠ j → (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x j ∈ C) : ¬ FinitelyDescribed C := by
  classical
  rintro ⟨W, W', hW⟩
  obtain ⟨x, h1, h2⟩ := h ((W.disjSum W').card + 1)
  have key : ∀ i, ∃ k ∈ W.disjSum W', Sum.elim (fun k => priorMean (x i) k.1 < k.2)
      (fun k => priorMean (x i) k.1 ≤ k.2) k := by
    intro i
    by_contra hn
    push Not at hn
    refine (h1 i).2 ?_
    rw [hW]
    refine ⟨(h1 i).1, fun k hk => not_lt.1 ?_, fun k hk => not_le.1 ?_⟩
    · exact hn (Sum.inl k) (Finset.inl_mem_disjSum.2 hk)
    · exact hn (Sum.inr k) (Finset.inr_mem_disjSum.2 hk)
  choose k hk hk' using key
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin ((W.disjSum W').card + 1)))) (t := W.disjSum W')
    (by simp) (f := k) fun i _ => hk i
  have h3 := h2 i j hij
  rw [hW] at h3
  obtain ⟨-, h4, h5⟩ := h3
  have h6 := hk' i
  have h7 := hk' j
  rw [← e] at h7
  have h8 := hk i
  generalize k i = l at h6 h7 h8
  rcases l with l | l
  · have h9 := h4 l (Finset.inl_mem_disjSum.1 h8)
    rw [priorMean_combo] at h9
    simp only [Sum.elim_inl] at h6 h7
    linarith
  · have h9 := h5 l (Finset.inr_mem_disjSum.1 h8)
    rw [priorMean_combo] at h9
    simp only [Sum.elim_inr] at h6 h7
    linarith

/-- The square of the Euclidean distance. -/
def sqDist (p q : S → ℝ) : ℝ := ∑ s, (p s - q s) ^ 2

theorem sqDist_continuous (q : S → ℝ) : Continuous fun p => sqDist p q := by
  unfold sqDist
  fun_prop

/-- Balls are convex. -/
theorem sqDist_combo_le (p p' q : S → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sqDist (a • p + b • p') q ≤ a * sqDist p q + b * sqDist p' q := by
  simp only [sqDist, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p s - p' s))]

/-! ### Discs on three states -/

/-- The second coordinate of the points of the unit circle used below. -/
noncomputable def arcHeight (t : ℝ) : ℝ := √((1 - 2 * t ^ 2) / 6)

/-- Points of the unit circle in the plane of vectors with sum zero. -/
noncomputable def arcPoint (t : ℝ) : Fin 3 → ℝ :=
  ![t - arcHeight t, -t - arcHeight t, 2 * arcHeight t]

theorem arcPoint_apply (t : ℝ) : arcPoint t 0 = t - arcHeight t ∧
    arcPoint t 1 = -t - arcHeight t ∧ arcPoint t 2 = 2 * arcHeight t := ⟨rfl, rfl, rfl⟩

theorem arcHeight_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 ≤ arcHeight t ∧ arcHeight t ≤ 1 / 2 ∧ 6 * arcHeight t ^ 2 = 1 - 2 * t ^ 2 := by
  have h2 : 0 ≤ (1 - 2 * t ^ 2) / 6 := by nlinarith
  have h3 := Real.sq_sqrt h2
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · refine (Real.sqrt_le_left (by norm_num)).2 ?_
    nlinarith
  · rw [arcHeight, h3]
    ring

/-- **A disc is not described by finitely many inequalities**: `D` contains the probabilities at
distance less than `ρ` from `c`, all its points have distance at most `ρ`, and the plane near `c`
contains enough probabilities. -/
theorem disc_not_finitelyDescribed {c : Fin 3 → ℝ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 4)
    (hc : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 / 4 → 0 ≤ t → t ≤ 1 / 2 → IsProbVector (c + r • arcPoint t))
    {D : Set (Fin 3 → ℝ)} (hD : ∀ p, IsProbVector p → sqDist p c < ρ ^ 2 → p ∈ D)
    (hD' : ∀ p ∈ D, sqDist p c ≤ ρ ^ 2) : ¬ FinitelyDescribed D := by
  refine not_finitelyDescribed fun n => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  let t : Fin n → ℝ := fun i => (i : ℝ) / (2 * (n + 1))
  have ht0 : ∀ i, 0 ≤ t i := fun i => by positivity
  have ht1 : ∀ i, t i ≤ 1 / 2 := fun i => by
    have : (i : ℝ) ≤ n + 1 := by
      have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
      linarith
    simp only [t]
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  let δ : ℝ := 1 / (8 * (n + 1) ^ 2)
  have hδ : 0 < δ := by positivity
  have hsep : ∀ i j, i ≠ j → 2 * δ ≤ (t i - t j) ^ 2 := by
    intro i j hij
    have h2 : (1 : ℝ) ≤ ((i : ℝ) - j) ^ 2 := by
      have h3 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := fun h => hij (Fin.ext (by omega))
      have h4 : (1 : ℤ) ≤ (((i : ℕ) : ℤ) - (j : ℕ)) ^ 2 := by
        have := sq_pos_of_ne_zero h3
        omega
      exact_mod_cast h4
    have e : (t i - t j) ^ 2 = ((i : ℝ) - j) ^ 2 * (2 * δ) := by
      simp only [t, δ]
      field_simp
      ring
    rw [e]
    nlinarith
  -- a radius slightly above `ρ`
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r, ρ < r ∧ r ≤ 1 / 4 ∧ r ^ 2 * (1 - δ) < ρ ^ 2 := by
    refine ⟨min (ρ * (1 + δ / 2)) (1 / 4), lt_min (by nlinarith) h1, min_le_right _ _, ?_⟩
    have hδ1 : δ ≤ 1 / 8 := by
      simp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h3 : min (ρ * (1 + δ / 2)) (1 / 4) ^ 2 ≤ (ρ * (1 + δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (le_min (by positivity) (by norm_num)) (min_le_left _ _) 2
    have h4 : (ρ * (1 + δ / 2)) ^ 2 * (1 - δ) = ρ ^ 2 - ρ ^ 2 * (3 / 4 * δ ^ 2 + δ ^ 3 / 4) := by
      ring
    have h5 : 0 < ρ ^ 2 * (3 / 4 * δ ^ 2 + δ ^ 3 / 4) := by positivity
    have h6 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 1 - δ)
    linarith
  have hr : 0 < r := h0.trans hr0
  refine ⟨fun i => c + r • arcPoint (t i), fun i => ⟨hc r _ hr.le hr1 (ht0 i) (ht1 i), fun h => ?_⟩,
    fun i j hij => hD _ (isProbVector_combo (hc r _ hr.le hr1 (ht0 i) (ht1 i))
      (hc r _ hr.le hr1 (ht0 j) (ht1 j)) (by norm_num) (by norm_num) (by norm_num)) ?_⟩
  · have h2 := hD' _ h
    obtain ⟨-, -, h3⟩ := arcHeight_facts (ht0 i) (ht1 i)
    have e : sqDist (c + r • arcPoint (t i)) c =
        r ^ 2 * (2 * t i ^ 2 + 6 * arcHeight (t i) ^ 2) := by
      simp only [sqDist, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        arcPoint_apply]
      ring
    rw [e, h3] at h2
    nlinarith
  · obtain ⟨-, -, h3⟩ := arcHeight_facts (ht0 i) (ht1 i)
    obtain ⟨-, -, h4⟩ := arcHeight_facts (ht0 j) (ht1 j)
    have h5 := hsep i j hij
    have e : sqDist ((1 / 2 : ℝ) • (c + r • arcPoint (t i)) +
        (1 / 2 : ℝ) • (c + r • arcPoint (t j))) c =
        r ^ 2 * (1 - (t i - t j) ^ 2 / 2 - 3 / 2 * (arcHeight (t i) - arcHeight (t j)) ^ 2) := by
      have e1 : sqDist ((1 / 2 : ℝ) • (c + r • arcPoint (t i)) +
          (1 / 2 : ℝ) • (c + r • arcPoint (t j))) c = r ^ 2 *
          ((2 * t i ^ 2 + 6 * arcHeight (t i) ^ 2) / 2 +
            (2 * t j ^ 2 + 6 * arcHeight (t j) ^ 2) / 2 -
            (t i - t j) ^ 2 / 2 - 3 / 2 * (arcHeight (t i) - arcHeight (t j)) ^ 2) := by
        simp only [sqDist, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          arcPoint_apply]
        ring
      rw [e1, h3, h4]
      ring
    rw [e]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)) hr2
    nlinarith [sq_nonneg (arcHeight (t i) - arcHeight (t j))]

/-! ### The number of parameters -/

/-- **A game on three states has six free numbers** (Gilboa, p. 227): there are `2 ^ 3 = 8` events,
and a non-additive probability is determined by its values at the six events other than `∅`
and `S`. -/
theorem claim_18_2_six_numbers : Fintype.card (Finset (Fin 3)) = 8 ∧
    (Finset.univ.filter fun A : Finset (Fin 3) => A ≠ ∅ ∧ A ≠ Finset.univ).card = 6 ∧
    ∀ v w : Finset (Fin 3) → ℝ, IsCapacity v → IsCapacity w →
      (∀ A, A ≠ ∅ → A ≠ Finset.univ → v A = w A) → v = w := by
  refine ⟨by decide, by decide, fun v w hv hw h => funext fun A => ?_⟩
  by_cases h1 : A = ∅
  · rw [h1, hv.empty, hw.empty]
  by_cases h2 : A = Finset.univ
  · rw [h2, hv.univ, hw.univ]
  exact h A h1 h2

/-! ### The set `C₁` -/

/-- The set `C₁` (Gilboa, p. 227): `2 p₁ ≥ p₂`. -/
def priorsC1 : Set (Fin 3 → ℝ) := {p | IsProbVector p ∧ p 1 ≤ 2 * p 0}

theorem priorsC1_isPriorSet : IsPriorSet priorsC1 ∧ Convex ℝ priorsC1 := by
  refine ⟨⟨⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, by norm_num⟩, ?_,
    fun p hp => hp.1⟩, ?_⟩
  · exact isClosed_isProbVector.inter
      (isClosed_le (continuous_apply 1) (continuous_const.mul (continuous_apply 0)))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hp' ha
    have h2 := mul_le_mul_of_nonneg_left hq' hb
    linarith

/-- **`C₁` is given by a linear inequality but it is not a core** (Gilboa, p. 227), of any set
function `v`: the probability `(0, 2/3, 1/3)` satisfies all constraints of the form `p(A) ≥ α`
that hold on `C₁`, but it is not in `C₁`. -/
theorem claim_18_2_C1 : FinitelyDescribed priorsC1 ∧
    ∀ v : Finset (Fin 3) → ℝ, priorsC1 ≠ priorCore v := by
  constructor
  · refine ⟨{(![2, -1, 0], 0)}, ∅, ?_⟩
    ext p
    simp only [priorsC1, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Finset.notMem_empty,
      false_imp_iff, implies_true, and_true]
    refine and_congr_right fun _ => ?_
    have e : priorMean p ![2, -1, 0] = 2 * p 0 - p 1 := by
      simp [priorMean, Fin.sum_univ_three]
      ring
    rw [e]
    exact sub_nonneg.symm
  · intro v hv
    have hprob : ∀ p : Fin 3 → ℝ, 0 ≤ p 0 → 0 ≤ p 1 → 0 ≤ p 2 → p 0 + p 1 + p 2 = 1 →
        IsProbVector p := fun p h0 h1 h2 h3 =>
      ⟨fun s => by fin_cases s <;> assumption, by rw [Fin.sum_univ_three, h3]⟩
    have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ priorCore v := by
      rw [← hv]
      exact ⟨hprob _ (by simp) (by simp) (by simp) (by simp), by simp⟩
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ priorCore v := by
      rw [← hv]
      exact ⟨hprob _ (by simp) (by simp) (by simp) (by simp), by simp⟩
    have h3 : (![1 / 3, 2 / 3, 0] : Fin 3 → ℝ) ∈ priorCore v := by
      rw [← hv]
      exact ⟨hprob _ (by norm_num) (by norm_num) (by simp) (by norm_num), by norm_num⟩
    have h4 : (![0, 2 / 3, 1 / 3] : Fin 3 → ℝ) ∈ priorCore v := by
      refine ⟨hprob _ (by simp) (by norm_num) (by norm_num) (by norm_num), fun A => ?_⟩
      have a1 := h1.2 A
      have a2 := h2.2 A
      have a3 := h3.2 A
      have e : ∀ p : Fin 3 → ℝ, probSet p A = (if 0 ∈ A then p 0 else 0) +
          (if 1 ∈ A then p 1 else 0) + if 2 ∈ A then p 2 else 0 := fun p => by
        rw [probSet, ← Fin.sum_univ_three fun s => if s ∈ A then p s else 0, Finset.sum_ite_mem,
          Finset.univ_inter]
      rw [e] at a1 a2 a3 ⊢
      by_cases b0 : (0 : Fin 3) ∈ A <;> by_cases b1 : (1 : Fin 3) ∈ A <;>
        by_cases b2 : (2 : Fin 3) ∈ A <;> simp [b0, b1, b2] at a1 a2 a3 ⊢ <;> linarith
    rw [← hv] at h4
    have := h4.2
    norm_num at this

/-- **Conditional probabilities** (Gilboa, p. 227): knowing `p({1} | {1, 2}) ≥ 1/3` is the
constraint `2 p₁ ≥ p₂`. -/
theorem claim_18_2_conditional {p : Fin 3 → ℝ} (h : 0 < probSet p {0, 1}) :
    1 / 3 ≤ probSet p {0} / probSet p {0, 1} ↔ p 1 ≤ 2 * p 0 := by
  rw [div_le_div_iff₀ (by norm_num) h]
  simp only [probSet, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  constructor <;> intro h <;> linarith

/-! ### The set `C₂` -/

/-- The set `C₂` as printed (Gilboa, p. 228): the probabilities at Euclidean distance less than
`.2` from `(1/2, 1/2, 0)`. -/
def priorsC2 : Set (Fin 3 → ℝ) := {p | IsProbVector p ∧ √(sqDist p ![1 / 2, 1 / 2, 0]) < 1 / 5}

/-- The set `C₂` with a weak inequality, so that it is closed as p. 227 requires. -/
def priorsC2Closed : Set (Fin 3 → ℝ) :=
  {p | IsProbVector p ∧ √(sqDist p ![1 / 2, 1 / 2, 0]) ≤ 1 / 5}

theorem centre_C2_facts : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 / 4 → 0 ≤ t → t ≤ 1 / 2 →
    IsProbVector ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) + r • arcPoint t) := by
  intro r t hr hr' ht ht'
  obtain ⟨h1, h2, -⟩ := arcHeight_facts ht ht'
  have h3 := mul_nonneg hr h1
  have h4 : r * arcHeight t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' h2 h1 (by norm_num)
  have h5 := mul_nonneg hr ht
  have h6 : r * t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' ht' ht (by norm_num)
  constructor
  · intro s
    fin_cases s <;> simp [arcPoint] <;> nlinarith
  · simp [Fin.sum_univ_three, arcPoint]
    ring

/-- **`C₂` cannot be described by finitely many inequalities** (Gilboa, p. 228), as printed and
with a weak inequality; in particular it is not a core. -/
theorem claim_18_2_C2 : ¬ FinitelyDescribed priorsC2 ∧ ¬ FinitelyDescribed priorsC2Closed ∧
    ∀ v : Finset (Fin 3) → ℝ, priorsC2 ≠ priorCore v ∧ priorsC2Closed ≠ priorCore v := by
  have h1 : ¬ FinitelyDescribed priorsC2 :=
    disc_not_finitelyDescribed (ρ := 1 / 5) (by norm_num) (by norm_num) centre_C2_facts
      (fun p hp h => ⟨hp, (Real.sqrt_lt' (by norm_num)).2 h⟩)
      fun p hp => ((Real.sqrt_lt' (by norm_num)).1 hp.2).le
  have h2 : ¬ FinitelyDescribed priorsC2Closed :=
    disc_not_finitelyDescribed (ρ := 1 / 5) (by norm_num) (by norm_num) centre_C2_facts
      (fun p hp h => ⟨hp, ((Real.sqrt_lt' (by norm_num)).2 h).le⟩)
      fun p hp => (Real.sqrt_le_left (by norm_num)).1 hp.2
  exact ⟨h1, h2, fun v => ⟨fun h => h1 (h ▸ priorCore_finitelyDescribed v),
    fun h => h2 (h ▸ priorCore_finitelyDescribed v)⟩⟩

/-- The version of `C₂` with a weak inequality is a closed convex set of priors. -/
theorem priorsC2Closed_isPriorSet : IsPriorSet priorsC2Closed ∧ Convex ℝ priorsC2Closed := by
  have e : ∀ p, √(sqDist p ![1 / 2, 1 / 2, 0]) ≤ 1 / 5 ↔
      sqDist p ![1 / 2, 1 / 2, 0] ≤ (1 / 5) ^ 2 := fun p => Real.sqrt_le_left (by norm_num)
  refine ⟨⟨⟨![1 / 2, 1 / 2, 0], ⟨fun s => ?_, ?_⟩, ?_⟩, ?_, fun p hp => hp.1⟩, ?_⟩
  · fin_cases s <;> simp
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [sqDist]
  · exact isClosed_isProbVector.inter
      (isClosed_le (Real.continuous_sqrt.comp (sqDist_continuous _)) continuous_const)
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
    rw [e] at hp' hq' ⊢
    refine (sqDist_combo_le p q _ ha hb hab).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hp' ha
    have h2 := mul_le_mul_of_nonneg_left hq' hb
    have h3 : ((1 : ℝ) / 5) ^ 2 = a * (1 / 5) ^ 2 + b * (1 / 5) ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- **`C₂` as printed is not closed** (Gilboa, p. 228), while the maxmin rule on p. 227 is stated
for closed sets of probabilities. The closed version is `priorsC2Closed`. -/
theorem claim_18_2_C2_not_closed : ¬ IsClosed priorsC2 := by
  intro hcl
  let F : ℝ → Fin 3 → ℝ := fun x => ![1 / 2 - x, 1 / 2 + x, 0]
  have hF : Continuous F := by
    refine continuous_pi fun s => ?_
    fin_cases s <;> simp only [F] <;> fun_prop
  have hd : ∀ x, sqDist (F x) ![1 / 2, 1 / 2, 0] = 2 * x ^ 2 := fun x => by
    simp [F, sqDist, Fin.sum_univ_three]
    ring
  have h1 : IsClosed (F ⁻¹' priorsC2) := hcl.preimage hF
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (x ∈ F ⁻¹' priorsC2 ↔ 2 * x ^ 2 < 1 / 25) := by
    intro x h0 h1
    have hp : IsProbVector (F x) := by
      constructor
      · intro s
        fin_cases s <;> simp [F] <;> linarith
      · simp [F, Fin.sum_univ_three]
        ring
    change IsProbVector (F x) ∧ √(sqDist (F x) ![1 / 2, 1 / 2, 0]) < 1 / 5 ↔ _
    rw [hd, Real.sqrt_lt' (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · exact fun h => ⟨hp, by linarith⟩
  -- the boundary point is a limit of points of the set
  let x₀ : ℝ := √(1 / 50)
  have hx0 : 0 < x₀ := Real.sqrt_pos.2 (by norm_num)
  have hx : x₀ ^ 2 = 1 / 50 := Real.sq_sqrt (by norm_num)
  have hx1 : x₀ ≤ 1 / 2 := by nlinarith
  have hmem : x₀ ∈ closure (Set.Ioo 0 x₀) := by
    rw [closure_Ioo hx0.ne]
    exact ⟨hx0.le, le_rfl⟩
  have hsub : Set.Ioo 0 x₀ ⊆ F ⁻¹' priorsC2 := fun x hx' => by
    refine (h2 x hx'.1.le (hx'.2.le.trans hx1)).2 ?_
    nlinarith [hx'.1, hx'.2]
  have h3 := (h2 x₀ hx0.le hx1).1 (closure_minimal hsub h1 hmem)
  rw [hx] at h3
  norm_num at h3

/-! ### The set `C₃` -/

/-- The set `C₃` with a general bound `b` (Gilboa, p. 228, where `b = .1`): the sum of the squared
distances to `(1/2, 1/2, 0)` and `(0, 1/2, 1/2)` is less than `b`. -/
def priorsC3 (b : ℝ) : Set (Fin 3 → ℝ) :=
  {p | IsProbVector p ∧ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] < b}

/-- The set `C₃` with a weak inequality. -/
def priorsC3Closed (b : ℝ) : Set (Fin 3 → ℝ) :=
  {p | IsProbVector p ∧ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] ≤ b}

/-- The sum of the squared distances to two points, in terms of the distance to the midpoint. -/
theorem sqDist_two_points (p : Fin 3 → ℝ) :
    sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] =
      2 * sqDist p ![1 / 4, 1 / 2, 1 / 4] + 1 / 4 := by
  simp [sqDist, Fin.sum_univ_three]
  ring

/-- **`C₃` as printed is empty** (Gilboa, p. 228): the sum of the two squared distances is at least
`1/4` for every vector, so no probability has a sum below `.1`. In particular, against the text,
finitely many inequalities describe it. -/
theorem claim_18_2_C3_printed_false :
    (∀ p : Fin 3 → ℝ, 1 / 4 ≤ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2]) ∧
      priorsC3 (1 / 10) = ∅ ∧ FinitelyDescribed (priorsC3 (1 / 10)) := by
  have h1 : ∀ p : Fin 3 → ℝ,
      1 / 4 ≤ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] := fun p => by
    rw [sqDist_two_points]
    have : 0 ≤ sqDist p ![1 / 4, 1 / 2, 1 / 4] := Finset.sum_nonneg fun s _ => sq_nonneg _
    linarith
  have h2 : priorsC3 (1 / 10) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have := h1 p
    linarith [hp.2]
  refine ⟨h1, h2, ∅, {(fun _ => 0, 1)}, ?_⟩
  rw [h2]
  refine (Set.eq_empty_of_forall_notMem ?_).symm
  rintro p ⟨-, -, hp⟩
  have := hp _ (Finset.mem_singleton_self _)
  simp only [priorMean, mul_zero, Finset.sum_const_zero] at this
  linarith

theorem centre_C3_facts : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 / 4 → 0 ≤ t → t ≤ 1 / 2 →
    IsProbVector ((![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) + r • arcPoint t) := by
  intro r t hr hr' ht ht'
  obtain ⟨h1, h2, -⟩ := arcHeight_facts ht ht'
  have h3 := mul_nonneg hr h1
  have h4 : r * arcHeight t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' h2 h1 (by norm_num)
  have h5 := mul_nonneg hr ht
  have h6 : r * t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' ht' ht (by norm_num)
  constructor
  · intro s
    fin_cases s <;> simp [arcPoint] <;> nlinarith
  · simp [Fin.sum_univ_three, arcPoint]
    ring

/-- **`C₃` with a corrected bound** (Gilboa, p. 228): for `1/4 < b < 3/8`, for example `b = .3`,
the set cannot be described by finitely many inequalities, with a strict or a weak inequality, and
it is not a core. -/
theorem claim_18_2_C3 {b : ℝ} (h1 : 1 / 4 < b) (h2 : b < 3 / 8) :
    ¬ FinitelyDescribed (priorsC3 b) ∧ ¬ FinitelyDescribed (priorsC3Closed b) ∧
      ∀ v : Finset (Fin 3) → ℝ, priorsC3 b ≠ priorCore v ∧ priorsC3Closed b ≠ priorCore v := by
  have h0 : 0 < (b - 1 / 4) / 2 := by linarith
  have hρ : √((b - 1 / 4) / 2) ^ 2 = (b - 1 / 4) / 2 := Real.sq_sqrt h0.le
  have hρ1 : √((b - 1 / 4) / 2) < 1 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have h3 : ¬ FinitelyDescribed (priorsC3 b) :=
    disc_not_finitelyDescribed (Real.sqrt_pos.2 h0) hρ1 centre_C3_facts
      (fun p hp h => ⟨hp, by rw [sqDist_two_points]; rw [hρ] at h; linarith⟩)
      fun p hp => by
        have := hp.2
        rw [sqDist_two_points] at this
        rw [hρ]
        linarith
  have h4 : ¬ FinitelyDescribed (priorsC3Closed b) :=
    disc_not_finitelyDescribed (Real.sqrt_pos.2 h0) hρ1 centre_C3_facts
      (fun p hp h => ⟨hp, by rw [sqDist_two_points]; rw [hρ] at h; linarith⟩)
      fun p hp => by
        have := hp.2
        rw [sqDist_two_points] at this
        rw [hρ]
        linarith
  exact ⟨h3, h4, fun v => ⟨fun h => h3 (h ▸ priorCore_finitelyDescribed v),
    fun h => h4 (h ▸ priorCore_finitelyDescribed v)⟩⟩

/-- The corrected `C₃` with a weak inequality is a closed convex set of priors. -/
theorem priorsC3Closed_isPriorSet {b : ℝ} (hb : 1 / 4 ≤ b) :
    IsPriorSet (priorsC3Closed b) ∧ Convex ℝ (priorsC3Closed b) := by
  refine ⟨⟨⟨![1 / 4, 1 / 2, 1 / 4], ⟨fun s => ?_, ?_⟩, ?_⟩, ?_, fun p hp => hp.1⟩, ?_⟩
  · fin_cases s <;> simp
  · simp [Fin.sum_univ_three]
    norm_num
  · rw [sqDist_two_points]
    simpa [sqDist] using hb
  · exact isClosed_isProbVector.inter
      (isClosed_le ((sqDist_continuous _).add (sqDist_continuous _)) continuous_const)
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a c ha hc hac
    refine ⟨isProbVector_combo hp hq ha hc hac, ?_⟩
    have h1 := sqDist_combo_le p q ![1 / 2, 1 / 2, 0] ha hc hac
    have h2 := sqDist_combo_le p q ![0, 1 / 2, 1 / 2] ha hc hac
    have h3 := mul_le_mul_of_nonneg_left hp' ha
    have h4 := mul_le_mul_of_nonneg_left hq' hc
    have h5 : b = a * b + c * b := by rw [← add_mul, hac, one_mul]
    linarith

/-! ### Maxmin expected utility is not a special case of Choquet expected utility -/

/-- **Maxmin preferences without a Choquet representation** (Gilboa, pp. 227-228): for each of the
three (closed) sets of the text the maxmin preference satisfies the axioms of Theorem 9, but it
has no Choquet expected utility representation, because the set is not a core. -/
theorem claim_18_2_maxmin_not_choquet {C : Set (Fin 3 → ℝ)}
    (hC : C = priorsC1 ∨ C = priorsC2Closed ∨ C = priorsC3Closed (3 / 10)) :
    let R : Act (Fin 3) Bool → Act (Fin 3) Bool → Prop := fun f g =>
      maxminValue C prizeUtility g ≤ maxminValue C prizeUtility f
    MaxminAxioms R ∧ ¬ SchmeidlerAxioms R := by
  intro R
  have h1 : (IsPriorSet C ∧ Convex ℝ C) ∧ ∀ v : Finset (Fin 3) → ℝ, C ≠ priorCore v := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨priorsC1_isPriorSet, claim_18_2_C1.2⟩
    · exact ⟨priorsC2Closed_isPriorSet, fun v => (claim_18_2_C2.2.2 v).2⟩
    · exact ⟨priorsC3Closed_isPriorSet (by norm_num),
        fun v => ((claim_18_2_C3 (by norm_num) (by norm_num)).2.2 v).2⟩
  obtain ⟨h2, h3⟩ := theorem_9_instance (S := Fin 3) (u := prizeUtility) h1.1.1 h1.1.2
    ⟨true, false, by norm_num [prizeUtility]⟩
  refine ⟨h3, fun h => ?_⟩
  obtain ⟨v, u, h4⟩ := theorem_8.1 h
  exact h1.2 v (claim_18_2_both h4 h2).2

end Gilboa.MaxminUtility
