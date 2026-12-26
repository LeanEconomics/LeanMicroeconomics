/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.Capacities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TopkisConvexGames.GreedyAlgorithm

/-!
# The Choquet integral on a finite state space

Gilboa, *Theory of Decision under Uncertainty*, Sections 16.2-16.3 (pp. 210-213).

`choquet v f` lists the states from high to low values of `f` and gives each state the increment
of `v` when it joins the states before it. These increments are the payoffs `greedy v π` of the
greedy algorithm for the game `v` (Topkis, *Supermodularity and Complementarity*, p. 210). By
`choquet_eq_greedy` any list with this property gives the same number. `choquet_eq_sum` computes
the integral from any weights that agree with `v` on the events `{f ≥ t}`; the formulas of the
book are deduced from it in `ChoquetFormulas`.

Properties: monotone, invariant to shifts, positively homogeneous, Lipschitz with constant one.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames MeasureTheory

variable {S : Type*} [Fintype S]

/-- The event `{f ≥ t}`. -/
noncomputable def upperLevel (f : S → ℝ) (t : ℝ) : Finset S := Finset.univ.filter fun s => t ≤ f s

theorem mem_upperLevel {f : S → ℝ} {t : ℝ} {s : S} : s ∈ upperLevel f t ↔ t ≤ f s := by
  simp [upperLevel]

/-- The permutation `π` lists the states from high to low values of `f`. -/
def IsDecreasingPerm (π : Fin (Fintype.card S) ≃ S) (f : S → ℝ) : Prop :=
  Antitone fun j => f (π j)

/-- Every function is decreasing along some permutation of the states. -/
theorem exists_decreasingPerm (f : S → ℝ) : ∃ π, IsDecreasingPerm π f := by
  obtain ⟨π, h⟩ := exists_perm_monotone fun s => -f s
  exact ⟨π, fun i j hij => neg_le_neg_iff.1 (h hij)⟩

/-- The **Choquet integral** `∫ f dv` (Gilboa, p. 212, in the form of p. 213): the states are
listed from high to low values of `f`, and the value at a state is weighted by the increment of
`v` when the state joins the states before it. -/
noncomputable def choquet (v : Finset S → ℝ) (f : S → ℝ) : ℝ :=
  ∑ s, greedy v (Classical.choose (exists_decreasingPerm f)) s * f s

/-! ### Computation from the events `{f ≥ t}` -/

omit [Fintype S] in
/-- A step function is integrable. -/
theorem step_intervalIntegrable (c w a b : ℝ) :
    IntervalIntegrable (fun t => if t ≤ c then w else 0) volume a b := by
  have h1 : Antitone fun t : ℝ => if t ≤ c then (1 : ℝ) else 0 := by
    intro x y hxy
    by_cases hy : y ≤ c
    · simp [hy, hxy.trans hy]
    · simp only [hy, ↓reduceIte]
      split_ifs <;> norm_num
  have h2 := (h1.intervalIntegrable (μ := volume) (a := a) (b := b)).const_mul w
  refine h2.congr fun t _ => ?_
  split_ifs <;> simp

omit [Fintype S] in
/-- The integral of a step that ends at `c`. -/
theorem integral_step {m M c w : ℝ} (hm : m ≤ c) (hM : c ≤ M) :
    ∫ t in m..M, (if t ≤ c then w else 0) = w * (c - m) := by
  have hi := step_intervalIntegrable c w
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi m c) (hi c M)]
  have e1 : ∫ t in m..c, (if t ≤ c then w else 0) = ∫ _ in m..c, w := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hm] at ht
    simp [ht.2]
  have e2 : ∫ t in c..M, (if t ≤ c then w else 0) = ∫ _ in c..M, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hM] at ht
    simp [not_le.2 ht.1]
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_zero, smul_eq_mul]
  ring

omit [Fintype S] in
/-- A weighted sum as the integral of the weights of the sets `{x ≥ t}`. -/
theorem sum_mul_eq_integral {J : Type*} [Fintype J] (w x : J → ℝ) {m M : ℝ}
    (hm : ∀ j, m ≤ x j) (hM : ∀ j, x j ≤ M) : ∑ j, w j * x j =
      m * ∑ j, w j + ∫ t in m..M, ∑ j ∈ upperLevel x t, w j := by
  have e : ∀ t, ∑ j ∈ upperLevel x t, w j = ∑ j, if t ≤ x j then w j else 0 := fun t =>
    Finset.sum_filter _ _
  simp only [e]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_step (hm j) (hM j)]
    ring
  · exact fun j _ => step_intervalIntegrable _ _ _ _

omit [Fintype S] in
/-- Finitely many functions on finite sets have common bounds. -/
theorem exists_bounds {J K : Type*} [Finite J] [Finite K] (x : J → ℝ) (y : K → ℝ) :
    ∃ m M : ℝ, m ≤ M ∧ (∀ j, m ≤ x j ∧ x j ≤ M) ∧ ∀ k, m ≤ y k ∧ y k ≤ M := by
  obtain ⟨a, ha⟩ := (Set.finite_range x).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range x).bddAbove
  obtain ⟨c, hc⟩ := (Set.finite_range y).bddBelow
  obtain ⟨d, hd⟩ := (Set.finite_range y).bddAbove
  refine ⟨min (min a c) 0, max (max b d) 0, (min_le_right _ _).trans (le_max_right _ _),
    fun j => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (ha ⟨j, rfl⟩)
  · exact (hb ⟨j, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hc ⟨k, rfl⟩)
  · exact (hd ⟨k, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Along a decreasing permutation the greedy weights agree with `v` on the events `{f ≥ t}`. -/
theorem greedy_upperLevel {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {π : Fin (Fintype.card S) ≃ S} (hπ : IsDecreasingPerm π f) (t : ℝ) :
    ∑ s ∈ upperLevel f t, greedy v π s = v (upperLevel f t) := by
  have h : ahead π (upperLevel f t).card = upperLevel f t := by
    refine ahead_eq_of_before fun a ha b hb => ?_
    by_contra hlt
    have h1 := hπ (not_lt.1 hlt)
    simp only [Equiv.apply_symm_apply] at h1
    exact hb (mem_upperLevel.2 ((mem_upperLevel.1 ha).trans h1))
  have h2 := greedy_sum_ahead v π (Finset.card_le_univ (upperLevel f t))
  rwa [h, h0, sub_zero] at h2

/-- Two weighted sums are equal if the weights agree on the sets of high values. -/
theorem sum_eq_of_upperLevel {J K : Type*} [Fintype J] [Fintype K] {w x : J → ℝ} {w' y : K → ℝ}
    (h : ∀ t, ∑ j ∈ upperLevel x t, w j = ∑ k ∈ upperLevel y t, w' k) :
    ∑ j, w j * x j = ∑ k, w' k * y k := by
  obtain ⟨m, M, -, hx, hy⟩ := exists_bounds x y
  have e1 : upperLevel x m = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun j => mem_upperLevel.2 (hx j).1
  have e2 : upperLevel y m = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun j => mem_upperLevel.2 (hy j).1
  have hu := h m
  rw [e1, e2] at hu
  rw [sum_mul_eq_integral w x (fun j => (hx j).1) fun j => (hx j).2,
    sum_mul_eq_integral w' y (fun j => (hy j).1) fun j => (hy j).2, hu]
  simp only [h]

/-- **The Choquet integral from any suitable weights.** If the weights `w` and values `x` on a
finite set `J` agree with `v` and `f` on all events `{f ≥ t}`, then `∫ f dv = ∑ j, w j * x j`. -/
theorem choquet_eq_sum {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} {J : Type*} [Fintype J]
    {w x : J → ℝ} (h : ∀ t, ∑ j ∈ upperLevel x t, w j = v (upperLevel f t)) :
    choquet v f = ∑ j, w j * x j :=
  sum_eq_of_upperLevel fun t => by
    rw [h, greedy_upperLevel h0 (Classical.choose_spec (exists_decreasingPerm f))]

/-- **The integral does not depend on the list of the states** (Gilboa, p. 213): every permutation
along which `f` is non-increasing gives the same number. -/
theorem choquet_eq_greedy {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {π : Fin (Fintype.card S) ≃ S} (hπ : IsDecreasingPerm π f) :
    choquet v f = ∑ s, greedy v π s * f s :=
  choquet_eq_sum h0 (greedy_upperLevel h0 hπ)

/-- The integral as an integral over levels between two bounds of `f`. -/
theorem choquet_eq_integral {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} {m M : ℝ}
    (hm : ∀ s, m ≤ f s) (hM : ∀ s, f s ≤ M) :
    choquet v f = m * v Finset.univ + ∫ t in m..M, v (upperLevel f t) := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  rw [choquet_eq_greedy h0 hπ, sum_mul_eq_integral _ _ hm hM, greedy_sum_univ, h0, sub_zero]
  simp only [greedy_upperLevel h0 hπ]

/-! ### Properties -/

/-- For a monotone set function `v(f ≥ t)` is a non-increasing function of `t`
(Gilboa, p. 212). -/
theorem claim_16_2_level_antitone {v : Finset S → ℝ} (hv : ∀ A B : Finset S, A ⊆ B → v A ≤ v B)
    (f : S → ℝ) : Antitone fun t => v (upperLevel f t) := fun _ _ h =>
  hv _ _ fun _ hs => mem_upperLevel.2 (h.trans (mem_upperLevel.1 hs))

/-- **The Choquet integral is monotone** in the integrand (Gilboa, pp. 211 and 212). -/
theorem claim_16_3_monotone {v : Finset S → ℝ} (h0 : v ∅ = 0)
    (hv : ∀ A B : Finset S, A ⊆ B → v A ≤ v B) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) :
    choquet v f ≤ choquet v g := by
  obtain ⟨m, M, hmM, hf, hg⟩ := exists_bounds f g
  rw [choquet_eq_integral h0 (fun s => (hf s).1) fun s => (hf s).2,
    choquet_eq_integral h0 (fun s => (hg s).1) fun s => (hg s).2, add_le_add_iff_left]
  refine intervalIntegral.integral_mono_on hmM
    (claim_16_2_level_antitone hv f).intervalIntegrable
    (claim_16_2_level_antitone hv g).intervalIntegrable fun t _ => hv _ _ fun s hs => ?_
  exact mem_upperLevel.2 ((mem_upperLevel.1 hs).trans (h s))

/-- **Shifts** (Gilboa, p. 212): `∫ (f + c) dv = ∫ f dv + c` for every `f` and every constant
`c`. Only `v ∅ = 0` and `v S = 1` are used. -/
theorem claim_16_2_shift {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1) (f : S → ℝ)
    (c : ℝ) : choquet v (fun s => f s + c) = choquet v f + c := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  have hπ' : IsDecreasingPerm π fun s => f s + c := fun i j hij =>
    add_le_add (hπ hij) le_rfl
  rw [choquet_eq_greedy h0 hπ, choquet_eq_greedy h0 hπ']
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, greedy_sum_univ, h0, h1, sub_zero, one_mul]

/-- **Multiplication by a nonnegative constant** (Gilboa, p. 212). -/
theorem claim_16_3_homogeneous {v : Finset S → ℝ} (h0 : v ∅ = 0) (f : S → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : choquet v (fun s => c * f s) = c * choquet v f := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  have hπ' : IsDecreasingPerm π fun s => c * f s := fun i j hij =>
    mul_le_mul_of_nonneg_left (hπ hij) hc
  rw [choquet_eq_greedy h0 hπ, choquet_eq_greedy h0 hπ', Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The integral of a constant. -/
theorem choquet_const {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1) (c : ℝ) :
    choquet v (fun _ => c) = c := by
  have hπ : IsDecreasingPerm (Fintype.equivFin S).symm fun _ : S => c := fun _ _ _ => le_rfl
  rw [choquet_eq_greedy h0 hπ, ← Finset.sum_mul, greedy_sum_univ, h0, h1, sub_zero, one_mul]

/-- The integral after an increasing affine transformation. -/
theorem choquet_affine {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1) (f : S → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : choquet v (fun s => a * f s + b) = a * choquet v f + b := by
  rw [claim_16_2_shift h0 h1 (fun s => a * f s) b, claim_16_3_homogeneous h0 f ha]

/-- The Choquet integral is Lipschitz with constant one in the supremum norm. -/
theorem choquet_lipschitz {v : Finset S → ℝ} (h : IsCapacity v) (f g : S → ℝ) {d : ℝ}
    (hd : ∀ s, |f s - g s| ≤ d) : |choquet v f - choquet v g| ≤ d := by
  have h1 := claim_16_3_monotone h.empty h.mono (f := f) (g := fun s => g s + d)
    fun s => by linarith [(abs_le.1 (hd s)).2]
  have h2 := claim_16_3_monotone h.empty h.mono (f := g) (g := fun s => f s + d)
    fun s => by linarith [(abs_le.1 (hd s)).1]
  rw [claim_16_2_shift h.empty h.univ] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The Choquet integral is continuous** in the integrand (Gilboa, p. 212). -/
theorem claim_16_3_continuous {v : Finset S → ℝ} (h : IsCapacity v) :
    Continuous (choquet v) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact choquet_lipschitz h f g fun s => by
    simpa [Real.dist_eq] using dist_le_pi_dist f g s

/-- The integral of the indicator function of an event is its capacity. -/
theorem choquet_indicator [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) (A : Finset S) :
    choquet v (fun s => if s ∈ A then 1 else 0) = v A := by
  have h := choquet_eq_sum (v := v) h0 (f := fun s => if s ∈ A then (1 : ℝ) else 0)
    (J := Bool) (w := fun b => if b then v A else v Finset.univ - v A)
    (x := fun b => if b then 1 else 0) fun t => by
      rcases le_or_gt t 0 with ht | ht
      · have e1 : upperLevel (fun b : Bool => if b then (1 : ℝ) else 0) t = Finset.univ :=
          Finset.eq_univ_iff_forall.2 fun b => mem_upperLevel.2 (by
            split_ifs <;> linarith)
        have e2 : upperLevel (fun s => if s ∈ A then (1 : ℝ) else 0) t = Finset.univ :=
          Finset.eq_univ_iff_forall.2 fun b => mem_upperLevel.2 (by
            split_ifs <;> linarith)
        rw [e1, e2]
        simp
      · rcases le_or_gt t 1 with ht1 | ht1
        · have e1 : upperLevel (fun b : Bool => if b then (1 : ℝ) else 0) t = {true} := by
            ext b
            cases b <;> simp [mem_upperLevel, ht, ht1]
          have e2 : upperLevel (fun s => if s ∈ A then (1 : ℝ) else 0) t = A := by
            ext s
            by_cases hs : s ∈ A <;> simp [mem_upperLevel, hs, ht, ht1]
          rw [e1, e2]
          simp
        · have e1 : upperLevel (fun b : Bool => if b then (1 : ℝ) else 0) t = ∅ := by
            ext b
            cases b <;> simp [mem_upperLevel, ht, ht1]
          have e2 : upperLevel (fun s => if s ∈ A then (1 : ℝ) else 0) t = ∅ := by
            ext s
            by_cases hs : s ∈ A <;> simp [mem_upperLevel, hs, ht, ht1]
          rw [e1, e2, h0]
          simp
  rw [h]
  simp

/-- The integral of the bet that pays `a` on the event `A` and `b ≤ a` elsewhere. -/
theorem choquet_bet [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1)
    (A : Finset S) {a b : ℝ} (hab : b ≤ a) :
    choquet v (fun s => if s ∈ A then a else b) = b + (a - b) * v A := by
  have e : (fun s => if s ∈ A then a else b) =
      fun s => (a - b) * (if s ∈ A then 1 else 0) + b := by
    funext s
    split_ifs <;> ring
  rw [e, choquet_affine h0 h1 _ (sub_nonneg.2 hab), choquet_indicator h0]
  ring

end Gilboa.ChoquetUtility
