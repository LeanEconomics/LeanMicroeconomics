/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.TwoBidders

/-!
# Auctions with two bidders and an arbitrary joint density

Tools for Problems 6.2, 6.3 and 6.4 of Krishna, *Auction Theory* (p. 103), which lie outside the
results of §6.3 and §6.5: in Problem 6.2 the signals are not affiliated, in Problem 6.3 there is a
reserve price, and in Problem 6.4 `v(0, 0) > 0`, the signals are unbounded and the equilibrium
strategy is constant for low signals.

* `pairAuction`, `pairGame`: a sealed-bid auction, the first-price auction, with two bidders whose
  signals have the symmetric joint density `φ`, where the object is worth `q(x, y)` to a bidder
  with signal `x` whose rival has the signal `y`.
* `winShare`: the chance to win with the bid `b` against the bid `a`; ties are broken at random.
* `pairGame_interim`, `pairAuction_secondPrice_interim`: the expected profit of a bid given the own
  signal.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- A symmetric joint density of two signals. -/
structure PairDensity (φ : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable φ
  nonneg : ∀ p, 0 ≤ φ p
  one : ∫ p, φ p = 1
  symm : ∀ a b, φ (a, b) = φ (b, a)

theorem PairDensity.integral_profile {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) :
    ∫ x : Fin 2 → ℝ, φ (x 0, x 1) = 1 := by
  rw [← h.one]
  exact (volume_preserving_finTwoArrow ℝ).integral_comp
    (MeasurableEquiv.finTwoArrow).measurableEmbedding φ

/-- **A sealed-bid auction with two bidders** whose signals have the joint density `φ`. The object
is worth `q(x_i, x_j)` to bidder `i`. -/
noncomputable def pairAuction (A : Format (Fin 2)) {φ : ℝ × ℝ → ℝ} (h : PairDensity φ)
    (q : ℝ × ℝ → ℝ) : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  sealedBidGame A (densitySignals (fun x : Fin 2 → ℝ => φ (x 0, x 1))
    (h.meas.comp measurable_pairOf) (fun _ => h.nonneg _) h.integral_profile)
    fun i x => q (x i, x i.rev)

/-- The first-price auction. -/
noncomputable abbrev pairGame {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction (firstPrice (Fin 2) 0) h q

/-- Expectations over the signals before they are known. -/
theorem pairAuction_prior (A : Format (Fin 2)) {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) :
    ∫ x, g (x 0, x 1) ∂(pairAuction A h q).prior = ∫ p, g p * φ p := by
  refine (integral_withDensity_ofReal_eq (h.meas.comp measurable_pairOf)
    (fun _ => h.nonneg _) _).trans ?_
  exact (volume_preserving_finTwoArrow ℝ).integral_comp
    (MeasurableEquiv.finTwoArrow).measurableEmbedding fun p => g p * φ p

open Classical in
/-- **The chance to win** with the bid `b` against the bid `a`, with the reserve price `0` and
random tie-breaking. -/
noncomputable def winShare (b a : ℝ) : ℝ :=
  if b < 0 then 0 else if a < b then 1 else if a = b then 1 / 2 else 0

theorem winShare_of_neg {b : ℝ} (h : b < 0) (a : ℝ) : winShare b a = 0 := by
  simp only [winShare, h, ↓reduceIte]

theorem winShare_of_lt {b a : ℝ} (h0 : 0 ≤ b) (h : a < b) : winShare b a = 1 := by
  simp only [winShare, not_lt.2 h0, h, ↓reduceIte]

theorem winShare_of_gt {b a : ℝ} (h : b < a) : winShare b a = 0 := by
  unfold winShare
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h2 (not_lt.2 h.le)
  · exact absurd h3 h.ne'
  · rfl

theorem winShare_self {b : ℝ} (h0 : 0 ≤ b) : winShare b b = 1 / 2 := by
  simp only [winShare, not_lt.2 h0, lt_irrefl, ↓reduceIte]

theorem winShare_mem (b a : ℝ) : 0 ≤ winShare b a ∧ winShare b a ≤ 1 := by
  unfold winShare
  split_ifs <;> norm_num

theorem measurable_winShare (b : ℝ) : Measurable (winShare b) := by
  unfold winShare
  refine Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite measurableSet_Iio
    measurable_const (Measurable.ite (measurableSet_singleton b) measurable_const measurable_const))

theorem winProb_eq_winShare (r : ℝ) (a : Fin 2 → ℝ) (i : Fin 2) :
    winProb r a i = winShare (a i - r) (a i.rev - r) := by
  have hr : ∀ i j : Fin 2, j ≠ i → j = i.rev := by decide
  rcases lt_or_ge (a i) r with h0 | h0
  · rw [winProb_of_lt_reserve h0, winShare_of_neg (by linarith)]
  rcases lt_trichotomy (a i.rev) (a i) with h | h | h
  · rw [winShare_of_lt (by linarith) (by linarith)]
    exact winProb_of_forall_lt h0 fun j hj => by rwa [hr i j hj]
  · rw [h, winShare_self (by linarith)]
    have hall : ∀ j, a j = a i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · rw [hr i j hj, h]
    have hw : winners r a = Finset.univ := by
      ext j
      simp only [mem_winners, Finset.mem_univ, iff_true]
      exact ⟨by rw [hall j]; exact h0, fun l => by rw [hall l, hall j]⟩
    rw [winProb_of_mem (by rw [hw]; exact Finset.mem_univ i), hw]
    simp
  · rw [winShare_of_gt (by linarith), winProb_of_lt h]

theorem highestRival_fin_two (a : Fin 2 → ℝ) (i : Fin 2) : highestRival a i = a i.rev := by
  have hr : ∀ i j : Fin 2, j ≠ i → j = i.rev := by decide
  obtain ⟨j, hj, he⟩ := exists_highestRival_eq a i
  rw [he, hr i j hj]

/-- **Expectations given the own signal** `t`, for either bidder: the rival's signal has the density
`φ(t, s) / ∫ φ(t, s) ds`. -/
theorem pairAuction_post (A : Format (Fin 2)) {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ)
    (i : Fin 2) {t : ℝ} (ht : 0 < ∫ s, φ (t, s)) (H : (Fin 2 → ℝ) → ℝ) :
    ∫ x, H x ∂((pairAuction A h q).post i t) =
      ∫ s, H (Function.update (fun _ => s) i t) * (φ (t, s) / ∫ s, φ (t, s)) := by
  have hcard : Fintype.card {j // j ≠ i} = 1 := by simp
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have hj : ∀ y : {j // j ≠ i} → ℝ,
      joinSignal i (t, y) = Function.update (fun _ => y default) i t := fun y => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, joinSignal_others i (t, y) ⟨j, hj⟩]
      exact congrArg y (Subsingleton.elim _ _)
  have e : ∀ y : {j // j ≠ i} → ℝ,
      ownOthersDensity (fun x : Fin 2 → ℝ => φ (x 0, x 1)) i (t, y) = φ (t, y default) := fun y =>
          by
    rw [ownOthersDensity, hj]
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp
    · simp only [Function.update_self]
      rw [Function.update_of_ne (by decide)]
      exact h.symm _ _
  have key : ∀ g : ℝ → ℝ, ∫ y : {j // j ≠ i} → ℝ, g (y default) = ∫ s, g s := fun g => by
    have h := (volume_preserving_funUnique {j // j ≠ i} ℝ).integral_comp
      (MeasurableEquiv.funUnique {j // j ≠ i} ℝ).measurableEmbedding g
    convert h
    rfl
  have h1 : condMass (ownOthersDensity (fun x : Fin 2 → ℝ => φ (x 0, x 1)) i) t =
      ∫ s, φ (t, s) := by
    simp only [condMass, e]
    exact key fun s => φ (t, s)
  have ht' : t ∈ positiveSignals (fun x : Fin 2 → ℝ => φ (x 0, x 1)) i := by
    rw [positiveSignals, Set.mem_ofPred_eq, h1]; exact ht
  refine (integral_densitySignals_post (f := fun x : Fin 2 → ℝ => φ (x 0, x 1))
    (hf := h.meas.comp measurable_pairOf)
    (hf0 := fun _ => h.nonneg _) (hf1 := h.integral_profile) ht' H).trans ?_
  simp only [condDensity, h1, e, hj]
  exact key fun s =>
    H (Function.update (fun _ => s) i t) * (φ (t, s) / ∫ s, φ (t, s))

/-- **The expected profit** of bidder `i` with signal `t` from the bid `b`, when the rival follows
`β`. -/
theorem pairGame_interim {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ)
    (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : 0 < ∫ s, φ (t, s)) (b : ℝ) :
    (pairGame h q).interim β i t b =
      ∫ s, winShare b (β i.rev s) * (q (t, s) - b) * (φ (t, s) / ∫ s, φ (t, s)) := by
  have hne : ∀ i : Fin 2, i.rev ≠ i := by decide
  refine (pairAuction_post _ h q i ht _).trans (integral_congr_ae (.of_forall fun s => ?_))
  simp only
  congr 1
  change winProb 0 _ i * (q (_, _) - _) + (1 - winProb 0 _ i) * (0 - 0) = _
  rw [winProb_eq_winShare, sub_zero, sub_zero]
  simp only [Function.update_self, Function.update_of_ne (hne i), playAt, sub_self, mul_zero,
    add_zero, firstPrice]

/-- **The expected profit in the second-price auction** with the reserve price `r`: the winner pays
the rival's bid, or `r` if that is larger. -/
theorem pairAuction_secondPrice_interim {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ) (r : ℝ)
    (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : 0 < ∫ s, φ (t, s)) (b : ℝ) :
    (pairAuction (secondPrice (Fin 2) r) h q).interim β i t b =
      ∫ s, winShare (b - r) (β i.rev s - r) * (q (t, s) - max r (β i.rev s)) *
        (φ (t, s) / ∫ s, φ (t, s)) := by
  have hne : ∀ i : Fin 2, i.rev ≠ i := by decide
  refine (pairAuction_post _ h q i ht _).trans (integral_congr_ae (.of_forall fun s => ?_))
  simp only
  congr 1
  change winProb r _ i * (q (_, _) - max r (highestRival _ i)) + (1 - winProb r _ i) * (0 - 0) = _
  rw [winProb_eq_winShare, highestRival_fin_two]
  simp only [Function.update_self, Function.update_of_ne (hne i), playAt, sub_self, mul_zero,
    add_zero]

end Krishna.InterdependentValues
