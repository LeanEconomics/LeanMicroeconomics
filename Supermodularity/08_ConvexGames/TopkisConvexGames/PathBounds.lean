/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.PathInversions

/-!
# Lengths of paths on the core

Topkis, *Supermodularity and Complementarity*, Theorem 5.2.13 and the text before it (pp. 235-238).

* `theorem_5_2_13_a`: strictly `r`-increasing paths have length at most `(n - 1) f N` if `f` is
  increasing with integer values.
* `theorem_5_2_13_b`: an `r`-increasing path of length at most `n (n - 1) / 2` to each extreme point
  that maximizes `r · y`, strictly increasing up to the first maximizer.
* `theorem_5_2_13_c_le`, `theorem_5_2_13_c_eq`: lengths of strictly `r`-increasing paths if `f` is
  strictly supermodular.
* `theorem_5_2_13_d_le`, `theorem_5_2_13_d_eq`, `theorem_5_2_13_d_attained`: the diameter.
  `claim_5_2_distance_strict`: for a strictly supermodular `f` the distance of two extreme points is
  the number of pairs of players that their permutations order differently.
* `claim_5_2_distinct_strict`, `claim_5_2_distinct_unique`, `claim_5_2_distinct_path`: coefficients
  `r` with distinct components.
* `claim_5_2_no_strict_path`, `claim_5_2_no_strict_path_instance`: a strictly `r`-increasing path to
  a given maximizer need not exist.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### Values along a step -/

/-- The change of a linear function at an exchange. -/
theorem greedy_exchange_value [DecidableEq ι] (f : Finset ι → ℝ) (r : ι → ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) :
    ∑ i, r i * greedy f (exchange π j hj) i = ∑ i, r i * greedy f π i +
      exchangeGain f π j hj * (r (π ⟨j, by omega⟩) - r (π ⟨j + 1, hj⟩)) := by
  rw [greedy_exchange_eq_transfer, transfer_linear]

/-- **Topkis, p. 235**: if the components of `r` are distinct, then each `r`-increasing path on the
core of a convex game is strictly `r`-increasing. -/
theorem claim_5_2_distinct_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} (hr : Function.Injective r) {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsIncreasingPath (core f) r x m) : IsStrictPath (core f) r x m := by
  refine ⟨hx.1, fun k hk => lt_of_le_of_ne (hx.2 k hk) fun e => ?_⟩
  obtain ⟨π, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h (hx.1.2 k hk)
  rw [h1, h2, greedy_exchange_value] at e
  have h4 : exchangeGain f π j hj * (r (π ⟨j, by omega⟩) - r (π ⟨j + 1, hj⟩)) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h3.ne' h5
  · have := Fin.ext_iff.1 (π.injective (hr (sub_eq_zero.1 h5)))
    simp at this

/-- **Topkis, p. 235**: if the components of `r` are distinct, then only one extreme point of the
core of a convex game maximizes `r · y`. -/
theorem claim_5_2_distinct_unique [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} (hr : Function.Injective r) :
    ∃! y, y ∈ (core f).extremePoints ℝ ∧ y ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f) := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone r
  refine ⟨greedy f π, ⟨greedy_extreme h π, (claim_5_2_linear_max h r).1 π hπ⟩, fun y hy => ?_⟩
  obtain ⟨ρ, rfl, hρ⟩ := exists_sorted_perm_of_max h hy.1 ((theorem_5_2_10 h hy.1 r).1 hy.2)
  have hs : ∀ σ : Fin (Fintype.card ι) ≃ ι, (Monotone fun j => r (σ j)) →
      ∀ a b, σ.symm a < σ.symm b ↔ r a < r b := fun σ hσ a b => by
    have := (hσ.strictMono_of_injective (hr.comp σ.injective)).lt_iff_lt
      (a := σ.symm a) (b := σ.symm b)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [perm_eq_of_symm_lt fun a b hab => (hs π hπ a b).2 ((hs ρ hρ a b).1 hab)]

/-! ### Theorem 5.2.13(a) -/

/-- The number of distinct values of `r` below `r i`, as in the proof on p. 236. -/
noncomputable def valueRank (r : ι → ℝ) (i : ι) : ℕ := by
  classical exact ((Finset.univ.image r).filter fun q => q < r i).card

/-- The rank increases strictly with the value. -/
theorem valueRank_lt {r : ι → ℝ} {a b : ι} (h : r a < r b) : valueRank r a < valueRank r b := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨r a, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.trans h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem r (Finset.mem_univ a), h⟩
  · simp

/-- The rank is smaller than the number of players. -/
theorem valueRank_lt_card (r : ι → ℝ) (i : ι) : valueRank r i < Fintype.card ι := by
  classical
  refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (Finset.filter_subset _ _) |>.2 ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i), ?_⟩))
    (Finset.card_image_le.trans Finset.card_univ.le)
  simp

/-- **Topkis, p. 236**, from Theorem 5.2.4(a): if `f` has integer values, then the extreme points of
the core of the convex game have integer components. -/
theorem claim_5_2_integer_extreme [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hint : ∀ S, ∃ z : ℤ, f S = z) {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) (i : ι) :
    ∃ z : ℤ, y i = z := by
  obtain ⟨π, rfl⟩ := exists_greedy_eq h hy
  obtain ⟨a, ha⟩ := hint (ahead π (π.symm i + 1))
  obtain ⟨b, hb⟩ := hint (ahead π (π.symm i))
  exact ⟨a - b, by rw [greedy, ha, hb]; push_cast; rfl⟩

/-- **Topkis, p. 236**: a path on the core of a convex game is strictly `r`-increasing if and only
if it is strictly increasing for the ranks of the components of `r`. -/
theorem claim_5_2_rank_path_iff [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} {x : ℕ → ι → ℝ} {m : ℕ} : IsStrictPath (core f) r x m ↔
      IsStrictPath (core f) (fun i => (valueRank r i : ℝ)) x m := by
  refine and_congr_right fun hx => forall₂_congr fun k hk => ?_
  obtain ⟨π, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h (hx.2 k hk)
  have key : ∀ q : ι → ℝ, ∑ i, q i * x k i < ∑ i, q i * x (k + 1) i ↔
      q (π ⟨j + 1, hj⟩) < q (π ⟨j, by omega⟩) := fun q => by
    rw [h1, h2, greedy_exchange_value, lt_add_iff_pos_right, mul_pos_iff_of_pos_left h3, sub_pos]
  rw [key, key, Nat.cast_lt]
  refine ⟨valueRank_lt, fun hlt => ?_⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h4 | h4
  · exact absurd (valueRank_lt h4) (not_lt.2 hlt.le)
  · refine hlt.ne ?_
    unfold valueRank
    rw [h4]

/-- **Theorem 5.2.13(a)** (Topkis, p. 235): if the characteristic function of a convex game has
integer values and is increasing, then each strictly `r`-increasing path on the core has length at
most `(n - 1) f N`. -/
theorem theorem_5_2_13_a [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hint : ∀ S, ∃ z : ℤ, f S = z) (hmono : Monotone f) {r : ι → ℝ} {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsStrictPath (core f) r x m) :
    (m : ℝ) ≤ ((Fintype.card ι : ℝ) - 1) * f Finset.univ := by
  have hstep : ∀ k < m, ∑ i, (valueRank r i : ℝ) * x k i + 1 ≤
      ∑ i, (valueRank r i : ℝ) * x (k + 1) i := by
    intro k hk
    obtain ⟨π, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h (hx.1.2 k hk)
    have h4 := hx.2 k hk
    rw [h1, h2, greedy_exchange_value] at h4
    have h5 : r (π ⟨j + 1, hj⟩) < r (π ⟨j, by omega⟩) := by
      have : 0 < exchangeGain f π j hj * (r (π ⟨j, by omega⟩) - r (π ⟨j + 1, hj⟩)) := by linarith
      exact sub_pos.1 ((mul_pos_iff_of_pos_left h3).1 this)
    have h6 : (1 : ℝ) ≤ valueRank r (π ⟨j, by omega⟩) - valueRank r (π ⟨j + 1, hj⟩) := by
      have : (valueRank r (π ⟨j + 1, hj⟩) : ℝ) + 1 ≤ valueRank r (π ⟨j, by omega⟩) := by
        exact_mod_cast valueRank_lt h5
      linarith
    have h7 : 1 ≤ exchangeGain f π j hj := by
      obtain ⟨a, ha⟩ := hint (ahead π (j + 2))
      obtain ⟨b, hb⟩ := hint (ahead π j)
      obtain ⟨c, hc⟩ := hint (ahead π (j + 1))
      obtain ⟨d, hd⟩ := hint (insert (π ⟨j + 1, hj⟩) (ahead π j))
      rw [exchangeGain, ha, hb, hc, hd] at h3 ⊢
      have h8 : (0 : ℤ) < a + b - c - d := by exact_mod_cast h3
      exact_mod_cast (by omega : (1 : ℤ) ≤ a + b - c - d)
    rw [h1, h2, greedy_exchange_value]
    nlinarith
  have hsum : ∀ k ≤ m, ∑ i, (valueRank r i : ℝ) * x 0 i + k ≤
      ∑ i, (valueRank r i : ℝ) * x k i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      push_cast
      linarith
  have hnn : ∀ k ≤ m, ∀ i, 0 ≤ x k i := fun k hk i => by
    have h1 := (core_bounds (hx.1.1 k hk).1 i).1
    have h2 := hmono (Finset.empty_subset {i})
    rw [h.empty] at h2
    exact h2.trans h1
  have h0 : 0 ≤ ∑ i, (valueRank r i : ℝ) * x 0 i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hnn 0 (Nat.zero_le m) i)
  have h1 : ∑ i, (valueRank r i : ℝ) * x m i ≤ ∑ i, ((Fintype.card ι : ℝ) - 1) * x m i := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hnn m le_rfl i)
    have : (valueRank r i : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast valueRank_lt_card r i
    linarith
  rw [← Finset.mul_sum, (mem_core.1 (hx.1.1 m le_rfl).1).1] at h1
  linarith [hsum m le_rfl]

omit [Fintype ι] in
/-- An instance of the assumptions of Theorem 5.2.13(a): `S ↦ |S|²`. -/
theorem theorem_5_2_13_a_instance [DecidableEq ι] : IsConvexGame (squareGame (ι := ι)) ∧
    (∀ S : Finset ι, ∃ z : ℤ, squareGame S = z) ∧ Monotone (squareGame (ι := ι)) := by
  refine ⟨squareGame_isConvexGame.1, fun S => ⟨(S.card : ℤ) ^ 2, by simp [squareGame]⟩,
    fun S T hST => ?_⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Finset.card_le_card hST)) 2

/-! ### Theorem 5.2.13(b) -/

/-- A permutation whose players are in the order of `ρ` is `ρ`. -/
theorem perm_eq_of_monotone {π ρ : Fin (Fintype.card ι) ≃ ι}
    (h : Monotone fun j => ρ.symm (π j)) : π = ρ :=
  perm_eq_of_symm_lt fun a b hab => by
    have := h.strictMono_of_injective (ρ.symm.injective.comp π.injective) hab
    simpa using this

/-- The paths of the proof of Theorem 5.2.13(b): from the greedy payoffs of `π` to those of `ρ`,
where `r` increases along `ρ`, by exchanges of consecutive players that are not in the order of
`ρ`. The length is at most the number of such pairs. -/
theorem exists_path_of_inversions [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} {ρ : Fin (Fintype.card ι) ≃ ι} (hρ : Monotone fun j => r (ρ j)) (N : ℕ) :
    ∀ π : Fin (Fintype.card ι) ≃ ι, (invPairs ρ.symm π).card = N → ∃ (x : ℕ → ι → ℝ) (m : ℕ),
      IsIncreasingPath (core f) r x m ∧ x 0 = greedy f π ∧ x m = greedy f ρ ∧ m ≤ N ∧
        ∀ k < m, x k ∉ argmaxOn (fun y => ∑ i, r i * y i) (core f) →
          ∑ i, r i * x k i < ∑ i, r i * x (k + 1) i := by
  have hrt : ∀ a b, ρ.symm a ≤ ρ.symm b → r a ≤ r b := fun a b hab => by
    have := hρ hab
    simpa using this
  induction N with
  | zero =>
    intro π hπ
    have h1 : π = ρ := by
      refine perm_eq_of_monotone (by_contra fun hno => ?_)
      obtain ⟨j, hj, hlt⟩ := exists_descent hno
      have := invPairs_exchange hlt
      omega
    subst h1
    exact ⟨fun _ => greedy f π, 0, ⟨⟨fun _ _ => greedy_extreme h π, fun k hk => by omega⟩,
      fun k hk => by omega⟩, rfl, rfl, le_rfl, fun k hk => by omega⟩
  | succ N ih =>
    intro π hπ
    have hdes : ∃ (j : ℕ) (hj : j + 1 < Fintype.card ι),
        ρ.symm (π ⟨j + 1, hj⟩) < ρ.symm (π ⟨j, by omega⟩) ∧
          (r (π ⟨j + 1, hj⟩) < r (π ⟨j, by omega⟩) ∨
            greedy f π ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) := by
      by_cases hr : Monotone fun j => r (π j)
      · have hno : ¬ Monotone fun j => ρ.symm (π j) := fun hm => by
          rw [invPairs_eq_empty hm] at hπ
          simp at hπ
        obtain ⟨j, hj, hlt⟩ := exists_descent hno
        exact ⟨j, hj, hlt, Or.inr ((claim_5_2_linear_max h r).1 π hr)⟩
      · obtain ⟨j, hj, hlt⟩ := exists_descent hr
        exact ⟨j, hj, not_le.1 fun hle => absurd (hrt _ _ hle) (not_le.2 hlt), Or.inl hlt⟩
    obtain ⟨j, hj, hlt, hor⟩ := hdes
    have hcard := invPairs_exchange hlt
    obtain ⟨x, m, h1, h2, h3, h4, h5⟩ := ih (exchange π j hj) (by omega)
    have hex := claim_5_2_exchange_adjacent h π hj rfl rfl
    rw [swapPlayers_eq_exchange] at hex
    rcases hex with ⟨_, _, hadj⟩ | ⟨_, hsame⟩
    · have hval := greedy_exchange_value f r π hj
      have hg := exchangeGain_nonneg h.supermodular π hj
      have hrle := hrt _ _ hlt.le
      have hg' : exchangeGain f π j hj ≠ 0 := fun e => by
        refine hadj.2.2.1 ?_
        rw [greedy_exchange_eq_transfer, e]
        funext k; simp [transfer]
      refine ⟨consPath (greedy f π) x, m + 1, ⟨isPath_cons h1.1 (h2 ▸ hadj), fun k hk => ?_⟩,
        rfl, h3, by omega, fun k hk hmax => ?_⟩
      · cases k with
        | zero =>
          change ∑ i, r i * greedy f π i ≤ ∑ i, r i * x 0 i
          rw [h2, hval]
          have := mul_nonneg hg (sub_nonneg.2 hrle)
          linarith
        | succ k => exact h1.2 k (by omega)
      · cases k with
        | zero =>
          change ∑ i, r i * greedy f π i < ∑ i, r i * x 0 i
          rcases hor with hor | hor
          · rw [h2, hval]
            have := mul_pos (lt_of_le_of_ne hg (Ne.symm hg')) (sub_pos.2 hor)
            linarith
          · exact absurd hor hmax
        | succ k => exact h5 k (by omega) hmax
    · exact ⟨x, m, h1, h2.trans hsame, h3, by omega, h5⟩

/-- **Theorem 5.2.13(b)** (Topkis, p. 235): let `y'` and `y''` be extreme points of the core of a
convex game, and let `y''` maximize `r · y` over the core. There is an `r`-increasing path from `y'`
to `y''` of length at most `n (n - 1) / 2`, and each initial segment of it that has no maximizer
before its last point is strictly `r`-increasing; in particular the segment up to the first
maximizer. -/
theorem theorem_5_2_13_b [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {r : ι → ℝ}
    {y' y'' : ι → ℝ} (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    (hmax : y'' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) :
    ∃ (x : ℕ → ι → ℝ) (m : ℕ), IsIncreasingPath (core f) r x m ∧ x 0 = y' ∧ x m = y'' ∧
      m ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 ∧
        ∀ l ≤ m, (∀ k < l, x k ∉ argmaxOn (fun y => ∑ i, r i * y i) (core f)) →
          IsStrictPath (core f) r x l := by
  obtain ⟨π, rfl⟩ := exists_greedy_eq h hy'
  obtain ⟨ρ, rfl, hρ⟩ := exists_sorted_perm_of_max h hy'' ((theorem_5_2_10 h hy'' r).1 hmax)
  obtain ⟨x, m, h1, h2, h3, h4, h5⟩ := exists_path_of_inversions h hρ _ π rfl
  exact ⟨x, m, h1, h2, h3, h4.trans (card_invPairs_le _ _), fun l hl hno =>
    ⟨isPath_of_le h1.1 hl, fun k hk => h5 k (hk.trans_le hl) (hno k hk)⟩⟩

/-- **Topkis, p. 235**: Theorem 5.2.13(b) for `r` with distinct components. From each extreme point
there is a strictly `r`-increasing path of length at most `n (n - 1) / 2` to the only extreme point
that maximizes `r · y`. -/
theorem claim_5_2_distinct_path [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {r : ι → ℝ} (hr : Function.Injective r) {y' y'' : ι → ℝ}
    (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    (hmax : y'' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f)) :
    ∃ (x : ℕ → ι → ℝ) (m : ℕ), IsStrictPath (core f) r x m ∧ x 0 = y' ∧ x m = y'' ∧
      m ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨x, m, h1, h2, h3, h4, _⟩ := theorem_5_2_13_b h hy' hy'' hmax
  exact ⟨x, m, claim_5_2_distinct_strict h hr h1, h2, h3, h4⟩

/-! ### Theorem 5.2.13(c) -/

/-- For a strictly supermodular game a step from the greedy payoffs of `π` to an adjacent extreme
point is an exchange in `π`. -/
theorem strict_step [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {π : Fin (Fintype.card ι) ≃ ι} {z : ι → ℝ}
    (hadj : IsAdjacent (core f) (greedy f π) z) : ∃ (j : ℕ) (hj : j + 1 < Fintype.card ι),
      z = greedy f (exchange π j hj) ∧ 0 < exchangeGain f π j hj := by
  obtain ⟨ρ, j, hj, h1, h2, h3⟩ := exchange_of_adjacent h hadj
  have h4 : π = ρ := (lemma_5_2_2 h).1 hs h1
  subst h4
  exact ⟨j, hj, h2, h3⟩

/-- Along a strictly `r`-increasing path on the core of a strictly supermodular game each step
removes one inversion of `r`, and players with the same coefficient keep their order. -/
theorem strictPath_inversions [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} {x : ℕ → ι → ℝ} (m : ℕ) :
    IsStrictPath (core f) r x m → ∀ π : Fin (Fintype.card ι) ≃ ι, x 0 = greedy f π →
      ∃ ρ : Fin (Fintype.card ι) ≃ ι, x m = greedy f ρ ∧
        (invPairs r ρ).card + m = (invPairs r π).card ∧
          ∀ a b, r a = r b → (ρ.symm a < ρ.symm b ↔ π.symm a < π.symm b) := by
  induction m with
  | zero => exact fun _ π hπ => ⟨π, hπ, rfl, fun _ _ _ => Iff.rfl⟩
  | succ m ih =>
    intro hx π hπ
    obtain ⟨ρ, h1, h2, h3⟩ := ih ⟨isPath_of_le hx.1 (Nat.le_succ m), fun k hk =>
      hx.2 k (by omega)⟩ π hπ
    have hadj := hx.1.2 m (Nat.lt_succ_self m)
    have hlt := hx.2 m (Nat.lt_succ_self m)
    rw [h1] at hadj hlt
    obtain ⟨j, hj, h4, h5⟩ := strict_step h hs hadj
    rw [h4, greedy_exchange_value] at hlt
    have h6 : r (ρ ⟨j + 1, hj⟩) < r (ρ ⟨j, by omega⟩) := by
      have : 0 < exchangeGain f ρ j hj * (r (ρ ⟨j, by omega⟩) - r (ρ ⟨j + 1, hj⟩)) := by linarith
      exact sub_pos.1 ((mul_pos_iff_of_pos_left h5).1 this)
    have h7 := invPairs_exchange h6
    refine ⟨exchange ρ j hj, h4, by omega, fun a b hab => ?_⟩
    rw [← h3 a b hab]
    refine exchange_symm_lt_iff ρ hj ?_ ?_
    · rintro ⟨rfl, rfl⟩; exact h6.ne' hab
    · rintro ⟨rfl, rfl⟩; exact h6.ne hab

/-- **Theorem 5.2.13(c)**, first part (Topkis, p. 236): if `f` is strictly supermodular, then each
strictly `r`-increasing path on the core has length at most `n (n - 1) / 2`. -/
theorem theorem_5_2_13_c_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsStrictPath (core f) r x m) : m ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨π, hπ⟩ := exists_greedy_eq h (hx.1.1 0 (Nat.zero_le m))
  obtain ⟨ρ, _, h1, _⟩ := strictPath_inversions h hs m hx π hπ.symm
  have := card_invPairs_le r π
  omega

/-- **Theorem 5.2.13(c)**, second part (Topkis, p. 236): let `f` be strictly supermodular, let the
components of `r` be distinct, and let `y'` minimize and `y''` maximize `r · y` over the core. Then
each strictly `r`-increasing path from `y'` to `y''` has length `n (n - 1) / 2`. -/
theorem theorem_5_2_13_c_eq [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} (hr : Function.Injective r)
    {y' y'' : ι → ℝ} (hmin : ∀ y ∈ core f, ∑ i, r i * y' i ≤ ∑ i, r i * y i)
    (hmax : ∀ y ∈ core f, ∑ i, r i * y i ≤ ∑ i, r i * y'' i) {x : ℕ → ι → ℝ} {m : ℕ}
    (hx : IsStrictPath (core f) r x m) (h0 : x 0 = y') (hm : x m = y'') :
    m = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  have hy' : y' ∈ (core f).extremePoints ℝ := h0 ▸ hx.1.1 0 (Nat.zero_le m)
  have hy'' : y'' ∈ (core f).extremePoints ℝ := hm ▸ hx.1.1 m le_rfl
  obtain ⟨π, hπ, hπ'⟩ := exists_sorted_perm_of_max (r := fun i => -r i) h hy'
    ((theorem_5_2_10 h hy' _).1 ⟨hy'.1, fun y hy => by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact neg_le_neg (hmin y hy)⟩)
  obtain ⟨σ, hσ, hσ'⟩ := exists_sorted_perm_of_max h hy''
    ((theorem_5_2_10 h hy'' r).1 ⟨hy''.1, hmax⟩)
  obtain ⟨ρ, h1, h2, _⟩ := strictPath_inversions h hs m hx π (h0.trans hπ)
  have h3 : ρ = σ := (lemma_5_2_2 h).1 hs (h1.symm.trans (hm.trans hσ))
  subst h3
  have h4 : StrictAnti fun j => r (π j) := by
    have : Antitone fun j => r (π j) := fun a b hab => neg_le_neg_iff.1 (hπ' hab)
    exact this.strictAnti_of_injective (hr.comp π.injective)
  rw [invPairs_eq_empty hσ', card_invPairs_eq h4] at h2
  simpa using h2

/-! ### Theorem 5.2.13(d) -/

/-- Each two extreme points of the core of a convex game are joined by a path of length at most the
number of inversions, so of length at most `n (n - 1) / 2`. -/
theorem claim_5_2_core_connected [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π ρ : Fin (Fintype.card ι) ≃ ι) : ∃ (x : ℕ → ι → ℝ) (m : ℕ), IsPath (core f) x m ∧
      x 0 = greedy f π ∧ x m = greedy f ρ ∧ m ≤ (invPairs ρ.symm π).card := by
  obtain ⟨x, m, h1, h2, h3, h4, _⟩ := exists_path_of_inversions h
    (r := fun i => ((ρ.symm i : ℕ) : ℝ)) (ρ := ρ) (fun a b hab => by simpa using hab) _ π rfl
  exact ⟨x, m, h1.1, h2, h3, h4⟩

/-- The distance of two greedy payoff vectors is at most the number of pairs of players that the
permutations order differently. -/
theorem pathDistance_greedy_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π ρ : Fin (Fintype.card ι) ≃ ι) :
    pathDistance (core f) (greedy f π) (greedy f ρ) ≤ (invPairs ρ.symm π).card := by
  obtain ⟨x, m, h1, h2, h3, h4⟩ := claim_5_2_core_connected h π ρ
  exact ((pathDistance_attained ⟨x, m, h1, h2, h3⟩).2 ⟨x, h1, h2, h3⟩).trans h4

/-- The distance of two extreme points of the core of a convex game is at most `n (n - 1) / 2`. -/
theorem pathDistance_core_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {a b : ι → ℝ} (ha : a ∈ (core f).extremePoints ℝ) (hb : b ∈ (core f).extremePoints ℝ) :
    pathDistance (core f) a b ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨π, rfl⟩ := exists_greedy_eq h ha
  obtain ⟨ρ, rfl⟩ := exists_greedy_eq h hb
  exact (pathDistance_greedy_le h π ρ).trans (card_invPairs_le _ _)

/-- For the core of a convex game the maximum in the definition of the diameter exists, and each
distance is the length of a path. -/
theorem theorem_5_2_13_d_attained [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    IsGreatest {d | ∃ a ∈ (core f).extremePoints ℝ, ∃ b ∈ (core f).extremePoints ℝ,
        d = pathDistance (core f) a b} (pathDiameter (core f)) ∧
      ∀ a ∈ (core f).extremePoints ℝ, ∀ b ∈ (core f).extremePoints ℝ,
        IsLeast {m | ∃ x, IsPath (core f) x m ∧ x 0 = a ∧ x m = b}
          (pathDistance (core f) a b) := by
  constructor
  · have hb : BddAbove {d | ∃ a ∈ (core f).extremePoints ℝ, ∃ b ∈ (core f).extremePoints ℝ,
        d = pathDistance (core f) a b} :=
      ⟨Fintype.card ι * (Fintype.card ι - 1) / 2, by
        rintro _ ⟨a, ha, b, hb, rfl⟩; exact pathDistance_core_le h ha hb⟩
    have hy := greedy_extreme h (Fintype.equivFin ι).symm
    exact ⟨Nat.sSup_mem ⟨_, _, hy, _, hy, rfl⟩ hb, fun d hd => le_csSup hb hd⟩
  · intro a ha b hb
    obtain ⟨π, rfl⟩ := exists_greedy_eq h ha
    obtain ⟨ρ, rfl⟩ := exists_greedy_eq h hb
    obtain ⟨x, m, h1, h2, h3, _⟩ := claim_5_2_core_connected h π ρ
    exact pathDistance_attained ⟨x, m, h1, h2, h3⟩

/-- **Theorem 5.2.13(d)**, first part (Topkis, p. 236): the diameter of the core of a convex game is
at most `n (n - 1) / 2`. -/
theorem theorem_5_2_13_d_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) :
    pathDiameter (core f) ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  obtain ⟨a, ha, b, hb, he⟩ := (theorem_5_2_13_d_attained h).1.1
  rw [he]
  exact pathDistance_core_le h ha hb

/-- On the core of a strictly supermodular game each step of a path changes the number of inversions
by one. -/
theorem path_inversions_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {κ : Type*} [LinearOrder κ] {k : ι → κ}
    (hk : Function.Injective k) {x : ℕ → ι → ℝ} (m : ℕ) : IsPath (core f) x m →
      ∀ π : Fin (Fintype.card ι) ≃ ι, x 0 = greedy f π → ∃ ρ : Fin (Fintype.card ι) ≃ ι,
        x m = greedy f ρ ∧ (invPairs k π).card ≤ (invPairs k ρ).card + m := by
  induction m with
  | zero => exact fun _ π hπ => ⟨π, hπ, le_rfl⟩
  | succ m ih =>
    intro hx π hπ
    obtain ⟨ρ, h1, h2⟩ := ih (isPath_of_le hx (Nat.le_succ m)) π hπ
    have hadj := hx.2 m (Nat.lt_succ_self m)
    rw [h1] at hadj
    obtain ⟨j, hj, h4, _⟩ := strict_step h hs hadj
    have h5 := invPairs_exchange_le (k := k) (π := ρ) (hj := hj) fun e => by
      have := Fin.ext_iff.1 (ρ.injective (hk e))
      simp at this
    exact ⟨_, h4, by omega⟩

/-- For a strictly supermodular `f` the distance of the extreme points generated with `π` and `ρ` is
the number of pairs of players that `π` and `ρ` order differently. -/
theorem claim_5_2_distance_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) (π ρ : Fin (Fintype.card ι) ≃ ι) :
    pathDistance (core f) (greedy f π) (greedy f ρ) = (invPairs ρ.symm π).card := by
  refine le_antisymm (pathDistance_greedy_le h π ρ) ?_
  obtain ⟨x, h1, h2, h3⟩ := ((theorem_5_2_13_d_attained h).2 _ (greedy_extreme h π) _
    (greedy_extreme h ρ)).1
  obtain ⟨σ, h4, h5⟩ := path_inversions_le h hs ρ.symm.injective _ h1 π h2
  have h6 : σ = ρ := (lemma_5_2_2 h).1 hs (h4.symm.trans h3)
  subst h6
  have h7 : invPairs σ.symm σ = ∅ := invPairs_eq_empty fun a b hab => by simpa using hab
  rwa [h7, Finset.card_empty, zero_add] at h5

/-- The distance between the extreme points for a permutation and for the reversed permutation, for
strictly supermodular `f` (Topkis, p. 238). -/
theorem claim_5_2_distance_reversed [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {π' π'' : Fin (Fintype.card ι) ≃ ι}
    (hπ : ∀ j, π'' j = π' (Fin.rev j)) : pathDistance (core f) (greedy f π') (greedy f π'') =
      Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [claim_5_2_distance_strict h hs]
  refine card_invPairs_eq fun a b hab => ?_
  have h1 : ∀ j, π''.symm (π' j) = Fin.rev j := fun j => by
    rw [Equiv.symm_apply_eq, hπ, Fin.rev_rev]
  simp only [h1]
  exact Fin.rev_lt_rev.2 hab

/-- **Theorem 5.2.13(d)**, second part (Topkis, p. 236): if `f` is strictly supermodular, then the
diameter of the core equals `n (n - 1) / 2`. -/
theorem theorem_5_2_13_d_eq [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) :
    pathDiameter (core f) = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  refine le_antisymm (theorem_5_2_13_d_le h) ?_
  let π := (Fintype.equivFin ι).symm
  rw [← claim_5_2_distance_reversed h hs (π' := π) (π'' := Fin.revPerm.trans π) fun j => rfl]
  exact (theorem_5_2_13_d_attained h).1.2
    ⟨_, greedy_extreme h _, _, greedy_extreme h _, rfl⟩

/-- An instance of Theorem 5.2.13(d): for each number `n` of players the core of the game `|S|²` has
diameter `n (n - 1) / 2`, so the bound cannot be improved. -/
theorem theorem_5_2_13_d_instance (n : ℕ) :
    pathDiameter (core (squareGame (ι := Fin n))) = n * (n - 1) / 2 := by
  have := theorem_5_2_13_d_eq (squareGame_isConvexGame (ι := Fin n)).1 squareGame_isConvexGame.2
  rwa [Fintype.card_fin] at this

/-! ### Strictly increasing paths need not exist -/

/-- **Topkis, p. 235**: a strictly `r`-increasing path from a given extreme point to a given extreme
point that maximizes `r · y` need not exist. For each strictly supermodular convex game and each `r`
with two equal components there are an extreme point `y'` that minimizes `r · y` and an extreme
point `y''` that maximizes it without such a path; and `y'` is not a maximizer when `r` is not
constant. -/
theorem claim_5_2_no_strict_path [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {r : ι → ℝ} {a b : ι} (hab : a ≠ b)
    (hr : r a = r b) : ∃ y' ∈ (core f).extremePoints ℝ, ∃ y'' ∈ (core f).extremePoints ℝ,
      (∀ y ∈ core f, ∑ i, r i * y' i ≤ ∑ i, r i * y i) ∧
        y'' ∈ argmaxOn (fun y => ∑ i, r i * y i) (core f) ∧
          (¬ ∃ x m, IsStrictPath (core f) r x m ∧ x 0 = y' ∧ x m = y'') ∧
            ((∃ c, r c ≠ r a) → y' ∉ argmaxOn (fun y => ∑ i, r i * y i) (core f)) := by
  obtain ⟨π, hπ⟩ := exists_perm_monotone fun i => toLex (-r i, if i = a then 1 else 0)
  obtain ⟨σ, hσ⟩ := exists_perm_monotone fun i => toLex (r i, if i = a then 0 else 1)
  have hπr : Monotone fun j => -r (π j) := fun i j hij => by
    rcases Prod.Lex.toLex_le_toLex.1 (hπ hij) with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hσr : Monotone fun j => r (σ j) := fun i j hij => by
    rcases Prod.Lex.toLex_le_toLex.1 (hσ hij) with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hπab : π.symm b < π.symm a := by
    by_contra hle
    have := hπ (not_lt.1 hle)
    simp only [Equiv.apply_symm_apply] at this
    rcases Prod.Lex.toLex_le_toLex.1 this with h1 | h1
    · simp [hr] at h1
    · have := h1.2
      simp [hab.symm] at this
  have hσab : σ.symm a < σ.symm b := by
    by_contra hle
    have := hσ (not_lt.1 hle)
    simp only [Equiv.apply_symm_apply] at this
    rcases Prod.Lex.toLex_le_toLex.1 this with h1 | h1
    · simp [hr] at h1
    · have := h1.2
      simp [hab.symm] at this
  have hneg := (claim_5_2_linear_max h fun i => -r i).1 π hπr
  refine ⟨_, greedy_extreme h π, _, greedy_extreme h σ, fun y hy => ?_,
    (claim_5_2_linear_max h r).1 σ hσr, ?_, ?_⟩
  · have := hneg.2 y hy
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    exact neg_le_neg_iff.1 this
  · rintro ⟨x, m, hx, h0, hm⟩
    obtain ⟨ρ, h1, _, h3⟩ := strictPath_inversions h hs m hx π h0
    have h4 : ρ = σ := (lemma_5_2_2 h).1 hs (h1.symm.trans hm)
    subst h4
    exact absurd ((h3 a b hr).1 hσab) (not_lt.2 hπab.le)
  · rintro ⟨c, hc⟩ hmax
    refine hc ?_
    rcases (theorem_5_2_9_e h hs (greedy_extreme h π)).total c a with h1 | h1
    · exact le_antisymm (le_of_max_of_tightLE hmax h1)
        (neg_le_neg_iff.1 (le_of_max_of_tightLE (r := fun i => -r i) hneg h1))
    · exact le_antisymm (neg_le_neg_iff.1 (le_of_max_of_tightLE (r := fun i => -r i) hneg h1))
        (le_of_max_of_tightLE hmax h1)

/-- **Topkis, p. 235**, an instance with three players: for the game `|S|²` and `r = (0, 0, 1)` some
extreme point that is not a maximizer of `r · y` and some maximizer are not joined by a strictly
`r`-increasing path. -/
theorem claim_5_2_no_strict_path_instance :
    ∃ y' ∈ (core (squareGame (ι := Fin 3))).extremePoints ℝ,
      ∃ y'' ∈ (core (squareGame (ι := Fin 3))).extremePoints ℝ,
        y'' ∈ argmaxOn (fun y => ∑ i, ![0, 0, 1] i * y i) (core squareGame) ∧
          y' ∉ argmaxOn (fun y => ∑ i, ![0, 0, 1] i * y i) (core squareGame) ∧
            ¬ ∃ x m, IsStrictPath (core squareGame) ![0, 0, 1] x m ∧ x 0 = y' ∧ x m = y'' := by
  obtain ⟨y', h1, y'', h2, _, h3, h4, h5⟩ := claim_5_2_no_strict_path
    (squareGame_isConvexGame (ι := Fin 3)).1 squareGame_isConvexGame.2
    (r := ![0, 0, 1]) (a := 0) (b := 1) (by decide) rfl
  exact ⟨y', h1, y'', h2, h3, h5 ⟨2, by simp⟩, h4⟩

end Topkis.ConvexGames
