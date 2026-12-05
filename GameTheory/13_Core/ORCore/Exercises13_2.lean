/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Examples

/-!
# Exercises on the core (O&R, §13.2, pp. 260–261)

* Exercise 260.4 (convex games): O&R's convexity `v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)`
  (`TUGame.IsConvex`) implies MWG's increasing-marginal-contribution convexity
  (`TUGame.isConvexGame_of_isConvex`), so the marginal vector
  `xᵢ = v(Sᵢ ∪ {i}) - v(Sᵢ)`, `Sᵢ = {j : j < i}`, lies in the core (`exercise_260_4`, through
  MWG's `marginal_vector_mem_core` and `sum_margContrib`); the core of a convex game is
  nonempty (`exercise_260_4_nonempty`). Instance: `v(S) = |S|²`.
* Exercise 261.1 (simple games): the core of a simple game is the set of nonnegative feasible
  profiles giving zero to every non-veto player (`TUGame.core_eq_of_isSimple`, no hypothesis on
  veto players needed); hence (a) no veto player ⇒ empty core (`exercise_261_1_a`) and (b) the
  book's description (`exercise_261_1_b`). Instances: the majority game of Example 259.1 with
  `α = 1` (simple, no veto player) and the unanimity game of a player `j` (veto player `j`).
* Exercise 261.2 (zerosum games): a zerosum game that is not additive has an empty core
  (`exercise_261_2`). Instance: the majority game of Example 259.1 with `α = 1`.
* Exercise 261.3 (pollute the lake): (a) the worth `v(S) = -|S| min {nc, (n - |S|)c + b}` is the
  highest payoff of `S` when no outsider treats its waste (`exercise_261_3_a`); (b) under
  `c ≤ b ≤ nc` the core is always nonempty (it contains `(-b, …, -b)`,
  `exercise_261_3_b_nonempty`), and it is a single payoff profile iff `b = nc` or `n = 1`
  (`exercise_261_3_b`, with `exercise_261_3_b_singleton` and
  `exercise_261_3_b_not_singleton`). Part (c) is verbal.
-/

namespace OR.Core

open MWG.CoreFoundations

/-! ### Exercise 260.4: convex games -/

/-- **Exercise 260.4** (O&R, p. 260). A TU game is convex if
`v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` for all coalitions `S` and `T` (with `v(∅) = 0`). -/
def TUGame.IsConvex {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S T, IsCoalition G.N S → IsCoalition G.N T → G.v S + G.v T ≤ G.v (S ∪ T) + G.v (S ∩ T)

/-- **Bridge** (O&R Exercise 260.4 ↔ MWG Appendix A). O&R's convexity implies MWG's
`IsConvexGame` (increasing marginal contributions), taking `S' = S ∪ {i}` and `T`. -/
theorem TUGame.isConvexGame_of_isConvex {n : ℕ} {G : TUGame (Fin n)}
    (hN : G.N = Finset.univ) (hG : G.IsConvex) : IsConvexGame G.v := by
  intro S T hST i hiT
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have h0 : S = ∅ := Finset.subset_empty.1 hST
    subst h0
    exact le_rfl
  · have h := hG (insert i S) T ⟨Finset.insert_nonempty i S, hN ▸ Finset.subset_univ _⟩
      ⟨hT, hN ▸ Finset.subset_univ _⟩
    have hu : insert i S ∪ T = insert i T := by
      rw [Finset.insert_union, Finset.union_eq_right.2 hST]
    have hi : insert i S ∩ T = S := by
      rw [Finset.insert_inter_of_notMem hiT, Finset.inter_eq_left.2 hST]
    rw [hu, hi] at h
    linarith

/-- **Exercise 260.4** (O&R, pp. 260–261). In a convex game on `{1, …, n}` (here `Fin n`),
the profile `xᵢ = v(Sᵢ ∪ {i}) - v(Sᵢ)` with `Sᵢ = {j : j < i}` is in the core. Proved through
MWG: `x` is the marginal vector of the identity ordering (`margContrib`), which is efficient
(`sum_margContrib`) and gives every coalition its worth (`marginal_vector_mem_core`). -/
theorem exercise_260_4 {n : ℕ} (G : TUGame (Fin n)) (hN : G.N = Finset.univ)
    (hG : G.IsConvex) :
    (fun i => G.v (insert i (Finset.univ.filter (· < i))) -
      G.v (Finset.univ.filter (· < i))) ∈ G.core := by
  have hx : (fun i => G.v (insert i (Finset.univ.filter (· < i))) -
      G.v (Finset.univ.filter (· < i))) = MWG.WelfareBargaining.margContrib G.v 1 := by
    funext i
    simp only [MWG.WelfareBargaining.margContrib, MWG.WelfareBargaining.preds,
      Equiv.Perm.one_apply]
    rfl
  rw [hx, G.mem_core_iff, hN]
  exact ⟨MWG.WelfareBargaining.sum_margContrib G.v G.v_empty 1, fun S _ =>
    marginal_vector_mem_core (TUGame.isConvexGame_of_isConvex hN hG) G.v_empty 1 S⟩

/-- **Exercise 260.4** (O&R, pp. 260–261), consequence: a convex game has a nonempty core. -/
theorem exercise_260_4_nonempty {n : ℕ} (G : TUGame (Fin n)) (hN : G.N = Finset.univ)
    (hG : G.IsConvex) : G.core.Nonempty :=
  ⟨_, exercise_260_4 G hN hG⟩

/-- The game `v(S) = |S|²` on `Fin n` (an instance of a convex game). -/
def squareGame (n : ℕ) : TUGame (Fin n) where
  N := Finset.univ
  v S := (S.card : ℝ) ^ 2
  v_empty := by simp

/-- **Exercise 260.4** (O&R, p. 260), instance: `v(S) = |S|²` is convex. -/
theorem squareGame_isConvex (n : ℕ) : (squareGame n).IsConvex := by
  intro S T _ _
  change (S.card : ℝ) ^ 2 + (T.card : ℝ) ^ 2 ≤ ((S ∪ T).card : ℝ) ^ 2 + ((S ∩ T).card : ℝ) ^ 2
  have hsum : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  have hS : ((S ∩ T).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hT : ((S ∩ T).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  nlinarith [mul_nonneg (sub_nonneg.2 hS) (sub_nonneg.2 hT)]

/-! ### Exercise 261.1: simple games -/

/-- **Exercise 261.1** (O&R, p. 261). A simple game: `v(S) ∈ {0, 1}` for every coalition and
`v(N) = 1`. -/
def TUGame.IsSimple {U : Type*} (G : TUGame U) : Prop :=
  (∀ S, IsCoalition G.N S → G.v S = 0 ∨ G.v S = 1) ∧ G.v G.N = 1

/-- **Exercise 261.1** (O&R, p. 261). A veto player: a player who belongs to every winning
coalition (`v(S) = 1`). -/
def TUGame.IsVeto {U : Type*} (G : TUGame U) (j : U) : Prop :=
  j ∈ G.N ∧ ∀ S, IsCoalition G.N S → G.v S = 1 → j ∈ S

/-- **Exercise 261.1** (O&R, p. 261), general form. The core of a simple game is the set of
nonnegative feasible payoff profiles that give zero to every player who is not a veto player
(whether or not there are veto players). -/
theorem TUGame.core_eq_of_isSimple {U : Type*} {G : TUGame U} (hG : G.IsSimple) :
    G.core = {x | (∀ i ∈ G.N, 0 ≤ x i) ∧ ∑ i ∈ G.N, x i = 1 ∧
      ∀ j ∈ G.N, ¬ G.IsVeto j → x j = 0} := by
  classical
  ext x
  rw [G.mem_core_iff, hG.2]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heff, hS⟩
    have hnn : ∀ i ∈ G.N, 0 ≤ x i := by
      intro i hi
      have h := hS {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
      rw [Finset.sum_singleton] at h
      rcases hG.1 {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩ with
        h0 | h1
      · linarith
      · linarith
    refine ⟨hnn, heff, fun j hj hnv => ?_⟩
    obtain ⟨S, hS', hv1, hjS⟩ : ∃ S, IsCoalition G.N S ∧ G.v S = 1 ∧ j ∉ S := by
      by_contra hcon
      exact hnv ⟨hj, fun S hS' hv1 => by
        by_contra hjS
        exact hcon ⟨S, hS', hv1, hjS⟩⟩
    have hxS := hS S hS'
    rw [hv1] at hxS
    have hsplit := Finset.sum_sdiff hS'.2 (f := x)
    have hnn' : ∀ i ∈ G.N \ S, 0 ≤ x i := fun i hi => hnn i (Finset.mem_sdiff.1 hi).1
    have hz : ∑ i ∈ G.N \ S, x i = 0 := by
      have := Finset.sum_nonneg hnn'
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn').1 hz j (Finset.mem_sdiff.2 ⟨hj, hjS⟩)
  · rintro ⟨hnn, heff, hz⟩
    refine ⟨heff, fun S hS => ?_⟩
    rcases hG.1 S hS with h0 | h1
    · rw [h0]
      exact Finset.sum_nonneg fun i hi => hnn i (hS.2 hi)
    · have hsplit := Finset.sum_sdiff hS.2 (f := x)
      have hzero : ∑ i ∈ G.N \ S, x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        obtain ⟨hiN, hiS⟩ := Finset.mem_sdiff.1 hi
        exact hz i hiN fun hveto => hiS (hveto.2 S hS h1)
      rw [h1]
      linarith

/-- **Exercise 261.1(a)** (O&R, p. 261). A simple game without veto players has an empty
core. -/
theorem exercise_261_1_a {U : Type*} {G : TUGame U} (hG : G.IsSimple)
    (hno : ∀ j, ¬ G.IsVeto j) : G.core = ∅ := by
  rw [TUGame.core_eq_of_isSimple hG]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, heff, hz⟩
  rw [Finset.sum_eq_zero fun j hj => hz j hj (hno j)] at heff
  exact zero_ne_one heff

/-- **Exercise 261.1(b)** (O&R, p. 261). If the set of veto players of a simple game is
nonempty, the core is the set of nonnegative feasible payoff profiles that give zero to all
other players. (The hypothesis is not needed: `TUGame.core_eq_of_isSimple`.) -/
theorem exercise_261_1_b {U : Type*} {G : TUGame U} (hG : G.IsSimple)
    (_hveto : ∃ j, G.IsVeto j) :
    G.core = {x | (∀ i ∈ G.N, 0 ≤ x i) ∧ ∑ i ∈ G.N, x i = 1 ∧
      ∀ j ∈ G.N, ¬ G.IsVeto j → x j = 0} :=
  TUGame.core_eq_of_isSimple hG

/-- **Exercise 261.1** (O&R, p. 261), instance: the majority game of Example 259.1 with
`α = 1` is simple and has no veto player, so its core is empty (consistent with
`example_259_1_b`, since `1 > 2/3`). -/
theorem majority3Game_one_isSimple_noVeto :
    (majority3Game 1).IsSimple ∧ ∀ j, ¬ (majority3Game 1).IsVeto j := by
  refine ⟨⟨fun S _ => ?_, by simp [majority3Game]⟩, fun j hj => ?_⟩
  · simp only [majority3Game]
    split_ifs <;> simp
  · have hc : (Finset.univ.erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
      simp
    have h := hj.2 (Finset.univ.erase j) ⟨Finset.card_pos.1 (by omega), Finset.subset_univ _⟩
      (by simp [majority3Game, hc])
    simp at h

/-- **Exercise 261.1** (O&R, p. 261), instance: the unanimity game of a player `j ∈ N`
(`v(S) = 1` iff `j ∈ S`) is simple and `j` is a veto player; its core gives `j` everything. -/
noncomputable def unanimityGame {U : Type*} (N : Finset U) (j : U) : TUGame U where
  N := N
  v S := by classical exact if j ∈ S then 1 else 0
  v_empty := by simp

/-- **Exercise 261.1** (O&R, p. 261), instance: the unanimity game of `j ∈ N` is simple with
veto player `j`. -/
theorem unanimityGame_isSimple_veto {U : Type*} {N : Finset U} {j : U} (hj : j ∈ N) :
    (unanimityGame N j).IsSimple ∧ (unanimityGame N j).IsVeto j := by
  classical
  refine ⟨⟨fun S _ => ?_, ?_⟩, hj, fun S _ hv => ?_⟩
  · simp only [unanimityGame]
    split_ifs <;> simp
  · simp [unanimityGame, hj]
  · by_contra hjS
    simp [unanimityGame, hjS] at hv

/-! ### Exercise 261.2: zerosum games -/

/-- **Exercise 261.2** (O&R, p. 261). A zerosum game: `v(S) + v(N \ S) = v(N)` for every
coalition `S`. -/
def TUGame.IsZerosum {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S, IsCoalition G.N S → G.v S + G.v (G.N \ S) = G.v G.N

/-- **Exercise 261.2** (O&R, p. 261). An additive game: `v(S) + v(T) = v(S ∪ T)` for all
disjoint coalitions `S` and `T`. -/
def TUGame.IsAdditive {U : Type*} [DecidableEq U] (G : TUGame U) : Prop :=
  ∀ S T, IsCoalition G.N S → IsCoalition G.N T → Disjoint S T → G.v S + G.v T = G.v (S ∪ T)

/-- **Exercise 261.2** (O&R, p. 261). A zerosum game that is not additive has an empty core:
a core profile gives every coalition exactly its worth, which makes `v` additive. -/
theorem exercise_261_2 {U : Type*} [DecidableEq U] {G : TUGame U} (hz : G.IsZerosum)
    (hna : ¬ G.IsAdditive) : G.core = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have heff := ((G.mem_core_iff x).1 hx).1
  have hexact : ∀ S, IsCoalition G.N S → G.v S = ∑ i ∈ S, x i := by
    intro S hS
    have h1 := TUGame.worth_le_sum_of_mem_core hx hS.2
    have h2 := TUGame.worth_le_sum_of_mem_core hx (Finset.sdiff_subset (s := G.N) (t := S))
    have hsplit := Finset.sum_sdiff hS.2 (f := x)
    have h3 := hz S hS
    linarith
  apply hna
  intro S T hS hT hST
  have hU : IsCoalition G.N (S ∪ T) := ⟨hS.1.mono Finset.subset_union_left,
    Finset.union_subset hS.2 hT.2⟩
  rw [hexact S hS, hexact T hT, hexact _ hU, Finset.sum_union hST]

/-- **Exercise 261.2** (O&R, p. 261), instance: the majority game of Example 259.1 with
`α = 1` is zerosum and not additive. -/
theorem majority3Game_one_zerosum_not_additive :
    (majority3Game 1).IsZerosum ∧ ¬ (majority3Game 1).IsAdditive := by
  refine ⟨fun S hS => ?_, fun h => ?_⟩
  · have hc : (Finset.univ \ S).card = 3 - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp
    have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have hpos := hS.1.card_pos
    change (majority3Game 1).v S + (majority3Game 1).v (Finset.univ \ S) =
      (majority3Game 1).v Finset.univ
    simp only [majority3Game, hc, Finset.card_univ, Fintype.card_fin]
    obtain h1 | h2 | h3 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    · simp [h1]
    · simp [h2]
    · simp [h3]
  · have h01 := h {0} {1} ⟨Finset.singleton_nonempty 0, Finset.subset_univ _⟩
      ⟨Finset.singleton_nonempty 1, Finset.subset_univ _⟩ (by decide)
    simp [majority3Game] at h01

/-! ### Exercise 261.3: pollute the lake -/

/-- **Exercise 261.3** (O&R, p. 261). The total payoff of a coalition of `s` of the `n`
factories when `t` of its members treat their waste and no outsider does: each member pays
`(n - t) c` to purify its water and each treating member pays `b`. -/
def lakePayoff (n : ℕ) (c b : ℝ) (s t : ℕ) : ℝ :=
  -((s : ℝ) * ((n : ℝ) - t) * c + t * b)

/-- **Exercise 261.3(a)** (O&R, p. 261), the worth formula: the highest payoff of a coalition
of size `s` when no outsider treats is `-s min {nc, (n - s)c + b}` (all its members treat,
or none does). -/
theorem lakePayoff_isGreatest (n s : ℕ) (c b : ℝ) :
    IsGreatest {p | ∃ t ≤ s, p = lakePayoff n c b s t}
      (-((s : ℝ) * min ((n : ℝ) * c) (((n : ℝ) - s) * c + b))) := by
  refine ⟨?_, ?_⟩
  · rcases le_total ((n : ℝ) * c) (((n : ℝ) - s) * c + b) with h | h
    · refine ⟨0, Nat.zero_le s, ?_⟩
      rw [min_eq_left h, lakePayoff]
      push_cast
      ring
    · refine ⟨s, le_rfl, ?_⟩
      rw [min_eq_right h, lakePayoff]
      ring
  · rintro p ⟨t, hts, rfl⟩
    have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_left ((n : ℝ) * c) (((n : ℝ) - s) * c + b)) (sub_nonneg.2 hts')
    have h2 := mul_le_mul_of_nonneg_left
      (min_le_right ((n : ℝ) * c) (((n : ℝ) - s) * c + b)) ht0
    rw [lakePayoff]
    nlinarith

/-- **Exercise 261.3(a)** (O&R, p. 261). The pollution game on the set `N` of `n` factories:
`v(S) = -|S| min {nc, (n - |S|)c + b}`. -/
noncomputable def lakeGame {U : Type*} (N : Finset U) (c b : ℝ) : TUGame U where
  N := N
  v S := -((S.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b))
  v_empty := by simp

/-- **Exercise 261.3(a)** (O&R, p. 261). The worth of every coalition `S` in `lakeGame` is the
highest payoff `S` can obtain when none of the other factories treats its waste. -/
theorem exercise_261_3_a {U : Type*} (N : Finset U) (c b : ℝ) (S : Finset U) :
    IsGreatest {p | ∃ t ≤ S.card, p = lakePayoff N.card c b S.card t} ((lakeGame N c b).v S) :=
  lakePayoff_isGreatest N.card S.card c b

/-- Under `c ≤ b ≤ nc`, `(n - s) c ≥ 0` for every coalition size `1 ≤ s ≤ n`. -/
theorem lake_sub_mul_nonneg {n s : ℕ} {c b : ℝ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (hcb : c ≤ b)
    (hbn : b ≤ (n : ℝ) * c) : 0 ≤ ((n : ℝ) - s) * c := by
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  rcases le_or_gt 0 c with hc | hc
  · exact mul_nonneg (sub_nonneg.2 hsn') hc
  · have hn1 : (n : ℝ) ≤ 1 := by nlinarith
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have h0 : (n : ℝ) - s = 0 := by linarith
    rw [h0, zero_mul]

/-- The worth of the grand coalition in the pollution game is `-nb` (when `b ≤ nc`). -/
theorem lakeGame_v_N {U : Type*} {N : Finset U} {c b : ℝ} (hbn : b ≤ (N.card : ℝ) * c) :
    (lakeGame N c b).v N = -((N.card : ℝ) * b) := by
  change -((N.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - N.card) * c + b)) = _
  rw [sub_self, zero_mul, zero_add, min_eq_right hbn]

/-- **Exercise 261.3(b)** (O&R, p. 261). Under `c ≤ b ≤ nc` the core of the pollution game is
nonempty: it contains the profile in which every factory gets `-b` (all treat). -/
theorem exercise_261_3_b_nonempty {U : Type*} {N : Finset U} {c b : ℝ} (hcb : c ≤ b)
    (hbn : b ≤ (N.card : ℝ) * c) : (fun _ => -b) ∈ (lakeGame N c b).core := by
  rw [TUGame.mem_core_iff]
  refine ⟨?_, fun S hS => ?_⟩
  · change ∑ i ∈ N, -b = (lakeGame N c b).v N
    rw [lakeGame_v_N hbn, Finset.sum_const, nsmul_eq_mul]
    ring
  · change -((S.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b)) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ ((N.card : ℝ) - S.card) * c :=
      lake_sub_mul_nonneg hS.1.card_pos (Finset.card_le_card hS.2) hcb hbn
    have hmin : b ≤ min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b) :=
      le_min hbn (by linarith)
    have := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg S.card)
    linarith

/-- **Exercise 261.3(b)** (O&R, p. 261). If `b = nc` or `n = 1` (and `c ≤ b ≤ nc`), the core
of the pollution game consists of the single payoff profile `(-b, …, -b)`. -/
theorem exercise_261_3_b_singleton {U : Type*} {N : Finset U} {c b : ℝ} (hcb : c ≤ b)
    (hbn : b ≤ (N.card : ℝ) * c) (hcase : b = (N.card : ℝ) * c ∨ N.card = 1) :
    (lakeGame N c b).core = {x | ∀ i ∈ N, x i = -b} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hlow : ∀ i ∈ N, -b ≤ x i := by
      intro i hi
      have h := TUGame.worth_le_sum_of_mem_core hx (S := {i})
        (Finset.singleton_subset_iff.2 hi)
      change -(((({i} : Finset U).card : ℕ) : ℝ) *
        min ((N.card : ℝ) * c) (((N.card : ℝ) - ({i} : Finset U).card) * c + b)) ≤ _ at h
      rw [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, one_mul] at h
      have hmin : min ((N.card : ℝ) * c) (((N.card : ℝ) - 1) * c + b) ≤ b := by
        rcases hcase with hb | hn
        · rw [hb]
          exact min_le_left _ _
        · have : ((N.card : ℝ) - 1) * c + b = b := by
            rw [hn, Nat.cast_one, sub_self, zero_mul, zero_add]
          rw [this]
          exact min_le_right _ _
      linarith
    have heff := ((lakeGame N c b).mem_core_iff x).1 hx
    have hN : ∑ i ∈ N, x i = -((N.card : ℝ) * b) := by
      rw [← lakeGame_v_N hbn]
      exact heff.1
    have hz : ∑ i ∈ N, (x i + b) = 0 := by
      rw [Finset.sum_add_distrib, hN, Finset.sum_const, nsmul_eq_mul]
      ring
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => by
      have := hlow j hj
      linarith).1 hz i hi
    linarith
  · intro hx
    exact ((lakeGame N c b).mem_core_congr fun i hi => hx i hi).2
      (exercise_261_3_b_nonempty hcb hbn)

/-- **Exercise 261.3(b)** (O&R, p. 261). If `b < nc` and `n ≥ 2`, the core of the pollution
game contains a profile other than `(-b, …, -b)`: shift `ε = min {nc - b, c} > 0` from one
factory to another. -/
theorem exercise_261_3_b_not_singleton {U : Type*} {N : Finset U} {c b : ℝ}
    (hcb : c ≤ b) (hbn : b < (N.card : ℝ) * c) (hn : 2 ≤ N.card) :
    ∃ x ∈ (lakeGame N c b).core, ∃ i ∈ N, x i ≠ -b := by
  classical
  have hnr : (2 : ℝ) ≤ N.card := by exact_mod_cast hn
  have hc : 0 < c := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < N.card)
  set ε := min ((N.card : ℝ) * c - b) c with hε
  have hεpos : 0 < ε := lt_min (by linarith) hc
  set x : U → ℝ := fun i => -b + (if i = i₁ then ε else 0) - (if i = i₂ then ε else 0)
    with hxdef
  have hsum : ∀ S : Finset U, ∑ i ∈ S, x i =
      -((S.card : ℝ) * b) + (if i₁ ∈ S then ε else 0) - (if i₂ ∈ S then ε else 0) := by
    intro S
    simp only [hxdef, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.sum_ite_eq']
    ring
  refine ⟨x, ?_, i₁, hi₁, ?_⟩
  · rw [TUGame.mem_core_iff]
    refine ⟨?_, fun S hS => ?_⟩
    · change ∑ i ∈ N, x i = (lakeGame N c b).v N
      rw [hsum, lakeGame_v_N hbn.le]
      simp [hi₁, hi₂]
    · change -((S.card : ℝ) * min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b)) ≤ _
      rw [hsum]
      have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.1.card_pos
      have hind : -ε ≤ (if i₁ ∈ S then ε else 0) - (if i₂ ∈ S then ε else 0) := by
        split_ifs <;> linarith
      by_cases hSN : S = N
      · subst hSN
        rw [sub_self, zero_mul, zero_add, min_eq_right hbn.le]
        simp [hi₁, hi₂]
      · have hlt : S.card < N.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS.2, hSN⟩)
        have hsn : (S.card : ℝ) + 1 ≤ N.card := by exact_mod_cast hlt
        have hεc : ε ≤ c := min_le_right _ _
        have hεb : ε ≤ (N.card : ℝ) * c - b := min_le_left _ _
        have hmc : c ≤ ((N.card : ℝ) - S.card) * c := by nlinarith
        have hmin : b + ε ≤ min ((N.card : ℝ) * c) (((N.card : ℝ) - S.card) * c + b) :=
          le_min (by linarith) (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg S.card)
        nlinarith [mul_nonneg (sub_nonneg.2 hS1) hεpos.le]
  · simp [hxdef, h12, hεpos.ne']

/-- **Exercise 261.3(b)** (O&R, p. 261). Under `c ≤ b ≤ nc` (with `n ≥ 1` factories) the core of
the pollution game is always nonempty, and it consists of a single payoff profile (on `N`) if
and only if `b = nc` or `n = 1`. -/
theorem exercise_261_3_b {U : Type*} {N : Finset U} {c b : ℝ} (hn : 1 ≤ N.card) (hcb : c ≤ b)
    (hbn : b ≤ (N.card : ℝ) * c) :
    (lakeGame N c b).core.Nonempty ∧
      ((∀ x ∈ (lakeGame N c b).core, ∀ y ∈ (lakeGame N c b).core, ∀ i ∈ N, x i = y i) ↔
        (b = (N.card : ℝ) * c ∨ N.card = 1)) := by
  refine ⟨⟨_, exercise_261_3_b_nonempty hcb hbn⟩, ⟨fun h => ?_, fun hcase x hx y hy i hi => ?_⟩⟩
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x, hx, i, hi, hne⟩ :=
      exercise_261_3_b_not_singleton hcb (lt_of_le_of_ne hbn hcon.1) (by omega)
    exact hne (h x hx _ (exercise_261_3_b_nonempty hcb hbn) i hi)
  · rw [exercise_261_3_b_singleton hcb hbn hcase] at hx hy
    rw [hx i hi, hy i hi]

end OR.Core
