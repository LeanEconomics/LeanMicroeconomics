/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.StableExamples
import ORCore.Market

/-!
# The bargaining set (O&R, §14.3.1, pp. 281–283)

* **Definition 282.1** (pp. 281–282): objections `(y, S)` of `i` against `j` to an imputation
  `x` (`IsBSObjection`), counterobjections `(z, T)` (`IsBSCounterobjection`) and the bargaining
  set (`bargainingSet`, `definition_282_1`). An objection exists iff some coalition containing
  `i` but not `j` has positive excess (`bsObjection_exists_iff`); a counterobjection exists iff
  `v(T)` covers `y` on `T ∩ S` and `x` on `T \ S` (`bsCounter_exists_iff`). A coalition `T`
  with `e(T, x) ≥ e(S, x)` always gives a counterobjection (`bsCounter_of_excess_le`, the core
  of the proof of Lemma 285.1), and so does `T = {j}` when `xⱼ = v({j})`
  (`bsCounter_singleton`); hence imputations at which every pair `i ≠ j` has a coalition of
  maximal excess containing `j` but not `i` are in the bargaining set
  (`mem_bargainingSet_of_forall_exists_max`).
* **Claim 14.3 c** (p. 282): an imputation is in the core iff no player has an objection
  against another (`claim_14_3_c`); hence the core is a subset of the bargaining set
  (`core_subset_bargainingSet`).
* **Example 282.2**: the bargaining set of the three-player majority game is `{(⅓, ⅓, ⅓)}`
  (`example_282_2`). The book's argument needs the objection to exist, which happens iff
  `xⱼ > 0` (`example_282_2_objection_iff`); correction.
* **Example 282.3** ("My aunt and I", pp. 282–283, `auntGame`): the bargaining set is
  `{(1 - 3α, α, α, α) : 1/7 ≤ α ≤ 1/5}` (`example_282_3_a`) and the core is empty
  (`example_282_3_b`). Objections of the aunt via a three-player coalition also exist; they
  are answered when `α ≤ 1/4` (handled in the proof; correction).
* **Exercise 283.1** (p. 283), the market of Exercise 265.2 (ORCore's `exercise265Market`):
  the bargaining set is `{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}` (`exercise_283_1_a`),
  while the core is the single point `α = 0` (`exercise_283_1_b`). The proof of `⊆` gives, for
  unequal payoffs of two workers or of the two capital owners, an explicit objection without
  counterobjection (`market_workers_unanswered`, `market_owners_unanswered`).

Verbal (source map): the interpretation of objections and counterobjections (claims 14.3 a, b),
the "muted competition" remark (claim 14.3 e, whose content is `exercise_283_1_b`) and the
interpretation asked for in Exercise 283.1. Nonemptiness of the bargaining set (claim 14.3 d)
is Corollary 288.3 (`corollary_288_3`, module `NucleolusExistence`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Definition 282.1 -/

/-- **Definition 282.1** (O&R, p. 281). The pair `(y, S)` is an objection of `i` against `j`
to `x`: `S` is a coalition containing `i` but not the player `j`, `y` is `S`-feasible and
`yₖ > xₖ` for all `k ∈ S`. -/
def IsBSObjection (G : TUGame U) (i j : U) (x y : U → ℝ) (S : Finset U) : Prop :=
  IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ G.IsSFeasible S y ∧ ∀ k ∈ S, x k < y k

/-- **Definition 282.1** (O&R, p. 281). The pair `(z, T)` is a counterobjection to the objection
`(y, S)` of `i` against `j` (to `x`): `T` is a coalition containing `j` but not `i`, `z` is
`T`-feasible, `zₖ ≥ xₖ` for `k ∈ T \ S` and `zₖ ≥ yₖ` for `k ∈ T ∩ S`. -/
def IsBSCounterobjection (G : TUGame U) (i j : U) (x y : U → ℝ) (S : Finset U) (z : U → ℝ)
    (T : Finset U) : Prop :=
  IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ G.IsSFeasible T z ∧ (∀ k ∈ T, k ∉ S → x k ≤ z k) ∧
    ∀ k ∈ T, k ∈ S → y k ≤ z k

/-- **Definition 282.1** (O&R, p. 282). The bargaining set: the imputations `x` such that every
objection of any player against any other player to `x` has a counterobjection. -/
def bargainingSet (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ i j y S, IsBSObjection G i j x y S →
    ∃ z T, IsBSCounterobjection G i j x y S z T}

/-- **Definition 282.1** (O&R, p. 282), name of the book item, unfolded. -/
theorem definition_282_1 (G : TUGame U) (x : U → ℝ) :
    x ∈ bargainingSet G ↔ x ∈ imputations G ∧ ∀ i j : U, ∀ y : U → ℝ, ∀ S : Finset U,
      (IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ ∑ k ∈ S, y k = G.v S ∧
        ∀ k ∈ S, x k < y k) →
      ∃ z : U → ℝ, ∃ T : Finset U, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
        ∑ k ∈ T, z k = G.v T ∧ (∀ k ∈ T, k ∉ S → x k ≤ z k) ∧ ∀ k ∈ T, k ∈ S → y k ≤ z k :=
  Iff.rfl

/-- An objection is an objection of one player against a different player. -/
theorem IsBSObjection.ne {G : TUGame U} {i j : U} {x y : U → ℝ} {S : Finset U}
    (h : IsBSObjection G i j x y S) : i ≠ j := by
  rintro rfl
  exact h.2.2.2.1 h.2.1

/-- **Remark** (O&R, p. 282). Player `i` has an objection against `j` via `S` iff `S` is a
coalition containing `i` but not the player `j` with `x(S) < v(S)` (positive excess). -/
theorem bsObjection_exists_iff (G : TUGame U) (i j : U) (x : U → ℝ) (S : Finset U) :
    (∃ y, IsBSObjection G i j x y S) ↔
      IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ ∑ k ∈ S, x k < G.v S := by
  constructor
  · rintro ⟨y, hS, hi, hj, hjS, hy, hlt⟩
    refine ⟨hS, hi, hj, hjS, ?_⟩
    rw [← hy]
    exact Finset.sum_lt_sum_of_nonempty hS.1 hlt
  · rintro ⟨hS, hi, hj, hjS, hlt⟩
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.1.card_pos
    set d : ℝ := (G.v S - ∑ k ∈ S, x k) / S.card with hd
    have hd0 : 0 < d := div_pos (by linarith) hc
    refine ⟨fun k => x k + d, hS, hi, hj, hjS, ?_, fun k _ => by linarith⟩
    change ∑ k ∈ S, (x k + d) = G.v S
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hd, mul_div_cancel₀ _ hc.ne']
    ring

/-- **Remark** (O&R, p. 282). A counterobjection `(z, T)` to `(y, S)` exists iff `T` is a
coalition containing `j` but not `i` with `v(T) ≥ y(T ∩ S) + x(T \ S)`, written as the sum over
`T` of `y` on `S` and `x` off `S`. -/
theorem bsCounter_exists_iff [DecidableEq U] (G : TUGame U) (i j : U) (x y : U → ℝ)
    (S T : Finset U) :
    (∃ z, IsBSCounterobjection G i j x y S z T) ↔
      IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
        ∑ k ∈ T, (if k ∈ S then y k else x k) ≤ G.v T := by
  constructor
  · rintro ⟨z, hT, hj, hi, hz, hx, hy⟩
    refine ⟨hT, hj, hi, ?_⟩
    rw [← hz]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs with hkS
    · exact hy k hk hkS
    · exact hx k hk hkS
  · rintro ⟨hT, hj, hi, hle⟩
    have hc : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.1.card_pos
    set d : ℝ := (G.v T - ∑ k ∈ T, (if k ∈ S then y k else x k)) / T.card with hd
    have hd0 : 0 ≤ d := div_nonneg (by linarith) hc.le
    refine ⟨fun k => (if k ∈ S then y k else x k) + d, hT, hj, hi, ?_, fun k _ hkS => ?_,
      fun k _ hkS => ?_⟩
    · change ∑ k ∈ T, ((if k ∈ S then y k else x k) + d) = G.v T
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hd,
        mul_div_cancel₀ _ hc.ne']
      ring
    · simp only [hkS, ↓reduceIte]
      linarith
    · simp only [hkS, ↓reduceIte]
      linarith

/-- The counterobjection criterion when `y = x` off `S`: `y(T) ≤ v(T)`. -/
theorem bsCounter_exists_iff_of_eq (G : TUGame U) (i j : U) {x y : U → ℝ}
    {S : Finset U} (hy : ∀ k, k ∉ S → y k = x k) (T : Finset U) :
    (∃ z, IsBSCounterobjection G i j x y S z T) ↔
      IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ ∑ k ∈ T, y k ≤ G.v T := by
  classical
  rw [bsCounter_exists_iff]
  have h : ∀ k, (if k ∈ S then y k else x k) = y k := fun k => by
    split_ifs with hk
    · rfl
    · exact (hy k hk).symm
  simp only [h]

/-- **Lemma 285.1, proof** (O&R, p. 285). If `T` contains `j` but not `i` and
`e(T, x) ≥ e(S, x)`, then `T` supports a counterobjection to any objection `(y, S)` of `i`
against `j`: `v(T) ≥ x(T) + (y - x)(S) ≥ y(T ∩ S) + x(T \ S)`. -/
theorem bsCounter_of_excess_le {G : TUGame U} {i j : U} {x y : U → ℝ} {S T : Finset U}
    (hobj : IsBSObjection G i j x y S) (hT : IsCoalition G.N T) (hjT : j ∈ T) (hiT : i ∉ T)
    (hle : excess G S x ≤ excess G T x) :
    ∃ z, IsBSCounterobjection G i j x y S z T := by
  classical
  rw [bsCounter_exists_iff]
  refine ⟨hT, hjT, hiT, ?_⟩
  have hsplit : ∑ k ∈ T, (if k ∈ S then y k else x k) =
      ∑ k ∈ T, x k + ∑ k ∈ T ∩ S, (y k - x k) := by
    rw [← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hsub : ∑ k ∈ T ∩ S, (y k - x k) ≤ ∑ k ∈ S, (y k - x k) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k hk _ => by
      linarith [hobj.2.2.2.2.2 k hk]
  have hS : ∑ k ∈ S, (y k - x k) = excess G S x := by
    rw [Finset.sum_sub_distrib, excess, hobj.2.2.2.2.1]
  rw [hsplit]
  unfold excess at hle hS
  linarith

/-- **Lemma 285.1, proof** (O&R, p. 285). If `xⱼ = v({j})` then `({j}, z)` with
`zⱼ = v({j})` is a counterobjection to every objection of `i` against `j`. -/
theorem bsCounter_singleton {G : TUGame U} {i j : U} {x y : U → ℝ} {S : Finset U}
    (hobj : IsBSObjection G i j x y S) (hxj : x j = G.v {j}) :
    ∃ z, IsBSCounterobjection G i j x y S z {j} := by
  classical
  rw [bsCounter_exists_iff]
  refine ⟨⟨Finset.singleton_nonempty j, Finset.singleton_subset_iff.2 hobj.2.2.1⟩,
    Finset.mem_singleton_self j, fun h => hobj.ne (Finset.mem_singleton.1 h), ?_⟩
  simp [hobj.2.2.2.1, hxj]

/-- A sufficient condition for membership: `x` is an imputation and for every pair of distinct
players `i, j` some coalition containing `j` but not `i` has maximal excess. -/
theorem mem_bargainingSet_of_forall_exists_max {G : TUGame U} {x : U → ℝ}
    (hx : x ∈ imputations G)
    (h : ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j → ∃ T, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∀ S, IsCoalition G.N S → excess G S x ≤ excess G T x) :
    x ∈ bargainingSet G := by
  refine ⟨hx, fun i j y S hobj => ?_⟩
  obtain ⟨T, hT, hjT, hiT, hmax⟩ :=
    h i (hobj.1.2 hobj.2.1) j hobj.2.2.1 hobj.ne
  obtain ⟨z, hz⟩ := bsCounter_of_excess_le hobj hT hjT hiT (hmax S hobj.1)
  exact ⟨z, T, hz⟩

/-- Exchanging `i ∈ S` for `j ∉ S`: the coalition `T = (S \ {i}) ∪ {j}` contains `j` but not
`i`, and has the same number of members as `S`. -/
theorem swap_coalition [DecidableEq U] {N S : Finset U} {i j : U} (hS : S ⊆ N) (hi : i ∈ S)
    (hj : j ∈ N) (hjS : j ∉ S) :
    IsCoalition N (insert j (S.erase i)) ∧ j ∈ insert j (S.erase i) ∧
      i ∉ insert j (S.erase i) ∧ (insert j (S.erase i)).card = S.card := by
  have hij : i ≠ j := fun h => hjS (h ▸ hi)
  have hjE : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
  refine ⟨⟨Finset.insert_nonempty _ _, Finset.insert_subset hj
    ((Finset.erase_subset _ _).trans hS)⟩, Finset.mem_insert_self _ _, ?_, ?_⟩
  · simp [hij]
  · rw [Finset.card_insert_of_notMem hjE, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.2 ⟨i, hi⟩
    omega

/-! ### Claim 14.3 c: core and bargaining set -/

/-- **Claim** (O&R, §14.3.1, p. 282). An imputation is in the core iff no player has an
objection against any other player. -/
theorem claim_14_3_c {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    x ∈ G.core ↔ ∀ i j y S, ¬ IsBSObjection G i j x y S := by
  constructor
  · intro hc i j y S hobj
    rw [TUGame.mem_core_iff] at hc
    have h1 := hc.2 S hobj.1
    have h2 := ((bsObjection_exists_iff G i j x S).1 ⟨y, hobj⟩).2.2.2.2
    linarith
  · intro hno
    rw [TUGame.mem_core_iff]
    refine ⟨hx.1, fun S hS => ?_⟩
    by_contra hlt
    push Not at hlt
    have hSN : S ≠ G.N := by
      rintro rfl
      linarith [hx.1]
    obtain ⟨j, hjN, hjS⟩ : ∃ j ∈ G.N, j ∉ S := by
      by_contra hall
      push Not at hall
      exact hSN (Finset.Subset.antisymm hS.2 hall)
    obtain ⟨i, hi⟩ := hS.1
    obtain ⟨y, hy⟩ := (bsObjection_exists_iff G i j x S).2 ⟨hS, hi, hjN, hjS, hlt⟩
    exact hno i j y S hy

/-- **Claim** (O&R, §14.3.1, p. 282). The core is a subset of the bargaining set. -/
theorem core_subset_bargainingSet (G : TUGame U) : G.core ⊆ bargainingSet G := by
  intro x hx
  have hxi := core_subset_imputations G hx
  exact ⟨hxi, fun i j y S hobj => absurd hobj ((claim_14_3_c hxi).1 hx i j y S)⟩

/-- The bargaining set consists of imputations. -/
theorem bargainingSet_subset_imputations (G : TUGame U) : bargainingSet G ⊆ imputations G :=
  fun _ hx => hx.1

/-! ### Example 282.2: the three-player majority game -/

/-- In `Fin 3`, a set containing `b` but not `a` is `{b}` or `{b, c}` (`a, b, c` distinct). -/
theorem bs_fin3_subset {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : Finset (Fin 3)} (hb : b ∈ T) (ha : a ∉ T) : T = {b} ∨ T = {b, c} := by
  by_cases hc : c ∈ T
  · right
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      rcases stable_fin3_eq_or hab hac hbc p with rfl | rfl | rfl
      · exact absurd hp ha
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> assumption
  · left
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      rcases stable_fin3_eq_or hab hac hbc p with rfl | rfl | rfl
      · exact absurd hp ha
      · rfl
      · exact absurd hp hc
    · rintro rfl
      exact hb

/-- The third player. -/
theorem bs_fin3_third {i j : Fin 3} (hij : i ≠ j) : ∃ h : Fin 3, i ≠ h ∧ j ≠ h := by
  revert i j
  decide

/-- The worth in the majority game `majority3Game 1` of a two-player coalition. -/
theorem majority3_v_pair {i j : Fin 3} (hij : i ≠ j) : (majority3Game 1).v {i, j} = 1 := by
  simp [majority3Game, Finset.card_pair hij]

/-- The worth in the majority game of a one-player coalition. -/
theorem majority3_v_singleton (i : Fin 3) : (majority3Game 1).v {i} = 0 := by
  simp [majority3Game]

/-- **Example 282.2** (O&R, p. 282), the step of the book's argument, made precise. In the
three-player majority game, player `i` has an objection against `j ≠ i` to the imputation `x`
iff `xⱼ > 0` (the objection uses `{i, h}`, `h` the third player). The book's inference
"`x_j ≤ x_i` for all `i, j`" therefore holds only for `x_j > 0`. -/
theorem example_282_2_objection_iff {x : Fin 3 → ℝ} (hx : x ∈ imputations (majority3Game 1))
    {i j : Fin 3} (hij : i ≠ j) :
    (∃ y S, IsBSObjection (majority3Game 1) i j x y S) ↔ 0 < x j := by
  obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
  have hx' := majority3_mem_imputations.1 hx
  have hs := stable_fin3_sum hij hih hjh x
  constructor
  · rintro ⟨y, S, hobj⟩
    obtain ⟨-, hiS, -, hjS, hlt⟩ := (bsObjection_exists_iff _ i j x S).1 ⟨y, hobj⟩
    rcases bs_fin3_subset hij.symm hjh hih hiS hjS with rfl | rfl
    · rw [majority3_v_singleton, Finset.sum_singleton] at hlt
      linarith [hx'.1 i]
    · rw [majority3_v_pair hih, Finset.sum_pair hih] at hlt
      linarith [hx'.2]
  · intro hj
    obtain ⟨y, hy⟩ := (bsObjection_exists_iff _ i j x {i, h}).2
      ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
        by simp [hij.symm, hjh], by rw [majority3_v_pair hih, Finset.sum_pair hih]; linarith⟩
    exact ⟨y, _, hy⟩

/-- **Example 282.2** (O&R, p. 282), main step. If `x` is in the bargaining set of the
three-player majority game, `i ≠ j` and `xⱼ > 0`, then `xⱼ ≤ xᵢ`: otherwise `i` objects via
`{i, h}` giving `h` more than `1 - xⱼ`, and `j` has no counterobjection. -/
theorem majority3_bs_le {x : Fin 3 → ℝ} (hx : x ∈ bargainingSet (majority3Game 1)) {i j : Fin 3}
    (hij : i ≠ j) (hj : 0 < x j) : x j ≤ x i := by
  classical
  obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
  have hx' := majority3_mem_imputations.1 hx.1
  have hs := stable_fin3_sum hij hih hjh x
  by_contra hlt
  push Not at hlt
  set yh : ℝ := (max (x h) (1 - x j) + (1 - x i)) / 2 with hyh
  have hmax : max (x h) (1 - x j) < 1 - x i := max_lt (by linarith [hx'.2]) (by linarith)
  have hyh1 : yh < 1 - x i := by rw [hyh]; linarith
  have hyh2 : max (x h) (1 - x j) < yh := by rw [hyh]; linarith
  have hyh3 : x h < yh := lt_of_le_of_lt (le_max_left _ _) hyh2
  have hyh4 : 1 - x j < yh := lt_of_le_of_lt (le_max_right _ _) hyh2
  set y : Fin 3 → ℝ := fun p => if p = i then 1 - yh else if p = h then yh else x p with hy
  have hyi : y i = 1 - yh := by simp [y]
  have hyhh : y h = yh := by simp [y, hih.symm]
  have hyj : y j = x j := by simp [y, hij.symm, hjh]
  have hoff : ∀ p, p ∉ ({i, h} : Finset (Fin 3)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2]
  have hobj : IsBSObjection (majority3Game 1) i j x y {i, h} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hij.symm, hjh], ?_, ?_⟩
    · change ∑ p ∈ {i, h}, y p = _
      rw [Finset.sum_pair hih, hyi, hyhh, majority3_v_pair hih]
      ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [hyi]
        linarith
      · rw [hyhh]
        exact hyh3
  obtain ⟨z, T, hz⟩ := hx.2 i j y {i, h} hobj
  obtain ⟨-, hjT, hiT, hle⟩ :=
    (bsCounter_exists_iff_of_eq (majority3Game 1) i j hoff T).1 ⟨z, hz⟩
  rcases bs_fin3_subset hij hih hjh hjT hiT with rfl | rfl
  · rw [Finset.sum_singleton, majority3_v_singleton, hyj] at hle
    linarith
  · rw [Finset.sum_pair hjh, majority3_v_pair hjh, hyj, hyhh] at hle
    linarith

/-- **Example 282.2** (O&R, p. 282). The bargaining set of the three-player majority game
(`majority3Game 1`) is `{(⅓, ⅓, ⅓)}`. -/
theorem example_282_2 :
    bargainingSet (majority3Game 1) = {fun _ => (1 / 3 : ℝ)} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hx' := majority3_mem_imputations.1 hx.1
    have hpos : ∀ p, 0 < x p := by
      intro p
      obtain ⟨j, k, hpj, hpk, hjk⟩ := stable_fin3_others p
      have hs := stable_fin3_sum hpj hpk hjk x
      by_contra hp
      push Not at hp
      have hp0 : x p = 0 := le_antisymm hp (hx'.1 p)
      rcases lt_or_ge 0 (x j) with hj | hj
      · linarith [majority3_bs_le hx hpj hj]
      · have hk : 0 < x k := by linarith [hx'.2, hx'.1 j]
        linarith [majority3_bs_le hx hpk hk]
    have heq : ∀ i j, i ≠ j → x i = x j := fun i j hij =>
      le_antisymm (majority3_bs_le hx hij.symm (hpos i)) (majority3_bs_le hx hij (hpos j))
    funext p
    obtain ⟨j, k, hpj, hpk, hjk⟩ := stable_fin3_others p
    have hs := stable_fin3_sum hpj hpk hjk x
    have h1 := heq p j hpj
    have h2 := heq p k hpk
    linarith [hx'.2]
  · rintro rfl
    have himp : (fun _ => (1 / 3 : ℝ)) ∈ imputations (majority3Game 1) := by
      rw [majority3_mem_imputations]
      refine ⟨fun _ => by norm_num, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    refine mem_bargainingSet_of_forall_exists_max himp fun i _ j _ hij => ?_
    obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
    refine ⟨{j, h}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp,
      by simp [hij, hih], fun S hS => ?_⟩
    have hT : excess (majority3Game 1) {j, h} (fun _ => (1 / 3 : ℝ)) = 1 / 3 := by
      rw [excess, majority3_v_pair hjh, Finset.sum_const, Finset.card_pair hjh]
      norm_num
    rw [hT, excess, Finset.sum_const, nsmul_eq_mul]
    have h1 : 1 ≤ S.card := hS.1.card_pos
    have h3 : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    change (if S.card = 3 then (1 : ℝ) else if S.card = 2 then 1 else 0) - _ ≤ _
    interval_cases S.card <;> norm_num

/-! ### Example 282.3: "My aunt and I" -/

/-- **Example 282.3** (O&R, pp. 282–283). The simple game "My aunt and I": players `0` (the
aunt, the book's player 1) and `1, 2, 3` (the book's 2, 3, 4); `v(S) = 1` iff `S` contains
`{1, 2, 3}` or the aunt together with another player. -/
def auntGame : TUGame (Fin 4) where
  N := Finset.univ
  v S := if (1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S) ∨ (0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S ∨ 3 ∈ S)) then 1 else 0
  v_empty := by simp

/-- The players of the aunt game. -/
theorem aunt_N : auntGame.N = Finset.univ := rfl

/-- Sums over a subset of `Fin 4`. -/
theorem fin4_sum {M : Type*} [AddCommMonoid M] (T : Finset (Fin 4)) (f : Fin 4 → M) :
    ∑ p ∈ T, f p = (if 0 ∈ T then f 0 else 0) + (if 1 ∈ T then f 1 else 0) +
      (if 2 ∈ T then f 2 else 0) + (if 3 ∈ T then f 3 else 0) := by
  have h : ∑ p ∈ T, f p = ∑ p, (if p ∈ T then f p else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_four]

/-- Worths in the aunt game are at most `1`. -/
theorem aunt_v_le_one (T : Finset (Fin 4)) : auntGame.v T ≤ 1 := by
  change (if _ then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

/-- Worths in the aunt game are `0` or `1`. -/
theorem aunt_v_cases (T : Finset (Fin 4)) : auntGame.v T = 0 ∨ auntGame.v T = 1 := by
  change (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
  split_ifs <;> norm_num

/-- The imputations of the aunt game: nonnegative profiles summing to `1`. -/
theorem aunt_mem_imputations {x : Fin 4 → ℝ} :
    x ∈ imputations auntGame ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 = 1 := by
  have hv1 : auntGame.v Finset.univ = 1 := by simp [auntGame]
  have hv0 : ∀ i, auntGame.v {i} = 0 := by
    intro i
    fin_cases i <;> simp [auntGame]
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun i => by simpa [hv0 i] using hi i (Finset.mem_univ i), ?_⟩
    rw [aunt_N, hv1, Fin.sum_univ_four] at hs
    exact hs
  · rintro ⟨hi, hs⟩
    refine ⟨?_, fun i _ => by simpa [hv0 i] using hi i⟩
    rw [aunt_N, hv1, Fin.sum_univ_four]
    exact hs

/-- The players other than the aunt. -/
theorem aunt_ne_zero_cases {k : Fin 4} (hk : k ≠ 0) : k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k
  decide

/-- **Example 282.3** (O&R, p. 283), first step. In the bargaining set of the aunt game the
players `1, 2, 3` (the book's 2, 3, 4) get the same payoff: if `xₖ < xₗ` then `k` objects
against `l` via `{0, k}` (the aunt and `k`) and `l` has no counterobjection. -/
theorem aunt_bs_le {x : Fin 4 → ℝ} (hx : x ∈ bargainingSet auntGame) {k l : Fin 4} (hk : k ≠ 0)
    (hl : l ≠ 0) (hkl : k ≠ l) : x l ≤ x k := by
  obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
  by_contra hlt
  push Not at hlt
  have hx0 : x 0 + x k + x l ≤ 1 := by
    rcases aunt_ne_zero_cases hk with rfl | rfl | rfl <;>
      rcases aunt_ne_zero_cases hl with rfl | rfl | rfl <;>
      first | exact absurd rfl hkl | linarith [hpos 0, hpos 1, hpos 2, hpos 3]
  set yk : ℝ := (x k + x l) / 2 with hyk
  set y : Fin 4 → ℝ := fun p => if p = k then yk else if p = 0 then 1 - yk else x p with hy
  have hyk' : y k = yk := by simp [y]
  have hy0 : y 0 = 1 - yk := by simp [y, Ne.symm hk]
  have hyl : y l = x l := by simp [y, Ne.symm hkl, hl]
  have hoff : ∀ p, p ∉ ({0, k} : Finset (Fin 4)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2]
  have hnn : ∀ p, 0 ≤ y p := by
    intro p
    simp only [y]
    split_ifs
    · linarith [hpos k]
    · linarith [hpos k, hpos 0]
    · exact hpos p
  have hvS : auntGame.v {0, k} = 1 := by
    rcases aunt_ne_zero_cases hk with rfl | rfl | rfl <;> simp [auntGame]
  have hobj : IsBSObjection auntGame k l x y {0, k} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hl, hkl.symm], ?_, ?_⟩
    · change ∑ p ∈ {0, k}, y p = _
      rw [Finset.sum_pair (Ne.symm hk), hy0, hyk', hvS]
      ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [hy0]
        linarith [hpos k]
      · rw [hyk']
        linarith
  obtain ⟨z, T, hz⟩ := hx.2 k l y {0, k} hobj
  obtain ⟨-, hlT, hkT, hle⟩ := (bsCounter_exists_iff_of_eq auntGame k l hoff T).1 ⟨z, hz⟩
  by_cases h0T : (0 : Fin 4) ∈ T
  · have hsub : ∑ p ∈ {0, l}, y p ≤ ∑ p ∈ T, y p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hnn p
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    rw [Finset.sum_pair (Ne.symm hl), hy0, hyl] at hsub
    linarith [aunt_v_le_one T]
  · have hv0 : auntGame.v T = 0 := by
      rcases aunt_ne_zero_cases hk with rfl | rfl | rfl <;> simp [auntGame, h0T, hkT]
    have hsub : y l ≤ ∑ p ∈ T, y p := Finset.single_le_sum (fun p _ => hnn p) hlT
    rw [hyl] at hsub
    linarith [hpos k]

/-- **Example 282.3** (O&R, p. 283). At `x = (1 - 3α, α, α, α)` in the bargaining set,
`α ≥ 1/7`: otherwise player `1` objects against the aunt via `{1, 2, 3}`, giving the other two
more than `3α`, and the aunt has no counterobjection. -/
theorem aunt_bs_ge {x : Fin 4 → ℝ} (hx : x ∈ bargainingSet auntGame) (h12 : x 1 = x 2)
    (h13 : x 1 = x 3) : 1 / 7 ≤ x 1 := by
  obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
  by_contra hlt
  push Not at hlt
  set g : ℝ := 1 - 7 * x 1 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set y : Fin 4 → ℝ := fun p =>
    if p = 0 then x 0 else if p = 1 then x 1 + g / 3 else 3 * x 1 + g / 3 with hy
  have hoff : ∀ p, p ∉ ({1, 2, 3} : Finset (Fin 4)) → y p = x p := by
    intro p hp
    have : p = 0 := by revert p; decide
    simp [y, this]
  have hobj : IsBSObjection auntGame 1 0 x y {1, 2, 3} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp, ?_, ?_⟩
    · change ∑ p ∈ {1, 2, 3}, y p = _
      simp [y, auntGame, hg]
      ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp [y] <;> linarith [hpos 1]
  obtain ⟨z, T, hz⟩ := hx.2 1 0 y {1, 2, 3} hobj
  obtain ⟨-, h0T, h1T, hle⟩ := (bsCounter_exists_iff_of_eq auntGame 1 0 hoff T).1 ⟨z, hz⟩
  rw [fin4_sum] at hle
  by_cases h2T : (2 : Fin 4) ∈ T <;> by_cases h3T : (3 : Fin 4) ∈ T <;>
    simp [auntGame, y, h0T, h1T, h2T, h3T] at hle <;> linarith [hpos 1]

/-- **Example 282.3** (O&R, p. 283). At `x = (1 - 3α, α, α, α)` in the bargaining set,
`α ≤ 1/5`: otherwise the aunt objects against player `1` via `{0, 2}`, giving `2` more than
`1 - 2α`, and `1` has no counterobjection. -/
theorem aunt_bs_le_fifth {x : Fin 4 → ℝ} (hx : x ∈ bargainingSet auntGame) (h12 : x 1 = x 2)
    (h13 : x 1 = x 3) : x 1 ≤ 1 / 5 := by
  obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
  by_contra hlt
  push Not at hlt
  set y2 : ℝ := (max (x 1) (1 - 2 * x 1) + 3 * x 1) / 2 with hy2
  have hm : max (x 1) (1 - 2 * x 1) < 3 * x 1 := max_lt (by linarith) (by linarith)
  have hy2a : y2 < 3 * x 1 := by rw [hy2]; linarith
  have hy2b : max (x 1) (1 - 2 * x 1) < y2 := by rw [hy2]; linarith
  have hy2c : x 1 < y2 := lt_of_le_of_lt (le_max_left _ _) hy2b
  have hy2d : 1 - 2 * x 1 < y2 := lt_of_le_of_lt (le_max_right _ _) hy2b
  set y : Fin 4 → ℝ := fun p => if p = 0 then 1 - y2 else if p = 2 then y2 else x p with hy
  have hoff : ∀ p, p ∉ ({0, 2} : Finset (Fin 4)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2]
  have hobj : IsBSObjection auntGame 0 1 x y {0, 2} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp, ?_, ?_⟩
    · change ∑ p ∈ {0, 2}, y p = _
      simp [y, auntGame]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [y] <;> linarith
  obtain ⟨z, T, hz⟩ := hx.2 0 1 y {0, 2} hobj
  obtain ⟨-, h1T, h0T, hle⟩ := (bsCounter_exists_iff_of_eq auntGame 0 1 hoff T).1 ⟨z, hz⟩
  rw [fin4_sum] at hle
  by_cases h2T : (2 : Fin 4) ∈ T <;> by_cases h3T : (3 : Fin 4) ∈ T <;>
    simp [auntGame, y, h0T, h1T, h2T, h3T] at hle <;> linarith [hpos 1]

/-- **Example 282.3** (O&R, pp. 282–283), membership. For `1/7 ≤ α ≤ 1/5`, the imputation
`(1 - 3α, α, α, α)` is in the bargaining set: every objection has a counterobjection (the
aunt's objections are answered by `{1, 2, 3}`, objections against the aunt by `{0, l}` for a
player `l` given at most `3α`, objections among `1, 2, 3` by `{0, j}`). -/
theorem aunt_mem_bs {α : ℝ} (h1 : 1 / 7 ≤ α) (h2 : α ≤ 1 / 5) :
    ![1 - 3 * α, α, α, α] ∈ bargainingSet auntGame := by
  have himp : ![1 - 3 * α, α, α, α] ∈ imputations auntGame := by
    rw [aunt_mem_imputations]
    refine ⟨fun i => ?_, by simp; ring⟩
    fin_cases i <;> simp <;> linarith
  refine ⟨himp, fun i j y S hobj => ?_⟩
  have hvS : auntGame.v S = 1 := by
    obtain ⟨-, -, -, -, hlt⟩ := (bsObjection_exists_iff _ i j _ S).1 ⟨y, hobj⟩
    have hnn : 0 ≤ ∑ k ∈ S, ![1 - 3 * α, α, α, α] k :=
      Finset.sum_nonneg fun k _ => (aunt_mem_imputations.1 himp).1 k
    rcases aunt_v_cases S with h | h
    · linarith
    · exact h
  obtain ⟨-, hiS, -, hjS, hyS, hlt⟩ := hobj
  have hyS' : ∑ k ∈ S, y k = 1 := hyS.trans hvS
  rw [fin4_sum] at hyS'
  have a0 := hlt 0
  have a1 := hlt 1
  have a2 := hlt 2
  have a3 := hlt 3
  suffices hT : ∃ T, IsCoalition auntGame.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∑ k ∈ T, (if k ∈ S then y k else ![1 - 3 * α, α, α, α] k) ≤ auntGame.v T by
    obtain ⟨T, hT⟩ := hT
    obtain ⟨z, hz⟩ := (bsCounter_exists_iff auntGame i j _ y S T).2 hT
    exact ⟨z, T, hz⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hiS hjS
    | skip
  -- `i = 0` (the aunt) against `j ∈ {1, 2, 3}`: `T = {1, 2, 3}`.
  · refine ⟨{1, 2, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{1, 2, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{1, 2, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  -- `i = 1` against the aunt: `T = {0, 2}` or `{0, 3}`.
  · by_cases hl : y 2 ≤ 3 * α
    · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
    · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
  -- `i = 1` against `j ∈ {2, 3}`: `T = {0, j}`.
  · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  -- `i = 2` against the aunt.
  · by_cases hl : y 1 ≤ 3 * α
    · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
    · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
  -- `i = 2` against `j ∈ {1, 3}`.
  · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  -- `i = 3` against the aunt.
  · by_cases hl : y 1 ≤ 3 * α
    · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
    · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
  -- `i = 3` against `j ∈ {1, 2}`.
  · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith

/-- **Example 282.3** (O&R, p. 283). The bargaining set of the aunt game is
`{(1 - 3α, α, α, α) : 1/7 ≤ α ≤ 1/5}`. -/
theorem example_282_3_a :
    bargainingSet auntGame =
      {x | ∃ α : ℝ, 1 / 7 ≤ α ∧ α ≤ 1 / 5 ∧ x = ![1 - 3 * α, α, α, α]} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
    have h12 : x 1 = x 2 :=
      le_antisymm (aunt_bs_le hx (by decide) (by decide) (by decide))
        (aunt_bs_le hx (by decide) (by decide) (by decide))
    have h13 : x 1 = x 3 :=
      le_antisymm (aunt_bs_le hx (by decide) (by decide) (by decide))
        (aunt_bs_le hx (by decide) (by decide) (by decide))
    refine ⟨x 1, aunt_bs_ge hx h12 h13, aunt_bs_le_fifth hx h12 h13, ?_⟩
    funext p
    fin_cases p <;> simp <;> linarith
  · rintro ⟨α, h1, h2, rfl⟩
    exact aunt_mem_bs h1 h2

/-- The aunt game is a simple game. -/
theorem aunt_isSimple : auntGame.IsSimple :=
  ⟨fun S _ => aunt_v_cases S, by simp [auntGame]⟩

/-- **Example 282.3** (O&R, p. 283). The core of the aunt game is empty (no veto player;
ORCore's `exercise_261_1_a`). -/
theorem example_282_3_b : auntGame.core = ∅ := by
  refine exercise_261_1_a aunt_isSimple fun j hj => ?_
  have hw : ∀ S : Finset (Fin 4), auntGame.v S = 1 → j ∈ S := fun S hS =>
    hj.2 S ⟨by
      rcases S.eq_empty_or_nonempty with rfl | h
      · rw [auntGame.v_empty] at hS
        norm_num at hS
      · exact h, Finset.subset_univ _⟩ hS
  fin_cases j
  · exact absurd (hw {1, 2, 3} (by simp [auntGame])) (by decide)
  · exact absurd (hw {0, 2} (by simp [auntGame])) (by decide)
  · exact absurd (hw {0, 1} (by simp [auntGame])) (by decide)
  · exact absurd (hw {0, 1} (by simp [auntGame])) (by decide)

/-! ### Exercise 283.1: the market of Exercise 265.2 -/

/-- The players of the market game of Exercise 265.2 (ORCore's `exercise265Market`): the two
owners `0, 1` of the first input (the book's 1, 2) and the three owners `2, 3, 4` of the second
(the book's 3, 4, 5). -/
theorem market_N : exercise265Market.game.N = Finset.univ := rfl

/-- One-player coalitions have worth `0` in the market game. -/
theorem market_v_singleton (i : Fin 5) : exercise265Market.game.v {i} = 0 := by
  have h : ∀ i : Fin 5, min (2 * (({i} : Finset (Fin 5)) ∩ {0, 1}).card)
      (({i} : Finset (Fin 5)) \ {0, 1}).card = 0 := by decide
  rw [exercise_265_2_a_worth, h i, Nat.cast_zero]

/-- The grand coalition has worth `3` in the market game. -/
theorem market_v_univ : exercise265Market.game.v Finset.univ = 3 := by
  have h : min (2 * ((Finset.univ : Finset (Fin 5)) ∩ {0, 1}).card)
      ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card = 3 := by decide
  rw [exercise_265_2_a_worth, h, Nat.cast_ofNat]

/-- The imputations of the market game: nonnegative profiles summing to `3`. -/
theorem market_mem_imputations {x : Fin 5 → ℝ} :
    x ∈ imputations exercise265Market.game ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 3 := by
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun i => by simpa [market_v_singleton i] using hi i (Finset.mem_univ i), ?_⟩
    rw [market_N, market_v_univ] at hs
    exact hs
  · rintro ⟨hi, hs⟩
    refine ⟨?_, fun i _ => by simpa [market_v_singleton i] using hi i⟩
    rw [market_N, market_v_univ]
    exact hs

/-- A labelling of the market's players: `{c, c'} = {0, 1}` (owners of the first input) and
`(k, l, m)` a permutation of `(2, 3, 4)` (owners of the second input). -/
def MarketCfg (c c' k l m : Fin 5) : Prop :=
  (c = 0 ∧ c' = 1 ∨ c = 1 ∧ c' = 0) ∧
    (k = 2 ∧ l = 3 ∧ m = 4 ∨ k = 2 ∧ l = 4 ∧ m = 3 ∨ k = 3 ∧ l = 2 ∧ m = 4 ∨
      k = 3 ∧ l = 4 ∧ m = 2 ∨ k = 4 ∧ l = 2 ∧ m = 3 ∨ k = 4 ∧ l = 3 ∧ m = 2)

/-- Exchanging the two owners of the first input. -/
theorem MarketCfg.swap {c c' k l m : Fin 5} (h : MarketCfg c c' k l m) :
    MarketCfg c' c k l m :=
  ⟨h.1.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩), h.2⟩

/-- The five labels of a labelling are distinct. -/
theorem MarketCfg.ne {c c' k l m : Fin 5} (h : MarketCfg c c' k l m) :
    c ≠ c' ∧ c ≠ k ∧ c ≠ l ∧ c ≠ m ∧ c' ≠ k ∧ c' ≠ l ∧ c' ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> decide

/-- Sums over a subset of `Fin 5`. -/
theorem fin5_sum {M : Type*} [AddCommMonoid M] (T : Finset (Fin 5)) (f : Fin 5 → M) :
    ∑ p ∈ T, f p = (if 0 ∈ T then f 0 else 0) + (if 1 ∈ T then f 1 else 0) +
      (if 2 ∈ T then f 2 else 0) + (if 3 ∈ T then f 3 else 0) + (if 4 ∈ T then f 4 else 0) := by
  have h : ∑ p ∈ T, f p = ∑ p, (if p ∈ T then f p else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_five]

/-- Sums over a subset of `Fin 5`, in the order of a labelling. -/
theorem market_sum {M : Type*} [AddCommMonoid M] {c c' k l m : Fin 5}
    (h : MarketCfg c c' k l m) (T : Finset (Fin 5)) (f : Fin 5 → M) :
    ∑ p ∈ T, f p = (if c ∈ T then f c else 0) + (if c' ∈ T then f c' else 0) +
      (if k ∈ T then f k else 0) + (if l ∈ T then f l else 0) + (if m ∈ T then f m else 0) := by
  rw [fin5_sum]
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> abel

/-- The worth `v(T) = min {2 |T ∩ {0, 1}|, |T ∩ {2, 3, 4}|}`, in the order of a labelling. -/
theorem market_v {c c' k l m : Fin 5} (h : MarketCfg c c' k l m) (T : Finset (Fin 5)) :
    exercise265Market.game.v T =
      ((min (2 * ((if c ∈ T then 1 else 0) + (if c' ∈ T then 1 else 0)))
        ((if k ∈ T then 1 else 0) + (if l ∈ T then 1 else 0) + (if m ∈ T then 1 else 0)) : ℕ) :
        ℝ) := by
  have hA : (T ∩ {0, 1}).card = (if c ∈ T then 1 else 0) + (if c' ∈ T then 1 else 0) := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter, market_sum h]
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> simp
  have hW : (T \ {0, 1}).card =
      (if k ∈ T then 1 else 0) + (if l ∈ T then 1 else 0) + (if m ∈ T then 1 else 0) := by
    rw [Finset.sdiff_eq_filter, Finset.card_filter, market_sum h]
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> simp
  rw [exercise_265_2_a_worth, hA, hW]

/-- **Exercise 283.1** (O&R, p. 283), proof of `⊆`, unequal second-input owners. Let `l` be a
best-paid owner of the second input and `xₖ < xₗ`, and let `c` be a worse-paid owner of the
first input. Then `k` has an objection against `l` via `{c, k, m}` without counterobjection
(`y_c > max(x_c, 1 - x_l)`, `y_m > max(x_m, 2 - x_{c'} - x_l)`, `x_k < y_k < x_l`). -/
theorem market_workers_unanswered {x : Fin 5 → ℝ} (hx : x ∈ imputations exercise265Market.game)
    {c c' k l m : Fin 5} (hcfg : MarketCfg c c' k l m) (hcc : x c ≤ x c') (hkl : x k < x l)
    (hml : x m ≤ x l) : x ∉ bargainingSet exercise265Market.game := by
  intro hbs
  obtain ⟨hcc', hck, hcl, hcm, hc'k, hc'l, hc'm, hkl', hkm, hlm⟩ := hcfg.ne
  obtain ⟨hpos, hsum⟩ := market_mem_imputations.1 hx
  have hs : x c + x c' + x k + x l + x m = 3 := by
    rw [← hsum, market_sum hcfg Finset.univ x]
    simp
  have F1 : 1 < x c' + x l := by
    by_contra hF
    push Not at hF
    linarith [hpos c, hpos k, hpos m]
  have F2 : x k + x m < 1 + x l := by
    by_contra hF
    push Not at hF
    linarith [hpos c, hpos c']
  set Lc : ℝ := max (x c) (1 - x l) with hLc
  set Lm : ℝ := max (x m) (2 - x c' - x l) with hLm
  set g : ℝ := 2 - x k - Lc - Lm with hg
  have hg0 : 0 < g := by
    rw [hg, hLc, hLm]
    rcases max_cases (x c) (1 - x l) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (x m) (2 - x c' - x l) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> linarith
  set t : ℝ := min g (x l - x k) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min hg0 (by linarith))
  have htg : t < g := by rw [ht]; linarith [min_le_left g (x l - x k)]
  have htk : t < x l - x k := by rw [ht]; linarith [min_le_right g (x l - x k)]
  set y : Fin 5 → ℝ := fun p => if p = k then x k + t else if p = c then Lc + (g - t) / 2 else
    if p = m then Lm + (g - t) / 2 else x p with hy
  have hyk : y k = x k + t := by simp [y]
  have hyc : y c = Lc + (g - t) / 2 := by simp [y, hck]
  have hym : y m = Lm + (g - t) / 2 := by simp [y, hkm.symm, hcm.symm]
  have hyc' : y c' = x c' := by simp [y, hc'k, hcc'.symm, hc'm]
  have hyl : y l = x l := by simp [y, hkl'.symm, hcl.symm, hlm]
  have hoff : ∀ p, p ∉ ({c, k, m} : Finset (Fin 5)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2.1, hp.2.2]
  have hobj : IsBSObjection exercise265Market.game k l x y {c, k, m} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hcl.symm, hkl'.symm, hlm], ?_, ?_⟩
    · change ∑ p ∈ {c, k, m}, y p = _
      rw [market_sum hcfg, market_v hcfg]
      simp [hc'k, hcc'.symm, hc'm, hcl.symm, hkl'.symm, hlm, hyc, hyk, hym]
      linarith [hg]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hyc]
        linarith [le_max_left (x p) (1 - x l)]
      · rw [hyk]
        linarith
      · rw [hym]
        linarith [le_max_left (x p) (2 - x c' - x l)]
  obtain ⟨z, T, hz⟩ := hbs.2 k l y {c, k, m} hobj
  obtain ⟨-, hlT, hkT, hle⟩ :=
    (bsCounter_exists_iff_of_eq exercise265Market.game k l hoff T).1 ⟨z, hz⟩
  rw [market_sum hcfg, market_v hcfg, hyc, hyc', hyl, hym] at hle
  have a1 := le_max_left (x c) (1 - x l)
  have a2 := le_max_right (x c) (1 - x l)
  have a3 := le_max_left (x m) (2 - x c' - x l)
  have a4 := le_max_right (x m) (2 - x c' - x l)
  have hgt : Lc + (g - t) / 2 + (Lm + (g - t) / 2) = 2 - x k - t := by rw [hg]; ring
  have p1 := hpos c
  have p2 := hpos c'
  have p3 := hpos k
  have p4 := hpos m
  by_cases hcT : c ∈ T <;> by_cases hc'T : c' ∈ T <;> by_cases hmT : m ∈ T <;>
    simp [hcT, hc'T, hmT, hkT, hlT] at hle <;> linarith

/-- **Exercise 283.1** (O&R, p. 283), proof of `⊆`, unequal first-input owners. If the owners
`k, l, m` of the second input are paid equally and `x_c < x_{c'}`, then `k` has an objection
against `c'` via `{c, k, m}` without counterobjection
(`y_m > max(x_m, 1 - x_{c'}, 2 - x_{c'} - x_l)`). -/
theorem market_owners_unanswered {x : Fin 5 → ℝ} (hx : x ∈ imputations exercise265Market.game)
    {c c' k l m : Fin 5} (hcfg : MarketCfg c c' k l m) (hkl : x k = x l) (hlm : x l = x m)
    (hcc : x c < x c') : x ∉ bargainingSet exercise265Market.game := by
  intro hbs
  obtain ⟨hcc', hck, hcl, hcm, hc'k, hc'l, hc'm, hkl', hkm, hlm'⟩ := hcfg.ne
  obtain ⟨hpos, hsum⟩ := market_mem_imputations.1 hx
  have hs : x c + x c' + x k + x l + x m = 3 := by
    rw [← hsum, market_sum hcfg Finset.univ x]
    simp
  have p1 := hpos c
  set L : ℝ := max (x m) (max (1 - x c') (2 - x c' - x l)) with hL
  set g : ℝ := 2 - x c - x k - L with hg
  have a1 := le_max_left (x m) (max (1 - x c') (2 - x c' - x l))
  have a2 := le_max_right (x m) (max (1 - x c') (2 - x c' - x l))
  have a3 := le_max_left (1 - x c') (2 - x c' - x l)
  have a4 := le_max_right (1 - x c') (2 - x c' - x l)
  have hg0 : 0 < g := by
    have hLlt : L < 2 - x c - x k :=
      max_lt (by linarith) (max_lt (by linarith) (by linarith))
    rw [hg]
    linarith
  set y : Fin 5 → ℝ := fun p => if p = c then x c + g / 3 else if p = k then x k + g / 3 else
    if p = m then L + g / 3 else x p with hy
  have hyk : y k = x k + g / 3 := by simp [y, hck.symm]
  have hyc : y c = x c + g / 3 := by simp [y]
  have hym : y m = L + g / 3 := by simp [y, hkm.symm, hcm.symm]
  have hyc' : y c' = x c' := by simp [y, hc'k, hcc'.symm, hc'm]
  have hyl : y l = x l := by simp [y, hkl'.symm, hcl.symm, hlm']
  have hoff : ∀ p, p ∉ ({c, k, m} : Finset (Fin 5)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2.1, hp.2.2]
  have hobj : IsBSObjection exercise265Market.game k c' x y {c, k, m} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hcc'.symm, hc'k, hc'm], ?_, ?_⟩
    · change ∑ p ∈ {c, k, m}, y p = _
      rw [market_sum hcfg, market_v hcfg]
      simp [hc'k, hcc'.symm, hc'm, hcl.symm, hkl'.symm, hlm', hyc, hyk, hym]
      linarith [hg]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hyc]
        linarith
      · rw [hyk]
        linarith
      · rw [hym]
        linarith
  obtain ⟨z, T, hz⟩ := hbs.2 k c' y {c, k, m} hobj
  obtain ⟨-, hc'T, hkT, hle⟩ :=
    (bsCounter_exists_iff_of_eq exercise265Market.game k c' hoff T).1 ⟨z, hz⟩
  rw [market_sum hcfg, market_v hcfg, hyc, hyc', hyl, hym] at hle
  by_cases hcT : c ∈ T <;> by_cases hlT : l ∈ T <;> by_cases hmT : m ∈ T <;>
    simp [hcT, hc'T, hmT, hkT, hlT] at hle <;> linarith

/-- The payoff `x(S) = α |S ∩ {0, 1}| + β |S ∩ {2, 3, 4}|` at `x = (α, α, β, β, β)`. -/
theorem market_sym_sum (α β : ℝ) (S : Finset (Fin 5)) :
    ∑ p ∈ S, ![α, α, β, β, β] p = α * (S ∩ {0, 1}).card + β * (S \ {0, 1}).card := by
  rw [← Finset.sum_inter_add_sum_sdiff S {0, 1}]
  have h1 : ∀ p ∈ S ∩ {0, 1}, ![α, α, β, β, β] p = α := by
    intro p hp
    have : p = 0 ∨ p = 1 := by simpa using (Finset.mem_inter.1 hp).2
    rcases this with rfl | rfl <;> rfl
  have h2 : ∀ p ∈ S \ {0, 1}, ![α, α, β, β, β] p = β := by
    intro p hp
    have hp' := (Finset.mem_sdiff.1 hp).2
    fin_cases p <;> simp_all
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- At a symmetric imputation `(α, α, β, β, β)` of the market (`2α + 3β = 3`, `0 ≤ α ≤ 3/2`),
for every pair of distinct players `i, j` a coalition with one owner of the first input and
two of the second, containing `j` but not `i`, has maximal excess `α/3`. -/
theorem market_sym_max {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 2) (hab : 2 * α + 3 * β = 3)
    {i j : Fin 5} (hij : i ≠ j) :
    ∃ T, IsCoalition exercise265Market.game.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∀ S, IsCoalition exercise265Market.game.N S →
        excess exercise265Market.game S ![α, α, β, β, β] ≤
          excess exercise265Market.game T ![α, α, β, β, β] := by
  have hex : ∀ i j : Fin 5, i ≠ j → ∃ T : Finset (Fin 5), j ∈ T ∧ i ∉ T ∧
      (T ∩ {0, 1}).card = 1 ∧ (T \ {0, 1}).card = 2 := by decide
  obtain ⟨T, hjT, hiT, hA, hW⟩ := hex i j hij
  refine ⟨T, ⟨⟨j, hjT⟩, Finset.subset_univ _⟩, hjT, hiT, fun S _ => ?_⟩
  rw [excess, excess, market_sym_sum, market_sym_sum, exercise_265_2_a_worth,
    exercise_265_2_a_worth, hA, hW]
  have ha : (S ∩ {0, 1}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hb : (S \ {0, 1}).card ≤ 3 :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl)).trans
      (by decide)
  generalize (S ∩ {0, 1}).card = a at ha ⊢
  generalize (S \ {0, 1}).card = b at hb ⊢
  interval_cases a <;> interval_cases b <;> norm_num <;> linarith

/-- **Exercise 283.1** (O&R, p. 283), membership: every symmetric imputation
`(α, α, β, β, β)` (`0 ≤ α ≤ 3/2`, `2α + 3β = 3`) is in the bargaining set. -/
theorem market_sym_mem_bs {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 2) (hab : 2 * α + 3 * β = 3) :
    ![α, α, β, β, β] ∈ bargainingSet exercise265Market.game := by
  have himp : ![α, α, β, β, β] ∈ imputations exercise265Market.game := by
    rw [market_mem_imputations]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_five]
      linarith
  exact mem_bargainingSet_of_forall_exists_max himp fun i _ j _ hij =>
    market_sym_max h0 h1 hab hij

/-- **Exercise 283.1** (O&R, p. 283). The bargaining set of the market of Exercise 265.2 is
`{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}`. -/
theorem exercise_283_1_a :
    bargainingSet exercise265Market.game =
      {x | ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 3 / 2 ∧ 2 * α + 3 * β = 3 ∧ x = ![α, α, β, β, β]} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hpos, hsum⟩ := market_mem_imputations.1 hx.1
    have hcfg : ∀ {k l m : Fin 5}, MarketCfg 0 1 k l m → x m ≤ x l → x l ≤ x k := by
      intro k l m hc hml
      by_contra hlt
      push Not at hlt
      rcases le_total (x 0) (x 1) with h01 | h10
      · exact market_workers_unanswered hx.1 hc h01 hlt hml hx
      · exact market_workers_unanswered hx.1 hc.swap h10 hlt hml hx
    have c234 : MarketCfg 0 1 2 3 4 := by unfold MarketCfg; decide
    have c243 : MarketCfg 0 1 2 4 3 := by unfold MarketCfg; decide
    have c324 : MarketCfg 0 1 3 2 4 := by unfold MarketCfg; decide
    have c342 : MarketCfg 0 1 3 4 2 := by unfold MarketCfg; decide
    have c423 : MarketCfg 0 1 4 2 3 := by unfold MarketCfg; decide
    have c432 : MarketCfg 0 1 4 3 2 := by unfold MarketCfg; decide
    have hw : x 2 = x 3 ∧ x 3 = x 4 := by
      rcases le_total (x 2) (x 3) with h23 | h32
      · rcases le_total (x 4) (x 3) with h43 | h34
        · have := hcfg c234 h43
          have := hcfg c432 h23
          constructor <;> linarith
        · have := hcfg c243 h34
          have := hcfg c342 (h23.trans h34)
          constructor <;> linarith
      · rcases le_total (x 4) (x 2) with h42 | h24
        · have := hcfg c324 h42
          have := hcfg c423 h32
          constructor <;> linarith
        · have := hcfg c243 (h32.trans h24)
          have := hcfg c342 h24
          constructor <;> linarith
    have h01 : x 0 = x 1 := by
      rcases lt_trichotomy (x 0) (x 1) with h | h | h
      · exact absurd hx (market_owners_unanswered hx.1 c234 hw.1 hw.2 h)
      · exact h
      · exact absurd hx (market_owners_unanswered hx.1 c234.swap hw.1 hw.2 h)
    rw [Fin.sum_univ_five] at hsum
    refine ⟨x 0, x 2, hpos 0, by linarith [hpos 2, hpos 3, hpos 4], by linarith, ?_⟩
    funext p
    fin_cases p <;> simp <;> linarith
  · rintro ⟨α, β, h0, h1, hab, rfl⟩
    exact market_sym_mem_bs h0 h1 hab

/-- **Exercise 283.1** (O&R, p. 283), the contrast with the core: the core of the market is the
single point `(0, 0, 1, 1, 1)` (`α = 0`; ORCore's `exercise_265_2_a`), a proper subset of the
bargaining set, which also contains `(3/2, 3/2, 0, 0, 0)`. -/
theorem exercise_283_1_b :
    exercise265Market.game.core = {![0, 0, 1, 1, 1]} ∧
      exercise265Market.game.core ⊂ bargainingSet exercise265Market.game ∧
      ![3 / 2, 3 / 2, 0, 0, 0] ∈ bargainingSet exercise265Market.game \
        exercise265Market.game.core := by
  have hcore : exercise265Market.game.core = {![0, 0, 1, 1, 1]} := exercise_265_2_a
  have hmem : ![3 / 2, 3 / 2, 0, 0, 0] ∈ bargainingSet exercise265Market.game \
      exercise265Market.game.core := by
    refine ⟨market_sym_mem_bs (by norm_num) le_rfl (by norm_num), ?_⟩
    rw [hcore, Set.mem_singleton_iff]
    intro h
    have := congrFun h 0
    norm_num at this
  exact ⟨hcore, Set.ssubset_iff_of_subset (core_subset_bargainingSet _) |>.2
    ⟨_, hmem.1, hmem.2⟩, hmem⟩

end OR.StableSetsNucleolus
