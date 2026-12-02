/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.WeakDominance
import ORStrategicGames.Location

/-!
# Exercises on iterated elimination of weakly dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.3 (pp. 63-64): Exercises 63.1
and 64.1.

* **Exercise 63.1** (location game on a grid). The game of Example 18.6 (O&R 01's
  `locationGame`, with its rank representation `locRank` of the preferences "unique winner ≻
  tie ≻ stay out ≻ enter and lose") with two players, uniformly distributed favourite positions
  (`isCitizenCDF_uniform`) and positions restricted to `ℓ / m`, `ℓ = 0, …, m`, `m = 2k`
  (`gridPos`); each player may also stay out. Payoffs are `g ∘ locRank` for any strictly
  increasing `g` (`locGridGame`), i.e. any payoff function representing the ranking; the
  game's preferences are those of `locationGame` (`locGridGame_payoff_le_iff`). With two
  candidates at distinct positions `p < q` the votes are `(p + q) / 2` and `1 - (p + q) / 2`
  (`locVotes_two_of_lt`), so a candidate at `½` beats a candidate elsewhere
  (`locRank_half_vs`). Hence `½` is a weakly dominant action and the unique best reply to `½`,
  and `(½, ½)` is the only outcome that survives iterated elimination of weakly dominated
  actions, whatever the order (`exercise_63_1`, through `survivesIEWDA_iff_of_dominant`); the
  same holds if entry is forced (`exercise_63_1_forced`).
* **Exercise 64.1** (Brams–Taylor). `Aᵢ = {0, …, 100}` (`Fin 101`), payoffs `btNat`
  (`btGame`). The procedure that removes all weakly dominated actions at each stage removes
  `0, …, 50` at the first stage (each is weakly dominated by `51`; `51, …, 99` are unique best
  replies to the next number and `100` to `0`), then `100, 99, …, 52` one at a time (on
  `{51, …, M}`, `M` is weakly dominated by `M - 1`; every `a < M` is the unique best reply to
  `a + 1`): `iewdaIter btGame t = {51, …, 101 - t}` for `1 ≤ t ≤ 50` (`iewdaIter_btGame`), and
  it stops at `{(51, 51)}` with payoffs `(50, 50)`. So the game is dominance solvable
  (`exercise_64_1_a`) and the set of surviving outcomes is `{(51, 51)}` (`exercise_64_1_b`).

Departures. Exercise 63.1 needs `m ≥ 2` (for `m = 0` the grid `ℓ / m` is undefined): we take
`m = 2k` with `k ≥ 1`. Example 18.6 ranks only four classes of outcomes; as in O&R 01 we assume
indifference within each class. Definition 62.1 uses mixed strategies, so payoffs must be vNM
payoffs; the answer is the same for every payoff function `g ∘ locRank` with `g` strictly
increasing.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

/-! ### Two candidates and the uniform distribution -/

variable {ι : Type*} [Fintype ι]

/-- A candidate who is the only one at his position has count `1`. -/
theorem locCount_eq_one {a : ι → LocAction} {i : ι} (h : ∀ l, l ≠ i → a l ≠ a i) :
    locCount a i = 1 := by
  unfold locCount
  rw [Finset.card_eq_one]
  refine ⟨i, Finset.ext fun l => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hl => by_contra fun hne => h l hne hl, fun hl => hl ▸ rfl⟩

/-- A rank is at most `3`. -/
theorem locRank_le_three {F : ℝ → ℝ} (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) :
    locRank hF a i ≤ 3 := by
  unfold locRank
  split_ifs <;> norm_num

/-- With two people, a candidate whose opponent stays out is the unique winner. -/
theorem locRank_alone {F : ℝ → ℝ} (hF : IsCitizenCDF F) {i j : ι}
    (hall : ∀ l, l = i ∨ l = j) {a : ι → LocAction} {p : Set.Icc (0 : ℝ) 1}
    (hi : a i = some p) (hj : a j = none) : locRank hF a i = 3 := by
  refine locRank_eq_three hF (by rw [hi]; exact Option.some_ne_none p) fun l hl hla => ?_
  rcases hall l with rfl | rfl
  · exact absurd rfl hl
  · exact absurd hj hla

/-- With two people, two candidates at the same position tie. -/
theorem locRank_same {F : ℝ → ℝ} (hF : IsCitizenCDF F) {i j : ι} (hij : i ≠ j)
    (hall : ∀ l, l = i ∨ l = j) {a : ι → LocAction} {p : Set.Icc (0 : ℝ) 1}
    (hi : a i = some p) (hj : a j = some p) : locRank hF a i = 2 := by
  have hv : locVotes hF a i = locVotes hF a j := locVotes_congr hF (hi.trans hj.symm)
  refine locRank_eq_two hF ⟨by rw [hi]; exact Option.some_ne_none p, fun l _ => ?_⟩
    (Ne.symm hij) (by rw [hj]; exact Option.some_ne_none p) hv.le
  rcases hall l with rfl | rfl
  · exact le_rfl
  · exact hv.symm.le

/-- With two candidates at positions `p < q` and uniformly distributed favourite positions, the
candidate at `p` receives the votes `(p + q) / 2` and the candidate at `q` the votes
`1 - (p + q) / 2`. -/
theorem locVotes_two_of_lt {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    {a : ι → LocAction} {p q : Set.Icc (0 : ℝ) 1} (hi : a i = some p) (hj : a j = some q)
    (hpq : (p : ℝ) < q) :
    locVotes isCitizenCDF_uniform a i = ((p : ℝ) + q) / 2 ∧
      locVotes isCitizenCDF_uniform a j = 1 - ((p : ℝ) + q) / 2 := by
  have hmem : ∀ r, r ∈ locPos a → r = p ∨ r = q := by
    intro r hr
    obtain ⟨l, q', hl, rfl⟩ := mem_locPos.1 hr
    rcases hall l with rfl | rfl
    · rw [hi, Option.some_inj] at hl
      subst hl
      exact Or.inl rfl
    · rw [hj, Option.some_inj] at hl
      subst hl
      exact Or.inr rfl
  have hp : (p : ℝ) ∈ locPos a := mem_locPos_of hi
  have hq : (q : ℝ) ∈ locPos a := mem_locPos_of hj
  have hpq' : p ≠ q := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
  have hci : locCount a i = 1 := locCount_eq_one fun l hl => by
    rcases hall l with rfl | rfl
    · exact absurd rfl hl
    · rw [hi, hj]
      exact fun h => hpq' (Option.some_inj.mp h).symm
  have hcj : locCount a j = 1 := locCount_eq_one fun l hl => by
    rcases hall l with rfl | rfl
    · rw [hi, hj]
      exact fun h => hpq' (Option.some_inj.mp h)
    · exact absurd rfl hl
  have hHi : locHi (locPos a) p = ((p : ℝ) + q) / 2 :=
    locHi_eq_mid hq hpq (fun r hr hpr => by
      rcases hmem r hr with rfl | rfl
      · exact absurd hpr (lt_irrefl _)
      · exact le_rfl) (by linarith [p.2.2, q.2.2])
  have hLo : locLo (locPos a) p = 0 := locLo_eq_zero fun r hr => by
    rcases hmem r hr with rfl | rfl
    · exact lt_irrefl _
    · exact not_lt.mpr hpq.le
  have hLo' : locLo (locPos a) q = ((p : ℝ) + q) / 2 :=
    locLo_eq_mid hp hpq (fun r hr hrq => by
      rcases hmem r hr with rfl | rfl
      · exact le_rfl
      · exact absurd hrq (lt_irrefl _)) (by linarith [p.2.1, q.2.1])
  have hHi' : locHi (locPos a) q = 1 := locHi_eq_one fun r hr => by
    rcases hmem r hr with rfl | rfl
    · exact not_lt.mpr hpq.le
    · exact lt_irrefl _
  have hmid : max 0 (min (((p : ℝ) + q) / 2) 1) = ((p : ℝ) + q) / 2 := by
    rw [min_eq_left (by linarith [p.2.2, q.2.2]), max_eq_right (by linarith [p.2.1, q.2.1])]
  refine ⟨?_, ?_⟩
  · rw [locVotes_of_eq_some isCitizenCDF_uniform hi, hHi, hLo, hci, hmid]
    norm_num
  · rw [locVotes_of_eq_some isCitizenCDF_uniform hj, hHi', hLo', hcj, hmid]
    norm_num

/-- With two candidates and uniformly distributed favourite positions, a candidate at `½` is
the unique winner against a candidate at any other position, who loses. -/
theorem locRank_half_vs {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    {a : ι → LocAction} {h q : Set.Icc (0 : ℝ) 1} (hi : a i = some h) (hh : (h : ℝ) = 1 / 2)
    (hj : a j = some q) (hq : (q : ℝ) ≠ 1 / 2) :
    locRank isCitizenCDF_uniform a i = 3 ∧ locRank isCitizenCDF_uniform a j = 0 := by
  have hv : locVotes isCitizenCDF_uniform a j < locVotes isCitizenCDF_uniform a i := by
    rcases lt_or_gt_of_ne hq with hlt | hlt
    · have := locVotes_two_of_lt (Ne.symm hij) (fun l => (hall l).symm) hj hi (by linarith)
      rw [this.1, this.2, hh]
      linarith
    · have := locVotes_two_of_lt hij hall hi hj (by linarith)
      rw [this.1, this.2, hh]
      linarith
  have hin : a i ≠ none := by rw [hi]; exact Option.some_ne_none h
  have hjn : a j ≠ none := by rw [hj]; exact Option.some_ne_none q
  refine ⟨locRank_eq_three _ hin fun l hl _ => ?_, locRank_eq_zero _ hjn hin hv⟩
  rcases hall l with rfl | rfl
  · exact absurd rfl hl
  · exact hv

/-! ### Exercise 63.1: the location game on a grid (p. 63) -/

/-- **Exercise 63.1** (O&R, p. 63). The position `ℓ / m` of the grid, `m = 2k`. -/
noncomputable def gridPos (k : ℕ) (l : Fin (2 * k + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨((l : ℕ) : ℝ) / (2 * k), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast (by omega : (l : ℕ) ≤ 2 * k)) (by positivity)⟩

/-- The middle point `ℓ = k` of the grid. -/
def gridHalf (k : ℕ) : Fin (2 * k + 1) :=
  ⟨k, by omega⟩

/-- For `k ≥ 1` the grid position `ℓ / 2k` is `½` iff `ℓ = k`. -/
theorem gridPos_eq_half_iff {k : ℕ} (hk : 0 < k) (l : Fin (2 * k + 1)) :
    (gridPos k l : ℝ) = 1 / 2 ↔ l = gridHalf k := by
  have hk' : (0 : ℝ) < 2 * k := by positivity
  constructor
  · intro h
    have h' : ((l : ℕ) : ℝ) = 1 / 2 * (2 * k) := (div_eq_iff hk'.ne').mp h
    refine Fin.ext ?_
    have h'' : ((l : ℕ) : ℝ) = (k : ℝ) := by rw [h']; ring
    exact_mod_cast h''
  · rintro rfl
    exact (div_eq_iff hk'.ne').mpr (by simp only [gridHalf]; ring)

/-- The candidates' positions of a profile of grid actions (`none` = stay out). -/
noncomputable def gridProfile (k : ℕ) (s : Fin 2 → Option (Fin (2 * k + 1))) : Fin 2 → LocAction :=
  fun l => (s l).map (gridPos k)

/-- **Exercise 63.1** (O&R, p. 63), the game: two players, uniformly distributed favourite
positions, actions "stay out" or a grid position `ℓ / 2k`, and payoffs `g ∘ locRank` for a
strictly increasing `g` (any payoff function representing the preferences of Example 18.6). -/
noncomputable def locGridGame (k : ℕ) (g : ℝ → ℝ) :
    NormalForm (Fin 2) fun _ => Option (Fin (2 * k + 1)) :=
  ⟨fun i s => g (locRank isCitizenCDF_uniform (gridProfile k s) i)⟩

/-- **Exercise 63.1** (O&R, p. 63): the preferences of `locGridGame` are those of the location
game of Example 18.6 (O&R 01's `locationGame`) on the corresponding positions. -/
theorem locGridGame_payoff_le_iff (k : ℕ) {g : ℝ → ℝ} (hg : StrictMono g) (i : Fin 2)
    (s t : Fin 2 → Option (Fin (2 * k + 1))) :
    (locGridGame k g).payoff i t ≤ (locGridGame k g).payoff i s ↔
      (locationGame (Fin 2) isCitizenCDF_uniform).pref i (gridProfile k s) (gridProfile k t) := by
  rw [(exercise_19_1_1 isCitizenCDF_uniform i).1]
  exact hg.le_iff_le

/-- In a two-player game the other player. -/
theorem exists_other_fin_two (i : Fin 2) : ∃ j : Fin 2, j ≠ i ∧ ∀ l, l = i ∨ l = j := by
  fin_cases i
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- The positions of `(a₋ᵢ, xᵢ)`: player `i`'s entry. -/
theorem gridProfile_combine_self {k : ℕ} {i : Fin 2}
    (b : OthersProfile (fun _ : Fin 2 => Option (Fin (2 * k + 1))) i)
    (x : Option (Fin (2 * k + 1))) : gridProfile k (combine b x) i = x.map (gridPos k) := by
  simp only [gridProfile, combine_self]

/-- The positions of `(a₋ᵢ, xᵢ)`: the other player's entry. -/
theorem gridProfile_combine_ne {k : ℕ} {i j : Fin 2} (hj : j ≠ i)
    (b : OthersProfile (fun _ : Fin 2 => Option (Fin (2 * k + 1))) i)
    (x : Option (Fin (2 * k + 1))) :
    gridProfile k (combine b x) j = (b ⟨j, hj⟩).map (gridPos k) := by
  simp only [gridProfile, combine_of_ne _ _ hj]

/-- In the grid location game, `½` is a weakly dominant action: against any action of the
opponent it yields the highest rank. -/
theorem locGridGame_rank_le {k : ℕ} (hk : 0 < k) (i : Fin 2)
    (b : OthersProfile (fun _ : Fin 2 => Option (Fin (2 * k + 1))) i)
    (y : Option (Fin (2 * k + 1))) :
    locRank isCitizenCDF_uniform (gridProfile k (combine b y)) i ≤
      locRank isCitizenCDF_uniform (gridProfile k (combine b (some (gridHalf k)))) i := by
  obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
  have hhalf : (gridPos k (gridHalf k) : ℝ) = 1 / 2 := (gridPos_eq_half_iff hk _).mpr rfl
  have hxi : gridProfile k (combine b (some (gridHalf k))) i = some (gridPos k (gridHalf k)) :=
    gridProfile_combine_self b _
  have hyi : gridProfile k (combine b y) i = y.map (gridPos k) := gridProfile_combine_self b y
  have hcj : ∀ z, gridProfile k (combine b z) j = (b ⟨j, hji⟩).map (gridPos k) :=
    fun z => gridProfile_combine_ne hji b z
  rcases hc : b ⟨j, hji⟩ with _ | c
  · rw [locRank_alone _ hall hxi (by rw [hcj, hc]; rfl)]
    exact locRank_le_three _ _ _
  · by_cases hck : c = gridHalf k
    · subst hck
      rw [locRank_same _ (Ne.symm hji) hall hxi (by rw [hcj, hc]; rfl)]
      rcases y with _ | y'
      · rw [locRank_of_eq_none _ hyi]
        norm_num
      · by_cases hyk : y' = gridHalf k
        · subst hyk
          rw [locRank_same _ (Ne.symm hji) hall hyi (by rw [hcj, hc]; rfl)]
        · rw [((locRank_half_vs hji (fun l => (hall l).symm) (by rw [hcj, hc]; rfl) hhalf hyi
            (fun h => hyk ((gridPos_eq_half_iff hk y').mp h))).2)]
          norm_num
    · rw [(locRank_half_vs (Ne.symm hji) hall hxi hhalf (by rw [hcj, hc]; rfl)
        (fun h => hck ((gridPos_eq_half_iff hk c).mp h))).1]
      exact locRank_le_three _ _ _

/-- In the grid location game, `½` is the unique best reply to `½`. -/
theorem locGridGame_rank_lt {k : ℕ} (hk : 0 < k) (i : Fin 2) (y : Option (Fin (2 * k + 1)))
    (hy : y ≠ some (gridHalf k)) :
    locRank isCitizenCDF_uniform
        (gridProfile k (combine (others (fun _ => some (gridHalf k)) i) y)) i <
      locRank isCitizenCDF_uniform (gridProfile k
        (combine (others (fun _ => some (gridHalf k)) i) (some (gridHalf k)))) i := by
  obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
  have hhalf : (gridPos k (gridHalf k) : ℝ) = 1 / 2 := (gridPos_eq_half_iff hk _).mpr rfl
  have hcj : ∀ z, gridProfile k (combine (others (fun _ => some (gridHalf k)) i) z) j =
      some (gridPos k (gridHalf k)) := fun z => gridProfile_combine_ne hji _ z
  have hxi : gridProfile k (combine (others (fun _ => some (gridHalf k)) i)
      (some (gridHalf k))) i = some (gridPos k (gridHalf k)) := gridProfile_combine_self _ _
  rw [locRank_same _ (Ne.symm hji) hall hxi (hcj _)]
  rcases y with _ | y'
  · rw [locRank_of_eq_none _ (gridProfile_combine_self _ _)]
    norm_num
  · have hyk : y' ≠ gridHalf k := fun h => hy (by rw [h])
    rw [((locRank_half_vs hji (fun l => (hall l).symm) (hcj _) hhalf
      (gridProfile_combine_self _ _) (fun h => hyk ((gridPos_eq_half_iff hk y').mp h))).2)]
    norm_num

/-- **Exercise 63.1** (O&R, p. 63). In the two-player location game with uniformly distributed
favourite positions and positions restricted to the grid `ℓ / m`, `m = 2k` even (`k ≥ 1`), each
player also being able to stay out, the only outcome that survives iterated elimination of
weakly dominated actions is the one in which both players choose the position `½`
(`gridHalf k`, `gridPos_eq_half_iff`), for any order of elimination and any payoff function
`g ∘ locRank` representing the preferences. -/
theorem exercise_63_1 {k : ℕ} (hk : 0 < k) {g : ℝ → ℝ} (hg : StrictMono g)
    (X : Set (Profile fun _ : Fin 2 => Option (Fin (2 * k + 1)))) :
    SurvivesIEWDA (locGridGame k g) X ↔ X = {fun _ => some (gridHalf k)} :=
  survivesIEWDA_iff_of_dominant _ _ (fun i b y => hg.monotone (locGridGame_rank_le hk i b y))
    (fun i y hy => hg (locGridGame_rank_lt hk i y hy)) X

/-- **Exercise 63.1** (O&R, p. 63), the position: `gridHalf k` is the position `½`. -/
theorem exercise_63_1_position {k : ℕ} (hk : 0 < k) : (gridPos k (gridHalf k) : ℝ) = 1 / 2 :=
  (gridPos_eq_half_iff hk _).mpr rfl

/-- The candidates' positions when entry is forced. -/
noncomputable def gridProfileForced (k : ℕ) (s : Fin 2 → Fin (2 * k + 1)) : Fin 2 → LocAction :=
  fun l => some (gridPos k (s l))

/-- **Exercise 63.1** (O&R, p. 63), the variant with forced entry: both players must choose a
grid position. -/
noncomputable def locGridGameForced (k : ℕ) (g : ℝ → ℝ) :
    NormalForm (Fin 2) fun _ => Fin (2 * k + 1) :=
  ⟨fun i s => g (locRank isCitizenCDF_uniform (gridProfileForced k s) i)⟩

/-- **Exercise 63.1** (O&R, p. 63), remark: the answer is the same if entry is forced. The only
outcome that survives iterated elimination of weakly dominated actions is `(½, ½)`. -/
theorem exercise_63_1_forced {k : ℕ} (hk : 0 < k) {g : ℝ → ℝ} (hg : StrictMono g)
    (X : Set (Profile fun _ : Fin 2 => Fin (2 * k + 1))) :
    SurvivesIEWDA (locGridGameForced k g) X ↔ X = {fun _ => gridHalf k} := by
  have hhalf : (gridPos k (gridHalf k) : ℝ) = 1 / 2 := (gridPos_eq_half_iff hk _).mpr rfl
  refine survivesIEWDA_iff_of_dominant _ _ (fun i b y => hg.monotone ?_)
    (fun i y hy => hg ?_) X
  · obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
    have hxi : gridProfileForced k (combine b (gridHalf k)) i = some (gridPos k (gridHalf k)) :=
      by simp only [gridProfileForced, combine_self]
    have hyi : gridProfileForced k (combine b y) i = some (gridPos k y) := by
      simp only [gridProfileForced, combine_self]
    have hcj : ∀ z, gridProfileForced k (combine b z) j = some (gridPos k (b ⟨j, hji⟩)) :=
      fun z => by simp only [gridProfileForced, combine_of_ne _ _ hji]
    by_cases hck : b ⟨j, hji⟩ = gridHalf k
    · rw [locRank_same _ (Ne.symm hji) hall hxi (by rw [hcj, hck])]
      by_cases hyk : y = gridHalf k
      · rw [hyk, locRank_same _ (Ne.symm hji) hall hxi (by rw [hcj, hck])]
      · rw [((locRank_half_vs hji (fun l => (hall l).symm) (by rw [hcj, hck]) hhalf hyi
          (fun h => hyk ((gridPos_eq_half_iff hk y).mp h))).2)]
        norm_num
    · rw [(locRank_half_vs (Ne.symm hji) hall hxi hhalf (hcj _)
        (fun h => hck ((gridPos_eq_half_iff hk _).mp h))).1]
      exact locRank_le_three _ _ _
  · obtain ⟨j, hji, hall⟩ := exists_other_fin_two i
    have hcj : ∀ z, gridProfileForced k (combine (others (fun _ => gridHalf k) i) z) j =
        some (gridPos k (gridHalf k)) :=
      fun z => by simp only [gridProfileForced, combine_of_ne _ _ hji, others_apply]
    have hself : ∀ z, gridProfileForced k (combine (others (fun _ => gridHalf k) i) z) i =
        some (gridPos k z) := fun z => by simp only [gridProfileForced, combine_self]
    rw [locRank_same _ (Ne.symm hji) hall (hself _) (hcj _),
      ((locRank_half_vs hji (fun l => (hall l).symm) (hcj _) hhalf (hself y)
        (fun h => hy ((gridPos_eq_half_iff hk y).mp h))).2)]
    norm_num

/-! ### Exercise 64.1: the Brams–Taylor game (p. 64) -/

/-- **Exercise 64.1** (O&R, p. 64). The payoff of a player who announces `a` when the other
announces `c`: `a` if `a + c ≤ 100`; if `a + c > 100`, `a` if `a < c`, `100 - c` if `a > c`,
and `50` if `a = c`. -/
def btNat (a c : ℕ) : ℕ :=
  if a + c ≤ 100 then a else if a < c then a else if c < a then 100 - c else 50

/-- **Exercise 64.1** (O&R, p. 64), the game: each of two players announces an integer in
`{0, …, 100}` (`Fin 101`); the payoffs are `btNat`. -/
def btGame : NormalForm (Fin 2) fun _ => Fin 101 :=
  ⟨fun i s => (btNat (s i) (s (Fin.rev i)) : ℝ)⟩

/-- With two players, `Fin.rev i` is the other player. -/
theorem fin_two_rev_ne (i : Fin 2) : Fin.rev i ≠ i := by
  fin_cases i <;> decide

/-- The payoff of `(c, x)` in the Brams–Taylor game. -/
theorem btGame_payoff_const (i : Fin 2) (c x : Fin 101) :
    btGame.payoff i (combine (i := i) (fun _ => c) x) = btNat x c := by
  simp only [btGame, combine_self, combine_of_ne _ _ (fin_two_rev_ne i)]

/-- With two players, the others' action vector is a single action. -/
theorem bt_others_eq {i : Fin 2} (b : OthersProfile (fun _ : Fin 2 => Fin 101) i) :
    b = fun _ => b ⟨Fin.rev i, fin_two_rev_ne i⟩ := by
  funext ⟨l, hl⟩
  obtain rfl : l = Fin.rev i := by
    fin_cases i <;> fin_cases l <;> first | rfl | exact absurd rfl hl
  rfl

/-- In the Brams–Taylor game, if both players' action sets are `S`, an action `x` weakly
dominated by `y ∈ S` against the opponent's actions in `S` is weakly dominated. -/
theorem bt_weaklyDominated {i : Fin 2} {S : Set (Fin 101)} {x y : Fin 101} (hy : y ∈ S)
    (hle : ∀ c ∈ S, btNat x c ≤ btNat y c) {c₀ : Fin 101} (hc₀ : c₀ ∈ S)
    (hlt : btNat x c₀ < btNat y c₀) : IsWeaklyDominatedIn btGame (fun _ => S) i x := by
  refine isWeaklyDominatedIn_of_pure _ hy (fun b hb => ?_) ⟨fun _ => c₀, fun _ => hc₀, ?_⟩
  · rw [bt_others_eq b, btGame_payoff_const, btGame_payoff_const]
    exact_mod_cast hle _ (hb _)
  · rw [btGame_payoff_const, btGame_payoff_const]
    exact_mod_cast hlt

/-- In the Brams–Taylor game, if both players' action sets are `S`, a unique best reply in `S`
to some `c ∈ S` is not weakly dominated. -/
theorem bt_not_weaklyDominated {i : Fin 2} {S : Set (Fin 101)} {x c : Fin 101} (hc : c ∈ S)
    (h : ∀ y ∈ S, y ≠ x → btNat y c < btNat x c) :
    ¬IsWeaklyDominatedIn btGame (fun _ => S) i x :=
  not_isWeaklyDominatedIn_of_unique_best _ (b := fun _ => c) (fun _ => hc) fun y hy hyx => by
    rw [btGame_payoff_const, btGame_payoff_const]
    exact_mod_cast h y hy hyx

/-- Each `a ≤ 50` is weakly dominated by `51`. -/
theorem btNat_le_51 (x c : ℕ) (hx : x ≤ 50) : btNat x c ≤ btNat 51 c := by
  unfold btNat
  split_ifs <;> omega

/-- `51` is strictly better than `a ≤ 50` against `0`. -/
theorem btNat_lt_51 (x : ℕ) (hx : x ≤ 50) : btNat x 0 < btNat 51 0 := by
  unfold btNat
  split_ifs <;> omega

/-- For `a ≥ 51`, `a` is the unique best reply to `a + 1`. -/
theorem btNat_lt_succ (x y : ℕ) (hx : 51 ≤ x) (hy : y ≠ x) : btNat y (x + 1) < btNat x (x + 1) := by
  unfold btNat
  split_ifs <;> omega

/-- `100` is the unique best reply to `0` among `{0, …, 100}`. -/
theorem btNat_lt_100 (y : ℕ) (hy : y < 100) : btNat y 0 < btNat 100 0 := by
  unfold btNat
  split_ifs <;> omega

/-- On `{51, …, M}` (`M ≥ 52`), `M` is weakly dominated by `M - 1`. -/
theorem btNat_top_le (M c : ℕ) (hM : 52 ≤ M) (hc : 51 ≤ c) (hcM : c ≤ M) :
    btNat M c ≤ btNat (M - 1) c := by
  unfold btNat
  split_ifs <;> omega

/-- `M - 1` is strictly better than `M` against `M - 1` (`M ≥ 52`). -/
theorem btNat_top_lt (M : ℕ) (hM : 52 ≤ M) : btNat M (M - 1) < btNat (M - 1) (M - 1) := by
  unfold btNat
  split_ifs <;> omega

/-- The set `{51, …, M}`. -/
def btSet (M : ℕ) : Set (Fin 101) :=
  {x | 51 ≤ (x : ℕ) ∧ (x : ℕ) ≤ M}

/-- **Exercise 64.1** (O&R, p. 64), the first stage: the actions `0, …, 50` are weakly dominated
(by `51`), and `51, …, 100` are not (each `a ≤ 99` is the unique best reply to `a + 1`, and
`100` to `0`). -/
theorem iewdaIter_btGame_one : iewdaIter btGame 1 = fun _ => btSet 100 := by
  funext i
  refine Set.ext fun x => ⟨fun hx => ⟨?_, by omega⟩, fun hx => ⟨Set.mem_univ x, ?_⟩⟩
  · by_contra h51
    exact hx.2 (bt_weaklyDominated (y := ⟨51, by norm_num⟩) (Set.mem_univ _)
      (fun c _ => btNat_le_51 _ _ (by omega)) (c₀ := ⟨0, by norm_num⟩) (Set.mem_univ _)
      (btNat_lt_51 _ (by omega)))
  · obtain ⟨h1, h2⟩ := hx
    rcases Nat.lt_or_ge (x : ℕ) 100 with hlt | hge
    · exact bt_not_weaklyDominated (c := ⟨x + 1, by omega⟩) (Set.mem_univ _)
        fun y _ hyx => btNat_lt_succ x y h1 fun h => hyx (Fin.ext h)
    · have hx100 : (x : ℕ) = 100 := by omega
      refine bt_not_weaklyDominated (c := ⟨0, by norm_num⟩) (Set.mem_univ _) fun y _ hyx => ?_
      have hy100 : (y : ℕ) ≠ 100 := fun h => hyx (Fin.ext (h.trans hx100.symm))
      rw [hx100]
      exact btNat_lt_100 y (by have := y.isLt; omega)

/-- A grid number in `{51, …, M}`. -/
theorem mem_btSet_mk {M a : ℕ} (h : a < 101) (h1 : 51 ≤ a) (h2 : a ≤ M) :
    (⟨a, h⟩ : Fin 101) ∈ btSet M :=
  ⟨h1, h2⟩

/-- **Exercise 64.1** (O&R, p. 64), the later stages: on `{51, …, M}` with `52 ≤ M ≤ 100` the
full stage removes exactly `M` (weakly dominated by `M - 1`); every `a < M` is the unique best
reply to `a + 1`. -/
theorem iewdaFullStep_btSet {M : ℕ} (hM : 52 ≤ M) (hM' : M ≤ 100) :
    iewdaFullStep btGame (fun _ => btSet M) = fun _ => btSet (M - 1) := by
  funext i
  refine Set.ext fun x => ⟨fun hx => ⟨hx.1.1, ?_⟩,
    fun hx => ⟨⟨hx.1, hx.2.trans (Nat.sub_le M 1)⟩, ?_⟩⟩
  · by_contra hxM
    have hxM' : (x : ℕ) = M := by have := hx.1.2; omega
    refine hx.2 (bt_weaklyDominated (y := ⟨M - 1, by omega⟩)
      (mem_btSet_mk _ (by omega) (by omega)) (fun c hc => ?_) (c₀ := ⟨M - 1, by omega⟩)
      (mem_btSet_mk _ (by omega) (by omega)) ?_)
    · rw [hxM']
      exact btNat_top_le M c hM hc.1 hc.2
    · rw [hxM']
      exact btNat_top_lt M hM
  · obtain ⟨h1, h2⟩ := hx
    exact bt_not_weaklyDominated (c := ⟨x + 1, by omega⟩)
      (mem_btSet_mk _ (by omega) (by omega))
      fun y _ hyx => btNat_lt_succ x y h1 fun h => hyx (Fin.ext h)

/-- **Exercise 64.1** (O&R, p. 64): after stage `t` (`1 ≤ t ≤ 50`) of the procedure that
removes all weakly dominated actions, each player's set of actions is `{51, …, 101 - t}`. -/
theorem iewdaIter_btGame {t : ℕ} (h1 : 1 ≤ t) (h50 : t ≤ 50) :
    iewdaIter btGame t = fun _ => btSet (101 - t) := by
  induction t, h1 using Nat.le_induction with
  | base => exact iewdaIter_btGame_one
  | succ t ht ih =>
    change iewdaFullStep btGame (iewdaIter btGame t) = _
    rw [ih (by omega), iewdaFullStep_btSet (by omega) (by omega)]
    have e : 101 - t - 1 = 101 - (t + 1) := by omega
    rw [e]

/-- The family `({51}, {51})`. -/
theorem btSet_51 : (fun _ : Fin 2 => btSet 51) = fun j => {(fun _ : Fin 2 =>
    (⟨51, by norm_num⟩ : Fin 101)) j} := by
  funext j
  refine Set.ext fun x => ⟨fun hx => Fin.ext ?_, fun hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hx
    exact le_antisymm h2 h1
  · rw [Set.mem_singleton_iff.mp hx]
    exact mem_btSet_mk _ le_rfl le_rfl

/-- **Exercise 64.1** (O&R, p. 64): the procedure stops after stage `50`, at `{(51, 51)}`. -/
theorem iewdaIter_btGame_fixed : iewdaIter btGame (50 + 1) = iewdaIter btGame 50 := by
  change iewdaFullStep btGame (iewdaIter btGame 50) = _
  rw [iewdaIter_btGame (by norm_num) le_rfl, btSet_51]
  exact iewdaFullStep_eq_self (isIEWDATerminal_singleton _ _)

/-- **Exercise 64.1 (a)** (O&R, p. 64). The Brams–Taylor game is dominance solvable. -/
theorem exercise_64_1_a : IsDominanceSolvable btGame :=
  isDominanceSolvable_of_singleton iewdaIter_btGame_fixed
    (by rw [iewdaIter_btGame (by norm_num) le_rfl]; exact btSet_51)

/-- **Exercise 64.1 (b)** (O&R, p. 64). The set of outcomes surviving the procedure that removes
all weakly dominated actions at each stage is `{(51, 51)}`, with payoffs `(50, 50)`; it is
reached after 50 stages (`iewdaIter_btGame`), and it does not depend on the stage at which the
procedure is stopped once it has stopped (`iewdaIter_eq_of_succ_eq`). -/
theorem exercise_64_1_b :
    Set.univ.pi (iewdaIter btGame 50) = {fun _ => (⟨51, by norm_num⟩ : Fin 101)} ∧
      (∀ T, iewdaIter btGame (T + 1) = iewdaIter btGame T →
        Set.univ.pi (iewdaIter btGame T) = {fun _ => (⟨51, by norm_num⟩ : Fin 101)}) ∧
      ∀ i, btGame.payoff i (fun _ => (⟨51, by norm_num⟩ : Fin 101)) = 50 := by
  have h50 : Set.univ.pi (iewdaIter btGame 50) = {fun _ => (⟨51, by norm_num⟩ : Fin 101)} := by
    rw [iewdaIter_btGame (by norm_num) le_rfl, btSet_51, Set.univ_pi_singleton]
  refine ⟨h50, fun T hT => ?_, fun i => ?_⟩
  · rw [iewdaIter_eq_of_succ_eq hT iewdaIter_btGame_fixed, h50]
  · simp only [btGame, btNat]
    norm_num

end OR.Rationalizability
