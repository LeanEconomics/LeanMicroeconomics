/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.AuctionsAttrition
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A location game

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.3 (pp. 18-19): Example 18.6
(a Hotelling location game of political candidates) and Exercise 19.1.

* **Citizens.** The distribution of favourite positions is given by its distribution function
  `F` (`IsCitizenCDF`: continuous, nondecreasing, strictly increasing on `[0, 1]`, `F 0 = 0`,
  `F 1 = 1`); a positive continuous density on `[0, 1]` yields such an `F`
  (`isCitizenCDF_of_density`), the uniform distribution is `isCitizenCDF_uniform`. The mass of
  a set of citizens is the Stieltjes measure of `F` (`citizenMeasure`).
* **Votes** (Example 18.6). Actions are `LocAction = Option [0, 1]` (`none` = stay out). A
  candidate at `p` attracts the citizens whose favourite positions are strictly closer to `p`
  than to every other position taken (`locRegion`), shared equally among the `k` candidates at
  `p` (`locVotes`, `locCount`). The region lies between the midpoints with the neighbouring
  positions (`locLo`, `locHi`; `Ioo_subset_locRegion`, `locRegion_subset_Icc`), so its mass is
  `F (locHi) - F (locLo)` (`citizenMeasure_locRegion`, `example_18_6`).
* **The game** (Exercise 19.1 [1]). Winners are the candidates with the most votes
  (`IsLocWinner`, `IsLocUniqueWinner`); preferences are represented by the rank `locRank`
  (unique winner `3` ≻ tie for first place `2` ≻ stay out `1` ≻ enter and lose `0`), and
  `locationGame ι hF` is the strategic game (`exercise_19_1_1`, `locationGame_isNash_iff`).
* **Deviations** (any finite set of people): in a Nash equilibrium every candidate wins
  (`isLocWinner_of_isNash`); nobody entering, or all candidates at one position with someone
  out, is not an equilibrium (`not_isNash_of_forall_none`, `not_isNash_of_common`); all
  `n ≥ 2` people at `p` is not an equilibrium unless `F p = 1/2` and `n = 2`
  (`not_isNash_allAt_of_lt`, `not_isNash_allAt_of_gt`, by continuity of `F`); a lone candidate
  at an extreme position gains by moving inwards (`not_isNash_leftmost`,
  `not_isNash_rightmost`), which excludes two distinct positions when `n ≤ 3`
  (`not_isNash_of_two_positions`).
* **Exercise 19.1 [2]-[3].** For `n = 2` the unique Nash equilibrium is `(m, m)` with `m` the
  median, `F m = 1/2` (`exercise_19_1_2`, `exercise_19_1_2_set`; `exists_citizenMedian`,
  `citizenMedian_unique`); for `n = 3` there is none (`exercise_19_1_3`,
  `exercise_19_1_3_set`); the uniform case is `exercise_19_1_uniform`.

Departures (see `docs/corrections.md`): the book ranks only four classes of outcomes, and we
assume indifference within each class (`locRank`); the primitive is the distribution function
`F` rather than the density `f` (with the bridge `isCitizenCDF_of_density`); citizens equidistant
between two positions vote for neither (a null set). MWG's ice-cream game
(`exercise_8_D_5b`) has forced entry and vote-share payoffs, a different model.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

/-! ### The distribution of favourite positions -/

/-- The distribution of the citizens' favourite positions (O&R, Example 18.6, p. 19), given by
its cumulative distribution function `F` (`F x` is the mass of citizens with favourite position
at most `x`): `F` is continuous and nondecreasing, strictly increasing on `[0, 1]` (the density
is positive there), `F 0 = 0` and `F 1 = 1`. A positive continuous density yields such an `F`
(`isCitizenCDF_of_density`). -/
structure IsCitizenCDF (F : ℝ → ℝ) : Prop where
  /-- `F` is continuous (no atoms). -/
  continuous : Continuous F
  /-- `F` is nondecreasing. -/
  monotone : Monotone F
  /-- `F` is strictly increasing on `[0, 1]`. -/
  strictMonoOn : StrictMonoOn F (Set.Icc 0 1)
  /-- No citizen has a favourite position below `0`. -/
  map_zero : F 0 = 0
  /-- Every citizen has a favourite position at most `1`. -/
  map_one : F 1 = 1

/-- The uniform distribution on `[0, 1]` (density `f = 1`): `F x = max 0 (min x 1)`. -/
theorem isCitizenCDF_uniform : IsCitizenCDF fun x => max 0 (min x 1) where
  continuous := continuous_const.max (continuous_id.min continuous_const)
  monotone _ _ h := max_le_max le_rfl (min_le_min h le_rfl)
  strictMonoOn x hx y hy h := by
    simp only
    rw [min_eq_left hx.2, min_eq_left hy.2, max_eq_right hx.1, max_eq_right hy.1]
    exact h
  map_zero := by norm_num
  map_one := by norm_num

/-- **Example 18.6** (O&R, p. 19), the book's primitive. A density `f` on `[0, 1]`, continuous
and positive there, with total mass `1`, yields the distribution function
`F x = ∫₀^{max 0 (min x 1)} f` satisfying `IsCitizenCDF`. -/
theorem isCitizenCDF_of_density {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) (h1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    IsCitizenCDF fun x => ∫ t in (0 : ℝ)..(max 0 (min x 1)), f t := by
  have hclamp : ∀ x : ℝ, max 0 (min x 1) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hint : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable f MeasureTheory.volume a b := fun a ha b hb =>
    (hf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsm : StrictMonoOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
    have hsub := intervalIntegral.integral_interval_sub_left (hint 0 h0 y hy) (hint 0 h0 x hx)
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hint x hx y hy)
      (fun t ht => hpos t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩) hxy
    simp only
    linarith
  have hcl : ∀ x ∈ Set.Icc (0 : ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 1) (f := f) (by
          rw [Set.uIcc_of_le zero_le_one]
          exact hf.integrableOn_Icc)
      rwa [Set.uIcc_of_le zero_le_one] at this
    exact hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
  · intro x y hxy
    exact hsm.monotoneOn (hclamp x) (hclamp y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  · intro x hx y hy hxy
    simp only [hcl x hx, hcl y hy]
    exact hsm hx hy hxy
  · simp
  · simpa using h1

variable {F : ℝ → ℝ}

/-- `F` as a Stieltjes function (monotone and right-continuous). -/
def citizenStieltjes (hF : IsCitizenCDF F) : StieltjesFunction ℝ where
  toFun := F
  mono' := hF.monotone
  right_continuous' _ := hF.continuous.continuousWithinAt

theorem citizenStieltjes_coe (hF : IsCitizenCDF F) : ⇑(citizenStieltjes hF) = F :=
  rfl

/-- The measure of citizens' favourite positions: the Stieltjes measure of `F`, so that the mass
of `(a, b]` is `F b - F a`. -/
noncomputable def citizenMeasure (hF : IsCitizenCDF F) : MeasureTheory.Measure ℝ :=
  (citizenStieltjes hF).measure

/-- The citizens with favourite position in `(a, b)` have mass `F b - F a` (no atoms). -/
theorem citizenMeasure_Ioo (hF : IsCitizenCDF F) (a b : ℝ) :
    citizenMeasure hF (Set.Ioo a b) = ENNReal.ofReal (F b - F a) := by
  rw [citizenMeasure, StieltjesFunction.measure_Ioo, citizenStieltjes_coe,
    hF.continuous.continuousWithinAt.leftLim_eq]

/-- The citizens with favourite position in `[a, b]` have mass `F b - F a` (no atoms). -/
theorem citizenMeasure_Icc (hF : IsCitizenCDF F) (a b : ℝ) :
    citizenMeasure hF (Set.Icc a b) = ENNReal.ofReal (F b - F a) := by
  rw [citizenMeasure, StieltjesFunction.measure_Icc, citizenStieltjes_coe,
    hF.continuous.continuousWithinAt.leftLim_eq]

/-- The whole population, with favourite positions in `[0, 1]`, has mass `1`. -/
theorem citizenMeasure_Icc_zero_one (hF : IsCitizenCDF F) :
    citizenMeasure hF (Set.Icc 0 1) = 1 := by
  rw [citizenMeasure_Icc, hF.map_zero, hF.map_one]
  norm_num

/-! ### The citizens attracted by a position -/

/-- A citizen with favourite position `x` is strictly closer to `p` than to `q < p` iff `x` lies
to the right of the midpoint `(q + p) / 2`. -/
theorem abs_sub_lt_abs_sub_iff_of_lt {p q x : ℝ} (h : q < p) :
    |x - p| < |x - q| ↔ (q + p) / 2 < x := by
  rw [← sq_lt_sq]
  constructor <;> intro hx <;> nlinarith

/-- A citizen with favourite position `x` is strictly closer to `p` than to `q > p` iff `x` lies
to the left of the midpoint `(p + q) / 2`. -/
theorem abs_sub_lt_abs_sub_iff_of_gt {p q x : ℝ} (h : p < q) :
    |x - p| < |x - q| ↔ x < (p + q) / 2 := by
  rw [← sq_lt_sq]
  constructor <;> intro hx <;> nlinarith

/-- The citizens attracted by a candidate at `p` when the set of positions taken is `S` (O&R,
Example 18.6, p. 19): those whose favourite position (in `[0, 1]`) is strictly closer to `p`
than to every other position taken. -/
def locRegion (S : Finset ℝ) (p : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 1 ∧ ∀ q ∈ S, q ≠ p → |x - p| < |x - q|}

/-- The left end of the region attracted by `p`: the largest midpoint `(q + p) / 2` with a
position `q < p`, or `0` if there is none. -/
noncomputable def locLo (S : Finset ℝ) (p : ℝ) : ℝ :=
  (insert 0 ((S.filter (· < p)).image fun q => (q + p) / 2)).max' (Finset.insert_nonempty _ _)

/-- The right end of the region attracted by `p`: the smallest midpoint `(p + q) / 2` with a
position `q > p`, or `1` if there is none. -/
noncomputable def locHi (S : Finset ℝ) (p : ℝ) : ℝ :=
  (insert 1 ((S.filter (p < ·)).image fun q => (p + q) / 2)).min' (Finset.insert_nonempty _ _)

variable {S S' : Finset ℝ} {p q x y : ℝ}

theorem zero_le_locLo : 0 ≤ locLo S p :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem mid_le_locLo (hq : q ∈ S) (h : q < p) : (q + p) / 2 ≤ locLo S p := by
  unfold locLo
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, h⟩, rfl⟩)

theorem locLo_le (h0 : 0 ≤ x) (h : ∀ q ∈ S, q < p → (q + p) / 2 ≤ x) : locLo S p ≤ x := by
  refine Finset.max'_le _ _ _ fun z hz => ?_
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact h0
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    exact h q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2

theorem locHi_le_one : locHi S p ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem locHi_le_mid (hq : q ∈ S) (h : p < q) : locHi S p ≤ (p + q) / 2 := by
  unfold locHi
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, h⟩, rfl⟩)

theorem le_locHi (h1 : x ≤ 1) (h : ∀ q ∈ S, p < q → x ≤ (p + q) / 2) : x ≤ locHi S p := by
  refine Finset.le_min' _ _ _ fun z hz => ?_
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact h1
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    exact h q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2

/-- With no position to the left of `p`, the region of `p` starts at `0`. -/
theorem locLo_eq_zero (h : ∀ q ∈ S, ¬q < p) : locLo S p = 0 :=
  le_antisymm (locLo_le le_rfl fun q hq h' => absurd h' (h q hq)) zero_le_locLo

/-- If `q` is the nearest position to the left of `p`, the region of `p` starts at
`(q + p) / 2`. -/
theorem locLo_eq_mid (hq : q ∈ S) (hqp : q < p) (hmax : ∀ r ∈ S, r < p → r ≤ q)
    (h0 : 0 ≤ q + p) : locLo S p = (q + p) / 2 :=
  le_antisymm (locLo_le (by linarith) fun r hr hrp => by linarith [hmax r hr hrp])
    (mid_le_locLo hq hqp)

/-- With no position to the right of `p`, the region of `p` ends at `1`. -/
theorem locHi_eq_one (h : ∀ q ∈ S, ¬p < q) : locHi S p = 1 :=
  le_antisymm locHi_le_one (le_locHi le_rfl fun q hq h' => absurd h' (h q hq))

/-- If `q` is the nearest position to the right of `p`, the region of `p` ends at
`(p + q) / 2`. -/
theorem locHi_eq_mid (hq : q ∈ S) (hpq : p < q) (hmin : ∀ r ∈ S, p < r → q ≤ r)
    (h2 : p + q ≤ 2) : locHi S p = (p + q) / 2 :=
  le_antisymm (locHi_le_mid hq hpq)
    (le_locHi (by linarith) fun r hr hpr => by linarith [hmin r hr hpr])

/-- The left end of the region of `p` only depends on the positions in `[y, p)` when `y < p` is
a position. -/
theorem locLo_le_locLo (hy : y ∈ S') (hyp : y < p) (hS : ∀ r ∈ S, y ≤ r → r < p → r ∈ S') :
    locLo S p ≤ locLo S' p :=
  locLo_le zero_le_locLo fun r hr hrp => by
    by_cases h : y ≤ r
    · exact mid_le_locLo (hS r hr h hrp) hrp
    · exact le_trans (by linarith) (mid_le_locLo hy hyp)

/-- The right end of the region of `p` only depends on the positions to the right of `p`. -/
theorem locHi_le_locHi (hS : ∀ r ∈ S, p < r → r ∈ S') : locHi S' p ≤ locHi S p :=
  le_locHi locHi_le_one fun _ hq hpq => locHi_le_mid (hS _ hq hpq) hpq

/-- The left end of the region of `p` only depends on the positions to the left of `p`. -/
theorem locLo_le_locLo_of_subset (hS : ∀ r ∈ S, r < p → r ∈ S') : locLo S p ≤ locLo S' p :=
  locLo_le zero_le_locLo fun r hr hrp => mid_le_locLo (hS r hr hrp) hrp

/-- The right end of the region of `p` only depends on the positions in `(p, y]` when `y > p` is
a position. -/
theorem locHi_le_locHi_of_near (hy : y ∈ S') (hpy : p < y)
    (hS : ∀ r ∈ S, p < r → r ≤ y → r ∈ S') : locHi S' p ≤ locHi S p :=
  le_locHi locHi_le_one fun r hr hpr => by
    by_cases h : r ≤ y
    · exact locHi_le_mid (hS r hr hpr h) hpr
    · exact (locHi_le_mid hy hpy).trans (by linarith)

/-- The region of `p` is an interval: it ends to the right of where it starts when `p` lies in
`[0, 1]`. -/
theorem locLo_le_locHi (hp : p ∈ Set.Icc (0 : ℝ) 1) : locLo S p ≤ locHi S p :=
  locLo_le (le_locHi zero_le_one fun _ _ hpq => by linarith [hp.1])
    fun _ _ hqp => le_locHi (by linarith [hp.2]) fun _ _ hpr => by linarith

/-- The open interval between the ends is attracted by `p`. -/
theorem Ioo_subset_locRegion : Set.Ioo (locLo S p) (locHi S p) ⊆ locRegion S p := by
  intro x hx
  refine ⟨⟨zero_le_locLo.trans hx.1.le, hx.2.le.trans locHi_le_one⟩, fun q hq hqp => ?_⟩
  rcases lt_or_gt_of_ne hqp with h | h
  · exact (abs_sub_lt_abs_sub_iff_of_lt h).2 ((mid_le_locLo hq h).trans_lt hx.1)
  · exact (abs_sub_lt_abs_sub_iff_of_gt h).2 (hx.2.trans_le (locHi_le_mid hq h))

/-- The region attracted by `p` lies between the ends. -/
theorem locRegion_subset_Icc : locRegion S p ⊆ Set.Icc (locLo S p) (locHi S p) := by
  rintro x ⟨hx, hS⟩
  refine ⟨locLo_le hx.1 fun q hq hqp => ?_, le_locHi hx.2 fun q hq hpq => ?_⟩
  · exact ((abs_sub_lt_abs_sub_iff_of_lt hqp).1 (hS q hq hqp.ne)).le
  · exact ((abs_sub_lt_abs_sub_iff_of_gt hpq).1 (hS q hq hpq.ne')).le

/-- The mass of the citizens attracted by `p` is `F (locHi S p) - F (locLo S p)` (the citizens
equidistant from two positions form a null set). -/
theorem citizenMeasure_locRegion (hF : IsCitizenCDF F) :
    citizenMeasure hF (locRegion S p) = ENNReal.ofReal (F (locHi S p) - F (locLo S p)) :=
  le_antisymm ((MeasureTheory.measure_mono locRegion_subset_Icc).trans_eq
      (citizenMeasure_Icc hF _ _))
    ((citizenMeasure_Ioo hF _ _).symm.trans_le (MeasureTheory.measure_mono Ioo_subset_locRegion))

/-- The vote share of the citizens attracted by `p`, as a real number. -/
theorem citizenMeasure_locRegion_toReal (hF : IsCitizenCDF F) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (citizenMeasure hF (locRegion S p)).toReal = F (locHi S p) - F (locLo S p) := by
  rw [citizenMeasure_locRegion, ENNReal.toReal_ofReal
    (sub_nonneg.2 (hF.monotone (locLo_le_locHi hp)))]

/-! ### The location game (Example 18.6) -/

/-- A person's action in the location game (O&R, Example 18.6, p. 18): `none` is "stay out",
`some p` is "become a candidate at position `p ∈ [0, 1]`". -/
abbrev LocAction : Type := Option (Set.Icc (0 : ℝ) 1)

variable {ι : Type*} [Fintype ι]

/-- The set of positions taken by the candidates in the profile `a`. -/
noncomputable def locPos (a : ι → LocAction) : Finset ℝ :=
  Finset.univ.biUnion fun j => ((a j).map Subtype.val).toFinset

theorem mem_locPos {a : ι → LocAction} {r : ℝ} :
    r ∈ locPos a ↔ ∃ j q, a j = some q ∧ (q : ℝ) = r := by
  simp only [locPos, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def, Option.map_eq_some_iff]

theorem mem_locPos_of {a : ι → LocAction} {j : ι} {q : Set.Icc (0 : ℝ) 1} (h : a j = some q) :
    (q : ℝ) ∈ locPos a :=
  mem_locPos.2 ⟨j, q, h, rfl⟩

theorem mem_Icc_of_mem_locPos {a : ι → LocAction} {r : ℝ} (hr : r ∈ locPos a) :
    r ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, q, -, rfl⟩ := mem_locPos.1 hr
  exact q.2

/-- The number of candidates who take the same action as `i` (for a candidate: the `k` of the
book, the number of candidates at his position). -/
noncomputable def locCount (a : ι → LocAction) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => a j = a i).card

theorem locCount_pos (a : ι → LocAction) (i : ι) : 0 < locCount a i :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- **Example 18.6** (O&R, pp. 18-19). The votes of person `i`: `0` if he stays out; if he is a
candidate at `p`, the mass of the citizens whose favourite positions are closer to `p` than to
any other position taken, divided by the number `k` of candidates at `p`. -/
noncomputable def locVotes (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : ℝ :=
  (a i).elim 0 fun p => (citizenMeasure hF (locRegion (locPos a) p)).toReal / locCount a i

theorem locVotes_of_eq_none (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (h : a i = none) : locVotes hF a i = 0 := by
  rw [locVotes, h]
  rfl

/-- The votes of a candidate at `p`, in terms of the ends of his region. -/
theorem locVotes_of_eq_some (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    {p : Set.Icc (0 : ℝ) 1} (h : a i = some p) :
    locVotes hF a i =
      (F (locHi (locPos a) p) - F (locLo (locPos a) p)) / locCount a i := by
  rw [locVotes, h, Option.elim_some, citizenMeasure_locRegion_toReal hF p.2]

/-- Candidates at the same position share its votes equally. -/
theorem locVotes_congr (hF : IsCitizenCDF F) {a : ι → LocAction} {i j : ι} (h : a i = a j) :
    locVotes hF a i = locVotes hF a j := by
  unfold locVotes locCount
  rw [h]

/-- **Example 18.6** (O&R, p. 19). The winners: candidates whose votes are at least those of
every candidate. -/
def IsLocWinner (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : Prop :=
  a i ≠ none ∧ ∀ j, a j ≠ none → locVotes hF a j ≤ locVotes hF a i

/-- **Example 18.6** (O&R, p. 19). The unique winner: a winner whose votes exceed those of every
other candidate. -/
def IsLocUniqueWinner (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : Prop :=
  IsLocWinner hF a i ∧ ∀ j, j ≠ i → a j ≠ none → locVotes hF a j < locVotes hF a i

open Classical in
/-- **Exercise 19.1** (O&R, p. 19). The rank of person `i`'s outcome, a payoff representation of
his preferences: `3` for the unique winner, `2` for a tie for first place, `1` for staying out
and `0` for entering and losing. Outcomes within a class are indifferent (an assumption: the
book only ranks the four classes). -/
noncomputable def locRank (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : ℝ :=
  if a i = none then 1 else if IsLocUniqueWinner hF a i then 3 else
    if IsLocWinner hF a i then 2 else 0

theorem locRank_of_eq_none (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (h : a i = none) : locRank hF a i = 1 := by
  simp only [locRank, h, ↓reduceIte]

theorem locRank_of_isLocUniqueWinner (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (h : IsLocUniqueWinner hF a i) : locRank hF a i = 3 := by
  simp only [locRank, h.1.1, h, ↓reduceIte]

theorem locRank_of_tie (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (hw : IsLocWinner hF a i) (hu : ¬IsLocUniqueWinner hF a i) : locRank hF a i = 2 := by
  simp only [locRank, hw.1, hw, hu, ↓reduceIte]

theorem locRank_of_lose (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι} (hi : a i ≠ none)
    (hw : ¬IsLocWinner hF a i) : locRank hF a i = 0 := by
  have hu : ¬IsLocUniqueWinner hF a i := fun h => hw h.1
  simp only [locRank, hi, hw, hu, ↓reduceIte]

/-- A candidate who is matched by another candidate's votes is not the unique winner: his rank
is at most `2`. -/
theorem locRank_le_two (hF : IsCitizenCDF F) {a : ι → LocAction} {i k : ι} (hi : a i ≠ none)
    (hk : k ≠ i) (hka : a k ≠ none) (hv : locVotes hF a i ≤ locVotes hF a k) :
    locRank hF a i ≤ 2 := by
  have hu : ¬IsLocUniqueWinner hF a i := fun h => (h.2 k hk hka).not_ge hv
  by_cases hw : IsLocWinner hF a i
  · rw [locRank_of_tie hF hw hu]
  · rw [locRank_of_lose hF hi hw]
    norm_num

/-- A candidate whose votes exceed those of every other candidate has rank `3`. -/
theorem locRank_eq_three (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι} (hi : a i ≠ none)
    (h : ∀ j, j ≠ i → a j ≠ none → locVotes hF a j < locVotes hF a i) :
    locRank hF a i = 3 := by
  refine locRank_of_isLocUniqueWinner hF ⟨⟨hi, fun j hj => ?_⟩, h⟩
  by_cases hji : j = i
  · rw [hji]
  · exact (h j hji hj).le

/-- A candidate tied with another candidate whose votes are maximal has rank `2`. -/
theorem locRank_eq_two (hF : IsCitizenCDF F) {a : ι → LocAction} {i k : ι}
    (hw : IsLocWinner hF a i) (hk : k ≠ i) (hka : a k ≠ none)
    (hv : locVotes hF a i ≤ locVotes hF a k) : locRank hF a i = 2 :=
  locRank_of_tie hF hw fun h => (h.2 k hk hka).not_ge hv

/-- A candidate with fewer votes than another candidate has rank `0`. -/
theorem locRank_eq_zero (hF : IsCitizenCDF F) {a : ι → LocAction} {i k : ι} (hi : a i ≠ none)
    (hka : a k ≠ none) (hv : locVotes hF a i < locVotes hF a k) : locRank hF a i = 0 :=
  locRank_of_lose hF hi fun h => (h.2 k hka).not_gt hv

variable (ι) in
/-- **Exercise 19.1** (O&R, p. 19). The location game of Example 18.6 as a strategic game: the
players are the `n` people `ι`, the actions are `{Out} ∪ [0, 1]` (`LocAction`), and the
preferences are represented by `locRank`. -/
noncomputable def locationGame (hF : IsCitizenCDF F) : StrategicGame ι fun _ => LocAction :=
  StrategicGame.ofPayoff ⟨fun i a => locRank hF a i⟩

/-- **Exercise 19.1** (O&R, p. 19). In the location game, `a ≿ᵢ b` iff `i`'s rank at `a` is at
least his rank at `b`; the ranks are `3` (unique winner), `2` (tie for first place), `1` (out)
and `0` (enter and lose), so that each person prefers to be the unique winner than to tie, to
tie than to stay out, and to stay out than to enter and lose. -/
theorem exercise_19_1_1 (hF : IsCitizenCDF F) (i : ι) :
    (∀ a b, (locationGame ι hF).pref i a b ↔ locRank hF b i ≤ locRank hF a i) ∧
      (∀ a, IsLocUniqueWinner hF a i → locRank hF a i = 3) ∧
      (∀ a, IsLocWinner hF a i → ¬IsLocUniqueWinner hF a i → locRank hF a i = 2) ∧
      (∀ a : ι → LocAction, a i = none → locRank hF a i = 1) ∧
      (∀ a : ι → LocAction, a i ≠ none → ¬IsLocWinner hF a i → locRank hF a i = 0) :=
  ⟨fun _ _ => Iff.rfl, fun _ => locRank_of_isLocUniqueWinner hF,
    fun _ => locRank_of_tie hF, fun _ => locRank_of_eq_none hF, fun _ => locRank_of_lose hF⟩

/-- **Exercise 19.1** (O&R, p. 19). A profile is a Nash equilibrium of the location game iff no
person can raise his rank by a unilateral change of action. -/
theorem locationGame_isNash_iff [DecidableEq ι] (hF : IsCitizenCDF F) (a : ι → LocAction) :
    (locationGame ι hF).IsNashEquilibrium a ↔
      ∀ i (x : LocAction), locRank hF (update a i x) i ≤ locRank hF a i :=
  StrategicGame.isNashEquilibrium_ofPayoff_iff_le _ _

/-! ### Profitable deviations in the location game -/

/-- In a Nash equilibrium every candidate is a winner: a losing candidate prefers to stay out. -/
theorem isLocWinner_of_isNash (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i : ι} (hi : a i ≠ none) :
    IsLocWinner hF a i := by
  classical
  by_contra hw
  have h := (locationGame_isNash_iff hF a).1 hN i none
  rw [locRank_of_eq_none hF (update_self i none a), locRank_of_lose hF hi hw] at h
  norm_num at h

/-- In a Nash equilibrium all candidates receive the same votes. -/
theorem locVotes_eq_of_isNash (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i j : ι} (hi : a i ≠ none)
    (hj : a j ≠ none) : locVotes hF a j = locVotes hF a i :=
  le_antisymm ((isLocWinner_of_isNash hF hN hi).2 j hj) ((isLocWinner_of_isNash hF hN hj).2 i hi)

/-- If nobody is a candidate, entering makes a person the unique winner: no Nash equilibrium. -/
theorem not_isNash_of_forall_none [Nonempty ι] (hF : IsCitizenCDF F)
    {a : ι → LocAction} (h : ∀ j, a j = none) : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  classical
  intro hN
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hd := (locationGame_isNash_iff hF a).1 hN i (some ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)
  have h3 : locRank hF (update a i (some ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)) i = 3 :=
    locRank_eq_three hF (by simp) fun j hj hja => absurd (h j) (by rwa [update_of_ne hj] at hja)
  rw [h3, locRank_of_eq_none hF (h i)] at hd
  norm_num at hd

/-- If all candidates share the position `p` and someone stays out, he can enter at `p` and tie
for first place: no Nash equilibrium. -/
theorem not_isNash_of_common (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p : Set.Icc (0 : ℝ) 1} (hc : ∀ j, a j = none ∨ a j = some p) {i k : ι} (hi : a i = none)
    (hk : a k = some p) : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  have hki : k ≠ i := by
    rintro rfl
    rw [hi] at hk
    exact Option.some_ne_none p hk.symm
  obtain ⟨a', ha'⟩ : ∃ a', a' = update a i (some p) := ⟨_, rfl⟩
  have hai : a' i = some p := by rw [ha', update_self]
  have hak : a' k = some p := by rw [ha', update_of_ne hki]; exact hk
  have hall : ∀ j, a' j ≠ none → a' j = some p := by
    intro j hj
    by_cases hji : j = i
    · rw [hji, hai]
    · rw [ha', update_of_ne hji] at hj ⊢
      exact (hc j).resolve_left hj
  have hw : IsLocWinner hF a' i :=
    ⟨by rw [hai]; simp, fun j hj => (locVotes_congr hF ((hall j hj).trans hai.symm)).le⟩
  have h2 :=
    locRank_eq_two hF hw hki (by rw [hak]; simp) (locVotes_congr hF (hai.trans hak.symm)).le
  have hd := (locationGame_isNash_iff hF a).1 hN i (some p)
  rw [← ha', h2, locRank_of_eq_none hF hi] at hd
  norm_num at hd

/-! #### All people at one position -/

/-- If everybody is at `p` and `i` moves to `q ≠ p`, the positions taken are `q` and `p`. -/
theorem mem_locPos_update_allAt {a : ι → LocAction} {p q : Set.Icc (0 : ℝ) 1}
    (ha : ∀ j, a j = some p) [DecidableEq ι] {i k : ι} (hki : k ≠ i) (r : ℝ) :
    r ∈ locPos (update a i (some q)) ↔ r = q ∨ r = p := by
  rw [mem_locPos]
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    by_cases hji : j = i
    · rw [hji, update_self] at hs
      left
      rw [Option.some.inj hs]
    · rw [update_of_ne hji, ha j] at hs
      right
      rw [Option.some.inj hs]
  · rintro (rfl | rfl)
    · exact ⟨i, q, update_self _ _ _, rfl⟩
    · exact ⟨k, p, by rw [update_of_ne hki, ha k], rfl⟩

/-- If everybody is at `p` and `i` moves to `q ≠ p`, he is alone at `q`. -/
theorem locCount_update_allAt_self [DecidableEq ι] {a : ι → LocAction} {p q : Set.Icc (0 : ℝ) 1}
    (ha : ∀ j, a j = some p) (hqp : q ≠ p) (i : ι) : locCount (update a i (some q)) i = 1 := by
  rw [locCount, Finset.card_eq_one]
  refine ⟨i, Finset.ext fun j => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, update_self]
  constructor
  · intro hj
    by_contra hji
    rw [update_of_ne hji, ha j] at hj
    exact hqp (Option.some.inj hj).symm
  · rintro rfl
    exact update_self _ _ _

/-- If everybody is at `p` and `i` moves to `q ≠ p`, the other `n - 1` people remain at `p`. -/
theorem locCount_update_allAt_other [DecidableEq ι] {a : ι → LocAction}
    {p q : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hqp : q ≠ p) {i k : ι} (hki : k ≠ i) :
    locCount (update a i (some q)) k = Fintype.card ι - 1 := by
  rw [locCount, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
    update_of_ne hki, ha k]
  constructor
  · rintro hj rfl
    rw [update_self] at hj
    exact hqp (Option.some.inj hj)
  · intro hji
    rw [update_of_ne hji, ha j]

/-- If everybody is at `p` and `i` moves to `q < p`, then `i` receives `F ((q + p) / 2)` and
each of the others `(1 - F ((q + p) / 2)) / (n - 1)`. -/
theorem locVotes_update_allAt_left [DecidableEq ι] (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p q : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hqp : (q : ℝ) < p) {i k : ι}
    (hki : k ≠ i) :
    locVotes hF (update a i (some q)) i = F ((q + p) / 2) ∧
      ∀ j, j ≠ i → locVotes hF (update a i (some q)) j =
        (1 - F ((q + p) / 2)) / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have hqp' : q ≠ p := fun h => hqp.ne (congrArg Subtype.val h)
  have hmem := mem_locPos_update_allAt (q := q) ha hki
  have hqS : (q : ℝ) ∈ locPos (update a i (some q)) := (hmem q).2 (Or.inl rfl)
  have hpS : (p : ℝ) ∈ locPos (update a i (some q)) := (hmem p).2 (Or.inr rfl)
  have hloq : locLo (locPos (update a i (some q))) q = 0 := by
    refine locLo_eq_zero fun r hr hrq => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_irrefl _ hrq
    · exact lt_asymm hqp hrq
  have hhiq : locHi (locPos (update a i (some q))) q = (q + p) / 2 := by
    refine locHi_eq_mid hpS hqp (fun r hr hqr => ?_) (by linarith [q.2.2, p.2.2])
    rcases (hmem r).1 hr with rfl | rfl
    · exact absurd hqr (lt_irrefl _)
    · exact le_rfl
  have hlop : locLo (locPos (update a i (some q))) p = (q + p) / 2 := by
    refine locLo_eq_mid hqS hqp (fun r hr hrp => ?_) (by linarith [q.2.1, p.2.1])
    rcases (hmem r).1 hr with rfl | rfl
    · exact le_rfl
    · exact absurd hrp (lt_irrefl _)
  have hhip : locHi (locPos (update a i (some q))) p = 1 := by
    refine locHi_eq_one fun r hr hpr => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_asymm hqp hpr
    · exact lt_irrefl _ hpr
  refine ⟨?_, fun j hji => ?_⟩
  · rw [locVotes_of_eq_some hF (update_self _ _ _), locCount_update_allAt_self ha hqp' i, hloq,
      hhiq, hF.map_zero]
    simp
  · have hj : update a i (some q) j = some p := by rw [update_of_ne hji, ha j]
    rw [locVotes_of_eq_some hF hj, locCount_update_allAt_other ha hqp' hji, hlop, hhip,
      hF.map_one]

/-- If everybody is at `p` and `i` moves to `q > p`, then `i` receives `1 - F ((p + q) / 2)` and
each of the others `F ((p + q) / 2) / (n - 1)`. -/
theorem locVotes_update_allAt_right [DecidableEq ι] (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p q : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hpq : (p : ℝ) < q) {i k : ι}
    (hki : k ≠ i) :
    locVotes hF (update a i (some q)) i = 1 - F ((p + q) / 2) ∧
      ∀ j, j ≠ i → locVotes hF (update a i (some q)) j =
        F ((p + q) / 2) / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have hqp' : q ≠ p := fun h => hpq.ne' (congrArg Subtype.val h)
  have hmem := mem_locPos_update_allAt (q := q) ha hki
  have hqS : (q : ℝ) ∈ locPos (update a i (some q)) := (hmem q).2 (Or.inl rfl)
  have hpS : (p : ℝ) ∈ locPos (update a i (some q)) := (hmem p).2 (Or.inr rfl)
  have hloq : locLo (locPos (update a i (some q))) q = (p + q) / 2 := by
    refine locLo_eq_mid hpS hpq (fun r hr hrq => ?_) (by linarith [q.2.1, p.2.1])
    rcases (hmem r).1 hr with rfl | rfl
    · exact absurd hrq (lt_irrefl _)
    · exact le_rfl
  have hhiq : locHi (locPos (update a i (some q))) q = 1 := by
    refine locHi_eq_one fun r hr hqr => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_irrefl _ hqr
    · exact lt_asymm hpq hqr
  have hlop : locLo (locPos (update a i (some q))) p = 0 := by
    refine locLo_eq_zero fun r hr hrp => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_asymm hpq hrp
    · exact lt_irrefl _ hrp
  have hhip : locHi (locPos (update a i (some q))) p = (p + q) / 2 := by
    refine locHi_eq_mid hqS hpq (fun r hr hpr => ?_) (by linarith [q.2.2, p.2.2])
    rcases (hmem r).1 hr with rfl | rfl
    · exact le_rfl
    · exact absurd hpr (lt_irrefl _)
  refine ⟨?_, fun j hji => ?_⟩
  · rw [locVotes_of_eq_some hF (update_self _ _ _), locCount_update_allAt_self ha hqp' i, hloq,
      hhiq, hF.map_one]
    simp
  · have hj : update a i (some q) j = some p := by rw [update_of_ne hji, ha j]
    rw [locVotes_of_eq_some hF hj, locCount_update_allAt_other ha hqp' hji, hlop, hhip,
      hF.map_zero]
    simp

/-- If all `n ≥ 2` people are candidates at `p` and `n F(p) > 1`, a candidate who moves slightly
to the left of `p` becomes the unique winner: no Nash equilibrium. -/
theorem not_isNash_allAt_of_lt (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hn : 2 ≤ Fintype.card ι)
    (hp : 1 < (Fintype.card ι : ℝ) * F p) : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hki : k ≠ i := hik.symm
  have hold : locRank hF a i ≤ 2 :=
    locRank_le_two hF (by rw [ha i]; simp) hki (by rw [ha k]; simp)
      (locVotes_congr hF ((ha i).trans (ha k).symm)).le
  have hp0 : 0 < (p : ℝ) := by
    rcases p.2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hF.map_zero, mul_zero] at hp
      norm_num at hp
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, 1 < (Fintype.card ι : ℝ) * F t ∧ (p : ℝ) / 2 < t ∧ t < p := by
    have h1 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Iio (p : ℝ)), 1 < (Fintype.card ι : ℝ) * F t :=
      (((continuous_const.mul hF.continuous).tendsto (p : ℝ)).eventually_const_lt hp).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Iio (p : ℝ)), (p : ℝ) / 2 < t :=
      (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Iio (p : ℝ)), t < (p : ℝ) :=
      self_mem_nhdsWithin
    exact (h1.and (h2.and h3)).exists
  obtain ⟨q, hq⟩ : ∃ q : Set.Icc (0 : ℝ) 1, (q : ℝ) = 2 * t - p :=
    ⟨⟨2 * t - p, by constructor <;> linarith [p.2.2]⟩, rfl⟩
  have hqp : (q : ℝ) < p := by rw [hq]; linarith
  have hmid : ((q : ℝ) + p) / 2 = t := by rw [hq]; ring
  obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_left hF ha hqp hki
  rw [hmid] at hvi hvj
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hcast : (((Fintype.card ι - 1 : ℕ) : ℕ) : ℝ) = Fintype.card ι - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : locRank hF (update a i (some q)) i = 3 := by
    refine locRank_eq_three hF (by simp) fun j hji _ => ?_
    rw [hvi, hvj j hji, hcast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hd := (locationGame_isNash_iff hF a).1 hN i (some q)
  linarith

/-- If all `n ≥ 2` people are candidates at `p` and `n F(p) < n - 1`, a candidate who moves
slightly to the right of `p` becomes the unique winner: no Nash equilibrium. -/
theorem not_isNash_allAt_of_gt (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hn : 2 ≤ Fintype.card ι)
    (hp : (Fintype.card ι : ℝ) * F p < Fintype.card ι - 1) :
    ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hki : k ≠ i := hik.symm
  have hold : locRank hF a i ≤ 2 :=
    locRank_le_two hF (by rw [ha i]; simp) hki (by rw [ha k]; simp)
      (locVotes_congr hF ((ha i).trans (ha k).symm)).le
  have hp1 : (p : ℝ) < 1 := by
    rcases p.2.2.lt_or_eq with h | h
    · exact h
    · rw [h, hF.map_one, mul_one] at hp
      linarith
  obtain ⟨t, ht1, ht2, ht3⟩ :
      ∃ t, (Fintype.card ι : ℝ) * F t < Fintype.card ι - 1 ∧ t < ((p : ℝ) + 1) / 2 ∧ p < t := by
    have h1 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Ioi (p : ℝ)),
        (Fintype.card ι : ℝ) * F t < Fintype.card ι - 1 :=
      (((continuous_const.mul hF.continuous).tendsto (p : ℝ)).eventually_lt_const hp).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Ioi (p : ℝ)), t < ((p : ℝ) + 1) / 2 :=
      (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Ioi (p : ℝ)), (p : ℝ) < t := self_mem_nhdsWithin
    exact (h1.and (h2.and h3)).exists
  obtain ⟨q, hq⟩ : ∃ q : Set.Icc (0 : ℝ) 1, (q : ℝ) = 2 * t - p :=
    ⟨⟨2 * t - p, by constructor <;> linarith [p.2.1]⟩, rfl⟩
  have hpq : (p : ℝ) < q := by rw [hq]; linarith
  have hmid : ((p : ℝ) + q) / 2 = t := by rw [hq]; ring
  obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_right hF ha hpq hki
  rw [hmid] at hvi hvj
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hcast : (((Fintype.card ι - 1 : ℕ) : ℕ) : ℝ) = Fintype.card ι - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : locRank hF (update a i (some q)) i = 3 := by
    refine locRank_eq_three hF (by simp) fun j hji _ => ?_
    rw [hvi, hvj j hji, hcast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hd := (locationGame_isNash_iff hF a).1 hN i (some q)
  linarith

/-! #### A lone candidate at an extreme position moves inwards -/

/-- If all candidates tie and the leftmost position `x` is taken by `i` alone while some other
position is taken, then `i` moving halfway towards the next position `y` becomes the unique
winner: his votes rise from `F((x + y)/2)` to `F((x' + y)/2)`, those of the candidates at `y`
fall, and those of all other candidates are unchanged. So this is not a Nash equilibrium. -/
theorem not_isNash_leftmost (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i j : ι} {x w : Set.Icc (0 : ℝ) 1}
    (hi : a i = some x) (hmin : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → (x : ℝ) ≤ u)
    (halone : ∀ k, k ≠ i → a k ≠ some x) (hj : a j = some w) (hwx : w ≠ x) : False := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = locPos a := ⟨_, rfl⟩
  have hne : (x : ℝ) ≠ w := fun h => hwx (Subtype.ext h).symm
  have hwS : (w : ℝ) ∈ S.erase x := Finset.mem_erase.2 ⟨hne.symm, hS ▸ mem_locPos_of hj⟩
  obtain ⟨y, hyS, hyx, hymin⟩ : ∃ y ∈ S, y ≠ x ∧ ∀ r ∈ S, r ≠ x → y ≤ r :=
    ⟨(S.erase x).min' ⟨_, hwS⟩, (Finset.mem_erase.1 (Finset.min'_mem _ _)).2,
      (Finset.mem_erase.1 (Finset.min'_mem _ _)).1,
      fun r hr hrx => Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hrx, hr⟩)⟩
  have hxS : ∀ r ∈ S, (x : ℝ) ≤ r := fun r hr => by
    rw [hS] at hr
    obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
    exact hmin k u hk
  have hxy : (x : ℝ) < y := lt_of_le_of_ne (hxS y hyS) (Ne.symm hyx)
  have hy1 : y ≤ 1 := (mem_Icc_of_mem_locPos (hS ▸ hyS)).2
  obtain ⟨j0, y0, hj0, hy0⟩ := mem_locPos.1 (hS ▸ hyS)
  have hj0i : j0 ≠ i := by
    rintro rfl
    rw [hi] at hj0
    exact hyx (by rw [← hy0, ← Option.some.inj hj0])
  have hsome : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → a k ≠ none := fun k u h => by
    rw [h]
    exact Option.some_ne_none u
  have htie : ∀ k, a k ≠ none → locVotes hF a k = locVotes hF a i := fun k hk =>
    locVotes_eq_of_isNash hF hN (hsome i x hi) hk
  -- the votes of `i` before the deviation
  have hcount : locCount a i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      exact halone k hki (hk.trans hi)
    · rintro rfl
      rfl
  have hlo : locLo S x = 0 := locLo_eq_zero fun r hr hrx => (hxS r hr).not_gt hrx
  have hhi : locHi S x = (x + y) / 2 :=
    locHi_eq_mid hyS hxy (fun r hr hxr => hymin r hr hxr.ne') (by linarith [x.2.2])
  have hvi : locVotes hF a i = F ((x + y) / 2) := by
    rw [locVotes_of_eq_some hF hi, ← hS, hhi, hlo, hcount, hF.map_zero]
    simp
  -- the deviation
  obtain ⟨x', hx'⟩ : ∃ x' : Set.Icc (0 : ℝ) 1, (x' : ℝ) = (x + y) / 2 :=
    ⟨⟨(x + y) / 2, by constructor <;> linarith [x.2.1]⟩, rfl⟩
  have hx'y : (x' : ℝ) < y := by rw [hx']; linarith
  have hxx' : (x : ℝ) < x' := by rw [hx']; linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' = update a i (some x') := ⟨_, rfl⟩
  have hai' : a' i = some x' := by rw [ha', update_self]
  have hak' : ∀ k, k ≠ i → a' k = a k := fun k hk => by rw [ha', update_of_ne hk]
  obtain ⟨S', hS'⟩ : ∃ S', S' = locPos a' := ⟨_, rfl⟩
  have hmem' : ∀ r, r ∈ S' ↔ r = x' ∨ (r ∈ S ∧ r ≠ x) := by
    intro r
    rw [hS', hS]
    constructor
    · intro hr
      obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
      by_cases hki : k = i
      · rw [hki, hai'] at hk
        left
        rw [Option.some.inj hk]
      · rw [hak' k hki] at hk
        refine Or.inr ⟨mem_locPos_of hk, fun h => halone k hki ?_⟩
        rw [hk, Subtype.ext h]
    · rintro (rfl | ⟨hr, hrx⟩)
      · exact mem_locPos_of hai'
      · obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
        have hki : k ≠ i := by
          rintro rfl
          rw [hi] at hk
          exact hrx (by rw [← Option.some.inj hk])
        exact mem_locPos_of ((hak' k hki).trans hk)
  have hS'ge : ∀ r ∈ S', r ≠ x' → y ≤ r := fun r hr hrx' => by
    rcases (hmem' r).1 hr with h | ⟨h1, h2⟩
    · exact absurd h hrx'
    · exact hymin r h1 h2
  have hyS' : y ∈ S' := (hmem' y).2 (Or.inr ⟨hyS, hyx⟩)
  have hx'S' : (x' : ℝ) ∈ S' := (hmem' x').2 (Or.inl rfl)
  -- the votes of `i` after the deviation
  have hcount' : locCount a' i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      rw [hak' k hki, hai'] at hk
      have hx'S : (x' : ℝ) ∈ S := hS ▸ mem_locPos_of hk
      have := hymin _ hx'S (ne_of_gt hxx')
      linarith
    · rintro rfl
      rfl
  have hlo' : locLo S' x' = 0 := by
    refine locLo_eq_zero fun r hr hrx' => ?_
    by_cases h : r = x'
    · rw [h] at hrx'
      exact lt_irrefl _ hrx'
    · linarith [hS'ge r hr h]
  have hhi' : locHi S' x' = (x' + y) / 2 :=
    locHi_eq_mid hyS' hx'y (fun r hr hxr => hS'ge r hr hxr.ne') (by linarith)
  have hvi' : locVotes hF a' i = F ((x' + y) / 2) := by
    rw [locVotes_of_eq_some hF hai', ← hS', hhi', hlo', hcount', hF.map_zero]
    simp
  have hFlt : F ((x + y) / 2) < F ((x' + y) / 2) :=
    hF.strictMonoOn ⟨by linarith [x.2.1], by linarith⟩ ⟨by linarith [x.2.1], by linarith⟩
      (by linarith)
  -- every other candidate gets fewer votes than `i` after the deviation
  have hothers : ∀ k, k ≠ i → a' k ≠ none → locVotes hF a' k < locVotes hF a' i := by
    intro k hki hk
    rw [hak' k hki] at hk
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hk
    have huS : (u : ℝ) ∈ S := hS ▸ mem_locPos_of hu
    have hux : (u : ℝ) ≠ x := fun h => halone k hki (by rw [hu, Subtype.ext h])
    have hyu : y ≤ u := hymin _ huS hux
    have hcountk : locCount a' k = locCount a k := by
      unfold locCount
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hak' k hki]
      by_cases hli : l = i
      · rw [hli, hai', hi, hu]
        constructor
        · intro h
          have := congrArg Subtype.val (Option.some.inj h)
          linarith
        · intro h
          exact absurd (congrArg Subtype.val (Option.some.inj h)).symm hux
      · rw [hak' l hli]
    have hhik : locHi S' u = locHi S u := by
      refine le_antisymm (locHi_le_locHi fun r hr hur => (hmem' r).2 (Or.inr ⟨hr, ?_⟩))
        (locHi_le_locHi fun r hr hur => ?_)
      · intro h
        linarith
      · rcases (hmem' r).1 hr with h | h
        · linarith
        · exact h.1
    have hvk : locVotes hF a k = F ((x + y) / 2) := (htie k (hsome k u hu)).trans hvi
    have hvkS : locVotes hF a k = (F (locHi S u) - F (locLo S u)) / locCount a k := by
      rw [locVotes_of_eq_some hF hu, hS]
    have hvk' : locVotes hF a' k = (F (locHi S u) - F (locLo S' u)) / locCount a k := by
      rw [locVotes_of_eq_some hF ((hak' k hki).trans hu), ← hS', hhik, hcountk]
    have hc : (0 : ℝ) < locCount a k := Nat.cast_pos.2 (locCount_pos a k)
    rw [hvi']
    rcases hyu.lt_or_eq with hyu | hyu
    · -- a candidate to the right of `y`: nothing changes for him
      have hlok : locLo S' u = locLo S u := by
        refine le_antisymm (locLo_le_locLo hyS hyu fun r hr hyr _ => ?_)
          (locLo_le_locLo hyS' hyu fun r _ hyr _ => (hmem' r).2 (Or.inr ⟨?_, ?_⟩))
        · rcases (hmem' r).1 hr with h | h
          · linarith
          · exact h.1
        · assumption
        · intro h
          linarith
      rw [hvk', hlok, ← hvkS, hvk]
      exact hFlt
    · -- a candidate at `y`: his region shrinks
      have hloS : locLo S u = (x + y) / 2 := by
        rw [← hyu]
        refine locLo_eq_mid (by rw [hS]; exact mem_locPos_of hi) hxy (fun r hr hry => ?_)
          (by linarith [x.2.1])
        by_contra hrx
        exact absurd (hymin r hr (fun h => hrx h.le)) (not_le.2 hry)
      have hloS' : locLo S' u = (x' + y) / 2 := by
        rw [← hyu]
        refine locLo_eq_mid hx'S' hx'y (fun r hr hry => ?_) (by linarith [x.2.1])
        by_contra hrx
        exact absurd (hS'ge r hr (fun h => hrx h.le)) (not_le.2 hry)
      have hlt : locVotes hF a' k < locVotes hF a k := by
        rw [hvk', hvkS, hloS, hloS']
        exact div_lt_div_of_pos_right (by linarith) hc
      linarith
  have h3 : locRank hF a' i = 3 := locRank_eq_three hF (by rw [hai']; simp) hothers
  have h2 : locRank hF a i ≤ 2 :=
    locRank_le_two hF (hsome i x hi) hj0i (hsome j0 y0 hj0) (htie j0 (hsome j0 y0 hj0)).ge
  have hd := (locationGame_isNash_iff hF a).1 hN i (some x')
  rw [← ha', h3] at hd
  linarith

/-- The mirror image of `not_isNash_leftmost`: if all candidates tie and the rightmost position
`x` is taken by `i` alone while some other position is taken, then `i` moving halfway towards
the next position `y` becomes the unique winner. So this is not a Nash equilibrium. -/
theorem not_isNash_rightmost (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i j : ι} {x w : Set.Icc (0 : ℝ) 1}
    (hi : a i = some x) (hmax : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → (u : ℝ) ≤ x)
    (halone : ∀ k, k ≠ i → a k ≠ some x) (hj : a j = some w) (hwx : w ≠ x) : False := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = locPos a := ⟨_, rfl⟩
  have hne : (x : ℝ) ≠ w := fun h => hwx (Subtype.ext h).symm
  have hwS : (w : ℝ) ∈ S.erase x := Finset.mem_erase.2 ⟨hne.symm, hS ▸ mem_locPos_of hj⟩
  obtain ⟨y, hyS, hyx, hymax⟩ : ∃ y ∈ S, y ≠ x ∧ ∀ r ∈ S, r ≠ x → r ≤ y :=
    ⟨(S.erase x).max' ⟨_, hwS⟩, (Finset.mem_erase.1 (Finset.max'_mem _ _)).2,
      (Finset.mem_erase.1 (Finset.max'_mem _ _)).1,
      fun r hr hrx => Finset.le_max' _ _ (Finset.mem_erase.2 ⟨hrx, hr⟩)⟩
  have hxS : ∀ r ∈ S, r ≤ (x : ℝ) := fun r hr => by
    rw [hS] at hr
    obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
    exact hmax k u hk
  have hyx' : y < (x : ℝ) := lt_of_le_of_ne (hxS y hyS) hyx
  have hy0 : 0 ≤ y := (mem_Icc_of_mem_locPos (hS ▸ hyS)).1
  obtain ⟨j0, y0, hj0, hy0'⟩ := mem_locPos.1 (hS ▸ hyS)
  have hj0i : j0 ≠ i := by
    rintro rfl
    rw [hi] at hj0
    exact hyx (by rw [← hy0', ← Option.some.inj hj0])
  have hsome : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → a k ≠ none := fun k u h => by
    rw [h]
    exact Option.some_ne_none u
  have htie : ∀ k, a k ≠ none → locVotes hF a k = locVotes hF a i := fun k hk =>
    locVotes_eq_of_isNash hF hN (hsome i x hi) hk
  -- the votes of `i` before the deviation
  have hcount : locCount a i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      exact halone k hki (hk.trans hi)
    · rintro rfl
      rfl
  have hhi : locHi S x = 1 := locHi_eq_one fun r hr hxr => (hxS r hr).not_gt hxr
  have hlo : locLo S x = (y + x) / 2 :=
    locLo_eq_mid hyS hyx' (fun r hr hrx => hymax r hr hrx.ne) (by linarith [x.2.1])
  have hvi : locVotes hF a i = 1 - F ((y + x) / 2) := by
    rw [locVotes_of_eq_some hF hi, ← hS, hhi, hlo, hcount, hF.map_one]
    simp
  -- the deviation
  obtain ⟨x', hx'⟩ : ∃ x' : Set.Icc (0 : ℝ) 1, (x' : ℝ) = (y + x) / 2 :=
    ⟨⟨(y + x) / 2, by constructor <;> linarith [x.2.2]⟩, rfl⟩
  have hyx'' : y < (x' : ℝ) := by rw [hx']; linarith
  have hx'x : (x' : ℝ) < x := by rw [hx']; linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' = update a i (some x') := ⟨_, rfl⟩
  have hai' : a' i = some x' := by rw [ha', update_self]
  have hak' : ∀ k, k ≠ i → a' k = a k := fun k hk => by rw [ha', update_of_ne hk]
  obtain ⟨S', hS'⟩ : ∃ S', S' = locPos a' := ⟨_, rfl⟩
  have hmem' : ∀ r, r ∈ S' ↔ r = x' ∨ (r ∈ S ∧ r ≠ x) := by
    intro r
    rw [hS', hS]
    constructor
    · intro hr
      obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
      by_cases hki : k = i
      · rw [hki, hai'] at hk
        left
        rw [Option.some.inj hk]
      · rw [hak' k hki] at hk
        refine Or.inr ⟨mem_locPos_of hk, fun h => halone k hki ?_⟩
        rw [hk, Subtype.ext h]
    · rintro (rfl | ⟨hr, hrx⟩)
      · exact mem_locPos_of hai'
      · obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
        have hki : k ≠ i := by
          rintro rfl
          rw [hi] at hk
          exact hrx (by rw [← Option.some.inj hk])
        exact mem_locPos_of ((hak' k hki).trans hk)
  have hS'le : ∀ r ∈ S', r ≠ x' → r ≤ y := fun r hr hrx' => by
    rcases (hmem' r).1 hr with h | ⟨h1, h2⟩
    · exact absurd h hrx'
    · exact hymax r h1 h2
  have hyS' : y ∈ S' := (hmem' y).2 (Or.inr ⟨hyS, hyx⟩)
  have hx'S' : (x' : ℝ) ∈ S' := (hmem' x').2 (Or.inl rfl)
  -- the votes of `i` after the deviation
  have hcount' : locCount a' i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      rw [hak' k hki, hai'] at hk
      have hx'S : (x' : ℝ) ∈ S := hS ▸ mem_locPos_of hk
      have := hymax _ hx'S (ne_of_lt hx'x)
      linarith
    · rintro rfl
      rfl
  have hhi' : locHi S' x' = 1 := by
    refine locHi_eq_one fun r hr hx'r => ?_
    by_cases h : r = x'
    · rw [h] at hx'r
      exact lt_irrefl _ hx'r
    · linarith [hS'le r hr h]
  have hlo' : locLo S' x' = (y + x') / 2 :=
    locLo_eq_mid hyS' hyx'' (fun r hr hrx => hS'le r hr hrx.ne) (by linarith)
  have hvi' : locVotes hF a' i = 1 - F ((y + x') / 2) := by
    rw [locVotes_of_eq_some hF hai', ← hS', hhi', hlo', hcount', hF.map_one]
    simp
  have hFlt : F ((y + x') / 2) < F ((y + x) / 2) :=
    hF.strictMonoOn ⟨by linarith, by linarith [x.2.2]⟩ ⟨by linarith, by linarith [x.2.2]⟩
      (by linarith)
  -- every other candidate gets fewer votes than `i` after the deviation
  have hothers : ∀ k, k ≠ i → a' k ≠ none → locVotes hF a' k < locVotes hF a' i := by
    intro k hki hk
    rw [hak' k hki] at hk
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hk
    have huS : (u : ℝ) ∈ S := hS ▸ mem_locPos_of hu
    have hux : (u : ℝ) ≠ x := fun h => halone k hki (by rw [hu, Subtype.ext h])
    have huy : (u : ℝ) ≤ y := hymax _ huS hux
    have hcountk : locCount a' k = locCount a k := by
      unfold locCount
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hak' k hki]
      by_cases hli : l = i
      · rw [hli, hai', hi, hu]
        constructor
        · intro h
          have := congrArg Subtype.val (Option.some.inj h)
          linarith
        · intro h
          exact absurd (congrArg Subtype.val (Option.some.inj h)).symm hux
      · rw [hak' l hli]
    have hlok : locLo S' u = locLo S u := by
      refine le_antisymm (locLo_le_locLo_of_subset fun r hr hru => ?_)
        (locLo_le_locLo_of_subset fun r hr hru => (hmem' r).2 (Or.inr ⟨hr, ?_⟩))
      · rcases (hmem' r).1 hr with h | h
        · linarith
        · exact h.1
      · intro h
        linarith
    have hvk : locVotes hF a k = 1 - F ((y + x) / 2) := (htie k (hsome k u hu)).trans hvi
    have hvkS : locVotes hF a k = (F (locHi S u) - F (locLo S u)) / locCount a k := by
      rw [locVotes_of_eq_some hF hu, hS]
    have hvk' : locVotes hF a' k = (F (locHi S' u) - F (locLo S u)) / locCount a k := by
      rw [locVotes_of_eq_some hF ((hak' k hki).trans hu), ← hS', hlok, hcountk]
    have hc : (0 : ℝ) < locCount a k := Nat.cast_pos.2 (locCount_pos a k)
    rw [hvi']
    rcases huy.lt_or_eq with huy | huy
    · -- a candidate to the left of `y`: nothing changes for him
      have hhik : locHi S' u = locHi S u := by
        refine le_antisymm (locHi_le_locHi_of_near hyS' huy fun r hr _ hry =>
            (hmem' r).2 (Or.inr ⟨hr, ?_⟩))
          (locHi_le_locHi_of_near hyS huy fun r hr _ hry => ?_)
        · intro h
          linarith
        · rcases (hmem' r).1 hr with h | h
          · linarith
          · exact h.1
      rw [hvk', hhik, ← hvkS, hvk]
      linarith
    · -- a candidate at `y`: his region shrinks
      have hhiS : locHi S u = (y + x) / 2 := by
        rw [huy]
        refine locHi_eq_mid (by rw [hS]; exact mem_locPos_of hi) hyx' (fun r hr hyr => ?_)
          (by linarith [x.2.2])
        by_contra hrx
        exact absurd (hymax r hr (fun h => hrx h.ge)) (not_le.2 hyr)
      have hhiS' : locHi S' u = (y + x') / 2 := by
        rw [huy]
        refine locHi_eq_mid hx'S' hyx'' (fun r hr hyr => ?_) (by linarith [x.2.2])
        by_contra hrx
        exact absurd (hS'le r hr (fun h => hrx h.ge)) (not_le.2 hyr)
      have hlt : locVotes hF a' k < locVotes hF a k := by
        rw [hvk', hvkS, hhiS, hhiS']
        exact div_lt_div_of_pos_right (by linarith) hc
      linarith
  have h3 : locRank hF a' i = 3 := locRank_eq_three hF (by rw [hai']; simp) hothers
  have h2 : locRank hF a i ≤ 2 :=
    locRank_le_two hF (hsome i x hi) hj0i (hsome j0 y0 hj0) (htie j0 (hsome j0 y0 hj0)).ge
  have hd := (locationGame_isNash_iff hF a).1 hN i (some x')
  rw [← ha', h3] at hd
  linarith

/-- With at most three people, a Nash equilibrium cannot have two distinct positions: one of
the two extreme positions is taken by a single candidate, who can move inwards and win. -/
theorem not_isNash_of_two_positions (hF : IsCitizenCDF F) (hcard : Fintype.card ι ≤ 3)
    {a : ι → LocAction} {j k : ι} {w w' : Set.Icc (0 : ℝ) 1} (hj : a j = some w)
    (hk : a k = some w') (hww : w ≠ w') : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  have hne : (locPos a).Nonempty := ⟨_, mem_locPos_of hj⟩
  obtain ⟨ix, x, hix, hx⟩ := mem_locPos.1 (Finset.min'_mem _ hne)
  obtain ⟨iz, z, hiz, hz⟩ := mem_locPos.1 (Finset.max'_mem _ hne)
  have hmin : ∀ l (u : Set.Icc (0 : ℝ) 1), a l = some u → (x : ℝ) ≤ u := fun l u hu => by
    rw [hx]
    exact Finset.min'_le _ _ (mem_locPos_of hu)
  have hmax : ∀ l (u : Set.Icc (0 : ℝ) 1), a l = some u → (u : ℝ) ≤ z := fun l u hu => by
    rw [hz]
    exact Finset.le_max' _ _ (mem_locPos_of hu)
  have hxz : (x : ℝ) < z := by
    rcases lt_or_gt_of_ne (fun h => hww (Subtype.ext h) : (w : ℝ) ≠ w') with h | h
    · exact (hmin j w hj).trans_lt (h.trans_le (hmax k w' hk))
    · exact (hmin k w' hk).trans_lt (h.trans_le (hmax j w hj))
  have hxz' : x ≠ z := fun h => hxz.ne (congrArg Subtype.val h)
  -- the numbers of candidates at `x` and at `z` add up to at most three
  have hsum : locCount a ix + locCount a iz ≤ 3 := by
    rw [locCount, locCount, ← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_univ _).trans hcard
    · refine Finset.disjoint_left.2 fun l hl hl' => ?_
      rw [Finset.mem_filter, hix] at hl
      rw [Finset.mem_filter, hiz] at hl'
      exact hxz' (Option.some.inj (hl.2.symm.trans hl'.2))
  have halone : ∀ i₀ (v : Set.Icc (0 : ℝ) 1), a i₀ = some v → locCount a i₀ = 1 →
      ∀ l, l ≠ i₀ → a l ≠ some v := by
    intro i₀ v hv h1 l hl hlv
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
    have h1' : l ∈ Finset.univ.filter fun m => a m = a i₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlv.trans hv.symm⟩
    have h2' : i₀ ∈ Finset.univ.filter fun m => a m = a i₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    rw [hb, Finset.mem_singleton] at h1' h2'
    exact hl (h1'.trans h2'.symm)
  have hpx := locCount_pos a ix
  have hpz := locCount_pos a iz
  by_cases h1 : locCount a ix = 1
  · exact not_isNash_leftmost hF hN hix hmin (halone ix x hix h1) hiz hxz'.symm
  · exact not_isNash_rightmost hF hN hiz hmax (halone iz z hiz (by omega)) hix hxz'

/-! ### Example 18.6 and Exercise 19.1 -/

/-- **Example 18.6** (O&R, pp. 18-19). A candidate `i` at `p` receives the mass of the citizens
whose favourite positions are closer to `p` than to any other position taken, shared equally
among the `k` candidates at `p`; this mass is `F (locHi) - F (locLo)`, the region lying between
the midpoints with the neighbouring positions (up to the null set of its end points). -/
theorem example_18_6 (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    {p : Set.Icc (0 : ℝ) 1} (h : a i = some p) :
    locVotes hF a i = (citizenMeasure hF (locRegion (locPos a) p)).toReal / locCount a i ∧
      locVotes hF a i =
        (F (locHi (locPos a) p) - F (locLo (locPos a) p)) / locCount a i ∧
      Set.Ioo (locLo (locPos a) p) (locHi (locPos a) p) ⊆ locRegion (locPos a) p ∧
      locRegion (locPos a) p ⊆ Set.Icc (locLo (locPos a) p) (locHi (locPos a) p) ∧
      ∀ j, a j = some p → locVotes hF a j = locVotes hF a i := by
  refine ⟨?_, locVotes_of_eq_some hF h, Ioo_subset_locRegion, locRegion_subset_Icc,
    fun j hj => locVotes_congr hF (hj.trans h.symm)⟩
  rw [locVotes, h, Option.elim_some]

/-- The median of the distribution of favourite positions exists. -/
theorem exists_citizenMedian (hF : IsCitizenCDF F) : ∃ m : Set.Icc (0 : ℝ) 1, F m = 1 / 2 := by
  obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc zero_le_one hF.continuous.continuousOn
    (⟨by rw [hF.map_zero]; norm_num, by rw [hF.map_one]; norm_num⟩ :
      (1 / 2 : ℝ) ∈ Set.Icc (F 0) (F 1))
  exact ⟨⟨c, hc⟩, hFc⟩

/-- The median of the distribution of favourite positions is unique. -/
theorem citizenMedian_unique (hF : IsCitizenCDF F) {m m' : Set.Icc (0 : ℝ) 1}
    (hm : F m = 1 / 2) (hm' : F m' = 1 / 2) : m = m' :=
  Subtype.ext (hF.strictMonoOn.injOn m.2 m'.2 (hm.trans hm'.symm))

/-- **Exercise 19.1** (O&R, p. 19), `n = 2`. Both people entering at the median `m` is a Nash
equilibrium, and it is the only one. -/
theorem exercise_19_1_2 (hF : IsCitizenCDF F) {m : Set.Icc (0 : ℝ) 1} (hm : F m = 1 / 2)
    (a : Fin 2 → LocAction) :
    (locationGame (Fin 2) hF).IsNashEquilibrium a ↔ a = fun _ => some m := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  constructor
  · intro hN
    by_cases h0 : ∀ j, a j = none
    · exact absurd hN (not_isNash_of_forall_none hF h0)
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hk
    by_cases hc : ∀ j, a j = none ∨ a j = some p
    · by_cases ho : ∃ i, a i = none
      · obtain ⟨i, hi⟩ := ho
        exact absurd hN (not_isNash_of_common hF hc hi hp)
      push Not at ho
      have ha : ∀ j, a j = some p := fun j => (hc j).resolve_left (ho j)
      rcases lt_trichotomy (F p) (1 / 2) with h | h | h
      · refine absurd hN (not_isNash_allAt_of_gt hF ha (by rw [hcard]) ?_)
        rw [hcard]
        push_cast
        linarith
      · have hpm : p = m := citizenMedian_unique hF h hm
        funext j
        rw [ha j, hpm]
      · refine absurd hN (not_isNash_allAt_of_lt hF ha (by rw [hcard]) ?_)
        rw [hcard]
        push_cast
        linarith
    · push Not at hc
      obtain ⟨j, hj1, hj2⟩ := hc
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hj1
      exact absurd hN
        (not_isNash_of_two_positions hF (by rw [hcard]; norm_num) hw hp
          fun h => hj2 (by rw [hw, h]))
  · rintro rfl
    rw [locationGame_isNash_iff]
    intro i x
    obtain ⟨k, hk⟩ := exists_ne i
    have hall : ∀ j : Fin 2, (fun _ => some m : Fin 2 → LocAction) j = some m := fun _ => rfl
    have h2 : locRank hF (fun _ => some m) i = 2 :=
      locRank_eq_two hF ⟨by simp, fun j _ => (locVotes_congr hF rfl).le⟩ hk (by simp)
        (locVotes_congr hF rfl).le
    rw [h2]
    have hone : (((Fintype.card (Fin 2) - 1 : ℕ) : ℕ) : ℝ) = 1 := by rw [hcard]; norm_num
    rcases x with _ | q
    · rw [locRank_of_eq_none hF (update_self _ _ _)]
      norm_num
    by_cases hqm : q = m
    · rw [hqm, update_eq_self_iff.2 rfl, h2]
    have hqm' : (q : ℝ) ≠ m := fun h => hqm (Subtype.ext h)
    have hk' : update (fun _ => some m) i (some q) k ≠ none := by
      rw [update_of_ne hk]
      exact Option.some_ne_none m
    rcases lt_or_gt_of_ne hqm' with h | h
    · obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_left hF hall h hk
      have hlt : F ((q + m) / 2) < 1 / 2 := by
        rw [← hm]
        exact hF.strictMonoOn ⟨by linarith [q.2.1, m.2.1], by linarith [q.2.2, m.2.2]⟩ m.2
          (by linarith)
      rw [locRank_eq_zero hF (by simp) hk' (by rw [hvi, hvj k hk, hone]; linarith)]
      norm_num
    · obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_right hF hall h hk
      have hlt : 1 / 2 < F ((m + q) / 2) := by
        rw [← hm]
        exact hF.strictMonoOn m.2 ⟨by linarith [q.2.1, m.2.1], by linarith [q.2.2, m.2.2]⟩
          (by linarith)
      rw [locRank_eq_zero hF (by simp) hk' (by rw [hvi, hvj k hk, hone]; linarith)]
      norm_num

/-- **Exercise 19.1** (O&R, p. 19), `n = 2`, as a set: the set of Nash equilibria is
`{(m, m)}`, where `m` is the median of the distribution of favourite positions. -/
theorem exercise_19_1_2_set (hF : IsCitizenCDF F) {m : Set.Icc (0 : ℝ) 1} (hm : F m = 1 / 2) :
    {a | (locationGame (Fin 2) hF).IsNashEquilibrium a} = {fun _ => some m} :=
  Set.ext fun a => exercise_19_1_2 hF hm a

/-- **Exercise 19.1** (O&R, p. 19), `n = 3`. The location game with three people has no Nash
equilibrium. -/
theorem exercise_19_1_3 (hF : IsCitizenCDF F) (a : Fin 3 → LocAction) :
    ¬(locationGame (Fin 3) hF).IsNashEquilibrium a := by
  intro hN
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  by_cases h0 : ∀ j, a j = none
  · exact not_isNash_of_forall_none hF h0 hN
  push Not at h0
  obtain ⟨k, hk⟩ := h0
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hk
  by_cases hc : ∀ j, a j = none ∨ a j = some p
  · by_cases ho : ∃ i, a i = none
    · obtain ⟨i, hi⟩ := ho
      exact not_isNash_of_common hF hc hi hp hN
    push Not at ho
    have ha : ∀ j, a j = some p := fun j => (hc j).resolve_left (ho j)
    by_cases h : 1 < (3 : ℝ) * F p
    · refine not_isNash_allAt_of_lt hF ha (by rw [hcard]; norm_num) ?_ hN
      rw [hcard]
      exact_mod_cast h
    · refine not_isNash_allAt_of_gt hF ha (by rw [hcard]; norm_num) ?_ hN
      rw [hcard]
      push_cast
      linarith
  · push Not at hc
    obtain ⟨j, hj1, hj2⟩ := hc
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hj1
    exact not_isNash_of_two_positions hF (by rw [hcard]) hw hp (fun h => hj2 (by rw [hw, h])) hN

/-- **Exercise 19.1** (O&R, p. 19), `n = 3`, as a set: the set of Nash equilibria is empty. -/
theorem exercise_19_1_3_set (hF : IsCitizenCDF F) :
    {a | (locationGame (Fin 3) hF).IsNashEquilibrium a} = ∅ :=
  Set.eq_empty_of_forall_notMem fun a => exercise_19_1_3 hF a

/-- **Exercise 19.1** (O&R, p. 19), with the uniform distribution: for `n = 2` the unique Nash
equilibrium has both people entering at `1/2`, and for `n = 3` there is none. -/
theorem exercise_19_1_uniform :
    (∀ a : Fin 2 → LocAction, (locationGame (Fin 2) isCitizenCDF_uniform).IsNashEquilibrium a ↔
      a = fun _ => some ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ∀ a : Fin 3 → LocAction, ¬(locationGame (Fin 3) isCitizenCDF_uniform).IsNashEquilibrium a :=
  ⟨exercise_19_1_2 isCitizenCDF_uniform (by norm_num), exercise_19_1_3 isCitizenCDF_uniform⟩

end OR.StrategicGames
