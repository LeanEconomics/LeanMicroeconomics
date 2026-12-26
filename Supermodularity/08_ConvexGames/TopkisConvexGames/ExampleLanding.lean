/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Finset.Sort
import TopkisConvexGames.CoreExtremePoints
import TopkisConvexGames.ExampleTools

/-!
# Example: the aircraft landing fee game

Topkis, *Supermodularity and Complementarity*, Section 5.3.3 (pp. 241-243). Flight `i` requires a
runway that costs `c i`, and a runway for a set `S` of flights costs `g S = max (c i : i ∈ S)`
(`runwayCost`, with the value `0` for the empty set).

* `claim_5_3_runway_submodular`, `claim_5_3_landing_convex`, `claim_5_3_netProfit_convex`: the cost
  `g` is submodular, and the games `-g` and `S ↦ ∑ i ∈ S, r i - g S` are convex.
* `claim_5_3_landing_core`, `claim_5_3_landing_extremePoints`: the fees that satisfy the two
  constraints of the airport administration, and their extreme points.
* `IsRunwayLevels c m h`: `h 1 < … < h m` are the distinct costs and `h 0 = 0`. `flightClass` is
  the book's `N_k`, `flightsFrom` is `N_k ∪ … ∪ N_m`, and `levelCost` is `g_k`.
* `claim_5_3_landing_shapley`: the formula of Littlechild and Owen for the Shapley value.

The book assumes `c i > 0` only for the Shapley value. With `g ∅ = 0`, which it introduces there,
the game `-g` is convex exactly when no cost is negative, if there are two or more flights
(`claim_5_3_landing_convex_iff`).
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*}

/-! ### The cost of a runway -/

/-- The cost of a runway for the flights in `S` (Topkis, p. 241): `max (c i : i ∈ S)`, and `0` for
the empty set. -/
noncomputable def runwayCost (c : ι → ℝ) (S : Finset ι) : ℝ :=
  if h : S.Nonempty then S.sup' h c else 0

/-- No runway is needed for no flights. -/
theorem runwayCost_empty (c : ι → ℝ) : runwayCost c ∅ = 0 := by
  simp [runwayCost]

/-- The runway accommodates each flight of the set. -/
theorem le_runwayCost (c : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) : c i ≤ runwayCost c S := by
  rw [runwayCost, dite_eq_left ⟨i, hi⟩]
  exact Finset.le_sup' c hi

/-- The runway is the one required by some flight of the set. -/
theorem exists_runwayCost (c : ι → ℝ) {S : Finset ι} (h : S.Nonempty) :
    ∃ i ∈ S, runwayCost c S = c i := by
  rw [runwayCost, dite_eq_left h]
  exact Finset.exists_mem_eq_sup' h c

/-- The cost of a runway in terms of the minimum in Example 2.6.2(f). -/
theorem neg_runwayCost (c : ι → ℝ) (S : Finset ι) :
    -runwayCost c S = minOver (fun i => -c i) 0 S := by
  by_cases h : S.Nonempty
  · rw [runwayCost, minOver, dite_eq_left h, dite_eq_left h]
    refine le_antisymm (Finset.le_inf' h _ fun i hi => neg_le_neg (Finset.le_sup' c hi)) ?_
    rw [le_neg]
    exact Finset.sup'_le h c fun i hi => le_neg.1 (Finset.inf'_le _ hi)
  · simp [runwayCost, minOver, h]

/-- **Topkis, p. 241**: the cost of a runway is submodular, by Example 2.6.2(f). -/
theorem claim_5_3_runway_submodular [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    SubmodularOn (runwayCost c) Set.univ := by
  have h := example_2_6_2_f_sets (fun i => -c i) (c := 0) fun i => neg_nonpos.2 (hc i)
  rwa [← funext (neg_runwayCost c)] at h

/-- **Topkis, pp. 241-242**: the game `-g` is a convex game. -/
theorem claim_5_3_landing_convex [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsConvexGame fun S => -runwayCost c S :=
  ⟨by simp [runwayCost_empty], claim_5_3_runway_submodular hc⟩

/-- With two or more flights the game `-g` is convex only if no cost is negative. -/
theorem claim_5_3_landing_convex_iff [DecidableEq ι] [Nontrivial ι] (c : ι → ℝ) :
    IsConvexGame (fun S => -runwayCost c S) ↔ ∀ i, 0 ≤ c i := by
  refine ⟨fun h i => ?_, claim_5_3_landing_convex⟩
  have h1 := h.supermodular
  rw [funext (neg_runwayCost c), example_2_6_2_f_sets_iff] at h1
  exact neg_nonpos.1 (h1 i)

/-- The net profit from a runway for the flights in `S` (Topkis, p. 241), when flight `i` has the
operating profit `r i`. -/
noncomputable def netProfitGame (r c : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, r i - runwayCost c S

/-- The net profit from constructing and using a runway is a convex game. -/
theorem claim_5_3_netProfit_convex [DecidableEq ι] {c : ι → ℝ} (r : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    IsConvexGame (netProfitGame r c) := by
  refine ⟨by simp [netProfitGame, runwayCost_empty], fun S _ T _ => ?_⟩
  change netProfitGame r c S + netProfitGame r c T ≤
    netProfitGame r c (S ∪ T) + netProfitGame r c (S ∩ T)
  have h2 := convexGame_union_inter (claim_5_3_landing_convex hc) S T
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := r)
  simp only [netProfitGame]
  linarith

/-! ### The landing fees and the core -/

/-- The constraints of the airport administration on the landing fees `z` (Topkis, p. 242): the fees
pay for the runway for all flights, and no set of flights pays more than the cost of a runway of its
own. -/
structure IsLandingFee [Fintype ι] (c z : ι → ℝ) : Prop where
  total : ∑ i, z i = runwayCost c Finset.univ
  separate : ∀ S : Finset ι, ∑ i ∈ S, z i ≤ runwayCost c S

/-- **Topkis, p. 242**: the fees `z` satisfy the constraints if and only if `-z` is in the core of
the game `-g`. -/
theorem claim_5_3_landing_core [Fintype ι] (c z : ι → ℝ) :
    IsLandingFee c z ↔ (fun i => -z i) ∈ core fun S => -runwayCost c S := by
  rw [mem_core]
  simp only [Finset.sum_neg_distrib, neg_inj, neg_le_neg_iff]
  exact ⟨fun h => ⟨h.total, h.separate⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The payoffs in the core of the net profit game are the operating profits less landing fees that
satisfy the constraints. -/
theorem claim_5_3_netProfit_core [Fintype ι] (r c z : ι → ℝ) :
    IsLandingFee c z ↔ (fun i => r i - z i) ∈ core (netProfitGame r c) := by
  rw [mem_core]
  simp only [netProfitGame, Finset.sum_sub_distrib, sub_right_inj, sub_le_sub_iff_left]
  exact ⟨fun h => ⟨h.total, h.separate⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Topkis, p. 242**: the fees `z` correspond to an extreme point of the core of the game `-g` if
and only if, for some permutation of the flights, each flight pays the additional cost of a runway
that also accommodates this flight, given the flights before it. -/
theorem claim_5_3_landing_extremePoints [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (z : ι → ℝ) : (fun i => -z i) ∈ (core fun S => -runwayCost c S).extremePoints ℝ ↔
      ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ j : Fin (Fintype.card ι),
        z (π j) = runwayCost c (ahead π (j + 1)) - runwayCost c (ahead π j) := by
  classical
  rw [theorem_5_2_4_a (claim_5_3_landing_convex hc)]
  refine exists_congr fun π => ⟨fun h j => ?_, fun h => funext fun i => ?_⟩
  · have h1 := congrFun h (π j)
    simp only [greedy_apply] at h1
    linarith
  · have h1 := h (π.symm i)
    rw [Equiv.apply_symm_apply] at h1
    simp only [h1, greedy]
    ring

/-- **Topkis, p. 242**: the fee that corresponds to the Shapley value is the average, over all `n!`
permutations of the flights, of the additional cost of a runway that also accommodates the
flight. -/
theorem claim_5_3_landing_average [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (i : ι) :
    -shapley (fun S => -runwayCost c S) i = 1 / ((Fintype.card ι).factorial : ℝ) *
      ∑ π : Fin (Fintype.card ι) ≃ ι,
        (runwayCost c (ahead π (π.symm i + 1)) - runwayCost c (ahead π (π.symm i))) := by
  rw [shapley_neg_game, neg_neg, claim_5_1_shapley_average]
  rfl

/-- The fees that correspond to the Shapley value satisfy the constraints. -/
theorem claim_5_3_landing_shapley_fee [Fintype ι] [DecidableEq ι] {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) : IsLandingFee c fun i => -shapley (fun S => -runwayCost c S) i := by
  rw [claim_5_3_landing_core]
  simpa using theorem_5_2_1_c (claim_5_3_landing_convex hc)

/-! ### The distinct costs -/

/-- The numbers `h 1 < … < h m` are the distinct values among the costs `c i`, and `h 0 = 0`
(Topkis, p. 242). -/
structure IsRunwayLevels (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) : Prop where
  zero : h 0 = 0
  step : ∀ k < m, h k < h (k + 1)
  attained : ∀ k ∈ Finset.Icc 1 m, ∃ i, c i = h k
  complete : ∀ i, ∃ k ∈ Finset.Icc 1 m, h k = c i

/-- The levels are strictly increasing. -/
theorem IsRunwayLevels.lt {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ} (hL : IsRunwayLevels c m h) {k l : ℕ}
    (hkl : k < l) (hl : l ≤ m) : h k < h l := by
  induction l, hkl using Nat.le_induction with
  | base => exact hL.step k hl
  | succ l hkl ih => exact (ih (by omega)).trans (hL.step l hl)

/-- The order of the levels is the order of their numbers. -/
theorem IsRunwayLevels.le_iff {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ} (hL : IsRunwayLevels c m h)
    {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m) : h k ≤ h l ↔ k ≤ l := by
  constructor
  · intro h1
    by_contra h2
    exact absurd h1 (not_le.2 (hL.lt (not_le.1 h2) hk))
  · intro h1
    rcases h1.eq_or_lt with rfl | h2
    · exact le_rfl
    · exact (hL.lt h2 hl).le

/-- With levels as in the book, all costs are positive. -/
theorem IsRunwayLevels.pos {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ} (hL : IsRunwayLevels c m h) (i : ι) :
    0 < c i := by
  obtain ⟨k, hk, hki⟩ := hL.complete i
  rw [Finset.mem_Icc] at hk
  rw [← hki, ← hL.zero]
  exact hL.lt (by omega) hk.2

/-- **Topkis, p. 242**: positive costs have such levels. -/
theorem claim_5_3_runwayLevels_exist [Finite ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ (m : ℕ) (h : ℕ → ℝ), IsRunwayLevels c m h := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset ℝ := Finset.univ.image c
  let e := s.orderEmbOfFin rfl
  have hmem : ∀ a, e a ∈ s := fun a => s.orderEmbOfFin_mem rfl a
  have hval : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ s.card),
      (if hk : 1 ≤ k ∧ k ≤ s.card then e ⟨k - 1, by omega⟩ else 0) = e ⟨k - 1, by omega⟩ :=
    fun k hk => dite_eq_left hk
  refine ⟨s.card, fun k => if hk : 1 ≤ k ∧ k ≤ s.card then e ⟨k - 1, by omega⟩ else 0,
    by simp, fun k hk => ?_, fun k hk => ?_, fun i => ?_⟩
  · rw [hval (k + 1) ⟨by omega, hk⟩]
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (hmem ⟨0 + 1 - 1, by omega⟩)
      rw [← hi]
      simpa using hc i
    · rw [hval k ⟨by omega, hk.le⟩]
      refine e.strictMono ?_
      rw [Fin.lt_def]
      simp only
      omega
  · rw [Finset.mem_Icc] at hk
    rw [hval k hk]
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (hmem ⟨k - 1, by omega⟩)
    exact ⟨i, hi⟩
  · have h1 : c i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_univ i))
    obtain ⟨a, ha⟩ := h1
    have ha2 := a.2
    refine ⟨a + 1, Finset.mem_Icc.2 ⟨by omega, ha2⟩, ?_⟩
    rw [hval (a + 1) ⟨by omega, ha2⟩, ← ha]
    rfl

variable [Fintype ι]

/-- The flights `N_k` with the cost `h k` (Topkis, p. 242). -/
noncomputable def flightClass (c : ι → ℝ) (h : ℕ → ℝ) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun i => c i = h k

/-- The sets `N_1, …, N_m` are a partition of the flights (Topkis, p. 242). -/
theorem claim_5_3_flightClass_partition [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) :
    (Finset.Icc 1 m).biUnion (flightClass c h) = Finset.univ ∧
      (∀ k ∈ Finset.Icc 1 m, (flightClass c h k).Nonempty) ∧
        ∀ k ∈ Finset.Icc 1 m, ∀ l ∈ Finset.Icc 1 m, k ≠ l →
          Disjoint (flightClass c h k) (flightClass c h l) := by
  refine ⟨Finset.eq_univ_iff_forall.2 fun i => ?_, fun k hk => ?_, fun k hk l hl hkl => ?_⟩
  · obtain ⟨k, hk, hki⟩ := hL.complete i
    exact Finset.mem_biUnion.2 ⟨k, hk, by simp [flightClass, hki]⟩
  · obtain ⟨i, hi⟩ := hL.attained k hk
    exact ⟨i, by simp [flightClass, hi]⟩
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [flightClass, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [Finset.mem_Icc] at hk hl
    have h1 : h k = h l := hi.symm.trans hi'
    exact hkl (le_antisymm ((hL.le_iff hk.2 hl.2).1 h1.le) ((hL.le_iff hl.2 hk.2).1 h1.ge))

/-- The flights `N_k ∪ … ∪ N_m` (Topkis, p. 242). -/
noncomputable def flightsFrom [DecidableEq ι] (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) (k : ℕ) :
    Finset ι :=
  (Finset.Icc k m).biUnion (flightClass c h)

/-- The flights `N_k ∪ … ∪ N_m` are those that require a runway of cost at least `h k`. -/
theorem mem_flightsFrom [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) {k : ℕ} (hk : k ≤ m) {i : ι} :
    i ∈ flightsFrom c m h k ↔ h k ≤ c i := by
  simp only [flightsFrom, Finset.mem_biUnion, flightClass, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨l, hl, hi⟩
    rw [hi]
    exact (hL.le_iff hk hl.2).2 hl.1
  · intro hi
    obtain ⟨l, hl, hli⟩ := hL.complete i
    rw [Finset.mem_Icc] at hl
    rw [← hli, hL.le_iff hk hl.2] at hi
    exact ⟨l, ⟨hi, hl.2⟩, hli.symm⟩

/-- The cost `g_k` of the step from the runway `h (k - 1)` to the runway `h k` (Topkis, p. 242),
which arises when some flight of the set needs it. -/
noncomputable def levelCost [DecidableEq ι] (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) (k : ℕ)
    (S : Finset ι) : ℝ :=
  if (S ∩ flightsFrom c m h k).Nonempty then h k - h (k - 1) else 0

/-- The steps up to the level `n` add up to `h n - h 0`. -/
theorem sum_level_steps (h : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (h k - h (k - 1)) = h n - h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- The levels up to `l` among all levels. -/
theorem filter_levels {l m : ℕ} (hl : l ≤ m) :
    (Finset.Icc 1 m).filter (fun k => k ≤ l) = Finset.Icc 1 l := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- **Topkis, p. 243**: the cost of a runway is the sum of the costs of the steps,
`g S = ∑ k, g_k S`. -/
theorem claim_5_3_runway_sum_levels [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) (S : Finset ι) :
    runwayCost c S = ∑ k ∈ Finset.Icc 1 m, levelCost c m h k S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [runwayCost_empty, levelCost]
  · obtain ⟨i, hi, hmax⟩ := exists_runwayCost c hS
    obtain ⟨l, hl, hli⟩ := hL.complete i
    rw [Finset.mem_Icc] at hl
    have h1 : ∀ k ∈ Finset.Icc 1 m,
        levelCost c m h k S = if k ≤ l then h k - h (k - 1) else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [levelCost]
      refine if_congr ⟨?_, fun hkl => ⟨i, ?_⟩⟩ rfl rfl
      · rintro ⟨j, hj⟩
        rw [Finset.mem_inter, mem_flightsFrom hL hk.2] at hj
        rw [← hL.le_iff hk.2 hl.2, hli, ← hmax]
        exact hj.2.trans (le_runwayCost c hj.1)
      · rw [Finset.mem_inter, mem_flightsFrom hL hk.2, ← hli]
        exact ⟨hi, (hL.le_iff hk.2 hl.2).2 hkl⟩
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, filter_levels hl.2, sum_level_steps,
      hL.zero, sub_zero, hmax, hli]

/-- **Topkis, p. 242**: the games `-g_k` are convex. -/
theorem claim_5_3_level_convex [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) {k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    IsConvexGame fun S => -levelCost c m h k S := by
  rw [Finset.mem_Icc] at hk
  have hd : 0 ≤ h k - h (k - 1) := sub_nonneg.2 (hL.lt (by omega) hk.2).le
  refine ⟨by simp [levelCost], fun S _ T _ => ?_⟩
  change -levelCost c m h k S + -levelCost c m h k T ≤
    -levelCost c m h k (S ∪ T) + -levelCost c m h k (S ∩ T)
  have h1 : ((S ∪ T) ∩ flightsFrom c m h k).Nonempty ↔
      (S ∩ flightsFrom c m h k).Nonempty ∨ (T ∩ flightsFrom c m h k).Nonempty := by
    rw [Finset.union_inter_distrib_right, Finset.union_nonempty]
  have h2 : ((S ∩ T) ∩ flightsFrom c m h k).Nonempty →
      (S ∩ flightsFrom c m h k).Nonempty ∧ (T ∩ flightsFrom c m h k).Nonempty := fun h3 =>
    ⟨h3.mono (Finset.inter_subset_inter_right Finset.inter_subset_left),
      h3.mono (Finset.inter_subset_inter_right Finset.inter_subset_right)⟩
  simp only [levelCost, h1]
  by_cases a : (S ∩ flightsFrom c m h k).Nonempty <;>
    by_cases b : (T ∩ flightsFrom c m h k).Nonempty <;>
    by_cases d : ((S ∩ T) ∩ flightsFrom c m h k).Nonempty <;>
    simp only [a, b, d, or_true, or_false, ↓reduceIte] <;>
    first | linarith | exact absurd (h2 d) (by simp [a, b])

/-- **Topkis, pp. 242-243**: in the game `-g_k` the fee of the Shapley value is `0` for the flights
in `N_1 ∪ … ∪ N_(k-1)`, and it divides `h k - h (k - 1)` equally among the flights in
`N_k ∪ … ∪ N_m`. -/
theorem claim_5_3_level_shapley [DecidableEq ι] (c : ι → ℝ) (m : ℕ) (h : ℕ → ℝ) (k : ℕ)
    (i : ι) : -shapley (fun S => -levelCost c m h k S) i =
      if i ∈ flightsFrom c m h k then (h k - h (k - 1)) / (flightsFrom c m h k).card else 0 := by
  rw [shapley_neg_game, neg_neg]
  exact shapley_meeting (flightsFrom c m h k) (h k - h (k - 1)) i

/-- **Topkis, p. 243** (Littlechild and Owen): if `c i = h k'`, then the landing fee of flight `i`
that corresponds to the Shapley value is `∑ k ≤ k', (h k - h (k - 1)) / |N_k ∪ … ∪ N_m|`. So each
step of the runway cost is divided equally among the flights that need the step. -/
theorem claim_5_3_landing_shapley [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) {i : ι} {k' : ℕ} (hk' : k' ∈ Finset.Icc 1 m) (hi : h k' = c i) :
    -shapley (fun S => -runwayCost c S) i =
      ∑ k ∈ Finset.Icc 1 k', (h k - h (k - 1)) / (flightsFrom c m h k).card := by
  rw [Finset.mem_Icc] at hk'
  rw [shapley_neg_game, neg_neg, funext (claim_5_3_runway_sum_levels hL), shapley_sum_games,
    ← filter_levels hk'.2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have h1 := claim_5_3_level_shapley c m h k i
  rw [shapley_neg_game, neg_neg] at h1
  rw [h1]
  refine if_congr ?_ rfl rfl
  rw [mem_flightsFrom hL hk.2, ← hi, hL.le_iff hk.2 hk'.2]

/-- **Topkis, p. 243**: the cost `h 1` of the shortest runway is divided among all flights. -/
theorem claim_5_3_flightsFrom_one [DecidableEq ι] {c : ι → ℝ} {m : ℕ} {h : ℕ → ℝ}
    (hL : IsRunwayLevels c m h) : flightsFrom c m h 1 = Finset.univ :=
  (claim_5_3_flightClass_partition hL).1

/-- In the net profit game the Shapley value gives each flight its operating profit less the landing
fee that corresponds to the Shapley value. -/
theorem claim_5_3_netProfit_shapley [DecidableEq ι] (r c : ι → ℝ) (i : ι) :
    shapley (netProfitGame r c) i = r i - -shapley (fun S => -runwayCost c S) i := by
  have e : netProfitGame r c = fun S => ∑ i ∈ S, r i + -runwayCost c S :=
    funext fun S => sub_eq_add_neg _ _
  rw [e, shapley_add_games, shapley_additive, sub_neg_eq_add]

/-! ### An instance -/

/-- An instance: three flights with the costs `1`, `3`, `3`. The levels are `1 < 3`, and the
landing fees of the Shapley value are `1 / 3`, `4 / 3` and `4 / 3`. -/
theorem claim_5_3_landing_instance : IsRunwayLevels (![1, 3, 3] : Fin 3 → ℝ) 2
    (fun k => if k = 0 then 0 else if k = 1 then 1 else 3) ∧
      (fun i => -shapley (fun S => -runwayCost (![1, 3, 3] : Fin 3 → ℝ) S) i) =
        ![1 / 3, 4 / 3, 4 / 3] := by
  set h : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then 1 else 3 with hh
  have hL : IsRunwayLevels (![1, 3, 3] : Fin 3 → ℝ) 2 h := by
    refine ⟨by simp [hh], fun k hk => ?_, fun k hk => ?_, fun i => ?_⟩
    · interval_cases k <;> norm_num [hh]
    · rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hk
      interval_cases k
      · exact ⟨0, by simp [hh]⟩
      · exact ⟨1, by simp [hh]⟩
    · fin_cases i
      · exact ⟨1, by simp, by simp [hh]⟩
      · exact ⟨2, by simp, by simp [hh]⟩
      · exact ⟨2, by simp, by simp [hh]⟩
  refine ⟨hL, ?_⟩
  have c1 : (flightsFrom (![1, 3, 3] : Fin 3 → ℝ) 2 h 1).card = 3 := by
    rw [claim_5_3_flightsFrom_one hL]; rfl
  have c2 : (flightsFrom (![1, 3, 3] : Fin 3 → ℝ) 2 h 2).card = 2 := by
    have : flightsFrom (![1, 3, 3] : Fin 3 → ℝ) 2 h 2 = {1, 2} := by
      ext i
      rw [mem_flightsFrom hL le_rfl]
      fin_cases i <;> norm_num [hh]
    rw [this]; rfl
  have s2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have v0 : h 0 = 0 := by simp [hh]
  have v1 : h 1 = 1 := by simp [hh]
  have v2 : h 2 = 3 := by simp [hh]
  funext i
  fin_cases i
  · rw [claim_5_3_landing_shapley hL (k' := 1) (by simp) (by simp [hh])]
    simp [c1, v0, v1]
  · rw [claim_5_3_landing_shapley hL (k' := 2) (by simp) (by simp [hh]), s2]
    simp [c1, c2, v0, v1, v2]
    norm_num
  · rw [claim_5_3_landing_shapley hL (k' := 2) (by simp) (by simp [hh]), s2]
    simp [c1, c2, v0, v1, v2]
    norm_num

end Topkis.ConvexGames
