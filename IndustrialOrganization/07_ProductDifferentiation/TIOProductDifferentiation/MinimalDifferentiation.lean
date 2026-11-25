/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LocationChoice

/-!
# Maximal or minimal differentiation?

Tirole, *The Theory of Industrial Organization*, §7.1.3, pp. 286-287.

* `nearShare`: the market share of a firm when prices are fixed and common: consumers uniform on
  `[0, 1]` buy from a nearest firm, and firms at the same location share their consumers
  equally. `ms_share_left`, `ms_share_right`, `ms_share_mid`, `ms_share_all`: its value in the
  basic configurations.
* `claim_7_1_r`: Hotelling's minimal differentiation: in the two-firm location game with fixed
  prices the unique Nash equilibrium (over all of `[0, 1]²`) has both firms at the centre;
  `claim_7_1_r_demand` (step 1), `claim_7_1_r_move` (step 2) and `claim_7_1_r_centre`
  (step 3) are the three steps of the text; `claim_7_1_r_social`: the centre is socially too
  little differentiation (transport cost `t/12` against `t/48` at `1/4, 3/4`, and `t/4`
  against `t/8` with linear costs).
* `footnote_7_18`: with three firms and fixed prices there is no pure-strategy location
  equilibrium (every configuration admits a profitable deviation);
  `footnote_7_18_third`: given two firms at `1/4` and `3/4`, a third firm's best locations are
  exactly `[1/4, 3/4]` ("between them"), with share `1/4`.
* `footnote_7_12_a`: extending d'Aspremont et al.'s quadratic-cost city to the location space
  `[−1, 2]` with consumers on `[0, 1]` DOES change the analysis: the location equilibria are
  exactly the configurations with the firms at `−1/4` and `5/4`
  (`footnote_7_12_a_not_extremes`: the pair `0, 1` is not an equilibrium, firm 1 gains by
  moving to `−1/3`). `footnote_7_12_a_price`: the stage-2 prices (7.7)-(7.8) form a Nash
  equilibrium for every pair of distinct locations in `[−1, 2]`, and the unique one
  (`lcg_nash_iff_wide`: the covered-market game with a non-positive location advantage).

Departures (see `docs/corrections.md`): footnote 12(a) is false as printed when firms may
locate anywhere in `[−1, 2]`; footnote 18's sequential-entry claim is proved only for the third
entrant.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### The fixed-price location model -/

/-- **Model** (Tirole, §7.1.3, p. 287, Hotelling 1929). `n` firms at locations `loc j ∈ [0, 1]`
charge the same exogenous price; consumers, uniform on `[0, 1]`, buy from a nearest firm, and
firms at the same location share demand equally. Firm `i`'s market share (its payoff, since the
margin is fixed) is the length of the set of consumers for whom firm `i` is a nearest firm,
divided by the number of firms at firm `i`'s location (ties between firms at different
locations concern a single consumer). -/
noncomputable def nearShare {n : ℕ} (loc : Fin n → ℝ) (i : Fin n) : ℝ :=
  volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} /
    (Nat.card {j // loc j = loc i} : ℝ)

theorem ms_abs_le_left {z a b : ℝ} (h : a < b) : |z - a| ≤ |z - b| ↔ z ≤ (a + b) / 2 := by
  rw [← sq_le_sq]
  constructor <;> intro h' <;> nlinarith

theorem ms_abs_le_right {z a b : ℝ} (h : b < a) : |z - a| ≤ |z - b| ↔ (a + b) / 2 ≤ z := by
  rw [← sq_le_sq]
  constructor <;> intro h' <;> nlinarith

theorem ms_vol_Icc {lo hi : ℝ} (h0 : 0 ≤ lo) (hlh : lo ≤ hi) (h1 : hi ≤ 1) :
    volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ lo ≤ z ∧ z ≤ hi} = hi - lo := by
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ lo ≤ z ∧ z ≤ hi} = Set.Icc lo hi := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h2, h3⟩
  rw [hs, Real.volume_real_Icc_of_le hlh]

theorem ms_card_alone {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (h : ∀ j, j ≠ i → loc j ≠ loc i) :
    Nat.card {j // loc j = loc i} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨i, rfl⟩, fun ⟨j, hj⟩ => ?_⟩
  by_contra hne
  exact h j (fun e => hne (Subtype.ext e)) hj

theorem ms_card_all {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (h : ∀ j, loc j = loc i) :
    Nat.card {j // loc j = loc i} = n := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A firm strictly to the left of all others, with nearest rival `j₀`, has share
`(loc i + loc j₀)/2`. -/
theorem ms_share_left {n : ℕ} {loc : Fin n → ℝ} {i j₀ : Fin n} (hi : ∀ j, j ≠ i → loc i < loc j)
    (hj₀ : j₀ ≠ i) (hmin : ∀ j, j ≠ i → loc j₀ ≤ loc j) (h0 : 0 ≤ loc i) (h1 : loc j₀ ≤ 1) :
    nearShare loc i = (loc i + loc j₀) / 2 := by
  have hlt := hi j₀ hj₀
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z ∧ z ≤ (loc i + loc j₀) / 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, hz.1, (ms_abs_le_left hlt).1 (hall j₀)⟩
    · rintro ⟨hz, _, hm⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · exact (ms_abs_le_left (hi j hji)).2 (by linarith [hmin j hji])
  rw [nearShare, hs, ms_vol_Icc le_rfl (by linarith) (by linarith),
    ms_card_alone (fun j hj => (hi j hj).ne'), Nat.cast_one, div_one, sub_zero]

/-- A firm strictly to the right of all others, with nearest rival `j₀`, has share
`1 − (loc i + loc j₀)/2`. -/
theorem ms_share_right {n : ℕ} {loc : Fin n → ℝ} {i j₀ : Fin n}
    (hi : ∀ j, j ≠ i → loc j < loc i) (hj₀ : j₀ ≠ i) (hmax : ∀ j, j ≠ i → loc j ≤ loc j₀)
    (h0 : 0 ≤ loc j₀) (h1 : loc i ≤ 1) :
    nearShare loc i = 1 - (loc i + loc j₀) / 2 := by
  have hlt := hi j₀ hj₀
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (loc i + loc j₀) / 2 ≤ z ∧ z ≤ 1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, (ms_abs_le_right hlt).1 (hall j₀), hz.2⟩
    · rintro ⟨hz, hm, _⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · exact (ms_abs_le_right (hi j hji)).2 (by linarith [hmax j hji])
  rw [nearShare, hs, ms_vol_Icc (by linarith) (by linarith) le_rfl,
    ms_card_alone (fun j hj => (hi j hj).ne), Nat.cast_one, div_one]

/-- A firm alone at its location, with nearest rivals `jl` on the left and `jr` on the right,
has share `(loc jr − loc jl)/2`. -/
theorem ms_share_mid {n : ℕ} {loc : Fin n → ℝ} {i jl jr : Fin n}
    (hne : ∀ j, j ≠ i → loc j ≠ loc i) (hl : loc jl < loc i) (hr : loc i < loc jr)
    (hlmax : ∀ j, loc j < loc i → loc j ≤ loc jl) (hrmin : ∀ j, loc i < loc j → loc jr ≤ loc j)
    (h0 : 0 ≤ loc jl) (h1 : loc jr ≤ 1) :
    nearShare loc i = (loc jr - loc jl) / 2 := by
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (loc i + loc jl) / 2 ≤ z ∧ z ≤ (loc i + loc jr) / 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, (ms_abs_le_right hl).1 (hall jl), (ms_abs_le_left hr).1 (hall jr)⟩
    · rintro ⟨hz, hm1, hm2⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · rcases lt_or_gt_of_ne (hne j hji) with h | h
        · exact (ms_abs_le_right h).2 (by linarith [hlmax j h])
        · exact (ms_abs_le_left h).2 (by linarith [hrmin j h])
  rw [nearShare, hs, ms_vol_Icc (by linarith) (by linarith) (by linarith), ms_card_alone hne,
    Nat.cast_one, div_one]
  ring

/-- If all `n` firms are at the same location, each has share `1/n`. -/
theorem ms_share_all {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (h : ∀ j, loc j = loc i) :
    nearShare loc i = 1 / n := by
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} = Set.Icc 0 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, h, le_refl, implies_true, and_true]
  rw [nearShare, hs, Real.volume_real_Icc_of_le zero_le_one, ms_card_all h, sub_zero]

/-! ### Two firms: Hotelling's minimal differentiation (p. 287) -/

/-- Market share of a firm at `x` against a rival at `y` (two firms). -/
noncomputable def hotShare (x y : ℝ) : ℝ := nearShare ![x, y] 0

theorem ms_hot_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) : hotShare x y = (x + y) / 2 :=
  ms_share_left (loc := ![x, y]) (j₀ := 1)
    (fun j hj => by fin_cases j <;> simp_all) (by decide)
    (fun j hj => by fin_cases j <;> simp_all) hx hy

theorem ms_hot_gt {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ 1) (h : y < x) :
    hotShare x y = 1 - (x + y) / 2 :=
  ms_share_right (loc := ![x, y]) (j₀ := 1)
    (fun j hj => by fin_cases j <;> simp_all) (by decide)
    (fun j hj => by fin_cases j <;> simp_all) hy hx

theorem ms_hot_eq (x : ℝ) : hotShare x x = 1 / 2 := by
  have := ms_share_all (loc := ![x, x]) (i := 0) (fun j => by fin_cases j <;> rfl)
  rw [hotShare, this]
  norm_num

/-- **Claim, step 1** (Tirole, §7.1.3, p. 287). Firm 1 at `a`, firm 2 at `1 − b`, with
`0 ≤ a < 1 − b ≤ 1`: firm 1's demand is `a + (1 − b − a)/2`, which strictly increases with `a`
on `[0, 1 − b)` (firm 1 would like to move toward firm 2's location `1 − b`). -/
theorem claim_7_1_r_demand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < 1 - b) :
    hotShare a (1 - b) = a + (1 - b - a) / 2 ∧
      StrictMonoOn (fun a' => hotShare a' (1 - b)) (Set.Ico 0 (1 - b)) := by
  refine ⟨by rw [ms_hot_lt ha (by linarith) hab]; ring, fun u hu v hv huv => ?_⟩
  simp only
  rw [ms_hot_lt hu.1 (by linarith) hu.2, ms_hot_lt hv.1 (by linarith) hv.2]
  linarith

/-- **Claim, step 2** (Tirole, §7.1.3, p. 287). If `a = 1 − b < 1/2`, each firm's demand is
`1/2` (and `b > 1/2`); by moving to the right by `ε > 0` (with `1 − b + ε ≤ 1`), firm 2 gets
`(b − ε) + (1 − b + ε − a)/2 = b − ε/2`, which exceeds `1/2` whenever `ε < 2b − 1`
(Tirole's "`≃ b > 1/2`"). -/
theorem claim_7_1_r_move {a b ε : ℝ} (ha : 0 ≤ a) (hab : a = 1 - b) (hhalf : a < 1 / 2)
    (hε : 0 < ε) (hε1 : 1 - b + ε ≤ 1) :
    1 / 2 < b ∧ hotShare a (1 - b) = 1 / 2 ∧ hotShare (1 - b) a = 1 / 2 ∧
      hotShare (1 - b + ε) a = (b - ε) + (1 - b + ε - a) / 2 ∧
      (b - ε) + (1 - b + ε - a) / 2 = b - ε / 2 ∧
      (ε < 2 * b - 1 → 1 / 2 < hotShare (1 - b + ε) a) := by
  have e : hotShare (1 - b + ε) a = (b - ε) + (1 - b + ε - a) / 2 := by
    rw [ms_hot_gt ha hε1 (by linarith)]; ring
  refine ⟨by linarith, by rw [← hab, ms_hot_eq], by rw [← hab, ms_hot_eq], e, by rw [hab]; ring,
    fun h => ?_⟩
  rw [e, hab]
  linarith

/-- **Claim, step 3** (Tirole, §7.1.3, p. 287). At `a = 1 − b = 1/2` neither firm wants to
move: every other location gives a share strictly below `1/2`. -/
theorem claim_7_1_r_centre {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu : u ≠ 1 / 2) :
    hotShare (1 / 2) (1 / 2) = 1 / 2 ∧ hotShare u (1 / 2) < 1 / 2 := by
  refine ⟨ms_hot_eq _, ?_⟩
  rcases lt_or_gt_of_ne hu with h | h
  · rw [ms_hot_lt hu0 (by norm_num) h]; linarith
  · rw [ms_hot_gt (by norm_num) hu1 h]; linarith

/-- **Claim** (Tirole, §7.1.3, p. 287; Hotelling 1929): minimal differentiation. With an
exogenous common price, two firms choosing locations in `[0, 1]` to maximise their market
share (consumers uniform, nearest firm, equal split at a common location): a pair of
locations is a Nash equilibrium iff both firms are at the centre `1/2`. -/
theorem claim_7_1_r (x y : Set.Icc (0 : ℝ) 1) :
    IsNashPair (fun u v : Set.Icc (0 : ℝ) 1 => hotShare u v)
        (fun u v : Set.Icc (0 : ℝ) 1 => hotShare u v) x y ↔
      (x : ℝ) = 1 / 2 ∧ (y : ℝ) = 1 / 2 := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [IsNashPair, Subtype.forall, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exfalso
      have := h1 ((x + y) / 2) ⟨by linarith, by linarith⟩
      rw [ms_hot_lt hx0 hy1 hlt, ms_hot_lt (by linarith) hy1 (by linarith)] at this
      linarith
    · subst heq
      by_contra hne
      have hne' : x ≠ 1 / 2 := fun h => hne ⟨h, h⟩
      have := h1 (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [ms_hot_eq] at this
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [ms_hot_gt hx0 (by norm_num) h] at this; linarith
      · rw [ms_hot_lt (by norm_num) hx1 h] at this; linarith
    · exfalso
      have := h2 ((x + y) / 2) ⟨by linarith, by linarith⟩
      rw [ms_hot_lt hy0 hx1 hgt, ms_hot_lt (by linarith) hx1 (by linarith)] at this
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩ <;>
    · by_cases h : u = 1 / 2
      · rw [h]
      · exact (claim_7_1_r_centre hu.1 hu.2 h).2.le.trans (ms_hot_eq _).ge

/-- **Claim** (Tirole, §7.1.3, p. 287). In this example the products are socially too close:
with quadratic costs the transport cost at the equilibrium (both firms at `1/2`) is `t/12`,
against the minimum `t/48` attained only at `1/4, 3/4` (`claim_7_1_j`); with linear costs it
is `t/4` against `t/8` (`claim_7_1_j_linear`). -/
theorem claim_7_1_r_social {t : ℝ} (ht : 0 < t) :
    transportCost t (1 / 2) (1 / 2) = t / 12 ∧ transportCost t (1 / 4) (3 / 4) < t / 12 ∧
      linTransportCost t (1 / 2) (1 / 2) = t / 4 ∧ linTransportCost t (1 / 4) (3 / 4) < t / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loc_transportCost_ordered ht.le (by norm_num) le_rfl (by norm_num)]; ring
  · rw [(claim_7_1_j ht).2.1]; linarith
  · rw [loc_linTransportCost_ordered ht.le (by norm_num) le_rfl (by norm_num)]; ring
  · rw [(claim_7_1_j_linear ht).2.1]; linarith

/-! ### Three firms (footnote 18, p. 287) -/

/-- A firm strictly to the left of all others gains by moving halfway toward its nearest
rival. -/
theorem ms_dev_left {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (hn : ∃ j, j ≠ i)
    (hi : ∀ j, j ≠ i → loc i < loc j) (h01 : ∀ j, loc j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, nearShare loc i < nearShare (Function.update loc i x') i := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i) loc
    ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
  have hj₀i : j₀ ≠ i := (Finset.mem_erase.1 hj₀).1
  have hmin' : ∀ j, j ≠ i → loc j₀ ≤ loc j :=
    fun j hj => hmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have hlt := hi j₀ hj₀i
  set x' := (loc i + loc j₀) / 2 with hx'
  have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
  have hLj : ∀ j, j ≠ i → Function.update loc i x' j = loc j :=
    fun j hj => Function.update_of_ne hj x' loc
  refine ⟨x', ⟨by linarith [(h01 i).1], by linarith [(h01 j₀).2]⟩, ?_⟩
  rw [ms_share_left hi hj₀i hmin' (h01 i).1 (h01 j₀).2,
    ms_share_left (j₀ := j₀) (fun j hj => by rw [hLi, hLj j hj]; linarith [hmin' j hj]) hj₀i
      (fun j hj => by rw [hLj j₀ hj₀i, hLj j hj]; exact hmin' j hj)
      (by rw [hLi]; linarith [(h01 i).1]) (by rw [hLj j₀ hj₀i]; exact (h01 j₀).2),
    hLi, hLj j₀ hj₀i]
  linarith

/-- A firm strictly to the right of all others gains by moving halfway toward its nearest
rival. -/
theorem ms_dev_right {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (hn : ∃ j, j ≠ i)
    (hi : ∀ j, j ≠ i → loc j < loc i) (h01 : ∀ j, loc j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, nearShare loc i < nearShare (Function.update loc i x') i := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i) loc
    ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
  have hj₀i : j₀ ≠ i := (Finset.mem_erase.1 hj₀).1
  have hmax' : ∀ j, j ≠ i → loc j ≤ loc j₀ :=
    fun j hj => hmax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have hlt := hi j₀ hj₀i
  set x' := (loc i + loc j₀) / 2 with hx'
  have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
  have hLj : ∀ j, j ≠ i → Function.update loc i x' j = loc j :=
    fun j hj => Function.update_of_ne hj x' loc
  refine ⟨x', ⟨by linarith [(h01 j₀).1], by linarith [(h01 i).2]⟩, ?_⟩
  rw [ms_share_right hi hj₀i hmax' (h01 j₀).1 (h01 i).2,
    ms_share_right (j₀ := j₀) (fun j hj => by rw [hLi, hLj j hj]; linarith [hmax' j hj]) hj₀i
      (fun j hj => by rw [hLj j₀ hj₀i, hLj j hj]; exact hmax' j hj)
      (by rw [hLj j₀ hj₀i]; exact (h01 j₀).1) (by rw [hLi]; linarith [(h01 i).2]),
    hLi, hLj j₀ hj₀i]
  linarith

/-- If `n ≥ 3` firms share one location, any of them gains by moving away toward the larger
side of the market (share at least `3/8 > 1/n`). -/
theorem ms_dev_all {n : ℕ} (hn3 : 3 ≤ n) {loc : Fin n → ℝ} {i : Fin n} (hn : ∃ j, j ≠ i)
    (h : ∀ j, loc j = loc i) (h01 : loc i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, nearShare loc i < nearShare (Function.update loc i x') i := by
  obtain ⟨j₀, hj₀⟩ := hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hshare : nearShare loc i ≤ 1 / 3 := by
    rw [ms_share_all h]
    exact one_div_le_one_div_of_le (by norm_num) hn'
  set p := loc i with hp
  obtain ⟨hp0, hp1⟩ := h01
  rcases le_or_gt p (1 / 2) with hle | hgt
  · set x' := (1 + p) / 2 with hx'
    have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
    have hLj : ∀ j, j ≠ i → Function.update loc i x' j = p :=
      fun j hj => by rw [Function.update_of_ne hj x' loc, h j]
    refine ⟨x', ⟨by linarith, by linarith⟩, ?_⟩
    rw [ms_share_right (loc := Function.update loc i x') (j₀ := j₀)
      (fun j hj => by rw [hLi, hLj j hj]; linarith) hj₀
      (fun j hj => by rw [hLj j₀ hj₀, hLj j hj]) (by rw [hLj j₀ hj₀]; exact hp0)
      (by rw [hLi]; linarith), hLi, hLj j₀ hj₀]
    linarith
  · set x' := p / 2 with hx'
    have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
    have hLj : ∀ j, j ≠ i → Function.update loc i x' j = p :=
      fun j hj => by rw [Function.update_of_ne hj x' loc, h j]
    refine ⟨x', ⟨by linarith, by linarith⟩, ?_⟩
    rw [ms_share_left (loc := Function.update loc i x') (j₀ := j₀)
      (fun j hj => by rw [hLi, hLj j hj]; linarith) hj₀
      (fun j hj => by rw [hLj j₀ hj₀, hLj j hj]) (by rw [hLi]; linarith)
      (by rw [hLj j₀ hj₀]; exact hp1), hLi, hLj j₀ hj₀]
    linarith

theorem ms_exists_ne_fin3 (i : Fin 3) : ∃ j, j ≠ i := by
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- **Footnote 18** (Tirole, §7.1.3, p. 287; Eaton and Lipsey 1975). With three firms and
exogenously fixed (common) prices, there is no pure-strategy location equilibrium: in every
configuration of three firms in `[0, 1]` (payoff = market share, nearest firm, equal split at a
common location) some firm has a strictly profitable deviation. -/
theorem footnote_7_18 (loc : Fin 3 → ℝ) (h01 : ∀ j, loc j ∈ Set.Icc (0 : ℝ) 1) :
    ¬ ∀ i, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      nearShare (Function.update loc i x') i ≤ nearShare loc i := by
  intro hN
  have dev : ∀ i, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      nearShare loc i < nearShare (Function.update loc i x') i → False :=
    fun i x' hx' hlt => absurd (hN i x' hx') (not_le.2 hlt)
  obtain ⟨im, -, him⟩ := Finset.exists_min_image Finset.univ loc Finset.univ_nonempty
  obtain ⟨iM, -, hiM⟩ := Finset.exists_max_image Finset.univ loc Finset.univ_nonempty
  by_cases hA : ∀ j, j ≠ im → loc im < loc j
  · obtain ⟨x', hx', hlt⟩ := ms_dev_left (ms_exists_ne_fin3 im) hA h01
    exact dev im x' hx' hlt
  push Not at hA
  obtain ⟨j₁, hj₁, hj₁le⟩ := hA
  have e₁ : loc j₁ = loc im := le_antisymm hj₁le (him j₁ (Finset.mem_univ _))
  by_cases hB : ∀ j, j ≠ iM → loc j < loc iM
  · obtain ⟨x', hx', hlt⟩ := ms_dev_right (ms_exists_ne_fin3 iM) hB h01
    exact dev iM x' hx' hlt
  push Not at hB
  obtain ⟨j₂, hj₂, hj₂le⟩ := hB
  have e₂ : loc j₂ = loc iM := le_antisymm (hiM j₂ (Finset.mem_univ _)) hj₂le
  rcases (him iM (Finset.mem_univ _)).lt_or_eq with hlt | heq
  · have d1 : im ≠ iM := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have d2 : im ≠ j₂ := fun h => by rw [h, e₂] at hlt; exact lt_irrefl _ hlt
    have d3 : j₁ ≠ iM := fun h => by rw [← h, e₁] at hlt; exact lt_irrefl _ hlt
    have d4 : j₁ ≠ j₂ := fun h => by rw [← e₁, h, e₂] at hlt; exact lt_irrefl _ hlt
    have v1 := Fin.val_ne_of_ne hj₁
    have v2 := Fin.val_ne_of_ne hj₂
    have v3 := Fin.val_ne_of_ne d1
    have v4 := Fin.val_ne_of_ne d2
    have v5 := Fin.val_ne_of_ne d3
    have v6 := Fin.val_ne_of_ne d4
    have := im.isLt
    have := j₁.isLt
    have := iM.isLt
    have := j₂.isLt
    omega
  · have hall : ∀ j, loc j = loc im := fun j =>
      le_antisymm (heq ▸ hiM j (Finset.mem_univ _)) (him j (Finset.mem_univ _))
    obtain ⟨x', hx', hlt⟩ := ms_dev_all le_rfl (ms_exists_ne_fin3 im) hall (h01 im)
    exact dev im x' hx' hlt

theorem ms_card_two_third {x : ℝ} (hx : x = 1 / 4 ∨ x = 3 / 4) :
    Nat.card {j // (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) j = (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 2} =
      2 := by
  rw [Nat.card_eq_two_iff]
  rcases hx with rfl | rfl
  · refine ⟨⟨0, rfl⟩, ⟨2, rfl⟩, fun h => absurd (congrArg Subtype.val h) (by decide), ?_⟩
    ext ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases j
    · exact Or.inl rfl
    · norm_num at hj
    · exact Or.inr rfl
  · refine ⟨⟨1, rfl⟩, ⟨2, rfl⟩, fun h => absurd (congrArg Subtype.val h) (by decide), ?_⟩
    ext ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases j
    · norm_num at hj
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Footnote 18, sequential entry, third firm** (Tirole, §7.1.3, p. 287; Prescott and Visscher
1977). With the first two firms at `1/4` and `3/4`, a third firm's market share is at most
`1/4`, and it attains `1/4` exactly at the locations between them, `[1/4, 3/4]`. -/
theorem footnote_7_18_third {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nearShare ![1 / 4, 3 / 4, x] 2 ≤ 1 / 4 ∧
      (nearShare ![1 / 4, 3 / 4, x] 2 = 1 / 4 ↔ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
  have v0 : (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 0 = 1 / 4 := rfl
  have v1 : (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 1 = 3 / 4 := rfl
  have v2 : (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 2 = x := rfl
  have key : (x < 1 / 4 → nearShare ![1 / 4, 3 / 4, x] 2 < 1 / 4) ∧
      (3 / 4 < x → nearShare ![1 / 4, 3 / 4, x] 2 < 1 / 4) ∧
      (x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) → nearShare ![1 / 4, 3 / 4, x] 2 = 1 / 4) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [ms_share_left (j₀ := 0) (fun j hj => by fin_cases j <;> (simp_all; try linarith))
        (by decide) (fun j hj => by fin_cases j <;> (simp_all; try norm_num)) hx0 (by norm_num)]
      simp only [v0, v2]; linarith
    · rw [ms_share_right (j₀ := 1) (fun j hj => by fin_cases j <;> (simp_all; try linarith))
        (by decide) (fun j hj => by fin_cases j <;> (simp_all; try norm_num)) (by norm_num) hx1]
      simp only [v1, v2]; linarith
    · obtain ⟨h1, h2⟩ := h
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · rw [ms_share_mid (jl := 0) (jr := 1)
            (fun j hj => by fin_cases j <;> (simp_all; try linarith))
            (by simp only [v0, v2]; exact h1)
            (by simp only [v1, v2]; exact h2)
            (fun j hj => by fin_cases j <;> (simp_all; try linarith))
            (fun j hj => by fin_cases j <;> (simp_all; try linarith)) (by norm_num) (by norm_num)]
          simp only [v0, v1]; norm_num
        · -- `x = 3/4`: firms 2 and 3 share the consumers right of `1/2`
          subst h2
          have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - (![1 / 4, 3 / 4, 3 / 4] : Fin 3 → ℝ) 2|
              ≤ |z - (![1 / 4, 3 / 4, 3 / 4] : Fin 3 → ℝ) j|} =
              {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ z ∧ z ≤ 1} := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_Icc]
            constructor
            · rintro ⟨hz, hall⟩
              have := hall 0
              simp only [Matrix.cons_val] at this
              have h' := (ms_abs_le_right (a := 3 / 4) (b := 1 / 4) (by norm_num)).1 this
              exact ⟨hz, by linarith, hz.2⟩
            · rintro ⟨hz, hm, _⟩
              refine ⟨hz, fun j => ?_⟩
              fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val, le_refl]
              exact (ms_abs_le_right (a := 3 / 4) (b := 1 / 4) (by norm_num)).2 (by linarith)
          rw [nearShare, hs, ms_vol_Icc (by norm_num) (by norm_num) le_rfl,
            ms_card_two_third (Or.inr rfl)]
          norm_num
      · -- `x = 1/4`: firms 1 and 3 share the consumers left of `1/2`
        subst h1
        have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - (![1 / 4, 3 / 4, 1 / 4] : Fin 3 → ℝ) 2|
            ≤ |z - (![1 / 4, 3 / 4, 1 / 4] : Fin 3 → ℝ) j|} =
            {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z ∧ z ≤ 1 / 2} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · rintro ⟨hz, hall⟩
            have := hall 1
            simp only [Matrix.cons_val] at this
            have h' := (ms_abs_le_left (a := 1 / 4) (b := 3 / 4) (by norm_num)).1 this
            exact ⟨hz, hz.1, by linarith⟩
          · rintro ⟨hz, _, hm⟩
            refine ⟨hz, fun j => ?_⟩
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val, le_refl]
            exact (ms_abs_le_left (a := 1 / 4) (b := 3 / 4) (by norm_num)).2 (by linarith)
        rw [nearShare, hs, ms_vol_Icc le_rfl (by norm_num) (by norm_num),
          ms_card_two_third (Or.inl rfl)]
        norm_num
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨?_, ⟨fun h => ?_, k3⟩⟩
  · by_cases hm : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
    · exact (k3 hm).le
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with h | h
      · exact (k1 h).le
      · exact (k2 h).le
  · by_contra hm
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with h' | h'
    · linarith [k1 h']
    · linarith [k2 h']

/-! ### Footnote 12(a): the city extended to `[−1, 2]` (p. 286) -/

/-- In a Nash equilibrium of the covered-market game each firm's rival leaves it room,
`p_b + K_a − c > 0`, also when `K_a ≤ 0` (the firm's location advantage is negative), as long
as `K_a > −2T`. -/
theorem lcg_eqm_u_pos_wide {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hKa : -(2 * T) < Ka)
    (hsum : Ka + Kb = 2 * T)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : 0 < pb + Ka - c := by
  rcases lt_or_ge 0 Ka with hK | hK
  · exact lcg_eqm_u_pos hT hK hsum ha hb
  by_contra hcon
  have hcon' : pb + Ka - c ≤ 0 := le_of_not_gt hcon
  have hna : 0 ≤ lcgProfit T Ka c pa pb := by have := ha c; rwa [lcg_at_cost] at this
  have hnb : 0 ≤ lcgProfit T Kb c pb pa := by have := hb c; rwa [lcg_at_cost] at this
  -- firm `a` sells nothing
  have hpa : pb + Ka ≤ pa := by
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have hpos : 0 < clamp01 ((pb + Ka - pa) / (2 * T)) :=
      clamp01_pos (div_pos (by linarith) (by positivity))
    have : lcgProfit T Ka c pa pb < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
    linarith
  -- so firm `b` serves everyone, at a price at least its cost
  have hPb : lcgProfit T Kb c pb pa = pb - c := lcg_low hT (by linarith)
  have hbc : c ≤ pb := by linarith
  set u := pa + Kb - c with hu
  have hu2 : 2 * T ≤ u := by linarith
  rcases le_or_gt u (4 * T) with h4 | h4
  · have hBR := lcg_br_interior (K := Kb) (c := c) (q := pa) hT (by linarith) h4
    have hm : pb = (pa + Kb + c) / 2 := by
      by_contra hne
      linarith [hBR.2.2 (by linarith) pb hne, hb ((pa + Kb + c) / 2)]
    have : 4 * T ≤ u := by
      have := hpa
      rw [hm] at this
      linarith
    have hpb : pb = c + 2 * T := by rw [hm]; linarith
    linarith
  · have hBR := lcg_br_high (K := Kb) (c := c) (q := pa) hT h4
    have hm : pb = pa + Kb - 2 * T := by
      by_contra hne
      linarith [hBR.2 pb hne, hb (pa + Kb - 2 * T)]
    linarith

/-- In a Nash equilibrium of the covered-market game each price is the interior best response
`(p_b + K_a + c)/2` to the other, whenever `K_a, K_b > −2T`. -/
theorem lcg_eqm_br_wide {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hKa : -(2 * T) < Ka)
    (hKb : -(2 * T) < Kb) (hsum : Ka + Kb = 2 * T)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : pa = (pb + Ka + c) / 2 := by
  have hua := lcg_eqm_u_pos_wide hT hKa hsum ha hb
  have hub := lcg_eqm_u_pos_wide hT hKb (by linarith) hb ha
  have hPb : 0 < lcgProfit T Kb c pb pa := (lcg_pos hT hub).trans_le (hb _)
  have hDb : pb + Ka - 2 * T < pa := by
    by_contra hle'
    have hle := le_of_not_gt hle'
    rw [lcg_high hT (by linarith)] at hPb
    exact lt_irrefl _ hPb
  rcases le_or_gt (pb + Ka - c) (4 * T) with h4 | h4
  · by_contra hne
    linarith [(lcg_br_interior hT hua.le h4).2.2 hua pa hne, ha ((pb + Ka + c) / 2)]
  · exact absurd (ha (pb + Ka - 2 * T))
      (not_le.2 ((lcg_br_high hT h4).2 pa (by intro h; linarith)))

/-- **The covered-market price game, wide form.** With `T > 0`, `K₁, K₂ > −2T`, `K₁ + K₂ = 2T`
(so `K₁, K₂ < 4T`), the unique Nash equilibrium is `p₁ = c + (2K₁ + K₂)/3`,
`p₂ = c + (K₁ + 2K₂)/3`. -/
theorem lcg_nash_iff_wide {T K₁ K₂ c : ℝ} (hT : 0 < T) (hK₁ : -(2 * T) < K₁)
    (hK₂ : -(2 * T) < K₂) (hsum : K₁ + K₂ = 2 * T) (p₁ p₂ : ℝ) :
    IsNashPair (lcgProfit T K₁ c) (lcgProfit T K₂ c) p₁ p₂ ↔
      p₁ = c + (2 * K₁ + K₂) / 3 ∧ p₂ = c + (K₁ + 2 * K₂) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := lcg_eqm_br_wide hT hK₁ hK₂ hsum h1 h2
    have e2 := lcg_eqm_br_wide hT hK₂ hK₁ (by linarith) h2 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h := (lcg_br_interior (K := K₁) (c := c) (q := c + (K₁ + 2 * K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (K₁ + 2 * K₂) / 3 + K₁ + c) / 2 = c + (2 * K₁ + K₂) / 3 by ring] at h
    · have h := (lcg_br_interior (K := K₂) (c := c) (q := c + (2 * K₁ + K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (2 * K₁ + K₂) / 3 + K₂ + c) / 2 = c + (K₁ + 2 * K₂) / 3 by ring] at h

/-- **Footnote 12(a), stage 2** (Tirole, §7.1.3, p. 286). With quadratic costs, consumers on
`[0, 1]`, firm 1 at `a` and firm 2 at `1 − b` with `a + b < 1` and `|a − b| < 3` (locations
need not lie in `[0, 1]`), the prices (7.7)-(7.8) form the UNIQUE Nash equilibrium of the
covered-market price game (also when `1 ≤ |a − b| < 3`, where one firm's location advantage
`K = t(1 − a − b)(1 ± (a − b))` is non-positive: `lcg_nash_iff_wide`). For distinct locations
`x < y` in `[−1, 2]` (`a = x`, `b = 1 − y`) the condition `|a − b| < 3` always holds. -/
theorem footnote_7_12_a_price {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (h3 : -3 < a - b)
    (h3' : a - b < 3) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) (locPrice₁ t c a b)
        (locPrice₂ t c a b) ∧
      (∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
          p₁ = locPrice₁ t c a b ∧ p₂ = locPrice₂ t c a b) := by
  have hL : 0 < 1 - a - b := by linarith
  have hT : 0 < t * (1 - a - b) := mul_pos ht hL
  rw [lc_quadProfit₁_eq ht hab, lc_quadProfit₂_eq ht hab]
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun p₁ p₂ hN => ?_⟩
  · have h := (lcg_br_interior (K := t * (1 - a - b) * (1 + a - b)) (c := c)
      (q := locPrice₂ t c a b) hT (by unfold locPrice₂; nlinarith)
      (by unfold locPrice₂; nlinarith)).2.1 x
    have e : (locPrice₂ t c a b + t * (1 - a - b) * (1 + a - b) + c) / 2 = locPrice₁ t c a b := by
      unfold locPrice₁ locPrice₂; ring
    rwa [e] at h
  · have h := (lcg_br_interior (K := t * (1 - a - b) * (1 + b - a)) (c := c)
      (q := locPrice₁ t c a b) hT (by unfold locPrice₁; nlinarith)
      (by unfold locPrice₁; nlinarith)).2.1 x
    have e : (locPrice₁ t c a b + t * (1 - a - b) * (1 + b - a) + c) / 2 = locPrice₂ t c a b := by
      unfold locPrice₁ locPrice₂; ring
    rwa [e] at h
  · rw [lcg_nash_iff_wide hT (by nlinarith) (by nlinarith) (by ring)] at hN
    unfold locPrice₁ locPrice₂
    constructor <;> linarith [hN.1, hN.2]

/-- In the extended city the payoff of the left firm of a pair `x < y` in `[−1, 2]` is the
reduced form (7.9). -/
theorem ext_lt {t c x y : ℝ} (ht : 0 < t) (hx : -1 ≤ x) (hy : y ≤ 2) (h : x < y) :
    fullLocPayoff t c x y = locR t x (1 - y) := by
  simp only [fullLocPayoff, h, ↓reduceIte]
  rw [loc_locProfit₁_eq ht (by linarith) (by linarith) (by linarith),
    loc_redProfit₁_eq ht.ne' (by linarith)]

/-- In the extended city the payoff of the right firm of a pair `y < x` in `[−1, 2]` is the
reduced form (7.9). -/
theorem ext_gt {t c x y : ℝ} (ht : 0 < t) (hy : -1 ≤ y) (hx : x ≤ 2) (h : y < x) :
    fullLocPayoff t c x y = locR t (1 - x) y := by
  simp only [fullLocPayoff, not_lt.2 h.le, h, ↓reduceIte]
  exact loc_locProfit₂_eq ht (by linarith) (by linarith) (by linarith)

/-- The reduced form `t(1 − a − b)(3 + a − b)²/18` as a function of own location `a` is
maximised at `a = −(1 + b)/3`, strictly, on `3 + a − b + (4 − 2b)/3 > 0`. -/
theorem ext_cubic {t a b : ℝ} (ht : 0 < t) (h : 0 < 3 + a - b + (4 - 2 * b) / 3) :
    locR t a b ≤ locR t (-(1 + b) / 3) b ∧
      (a ≠ -(1 + b) / 3 → locR t a b < locR t (-(1 + b) / 3) b) := by
  have key : locR t (-(1 + b) / 3) b - locR t a b =
      t * (a + (1 + b) / 3) ^ 2 * (3 + a - b + (4 - 2 * b) / 3) / 18 := by
    unfold locR; ring
  refine ⟨?_, fun hne => ?_⟩
  · have : 0 ≤ t * (a + (1 + b) / 3) ^ 2 * (3 + a - b + (4 - 2 * b) / 3) / 18 := by positivity
    linarith
  · have hsq : 0 < (a + (1 + b) / 3) ^ 2 := by
      have : a + (1 + b) / 3 ≠ 0 := fun e => hne (by linarith)
      positivity
    have : 0 < t * (a + (1 + b) / 3) ^ 2 * (3 + a - b + (4 - 2 * b) / 3) / 18 := by positivity
    linarith

theorem ext_value {t : ℝ} : locR t (-1 / 4) (-1 / 4) = 3 * t / 4 := by
  unfold locR; ring

/-- Against a rival at `5/4`, no location in `[−1, 2]` earns more than `3t/4`. -/
theorem ext_dev_vs_right {t c u : ℝ} (ht : 0 < t) (hu0 : -1 ≤ u) (hu1 : u ≤ 2) :
    fullLocPayoff t c u (5 / 4) ≤ 3 * t / 4 := by
  rcases lt_trichotomy u (5 / 4) with h | h | h
  · rw [ext_lt ht hu0 (by norm_num) h, ← ext_value]
    have := (ext_cubic (a := u) (b := 1 - 5 / 4) ht (by linarith)).1
    norm_num at this ⊢
    exact this
  · rw [h]; simp only [fullLocPayoff, lt_irrefl, ↓reduceIte]; positivity
  · rw [ext_gt ht (by norm_num) hu1 h]
    unfold locR
    have e1 : 0 ≤ u - 5 / 4 := by linarith
    have e2 : (3 + (1 - u) - 5 / 4) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
    have : (u - 5 / 4) * (3 + (1 - u) - 5 / 4) ^ 2 ≤ 3 / 4 * (3 / 2) ^ 2 :=
      mul_le_mul (by linarith) e2 (sq_nonneg _) (by norm_num)
    have e3 : t * (1 - (1 - u) - 5 / 4) * (3 + (1 - u) - 5 / 4) ^ 2 / 18 =
        t * ((u - 5 / 4) * (3 + (1 - u) - 5 / 4) ^ 2) / 18 := by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left this ht.le
    nlinarith

/-- Against a rival at `−1/4`, no location in `[−1, 2]` earns more than `3t/4`. -/
theorem ext_dev_vs_left {t c v : ℝ} (ht : 0 < t) (hv0 : -1 ≤ v) (hv1 : v ≤ 2) :
    fullLocPayoff t c v (-1 / 4) ≤ 3 * t / 4 := by
  rcases lt_trichotomy v (-1 / 4) with h | h | h
  · rw [ext_lt ht hv0 (by norm_num) h]
    unfold locR
    have e1 : 0 ≤ -1 / 4 - v := by linarith
    have e2 : (3 + v - (1 - -1 / 4)) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
    have : (-1 / 4 - v) * (3 + v - (1 - -1 / 4)) ^ 2 ≤ 3 / 4 * (3 / 2) ^ 2 :=
      mul_le_mul (by linarith) e2 (sq_nonneg _) (by norm_num)
    have e3 : t * (1 - v - (1 - -1 / 4)) * (3 + v - (1 - -1 / 4)) ^ 2 / 18 =
        t * ((-1 / 4 - v) * (3 + v - (1 - -1 / 4)) ^ 2) / 18 := by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left this ht.le
    nlinarith
  · rw [h]; simp only [fullLocPayoff, lt_irrefl, ↓reduceIte]; positivity
  · rw [ext_gt ht (by norm_num) hv1 h, ← ext_value]
    have := (ext_cubic (a := 1 - v) (b := -1 / 4) ht (by linarith)).1
    norm_num at this ⊢
    exact this

/-- In an equilibrium of the extended location game with `x < y`, the firms are at `−1/4` and
`5/4`. -/
theorem ext_ordered {t c x y : ℝ} (ht : 0 < t) (hx : -1 ≤ x) (hy : y ≤ 2) (hxy : x < y)
    (h1 : ∀ u, -1 ≤ u → u ≤ 2 → fullLocPayoff t c u y ≤ fullLocPayoff t c x y)
    (h2 : ∀ v, -1 ≤ v → v ≤ 2 → fullLocPayoff t c v x ≤ fullLocPayoff t c y x) :
    x = -1 / 4 ∧ y = 5 / 4 := by
  -- firm 1's best reply to `y` is `−(1 + (1 − y))/3`
  have e1 : x = -(1 + (1 - y)) / 3 := by
    by_contra hne
    have hd := h1 (-(1 + (1 - y)) / 3) (by linarith) (by linarith)
    rw [ext_lt ht (by linarith) hy (by linarith), ext_lt ht hx hy hxy] at hd
    have := (ext_cubic (a := x) (b := 1 - y) ht (by linarith)).2 hne
    linarith
  -- firm 2's best reply to `x` is `1 + (1 + x)/3`
  have e2 : 1 - y = -(1 + x) / 3 := by
    by_contra hne
    have hd := h2 (1 - -(1 + x) / 3) (by linarith) (by linarith)
    rw [ext_gt ht hx (by linarith) (by linarith), ext_gt ht hx hy hxy,
      show 1 - (1 - -(1 + x) / 3) = -(1 + x) / 3 by ring] at hd
    have := (ext_cubic (a := 1 - y) (b := x) ht (by linarith)).2 hne
    linarith
  constructor <;> linarith

/-- **Footnote 12(a)** (Tirole, §7.1.3, p. 286), corrected. Extend the city of d'Aspremont et
al. (quadratic costs, two-stage game) to the location space `[−1, 2]`, consumers still uniform
on `[0, 1]`; the stage-2 payoff is the equilibrium profit at prices (7.7)-(7.8)
(`footnote_7_12_a_price`: the UNIQUE stage-2 equilibrium for distinct locations, so no
selection is involved), and `0` at a common location. Then a pair of locations is an
equilibrium iff the firms are at `−1/4` and `5/4`: the analysis IS affected, and the
equilibrium locations lie outside the consumers' segment. -/
theorem footnote_7_12_a {t c : ℝ} (ht : 0 < t) (x y : Set.Icc (-1 : ℝ) 2) :
    IsNashPair (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v)
        (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v) x y ↔
      ((x : ℝ) = -1 / 4 ∧ (y : ℝ) = 5 / 4) ∨ ((x : ℝ) = 5 / 4 ∧ (y : ℝ) = -1 / 4) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [IsNashPair, Subtype.forall, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u, -1 ≤ u → u ≤ 2 → fullLocPayoff t c u y ≤ fullLocPayoff t c x y :=
      fun u a b => h1 u ⟨a, b⟩
    have h2' : ∀ v, -1 ≤ v → v ≤ 2 → fullLocPayoff t c v x ≤ fullLocPayoff t c y x :=
      fun v a b => h2 v ⟨a, b⟩
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact Or.inl (ext_ordered ht hx0 hy1 hlt h1' h2')
    · exfalso
      subst heq
      have h0 : fullLocPayoff t c x x = 0 := by simp [fullLocPayoff]
      rcases hx0.lt_or_eq with hpos | hm
      · have := h1' (-1) le_rfl (by norm_num)
        rw [ext_lt ht le_rfl hx1 hpos, h0] at this
        have : 0 < locR t (-1) (1 - x) := by
          unfold locR
          have : 0 < 1 + x := by linarith
          have e : t * (1 - -1 - (1 - x)) * (3 + -1 - (1 - x)) ^ 2 / 18 =
            t * (1 + x) * (1 + x) ^ 2 / 18 := by ring
          rw [e]; positivity
        linarith
      · have := h1' 2 (by norm_num) le_rfl
        rw [← hm] at this h0
        rw [ext_gt ht le_rfl le_rfl (by norm_num), h0] at this
        have : 0 < locR t (1 - 2) (-1) := by unfold locR; norm_num; positivity
        linarith
    · obtain ⟨e1, e2⟩ := ext_ordered ht hy0 hx1 hgt h2' h1'
      exact Or.inr ⟨e2, e1⟩
  · have v1 : fullLocPayoff t c (-1 / 4) (5 / 4) = 3 * t / 4 := by
      rw [ext_lt ht (by norm_num) (by norm_num) (by norm_num), ← ext_value]; norm_num
    have v2 : fullLocPayoff t c (5 / 4) (-1 / 4) = 3 * t / 4 := by
      rw [ext_gt ht (by norm_num) (by norm_num) (by norm_num), ← ext_value]; norm_num
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun u hu => v1 ▸ ext_dev_vs_right ht hu.1 hu.2,
        fun v hv => v2 ▸ ext_dev_vs_left ht hv.1 hv.2⟩
    · exact ⟨fun u hu => v2 ▸ ext_dev_vs_left ht hu.1 hu.2,
        fun v hv => v1 ▸ ext_dev_vs_right ht hv.1 hv.2⟩

/-- **Footnote 12(a)**, counterexample to the printed claim (Tirole, §7.1.3, p. 286). In the
extended city the maximal-differentiation locations `0, 1` are NOT an equilibrium: against a
rival at `1`, firm 1 earns `t/2` at `0` and `128t/243 > t/2` at `−1/3`. Within `[0, 1]` they
remain the equilibria (`claim_7_1_h_full`). -/
theorem footnote_7_12_a_not_extremes {t c : ℝ} (ht : 0 < t) :
    fullLocPayoff t c 0 1 = t / 2 ∧ fullLocPayoff t c (-1 / 3) 1 = 128 * t / 243 ∧
      t / 2 < 128 * t / 243 ∧
      ¬ IsNashPair (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v)
        (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v)
        ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩ := by
  refine ⟨?_, ?_, by linarith, fun h => ?_⟩
  · rw [ext_lt ht (by norm_num) (by norm_num) one_pos]; unfold locR; ring
  · rw [ext_lt ht (by norm_num) (by norm_num) (by norm_num)]; unfold locR; ring
  · rcases (footnote_7_12_a ht _ _).1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num at h1

end TIO.ProductDifferentiation
