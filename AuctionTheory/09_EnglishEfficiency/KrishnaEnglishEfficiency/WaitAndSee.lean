/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.PrivateBidders
import KrishnaEnglishEfficiency.ValuationExamples
import Mathlib.Tactic.FinCases

/-!
# Example 9.3: an efficient equilibrium without break-even conditions

Krishna, *Auction Theory*, p. 142. Bidders are numbered from `0`. The values are
`v_1 = x_1 + (2/3) x_2 + (2/3) x_3`, `v_2 = x_2` and `v_3 = x_3`, with signals in `[0, 1]`.

* `example_9_3_no_break_even`: the average crossing condition fails, and the break-even conditions
  have no solution at any price `p > 0`.
* `example_9_3`: the wait-and-see strategy of bidder 1, with bidders 2 and 3 dropping out at their
  values, is an efficient ex post equilibrium. While all are active, bidder 1 stays until the price
  `2`; after an exit at `p` he stays until `3 x_1 + 2 p`.
* `example_9_3_printed`, `example_9_3_printed_false`: the book lets bidder 1 leave at the price `1`
  while all are active, and caps the second price at `1`. This works if `x_2, x_3 < 1`, but it is
  neither efficient nor an equilibrium at the signals `(1, 1, 1)`.
-/

namespace Krishna.EnglishEfficiency

/-! ### One round with a single leaver -/

/-- If one active bidder plans to leave before all other active bidders, he is the only one to
leave. -/
theorem leavers_eq_singleton {ι : Type*} {s : ι → ExitPlan ι} {σ : ClockState ι} {l : ι}
    (hl : l ∈ σ.active) (h : ∀ i ∈ σ.active, i ≠ l → plannedExit s σ l < plannedExit s σ i) :
    leavers s σ = {l} ∧ nextExit s σ = plannedExit s σ l := by
  obtain ⟨m, hm⟩ := leavers_nonempty s (σ := σ) ⟨l, hl⟩
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  have hle := nextExit_le s hl
  have hml : m = l := by
    by_contra hne
    linarith [h m hm1 hne]
  rw [hml] at hm2
  refine ⟨?_, hm2.symm⟩
  ext i
  rw [leavers, Finset.mem_filter, Finset.mem_singleton, ← hm2]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact absurd h2 (h i h1 hne).ne'
  · rintro rfl
    exact ⟨hl, rfl⟩

/-! ### The valuations -/

/-- The valuations of Example 9.3 (Krishna, p. 142). -/
noncomputable def waitValuations : Valuations (Fin 3) :=
  Valuations.linear ![![1, 2/3, 2/3], ![0, 1, 0], ![0, 0, 1]] (fun _ => 1) (fun _ => one_pos)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (fun i => by fin_cases i <;> simp)

/-- The formulas of Example 9.3. -/
theorem waitValuations_v (x : Fin 3 → ℝ) :
    waitValuations.v 0 x = x 0 + 2/3 * x 1 + 2/3 * x 2 ∧ waitValuations.v 1 x = x 1 ∧
      waitValuations.v 2 x = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [waitValuations, Valuations.linear, Fin.sum_univ_three]

/-- The values in terms of the names `k`, `l` of bidders 2 and 3 in either order. -/
theorem waitValuations_v' (x : Fin 3 → ℝ) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) :
    waitValuations.v 0 x = x 0 + 2/3 * x k + 2/3 * x l ∧ waitValuations.v k x = x k := by
  obtain ⟨h1, h2, h3⟩ := waitValuations_v x
  fin_cases k <;> fin_cases l <;> simp_all
  ring

/-- **Example 9.3, the break-even conditions** (Krishna, p. 142). The average crossing condition is
violated. There is no solution of the break-even conditions at any price `p > 0`: equal values
require `x_1 = -p / 3`. -/
theorem example_9_3_no_break_even :
    ¬ waitValuations.AverageCrossing ∧
      ∀ p : ℝ, 0 < p → ¬ ∃ z ∈ waitValuations.box, ∀ i, waitValuations.v i z = p := by
  constructor
  · intro h
    have := h Finset.univ 0 waitValuations.zero_mem
      (fun l _ k => by rw [waitValuations.v_zero, waitValuations.v_zero]) 0 (Finset.mem_univ 0) 1
      (Finset.mem_univ 1) (by decide)
    rw [lt_average_iff Finset.univ_nonempty, Fin.sum_univ_three] at this
    simp only [waitValuations, Valuations.linear, Finset.card_univ, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    norm_num at this
  · rintro p hp ⟨z, hz, h⟩
    obtain ⟨h1, h2, h3⟩ := waitValuations_v z
    rw [h] at h1 h2 h3
    have := hz.1 0
    simp only [Pi.zero_apply] at this
    linarith

/-! ### Wait-and-see plans -/

/-- The plans of Example 9.3 at the signals `x`. Bidders 2 and 3 leave at their values. Bidder 1
plans to leave at `K`, which exceeds these values, while all are active. When only bidder `k` is
left with him and `l` has left at `x_l`, his plan compares with `x_k` as `3 x_1 + 2 x_l` does. -/
structure WaitPlans (x : Fin 3 → ℝ) (s : Fin 3 → ExitPlan (Fin 3)) : Prop where
  private_plan : ∀ k, k ≠ 0 → s k = fun _ _ => x k
  wait : ∀ k, k ≠ 0 → x k < s 0 Finset.univ 0
  see : ∀ k l, k ≠ 0 → l ≠ 0 → k ≠ l → ∀ q : Fin 3 → ℝ, q l = x l → q 0 = 0 → q k = 0 →
    (x k < s 0 {0, k} q ↔ x k < 3 * x 0 + 2 * x l) ∧
      (s 0 {0, k} q < x k ↔ 3 * x 0 + 2 * x l < x k)

/-- Among bidders 2 and 3 the one with the lower value does not win. -/
theorem WaitPlans.lower_loses {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hlt : x l < x k) :
    leavers s (clockInit (Fin 3)) = {l} ∧ nextExit s (clockInit (Fin 3)) = x l ∧
      ¬ IsOver s (clockInit (Fin 3)) := by
  have hkl : k ≠ l := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hpl : ∀ i, i ≠ 0 → plannedExit s (clockInit (Fin 3)) i = x i := fun i hi => by
    rw [plannedExit, hs.private_plan i hi]; exact max_eq_left (hx i)
  have hp0 : x l < plannedExit s (clockInit (Fin 3)) 0 :=
    (hs.wait l hl).trans_le (le_max_left _ _)
  have h := leavers_eq_singleton (s := s) (σ := clockInit (Fin 3)) (Finset.mem_univ l)
    fun i _ hi => by
      rw [hpl l hl]
      by_cases hi0 : i = 0
      · rw [hi0]; exact hp0
      · rw [hpl i hi0]
        have : i = k := by omega
        rw [this]; exact hlt
  refine ⟨h.1, h.2.trans (hpl l hl), ?_⟩
  rintro (h1 | h1)
  · have : (clockInit (Fin 3)).active.card = 3 := rfl
    omega
  · rw [h.1] at h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton] at h2
    exact absurd h2 (by decide)

/-- Bidder 1 does not win when his value is below that of bidder 2 or bidder 3. -/
theorem WaitPlans.zero_loses {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) (hle : x l ≤ x k)
    (hv : waitValuations.v 0 x < x k) : 0 ∉ winners s := by
  rw [(waitValuations_v' x hk hl hkl).1] at hv
  have h0 := hx 0
  have h1 := hx k
  simp only [Pi.zero_apply] at h0 h1
  have hlt : x l < x k := by linarith
  obtain ⟨e1, e2, e3⟩ := hs.lower_loses hx hk hl hlt
  have hst : clockStage s 1 = clockStep s (clockInit (Fin 3)) := clockStage_succ s 0
  rw [clockStep_not_over e3, e1, e2] at hst
  have hact : (Finset.univ : Finset (Fin 3)) \ {l} = {0, k} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert]
    omega
  set σ := clockStage s 1 with hσ
  have hA : σ.active = {0, k} := by rw [hst]; exact hact
  have hq : ∀ i, σ.exits i = if i = l then x l else 0 := by
    intro i; rw [hst]; simp [clockInit]
  have hcl : σ.clock = x l := by rw [hst]
  have hpk : plannedExit s σ k = x k := by
    rw [plannedExit, hs.private_plan k hk, hcl]; exact max_eq_left hle
  have hp0 : plannedExit s σ 0 < x k := by
    rw [plannedExit, hcl, hA]
    refine max_lt (((hs.see k l hk hl hkl σ.exits ?_ ?_ ?_).2).2 (by linarith)) hlt
    · rw [hq]; simp
    · rw [hq]; simp [hl.symm]
    · rw [hq]; simp [hkl]
  have h := leavers_eq_singleton (s := s) (σ := σ) (l := 0) (by rw [hA]; simp) fun i hi hi0 => by
    rw [hA] at hi
    have : i = k := by simpa [hi0] using hi
    rw [this, hpk]; exact hp0
  refine notMem_winners (n := 1) (by rw [← hσ, h.1]; simp) ?_
  rw [← hσ]
  have hcard : σ.active.card = 2 := by rw [hA]; exact Finset.card_pair hk.symm
  rintro (h1 | h1)
  · omega
  · rw [h.1] at h1
    rw [← h1] at hcard
    simp at hcard

/-- Bidder 1 wins alone when his value exceeds the others'. -/
theorem WaitPlans.zero_wins {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) (hv : ∀ k, k ≠ 0 → x k < waitValuations.v 0 x) : winners s = {0} := by
  have hreg : RegularPlans {0} x s :=
    regularPlans_const fun i hi => hs.private_plan i (by simpa using hi)
  refine hreg.wins hx fun A q hA h0 hq hq0 _ t _ hex => ?_
  obtain ⟨k, hk, rfl⟩ := hex
  obtain ⟨hkA, hk0⟩ := Finset.mem_sdiff.1 hk
  have hk0 : k ≠ 0 := by simpa using hk0
  by_cases hun : A = Finset.univ
  · have : q = 0 := by
      funext i; exact hq0 i (hun ▸ Finset.mem_univ i)
    rw [hun, this]
    exact hs.wait k hk0
  · obtain ⟨l, hl⟩ : ∃ l, l ∉ A := by
      by_contra h
      push Not at h
      exact hun (Finset.eq_univ_iff_forall.2 h)
    have hl0 : l ≠ 0 := fun h => hl (h ▸ h0)
    have hkl : k ≠ l := fun h => hl (h ▸ hkA)
    have hA2 : A = {0, k} := by
      ext i
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        have : i ≠ l := fun h => hl (h ▸ hi)
        omega
      · rintro (rfl | rfl)
        · exact h0
        · exact hkA
    rw [hA2]
    refine ((hs.see k l hk0 hl0 hkl q (hq l hl) (hq0 0 h0) (hq0 k hkA)).1).2 ?_
    have := hv k hk0
    rw [(waitValuations_v' x hk0 hl0 hkl).1] at this
    linarith

/-- Wait-and-see plans allot the object to a bidder with a maximal value. -/
theorem WaitPlans.maximal {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : 0 ≤ x) {i : Fin 3} (hi : i ∈ winners s) : IsMaximal waitValuations.v x i := by
  have hval : ∀ k, k ≠ 0 → waitValuations.v k x = x k := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := waitValuations_v x
    fin_cases k
    · exact absurd rfl hk
    · exact h2
    · exact h3
  by_cases hi0 : i = 0
  · subst hi0
    intro k
    by_cases hk : k = 0
    · rw [hk]
    rw [hval k hk]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨l, hl, hkl⟩ : ∃ l : Fin 3, l ≠ 0 ∧ k ≠ l := by
      fin_cases k
      · exact absurd rfl hk
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    rcases le_total (x l) (x k) with h | h
    · exact hs.zero_loses hx hk hl hkl h hlt hi
    · exact hs.zero_loses hx hl hk hkl.symm h (hlt.trans_le h) hi
  · intro k
    rw [hval i hi0]
    have hother : ∀ l, l ≠ 0 → x l ≤ x i := by
      intro l hl
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨e1, -, e3⟩ := hs.lower_loses hx hl hi0 hlt
      exact notMem_winners (n := 0) (by rw [clockStage_zero, e1]; simp)
        (by rw [clockStage_zero]; exact e3) hi
    by_cases hk : k = 0
    · subst hk
      by_contra hlt
      rw [not_le] at hlt
      have := hs.zero_wins hx fun l hl => (hother l hl).trans_lt hlt
      rw [this] at hi
      exact hi0 (by simpa using hi)
    · rw [hval k hk]; exact hother k hk

/-- No plan is better for bidder 1 than to wait and see. -/
theorem WaitPlans.optimal {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)} (hs : WaitPlans x s)
    (hx : x ∈ waitValuations.box) (i : Fin 3) (d : ExitPlan (Fin 3)) :
    englishPayoff waitValuations x (Function.update s i d) i ≤ englishPayoff waitValuations x s i
      := by
  have hx0 : (0 : Fin 3 → ℝ) ≤ x := hx.1
  by_cases hi0 : i = 0
  swap
  · have hv : waitValuations.v i x = x i := by
      obtain ⟨-, h2, h3⟩ := waitValuations_v x
      fin_cases i
      · exact absurd rfl hi0
      · exact h2
      · exact h3
    exact stay_until_value_optimal waitValuations (hx0 i) hv (hs.private_plan i hi0) d
  subst hi0
  obtain ⟨k, l, hk, hl, hkl, hle⟩ : ∃ k l : Fin 3, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ x l ≤ x k := by
    rcases le_total (x 1) (x 2) with h | h
    · exact ⟨2, 1, by decide, by decide, by decide, h⟩
    · exact ⟨1, 2, by decide, by decide, by decide, h⟩
  have hprice : ∀ s' : Fin 3 → ExitPlan (Fin 3), (∀ i, i ≠ 0 → s' i = s i) → 0 ∈ winners s' →
      salePrice s' = x k := by
    intro s' hs' hw
    have hreg : RegularPlans {0} x s' := regularPlans_const fun i hi => by
      have hi' : i ≠ 0 := by simpa using hi
      rw [hs' i hi', hs.private_plan i hi']
    obtain ⟨h1, m, hm, h2⟩ := hreg.price hx0 (by simp) hw
    refine le_antisymm ?_ (h1 k hk)
    rw [h2]
    have : m = k ∨ m = l := by omega
    rcases this with rfl | rfl
    · exact le_rfl
    · exact hle
  have hnn : 0 ≤ englishPayoff waitValuations x s 0 := by
    by_cases hw : 0 ∈ winners s
    · simp only [englishPayoff, hw, ↓reduceIte]
      rw [hprice s (fun _ _ => rfl) hw]
      refine div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _)
      by_contra hlt
      exact hs.zero_loses hx0 hk hl hkl hle (not_le.1 hlt) hw
    · simp only [englishPayoff, hw, ↓reduceIte, le_refl]
  by_cases hw : 0 ∈ winners (Function.update s 0 d)
  swap
  · refine le_trans (le_of_eq ?_) hnn
    simp only [englishPayoff, hw, ↓reduceIte]
  have hp' := hprice _ (fun i hi => Function.update_of_ne hi d s) hw
  by_cases hv : waitValuations.v 0 x ≤ x k
  · refine le_trans ?_ hnn
    simp only [englishPayoff, hw, ↓reduceIte]
    rw [hp']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  · rw [not_le] at hv
    have hwin := hs.zero_wins hx0 fun m hm => by
      have : m = k ∨ m = l := by omega
      rcases this with rfl | rfl
      · exact hv
      · exact hle.trans_lt hv
    have hw0 : 0 ∈ winners s := by rw [hwin]; simp
    simp only [englishPayoff, hw, hw0, ↓reduceIte]
    rw [hp', hprice s (fun _ _ => rfl) hw0, hwin, Finset.card_singleton, Nat.cast_one, div_one]
    refine div_le_self (by linarith) ?_
    exact_mod_cast Finset.card_pos.2 ⟨0, hw⟩

/-! ### Example 9.3 -/

/-- The wait-and-see equilibrium of Example 9.3 (Krishna, p. 142). Bidders 2 and 3 leave at their
values. Bidder 1 stays until the price `2`, which is never reached, while all are active; after an
exit at the price `p` he stays until `3 x_1 + 2 p`. (The exit prices of active bidders are recorded
as `0`.) -/
noncomputable def waitAndSee (i : Fin 3) (t : ℝ) : ExitPlan (Fin 3) := fun A q =>
  if i = 0 then if A = Finset.univ then 2 else 3 * t + 2 * (q 1 + q 2) else t

/-- The strategies as printed: bidder 1 stays until the price `1` while all are active, and then
until `min {3 x_1 + 2 p, 1}`. -/
noncomputable def waitAndSeePrinted (i : Fin 3) (t : ℝ) : ExitPlan (Fin 3) := fun A q =>
  if i = 0 then if A = Finset.univ then 1 else min (3 * t + 2 * (q 1 + q 2)) 1 else t

/-- The two active bidders `0` and `k` are not all bidders. -/
theorem pair_ne_univ (k : Fin 3) : ({0, k} : Finset (Fin 3)) ≠ Finset.univ := by
  revert k; decide

/-- The recorded exit prices add up to that of the bidder who left. -/
theorem exits_add {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) {q : Fin 3 → ℝ} {y : ℝ}
    (h1 : q l = y) (h2 : q k = 0) : q 1 + q 2 = y := by
  fin_cases k <;> fin_cases l <;> simp_all

/-- **Example 9.3** (Krishna, p. 142). The wait-and-see strategies form an efficient ex post
equilibrium of the English auction, although the break-even conditions have no solution
(`example_9_3_no_break_even`). -/
theorem example_9_3 :
    IsExPostEquilibrium waitValuations waitAndSee ∧ IsEfficient waitValuations waitAndSee := by
  have key : ∀ x ∈ waitValuations.box, WaitPlans x (plansAt waitAndSee x) := by
    intro x hx
    refine ⟨fun k hk => ?_, fun k _ => ?_, fun k l hk hl hkl q h1 _ h3 => ?_⟩
    · funext A q; simp only [plansAt, waitAndSee, hk, ↓reduceIte]
    · have : x k ≤ 1 := hx.2 k
      simp only [plansAt, waitAndSee, ↓reduceIte]
      linarith
    · simp only [plansAt, waitAndSee, pair_ne_univ, ↓reduceIte]
      rw [exits_add hk hl hkl h1 h3]
      exact ⟨Iff.rfl, Iff.rfl⟩
  exact ⟨fun x hx i d => (key x hx).optimal hx i d, fun x hx i hi => (key x hx).maximal hx.1 hi⟩

/-- **Example 9.3 with the printed strategies** (Krishna, p. 142). They are optimal against each
other, and the outcome is efficient, at all signals with `x_2 < 1` and `x_3 < 1`. -/
theorem example_9_3_printed {x : Fin 3 → ℝ} (hx : x ∈ waitValuations.box) (h1 : x 1 < 1)
    (h2 : x 2 < 1) :
    (∀ i d, englishPayoff waitValuations x (Function.update (plansAt waitAndSeePrinted x) i d) i ≤
      englishPayoff waitValuations x (plansAt waitAndSeePrinted x) i) ∧
      ∀ i ∈ winners (plansAt waitAndSeePrinted x), IsMaximal waitValuations.v x i := by
  have hlt : ∀ k : Fin 3, k ≠ 0 → x k < 1 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact h1
    · exact h2
  have key : WaitPlans x (plansAt waitAndSeePrinted x) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k l hk hl hkl q h1 _ h3 => ?_⟩
    · funext A q; simp only [plansAt, waitAndSeePrinted, hk, ↓reduceIte]
    · simp only [plansAt, waitAndSeePrinted, ↓reduceIte]
      exact hlt k hk
    · simp only [plansAt, waitAndSeePrinted, pair_ne_univ, ↓reduceIte]
      rw [exits_add hk hl hkl h1 h3]
      exact ⟨⟨fun h => (lt_min_iff.1 h).1, fun h => lt_min h (hlt k hk)⟩,
        ⟨fun h => (min_lt_iff.1 h).resolve_right (not_lt.2 (hlt k hk).le),
          fun h => min_lt_of_left_lt h⟩⟩
  exact ⟨fun i d => key.optimal hx i d, fun i hi => key.maximal hx.1 hi⟩

/-- **Example 9.3 is false as printed at the highest signals** (Krishna, p. 142). At `(1, 1, 1)` the
printed strategies let all three bidders leave at the price `1`. The object may go to bidder 2,
whose value is `1`, although bidder 1 has the value `7/3`; and bidder 1 would gain by staying. -/
theorem example_9_3_printed_false :
    ¬ IsEfficient waitValuations waitAndSeePrinted ∧
      ¬ IsExPostEquilibrium waitValuations waitAndSeePrinted := by
  set x : Fin 3 → ℝ := fun _ => 1 with hxdef
  have hx : x ∈ waitValuations.box := ⟨fun _ => zero_le_one, fun _ => le_rfl⟩
  set s := plansAt waitAndSeePrinted x with hs
  have hpl : ∀ i, plannedExit s (clockInit (Fin 3)) i = 1 := by
    intro i
    have : s i Finset.univ 0 = 1 := by simp [hs, plansAt, waitAndSeePrinted, hxdef]
    change max (s i Finset.univ 0) 0 = 1
    rw [this]; exact max_eq_left zero_le_one
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  have hnext : nextExit s (clockInit (Fin 3)) = 1 := by
    obtain ⟨m, hm⟩ := leavers_nonempty s (σ := clockInit (Fin 3)) hne
    rw [← (Finset.mem_filter.1 hm).2, hpl]
  have hlv : leavers s (clockInit (Fin 3)) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => (hpl i).trans hnext.symm
  have ho : IsOver s (clockStage s 0) := Or.inr hlv
  have hw : winners s = Finset.univ := winners_eq_of_over ho
  have hcard : ¬ (clockStage s 0).active.card ≤ 1 := by
    change ¬ (Finset.univ : Finset (Fin 3)).card ≤ 1; decide
  have hp : salePrice s = 1 := by
    rw [salePrice_eq_of_over ho]
    simp only [hcard, ↓reduceIte]
    exact hnext
  have hv0 : waitValuations.v 0 x = 7/3 := by
    rw [(waitValuations_v x).1]; norm_num [hxdef]
  have hv1 : waitValuations.v 1 x = 1 := (waitValuations_v x).2.1
  constructor
  · intro h
    have := h x hx 1 (by rw [← hs, hw]; exact Finset.mem_univ 1) 0
    rw [hv0, hv1] at this
    norm_num at this
  · intro h
    have h1 := h x hx 0 fun _ _ => 2
    rw [← hs] at h1
    set s' := Function.update s 0 fun _ _ => (2 : ℝ) with hs'
    have hreg : RegularPlans {0} x s' := regularPlans_const fun i hi => by
      have hi' : i ≠ 0 := by simpa using hi
      rw [hs', Function.update_of_ne hi']
      funext A q
      simp only [hs, plansAt, waitAndSeePrinted, hi', ↓reduceIte]
    have hwin : winners s' = {0} := hreg.wins (fun _ => zero_le_one) fun A q _ _ _ _ _ t _ hex => by
      obtain ⟨i, -, rfl⟩ := hex
      rw [hs', Function.update_self]
      exact one_lt_two
    have h0 : (0 : Fin 3) ∈ winners s' := by rw [hwin]; simp
    obtain ⟨-, k, -, hk⟩ := hreg.price (fun _ => zero_le_one) (by simp) h0
    have h0' : (0 : Fin 3) ∈ winners s := by rw [hw]; exact Finset.mem_univ 0
    simp only [englishPayoff, h0, h0', ↓reduceIte] at h1
    rw [hk, hwin, hp, hw, hv0] at h1
    simp only [hxdef, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1

end Krishna.EnglishEfficiency
