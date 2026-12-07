/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import ORStrategicGames.BayesianExamples
import ORKnowledgeEquilibrium.Information

/-!
# Decision problems with information, and the puzzle of the hats (O&R §5.1.2-5.1.3, pp. 71-72)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5: the end of §5.1.2 (Exercise 71.2)
and §5.1.3 "An Illustrative Example: The Puzzle of the Hats".

* **Exercise 71.2.** An *act* for an information function `P` is `a : Ω → A` with
  `a ω' = a ω` whenever `ω' ∈ P ω` (`IsAct`); its value is the expected utility
  `∑ ω, prob ω * u (a ω, ω)` on a finite `Ω` (`actValue`). If `P'` is coarser than `P`
  (`IsCoarserInfo`: `P ω ⊆ P' ω`), every `P'`-act is a `P`-act, so a best `P'`-act is no better
  than a best `P`-act (`exercise_71_2`); best acts exist for finite `A` (`exists_isBestAct`); the
  gain can be strict (`exercise_71_2_strict`). Partitionality is not needed for the exercise; it
  is needed for the equivalent description of "coarser" by unions of cells (`claim_5_1_q`).
  The contrast with Exercise 28.2 (`claim_5_1_r`) is OR1's `exercise_28_2`.
* **The hats.** States are `c : Fin n → Bool` (`true` = white); `numWhite c` counts white hats.
  After `t - 1` silent counts the states still possible are those with at least `t` white hats,
  and individual `i`'s information is `hatInfo t i c` (agree with `c` off `i`, at least `t`
  whites). The event "i knows the colour of his hat" is `hatKnows P i` (`claim_5_1_v`).
  The core result `hatKnows_hatInfo_iff`: in a state with `k ≥ t` white hats, `i` knows his
  colour at stage `t` iff `t = k` and his hat is white. The book's recursion
  `Pᵢᵗ⁺¹(c) = Pᵢᵗ(c) \ Fᵗ` (with `Fᵗ` the states in which somebody raises a hand) is the process
  `hatProcess`, and `hatProcess_eq` shows it equals `hatInfo`. `claim_5_1_y` is the k-stage
  theorem: with `k ≥ 1` white hats nobody raises a hand at the counts `1, …, k - 1`, and at the
  count `k` exactly the white-hatted individuals do.

Departures: Exercise 71.2 is proved without partitionality and "best act" is made precise as a
maximiser (which exists for finite `A`); the book defines `Pᵢᵗ` only on states not yet excluded,
here it is defined on all states and coincides with the book's on them.
-/

namespace OR.KnowledgeEquilibrium

/-! ### Exercise 71.2: a decision problem with information (p. 71) -/

variable {Ω A : Type*}

/-- **Exercise 71.2** (O&R, p. 71). An *act* for the information function `P` is a function
`a : Ω → A` with `a ω = a ω'` whenever `ω' ∈ P ω` (the book's "whenever `ω ∈ P(ω)` and
`ω' ∈ P(ω)`"; the first conjunct is automatic under P1). -/
def IsAct (P : Ω → Set Ω) (a : Ω → A) : Prop :=
  ∀ ω ω', ω' ∈ P ω → a ω' = a ω

/-- **Exercise 71.2** (O&R, p. 71). The expected utility `E u(a(ω), ω)` of an act `a` for a
probability `prob` on a finite `Ω`. -/
def actValue [Fintype Ω] (prob : Ω → ℝ) (u : A × Ω → ℝ) (a : Ω → A) : ℝ :=
  ∑ ω, prob ω * u (a ω, ω)

/-- **Exercise 71.2** (O&R, p. 71). `P'` is *coarser* than `P` if `P ω ⊆ P' ω` for all `ω`. -/
def IsCoarserInfo (P' P : Ω → Set Ω) : Prop :=
  ∀ ω, P ω ⊆ P' ω

/-- **Exercise 71.2** (O&R, p. 71). A best act for `P`: an act maximising expected utility among
all acts for `P`. -/
def IsBestAct [Fintype Ω] (P : Ω → Set Ω) (prob : Ω → ℝ) (u : A × Ω → ℝ) (a : Ω → A) : Prop :=
  IsAct P a ∧ ∀ b, IsAct P b → actValue prob u b ≤ actValue prob u a

/-- **Exercise 71.2** (O&R, p. 71). Every act for a coarser information function is an act for
the finer one. -/
theorem isAct_of_coarser {P P' : Ω → Set Ω} (h : IsCoarserInfo P' P) {a : Ω → A}
    (ha : IsAct P' a) : IsAct P a :=
  fun ω ω' hm => ha ω ω' (h ω hm)

/-- **Exercise 71.2** (O&R, p. 71). If `P'` is coarser than `P`, the best act under `P'` is no
better than the best act under `P`. (Partitionality of `P` and `P'` is not needed.) -/
theorem exercise_71_2 [Fintype Ω] {P P' : Ω → Set Ω} (h : IsCoarserInfo P' P) (prob : Ω → ℝ)
    (u : A × Ω → ℝ) {a a' : Ω → A} (ha : IsBestAct P prob u a) (ha' : IsBestAct P' prob u a') :
    actValue prob u a' ≤ actValue prob u a :=
  ha.2 a' (isAct_of_coarser h ha'.1)

/-- **Exercise 71.2** (O&R, p. 71). With finitely many states and actions, a best act exists for
every information function (the constant acts are acts). -/
theorem exists_isBestAct [Fintype Ω] [Finite A] [Nonempty A] (P : Ω → Set Ω) (prob : Ω → ℝ)
    (u : A × Ω → ℝ) : ∃ a, IsBestAct P prob u a := by
  obtain ⟨x⟩ := ‹Nonempty A›
  have hne : ({a | IsAct P a} : Set (Ω → A)).Nonempty := ⟨fun _ => x, fun _ _ _ => rfl⟩
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ (actValue prob u) (Set.toFinite _) hne
  exact ⟨a, ha, fun b hb => hmax b hb⟩

/-- **Exercise 71.2** (O&R, p. 71), the coarsest case is an instance of the hypothesis: the
constant information function `fun _ => Set.univ` is coarser than every `P`. -/
theorem isCoarserInfo_univ (P : Ω → Set Ω) : IsCoarserInfo (fun _ => Set.univ) P :=
  fun _ _ _ => Set.mem_univ _

/-- **Exercise 71.2** (O&R, p. 71). The comparison can be strict: guessing a fair coin `ω` with
payoff `1` for a correct guess, full information (`P ω = {ω}`) gives value `1` with the best act
`id`, while every act under no information (`P ω = Ω`) gives value `1/2`. -/
theorem exercise_71_2_strict :
    IsCoarserInfo (fun _ => Set.univ) (fun ω : Bool => {ω}) ∧
      IsBestAct (fun ω : Bool => {ω}) (fun _ => 1 / 2)
        (fun p : Bool × Bool => if p.1 = p.2 then 1 else 0) id ∧
      actValue (fun _ => 1 / 2) (fun p : Bool × Bool => if p.1 = p.2 then 1 else 0) id = 1 ∧
      ∀ b : Bool → Bool, IsAct (fun _ => Set.univ) b →
        actValue (fun _ => 1 / 2) (fun p : Bool × Bool => if p.1 = p.2 then 1 else 0) b
          = 1 / 2 := by
  refine ⟨isCoarserInfo_univ _, ⟨fun ω ω' h => ?_, fun b _ => ?_⟩, ?_, fun b hb => ?_⟩
  · simp only [Set.mem_singleton_iff] at h
    simp [h]
  · simp only [actValue, Fintype.sum_bool, id, ite_true]
    split_ifs <;> norm_num
  · simp [actValue]
  · have hb' : b false = b true := hb true false (Set.mem_univ _)
    simp only [actValue, Fintype.sum_bool, hb']
    cases b true <;> norm_num

/-- **Claim** (O&R, §5.1.2, p. 71, in Exercise 71.2). For partitional `P` and `P'`,
`P ω ⊆ P' ω` for all `ω` iff each member of the partition induced by `P'` is a union of members
of the partition induced by `P`. -/
theorem claim_5_1_q {P P' : Ω → Set Ω} (hP : IsPartitional P) (hP' : IsPartitional P') :
    IsCoarserInfo P' P ↔ ∀ ω, ∃ S ⊆ Set.range P, P' ω = ⋃₀ S := by
  constructor
  · intro h ω
    refine ⟨P '' P' ω, Set.image_subset_range _ _, ?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨P x, ⟨x, hx, rfl⟩, hP.mem_self x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [← hP'.eq_of_mem hy]
      exact h y hxy
  · intro h ω
    obtain ⟨S, hS, hSeq⟩ := h ω
    have hω : ω ∈ ⋃₀ S := hSeq ▸ hP'.mem_self ω
    obtain ⟨B, hB, hωB⟩ := hω
    obtain ⟨y, rfl⟩ := hS hB
    rw [hP.eq_of_mem hωB, hSeq]
    exact Set.subset_sUnion_of_mem hB

/-- **Claim** (O&R, §5.1.2, p. 71). Contrast of Exercise 71.2 with Exercise 28.2: in a
single-person decision problem more information never hurts, but in a game it can. OR1's
`exercise_28_2`: in `moreInfoGame` player 2 is uninformed, and his equilibrium payoff is strictly
higher than in the equilibrium of each game in which he is informed of the state. -/
theorem claim_5_1_r :
    ∀ a, StrategicGames.moreInfoGame.IsNashEquilibrium a →
      ∀ (t : StrategicGames.moreInfoType 1) ω b,
        (StrategicGames.moreInfoComplete ω).IsNashEquilibrium b →
          StrategicGames.moreInfoU 1 (b, ω) <
            StrategicGames.pmfExpectation (StrategicGames.moreInfoGame.lottery 1 a t)
              (StrategicGames.moreInfoU 1) :=
  StrategicGames.exercise_28_2.2.2.2.2

/-! ### The puzzle of the hats (§5.1.3, pp. 71-72) -/

variable {n : ℕ}

/-- The number `|{i : cᵢ = W}|` of white hats in the configuration `c` (`true` = white). -/
def numWhite (c : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => c i = true).card

/-- Changing one hat from black to white adds one white hat. -/
theorem numWhite_update (c : Fin n → Bool) (i : Fin n) :
    numWhite (Function.update c i true) = numWhite (Function.update c i false) + 1 := by
  have hset : (Finset.univ.filter fun j => Function.update c i true j = true) =
      insert i (Finset.univ.filter fun j => Function.update c i false j = true) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hnot : i ∉ (Finset.univ.filter fun j => Function.update c i false j = true) := by
    simp
  rw [numWhite, numWhite, hset, Finset.card_insert_of_notMem hnot]

theorem numWhite_update_true {c : Fin n → Bool} {i : Fin n} (h : c i = false) :
    numWhite (Function.update c i true) = numWhite c + 1 := by
  have hc : Function.update c i false = c := by
    rw [← h]
    exact Function.update_eq_self i c
  rw [numWhite_update, hc]

theorem numWhite_update_false {c : Fin n → Bool} {i : Fin n} (h : c i = true) :
    numWhite c = numWhite (Function.update c i false) + 1 := by
  have hc : Function.update c i true = c := by
    rw [← h]
    exact Function.update_eq_self i c
  rw [← numWhite_update, hc]

/-- A configuration with at least one white hat has a white-hatted individual. -/
theorem exists_white_of_pos {c : Fin n → Bool} (hc : 1 ≤ numWhite c) : ∃ j, c j = true := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Every number `k ≤ n` of white hats occurs (the hypotheses of the hats theorems have
witnesses). -/
theorem exists_numWhite_eq {k : ℕ} (hk : k ≤ n) :
    ∃ c : Fin n → Bool, numWhite c = k := by
  refine ⟨fun i => decide (i.val < k), ?_⟩
  simp only [numWhite, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

/-- **Claim** (O&R, §5.1.3, p. 72). The set of states
`Ω = {c ∈ {B, W}ⁿ : |{i : cᵢ = W}| ≥ 1}` has `2ⁿ - 1` members. -/
theorem claim_5_1_t :
    (Finset.univ.filter fun c : Fin n → Bool => 1 ≤ numWhite c).card = 2 ^ n - 1 := by
  have hneg : (Finset.univ.filter fun c : Fin n → Bool => ¬ 1 ≤ numWhite c) =
      {fun _ => false} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_le,
      Nat.lt_one_iff, numWhite, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Bool.not_eq_true]
    exact ⟨fun h => funext fun i => h (x := i) trivial, fun h i _ => by simp [h]⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun c => 1 ≤ numWhite c)
  rw [hneg, Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hsum
  omega

/-- The information of individual `i` at stage `t` (after `t - 1` counts without a raised hand)
in state `c`: the configurations that agree with `c` except possibly at `i` and have at least
`t` white hats. Stage `1` is the book's `Pᵢ¹` on `Ω`. -/
def hatInfo (t : ℕ) (i : Fin n) (c : Fin n → Bool) : Set (Fin n → Bool) :=
  {c' | (∀ j, j ≠ i → c' j = c j) ∧ t ≤ numWhite c'}

/-- **Claim** (O&R, §5.1.3, p. 72). The event "`i` knows the colour of his hat" under the
information function `P`: `Eᵢ = {c : P(c) ⊆ {c : cᵢ = B} or P(c) ⊆ {c : cᵢ = W}}`, i.e. `i` knows
the event "black" or knows the event "white" (with `knowledgeFn` of (69.3)). -/
def hatKnows (P : (Fin n → Bool) → Set (Fin n → Bool)) (i : Fin n) : Set (Fin n → Bool) :=
  knowledgeFn P {c | c i = false} ∪ knowledgeFn P {c | c i = true}

/-- **Claim** (O&R, §5.1.3, p. 72). `c ∈ Eᵢ` iff `P(c) ⊆ {cᵢ = B}` or `P(c) ⊆ {cᵢ = W}`. -/
theorem claim_5_1_v (P : (Fin n → Bool) → Set (Fin n → Bool)) (i : Fin n) (c : Fin n → Bool) :
    c ∈ hatKnows P i ↔ P c ⊆ {c | c i = false} ∨ P c ⊆ {c | c i = true} :=
  Iff.rfl

theorem eq_update_of_agree {c c' : Fin n → Bool} {i : Fin n} (h : ∀ j, j ≠ i → c' j = c j) :
    c' = Function.update c i (c' i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, h j hj]

/-- `hatInfo t i c` is `{(c₋ᵢ, W), (c₋ᵢ, B)}` intersected with the states having at least `t`
white hats. -/
theorem hatInfo_eq (t : ℕ) (i : Fin n) (c : Fin n → Bool) :
    hatInfo t i c = {Function.update c i true, Function.update c i false} ∩
      {c' | t ≤ numWhite c'} := by
  ext c'
  simp only [hatInfo, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hag, ht⟩
    refine ⟨?_, ht⟩
    rw [eq_update_of_agree hag]
    cases c' i <;> simp
  · rintro ⟨hc' | hc', ht⟩ <;>
    · subst hc'
      exact ⟨fun j hj => Function.update_of_ne hj _ _, ht⟩

/-- The information function `hatInfo t i` satisfies P2 on all configurations. -/
theorem hatInfo_p2 (t : ℕ) (i : Fin n) : InfoP2 (hatInfo t i) := by
  intro c c' hc'
  ext d
  simp only [hatInfo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, ht⟩
    refine ⟨fun j hj => ?_, ht⟩
    rw [hd j hj, hc'.1 j hj]
  · rintro ⟨hd, ht⟩
    refine ⟨fun j hj => ?_, ht⟩
    rw [hd j hj, hc'.1 j hj]

theorem self_mem_hatInfo {t : ℕ} (i : Fin n) {c : Fin n → Bool} (ht : t ≤ numWhite c) :
    c ∈ hatInfo t i c :=
  ⟨fun _ _ => rfl, ht⟩

/-- The information function of stage `t`, restricted to the states not yet excluded
(`t ≤ numWhite c`), is partitional. -/
theorem hatInfo_isPartitional (t : ℕ) (i : Fin n) :
    IsPartitional (fun c : {c : Fin n → Bool // t ≤ numWhite c} =>
      Subtype.val ⁻¹' hatInfo t i c.1) := by
  refine IsPartitional.of_p1_p2 (fun c => self_mem_hatInfo i c.2) ?_
  intro c c' hc'
  change Subtype.val ⁻¹' hatInfo t i c'.1 = Subtype.val ⁻¹' hatInfo t i c.1
  rw [hatInfo_p2 t i c.1 c'.1 hc']

/-- **Claim** (O&R, §5.1.3, p. 72). The initial information function `Pᵢ¹`: if some `j ≠ i` has
a white hat then `Pᵢ¹(c) = {(c₋ᵢ, W), (c₋ᵢ, B)}`; if all others are black and `c ∈ Ω` then
`Pᵢ¹(c) = {c}`; so `Pᵢ¹(c)` has at most two members; and `Pᵢ¹` is partitional on `Ω`. -/
theorem claim_5_1_u (i : Fin n) :
    (∀ c : Fin n → Bool, (∃ j, j ≠ i ∧ c j = true) →
      hatInfo 1 i c = {Function.update c i true, Function.update c i false}) ∧
    (∀ c : Fin n → Bool, 1 ≤ numWhite c → (∀ j, j ≠ i → c j = false) → hatInfo 1 i c = {c}) ∧
    (∀ c : Fin n → Bool, (hatInfo 1 i c).ncard ≤ 2) ∧
    IsPartitional (fun c : {c : Fin n → Bool // 1 ≤ numWhite c} =>
      Subtype.val ⁻¹' hatInfo 1 i c.1) := by
  refine ⟨fun c ⟨j, hji, hj⟩ => ?_, fun c hc hall => ?_, fun c => ?_, hatInfo_isPartitional 1 i⟩
  · rw [hatInfo_eq, Set.inter_eq_left]
    have hpos : ∀ b, 1 ≤ numWhite (Function.update c i b) := by
      intro b
      refine Finset.card_pos.mpr ⟨j, ?_⟩
      simp [Function.update_of_ne hji, hj]
    intro d hd
    rcases hd with rfl | rfl
    · exact hpos true
    · exact hpos false
  · rw [hatInfo_eq]
    have hci : c i = true := by
      by_contra hne
      have hzero : numWhite c = 0 := by
        rw [numWhite, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        by_cases hj : j = i
        · subst hj
          simpa using hne
        · simp [hall j hj]
      omega
    have hup : Function.update c i true = c := by
      rw [← hci]
      exact Function.update_eq_self i c
    have hfalse : numWhite (Function.update c i false) = 0 := by
      rw [numWhite, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hall j hj]
    ext d
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hup]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hc⟩
  · rw [hatInfo_eq]
    calc (({Function.update c i true, Function.update c i false} : Set (Fin n → Bool)) ∩
          {c' | 1 ≤ numWhite c'}).ncard
        ≤ ({Function.update c i true, Function.update c i false} : Set (Fin n → Bool)).ncard :=
          Set.ncard_inter_le_ncard_left _ _ (Set.toFinite _)
      _ ≤ ({Function.update c i false} : Set (Fin n → Bool)).ncard + 1 :=
          Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]

/-- **The hats, core result** (O&R, §5.1.3, p. 72). In a state `c` with `k = numWhite c ≥ t`
white hats, individual `i` knows the colour of his hat at stage `t` iff `t = k` and his hat is
white. -/
theorem hatKnows_hatInfo_iff {t : ℕ} (i : Fin n) {c : Fin n → Bool} (ht : t ≤ numWhite c) :
    c ∈ hatKnows (hatInfo t i) i ↔ t = numWhite c ∧ c i = true := by
  have hself := self_mem_hatInfo i ht
  rw [claim_5_1_v]
  cases hci : c i
  · -- a black hat: the white alternative `(c₋ᵢ, W)` is still possible
    have hplus : Function.update c i true ∈ hatInfo t i c := by
      rw [hatInfo_eq]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [Set.mem_ofPred_eq, numWhite_update_true hci]
      omega
    simp only [Bool.false_eq_true, and_false, iff_false, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h hplus
      simp at this
    · have := h hself
      simp [hci] at this
  · have hsub : ¬ hatInfo t i c ⊆ {c | c i = false} := by
      intro h
      have := h hself
      simp [hci] at this
    simp only [hsub, false_or, and_true]
    constructor
    · intro h
      by_contra hne
      have hminus : Function.update c i false ∈ hatInfo t i c := by
        rw [hatInfo_eq]
        refine ⟨Or.inr rfl, ?_⟩
        have := numWhite_update_false hci
        simp only [Set.mem_ofPred_eq]
        omega
      have := h hminus
      simp at this
    · intro hk d hd
      rw [hatInfo_eq] at hd
      rcases hd with ⟨rfl | rfl, hd⟩
      · simp
      · have := numWhite_update_false hci
        simp only [Set.mem_ofPred_eq] at hd
        omega

/-- The event "individual `j` knows the colour of his hat" is self-evident for `j` at the
states not yet excluded: `Pⱼᵗ(c) ⊆ Eⱼ` iff `c ∈ Eⱼ` (the book writes `Pⱼ¹(c) ⊆ Eⱼ`). -/
theorem hatInfo_subset_hatKnows_iff {t : ℕ} (j : Fin n) {c : Fin n → Bool}
    (ht : t ≤ numWhite c) :
    hatInfo t j c ⊆ hatKnows (hatInfo t j) j ↔ c ∈ hatKnows (hatInfo t j) j := by
  constructor
  · intro h
    exact h (self_mem_hatInfo j ht)
  · intro h d hd
    change hatInfo t j d ⊆ _ ∨ hatInfo t j d ⊆ _
    rw [hatInfo_p2 t j c d hd]
    exact h

/-- **Claim** (O&R, §5.1.3, p. 72), stage 1. In a state `c ∈ Ω`, some individual `j` has
`Pⱼ¹(c) ⊆ Eⱼ` iff `c` has exactly one white hat; and then individual `i` knows the colour of his
hat iff his hat is the white one, so exactly he raises his hand. -/
theorem claim_5_1_w {c : Fin n → Bool} (hc : 1 ≤ numWhite c) :
    ((∃ j, hatInfo 1 j c ⊆ hatKnows (hatInfo 1 j) j) ↔ numWhite c = 1) ∧
      (numWhite c = 1 → ∀ i, hatInfo 1 i c ⊆ hatKnows (hatInfo 1 i) i ↔ c i = true) := by
  refine ⟨⟨fun ⟨j, hj⟩ => ?_, fun h1 => ?_⟩, fun h1 i => ?_⟩
  · rw [hatInfo_subset_hatKnows_iff j hc, hatKnows_hatInfo_iff j hc] at hj
    exact hj.1.symm
  · obtain ⟨j, hj⟩ := exists_white_of_pos (by omega : 1 ≤ numWhite c)
    refine ⟨j, ?_⟩
    rw [hatInfo_subset_hatKnows_iff j hc, hatKnows_hatInfo_iff j hc]
    exact ⟨h1.symm, hj⟩
  · rw [hatInfo_subset_hatKnows_iff i hc, hatKnows_hatInfo_iff i hc]
    exact ⟨fun h => h.2, fun h => ⟨h1.symm, h⟩⟩

/-- The set of states in which somebody raises a hand under the information functions `P`:
`{c : c ∈ Eⱼ for some j}`. -/
def hatRaised (P : Fin n → (Fin n → Bool) → Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {c | ∃ j, c ∈ hatKnows (P j) j}

/-- Among the states not yet excluded at stage `t ≥ 1`, somebody raises a hand exactly in the
states with `t` white hats: `Fᵗ = {c : |{i : cᵢ = W}| = t}`. -/
theorem hatRaised_hatInfo {t : ℕ} (ht : 1 ≤ t) {c : Fin n → Bool} (hc : t ≤ numWhite c) :
    c ∈ hatRaised (hatInfo t) ↔ numWhite c = t := by
  constructor
  · rintro ⟨j, hj⟩
    exact ((hatKnows_hatInfo_iff j hc).mp hj).1.symm
  · intro hk
    obtain ⟨j, hj⟩ := exists_white_of_pos (by omega : 1 ≤ numWhite c)
    exact ⟨j, (hatKnows_hatInfo_iff j hc).mpr ⟨hk.symm, hj⟩⟩

/-- The book's update rule: after a count `t ≥ 1` without a raised hand every individual learns
that the state is not in `Fᵗ`, `Pᵢᵗ⁺¹(c) = Pᵢᵗ(c) \ Fᵗ`. -/
theorem hatInfo_succ {t : ℕ} (ht : 1 ≤ t) (i : Fin n) (c : Fin n → Bool) :
    hatInfo (t + 1) i c = hatInfo t i c \ hatRaised (hatInfo t) := by
  ext d
  constructor
  · rintro ⟨hag, hd⟩
    refine ⟨⟨hag, by omega⟩, fun hr => ?_⟩
    have := (hatRaised_hatInfo ht (by omega : t ≤ numWhite d)).mp hr
    omega
  · rintro ⟨⟨hag, hd⟩, hr⟩
    refine ⟨hag, ?_⟩
    by_contra hlt
    exact hr ((hatRaised_hatInfo ht hd).mpr (by omega))

/-- The information process of the puzzle, as the book defines it: at the first count
(`m = 0`) individual `i` has `Pᵢ¹`; after the count `m + 1` without a raised hand,
`Pᵢᵐ⁺²(c) = Pᵢᵐ⁺¹(c) \ Fᵐ⁺¹`, where `Fᵐ⁺¹` is the set of states in which somebody raises a hand
at that count. So `hatProcess m` is the information at the count `m + 1`. -/
def hatProcess (n : ℕ) : ℕ → Fin n → (Fin n → Bool) → Set (Fin n → Bool)
  | 0 => fun i c => hatInfo 1 i c
  | m + 1 => fun i c => hatProcess n m i c \ hatRaised (hatProcess n m)

/-- The process of the book is `hatInfo`: at the count `m + 1` the information is
`hatInfo (m + 1)`. -/
theorem hatProcess_eq (m : ℕ) : hatProcess n m = hatInfo (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i c
    simp only [hatProcess, ih]
    exact (hatInfo_succ (by omega) i c).symm

/-- **Claim** (O&R, §5.1.3, p. 72), stage 2. For `c ∉ F¹` (at least two white hats):
`Pᵢ²(c) = Pᵢ¹(c) \ F¹`; `Pᵢ²(c) = {c}` if `cᵢ = W` and exactly one other hat is white, and
`Pᵢ²(c) = Pᵢ¹(c)` otherwise; in states with exactly two white hats exactly the two white-hatted
individuals know their colour at stage 2; `F² = {c : exactly two white hats}` among the states
not excluded; and `Pᵢ³(c) = Pᵢ²(c) \ F²`. -/
theorem claim_5_1_x (i : Fin n) {c : Fin n → Bool} (hc : 2 ≤ numWhite c) :
    hatProcess n 1 i c = hatInfo 1 i c \ hatRaised (hatInfo 1) ∧
    (numWhite c = 2 ∧ c i = true → hatProcess n 1 i c = {c}) ∧
    (¬ (numWhite c = 2 ∧ c i = true) → hatProcess n 1 i c = hatProcess n 0 i c) ∧
    (numWhite c = 2 → (c ∈ hatKnows (hatProcess n 1 i) i ↔ c i = true)) ∧
    (c ∈ hatRaised (hatProcess n 1) ↔ numWhite c = 2) ∧
    hatProcess n 2 i c = hatProcess n 1 i c \ hatRaised (hatProcess n 1) := by
  have h1 : hatProcess n 1 = hatInfo 2 := hatProcess_eq 1
  have h0 : hatProcess n 0 = hatInfo 1 := hatProcess_eq 0
  refine ⟨by rw [h1]; exact hatInfo_succ le_rfl i c, fun ⟨hk, hci⟩ => ?_, fun hnot => ?_,
    fun hk => ?_, ?_, rfl⟩
  · rw [h1, hatInfo_eq]
    have := numWhite_update_false hci
    have hup : Function.update c i true = c := by
      rw [← hci]
      exact Function.update_eq_self i c
    ext d
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hup]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hc⟩
  · rw [h1, h0, hatInfo_eq, hatInfo_eq]
    ext d
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hw⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hw⟩
      refine ⟨hd, ?_⟩
      rcases hd with rfl | rfl
      · cases hci : c i
        · rw [numWhite_update_true hci]
          omega
        · have hup : Function.update c i true = c := by
            rw [← hci]
            exact Function.update_eq_self i c
          rw [hup]
          exact hc
      · cases hci : c i
        · have hup : Function.update c i false = c := by
            rw [← hci]
            exact Function.update_eq_self i c
          rw [hup]
          exact hc
        · have := numWhite_update_false hci
          have : numWhite c ≠ 2 := fun h2 => hnot ⟨h2, hci⟩
          omega
  · rw [h1, hatKnows_hatInfo_iff i hc]
    exact ⟨fun h => h.2, fun h => ⟨hk.symm, h⟩⟩
  · rw [h1]
    exact hatRaised_hatInfo (by norm_num) hc

/-- **Claim** (O&R, §5.1.3, p. 72): "if `k` hats are white then no one raises a hand until the
observer counts `k`, at which point the `k` individuals with white hats do so". For any number
`n` of individuals and any state `c` with `k ≥ 1` white hats: at every count `m + 1 < k` nobody
knows the colour of his hat under the book's information process, and at the count `k` exactly
the individuals with white hats know it. -/
theorem claim_5_1_y {c : Fin n → Bool} {k : ℕ} (hk : numWhite c = k) (hk1 : 1 ≤ k) :
    (∀ m, m + 1 < k → ∀ i, c ∉ hatKnows (hatProcess n m i) i) ∧
      ∀ i, c ∈ hatKnows (hatProcess n (k - 1) i) i ↔ c i = true := by
  refine ⟨fun m hm i hi => ?_, fun i => ?_⟩
  · rw [hatProcess_eq] at hi
    have := (hatKnows_hatInfo_iff i (by omega : m + 1 ≤ numWhite c)).mp hi
    omega
  · rw [hatProcess_eq, Nat.sub_add_cancel hk1, hatKnows_hatInfo_iff i (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨hk.symm, h⟩⟩

/-- **Claim** (O&R, §5.1.3, p. 72), the answer to the puzzle: with `k ≥ 1` white hats the first
count at which somebody raises a hand is `k`. -/
theorem claim_5_1_y_first {c : Fin n → Bool} {k : ℕ} (hk : numWhite c = k) (hk1 : 1 ≤ k) :
    c ∈ hatRaised (hatProcess n (k - 1)) ∧ ∀ m, m + 1 < k → c ∉ hatRaised (hatProcess n m) := by
  obtain ⟨hbefore, hat⟩ := claim_5_1_y hk hk1
  refine ⟨?_, fun m hm ⟨j, hj⟩ => hbefore m hm j hj⟩
  obtain ⟨j, hj⟩ := exists_white_of_pos (by omega : 1 ≤ numWhite c)
  exact ⟨j, (hat j).mpr hj⟩

end OR.KnowledgeEquilibrium
