/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.IteratedDominance
import ORPerfectInformation.B114Certificate

/-!
# Exercise 114.1 for every order of elimination (O&R §6.6, p. 114)

Osborne and Rubinstein, *A Course in Game Theory*, §6.6 (§6.6.2, forward induction), Exercise
114.1 (p. 114): player 1 may burn a dollar, then player 2 (having observed her choice) may burn
a dollar, then they play BoS. `IteratedDominance` gives one order of O&R's iterated elimination
of weakly dominated actions (claim 4.3 (d) of project 03, domination by MIXED strategies) in the
`8 × 16` reduced strategic form `b114U₁`, `b114U₂`. Here EVERY order is covered.

## Method

A state is a mask `s < 2 ^ 24` (`b114kState s`: bit `i < 8` is row `i`, bit `8 + j` column
`j`); the listed states (`B114kListed`) are the contents of the hash table of
`B114Certificate`, whose chunk theorems (kernel-checked by `decide +kernel`) say that every
listed state passes `b114kCheckState`. This module proves that check sound:
* an action passing its certificate (`b114kFree1`, `b114kFree2`) is a best reply to a belief
  with full support (`b114k_free1`, `b114k_free2`), hence not weakly dominated by any mixed
  strategy (`iwd_not_dom_row`, `iwd_not_dom_col`);
* so a stage of O&R's procedure from a listed state removes only actions in `b114kDMask`, and
  `b114kAllSub` lists every such removal (`b114k_allSub`, `b114k_step`); by induction every
  family of every chain is a listed state (`b114k_chain`), starting from the whole game;
* a terminal listed state has no failing action (else `b114kAnyPureDom` gives a remaining pure
  action that weakly dominates, `iwd_not_terminal`), so it is one of the six final states
  (`b114k_good`).

## Results

* `exercise_114_1_1_every_order`: every surviving family is one of six: rows `{3}` or `{2, 3}`
  times columns `{3}`, `{7}` or `{3, 7}`.
* `exercise_114_1_1_every_order_outcome`: in every one of them every remaining pair of reduced
  strategies has the outcome "nobody burns, then `(S, S)`".
-/

namespace OR.PerfectInformation

open OR.StrategicGames MWG.SimultaneousMoveGames OR.Rationalizability

/-! ### Folds of `Nat.rec` -/

/-- A conjunction fold of `Nat.rec` holds iff every term holds. -/
theorem b114k_rec_and (g : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun y acc => acc && g y) n = true ↔
      ∀ y < n, g y = true := by
  induction n with
  | zero => exact ⟨fun _ y hy => absurd hy (Nat.not_lt_zero y), fun _ => rfl⟩
  | succ n ih =>
    rw [show Nat.rec (motive := fun _ => Bool) true (fun y acc => acc && g y) (n + 1) =
      (Nat.rec (motive := fun _ => Bool) true (fun y acc => acc && g y) n && g n) from rfl,
      Bool.and_eq_true, ih]
    refine ⟨fun h y hy => ?_, fun h => ⟨fun y hy => h y (by omega), h n (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h' | rfl
    · exact h.1 y h'
    · exact h.2

/-- A disjunction fold of `Nat.rec` holds iff some term holds. -/
theorem b114k_rec_or (g : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) false (fun j acc => acc || g j) n = true ↔
      ∃ j < n, g j = true := by
  induction n with
  | zero =>
    exact ⟨fun h => absurd (h : false = true) Bool.false_ne_true,
      fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    rw [show Nat.rec (motive := fun _ => Bool) false (fun j acc => acc || g j) (n + 1) =
      (Nat.rec (motive := fun _ => Bool) false (fun j acc => acc || g j) n || g n) from rfl,
      Bool.or_eq_true, ih]
    refine ⟨fun h => ?_, fun ⟨j, hj, hg⟩ => ?_⟩
    · rcases h with ⟨j, hj, hg⟩ | h
      · exact ⟨j, by omega, hg⟩
      · exact ⟨n, by omega, h⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
      · exact Or.inl ⟨j, h', hg⟩
      · exact Or.inr hg

/-- A sum fold of `Nat.rec` is a finite sum. -/
theorem b114k_rec_sum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun c acc => acc + f c) n = ∑ c ∈ Finset.range n, f c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]

/-- The bits of `b114kMaskOf f n`. -/
theorem b114k_maskOf_testBit (f : ℕ → Bool) (n q : ℕ) :
    (b114kMaskOf f n).testBit q = (decide (q < n) && f q) := by
  induction n with
  | zero => simp [b114kMaskOf]
  | succ n ih =>
    rw [show b114kMaskOf f (n + 1) = b114kMaskOf f n ||| (if f n then 2 ^ n else 0) from rfl,
      Nat.testBit_or, ih]
    by_cases hq : q = n
    · subst hq
      cases f q <;> simp
    · have : decide (q < n + 1) = decide (q < n) := by
        simp only [decide_eq_decide]
        omega
      rw [this]
      cases f n <;> simp [Ne.symm hq]

/-! ### The tables -/

/-- Player 1's table plus one. -/
theorem b114k_P1_eq : ∀ (y : Fin 8) (c : Fin 16), (b114kP1 y c : ℤ) = b114U₁ y c + 1 := by
  decide +kernel

/-- Player 2's table plus one. -/
theorem b114k_P2_eq : ∀ (r : Fin 8) (z : Fin 16), (b114kP2 r z : ℤ) = b114U₂ r z + 1 := by
  decide +kernel

/-- Player 1's certificate weights are positive. -/
theorem b114k_W1_pos : ∀ (x : Fin 8) (c : Fin 16), 0 < b114kW1 x c := by
  decide +kernel

/-- Player 2's certificate weights are positive. -/
theorem b114k_W2_pos : ∀ (y : Fin 16) (r : Fin 8), 0 < b114kW2 y r := by
  decide +kernel

/-! ### States and certificates -/

/-- The state (remaining rows, remaining columns) of a mask: bit `i < 8` is row `i`, bit `8 + j`
is column `j`. -/
def b114kState (s : ℕ) : Finset (Fin 8) × Finset (Fin 16) :=
  (Finset.univ.filter (fun i : Fin 8 => s.testBit i = true),
    Finset.univ.filter (fun j : Fin 16 => s.testBit (8 + j) = true))

/-- The mask `s` is a state of the certified list (some slot of the hash table holds `s + 1`). -/
def B114kListed (s : ℕ) : Prop := ∃ i < 16384, b114kSlot i = s + 1

/-- Rows of a state. -/
theorem b114k_mem_state_one (s : ℕ) (x : Fin 8) :
    x ∈ (b114kState s).1 ↔ s.testBit x = true := by
  simp [b114kState]

/-- Columns of a state. -/
theorem b114k_mem_state_two (s : ℕ) (y : Fin 16) :
    y ∈ (b114kState s).2 ↔ s.testBit (8 + y) = true := by
  simp [b114kState]

/-- Row `y`'s weighted payoff against the certificate of row `x`, as a sum over the remaining
columns. -/
theorem b114k_wsum1 (s x y : ℕ) :
    b114kWSum1 s x y = ∑ c ∈ (b114kState s).2, b114kW1 x c * b114kP1 y c := by
  rw [show b114kWSum1 s x y = ∑ c ∈ Finset.range 16,
      (if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0) from
      b114k_rec_sum (fun c => if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0) 16,
    ← Fin.sum_univ_eq_sum_range
      (fun c => if s.testBit (8 + c) then b114kW1 x c * b114kP1 y c else 0) 16,
    b114kState, Finset.sum_filter]

/-- Column `z`'s weighted payoff against the certificate of column `y`, as a sum over the
remaining rows. -/
theorem b114k_wsum2 (s y z : ℕ) :
    b114kWSum2 s y z = ∑ r ∈ (b114kState s).1, b114kW2 y r * b114kP2 r z := by
  rw [show b114kWSum2 s y z = ∑ r ∈ Finset.range 8,
      (if s.testBit r then b114kW2 y r * b114kP2 r z else 0) from
      b114k_rec_sum (fun r => if s.testBit r then b114kW2 y r * b114kP2 r z else 0) 8,
    ← Fin.sum_univ_eq_sum_range
      (fun r => if s.testBit r then b114kW2 y r * b114kP2 r z else 0) 8,
    b114kState, Finset.sum_filter]

/-- A row passing its certificate is a best reply to a belief with full support. -/
theorem b114k_free1 (s : ℕ) (x : Fin 8) (h : b114kFree1 s x = true) :
    IwdRowFree b114U₁ (b114kState s) x (fun c => b114kW1 x c) := by
  refine ⟨fun c _ => b114k_W1_pos x c, fun y hy => ?_⟩
  have hall := (b114k_rec_and (fun y => !s.testBit y ||
    Nat.ble (b114kWSum1 s x y) (b114kWSum1 s x x)) 8).mp h y y.isLt
  simp only [(b114k_mem_state_one s y).mp hy, Bool.not_true, Bool.false_or,
    Nat.ble_eq] at hall
  rw [b114k_wsum1, b114k_wsum1] at hall
  have hz : ((∑ c ∈ (b114kState s).2, b114kW1 x c * b114kP1 y c : ℕ) : ℤ) ≤
      ((∑ c ∈ (b114kState s).2, b114kW1 x c * b114kP1 x c : ℕ) : ℤ) := by
    exact_mod_cast hall
  push_cast at hz
  simp only [b114k_P1_eq, mul_add, mul_one, Finset.sum_add_distrib] at hz
  linarith

/-- A column passing its certificate is a best reply to a belief with full support. -/
theorem b114k_free2 (s : ℕ) (y : Fin 16) (h : b114kFree2 s y = true) :
    IwdColFree b114U₂ (b114kState s) y (fun r => b114kW2 y r) := by
  refine ⟨fun r _ => b114k_W2_pos y r, fun z hz => ?_⟩
  have hall := (b114k_rec_and (fun z => !s.testBit (8 + z) ||
    Nat.ble (b114kWSum2 s y z) (b114kWSum2 s y y)) 16).mp h z z.isLt
  simp only [(b114k_mem_state_two s z).mp hz, Bool.not_true, Bool.false_or,
    Nat.ble_eq] at hall
  rw [b114k_wsum2, b114k_wsum2] at hall
  have hz' : ((∑ r ∈ (b114kState s).1, b114kW2 y r * b114kP2 r z : ℕ) : ℤ) ≤
      ((∑ r ∈ (b114kState s).1, b114kW2 y r * b114kP2 r y : ℕ) : ℤ) := by
    exact_mod_cast hall
  push_cast at hz'
  simp only [b114k_P2_eq, mul_add, mul_one, Finset.sum_add_distrib] at hz'
  linarith

/-- The bits of the mask of actions failing their certificate. -/
theorem b114k_dmask_testBit (s q : ℕ) :
    (b114kDMask s).testBit q = (decide (q < 24) && (s.testBit q &&
      !(if q < 8 then b114kFree1 s q else b114kFree2 s (q - 8)))) :=
  b114k_maskOf_testBit _ _ _

/-! ### The closure check -/

/-- Soundness of `b114kAllSub`: every mask `t` obtained from `cur` by clearing bits of `d` at
positions `pos, …, pos + k - 1` is found in the table. -/
theorem b114k_allSub (d k : ℕ) : ∀ pos cur, b114kAllSub d k pos cur = true → ∀ t : ℕ,
    (∀ q, t.testBit q = true → cur.testBit q = true) →
    (∀ q, cur.testBit q = true → t.testBit q = false →
      pos ≤ q ∧ q < pos + k ∧ d.testBit q = true) → b114kMem t = true := by
  induction k with
  | zero =>
    intro pos cur h t h1 h2
    have : t = cur := Nat.eq_of_testBit_eq fun q => by
      cases ht : t.testBit q
      · cases hc : cur.testBit q
        · rfl
        · have := h2 q hc ht
          omega
      · exact (h1 q ht).symm
    subst this
    exact h
  | succ k ih =>
    intro pos cur h t h1 h2
    have hu : b114kAllSub d (k + 1) pos cur = (if d.testBit pos then
        b114kAllSub d k (pos + 1) cur && b114kAllSub d k (pos + 1) (cur ^^^ 2 ^ pos)
      else b114kAllSub d k (pos + 1) cur) := rfl
    rw [hu] at h
    by_cases hsame : t.testBit pos = cur.testBit pos
    · have hk : b114kAllSub d k (pos + 1) cur = true := by
        split at h
        · exact (Bool.and_eq_true _ _).mp h |>.1
        · exact h
      refine ih (pos + 1) cur hk t h1 fun q hq ht => ?_
      obtain ⟨ha, hb, hc⟩ := h2 q hq ht
      have : q ≠ pos := by
        rintro rfl
        rw [hq, ht] at hsame
        exact absurd hsame (by decide)
      exact ⟨by omega, by omega, hc⟩
    · have hc : cur.testBit pos = true := by
        cases hcp : cur.testBit pos
        · cases htp : t.testBit pos
          · exact absurd (htp.trans hcp.symm) hsame
          · exact absurd (h1 pos htp) (by rw [hcp]; decide)
        · rfl
      have ht : t.testBit pos = false := by
        cases htp : t.testBit pos
        · rfl
        · exact absurd (htp.trans hc.symm) hsame
      have hd := (h2 pos hc ht).2.2
      simp only [hd, ↓reduceIte, Bool.and_eq_true] at h
      refine ih (pos + 1) (cur ^^^ 2 ^ pos) h.2 t (fun q hq => ?_) (fun q hq hq' => ?_)
      · have hqp : q ≠ pos := by
          rintro rfl
          rw [ht] at hq
          exact absurd hq (by decide)
        rw [Nat.testBit_xor, Nat.testBit_two_pow, h1 q hq]
        simp [Ne.symm hqp]
      · have hqp : q ≠ pos := by
          rintro rfl
          rw [Nat.testBit_xor, Nat.testBit_two_pow, hc] at hq
          simp at hq
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at hq
        simp only [Ne.symm hqp, decide_false, Bool.xor_false] at hq
        obtain ⟨ha, hb, hc'⟩ := h2 q hq hq'
        exact ⟨by omega, by omega, hc'⟩

/-- A mask found in the table is listed. -/
theorem b114k_listed_of_mem (t : ℕ) (h : b114kMem t = true) : B114kListed t := by
  obtain ⟨j, -, hj⟩ := (b114k_rec_or (fun j =>
    b114kSlot ((((t * 2654435761) >>> 7) + j) % 16384) == t + 1) 12).mp h
  exact ⟨_, Nat.mod_lt _ (by norm_num), beq_iff_eq.mp hj⟩

/-- The slots of a checked range are empty or pass the check. -/
theorem b114k_range (a n : ℕ) (h : b114kCheckRange a n = true) : ∀ r < n,
    b114kSlot (a + r) = 0 ∨ b114kCheckState (b114kSlot (a + r) - 1) = true := by
  intro r hr
  have := (b114k_rec_and (fun i => b114kSlot (a + i) == 0 ||
    b114kCheckState (b114kSlot (a + i) - 1)) n).mp h r hr
  rwa [Bool.or_eq_true, beq_iff_eq] at this

/-- Every slot of the table is empty or passes the check (from the chunk theorems of
`B114Certificate`). -/
theorem b114k_slots (i : ℕ) (hi : i < 16384) :
    b114kSlot i = 0 ∨ b114kCheckState (b114kSlot i - 1) = true := by
  have key : ∀ k < 128, ∀ r < 128,
      b114kSlot (128 * k + r) = 0 ∨ b114kCheckState (b114kSlot (128 * k + r) - 1) = true := by
    intro k hk
    interval_cases k
    · exact b114k_range _ _ b114k_chunk_0
    · exact b114k_range _ _ b114k_chunk_1
    · exact b114k_range _ _ b114k_chunk_2
    · exact b114k_range _ _ b114k_chunk_3
    · exact b114k_range _ _ b114k_chunk_4
    · exact b114k_range _ _ b114k_chunk_5
    · exact b114k_range _ _ b114k_chunk_6
    · exact b114k_range _ _ b114k_chunk_7
    · exact b114k_range _ _ b114k_chunk_8
    · exact b114k_range _ _ b114k_chunk_9
    · exact b114k_range _ _ b114k_chunk_10
    · exact b114k_range _ _ b114k_chunk_11
    · exact b114k_range _ _ b114k_chunk_12
    · exact b114k_range _ _ b114k_chunk_13
    · exact b114k_range _ _ b114k_chunk_14
    · exact b114k_range _ _ b114k_chunk_15
    · exact b114k_range _ _ b114k_chunk_16
    · exact b114k_range _ _ b114k_chunk_17
    · exact b114k_range _ _ b114k_chunk_18
    · exact b114k_range _ _ b114k_chunk_19
    · exact b114k_range _ _ b114k_chunk_20
    · exact b114k_range _ _ b114k_chunk_21
    · exact b114k_range _ _ b114k_chunk_22
    · exact b114k_range _ _ b114k_chunk_23
    · exact b114k_range _ _ b114k_chunk_24
    · exact b114k_range _ _ b114k_chunk_25
    · exact b114k_range _ _ b114k_chunk_26
    · exact b114k_range _ _ b114k_chunk_27
    · exact b114k_range _ _ b114k_chunk_28
    · exact b114k_range _ _ b114k_chunk_29
    · exact b114k_range _ _ b114k_chunk_30
    · exact b114k_range _ _ b114k_chunk_31
    · exact b114k_range _ _ b114k_chunk_32
    · exact b114k_range _ _ b114k_chunk_33
    · exact b114k_range _ _ b114k_chunk_34
    · exact b114k_range _ _ b114k_chunk_35
    · exact b114k_range _ _ b114k_chunk_36
    · exact b114k_range _ _ b114k_chunk_37
    · exact b114k_range _ _ b114k_chunk_38
    · exact b114k_range _ _ b114k_chunk_39
    · exact b114k_range _ _ b114k_chunk_40
    · exact b114k_range _ _ b114k_chunk_41
    · exact b114k_range _ _ b114k_chunk_42
    · exact b114k_range _ _ b114k_chunk_43
    · exact b114k_range _ _ b114k_chunk_44
    · exact b114k_range _ _ b114k_chunk_45
    · exact b114k_range _ _ b114k_chunk_46
    · exact b114k_range _ _ b114k_chunk_47
    · exact b114k_range _ _ b114k_chunk_48
    · exact b114k_range _ _ b114k_chunk_49
    · exact b114k_range _ _ b114k_chunk_50
    · exact b114k_range _ _ b114k_chunk_51
    · exact b114k_range _ _ b114k_chunk_52
    · exact b114k_range _ _ b114k_chunk_53
    · exact b114k_range _ _ b114k_chunk_54
    · exact b114k_range _ _ b114k_chunk_55
    · exact b114k_range _ _ b114k_chunk_56
    · exact b114k_range _ _ b114k_chunk_57
    · exact b114k_range _ _ b114k_chunk_58
    · exact b114k_range _ _ b114k_chunk_59
    · exact b114k_range _ _ b114k_chunk_60
    · exact b114k_range _ _ b114k_chunk_61
    · exact b114k_range _ _ b114k_chunk_62
    · exact b114k_range _ _ b114k_chunk_63
    · exact b114k_range _ _ b114k_chunk_64
    · exact b114k_range _ _ b114k_chunk_65
    · exact b114k_range _ _ b114k_chunk_66
    · exact b114k_range _ _ b114k_chunk_67
    · exact b114k_range _ _ b114k_chunk_68
    · exact b114k_range _ _ b114k_chunk_69
    · exact b114k_range _ _ b114k_chunk_70
    · exact b114k_range _ _ b114k_chunk_71
    · exact b114k_range _ _ b114k_chunk_72
    · exact b114k_range _ _ b114k_chunk_73
    · exact b114k_range _ _ b114k_chunk_74
    · exact b114k_range _ _ b114k_chunk_75
    · exact b114k_range _ _ b114k_chunk_76
    · exact b114k_range _ _ b114k_chunk_77
    · exact b114k_range _ _ b114k_chunk_78
    · exact b114k_range _ _ b114k_chunk_79
    · exact b114k_range _ _ b114k_chunk_80
    · exact b114k_range _ _ b114k_chunk_81
    · exact b114k_range _ _ b114k_chunk_82
    · exact b114k_range _ _ b114k_chunk_83
    · exact b114k_range _ _ b114k_chunk_84
    · exact b114k_range _ _ b114k_chunk_85
    · exact b114k_range _ _ b114k_chunk_86
    · exact b114k_range _ _ b114k_chunk_87
    · exact b114k_range _ _ b114k_chunk_88
    · exact b114k_range _ _ b114k_chunk_89
    · exact b114k_range _ _ b114k_chunk_90
    · exact b114k_range _ _ b114k_chunk_91
    · exact b114k_range _ _ b114k_chunk_92
    · exact b114k_range _ _ b114k_chunk_93
    · exact b114k_range _ _ b114k_chunk_94
    · exact b114k_range _ _ b114k_chunk_95
    · exact b114k_range _ _ b114k_chunk_96
    · exact b114k_range _ _ b114k_chunk_97
    · exact b114k_range _ _ b114k_chunk_98
    · exact b114k_range _ _ b114k_chunk_99
    · exact b114k_range _ _ b114k_chunk_100
    · exact b114k_range _ _ b114k_chunk_101
    · exact b114k_range _ _ b114k_chunk_102
    · exact b114k_range _ _ b114k_chunk_103
    · exact b114k_range _ _ b114k_chunk_104
    · exact b114k_range _ _ b114k_chunk_105
    · exact b114k_range _ _ b114k_chunk_106
    · exact b114k_range _ _ b114k_chunk_107
    · exact b114k_range _ _ b114k_chunk_108
    · exact b114k_range _ _ b114k_chunk_109
    · exact b114k_range _ _ b114k_chunk_110
    · exact b114k_range _ _ b114k_chunk_111
    · exact b114k_range _ _ b114k_chunk_112
    · exact b114k_range _ _ b114k_chunk_113
    · exact b114k_range _ _ b114k_chunk_114
    · exact b114k_range _ _ b114k_chunk_115
    · exact b114k_range _ _ b114k_chunk_116
    · exact b114k_range _ _ b114k_chunk_117
    · exact b114k_range _ _ b114k_chunk_118
    · exact b114k_range _ _ b114k_chunk_119
    · exact b114k_range _ _ b114k_chunk_120
    · exact b114k_range _ _ b114k_chunk_121
    · exact b114k_range _ _ b114k_chunk_122
    · exact b114k_range _ _ b114k_chunk_123
    · exact b114k_range _ _ b114k_chunk_124
    · exact b114k_range _ _ b114k_chunk_125
    · exact b114k_range _ _ b114k_chunk_126
    · exact b114k_range _ _ b114k_chunk_127
  have := key (i / 128) (by omega) (i % 128) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

/-- Every listed state passes the check. -/
theorem b114k_listed_check (s : ℕ) (h : B114kListed s) : b114kCheckState s = true := by
  obtain ⟨i, hi, hs⟩ := h
  rcases b114k_slots i hi with h0 | h1
  · omega
  · rwa [hs, Nat.add_sub_cancel] at h1

/-! ### One stage of O&R's procedure from a listed state -/

/-- From a listed state, every stage of O&R's iterated elimination of weakly dominated actions
(domination by mixed strategies, any set of actions removed) leads to a listed state. -/
theorem b114k_step (s : ℕ) (hs : B114kListed s) (Y : (j : Fin 2) → Set (S2 8 16 j))
    (h : IsIEWDAStep (iwdGame b114U₁ b114U₂) (iwdFam (b114kState s)) Y) :
    ∃ s', B114kListed s' ∧ Y = iwdFam (b114kState s') := by
  classical
  have hc := b114k_listed_check s hs
  unfold b114kCheckState at hc
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨hlt, hall⟩, -⟩ := hc
  obtain ⟨hsub, hdom⟩ := h
  let f : ℕ → Bool := fun q => if hq : q < 8 then decide ((⟨q, hq⟩ : Fin 8) ∈ Y 0) else
    if hq' : q - 8 < 16 then decide ((⟨q - 8, hq'⟩ : Fin 16) ∈ Y 1) else false
  have ht : ∀ q, (b114kMaskOf f 24).testBit q = (decide (q < 24) && f q) :=
    fun q => b114k_maskOf_testBit f 24 q
  have hs24 : ∀ q, 24 ≤ q → s.testBit q = false := fun q hq =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq)))
  have hrow : ∀ x : Fin 8, x ∈ Y 0 ↔ (b114kMaskOf f 24).testBit x = true := by
    intro x
    rw [ht]
    have hx8 : (x : ℕ) < 8 := x.isLt
    have hx24 : (x : ℕ) < 24 := by omega
    simp [f, hx8, hx24]
  have hcol : ∀ y : Fin 16, y ∈ Y 1 ↔ (b114kMaskOf f 24).testBit (8 + y) = true := by
    intro y
    rw [ht]
    have hy8 : ¬(8 + (y : ℕ) < 8) := by omega
    have hy24 : 8 + (y : ℕ) < 24 := by omega
    simp [f, hy8, hy24]
  refine ⟨b114kMaskOf f 24, b114k_listed_of_mem _
    (b114k_allSub _ 24 0 s hall _ (fun q hq => ?_) (fun q hq hq' => ?_)), ?_⟩
  · have hq24 : q < 24 := by
      rw [ht] at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact hq.1
    by_cases h8 : q < 8
    · have hm := hsub 0 ((hrow ⟨q, h8⟩).mpr hq)
      exact (b114k_mem_state_one s ⟨q, h8⟩).mp ((mem_iwdFam_zero _ _).mp hm)
    · have hm := hsub 1 ((hcol ⟨q - 8, by omega⟩).mpr (by
        rw [show 8 + (q - 8) = q by omega]
        exact hq))
      have := (b114k_mem_state_two s ⟨q - 8, by omega⟩).mp ((mem_iwdFam_one _ _).mp hm)
      rwa [show 8 + (q - 8) = q by omega] at this
  · have hq24 : q < 24 := by
      by_contra hn
      rw [hs24 q (by omega)] at hq
      exact absurd hq (by decide)
    refine ⟨Nat.zero_le _, by omega, ?_⟩
    rw [b114k_dmask_testBit]
    by_cases h8 : q < 8
    · have hxY : (⟨q, h8⟩ : Fin 8) ∉ Y 0 := by
        rw [hrow]
        simp only [hq', Bool.false_eq_true, not_false_eq_true]
      have hxX : (⟨q, h8⟩ : Fin 8) ∈ iwdFam (b114kState s) 0 :=
        (mem_iwdFam_zero _ _).mpr ((b114k_mem_state_one s ⟨q, h8⟩).mpr hq)
      have hfree : b114kFree1 s q = false := by
        cases hF : b114kFree1 s q
        · rfl
        · exact absurd (hdom 0 _ hxX hxY)
            (iwd_not_dom_row _ _ _ _ _ (b114k_free1 s ⟨q, h8⟩ hF))
      simp [hq24, hq, h8, hfree]
    · have hq8 : 8 + (q - 8) = q := by omega
      have hyY : (⟨q - 8, by omega⟩ : Fin 16) ∉ Y 1 := by
        rw [hcol]
        simp only [hq8, hq', Bool.false_eq_true, not_false_eq_true]
      have hyX : (⟨q - 8, by omega⟩ : Fin 16) ∈ iwdFam (b114kState s) 1 :=
        (mem_iwdFam_one _ _).mpr ((b114k_mem_state_two s ⟨q - 8, by omega⟩).mpr (by
          simp only [hq8]
          exact hq))
      have hfree : b114kFree2 s (q - 8) = false := by
        cases hF : b114kFree2 s (q - 8)
        · rfl
        · exact absurd (hdom 1 _ hyX hyY)
            (iwd_not_dom_col _ _ _ _ _ (b114k_free2 s ⟨q - 8, by omega⟩ hF))
      simp [hq24, hq, h8, hfree]
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · ext x
      exact (hrow x).trans ((b114k_mem_state_one _ x).symm.trans (mem_iwdFam_zero _ x).symm)
    · ext y
      exact (hcol y).trans ((b114k_mem_state_two _ y).symm.trans (mem_iwdFam_one _ y).symm)

/-- The whole game is the listed state `2 ^ 24 - 1`. -/
theorem b114k_full_listed : B114kListed 16777215 ∧
    b114kState 16777215 = (Finset.univ, Finset.univ) :=
  ⟨⟨4367, by norm_num, b114k_full_slot⟩, by decide⟩

/-- Every family of every chain of O&R's iterated elimination of weakly dominated actions in the
game of Exercise 114.1 is the family of a listed state. -/
theorem b114k_chain {T : ℕ} {Xs : ℕ → (j : Fin 2) → Set (S2 8 16 j)}
    (hc : IsIEWDAChain (iwdGame b114U₁ b114U₂) T Xs) :
    ∀ t ≤ T, ∃ s, B114kListed s ∧ Xs t = iwdFam (b114kState s) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨16777215, b114k_full_listed.1, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [hc.start 0, b114k_full_listed.2]
      exact Finset.coe_univ.symm
    · rw [hc.start 1, b114k_full_listed.2]
      exact Finset.coe_univ.symm
  | succ t ih =>
    intro ht
    obtain ⟨s, hs, hXt⟩ := ih (by omega)
    have hst := hc.step t (by omega)
    rw [hXt] at hst
    exact b114k_step s hs _ hst

/-! ### The terminal states -/

/-- Pure domination between rows, from the checker. -/
theorem b114k_pdom1 (s : ℕ) (x y : Fin 8) (h : b114kPDom1 s x y = true) :
    x ∈ (b114kState s).1 ∧ IwdRowDom b114U₁ (b114kState s).1 (b114kState s).2 x := by
  unfold b114kPDom1 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, hy⟩, hle⟩, hlt⟩ := h
  refine ⟨(b114k_mem_state_one s x).mpr hx, y, (b114k_mem_state_one s y).mpr hy,
    fun c hc => ?_, ?_⟩
  · have h1 := (b114k_rec_and (fun c => !s.testBit (8 + c) ||
      Nat.ble (b114kP1 x c) (b114kP1 y c)) 16).mp hle c c.isLt
    simp only [(b114k_mem_state_two s c).mp hc, Bool.not_true, Bool.false_or,
      Nat.ble_eq] at h1
    have h2 : (b114kP1 x c : ℤ) ≤ b114kP1 y c := by exact_mod_cast h1
    rw [b114k_P1_eq, b114k_P1_eq] at h2
    linarith
  · obtain ⟨c, hc, h1⟩ := (b114k_rec_or (fun c => s.testBit (8 + c) &&
      Nat.blt (b114kP1 x c) (b114kP1 y c)) 16).mp hlt
    simp only [Bool.and_eq_true, Nat.blt_eq] at h1
    refine ⟨⟨c, hc⟩, (b114k_mem_state_two s ⟨c, hc⟩).mpr h1.1, ?_⟩
    have h2 : (b114kP1 x c : ℤ) < b114kP1 y c := by exact_mod_cast h1.2
    rw [show c = ((⟨c, hc⟩ : Fin 16) : ℕ) from rfl, b114k_P1_eq, b114k_P1_eq] at h2
    linarith

/-- Pure domination between columns, from the checker. -/
theorem b114k_pdom2 (s : ℕ) (y z : Fin 16) (h : b114kPDom2 s y z = true) :
    y ∈ (b114kState s).2 ∧ IwdColDom b114U₂ (b114kState s).1 (b114kState s).2 y := by
  unfold b114kPDom2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hy, hz⟩, hle⟩, hlt⟩ := h
  refine ⟨(b114k_mem_state_two s y).mpr hy, z, (b114k_mem_state_two s z).mpr hz,
    fun r hr => ?_, ?_⟩
  · have h1 := (b114k_rec_and (fun r => !s.testBit r ||
      Nat.ble (b114kP2 r y) (b114kP2 r z)) 8).mp hle r r.isLt
    simp only [(b114k_mem_state_one s r).mp hr, Bool.not_true, Bool.false_or,
      Nat.ble_eq] at h1
    have h2 : (b114kP2 r y : ℤ) ≤ b114kP2 r z := by exact_mod_cast h1
    rw [b114k_P2_eq, b114k_P2_eq] at h2
    linarith
  · obtain ⟨r, hr, h1⟩ := (b114k_rec_or (fun r => s.testBit r &&
      Nat.blt (b114kP2 r y) (b114kP2 r z)) 8).mp hlt
    simp only [Bool.and_eq_true, Nat.blt_eq] at h1
    refine ⟨⟨r, hr⟩, (b114k_mem_state_one s ⟨r, hr⟩).mpr h1.1, ?_⟩
    have h2 : (b114kP2 r y : ℤ) < b114kP2 r z := by exact_mod_cast h1.2
    rw [show r = ((⟨r, hr⟩ : Fin 8) : ℕ) from rfl, b114k_P2_eq, b114k_P2_eq] at h2
    linarith

/-- A listed state that is terminal for O&R's procedure is one of the six final states. -/
theorem b114k_good (s : ℕ) (hs : B114kListed s)
    (hT : IsIEWDATerminal (iwdGame b114U₁ b114U₂) (iwdFam (b114kState s))) :
    b114kGood s = true := by
  have hc := b114k_listed_check s hs
  unfold b114kCheckState at hc
  rw [Bool.and_eq_true] at hc
  have h3 := hc.2
  split at h3
  · exact h3
  · exfalso
    unfold b114kAnyPureDom at h3
    rw [Bool.or_eq_true] at h3
    rcases h3 with h | h
    · obtain ⟨x, hx, h'⟩ := (b114k_rec_or (fun x =>
        Nat.rec (motive := fun _ => Bool) false (fun y acc' => acc' || b114kPDom1 s x y) 8)
          8).mp h
      obtain ⟨y, hy, h''⟩ := (b114k_rec_or (fun y => b114kPDom1 s x y) 8).mp h'
      obtain ⟨hxm, hd⟩ := b114k_pdom1 s ⟨x, hx⟩ ⟨y, hy⟩ h''
      exact iwd_not_terminal _ _ _ (Or.inl ⟨_, Finset.mem_filter.mpr ⟨hxm, hd⟩⟩) hT
    · obtain ⟨y, hy, h'⟩ := (b114k_rec_or (fun y =>
        Nat.rec (motive := fun _ => Bool) false (fun z acc' => acc' || b114kPDom2 s y z) 16)
          16).mp h
      obtain ⟨z, hz, h''⟩ := (b114k_rec_or (fun z => b114kPDom2 s y z) 16).mp h'
      obtain ⟨hym, hd⟩ := b114k_pdom2 s ⟨y, hy⟩ ⟨z, hz⟩ h''
      exact iwd_not_terminal _ _ _ (Or.inr ⟨_, Finset.mem_filter.mpr ⟨hym, hd⟩⟩) hT

/-- The six final states. -/
theorem b114k_good_cases (s : ℕ) (h : b114kGood s = true) :
    s = 2056 ∨ s = 2060 ∨ s = 32776 ∨ s = 32780 ∨ s = 34824 ∨ s = 34828 := by
  simp only [b114kGood, Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- **Exercise 114.1** (O&R, p. 114), first part, every order. In the `8 × 16` reduced
strategic form of the game in which player 1 may burn a dollar, then player 2 may burn a dollar,
and then they play BoS, EVERY order of O&R's iterated elimination of weakly dominated actions
(claim 4.3 (d): domination by mixed strategies, any set of weakly dominated actions removed at
each stage) ends at one of six families: player 1 keeps `{(0, S, S)}` or also `(0, S, B)` (rows
`3`, `2`), player 2 keeps `(0, 1, S, S)`, `(0, 0, S, S)` or both (columns `7`, `3`). -/
theorem exercise_114_1_1_every_order {X : (j : Fin 2) → Set (S2 8 16 j)}
    (hX : SurvivesIEWDAFamily (iwdGame b114U₁ b114U₂) X) :
    ∃ P ∈ ([({3}, {3}), ({3}, {7}), ({3}, {3, 7}), ({2, 3}, {3}), ({2, 3}, {7}),
      ({2, 3}, {3, 7})] : List (Finset (Fin 8) × Finset (Fin 16))), X = iwdFam P := by
  obtain ⟨T, Xs, hc, rfl⟩ := hX
  obtain ⟨s, hs, hXs⟩ := b114k_chain hc T le_rfl
  have hT := hc.terminal
  rw [hXs] at hT ⊢
  rcases b114k_good_cases s (b114k_good s hs hT) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨({3}, {3}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({2, 3}, {3}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({3}, {7}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({2, 3}, {7}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({3}, {3, 7}), by decide, congrArg iwdFam (by decide)⟩
  · exact ⟨({2, 3}, {3, 7}), by decide, congrArg iwdFam (by decide)⟩

/-- **Exercise 114.1** (O&R, p. 114), first part, every order: the outcome. Whatever the order
of O&R's iterated elimination of weakly dominated actions, every pair of remaining reduced
strategies has the outcome "nobody burns, then `(S, S)`" (payoffs `(1, 3)`). -/
theorem exercise_114_1_1_every_order_outcome {X : (j : Fin 2) → Set (S2 8 16 j)}
    (hX : SurvivesIEWDAFamily (iwdGame b114U₁ b114U₂) X) (b₁ x₀ x₁ c₀ c₁ y₀ y₁ : Bool)
    (h₁ : b114Row b₁ x₀ x₁ ∈ X 0) (h₂ : b114Col c₀ c₁ y₀ y₁ ∈ X 1) :
    b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁ = (false, false, (false, false)) := by
  obtain ⟨P, hP, rfl⟩ := exercise_114_1_1_every_order hX
  have key : ∀ P ∈ ([({3}, {3}), ({3}, {7}), ({3}, {3, 7}), ({2, 3}, {3}), ({2, 3}, {7}),
      ({2, 3}, {3, 7})] : List (Finset (Fin 8) × Finset (Fin 16))),
      ∀ b₁ x₀ x₁ c₀ c₁ y₀ y₁, b114Row b₁ x₀ x₁ ∈ P.1 → b114Col c₀ c₁ y₀ y₁ ∈ P.2 →
        b114Outcome b₁ x₀ x₁ c₀ c₁ y₀ y₁ = (false, false, (false, false)) := by
    decide
  exact key P hP b₁ x₀ x₁ c₀ c₁ y₀ y₁ ((mem_iwdFam_zero P _).mp h₁) ((mem_iwdFam_one P _).mp h₂)

end OR.PerfectInformation
