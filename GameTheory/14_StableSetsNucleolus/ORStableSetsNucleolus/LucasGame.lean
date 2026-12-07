/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.Basic

/-!
# Lucas's ten-player game: setup and step (I) (O&R, §14.2, p. 279, claim 14.2 e)

O&R remark (p. 279) that a game may have no stable set, citing Lucas (1969). This module sets up
Lucas's game (W. F. Lucas, "The proof that a game may not have a solution", RAND RM-5543, 1968 =
Trans. AMS 137 (1969) 219–229) and proves step (I) of his proof.

**Indexing.** Lucas's players `1, …, 10` are the indices `0, …, 9` of `Fin 10` (player `h` is
index `h - 1`). Lucas's odd players `1,3,5,7,9` are the indices `0,2,4,6,8` (`lucasOdd`), and
his pair `{h-1, h}` (`h` even) is `{h-2, h-1}`. In docstrings coalitions are written in Lucas's
numbering, in statements in the indices.

* The game (`lucasGame`, worth function `lucasV`): `v(N) = 5`, `v(13579) = 4`, pairs `1`,
  `3579, 1579, 1379` worth `3`, `357, 157, 137, 359, 159, 139, 1479, 3679, 5279` worth `2`,
  else `0`. Values: `lucasV_univ`, `lucasV_odd`, `lucasV_pair`, `lucasV_three`, `lucasV_two`,
  `lucasV_eq_zero`, `lucasV_singleton`; `lucas_mem_positive_of_pos`.
* Imputations `A` (`lucas_mem_imputations`), the hypercube `B` (`lucasB`, `lucasB_bounds`,
  `lucasB_sum_pair`) and the core `C = {x ∈ B : x(13579) ≥ 4}` (`lucas_mem_core_iff`).
* The regions `E_i`, `E` (`lucasEi`, `lucasE`, cyclic index quadruples `lucasCyclic`) and the
  pieces of `F` (`lucasFjk`, `lucasFp`, `lucasF79`, `lucasF135`, `lucasF`); our `F` omits
  Lucas's "`- C`", so it contains Lucas's `F`. `C ∩ E = ∅` (`lucas_core_not_E`),
  `E ∩ F = ∅` (`lucas_E_not_F`).
* Domination inside `B` (Lucas §6, (10)–(12)): only coalitions in `lucasMid` can be used, and
  only via players with `x_h < 1` (`lucas_dominates_coalition`); into `E_i` only via
  `{i, r, 7, 9}` (`lucas_dominates_Ei`).
* **Step (I)** (Lucas §5): every imputation outside `C ∪ E ∪ F` is dominated by a core point
  (`lucas_step_I`), via the pair construction for `A - B` (`lucas_dom_pair`) and the raising
  construction for `B - (C ∪ E ∪ F)` (`lucas_raise`). Lucas's case (i) names the coalition
  `{2,4,6,8,10}` (a misprint for `{1,3,5,7,9}`); the construction uses the latter.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### The game -/

/-- Lucas's odd players `{1,3,5,7,9}`, i.e. the indices `{0,2,4,6,8}`. -/
def lucasOdd : Finset (Fin 10) := {0, 2, 4, 6, 8}

/-- Lucas's pairs `{1,2}, {3,4}, {5,6}, {7,8}, {9,10}` (worth `1`). -/
def lucasPairs : Finset (Finset (Fin 10)) := {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}}

/-- Lucas's coalitions `{3,5,7,9}, {1,5,7,9}, {1,3,7,9}` (worth `3`). -/
def lucasThrees : Finset (Finset (Fin 10)) := {{2, 4, 6, 8}, {0, 4, 6, 8}, {0, 2, 6, 8}}

/-- Lucas's coalitions of worth `2`: `{3,5,7}, {1,5,7}, {1,3,7}, {3,5,9}, {1,5,9}, {1,3,9}`,
`{1,4,7,9}, {3,6,7,9}, {5,2,7,9}`. -/
def lucasTwos : Finset (Finset (Fin 10)) :=
  {{2, 4, 6}, {0, 4, 6}, {0, 2, 6}, {2, 4, 8}, {0, 4, 8}, {0, 2, 8},
    {0, 3, 6, 8}, {2, 5, 6, 8}, {1, 4, 6, 8}}

/-- The worth function of Lucas's game. -/
def lucasV (S : Finset (Fin 10)) : ℝ :=
  if S = Finset.univ then 5 else if S = lucasOdd then 4 else if S ∈ lucasPairs then 1
  else if S ∈ lucasThrees then 3 else if S ∈ lucasTwos then 2 else 0

/-- **Lucas's game** (Lucas 1969). -/
def lucasGame : TUGame (Fin 10) where
  N := Finset.univ
  v := lucasV
  v_empty := by
    have h : (∅ : Finset (Fin 10)) ≠ Finset.univ ∧ (∅ : Finset (Fin 10)) ≠ lucasOdd ∧
        (∅ : Finset (Fin 10)) ∉ lucasPairs ∧ (∅ : Finset (Fin 10)) ∉ lucasThrees ∧
        (∅ : Finset (Fin 10)) ∉ lucasTwos := by decide +kernel
    simp only [lucasV, h, ite_false]

/-- The coalitions of positive worth. -/
def lucasPositive : Finset (Finset (Fin 10)) :=
  insert Finset.univ (insert lucasOdd (lucasPairs ∪ lucasThrees ∪ lucasTwos))

/-- `v(N) = 5`. -/
theorem lucasV_univ : lucasGame.v Finset.univ = 5 := by
  simp [lucasGame, lucasV]

/-- `v(13579) = 4`. -/
theorem lucasV_odd : lucasGame.v lucasOdd = 4 := by
  have h : lucasOdd ≠ Finset.univ := by decide +kernel
  simp [lucasGame, lucasV, h]

/-- The pairs are worth `1`. -/
theorem lucasV_pair {S : Finset (Fin 10)} (hS : S ∈ lucasPairs) : lucasGame.v S = 1 := by
  have h : ∀ T ∈ lucasPairs, T ≠ Finset.univ ∧ T ≠ lucasOdd := by decide +kernel
  simp [lucasGame, lucasV, (h S hS).1, (h S hS).2, hS]

/-- `v(3579) = v(1579) = v(1379) = 3`. -/
theorem lucasV_three {S : Finset (Fin 10)} (hS : S ∈ lucasThrees) : lucasGame.v S = 3 := by
  have h : ∀ T ∈ lucasThrees, T ≠ Finset.univ ∧ T ≠ lucasOdd ∧ T ∉ lucasPairs := by
    decide +kernel
  simp [lucasGame, lucasV, (h S hS).1, (h S hS).2.1, (h S hS).2.2, hS]

/-- The nine coalitions of `lucasTwos` are worth `2`. -/
theorem lucasV_two {S : Finset (Fin 10)} (hS : S ∈ lucasTwos) : lucasGame.v S = 2 := by
  have h : ∀ T ∈ lucasTwos, T ≠ Finset.univ ∧ T ≠ lucasOdd ∧ T ∉ lucasPairs ∧
      T ∉ lucasThrees := by decide +kernel
  simp [lucasGame, lucasV, (h S hS).1, (h S hS).2.1, (h S hS).2.2.1, (h S hS).2.2.2, hS]

/-- All coalitions outside `lucasPositive` are worth `0`. -/
theorem lucasV_eq_zero {S : Finset (Fin 10)} (hS : S ∉ lucasPositive) : lucasGame.v S = 0 := by
  simp only [lucasPositive, Finset.mem_insert, Finset.mem_union, not_or] at hS
  simp [lucasGame, lucasV, hS.1, hS.2.1, hS.2.2.1.1, hS.2.2.1.2, hS.2.2.2]

/-- Single players are worth `0`. -/
theorem lucasV_singleton (i : Fin 10) : lucasGame.v {i} = 0 := by
  have h : ∀ j : Fin 10, ({j} : Finset (Fin 10)) ∉ lucasPositive := by decide +kernel
  exact lucasV_eq_zero (h i)

/-- A coalition of positive worth is one of the listed coalitions. -/
theorem lucas_mem_positive_of_pos {S : Finset (Fin 10)} (h : 0 < lucasGame.v S) :
    S ∈ lucasPositive := by
  by_contra hS
  rw [lucasV_eq_zero hS] at h
  exact lt_irrefl 0 h

/-! ### Imputations and the hypercube `B` -/

/-- The sum over all ten players, coordinatewise. -/
theorem lucas_sum_univ (x : Fin 10 → ℝ) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 := by
  simp [Fin.sum_univ_succ]
  ring

/-- The sum over Lucas's odd players. -/
theorem lucas_sum_odd (x : Fin 10 → ℝ) :
    ∑ i ∈ lucasOdd, x i = x 0 + x 2 + x 4 + x 6 + x 8 := by
  simp [lucasOdd]
  ring

/-- The imputations of Lucas's game (Lucas's `A`): nonnegative profiles summing to `5`. -/
theorem lucas_mem_imputations {x : Fin 10 → ℝ} :
    x ∈ imputations lucasGame ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 5 := by
  simp only [imputations, Set.mem_ofPred_eq, lucasV_singleton]
  rw [show lucasGame.N = Finset.univ from rfl, lucasV_univ]
  simp only [Finset.mem_univ, forall_const]
  exact And.comm

/-- Lucas's hypercube `B`: the imputations with `x(h-1,h) = 1` for every pair. -/
def lucasB (x : Fin 10 → ℝ) : Prop :=
  x ∈ imputations lucasGame ∧ x 0 + x 1 = 1 ∧ x 2 + x 3 = 1 ∧ x 4 + x 5 = 1 ∧
    x 6 + x 7 = 1 ∧ x 8 + x 9 = 1

/-- Coordinates of points of `B` lie in `[0, 1]`. -/
theorem lucasB_bounds {x : Fin 10 → ℝ} (hx : lucasB x) (i : Fin 10) : 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨hI, h1, h2, h3, h4, h5⟩ := hx
  have h0 := (lucas_mem_imputations.1 hI).1
  refine ⟨h0 i, ?_⟩
  fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9]

/-- In `B`, every pair has sum `1`. -/
theorem lucasB_sum_pair {x : Fin 10 → ℝ} (hx : lucasB x) {S : Finset (Fin 10)}
    (hS : S ∈ lucasPairs) : ∑ i ∈ S, x i = 1 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hx
  simp only [lucasPairs, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl <;> simpa

/-! ### The core `C` -/

/-- **Lucas, §3.** The core of Lucas's game is `C = {x ∈ B : x(13579) ≥ 4}`. -/
theorem lucas_mem_core_iff {x : Fin 10 → ℝ} :
    x ∈ lucasGame.core ↔ lucasB x ∧ 4 ≤ x 0 + x 2 + x 4 + x 6 + x 8 := by
  rw [TUGame.mem_core_iff, show lucasGame.N = Finset.univ from rfl, lucasV_univ,
    lucas_sum_univ]
  constructor
  · rintro ⟨hsum, hS⟩
    have h0 : ∀ i, 0 ≤ x i := fun i => by
      simpa [lucasV_singleton] using hS {i} ⟨Finset.singleton_nonempty i, Finset.subset_univ _⟩
    have hp : ∀ S ∈ lucasPairs, 1 ≤ ∑ i ∈ S, x i := fun S h => by
      rw [← lucasV_pair h]
      exact hS S ⟨Finset.nonempty_of_ne_empty (by rintro rfl; exact absurd h (by decide)),
        Finset.subset_univ _⟩
    have p1 := hp {0, 1} (by simp [lucasPairs])
    have p2 := hp {2, 3} (by simp [lucasPairs])
    have p3 := hp {4, 5} (by simp [lucasPairs])
    have p4 := hp {6, 7} (by simp [lucasPairs])
    have p5 := hp {8, 9} (by simp [lucasPairs])
    have ho := hS lucasOdd ⟨by decide, Finset.subset_univ _⟩
    rw [lucasV_odd, lucas_sum_odd] at ho
    simp at p1 p2 p3 p4 p5
    refine ⟨⟨lucas_mem_imputations.2 ⟨h0, by rw [lucas_sum_univ]; linarith⟩, ?_, ?_, ?_, ?_,
      ?_⟩, ho⟩ <;> linarith
  · rintro ⟨hB, ho⟩
    have hb := lucasB_bounds hB
    obtain ⟨hI, h1, h2, h3, h4, h5⟩ := hB
    refine ⟨by linarith, fun S _ => ?_⟩
    by_cases hv : lucasGame.v S ≤ 0
    · exact hv.trans (Finset.sum_nonneg fun i _ => (hb i).1)
    have hS := lucas_mem_positive_of_pos (lt_of_not_ge hv)
    obtain ⟨b0, b0'⟩ := hb 0; obtain ⟨b1, b1'⟩ := hb 1; obtain ⟨b2, b2'⟩ := hb 2
    obtain ⟨b3, b3'⟩ := hb 3; obtain ⟨b4, b4'⟩ := hb 4; obtain ⟨b5, b5'⟩ := hb 5
    obtain ⟨b6, b6'⟩ := hb 6; obtain ⟨b7, b7'⟩ := hb 7; obtain ⟨b8, b8'⟩ := hb 8
    obtain ⟨b9, b9'⟩ := hb 9
    simp only [lucasPositive, lucasPairs, lucasThrees, lucasTwos, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton, or_assoc] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [lucasV_univ, lucas_sum_univ]; linarith
    · rw [lucasV_odd, lucas_sum_odd]; linarith
    iterate 5
      · rw [lucasV_pair (by simp [lucasPairs])]
        simp
        linarith
    iterate 3
      · rw [lucasV_three (by simp [lucasThrees])]
        simp
        linarith
    all_goals rw [lucasV_two (by simp [lucasTwos])]
    all_goals simp
    all_goals linarith

/-- The core lies in `B`. -/
theorem lucas_core_subset_B {x : Fin 10 → ℝ} (hx : x ∈ lucasGame.core) : lucasB x :=
  (lucas_mem_core_iff.1 hx).1

/-- A point of `B` with `x(13579) ≥ 4` is in the core. -/
theorem lucas_mem_core_of_B {x : Fin 10 → ℝ} (hx : lucasB x)
    (h : 4 ≤ x 0 + x 2 + x 4 + x 6 + x 8) : x ∈ lucasGame.core :=
  lucas_mem_core_iff.2 ⟨hx, h⟩

/-! ### The regions `E` and `F` -/

/-- The cyclic index quadruples `(i, j, k, r)` of Lucas §4, `r = j + 1`: Lucas's
`(1,3,5,4), (3,5,1,6), (5,1,3,2)`, i.e. the indices `(0,2,4,3), (2,4,0,5), (4,0,2,1)`. -/
def lucasCyclic (i j k r : Fin 10) : Prop :=
  (i = 0 ∧ j = 2 ∧ k = 4 ∧ r = 3) ∨ (i = 2 ∧ j = 4 ∧ k = 0 ∧ r = 5) ∨
    (i = 4 ∧ j = 0 ∧ k = 2 ∧ r = 1)

/-- Lucas's `E_i = {x ∈ B : x_j = x_k = 1, x_i < 1, x(79) < 1}` (indices as in
`lucasCyclic`; Lucas's players `7, 9` are the indices `6, 8`). -/
def lucasEi (i j k : Fin 10) (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x j = 1 ∧ x k = 1 ∧ x i < 1 ∧ x 6 + x 8 < 1

/-- Lucas's `E = E_1 ∪ E_3 ∪ E_5`. -/
def lucasE (x : Fin 10 → ℝ) : Prop :=
  lucasEi 0 2 4 x ∨ lucasEi 2 4 0 x ∨ lucasEi 4 0 2 x

/-- Lucas's `F_jk = {x ∈ B : x_j = x_k = 1, x(79) ≥ 1}` (without Lucas's "`- C`"). -/
def lucasFjk (j k : Fin 10) (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x j = 1 ∧ x k = 1 ∧ 1 ≤ x 6 + x 8

/-- Lucas's `F_p = {x ∈ B : x_p = 1, x_q < 1, x(35q), x(51q), x(13q) ≥ 2}` (without "`- C`");
`(p, q)` is `(6, 8)` (Lucas's `F_7`) or `(8, 6)` (Lucas's `F_9`). -/
def lucasFp (p q : Fin 10) (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x p = 1 ∧ x q < 1 ∧ 2 ≤ x 2 + x 4 + x q ∧ 2 ≤ x 4 + x 0 + x q ∧
    2 ≤ x 0 + x 2 + x q

/-- Lucas's `F_79 = {x ∈ B : x_7 = x_9 = 1}` (without "`- C`"). -/
def lucasF79 (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x 6 = 1 ∧ x 8 = 1

/-- Lucas's `F_135 = {x ∈ B : x_1 = x_3 = x_5 = 1}` (without "`- C`"). -/
def lucasF135 (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x 0 = 1 ∧ x 2 = 1 ∧ x 4 = 1

/-- Lucas's `F = F_35 ∪ F_51 ∪ F_13 ∪ F_7 ∪ F_9 ∪ F_79 ∪ F_135` (without "`- C`", so this
set contains Lucas's `F`). -/
def lucasF (x : Fin 10 → ℝ) : Prop :=
  lucasFjk 2 4 x ∨ lucasFjk 4 0 x ∨ lucasFjk 0 2 x ∨ lucasFp 6 8 x ∨ lucasFp 8 6 x ∨
    lucasF79 x ∨ lucasF135 x

/-! ### Points of `B` built from their odd coordinates -/

/-- The point of `B` with odd coordinates `a 0, a 2, a 4, a 6, a 8` (and `1 - a` on the
partners). -/
def lucasVec (a : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![a 0, 1 - a 0, a 2, 1 - a 2, a 4, 1 - a 4, a 6, 1 - a 6, a 8, 1 - a 8]

/-- `lucasVec a` agrees with `a` on the odd players. -/
theorem lucasVec_of_mem_odd (a : Fin 10 → ℝ) {h : Fin 10} (hh : h ∈ lucasOdd) :
    lucasVec a h = a h := by
  simp only [lucasOdd, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `lucasVec a` is in the core when `0 ≤ a ≤ 1` on the odd players and `a(13579) ≥ 4`. -/
theorem lucasVec_mem_core {a : Fin 10 → ℝ} (ha : ∀ h ∈ lucasOdd, 0 ≤ a h ∧ a h ≤ 1)
    (hs : 4 ≤ ∑ h ∈ lucasOdd, a h) : lucasVec a ∈ lucasGame.core := by
  rw [lucas_sum_odd] at hs
  obtain ⟨a0, a0'⟩ := ha 0 (by simp [lucasOdd])
  obtain ⟨a2, a2'⟩ := ha 2 (by simp [lucasOdd])
  obtain ⟨a4, a4'⟩ := ha 4 (by simp [lucasOdd])
  obtain ⟨a6, a6'⟩ := ha 6 (by simp [lucasOdd])
  obtain ⟨a8, a8'⟩ := ha 8 (by simp [lucasOdd])
  refine lucas_mem_core_of_B ⟨lucas_mem_imputations.2 ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · fin_cases i <;> simp [lucasVec] <;> linarith
  · rw [lucas_sum_univ]
    simp [lucasVec]
    ring
  all_goals simp [lucasVec]
  linarith

/-! ### Step (I): the core dominates everything outside `C ∪ E ∪ F` -/

/-- **Lucas, §5, the raising construction.** Let `x ∈ B` and let `T` be a set of odd players
with `x_h < 1` on `T`, `x(T) < |T| - 1 = v(T)`. Raise `x` on `T` towards `1`,
`y_h = x_h + t (1 - x_h)` with `t (|T| - x(T)) = |T| - 1 - x(T)`, put `y_h = 1` on the other odd
players and `1 - y` on the partners: then `y` is in the core and dominates `x` via `T`. -/
theorem lucas_raise {x : Fin 10 → ℝ} (hx : lucasB x) {T : Finset (Fin 10)} {n : ℕ}
    (hT : T ⊆ lucasOdd) (hne : T.Nonempty) (hcard : T.card = n)
    (hv : lucasGame.v T = n - 1) (hlt1 : ∀ h ∈ T, x h < 1)
    (hsum : ∑ h ∈ T, x h < n - 1) :
    ∃ y ∈ lucasGame.core, Dominates lucasGame T y x := by
  have hx0 : ∀ h, 0 ≤ x h := (lucas_mem_imputations.1 hx.1).1
  obtain ⟨t, ht0, ht1, htd⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      t * (n - ∑ h ∈ T, x h) = n - 1 - ∑ h ∈ T, x h := by
    have hd : 0 < (n : ℝ) - 1 - ∑ h ∈ T, x h := by linarith
    refine ⟨((n : ℝ) - 1 - ∑ h ∈ T, x h) / (n - ∑ h ∈ T, x h), div_pos hd (by linarith), ?_, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · exact div_mul_cancel₀ _ (show (0 : ℝ) < n - ∑ h ∈ T, x h by linarith).ne'
  set a : Fin 10 → ℝ := fun h => if h ∈ T then x h + t * (1 - x h) else 1 with ha
  have haT : ∀ h ∈ T, a h = x h + t * (1 - x h) := fun h hh => by simp [ha, hh]
  have ha01 : ∀ h ∈ lucasOdd, 0 ≤ a h ∧ a h ≤ 1 := by
    intro h _
    by_cases hh : h ∈ T
    · have h1 := hlt1 h hh
      have h0 := hx0 h
      rw [haT h hh]
      constructor <;> nlinarith [mul_pos ht0 (sub_pos.2 h1)]
    · simp [ha, hh]
  have hsumT : ∑ h ∈ T, a h = n - 1 := by
    rw [Finset.sum_congr rfl haT, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linear_combination htd
  have hodd : ∑ h ∈ lucasOdd, a h = 4 := by
    rw [← Finset.sum_sdiff hT, hsumT,
      Finset.sum_congr rfl (fun h hh => by simp [ha, (Finset.mem_sdiff.1 hh).2] :
        ∀ h ∈ lucasOdd \ T, a h = 1)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := Finset.card_sdiff_add_card_eq_card hT
    rw [hcard, show lucasOdd.card = 5 by decide] at hc
    have hc' : ((lucasOdd \ T).card : ℝ) + n = 5 := by exact_mod_cast hc
    linarith
  have hcore := lucasVec_mem_core ha01 hodd.ge
  refine ⟨lucasVec a, hcore, ⟨hne, Finset.subset_univ _⟩, core_subset_imputations _ hcore,
    hx.1, fun h hh => ?_, ?_⟩
  · rw [lucasVec_of_mem_odd a (hT hh), haT h hh]
    nlinarith [mul_pos ht0 (sub_pos.2 (hlt1 h hh))]
  · rw [Finset.sum_congr rfl (fun h hh => lucasVec_of_mem_odd a (hT hh)), hsumT, hv]

/-- **Lucas, §5, `A - B`.** If a pair has `x(p, q) < 1`, the point `c⁰` modified on that pair
to `x_p + e, x_q + e` (`2e = 1 - x(p,q)`) is in the core and dominates `x` via the pair. -/
theorem lucas_dom_pair {x : Fin 10 → ℝ} (hx : x ∈ imputations lucasGame) {p q : Fin 10}
    (hpq : (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 5) ∨ (p = 6 ∧ q = 7) ∨
      (p = 8 ∧ q = 9))
    (hlt : x p + x q < 1) :
    ∃ y ∈ lucasGame.core, Dominates lucasGame {p, q} y x := by
  have hx0 : ∀ h, 0 ≤ x h := (lucas_mem_imputations.1 hx).1
  have hp : p ∈ lucasOdd ∧ p ≠ q ∧ ({p, q} : Finset (Fin 10)) ∈ lucasPairs := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide +kernel
  set e : ℝ := (1 - x p - x q) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  set a : Fin 10 → ℝ := fun h => if h = p then x p + e else 1 with ha
  have hap : a p = x p + e := by simp [ha]
  have hq : lucasVec a q = 1 - a p := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have ha01 : ∀ h ∈ lucasOdd, 0 ≤ a h ∧ a h ≤ 1 := by
    intro h _
    by_cases hh : h = p
    · subst hh
      rw [hap]
      have := hx0 h
      have := hx0 q
      constructor <;> linarith
    · simp [ha, hh]
  have hodd : 4 ≤ ∑ h ∈ lucasOdd, a h := by
    rw [← Finset.add_sum_erase _ _ hp.1,
      Finset.sum_congr rfl (fun h hh => by simp [ha, (Finset.mem_erase.1 hh).1] :
        ∀ h ∈ lucasOdd.erase p, a h = 1)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hp.1, show lucasOdd.card = 5 by decide]
    have := (ha01 p hp.1).1
    norm_num
    linarith
  have hcore := lucasVec_mem_core ha01 hodd
  refine ⟨lucasVec a, hcore, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩,
    core_subset_imputations _ hcore, hx, fun h hh => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · rw [lucasVec_of_mem_odd a hp.1, hap]
      linarith
    · rw [hq, hap, he]
      linarith
  · rw [Finset.sum_pair hp.2.1, lucasVec_of_mem_odd a hp.1, hq, lucasV_pair hp.2.2]
    linarith

/-- **Lucas, §5, step (I).** Every imputation outside `C ∪ E ∪ F` is dominated by a core
point (`Dom C ⊇ (A - B) ∪ (B - (C ∪ E ∪ F))`). Our `F` omits Lucas's "`- C`", which only
strengthens the hypothesis `x ∉ F` by points of `C`, already excluded. -/
theorem lucas_step_I {x : Fin 10 → ℝ} (hx : x ∈ imputations lucasGame)
    (hC : x ∉ lucasGame.core) (hE : ¬ lucasE x) (hF : ¬ lucasF x) :
    ∃ y ∈ lucasGame.core, ∃ S, Dominates lucasGame S y x := by
  have hx0 := (lucas_mem_imputations.1 hx).1
  have hs := (lucas_mem_imputations.1 hx).2
  rw [lucas_sum_univ] at hs
  by_cases hB : lucasB x
  swap
  · have hp : x 0 + x 1 < 1 ∨ x 2 + x 3 < 1 ∨ x 4 + x 5 < 1 ∨ x 6 + x 7 < 1 ∨
        x 8 + x 9 < 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      exact hB ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases hp with h | h | h | h | h
    · exact (lucas_dom_pair hx (Or.inl ⟨rfl, rfl⟩) h).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inl ⟨rfl, rfl⟩)) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
  have hodd : x 0 + x 2 + x 4 + x 6 + x 8 < 4 :=
    lt_of_not_ge fun h => hC (lucas_mem_core_of_B hB h)
  have hb := lucasB_bounds hB
  simp only [lucasE, lucasF, not_or] at hE hF
  obtain ⟨hE1, hE3, hE5⟩ := hE
  obtain ⟨hF35, hF51, hF13, hF7, hF9, hF79, hF135⟩ := hF
  rcases (hb 0).2.eq_or_lt with a0 | a0 <;> rcases (hb 2).2.eq_or_lt with a2 | a2 <;>
    rcases (hb 4).2.eq_or_lt with a4 | a4
  · exact absurd ⟨hB, a0, a2, a4⟩ hF135
  · rcases lt_or_ge (x 6 + x 8) 1 with h | h
    · exact absurd ⟨hB, a0, a2, a4, h⟩ hE5
    · exact absurd ⟨hB, a0, a2, h⟩ hF13
  · rcases lt_or_ge (x 6 + x 8) 1 with h | h
    · exact absurd ⟨hB, a4, a0, a2, h⟩ hE3
    · exact absurd ⟨hB, a4, a0, h⟩ hF51
  · -- only `x_1 = 1` (Lucas's player 1)
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {2, 4, 8}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a2, a4, a8])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {2, 4, 6}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a2, a4, a6])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {2, 4, 6, 8}) (n := 4) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_three (by simp [lucasThrees])]; norm_num)
        (by simp [a2, a4, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
  · rcases lt_or_ge (x 6 + x 8) 1 with h | h
    · exact absurd ⟨hB, a2, a4, a0, h⟩ hE1
    · exact absurd ⟨hB, a2, a4, h⟩ hF35
  · -- only `x_3 = 1`
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 4, 8}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a4, a8])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 4, 6}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a4, a6])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {0, 4, 6, 8}) (n := 4) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_three (by simp [lucasThrees])]; norm_num)
        (by simp [a0, a4, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
  · -- only `x_5 = 1`
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 2, 8}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a2, a8])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 2, 6}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a2, a6])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {0, 2, 6, 8}) (n := 4) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_three (by simp [lucasThrees])]; norm_num)
        (by simp [a0, a2, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
  · -- no `x_i = 1`
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      rcases hd with hd | hd | hd
      · exact (lucas_raise hB (T := {2, 4, 8}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a2, a4, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 4, 8}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a4, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 2, 8}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a2, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      rcases hd with hd | hd | hd
      · exact (lucas_raise hB (T := {2, 4, 6}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a2, a4, a6]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 4, 6}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a4, a6]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 2, 6}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a2, a6]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {0, 2, 4, 6, 8}) (n := 5) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [show ({0, 2, 4, 6, 8} : Finset (Fin 10)) = lucasOdd from rfl,
        lucasV_odd]; norm_num)
        (by simp [a0, a2, a4, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩

/-! ### Which coalitions can dominate inside `B` (Lucas §6, (10)–(12)) -/

/-- The coalitions of positive worth other than `N` and the pairs: `{1,3,5,7,9}`, the three
coalitions of worth `3` and the nine of worth `2`. -/
def lucasMid : Finset (Finset (Fin 10)) :=
  insert lucasOdd (lucasThrees ∪ lucasTwos)

/-- **Lucas, §6, (10)–(11).** If `y` dominates `x` via `S` and both lie in `B`, then `S` is
one of the coalitions in `lucasMid` (not `N`, not a pair, not of worth `0`), and `x_h < 1` for
all `h ∈ S` (since `x_h < y_h ≤ 1`). -/
theorem lucas_dominates_coalition {x y : Fin 10 → ℝ} (hx : lucasB x) (hy : lucasB y)
    {S : Finset (Fin 10)} (h : Dominates lucasGame S y x) :
    S ∈ lucasMid ∧ ∀ i ∈ S, x i < 1 := by
  obtain ⟨hS, hyI, hxI, hlt, hle⟩ := h
  have hx0 := (lucas_mem_imputations.1 hxI).1
  have hsum : ∑ i ∈ S, x i < ∑ i ∈ S, y i := Finset.sum_lt_sum_of_nonempty hS.1 hlt
  have hpos : 0 < lucasGame.v S :=
    lt_of_le_of_lt (Finset.sum_nonneg fun i _ => hx0 i) (hsum.trans_le hle)
  have hP := lucas_mem_positive_of_pos hpos
  have hnu : S ≠ Finset.univ := by
    rintro rfl
    have h1 := (lucas_mem_imputations.1 hxI).2
    have h2 := (lucas_mem_imputations.1 hyI).2
    linarith
  have hnp : S ∉ lucasPairs := fun hp => by
    rw [lucasB_sum_pair hx hp] at hsum
    rw [lucasV_pair hp] at hle
    linarith
  refine ⟨?_, fun i hi => (hlt i hi).trans_le (lucasB_bounds hy i).2⟩
  simp only [lucasPositive, lucasMid, Finset.mem_insert, Finset.mem_union] at hP ⊢
  tauto

/-- **Lucas, §6, (12).** If `x ∈ E_i` and `y ∈ B` dominates `x` via `S`, then
`S = {i, r, 7, 9}` (indices `{i, r, 6, 8}`). -/
theorem lucas_dominates_Ei {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasB y) {S : Finset (Fin 10)}
    (h : Dominates lucasGame S y x) : S = {i, r, 6, 8} := by
  obtain ⟨hM, h1⟩ := lucas_dominates_coalition hx.1 hy h
  have hj : j ∉ S := fun hj => by
    have := h1 j hj
    rw [hx.2.1] at this
    exact lt_irrefl 1 this
  have hk : k ∉ S := fun hk => by
    have := h1 k hk
    rw [hx.2.2.1] at this
    exact lt_irrefl 1 this
  have key : ∀ T ∈ lucasMid, j ∉ T → k ∉ T → T = {i, r, 6, 8} := by
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      decide +kernel
  exact key S hM hj hk

/-- `E` as a union over the cyclic quadruples. -/
theorem lucasE_iff {x : Fin 10 → ℝ} :
    lucasE x ↔ ∃ i j k r, lucasCyclic i j k r ∧ lucasEi i j k x := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, 2, 4, 3, Or.inl ⟨rfl, rfl, rfl, rfl⟩, h⟩
    · exact ⟨2, 4, 0, 5, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), h⟩
    · exact ⟨4, 0, 2, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), h⟩
  · rintro ⟨i, j, k, r, hc, h⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Points of `E` lie in `B`. -/
theorem lucasE_B {x : Fin 10 → ℝ} (hx : lucasE x) : lucasB x := by
  rcases hx with h | h | h <;> exact h.1

/-- Points of `F` lie in `B`. -/
theorem lucasF_B {x : Fin 10 → ℝ} (hx : lucasF x) : lucasB x := by
  rcases hx with h | h | h | h | h | h | h <;> exact h.1

/-- **Lucas, §4.** `C ∩ E = ∅`. -/
theorem lucas_core_not_E {x : Fin 10 → ℝ} (hx : x ∈ lucasGame.core) : ¬ lucasE x := by
  have ho := (lucas_mem_core_iff.1 hx).2
  have hb := lucasB_bounds (lucas_core_subset_B hx)
  have b0 := (hb 0).2
  have b2 := (hb 2).2
  have b4 := (hb 4).2
  rintro (⟨-, h1, h2, h3, h4⟩ | ⟨-, h1, h2, h3, h4⟩ | ⟨-, h1, h2, h3, h4⟩) <;> linarith

/-- **Lucas, §4.** `E ∩ F = ∅`. -/
theorem lucas_E_not_F {x : Fin 10 → ℝ} (hx : lucasE x) : ¬ lucasF x := by
  have hb := lucasB_bounds (lucasE_B hx)
  have b6 := (hb 6).1
  have b8 := (hb 8).1
  rcases hx with ⟨-, e1, e2, e3, e4⟩ | ⟨-, e1, e2, e3, e4⟩ | ⟨-, e1, e2, e3, e4⟩ <;>
    rintro (⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, -⟩ |
      ⟨-, f1, f2, -⟩ | ⟨-, f1, f2⟩ | ⟨-, f1, f2, f3⟩) <;> linarith

end OR.StableSetsNucleolus
