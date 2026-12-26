/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Afriat inequalities for general matrices

Chambers and Echenique, *Revealed Preference Theory*, §3.1.2, pp. 44-45: the constructive solution
of the Afriat inequalities. Everything is stated for a matrix `a k l` over an ordered field; in the
application to demand data `a k l = p k · (x l - x k)`, and `a k l = g k (x l)` for general budget
sets. `a k l ≤ 0` says that `k` is revealed preferred to `l`, and `a k l < 0` that it is strictly.

* `MatrixGARP a`: the pair `⟨a k l ≤ 0, a k l < 0⟩` is acyclic.
* `AfriatNumbers a U lam`: positive numbers with `U l ≤ U k + lam k * a k l`.
* `matrixGARP_iff_afriatNumbers`: for a finite index type the first holds iff the second has a
  solution. No condition on the diagonal is needed: acyclicity already gives `0 ≤ a k k`.
* `afriat_recursion_solves`, `afriatRun`, `afriat_algorithm`: the recursion of p. 45, first for any
  choice allowed by (3.4) and (3.5), then as an explicit program that runs through the levels.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-- The matrix form of GARP: the pair `⟨a k l ≤ 0, a k l < 0⟩` is acyclic. -/
def MatrixGARP {κ F : Type*} [Zero F] [LinearOrder F] (a : κ → κ → F) : Prop :=
  AcyclicPair (fun k l => a k l ≤ 0) fun k l => a k l < 0

/-- The matrix form of WARP: no cycles of length two. -/
def MatrixWARP {κ F : Type*} [Zero F] [LinearOrder F] (a : κ → κ → F) : Prop :=
  ∀ k l, a k l ≤ 0 → ¬ a l k < 0

variable {κ F : Type*} [Field F] [LinearOrder F]

/-- Strictly positive solutions `U`, `lam` of the **Afriat inequalities** of a matrix. -/
structure AfriatNumbers (a : κ → κ → F) (U lam : κ → F) : Prop where
  value_pos : ∀ k, 0 < U k
  mult_pos : ∀ k, 0 < lam k
  ineq : ∀ k l, U l ≤ U k + lam k * a k l

variable {a : κ → κ → F}

omit [Field F] in
theorem matrixGARP_isOrderPair [Zero F] (a : κ → κ → F) :
    IsOrderPair (fun k l => a k l ≤ 0) fun k l => a k l < 0 := fun _ _ h => h.le

theorem MatrixGARP.diag_nonneg (h : MatrixGARP a) (k : κ) : 0 ≤ a k k :=
  not_lt.1 (h k k ReflTransGen.refl)

theorem MatrixGARP.matrixWARP (h : MatrixGARP a) : MatrixWARP a :=
  fun k l hkl hlk => h k l (ReflTransGen.single hkl) hlk

/-- GARP through closed sequences, as on p. 37: weak inequalities around a cycle are equalities. -/
theorem matrixGARP_iff_seq : MatrixGARP a ↔ ∀ (L : ℕ) (k : ℕ → κ), k L = k 0 →
    (∀ i < L, a (k i) (k (i + 1)) ≤ 0) → ∀ i < L, a (k i) (k (i + 1)) = 0 := by
  constructor
  · intro h L k hL hk i hi
    refine le_antisymm (hk i hi) (not_lt.1 (h (k (i + 1)) (k i) ?_))
    have h1 : ReflTransGen (fun k l => a k l ≤ 0) (k (i + 1)) (k L) :=
      reflTransGen_iff_seq.2 ⟨L - (i + 1), fun j => k (i + 1 + j), rfl,
        by simp only; congr 1; lia, fun j hj => hk (i + 1 + j) (by lia)⟩
    have h2 : ReflTransGen (fun k l => a k l ≤ 0) (k 0) (k i) :=
      reflTransGen_iff_seq.2 ⟨i, k, rfl, rfl, fun j hj => hk j (by lia)⟩
    exact h1.trans (hL ▸ h2)
  · intro h x y hxy hP
    obtain ⟨n, s, h0, hn, hs⟩ := reflTransGen_iff_seq.1 hxy
    have := h (n + 1) (fun i => if i ≤ n then s i else x) (by simp [h0]) (fun i hi => ?_) n
      n.lt_succ_self
    · simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self, hn] at this
      exact hP.ne this
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · simpa [h1.le, Nat.succ_le_of_lt h1] using hs i h1
      · simpa [hn] using hP.le

/-! ### The Afriat inequalities imply GARP -/

variable [IsStrictOrderedRing F]

/-- It suffices that the inequalities hold for the pairs with `a k l ≤ 0` (Remark 3.6), and the
positivity of `U` plays no role. -/
theorem matrixGARP_of_reduced {U lam : κ → F} (hlam : ∀ k, 0 < lam k)
    (h : ∀ k l, a k l ≤ 0 → U l ≤ U k + lam k * a k l) : MatrixGARP a := by
  intro x y hxy hP
  have hle : U y ≤ U x := by
    clear hP
    induction hxy with
    | refl => exact le_rfl
    | @tail b c _ hbc ih =>
      have := mul_nonpos_of_nonneg_of_nonpos (hlam b).le hbc
      linarith [h b c hbc]
  have := mul_neg_of_pos_of_neg (hlam y) hP
  linarith [h y x hP.le]

theorem AfriatNumbers.matrixGARP {U lam : κ → F} (h : AfriatNumbers a U lam) : MatrixGARP a :=
  matrixGARP_of_reduced h.mult_pos fun k l _ => h.ineq k l

/-- Adding a constant makes the numbers `U` positive, p. 42. -/
theorem exists_afriatNumbers_of_ineq [Finite κ] {U lam : κ → F} (hlam : ∀ k, 0 < lam k)
    (h : ∀ k l, U l ≤ U k + lam k * a k l) : ∃ c, AfriatNumbers a (fun k => U k + c) lam := by
  have := Fintype.ofFinite κ
  refine ⟨∑ k, |U k| + 1, fun k => ?_, hlam, fun k l => by linarith [h k l]⟩
  have := Finset.single_le_sum (f := fun k => |U k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
  linarith [neg_abs_le (U k)]

/-! ### Levels -/

/-- A numbering of the levels `I_J, …, I_1` of p. 45, the best level having number `0`: revealed
preference never points to a better level, and strict revealed preference points to a worse one. -/
def IsRanking {κ F : Type*} [Zero F] [LinearOrder F] (a : κ → κ → F) (r : κ → ℕ) : Prop :=
  (∀ k l, a k l ≤ 0 → r k ≤ r l) ∧ ∀ k l, a k l < 0 → r k < r l

omit [IsStrictOrderedRing F] in
/-- Under GARP the levels exist: count the observations that are strictly better in the transitive
closure of the revealed preference relation. There are at most as many levels as observations.
This is the elementary construction promised in footnote 4, p. 45. -/
theorem exists_ranking [Fintype κ] (h : MatrixGARP a) :
    ∃ r : κ → ℕ, IsRanking a r ∧ ∀ k, r k < Fintype.card κ := by
  classical
  let Q : κ → κ → Prop := ReflTransGen fun k l => a k l ≤ 0
  let S : κ → Finset κ := fun k => Finset.univ.filter fun m => Q m k ∧ ¬ Q k m
  have hsub : ∀ k l, a k l ≤ 0 → S k ⊆ S l := by
    intro k l hkl m hm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨hm.1.tail hkl, fun hlm => hm.2 (ReflTransGen.head hkl hlm)⟩
  refine ⟨fun k => (S k).card, ⟨fun k l hkl => Finset.card_le_card (hsub k l hkl),
    fun k l hkl => Finset.card_lt_card ?_⟩, fun k => ?_⟩
  · refine ⟨hsub k l hkl.le, fun hc => ?_⟩
    have hk : k ∈ S l := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ReflTransGen.single hkl.le, fun hlk => h l k hlk hkl⟩
    have := hc hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 this.1
  · refine Finset.card_lt_univ_of_notMem (x := k) ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hc => hc.2 hc.1

omit [IsStrictOrderedRing F] in
/-- The two aspects of the partition noted on p. 45: within a level `a k l ≥ 0`, and `a l k > 0`
when `k` is in a better level than `l`. -/
theorem IsRanking.aspects {r : κ → ℕ} (hr : IsRanking a r) :
    (∀ k l, r k = r l → 0 ≤ a k l) ∧ ∀ k l, r k < r l → 0 < a l k :=
  ⟨fun k l hkl => not_lt.1 fun h => (hr.2 k l h).ne hkl,
    fun k l hkl => not_le.1 fun h => (hr.1 l k h).not_gt hkl⟩

/-! ### The recursion -/

/-- **The constructive proof of Afriat's theorem** (Chambers-Echenique, p. 45), for any choices that
the text allows: `U` is constant on levels, a worse level satisfies the two inequalities (3.4)
against every better observation, and `lam l` is at least every quotient in (3.5). Then all Afriat
inequalities hold. -/
theorem afriat_recursion_solves {r : κ → ℕ} (hr : IsRanking a r) {U lam : κ → F}
    (hlam : ∀ k, 0 < lam k) (hlevel : ∀ k l, r k = r l → U k = U l)
    (h34 : ∀ k l, r k < r l → U l < U k ∧ U l < U k + lam k * a k l)
    (h35 : ∀ k l, r k < r l → (U k - U l) / a l k ≤ lam l) (k l : κ) :
    U l ≤ U k + lam k * a k l := by
  rcases lt_trichotomy (r k) (r l) with h | h | h
  · exact (h34 k l h).2.le
  · have := mul_nonneg (hlam k).le (hr.aspects.1 k l h)
    linarith [hlevel k l h]
  · have := (div_le_iff₀ (hr.aspects.2 l k h)).1 (h35 l k h)
    linarith

/-- A value `V_j` satisfying (3.4), computed from the numbers `s` of the levels before `n`. -/
def stepValue [Fintype κ] (a : κ → κ → F) (r : κ → ℕ) (n : ℕ) (s : κ → F × F) : F :=
  -(∑ k with r k < n, (|(s k).1| + ∑ l, |(s k).2 * a k l|)) - 1

/-- One step of the recursion on p. 45: the pairs `(U, lam)` of level `n` are computed from those of
the better levels. The best level gets `(1, 1)`; otherwise `lam l` is the maximum in (3.5). -/
def afriatStep [Fintype κ] (a : κ → κ → F) (r : κ → ℕ) (n : ℕ) (s : κ → F × F) (l : κ) : F × F :=
  if r l = n then
    if h : (Finset.univ.filter fun k => r k < n).Nonempty then
      (stepValue a r n s, (Finset.univ.filter fun k => r k < n).sup' h fun k =>
        ((s k).1 - stepValue a r n s) / a l k)
    else (1, 1)
  else s l

/-- The recursion of p. 45 after the first `n` levels. -/
def afriatRun [Fintype κ] (a : κ → κ → F) (r : κ → ℕ) : ℕ → κ → F × F
  | 0 => fun _ => (1, 1)
  | n + 1 => afriatStep a r n (afriatRun a r n)

omit [IsStrictOrderedRing F] in
theorem afriatRun_stable [Fintype κ] {r : κ → ℕ} {l : κ} {n : ℕ} (h : r l < n) :
    afriatRun a r n l = afriatRun a r (r l + 1) l := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | rfl
    · rw [← ih h1, afriatRun, afriatStep]
      simp only [h1.ne, ↓reduceIte]
    · rfl

theorem stepValue_spec [Fintype κ] {r : κ → ℕ} {n : ℕ} {s : κ → F × F} {k : κ} (hk : r k < n)
    (l : κ) : stepValue a r n s < (s k).1 ∧ stepValue a r n s < (s k).1 + (s k).2 * a k l := by
  have h1 : |(s k).1| + ∑ l, |(s k).2 * a k l| ≤
      ∑ k with r k < n, (|(s k).1| + ∑ l, |(s k).2 * a k l|) :=
    Finset.single_le_sum (f := fun k => |(s k).1| + ∑ l, |(s k).2 * a k l|)
      (fun i _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
  have h2 : |(s k).2 * a k l| ≤ ∑ l, |(s k).2 * a k l| :=
    Finset.single_le_sum (f := fun l => |(s k).2 * a k l|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h3 := neg_abs_le (s k).1
  have h4 := neg_abs_le ((s k).2 * a k l)
  have h5 := abs_nonneg ((s k).2 * a k l)
  unfold stepValue
  constructor <;> linarith

/-- **Correctness of the algorithm on p. 45.** After `N` steps, where `N` exceeds every level number
(by `exists_ranking` as many steps as there are observations suffice), the recursion has produced
positive multipliers and values that solve all Afriat inequalities, with equal values within a
level and larger values in better levels. -/
theorem afriat_algorithm [Fintype κ] {r : κ → ℕ} (hr : IsRanking a r) {N : ℕ}
    (hN : ∀ k, r k < N) :
    (∀ k, 0 < (afriatRun a r N k).2) ∧
      (∀ k l, (afriatRun a r N l).1 ≤
        (afriatRun a r N k).1 + (afriatRun a r N k).2 * a k l) ∧
      (∀ k l, r k = r l → (afriatRun a r N k).1 = (afriatRun a r N l).1) ∧
      ∀ k l, r k < r l → (afriatRun a r N l).1 < (afriatRun a r N k).1 := by
  set s := afriatRun a r N with hs
  have hold : ∀ k l, r k < r l → afriatRun a r (r l) k = s k := fun k l h => by
    rw [hs, afriatRun_stable h, afriatRun_stable (hN k)]
  have hnew : ∀ l, s l = afriatStep a r (r l) (afriatRun a r (r l)) l := fun l => by
    rw [hs, afriatRun_stable (hN l)]
    rfl
  have hval : ∀ l, (∃ k, r k < r l) → (s l).1 = stepValue a r (r l) (afriatRun a r (r l)) := by
    rintro l ⟨k, hk⟩
    have hne : (Finset.univ.filter fun k => r k < r l).Nonempty :=
      ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
    rw [hnew l, afriatStep]
    simp only [↓reduceIte, hne, ↓reduceDIte]
  have hone : ∀ l, (¬ ∃ k, r k < r l) → s l = (1, 1) := by
    intro l hl
    have hne : ¬ (Finset.univ.filter fun k => r k < r l).Nonempty := by
      rintro ⟨k, hk⟩
      exact hl ⟨k, (Finset.mem_filter.1 hk).2⟩
    rw [hnew l, afriatStep]
    simp only [↓reduceIte, hne, ↓reduceDIte]
  have h34 : ∀ k l, r k < r l → (s l).1 < (s k).1 ∧ (s l).1 < (s k).1 + (s k).2 * a k l := by
    intro k l h
    have := stepValue_spec (a := a) (s := afriatRun a r (r l)) h l
    rwa [hold k l h, ← hval l ⟨k, h⟩] at this
  have h35 : ∀ k l, r k < r l → ((s k).1 - (s l).1) / a l k ≤ (s l).2 := by
    intro k l h
    have hk : k ∈ Finset.univ.filter fun k => r k < r l :=
      Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩
    have hne : (Finset.univ.filter fun k => r k < r l).Nonempty := ⟨k, hk⟩
    have h2 : (s l).2 = (Finset.univ.filter fun k => r k < r l).sup' hne fun k =>
        ((afriatRun a r (r l) k).1 - stepValue a r (r l) (afriatRun a r (r l))) / a l k := by
      rw [hnew l, afriatStep]
      simp only [↓reduceIte, hne, ↓reduceDIte]
    rw [h2, hval l ⟨k, h⟩, ← hold k l h]
    exact Finset.le_sup' (fun k => ((afriatRun a r (r l) k).1 -
      stepValue a r (r l) (afriatRun a r (r l))) / a l k) hk
  have hlam : ∀ l, 0 < (s l).2 := by
    intro l
    by_cases hl : ∃ k, r k < r l
    · obtain ⟨k, hk⟩ := hl
      exact (div_pos (sub_pos.2 (h34 k l hk).1) (hr.aspects.2 k l hk)).trans_le (h35 k l hk)
    · simp [hone l hl]
  have hlevel : ∀ k l, r k = r l → (s k).1 = (s l).1 := by
    intro k l h
    by_cases hl : ∃ m, r m < r l
    · rw [hval l hl, hval k (h ▸ hl), h]
    · rw [hone l hl, hone k (h ▸ hl)]
  exact ⟨hlam, afriat_recursion_solves hr (U := fun k => (s k).1) (lam := fun k => (s k).2) hlam
    hlevel h34 h35, hlevel, fun k l h => (h34 k l h).1⟩

/-- An instance of the levels: observation `0` is strictly revealed preferred to observation `1`. -/
theorem isRanking_instance :
    IsRanking (fun k l : Fin 2 => ![![(0 : F), -1], ![2, 0]] k l) fun k => (k : ℕ) := by
  constructor <;> simp [Fin.forall_fin_two]

/-! ### The equivalence -/

/-- **GARP of a matrix is equivalent to the solvability of its Afriat inequalities**, for a finite
index type and any ordered field. -/
theorem matrixGARP_iff_afriatNumbers [Finite κ] (a : κ → κ → F) :
    MatrixGARP a ↔ ∃ U lam, AfriatNumbers a U lam := by
  refine ⟨fun h => ?_, fun ⟨U, lam, h⟩ => h.matrixGARP⟩
  have := Fintype.ofFinite κ
  obtain ⟨r, hr, hN⟩ := exists_ranking h
  obtain ⟨h1, h2, -⟩ := afriat_algorithm hr hN
  obtain ⟨c, hc⟩ := exists_afriatNumbers_of_ineq h1 h2
  exact ⟨_, _, hc⟩

/-- **Remark 3.6** for matrices: the full system has a solution iff the smaller system has one, in
which only the pairs with `a k l ≤ 0` appear. -/
theorem afriatNumbers_iff_reduced [Finite κ] (a : κ → κ → F) :
    (∃ U lam, AfriatNumbers a U lam) ↔ ∃ U lam : κ → F, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, a k l ≤ 0 → U l ≤ U k + lam k * a k l :=
  ⟨fun ⟨U, lam, h⟩ => ⟨U, lam, h.value_pos, h.mult_pos, fun k l _ => h.ineq k l⟩,
    fun ⟨_, _, _, hlam, h⟩ => (matrixGARP_iff_afriatNumbers a).1 (matrixGARP_of_reduced hlam h)⟩

/-- An instance: the matrix of two observations of which the first is strictly revealed preferred to
the second, with explicit Afriat numbers. -/
theorem afriatNumbers_instance :
    AfriatNumbers (fun k l : Fin 2 => ![![(0 : F), -1], ![2, 0]] k l) ![2, 1] ![1, 1] := by
  constructor <;> intro k
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · intro l
    fin_cases k <;> fin_cases l <;> norm_num

end CE.RationalDemand
