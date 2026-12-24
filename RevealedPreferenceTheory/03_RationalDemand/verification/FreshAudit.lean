import CEFoundations.OrderPairs
import CEFoundations.UtilityRepresentation
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import CEFoundations.LinearAlternative
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import CEAbstractChoice.Definitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.ModEq
import CEFoundations.CyclicMonotonicity
import CEFoundations.Supergradients
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.TFAE
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ChoicePreferenceUtility.CountableUtility
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Calculus.LineDeriv.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumption datasets

Chambers and Echenique, *Revealed Preference Theory*, Chapter 3 (pp. 34-48): consumption spaces,
datasets, the revealed preference pair, the axioms WARP, GARP and SARP, and rationalization.

Bundles and prices are vectors `ι → ℝ` over a finite set `ι` of goods, with `p ⬝ᵥ x` for the
book's `p · x`. The observations are indexed by a type `κ`; the book has `κ = {1, …, K}` with
`K ≥ 1`, and a theorem assumes `[Finite κ]` and `[Nonempty κ]` where it needs them. Preferences on
the consumption space `X` are relations on the subtype `X`. The revealed preference relations are
stated on the whole space: every bundle in a cycle is an observed one, so nothing changes.
-/

namespace CE.RationalDemand

open CE.Foundations

/-- A **consumption space** (Chambers-Echenique, p. 34): a set of nonnegative bundles in which one
can always add a little of every good. -/
structure IsConsumptionSpace {ι : Type*} (X : Set (ι → ℝ)) : Prop where
  nonneg : ∀ x ∈ X, 0 ≤ x
  add_mem : ∀ x ∈ X, ∀ ε > 0, ∃ δ, 0 < δ ∧ δ < ε ∧ (x + fun _ => δ) ∈ X

/-- A **consumption dataset** (p. 35): bundles `x k` in `X` bought at strictly positive prices
`p k`. The expenditure `p k ⬝ᵥ x k` is the income. -/
structure Dataset (κ : Type*) {ι : Type*} (X : Set (ι → ℝ)) where
  /-- the observed bundles -/
  x : κ → ι → ℝ
  /-- the observed prices -/
  p : κ → ι → ℝ
  mem : ∀ k, x k ∈ X
  price_pos : ∀ k i, 0 < p k i

namespace Dataset

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The revealed preference relation `≽ᴿ` (p. 36). -/
def Revealed (D : Dataset κ X) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k

/-- The strict revealed preference relation `≻ᴿ` (p. 36). -/
def StrictlyRevealed (D : Dataset κ X) (x y : ι → ℝ) : Prop :=
  ∃ k, x = D.x k ∧ D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k

/-- The **weak axiom of revealed preference** (p. 35). -/
def WARP (D : Dataset κ X) : Prop :=
  ∀ k l, D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k → ¬ D.p l ⬝ᵥ D.x k < D.p l ⬝ᵥ D.x l

/-- The **generalized axiom of revealed preference** (p. 37). -/
def GARP (D : Dataset κ X) : Prop :=
  AcyclicPair D.Revealed D.StrictlyRevealed

/-- `R` **weakly rationalizes** the dataset (p. 35). -/
def WeaklyRationalizes (R : X → X → Prop) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y : X, D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k → R ⟨D.x k, D.mem k⟩ y

/-- The utility `u` **weakly rationalizes** the dataset (p. 35). -/
def UtilityRationalizes (u : (ι → ℝ) → ℝ) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y ∈ X, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → u y ≤ u (D.x k)

end Dataset

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Afriat inequalities by the Theorem of the Alternative

Chambers and Echenique, *Revealed Preference Theory*, §3.1.1, pp. 42-44 (and p. 47 for general
budget sets): the proof that GARP gives a solution of the Afriat inequalities by linear duality.

* `afriatRow`, `multRow`: the rows of the matrix `B` of pp. 42-43; `afriat_rows_iff`.
* `AfriatMultipliers a η ζ`: the weights `η`, `ζ` with (3.1) and (3.2), written out column by column
  (`multipliers_iff_rows`).
* `afriat_alternative`: the inequalities have no solution iff such weights exist.
* `AfriatMultipliers.start`, `AfriatMultipliers.step` (display (3.3)), `AfriatMultipliers.cancel`
  (the weights `η'` of p. 44), and `AfriatMultipliers.not_matrixGARP`: the weights yield a cycle.

**Correction.** The text takes weights with the *minimum* number of zero entries. The argument needs
the *maximum* number: `claim_3_1_1_maximum_zeros` proves the step with the maximum, and
`claim_3_1_1_minimum_zeros_printed_false` gives data on which weights with the minimum number of
zeros do carry a cycle without strict comparison.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

variable {κ F : Type*} [Field F] [LinearOrder F]

/-- The row `(i, j)` of `B` (p. 42): `1_i - 1_j` in the first `K` columns and `a i j` in column `i'`
among the last `K`. -/
def afriatRow [DecidableEq κ] (a : κ → κ → F) (i j : κ) : κ ⊕ κ → F :=
  Sum.elim (fun k => (if k = i then 1 else 0) - if k = j then 1 else 0)
    fun k => if k = i then a i j else 0

/-- The row `i` among the last `K` rows of `B` (p. 43): `1` in column `i'`. -/
def multRow [DecidableEq κ] (F : Type*) [Field F] (i : κ) : κ ⊕ κ → F :=
  Sum.elim (fun _ => 0) fun k => if k = i then 1 else 0

/-- The weights of (3.1) and (3.2), p. 43. The pairs `(i, i)` do not belong to the index set `A`, so
their weight is zero. `col` is (3.1) in the columns `i` and `col'` is (3.1) in the columns `i'`. -/
structure AfriatMultipliers [Fintype κ] (a η : κ → κ → F) (ζ : κ → F) : Prop where
  nonneg : ∀ i j, 0 ≤ η i j
  diag : ∀ i, η i i = 0
  nonneg' : ∀ i, 0 ≤ ζ i
  pos : ∃ h, 0 < ζ h
  col : ∀ i, ∑ j, η i j = ∑ j, η j i
  col' : ∀ i, ζ i + ∑ j, η i j * a i j = 0

variable [Fintype κ] {a η : κ → κ → F} {ζ : κ → F}

omit [LinearOrder F] in
/-- The vector `(U, lam)` satisfies the inequalities in (III) iff `B_{(i,j)} · (U, lam) ≥ 0` and
`B_i · (U, lam) > 0`, p. 43: the values of the rows. -/
theorem afriat_rows_iff [DecidableEq κ] (a : κ → κ → F) (U lam : κ → F) (i j : κ) :
    afriatRow a i j ⬝ᵥ Sum.elim U lam = U i + lam i * a i j - U j ∧
      multRow F i ⬝ᵥ Sum.elim U lam = lam i := by
  constructor
  · simp only [afriatRow, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  · simp [multRow, dotProduct]

omit [LinearOrder F] in
/-- Equation (3.1), `∑ η_{(i,j)} B_{(i,j)} + ∑ ζ_h B_h = 0`, column by column. -/
theorem multipliers_iff_rows [DecidableEq κ] (a η : κ → κ → F) (ζ : κ → F) :
    (∀ c, ∑ h, ζ h * multRow F h c + ∑ p : κ × κ, η p.1 p.2 * afriatRow a p.1 p.2 c = 0) ↔
      (∀ i, ∑ j, η i j = ∑ j, η j i) ∧ ∀ i, ζ i + ∑ j, η i j * a i j = 0 := by
  rw [Sum.forall]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · have : ∑ p : κ × κ, η p.1 p.2 * afriatRow a p.1 p.2 (Sum.inl i) =
        ∑ j, η i j - ∑ j, η j i := by
      simp only [Fintype.sum_prod_type, afriatRow, Sum.elim_inl, mul_sub, mul_ite, mul_one,
        mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.sum_comm]
      simp
    rw [this]
    simp [multRow, sub_eq_zero]
  · have : ∑ p : κ × κ, η p.1 p.2 * afriatRow a p.1 p.2 (Sum.inr i) = ∑ j, η i j * a i j := by
      simp only [Fintype.sum_prod_type, afriatRow, Sum.elim_inr, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp
    rw [this]
    simp [multRow]

variable [IsStrictOrderedRing F]

/-! ### From weights to a cycle -/

/-- A positive weight `ζ i` leads to a strict comparison, p. 43. -/
theorem AfriatMultipliers.start (h : AfriatMultipliers a η ζ) {i : κ} (hi : 0 < ζ i) :
    ∃ j, 0 < η i j ∧ a i j < 0 := by
  by_contra hn
  have : 0 ≤ ∑ j, η i j * a i j := Finset.sum_nonneg fun j _ => by
    rcases (h.nonneg i j).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (not_lt.1 fun hc => hn ⟨j, h0, hc⟩)
  linarith [h.col' i]

/-- **Display (3.3)** (Chambers-Echenique, p. 43): a positive weight on `(i, j)` is followed by a
positive weight on some `(j, k)` with `j` revealed preferred to `k`. -/
theorem AfriatMultipliers.step (h : AfriatMultipliers a η ζ) {i j : κ} (hij : 0 < η i j) :
    ∃ k, 0 < η j k ∧ a j k ≤ 0 := by
  by_contra hn
  have h1 : 0 < ∑ k, η j k := by
    rw [h.col j]
    exact Finset.sum_pos' (fun k _ => h.nonneg k j) ⟨i, Finset.mem_univ i, hij⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : F))
    (g := fun k => η j k) (by simpa using h1)
  have h2 : 0 < ∑ k, η j k * a j k := by
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ k,
      mul_pos hk (not_le.1 fun hc => hn ⟨k, hk, hc⟩)⟩
    rcases (h.nonneg j l).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (not_le.1 fun hc => hn ⟨l, h0, hc⟩).le
  linarith [h.col' j, h.nonneg' j]

/-- The number of entries of `(η, ζ)` that equal zero, among the pairs `i ≠ j` and the last `K`. -/
noncomputable def zeroCount (η : κ → κ → F) (ζ : κ → F) : ℕ :=
  letI := Classical.decEq κ
  (Finset.univ.filter fun p : κ × κ => p.1 ≠ p.2 ∧ η p.1 p.2 = 0).card +
    (Finset.univ.filter fun h => ζ h = 0).card

/-- **The weights `η'` of p. 44.** A cycle, given by the set `O` of its members and the successor
map `f`, along which all weights are positive and all comparisons are equalities, can be subtracted;
the new weights have a zero entry on the cycle. -/
theorem AfriatMultipliers.cancel (h : AfriatMultipliers a η ζ) {O : Finset κ} {f : κ → κ}
    (hO : O.Nonempty) (hf : ∀ i ∈ O, f i ∈ O) (hinj : Set.InjOn f O)
    (hpos : ∀ i ∈ O, 0 < η i (f i)) (hzero : ∀ i ∈ O, a i (f i) = 0) :
    ∃ η' : κ → κ → F, AfriatMultipliers a η' ζ ∧ (∀ i j, η' i j ≤ η i j) ∧
      ∃ i ∈ O, η' i (f i) = 0 := by
  classical
  obtain ⟨m, hm, hmin⟩ := O.exists_min_image (fun i => η i (f i)) hO
  set t := η m (f m) with ht
  have ht0 : 0 < t := hpos m hm
  let e : κ → κ → F := fun i j => if i ∈ O ∧ j = f i then t else 0
  have he0 : ∀ i j, 0 ≤ e i j := fun i j => by
    simp only [e]
    split_ifs <;> [exact ht0.le; exact le_rfl]
  have hrow : ∀ i, ∑ j, e i j = if i ∈ O then t else 0 := fun i => by
    by_cases hi : i ∈ O <;> simp [e, hi]
  have himg : O.image f = O := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hf) (Finset.card_image_of_injOn hinj).ge
  have hcol : ∀ i, ∑ j, e j i = if i ∈ O then t else 0 := fun i => by
    by_cases hi : i ∈ O
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (himg.symm ▸ hi)
      rw [Finset.sum_eq_single j]
      · simp [e, hj, hi]
      · intro k _ hk
        have : ¬ (k ∈ O ∧ f j = f k) := fun hc => hk (hinj hc.1 hj hc.2.symm)
        simp only [e, this, ↓reduceIte]
      · exact fun hc => absurd (Finset.mem_univ j) hc
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (j ∈ O ∧ i = f j) := fun hc => hi (hc.2 ▸ hf j hc.1)
      simp only [e, this, ↓reduceIte]
  refine ⟨fun i j => η i j - e i j, ⟨fun i j => ?_, fun i => ?_, h.nonneg', h.pos, fun i => ?_,
    fun i => ?_⟩, fun i j => sub_le_self _ (he0 i j), m, hm, by simp [e, hm, ht]⟩
  · by_cases hij : i ∈ O ∧ j = f i
    · obtain ⟨hi, rfl⟩ := hij
      simpa [e, hi] using hmin i hi
    · simpa only [e, hij, ↓reduceIte, sub_zero] using h.nonneg i j
  · have : ¬ (i ∈ O ∧ i = f i) := fun hc => by
      have := hpos i hc.1
      rw [← hc.2, h.diag i] at this
      exact this.false
    simp only [e, this, ↓reduceIte, sub_zero, h.diag i]
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrow, hcol, h.col i]
  · rw [← h.col' i]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ O ∧ j = f i
    · obtain ⟨hi, rfl⟩ := hij
      rw [hzero i hi, mul_zero, mul_zero]
    · simp only [e, hij, ↓reduceIte, sub_zero]

/-- The step on p. 44, corrected: weights with the **maximum** number of zero entries carry no cycle
of equalities. The book prints "minimum". -/
theorem claim_3_1_1_maximum_zeros (h : AfriatMultipliers a η ζ)
    (hmax : ∀ η' ζ', AfriatMultipliers a η' ζ' → zeroCount η' ζ' ≤ zeroCount η ζ)
    {O : Finset κ} {f : κ → κ} (hO : O.Nonempty) (hf : ∀ i ∈ O, f i ∈ O) (hinj : Set.InjOn f O)
    (hpos : ∀ i ∈ O, 0 < η i (f i)) : ∃ i ∈ O, a i (f i) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨η', h', hle, m, hm, hz⟩ := h.cancel hO hf hinj hpos hn
  refine (hmax η' ζ h').not_gt (Nat.add_lt_add_right (Finset.card_lt_card ?_) _)
  refine Finset.ssubset_iff_of_subset (fun p hp => ?_) |>.2 ⟨(m, f m), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, le_antisymm ((hle _ _).trans hp.2.le) (h'.nonneg _ _)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hc => ?_, hz⟩
    have := hpos m hm
    rw [← hc, h.diag m] at this
    exact this.false
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ => (hpos m hm).ne'

omit [IsStrictOrderedRing F] in
/-- There are weights with the maximum number of zero entries. -/
theorem AfriatMultipliers.exists_max (h : AfriatMultipliers a η ζ) :
    ∃ η' ζ', AfriatMultipliers a η' ζ' ∧
      ∀ η'' ζ'', AfriatMultipliers a η'' ζ'' → zeroCount η'' ζ'' ≤ zeroCount η' ζ' := by
  classical
  let S : Set ℕ := {n | ∃ η' ζ', AfriatMultipliers a η' ζ' ∧ zeroCount η' ζ' = n}
  have hb : BddAbove S := by
    refine ⟨Fintype.card (κ × κ) + Fintype.card κ, ?_⟩
    rintro _ ⟨η', ζ', -, rfl⟩
    exact add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _)
  obtain ⟨η', ζ', h', he⟩ := Nat.sSup_mem (s := S) ⟨_, η, ζ, h, rfl⟩ hb
  exact ⟨η', ζ', h', fun η'' ζ'' h'' => he ▸ le_csSup hb ⟨η'', ζ'', h'', rfl⟩⟩

/-- **The proof on pp. 43-44**: weights satisfying (3.1) and (3.2) yield a violation of GARP. Take
weights with the maximum number of zeros, follow (3.3) until an observation repeats, and use that
the resulting cycle must contain a strict comparison. -/
theorem AfriatMultipliers.not_matrixGARP (h : AfriatMultipliers a η ζ) : ¬ MatrixGARP a := by
  classical
  intro hG
  obtain ⟨η, ζ, h, hmax⟩ := h.exists_max
  let S := {j : κ // ∃ i, 0 < η i j}
  have hstep : ∀ j : S, ∃ k : S, 0 < η j.1 k.1 ∧ a j.1 k.1 ≤ 0 := by
    rintro ⟨j, i, hij⟩
    obtain ⟨k, hk, hak⟩ := h.step hij
    exact ⟨⟨k, j, hk⟩, hk, hak⟩
  choose g hg using hstep
  obtain ⟨i₀, hi₀⟩ := h.pos
  obtain ⟨j₀, hj₀, -⟩ := h.start hi₀
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ => g^[n] ⟨j₀, i₀, hj₀⟩
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + m := ⟨n - m - 1, by lia⟩
  set q := g^[m] ⟨j₀, i₀, hj₀⟩ with hq
  have hper : g^[N + 1] q = q := by
    rw [hq, ← Function.iterate_add_apply]
    exact he.symm
  let f : κ → κ := fun k => if hk : ∃ i, 0 < η i k then (g ⟨k, hk⟩).1 else k
  have hfg : ∀ s : S, f s.1 = (g s).1 := fun s => dite_eq_left s.2
  let T : Finset S := (Finset.range (N + 1)).image fun i => g^[i] q
  have hTper : ∀ s ∈ T, g^[N + 1] s = s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hTg : ∀ s ∈ T, g s ∈ T := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    rw [← Function.iterate_succ_apply' g]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 hi)) with h1 | h1
    · exact Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 h1, rfl⟩
    · refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 N.succ_pos, ?_⟩
      have h1 : i + 1 = N + 1 := h1
      simp only [Function.iterate_zero, id_eq, Nat.succ_eq_add_one, h1, hper]
  obtain ⟨i, hi, hne⟩ := claim_3_1_1_maximum_zeros h hmax (O := T.image Subtype.val) (f := f)
    ⟨q.1, Finset.mem_image.2 ⟨q, Finset.mem_image.2 ⟨0, by simp, rfl⟩, rfl⟩⟩ (by
      intro i hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      exact hfg s ▸ Finset.mem_image.2 ⟨g s, hTg s hs, rfl⟩) (by
      intro i hi j hj hij
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
      rw [hfg, hfg] at hij
      rw [← hTper s hs, ← hTper t ht, Function.iterate_succ_apply, Function.iterate_succ_apply,
        Subtype.ext hij]) (by
      intro i hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      exact hfg s ▸ (hg s).1)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
  rw [hfg] at hne
  refine hG (g s).1 s.1 ?_ (lt_of_le_of_ne (hg s).2 hne)
  refine reflTransGen_iff_seq.2 ⟨N, fun i => (g^[i] (g s)).1, rfl, ?_, fun i _ => ?_⟩
  · exact congrArg Subtype.val (hTper s hs)
  · have := (hg (g^[i] (g s))).2
    rwa [← Function.iterate_succ_apply' g] at this

/-! ### Duality -/

/-- **The consequence of Lemma 1.12 on p. 43**: when the diagonal is nonnegative (it is zero for
demand data), the Afriat inequalities have no solution iff there are weights with (3.1), (3.2). -/
theorem afriat_alternative (ha : ∀ k, 0 ≤ a k k) :
    (¬ ∃ U lam, AfriatNumbers a U lam) ↔ ∃ η ζ, AfriatMultipliers a η ζ := by
  classical
  refine ⟨fun hn => ?_, fun ⟨η, ζ, h⟩ ⟨U, lam, h'⟩ => h.not_matrixGARP h'.matrixGARP⟩
  have hsol : ¬ ∃ θ : κ ⊕ κ → F, (∀ i, 0 < multRow F i ⬝ᵥ θ) ∧
      ∀ p : κ × κ, 0 ≤ (if p.1 = p.2 then 0 else afriatRow a p.1 p.2) ⬝ᵥ θ := by
    rintro ⟨θ, h1, h2⟩
    have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := (Sum.elim_comp_inl_inr θ).symm
    have hlam : ∀ i, 0 < θ (Sum.inr i) := fun i => by
      have := h1 i
      rwa [hθ, (afriat_rows_iff a _ _ i i).2] at this
    obtain ⟨c, hc⟩ := exists_afriatNumbers_of_ineq (a := a) (U := θ ∘ Sum.inl)
      (lam := θ ∘ Sum.inr) hlam fun k l => by
        by_cases hkl : k = l
        · subst hkl
          exact le_add_of_nonneg_right (mul_nonneg (hlam k).le (ha k))
        · have := h2 (k, l)
          simp only [hkl, ↓reduceIte] at this
          rw [hθ, (afriat_rows_iff a _ _ k l).1] at this
          linarith
    exact hn ⟨_, _, hc⟩
  rw [motzkin_strict_weak, not_not] at hsol
  obtain ⟨ζ, μ, hζ, hμ, hpos, h0⟩ := hsol
  let η : κ → κ → F := fun i j => if i = j then 0 else μ (i, j)
  have h1 := (multipliers_iff_rows a η ζ).1 fun c => by
    rw [← h0 c]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2 <;> simp [η, hp]
  refine ⟨η, ζ, fun i j => ?_, fun i => by simp [η], hζ, hpos, h1.1, h1.2⟩
  by_cases hij : i = j
  · simp [η, hij]
  · simpa [η, hij] using hμ (i, j)

omit [Fintype κ] in
/-- The implication (II) ⇒ (III) of Afriat's theorem by the proof of §3.1.1. -/
theorem MatrixGARP.exists_afriatNumbers_by_duality [Finite κ] (h : MatrixGARP a) :
    ∃ U lam, AfriatNumbers a U lam := by
  have := Fintype.ofFinite κ
  by_contra hn
  obtain ⟨η, ζ, hm⟩ := (afriat_alternative h.diag_nonneg).1 hn
  exact hm.not_matrixGARP h

/-- GARP fails iff weights with (3.1) and (3.2) exist. -/
theorem not_matrixGARP_iff_multipliers (ha : ∀ k, 0 ≤ a k k) :
    ¬ MatrixGARP a ↔ ∃ η ζ, AfriatMultipliers a η ζ := by
  rw [← afriat_alternative ha, matrixGARP_iff_afriatNumbers]

/-- **The choice printed on p. 43 fails.** Three bundles at prices `(1,1)`, `(1,1)`, `(5,1)`: the
weights `η ≡ 1` have no zero entry, hence the minimum number of zeros, but the first two
observations form a cycle with positive weights and no strict comparison. -/
theorem claim_3_1_1_minimum_zeros_printed_false :
    ∃ (x p : Fin 3 → Fin 2 → ℝ) (η : Fin 3 → Fin 3 → ℝ) (ζ : Fin 3 → ℝ),
      (∀ k i, 0 ≤ x k i) ∧ (∀ k i, 0 < p k i) ∧
      AfriatMultipliers (fun k l => p k ⬝ᵥ (x l - x k)) η ζ ∧
      (∀ η' ζ', AfriatMultipliers (fun k l => p k ⬝ᵥ (x l - x k)) η' ζ' →
        zeroCount η ζ ≤ zeroCount η' ζ') ∧
      ∃ (O : Finset (Fin 3)) (f : Fin 3 → Fin 3), O.Nonempty ∧ (∀ i ∈ O, f i ∈ O) ∧
        Set.InjOn f O ∧ (∀ i ∈ O, 0 < η i (f i)) ∧ ∀ i ∈ O, p i ⬝ᵥ (x (f i) - x i) = 0 := by
  let x : Fin 3 → Fin 2 → ℝ := ![![1, 4], ![2, 3], ![4, 0]]
  let p : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![5, 1]]
  let η : Fin 3 → Fin 3 → ℝ := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
  let ζ : Fin 3 → ℝ := ![1, 1, 18]
  have hη : ∀ i j, i ≠ j → η i j = 1 := by simp [Fin.forall_fin_succ, η]
  have hs : ∀ i j, η i j = η j i := by simp [Fin.forall_fin_succ, η]
  have hζ : ∀ i, 0 < ζ i := by simp [Fin.forall_fin_succ, ζ]
  have ht : ∀ i j, p i ⬝ᵥ (x j - x i) =
      (![![0, 0, -1], ![0, 0, -1], ![-11, -7, 0]] : Fin 3 → Fin 3 → ℝ) i j := by
    intro i j
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    revert i j
    simp [Fin.forall_fin_succ, x, p]
    norm_num
  refine ⟨x, p, η, ζ, by simp [Fin.forall_fin_succ, x], by simp [Fin.forall_fin_succ, p],
    ⟨by simp [Fin.forall_fin_succ, η], by simp [Fin.forall_fin_succ, η], fun i => (hζ i).le,
      ⟨0, hζ 0⟩, fun i => Finset.sum_congr rfl fun j _ => hs i j, ?_⟩, fun η' ζ' _ => ?_,
    {0, 1}, ![1, 0, 2], ⟨0, by simp⟩, by decide, ?_, ?_, ?_⟩
  · simp only [ht, Fin.sum_univ_three]
    simp [Fin.forall_fin_succ, ζ, η]
    norm_num
  · have : zeroCount η ζ = 0 := by
      simp only [zeroCount, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_const]
      exact ⟨fun q hq => one_ne_zero ((hη _ _ hq.1).symm.trans hq.2), fun i => (hζ i).ne'⟩
    rw [this]
    exact Nat.zero_le _
  · intro i _ j _
    revert i j
    decide
  · intro i hi
    rw [hη _ _ (by revert i; decide)]
    exact one_pos
  · intro i hi
    rw [ht]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp
    · rw [Finset.mem_singleton.1 hi]
      simp

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weak rationalization of demand data

Chambers and Echenique, *Revealed Preference Theory*, §3.1, pp. 34-38: the demand correspondence,
the identification of a consumption dataset with a choice function of Chapter 2, the equivalent
forms of GARP, Theorem 3.1 and Remarks 3.2 and 3.3.

`theorem_3_1` holds for every consumption space in the sense of p. 34 (no convexity) and for any
number of observations. It follows from `strictlyMonotonic_rationalizable_iff`, which is valid for
an arbitrary set `X` of bundles and contains the modification needed for discrete spaces: the
strict relation then says that a larger bundle is affordable, not that the expenditure is smaller.

Departures. Theorem 3.1 needs at least one good: without goods every relation fails to be
monotonic (`theorem_3_1_needs_goods`). The statement on p. 36 that WARP is equivalent to the axiom
of Chapter 2 holds for the revealed preference pair of §2.3 (`claim_3_1_warp_iff_section_2_3`); the
axiom of p. 19 is stronger (`claim_3_1_warp_of_weakAxiom`, `claim_3_1_weakAxiom_printed_false`).
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-! ### Consumption spaces and demand -/

/-- The nonnegative orthant is a consumption space. -/
theorem isConsumptionSpace_nonneg (ι : Type*) : IsConsumptionSpace {x : ι → ℝ | 0 ≤ x} :=
  ⟨fun _ h => h, fun _ hx ε hε => ⟨ε / 2, half_pos hε, half_lt_self hε, fun i =>
    add_nonneg (hx i) (half_pos hε).le⟩⟩

/-- Bundles with nonnegative integer entries, `ℤⁿ₊` (p. 37). -/
def integerBundles (ι : Type*) : Set (ι → ℝ) := {x | ∃ z : ι → ℕ, x = fun i => (z i : ℝ)}

/-- `ℤⁿ₊` is not a consumption space in the sense of p. 34 when there is at least one good. -/
theorem not_isConsumptionSpace_integerBundles (ι : Type*) [Nonempty ι] :
    ¬ IsConsumptionSpace (integerBundles ι) := by
  intro h
  obtain ⟨δ, h0, h1, z, hz⟩ := h.add_mem 0 ⟨0, by ext; simp⟩ 1 one_pos
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrFun hz i
  simp only [Pi.add_apply, Pi.zero_apply, zero_add] at this
  rw [this] at h0 h1
  have h2 : 0 < z i := by exact_mod_cast h0
  have h3 : z i < 1 := by exact_mod_cast h1
  lia

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The **demand correspondence** of a preference relation (Chambers-Echenique, p. 34). -/
def demand (R : X → X → Prop) (p : ι → ℝ) (m : ℝ) : Set X :=
  {x | p ⬝ᵥ (x : ι → ℝ) ≤ m ∧ ∀ y : X, StrictPart R y x → m < p ⬝ᵥ (y : ι → ℝ)}

/-- The demand correspondence is a **demand function** (p. 35) when it is single-valued at all
strictly positive prices and nonnegative incomes. -/
def IsDemandFunction (R : X → X → Prop) : Prop :=
  ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ m, 0 ≤ m → ∃ x, demand R p m = {x}

/-- With one good, "more is better" generates the demand function `m / p`. -/
theorem isDemandFunction_one_good :
    IsDemandFunction (X := {x : Fin 1 → ℝ | 0 ≤ x}) fun x y => (y : Fin 1 → ℝ) 0 ≤
      (x : Fin 1 → ℝ) 0 := by
  intro p hp m hm
  have h0 := hp 0
  refine ⟨⟨fun _ => m / p 0, fun _ => div_nonneg hm h0.le⟩, Set.ext fun x => ?_⟩
  simp only [demand, StrictPart, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, not_le, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine Subtype.ext (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    refine le_antisymm ((le_div_iff₀' h0).2 h1) (not_lt.1 fun hlt => ?_)
    refine (h2 ⟨fun _ => m / p 0, fun _ => div_nonneg hm h0.le⟩ ⟨hlt.le, hlt⟩).ne' ?_
    exact mul_div_cancel₀ m h0.ne'
  · rintro rfl
    refine ⟨(mul_div_cancel₀ m h0.ne').le, fun y hy => ?_⟩
    exact (div_lt_iff₀' h0).1 hy.2

/-- Cheaper than `m` stays cheaper after a small increase of all goods. -/
theorem exists_affordable_gt (hX : IsConsumptionSpace X) {x p : ι → ℝ} (hx : x ∈ X) {m : ℝ}
    (h : p ⬝ᵥ x < m) : ∃ z ∈ X, StrongLT x z ∧ p ⬝ᵥ z < m := by
  have hs : 0 < |∑ i, p i| + 1 := by positivity
  obtain ⟨δ, h0, h1, hmem⟩ := hX.add_mem x hx ((m - p ⬝ᵥ x) / (|∑ i, p i| + 1))
    (div_pos (sub_pos.2 h) hs)
  refine ⟨_, hmem, fun i => lt_add_of_pos_right _ h0, ?_⟩
  have h2 : p ⬝ᵥ (fun _ => δ) = (∑ i, p i) * δ := by simp [dotProduct, Finset.sum_mul]
  rw [dotProduct_add, h2]
  have h3 := (lt_div_iff₀ hs).1 h1
  nlinarith [le_abs_self (∑ i, p i)]

/-- With locally nonsatiated preferences a bundle that costs less than `m` is worse than some
other bundle that costs less than `m`. -/
theorem exists_affordable_better {R : X → X → Prop} (hR : LocallyNonsatiated R) (x : X)
    {p : ι → ℝ} {m : ℝ} (h : p ⬝ᵥ (x : ι → ℝ) < m) :
    ∃ y : X, p ⬝ᵥ (y : ι → ℝ) < m ∧ StrictPart R y x := by
  have ho : IsOpen {y : ι → ℝ | p ⬝ᵥ y < m} := by
    have hc : Continuous fun y : ι → ℝ => ∑ i, p i * y i := by fun_prop
    exact isOpen_lt hc continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho x h
  obtain ⟨y, hy, hs⟩ := hR x ε hε
  exact ⟨y, hb (by rwa [Metric.mem_ball, dist_comm]), hs⟩

/-- Local nonsatiation makes the consumer spend the whole income: this is the implicit assumption
behind "income equals expenditure", p. 35. -/
theorem claim_3_1_income_exhausted {R : X → X → Prop} (hR : LocallyNonsatiated R) {p : ι → ℝ}
    {m : ℝ} {x : X} (hx : x ∈ demand R p m) : p ⬝ᵥ (x : ι → ℝ) = m := by
  refine le_antisymm hx.1 (not_lt.1 fun h => ?_)
  obtain ⟨y, hy, hs⟩ := exists_affordable_better hR x h
  exact (hx.2 y hs).not_gt hy

namespace Dataset

variable (D : Dataset κ X)

/-- The chosen bundle as an element of the consumption space. -/
def bundle (k : κ) : X := ⟨D.x k, D.mem k⟩

/-- The matrix `p k · (x l - x k)` of the dataset. -/
def excess (k l : κ) : ℝ := D.p k ⬝ᵥ (D.x l - D.x k)

/-- The budget `B_k = {y ∈ X : p k · y ≤ p k · x k}`, p. 36. -/
def budget (k : κ) : Set X := {y | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k}

/-- The choice function identified with the dataset, p. 36. -/
def toChoice : AbstractChoice.ChoiceFunction X where
  budgets := Set.range D.budget
  choice B := {x | ∃ k, D.budget k = B ∧ x = D.bundle k}
  budget_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨D.bundle k, le_refl (D.p k ⬝ᵥ D.x k)⟩
  choice_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨D.bundle k, k, rfl, rfl⟩
  choice_subset := by
    rintro _ - _ ⟨k, rfl, rfl⟩
    exact le_refl (D.p k ⬝ᵥ D.x k)

variable {D}

theorem excess_nonpos_iff {k l : κ} : D.excess k l ≤ 0 ↔ D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k := by
  rw [excess, dotProduct_sub, sub_nonpos]

theorem excess_neg_iff {k l : κ} : D.excess k l < 0 ↔ D.p k ⬝ᵥ D.x l < D.p k ⬝ᵥ D.x k := by
  rw [excess, dotProduct_sub, sub_neg]

theorem excess_self (k : κ) : D.excess k k = 0 := by simp [excess]

/-- `≻ᴿ ⊆ ≽ᴿ`, p. 36. -/
theorem revealed_isOrderPair : IsOrderPair D.Revealed D.StrictlyRevealed :=
  fun _ _ ⟨k, h, h'⟩ => ⟨k, h, h'.le⟩

theorem p_mono (D : Dataset κ X) (k : κ) {x y : ι → ℝ} (h : x ≤ y) :
    D.p k ⬝ᵥ x ≤ D.p k ⬝ᵥ y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (D.price_pos k i).le

theorem p_strictMono (D : Dataset κ X) (k : κ) {x y : ι → ℝ} (h : x < y) :
    D.p k ⬝ᵥ x < D.p k ⬝ᵥ y := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (D.price_pos k j).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (D.price_pos k i)⟩

/-! ### Equivalent forms of the axioms -/

/-- GARP depends only on the matrix `p k · (x l - x k)`. -/
theorem garp_iff_matrixGARP : D.GARP ↔ MatrixGARP D.excess := by
  constructor
  · intro h k l hkl hlk
    refine h (D.x k) (D.x l) (ReflTransGen.lift D.x (fun a b hab => ?_) _ _ hkl)
      ⟨l, rfl, excess_neg_iff.1 hlk⟩
    exact ⟨a, rfl, excess_nonpos_iff.1 hab⟩
  · rintro h x y hxy ⟨l, hl, hs⟩
    have key : ∃ k, x = D.x k ∧ ReflTransGen (fun k l => D.excess k l ≤ 0) k l := by
      clear hs
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨l, hl, ReflTransGen.refl⟩
      | head hac _ ih =>
        obtain ⟨k, rfl, hk⟩ := ih
        obtain ⟨m, rfl, hm⟩ := hac
        exact ⟨m, rfl, ReflTransGen.head (excess_nonpos_iff.2 hm) hk⟩
    obtain ⟨k, rfl, hk⟩ := key
    exact h k l hk (excess_neg_iff.2 hs)

theorem warp_iff_matrixWARP : D.WARP ↔ MatrixWARP D.excess := by
  simp only [WARP, MatrixWARP, excess_nonpos_iff, excess_neg_iff]

theorem GARP.warp (h : D.GARP) : D.WARP :=
  warp_iff_matrixWARP.2 (garp_iff_matrixGARP.1 h).matrixWARP

/-- WARP says that no `x`, `y` satisfy `x ≽ᴿ y` and `y ≻ᴿ x`, p. 36. -/
theorem claim_3_1_warp_iff : D.WARP ↔ ¬ ∃ x y, D.Revealed x y ∧ D.StrictlyRevealed y x := by
  constructor
  · rintro h ⟨_, _, ⟨k, rfl, hk⟩, l, rfl, hl⟩
    exact h k l hk hl
  · exact fun h k l hk hl => h ⟨_, _, ⟨k, rfl, hk⟩, l, rfl, hl⟩

/-- GARP through the indirect revealed preference relation `(≽ᴿ)ᵀ`, p. 37. -/
theorem claim_3_1_garp_iff_transGen :
    D.GARP ↔ ∀ x y, TransGen D.Revealed x y → ¬ D.StrictlyRevealed y x := by
  rw [GARP, claim_1_3_acyclic_iff_transGen revealed_isOrderPair]
  exact ⟨fun h x y hxy hyx => h ⟨x, y, hxy, hyx⟩, fun h ⟨x, y, hxy, hyx⟩ => h x y hxy hyx⟩

/-- GARP through sequences of data points `k 0, …, k (L - 1)`, `k L = k 0`, p. 37: if every bundle
is affordable at the preceding observation, all the inequalities are equalities. -/
theorem claim_3_1_garp_iff_seq : D.GARP ↔ ∀ (L : ℕ) (k : ℕ → κ), k L = k 0 →
    (∀ i < L, D.p (k i) ⬝ᵥ D.x (k (i + 1)) ≤ D.p (k i) ⬝ᵥ D.x (k i)) →
      ∀ i < L, D.p (k i) ⬝ᵥ D.x (k (i + 1)) = D.p (k i) ⬝ᵥ D.x (k i) := by
  rw [garp_iff_matrixGARP, matrixGARP_iff_seq]
  simp only [excess, dotProduct_sub, sub_nonpos, sub_eq_zero]

/-- The strict relation `≻ᴿ` is asymmetric under GARP, p. 37. -/
theorem claim_3_1_strict_asymm (h : D.GARP) : AsymmetricRel D.StrictlyRevealed :=
  fun x y hxy => h x y (ReflTransGen.single (revealed_isOrderPair x y hxy))

/-! ### The choice function of a dataset -/

/-- The revealed preference relation of the dataset is that of its choice function, p. 36. -/
theorem claim_3_1_revealed_iff (x y : X) : D.toChoice.Revealed x y ↔ D.Revealed x y := by
  constructor
  · rintro ⟨_, -, -, hy, k, rfl, rfl⟩
    exact ⟨k, rfl, hy⟩
  · rintro ⟨k, hx, hy⟩
    obtain rfl : x = D.bundle k := Subtype.ext hx
    exact ⟨_, ⟨k, rfl⟩, le_refl (D.p k ⬝ᵥ D.x k), hy, k, rfl, rfl⟩

/-- The strict relation of §2.3 for the order pair `⟨≥, >⟩` coincides with `≻ᴿ`, p. 36 and
condition 2) on p. 37. This uses the property of consumption spaces on p. 34. -/
theorem claim_3_1_strictlyRevealed_iff (hX : IsConsumptionSpace X) (x y : X) :
    (∃ B ∈ D.toChoice.budgets, ∃ z ∈ B, x ∈ B ∧ y ∈ B ∧ x ∈ D.toChoice.choice B ∧
      (y : ι → ℝ) < z) ↔ D.StrictlyRevealed x y := by
  constructor
  · rintro ⟨_, -, z, hz, -, -, ⟨k, rfl, rfl⟩, hyz⟩
    exact ⟨k, rfl, (D.p_strictMono k hyz).trans_le hz⟩
  · rintro ⟨k, hx, hy⟩
    obtain rfl : x = D.bundle k := Subtype.ext hx
    obtain ⟨z, hz, hyz, hzm⟩ := exists_affordable_gt hX y.2 hy
    have : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      simp [dotProduct] at hy
    exact ⟨_, ⟨k, rfl⟩, ⟨z, hz⟩, hzm.le, le_refl (D.p k ⬝ᵥ D.x k), hy.le, ⟨k, rfl, rfl⟩,
      lt_of_strongLT hyz⟩

/-- The same for the order pair `⟨≥, ≫⟩`, p. 37. -/
theorem claim_3_1_strictlyRevealed_iff_strong [Nonempty ι] (hX : IsConsumptionSpace X) (x y : X) :
    (∃ B ∈ D.toChoice.budgets, ∃ z ∈ B, x ∈ B ∧ y ∈ B ∧ x ∈ D.toChoice.choice B ∧
      StrongLT (y : ι → ℝ) z) ↔ D.StrictlyRevealed x y := by
  constructor
  · rintro ⟨B, hB, z, hz, hx, hy, hc, hyz⟩
    exact (claim_3_1_strictlyRevealed_iff hX x y).1
      ⟨B, hB, z, hz, hx, hy, hc, lt_of_strongLT hyz⟩
  · rintro ⟨k, hx, hy⟩
    obtain rfl : x = D.bundle k := Subtype.ext hx
    obtain ⟨z, hz, hyz, hzm⟩ := exists_affordable_gt hX y.2 hy
    exact ⟨_, ⟨k, rfl⟩, ⟨z, hz⟩, hzm.le, le_refl (D.p k ⬝ᵥ D.x k), hy.le, ⟨k, rfl, rfl⟩, hyz⟩

/-- Condition 1) on p. 37: the budgets are comprehensive for the natural ordering. -/
theorem claim_3_1_comprehensive (D : Dataset κ X) :
    ∀ B ∈ D.toChoice.budgets,
      AbstractChoice.Comprehensive (fun x y : X => (y : ι → ℝ) ≤ x) B := by
  rintro _ ⟨k, rfl⟩ x hx y hxy
  exact (D.p_mono k hxy).trans hx

/-- Weak rationalization of the dataset is weak rationalization of its choice function. -/
theorem claim_3_1_weaklyRationalizes_iff (R : X → X → Prop) :
    D.toChoice.WeaklyRationalizes R ↔ D.WeaklyRationalizes R := by
  constructor
  · exact fun h k y hy => (h _ ⟨k, rfl⟩ ⟨k, rfl, rfl⟩).2 y hy
  · rintro h _ - _ ⟨k, rfl, rfl⟩
    exact ⟨le_refl (D.p k ⬝ᵥ D.x k), fun y hy => h k y hy⟩

/-- WARP is the weak axiom for the revealed preference pair of §2.3, p. 36. -/
theorem claim_3_1_warp_iff_section_2_3 (hX : IsConsumptionSpace X) :
    D.WARP ↔ ∀ x y : X, D.toChoice.Revealed x y →
      ¬ ∃ B ∈ D.toChoice.budgets, ∃ z ∈ B, y ∈ B ∧ x ∈ B ∧ y ∈ D.toChoice.choice B ∧
        (x : ι → ℝ) < z := by
  simp only [claim_3_1_strictlyRevealed_iff hX, claim_3_1_revealed_iff]
  exact ⟨fun h x y hxy hyx => claim_3_1_warp_iff.1 h ⟨x, y, hxy, hyx⟩,
    fun h k l hk hl => h (D.bundle k) (D.bundle l) ⟨k, rfl, hk⟩ ⟨l, rfl, hl⟩⟩

/-- The weak axiom of p. 19 for the choice function of the dataset implies WARP. -/
theorem claim_3_1_warp_of_weakAxiom (hX : IsConsumptionSpace X) (h : D.toChoice.WeakAxiom) :
    D.WARP := by
  intro k l hkl hlk
  have h1 : D.toChoice.Revealed (D.bundle k) (D.bundle l) :=
    (claim_3_1_revealed_iff _ _).2 ⟨k, rfl, hkl⟩
  by_cases hc : D.bundle k ∈ D.toChoice.choice (D.budget l)
  · obtain ⟨m, hm, he⟩ := hc
    obtain ⟨z, hz, hyz, hzm⟩ := exists_affordable_gt hX (D.mem k) hlk
    have hz' : (⟨z, hz⟩ : X) ∈ D.budget m := hm ▸ hzm.le
    have he' : D.x k = D.x m := congrArg Subtype.val he
    have : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      simp [dotProduct] at hlk
    exact (D.p_strictMono m (lt_of_strongLT hyz)).not_ge (he' ▸ hz')
  · exact h _ _ h1 ⟨_, ⟨l, rfl⟩, le_refl (D.p l ⬝ᵥ D.x l), hlk.le, ⟨l, rfl, rfl⟩, hc⟩

/-- The converse fails with three goods: two bundles, each costing the same at both price vectors.
So the axiom of p. 19 is not equivalent to WARP for demand data, contrary to p. 36. -/
theorem claim_3_1_weakAxiom_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 3 → ℝ | 0 ≤ x}, D.WARP ∧ ¬ D.toChoice.WeakAxiom := by
  let D : Dataset (Fin 2) {x : Fin 3 → ℝ | 0 ≤ x} :=
    { x := ![![1, 0, 1], ![0, 1, 1]]
      p := ![![1, 1, 1], ![1, 1, 2]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  have hc : ∀ k l, D.p k ⬝ᵥ D.x l = D.p k ⬝ᵥ D.x k := by
    simp only [D, dotProduct, Fin.sum_univ_three]
    simp [Fin.forall_fin_succ]
  refine ⟨D, fun k l _ hlk => hlk.ne (hc l k), fun h => ?_⟩
  refine h (D.bundle 0) (D.bundle 1) ((claim_3_1_revealed_iff _ _).2 ⟨0, rfl, (hc 0 1).le⟩)
    ⟨_, ⟨1, rfl⟩, le_refl (D.p 1 ⬝ᵥ D.x 1), (hc 1 0).le, ⟨1, rfl, rfl⟩, ?_⟩
  rintro ⟨k, hk, he⟩
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : k = 1 := by lia
    have := congrFun (congrArg Subtype.val he) 0
    simp [bundle, D, h1] at this
  subst hk0
  have h2 : D.p 1 ⬝ᵥ ![3, 0, 0] ≤ D.p 1 ⬝ᵥ D.x 1 := by
    simp only [D, dotProduct, Fin.sum_univ_three]
    norm_num
  have h3 : (⟨![3, 0, 0], by simp [Pi.le_def, Fin.forall_fin_succ]⟩ :
      {x : Fin 3 → ℝ | 0 ≤ x}) ∈ D.budget 1 := h2
  rw [← hk] at h3
  have h4 : D.p 0 ⬝ᵥ ![3, 0, 0] ≤ D.p 0 ⬝ᵥ D.x 0 := h3
  simp only [D, dotProduct, Fin.sum_univ_three] at h4
  norm_num at h4

/-! ### Rationalization -/

/-- A preference relation weakly rationalizes the data iff every observed bundle is demanded at the
observed prices and expenditure, p. 35. -/
theorem claim_3_1_rationalizes_iff_demand {R : X → X → Prop} (hR : IsPreference R) :
    D.WeaklyRationalizes R ↔ ∀ k, D.bundle k ∈ demand R (D.p k) (D.p k ⬝ᵥ D.x k) := by
  refine forall_congr' fun k => ⟨fun h => ⟨le_refl _, fun y hy => ?_⟩, fun h y hy => ?_⟩
  · exact not_le.1 fun hc => hy.2 (h y hc)
  · exact hR.complete.not_strictPart_iff.1 fun hs => (h.2 y hs).not_ge hy

/-- A utility weakly rationalizes the data iff the preference it represents does, p. 35. -/
theorem claim_3_1_utilityRationalizes_iff {R : X → X → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : X => u x) R) : D.UtilityRationalizes u ↔ D.WeaklyRationalizes R :=
  forall_congr' fun _ => ⟨fun h y hy => (hu _ _).2 (h y y.2 hy),
    fun h y hy hp => (hu _ _).1 (h ⟨y, hy⟩ hp)⟩

/-- Without restrictions every dataset is weakly rationalizable, by complete indifference, p. 35. -/
theorem claim_3_1_indifference (D : Dataset κ X) :
    ∃ R : X → X → Prop, IsPreference R ∧ D.WeaklyRationalizes R :=
  ⟨fun _ _ => True, ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩, fun _ _ _ => trivial⟩

/-- A weak rationalization ranks `≽ᴿ`-related observations accordingly. -/
theorem WeaklyRationalizes.of_revealed {R : X → X → Prop} (h : D.WeaklyRationalizes R) {x y : X}
    (hxy : D.Revealed x y) : R x y := by
  obtain ⟨k, hx, hk⟩ := hxy
  obtain rfl : x = D.bundle k := Subtype.ext hx
  exact h k y hk

/-- Under local nonsatiation, `≻ᴿ`-related bundles are strictly ranked. -/
theorem WeaklyRationalizes.of_strictlyRevealed {R : X → X → Prop} (hR : IsPreference R)
    (hl : LocallyNonsatiated R) (h : D.WeaklyRationalizes R) {x y : X}
    (hxy : D.StrictlyRevealed x y) : StrictPart R x y := by
  obtain ⟨k, hx, hk⟩ := hxy
  obtain rfl : x = D.bundle k := Subtype.ext hx
  obtain ⟨z, hz, hs⟩ := exists_affordable_better hl y hk
  exact hR.trans.weak_strict (h k z hz.le) hs

/-- **Remark 3.2**, last part (Chambers-Echenique, p. 37): a locally nonsatiated weak
rationalization implies GARP. This holds for every set `X` of bundles. -/
theorem garp_of_locallyNonsatiated {R : X → X → Prop} (hR : IsPreference R)
    (hl : LocallyNonsatiated R) (h : D.WeaklyRationalizes R) : D.GARP := by
  rw [garp_iff_matrixGARP]
  have ht : TransitiveRel fun k l => R (D.bundle k) (D.bundle l) := fun _ _ _ => hR.trans _ _ _
  exact ht.acyclicPair.of_extends
    ⟨fun k l hkl => h.of_revealed ⟨k, rfl, excess_nonpos_iff.1 hkl⟩,
      fun k l hkl => h.of_strictlyRevealed hR hl ⟨k, rfl, excess_neg_iff.1 hkl⟩⟩

end Dataset

/-- Monotonic preferences on a consumption space are locally nonsatiated. -/
theorem locallyNonsatiated_of_monotonicPref (hX : IsConsumptionSpace X) {R : X → X → Prop}
    (h : MonotonicPref R) : LocallyNonsatiated R := by
  intro x ε hε
  obtain ⟨δ, h0, h1, hmem⟩ := hX.add_mem x x.2 ε hε
  refine ⟨⟨_, hmem⟩, (dist_pi_lt_iff hε).2 fun i => ?_, h _ _ fun i => ?_⟩
  · simpa [abs_of_pos h0] using h1
  · exact lt_add_of_pos_right _ h0

/-- Extension of a relation `Q` by a preference that is monotonic for `⟨ge, gt⟩`, when the lower
sets of `Q` are comprehensive: this is possible iff `Q` with "`x Q z` for some `z gt y`" is
acyclic. The proof of Theorem 2.19 in terms of relations. -/
theorem exists_monotonic_extension_iff {Y : Type*} {Q ge gt : Y → Y → Prop}
    (hrefl : ReflexiveRel ge) (htr : TransitiveRel ge) (hsub : ∀ x y, gt x y → ge x y)
    (hirr : IrreflexiveRel gt)
    (hr : ∀ x y z, gt x y → ge y z → gt x z) (hQ : ∀ x y z, Q x y → ge y z → Q x z) :
    (∃ R, IsPreference R ∧ (∀ x y, Q x y → R x y) ∧ (∀ x y, ge x y → R x y) ∧
      ∀ x y, gt x y → StrictPart R x y) ↔ AcyclicPair Q fun x y => ∃ z, gt z y ∧ Q x z := by
  constructor
  · rintro ⟨R, hR, h1, -, h3⟩
    exact hR.trans.acyclicPair.of_extends
      ⟨h1, fun x y ⟨z, hzy, hxz⟩ => hR.trans.weak_strict (h1 _ _ hxz) (h3 _ _ hzy)⟩
  · intro h
    have hchain : ∀ x y, ReflTransGen (fun x y => Q x y ∨ ge x y) x y →
        ge x y ∨ ∃ w z, ge x w ∧ ReflTransGen Q w z ∧ Q z y := by
      intro x y hxy
      induction hxy with
      | refl => exact Or.inl (hrefl x)
      | @tail b c _ hbc ih =>
        rcases ih with ih | ⟨w, z, hw, hc, hz⟩ <;> rcases hbc with hbc | hbc
        · exact Or.inr ⟨b, b, ih, ReflTransGen.refl, hbc⟩
        · exact Or.inl (htr _ _ _ ih hbc)
        · exact Or.inr ⟨w, b, hw, hc.tail hz, hbc⟩
        · exact Or.inr ⟨w, z, hw, hc, hQ _ _ _ hz hbc⟩
    have hac : AcyclicPair (fun x y => Q x y ∨ ge x y) gt := by
      intro x y hxy hyx
      rcases hchain x y hxy with hc | ⟨w, z, hw, hc, hz⟩
      · exact hirr y (hr _ _ _ hyx hc)
      · exact h w z hc ⟨y, hr _ _ _ hyx hw, hz⟩
    obtain ⟨R, hR, h1, h2⟩ := (theorem_1_5 fun x y hxy => Or.inr (hsub x y hxy)).2 hac
    exact ⟨R, hR, fun x y hxy => h1 x y (Or.inl hxy), fun x y hxy => h1 x y (Or.inr hxy), h2⟩

/-- **Theorem 3.1 for an arbitrary set of bundles**, in particular for a discrete one (Remark 3.3).
The data have a strictly monotonic weak rationalization iff the pair of `≽ᴿ` and "`x` is revealed
preferred to some bundle of `X` that is larger than `y`" is acyclic. -/
theorem strictlyMonotonic_rationalizable_iff (D : Dataset κ X) :
    (∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R) ↔
      AcyclicPair (fun x y : X => D.Revealed x y)
        fun x y : X => ∃ z : X, (y : ι → ℝ) < z ∧ D.Revealed x z := by
  rw [← exists_monotonic_extension_iff (Q := fun x y : X => D.Revealed x y)
    (ge := fun x y : X => (y : ι → ℝ) ≤ x) (gt := fun x y : X => (y : ι → ℝ) < x)
    (fun _ => le_rfl) (fun _ _ _ h h' => h'.trans h) (fun _ _ h => h.le) (fun _ => lt_irrefl _)
    (fun _ _ _ h h' => h'.trans_lt h) fun x y z ⟨k, hx, hk⟩ h => ⟨k, hx, (D.p_mono k h).trans hk⟩]
  constructor
  · rintro ⟨R, hR, hm, hD⟩
    refine ⟨R, hR, fun x y => hD.of_revealed, fun x y hxy => ?_, hm⟩
    rcases hxy.eq_or_lt with he | hlt
    · rw [Subtype.ext he]
      exact hR.refl x
    · exact (hm x y hlt).1
  · rintro ⟨R, hR, h1, -, h3⟩
    exact ⟨R, hR, h3, fun k y hy => h1 _ _ ⟨k, rfl, hy⟩⟩

variable {D : Dataset κ X}

/-- **Remark 3.2** (Chambers-Echenique, p. 37): GARP yields a strictly monotonic weak
rationalization, on any set of bundles. -/
theorem remark_3_2_strictlyMonotonic (h : D.GARP) :
    ∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R := by
  refine (strictlyMonotonic_rationalizable_iff D).2 ?_
  rintro x y hxy ⟨z, hxz, k, hy, hk⟩
  exact h x y (ReflTransGen.lift Subtype.val (fun _ _ => id) _ _ hxy)
    ⟨k, hy, (D.p_strictMono k hxz).trans_le hk⟩

/-- **Theorem 3.1 and Remark 3.2 together** (Chambers-Echenique, p. 37). For a dataset on a
consumption space the following are equivalent: a monotonic weak rationalization; a strictly
monotonic one; a locally nonsatiated one; GARP. -/
theorem remark_3_2 [Nonempty ι] (hX : IsConsumptionSpace X) (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R,
      ∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R,
      ∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      D.GARP].TFAE := by
  tfae_have 4 → 2 := remark_3_2_strictlyMonotonic
  tfae_have 2 → 1 := fun ⟨R, hR, hm, h⟩ => ⟨R, hR, hm.monotonicPref, h⟩
  tfae_have 1 → 3 := fun ⟨R, hR, hm, h⟩ => ⟨R, hR, locallyNonsatiated_of_monotonicPref hX hm, h⟩
  tfae_have 3 → 4 := fun ⟨_, hR, hl, h⟩ => Dataset.garp_of_locallyNonsatiated hR hl h
  tfae_finish

/-- **Theorem 3.1** (Chambers-Echenique, p. 37): a dataset is weakly rationalizable by a monotonic
preference relation iff its revealed preference pair satisfies GARP. -/
theorem theorem_3_1 [Nonempty ι] (hX : IsConsumptionSpace X) (D : Dataset κ X) :
    (∃ R : X → X → Prop, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R) ↔ D.GARP :=
  (remark_3_2 hX D).out 1 4

/-- Without goods Theorem 3.1 fails: `x ≫ x` holds vacuously, so nothing is monotonic, while GARP
holds. -/
theorem theorem_3_1_needs_goods : ∃ D : Dataset (Fin 1) {x : Fin 0 → ℝ | 0 ≤ x}, D.GARP ∧
    ¬ ∃ R : {x : Fin 0 → ℝ | 0 ≤ x} → {x : Fin 0 → ℝ | 0 ≤ x} → Prop,
      IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_refl (0 : Fin 0 → ℝ), fun _ i => i.elim0⟩, ?_, ?_⟩
  · rintro x y - ⟨k, -, h⟩
    simp [dotProduct] at h
  · rintro ⟨R, -, hm, -⟩
    have := hm ⟨0, le_refl (0 : Fin 0 → ℝ)⟩ ⟨0, le_refl (0 : Fin 0 → ℝ)⟩ fun i => i.elim0
    exact this.2 this.1

/-- WARP is necessary for weak rationalization by a monotonic preference, p. 36. -/
theorem claim_3_1_warp_necessary (hX : IsConsumptionSpace X) {R : X → X → Prop}
    (hR : IsPreference R) (hm : MonotonicPref R) (h : D.WeaklyRationalizes R) : D.WARP :=
  (Dataset.garp_of_locallyNonsatiated hR (locallyNonsatiated_of_monotonicPref hX hm) h).warp

/-! ### Figure 3.1 -/

/-- The situation of Figure 3.1, p. 36: `x¹ = (2, 4)`, `p¹ = (1, 2)`, `x² = (4, 2)`,
`p² = (2, 1)`. -/
def figure_3_1 : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![2, 4], ![4, 2]]
  p := ![![1, 2], ![2, 1]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

theorem figure_3_1_strict (k l : Fin 2) (h : k ≠ l) :
    figure_3_1.p k ⬝ᵥ figure_3_1.x l < figure_3_1.p k ⬝ᵥ figure_3_1.x k := by
  simp only [figure_3_1, dotProduct, Fin.sum_univ_two]
  revert k l
  simp only [Fin.forall_fin_two]
  norm_num

/-- **Figure 3.1** (Chambers-Echenique, pp. 35-36). The data violate WARP; every weakly
rationalizing preference is indifferent between the two bundles; no monotonic preference weakly
rationalizes them. -/
theorem claim_3_1_figure :
    ¬ figure_3_1.WARP ∧
      (∀ R, figure_3_1.WeaklyRationalizes R →
        IndiffPart R (figure_3_1.bundle 0) (figure_3_1.bundle 1)) ∧
      ¬ ∃ R, IsPreference R ∧ MonotonicPref R ∧ figure_3_1.WeaklyRationalizes R := by
  have h1 := figure_3_1_strict 0 1 (by decide)
  have h2 := figure_3_1_strict 1 0 (by decide)
  have hW : ¬ figure_3_1.WARP := fun h => h 0 1 h1.le h2
  exact ⟨hW, fun R h => ⟨h 0 (figure_3_1.bundle 1) h1.le, h 1 (figure_3_1.bundle 0) h2.le⟩,
    fun ⟨R, hR, hm, h⟩ => hW (claim_3_1_warp_necessary (isConsumptionSpace_nonneg _) hR hm h)⟩

/-- In general `≻ᴿ` is not the strict part of `≽ᴿ`, and `≽ᴿ` is not complete, p. 36. -/
theorem claim_3_1_not_strictPart :
    ¬ (∀ x y, figure_3_1.StrictlyRevealed x y ↔ StrictPart figure_3_1.Revealed x y) ∧
      ¬ CompleteRel figure_3_1.Revealed := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h (figure_3_1.x 0) (figure_3_1.x 1)).1 ⟨0, rfl, figure_3_1_strict 0 1 (by decide)⟩
    exact this.2 ⟨1, rfl, (figure_3_1_strict 1 0 (by decide)).le⟩
  · obtain ⟨k, hk, -⟩ := (h 0 0).elim id id
    have := congrFun hk 0
    revert this
    revert k
    simp [figure_3_1, Fin.forall_fin_two]

/-! ### Remark 3.3 -/

/-- The printed data of Remark 3.3, p. 37, on `ℤ²₊`. -/
def remark_3_3_data : Dataset (Fin 2) (integerBundles (Fin 2)) where
  x := ![![1, 2], ![2, 0]]
  p := ![![4, 3], ![5, 2]]
  mem := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨![1, 2], by ext i; fin_cases i <;> simp⟩, ⟨![2, 0], by ext i; fin_cases i <;> simp⟩⟩
  price_pos := by simp [Fin.forall_fin_succ]

/-- **Remark 3.3** (Chambers-Echenique, pp. 37-38). For the printed data on `ℤ²₊`,
`p¹ · x² < p¹ · x¹` and `p² · x¹ < p² · x²`, so that WARP and GARP fail; no affordable bundle of
`ℤ²₊` is larger than the other observed one; and a strictly monotonic preference weakly
rationalizes the data. Hence
Theorem 3.1 fails on `ℤ²₊`. -/
theorem remark_3_3 :
    (remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 1 < remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 0 ∧
      remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 0 < remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 1) ∧
    ¬ remark_3_3_data.WARP ∧ ¬ remark_3_3_data.GARP ∧
    (∀ k l, k ≠ l → ¬ ∃ z ∈ integerBundles (Fin 2), remark_3_3_data.x l < z ∧
      remark_3_3_data.p k ⬝ᵥ z ≤ remark_3_3_data.p k ⬝ᵥ remark_3_3_data.x k) ∧
    ∃ R, IsPreference R ∧ StrictlyMonotonicPref R ∧ remark_3_3_data.WeaklyRationalizes R := by
  have h1 : remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 1 <
      remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 0 := by
    simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two]
    norm_num
  have h2 : remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 0 <
      remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 1 := by
    simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two]
    norm_num
  have hW : ¬ remark_3_3_data.WARP := fun h => h 0 1 h1.le h2
  refine ⟨⟨h1, h2⟩, hW, fun h => hW h.warp, ?_, ?_⟩
  · have key : ∀ k l, k ≠ l → ∀ a b : ℕ, remark_3_3_data.x l 0 ≤ a → remark_3_3_data.x l 1 ≤ b →
        remark_3_3_data.p k 0 * a + remark_3_3_data.p k 1 * b ≤
          remark_3_3_data.p k ⬝ᵥ remark_3_3_data.x k →
        (a : ℝ) = remark_3_3_data.x l 0 ∧ (b : ℝ) = remark_3_3_data.x l 1 := by
      simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
      norm_num
      constructor
      · intro a b ha h
        have ha' : 2 ≤ a := by exact_mod_cast ha
        have h' : 4 * a + 3 * b ≤ 10 := by exact_mod_cast h
        exact ⟨by exact_mod_cast (show a = 2 by lia), by lia⟩
      · intro a b ha hb h
        have ha' : 1 ≤ a := by exact_mod_cast ha
        have hb' : 2 ≤ b := by exact_mod_cast hb
        have h' : 5 * a + 2 * b ≤ 10 := by exact_mod_cast h
        exact ⟨by exact_mod_cast (show a = 1 by lia), by exact_mod_cast (show b = 2 by lia)⟩
    rintro k l hkl ⟨_, ⟨z, rfl⟩, hlt, hp⟩
    have := key k l hkl (z 0) (z 1) (hlt.le 0) (hlt.le 1) (by
      simpa only [dotProduct, Fin.sum_univ_two] using hp)
    refine hlt.ne (funext fun i => ?_)
    fin_cases i
    · exact this.1.symm
    · exact this.2.symm
  · let u : (Fin 2 → ℝ) → ℝ := fun x => 4 * x 0 + min (2 * x 1) (x 1 + 2)
    refine ⟨fun x y => u y ≤ u x,
      (represents_self fun x : integerBundles (Fin 2) => u x).isPreference, ?_, ?_⟩
    · refine (claim_1_2_utility_strictlyMonotonic (represents_self _)).2 fun x y hxy => ?_
      have h0 : (x : Fin 2 → ℝ) 0 ≤ (y : Fin 2 → ℝ) 0 := hxy.le 0
      have h1 : (x : Fin 2 → ℝ) 1 ≤ (y : Fin 2 → ℝ) 1 := hxy.le 1
      have hne : (x : Fin 2 → ℝ) 0 < (y : Fin 2 → ℝ) 0 ∨ (x : Fin 2 → ℝ) 1 < (y : Fin 2 → ℝ) 1 := by
        by_contra hc
        push Not at hc
        refine hxy.ne (Subtype.ext (funext fun i => ?_))
        fin_cases i
        · exact le_antisymm h0 hc.1
        · exact le_antisymm h1 hc.2
      simp only [u]
      rcases min_cases (2 * (x : Fin 2 → ℝ) 1) ((x : Fin 2 → ℝ) 1 + 2) with h | h <;>
        rcases min_cases (2 * (y : Fin 2 → ℝ) 1) ((y : Fin 2 → ℝ) 1 + 2) with h' | h' <;>
        rcases hne with hne | hne <;> linarith [h.1, h.2, h'.1, h'.2]
    · have hu : ∀ k, u (remark_3_3_data.x k) = 8 := by
        simp only [u, remark_3_3_data, Fin.forall_fin_two]
        norm_num
      have key : ∀ k, ∀ a b : ℕ, remark_3_3_data.p k 0 * a + remark_3_3_data.p k 1 * b ≤
          remark_3_3_data.p k ⬝ᵥ remark_3_3_data.x k →
            (4 : ℝ) * a + min (2 * (b : ℝ)) ((b : ℝ) + 2) ≤ 8 := by
        have hb : ∀ a b : ℕ, (a = 0 ∧ b ≤ 5 ∨ a = 1 ∧ b ≤ 2 ∨ a = 2 ∧ b = 0) →
            (4 : ℝ) * a + min (2 * (b : ℝ)) ((b : ℝ) + 2) ≤ 8 := by
          rintro a b (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩)
          · have h' : (b : ℝ) ≤ 5 := by exact_mod_cast h
            have := min_le_right (2 * (b : ℝ)) (b + 2)
            push_cast
            linarith
          · have h' : (b : ℝ) ≤ 2 := by exact_mod_cast h
            have := min_le_left (2 * (b : ℝ)) (b + 2)
            push_cast
            linarith
          · norm_num
        simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
        norm_num
        constructor
        · intro a b h
          have h' : 4 * a + 3 * b ≤ 10 := by exact_mod_cast h
          simpa using hb a b (by lia)
        · intro a b h
          have h' : 5 * a + 2 * b ≤ 10 := by exact_mod_cast h
          simpa using hb a b (by lia)
      rintro k ⟨_, z, rfl⟩ hp
      have := key k (z 0) (z 1) (by simpa only [dotProduct, Fin.sum_univ_two] using hp)
      exact this.trans (hu k).ge

/-! ### Unspent income -/

/-- The dataset with unspent income `m k`, treated as a further good with price `1`. -/
def Dataset.withMoney (D : Dataset κ X) (m : κ → ℝ) (hm : ∀ k, 0 ≤ m k) :
    Dataset κ {z : Option ι → ℝ | (fun i => z (some i)) ∈ X ∧ 0 ≤ z none} where
  x k := fun o => o.elim (m k) (D.x k)
  p k := fun o => o.elim 1 (D.p k)
  mem k := ⟨D.mem k, hm k⟩
  price_pos k o := by cases o <;> simp [D.price_pos]

omit [Fintype ι] in
theorem isConsumptionSpace_withMoney (hX : IsConsumptionSpace X) :
    IsConsumptionSpace {z : Option ι → ℝ | (fun i => z (some i)) ∈ X ∧ 0 ≤ z none} := by
  refine ⟨fun z hz o => ?_, fun z hz ε hε => ?_⟩
  · cases o with
    | none => exact hz.2
    | some i => exact hX.nonneg _ hz.1 i
  · obtain ⟨δ, h0, h1, h⟩ := hX.add_mem _ hz.1 ε hε
    exact ⟨δ, h0, h1, h, add_nonneg hz.2 h0.le⟩

/-- **Unspent income** (Chambers-Echenique, p. 35). If the consumer may leave income unspent and the
amount is not observed, every dataset is rationalizable: positive amounts exist for which the data
with the unspent income as a further good satisfy GARP, and then a strictly monotonic preference
over bundles and unspent income weakly rationalizes them. -/
theorem claim_3_1_unspent_income [Finite κ] (D : Dataset κ X) :
    ∃ (m : κ → ℝ) (hm : ∀ k, 0 < m k), (D.withMoney m fun k => (hm k).le).GARP ∧
      ∃ R, IsPreference R ∧ StrictlyMonotonicPref R ∧
        (D.withMoney m fun k => (hm k).le).WeaklyRationalizes R := by
  have := Fintype.ofFinite κ
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  set M : ℝ := ∑ k, ∑ l, |D.excess k l| + 1 with hM
  have hbd : ∀ k l, -M < D.excess k l := by
    intro k l
    have h1 := Finset.single_le_sum (f := fun l => |D.excess k l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
    have h2 := Finset.single_le_sum (f := fun k => ∑ l, |D.excess k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [neg_abs_le (D.excess k l)]
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ k, ∑ l, |D.excess k l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let m : κ → ℝ := fun k => M * ((e k : ℕ) + 1)
  have hm : ∀ k, 0 < m k := fun k => by positivity
  have hex : ∀ k l, (D.withMoney m fun k => (hm k).le).excess k l =
      (m l - m k) + D.excess k l := by
    intro k l
    simp [Dataset.excess, Dataset.withMoney, dotProduct, Fintype.sum_option]
  have hidx : ∀ k l, (D.withMoney m fun k => (hm k).le).excess k l ≤ 0 →
      (e l : ℕ) ≤ (e k : ℕ) := by
    intro k l h
    by_contra hc
    have h1 : ((e k : ℕ) : ℝ) + 1 ≤ (e l : ℕ) := by exact_mod_cast not_le.1 hc
    rw [hex] at h
    have h2 : M ≤ m l - m k := by
      simp only [m]
      nlinarith
    linarith [hbd k l]
  have hG : (D.withMoney m fun k => (hm k).le).GARP := by
    rw [Dataset.garp_iff_matrixGARP]
    have ht : TransitiveRel fun k l => (e l : ℕ) ≤ (e k : ℕ) := fun _ _ _ h h' => h'.trans h
    refine ht.acyclicPair.of_extends ⟨hidx, fun k l h => ⟨hidx k l h.le, fun hc => ?_⟩⟩
    have : k = l := e.injective (Fin.ext (le_antisymm hc (hidx k l h.le)))
    subst this
    exact h.ne (Dataset.excess_self k)
  exact ⟨m, hm, hG, remark_3_2_strictlyMonotonic hG⟩

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# WARP and GARP with two goods

Chambers and Echenique, *Revealed Preference Theory*, Theorem 3.4, pp. 38-39: with exactly two goods
a dataset satisfies GARP iff it satisfies WARP.

The proof takes, as the book does, a cycle of minimal length `L ≥ 3`. Minimality says that no
observation can afford a member of the cycle other than its successor, except in a degenerate case
(`MatrixCycle.chord`). It is then enough to look at a member `l` with the least amount of good 1,
its two predecessors `j`, `k` and its successor `m`: the inequalities force `k`, `l` and `m` to be
on one line (`two_goods_collinear`), and the degenerate case gives a contradiction.

Departure. The book's proof claims that if `x^{k+1}` is to the left of `x^k`, then so is
`x^{k+2}` of `x^{k+1}`, and it does not treat an `x^{k+2}` to the right of `x^k`; the argument here
covers all positions.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

variable {κ : Type*} {a : κ → κ → ℝ}

/-! ### Minimal cycles of a matrix -/

/-- A violation of GARP as a sequence with period `L`. -/
structure MatrixCycle (a : κ → κ → ℝ) (L : ℕ) (c : ℕ → κ) : Prop where
  length_pos : 1 ≤ L
  periodic : ∀ n, c (n + L) = c n
  weak : ∀ n, a (c n) (c (n + 1)) ≤ 0
  strict : ∃ n, a (c n) (c (n + 1)) < 0

/-- A closed path with a strict comparison gives a cycle. -/
theorem matrixCycle_of_path {M : ℕ} {d : ℕ → κ} (hM : 1 ≤ M) (hd : d M = d 0)
    (hw : ∀ n < M, a (d n) (d (n + 1)) ≤ 0) (hs : ∃ n < M, a (d n) (d (n + 1)) < 0) :
    MatrixCycle a M fun n => d (n % M) := by
  have hstep : ∀ n, d ((n + 1) % M) = d (n % M + 1) := by
    intro n
    have hlt := Nat.mod_lt n hM
    rw [← Nat.mod_add_mod]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h : n % M + 1 = M := h
      rw [h, Nat.mod_self, hd]
  refine ⟨hM, fun n => by simp, fun n => ?_, ?_⟩
  · simp only [hstep]
    exact hw _ (Nat.mod_lt n hM)
  · obtain ⟨n, hn, h⟩ := hs
    refine ⟨n, ?_⟩
    simp only [hstep]
    rwa [Nat.mod_eq_of_lt hn]

/-- An instance: two observations, each strictly revealed preferred to the other. -/
theorem matrixCycle_instance :
    MatrixCycle (fun k l : Fin 2 => if k = l then (0 : ℝ) else -1) 2
      fun n => (fun m : ℕ => if m = 1 then (1 : Fin 2) else 0) (n % 2) :=
  matrixCycle_of_path (d := fun m : ℕ => if m = 1 then (1 : Fin 2) else 0) (by lia) (by simp)
    (fun n hn => by split_ifs <;> norm_num) ⟨0, by lia, by simp⟩

/-- A matrix that violates GARP has a cycle. -/
theorem exists_matrixCycle (h : ¬ MatrixGARP a) : ∃ L c, MatrixCycle a L c := by
  rw [MatrixGARP, claim_1_3_acyclic_iff_no_cycle, not_not] at h
  obtain ⟨L, x, hL, hR, hP⟩ := h
  refine ⟨L, _, matrixCycle_of_path (d := fun n => if n < L then x n else x 0) hL (by simp)
    (fun n hn => ?_) ⟨L - 1, by lia, ?_⟩⟩
  · by_cases h1 : n + 1 < L
    · simpa [hn, h1] using hR n h1
    · have h2 : n = L - 1 := by lia
      simp only [hn, h1, ↓reduceIte]
      exact h2 ▸ hP.le
  · have h1 : L - 1 < L := by lia
    have h2 : ¬ L - 1 + 1 < L := by lia
    simpa [h1, h2] using hP

/-- Going directly from `c r` to `c (r + j)` shortens a cycle by `j - 1`, provided that a strict
comparison is left. -/
theorem MatrixCycle.shortcut {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c) {r j : ℕ} (hj : 1 ≤ j)
    (hjL : j < L) (hw : a (c r) (c (r + j)) ≤ 0)
    (hs : a (c r) (c (r + j)) < 0 ∨ ∃ n, j ≤ n ∧ n < L ∧ a (c (r + n)) (c (r + n + 1)) < 0) :
    ∃ c', MatrixCycle a (L - j + 1) c' := by
  let d : ℕ → κ := fun n => if n = 0 then c r else c (r + j + n - 1)
  have h0 : ∀ n, 1 ≤ n → d n = c (r + (j + n - 1)) := fun n hn => by
    have : n ≠ 0 := by lia
    simp only [d, this, ↓reduceIte]
    congr 1
    lia
  have h1 : ∀ n, 1 ≤ n → d (n + 1) = c (r + (j + n - 1) + 1) := fun n hn => by
    rw [h0 _ (by lia)]
    congr 1
    lia
  have h2 : d 1 = c (r + j) := by
    rw [h0 1 le_rfl]
    congr 1
  refine ⟨_, matrixCycle_of_path (d := d) (by lia) ?_ (fun n hn => ?_) ?_⟩
  · rw [h0 _ (by lia), show j + (L - j + 1) - 1 = L by lia, h.periodic]
    simp [d]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, h2]
      simpa [d] using hw
    · rw [h0 n hn, h1 n hn]
      exact h.weak _
  · rcases hs with hs | ⟨n, hn1, hn2, hs⟩
    · refine ⟨0, by lia, ?_⟩
      rw [zero_add, h2]
      simpa [d] using hs
    · refine ⟨n - j + 1, by lia, ?_⟩
      rw [h0 _ (by lia), h1 _ (by lia), show j + (n - j + 1) - 1 = n by lia]
      exact hs

/-- **Chords of a minimal cycle.** If no cycle is shorter, then `c r` does not strictly afford
`c (r + j)`, `2 ≤ j < L`; and if it affords it exactly, then all comparisons from `c (r + j)` around
to `c r` are equalities. -/
theorem MatrixCycle.chord {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c)
    (hmin : ∀ M < L, ¬ ∃ c', MatrixCycle a M c') {r j : ℕ} (hj : 2 ≤ j) (hjL : j < L) :
    0 ≤ a (c r) (c (r + j)) ∧ (a (c r) (c (r + j)) ≤ 0 →
      ∀ n, j ≤ n → n < L → a (c (r + n)) (c (r + n + 1)) = 0) := by
  constructor
  · by_contra hc
    exact hmin _ (by lia) (h.shortcut (by lia) hjL (not_le.1 hc).le (Or.inl (not_le.1 hc)))
  · intro h0 n hn hnL
    refine le_antisymm (h.weak _) (not_lt.1 fun hc => ?_)
    exact hmin _ (by lia) (h.shortcut (by lia) hjL h0 (Or.inr ⟨n, hn, hnL, hc⟩))

/-- A strict comparison is met within one round from any starting point. -/
theorem MatrixCycle.exists_strict {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c) (r : ℕ) :
    ∃ n < L, a (c (r + n)) (c (r + n + 1)) < 0 := by
  obtain ⟨n, hn⟩ := h.strict
  have hper : Function.Periodic (fun n => a (c n) (c (n + 1))) L := fun n => by
    simp only [h.periodic, show n + L + 1 = n + 1 + L by lia]
  refine ⟨(n + (L - 1) * r) % L, Nat.mod_lt _ h.length_pos, ?_⟩
  have h1 := hper.map_mod_nat (r + (n + (L - 1) * r) % L)
  have h2 := hper.map_mod_nat n
  have h3 : (r + (n + (L - 1) * r) % L) % L = n % L := by
    have h4 : r + (n + (L - 1) * r) = n + L * r := by
      obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := h.length_pos; lia⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [Nat.add_mod_mod, h4, Nat.add_mul_mod_self_left]
  rw [h3] at h1
  exact (h1.symm.trans h2).trans_lt hn

/-- A cycle has a member at which a given function of the members is minimal; its position can be
taken at least `2` in a cycle of length at least `2`. -/
theorem MatrixCycle.exists_min {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c) (hL : 2 ≤ L)
    (f : κ → ℝ) : ∃ t, ∀ n, f (c (t + 2)) ≤ f (c n) := by
  obtain ⟨s, -, hs⟩ := (Finset.range L).exists_min_image (fun n => f (c n))
    ⟨0, Finset.mem_range.2 (by lia)⟩
  have hper : Function.Periodic c L := h.periodic
  refine ⟨s + L - 2, fun n => ?_⟩
  rw [show s + L - 2 + 2 = s + L by lia, h.periodic, ← hper.map_mod_nat n]
  exact hs _ (Finset.mem_range.2 (Nat.mod_lt _ (by lia)))

/-! ### Plane geometry -/

/-- The geometric step. Let `u` and `v` be the positions of `k` and `m` relative to `l`, both to the
right of `l`. The prices `(α, β)` of `j` give `j → k` and not `j → l`, `j → m`; the prices `(ε, ζ)`
of `k` give `k → l` and not `k → m`; the prices `(γ, δ)` of `l` give `l → m` and not `l → k`. Then
two of the points coincide, or all are on a budget line of `l`. -/
theorem two_goods_collinear {α β γ δ ε ζ u₁ u₂ v₁ v₂ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hζ : 0 < ζ)
    (hu : 0 ≤ u₁) (hv : 0 ≤ v₁) (h1 : α * u₁ + β * u₂ ≤ 0)
    (h2 : α * u₁ + β * u₂ ≤ α * v₁ + β * v₂) (h3 : 0 ≤ ε * u₁ + ζ * u₂)
    (h4 : ε * u₁ + ζ * u₂ ≤ ε * v₁ + ζ * v₂) (h5 : γ * v₁ + δ * v₂ ≤ 0)
    (h6 : 0 ≤ γ * u₁ + δ * u₂) :
    (u₁ = 0 ∧ u₂ = 0) ∨ (v₁ = 0 ∧ v₂ = 0) ∨
      (0 < u₁ ∧ u₁ * v₂ = v₁ * u₂ ∧ γ * u₁ + δ * u₂ = 0 ∧ γ * v₁ + δ * v₂ = 0) := by
  rcases hu.eq_or_lt with hu0 | hu0
  · refine Or.inl ⟨hu0.symm, ?_⟩
    rw [← hu0] at h1 h6
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hβ)
      (nonneg_of_mul_nonneg_right (by linarith) hδ)
  rcases hv.eq_or_lt with hv0 | hv0
  · refine Or.inr (Or.inl ⟨hv0.symm, ?_⟩)
    rw [← hv0] at h4 h5
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ)
      (nonneg_of_mul_nonneg_right (a := ζ) (by linarith) hζ)
  have hD1 : u₁ * v₂ - v₁ * u₂ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := δ) ?_ hδ
    linarith [mul_nonpos_of_nonneg_of_nonpos hu0.le h5, mul_nonneg hv0.le h6]
  have hD2 : 0 ≤ u₁ * v₂ - v₁ * u₂ := by
    rcases le_total u₁ v₁ with huv | huv
    · refine nonneg_of_mul_nonneg_right (a := β) ?_ hβ
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 huv) h1,
        mul_nonneg hu0.le (sub_nonneg.2 h2)]
    · refine nonneg_of_mul_nonneg_right (a := ζ) ?_ hζ
      linarith [mul_nonneg (sub_nonneg.2 huv) h3, mul_nonneg hu0.le (sub_nonneg.2 h4)]
  have hD : u₁ * v₂ = v₁ * u₂ := by linarith
  have h7 : u₁ * (γ * v₁ + δ * v₂) = v₁ * (γ * u₁ + δ * u₂) := by linear_combination δ * hD
  have h8 : γ * u₁ + δ * u₂ = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_right (a := v₁) ?_ hv0) h6
    rw [← h7]
    exact mul_nonpos_of_nonneg_of_nonpos hu0.le h5
  refine Or.inr (Or.inr ⟨hu0, hD, h8, ?_⟩)
  rw [h8, mul_zero] at h7
  exact (mul_eq_zero.1 h7).resolve_left hu0.ne'

/-! ### Theorem 3.4 -/

variable {X : Set (Fin 2 → ℝ)}

/-- The substantive half of Theorem 3.4: with two goods WARP implies GARP. -/
theorem garp_of_warp_two_goods {D : Dataset κ X} (hW : D.WARP) : D.GARP := by
  classical
  rw [Dataset.garp_iff_matrixGARP]
  rw [Dataset.warp_iff_matrixWARP] at hW
  by_contra hG
  have hex : ∃ L, ∃ c, MatrixCycle D.excess L c := exists_matrixCycle hG
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ M < Nat.find hex, ¬ ∃ c', MatrixCycle D.excess M c' := fun M => Nat.find_min hex
  generalize Nat.find hex = L at hc hmin
  have hL : 3 ≤ L := by
    by_contra hL
    obtain ⟨n, hn⟩ := hc.strict
    have h1 := hc.length_pos
    rcases (show L = 1 ∨ L = 2 by lia) with rfl | rfl
    · rw [hc.periodic, Dataset.excess_self] at hn
      exact hn.false
    · have := hc.weak (n + 1)
      rw [show n + 1 + 1 = n + 2 by lia, hc.periodic] at this
      exact hW _ _ this hn
  obtain ⟨t, ht⟩ := hc.exists_min (by lia) fun k => D.x k 0
  have hval : ∀ k l, D.excess k l =
      D.p k 0 * (D.x l 0 - D.x k 0) + D.p k 1 * (D.x l 1 - D.x k 1) := fun k l => by
    simp [Dataset.excess, dotProduct, Fin.sum_univ_two]
  have hsame : ∀ k l l', D.x l 0 = D.x l' 0 → D.x l 1 = D.x l' 1 →
      D.excess k l = D.excess k l' := fun k l l' h h' => by rw [hval, hval, h, h']
  -- all comparisons of one round cannot be equalities
  have hround : ∀ r, D.excess (c r) (c (r + 1)) = 0 → D.excess (c (r + 1)) (c (r + 2)) = 0 →
      D.excess (c r) (c (r + 2)) ≤ 0 → False := by
    intro r h0 h1 h2
    obtain ⟨n, hn, hs⟩ := hc.exists_strict r
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by lia) with rfl | rfl | h
    · exact hs.ne h0
    · exact hs.ne h1
    · exact hs.ne ((hc.chord hmin le_rfl (by lia)).2 h2 n h hn)
  have e1 := hc.weak t
  have e2 := hc.weak (t + 1)
  have e3 := hc.weak (t + 2)
  have d1 := (hc.chord hmin (r := t) le_rfl (by lia)).1
  have d2 := (hc.chord hmin (r := t + 1) le_rfl (by lia)).1
  have d3 := hc.chord hmin (r := t + 2) (j := L - 1) (by lia) (by lia)
  rw [show t + 2 + (L - 1) = t + 1 + L by lia, hc.periodic] at d3
  have d4 : 0 ≤ D.excess (c t) (c (t + 3)) := by
    rcases hL.eq_or_lt with rfl | h
    · rw [hc.periodic, Dataset.excess_self]
    · exact (hc.chord hmin (by lia) h).1
  simp only [show t + 1 + 1 = t + 2 by lia, show t + 2 + 1 = t + 3 by lia] at e1 e2 e3 d1 d2
  have m1 := ht (t + 1)
  have m2 := ht (t + 3)
  have g := two_goods_collinear (α := D.p (c t) 0) (β := D.p (c t) 1) (γ := D.p (c (t + 2)) 0)
    (δ := D.p (c (t + 2)) 1) (ε := D.p (c (t + 1)) 0) (ζ := D.p (c (t + 1)) 1)
    (u₁ := D.x (c (t + 1)) 0 - D.x (c (t + 2)) 0) (u₂ := D.x (c (t + 1)) 1 - D.x (c (t + 2)) 1)
    (v₁ := D.x (c (t + 3)) 0 - D.x (c (t + 2)) 0) (v₂ := D.x (c (t + 3)) 1 - D.x (c (t + 2)) 1)
    (D.price_pos _ _) (D.price_pos _ _) (D.price_pos _ _)
    (sub_nonneg.2 m1) (sub_nonneg.2 m2)
    (by rw [hval] at e1 d1; linarith) (by rw [hval] at e1 d4; linarith)
    (by rw [hval] at e2; linarith) (by rw [hval] at e2 d2; linarith)
    (by rw [hval] at e3; linarith) (by have := d3.1; rw [hval] at this; linarith)
  rcases g with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g0, g1, g2, g3⟩
  · have g1 := sub_eq_zero.1 g1
    have g2 := sub_eq_zero.1 g2
    have h1 := hsame (c t) _ _ g1 g2
    have h2 := hsame (c (t + 1)) _ _ g1 g2
    rw [Dataset.excess_self] at h2
    exact hround t (le_antisymm e1 (h1 ▸ d1)) h2.symm (h1 ▸ e1)
  · have g1 := sub_eq_zero.1 g1
    have g2 := sub_eq_zero.1 g2
    have h1 := hsame (c (t + 1)) _ _ g1 g2
    have h2 := hsame (c (t + 2)) _ _ g1 g2
    rw [Dataset.excess_self] at h2
    refine hround (t + 1) ?_ ?_ ?_
    · exact le_antisymm e2 (h1 ▸ d2)
    · exact h2
    · exact h1 ▸ e2
  · have h1 : D.excess (c (t + 2)) (c (t + 1)) = 0 := by rw [hval]; exact g2
    have h2 : D.excess (c (t + 2)) (c (t + 3)) = 0 := by rw [hval]; exact g3
    have h3 : D.excess (c (t + 1)) (c (t + 2)) = 0 := by
      have := d3.2 h1.le (L - 1) le_rfl (by lia)
      rwa [show t + 2 + (L - 1) + 1 = t + 2 + L by lia,
        show t + 2 + (L - 1) = t + 1 + L by lia, hc.periodic, hc.periodic] at this
    refine hround (t + 1) h3 h2 (le_of_eq ?_)
    rw [hval] at h3
    simp only [show t + 1 + 2 = t + 3 by lia]
    rw [hval]
    have h4 : D.p (c (t + 1)) 0 * (D.x (c (t + 1)) 0 - D.x (c (t + 2)) 0) +
        D.p (c (t + 1)) 1 * (D.x (c (t + 1)) 1 - D.x (c (t + 2)) 1) = 0 := by linarith
    have h5 : (D.x (c (t + 1)) 0 - D.x (c (t + 2)) 0) *
        (D.p (c (t + 1)) 0 * (D.x (c (t + 3)) 0 - D.x (c (t + 2)) 0) +
          D.p (c (t + 1)) 1 * (D.x (c (t + 3)) 1 - D.x (c (t + 2)) 1)) = 0 := by
      linear_combination D.p (c (t + 1)) 1 * g1 +
        (D.x (c (t + 3)) 0 - D.x (c (t + 2)) 0) * h4
    have := (mul_eq_zero.1 h5).resolve_left g0.ne'
    linarith

/-- **Theorem 3.4** (Chambers-Echenique, p. 38): with exactly two goods a dataset satisfies GARP iff
it satisfies WARP. The set of bundles and the number of observations are arbitrary. -/
theorem theorem_3_4 (D : Dataset κ X) : D.GARP ↔ D.WARP :=
  ⟨Dataset.GARP.warp, garp_of_warp_two_goods⟩

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Three or more goods: GARP cannot be checked by short cycles

Chambers and Echenique, *Revealed Preference Theory*, Remark 3.5, p. 39. For every `k ≥ 3` there are
`k` observations of three goods with a cycle of length `k` of the revealed preference pair and no
shorter one; so the data are not weakly rationalizable, and WARP (no cycles of length two) and
every axiom that only looks at cycles of length less than `k` hold.

The book places the bundles at the vertices of a regular polygon in the simplex and obtains prices
by separation. Here the bundles are `(t, t², k² - t - t²)`, `t = 0, …, k - 1`, on a convex curve in
the plane where the coordinates sum to `k²`, and the prices are explicit. For any finite set of at
least three goods, the remaining goods are not consumed and have price one.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-- The bundles on the parabola. -/
def parabolaBundle (k t : ℕ) : Fin 3 → ℝ := ![(t : ℝ), (t : ℝ) ^ 2, (k : ℝ) ^ 2 - t - (t : ℝ) ^ 2]

/-- The prices: `(t - j)(t - j - 3/2)` at the bundle `t`, for `j < k - 1`, and
`(k - 1 - t)(t - 1/2)` for `j = k - 1`, up to a constant; `2k + 2` times the vector `(1, 1, 1)`
makes them positive. -/
noncomputable def parabolaPrice (k j : ℕ) : Fin 3 → ℝ :=
  if j + 1 = k then ![(k : ℝ) - 1 / 2 + (2 * k + 2), -1 + (2 * k + 2), 2 * k + 2]
  else ![-(2 * j + 3 / 2) + (2 * k + 2), 1 + (2 * k + 2), 2 * k + 2]

theorem parabolaBundle_nonneg {k t : ℕ} (ht : t < k) : 0 ≤ parabolaBundle k t := by
  have h1 : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 - t - (t : ℝ) ^ 2 := by nlinarith
  intro i
  fin_cases i
  · exact h0
  · exact sq_nonneg (t : ℝ)
  · exact h2

theorem parabolaPrice_pos {k j : ℕ} (hj : j < k) (i : Fin 3) : 0 < parabolaPrice k j i := by
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold parabolaPrice
  split_ifs
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

/-- The expenditure differences are values of quadratic functions. -/
theorem parabola_excess (k j t : ℕ) :
    parabolaPrice k j ⬝ᵥ parabolaBundle k t - parabolaPrice k j ⬝ᵥ parabolaBundle k j =
      if j + 1 = k then ((k : ℝ) - 1 - t) * (t - 1 / 2)
      else ((t : ℝ) - j) * (t - j - 3 / 2) := by
  unfold parabolaPrice parabolaBundle
  split_ifs with h
  · have h : (k : ℝ) = j + 1 := by exact_mod_cast h.symm
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [h]
    ring
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- The comparisons among the `k` observations: `j` is revealed preferred to `t` iff `t = j` or `t`
is the next observation around the cycle, and only in the second case strictly. -/
theorem parabola_compare {k j t : ℕ} (hk : 3 ≤ k) (hj : j < k) (ht : t < k) :
    (parabolaPrice k j ⬝ᵥ parabolaBundle k t ≤ parabolaPrice k j ⬝ᵥ parabolaBundle k j ↔
      t = j ∨ t = (j + 1) % k) ∧
    (parabolaPrice k j ⬝ᵥ parabolaBundle k t < parabolaPrice k j ⬝ᵥ parabolaBundle k j ↔
      t = (j + 1) % k) := by
  rw [← sub_nonpos, ← sub_neg (b := parabolaPrice k j ⬝ᵥ parabolaBundle k j), parabola_excess]
  by_cases h : j + 1 = k
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have ht' : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
    simp only [h, ↓reduceIte, Nat.mod_self]
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · have : ((k : ℝ) - 1 - (0 : ℕ)) * ((0 : ℕ) - 1 / 2) < 0 := by
        push_cast
        nlinarith
      exact ⟨iff_of_true this.le (Or.inr rfl), iff_of_true this rfl⟩
    · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h0
      have h2 : 0 ≤ ((k : ℝ) - 1 - t) * (t - 1 / 2) :=
        mul_nonneg (by linarith) (by linarith)
      refine ⟨⟨fun h3 => Or.inl ?_, ?_⟩, iff_of_false h2.not_gt h0.ne'⟩
      · have h4 : (k : ℝ) - 1 - t = 0 :=
          (mul_eq_zero.1 (le_antisymm h3 h2)).resolve_right (by linarith)
        have h5 : (k : ℝ) = (t + 1 : ℕ) := by push_cast; linarith
        have : k = t + 1 := by exact_mod_cast h5
        lia
      · rintro (rfl | h3)
        · have h4 : (k : ℝ) = t + 1 := by exact_mod_cast h.symm
          rw [h4]
          simp
        · exact absurd h3 h0.ne'
  · have hlt : j + 1 < k := by lia
    simp only [h, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    rcases lt_trichotomy t j with h1 | rfl | h1
    · have h2 : (t : ℝ) + 1 ≤ j := by exact_mod_cast h1
      have h3 : 0 < ((t : ℝ) - j) * (t - j - 3 / 2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨iff_of_false h3.not_ge (by lia), iff_of_false h3.not_gt (by lia)⟩
    · simp
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h1) with h2 | h2
      · have h3 : (j : ℝ) + 2 ≤ t := by exact_mod_cast h2
        have h4 : 0 < ((t : ℝ) - j) * (t - j - 3 / 2) := mul_pos (by linarith) (by linarith)
        exact ⟨iff_of_false h4.not_ge (by lia), iff_of_false h4.not_gt (by lia)⟩
      · have h2 : t = j + 1 := h2.symm
        subst h2
        have h4 : (((j + 1 : ℕ) : ℝ) - j) * ((j + 1 : ℕ) - j - 3 / 2) < 0 := by
          push_cast
          linarith
        exact ⟨iff_of_true h4.le (Or.inr rfl), iff_of_true h4 rfl⟩

variable {ι : Type*} [Fintype ι]

theorem dotProduct_extend {e : Fin 3 → ι} (he : Function.Injective e) (p x : Fin 3 → ℝ) :
    Function.extend e p 1 ⬝ᵥ Function.extend e x 0 = p ⬝ᵥ x := by
  refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun i => ?_).symm
  · have h0 : Function.extend e x 0 i = 0 := Function.extend_apply' _ _ _ hi
    rw [h0, mul_zero]
  · rw [he.extend_apply, he.extend_apply]

omit [Fintype ι] in
/-- The dataset of Remark 3.5 with `k` observations; the three goods in the range of `e` are used,
the other goods have price `1` and are not consumed. -/
noncomputable def longCycleData (k : ℕ) {e : Fin 3 → ι} (he : Function.Injective e) :
    Dataset (Fin k) {x : ι → ℝ | 0 ≤ x} where
  x j := Function.extend e (parabolaBundle k j) 0
  p j := Function.extend e (parabolaPrice k j) 1
  mem j i := by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply]
      exact parabolaBundle_nonneg j.2 a
    · rw [Function.extend_apply' _ _ _ hi]
  price_pos j i := by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply]
      exact parabolaPrice_pos j.2 a
    · rw [Function.extend_apply' _ _ _ hi]
      exact one_pos

variable {k : ℕ} {e : Fin 3 → ι} (he : Function.Injective e)

omit [Fintype ι] in
theorem longCycleData_injective : Function.Injective (longCycleData k he).x := by
  intro i j hij
  have := congrFun hij (e 0)
  simp only [longCycleData, he.extend_apply, parabolaBundle, Matrix.cons_val_zero,
    Nat.cast_inj] at this
  exact Fin.ext this

theorem longCycleData_compare (hk : 3 ≤ k) (i j : Fin k) :
    ((longCycleData k he).Revealed ((longCycleData k he).x i) ((longCycleData k he).x j) ↔
      (j : ℕ) = i ∨ (j : ℕ) = (i + 1) % k) ∧
    ((longCycleData k he).StrictlyRevealed ((longCycleData k he).x i) ((longCycleData k he).x j) ↔
      (j : ℕ) = (i + 1) % k) := by
  have hc := parabola_compare hk i.2 j.2
  constructor
  · rw [← hc.1]
    constructor
    · rintro ⟨l, hl, h⟩
      obtain rfl := longCycleData_injective he hl
      simpa only [longCycleData, dotProduct_extend he] using h
    · exact fun h => ⟨i, rfl, by simpa only [longCycleData, dotProduct_extend he] using h⟩
  · rw [← hc.2]
    constructor
    · rintro ⟨l, hl, h⟩
      obtain rfl := longCycleData_injective he hl
      simpa only [longCycleData, dotProduct_extend he] using h
    · exact fun h => ⟨i, rfl, by simpa only [longCycleData, dotProduct_extend he] using h⟩

/-- The `k` observations form a cycle of length `k`. -/
theorem longCycleData_cycle (hk : 3 ≤ k) :
    IsCycle (longCycleData k he).Revealed (longCycleData k he).StrictlyRevealed k
      fun n => (longCycleData k he).x ⟨n % k, Nat.mod_lt n (by lia)⟩ := by
  refine ⟨by lia, fun i hi => ?_, ?_⟩
  · refine ((longCycleData_compare he hk _ _).1).2 (Or.inr ?_)
    simp
  · refine ((longCycleData_compare he hk _ _).2).2 ?_
    simp [Nat.sub_add_cancel (show 1 ≤ k by lia)]

/-- No cycle of the revealed preference pair is shorter than `k`: every comparison advances by at
most one place around the circle of `k` observations. -/
theorem longCycleData_no_short (hk : 3 ≤ k) {L : ℕ} {x : ℕ → ι → ℝ}
    (h : IsCycle (longCycleData k he).Revealed (longCycleData k he).StrictlyRevealed L x) :
    k ≤ L := by
  obtain ⟨hL, hR, hP⟩ := h
  have hobs : ∀ n < L, ∃ i, x n = (longCycleData k he).x i := by
    intro n hn
    by_cases h1 : n + 1 < L
    · obtain ⟨i, hi, -⟩ := hR n h1
      exact ⟨i, hi⟩
    · obtain ⟨i, hi, -⟩ := hP
      exact ⟨i, by rwa [show n = L - 1 by lia]⟩
  obtain ⟨i₀, hi₀⟩ := hobs 0 (by lia)
  have key : ∀ n < L, ∃ s ≤ n, ∀ i, x n = (longCycleData k he).x i → (i : ℕ) = (i₀ + s) % k := by
    intro n
    induction n with
    | zero =>
      refine fun _ => ⟨0, le_rfl, fun i hi => ?_⟩
      rw [longCycleData_injective he (hi.symm.trans hi₀), add_zero, Nat.mod_eq_of_lt i₀.2]
    | succ n ih =>
      intro hn
      obtain ⟨s, hs, h⟩ := ih (by lia)
      obtain ⟨i, hi⟩ := hobs n (by lia)
      obtain ⟨j, hj⟩ := hobs (n + 1) hn
      have hij := hR n hn
      rw [hi, hj, (longCycleData_compare he hk i j).1, h i hi] at hij
      have huniq : ∀ i', x (n + 1) = (longCycleData k he).x i' → i' = j := fun i' hi' =>
        longCycleData_injective he (hi'.symm.trans hj)
      rcases hij with hij | hij
      · exact ⟨s, by lia, fun i' hi' => by rw [huniq i' hi', hij]⟩
      · exact ⟨s + 1, by lia, fun i' hi' => by rw [huniq i' hi', hij, Nat.mod_add_mod, add_assoc]⟩
  obtain ⟨s, hs, h⟩ := key (L - 1) (by lia)
  obtain ⟨i, hi⟩ := hobs (L - 1) (by lia)
  rw [hi, hi₀, (longCycleData_compare he hk i i₀).2, h i hi, Nat.mod_add_mod, add_assoc] at hP
  have h1 : (i₀ : ℕ) + 0 ≡ i₀ + (s + 1) [MOD k] := by
    rw [Nat.ModEq, add_zero, ← hP, Nat.mod_eq_of_lt i₀.2]
  have h2 : 0 ≡ s + 1 [MOD k] := Nat.ModEq.add_left_cancel' _ h1
  have := Nat.le_of_dvd (by lia) ((Nat.modEq_zero_iff_dvd).1 h2.symm)
  lia

/-- **Remark 3.5** (Chambers-Echenique, p. 39). Let there be at least three goods. For every `k ≥ 3`
there are `k` observations on the nonnegative orthant whose revealed preference pair has a cycle of
length `k` but none of length less than `k`; the data satisfy WARP, violate GARP, and are not weakly
rationalizable by a monotonic, nor by a locally nonsatiated, preference. -/
theorem remark_3_5 (hι : 3 ≤ Fintype.card ι) (hk : 3 ≤ k) :
    ∃ D : Dataset (Fin k) {x : ι → ℝ | 0 ≤ x},
      (∃ x, IsCycle D.Revealed D.StrictlyRevealed k x) ∧
      (∀ L < k, ¬ ∃ x, IsCycle D.Revealed D.StrictlyRevealed L x) ∧ D.WARP ∧ ¬ D.GARP ∧
      (¬ ∃ R, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R) ∧
      ¬ ∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R := by
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hι)
  have : Nonempty ι := ⟨f 0⟩
  have hc := longCycleData_cycle (k := k) f.injective hk
  have hG : ¬ (longCycleData k f.injective).GARP := fun h =>
    claim_1_3_acyclic_iff_no_cycle.1 h ⟨k, _, hc⟩
  have hno : ∀ L < k, ¬ ∃ x, IsCycle (longCycleData k f.injective).Revealed
      (longCycleData k f.injective).StrictlyRevealed L x :=
    fun L hL ⟨x, hx⟩ => hL.not_ge (longCycleData_no_short f.injective hk hx)
  refine ⟨longCycleData k f.injective, ⟨_, hc⟩, hno, ?_, hG, ?_, ?_⟩
  · rw [Dataset.claim_3_1_warp_iff]
    rintro ⟨x, y, hxy, hyx⟩
    refine hno 2 (by lia) ⟨fun n => if n = 0 then x else y, by lia, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by lia
      simpa using hxy
    · simpa using hyx
  · rwa [theorem_3_1 (isConsumptionSpace_nonneg ι)]
  · exact fun ⟨R, hR, hl, h⟩ => hG (Dataset.garp_of_locallyNonsatiated hR hl h)

/-- WARP is not sufficient for rationalization by a monotonic preference (announced on p. 36): three
observations of three goods. -/
theorem claim_3_1_warp_not_sufficient : ∃ D : Dataset (Fin 3) {x : Fin 3 → ℝ | 0 ≤ x},
    D.WARP ∧ ¬ ∃ R, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R := by
  obtain ⟨D, -, -, h1, -, h2, -⟩ := remark_3_5 (ι := Fin 3) (k := 3) (by simp) le_rfl
  exact ⟨D, h1, h2⟩

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Afriat's theorem

Chambers and Echenique, *Revealed Preference Theory*, pp. 39-42 and 44: Afriat's theorem for a
finite dataset on an arbitrary convex consumption space, Remark 3.6, the interpretation of the
Afriat inequalities through first-order conditions and through cyclic monotonicity, and Remark 3.7.

The substantive step, from GARP to the Afriat inequalities, is `matrixGARP_iff_afriatNumbers` in
`AfriatInequalities` (constructive proof of §3.1.2); `AfriatAlternative` has the proof of §3.1.1.

* `minUtility U lam g`: the function `x ↦ min_k (U k + lam k * g k x)`. It serves linear budgets,
  `g k x = p k · (x - x k)`, here, and general budget sets in Theorem 3.8.
* `afriat_theorem`, `afriatUtility_spec`: the theorem, and the explicit utility of p. 41.

Departure. Afriat's theorem needs at least one good: without goods no preference is locally
nonsatiated. The prices in the example of Remark 3.7 have zero entries, so the printed data are not
a dataset in the sense of p. 35; `remark_3_7_positive` has strictly positive prices.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-! ### The minimum of finitely many functions -/

/-- The function `x ↦ min_k (U k + lam k * g k x)`, pp. 41 and 47. -/
noncomputable def minUtility {κ E : Type*} [Fintype κ] [Nonempty κ] (U lam : κ → ℝ)
    (g : κ → E → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k => U k + lam k * g k x

variable {κ : Type*} [Fintype κ] [Nonempty κ] {U lam : κ → ℝ}

theorem minUtility_le {E : Type*} (g : κ → E → ℝ) (x : E) (k : κ) :
    minUtility U lam g x ≤ U k + lam k * g k x :=
  Finset.inf'_le _ (Finset.mem_univ k)

theorem le_minUtility_iff {E : Type*} {g : κ → E → ℝ} {x : E} {r : ℝ} :
    r ≤ minUtility U lam g x ↔ ∀ k, r ≤ U k + lam k * g k x := by
  simp [minUtility]

/-- By the Afriat inequalities the utility of the `l`-th bundle is `U l`, p. 44. -/
theorem minUtility_eq {E : Type*} {g : κ → E → ℝ} {y : E} {l : κ} (hl : g l y = 0)
    (h : ∀ k, U l ≤ U k + lam k * g k y) : minUtility U lam g y = U l := by
  refine le_antisymm ?_ (le_minUtility_iff.2 h)
  have := minUtility_le (U := U) (lam := lam) g y l
  rwa [hl, mul_zero, add_zero] at this

/-- A bundle affordable at observation `k` has utility at most `U k`, p. 44. -/
theorem minUtility_le_of_affordable {E : Type*} {g : κ → E → ℝ} {y : E} {k : κ}
    (hlam : 0 < lam k) (h : g k y ≤ 0) : minUtility U lam g y ≤ U k := by
  have := minUtility_le (U := U) (lam := lam) g y k
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le h]

theorem minUtility_lt {E : Type*} {g : κ → E → ℝ} (hlam : ∀ k, 0 < lam k) {x y : E}
    (h : ∀ k, g k x < g k y) : minUtility U lam g x < minUtility U lam g y := by
  rw [minUtility, minUtility, Finset.lt_inf'_iff]
  intro k _
  have := minUtility_le (U := U) (lam := lam) g x k
  exact this.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_left (h k) (hlam k)) _)

theorem continuousOn_minUtility {E : Type*} [TopologicalSpace E] {S : Set E} {g : κ → E → ℝ}
    (h : ∀ k, ContinuousOn (g k) S) : ContinuousOn (minUtility U lam g) S := by
  have := ContinuousOn.finset_inf'_apply (s := Finset.univ) (Finset.univ_nonempty (α := κ))
    (f := fun k x => U k + lam k * g k x) (t := S)
    fun k _ => continuousOn_const.add (continuousOn_const.mul (h k))
  exact this

theorem concaveOn_minUtility {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {g : κ → E → ℝ} (hS : Convex ℝ S) (hlam : ∀ k, 0 < lam k) (h : ∀ k, ConcaveOn ℝ S (g k)) :
    ConcaveOn ℝ S (minUtility U lam g) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => le_minUtility_iff.2 fun k => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (minUtility_le (U := U) (lam := lam) g x k) ha
  have h2 := mul_le_mul_of_nonneg_left (minUtility_le (U := U) (lam := lam) g y k) hb
  have h3 := mul_le_mul_of_nonneg_left ((h k).2 hx hy ha hb hab) (hlam k).le
  simp only [smul_eq_mul] at h1 h2 h3 ⊢
  have h4 : a * U k + b * U k = U k := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Afriat's theorem -/

variable {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- **Afriat's utility function** (Chambers-Echenique, p. 41):
`u x = min_k (U k + lam k * p k · (x - x k))`. -/
noncomputable def afriatUtility (D : Dataset κ X) (U lam : κ → ℝ) : (ι → ℝ) → ℝ :=
  minUtility U lam fun k x => D.p k ⬝ᵥ (x - D.x k)

/-- **The step (III) ⇒ (IV)** (Chambers-Echenique, pp. 41 and 44). For any solution of the Afriat
inequalities, Afriat's utility is continuous, concave and strictly increasing on all of `ℝⁿ`, takes
the value `U k` at `x k`, weakly rationalizes the data, and has the supergradient `lam k • p k` at
`x k`. The numbers `U k` may have any sign. -/
theorem afriatUtility_spec (D : Dataset κ X) (hlam : ∀ k, 0 < lam k)
    (h : ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :
    Continuous (afriatUtility D U lam) ∧ ConcaveOn ℝ Set.univ (afriatUtility D U lam) ∧
      StrictMono (afriatUtility D U lam) ∧ (∀ k, afriatUtility D U lam (D.x k) = U k) ∧
      D.UtilityRationalizes (afriatUtility D U lam) ∧
      ∀ k, IsSupergradient Set.univ (afriatUtility D U lam) (D.x k) (lam k • D.p k) := by
  have hval : ∀ k, afriatUtility D U lam (D.x k) = U k := fun k =>
    minUtility_eq (g := fun k x => D.p k ⬝ᵥ (x - D.x k)) (by simp) fun l => h k l
  refine ⟨?_, ?_, fun x y hxy => ?_, hval, fun k y _ hp => ?_, fun k y _ => ?_⟩
  · refine continuousOn_univ.1 (continuousOn_minUtility fun k => Continuous.continuousOn ?_)
    simp only [dotProduct, Pi.sub_apply]
    fun_prop
  · refine concaveOn_minUtility convex_univ hlam fun k => ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : a * (D.p k ⬝ᵥ D.x k) + b * (D.p k ⬝ᵥ D.x k) = D.p k ⬝ᵥ D.x k := by
      rw [← add_mul, hab, one_mul]
    linarith
  · refine minUtility_lt hlam fun k => ?_
    simp only [dotProduct_sub]
    exact sub_lt_sub_right (D.p_strictMono k hxy) _
  · rw [hval]
    refine minUtility_le_of_affordable (hlam k) ?_
    simp only [dotProduct_sub]
    exact sub_nonpos.2 hp
  · rw [hval, smul_dotProduct, smul_eq_mul]
    exact minUtility_le _ y k

omit [Fintype κ] [Nonempty κ] in
/-- The Afriat inequalities in the notation of the book and for the matrix `p k · (x l - x k)`. -/
theorem afriatNumbers_excess_iff (D : Dataset κ X) (U lam : κ → ℝ) :
    AfriatNumbers D.excess U lam ↔ (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) :=
  ⟨fun h => ⟨h.value_pos, h.mult_pos, fun k l => h.ineq l k⟩,
    fun h => ⟨h.1, h.2.1, fun k l => h.2.2 l k⟩⟩

omit [Fintype κ] in
/-- **Afriat's Theorem** (Chambers-Echenique, p. 40). Let `X` be a convex consumption space and `D`
a finite dataset with at least one observation. The following are equivalent:
(I) `D` has a locally nonsatiated weak rationalization;
(II) `D` satisfies GARP;
(III) there are strictly positive numbers `U k`, `lam k` with
`U k ≤ U l + lam l * p l · (x k - x l)` for all `k`, `l`;
(IV) `D` has a continuous, concave and strictly monotonic rationalization `u : X → ℝ`. -/
theorem afriat_theorem [Finite κ] [Nonempty ι] (hX : IsConsumptionSpace X) (hconv : Convex ℝ X)
    (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      D.GARP,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ ConcaveOn ℝ X u ∧ StrictMonoOn u X ∧
        D.UtilityRationalizes u].TFAE := by
  have := Fintype.ofFinite κ
  tfae_have 1 → 2 := fun ⟨_, hR, hl, h⟩ => Dataset.garp_of_locallyNonsatiated hR hl h
  tfae_have 2 → 3 := by
    rw [Dataset.garp_iff_matrixGARP, matrixGARP_iff_afriatNumbers]
    exact fun ⟨U, lam, h⟩ => ⟨U, lam, (afriatNumbers_excess_iff D U lam).1 h⟩
  tfae_have 3 → 4 := by
    rintro ⟨U, lam, -, hlam, h⟩
    obtain ⟨h1, h2, h3, -, h4, -⟩ := afriatUtility_spec D hlam h
    exact ⟨_, h1.continuousOn, h2.subset (Set.subset_univ X) hconv, h3.strictMonoOn X, h4⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, -, hm, h⟩
    have hu := represents_self fun x : X => u x
    have hsm : StrictlyMonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => hm x.2 y.2 hxy
    exact ⟨_, hu.isPreference, locallyNonsatiated_of_monotonicPref hX hsm.monotonicPref,
      (Dataset.claim_3_1_utilityRationalizes_iff hu).1 h⟩
  tfae_finish

omit [Fintype κ] [Nonempty κ] in
/-- **Remark 3.6** (Chambers-Echenique, p. 40): GARP, and so each statement in Afriat's theorem, is
already equivalent to the solvability of the smaller system that has the inequality for `k`, `l`
only when `p l · (x k - x l) ≤ 0`. -/
theorem remark_3_6 [Finite κ] (D : Dataset κ X) :
    D.GARP ↔ ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 →
        U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  rw [Dataset.garp_iff_matrixGARP, matrixGARP_iff_afriatNumbers, afriatNumbers_iff_reduced]
  exact ⟨fun ⟨U, lam, h1, h2, h⟩ => ⟨U, lam, h1, h2, fun k l => h l k⟩,
    fun ⟨U, lam, h1, h2, h⟩ => ⟨U, lam, h1, h2, fun k l => h l k⟩⟩

/-- A solution of the smaller system need not solve the full one, so Remark 3.6 is about
solvability: with `x¹ = (1, 0)`, `p¹ = (1, 2)`, `x² = (0, 1)`, `p² = (2, 1)` neither bundle is
affordable at the other observation, the smaller system is empty for `k ≠ l`, and `U = (1, 100)`,
`lam = (1, 1)` solves only it. -/
theorem remark_3_6_solutions_differ :
    ∃ (D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x}) (U lam : Fin 2 → ℝ), (∀ k, 0 < U k) ∧
      (∀ k, 0 < lam k) ∧ (∀ k l, D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 →
        U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) ∧
      ¬ ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  let D : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} :=
    { x := ![![1, 0], ![0, 1]]
      p := ![![1, 2], ![2, 1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, ![1, 100], ![1, 1], by simp [Fin.forall_fin_succ], by simp [Fin.forall_fin_succ],
    ?_, fun h => ?_⟩
  · simp only [D, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Fin.forall_fin_two]
    norm_num
  · have := h 1 0
    simp only [D, dotProduct, Fin.sum_univ_two, Pi.sub_apply] at this
    norm_num at this

/-- Without goods no preference is locally nonsatiated, so statement (I) fails for every dataset. -/
theorem afriat_theorem_needs_goods {X : Set (Fin 0 → ℝ)} (x : X) (R : X → X → Prop) :
    ¬ LocallyNonsatiated R := by
  intro h
  obtain ⟨y, -, hy⟩ := h x 1 one_pos
  obtain rfl : y = x := Subtype.ext (Subsingleton.elim _ _)
  exact hy.2 hy.1

/-! ### Figure 3.3 -/

/-- The situation of Figure 3.3(a), p. 41: `x¹ = (1, 3)`, `p¹ = (2, 1)`, `x² = (3, 1)`,
`p² = (1, 2)`. -/
def figure_3_3 : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![1, 3], ![3, 1]]
  p := ![![2, 1], ![1, 2]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

/-- **Figure 3.3** (Chambers-Echenique, p. 41): the data satisfy GARP and WARP, all Afriat numbers
can be taken equal to one, and Afriat's utility is then the piecewise linear function
`min (2 x₁ + x₂ - 4) (x₁ + 2 x₂ - 4)`. -/
theorem claim_3_1_figure_3_3 :
    AfriatNumbers figure_3_3.excess 1 1 ∧ figure_3_3.GARP ∧ figure_3_3.WARP ∧
      ∀ x, afriatUtility figure_3_3 1 1 x = min (2 * x 0 + x 1 - 4) (x 0 + 2 * x 1 - 4) := by
  have h : AfriatNumbers figure_3_3.excess 1 1 := by
    refine ⟨fun _ => one_pos, fun _ => one_pos, ?_⟩
    simp only [Dataset.excess, figure_3_3, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      Pi.one_apply, Fin.forall_fin_two]
    norm_num
  have hG := Dataset.garp_iff_matrixGARP.2 h.matrixGARP
  refine ⟨h, hG, hG.warp, fun x => ?_⟩
  refine eq_of_forall_le_iff fun r => ?_
  rw [afriatUtility, le_minUtility_iff, le_min_iff, Fin.forall_fin_two]
  simp only [figure_3_3, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.one_apply]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### First-order conditions -/

omit [Fintype κ] [Nonempty κ] in
/-- **The first-order condition** `∇u(x k) = lam * p k` (Chambers-Echenique, p. 40), derived: if `u`
weakly rationalizes the data and is differentiable at `x k`, an interior point of `X`, then the
gradient is a nonnegative multiple of the price vector. -/
theorem claim_3_1_first_order [DecidableEq ι] [Nonempty ι] {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : D.UtilityRationalizes u) {k : κ} (hx : D.x k ∈ interior X)
    (hd : DifferentiableAt ℝ u (D.x k)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (fun i => fderiv ℝ u (D.x k) (Pi.single i 1)) = lam • D.p k := by
  set f := fderiv ℝ u (D.x k)
  have hneg : ∀ v, D.p k ⬝ᵥ v ≤ 0 → f v ≤ 0 := by
    intro v hv
    have hmax : IsLocalMaxOn u {y | D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k} (D.x k) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx),
        self_mem_nhdsWithin] with y hy hp
      exact h k y hy hp
    refine hmax.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset ?_)
    intro y hy
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ (D.x k) (D.x k + v) ▸ hy)
    simp only [add_sub_cancel_left, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hv]
  have hzero : ∀ v, D.p k ⬝ᵥ v = 0 → f v = 0 := fun v hv => by
    have h1 := hneg v hv.le
    have h2 := hneg (-v) (by rw [dotProduct_neg, hv, neg_zero])
    rw [map_neg] at h2
    linarith
  have hpp : 0 < D.p k ⬝ᵥ D.p k := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.sum_pos (fun j _ => mul_pos (D.price_pos k j) (D.price_pos k j))
      ⟨i, Finset.mem_univ i⟩
  refine ⟨f (D.p k) / (D.p k ⬝ᵥ D.p k), div_nonneg ?_ hpp.le, funext fun i => ?_⟩
  · have := hneg (-D.p k) (by rw [dotProduct_neg]; linarith)
    rw [map_neg] at this
    linarith
  · have := hzero (Pi.single i 1 - (D.p k i / (D.p k ⬝ᵥ D.p k)) • D.p k) (by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpp.ne']
      simp)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this, Pi.smul_apply, smul_eq_mul]
    ring

omit [Fintype κ] [Nonempty κ] in
/-- **The Afriat inequalities from first-order conditions** (Chambers-Echenique, p. 40). Suppose
that a concave `u` weakly rationalizes the data, that the bundles are interior points of `X` at
which `u` is differentiable, and that no observed bundle is satiated. Then there are multipliers
`lam k > 0` with `∇u(x k) = lam k * p k`, and with `U k = u (x k)` they satisfy the Afriat
inequalities. -/
theorem claim_3_1_first_order_afriat [DecidableEq ι] [Nonempty ι] {D : Dataset κ X}
    {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ X u) (h : D.UtilityRationalizes u)
    (hx : ∀ k, D.x k ∈ interior X) (hd : ∀ k, DifferentiableAt ℝ u (D.x k))
    (hs : ∀ k, ∃ y ∈ X, u (D.x k) < u y) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      (∀ k, (fun i => fderiv ℝ u (D.x k) (Pi.single i 1)) = lam k • D.p k) ∧
      ∀ k l, u (D.x k) - u (D.x l) ≤ lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  choose lam h0 hg using fun k => claim_3_1_first_order h (hx k) (hd k)
  have hsup : ∀ l, ∀ y ∈ X, u y ≤ u (D.x l) + lam l * (D.p l ⬝ᵥ (y - D.x l)) := by
    intro l y hy
    have h1 : lam l • D.p l ∈ superdifferential X u (D.x l) := by
      rw [claim_1_4_superdifferential_differentiable hu (hx l) (hd l), ← hg l]
      exact Set.mem_singleton _
    have := h1 y hy
    rwa [smul_dotProduct, smul_eq_mul] at this
  refine ⟨lam, fun k => (h0 k).lt_of_ne fun hc => ?_, hg, fun k l => ?_⟩
  · obtain ⟨y, hy, hlt⟩ := hs k
    have := hsup k y hy
    rw [← hc, zero_mul, add_zero] at this
    exact this.not_gt hlt
  · linarith [hsup l _ (D.mem k)]

/-- An instance of the hypotheses of `claim_3_1_first_order_afriat`: the utility `x₁ + x₂` and the
bundle `(1, 1)` bought at prices `(1, 1)`. -/
theorem claim_3_1_first_order_instance :
    ∃ (D : Dataset (Fin 1) {x : Fin 2 → ℝ | 0 ≤ x}) (u : (Fin 2 → ℝ) → ℝ),
      ConcaveOn ℝ {x : Fin 2 → ℝ | 0 ≤ x} u ∧ D.UtilityRationalizes u ∧
      (∀ k, D.x k ∈ interior {x : Fin 2 → ℝ | 0 ≤ x}) ∧
      (∀ k, DifferentiableAt ℝ u (D.x k)) ∧
      ∀ k, ∃ y ∈ {x : Fin 2 → ℝ | 0 ≤ x}, u (D.x k) < u y := by
  refine ⟨⟨fun _ => 1, fun _ => 1, fun _ => (zero_le_one : (0 : Fin 2 → ℝ) ≤ 1),
    fun _ _ => one_pos⟩,
    fun x => x 0 + x 1, ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro k y _ h
    have h' : y 0 + y 1 ≤ 2 := by simpa [dotProduct, Fin.sum_univ_two] using h
    simp only [Pi.one_apply]
    linarith
  · intro k
    refine mem_interior.2 ⟨⋂ i, {x : Fin 2 → ℝ | 0 < x i}, fun x hx i => ?_,
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i),
      Set.mem_iInter.2 fun i => (one_pos : (0 : ℝ) < 1)⟩
    exact (Set.mem_iInter.1 hx i).le
  · intro k
    fun_prop
  · exact fun k => ⟨2, (zero_le_two : (0 : Fin 2 → ℝ) ≤ 2), by norm_num⟩

/-! ### Cyclic monotonicity -/

/-- The correspondence `ρ(y) = ⋃_{k : y = x k} {lam k * p k}`, p. 41. -/
def multiplierCorr {κ ι : Type*} (x p : κ → ι → ℝ) (lam : κ → ℝ) (y : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ k, y = x k ∧ z = lam k • p k}

omit [Fintype κ] [Nonempty κ] in
/-- Stringing together Afriat inequalities along a sequence `k 0, …, k L`, `k L = k 0`, p. 41. -/
theorem claim_3_1_string_inequalities (D : Dataset κ X)
    (h : ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) (L : ℕ) (k : ℕ → κ)
    (hk : k L = k 0) : 0 ≤ ∑ i ∈ Finset.range L,
      lam (k i) * (D.p (k i) ⬝ᵥ (D.x (k (i + 1)) - D.x (k i))) := by
  calc (0 : ℝ) = ∑ i ∈ Finset.range L, (U (k (i + 1)) - U (k i)) := by
        rw [Finset.sum_range_sub fun i => U (k i), hk, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [h (k (i + 1)) (k i)]

omit [Fintype κ] in
/-- **The interpretation on p. 41**: for given `lam > 0`, the correspondence `ρ` is cyclically
monotone iff `lam` can be completed by numbers `U` to a solution of the Afriat inequalities. -/
theorem claim_3_1_cyclicallyMonotone_iff [Finite κ] (D : Dataset κ X) (hlam : ∀ k, 0 < lam k) :
    CyclicallyMonotone X (multiplierCorr D.x D.p lam) ↔
      ∃ U : κ → ℝ, ∀ k l, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) := by
  have := Fintype.ofFinite κ
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  constructor
  · intro h
    have hfin : (⋃ x ∈ X, multiplierCorr D.x D.p lam x).Finite := by
      refine (Set.finite_range fun k => lam k • D.p k).subset fun z hz => ?_
      simp only [Set.mem_iUnion] at hz
      obtain ⟨-, -, k, -, rfl⟩ := hz
      exact ⟨k, rfl⟩
    obtain ⟨u, hu⟩ := ((theorem_1_9_finite_values (ρ := multiplierCorr D.x D.p lam)
      ⟨_, D.mem k₀⟩ (Or.inr ⟨⟨_, Set.mem_biUnion (D.mem k₀) ⟨k₀, rfl, rfl⟩⟩, hfin⟩)).out 1 2
        rfl rfl).1 h
    refine ⟨fun k => u (D.x k), fun k l => ?_⟩
    have := hu _ (D.mem l) _ (D.mem k) _ ⟨l, rfl, rfl⟩
    rw [smul_dotProduct, smul_eq_mul] at this
    simp only
    linarith
  · rintro ⟨U, hU⟩
    have : Nonempty κ := ⟨k₀⟩
    refine cyclicallyMonotone_of_supergradient (u := afriatUtility D U lam) ?_
    rintro _ - y - _ ⟨k, rfl, rfl⟩
    have := (afriatUtility_spec D hlam hU).2.2.2.2.2 k y (Set.mem_univ y)
    linarith

omit [Fintype κ] in
/-- **GARP as an ordinal version of cyclic monotonicity** (Chambers-Echenique, p. 41): a dataset
satisfies GARP iff there are `lam k > 0` for which `ρ` is cyclically monotone. -/
theorem claim_3_1_garp_iff_cyclicallyMonotone [Finite κ] (D : Dataset κ X) :
    D.GARP ↔ ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      CyclicallyMonotone X (multiplierCorr D.x D.p lam) := by
  rw [Dataset.garp_iff_matrixGARP]
  constructor
  · intro h
    obtain ⟨U, lam, h⟩ := (matrixGARP_iff_afriatNumbers _).1 h
    exact ⟨lam, h.mult_pos, (claim_3_1_cyclicallyMonotone_iff D h.mult_pos).2
      ⟨U, fun k l => h.ineq l k⟩⟩
  · rintro ⟨lam, hlam, h⟩
    obtain ⟨U, hU⟩ := (claim_3_1_cyclicallyMonotone_iff D hlam).1 h
    exact matrixGARP_of_reduced hlam fun k l _ => hU l k

omit [Fintype κ] in
/-- The rationalizing utility through Theorem 1.9 and Corollary 1.10, p. 41: if `ρ` is cyclically
monotone and `X` is convex, some concave `u` has the supergradients `lam k * p k` at `x k`, and any
such `u` weakly rationalizes the data. -/
theorem claim_3_1_utility_of_cyclicallyMonotone [Finite κ] (D : Dataset κ X)
    (hconv : Convex ℝ X) (hlam : ∀ k, 0 < lam k)
    (h : CyclicallyMonotone X (multiplierCorr D.x D.p lam)) :
    (∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ X u ∧ ∀ k, IsSupergradient X u (D.x k) (lam k • D.p k)) ∧
      ∀ u : (ι → ℝ) → ℝ, (∀ k, IsSupergradient X u (D.x k) (lam k • D.p k)) →
        D.UtilityRationalizes u := by
  constructor
  · have := Fintype.ofFinite κ
    obtain ⟨U, hU⟩ := (claim_3_1_cyclicallyMonotone_iff D hlam).1 h
    obtain ⟨-, h2, -, -, -, h6⟩ := afriatUtility_spec D hlam hU
    exact ⟨_, h2.subset (Set.subset_univ X) hconv, fun k y _ => h6 k y (Set.mem_univ y)⟩
  · intro u hu k y hy hp
    have h1 := hu k y hy
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sub] at h1
    linarith [mul_nonpos_of_nonneg_of_nonpos (hlam k).le (sub_nonpos.2 hp)]

/-! ### Remark 3.7 -/

omit [Fintype κ] [Nonempty κ] in
/-- The true half of Remark 3.7: if `ρ` is monotone for some `lam > 0`, the data satisfy WARP. -/
theorem remark_3_7_warp (D : Dataset κ X) (hlam : ∀ k, 0 < lam k)
    (h : MonotoneCorrespondence X (multiplierCorr D.x D.p lam)) : D.WARP := by
  intro k l hkl hlk
  have := h _ (D.mem k) _ (D.mem l) _ ⟨k, rfl, rfl⟩ _ ⟨l, rfl, rfl⟩
  simp only [smul_dotProduct, smul_eq_mul, dotProduct_sub] at this
  linarith [mul_nonpos_of_nonneg_of_nonpos (hlam k).le (sub_nonpos.2 hkl),
    mul_neg_of_pos_of_neg (hlam l) (sub_neg.2 hlk)]

/-- The computation behind Remark 3.7: three inequalities that no positive `lam` satisfies. -/
theorem no_monotone_multipliers {X : Set (Fin 3 → ℝ)} {x p : Fin 3 → Fin 3 → ℝ}
    (hx : ∀ k, x k ∈ X)
    (h01 : p 1 ⬝ᵥ (x 0 - x 1) ≤ -(p 0 ⬝ᵥ (x 1 - x 0))) (h01' : p 0 ⬝ᵥ (x 1 - x 0) < 0)
    (h12 : p 2 ⬝ᵥ (x 1 - x 2) < -(p 1 ⬝ᵥ (x 2 - x 1))) (h12' : 0 < p 2 ⬝ᵥ (x 1 - x 2))
    (h20 : p 0 ⬝ᵥ (x 2 - x 0) ≤ -(p 2 ⬝ᵥ (x 0 - x 2))) (h20' : p 2 ⬝ᵥ (x 0 - x 2) < 0) :
    ¬ ∃ lam : Fin 3 → ℝ, (∀ k, 0 < lam k) ∧ MonotoneCorrespondence X (multiplierCorr x p lam) := by
  rintro ⟨lam, hlam, h⟩
  have key : ∀ k l, 0 ≤ lam k * (p k ⬝ᵥ (x l - x k)) + lam l * (p l ⬝ᵥ (x k - x l)) := by
    intro k l
    have := h _ (hx k) _ (hx l) _ ⟨k, rfl, rfl⟩ _ ⟨l, rfl, rfl⟩
    simpa only [smul_dotProduct, smul_eq_mul] using this
  have h1 : lam 0 ≤ lam 1 := by
    refine le_of_mul_le_mul_right ?_ (neg_pos.2 h01')
    linarith [key 0 1, mul_le_mul_of_nonneg_left h01 (hlam 1).le]
  have h2 : lam 1 < lam 2 := by
    refine lt_of_mul_lt_mul_right ?_ h12'.le
    linarith [key 1 2, mul_lt_mul_of_pos_left h12 (hlam 1)]
  have h3 : lam 2 ≤ lam 0 := by
    refine le_of_mul_le_mul_right ?_ (neg_pos.2 h20')
    linarith [key 2 0, mul_le_mul_of_nonneg_left h20 (hlam 0).le]
  linarith

/-- **Remark 3.7, the printed data** (Chambers-Echenique, p. 42): `p¹ = (1,0,0)`, `x¹ = (3,3,3)`,
`p² = (0,1,0)`, `x² = (2,2,5)`, `p³ = (0,0,1)`, `x³ = (4,0,4)`. The inequalities of WARP hold, but
`ρ` is not monotone for any `lam > 0`. -/
theorem remark_3_7 :
    let x : Fin 3 → Fin 3 → ℝ := ![![3, 3, 3], ![2, 2, 5], ![4, 0, 4]]
    let p : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (∀ k l, p k ⬝ᵥ x l ≤ p k ⬝ᵥ x k → ¬ p l ⬝ᵥ x k < p l ⬝ᵥ x l) ∧
      ¬ ∃ lam : Fin 3 → ℝ, (∀ k, 0 < lam k) ∧
        MonotoneCorrespondence {x : Fin 3 → ℝ | 0 ≤ x} (multiplierCorr x p lam) := by
  intro x p
  constructor
  · simp only [x, p, dotProduct, Fin.sum_univ_three]
    simp only [Fin.forall_fin_succ]
    norm_num
  · refine no_monotone_multipliers (by simp [x, Pi.le_def, Fin.forall_fin_succ])
      ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [x, p, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
      norm_num

/-- **Remark 3.7 with strictly positive prices** (Chambers-Echenique, p. 42): the same bundles at
the prices `(10,1,1)`, `(1,10,1)`, `(1,1,10)`. So monotonicity of `ρ` for some `lam > 0` is not
equivalent to WARP. -/
theorem remark_3_7_positive : ∃ D : Dataset (Fin 3) {x : Fin 3 → ℝ | 0 ≤ x}, D.WARP ∧
    ¬ ∃ lam : Fin 3 → ℝ, (∀ k, 0 < lam k) ∧
      MonotoneCorrespondence {x : Fin 3 → ℝ | 0 ≤ x} (multiplierCorr D.x D.p lam) := by
  let D : Dataset (Fin 3) {x : Fin 3 → ℝ | 0 ≤ x} :=
    { x := ![![3, 3, 3], ![2, 2, 5], ![4, 0, 4]]
      p := ![![10, 1, 1], ![1, 10, 1], ![1, 1, 10]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, ?_, no_monotone_multipliers D.mem ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp only [Dataset.WARP, D, dotProduct, Fin.sum_univ_three]
    simp only [Fin.forall_fin_succ]
    norm_num
  all_goals
    simp only [D, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    norm_num

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Afriat's theorem for general budget sets

Chambers and Echenique, *Revealed Preference Theory*, §3.1.3, pp. 46-47: budget sets
`B k = {y ∈ X : g k y ≤ 0}` for monotonic continuous functions `g k` with `g k (x k) = 0`, and the
theorem of Forges and Minelli (Theorem 3.8).

As everywhere in Chapter 3, a function is monotonic when `x ≫ y` implies a larger value at `x`.
The strict comparison `g k y < 0` depends only on the budget set
(`GeneralDataset.claim_3_1_3_strict_iff`).

Departures. The equivalence of (I)-(IV) in Theorem 3.8 holds on every consumption space; convexity
of `X` is used only for the concave case. In the two-good example on p. 46 the budget sets are the
ones in the text, but the observed bundles cannot be the three points themselves
(`claim_3_1_3_three_points`): two of them are moved along the boundaries of their budget sets.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-- A **dataset with general budget sets** (Chambers-Echenique, p. 46): bundles `x k` and
functions `g k` that describe affordability by `g k y ≤ 0`. -/
structure GeneralDataset (κ : Type*) {ι : Type*} (X : Set (ι → ℝ)) where
  /-- the observed bundles -/
  x : κ → ι → ℝ
  /-- the functions describing the budget sets -/
  g : κ → (ι → ℝ) → ℝ
  mem : ∀ k, x k ∈ X
  mono : ∀ k, ∀ y ∈ X, ∀ z ∈ X, StrongLT y z → g k y < g k z
  cont : ∀ k, ContinuousOn (g k) X
  zero : ∀ k, g k (x k) = 0

namespace GeneralDataset

variable {κ ι : Type*} {X : Set (ι → ℝ)} (D : GeneralDataset κ X)

/-- The chosen bundle as an element of the consumption space. -/
def bundle (k : κ) : X := ⟨D.x k, D.mem k⟩

/-- The budget set `B k`, p. 46. -/
def budget (k : κ) : Set X := {y | D.g k y ≤ 0}

/-- `x ≽ᴿ y`, p. 46. -/
def Revealed (x y : X) : Prop := ∃ k, x = D.bundle k ∧ D.g k y ≤ 0

/-- `x ≻ᴿ y`, p. 46. -/
def StrictlyRevealed (x y : X) : Prop := ∃ k, x = D.bundle k ∧ D.g k y < 0

/-- GARP for general budget sets, p. 46. -/
def GARP : Prop := AcyclicPair D.Revealed D.StrictlyRevealed

/-- WARP for general budget sets, p. 46. -/
def WARP : Prop := ∀ x y, D.Revealed x y → ¬ D.StrictlyRevealed y x

/-- The preference `R` weakly rationalizes the data: chosen bundles are best in their budgets. -/
def WeaklyRationalizes (R : X → X → Prop) (D : GeneralDataset κ X) : Prop :=
  ∀ k, ∀ y ∈ D.budget k, R (D.bundle k) y

/-- The utility `u` weakly rationalizes the data. -/
def UtilityRationalizes (u : (ι → ℝ) → ℝ) (D : GeneralDataset κ X) : Prop :=
  ∀ k, ∀ y ∈ D.budget k, u y ≤ u (D.x k)

variable {D}

theorem revealed_isOrderPair : IsOrderPair D.Revealed D.StrictlyRevealed :=
  fun _ _ ⟨k, h, h'⟩ => ⟨k, h, h'.le⟩

/-- GARP depends only on the matrix `g k (x l)`. -/
theorem garp_iff_matrixGARP : D.GARP ↔ MatrixGARP fun k l => D.g k (D.x l) := by
  constructor
  · intro h k l hkl hlk
    exact h (D.bundle k) (D.bundle l) (ReflTransGen.lift D.bundle (fun a b hab => ⟨a, rfl, hab⟩)
      _ _ hkl) ⟨l, rfl, hlk⟩
  · rintro h x y hxy ⟨l, hl, hs⟩
    have key : ∃ k, x = D.bundle k ∧ ReflTransGen (fun k l => D.g k (D.x l) ≤ 0) k l := by
      clear hs
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨l, hl, ReflTransGen.refl⟩
      | head hac _ ih =>
        obtain ⟨k, rfl, hk⟩ := ih
        obtain ⟨m, rfl, hm⟩ := hac
        exact ⟨m, rfl, ReflTransGen.head hm hk⟩
    obtain ⟨k, rfl, hk⟩ := key
    exact h k l hk hs

theorem warp_iff_matrixWARP : D.WARP ↔ MatrixWARP fun k l => D.g k (D.x l) := by
  constructor
  · exact fun h k l hkl hlk => h (D.bundle k) (D.bundle l) ⟨k, rfl, hkl⟩ ⟨l, rfl, hlk⟩
  · rintro h _ _ ⟨k, rfl, hk⟩ ⟨l, rfl, hl⟩
    exact h k l hk hl

theorem GARP.warp (h : D.GARP) : D.WARP :=
  warp_iff_matrixWARP.2 (garp_iff_matrixGARP.1 h).matrixWARP

variable [Fintype ι]

/-- By continuity a bundle with `g k y < 0` has a neighbourhood in `X` with this property. -/
theorem exists_ball (D : GeneralDataset κ X) {k : κ} {y : ι → ℝ} (hy : y ∈ X) (h : D.g k y < 0) :
    ∃ ε > 0, ∀ z ∈ X, dist z y < ε → D.g k z < 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.continuousOn_iff.1 (D.cont k) y hy (-D.g k y) (neg_pos.2 h)
  refine ⟨ε, hε, fun z hz hd => ?_⟩
  have := hb z hz hd
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.2]

omit [Fintype ι] in
/-- The strict comparison depends only on the budget set: `g k y < 0` iff the budget contains a
bundle that has more of every good than `y`. -/
theorem claim_3_1_3_strict_iff [Finite ι] (hX : IsConsumptionSpace X) (k : κ) (y : X) :
    D.g k y < 0 ↔ ∃ z ∈ D.budget k, StrongLT (y : ι → ℝ) z := by
  have := Fintype.ofFinite ι
  constructor
  · intro h
    obtain ⟨ε, hε, hb⟩ := D.exists_ball y.2 h
    obtain ⟨δ, h0, h1, hmem⟩ := hX.add_mem y y.2 ε hε
    refine ⟨⟨_, hmem⟩, (hb _ hmem ?_).le, fun i => lt_add_of_pos_right _ h0⟩
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    simpa [abs_of_pos h0] using h1
  · rintro ⟨z, hz, hyz⟩
    exact (D.mono k y y.2 z z.2 hyz).trans_le hz

/-- (I) ⇒ (II) of Theorem 3.8, on any set of bundles. -/
theorem garp_of_locallyNonsatiated {R : X → X → Prop} (hR : IsPreference R)
    (hl : LocallyNonsatiated R) (h : D.WeaklyRationalizes R) : D.GARP := by
  rw [garp_iff_matrixGARP]
  have ht : TransitiveRel fun k l => R (D.bundle k) (D.bundle l) := fun _ _ _ => hR.trans _ _ _
  refine ht.acyclicPair.of_extends ⟨fun k l hkl => h k (D.bundle l) hkl, fun k l hkl => ?_⟩
  obtain ⟨ε, hε, hb⟩ := D.exists_ball (D.mem l) hkl
  obtain ⟨z, hz, hs⟩ := hl (D.bundle l) ε hε
  exact hR.trans.weak_strict (h k z (hb z z.2 (by rw [dist_comm]; exact hz)).le) hs

omit [Fintype ι] in
/-- The utility `min_k (U k + lam k * g k x)` of p. 47, for any solution of the inequalities (III):
it is continuous and monotonic on `X`, has the value `U k` at `x k`, weakly rationalizes the data,
and is concave when `X` is convex and all `g k` are concave. -/
theorem claim_3_1_3_utility [Fintype κ] [Nonempty κ] (D : GeneralDataset κ X) {U lam : κ → ℝ}
    (hlam : ∀ k, 0 < lam k) (h : ∀ k l, U l ≤ U k + lam k * D.g k (D.x l)) :
    ContinuousOn (minUtility U lam D.g) X ∧
      (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → minUtility U lam D.g y < minUtility U lam D.g z) ∧
      (∀ k, minUtility U lam D.g (D.x k) = U k) ∧ D.UtilityRationalizes (minUtility U lam D.g) ∧
      (Convex ℝ X → (∀ k, ConcaveOn ℝ X (D.g k)) → ConcaveOn ℝ X (minUtility U lam D.g)) := by
  have hval : ∀ k, minUtility U lam D.g (D.x k) = U k := fun k =>
    minUtility_eq (D.zero k) fun l => h l k
  refine ⟨continuousOn_minUtility D.cont, fun y hy z hz hyz =>
    minUtility_lt hlam fun k => D.mono k y hy z hz hyz, hval, fun k y hy => ?_,
    fun hconv hg => concaveOn_minUtility hconv hlam hg⟩
  rw [hval]
  exact minUtility_le_of_affordable (hlam k) hy

end GeneralDataset

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- **Theorem 3.8** (Forges-Minelli; Chambers-Echenique, p. 46). For data `(x k, B k)` with finitely
many, and at least one, observations the following are equivalent:
(I) the data have a locally nonsatiated weak rationalization;
(II) the revealed preference pair is acyclic;
(III) there are strictly positive `U k`, `lam k` with `U l ≤ U k + lam k * g k (x l)`;
(IV) the data have a monotonic and continuous rationalization.
The book assumes in addition that `X` is convex. -/
theorem theorem_3_8 [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X)
    (D : GeneralDataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      AcyclicPair D.Revealed D.StrictlyRevealed,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ k l, U l ≤ U k + lam k * D.g k (D.x l),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧
        (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → u y < u z) ∧ D.UtilityRationalizes u].TFAE := by
  have := Fintype.ofFinite κ
  tfae_have 1 → 2 := fun ⟨_, hR, hl, h⟩ => GeneralDataset.garp_of_locallyNonsatiated hR hl h
  tfae_have 2 → 3 := fun h => by
    obtain ⟨U, lam, h⟩ := (matrixGARP_iff_afriatNumbers _).1
      (GeneralDataset.garp_iff_matrixGARP.1 h)
    exact ⟨U, lam, h.value_pos, h.mult_pos, h.ineq⟩
  tfae_have 3 → 4 := by
    rintro ⟨U, lam, -, hlam, h⟩
    obtain ⟨h1, h2, -, h4, -⟩ := D.claim_3_1_3_utility hlam h
    exact ⟨_, h1, h2, h4⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, hm, h⟩
    have hu := represents_self fun x : X => u x
    have hmp : MonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_monotonic hu).2 fun x y hxy => hm y y.2 x x.2 hxy
    exact ⟨_, hu.isPreference, locallyNonsatiated_of_monotonicPref hX hmp, h⟩
  tfae_finish

/-- **Theorem 3.8, last part** (Chambers-Echenique, p. 46). Let `X` be convex and let all `g k` be
concave. Then the statements of Theorem 3.8 are also equivalent to the existence of a monotonic,
continuous and concave rationalization. -/
theorem theorem_3_8_concave [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X)
    (hconv : Convex ℝ X) (D : GeneralDataset κ X) (hg : ∀ k, ConcaveOn ℝ X (D.g k)) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      AcyclicPair D.Revealed D.StrictlyRevealed,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ k l, U l ≤ U k + lam k * D.g k (D.x l),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧
        (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → u y < u z) ∧ D.UtilityRationalizes u,
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → u y < u z) ∧
        ConcaveOn ℝ X u ∧ D.UtilityRationalizes u].TFAE := by
  have := Fintype.ofFinite κ
  have h := theorem_3_8 hX D
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 3 → 5 := by
    rintro ⟨U, lam, -, hlam, h⟩
    obtain ⟨h1, h2, -, h4, h5⟩ := D.claim_3_1_3_utility hlam h
    exact ⟨_, h1, h2, h5 hconv hg, h4⟩
  tfae_have 5 → 4 := fun ⟨u, h1, h2, _, h4⟩ => ⟨u, h1, h2, h4⟩
  tfae_finish

/-! ### Linear budgets as a special case -/

/-- A consumption dataset as one with general budget sets, `g k x = p k · (x - x k)`, p. 46. -/
def Dataset.toGeneral [Nonempty ι] (D : Dataset κ X) : GeneralDataset κ X where
  x := D.x
  g k y := D.p k ⬝ᵥ (y - D.x k)
  mem := D.mem
  mono k y _ z _ h := by
    rw [dotProduct_sub, dotProduct_sub]
    exact sub_lt_sub_right (D.p_strictMono k (lt_of_strongLT h)) _
  cont k := by
    refine Continuous.continuousOn ?_
    simp only [dotProduct, Pi.sub_apply]
    fun_prop
  zero k := by simp

/-- For linear budgets the notions of this section are the earlier ones, and the functions `g k` are
concave, p. 46. -/
theorem claim_3_1_3_linear [Nonempty ι] (D : Dataset κ X) (hconv : Convex ℝ X) :
    (∀ x y : X, D.toGeneral.Revealed x y ↔ D.Revealed x y) ∧
      (∀ x y : X, D.toGeneral.StrictlyRevealed x y ↔ D.StrictlyRevealed x y) ∧
      (D.toGeneral.GARP ↔ D.GARP) ∧ (D.toGeneral.WARP ↔ D.WARP) ∧
      ∀ k, ConcaveOn ℝ X (D.toGeneral.g k) := by
  refine ⟨fun x y => exists_congr fun k => and_congr Subtype.ext_iff ?_,
    fun x y => exists_congr fun k => and_congr Subtype.ext_iff ?_,
    GeneralDataset.garp_iff_matrixGARP.trans Dataset.garp_iff_matrixGARP.symm,
    GeneralDataset.warp_iff_matrixWARP.trans Dataset.warp_iff_matrixWARP.symm,
    fun k => ⟨hconv, ?_⟩⟩
  · simp only [Dataset.toGeneral, dotProduct_sub, sub_nonpos]
  · simp only [Dataset.toGeneral, dotProduct_sub, sub_neg]
  · intro x _ y _ a b _ _ hab
    simp only [Dataset.toGeneral, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : a * (D.p k ⬝ᵥ D.x k) + b * (D.p k ⬝ᵥ D.x k) = D.p k ⬝ᵥ D.x k := by
      rw [← add_mul, hab, one_mul]
    linarith

/-! ### WARP and GARP differ with two goods -/

/-- The convex and comprehensive hull in `ℝⁿ₊` of two bundles, p. 46: everything below their convex
hull. -/
def pairHull (a b : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z ∧ ∃ w ∈ convexHull ℝ {a, b}, z ≤ w}

theorem mem_pairHull {a b z : Fin 2 → ℝ} : z ∈ pairHull a b ↔ 0 ≤ z ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    z 0 ≤ a 0 + t * (b 0 - a 0) ∧ z 1 ≤ a 1 + t * (b 1 - a 1) := by
  refine and_congr_right fun _ => ?_
  rw [convexHull_pair, segment_eq_image']
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht.1, ht.2, h 0, h 1⟩
  · rintro ⟨t, h0, h1, h2, h3⟩
    refine ⟨_, ⟨t, ⟨h0, h1⟩, rfl⟩, fun i => ?_⟩
    fin_cases i
    · exact h2
    · exact h3

/-- The three hulls of the points `(0,3)`, `(2,2)`, `(3,0)` on p. 46, by inequalities. -/
theorem pairHull_iff (z : Fin 2 → ℝ) :
    (z ∈ pairHull ![0, 3] ![2, 2] ↔ 0 ≤ z ∧ z 0 + 2 * z 1 ≤ 6 ∧ z 0 ≤ 2) ∧
      (z ∈ pairHull ![2, 2] ![3, 0] ↔ 0 ≤ z ∧ z 1 ≤ 2 ∧ 2 * z 0 + z 1 ≤ 6) ∧
      (z ∈ pairHull ![3, 0] ![0, 3] ↔ 0 ≤ z ∧ z 0 + z 1 ≤ 3) := by
  simp only [mem_pairHull, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨and_congr_right fun h => ?_, and_congr_right fun h => ?_, and_congr_right fun h => ?_⟩
  all_goals
    have h0 : 0 ≤ z 0 := h 0
    have h1 : 0 ≤ z 1 := h 1
    constructor
  · rintro ⟨t, h2, h3, h4, h5⟩
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    exact ⟨z 0 / 2, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨t, h2, h3, h4, h5⟩
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    exact ⟨1 - z 1 / 2, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨t, h2, h3, h4, h5⟩
    linarith
  · intro h2
    exact ⟨1 - z 0 / 3, by linarith, by linarith, by linarith, by linarith⟩

/-- "For any pair of these, the hull of that pair does not include the third", p. 46. -/
theorem claim_3_1_3_third_point :
    ![3, 0] ∉ pairHull ![0, 3] ![2, 2] ∧ ![0, 3] ∉ pairHull ![2, 2] ![3, 0] ∧
      ![2, 2] ∉ pairHull ![3, 0] ![0, 3] := by
  rw [(pairHull_iff _).1, (pairHull_iff _).2.1, (pairHull_iff _).2.2]
  norm_num

/-- Data with two goods whose budget sets are the three hulls: the bundles are `(0, 3)`,
`(3/2, 2)` and `(5/2, 1/2)`. -/
noncomputable def hullData : GeneralDataset (Fin 3) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![0, 3], ![3 / 2, 2], ![5 / 2, 1 / 2]]
  g := ![fun z => max (z 0 + 2 * z 1 - 6) (z 0 - 2), fun z => max (z 1 - 2) (2 * z 0 + z 1 - 6),
    fun z => z 0 + z 1 - 3]
  mem := by
    simp only [Fin.forall_fin_succ, Set.mem_ofPred_eq, Pi.le_def]
    norm_num
  mono k y _ z _ h := by
    have h0 := h 0
    have h1 := h 1
    fin_cases k
    · exact max_lt_max (by linarith) (by linarith)
    · exact max_lt_max (by linarith) (by linarith)
    · exact sub_lt_sub_right (add_lt_add h0 h1) 3
  cont k := by
    refine Continuous.continuousOn ?_
    fin_cases k
    · exact ((((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).sub
        continuous_const).max ((continuous_apply 0).sub continuous_const))
    · exact (((continuous_apply 1).sub continuous_const).max
        (((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)).sub
          continuous_const))
    · exact ((continuous_apply 0).add (continuous_apply 1)).sub continuous_const
  zero := by
    simp only [Fin.forall_fin_succ]
    norm_num

/-- **WARP and GARP differ for `n = 2` with general budget sets** (Chambers-Echenique, p. 46). The
budget sets of `hullData` are the convex and comprehensive hulls of the pairs from `(0,3)`,
`(2,2)`, `(3,0)`; the data satisfy WARP and violate GARP. -/
theorem claim_3_1_3_warp_not_garp :
    (Subtype.val '' hullData.budget 0 = pairHull ![0, 3] ![2, 2] ∧
      Subtype.val '' hullData.budget 1 = pairHull ![2, 2] ![3, 0] ∧
      Subtype.val '' hullData.budget 2 = pairHull ![3, 0] ![0, 3]) ∧
    hullData.WARP ∧ ¬ hullData.GARP := by
  have himg : ∀ k, Subtype.val '' hullData.budget k = {z | 0 ≤ z ∧ hullData.g k z ≤ 0} := by
    intro k
    ext z
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩
  have h01 : hullData.g 0 (hullData.x 1) < 0 := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h12 : hullData.g 1 (hullData.x 2) < 0 := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h20 : hullData.g 2 (hullData.x 0) ≤ 0 := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h10 : 0 < hullData.g 1 (hullData.x 0) := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h21 : 0 < hullData.g 2 (hullData.x 1) := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h02 : 0 < hullData.g 0 (hullData.x 2) := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [himg]
    ext z
    rw [(pairHull_iff z).1]
    refine and_congr_right fun _ => ?_
    simp only [hullData, Matrix.cons_val_zero, max_le_iff, sub_nonpos]
  · rw [himg]
    ext z
    rw [(pairHull_iff z).2.1]
    refine and_congr_right fun _ => ?_
    simp only [hullData, Matrix.cons_val_one, Matrix.cons_val_zero, max_le_iff, sub_nonpos]
  · rw [himg]
    ext z
    rw [(pairHull_iff z).2.2]
    refine and_congr_right fun _ => ?_
    simp only [hullData, Matrix.cons_val, sub_nonpos]
  · rw [GeneralDataset.warp_iff_matrixWARP]
    intro k l hkl hlk
    have hd : ∀ i, hullData.g i (hullData.x i) = 0 := hullData.zero
    fin_cases k <;> fin_cases l
    · exact hlk.ne (hd 0)
    · exact hlk.not_gt h10
    · exact hkl.not_gt h02
    · exact hkl.not_gt h10
    · exact hlk.ne (hd 1)
    · exact hlk.not_gt h21
    · exact hlk.not_gt h02
    · exact hkl.not_gt h21
    · exact hlk.ne (hd 2)
  · rw [GeneralDataset.garp_iff_matrixGARP]
    refine fun h => h 1 0 ?_ h01
    exact ReflTransGen.head (b := 2) h12.le (ReflTransGen.single h20)

/-- With the three points of p. 46 themselves as observed bundles, and the hulls of the pairs as
budget sets, GARP always holds: no budget contains a bundle with more of both goods than one of the
three points, so there is no strict comparison. -/
theorem claim_3_1_3_three_points {κ : Type*} (D : GeneralDataset κ {x : Fin 2 → ℝ | 0 ≤ x})
    (hx : ∀ k, D.x k = ![0, 3] ∨ D.x k = ![2, 2] ∨ D.x k = ![3, 0])
    (hB : ∀ k, Subtype.val '' D.budget k = pairHull ![0, 3] ![2, 2] ∨
      Subtype.val '' D.budget k = pairHull ![2, 2] ![3, 0] ∨
      Subtype.val '' D.budget k = pairHull ![3, 0] ![0, 3]) : D.GARP := by
  rw [GeneralDataset.garp_iff_matrixGARP]
  intro k l _ hlk
  obtain ⟨z, hz, hlt⟩ := (GeneralDataset.claim_3_1_3_strict_iff (isConsumptionSpace_nonneg _) l
    (D.bundle k)).1 hlk
  have hz' : (z : Fin 2 → ℝ) ∈ Subtype.val '' D.budget l := ⟨z, hz, rfl⟩
  have h0 : D.x k 0 < (z : Fin 2 → ℝ) 0 := hlt 0
  have h1 : D.x k 1 < (z : Fin 2 → ℝ) 1 := hlt 1
  have hz0 : 0 ≤ (z : Fin 2 → ℝ) 0 := z.2 0
  have hz1 : 0 ≤ (z : Fin 2 → ℝ) 1 := z.2 1
  obtain ⟨p1, p2, p3⟩ := pairHull_iff (z : Fin 2 → ℝ)
  rcases hB l with h | h | h <;> rw [h] at hz' <;>
    [rw [p1] at hz'; rw [p2] at hz'; rw [p3] at hz'] <;>
    obtain ⟨-, hz'⟩ := hz' <;>
    rcases hx k with h | h | h <;> rw [h] at h0 h1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  · linarith [hz'.1]
  · linarith [hz'.2]
  · linarith [hz'.2]
  · linarith [hz'.1]
  · linarith [hz'.1]
  · linarith [hz'.2]
  · linarith
  · linarith
  · linarith

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strong rationalization and the strong axiom

Chambers and Echenique, *Revealed Preference Theory*, §3.2, pp. 47-48: strong rationalization, the
strong revealed preference pair, SARP, Theorem 3.9, Remark 3.10 and Lemma 3.11, and the remarks on
single-valued demand.

Theorem 3.9 and Remark 3.10 hold for any set `X` of bundles and any family of observations, finite
or not. The proof of Lemma 3.11, which the book omits, is `strong_dominance_acyclic`: it is stated
for any order pair that is stable under lowering the second bundle, so that it also covers the pair
of GARP.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)

namespace Dataset

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The second member `≻ˢ` of the strong revealed preference pair (Chambers-Echenique, p. 48). The
first member `≽ˢ` is the same relation as `≽ᴿ`, that is `Revealed`. -/
def StrongStrict (D : Dataset κ X) (x y : ι → ℝ) : Prop := D.Revealed x y ∧ x ≠ y

/-- The **strong axiom of revealed preference** (p. 48). -/
def SARP (D : Dataset κ X) : Prop := AcyclicPair D.Revealed D.StrongStrict

/-- `R` **strongly rationalizes** the dataset (p. 47): the observed bundle is strictly better than
every other affordable bundle. -/
def StronglyRationalizes (R : X → X → Prop) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y : X, D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k → (y : ι → ℝ) ≠ D.x k →
    StrictPart R ⟨D.x k, D.mem k⟩ y

/-- The dataset is **strongly rationalizable** (p. 47). -/
def StronglyRationalizable (D : Dataset κ X) : Prop :=
  ∃ R : X → X → Prop, IsPreference R ∧ StronglyRationalizes R D

/-- The utility `u` **strongly rationalizes** the dataset. -/
def UtilityStronglyRationalizes (u : (ι → ℝ) → ℝ) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y ∈ X, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k)

end Dataset

/-! ### Prices and dominance -/

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

theorem strong_dot_le {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x ≤ y) : p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i).le

theorem strong_dot_lt {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x < y) : p ⬝ᵥ x < p ⬝ᵥ y := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hp j).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hp i)⟩

theorem Dataset.strong_isOrderPair (D : Dataset κ X) : IsOrderPair D.Revealed D.StrongStrict :=
  fun _ _ h => h.1

theorem Dataset.garp_isOrderPair (D : Dataset κ X) :
    IsOrderPair D.Revealed D.StrictlyRevealed :=
  fun _ _ ⟨k, hk, h⟩ => ⟨k, hk, h.le⟩

theorem Dataset.revealed_of_le (D : Dataset κ X) {x y z : ι → ℝ} (h : D.Revealed x y)
    (hz : z ≤ y) : D.Revealed x z :=
  let ⟨k, hk, hy⟩ := h
  ⟨k, hk, (strong_dot_le (D.price_pos k) hz).trans hy⟩

theorem Dataset.strictlyRevealed_of_lt (D : Dataset κ X) {x y z : ι → ℝ} (h : D.Revealed x y)
    (hz : z < y) : D.StrictlyRevealed x z :=
  let ⟨k, hk, hy⟩ := h
  ⟨k, hk, (strong_dot_lt (D.price_pos k) hz).trans_le hy⟩

/-- Strict revealed preference is part of the strong strict relation: the strong pair extends the
revealed preference pair, so SARP implies GARP. -/
theorem Dataset.strongStrict_of_strictlyRevealed (D : Dataset κ X) {x y : ι → ℝ}
    (h : D.StrictlyRevealed x y) : D.StrongStrict x y := by
  obtain ⟨k, rfl, h⟩ := h
  exact ⟨⟨k, rfl, h.le⟩, fun he => (he ▸ h).false⟩

/-- SARP implies GARP. -/
theorem Dataset.SARP.garp {D : Dataset κ X} (h : D.SARP) : D.GARP :=
  h.of_extends ⟨fun _ _ => id, fun _ _ => D.strongStrict_of_strictlyRevealed⟩

/-! ### Lemma 3.11 -/

/-- The argument behind Lemma 3.11. Let `⟨S, P⟩` be acyclic, let `S` be stable under lowering the
second alternative, and let lowering it strictly in `S`, or weakly in `P`, give `P`. Then adding the
order of the space keeps the pair acyclic. -/
theorem strong_dominance_acyclic {A : Type*} [Preorder A] {S P : A → A → Prop}
    (h : AcyclicPair S P) (h1 : ∀ x y z, S x y → z ≤ y → S x z)
    (h2 : ∀ x y z, S x y → z < y → P x z) (h3 : ∀ x y z, P x y → z ≤ y → P x z) :
    AcyclicPair (fun x y => S x y ∨ y ≤ x) (fun x y => P x y ∨ y < x) := by
  have key : ∀ x y, ReflTransGen (fun x y => S x y ∨ y ≤ x) x y →
      y ≤ x ∨ ∃ a b, a ≤ x ∧ ReflTransGen S a b ∧ S b y := by
    intro x y hxy
    induction hxy with
    | refl => exact Or.inl le_rfl
    | @tail y c _ hyc ih =>
      rcases hyc with hyc | hyc
      · rcases ih with ih | ⟨a, b, ha, hab, hby⟩
        · exact Or.inr ⟨y, y, ih, ReflTransGen.refl, hyc⟩
        · exact Or.inr ⟨a, y, ha, hab.tail hby, hyc⟩
      · rcases ih with ih | ⟨a, b, ha, hab, hby⟩
        · exact Or.inl (hyc.trans ih)
        · exact Or.inr ⟨a, b, ha, hab, h1 b y c hby hyc⟩
  intro x y hxy hyx
  rcases key x y hxy with hle | ⟨a, b, ha, hab, hby⟩
  · rcases hyx with hyx | hyx
    · exact h y y ReflTransGen.refl (h3 y x y hyx hle)
    · exact (hyx.trans_le hle).false
  · rcases hyx with hyx | hyx
    · exact h a y (hab.tail hby) (h3 y x a hyx ha)
    · exact h a b hab (h2 b y a hby (ha.trans_lt hyx))

/-- **Lemma 3.11** (Chambers-Echenique, p. 48): if the strong revealed preference pair is acyclic,
so is the pair `⟨≽ˢ ∪ ≥, ≻ˢ ∪ >⟩`. -/
theorem lemma_3_11 (D : Dataset κ X) (h : D.SARP) :
    AcyclicPair (fun x y => D.Revealed x y ∨ y ≤ x) (fun x y => D.StrongStrict x y ∨ y < x) := by
  refine strong_dominance_acyclic h (fun x y z hxy hz => D.revealed_of_le hxy hz)
    (fun x y z hxy hz => D.strongStrict_of_strictlyRevealed (D.strictlyRevealed_of_lt hxy hz))
    fun x y z hxy hz => ⟨D.revealed_of_le hxy.1 hz, fun he => ?_⟩
  obtain ⟨⟨k, rfl, hk⟩, hne⟩ := hxy
  subst he
  exact ((strong_dot_lt (D.price_pos k) (lt_of_le_of_ne hz hne)).trans_le hk).false

/-- The same for the pair of GARP. -/
theorem garp_dominance_acyclic (D : Dataset κ X) (h : D.GARP) :
    AcyclicPair (fun x y => D.Revealed x y ∨ y ≤ x)
      (fun x y => D.StrictlyRevealed x y ∨ y < x) :=
  strong_dominance_acyclic h (fun _ _ _ hxy hz => D.revealed_of_le hxy hz)
    (fun _ _ _ hxy hz => D.strictlyRevealed_of_lt hxy hz)
    fun _ _ _ ⟨k, hk, hy⟩ hz => ⟨k, hk, (strong_dot_le (D.price_pos k) hz).trans_lt hy⟩

omit [Fintype ι] in
/-- From an acyclic pair that contains dominance to a strictly monotonic preference on `X`. -/
theorem strong_exists_preference {S P : (ι → ℝ) → (ι → ℝ) → Prop} (hSP : IsOrderPair S P)
    (h : AcyclicPair (fun x y => S x y ∨ y ≤ x) (fun x y => P x y ∨ y < x))
    (X : Set (ι → ℝ)) :
    ∃ B : X → X → Prop, IsPreference B ∧ StrictlyMonotonicPref B ∧
      (∀ x y : X, S x y → B x y) ∧ ∀ x y : X, P x y → StrictPart B x y := by
  have hop : IsOrderPair (fun x y : X => S x y ∨ (y : ι → ℝ) ≤ x)
      (fun x y : X => P x y ∨ (y : ι → ℝ) < x) :=
    fun x y hxy => hxy.imp (hSP _ _) le_of_lt
  have hac : AcyclicPair (fun x y : X => S x y ∨ (y : ι → ℝ) ≤ x)
      (fun x y : X => P x y ∨ (y : ι → ℝ) < x) :=
    fun x y hxy => h x y (ReflTransGen.lift Subtype.val (fun _ _ => id) _ _ hxy)
  obtain ⟨B, hB, h1, h2⟩ := (theorem_1_5 hop).2 hac
  exact ⟨B, hB, fun x y hxy => h2 x y (Or.inr hxy), fun x y hxy => h1 x y (Or.inl hxy),
    fun x y hxy => h2 x y (Or.inl hxy)⟩

/-- On a consumption space with at least one good, strictly monotonic preferences are locally
nonsatiated. -/
theorem strong_locallyNonsatiated [Nonempty ι] (hX : IsConsumptionSpace X) {R : X → X → Prop}
    (hR : StrictlyMonotonicPref R) : LocallyNonsatiated R := by
  intro x ε hε
  obtain ⟨δ, h0, h1, h2⟩ := hX.add_mem x x.2 ε hε
  refine ⟨⟨_, h2⟩, (dist_pi_lt_iff hε).2 fun i => ?_, hR _ _ ?_⟩
  · simpa [Real.dist_eq, abs_of_pos h0] using h1
  · exact lt_of_strongLT fun i => by simpa using h0

/-! ### Theorem 3.9 and Remark 3.10 -/

/-- A strong rationalization is a weak one. -/
theorem Dataset.StronglyRationalizes.weakly {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (h : D.StronglyRationalizes R) : D.WeaklyRationalizes R := by
  intro k y hy
  by_cases hne : (y : ι → ℝ) = D.x k
  · obtain rfl : y = ⟨D.x k, D.mem k⟩ := Subtype.ext hne
    exact hR.refl _
  · exact (h k y hy hne).1

/-- Chains of revealed preference comparisons that end in `X` are respected by every weak
rationalization. -/
theorem strong_chain {D : Dataset κ X} {R : X → X → Prop} (hR : IsPreference R)
    (h : D.WeaklyRationalizes R) {x y : ι → ℝ} (hxy : ReflTransGen D.Revealed x y) (hy : y ∈ X) :
    ∃ hx : x ∈ X, R ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy using ReflTransGen.head_induction_on with
  | refl => exact ⟨hy, hR.refl _⟩
  | head hab _ ih =>
    obtain ⟨hb, hby⟩ := ih
    obtain ⟨k, rfl, hk⟩ := hab
    exact ⟨D.mem k, hR.trans _ _ _ (h k ⟨_, hb⟩ hk) hby⟩

/-- Necessity in Theorem 3.9. -/
theorem Dataset.StronglyRationalizes.sarp {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (h : D.StronglyRationalizes R) : D.SARP := by
  rintro x y hxy ⟨⟨k, rfl, hk⟩, hne⟩
  obtain ⟨hx, hxk⟩ := strong_chain hR (h.weakly hR) hxy (D.mem k)
  exact (h k ⟨x, hx⟩ hk hne.symm).2 hxk

/-- **Remark 3.10** (Chambers-Echenique, p. 48): the dataset satisfies SARP iff it has a strictly
monotonic strong rationalization. -/
theorem remark_3_10 (D : Dataset κ X) :
    (∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.StronglyRationalizes R) ↔
      D.SARP := by
  constructor
  · rintro ⟨R, hR, -, h⟩
    exact h.sarp hR
  · intro h
    obtain ⟨B, hB, hm, -, hs⟩ := strong_exists_preference D.strong_isOrderPair (lemma_3_11 D h) X
    exact ⟨B, hB, hm, fun k y hy hne => hs _ _ ⟨⟨k, rfl, hy⟩, fun he => hne he.symm⟩⟩

/-- **Theorem 3.9** (Chambers-Echenique, p. 48): a dataset is strongly rationalizable iff it
satisfies SARP. -/
theorem theorem_3_9 (D : Dataset κ X) : D.StronglyRationalizable ↔ D.SARP :=
  ⟨fun ⟨_, hR, h⟩ => h.sarp hR, fun h =>
    let ⟨R, hR, _, hs⟩ := (remark_3_10 D).2 h
    ⟨R, hR, hs⟩⟩

/-! ### Single-valued demand -/

/-- Strong rationalization means that the observed bundle is the whole demand set at the observed
prices and income: strong rationalization extends the data to a demand function, p. 47. -/
theorem claim_3_2_demand_singleton (D : Dataset κ X) {R : X → X → Prop} (hR : IsPreference R) :
    D.StronglyRationalizes R ↔ ∀ k, {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k ∧
      ∀ z : X, StrictPart R z y → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ (z : ι → ℝ)} =
        {⟨D.x k, D.mem k⟩} := by
  constructor
  · intro h k
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨le_rfl, fun z hz => ?_⟩, fun y hy => ?_⟩
    · by_contra hle
      have hne : (z : ι → ℝ) ≠ D.x k := by
        intro he
        obtain rfl : z = ⟨D.x k, D.mem k⟩ := Subtype.ext he
        exact hz.2 hz.1
      exact hz.2 (h k z (not_lt.1 hle) hne).1
    · by_contra hne
      exact (hy.2 _ (h k y hy.1 fun he => hne (Subtype.ext he))).false
  · intro h k y hy hne
    have hk : (⟨D.x k, D.mem k⟩ : X) ∈ {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k ∧
        ∀ z : X, StrictPart R z y → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ (z : ι → ℝ)} := by
      rw [h k]
      rfl
    have hge : R ⟨D.x k, D.mem k⟩ y := by
      by_contra hn
      exact absurd hy (not_le.2 (hk.2 y (hR.complete.strictPart_iff.2 hn)))
    refine ⟨hge, fun hyk => hne ?_⟩
    have hmem : y ∈ {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k ∧
        ∀ z : X, StrictPart R z y → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ (z : ι → ℝ)} :=
      ⟨hy, fun z hz => hk.2 z (hR.trans.strict_weak hz hyk)⟩
    rw [h k] at hmem
    exact congrArg Subtype.val hmem

/-- The choice function of a dataset (pp. 36, 47): the budgets are the observed budget sets, and
the bundles bought at a budget are chosen from it. -/
def strongChoice (D : Dataset κ X) : CE.AbstractChoice.ChoiceFunction X where
  budgets := {B | ∃ k, B = {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k}}
  choice B := {x | ∃ k, B = {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k} ∧
    (x : ι → ℝ) = D.x k}
  budget_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨D.x k, D.mem k⟩, le_refl (D.p k ⬝ᵥ D.x k)⟩
  choice_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨D.x k, D.mem k⟩, k, rfl, rfl⟩
  choice_subset := by
    rintro _ - x ⟨k, rfl, hx⟩
    exact (congrArg (D.p k ⬝ᵥ ·) hx).le

/-- When the choice is single-valued, strong rationalization is the notion of Section 2.1,
p. 47. -/
theorem claim_3_2_consistent_with_2_1 (D : Dataset κ X) {R : X → X → Prop} (hR : IsPreference R)
    (hs : (strongChoice D).SingleValued) :
    D.StronglyRationalizes R ↔
      CE.AbstractChoice.ChoiceFunction.StronglyRationalizes R (strongChoice D) := by
  constructor
  · rintro h _ ⟨k, rfl⟩
    ext z
    constructor
    · rintro ⟨j, hB, hz⟩
      obtain rfl : z = ⟨D.x j, D.mem j⟩ := Subtype.ext hz
      rw [hB]
      exact ⟨le_refl (D.p j ⬝ᵥ D.x j), fun y hy => h.weakly hR j y hy⟩
    · rintro ⟨hz, hbest⟩
      refine ⟨k, rfl, ?_⟩
      by_contra hne
      exact (h k z hz hne).2 (hbest ⟨D.x k, D.mem k⟩ (le_refl (D.p k ⬝ᵥ D.x k)))
  · intro h k y hy hne
    have hB := h _ ⟨k, rfl⟩
    have hk : (⟨D.x k, D.mem k⟩ : X) ∈ (strongChoice D).choice
        {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k} := ⟨k, rfl, rfl⟩
    have hk' := hk
    rw [hB] at hk'
    refine ⟨hk'.2 y hy, fun hyk => hne ?_⟩
    have hmem : y ∈ (strongChoice D).choice
        {y : X | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k} := by
      rw [hB]
      exact ⟨hy, fun z hz => hR.trans _ _ _ hyk (hk'.2 z hz)⟩
    obtain ⟨w, hw⟩ := hs _ ⟨k, rfl⟩
    rw [hw] at hk hmem
    exact congrArg Subtype.val (hmem.trans hk.symm)

/-- The dataset with two different bundles bought at the same prices and income, p. 47: a strictly
monotonic preference that is indifferent between the two weakly rationalizes it, but it is not
strongly rationalizable. -/
theorem claim_3_2_weak_not_strong (D : Dataset Bool X) (hp : D.p true = D.p false)
    (hx : D.x true ≠ D.x false) (hm : D.p true ⬝ᵥ D.x true = D.p false ⬝ᵥ D.x false) :
    (∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R ∧
      IndiffPart R ⟨D.x true, D.mem true⟩ ⟨D.x false, D.mem false⟩) ∧
    ¬ D.StronglyRationalizable := by
  constructor
  · have hu := represents_self (fun y : X => D.p true ⬝ᵥ (y : ι → ℝ))
    refine ⟨_, hu.isPreference, fun x y hxy => hu.strict_iff.2
      (strong_dot_lt (D.price_pos true) hxy), fun k y hy => ?_, hu.indiff_iff.2 ?_⟩
    · cases k
      · rwa [← hp] at hy
      · exact hy
    · change D.p true ⬝ᵥ D.x true = D.p true ⬝ᵥ D.x false
      rw [hm, hp]
  · rintro ⟨R, -, h⟩
    refine (h true ⟨D.x false, D.mem false⟩ ?_ hx.symm).2
      (h false ⟨D.x true, D.mem true⟩ ?_ hx).1
    · exact (hm.trans (by rw [hp])).ge
    · change D.p false ⬝ᵥ D.x true ≤ _
      rw [← hp, hm, hp]

/-- A strictly quasiconcave utility has at most one maximiser on a budget, p. 48. -/
theorem claim_3_2_strictQuasiconcave_single {u : (ι → ℝ) → ℝ} (hu : StrictQuasiconcaveOn X u)
    {p : ι → ℝ} {m : ℝ} {x y : ι → ℝ} (hx : x ∈ X) (hy : y ∈ X) (hpx : p ⬝ᵥ x ≤ m)
    (hpy : p ⬝ᵥ y ≤ m) (hxm : ∀ z ∈ X, p ⬝ᵥ z ≤ m → u z ≤ u x)
    (hym : ∀ z ∈ X, p ⬝ᵥ z ≤ m → u z ≤ u y) : x = y := by
  by_contra hne
  have h := hu.2 x hx y hy hne (1 / 2) (by norm_num) (by norm_num)
  have hz : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y ∈ X :=
    hu.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hpz : p ⬝ᵥ ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y) ≤ m := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  exact absurd h (not_lt.2 (le_min (hxm _ hz hpz) (hym _ hz hpz)))

/-- Under a strictly quasiconcave utility, weak and strong rationalization are the same, p. 48. -/
theorem claim_3_2_strictQuasiconcave_strong (D : Dataset κ X) {u : (ι → ℝ) → ℝ}
    (hu : StrictQuasiconcaveOn X u) :
    D.UtilityRationalizes u ↔ D.UtilityStronglyRationalizes u := by
  constructor
  · intro h k y hy hle hne
    refine lt_of_le_of_ne (h k y hy hle) fun he => hne ?_
    exact claim_3_2_strictQuasiconcave_single hu hy (D.mem k) hle le_rfl
      (fun z hz hzm => he ▸ h k z hz hzm) (h k)
  · intro h k y hy hle
    rcases eq_or_ne y (D.x k) with rfl | hne
    · exact le_rfl
    · exact (h k y hy hle hne).le

omit [Fintype ι] in
/-- A strictly concave function is strictly quasiconcave, p. 48. -/
theorem strong_strictQuasiconcaveOn {u : (ι → ℝ) → ℝ} (hu : StrictConcaveOn ℝ X u) :
    StrictQuasiconcaveOn X u := by
  refine ⟨hu.1, fun y hy z hz hyz t h0 h1 => ?_⟩
  have h := hu.2 hy hz hyz h0 (sub_pos.2 h1) (by ring)
  refine lt_of_le_of_lt ?_ h
  rw [smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (u y) (u z)) h0.le,
    mul_le_mul_of_nonneg_left (min_le_right (u y) (u z)) (sub_pos.2 h1).le]

/-- A utility that strongly rationalizes the data gives a strong rationalization. -/
theorem Dataset.UtilityStronglyRationalizes.preference {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : D.UtilityStronglyRationalizes u) :
    D.StronglyRationalizes (fun x y : X => u y ≤ u x) := fun k y hy hne =>
  (represents_self (fun y : X => u y)).strict_iff.2 (h k y y.2 hy hne)

/-- A utility strongly rationalizes only data that satisfy SARP. -/
theorem Dataset.UtilityStronglyRationalizes.sarp {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : D.UtilityStronglyRationalizes u) : D.SARP :=
  h.preference.sarp (represents_self (fun y : X => u y)).isPreference

/-- The nonnegative orthant `ℝⁿ₊` is a consumption space. -/
theorem strong_orthant (ι : Type*) : IsConsumptionSpace (Set.Ici (0 : ι → ℝ)) :=
  ⟨fun _ hx => hx, fun _ hx ε hε => ⟨ε / 2, half_pos hε, half_lt_self hε,
    Set.mem_Ici.2 (add_nonneg hx fun _ => (half_pos hε).le)⟩⟩

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strictly concave strong rationalization

Chambers and Echenique, *Revealed Preference Theory*, Theorem 3.12, pp. 48-50.

The strict inequalities of statement (III) are first solved for an arbitrary finite matrix
(`strong_matrix_iff`). Instead of the theorem of the alternative of the book, the solution is
written down from a ranking `r` of the observations: `U = 2 - ε ^ r`, `λ = c ε ^ r` with `c` large
and `ε` small.

The perturbation is `strongPert v = ∑ (√(1 + vᵢ²) - 1)`, which is infinitely differentiable. The
book's example `∑ (|vᵢ| - ln (|vᵢ| + 1))` in the footnote on p. 49 is checked in
`claim_3_2_footnote_5`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)
open Filter Topology

/-! ### Strict inequalities for a matrix -/

/-- The solution of the strict inequalities, given a ranking `r`: `r k < r l` whenever `a l k ≤ 0`
and `l`, `k` are not in the relation `E` (which stands for equal bundles). -/
theorem strong_matrix_numbers {κ : Type*} [Finite κ] (a : κ → κ → ℝ) (E : κ → κ → Prop)
    (r : κ → ℕ) (hE : ∀ l k, E l k → a l k = 0 ∧ r k = r l)
    (hr : ∀ l k, ¬ E l k → a l k ≤ 0 → r k < r l) :
    ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      (∀ k l, r k = r l → U k = U l ∧ lam k = lam l) ∧
      ∀ l k, U k ≤ U l + lam l * a l k ∧ (¬ E l k → U k < U l + lam l * a l k) := by
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (∀ l k, 0 < a l k → m < a l k) ∧ 0 < m := by
    have h : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ l k, 0 < a l k → m < a l k := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      by_cases h : 0 < a l k
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with m hm _ using hm
      · exact Eventually.of_forall fun _ h' => absurd h' h
    exact (h.and self_mem_nhdsWithin).exists
  obtain ⟨M, hM, hM0⟩ : ∃ M : ℝ, (∀ l k, -M < a l k) ∧ 0 < M := by
    have h : ∀ᶠ M in atTop, ∀ l k, -M < a l k := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      filter_upwards [eventually_gt_atTop (-a l k)] with M hM
      linarith
    exact (h.and (eventually_gt_atTop 0)).exists
  set c : ℝ := 2 / m with hc
  have hc0 : 0 < c := div_pos two_pos hm0
  have hcm : c * m = 2 := div_mul_cancel₀ _ hm0.ne'
  set e : ℝ := 1 / (2 + c * M) with he
  have hden : 0 < 2 + c * M := by positivity
  have he0 : 0 < e := one_div_pos.2 hden
  have he1 : e * (2 + c * M) = 1 := one_div_mul_cancel hden.ne'
  have hlt1 : e ≤ 1 := by nlinarith [mul_pos hc0 hM0]
  have hpos : ∀ n : ℕ, 0 < e ^ n := fun n => pow_pos he0 n
  have hle1 : ∀ n : ℕ, e ^ n ≤ 1 := fun n => pow_le_one₀ he0.le hlt1
  have hstrict : ∀ l k, ¬ E l k → 2 - e ^ r k < 2 - e ^ r l + c * e ^ r l * a l k := by
    intro l k hn
    by_cases hlt : r k < r l
    · have h1 : e ^ r l ≤ e ^ r k * e := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one he0.le hlt1 hlt
      have h2 : c * e ^ r l * (-M) ≤ c * e ^ r l * a l k :=
        mul_le_mul_of_nonneg_left (hM l k).le (mul_pos hc0 (hpos _)).le
      have h3 : e ^ r l * (1 + c * M) ≤ e ^ r k * e * (1 + c * M) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : e ^ r k * e * (1 + c * M) = e ^ r k - e ^ r k * e := by
        linear_combination e ^ r k * he1
      have h5 := mul_pos (hpos (r k)) he0
      nlinarith
    · have ha : 0 < a l k := by
        by_contra h
        exact hlt (hr l k hn (not_lt.1 h))
      have h1 : c * e ^ r l * m ≤ c * e ^ r l * a l k :=
        mul_le_mul_of_nonneg_left (hm l k ha).le (mul_pos hc0 (hpos _)).le
      have h2 : c * e ^ r l * m = 2 * e ^ r l := by linear_combination e ^ r l * hcm
      nlinarith [hpos (r l), hpos (r k)]
  refine ⟨fun k => 2 - e ^ r k, fun k => c * e ^ r k, fun k => by linarith [hle1 (r k)],
    fun k => mul_pos hc0 (hpos _), fun k l h => by simp only [h, and_self],
    fun l k => ⟨?_, hstrict l k⟩⟩
  by_cases h : E l k
  · obtain ⟨h1, h2⟩ := hE l k h
    simp only [h1, h2, mul_zero, add_zero, le_refl]
  · exact (hstrict l k h).le

/-- A real ranking of a finite set can be replaced by an integer one. -/
theorem strong_rank {κ : Type*} [Finite κ] (v : κ → ℝ) :
    ∃ r : κ → ℕ, (∀ k l, v k < v l → r k < r l) ∧ ∀ k l, v k = v l → r k = r l := by
  refine ⟨fun k => {j | v j < v k}.ncard, fun k l h => ?_, fun k l h => by simp only [h]⟩
  exact Set.ncard_lt_ncard ⟨fun j hj => lt_trans hj h, fun hs => lt_irrefl (v k) (hs h)⟩
    (Set.toFinite _)

/-- The inequalities of Theorem 3.12 (III) for an arbitrary finite matrix `a`. Here `E` stands for
"the two bundles are equal". The system is solvable iff the order pair
`⟨a l k ≤ 0, a l k ≤ 0 and not E l k⟩` is acyclic. -/
theorem strong_matrix_iff {κ : Type*} [Finite κ] (a : κ → κ → ℝ) (E : κ → κ → Prop)
    (hsymm : ∀ l k, E l k → E k l) (hE : ∀ l k, E l k → a l k = 0) :
    AcyclicPair (fun l k => a l k ≤ 0) (fun l k => a l k ≤ 0 ∧ ¬ E l k) ↔
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ l k, U k ≤ U l + lam l * a l k ∧ (¬ E l k → U k < U l + lam l * a l k) := by
  have hop : IsOrderPair (fun l k => a l k ≤ 0) (fun l k => a l k ≤ 0 ∧ ¬ E l k) :=
    fun _ _ h => h.1
  rw [acyclicPair_iff_exists_utility hop]
  constructor
  · rintro ⟨v, h1, h2⟩
    obtain ⟨r, hr1, hr2⟩ := strong_rank v
    obtain ⟨U, lam, hU, hlam, -, h⟩ := strong_matrix_numbers a E r
      (fun l k h => ⟨hE l k h, hr2 _ _ (le_antisymm (h1 l k (hE l k h).le)
        (h1 k l (hE k l (hsymm l k h)).le))⟩)
      fun l k hn ha => hr1 _ _ (h2 l k ⟨ha, hn⟩)
    exact ⟨U, lam, hU, hlam, h⟩
  · rintro ⟨U, lam, -, hlam, h⟩
    refine ⟨U, fun l k ha => ?_, fun l k ha => ?_⟩
    · nlinarith [(h l k).1, mul_nonneg (hlam l).le (neg_nonneg.2 ha)]
    · nlinarith [(h l k).2 ha.2, mul_nonneg (hlam l).le (neg_nonneg.2 ha.1)]

/-! ### The perturbation -/

/-- The function `√(1 + t²)`. -/
noncomputable def strongCurve (t : ℝ) : ℝ := √(1 + t ^ 2)

theorem strongCurve_pos (t : ℝ) : 0 < strongCurve t := Real.sqrt_pos.2 (by positivity)

theorem strongCurve_sq (t : ℝ) : strongCurve t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem strongCurve_abs_lt (t : ℝ) : |t| < strongCurve t :=
  abs_lt_of_sq_lt_sq (by rw [strongCurve_sq]; linarith) (strongCurve_pos t).le

/-- The curve lies strictly above its tangents. -/
theorem strongCurve_tangent {s t : ℝ} (h : t ≠ s) :
    strongCurve s + s / strongCurve s * (t - s) < strongCurve t := by
  have hs := strongCurve_pos s
  have ht := strongCurve_pos t
  have hkey : 1 + s * t < strongCurve s * strongCurve t := by
    refine lt_of_abs_lt (abs_lt_of_sq_lt_sq ?_ (mul_pos hs ht).le)
    rw [mul_pow, strongCurve_sq, strongCurve_sq]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h)]
  have he : strongCurve s + s / strongCurve s * (t - s) = (1 + s * t) / strongCurve s := by
    field_simp
    rw [strongCurve_sq]
    ring
  rw [he, div_lt_iff₀ hs]
  linarith

theorem strongCurve_sub_le (s t : ℝ) : strongCurve t - strongCurve s ≤ |t - s| := by
  rcases eq_or_ne s t with rfl | h
  · simp
  have h1 := strongCurve_tangent h
  have h2 : |t / strongCurve t| ≤ 1 := by
    rw [abs_div, abs_of_pos (strongCurve_pos t)]
    exact (div_lt_one (strongCurve_pos t)).2 (strongCurve_abs_lt t) |>.le
  have h3 : t / strongCurve t * (t - s) ≤ |t - s| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  have h4 : t / strongCurve t * (s - t) = -(t / strongCurve t * (t - s)) := by ring
  linarith

variable {ι : Type*} [Fintype ι]

/-- The perturbation `∑ (√(1 + vᵢ²) - 1)`: strictly convex, zero only at `0`, with partial
derivatives between `-1` and `1`. -/
noncomputable def strongPert (v : ι → ℝ) : ℝ := ∑ i, (strongCurve (v i) - 1)

/-- The gradient of `strongPert`. -/
noncomputable def strongGrad (v : ι → ℝ) (i : ι) : ℝ := v i / strongCurve (v i)

theorem strongPert_zero : strongPert (0 : ι → ℝ) = 0 := by
  simp [strongPert, strongCurve]

omit [Fintype ι] in
theorem strongGrad_zero : strongGrad (0 : ι → ℝ) = 0 := by
  ext i
  simp [strongGrad]

omit [Fintype ι] in
theorem strongGrad_abs_lt (v : ι → ℝ) (i : ι) : |strongGrad v i| < 1 := by
  rw [strongGrad, abs_div, abs_of_pos (strongCurve_pos _)]
  exact (div_lt_one (strongCurve_pos _)).2 (strongCurve_abs_lt _)

theorem strongPert_tangent {v w : ι → ℝ} (h : w ≠ v) :
    strongPert v + strongGrad v ⬝ᵥ (w - v) < strongPert w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  rw [strongPert, strongPert, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rcases eq_or_ne (w i) (v i) with he | hne
    · simp [he]
    · have := strongCurve_tangent hne
      simp only [strongGrad, Pi.sub_apply]
      linarith
  · have := strongCurve_tangent hj
    simp only [strongGrad, Pi.sub_apply]
    linarith

theorem strongPert_pos {v : ι → ℝ} (h : v ≠ 0) : 0 < strongPert v := by
  simpa [strongPert_zero, strongGrad_zero] using strongPert_tangent h

theorem strongPert_nonneg (v : ι → ℝ) : 0 ≤ strongPert v := by
  rcases eq_or_ne v 0 with rfl | h
  · exact strongPert_zero.ge
  · exact (strongPert_pos h).le

/-- A function that lies strictly above a tangent plane at every point is strictly convex. -/
theorem strong_strictConvex_of_tangent {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ}
    (h : ∀ v w, w ≠ v → f v + g v ⬝ᵥ (w - v) < f w) : StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set w := a • x + (1 - a) • y with hw
  have h1 : x - w = (1 - a) • (x - y) := by rw [hw]; module
  have h2 : y - w = (-a) • (x - y) := by rw [hw]; module
  have hne := sub_ne_zero.2 hxy
  have hx := h w x fun he => (smul_ne_zero hb.ne' hne) (h1.symm.trans (sub_eq_zero.2 he))
  have hy := h w y fun he => (smul_ne_zero (neg_ne_zero.2 ha.ne') hne)
    (h2.symm.trans (sub_eq_zero.2 he))
  rw [h1, dotProduct_smul, smul_eq_mul] at hx
  rw [h2, dotProduct_smul, smul_eq_mul] at hy
  rw [smul_eq_mul, smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

theorem strongPert_strictConvex : StrictConvexOn ℝ Set.univ (strongPert : (ι → ℝ) → ℝ) :=
  strong_strictConvex_of_tangent fun _ _ => strongPert_tangent

theorem strongPert_sub_le {v w : ι → ℝ} (h : v ≤ w) :
    strongPert w - strongPert v ≤ ∑ i, (w i - v i) := by
  rw [strongPert, strongPert, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := strongCurve_sub_le (v i) (w i)
  rw [abs_of_nonneg (sub_nonneg.2 (h i))] at this
  linarith

theorem strongCurve_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n strongCurve :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by
    have := sq_nonneg t
    simp only [id]
    positivity

theorem strongPert_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (strongPert : (ι → ℝ) → ℝ) :=
  ContDiff.sum fun i _ => (strongCurve_contDiff.comp (contDiff_apply ℝ ℝ i)).sub contDiff_const

theorem strongPert_continuous : Continuous (strongPert : (ι → ℝ) → ℝ) :=
  (strongPert_contDiff (n := 0)).continuous

/-! ### The minimum of perturbed functions -/

/-- The construction in the proof of (III) ⟹ (IV), p. 49, for budget functions `G k` that need not
be linear. `G k` is concave, continuous and increases at least at the rate `m` in every good, and
`G k ≤ 0` describes the budget of observation `k`. -/
theorem strong_min_utility {κ : Type*} [Finite κ] [Nonempty κ] (x : κ → ι → ℝ)
    (G : κ → (ι → ℝ) → ℝ) (U lam : κ → ℝ) (hlam : ∀ k, 0 < lam k)
    (hconc : ∀ k, ConcaveOn ℝ Set.univ (G k)) (hcont : ∀ k, Continuous (G k)) {m : ℝ}
    (hm : 0 < m) (hmono : ∀ k y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ G k y' - G k y)
    (h0 : ∀ k, G k (x k) = 0) (hle : ∀ l k, U k ≤ U l + lam l * G l (x k))
    (hlt : ∀ l k, x k ≠ x l → U k < U l + lam l * G l (x k)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ k, u (x k) = U k) ∧ ∀ k y, G k y ≤ 0 → y ≠ x k → u y < u (x k) := by
  cases nonempty_fintype κ
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ : ∃ e : ℝ, ((∀ l k, x k ≠ x l →
      U k < U l + lam l * G l (x k) - e * strongPert (x k - x l)) ∧ ∀ k, e < lam k * m) ∧
      0 < e := by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ l k, x k ≠ x l →
        U k < U l + lam l * G l (x k) - e * strongPert (x k - x l) := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      by_cases h : x k = x l
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have hc : Continuous fun e : ℝ =>
            U l + lam l * G l (x k) - e * strongPert (x k - x l) := by fun_prop
        have h2 := (hc.tendsto 0).eventually (lt_mem_nhds (a := U k)
          (by simpa using hlt l k h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with e he _ using he
    have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k, e < lam k * m := eventually_all.2 fun k =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (mul_pos (hlam k) hm))
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  let f : κ → (ι → ℝ) → ℝ := fun k y => U k + lam k * G k y - e * strongPert (y - x k)
  have hfx : ∀ k, f k (x k) = U k := fun k => by simp [f, h0 k, strongPert_zero]
  have hfc : ∀ k, Continuous (f k) := fun k =>
    ((continuous_const.add (continuous_const.mul (hcont k))).sub
      (continuous_const.mul (strongPert_continuous.comp (continuous_id.sub continuous_const))))
  have hfs : ∀ k, StrictConcaveOn ℝ Set.univ (f k) := by
    intro k
    refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩
    have h1 := (hconc k).2 (Set.mem_univ y) (Set.mem_univ z) ha.le hb.le hab
    have h2 := strongPert_strictConvex.2 (Set.mem_univ (y - x k)) (Set.mem_univ (z - x k))
      (fun h => hyz (sub_left_injective h)) ha hb hab
    have h3 : a • (y - x k) + b • (z - x k) = a • y + b • z - x k := by
      obtain rfl : b = 1 - a := by linarith
      module
    rw [h3] at h2
    simp only [smul_eq_mul] at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h1 (hlam k).le
    have h5 := mul_lt_mul_of_pos_left h2 he0
    obtain rfl : b = 1 - a := by linarith
    simp only [f]
    nlinarith
  have hfm : ∀ k, StrictMono (f k) := by
    intro k y z hyz
    obtain ⟨hle', i, hi⟩ := Pi.lt_def.1 hyz
    have hs : 0 < ∑ i, (z i - y i) := Finset.sum_pos' (fun j _ => sub_nonneg.2 (hle' j))
      ⟨i, Finset.mem_univ i, sub_pos.2 hi⟩
    have h1 := mul_le_mul_of_nonneg_left (hmono k y z hle') (hlam k).le
    have h2 := strongPert_sub_le (sub_le_sub_right hle' (x k))
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h4 := mul_lt_mul_of_pos_right (he2 k) hs
    simp only [f]
    nlinarith
  let u : (ι → ℝ) → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty fun k => f k y
  have hule : ∀ k y, u y ≤ f k y := fun k y => Finset.inf'_le _ (Finset.mem_univ k)
  have hex : ∀ y, ∃ k, u y = f k y := fun y =>
    let ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => f k y
    ⟨k, hk⟩
  have hux : ∀ k, u (x k) = U k := by
    refine fun k => le_antisymm ((hule k _).trans (hfx k).le) (Finset.le_inf' _ _ fun l _ => ?_)
    rcases eq_or_ne (x k) (x l) with h | h
    · have := hle l k
      simpa [f, h, strongPert_zero] using this
    · exact (he1 l k h).le
  refine ⟨u, Continuous.finset_inf'_apply _ fun k _ => hfc k, ⟨convex_univ, ?_⟩, ?_, hux, ?_⟩
  · intro y _ z _ hyz a b ha hb hab
    obtain ⟨k, hk⟩ := hex (a • y + b • z)
    rw [hk]
    refine lt_of_le_of_lt ?_ ((hfs k).2 (Set.mem_univ y) (Set.mem_univ z) hyz ha hb hab)
    exact add_le_add (mul_le_mul_of_nonneg_left (hule k y) ha.le)
      (mul_le_mul_of_nonneg_left (hule k z) hb.le)
  · intro y z hyz
    obtain ⟨k, hk⟩ := hex z
    rw [hk]
    exact (hule k y).trans_lt (hfm k hyz)
  · intro k y hy hne
    rw [hux]
    refine (hule k y).trans_lt ?_
    have h1 := mul_pos he0 (strongPert_pos (sub_ne_zero.2 hne))
    have h2 := mul_nonneg (hlam k).le (neg_nonneg.2 hy)
    simp only [f]
    linarith

/-! ### Theorem 3.12 -/

variable {κ : Type*} {X : Set (ι → ℝ)}

/-- SARP in terms of the observations: the pair on the index set with
`p l · (x k - x l) ≤ 0`, strict when the two bundles differ, is acyclic. -/
theorem strong_index_acyclic {D : Dataset κ X} (h : D.SARP) :
    AcyclicPair (fun l k => D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0)
      (fun l k => D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 ∧ ¬ D.x k = D.x l) := by
  have hR : ∀ l k, D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 → D.Revealed (D.x l) (D.x k) := by
    intro l k hlk
    rw [dotProduct_sub, sub_nonpos] at hlk
    exact ⟨l, rfl, hlk⟩
  exact fun l k hlk ⟨h1, h2⟩ => h (D.x l) (D.x k) (ReflTransGen.lift D.x hR _ _ hlk)
    ⟨hR _ _ h1, fun he => h2 he.symm⟩

/-- (II) ⟹ (III) of Theorem 3.12. -/
theorem strong_afriat_numbers [Finite κ] {D : Dataset κ X} (h : D.SARP) :
    ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ ∀ l k,
      U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) ∧
        (D.x k ≠ D.x l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :=
  (strong_matrix_iff (fun l k => D.p l ⬝ᵥ (D.x k - D.x l)) (fun l k => D.x k = D.x l)
    (fun _ _ h => h.symm) fun l k h => by simp [h]).1 (strong_index_acyclic h)

/-- (III) ⟹ (IV) of Theorem 3.12, with a utility on all of `ℝⁿ`. No assumption on `X` is used. -/
theorem strong_utility_of_numbers [Finite κ] [Nonempty κ] (D : Dataset κ X) {U lam : κ → ℝ}
    (hlam : ∀ k, 0 < lam k) (hle : ∀ l k, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)))
    (hlt : ∀ l k, D.x k ≠ D.x l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ k, u (D.x k) = U k) ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (∀ k i, m < D.p k i) ∧ 0 < m := by
    have h : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ k i, m < D.p k i := eventually_all.2 fun k =>
      eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (D.price_pos k i))
    exact (h.and self_mem_nhdsWithin).exists
  have hconc : ∀ k, ConcaveOn ℝ Set.univ fun y => D.p k ⬝ᵥ (y - D.x k) := by
    refine fun k => ⟨convex_univ, fun y _ z _ a b _ _ hab => le_of_eq ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hcont : ∀ k, Continuous fun y => D.p k ⬝ᵥ (y - D.x k) := fun k =>
    Continuous.dotProduct continuous_const (continuous_id.sub continuous_const)
  have hmono : ∀ k (y z : ι → ℝ), y ≤ z →
      m * ∑ i, (z i - y i) ≤ D.p k ⬝ᵥ (z - D.x k) - D.p k ⬝ᵥ (y - D.x k) := by
    intro k y z h
    rw [← dotProduct_sub, sub_sub_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hm k i).le (sub_nonneg.2 (h i))
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := strong_min_utility D.x
    (fun k y => D.p k ⬝ᵥ (y - D.x k)) U lam hlam hconc hcont hm0 hmono (fun k => by simp) hle hlt
  refine ⟨u, h1, h2, h3, h4, fun k y hy => h5 k y ?_⟩
  rwa [dotProduct_sub, sub_nonpos]

/-- Sharper form of (II) ⟹ (IV): the utility is defined, continuous, strictly concave and strictly
increasing on all of `ℝⁿ`, and each observed bundle is best among all bundles of `ℝⁿ` in its budget.
Neither convexity of `X` nor the consumption-space property is needed. -/
theorem theorem_3_12_whole_space [Finite κ] [Nonempty κ] (D : Dataset κ X) (h : D.SARP) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  obtain ⟨U, lam, -, hlam, hn⟩ := strong_afriat_numbers h
  obtain ⟨u, h1, h2, h3, -, h5⟩ := strong_utility_of_numbers D hlam (fun l k => (hn l k).1)
    fun l k => (hn l k).2
  exact ⟨u, h1, h2, h3, h5⟩

/-- **Theorem 3.12** (Chambers-Echenique, p. 48): for a convex consumption space with at least one
good and finitely many observations the following are equivalent: a locally nonsatiated strong
rationalization, SARP, the strict Afriat inequalities, and a continuous, strictly concave and
strictly monotonic strong rationalization. -/
theorem theorem_3_12 [Finite κ] [Nonempty κ] [Nonempty ι] (hX : IsConsumptionSpace X)
    (hconv : Convex ℝ X) (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.StronglyRationalizes R,
      D.SARP,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ ∀ k l,
        U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) ∧
          (D.x k ≠ D.x l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ StrictConcaveOn ℝ X u ∧ StrictMonoOn u X ∧
        D.UtilityStronglyRationalizes u].TFAE := by
  tfae_have 1 → 2 := fun ⟨R, hR, _, h⟩ => h.sarp hR
  tfae_have 2 → 3 := fun h =>
    let ⟨U, lam, hU, hlam, hn⟩ := strong_afriat_numbers h
    ⟨U, lam, hU, hlam, fun k l => hn l k⟩
  tfae_have 3 → 4 := fun ⟨U, lam, _, hlam, hn⟩ =>
    let ⟨u, h1, h2, h3, _, h5⟩ := strong_utility_of_numbers D hlam (fun l k => (hn k l).1)
      fun l k => (hn k l).2
    ⟨u, h1.continuousOn, h2.subset (Set.subset_univ X) hconv, h3.strictMonoOn X,
      fun k y _ => h5 k y⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, -, hm, h⟩
    have hu := represents_self (fun y : X => u y)
    exact ⟨_, hu.isPreference, strong_locallyNonsatiated hX fun x y hxy =>
      hu.strict_iff.2 (hm y.2 x.2 hxy), h.preference⟩
  tfae_finish

/-! ### The function of the footnote -/

/-- The derivative of `|t| - log (|t| + 1)`. -/
theorem strong_footnote_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => |t| - Real.log (|t| + 1)) (t / (|t| + 1)) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : HasDerivAt (fun t : ℝ => |t|) (-1) t := hasDerivAt_abs_neg h
    have h2 := h1.sub ((h1.add_const 1).log (by positivity))
    convert h2 using 1
    rw [abs_of_neg h]
    have : -t + 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [zero_div]
    refine HasDerivAt.of_isLittleO ?_
    simp only [abs_zero, zero_add, Real.log_one, sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      have h0 := abs_nonneg t
      have h1 := Real.log_le_sub_one_of_pos (show 0 < |t| + 1 by positivity)
      have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < |t| + 1 by positivity)
      have h3 : |t| - (1 - (|t| + 1)⁻¹) ≤ |t| ^ 2 := by
        have h4 : |t| - (1 - (|t| + 1)⁻¹) = |t| ^ 2 / (|t| + 1) := by
          field_simp
          ring
        rw [h4]
        exact div_le_self (by positivity) (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), one_mul,
        abs_of_nonneg (sq_nonneg t), ← sq_abs t]
      linarith
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  · have h1 : HasDerivAt (fun t : ℝ => |t|) 1 t := hasDerivAt_abs_pos h
    have h2 := h1.sub ((h1.add_const 1).log (by positivity))
    convert h2 using 1
    rw [abs_of_pos h]
    have : t + 1 ≠ 0 := by linarith
    field_simp
    ring

theorem strong_footnote_deriv_mono : StrictMono fun t : ℝ => t / (|t| + 1) := by
  intro s t hst
  have hs := abs_nonneg s
  have ht := abs_nonneg t
  simp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 s with h1 | h1
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans hst.le)]
    nlinarith
  · rcases le_total 0 t with h2 | h2
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]
      nlinarith [mul_nonneg (neg_nonneg.2 h1) h2]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      nlinarith

/-- The function `h(x) = ∑ (|xᵢ| - ln (|xᵢ| + 1))` of the footnote on p. 49 has the properties the
proof asks for: it is strictly convex, differentiable, zero only at `0` and otherwise positive, and
its partial derivatives stay strictly between `-1` and `1`. -/
theorem claim_3_2_footnote_5 (h : (ι → ℝ) → ℝ)
    (hh : ∀ x, h x = ∑ i, (|x i| - Real.log (|x i| + 1))) :
    StrictConvexOn ℝ Set.univ h ∧ Differentiable ℝ h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x = 0 ↔ x = 0) ∧
      ∀ x v, fderiv ℝ h x v = (fun i => x i / (|x i| + 1)) ⬝ᵥ v ∧
        ∀ i, |x i / (|x i| + 1)| < 1 := by
  have h1 : StrictConvexOn ℝ Set.univ fun t : ℝ => |t| - Real.log (|t| + 1) := by
    refine StrictMono.strictConvexOn_univ_of_deriv ?_ ?_
    · exact continuous_iff_continuousAt.2 fun t => (strong_footnote_deriv t).continuousAt
    · rw [funext fun t => (strong_footnote_deriv t).deriv]
      exact strong_footnote_deriv_mono
  have h0 : ∀ t : ℝ, 0 ≤ |t| - Real.log (|t| + 1) := fun t => by
    have := Real.log_le_sub_one_of_pos (show 0 < |t| + 1 by positivity)
    linarith
  have h00 : ∀ t : ℝ, |t| - Real.log (|t| + 1) = 0 → t = 0 := by
    intro t ht
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (show 0 < |t| + 1 by positivity)
      (by simpa using hne)
    linarith
  have hd : ∀ x, HasFDerivAt h (∑ i, (x i / (|x i| + 1)) •
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x := by
    intro x
    rw [funext hh]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h2 : HasFDerivAt (fun y : ι → ℝ => y i)
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply i x
    exact (strong_footnote_deriv (x i)).comp_hasFDerivAt x h2
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩, fun x => (hd x).differentiableAt,
    fun x => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x v => ⟨?_, fun i => ?_⟩⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
    rw [hh, hh, hh, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · exact h1.convexOn.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha.le hb.le hab
    · exact h1.2 (Set.mem_univ (x j)) (Set.mem_univ (y j)) hj ha hb hab
  · rw [hh]
    exact Finset.sum_nonneg fun i _ => h0 _
  · rw [hh, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _] at hx
    exact funext fun i => h00 _ (hx i (Finset.mem_univ i))
  · simp [hh, hx]
  · rw [(hd x).fderiv]
    simp [dotProduct]
  · rw [abs_div, abs_of_pos (show 0 < |x i| + 1 by positivity), div_lt_one (by positivity)]
    linarith

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Smoothing the minimum of finitely many affine functions

An auxiliary result for Theorem 3.13 of Chambers and Echenique, *Revealed Preference Theory*,
p. 50, whose proof the book leaves to Chiappori and Rochet (1987).

The convolution of a concave function with a symmetric smooth bump function is concave and
infinitely differentiable. It stays below every affine function that lies above the original
function, and it does not change the value at a point around which the original function is affine.
`smooth_min_affine` states this for the minimum of finitely many affine functions.
-/

namespace CE.RationalDemand

open MeasureTheory
open scoped Convolution ContDiff

variable {ι : Type*} [Fintype ι]

/-- The average of `g (y - ·)` for the weight of the bump function `φ`. -/
noncomputable def smoothAverage (φ : ContDiffBump (0 : ι → ℝ)) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ t, φ.normed volume t * g (y - t)

theorem smoothAverage_contDiff (φ : ContDiffBump (0 : ι → ℝ)) {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) : ContDiff ℝ ∞ (smoothAverage φ g) := by
  have h : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.locallyIntegrable
  exact h

theorem smoothAverage_integrable (φ : ContDiffBump (0 : ι → ℝ)) {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) (y : ι → ℝ) :
    Integrable fun t => φ.normed volume t * g (y - t) :=
  Continuous.integrable_of_hasCompactSupport
    (φ.continuous_normed.mul (hg.comp (continuous_const.sub continuous_id)))
    φ.hasCompactSupport_normed.mul_right

/-- The average of an affine function is the function itself. -/
theorem smoothAverage_affine (φ : ContDiffBump (0 : ι → ℝ)) (c : ℝ) (q y : ι → ℝ) :
    ∫ t, φ.normed volume t * (c + q ⬝ᵥ (y - t)) = c + q ⬝ᵥ y := by
  have hq : Continuous fun t : ι → ℝ => q ⬝ᵥ t :=
    Continuous.dotProduct continuous_const continuous_id
  have hodd : ∫ t, φ.normed volume t * (q ⬝ᵥ t) = 0 := by
    have h := integral_neg_eq_self (fun t : ι → ℝ => φ.normed volume t * (q ⬝ᵥ t)) volume
    simp only [φ.normed_neg, dotProduct_neg, mul_neg, integral_neg] at h
    linarith
  have h1 : Integrable fun t => φ.normed volume t * (c + q ⬝ᵥ y) :=
    φ.integrable_normed.mul_const _
  have h2 : Integrable fun t => φ.normed volume t * (q ⬝ᵥ t) :=
    (φ.continuous_normed.mul hq).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have he : (fun t => φ.normed volume t * (c + q ⬝ᵥ (y - t))) =
      fun t => φ.normed volume t * (c + q ⬝ᵥ y) - φ.normed volume t * (q ⬝ᵥ t) := by
    ext t
    rw [dotProduct_sub]
    ring
  rw [he, integral_sub h1 h2, hodd, integral_mul_const, φ.integral_normed, one_mul, sub_zero]

theorem smoothAverage_mono (φ : ContDiffBump (0 : ι → ℝ)) {f g : (ι → ℝ) → ℝ}
    (hf : Integrable fun t => φ.normed volume t * f t)
    (hg : Integrable fun t => φ.normed volume t * g t) (h : ∀ t, f t ≤ g t) :
    ∫ t, φ.normed volume t * f t ≤ ∫ t, φ.normed volume t * g t :=
  integral_mono hf hg fun t => mul_le_mul_of_nonneg_left (h t) (φ.nonneg_normed t)

/-- Smoothing the minimum of the affine functions `V k + q k · (y - x k)`. The result `S` is
infinitely differentiable, concave, below every one of the functions, increases at least at the rate
`m` if all slopes are at least `m`, and `S (x k) = V k` if the `k`-th function is the smallest one
in a ball around `x k`. -/
theorem smooth_min_affine {κ : Type*} [Finite κ] [Nonempty κ] (x q : κ → ι → ℝ) (V : κ → ℝ)
    {m R : ℝ} (hR : 0 < R) (hq : ∀ k i, m ≤ q k i)
    (hmin : ∀ k, ∀ y ∈ Metric.ball (x k) R, ∀ l,
      V k + q k ⬝ᵥ (y - x k) ≤ V l + q l ⬝ᵥ (y - x l)) :
    ∃ S : (ι → ℝ) → ℝ, ContDiff ℝ ∞ S ∧ ConcaveOn ℝ Set.univ S ∧
      (∀ k y, S y ≤ V k + q k ⬝ᵥ (y - x k)) ∧ (∀ k, S (x k) = V k) ∧
      ∀ y z, y ≤ z → m * ∑ i, (z i - y i) ≤ S z - S y := by
  cases nonempty_fintype κ
  let a : κ → (ι → ℝ) → ℝ := fun k y => V k + q k ⬝ᵥ (y - x k)
  have hac : ∀ k, Continuous (a k) := fun k => continuous_const.add
    (Continuous.dotProduct continuous_const (continuous_id.sub continuous_const))
  let G : (ι → ℝ) → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty fun k => a k y
  have hGle : ∀ k y, G y ≤ a k y := fun k y => Finset.inf'_le _ (Finset.mem_univ k)
  have hGex : ∀ y, ∃ k, G y = a k y := fun y =>
    let ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => a k y
    ⟨k, hk⟩
  have hGc : Continuous G := Continuous.finset_inf'_apply _ fun k _ => hac k
  have hGconc : ∀ y z : ι → ℝ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      s * G y + t * G z ≤ G (s • y + t • z) := by
    intro y z s t hs ht hst
    obtain ⟨k, hk⟩ := hGex (s • y + t • z)
    have h1 := mul_le_mul_of_nonneg_left (hGle k y) hs
    have h2 := mul_le_mul_of_nonneg_left (hGle k z) ht
    obtain rfl : t = 1 - s := by linarith
    have h3 : s * a k y + (1 - s) * a k z = a k (s • y + (1 - s) • z) := by
      simp only [a, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    linarith
  have hGm : ∀ y z, y ≤ z → m * ∑ i, (z i - y i) ≤ G z - G y := by
    intro y z hyz
    obtain ⟨k, hk⟩ := hGex z
    have h1 : a k z - a k y = ∑ i, q k i * (z i - y i) := by
      simp only [a, dotProduct_sub]
      rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right, dotProduct, dotProduct,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : m * ∑ i, (z i - y i) ≤ ∑ i, q k i * (z i - y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hq k i) (sub_nonneg.2 (hyz i))
    linarith [hGle k y]
  let φ : ContDiffBump (0 : ι → ℝ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hint := fun y => smoothAverage_integrable φ hGc y
  have haff : ∀ k y, ∫ t, φ.normed volume t * a k (y - t) = a k y := by
    intro k y
    have h := smoothAverage_affine φ (V k) (q k) (y - x k)
    simp only [a]
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [sub_right_comm]
  refine ⟨smoothAverage φ G, smoothAverage_contDiff φ hGc, ⟨convex_univ, ?_⟩, ?_, ?_, ?_⟩
  · intro y _ z _ s t hs ht hst
    simp only [smoothAverage, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint y).const_mul s) ((hint z).const_mul t)]
    refine integral_mono (((hint y).const_mul s).add ((hint z).const_mul t)) (hint _) fun v => ?_
    have h1 := hGconc (y - v) (z - v) s t hs ht hst
    have h2 : s • (y - v) + t • (z - v) = s • y + t • z - v := by
      obtain rfl : t = 1 - s := by linarith
      module
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (φ.nonneg_normed (μ := volume) v)
    simp only
    linarith
  · intro k y
    change _ ≤ a k y
    rw [← haff k y]
    exact smoothAverage_mono φ (hint y) (smoothAverage_integrable φ (hac k) y)
      fun t => hGle k (y - t)
  · intro k
    have h1 : a k (x k) = V k := by simp [a]
    rw [← h1, ← haff k (x k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    by_cases ht : t ∈ Metric.ball (0 : ι → ℝ) R
    · have hy : x k - t ∈ Metric.ball (x k) R := by
        simpa [Metric.mem_ball, dist_eq_norm] using ht
      have : G (x k - t) = a k (x k - t) :=
        le_antisymm (hGle k _) (Finset.le_inf' _ _ fun l _ => hmin k _ hy l)
      rw [this]
    · have h0 : φ.normed volume t = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        exact ht
      rw [h0, zero_mul, zero_mul]
  · intro y z hyz
    simp only [smoothAverage]
    rw [← integral_sub (hint z) (hint y)]
    have h1 : m * ∑ i, (z i - y i) = ∫ t, φ.normed volume t * (m * ∑ i, (z i - y i)) := by
      rw [integral_mul_const, φ.integral_normed, one_mul]
    rw [h1]
    refine integral_mono (φ.integrable_normed.mul_const _) ((hint z).sub (hint y)) fun t => ?_
    have h2 := hGm (y - t) (z - t) (sub_le_sub_right hyz t)
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (φ.nonneg_normed (μ := volume) t)
    simp only
    linarith

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Smooth strong rationalization

Chambers and Echenique, *Revealed Preference Theory*, §3.2.1, p. 50: Theorem 3.13 (Chiappori and
Rochet), which the book states without proof.

As printed the theorem asks that equal prices go with equal bundles and conversely. This is not
necessary: incomes may differ (`theorem_3_13_printed_false`), and at the boundary of the consumption
space different normalised prices are compatible with the same bundle
(`theorem_3_13_printed_false_boundary`). For bundles in the interior the condition is that equal
bundles go with proportional prices (`theorem_3_13`). With incomes normalised to one this is the
printed condition (`theorem_3_13_normalized`).

Smooth means infinitely differentiable. The utility constructed is smooth, strictly concave and
strictly increasing on all of `ℝⁿ`: a smoothed minimum of affine functions minus a multiple of
`strongPert`, with slopes chosen so that the gradient at each observed bundle is a multiple of the
observed prices.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology
open scoped ContDiff

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-! ### Sufficiency -/

/-- The construction, for observations with different bundles. -/
theorem smooth_utility_of_numbers [Finite κ] [Nonempty κ] (D : Dataset κ X) {U lam : κ → ℝ}
    (hlam : ∀ k, 0 < lam k)
    (hlt : ∀ l k, k ≠ l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :
    ∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  let q : ℝ → κ → ι → ℝ := fun e l => lam l • D.p l + e • strongGrad (D.x l)
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ : ∃ e : ℝ, ((∀ l k, k ≠ l →
      U k < U l + q e l ⬝ᵥ (D.x k - D.x l)) ∧ ∀ k i, 3 * e < lam k * D.p k i) ∧ 0 < e := by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ l k, k ≠ l → U k < U l + q e l ⬝ᵥ (D.x k - D.x l) := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      by_cases h : k = l
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have he : ∀ e, U l + q e l ⬝ᵥ (D.x k - D.x l) = U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) +
            e * (strongGrad (D.x l) ⬝ᵥ (D.x k - D.x l)) := by
          intro e
          simp only [q, add_dotProduct, smul_dotProduct, smul_eq_mul]
          ring
        have hc : Continuous fun e : ℝ => U l + q e l ⬝ᵥ (D.x k - D.x l) := by
          simp only [he]
          fun_prop
        have h2 := (hc.tendsto 0).eventually (lt_mem_nhds (a := U k)
          (by simp only [he, zero_mul, add_zero]; exact hlt l k h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with e he _ using he
    have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k i, 3 * e < lam k * D.p k i := by
      refine eventually_all.2 fun k => eventually_all.2 fun i => ?_
      have hpos : 0 < lam k * D.p k i / 3 :=
        div_pos (mul_pos (hlam k) (D.price_pos k i)) (by norm_num)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with e he
      have : e < lam k * D.p k i / 3 := he
      linarith
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  obtain ⟨R, hmin, hR⟩ : ∃ R : ℝ, (∀ k, ∀ y ∈ Metric.ball (D.x k) R, ∀ l,
      U k + q e k ⬝ᵥ (y - D.x k) ≤ U l + q e l ⬝ᵥ (y - D.x l)) ∧ 0 < R := by
    have h : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ k, ∀ y ∈ Metric.ball (D.x k) R, ∀ l,
        U k + q e k ⬝ᵥ (y - D.x k) ≤ U l + q e l ⬝ᵥ (y - D.x l) := by
      refine eventually_all.2 fun k => ?_
      have h1 : ∀ᶠ y in 𝓝 (D.x k), ∀ l,
          U k + q e k ⬝ᵥ (y - D.x k) ≤ U l + q e l ⬝ᵥ (y - D.x l) := by
        refine eventually_all.2 fun l => ?_
        by_cases hkl : k = l
        · exact Eventually.of_forall fun y => by rw [hkl]
        · have hc : ∀ j, Continuous fun y => U j + q e j ⬝ᵥ (y - D.x j) := fun j =>
            continuous_const.add (Continuous.dotProduct continuous_const
              (continuous_id.sub continuous_const))
          have h2 := (hc k).continuousAt.eventually_lt (hc l).continuousAt (x₀ := D.x k)
            (by simpa using he1 l k hkl)
          exact h2.mono fun y hy => hy.le
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with R hR y hy
      exact hb y (Metric.ball_subset_ball (le_of_lt hR) hy)
    exact (h.and self_mem_nhdsWithin).exists
  have hq : ∀ k i, 2 * e ≤ q e k i := by
    intro k i
    have h1 := (abs_lt.1 (strongGrad_abs_lt (D.x k) i)).1
    have h2 := mul_lt_mul_of_pos_left h1 he0
    have h3 := he2 k i
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := smooth_min_affine D.x (q e) U hR hq hmin
  refine ⟨fun y => S y - e * strongPert y, h1.sub (contDiff_const.mul strongPert_contDiff),
    ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩, fun y z hyz => ?_, fun k y hy hne => ?_⟩
  · have g1 := h2.2 (Set.mem_univ y) (Set.mem_univ z) ha.le hb.le hab
    have g2 := mul_lt_mul_of_pos_left
      (strongPert_strictConvex.2 (Set.mem_univ y) (Set.mem_univ z) hyz ha hb hab) he0
    simp only [smul_eq_mul] at g1 g2 ⊢
    linarith
  · obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
    have hs : 0 < ∑ i, (z i - y i) := Finset.sum_pos' (fun j _ => sub_nonneg.2 (hle j))
      ⟨i, Finset.mem_univ i, sub_pos.2 hi⟩
    have g1 := h5 y z hle
    have g2 := mul_le_mul_of_nonneg_left (strongPert_sub_le hle) he0.le
    have g3 := mul_pos he0 hs
    simp only
    linarith
  · have g1 := h3 k y
    have g2 := mul_lt_mul_of_pos_left (strongPert_tangent hne) he0
    have g3 : lam k * (D.p k ⬝ᵥ (y - D.x k)) ≤ 0 := by
      rw [dotProduct_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam k).le (sub_nonpos.2 hy)
    simp only [q, add_dotProduct, smul_dotProduct, smul_eq_mul] at g1
    simp only [h4 k]
    linarith

/-- The dataset of the observations `s b`, `b ∈ T`. -/
def smoothSub (D : Dataset κ X) {T : Type*} (s : T → κ) : Dataset T X where
  x b := D.x (s b)
  p b := D.p (s b)
  mem b := D.mem (s b)
  price_pos b := D.price_pos (s b)

theorem smoothSub_sarp {D : Dataset κ X} (h : D.SARP) {T : Type*} (s : T → κ) :
    (smoothSub D s).SARP :=
  h.of_extends ⟨fun _ _ ⟨k, hk, hy⟩ => ⟨s k, hk, hy⟩,
    fun _ _ ⟨⟨k, hk, hy⟩, hne⟩ => ⟨⟨s k, hk, hy⟩, hne⟩⟩

/-- Sufficiency in Theorem 3.13: a finite dataset that satisfies SARP, and in which equal bundles
are bought at proportional prices, is strongly rationalized by a function that is infinitely
differentiable, strictly concave and strictly increasing on all of `ℝⁿ`. Nothing is assumed about
`X` or the position of the bundles. -/
theorem theorem_3_13_sufficiency [Finite κ] [Nonempty κ] (D : Dataset κ X) (h : D.SARP)
    (hprop : ∀ k l, D.x k = D.x l → ∃ c : ℝ, 0 < c ∧ D.p k = c • D.p l) :
    ∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  let s : Set.range D.x → κ := fun b => b.2.choose
  have hs : ∀ b, D.x (s b) = b := fun b => b.2.choose_spec
  have : Finite (Set.range D.x) := Set.finite_range D.x
  have : Nonempty (Set.range D.x) := (Set.range_nonempty D.x).to_subtype
  obtain ⟨U, lam, -, hlam, hn⟩ := strong_afriat_numbers (smoothSub_sarp h s)
  obtain ⟨u, h1, h2, h3, h4⟩ := smooth_utility_of_numbers (smoothSub D s) hlam fun l k hkl =>
    (hn l k).2 fun he => hkl (Subtype.ext ((hs k).symm.trans (he.trans (hs l))))
  refine ⟨u, h1, h2, h3, fun k y hy hne => ?_⟩
  have hb := hs ⟨D.x k, k, rfl⟩
  have h5 := h4 ⟨D.x k, k, rfl⟩ y
  simp only [smoothSub] at h5
  obtain ⟨c, hc, he⟩ := hprop k _ hb.symm
  rw [hb] at h5
  refine h5 ?_ hne
  rw [he, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  exact le_of_mul_le_mul_left hy hc

/-! ### Necessity -/

/-- If a concave, strictly increasing utility is differentiable at an interior bundle that is best
in its budget, then its gradient is strictly positive and proportional to the prices. -/
theorem smooth_gradient [DecidableEq ι] {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ X u)
    (hm : StrictMonoOn u X) {x p : ι → ℝ} (hx : x ∈ interior X) (hd : DifferentiableAt ℝ u x)
    (hbest : ∀ y ∈ X, p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) :
    (∀ i, 0 < fderiv ℝ u x (Pi.single i 1)) ∧
      ∀ i j, fderiv ℝ u x (Pi.single i 1) * p j = fderiv ℝ u x (Pi.single j 1) * p i := by
  have hline : ∀ v : ι → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ X := by
    intro v
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    have h0 : X ∈ 𝓝 (x + (0 : ℝ) • v) := by simpa using mem_interior_iff_mem_nhds.1 hx
    exact (hc.tendsto 0).eventually h0
  constructor
  · intro i
    have hg : (fun i => fderiv ℝ u x (Pi.single i 1)) ∈ superdifferential X u x := by
      rw [claim_1_4_superdifferential_differentiable hu hx hd]
      rfl
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, x + t • Pi.single i (1 : ℝ) ∈ X ∧ 0 < t :=
      (((hline (Pi.single i 1)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have hlt : x < x + t • Pi.single i (1 : ℝ) := by
      refine lt_add_of_pos_right x (Pi.lt_def.2 ⟨fun j => ?_, i, by simpa using ht0⟩)
      by_cases hj : j = i
      · subst hj
        simpa using ht0.le
      · simp [hj]
    have h1 := hm (interior_subset hx) ht hlt
    have h2 := hg _ ht
    rw [add_sub_cancel_left, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at h2
    exact pos_of_mul_pos_right (by linarith) ht0.le
  · intro i j
    set v : ι → ℝ := p j • Pi.single i 1 - p i • Pi.single j 1 with hv
    have hpv : p ⬝ᵥ v = 0 := by
      rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single,
        dotProduct_single, smul_eq_mul, smul_eq_mul]
      ring
    have hder : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h2 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
        simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hmax : IsLocalMax (fun t : ℝ => u (x + t • v)) 0 := by
      filter_upwards [hline v] with t ht
      simp only [zero_smul, add_zero]
      refine hbest _ ht ?_
      rw [dotProduct_add, dotProduct_smul, hpv, smul_zero, add_zero]
    have h0 := hmax.hasDerivAt_eq_zero hder
    rw [hv, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    linarith

/-- Necessity in Theorem 3.13: under a concave, strictly increasing utility that is differentiable
at the observed bundles, equal interior bundles are bought at proportional prices. Weak
rationalization suffices. -/
theorem theorem_3_13_necessity (D : Dataset κ X) {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ X u)
    (hm : StrictMonoOn u X) (hr : D.UtilityRationalizes u) {k l : κ} (hk : D.x k ∈ interior X)
    (hd : DifferentiableAt ℝ u (D.x k)) (hkl : D.x k = D.x l) :
    ∃ c : ℝ, 0 < c ∧ D.p k = c • D.p l := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
  obtain ⟨hpos, h1⟩ := smooth_gradient hu hm hk hd (hr k)
  obtain ⟨-, h2⟩ := smooth_gradient hu hm hk hd (p := D.p l) (by rw [hkl]; exact hr l)
  refine ⟨D.p k j / D.p l j, div_pos (D.price_pos k j) (D.price_pos l j), funext fun i => ?_⟩
  have hl := D.price_pos l j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine mul_left_cancel₀ (hpos j).ne' ?_
  linear_combination (-D.p l j) * h1 i j + D.p k j * h2 i j

/-! ### Theorem 3.13 -/

/-- **Theorem 3.13** (Chiappori and Rochet; Chambers-Echenique, p. 50), corrected. Let `X` be convex
and let the observed bundles be interior points of `X`. A finite dataset is strongly rationalizable
by a smooth, strictly monotonic and strictly concave utility iff it satisfies SARP and equal bundles
are bought at proportional prices. -/
theorem theorem_3_13 [Finite κ] [Nonempty κ] (hX : Convex ℝ X) (D : Dataset κ X)
    (hint : ∀ k, D.x k ∈ interior X) :
    (∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u X ∧ StrictConcaveOn ℝ X u ∧
      D.UtilityStronglyRationalizes u) ↔
      D.SARP ∧ ∀ k l, D.x k = D.x l → ∃ c : ℝ, 0 < c ∧ D.p k = c • D.p l := by
  constructor
  · rintro ⟨u, h1, h2, h3, h4⟩
    refine ⟨h4.sarp, fun k l hkl => ?_⟩
    exact theorem_3_13_necessity D h3.concaveOn h2
      ((claim_3_2_strictQuasiconcave_strong D (strong_strictQuasiconcaveOn h3)).2 h4) (hint k)
      (h1.differentiable (by simp)).differentiableAt hkl
  · rintro ⟨h, hprop⟩
    obtain ⟨u, h1, h2, h3, h4⟩ := theorem_3_13_sufficiency D h hprop
    exact ⟨u, h1, h3.strictMonoOn X, h2.subset (Set.subset_univ X) hX, fun k y _ => h4 k y⟩

/-- Under SARP, equal prices and equal incomes give equal bundles. -/
theorem smooth_equal_bundles {D : Dataset κ X} (h : D.SARP) {k l : κ} (hp : D.p k = D.p l)
    (hm : D.p k ⬝ᵥ D.x k = D.p l ⬝ᵥ D.x l) : D.x k = D.x l := by
  by_contra hne
  refine h (D.x k) (D.x l) (Relation.ReflTransGen.single ⟨k, rfl, ?_⟩) ⟨⟨l, rfl, ?_⟩, Ne.symm hne⟩
  · rw [hm, hp]
  · rw [← hm, hp]

/-- **Theorem 3.13** (Chambers-Echenique, p. 50) with the printed condition (2), for incomes
normalised to one and interior bundles. -/
theorem theorem_3_13_normalized [Finite κ] [Nonempty κ] (hX : Convex ℝ X) (D : Dataset κ X)
    (hint : ∀ k, D.x k ∈ interior X) (hinc : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    (∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u X ∧ StrictConcaveOn ℝ X u ∧
      D.UtilityStronglyRationalizes u) ↔
      D.SARP ∧ ∀ k l, D.x k = D.x l ↔ D.p k = D.p l := by
  rw [theorem_3_13 hX D hint]
  refine and_congr_right fun h => ⟨fun hprop k l => ⟨fun hkl => ?_, fun hp => ?_⟩,
    fun h2 k l hkl => ⟨1, one_pos, by rw [one_smul]; exact (h2 k l).1 hkl⟩⟩
  · obtain ⟨c, -, hc⟩ := hprop k l hkl
    have h1 := hinc k
    rw [hc, hkl, smul_dotProduct, hinc l, smul_eq_mul, mul_one] at h1
    rw [hc, h1, one_smul]
  · exact smooth_equal_bundles h hp ((hinc k).trans (hinc l).symm)

/-- The "if" part of Theorem 3.13 holds as printed: neither normalised incomes nor interior bundles
are needed. -/
theorem theorem_3_13_if [Finite κ] [Nonempty κ] (hX : Convex ℝ X) (D : Dataset κ X) (h : D.SARP)
    (h2 : ∀ k l, D.x k = D.x l ↔ D.p k = D.p l) :
    ∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u X ∧ StrictConcaveOn ℝ X u ∧
      D.UtilityStronglyRationalizes u := by
  obtain ⟨u, h1, h2, h3, h4⟩ := theorem_3_13_sufficiency D h fun k l hkl =>
    ⟨1, one_pos, by rw [one_smul]; exact (h2 k l).1 hkl⟩
  exact ⟨u, h1, h3.strictMonoOn X, h2.subset (Set.subset_univ X) hX, fun k y _ => h4 k y⟩

/-! ### Counterexamples to the printed condition -/

/-- The utility `A · y - ∑ (√(1 + yᵢ²) - 1)`. -/
noncomputable def smoothExample (A y : ι → ℝ) : ℝ := A ⬝ᵥ y - strongPert y

theorem smoothExample_contDiff (A : ι → ℝ) : ContDiff ℝ ∞ (smoothExample A) :=
  (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)).sub strongPert_contDiff

theorem smoothExample_strictConcave (A : ι → ℝ) :
    StrictConcaveOn ℝ Set.univ (smoothExample A) := by
  refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩
  have h := strongPert_strictConvex.2 (Set.mem_univ y) (Set.mem_univ z) hyz ha hb hab
  simp only [smoothExample, dotProduct_add, dotProduct_smul, smul_eq_mul] at h ⊢
  linarith

theorem smoothExample_strictMono {A : ι → ℝ} (hA : ∀ i, 1 < A i) :
    StrictMono (smoothExample A) := by
  intro y z hyz
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
  have h1 := strongPert_sub_le hle
  have h2 : ∑ i, (z i - y i) < A ⬝ᵥ (z - y) :=
    Finset.sum_lt_sum (fun j _ => by
      have := mul_le_mul_of_nonneg_right (hA j).le (sub_nonneg.2 (hle j))
      simpa using this)
      ⟨i, Finset.mem_univ i, by
        have := mul_lt_mul_of_pos_right (hA i) (sub_pos.2 hi)
        simpa using this⟩
  rw [dotProduct_sub] at h2
  simp only [smoothExample]
  linarith

theorem smoothExample_tangent (A : ι → ℝ) {x y : ι → ℝ} (h : y ≠ x) :
    smoothExample A y < smoothExample A x + (A - strongGrad x) ⬝ᵥ (y - x) := by
  have h1 := strongPert_tangent h
  rw [sub_dotProduct, dotProduct_sub A]
  simp only [smoothExample]
  linarith

/-- Two observations at the prices `(1, 1)`: the bundles `(1, 1)` and `(2, 2)`. -/
def smoothIncomeData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k = 0 then ![1, 1] else ![2, 2]
  p _ := ![1, 1]
  mem k := by
    refine Set.mem_Ici.2 fun i => ?_
    fin_cases k <;> fin_cases i <;> norm_num
  price_pos k i := by fin_cases i <;> norm_num

/-- **Theorem 3.13 is false as printed**: the same prices can go with different bundles when incomes
differ. The bundles are interior points of `ℝ²₊`. -/
theorem theorem_3_13_printed_false :
    ∃ D : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)), (∀ k, D.x k ∈ interior (Set.Ici 0)) ∧
      (∃ u : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) u ∧ D.UtilityStronglyRationalizes u) ∧
      ¬ (D.SARP ∧ ∀ k l, D.x k = D.x l ↔ D.p k = D.p l) := by
  refine ⟨smoothIncomeData, fun k => ?_, ⟨smoothExample fun _ => 2, smoothExample_contDiff _,
    (smoothExample_strictMono fun _ => by norm_num).strictMonoOn _,
    (smoothExample_strictConcave _).subset (Set.subset_univ _) (convex_Ici 0), ?_⟩, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ))
      Set.finite_univ fun i _ => Ioi_mem_nhds ?_) fun y hy => fun i => le_of_lt (hy i trivial)
    fin_cases k <;> fin_cases i <;> norm_num [smoothIncomeData]
  · intro k y _ hle hne
    refine (smoothExample_tangent _ hne).trans_le ?_
    have hc : ∀ c : ℝ, c < 1 → (y 0 - smoothIncomeData.x k 0) + (y 1 - smoothIncomeData.x k 1) ≤ 0 →
        (2 - c) * (y 0 - smoothIncomeData.x k 0) + (2 - c) * (y 1 - smoothIncomeData.x k 1) ≤ 0 :=
      fun c h1 h2 => by nlinarith
    have hsum : (y 0 - smoothIncomeData.x k 0) + (y 1 - smoothIncomeData.x k 1) ≤ 0 := by
      simp only [smoothIncomeData, dotProduct, Fin.sum_univ_two] at hle ⊢
      norm_num at hle
      linarith
    have h01 : smoothIncomeData.x k 0 = smoothIncomeData.x k 1 := by
      fin_cases k <;> norm_num [smoothIncomeData]
    have h1 := (abs_lt.1 (strongGrad_abs_lt (smoothIncomeData.x k) 1)).2
    have h2 := hc _ h1 hsum
    have h3 : strongGrad (smoothIncomeData.x k) 0 = strongGrad (smoothIncomeData.x k) 1 := by
      simp only [strongGrad, h01]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, h3]
    linarith
  · rintro ⟨-, h⟩
    have := congrFun ((h 0 1).2 rfl) 0
    norm_num [smoothIncomeData] at this

/-- Two observations of the bundle `(1, 0)`, at the prices `(1, 1)` and `(1, 2)`; both incomes are
one. -/
def smoothBoundaryData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x _ := ![1, 0]
  p k := if k = 0 then ![1, 1] else ![1, 2]
  mem _ := Set.mem_Ici.2 fun i => by fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- With incomes normalised to one the printed condition is still not necessary when bundles may lie
on the boundary of the consumption space. -/
theorem theorem_3_13_printed_false_boundary :
    ∃ D : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)), (∀ k, D.p k ⬝ᵥ D.x k = 1) ∧
      (∃ u : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) u ∧ D.UtilityStronglyRationalizes u) ∧
      ¬ (D.SARP ∧ ∀ k l, D.x k = D.x l ↔ D.p k = D.p l) := by
  refine ⟨smoothBoundaryData, fun k => ?_, ⟨smoothExample ![3, 2], smoothExample_contDiff _,
    (smoothExample_strictMono fun i => by fin_cases i <;> norm_num).strictMonoOn _,
    (smoothExample_strictConcave _).subset (Set.subset_univ _) (convex_Ici 0), ?_⟩, ?_⟩
  · fin_cases k <;> norm_num [smoothBoundaryData, dotProduct, Fin.sum_univ_two]
  · intro k y hy hle hne
    refine (smoothExample_tangent _ hne).trans_le ?_
    have h0 : 0 ≤ y 1 := hy 1
    have hsum : y 0 + y 1 ≤ 1 := by
      fin_cases k <;> norm_num [smoothBoundaryData, dotProduct, Fin.sum_univ_two] at hle <;>
        linarith
    have h1 := (abs_lt.1 (strongGrad_abs_lt (smoothBoundaryData.x k) 0)).2
    have h2 : strongGrad (smoothBoundaryData.x k) 1 = 0 := by
      simp [strongGrad, smoothBoundaryData]
    have h3 : smoothBoundaryData.x k 0 = 1 := by simp [smoothBoundaryData]
    have h4 : smoothBoundaryData.x k 1 = 0 := by simp [smoothBoundaryData]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, h2, h3, h4, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith
  · rintro ⟨-, h⟩
    have := congrFun ((h 0 1).1 rfl) 1
    norm_num [smoothBoundaryData] at this

/-- The data of Figure 3.4(a): the bundle `(1, 1)` is bought at the prices `(1, 2)` and `(2, 1)`. -/
def smoothKinkData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x _ := ![1, 1]
  p k := if k = 0 then ![1, 2] else ![2, 1]
  mem _ := Set.mem_Ici.2 fun i => by fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- Figure 3.4(a), p. 50: the data are strongly rationalized by a strictly concave and strictly
increasing utility, but any concave and strictly increasing utility that rationalizes them has a
kink at the observed bundle. -/
theorem claim_3_2_1_kink :
    (∃ u : (Fin 2 → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      smoothKinkData.UtilityStronglyRationalizes u) ∧
    ∀ u : (Fin 2 → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u → StrictMonoOn u (Set.Ici 0) →
      smoothKinkData.UtilityRationalizes u → ¬ DifferentiableAt ℝ u ![1, 1] := by
  constructor
  · have h : smoothKinkData.SARP := by
      rintro x y hxy ⟨⟨k, rfl, -⟩, hne⟩
      rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
      · exact hne rfl
      · exact hne rfl
    obtain ⟨u, h1, h2, h3, h4⟩ := theorem_3_12_whole_space smoothKinkData h
    exact ⟨u, h1, h2, h3, fun k y _ => h4 k y⟩
  · intro u hu hm hr hd
    have hint : smoothKinkData.x 0 ∈ interior (Set.Ici (0 : Fin 2 → ℝ)) := by
      rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ))
        Set.finite_univ fun i _ => Ioi_mem_nhds ?_) fun y hy => fun i => le_of_lt (hy i trivial)
      fin_cases i <;> norm_num [smoothKinkData]
    obtain ⟨c, -, hc⟩ :=
      theorem_3_13_necessity smoothKinkData hu hm hr (k := 0) (l := 1) hint hd rfl
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    norm_num [smoothKinkData] at h0 h1
    linarith

/-- Two observations with different bundles, prices `(1, 2) / 4` and `(2, 1) / 4` and incomes one:
an instance of the hypotheses of Theorems 3.12 and 3.13. -/
noncomputable def smoothInstanceData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k = 0 then ![2, 1] else ![1, 2]
  p k := if k = 0 then ![1 / 4, 1 / 2] else ![1 / 2, 1 / 4]
  mem k := by
    refine Set.mem_Ici.2 fun i => ?_
    fin_cases k <;> fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- The assumptions of Theorems 3.12 and 3.13 hold together for data with two different bundles. -/
theorem smooth_instance :
    IsConsumptionSpace (Set.Ici (0 : Fin 2 → ℝ)) ∧ Convex ℝ (Set.Ici (0 : Fin 2 → ℝ)) ∧
      (∀ k, smoothInstanceData.x k ∈ interior (Set.Ici 0)) ∧
      (∀ k, smoothInstanceData.p k ⬝ᵥ smoothInstanceData.x k = 1) ∧
      smoothInstanceData.x 0 ≠ smoothInstanceData.x 1 ∧ smoothInstanceData.SARP ∧
      ∀ k l, smoothInstanceData.x k = smoothInstanceData.x l ↔
        smoothInstanceData.p k = smoothInstanceData.p l := by
  have hx : smoothInstanceData.x 0 ≠ smoothInstanceData.x 1 := fun h => by
    have := congrFun h 0
    norm_num [smoothInstanceData] at this
  have hp : smoothInstanceData.p 0 ≠ smoothInstanceData.p 1 := fun h => by
    have := congrFun h 0
    norm_num [smoothInstanceData] at this
  have hkl : ∀ k l, smoothInstanceData.p k ⬝ᵥ smoothInstanceData.x l ≤
      smoothInstanceData.p k ⬝ᵥ smoothInstanceData.x k → k = l := by
    intro k l h
    fin_cases k <;> fin_cases l <;>
      first | rfl | norm_num [smoothInstanceData, dotProduct, Fin.sum_univ_two] at h
  refine ⟨strong_orthant _, convex_Ici 0, fun k => ?_, fun k => ?_, hx, ?_, fun k l => ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ))
      Set.finite_univ fun i _ => Ioi_mem_nhds ?_) fun y hy => fun i => le_of_lt (hy i trivial)
    fin_cases k <;> fin_cases i <;> norm_num [smoothInstanceData]
  · fin_cases k <;> norm_num [smoothInstanceData, dotProduct, Fin.sum_univ_two]
  · rintro x y hxy ⟨⟨k, rfl, hk⟩, hne⟩
    rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
    · exact hne rfl
    · exact hne (by rw [hkl k j hk])
  · fin_cases k <;> fin_cases l <;> simp [hx, hp, hx.symm, hp.symm]

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A concave budget function for a general budget set

An auxiliary result for Theorem 3.14 of Chambers and Echenique, *Revealed Preference Theory*,
p. 51 (Matzkin), which the book states without proof.

Let `X` be a product of intervals, `B ⊆ X` a bounded budget whose complement `C` in `X` is convex,
relatively open and upward closed, and let `x ∈ B` be such that every larger bundle is in `C`. For
finitely many points of `C` there is a function that is a minimum of finitely many affine functions
with strictly positive slopes, vanishes at `x`, is nonpositive on `B` and is positive at the given
points (`strong_budget_function`). It takes the place of `p · (y - x)` in the proof of Theorem 3.12.

The affine functions are found by the theorem of the alternative and compactness: of the set of
directions near `x`, and of `B` away from `x`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Finitely many vectors either have a common strictly positive functional that is strictly
positive on all of them, or some nontrivial nonnegative combination of them is nonpositive. -/
theorem strong_positive_alternative {J : Type*} [Fintype J] (w : J → ι → ℝ) :
    (∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ w j) ∨
      ∃ a : J → ℝ, (∀ j, 0 ≤ a j) ∧ 0 < ∑ j, a j ∧ ∀ i, ∑ j, a j * w j i ≤ 0 := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h := (motzkin_strict_weak (Sum.elim (fun i : ι => Pi.single i (1 : ℝ)) w)
    (fun (l : Empty) => l.elim)).2 (by
      rintro ⟨η, μ, hη, -, ⟨i₀, hi₀⟩, h0⟩
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero] at h0
      have hs : ∀ k, ∑ i, η (Sum.inl i) * (Pi.single i (1 : ℝ) : ι → ℝ) k = η (Sum.inl k) := by
        intro k
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm])
          (fun hk => absurd (Finset.mem_univ k) hk)]
        simp
      simp only [hs] at h0
      refine h2 ⟨fun j => η (Sum.inr j), fun j => hη _, ?_, fun i => ?_⟩
      · refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hη _) fun hz => ?_
        have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hη (Sum.inr j)).1 hz.symm
        rcases i₀ with i | j
        · have := h0 i
          rw [Finset.sum_eq_zero fun j hj => by rw [hz' j hj, zero_mul], add_zero] at this
          exact hi₀.ne' this
        · exact hi₀.ne' (hz' j (Finset.mem_univ j))
      · linarith [h0 i, hη (Sum.inl i)])
  obtain ⟨p, hp, -⟩ := h
  refine h1 ⟨p, fun i => ?_, fun j => ?_⟩
  · simpa using hp (Sum.inl i)
  · rw [dotProduct_comm]
    exact hp (Sum.inr j)

omit [Fintype ι] in
/-- The segment from `x` to a point of `C` lies in `C` except for `x`. -/
theorem strong_segment {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcl : IsClosed (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {w : ι → ℝ} (hw : w ∈ C) {s : ℝ}
    (h0 : 0 < s) (h1 : s ≤ 1) : (1 - s) • x + s • w ∈ C := by
  classical
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hw
  obtain ⟨i, hi⟩ : ∃ i, x i < w i := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    exact hxC (hup w hw x hx hn)
  have hr : 0 < (1 - s) / s := div_pos (sub_pos.2 h1) h0
  have hc : Continuous fun d : ℝ => w - (((1 - s) / s) * d) • Pi.single i (1 : ℝ) := by fun_prop
  have hB : ∀ᶠ d in 𝓝 (0 : ℝ),
      w - (((1 - s) / s) * d) • Pi.single i (1 : ℝ) ∉ Set.univ.pi I \ C := by
    refine (hc.tendsto 0).eventually (hcl.isOpen_compl.mem_nhds ?_)
    simpa using fun _ => hw
  have hc2 : Continuous fun d : ℝ => w i - ((1 - s) / s) * d := by fun_prop
  have h2 : ∀ᶠ d in 𝓝 (0 : ℝ), x i < w i - ((1 - s) / s) * d :=
    (hc2.tendsto 0).eventually (lt_mem_nhds (by simpa using hi))
  obtain ⟨d, ⟨⟨hd1, hd2⟩, hd3⟩, hd0⟩ := (((hB.and h2).and (Iio_mem_nhds (sub_pos.2 hi))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
  have hd0 : 0 < d := hd0
  have hd3 : d < w i - x i := hd3
  have hxi := hx i trivial
  have hwi := hCX hw i trivial
  have hx' : x + d • Pi.single i (1 : ℝ) ∈ C := by
    refine hex _ (fun j _ => ?_) ?_
    · by_cases hj : j = i
      · subst hj
        simpa using (hI j).out hxi hwi ⟨by linarith, by linarith⟩
      · simpa [hj] using hx j trivial
    · refine lt_add_of_pos_right x (Pi.lt_def.2 ⟨fun j => ?_, i, by simpa using hd0⟩)
      by_cases hj : j = i
      · subst hj
        simpa using hd0.le
      · simp [hj]
  have hw' : w - (((1 - s) / s) * d) • Pi.single i (1 : ℝ) ∈ C := by
    by_contra hn
    refine hd1 ⟨fun j _ => ?_, hn⟩
    by_cases hj : j = i
    · subst hj
      have := mul_pos hr hd0
      simpa using (hI j).out hxi hwi ⟨hd2.le, by linarith⟩
    · simpa [hj] using hCX hw j trivial
  have h3 := hconv hx' hw' (sub_pos.2 h1).le h0.le (by ring)
  convert h3 using 1
  have h4 : s * ((1 - s) / s * d) = (1 - s) * d := by
    field_simp
  rw [smul_add, smul_sub, smul_smul, smul_smul, h4]
  abel

omit [Fintype ι] in
/-- A bundle that dominates a mixture of `x` and points of `C` is in `C`, unless it is `x`. -/
theorem strong_dominating {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcl : IsClosed (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Fintype J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) {a₀ : ℝ} {a : J → ℝ} (ha₀ : 0 ≤ a₀) (ha : ∀ j, 0 ≤ a j)
    (hs : 0 < a₀ + ∑ j, a j) {y : ι → ℝ} (hy : y ∈ Set.univ.pi I) (hne : y ≠ x ∨ a₀ = 0)
    (hle : ∀ i, a₀ * x i + ∑ j, a j * z j i ≤ (a₀ + ∑ j, a j) * y i) : y ∈ C := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ha j).eq_or_lt with hA | hA
  · rw [← hA, add_zero] at hs hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).1 hA.symm
    refine hex y hy (lt_of_le_of_ne (fun i => ?_) (hne.resolve_right hs.ne').symm)
    have := hle i
    rw [Finset.sum_eq_zero fun j hj => by rw [h0 j hj, zero_mul], add_zero] at this
    exact le_of_mul_le_mul_left this hs
  · set A := ∑ j, a j with hAd
    have hzb : ∑ j, (a j / A) • z j ∈ C := by
      refine hconv.sum_mem (fun j _ => div_nonneg (ha j) hA.le) ?_ fun j _ => hz j
      rw [← Finset.sum_div, div_self hA.ne']
    have hv := strong_segment hI hCX hconv hcl hup hx hxC hex hzb (s := A / (a₀ + A))
      (div_pos hA hs) ((div_le_one hs).2 (by linarith))
    refine hup _ hv y hy fun i => ?_
    have h1 : (∑ j, (a j / A) • z j) i = (∑ j, a j * z j i) / A := by
      rw [Finset.sum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, smul_eq_mul]
        ring
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
    have h2 : (1 - A / (a₀ + A)) * x i + A / (a₀ + A) * ((∑ j, a j * z j i) / A) =
        (a₀ * x i + ∑ j, a j * z j i) / (a₀ + A) := by
      field_simp
      ring
    rw [h2, div_le_iff₀ hs]
    linarith [hle i]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem strong_pos_lower {A : Type*} {F : Set A} (hF : F.Finite) {f : A → ℝ}
    (hf : ∀ a ∈ F, 0 < f a) : ∃ m > (0 : ℝ), ∀ a ∈ F, m ≤ f a := by
  have h : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ a ∈ F, m < f a := (eventually_all_finite hF).2 fun a ha =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hf a ha))
  obtain ⟨m, hm, hm0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨m, hm0, fun a ha => (hm a ha).le⟩

/-- In a product of intervals the directions that can be followed from `x` at all can be followed
for a common distance. -/
theorem strong_step {ι : Type*} [Finite ι] {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    {x : ι → ℝ} (hx : x ∈ Set.univ.pi I) : ∃ r > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ ≤ r →
      ∀ d : ι → ℝ, (∀ i, |d i| ≤ 1) → ∀ t : ℝ, 0 < t →
        x + t • d ∈ Set.univ.pi I → x + τ • d ∈ Set.univ.pi I := by
  have h1 : ∀ i, ∃ r > (0 : ℝ), ∀ b ∈ I i, x i < b → x i + r ∈ I i := by
    intro i
    by_cases h : ∃ b ∈ I i, x i < b
    · obtain ⟨b, hb, hlt⟩ := h
      exact ⟨b - x i, sub_pos.2 hlt, fun _ _ _ => by simpa using hb⟩
    · exact ⟨1, one_pos, fun b hb hlt => absurd ⟨b, hb, hlt⟩ h⟩
  have h2 : ∀ i, ∃ r > (0 : ℝ), ∀ b ∈ I i, b < x i → x i - r ∈ I i := by
    intro i
    by_cases h : ∃ b ∈ I i, b < x i
    · obtain ⟨b, hb, hlt⟩ := h
      exact ⟨x i - b, sub_pos.2 hlt, fun _ _ _ => by simpa using hb⟩
    · exact ⟨1, one_pos, fun b hb hlt => absurd ⟨b, hb, hlt⟩ h⟩
  choose r₁ hr₁ h1 using h1
  choose r₂ hr₂ h2 using h2
  obtain ⟨r, hr, hle⟩ := strong_pos_lower (Set.finite_univ (α := ι))
    (f := fun i => min (r₁ i) (r₂ i)) fun i _ => lt_min (hr₁ i) (hr₂ i)
  refine ⟨r, hr, fun τ h0 hτ d hd t ht hxt i _ => ?_⟩
  have hi := hle i trivial
  have hr1 : r ≤ r₁ i := hi.trans (min_le_left _ _)
  have hr2 : r ≤ r₂ i := hi.trans (min_le_right _ _)
  have hb := hxt i trivial
  have hdi := abs_le.1 (hd i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
  rcases lt_trichotomy (d i) 0 with h | h | h
  · refine (hI i).out (h2 i _ hb (by nlinarith)) (hx i trivial) ⟨?_, ?_⟩ <;> nlinarith
  · simpa [h] using hx i trivial
  · refine (hI i).out (hx i trivial) (h1 i _ hb (by nlinarith)) ⟨?_, ?_⟩ <;> nlinarith

/-- Finitely many slopes suffice for all bundles of `B` near `x`. -/
theorem strong_local_slopes {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcl : IsClosed (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Finite J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) :
    ∃ F : Set (ι → ℝ), F.Finite ∧ (∀ p ∈ F, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - x)) ∧
      ∃ r > (0 : ℝ), ∀ d ∈ Metric.sphere (0 : ι → ℝ) 1, ∀ t : ℝ, 0 < t → t < r →
        x + t • d ∈ Set.univ.pi I \ C → ∃ p ∈ F, p ⬝ᵥ d < 0 := by
  cases nonempty_fintype J
  obtain ⟨r₀, hr₀, hstep⟩ := strong_step hI hx
  refine (isCompact_sphere (0 : ι → ℝ) 1).induction_on
    (p := fun S => ∃ F : Set (ι → ℝ), F.Finite ∧
      (∀ p ∈ F, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - x)) ∧
      ∃ r > (0 : ℝ), ∀ d ∈ S, ∀ t : ℝ, 0 < t → t < r →
        x + t • d ∈ Set.univ.pi I \ C → ∃ p ∈ F, p ⬝ᵥ d < 0) ?_ ?_ ?_ ?_
  · exact ⟨∅, Set.finite_empty, fun p hp => absurd hp (Set.notMem_empty p), 1, one_pos,
      fun d hd => absurd hd (Set.notMem_empty d)⟩
  · rintro S T hST ⟨F, h1, h2, r, h3, h4⟩
    exact ⟨F, h1, h2, r, h3, fun d hd => h4 d (hST hd)⟩
  · rintro S T ⟨F, h1, h2, r, h3, h4⟩ ⟨F', h1', h2', r', h3', h4'⟩
    refine ⟨F ∪ F', h1.union h1', fun p hp => hp.elim (h2 p) (h2' p), min r r', lt_min h3 h3',
      fun d hd t ht htr hxt => ?_⟩
    rcases hd with hd | hd
    · obtain ⟨p, hp, h⟩ := h4 d hd t ht (htr.trans_le (min_le_left _ _)) hxt
      exact ⟨p, Or.inl hp, h⟩
    · obtain ⟨p, hp, h⟩ := h4' d hd t ht (htr.trans_le (min_le_right _ _)) hxt
      exact ⟨p, Or.inr hp, h⟩
  · intro d hd
    rcases strong_positive_alternative
      (fun o : Option J => o.elim (-d) fun j => z j - x) with ⟨p, hp, hw⟩ | ⟨a, ha, hs, hle⟩
    · have hpd : p ⬝ᵥ d < 0 := by simpa using hw none
      have hc : Continuous fun e : ι → ℝ => p ⬝ᵥ e :=
        Continuous.dotProduct continuous_const continuous_id
      refine ⟨{e | p ⬝ᵥ e < 0}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt hc continuous_const).mem_nhds hpd), {p}, Set.finite_singleton p, ?_, 1,
        one_pos, fun e he _ _ _ _ => ⟨p, rfl, he⟩⟩
      rintro _ rfl
      exact ⟨hp, fun j => hw (some j)⟩
    · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Pi.neg_apply,
        Pi.sub_apply] at hs hle
      have hsum : ∀ i, ∑ j, a (some j) * (z j i - x i) =
          ∑ j, a (some j) * z j i - (∑ j, a (some j)) * x i := by
        intro i
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [hsum] at hle
      set A := ∑ j, a (some j) with hA
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => ha _
      rcases (ha none).eq_or_lt with h0 | h0
      · refine absurd ?_ hxC
        rw [← h0, zero_add] at hs
        refine strong_dominating hI hCX hconv hcl hup hx hxC hex hz (a₀ := 0)
          (a := fun j => a (some j)) le_rfl (fun j => ha _) (by simpa using hs) hx (Or.inr rfl)
          fun i => ?_
        have := hle i
        rw [← h0] at this
        rw [← hA]
        linarith
      set g := a none with hg
      set τ := min r₀ (g / (g + A)) with hτ
      have hgA : 0 < g + A := by linarith
      have hτ0 : 0 < τ := lt_min hr₀ (div_pos h0 hgA)
      have hτ1 : τ * A ≤ g := by
        have h1 : τ * (g + A) ≤ g := (le_div_iff₀ hgA).1 (min_le_right _ _)
        nlinarith [mul_pos hτ0 h0]
      have hd1 : ∀ e ∈ Metric.sphere (0 : ι → ℝ) 1, ∀ i, |e i| ≤ 1 := by
        intro e he i
        have h1 := norm_le_pi_norm e i
        rw [mem_sphere_zero_iff_norm.1 he] at h1
        simpa using h1
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp at hd
      have hnot : x + τ • d ∉ Set.univ.pi I \ C := by
        rintro ⟨hX, hC⟩
        have hsc : ∑ j, τ / g * a (some j) = τ / g * A := by rw [hA, Finset.mul_sum]
        have h1 : 1 - τ / g * A + ∑ j, τ / g * a (some j) = 1 := by rw [hsc]; ring
        have h2 : τ / g * A ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one h0]
          exact hτ1
        refine hC (strong_dominating hI hCX hconv hcl hup hx hxC hex hz (a₀ := 1 - τ / g * A)
          (a := fun j => τ / g * a (some j)) (by linarith)
          (fun j => mul_nonneg (div_pos hτ0 h0).le (ha _)) (by rw [h1]; exact one_pos) hX
          (Or.inl fun h => ?_) fun i => ?_)
        · exact smul_ne_zero hτ0.ne' hd0 (add_eq_left.1 h)
        · rw [h1, one_mul]
          have h3 : ∑ j, τ / g * a (some j) * z j i = τ / g * ∑ j, a (some j) * z j i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h4 := mul_le_mul_of_nonneg_left (hle i) (div_pos hτ0 h0).le
          have h5 : τ / g * (g * -d i) = -(τ * d i) := by field_simp
          rw [mul_zero, mul_add, h5] at h4
          rw [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
      have hc : Continuous fun e : ι → ℝ => x + τ • e := by fun_prop
      refine ⟨{e | x + τ • e ∉ Set.univ.pi I \ C} ∩ Metric.sphere 0 1,
        inter_mem (mem_nhdsWithin_of_mem_nhds
          ((hc.tendsto d).eventually (hcl.isOpen_compl.mem_nhds hnot))) self_mem_nhdsWithin,
        ∅, Set.finite_empty, fun p hp => absurd hp (Set.notMem_empty p), τ, hτ0,
        fun e he t ht htτ hxt => ?_⟩
      have h1 := hstep τ hτ0.le (min_le_left _ _) e (hd1 e he.2) t ht hxt.1
      have h2 : x + τ • e ∈ C := by
        by_contra hn
        exact he.1 ⟨h1, hn⟩
      have h3 := strong_segment hI hCX hconv hcl hup hx hxC hex h2 (s := t / τ) (div_pos ht hτ0)
        ((div_le_one hτ0).2 htτ.le)
      refine absurd ?_ hxt.2
      convert h3 using 1
      have h4 : t / τ * τ = t := div_mul_cancel₀ _ hτ0.ne'
      rw [smul_add, smul_smul, h4]
      module

/-- The budget function when the budget `B = X \ C` is compact. -/
theorem strong_compact_budget {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcomp : IsCompact (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Finite J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) :
    ∃ g : (ι → ℝ) → ℝ, ConcaveOn ℝ Set.univ g ∧ Continuous g ∧
      (∃ m > (0 : ℝ), ∀ y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ g y' - g y) ∧ g x = 0 ∧
      (∀ y ∈ Set.univ.pi I \ C, g y ≤ 0) ∧ ∀ j, 0 < g (z j) := by
  cases nonempty_fintype J
  have hcl := hcomp.isClosed
  obtain ⟨p₀, hp₀, hpz⟩ : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - x) := by
    refine (strong_positive_alternative fun j => z j - x).resolve_right ?_
    rintro ⟨a, ha, hs, hle⟩
    refine hxC (strong_dominating hI hCX hconv hcl hup hx hxC hex hz (a₀ := 0) le_rfl ha
      (by simpa using hs) hx (Or.inr rfl) fun i => ?_)
    have h1 : ∑ j, a j * (z j - x) i = ∑ j, a j * z j i - (∑ j, a j) * x i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring
    have := hle i
    rw [h1] at this
    linarith
  obtain ⟨F, hF, hFp, r, hr, hloc⟩ := strong_local_slopes hI hCX hconv hcl hup hx hxC hex hz
  obtain ⟨Q, hQ, hQv, hQB⟩ : ∃ Q : Set ((ι → ℝ) × ℝ), Q.Finite ∧
      (∀ q ∈ Q, (∀ i, 0 < q.1 i) ∧ q.2 ≤ q.1 ⬝ᵥ x ∧ ∀ j, q.2 < q.1 ⬝ᵥ z j) ∧
      ∀ y ∈ Set.univ.pi I \ C, ∃ q ∈ Q, q.1 ⬝ᵥ y ≤ q.2 := by
    refine hcomp.induction_on (p := fun S => ∃ Q : Set ((ι → ℝ) × ℝ), Q.Finite ∧
      (∀ q ∈ Q, (∀ i, 0 < q.1 i) ∧ q.2 ≤ q.1 ⬝ᵥ x ∧ ∀ j, q.2 < q.1 ⬝ᵥ z j) ∧
      ∀ y ∈ S, ∃ q ∈ Q, q.1 ⬝ᵥ y ≤ q.2) ?_ ?_ ?_ ?_
    · exact ⟨∅, Set.finite_empty, fun p hp => absurd hp (Set.notMem_empty p),
        fun d hd => absurd hd (Set.notMem_empty d)⟩
    · rintro S T hST ⟨Q, h1, h2, h3⟩
      exact ⟨Q, h1, h2, fun y hy => h3 y (hST hy)⟩
    · rintro S T ⟨Q, h1, h2, h3⟩ ⟨Q', h1', h2', h3'⟩
      refine ⟨Q ∪ Q', h1.union h1', fun q hq => hq.elim (h2 q) (h2' q), fun y hy => ?_⟩
      rcases hy with hy | hy
      · obtain ⟨q, hq, h⟩ := h3 y hy
        exact ⟨q, Or.inl hq, h⟩
      · obtain ⟨q, hq, h⟩ := h3' y hy
        exact ⟨q, Or.inr hq, h⟩
    · intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨Metric.ball y r ∩ (Set.univ.pi I \ C),
          inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr)) self_mem_nhdsWithin,
          (fun p => (p, p ⬝ᵥ y)) '' insert p₀ F, (hF.insert p₀).image _, ?_, fun v hv => ?_⟩
        · rintro _ ⟨p, hp, rfl⟩
          have hp' : (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - y) := by
            rcases hp with rfl | hp
            · exact ⟨hp₀, hpz⟩
            · exact hFp p hp
          refine ⟨hp'.1, le_rfl, fun j => ?_⟩
          have := hp'.2 j
          rw [dotProduct_sub] at this
          simp only
          linarith
        · by_cases hvy : v = y
          · exact ⟨_, ⟨p₀, Or.inl rfl, rfl⟩, by rw [hvy]⟩
          · have hn : 0 < ‖v - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hvy)
            have hv1 : v = y + ‖v - y‖ • (‖v - y‖⁻¹ • (v - y)) := by
              rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel]
            obtain ⟨p, hp, hlt⟩ := hloc (‖v - y‖⁻¹ • (v - y))
              (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ hn.ne'])
              ‖v - y‖ hn (by simpa [dist_eq_norm] using hv.1) (by rw [← hv1]; exact hv.2)
            refine ⟨_, ⟨p, Or.inr hp, rfl⟩, ?_⟩
            rw [dotProduct_smul, smul_eq_mul, dotProduct_sub] at hlt
            have := neg_of_mul_neg_right hlt (inv_nonneg.2 hn.le)
            simp only
            linarith
      · obtain ⟨p, hp, hw⟩ : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
            ∀ o : Option J, 0 < p ⬝ᵥ (o.elim (x - y) fun j => z j - y) := by
          refine (strong_positive_alternative _).resolve_right ?_
          rintro ⟨a, ha, hs, hle⟩
          simp only [Fintype.sum_option, Option.elim_none, Option.elim_some,
            Pi.sub_apply] at hs hle
          refine hy.2 (strong_dominating hI hCX hconv hcl hup hx hxC hex hz (ha none)
            (fun j => ha (some j)) hs hy.1 (Or.inl hyx) fun i => ?_)
          have h1 : ∑ j, a (some j) * (z j i - y i) =
              ∑ j, a (some j) * z j i - (∑ j, a (some j)) * y i := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          have := hle i
          rw [h1] at this
          linarith
        obtain ⟨m, hm, hle⟩ := strong_pos_lower (Set.finite_univ (α := Option J))
          (f := fun o => p ⬝ᵥ (o.elim (x - y) fun j => z j - y)) fun o _ => hw o
        have hc : Continuous fun v : ι → ℝ => p ⬝ᵥ v :=
          Continuous.dotProduct continuous_const continuous_id
        refine ⟨{v | p ⬝ᵥ v < p ⬝ᵥ y + m / 2}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt hc continuous_const).mem_nhds (by simpa using hm)),
          {(p, p ⬝ᵥ y + m / 2)}, Set.finite_singleton _, ?_, fun v hv => ⟨_, rfl, le_of_lt hv⟩⟩
        rintro _ rfl
        refine ⟨hp, ?_, fun j => ?_⟩
        · have := hle none trivial
          simp only [Option.elim_none, dotProduct_sub] at this
          simp only
          linarith
        · have := hle (some j) trivial
          simp only [Option.elim_some, dotProduct_sub] at this
          simp only
          linarith
  obtain ⟨q₀, hq₀, hq₀x⟩ := hQB x ⟨hx, hxC⟩
  have hne : hQ.toFinset.Nonempty := ⟨q₀, hQ.mem_toFinset.2 hq₀⟩
  let g : (ι → ℝ) → ℝ := fun y => hQ.toFinset.inf' hne fun q => q.1 ⬝ᵥ y - q.2
  have hgle : ∀ q ∈ Q, ∀ y, g y ≤ q.1 ⬝ᵥ y - q.2 := fun q hq y =>
    Finset.inf'_le (fun q : (ι → ℝ) × ℝ => q.1 ⬝ᵥ y - q.2) (hQ.mem_toFinset.2 hq)
  have hgex : ∀ y, ∃ q ∈ Q, g y = q.1 ⬝ᵥ y - q.2 := fun y =>
    let ⟨q, hq, h⟩ := Finset.exists_mem_eq_inf' hne fun q : (ι → ℝ) × ℝ => q.1 ⬝ᵥ y - q.2
    ⟨q, hQ.mem_toFinset.1 hq, h⟩
  refine ⟨g, ⟨convex_univ, fun y _ v _ a b ha hb hab => ?_⟩, ?_, ?_, ?_, fun y hy => ?_,
    fun j => ?_⟩
  · obtain ⟨q, hq, h⟩ := hgex (a • y + b • v)
    rw [h, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hgle q hq y) ha
    have h2 := mul_le_mul_of_nonneg_left (hgle q hq v) hb
    obtain rfl : b = 1 - a := by linarith
    linarith
  · exact Continuous.finset_inf'_apply _ fun q _ =>
      (Continuous.dotProduct continuous_const continuous_id).sub continuous_const
  · obtain ⟨m, hm, hle⟩ := strong_pos_lower (hQ.prod (Set.finite_univ (α := ι)))
      (f := fun a : ((ι → ℝ) × ℝ) × ι => a.1.1 a.2) fun a ha => (hQv a.1 ha.1).1 a.2
    refine ⟨m, hm, fun y y' hyy => ?_⟩
    obtain ⟨q, hq, h⟩ := hgex y'
    have h1 : m * ∑ i, (y' i - y i) ≤ q.1 ⬝ᵥ (y' - y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hle (q, i) ⟨hq, trivial⟩) (sub_nonneg.2 (hyy i))
    rw [dotProduct_sub] at h1
    linarith [hgle q hq y]
  · refine le_antisymm ((hgle q₀ hq₀ x).trans (by linarith)) (Finset.le_inf' _ _ fun q hq => ?_)
    linarith [(hQv q (hQ.mem_toFinset.1 hq)).2.1]
  · obtain ⟨q, hq, h⟩ := hQB y hy
    linarith [hgle q hq y]
  · obtain ⟨q, hq, h⟩ := hgex (z j)
    rw [h]
    linarith [(hQv q hq).2.2 j]

/-- **The budget function.** `X` is a bounded product of intervals and `C` the complement of the
budget in `X`: it is convex, upward closed, relatively open, and contains every bundle larger than
`x`. The function is nonpositive on the budget, zero at `x` and positive at given points of `C`. -/
theorem strong_budget_function {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    (hbd : ∀ i, Bornology.IsBounded (I i)) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C)
    (hcl : ∃ F : Set (ι → ℝ), IsClosed F ∧ Set.univ.pi I \ C = Set.univ.pi I ∩ F)
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Finite J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) :
    ∃ g : (ι → ℝ) → ℝ, ConcaveOn ℝ Set.univ g ∧ Continuous g ∧
      (∃ m > (0 : ℝ), ∀ y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ g y' - g y) ∧ g x = 0 ∧
      (∀ y ∈ Set.univ.pi I \ C, g y ≤ 0) ∧ ∀ j, 0 < g (z j) := by
  cases nonempty_fintype J
  obtain ⟨F, hF, hBF⟩ := hcl
  let I' : ι → Set ℝ := fun i => closure (I i)
  have hI' : ∀ i, (I' i).OrdConnected := fun i => (hI i).convex.closure.ordConnected
  have hsub : Set.univ.pi I ⊆ Set.univ.pi I' := fun y hy i _ => subset_closure (hy i trivial)
  let C' : Set (ι → ℝ) := {w | w ∈ Set.univ.pi I' ∧ ∃ c ∈ C, c ≤ w}
  have hin : ∀ c ∈ C, c ∈ C' := fun c hc => ⟨hsub (hCX hc), c, hc, le_rfl⟩
  have hout : ∀ y ∈ Set.univ.pi I, y ∈ C' → y ∈ C := fun y hy ⟨_, c, hc, hle⟩ => hup c hc y hy hle
  have hopen : ∀ c ∈ C, ∃ r > (0 : ℝ), ∀ w ∈ Set.univ.pi I', (∀ i, c i - r < w i) → w ∈ C' := by
    intro c hc
    have hcF : c ∉ F := fun h => (hBF.ge ⟨hCX hc, h⟩).2 hc
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl c hcF
    have h1 : ∀ i, ∃ r > (0 : ℝ), ∀ v ∈ I' i, c i - r < v → v < c i → v ∈ I i := by
      intro i
      by_cases h : ∃ a ∈ I i, a < c i
      · obtain ⟨a, ha, hlt⟩ := h
        exact ⟨c i - a, sub_pos.2 hlt, fun v _ h1 h2 =>
          (hI i).out ha (hCX hc i trivial) ⟨by linarith, h2.le⟩⟩
      · refine ⟨1, one_pos, fun v hv _ h2 => absurd h2 (not_lt.2 ?_)⟩
        exact closure_minimal (t := Set.Ici (c i))
          (fun a ha => not_lt.1 fun hlt => h ⟨a, ha, hlt⟩) isClosed_Ici hv
    choose ρ hρ h1 using h1
    obtain ⟨r, hr, hle⟩ := strong_pos_lower (Set.finite_univ (α := ι)) (f := ρ) fun i _ => hρ i
    refine ⟨min r e, lt_min hr he, fun w hw hlt => ⟨hw, c ⊓ w, ?_, inf_le_right⟩⟩
    have h2 : c ⊓ w ∈ Set.univ.pi I := by
      intro i _
      rcases le_or_gt (c i) (w i) with h | h
      · simpa [h] using hCX hc i trivial
      · have h3 : min r e ≤ ρ i := (min_le_left _ _).trans (hle i trivial)
        simpa [h.le] using h1 i (w i) (hw i trivial) (by linarith [hlt i]) h
    by_contra hn
    have h3 : c ⊓ w ∈ F := (hBF.le ⟨h2, hn⟩).2
    refine hball ((dist_pi_lt_iff he).2 fun i => ?_) h3
    have h4 := hlt i
    have h5 := min_le_right r e
    rw [Real.dist_eq, abs_lt, Pi.inf_apply]
    rcases le_total (c i) (w i) with h | h
    · rw [inf_eq_left.2 h]
      constructor <;> linarith
    · rw [inf_eq_right.2 h]
      constructor <;> linarith
  choose! ρ hρ hopen using hopen
  have hcompact : IsCompact (Set.univ.pi I' \ C') := by
    have h1 : Set.univ.pi I' \ C' =
        Set.univ.pi I' \ ⋃ c ∈ C, Set.univ.pi fun i => Set.Ioi (c i - ρ c) := by
      ext w
      refine and_congr_right fun hw => not_congr ?_
      simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_Ioi, exists_prop]
      constructor
      · rintro ⟨-, c, hc, hle⟩
        exact ⟨c, hc, fun i _ => by linarith [hle i, hρ c hc]⟩
      · rintro ⟨c, hc, h⟩
        exact hopen c hc w hw fun i => h i trivial
    rw [h1]
    refine (isCompact_univ_pi fun i => (hbd i).isCompact_closure).diff ?_
    exact isOpen_biUnion fun c _ => isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioi
  have hconv' : Convex ℝ C' := by
    rintro v ⟨hv, c, hc, hcv⟩ w ⟨hw, d, hd, hdw⟩ a b ha hb hab
    refine ⟨fun i _ => ?_, a • c + b • d, hconv hc hd ha hb hab,
      add_le_add (smul_le_smul_of_nonneg_left hcv ha) (smul_le_smul_of_nonneg_left hdw hb)⟩
    exact (hI i).convex.closure (hv i trivial) (hw i trivial) ha hb hab
  have hex' : ∀ y ∈ Set.univ.pi I', x < y → y ∈ C' := by
    intro y hy hxy
    obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.1 hxy
    refine ⟨hy, fun i => (x i + y i) / 2, hex _ (fun i _ => ?_) (Pi.lt_def.2 ⟨fun i => ?_, i₀, ?_⟩),
      fun i => ?_⟩
    · rcases (hle i).eq_or_lt with h | h
      · have : (x i + y i) / 2 = x i := by rw [← h]; ring
        rw [this]
        exact hx i trivial
      · obtain ⟨b, hb, hbI⟩ := mem_closure_iff_nhds.1 (hy i trivial) (Set.Ioi ((x i + y i) / 2))
          (Ioi_mem_nhds (by linarith))
        have hb : (x i + y i) / 2 < b := hb
        exact (hI i).out (hx i trivial) hbI ⟨by linarith, hb.le⟩
    · have := hle i
      linarith
    · linarith
    · have := hle i
      linarith
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := strong_compact_budget hI' (C := C') (fun w hw => hw.1)
    hconv' hcompact (fun w hw y hy hle => ⟨hy, hw.2.imp fun c hc => ⟨hc.1, hc.2.trans hle⟩⟩)
    (hsub hx) (fun h => hxC (hout x hx h)) hex' fun j => hin _ (hz j)
  exact ⟨g, h1, h2, h3, h4, fun y hy => h5 y ⟨hsub hy.1, fun h => hy.2 (hout y hy.1 h)⟩, h6⟩

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strong rationalization with general budget sets

Chambers and Echenique, *Revealed Preference Theory*, §3.2.2, pp. 50-51: budget sets whose
complement is convex, and Theorem 3.14 (Matzkin), which the book states without proof.

As printed, for an arbitrary convex and bounded `X`, Theorem 3.14 is false
(`theorem_3_14_printed_false`): on a consumption space with a slanted lower edge the budget may cut
that edge between two observed bundles. It holds when `X` is a product of intervals, for example a
box, and then it is enough that the budgets are bounded (`theorem_3_14`, `theorem_3_14_bounded`).

The book says that budgets `{g ≤ 0}` with `g` convex are a special case. This is false; the
functions have to be (quasi)concave (`claim_3_2_2_convex_printed_false`,
`claim_3_2_2_budget_functions`).
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)

/-- A dataset with **general budget sets** (Chambers-Echenique, pp. 50-51): bundles `x k` chosen
from budgets `B k ⊆ X`, closed in `X`, whose complement in `X` is convex (I) and upward closed (II),
and such that every bundle larger than `x k` is outside `B k` (III). In (II) the book prints `y ∉ z`
for `y ∉ B k`. That `x k` belongs to `B k` is left implicit in the book. -/
structure StrongBudgetData (κ : Type*) {ι : Type*} (X : Set (ι → ℝ)) where
  /-- the chosen bundles -/
  x : κ → ι → ℝ
  /-- the budget sets -/
  B : κ → Set (ι → ℝ)
  mem : ∀ k, x k ∈ B k
  subset : ∀ k, B k ⊆ X
  closed : ∀ k, ∃ F : Set (ι → ℝ), IsClosed F ∧ B k = X ∩ F
  coconvex : ∀ k, Convex ℝ (X \ B k)
  upward : ∀ k, ∀ z ∈ X \ B k, ∀ y ∈ X, z < y → y ∉ B k
  exhaust : ∀ k, ∀ y ∈ X, x k < y → y ∉ B k

namespace StrongBudgetData

variable {κ ι : Type*} {X : Set (ι → ℝ)}

/-- `x ≽ˢ y` for general budgets, p. 51. -/
def Revealed (D : StrongBudgetData κ X) (x y : ι → ℝ) : Prop := ∃ k, x = D.x k ∧ y ∈ D.B k

/-- `x ≻ˢ y` for general budgets, p. 51. -/
def StrongStrict (D : StrongBudgetData κ X) (x y : ι → ℝ) : Prop := D.Revealed x y ∧ x ≠ y

/-- SARP for general budgets, p. 51. -/
def SARP (D : StrongBudgetData κ X) : Prop := AcyclicPair D.Revealed D.StrongStrict

/-- The utility `u` strongly rationalizes the data: the chosen bundle is strictly better than every
other bundle of the budget. -/
def UtilityStronglyRationalizes (u : (ι → ℝ) → ℝ) (D : StrongBudgetData κ X) : Prop :=
  ∀ k, ∀ y ∈ D.B k, y ≠ D.x k → u y < u (D.x k)

end StrongBudgetData

variable {κ ι : Type*} {X : Set (ι → ℝ)}

/-- Necessity in Theorem 3.14, for every `X` and every utility. -/
theorem StrongBudgetData.UtilityStronglyRationalizes.sarp {D : StrongBudgetData κ X}
    {u : (ι → ℝ) → ℝ} (h : D.UtilityStronglyRationalizes u) : D.SARP := by
  have hop : IsOrderPair D.Revealed D.StrongStrict := fun _ _ h => h.1
  refine AcyclicPair.of_extends (R' := fun x y => u y ≤ u x) (P' := fun x y => u y < u x) ?_
    ⟨?_, ?_⟩
  · intro x y hxy
    have hle : u y ≤ u x := by
      induction hxy with
      | refl => exact le_rfl
      | tail _ hbc ih => exact hbc.trans ih
    exact not_lt.2 hle
  · rintro x y ⟨k, rfl, hy⟩
    rcases eq_or_ne y (D.x k) with rfl | hne
    · exact le_rfl
    · exact (h k y hy hne).le
  · rintro x y ⟨⟨k, rfl, hy⟩, hne⟩
    exact h k y hy hne.symm

/-- Sufficiency in Theorem 3.14 for a product of intervals and bounded budgets. The utility is
continuous, strictly concave and strictly increasing on all of `ℝⁿ`. -/
theorem theorem_3_14_sufficiency [Finite ι] [Finite κ] [Nonempty κ] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (D : StrongBudgetData κ (Set.univ.pi I))
    (hB : ∀ k, Bornology.IsBounded (D.B k)) (h : D.SARP) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      D.UtilityStronglyRationalizes u := by
  cases nonempty_fintype ι
  have hbd : Bornology.IsBounded (Set.range D.x ∪ ⋃ k, D.B k) :=
    (Set.finite_range D.x).isBounded.union (Bornology.isBounded_iUnion.2 hB)
  obtain ⟨M, hM⟩ := hbd.exists_norm_le
  let J : ι → Set ℝ := fun i => I i ∩ Set.Icc (-M) M
  have hJ : ∀ i, (J i).OrdConnected := fun i => (hI i).inter Set.ordConnected_Icc
  have hJI : Set.univ.pi J ⊆ Set.univ.pi I := fun y hy i _ => (hy i trivial).1
  have hin : ∀ y ∈ Set.univ.pi I, ‖y‖ ≤ M → y ∈ Set.univ.pi J := fun y hy hn i _ =>
    ⟨hy i trivial, abs_le.1 ((norm_le_pi_norm y i).trans hn)⟩
  have hBJ : ∀ k, D.B k ⊆ Set.univ.pi J := fun k y hy =>
    hin y (D.subset k hy) (hM y (Or.inr (Set.mem_iUnion.2 ⟨k, hy⟩)))
  have hxJ : ∀ k, D.x k ∈ Set.univ.pi J := fun k => hBJ k (D.mem k)
  have key : ∀ l, ∃ g : (ι → ℝ) → ℝ, ConcaveOn ℝ Set.univ g ∧ Continuous g ∧
      (∃ m > (0 : ℝ), ∀ y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ g y' - g y) ∧ g (D.x l) = 0 ∧
      (∀ y ∈ D.B l, g y ≤ 0) ∧ ∀ k, D.x k ∉ D.B l → 0 < g (D.x k) := by
    intro l
    have hdiff : Set.univ.pi J \ (Set.univ.pi J \ D.B l) = D.B l :=
      Set.sdiff_sdiff_cancel_left (hBJ l)
    have hsub : ∀ y, y ∈ Set.univ.pi J \ D.B l ↔ y ∈ Set.univ.pi J ∧
        y ∈ Set.univ.pi I \ D.B l :=
      fun y => ⟨fun hy => ⟨hy.1, hJI hy.1, hy.2⟩, fun hy => ⟨hy.1, hy.2.2⟩⟩
    obtain ⟨F, hF, hBF⟩ := D.closed l
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := strong_budget_function hJ
      (fun i => (Metric.isBounded_Icc (-M) M).subset Set.inter_subset_right)
      (C := Set.univ.pi J \ D.B l) Set.sdiff_subset
      (by
        have : Set.univ.pi J \ D.B l = Set.univ.pi J ∩ (Set.univ.pi I \ D.B l) :=
          Set.ext hsub
        rw [this]
        exact (convex_pi fun i _ => (hJ i).convex).inter (D.coconvex l))
      ⟨F, hF, by
        rw [hdiff, hBF]
        refine Set.Subset.antisymm (fun y hy => ⟨hBJ l (hBF ▸ hy), hy.2⟩) fun y hy =>
          ⟨hJI hy.1, hy.2⟩⟩
      (fun z hz y hy hle => ⟨hy, by
        rcases hle.eq_or_lt with rfl | hlt
        · exact hz.2
        · exact D.upward l z ⟨hJI hz.1, hz.2⟩ y (hJI hy) hlt⟩)
      (hxJ l) (fun hx => hx.2 (D.mem l)) (fun y hy hlt => ⟨hy, D.exhaust l y (hJI hy) hlt⟩)
      (J := {k // D.x k ∉ D.B l}) (z := fun k => D.x k) fun k => ⟨hxJ k, k.2⟩
    rw [hdiff] at h5
    exact ⟨g, h1, h2, h3, h4, h5, fun k hk => h6 ⟨k, hk⟩⟩
  choose g h1 h2 h3 h4 h5 h6 using key
  choose m hm h3 using h3
  obtain ⟨m₀, hm₀, hle⟩ := strong_pos_lower (Set.finite_univ (α := κ)) (f := m) fun k _ => hm k
  have hac : AcyclicPair (fun l k => g l (D.x k) ≤ 0)
      (fun l k => g l (D.x k) ≤ 0 ∧ ¬ D.x k = D.x l) := by
    have hR : ∀ l k, g l (D.x k) ≤ 0 → D.Revealed (D.x l) (D.x k) := by
      intro l k hlk
      refine ⟨l, rfl, ?_⟩
      by_contra hn
      exact absurd hlk (not_le.2 (h6 l k hn))
    exact fun l k hlk ⟨h1, h2⟩ => h (D.x l) (D.x k) (ReflTransGen.lift D.x hR _ _ hlk)
      ⟨hR _ _ h1, fun he => h2 he.symm⟩
  obtain ⟨U, lam, -, hlam, hn⟩ := (strong_matrix_iff (fun l k => g l (D.x k))
    (fun l k => D.x k = D.x l) (fun _ _ h => h.symm) fun l k h => by
      simp only [h, h4]).1 hac
  obtain ⟨u, g1, g2, g3, -, g5⟩ := strong_min_utility D.x g U lam hlam h1 h2 hm₀
    (fun k y y' hy => le_trans (mul_le_mul_of_nonneg_right (hle k trivial)
      (Finset.sum_nonneg fun i _ => sub_nonneg.2 (hy i))) (h3 k y y' hy)) h4
    (fun l k => (hn l k).1) fun l k => (hn l k).2
  exact ⟨u, g1, g2, g3, fun k y hy => g5 k y (h5 k y hy)⟩

/-- **Theorem 3.14** (Matzkin; Chambers-Echenique, p. 51), corrected: let `X` be a product of
intervals and let the budgets be bounded. A finite dataset is strongly rationalizable by a strictly
monotonic and strictly concave utility iff it satisfies SARP. -/
theorem theorem_3_14 [Finite ι] [Finite κ] [Nonempty κ] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (D : StrongBudgetData κ (Set.univ.pi I))
    (hB : ∀ k, Bornology.IsBounded (D.B k)) :
    (∃ u : (ι → ℝ) → ℝ, StrictMonoOn u (Set.univ.pi I) ∧ StrictConcaveOn ℝ (Set.univ.pi I) u ∧
      D.UtilityStronglyRationalizes u) ↔ D.SARP := by
  refine ⟨fun ⟨u, _, _, h⟩ => h.sarp, fun h => ?_⟩
  obtain ⟨u, -, h2, h3, h4⟩ := theorem_3_14_sufficiency hI D hB h
  exact ⟨u, h3.strictMonoOn _, h2.subset (Set.subset_univ _)
    (convex_pi fun i _ => (hI i).convex), h4⟩

/-- **Theorem 3.14** with the printed assumption that `X` is bounded, for a product of intervals. -/
theorem theorem_3_14_bounded [Finite ι] [Finite κ] [Nonempty κ] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hX : Bornology.IsBounded (Set.univ.pi I))
    (D : StrongBudgetData κ (Set.univ.pi I)) :
    (∃ u : (ι → ℝ) → ℝ, StrictMonoOn u (Set.univ.pi I) ∧ StrictConcaveOn ℝ (Set.univ.pi I) u ∧
      D.UtilityStronglyRationalizes u) ↔ D.SARP :=
  theorem_3_14 hI D fun k => hX.subset (D.subset k)

/-! ### The printed statement -/

/-- A consumption space with a slanted lower edge: `|y₀ - y₁| ≤ 1` and `1 ≤ y₀ + y₁ < 3`. -/
def strongSlantedSpace : Set (Fin 2 → ℝ) :=
  {y | y 0 - y 1 ≤ 1 ∧ y 1 - y 0 ≤ 1 ∧ 1 ≤ y 0 + y 1 ∧ y 0 + y 1 < 3}

theorem strongHalf_isClosed (k : Fin 2) :
    IsClosed {y : Fin 2 → ℝ | k = 0 → 1 ≤ 2 * y 0} := by
  by_cases hk : k = 0
  · simp only [hk, forall_const]
    exact isClosed_le (by fun_prop) (by fun_prop)
  · convert isClosed_univ
    ext y
    simp [hk]

/-- Two observations on the lower edge: `(1, 0)` from the half of the edge with `y₀ ≥ 1/2`, and
`(0, 1)` from the whole edge. -/
def strongSlantedData : StrongBudgetData (Fin 2) strongSlantedSpace where
  x k := if k = 0 then ![1, 0] else ![0, 1]
  B k := {y ∈ strongSlantedSpace | y 0 + y 1 = 1 ∧ (k = 0 → 1 ≤ 2 * y 0)}
  mem k := by fin_cases k <;> norm_num [strongSlantedSpace]
  subset _ _ hy := hy.1
  closed k := by
    refine ⟨{y | y 0 + y 1 = 1 ∧ (k = 0 → 1 ≤ 2 * y 0)}, ?_, rfl⟩
    exact IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (strongHalf_isClosed k)
  coconvex k := by
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hyB : 1 < y 0 + y 1 ∨ (k = 0 ∧ 2 * y 0 < 1) := by
      by_contra hn
      rw [not_or, not_and, not_lt] at hn
      exact hy' ⟨hy, le_antisymm hn.1 hy.2.2.1, fun h => not_lt.1 (hn.2 h)⟩
    have hzB : 1 < z 0 + z 1 ∨ (k = 0 ∧ 2 * z 0 < 1) := by
      by_contra hn
      rw [not_or, not_and, not_lt] at hn
      exact hz' ⟨hz, le_antisymm hn.1 hz.2.2.1, fun h => not_lt.1 (hn.2 h)⟩
    obtain ⟨y1, y2, y3, y4⟩ := hy
    obtain ⟨z1, z2, z3, z4⟩ := hz
    rcases ha.eq_or_lt with rfl | ha
    · refine ⟨⟨by simpa using z1, by simpa using z2, by simpa using z3, by simpa using z4⟩, ?_⟩
      simpa using hz'
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      refine ⟨⟨by simpa using y1, by simpa using y2, by simpa using y3, by simpa using y4⟩, ?_⟩
      simpa using hy'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · rintro ⟨-, h1, h2⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rcases hyB with hyB | ⟨hk, hyB⟩
      · nlinarith
      · rcases hzB with hzB | ⟨-, hzB⟩
        · nlinarith
        · have := h2 hk
          nlinarith
  upward k z hz y _ hzy hyB := by
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hzy
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hz.1.2.2.1
    have h3 := hyB.2.1
    have : z 0 + z 1 < y 0 + y 1 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> linarith
    linarith
  exhaust k y _ hky hyB := by
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hky
    have h0 := hle 0
    have h1 := hle 1
    have h3 := hyB.2.1
    have : (if k = 0 then ![1, 0] else ![0, 1] : Fin 2 → ℝ) 0 +
        (if k = 0 then ![1, 0] else ![0, 1] : Fin 2 → ℝ) 1 < y 0 + y 1 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> linarith
    fin_cases k <;> norm_num at this <;> linarith

/-- **Theorem 3.14 is false as printed**: there is a convex and bounded consumption space in `ℝ²₊`
and a dataset with compact budgets that satisfies SARP but is not strongly rationalizable by any
strictly concave utility. The midpoint of the two chosen bundles would have to be better than one
of them, and worse. -/
theorem theorem_3_14_printed_false :
    IsConsumptionSpace strongSlantedSpace ∧ Convex ℝ strongSlantedSpace ∧
      Bornology.IsBounded strongSlantedSpace ∧ (∀ k, IsCompact (strongSlantedData.B k)) ∧
      strongSlantedData.SARP ∧
      ¬ ∃ u : (Fin 2 → ℝ) → ℝ, StrictConcaveOn ℝ strongSlantedSpace u ∧
        strongSlantedData.UtilityStronglyRationalizes u := by
  have hsub : strongSlantedSpace ⊆ Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) := by
    rintro y ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · change (0 : ℝ) ≤ y 0
        linarith
      · change (0 : ℝ) ≤ y 1
        linarith
    · fin_cases i
      · change y 0 ≤ 2
        linarith
      · change y 1 ≤ 2
        linarith
  have hbd : Bornology.IsBounded strongSlantedSpace := (Metric.isBounded_Icc _ _).subset hsub
  refine ⟨⟨fun x hx => (hsub hx).1, ?_⟩, ?_, hbd, fun k => ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2, h3, h4⟩ ε hε
    have h5 : 0 < min (ε / 2) ((3 - (x 0 + x 1)) / 4) := lt_min (by linarith) (by linarith)
    have h6 := min_le_left (ε / 2) ((3 - (x 0 + x 1)) / 4)
    have h7 := min_le_right (ε / 2) ((3 - (x 0 + x 1)) / 4)
    refine ⟨_, h5, by linarith, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply] <;> linarith
  · rintro y ⟨y1, y2, y3, y4⟩ z ⟨z1, z2, z3, z4⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hmax : a * (y 0 + y 1) + (1 - a) * (z 0 + z 1) < 3 := by
      rcases ha.eq_or_lt with rfl | ha
      · linarith
      · nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  · have hB : strongSlantedData.B k = {y | y 0 - y 1 ≤ 1 ∧ y 1 - y 0 ≤ 1 ∧ y 0 + y 1 = 1 ∧
        (k = 0 → 1 ≤ 2 * y 0)} := by
      ext y
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
        exact ⟨h1, h2, h5, h6⟩
      · rintro ⟨h1, h2, h5, h6⟩
        exact ⟨⟨h1, h2, h5.ge, by linarith⟩, h5, h6⟩
    refine Metric.isCompact_of_isClosed_isBounded ?_ (hbd.subset (strongSlantedData.subset k))
    rw [hB]
    have c1 : IsClosed {y : Fin 2 → ℝ | y 0 - y 1 ≤ 1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {y : Fin 2 → ℝ | y 1 - y 0 ≤ 1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {y : Fin 2 → ℝ | y 0 + y 1 = 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter (c3.inter (strongHalf_isClosed k)))
  · have hu : strongSlantedData.UtilityStronglyRationalizes fun y =>
        if y = ![0, 1] then 2 else if y = ![1, 0] then 1 else 0 := by
      intro k y hy hne
      fin_cases k
      · have h01 : y ≠ ![0, 1] := by
          rintro rfl
          have := hy.2.2 rfl
          norm_num at this
        have h10 : y ≠ ![1, 0] := hne
        have h3 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
          have := congrFun h 0
          norm_num at this
        change _ < (if (![1, 0] : Fin 2 → ℝ) = ![0, 1] then (2 : ℝ) else
          if (![1, 0] : Fin 2 → ℝ) = ![1, 0] then 1 else 0)
        simp [h01, h10, h3]
      · have h01 : y ≠ ![0, 1] := hne
        change _ < (if (![0, 1] : Fin 2 → ℝ) = ![0, 1] then (2 : ℝ) else
          if (![0, 1] : Fin 2 → ℝ) = ![1, 0] then 1 else 0)
        simp only [h01, ↓reduceIte]
        split_ifs <;> norm_num
    exact hu.sarp
  · rintro ⟨u, hconc, hu⟩
    have h0 : strongSlantedData.x 0 = ![1, 0] := rfl
    have h1 : strongSlantedData.x 1 = ![0, 1] := rfl
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
      have := congrFun h 0
      norm_num at this
    have hmid : (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![0, 1] =
        ![1 / 2, 1 / 2] := by
      ext i
      fin_cases i <;> norm_num
    have e1 : u ![1, 0] < u ![0, 1] := by
      have := hu 1 ![1, 0] (by constructor <;> norm_num [strongSlantedSpace]) (by rwa [h1])
      rwa [h1] at this
    have e2 : u ![1 / 2, 1 / 2] < u ![1, 0] := by
      have := hu 0 ![1 / 2, 1 / 2] (by constructor <;> norm_num [strongSlantedSpace]) (by
        rw [h0]
        intro h
        have := congrFun h 0
        norm_num at this)
      rwa [h0] at this
    have m1 : (![1, 0] : Fin 2 → ℝ) ∈ strongSlantedSpace := by norm_num [strongSlantedSpace]
    have m2 : (![0, 1] : Fin 2 → ℝ) ∈ strongSlantedSpace := by norm_num [strongSlantedSpace]
    have e3 := hconc.2 m1 m2 hne (one_half_pos (α := ℝ)) one_half_pos (add_halves 1)
    rw [hmid, smul_eq_mul, smul_eq_mul] at e3
    linarith

/-! ### Budgets given by functions -/

/-- Budgets `{y ∈ X | g k y ≤ 0}` with `g k` continuous, strictly increasing and quasiconcave on
`X`, and `g k (x k) = 0`, are general budget sets. The book (p. 51) asks for convex functions, which
is a misprint for (quasi)concave ones. -/
def strongFunctionData (X : Set (ι → ℝ)) (x : κ → ι → ℝ) (g : κ → (ι → ℝ) → ℝ)
    (hx : ∀ k, x k ∈ X) (hc : ∀ k, Continuous (g k)) (hm : ∀ k, StrictMonoOn (g k) X)
    (hq : ∀ k, QuasiconcaveOn ℝ X (g k)) (h0 : ∀ k, g k (x k) = 0) : StrongBudgetData κ X where
  x := x
  B k := {y ∈ X | g k y ≤ 0}
  mem k := ⟨hx k, (h0 k).le⟩
  subset _ _ hy := hy.1
  closed k := ⟨{y | g k y ≤ 0}, isClosed_le (hc k) continuous_const, rfl⟩
  coconvex k := by
    have h : X \ {y ∈ X | g k y ≤ 0} = {y ∈ X | 0 < g k y} := by
      ext y
      exact ⟨fun hy => ⟨hy.1, not_le.1 fun h => hy.2 ⟨hy.1, h⟩⟩,
        fun hy => ⟨hy.1, fun h => absurd h.2 (not_le.2 hy.2)⟩⟩
    rw [h]
    exact (hq k).convex_gt 0
  upward k z hz y hy hzy hyB := hz.2 ⟨hz.1, ((hm k hz.1 hy hzy).trans_le hyB.2).le⟩
  exhaust k y hy hky hyB := absurd hyB.2 (not_le.2 ((h0 k).symm.trans_lt (hm k (hx k) hy hky)))

/-- The special case of p. 51 in its correct form: concave budget functions. -/
theorem claim_3_2_2_budget_functions (hX : Convex ℝ X) (x : κ → ι → ℝ) (g : κ → (ι → ℝ) → ℝ)
    (hx : ∀ k, x k ∈ X) (hc : ∀ k, Continuous (g k)) (hm : ∀ k, StrictMonoOn (g k) X)
    (hg : ∀ k, ConcaveOn ℝ Set.univ (g k)) (h0 : ∀ k, g k (x k) = 0) :
    ∃ D : StrongBudgetData κ X, D.x = x ∧ ∀ k, D.B k = {y ∈ X | g k y ≤ 0} :=
  ⟨strongFunctionData X x g hx hc hm
    (fun k => ((hg k).subset (Set.subset_univ X) hX).quasiconcaveOn) h0, rfl, fun _ => rfl⟩

/-- **The special case on p. 51 is false as printed.** The function `y₀² + y₁² - 1` is continuous,
strictly increasing and convex on the box `[0, 2]²`, and zero at `(1, 0)`, but the complement of
the budget `{g ≤ 0}` is not convex. -/
theorem claim_3_2_2_convex_printed_false :
    ∃ g : (Fin 2 → ℝ) → ℝ, Continuous g ∧ ConvexOn ℝ (Set.Icc 0 fun _ => 2) g ∧
      StrictMonoOn g (Set.Icc 0 fun _ => 2) ∧ g ![1, 0] = 0 ∧
      ¬ Convex ℝ (Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) \
        {y ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) | g y ≤ 0}) := by
  refine ⟨fun y => y 0 ^ 2 + y 1 ^ 2 - 1, by fun_prop, ⟨convex_Icc _ _, ?_⟩, ?_, by norm_num, ?_⟩
  · intro y _ z _ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 0 - z 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 1 - z 1))]
  · intro y hy z _ hyz
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
    have h0 := hle 0
    have h1 := hle 1
    have g0 : 0 ≤ y 0 := hy.1 0
    have g1 : 0 ≤ y 1 := hy.1 1
    simp only
    have : y 0 < z 0 ∨ y 1 < z 1 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    rcases this with h | h <;> nlinarith
  · intro h
    have hbox : ∀ a b : ℝ, 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 →
        (![a, b] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) fun _ => 2 := by
      intro a b h1 h2 h3 h4
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simpa
    have h1 := h (x := ![6 / 5, 0]) ⟨hbox _ _ (by norm_num) (by norm_num) le_rfl (by norm_num),
      fun hn => by norm_num at hn⟩ (y := ![0, 6 / 5])
      ⟨hbox _ _ le_rfl (by norm_num) (by norm_num) (by norm_num), fun hn => by norm_num at hn⟩
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact h1.2 ⟨h1.1, by norm_num⟩

/-! ### Quantity discounts -/

/-- The expenditure in Figure 3.4(b): good 0 costs `p` per unit up to the quantity `q` and `p'` per
unit above; good 1 costs `r` per unit. -/
noncomputable def strongDiscountCost (p p' q r : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (if y 0 ≤ q then p * y 0 else p * q + p' * (y 0 - q)) + r * y 1

/-- With a quantity discount the expenditure is the smaller of two affine functions. -/
theorem strongDiscountCost_eq {p p' : ℝ} (h : p' < p) (q r : ℝ) (y : Fin 2 → ℝ) :
    strongDiscountCost p p' q r y = min (p * y 0) (p * q + p' * (y 0 - q)) + r * y 1 := by
  rw [strongDiscountCost]
  congr 1
  split_ifs with hy
  · rw [min_eq_left]
    nlinarith
  · rw [min_eq_right]
    nlinarith

theorem strongDiscountCost_continuous {p p' : ℝ} (h : p' < p) (q r : ℝ) :
    Continuous (strongDiscountCost p p' q r) := by
  rw [funext (strongDiscountCost_eq h q r)]
  fun_prop

theorem strongDiscountCost_strictMono {p p' r : ℝ} (hp' : 0 < p') (h : p' < p) (hr : 0 < r)
    (q : ℝ) : StrictMono (strongDiscountCost p p' q r) := by
  intro y z hyz
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
  have h0 := hle 0
  have h1 := hle 1
  have hp := hp'.trans h
  rw [strongDiscountCost_eq h, strongDiscountCost_eq h]
  have e1 : p * y 0 ≤ p * z 0 := mul_le_mul_of_nonneg_left h0 hp.le
  have e2 : p' * y 0 ≤ p' * z 0 := mul_le_mul_of_nonneg_left h0 hp'.le
  have e3 : r * y 1 ≤ r * z 1 := mul_le_mul_of_nonneg_left h1 hr.le
  have : y 0 < z 0 ∨ y 1 < z 1 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  rcases this with hlt | hlt
  · have e4 := mul_lt_mul_of_pos_left hlt hp
    have e5 := mul_lt_mul_of_pos_left hlt hp'
    exact add_lt_add_of_lt_of_le (min_lt_min e4 (by linarith)) e3
  · exact add_lt_add_of_le_of_lt (min_le_min e1 (by linarith)) (mul_lt_mul_of_pos_left hlt hr)

theorem strongDiscountCost_concave {p p' : ℝ} (h : p' < p) (q r : ℝ) :
    ConcaveOn ℝ Set.univ (strongDiscountCost p p' q r) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  rw [strongDiscountCost_eq h, strongDiscountCost_eq h, strongDiscountCost_eq h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left (min_le_left (p * y 0) (p * q + p' * (y 0 - q))) ha
  have e2 := mul_le_mul_of_nonneg_left (min_le_right (p * y 0) (p * q + p' * (y 0 - q))) ha
  have e3 := mul_le_mul_of_nonneg_left (min_le_left (p * z 0) (p * q + p' * (z 0 - q))) hb
  have e4 := mul_le_mul_of_nonneg_left (min_le_right (p * z 0) (p * q + p' * (z 0 - q))) hb
  have e5 : a * min (p * y 0) (p * q + p' * (y 0 - q)) +
      (1 - a) * min (p * z 0) (p * q + p' * (z 0 - q)) ≤
      min (p * (a * y 0 + (1 - a) * z 0)) (p * q + p' * (a * y 0 + (1 - a) * z 0 - q)) := by
    refine le_min ?_ ?_ <;> nlinarith
  nlinarith

/-- Quantity discounts, Figure 3.4(b) and pp. 50-51: budgets with a quantity discount for one good
satisfy the requirements (I)-(III), on every convex `X`. -/
theorem claim_3_2_2_quantity_discount {X : Set (Fin 2 → ℝ)} (hX : Convex ℝ X)
    (x : κ → Fin 2 → ℝ) (hx : ∀ k, x k ∈ X) (p p' q r : κ → ℝ) (hp' : ∀ k, 0 < p' k)
    (h : ∀ k, p' k < p k) (hr : ∀ k, 0 < r k) :
    ∃ D : StrongBudgetData κ X, D.x = x ∧ ∀ k, D.B k = {y ∈ X |
      strongDiscountCost (p k) (p' k) (q k) (r k) y ≤
        strongDiscountCost (p k) (p' k) (q k) (r k) (x k)} := by
  obtain ⟨D, h1, h2⟩ := claim_3_2_2_budget_functions hX x
    (fun k y => strongDiscountCost (p k) (p' k) (q k) (r k) y -
      strongDiscountCost (p k) (p' k) (q k) (r k) (x k)) hx
    (fun k => (strongDiscountCost_continuous (h k) _ _).sub continuous_const)
    (fun k y _ z _ hyz => sub_lt_sub_right
      (strongDiscountCost_strictMono (hp' k) (h k) (hr k) _ hyz) _)
    (fun k => (strongDiscountCost_concave (h k) _ _).sub (convexOn_const _ convex_univ))
    fun k => sub_self _
  refine ⟨D, h1, fun k => ?_⟩
  rw [h2 k]
  simp only [sub_nonpos]

/-- An instance of Theorem 3.14 on the box `[0, 5]²`: `(0, 3)` is bought with a quantity discount
(good 0 costs 2 up to one unit and 1 above) and `(1, 1)` with one from 3 to 2. The second bundle is
affordable in the first budget. The data satisfy SARP. -/
theorem strong_budget_instance :
    ∃ D : StrongBudgetData (Fin 2) (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5),
      D.x 0 ≠ D.x 1 ∧ D.x 1 ∈ D.B 0 ∧ (∀ k, Bornology.IsBounded (D.B k)) ∧ D.SARP := by
  have hX : Convex ℝ (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5) :=
    convex_pi fun _ _ => convex_Icc _ _
  have hxX : ∀ k : Fin 2, (if k = 0 then ![0, 3] else ![1, 1] : Fin 2 → ℝ) ∈
      Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5 := by
    intro k i _
    fin_cases k <;> fin_cases i <;> norm_num
  obtain ⟨D, h1, h2⟩ := claim_3_2_2_quantity_discount hX
    (fun k : Fin 2 => if k = 0 then ![0, 3] else ![1, 1]) hxX
    (fun k => if k = 0 then 2 else 3) (fun k => if k = 0 then 1 else 2) (fun _ => 1)
    (fun k => if k = 0 then 1 else 4) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) fun k => by fin_cases k <;> norm_num
  have h10 : D.x 1 ∈ D.B 0 := by
    rw [h2, h1]
    exact ⟨hxX 1, by norm_num [strongDiscountCost]⟩
  have h01 : D.x 0 ∉ D.B 1 := by
    rw [h2, h1]
    rintro ⟨-, h⟩
    norm_num [strongDiscountCost] at h
  have hbox : Bornology.IsBounded (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc _ _
  refine ⟨D, fun h => h01 (h ▸ D.mem 1), h10, fun k => hbox.subset (D.subset k), ?_⟩
  have hlast : ∀ y, ReflTransGen D.Revealed (D.x 1) y → (∃ k, y = D.x k) → y = D.x 1 := by
    intro y hy
    induction hy with
    | refl => exact fun _ => rfl
    | tail _ hbc ih =>
      rintro ⟨k, rfl⟩
      obtain ⟨j, hj, hk⟩ := hbc
      have hb := ih ⟨j, hj⟩
      fin_cases k
      · obtain ⟨j', hj'⟩ : ∃ j', j' = j := ⟨j, rfl⟩
        fin_cases j
        · exact absurd (hj.symm.trans hb ▸ D.mem 1 : D.x 0 ∈ D.B 1) h01
        · exact absurd hk h01
      · rfl
  rintro x y hxy ⟨⟨k, rfl, hk⟩, hne⟩
  rcases ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
  · exact hne rfl
  · fin_cases j
    · fin_cases k
      · exact hne rfl
      · exact h01 hk
    · exact hne (hlast _ hxy ⟨k, rfl⟩)

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Partially observed prices and consumption

Chambers and Echenique, *Revealed Preference Theory*, §3.2.3, pp. 51-53: Theorem 3.15 (some prices
are not observed) and Theorem 3.16 (some consumption is not observed), both due to Varian.

The `n` goods with observed prices or consumption are indexed by `ι`, the other `m` goods by `ι'`,
and a bundle of all goods is a function on `ι ⊕ ι'`. The consumption space is the nonnegative
orthant.

Theorem 3.15 as printed looks only at groups of observations whose unobserved-price consumption is
strictly positive in every good. Consumption may be zero, so the printed condition is too weak
(`theorem_3_15_printed_false`); the theorem holds with all nonnegative vectors (`theorem_3_15`).
Its proof takes the missing prices proportional to the gradient of a strictly concave function,
which makes the book's choice of a vector in general position unnecessary.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology
open Relation (ReflTransGen)

/-! ### GARP and locally nonsatiated preferences -/

variable {κ ι ι' : Type*}

/-- The dataset has a locally nonsatiated weak rationalization. -/
def Dataset.LNSRationalizable [Fintype ι] {X : Set (ι → ℝ)} (D : Dataset κ X) : Prop :=
  ∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R

/-- Data with a locally nonsatiated weak rationalization satisfy GARP. -/
theorem Dataset.LNSRationalizable.garp [Fintype ι] {X : Set (ι → ℝ)} {D : Dataset κ X}
    (h : D.LNSRationalizable) : D.GARP := by
  obtain ⟨R, hR, hL, h⟩ := h
  rintro x y hxy ⟨k, rfl, hk⟩
  obtain ⟨hx, hxk⟩ := strong_chain hR h hxy (D.mem k)
  have hc : Continuous fun v : ι → ℝ => D.p k ⬝ᵥ v :=
    Continuous.dotProduct continuous_const continuous_id
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) x hk
  obtain ⟨z, hz, hzx⟩ := hL ⟨x, hx⟩ ε hε
  have h1 : D.p k ⬝ᵥ (z : ι → ℝ) < D.p k ⬝ᵥ D.x k := hb (by rwa [Metric.mem_ball, dist_comm])
  exact hzx.2 (hR.trans _ _ _ hxk (h k z h1.le))

/-- On a consumption space with at least one good, GARP characterises the data with a locally
nonsatiated weak rationalization. -/
theorem partial_lns_iff_garp [Fintype ι] [Nonempty ι] {X : Set (ι → ℝ)}
    (hX : IsConsumptionSpace X) (D : Dataset κ X) : D.LNSRationalizable ↔ D.GARP := by
  refine ⟨fun h => h.garp, fun h => ?_⟩
  obtain ⟨B, hB, hm, hw, -⟩ :=
    strong_exists_preference D.garp_isOrderPair (garp_dominance_acyclic D h) X
  exact ⟨B, hB, strong_locallyNonsatiated hX hm, fun k y hy => hw _ _ ⟨k, rfl, hy⟩⟩

theorem partial_dot_sum [Fintype ι] [Fintype ι'] (p : ι → ℝ) (q : ι' → ℝ) (y : ι ⊕ ι' → ℝ) :
    Sum.elim p q ⬝ᵥ y = p ⬝ᵥ (fun i => y (Sum.inl i)) + q ⬝ᵥ fun i => y (Sum.inr i) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### Partially observed prices -/

/-- A **consumption dataset with partially observed prices** (Chambers-Echenique, p. 51). -/
structure PartialPriceData (κ ι ι' : Type*) where
  /-- consumption of all goods -/
  x : κ → ι ⊕ ι' → ℝ
  /-- the observed prices -/
  p : κ → ι → ℝ
  nonneg : ∀ k, 0 ≤ x k
  price_pos : ∀ k i, 0 < p k i

/-- The dataset completed by the prices `q` of the other goods. -/
def PartialPriceData.complete (D : PartialPriceData κ ι ι') (q : κ → ι' → ℝ)
    (hq : ∀ k i, 0 < q k i) : Dataset κ (Set.Ici (0 : ι ⊕ ι' → ℝ)) where
  x := D.x
  p k := Sum.elim (D.p k) (q k)
  mem := D.nonneg
  price_pos k i := by
    cases i
    · exact D.price_pos k _
    · exact hq k _

/-- The observed goods, for the observations in `K_z`: those with consumption `z` of the goods with
unobserved prices, p. 51. -/
def PartialPriceData.slice (D : PartialPriceData κ ι ι') (z : ι' → ℝ) :
    Dataset {k // (fun i => D.x k (Sum.inr i)) = z} (Set.Ici (0 : ι → ℝ)) where
  x k i := D.x k (Sum.inl i)
  p k := D.p k
  mem k := Set.mem_Ici.2 fun i => D.nonneg k (Sum.inl i)
  price_pos k := D.price_pos k

/-- Necessity in Theorem 3.15. -/
theorem partial_slice_garp [Fintype ι] [Fintype ι'] {D : PartialPriceData κ ι ι'}
    {q : κ → ι' → ℝ} {hq : ∀ k i, 0 < q k i} (h : (D.complete q hq).GARP) (z : ι' → ℝ) :
    (D.slice z).GARP := by
  have hx : ∀ k : {k // (fun i => D.x k (Sum.inr i)) = z},
      Sum.elim ((D.slice z).x k) z = D.x k := by
    intro k
    ext i
    cases i
    · rfl
    · exact (congrFun k.2 _).symm
  have hR : ∀ a b, (D.slice z).Revealed a b →
      (D.complete q hq).Revealed (Sum.elim a z) (Sum.elim b z) := by
    rintro a b ⟨k, rfl, hk⟩
    refine ⟨k, hx k, ?_⟩
    rw [show (D.complete q hq).x k = Sum.elim ((D.slice z).x k) z from (hx k).symm]
    simp only [PartialPriceData.complete, partial_dot_sum, Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hk le_rfl
  rintro a b hab ⟨k, rfl, hk⟩
  refine h _ _ (ReflTransGen.lift (fun y => Sum.elim y z) hR _ _ hab) ⟨k, hx k, ?_⟩
  rw [show (D.complete q hq).x k = Sum.elim ((D.slice z).x k) z from (hx k).symm]
  simp only [PartialPriceData.complete, partial_dot_sum, Sum.elim_inl, Sum.elim_inr]
  exact add_lt_add_of_lt_of_le hk le_rfl

/-- Sufficiency in Theorem 3.15: if the data of each group `K_z` satisfy GARP, the missing prices
can be chosen so that all the data do. -/
theorem partial_prices_exist [Fintype ι] [Fintype ι'] [Finite κ] (D : PartialPriceData κ ι ι')
    (h : ∀ z : ι' → ℝ, 0 ≤ z → (D.slice z).GARP) :
    ∃ (q : κ → ι' → ℝ) (hq : ∀ k i, 0 < q k i), (D.complete q hq).GARP := by
  let xm : κ → ι' → ℝ := fun k i => D.x k (Sum.inr i)
  let xn : κ → ι → ℝ := fun k i => D.x k (Sum.inl i)
  let f : (ι' → ℝ) → ℝ := smoothExample fun _ => 2
  let g : κ → ι' → ℝ := fun k => (fun _ => 2) - strongGrad (xm k)
  have hg : ∀ k i, 0 < g k i := by
    intro k i
    have := (abs_lt.1 (strongGrad_abs_lt (xm k) i)).2
    simp only [g, Pi.sub_apply]
    linarith
  have hmu : ∀ k, ∃ μ : ℝ, 0 < μ ∧ ∀ l, xm l ≠ xm k → f (xm k) ≤ f (xm l) →
      D.p k ⬝ᵥ (xn k - xn l) < μ * (g k ⬝ᵥ (xm l - xm k)) := by
    intro k
    have h1 : ∀ᶠ μ in atTop, ∀ l, xm l ≠ xm k → f (xm k) ≤ f (xm l) →
        D.p k ⬝ᵥ (xn k - xn l) < μ * (g k ⬝ᵥ (xm l - xm k)) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : xm l ≠ xm k ∧ f (xm k) ≤ f (xm l)
      · have h2 : 0 < g k ⬝ᵥ (xm l - xm k) := by
          have := smoothExample_tangent (fun _ => 2) hl.1
          have h3 := hl.2
          simp only [f] at h3
          simp only [g]
          linarith
        filter_upwards [(tendsto_id.atTop_mul_const h2).eventually_gt_atTop
          (D.p k ⬝ᵥ (xn k - xn l))] with μ hμ _ _ using hμ
      · exact Eventually.of_forall fun μ h3 h4 => absurd ⟨h3, h4⟩ hl
    obtain ⟨μ, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    exact ⟨μ, h3, h2⟩
  choose μ hμ0 hμ using hmu
  refine ⟨fun k => μ k • g k, fun k i => mul_pos (hμ0 k) (hg k i), ?_⟩
  set E := D.complete (fun k => μ k • g k) fun k i => mul_pos (hμ0 k) (hg k i) with hE
  have hcost : ∀ k l, E.p k ⬝ᵥ D.x l = D.p k ⬝ᵥ xn l + μ k * (g k ⬝ᵥ xm l) := by
    intro k l
    have h1 := partial_dot_sum (D.p k) (μ k • g k) (D.x l)
    rw [smul_dotProduct, smul_eq_mul] at h1
    exact h1
  have hstep : ∀ k l, E.p k ⬝ᵥ D.x l ≤ E.p k ⬝ᵥ D.x k → xm l = xm k ∨ f (xm l) < f (xm k) := by
    intro k l hkl
    by_contra hn
    rw [not_or, not_lt] at hn
    have h1 := hμ k l hn.1 hn.2
    rw [hcost, hcost] at hkl
    rw [dotProduct_sub, dotProduct_sub] at h1
    linarith
  rintro x y hxy ⟨k, rfl, hk⟩
  have key : ∃ j, x = D.x j ∧ f (xm k) ≤ f (xm j) ∧ (f (xm j) ≤ f (xm k) →
      xm j = xm k ∧ ReflTransGen (D.slice (xm k)).Revealed (xn j) (xn k)) := by
    clear hk
    induction hxy using ReflTransGen.head_induction_on with
    | refl => exact ⟨k, rfl, le_rfl, fun _ => ⟨rfl, ReflTransGen.refl⟩⟩
    | head hac _ ih =>
      obtain ⟨i, rfl, hi⟩ := hac
      obtain ⟨j, rfl, h1, h2⟩ : ∃ j, _ = D.x j ∧ f (xm k) ≤ f (xm j) ∧ (f (xm j) ≤ f (xm k) →
        xm j = xm k ∧ ReflTransGen (D.slice (xm k)).Revealed (xn j) (xn k)) := ih
      refine ⟨i, rfl, ?_, fun hle => ?_⟩
      · rcases hstep i j hi with h3 | h3
        · rwa [← h3]
        · exact h1.trans h3.le
      · rcases hstep i j hi with h3 | h3
        · obtain ⟨h4, h5⟩ := h2 (h3 ▸ hle)
          refine ⟨h3.symm.trans h4, ReflTransGen.head ⟨⟨i, h3.symm.trans h4⟩, rfl, ?_⟩ h5⟩
          have hi' : E.p i ⬝ᵥ D.x j ≤ E.p i ⬝ᵥ D.x i := hi
          rw [hcost, hcost, h3] at hi'
          exact le_of_add_le_add_right hi'
        · exact absurd (h1.trans_lt h3) (not_lt.2 hle)
  obtain ⟨j, rfl, h1, h2⟩ := key
  have hk1 : E.p k ⬝ᵥ D.x j < E.p k ⬝ᵥ D.x k := hk
  rcases hstep k j hk1.le with h3 | h3
  · obtain ⟨-, h5⟩ := h2 (by rw [h3])
    refine h (xm k) (fun i => D.nonneg k (Sum.inr i)) (xn j) (xn k) h5 ⟨⟨k, rfl⟩, rfl, ?_⟩
    rw [hcost, hcost, h3] at hk1
    exact lt_of_add_lt_add_right hk1
  · exact absurd h1 (not_le.2 h3)

/-- **Theorem 3.15** (Varian; Chambers-Echenique, p. 51), corrected: a dataset with partially
observed prices can be completed to a dataset with a locally nonsatiated weak rationalization iff,
for every nonnegative vector `z`, the observations in `K_z` have a locally nonsatiated weak
rationalization in the space of the goods with observed prices. -/
theorem theorem_3_15 [Fintype ι] [Fintype ι'] [Nonempty ι] [Finite κ]
    (D : PartialPriceData κ ι ι') :
    (∃ (q : κ → ι' → ℝ) (hq : ∀ k i, 0 < q k i), (D.complete q hq).LNSRationalizable) ↔
      ∀ z : ι' → ℝ, 0 ≤ z → (D.slice z).LNSRationalizable := by
  simp only [partial_lns_iff_garp (strong_orthant _)]
  exact ⟨fun ⟨_, _, h⟩ z _ => partial_slice_garp h z, partial_prices_exist D⟩

/-- When the consumption of the goods with unobserved prices differs between any two observations,
preference maximization has no implications, p. 52. -/
theorem claim_3_2_3_distinct [Fintype ι] [Fintype ι'] [Nonempty ι] [Finite κ]
    (D : PartialPriceData κ ι ι')
    (hD : ∀ k l, (fun i => D.x k (Sum.inr i)) = (fun i => D.x l (Sum.inr i)) → k = l) :
    ∃ (q : κ → ι' → ℝ) (hq : ∀ k i, 0 < q k i), (D.complete q hq).LNSRationalizable := by
  simp only [partial_lns_iff_garp (strong_orthant _)]
  refine partial_prices_exist D fun z _ => ?_
  rintro x y hxy ⟨k, rfl, hk⟩
  rcases ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
  · exact hk.false
  · obtain rfl : j = k := Subtype.ext (hD j k (j.2.trans k.2.symm))
    exact hk.false

/-- Two observations of three goods, with `(1, 2)` and `(2, 1)` of the first two bought at the
prices `(1, 2)` and `(2, 1)`; the third good has consumption `c k` and an unobserved price. -/
def partialExample (c : Fin 2 → ℝ) (hc : ∀ k, 0 ≤ c k) :
    PartialPriceData (Fin 2) (Fin 2) (Fin 1) where
  x k := Sum.elim (if k = 0 then ![1, 2] else ![2, 1]) fun _ => c k
  p k := if k = 0 then ![1, 2] else ![2, 1]
  nonneg k i := by
    rcases i with i | i
    · fin_cases k <;> fin_cases i <;> norm_num
    · exact hc k
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- **Theorem 3.15 is false as printed.** If the third good is never consumed, the printed
condition, about strictly positive vectors `z`, is empty, but the data violate GARP at all
prices. -/
theorem theorem_3_15_printed_false :
    ∃ D : PartialPriceData (Fin 2) (Fin 2) (Fin 1),
      (∀ z : Fin 1 → ℝ, (∀ i, 0 < z i) → (D.slice z).LNSRationalizable) ∧
      ¬ ∃ (q : Fin 2 → Fin 1 → ℝ) (hq : ∀ k i, 0 < q k i),
        (D.complete q hq).LNSRationalizable := by
  refine ⟨partialExample (fun _ => 0) fun _ => le_rfl, fun z hz => ?_, ?_⟩
  · refine (partial_lns_iff_garp (strong_orthant _) _).2 ?_
    rintro x y - ⟨⟨k, hk⟩, -⟩
    exact absurd (congrFun hk 0) (hz 0).ne
  · rw [theorem_3_15]
    intro h
    have hg := (h 0 le_rfl).garp
    let k₀ : {k // (fun i => (partialExample (fun _ => 0) fun _ => le_rfl).x k (Sum.inr i)) =
      (0 : Fin 1 → ℝ)} := ⟨0, rfl⟩
    let k₁ : {k // (fun i => (partialExample (fun _ => 0) fun _ => le_rfl).x k (Sum.inr i)) =
      (0 : Fin 1 → ℝ)} := ⟨1, rfl⟩
    refine hg _ _ (ReflTransGen.single ⟨k₀, rfl, ?_⟩) ⟨k₁, rfl, ?_⟩
    · change _ ⬝ᵥ (((partialExample (fun _ => 0) fun _ => le_rfl).slice 0).x k₁) ≤ _
      norm_num [PartialPriceData.slice, partialExample, k₀, k₁, dotProduct, Fin.sum_univ_two]
    · norm_num [PartialPriceData.slice, partialExample, k₀, k₁, dotProduct, Fin.sum_univ_two]

/-- With observed wealth the claim on p. 52 breaks down, p. 53: the consumption of the third good
differs between the two observations, and some prices are compatible with the observed wealth, but
at all such prices the data violate GARP. -/
theorem claim_3_2_3_wealth_prices :
    ∃ (D : PartialPriceData (Fin 2) (Fin 2) (Fin 1)) (w : Fin 2 → ℝ),
      (∀ k l, (fun i => D.x k (Sum.inr i)) = (fun i => D.x l (Sum.inr i)) → k = l) ∧
      (∃ (q : Fin 2 → Fin 1 → ℝ) (hq : ∀ k i, 0 < q k i),
        ∀ k, (D.complete q hq).p k ⬝ᵥ (D.complete q hq).x k = w k) ∧
      ∀ (q : Fin 2 → Fin 1 → ℝ) (hq : ∀ k i, 0 < q k i),
        (∀ k, (D.complete q hq).p k ⬝ᵥ (D.complete q hq).x k = w k) →
          ¬ (D.complete q hq).LNSRationalizable := by
  refine ⟨partialExample ![1, 2] fun k => by fin_cases k <;> norm_num, ![11 / 2, 6],
    fun k l hkl => ?_, ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun k => ?_⟩, ?_⟩
  · have := congrFun hkl 0
    fin_cases k <;> fin_cases l <;> first | rfl | norm_num [partialExample] at this
  · fin_cases k <;> norm_num [PartialPriceData.complete, partialExample, partial_dot_sum,
      dotProduct, Fin.sum_univ_two]
  · intro q hq hw h
    have h0 := hw 0
    have h1 := hw 1
    norm_num [PartialPriceData.complete, partialExample, partial_dot_sum, dotProduct,
      Fin.sum_univ_two] at h0 h1
    refine h.garp _ _ (ReflTransGen.single ⟨0, rfl, ?_⟩) ⟨1, rfl, ?_⟩
    · norm_num [PartialPriceData.complete, partialExample, partial_dot_sum, dotProduct,
        Fin.sum_univ_two]
      linarith
    · norm_num [PartialPriceData.complete, partialExample, partial_dot_sum, dotProduct,
        Fin.sum_univ_two]
      linarith

/-! ### Partially observed consumption -/

/-- A **consumption dataset with partially observed consumption** (Chambers-Echenique, p. 52): all
prices are observed, but only the consumption of the goods `ι`. -/
structure PartialConsumptionData (κ ι ι' : Type*) where
  /-- the observed consumption -/
  x : κ → ι → ℝ
  /-- the prices of all goods -/
  p : κ → ι ⊕ ι' → ℝ
  nonneg : ∀ k, 0 ≤ x k
  price_pos : ∀ k i, 0 < p k i

/-- The dataset completed by the consumption `y` of the other goods. -/
def PartialConsumptionData.complete (D : PartialConsumptionData κ ι ι') (y : κ → ι' → ℝ)
    (hy : ∀ k, 0 ≤ y k) : Dataset κ (Set.Ici (0 : ι ⊕ ι' → ℝ)) where
  x k := Sum.elim (D.x k) (y k)
  p := D.p
  mem k := Set.mem_Ici.2 fun i => by
    cases i
    · exact D.nonneg k _
    · exact hy k _
  price_pos := D.price_pos

/-- The construction in the proof of Theorem 3.16, p. 53, for any enumeration `e` of the
observations: the unobserved consumption can be chosen so that the `k`-th expenditure exceeds the
cost of the `l`-th bundle at the `k`-th prices iff `l` comes before `k`, and later bundles are too
expensive. Only one unobserved good is consumed. -/
theorem claim_3_2_3_nested [Fintype ι] [Fintype ι'] [Nonempty ι'] [Finite κ]
    (D : PartialConsumptionData κ ι ι') {e : κ → ℕ} (he : Function.Injective e) :
    ∃ (y : κ → ι' → ℝ) (hy : ∀ k, 0 ≤ y k), ∀ k l,
      (e l < e k ↔ (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x l <
        (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k) ∧
      (e k < e l → (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k <
        (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x l) := by
  classical
  obtain ⟨g⟩ := ‹Nonempty ι'›
  let pn : κ → ι → ℝ := fun k i => D.p k (Sum.inl i)
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℝ, (∀ k l, |pn k ⬝ᵥ (D.x l - D.x k)| < T * D.p k (Sum.inr g)) ∧
      0 < T := by
    have h : ∀ᶠ T in atTop, ∀ k l, |pn k ⬝ᵥ (D.x l - D.x k)| < T * D.p k (Sum.inr g) :=
      eventually_all.2 fun k => eventually_all.2 fun l =>
        (tendsto_id.atTop_mul_const (D.price_pos k (Sum.inr g))).eventually_gt_atTop _
    exact (h.and (eventually_gt_atTop 0)).exists
  have hy : ∀ k, 0 ≤ (Pi.single g (T * e k) : ι' → ℝ) := fun k =>
    Pi.single_nonneg.2 (mul_nonneg hT0.le (Nat.cast_nonneg _))
  refine ⟨fun k => Pi.single g (T * e k), hy, fun k l => ?_⟩
  have hcost : ∀ k l, (D.complete _ hy).p k ⬝ᵥ (D.complete _ hy).x l =
      pn k ⬝ᵥ D.x l + D.p k (Sum.inr g) * (T * e l) := by
    intro k l
    have h1 : D.p k = Sum.elim (pn k) fun i => D.p k (Sum.inr i) := by
      ext i
      cases i <;> rfl
    simp only [PartialConsumptionData.complete]
    rw [h1, partial_dot_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, dotProduct_single]
  rw [hcost, hcost]
  have hb := abs_lt.1 (hT k l)
  rw [dotProduct_sub] at hb
  have hP := mul_pos hT0 (D.price_pos k (Sum.inr g))
  have hup : e k < e l → pn k ⬝ᵥ D.x k + D.p k (Sum.inr g) * (T * e k) <
      pn k ⬝ᵥ D.x l + D.p k (Sum.inr g) * (T * e l) := by
    intro hlt
    have h1 : (e k : ℝ) + 1 ≤ e l := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left h1 hP.le]
  refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩, hup⟩
  · have h1 : (e l : ℝ) + 1 ≤ e k := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left h1 hP.le]
  · by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h1 | h1
    · obtain rfl := he h1
      exact hlt.false
    · exact absurd hlt (not_lt.2 (hup h1).le)

/-- **Theorem 3.16** (Varian; Chambers-Echenique, p. 52): if the consumption of at least one good is
not observed, every finite dataset can be completed to a dataset with a locally nonsatiated weak
rationalization. -/
theorem theorem_3_16 [Fintype ι] [Fintype ι'] [Nonempty ι'] [Finite κ]
    (D : PartialConsumptionData κ ι ι') :
    ∃ (y : κ → ι' → ℝ) (hy : ∀ k, 0 ≤ y k), (D.complete y hy).LNSRationalizable := by
  obtain ⟨n, ⟨eq⟩⟩ := Finite.exists_equiv_fin κ
  let e : κ → ℕ := fun k => eq k
  have he : Function.Injective e := fun k l h => eq.injective (Fin.ext h)
  obtain ⟨y, hy, h⟩ := claim_3_2_3_nested D he
  refine ⟨y, hy, (partial_lns_iff_garp (strong_orthant _) _).2 ?_⟩
  set E := D.complete y hy
  rintro a b hab ⟨k, rfl, hk⟩
  have key : ∃ j, a = E.x j ∧ e k ≤ e j := by
    clear hk
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact ⟨k, rfl, le_rfl⟩
    | head hac _ ih =>
      obtain ⟨i, rfl, hi⟩ := hac
      obtain ⟨j, rfl, hj⟩ : ∃ j, _ = E.x j ∧ e k ≤ e j := ih
      refine ⟨i, rfl, hj.trans (not_lt.1 fun hlt => ?_)⟩
      exact absurd hi (not_le.2 ((h i j).2 hlt))
  obtain ⟨j, rfl, hj⟩ := key
  exact absurd ((h k j).1.2 hk) (not_lt.2 hj)

/-- With observed wealth Theorem 3.16 breaks down, p. 53: some unobserved consumption is compatible
with the observed wealth, but for all such consumption the data violate GARP. -/
theorem claim_3_2_3_wealth_consumption :
    ∃ (D : PartialConsumptionData (Fin 2) (Fin 2) (Fin 1)) (w : Fin 2 → ℝ),
      (∃ (y : Fin 2 → Fin 1 → ℝ) (hy : ∀ k, 0 ≤ y k),
        ∀ k, (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k = w k) ∧
      ∀ (y : Fin 2 → Fin 1 → ℝ) (hy : ∀ k, 0 ≤ y k),
        (∀ k, (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x k = w k) →
          ¬ (D.complete y hy).LNSRationalizable := by
  let D : PartialConsumptionData (Fin 2) (Fin 2) (Fin 1) :=
    { x := fun k => if k = 0 then ![1, 2] else ![2, 1]
      p := fun k => Sum.elim (if k = 0 then ![1, 2] else ![2, 1]) fun _ => 1
      nonneg := fun k i => by fin_cases k <;> fin_cases i <;> norm_num
      price_pos := fun k i => by
        rcases i with i | i
        · fin_cases k <;> fin_cases i <;> norm_num
        · norm_num }
  have hcost : ∀ (y : Fin 2 → Fin 1 → ℝ) (hy : ∀ k, 0 ≤ y k) (k l : Fin 2),
      (D.complete y hy).p k ⬝ᵥ (D.complete y hy).x l = (if k = l then 5 else 4) + y l 0 := by
    intro y hy k l
    simp only [D, PartialConsumptionData.complete, partial_dot_sum, Sum.elim_inl, Sum.elim_inr]
    fin_cases k <;> fin_cases l <;> norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨D, fun _ => 5, ⟨fun _ _ => 0, fun _ => le_rfl, fun k => ?_⟩, fun y hy hw h => ?_⟩
  · rw [hcost]
    norm_num
  · have h0 := hw 0
    have h1 := hw 1
    rw [hcost] at h0 h1
    norm_num at h0 h1
    refine h.garp _ _ (ReflTransGen.single ⟨0, rfl, ?_⟩) ⟨1, rfl, ?_⟩
    · rw [hcost, hcost]
      norm_num [h0, h1]
    · rw [hcost, hcost]
      norm_num [h0, h1]

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revealed preference graphs

Chambers and Echenique, *Revealed Preference Theory*, §3.3, pp. 53-54: the revealed preference graph
of a dataset, Theorem 3.17 (every order pair with a reflexive and an irreflexive member is the graph
of some dataset) and Theorem 3.18 (two graphs that arise in a given consumption space).

Theorem 3.18 is printed for an arbitrary `X ⊆ ℝⁿ₊` with `n ≥ 2`. It fails when `X` is a ray
(`theorem_3_18_printed_false`). It holds whenever `X` has an interior point
(`theorem_3_18_interior`), in particular for `ℝⁿ₊` (`theorem_3_18`). The bundles are
placed on a parabola near the interior point. The constructions of the book, on the unit sphere and
on `∏ xᵢ ≥ 1`, are `claim_3_3_sphere` and `claim_3_3_product`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The weak member of the **revealed preference graph** (Chambers-Echenique, p. 53). -/
def Dataset.GraphWeak (D : Dataset κ X) (i j : κ) : Prop := D.p i ⬝ᵥ D.x j ≤ D.p i ⬝ᵥ D.x i

/-- The strict member of the revealed preference graph (p. 53). -/
def Dataset.GraphStrict (D : Dataset κ X) (i j : κ) : Prop := D.p i ⬝ᵥ D.x j < D.p i ⬝ᵥ D.x i

/-- Every revealed preference graph is an order pair with a reflexive and an irreflexive member: the
converse of Theorem 3.17. -/
theorem claim_3_3_graph_orderPair (D : Dataset κ X) :
    IsOrderPair D.GraphWeak D.GraphStrict ∧ ReflexiveRel D.GraphWeak ∧
      IrreflexiveRel D.GraphStrict :=
  ⟨fun _ _ h => le_of_lt h, fun _ => le_rfl, fun _ h => lt_irrefl _ h⟩

omit [Fintype ι] in
/-- **Theorem 3.17** (Chambers-Echenique, p. 53): every order pair on a finite set with a reflexive
first and an irreflexive second member is the revealed preference graph of a dataset, with one good
for each observation and the nonnegative orthant as consumption space. -/
theorem theorem_3_17 [Fintype κ] {W P : κ → κ → Prop} (hop : IsOrderPair W P)
    (hW : ReflexiveRel W) (hP : IrreflexiveRel P) :
    ∃ D : Dataset κ (Set.Ici (0 : κ → ℝ)),
      (∀ i j, D.GraphWeak i j ↔ W i j) ∧ ∀ i j, D.GraphStrict i j ↔ P i j := by
  classical
  let D : Dataset κ (Set.Ici (0 : κ → ℝ)) :=
    { x := fun i => Pi.single i 1
      p := fun i j => if P i j then 1 / 2 else if W i j then 1 else 2
      mem := fun i => Set.mem_Ici.2 (Pi.single_nonneg.2 zero_le_one)
      price_pos := fun i j => by split_ifs <;> norm_num }
  have hx : ∀ i j, D.p i ⬝ᵥ D.x j = if P i j then 1 / 2 else if W i j then 1 else 2 := fun i j => by
    simp only [D, dotProduct_single, mul_one]
  have hi : ∀ i, D.p i ⬝ᵥ D.x i = 1 := fun i => by
    rw [hx]
    simp only [hP i, hW i, ↓reduceIte]
  refine ⟨D, fun i j => ?_, fun i j => ?_⟩
  · rw [Dataset.GraphWeak, hi, hx]
    by_cases h1 : P i j
    · simp only [h1, hop i j h1, ↓reduceIte]
      norm_num
    · by_cases h2 : W i j <;> simp [h1, h2]
  · rw [Dataset.GraphStrict, hi, hx]
    by_cases h1 : P i j
    · simp only [h1, ↓reduceIte]
      norm_num
    · by_cases h2 : W i j <;> simp [h1, h2]

/-! ### Theorem 3.18 -/

/-- The construction for both parts of Theorem 3.18: near an interior point of `X` the bundles are
placed on a parabola, scaled by `c r` with `r > 0`, and the prices are normal to it. -/
theorem graph_parabola [Finite κ] {a : ι → ℝ} (ha : a ∈ interior X) {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    (c : ℝ) : ∃ (D : Dataset κ X) (r : ℝ) (s : κ → ℝ), 0 < r ∧ Function.Injective s ∧
      ∀ k l, D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ D.x l = c * r * (s k - s l) ^ 2 := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let s : κ → ℝ := fun k => ((e k : ℕ) : ℝ) + 1
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs : Function.Injective s := fun k l h => by
    simp only [s, add_left_inj, Nat.cast_inj] at h
    exact e.injective (Fin.ext h)
  let v : κ → ι → ℝ := fun k => s k • Pi.single i₀ 1 - s k ^ 2 • Pi.single i₁ 1
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, (∀ k, a + (c * r) • v k ∈ X) ∧ 0 < r := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, a + (c * r) • v k ∈ X := by
      refine eventually_all.2 fun k => ?_
      have hc : Continuous fun r : ℝ => a + (c * r) • v k := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds ((hc.tendsto 0).eventually
        (by simpa using mem_interior_iff_mem_nhds.1 ha))
    exact (h.and self_mem_nhdsWithin).exists
  refine ⟨⟨fun k => a + (c * r) • v k, fun k i => if i = i₀ then 2 * s k else 1, hr,
    fun k i => ?_⟩, r, s, hr0, hs, fun k l => ?_⟩
  · split_ifs
    · linarith [hs0 k]
    · exact one_pos
  · have hv : ∀ l, (fun i => if i = i₀ then 2 * s k else 1) ⬝ᵥ v l = 2 * s k * s l - s l ^ 2 := by
      intro l
      simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, h01.symm, ↓reduceIte,
        smul_eq_mul, mul_one]
      ring
    simp only [dotProduct_add, dotProduct_smul, hv, smul_eq_mul]
    ring

/-- **Theorem 3.18** (Chambers-Echenique, p. 54) for a consumption space in at least two goods with
an interior point: for finitely many observations (I) some dataset has every observation strictly
revealed preferred to every other one, and (II) some dataset has no comparisons between different
observations. -/
theorem theorem_3_18_interior [Finite κ] [Nontrivial ι] (hX : (interior X).Nonempty) :
    (∃ D : Dataset κ X, (∀ i j, D.GraphWeak i j ↔ i = j ∨ i ≠ j) ∧
      ∀ i j, D.GraphStrict i j ↔ i ≠ j) ∧
    ∃ D : Dataset κ X, (∀ i j, D.GraphWeak i j ↔ i = j) ∧ ∀ i j, ¬ D.GraphStrict i j := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne ι
  constructor
  · obtain ⟨D, r, s, hr, hs, h⟩ := graph_parabola (κ := κ) ha h01 1
    have hlt : ∀ i j, i ≠ j → D.GraphStrict i j := by
      intro i j hij
      have h1 := h i j
      have h2 : 0 < 1 * r * (s i - s j) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.2 (hs.ne hij)))
      exact sub_pos.1 (h1 ▸ h2)
    refine ⟨D, fun i j => iff_of_true ?_ (em _), fun i j => ⟨fun hij he => ?_, hlt i j⟩⟩
    · rcases eq_or_ne i j with rfl | hij
      · exact le_refl (D.p i ⬝ᵥ D.x i)
      · exact le_of_lt (hlt i j hij)
    · subst he
      exact lt_irrefl _ hij
  · obtain ⟨D, r, s, hr, hs, h⟩ := graph_parabola (κ := κ) ha h01 (-1)
    have hlt : ∀ i j, i ≠ j → D.p i ⬝ᵥ D.x i < D.p i ⬝ᵥ D.x j := by
      intro i j hij
      have h1 := h i j
      have h2 := mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.2 (hs.ne hij)))
      linarith
    refine ⟨D, fun i j => ⟨fun hij => ?_, ?_⟩, fun i j hij => ?_⟩
    · by_contra hne
      exact absurd (hlt i j hne) (not_lt.2 hij)
    · rintro rfl
      exact le_refl (D.p i ⬝ᵥ D.x i)
    · rcases eq_or_ne i j with rfl | hne
      · exact lt_irrefl _ hij
      · exact lt_asymm hij (hlt i j hne)

omit [Fintype ι] in
theorem graph_orthant_interior [Finite ι] : (interior (Set.Ici (0 : ι → ℝ))).Nonempty := by
  refine ⟨fun _ => 1, mem_interior_iff_mem_nhds.2 ?_⟩
  exact Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : ι => Set.Ioi (0 : ℝ))
    Set.finite_univ fun i _ => Ioi_mem_nhds one_pos) fun y hy => fun i => le_of_lt (hy i trivial)

/-- **Theorem 3.18** (Chambers-Echenique, p. 54), corrected: for `n ≥ 2` goods and any number `K` of
observations, both order pairs are revealed preference graphs of datasets in `ℝⁿ₊`. -/
theorem theorem_3_18 {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    (∃ D : Dataset (Fin K) (Set.Ici (0 : Fin n → ℝ)),
      (∀ i j, D.GraphWeak i j ↔ i = j ∨ i ≠ j) ∧ ∀ i j, D.GraphStrict i j ↔ i ≠ j) ∧
    ∃ D : Dataset (Fin K) (Set.Ici (0 : Fin n → ℝ)),
      (∀ i j, D.GraphWeak i j ↔ i = j) ∧ ∀ i j, ¬ D.GraphStrict i j := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact theorem_3_18_interior graph_orthant_interior

/-- **Theorem 3.18 is false as printed**: the ray `{(t, t) | t ≥ 0}` is a convex consumption space
in `ℝ²₊`, but neither order pair is the graph of two observations in it, because of two bundles on a
ray one is affordable whenever the other is. -/
theorem theorem_3_18_printed_false :
    ∃ X : Set (Fin 2 → ℝ), IsConsumptionSpace X ∧ Convex ℝ X ∧
      (¬ ∃ D : Dataset (Fin 2) X, (∀ i j, D.GraphWeak i j ↔ i = j ∨ i ≠ j) ∧
        ∀ i j, D.GraphStrict i j ↔ i ≠ j) ∧
      ¬ ∃ D : Dataset (Fin 2) X, (∀ i j, D.GraphWeak i j ↔ i = j) ∧
        ∀ i j, ¬ D.GraphStrict i j := by
  refine ⟨{y | 0 ≤ y 0 ∧ y 0 = y 1}, ⟨fun y hy i => ?_, fun y hy ε hε => ⟨ε / 2, by linarith,
    by linarith, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · fin_cases i
    · exact hy.1
    · exact hy.1.trans hy.2.le
  · simp only [Pi.add_apply]
    linarith [hy.1]
  · simp only [Pi.add_apply, hy.2]
  · rintro y ⟨h1, h2⟩ z ⟨h3, h4⟩ a b ha hb -
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h4]
  · rintro ⟨D, -, h⟩
    have h1 := (h 0 1).2 (by decide)
    have h2 := (h 1 0).2 (by decide)
    simp only [Dataset.GraphStrict, dotProduct, Fin.sum_univ_two, ← (D.mem 0).2,
      ← (D.mem 1).2, ← add_mul] at h1 h2
    have p0 := add_pos (D.price_pos 0 0) (D.price_pos 0 1)
    have p1 := add_pos (D.price_pos 1 0) (D.price_pos 1 1)
    exact lt_asymm (lt_of_mul_lt_mul_left h1 p0.le) (lt_of_mul_lt_mul_left h2 p1.le)
  · rintro ⟨D, h, -⟩
    have h1 := (h 0 1).not.2 (by decide)
    have h2 := (h 1 0).not.2 (by decide)
    simp only [Dataset.GraphWeak, dotProduct, Fin.sum_univ_two, ← (D.mem 0).2,
      ← (D.mem 1).2, ← add_mul, not_le] at h1 h2
    have p0 := add_pos (D.price_pos 0 0) (D.price_pos 0 1)
    have p1 := add_pos (D.price_pos 1 0) (D.price_pos 1 1)
    exact lt_asymm (lt_of_mul_lt_mul_left h1 p0.le) (lt_of_mul_lt_mul_left h2 p1.le)

/-! ### The constructions of the book -/

/-- The remark on p. 54 on sets other than the sphere: if the observed bundles are different and
each is the unique most expensive point of a set `S` at its prices, every observation is strictly
revealed preferred to every other one. -/
theorem claim_3_3_unique_maximizers (D : Dataset κ X) {S : Set (ι → ℝ)} (hS : ∀ k, D.x k ∈ S)
    (hinj : Function.Injective D.x)
    (hmax : ∀ k, ∀ y ∈ S, y ≠ D.x k → D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k) (i j : κ) :
    D.GraphStrict i j ↔ i ≠ j := by
  refine ⟨?_, fun hij => hmax i _ (hS j) (hinj.ne hij.symm)⟩
  rintro h rfl
  exact lt_irrefl _ h

/-- The dual remark: if the observed bundles are different and each is the unique cheapest point of
`S` at its prices, no two observations are comparable. -/
theorem claim_3_3_unique_minimizers (D : Dataset κ X) {S : Set (ι → ℝ)} (hS : ∀ k, D.x k ∈ S)
    (hinj : Function.Injective D.x)
    (hmin : ∀ k, ∀ y ∈ S, y ≠ D.x k → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ y) (i j : κ) :
    (D.GraphWeak i j ↔ i = j) ∧ ¬ D.GraphStrict i j := by
  have h : i ≠ j → D.p i ⬝ᵥ D.x i < D.p i ⬝ᵥ D.x j := fun hij =>
    hmin i _ (hS j) (hinj.ne hij.symm)
  refine ⟨⟨fun hw => ?_, ?_⟩, fun hs => ?_⟩
  · by_contra hij
    exact absurd (h hij) (not_lt.2 hw)
  · rintro rfl
    exact le_refl (D.p i ⬝ᵥ D.x i)
  · rcases eq_or_ne i j with rfl | hij
    · exact lt_irrefl _ hs
    · exact lt_asymm hs (h hij)

/-- The first construction on p. 54: for pairwise non-collinear strictly positive prices the most
expensive points of the unit sphere are unique, nonnegative and pairwise different, and the dataset
has the graph (I). -/
theorem claim_3_3_sphere [Nonempty ι] (p : κ → ι → ℝ) (hp : ∀ k i, 0 < p k i)
    (hcol : ∀ k l, k ≠ l → ¬ ∃ c : ℝ, 0 < c ∧ p k = c • p l) :
    ∃ D : Dataset κ (Set.Ici (0 : ι → ℝ)), D.p = p ∧ (∀ k, D.x k ⬝ᵥ D.x k = 1) ∧
      (∀ k y, y ⬝ᵥ y = 1 → y ≠ D.x k → p k ⬝ᵥ y < p k ⬝ᵥ D.x k) ∧
      ∀ i j, D.GraphStrict i j ↔ i ≠ j := by
  have hpp : ∀ k, 0 < p k ⬝ᵥ p k := fun k =>
    Finset.sum_pos (fun i _ => mul_pos (hp k i) (hp k i)) Finset.univ_nonempty
  let N : κ → ℝ := fun k => √(p k ⬝ᵥ p k)
  have hN : ∀ k, 0 < N k := fun k => Real.sqrt_pos.2 (hpp k)
  have hN2 : ∀ k, N k * N k = p k ⬝ᵥ p k := fun k => Real.mul_self_sqrt (hpp k).le
  let D : Dataset κ (Set.Ici (0 : ι → ℝ)) :=
    { x := fun k => (N k)⁻¹ • p k
      p := p
      mem := fun k => Set.mem_Ici.2 fun i => (mul_pos (inv_pos.2 (hN k)) (hp k i)).le
      price_pos := hp }
  have hpx : ∀ k, p k = N k • D.x k := fun k => by
    simp only [D]
    rw [smul_smul, mul_inv_cancel₀ (hN k).ne', one_smul]
  have h1 : ∀ k, D.x k ⬝ᵥ D.x k = 1 := fun k => by
    simp only [D, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hN2]
    have := (hN k).ne'
    field_simp
  have hmax : ∀ k y, y ⬝ᵥ y = 1 → y ≠ D.x k → p k ⬝ᵥ y < p k ⬝ᵥ D.x k := by
    intro k y hy hne
    have h2 : 0 < (y - D.x k) ⬝ᵥ (y - D.x k) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.2 (sub_ne_zero.2 hi)⟩
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hy, h1, dotProduct_comm y] at h2
    have h3 : ∀ v, p k ⬝ᵥ v = N k * (D.x k ⬝ᵥ v) := fun v => by
      conv_lhs => rw [hpx k, smul_dotProduct, smul_eq_mul]
    rw [h3, h3, h1]
    exact mul_lt_mul_of_pos_left (by linarith) (hN k)
  have hinj : Function.Injective D.x := by
    intro k l hkl
    by_contra hne
    refine hcol k l hne ⟨N k * (N l)⁻¹, mul_pos (hN k) (inv_pos.2 (hN l)), ?_⟩
    rw [hpx k, hkl, mul_smul]
  exact ⟨D, rfl, h1, hmax, claim_3_3_unique_maximizers D (S := {y | y ⬝ᵥ y = 1}) h1 hinj hmax⟩

/-- The second construction on p. 54: for pairwise non-collinear strictly positive prices the
cheapest points of `{x ≥ 0 | ∏ xᵢ ≥ 1}` are unique and pairwise different, and the dataset has the
graph (II). -/
theorem claim_3_3_product [Nonempty ι] (p : κ → ι → ℝ) (hp : ∀ k i, 0 < p k i)
    (hcol : ∀ k l, k ≠ l → ¬ ∃ c : ℝ, 0 < c ∧ p k = c • p l) :
    ∃ D : Dataset κ (Set.Ici (0 : ι → ℝ)), D.p = p ∧ (∀ k, 1 ≤ ∏ i, D.x k i) ∧
      (∀ k y, 0 ≤ y → 1 ≤ ∏ i, y i → y ≠ D.x k → p k ⬝ᵥ D.x k < p k ⬝ᵥ y) ∧
      ∀ i j, (D.GraphWeak i j ↔ i = j) ∧ ¬ D.GraphStrict i j := by
  have hc : ∀ k, ∃ c : ℝ, 0 < c ∧ c ^ Fintype.card ι = ∏ i, p k i := fun k =>
    have h0 : 0 < ∏ i, p k i := Finset.prod_pos fun i _ => hp k i
    ⟨(∏ i, p k i) ^ ((Fintype.card ι : ℝ)⁻¹), Real.rpow_pos_of_pos h0 _,
      Real.rpow_inv_natCast_pow h0.le Fintype.card_ne_zero⟩
  choose c hc0 hc using hc
  let D : Dataset κ (Set.Ici (0 : ι → ℝ)) :=
    { x := fun k i => c k / p k i
      p := p
      mem := fun k => Set.mem_Ici.2 fun i => (div_pos (hc0 k) (hp k i)).le
      price_pos := hp }
  have hprod : ∀ k, ∏ i, D.x k i = 1 := fun k => by
    simp only [D]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hc k,
      div_self (Finset.prod_pos fun i _ => hp k i).ne']
  have hmin : ∀ k y, 0 ≤ y → 1 ≤ ∏ i, y i → y ≠ D.x k → p k ⬝ᵥ D.x k < p k ⬝ᵥ y := by
    intro k y hy h1 hne
    have hy0 : ∀ i, 0 < y i := by
      intro i
      refine lt_of_le_of_ne (hy i) fun h0 => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0.symm] at h1
      linarith
    let t : ι → ℝ := fun i => p k i * y i / c k
    have ht : ∀ i, 0 < t i := fun i => div_pos (mul_pos (hp k i) (hy0 i)) (hc0 k)
    have htp : 1 ≤ ∏ i, t i := by
      simp only [t]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, hc k, mul_div_cancel_left₀ _ (Finset.prod_pos fun i _ => hp k i).ne']
      exact h1
    have hlog : 0 ≤ ∑ i, Real.log (t i) := by
      rw [← Real.log_prod fun i _ => (ht i).ne']
      exact Real.log_nonneg htp
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have htj : t j ≠ 1 := by
      intro h
      refine hj ?_
      simp only [t, div_eq_one_iff_eq (hc0 k).ne'] at h
      simp only [D]
      rw [eq_div_iff (hp k j).ne', mul_comm]
      exact h
    have hsum : ∑ i, Real.log (t i) < ∑ i, (t i - 1) :=
      Finset.sum_lt_sum (fun i _ => Real.log_le_sub_one_of_pos (ht i))
        ⟨j, Finset.mem_univ j, Real.log_lt_sub_one_of_pos (ht j) htj⟩
    have h2 : p k ⬝ᵥ y - p k ⬝ᵥ D.x k = c k * ∑ i, (t i - 1) := by
      rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hp k i).ne'
      have := (hc0 k).ne'
      simp only [D, t]
      field_simp
    have h3 := mul_pos (hc0 k) (hlog.trans_lt hsum)
    linarith
  have hinj : Function.Injective D.x := by
    intro k l hkl
    by_contra hne
    refine hcol k l hne ⟨c k / c l, div_pos (hc0 k) (hc0 l), funext fun i => ?_⟩
    have h1 : c k / p k i = c l / p l i := congrFun hkl i
    have := (hp k i).ne'
    have := (hp l i).ne'
    have := (hc0 l).ne'
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp at h1 ⊢
    linarith
  exact ⟨D, rfl, fun k => (hprod k).ge, hmin,
    claim_3_3_unique_minimizers D (S := {y | 0 ≤ y ∧ 1 ≤ ∏ i, y i})
      (fun k => ⟨D.mem k, (hprod k).ge⟩) hinj fun k y hy => hmin k y hy.1 hy.2⟩

omit [Fintype ι] in
/-- With at least two goods there are arbitrarily many pairwise non-collinear strictly positive
price vectors, as the two constructions need. -/
theorem graph_noncollinear_prices [Nontrivial ι] (K : ℕ) :
    ∃ p : Fin K → ι → ℝ, (∀ k i, 0 < p k i) ∧
      ∀ k l, k ≠ l → ¬ ∃ c : ℝ, 0 < c ∧ p k = c • p l := by
  classical
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne ι
  refine ⟨fun k i => if i = i₀ then ((k : ℕ) : ℝ) + 1 else 1, fun k i => ?_, ?_⟩
  · simp only
    split_ifs <;> positivity
  · rintro k l hkl ⟨c, -, hc⟩
    have h1 := congrFun hc i₁
    have h0 := congrFun hc i₀
    simp only [h01.symm, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_one] at h0 h1
    rw [← h1, one_mul, add_left_inj, Nat.cast_inj] at h0
    exact hkl (Fin.ext h0)

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Claims in the chapter references

Chambers and Echenique, *Revealed Preference Theory*, §3.4, pp. 54-56.

* Samuelson's version of the strong axiom, with quasi-acyclicity in place of acyclicity, is
  equivalent to SARP (`claim_3_4_samuelson`).
* For three goods the absence of short cycles is not enough for GARP: `claim_3_4_all_lengths` has a
  finite dataset for every length, and `claim_3_4_kamiya` is the case of cycles of length up to
  three, for which the book refers to Kamiya (1963).
* For infinite datasets GARP characterises quasiconcave rationalization (Reny, 2014):
  `claim_3_4_reny`. An infinite dataset that satisfies GARP need not have a concave
  rationalization: `claim_3_4_infinite_not_concave`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen TransGen)

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-! ### Samuelson's strong axiom -/

/-- Samuelson's condition, p. 55, that the strong revealed preference pair be quasi-acyclic, is
equivalent to SARP: in a cycle of `≽ˢ` closed by `≻ˢ`, repetitions of a bundle can be left out. -/
theorem claim_3_4_samuelson (D : Dataset κ X) :
    QuasiAcyclicPair D.Revealed D.StrongStrict ↔ D.SARP := by
  refine ⟨fun h => ?_, fun h => h.quasiAcyclicPair D.strong_isOrderPair⟩
  intro x y hxy hyx
  have key : x = y ∨ TransGen D.StrongStrict x y := by
    clear hyx
    induction hxy with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      by_cases he : b = c
      · exact he ▸ ih
      · rcases ih with rfl | ih
        · exact Or.inr (TransGen.single ⟨hbc, he⟩)
        · exact Or.inr (ih.tail ⟨hbc, he⟩)
  rcases key with rfl | hT
  · exact hyx.2 rfl
  · exact h x y hT hyx.1

/-! ### Cycles of any length for three goods -/

/-- Observations `0, …, n` of three goods. The bundles are `(s, s², M - s - s²)`, `s = 0, …, n`,
in a plane. At the prices of observation `s < n` only the bundles `s` and `s + 1` are affordable,
and at those of observation `n` only `n` and, for less, `0`. -/
noncomputable def strongCycleData (n : ℕ) : Dataset (Fin (n + 1)) (Set.Ici (0 : Fin 3 → ℝ)) where
  x s := ![(s : ℕ), ((s : ℕ) : ℝ) ^ 2, n + (n : ℝ) ^ 2 - (s : ℕ) - ((s : ℕ) : ℝ) ^ 2]
  p s := if (s : ℕ) < n then ![2 * n + 2 - (2 * (s : ℕ) + 1), 2 * n + 3, 2 * n + 2]
    else ![3 * n + 5 / 2, 2 * n + 1, 2 * n + 2]
  mem s := by
    have h1 : ((s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 s.2
    have h2 : (0 : ℝ) ≤ (s : ℕ) := Nat.cast_nonneg _
    refine Set.mem_Ici.2 fun i => ?_
    fin_cases i
    · exact h2
    · exact sq_nonneg (((s : ℕ) : ℝ))
    · change (0 : ℝ) ≤ n + (n : ℝ) ^ 2 - (s : ℕ) - ((s : ℕ) : ℝ) ^ 2
      nlinarith
  price_pos s i := by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    split_ifs with h
    · have h1 : ((s : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
      fin_cases i
      · change (0 : ℝ) < 2 * n + 2 - (2 * (s : ℕ) + 1)
        linarith
      · change (0 : ℝ) < 2 * n + 3
        linarith
      · change (0 : ℝ) < 2 * n + 2
        linarith
    · fin_cases i
      · change (0 : ℝ) < 3 * n + 5 / 2
        linarith
      · change (0 : ℝ) < 2 * n + 1
        linarith
      · change (0 : ℝ) < 2 * n + 2
        linarith

theorem strongCycleData_cost_lt {n : ℕ} {s : Fin (n + 1)} (h : (s : ℕ) < n) (t : Fin (n + 1)) :
    (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x t -
      (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x s =
        ((t : ℕ) - (s : ℕ) : ℝ) * ((t : ℕ) - (s : ℕ) - 1) := by
  simp only [strongCycleData, h, ↓reduceIte, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem strongCycleData_cost_last {n : ℕ} {s : Fin (n + 1)} (h : (s : ℕ) = n) (t : Fin (n + 1)) :
    (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x t -
      (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x s =
        ((n : ℝ) - (t : ℕ)) * ((t : ℕ) - 1 / 2) := by
  simp only [strongCycleData, h, lt_irrefl, ↓reduceIte, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem strongCycleData_injective (n : ℕ) : Function.Injective (strongCycleData n).x := by
  intro s t h
  have h0 : ((s : ℕ) : ℝ) = (t : ℕ) := congrFun h 0
  exact Fin.ext (by exact_mod_cast h0)

/-- The comparisons in the data: a bundle is affordable only if its number is at most one higher. -/
theorem strongCycleData_revealed {n : ℕ} {s t : Fin (n + 1)}
    (h : (strongCycleData n).Revealed ((strongCycleData n).x s) ((strongCycleData n).x t)) :
    (t : ℕ) ≤ s + 1 := by
  obtain ⟨k, hk, hle⟩ := h
  obtain rfl := strongCycleData_injective n hk
  by_contra hn
  have h1 : ((s : ℕ) : ℝ) + 2 ≤ (t : ℕ) := by exact_mod_cast (by lia : (s : ℕ) + 2 ≤ t)
  have ht := t.2
  have h2 := strongCycleData_cost_lt (by lia : (s : ℕ) < n) t
  nlinarith

/-- Strict comparisons in the data: only the last bundle, with the first. -/
theorem strongCycleData_strict {n : ℕ} {s t : Fin (n + 1)}
    (h : (strongCycleData n).StrictlyRevealed ((strongCycleData n).x s)
      ((strongCycleData n).x t)) : (s : ℕ) = n ∧ (t : ℕ) = 0 := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain rfl := strongCycleData_injective n hk
  rcases (Nat.lt_succ_iff.1 s.2).lt_or_eq with hs | hs
  · exfalso
    have h2 := strongCycleData_cost_lt hs t
    rcases le_or_gt (t : ℕ) s with h3 | h3
    · have h4 : ((t : ℕ) : ℝ) ≤ (s : ℕ) := by exact_mod_cast h3
      nlinarith
    · have h4 : ((s : ℕ) : ℝ) + 1 ≤ (t : ℕ) := by exact_mod_cast h3
      nlinarith
  · refine ⟨hs, ?_⟩
    by_contra h0
    have h2 := strongCycleData_cost_last hs t
    have h3 : (1 : ℝ) ≤ (t : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have h4 : ((t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 t.2
    nlinarith

/-- For three goods, excluding cycles up to a given length is not enough, however large the length:
for every `n ≥ 1` some finite dataset in `ℝ³₊` has no cycle of length at most `n` but violates GARP.
The book (p. 55) mentions this for demand functions (Shafer, 1977). -/
theorem claim_3_4_all_lengths (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : Dataset (Fin (n + 1)) (Set.Ici (0 : Fin 3 → ℝ)), ¬ D.GARP ∧ ¬ D.LNSRationalizable ∧
      ∀ L ≤ n, ∀ x, ¬ IsCycle D.Revealed D.StrictlyRevealed L x := by
  have hng : ¬ (strongCycleData n).GARP := by
    intro h
    have hchain : ∀ s : ℕ, ∀ hs : s < n + 1, ReflTransGen (strongCycleData n).Revealed
        ((strongCycleData n).x 0) ((strongCycleData n).x ⟨s, hs⟩) := by
      intro s
      induction s with
      | zero => exact fun _ => ReflTransGen.refl
      | succ s ih =>
        intro hs
        refine (ih (by lia)).tail ⟨⟨s, by lia⟩, rfl, ?_⟩
        have h2 := strongCycleData_cost_lt (s := ⟨s, by lia⟩) (by simp only; lia) ⟨s + 1, hs⟩
        push_cast at h2
        rw [add_sub_cancel_left, sub_self, mul_zero] at h2
        linarith
    refine h _ _ (hchain n (by lia)) ⟨⟨n, by lia⟩, rfl, ?_⟩
    have h2 := strongCycleData_cost_last (s := ⟨n, by lia⟩) rfl (0 : Fin (n + 1))
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Fin.val_zero, Nat.cast_zero] at h2
    linarith
  refine ⟨strongCycleData n, hng, fun h => hng h.garp, ?_⟩
  rintro L hL x ⟨h1, hR, hP⟩
  have hobs : ∀ i, i < L → ∃ s, x i = (strongCycleData n).x s := by
    intro i hi
    by_cases h : i + 1 < L
    · obtain ⟨k, hk, -⟩ := hR i h
      exact ⟨k, hk⟩
    · obtain ⟨k, hk, -⟩ := hP
      exact ⟨k, (congrArg x (by lia : i = L - 1)).trans hk⟩
  obtain ⟨a, ha⟩ := hobs 0 (by lia)
  obtain ⟨b, hb⟩ := hobs (L - 1) (by lia)
  rw [ha, hb] at hP
  obtain ⟨hbn, ha0⟩ := strongCycleData_strict hP
  have key : ∀ i, i < L → ∀ s, x i = (strongCycleData n).x s → (s : ℕ) ≤ i := by
    intro i
    induction i with
    | zero =>
      intro _ s hs
      obtain rfl := strongCycleData_injective n (ha.symm.trans hs)
      exact ha0.le
    | succ i ih =>
      intro hi s hs
      obtain ⟨t, ht⟩ := hobs i (by lia)
      have h2 := hR i hi
      rw [ht, hs] at h2
      exact (strongCycleData_revealed h2).trans (Nat.succ_le_succ (ih (by lia) t ht))
  have := key (L - 1) (by lia) b hb
  lia

/-- Finite data on three goods without cycles of length two or three that have no locally
nonsatiated weak rationalization, p. 55 (Kamiya, 1963; the example here is a different one). -/
theorem claim_3_4_kamiya :
    ∃ D : Dataset (Fin 4) (Set.Ici (0 : Fin 3 → ℝ)), ¬ D.LNSRationalizable ∧
      ∀ L ≤ 3, ∀ x, ¬ IsCycle D.Revealed D.StrictlyRevealed L x :=
  let ⟨D, _, h1, h2⟩ := claim_3_4_all_lengths 3 (by norm_num)
  ⟨D, h1, h2⟩

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Infinite datasets

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 56, on the paper of Reny (2014).

* `claim_3_4_reny`: a dataset with any number of observations satisfies GARP iff some quasiconcave
  and weakly increasing utility gives each observed bundle at least the utility of every bundle in
  its budget, and strictly more than every bundle that costs less.
* `claim_3_4_infinite_not_concave`: a countable dataset for two goods that satisfies GARP but is not
  weakly rationalized by any concave and locally nonsatiated utility.

The utility in the first result is a weighted sum over the bundles `r` with rational coordinates of
the indicators of nested convex sets.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The bundles that are not below the budget of any observation ranked with `j` or lower, and above
the budget of every observation ranked strictly lower. `B` ranks the bundles. -/
def strongUpper (D : Dataset κ X) (B : (ι → ℝ) → (ι → ℝ) → Prop) (j : κ) : Set (ι → ℝ) :=
  {z | ∀ l, (B (D.x j) (D.x l) → D.p l ⬝ᵥ D.x l ≤ D.p l ⬝ᵥ z) ∧
    (StrictPart B (D.x j) (D.x l) → D.p l ⬝ᵥ D.x l < D.p l ⬝ᵥ z)}

theorem strongUpper_convex (D : Dataset κ X) (B : (ι → ℝ) → (ι → ℝ) → Prop) (j : κ) :
    Convex ℝ (strongUpper D B j) := by
  intro y hy z hz a b ha hb hab l
  obtain rfl : b = 1 - a := by linarith
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  · have h1 := mul_le_mul_of_nonneg_left ((hy l).1 h) ha
    have h2 := mul_le_mul_of_nonneg_left ((hz l).1 h) hb
    linarith
  · have h1 := (hy l).2 h
    have h2 := (hz l).2 h
    rcases ha.eq_or_lt with rfl | ha
    · linarith
    · have h3 := mul_lt_mul_of_pos_left h1 ha
      have h4 := mul_le_mul_of_nonneg_left h2.le hb
      linarith

theorem strongUpper_upward (D : Dataset κ X) (B : (ι → ℝ) → (ι → ℝ) → Prop) (j : κ)
    {y z : ι → ℝ} (hy : y ∈ strongUpper D B j) (hyz : y ≤ z) : z ∈ strongUpper D B j := fun l =>
  ⟨fun h => ((hy l).1 h).trans (strong_dot_le (D.price_pos l) hyz),
    fun h => ((hy l).2 h).trans_le (strong_dot_le (D.price_pos l) hyz)⟩

theorem strongUpper_antitone (D : Dataset κ X) {B : (ι → ℝ) → (ι → ℝ) → Prop}
    (hB : IsPreference B) {i j : κ} (hij : B (D.x i) (D.x j)) :
    strongUpper D B i ⊆ strongUpper D B j := fun _ hz l =>
  ⟨fun h => (hz l).1 (hB.trans _ _ _ hij h), fun h => (hz l).2 (hB.trans.weak_strict hij h)⟩

/-- Sufficiency in Reny's theorem, with a utility on all of `ℝⁿ`. -/
theorem strong_reny_sufficiency (D : Dataset κ X) (h : D.GARP) :
    ∃ u : (ι → ℝ) → ℝ, QuasiconcaveOn ℝ Set.univ u ∧ Monotone u ∧
      (∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → u y ≤ u (D.x k)) ∧
      ∀ k y, D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k → u y < u (D.x k) := by
  obtain ⟨B, hB, hw, hs⟩ := (theorem_1_5 D.garp_isOrderPair).2 h
  have hnest : ∀ i j, strongUpper D B i ⊆ strongUpper D B j ∨
      strongUpper D B j ⊆ strongUpper D B i := fun i j =>
    (hB.complete (D.x i) (D.x j)).imp (strongUpper_antitone D hB) (strongUpper_antitone D hB)
  have hself : ∀ k, D.x k ∈ strongUpper D B k := fun k l =>
    ⟨fun hl => not_lt.1 fun hlt => (hs _ _ ⟨l, rfl, hlt⟩).2 hl,
      fun hl => not_le.1 fun hle => hl.2 (hw _ _ ⟨l, rfl, hle⟩)⟩
  have hbud : ∀ k j y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ∈ strongUpper D B j →
      D.x k ∈ strongUpper D B j := by
    intro k j y hy hyj
    have hkj : B (D.x k) (D.x j) := by
      by_contra hn
      exact absurd hy (not_le.2 ((hyj k).2 (hB.complete.strictPart_iff.2 hn)))
    exact strongUpper_antitone D hB hkj (hself k)
  let Q := ι → ℚ
  let r : Q → ι → ℝ := fun q i => (q i : ℝ)
  let W : Q → Set (ι → ℝ) := fun q => {z | ∃ j, r q ∉ strongUpper D B j ∧ z ∈ strongUpper D B j}
  have hWup : ∀ q y z, y ≤ z → y ∈ W q → z ∈ W q := fun q y z hyz ⟨j, h1, h2⟩ =>
    ⟨j, h1, strongUpper_upward D B j h2 hyz⟩
  have hWconv : ∀ q, Convex ℝ (W q) := by
    rintro q y ⟨i, h1, h2⟩ z ⟨j, h3, h4⟩ a b ha hb hab
    rcases hnest i j with hij | hij
    · exact ⟨j, h3, strongUpper_convex D B j (hij h2) h4 ha hb hab⟩
    · exact ⟨i, h1, strongUpper_convex D B i h2 (hij h4) ha hb hab⟩
  have hWnest : ∀ y z, (∀ q, y ∈ W q → z ∈ W q) ∨ ∀ q, z ∈ W q → y ∈ W q := by
    intro y z
    by_contra hn
    rw [not_or, not_forall, not_forall] at hn
    obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hn
    rw [Classical.not_imp] at hq hq'
    obtain ⟨⟨i, h1, h2⟩, h3⟩ := hq
    obtain ⟨⟨j, h4, h5⟩, h6⟩ := hq'
    rcases hnest i j with hij | hij
    · exact h6 ⟨j, h4, hij h2⟩
    · exact h3 ⟨i, h1, hij h5⟩
  obtain ⟨w, hw0, hsum⟩ := Kreps.ChoicePreferenceUtility.exists_positive_summable Q
  let u : (ι → ℝ) → ℝ := fun z => ∑' q, Set.indicator {q | z ∈ W q} w q
  have hle : ∀ y z, (∀ q, y ∈ W q → z ∈ W q) → u y ≤ u z := fun y z hyz =>
    Summable.tsum_le_tsum (fun q => Set.indicator_le_indicator_of_subset
      (fun q hq => hyz q hq) (fun q => (hw0 q).le) q) (hsum.indicator _) (hsum.indicator _)
  refine ⟨u, ?_, fun y z hyz => hle y z fun q => hWup q y z hyz,
    fun k y hy => hle _ _ fun q ⟨j, h1, h2⟩ => ⟨j, h1, hbud k j y hy h2⟩, fun k y hy => ?_⟩
  · rw [quasiconcaveOn_iff_min_le, and_iff_right convex_univ]
    intro y _ z _ a b ha hb hab
    rcases hWnest y z with hyz | hyz
    · exact (min_le_left _ _).trans (hle _ _ fun q hq => hWconv q hq (hyz q hq) ha hb hab)
    · exact (min_le_right _ _).trans (hle _ _ fun q hq => hWconv q (hyz q hq) hq ha hb hab)
  · have hc : Continuous fun v : ι → ℝ => D.p k ⬝ᵥ v :=
      Continuous.dotProduct continuous_const continuous_id
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) y hy
    have hq : ∀ i, ∃ q : ℚ, y i < q ∧ (q : ℝ) < y i + ε := fun i =>
      exists_rat_btwn (by linarith)
    choose q hq1 hq2 using hq
    have hrk : D.p k ⬝ᵥ r q < D.p k ⬝ᵥ D.x k := by
      refine hball ((dist_pi_lt_iff hε).2 fun i => ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> simp only [r] <;> linarith [hq1 i, hq2 i]
    have h1 : r q ∉ strongUpper D B k := fun hr =>
      absurd hrk (not_lt.2 ((hr k).1 (hB.refl _)))
    have h2 : D.x k ∈ W q := ⟨k, h1, hself k⟩
    have h3 : y ∉ W q := fun ⟨j, h4, h5⟩ =>
      h4 (strongUpper_upward D B j h5 fun i => (hq1 i).le)
    refine Summable.tsum_lt_tsum (i := q) (fun q' => Set.indicator_le_indicator_of_subset
      (show {q | y ∈ W q} ⊆ {q | D.x k ∈ W q} from
        fun q'' ⟨j, h4, h5⟩ => ⟨j, h4, hbud k j y hy.le h5⟩) (fun q => (hw0 q).le) q') ?_
      (hsum.indicator _) (hsum.indicator _)
    rw [Set.indicator_of_notMem (by exact h3), Set.indicator_of_mem (by exact h2)]
    exact hw0 q

/-- **Reny's theorem**, p. 56: for a dataset of any cardinality, GARP is necessary and sufficient
for a quasiconcave rationalization. The rationalization is weakly increasing and gives an observed
bundle strictly more utility than every bundle that costs less; without the last property every
dataset would be rationalized by a constant. -/
theorem claim_3_4_reny (hX : Convex ℝ X) (D : Dataset κ X) :
    (∃ u : (ι → ℝ) → ℝ, QuasiconcaveOn ℝ X u ∧ MonotoneOn u X ∧ D.UtilityRationalizes u ∧
      ∀ k, ∀ y ∈ X, D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k → u y < u (D.x k)) ↔ D.GARP := by
  constructor
  · rintro ⟨u, -, -, h1, h2⟩
    have hu := represents_self (fun y : X => u y)
    rintro x y hxy ⟨k, rfl, hk⟩
    obtain ⟨hx, hle⟩ := strong_chain (D := D) hu.isPreference
      (fun k y hy => h1 k y y.2 hy) hxy (D.mem k)
    exact absurd (h2 k x hx hk) (not_lt.2 hle)
  · intro h
    obtain ⟨u, h1, h2, h3, h4⟩ := strong_reny_sufficiency D h
    refine ⟨u, fun c => ?_, h2.monotoneOn X, fun k y _ => h3 k y, fun k y _ => h4 k y⟩
    have h5 := (h1 c).inter hX
    convert h5 using 1
    ext z
    simp [and_comm]

/-! ### An infinite dataset without a concave rationalization -/

/-- A decreasing sequence with limit one: `1 + a / 4 ^ j` at `2 j` and `1 + b / 4 ^ j` at
`2 j + 1`. -/
noncomputable def strongLevel (a b : ℝ) (i : ℕ) : ℝ :=
  1 + (if i % 2 = 0 then a else b) / 4 ^ (i / 2)

theorem strongLevel_even (a b : ℝ) (j : ℕ) : strongLevel a b (2 * j) = 1 + a / 4 ^ j := by
  simp [strongLevel]

theorem strongLevel_odd (a b : ℝ) (j : ℕ) : strongLevel a b (2 * j + 1) = 1 + b / 4 ^ j := by
  have h1 : (2 * j + 1) % 2 = 1 := by lia
  have h2 : (2 * j + 1) / 2 = j := by lia
  simp [strongLevel, h1, h2]

theorem strongLevel_gt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    1 < strongLevel a b i := by
  rw [strongLevel]
  split_ifs
  · have := div_pos ha (pow_pos (by norm_num : (0 : ℝ) < 4) (i / 2))
    linarith
  · have := div_pos hb (pow_pos (by norm_num : (0 : ℝ) < 4) (i / 2))
    linarith

theorem strongLevel_strictAnti {a b : ℝ} (hab : b < a) (hb : a < 4 * b) :
    StrictAnti (strongLevel a b) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  have h4 : ∀ j : ℕ, (0 : ℝ) < 4 ^ j := fun j => pow_pos (by norm_num) j
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [strongLevel_odd, strongLevel_even]
    have := div_lt_div_of_pos_right hab (h4 j)
    linarith
  · have h1 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    rw [h1, strongLevel_odd, strongLevel_even]
    have h2 : a / 4 ^ (j + 1) = a / 4 / 4 ^ j := by
      rw [pow_succ]
      have := (h4 j).ne'
      field_simp
    have := div_lt_div_of_pos_right (show a / 4 < b by linarith) (h4 j)
    rw [h2]
    linarith

/-- For every `i` the two corners of the budget line with intercepts `α i` and `β i` are demanded.
The lines shrink to the line with intercepts one, and the gaps between consecutive lines grow by the
factor two at one of the two axes, alternately. -/
noncomputable def strongLinesData : Dataset (ℕ × Bool) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k.2 then ![strongLevel 4 3 k.1, 0] else ![0, strongLevel (3 / 2) (1 / 2) k.1]
  p k := ![(strongLevel 4 3 k.1)⁻¹, (strongLevel (3 / 2) (1 / 2) k.1)⁻¹]
  mem k := by
    have h1 := strongLevel_gt_one (a := 4) (b := 3) (by norm_num) (by norm_num) k.1
    have h2 := strongLevel_gt_one (a := 3 / 2) (b := 1 / 2) (by norm_num) (by norm_num) k.1
    refine Set.mem_Ici.2 fun i => ?_
    split_ifs <;> fin_cases i
    · exact (zero_lt_one.trans h1).le
    · exact le_refl (0 : ℝ)
    · exact le_refl (0 : ℝ)
    · exact (zero_lt_one.trans h2).le
  price_pos k i := by
    have h1 := strongLevel_gt_one (a := 4) (b := 3) (by norm_num) (by norm_num) k.1
    have h2 := strongLevel_gt_one (a := 3 / 2) (b := 1 / 2) (by norm_num) (by norm_num) k.1
    fin_cases i
    · exact inv_pos.2 (zero_lt_one.trans h1)
    · exact inv_pos.2 (zero_lt_one.trans h2)

/-- Three points on a line and a concave function: if the lower gap is twice the upper one, so is,
at least, the difference of the values. -/
theorem strong_concave_gap {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {a b c : ℝ} (hc : 0 ≤ c)
    (hgap : b - c = 2 * (a - b)) (hab : b < a) : 2 * (f a - f b) ≤ f b - f c := by
  have h := hf.2 (Set.mem_Ici.2 (by linarith : 0 ≤ a)) (Set.mem_Ici.2 hc)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have h1 : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • c = b := by
    rw [smul_eq_mul, smul_eq_mul]
    linarith
  rw [h1, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **An infinite dataset may satisfy GARP without having a concave rationalization**, p. 56. By
`claim_3_4_reny` the data do have a quasiconcave one. -/
theorem claim_3_4_infinite_not_concave :
    ∃ D : Dataset (ℕ × Bool) (Set.Ici (0 : Fin 2 → ℝ)), D.GARP ∧
      ¬ ∃ u : (Fin 2 → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ D.UtilityRationalizes u ∧
        ∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), ∀ ε > 0, ∃ y ∈ Set.Ici (0 : Fin 2 → ℝ),
          dist x y < ε ∧ u x < u y := by
  let α : ℕ → ℝ := strongLevel 4 3
  let β : ℕ → ℝ := strongLevel (3 / 2) (1 / 2)
  have hα1 : ∀ i, 1 < α i := strongLevel_gt_one (by norm_num) (by norm_num)
  have hβ1 : ∀ i, 1 < β i := strongLevel_gt_one (by norm_num) (by norm_num)
  have hα0 : ∀ i, 0 < α i := fun i => zero_lt_one.trans (hα1 i)
  have hβ0 : ∀ i, 0 < β i := fun i => zero_lt_one.trans (hβ1 i)
  have hα : StrictAnti α := strongLevel_strictAnti (by norm_num) (by norm_num)
  have hβ : StrictAnti β := strongLevel_strictAnti (by norm_num) (by norm_num)
  have hp : ∀ k y, strongLinesData.p k ⬝ᵥ y = (α k.1)⁻¹ * y 0 + (β k.1)⁻¹ * y 1 := fun k y => by
    simp [strongLinesData, dotProduct, Fin.sum_univ_two, α, β]
  have hx1 : ∀ i, strongLinesData.x (i, true) = ![α i, 0] := fun i => rfl
  have hx2 : ∀ i, strongLinesData.x (i, false) = ![0, β i] := fun i => rfl
  have hself : ∀ k, strongLinesData.p k ⬝ᵥ strongLinesData.x k = 1 := by
    rintro ⟨i, _ | _⟩
    · rw [hp, hx2]
      simp [(hβ0 i).ne']
    · rw [hp, hx1]
      simp [(hα0 i).ne']
  have hcost : ∀ k l, (strongLinesData.p k ⬝ᵥ strongLinesData.x l ≤ 1 → k.1 ≤ l.1) ∧
      (strongLinesData.p k ⬝ᵥ strongLinesData.x l < 1 ↔ k.1 < l.1) := by
    rintro k ⟨j, _ | _⟩
    · rw [hp, hx2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [inv_mul_le_one₀ (hβ0 _), inv_mul_lt_one₀ (hβ0 _), hβ.le_iff_ge, hβ.lt_iff_gt]
      exact ⟨id, Iff.rfl⟩
    · rw [hp, hx1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [inv_mul_le_one₀ (hα0 _), inv_mul_lt_one₀ (hα0 _), hα.le_iff_ge, hα.lt_iff_gt]
      exact ⟨id, Iff.rfl⟩
  refine ⟨strongLinesData, ?_, ?_⟩
  · rintro x y hxy ⟨k, rfl, hk⟩
    have key : ∃ j, x = strongLinesData.x j ∧ j.1 ≤ k.1 := by
      clear hk
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨k, rfl, le_rfl⟩
      | head hac _ ih =>
        obtain ⟨i, rfl, hi⟩ := hac
        obtain ⟨j, rfl, hj⟩ := ih
        rw [hself] at hi
        exact ⟨i, rfl, ((hcost i j).1 hi).trans hj⟩
    obtain ⟨j, rfl, hj⟩ := key
    rw [hself] at hk
    exact absurd ((hcost k j).2.1 hk) (not_lt.2 hj)
  · rintro ⟨u, hconc, hr, hL⟩
    have hstrict : ∀ k, ∀ y ∈ Set.Ici (0 : Fin 2 → ℝ), strongLinesData.p k ⬝ᵥ y < 1 →
        u y < u (strongLinesData.x k) := by
      intro k y hy hlt
      have hc : Continuous fun v : Fin 2 → ℝ => strongLinesData.p k ⬝ᵥ v :=
        Continuous.dotProduct continuous_const continuous_id
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) y hlt
      obtain ⟨z, hz, hyz, huz⟩ := hL y hy ε hε
      have h1 : strongLinesData.p k ⬝ᵥ z < 1 := hb (by rwa [Metric.mem_ball, dist_comm])
      exact huz.trans_le (hr k z hz (by rw [hself]; exact h1.le))
    let f : ℕ → ℝ := fun i => u ![α i, 0]
    have hf : ∀ i, f i = u ![0, β i] := by
      intro i
      refine le_antisymm ?_ ?_
      · refine hr (i, false) _ (strongLinesData.mem (i, true)) ?_
        rw [hself]
        exact (hself (i, true)).le
      · refine hr (i, true) _ (strongLinesData.mem (i, false)) ?_
        rw [hself]
        exact (hself (i, false)).le
    have hdec : ∀ i, f (i + 1) < f i := fun i =>
      hstrict (i, true) _ (strongLinesData.mem (i + 1, true))
        ((hcost (i, true) (i + 1, true)).2.2 (Nat.lt_succ_self i))
    have hanti : ∀ i, f i ≤ f 0 := fun i =>
      (strictAnti_nat_of_succ_lt hdec).antitone (Nat.zero_le i)
    have hlow : ∀ i, u ![1, 0] ≤ f i := by
      intro i
      refine hr (i, true) _ (Set.mem_Ici.2 fun j => by fin_cases j <;> norm_num) ?_
      rw [hself, hp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      exact inv_le_one_of_one_le₀ (hα1 i).le
    have hc1 : ConcaveOn ℝ (Set.Ici 0) fun t : ℝ => u ![t, 0] := by
      refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
      have h := hconc.2 (x := ![s, 0]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact hs
        · exact le_refl (0 : ℝ)) (y := ![t, 0]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact ht
        · exact le_refl (0 : ℝ)) ha hb hab
      convert h using 2
      ext j
      fin_cases j <;> simp
    have hc2 : ConcaveOn ℝ (Set.Ici 0) fun t : ℝ => u ![0, t] := by
      refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
      have h := hconc.2 (x := ![0, s]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact le_refl (0 : ℝ)
        · exact hs) (y := ![0, t]) (Set.mem_Ici.2 fun j => by
        fin_cases j
        · exact le_refl (0 : ℝ)
        · exact ht) ha hb hab
      convert h using 2
      ext j
      fin_cases j <;> simp
    have hdouble : ∀ i, 2 * (f i - f (i + 1)) ≤ f (i + 1) - f (i + 2) := by
      intro i
      have h4 : ∀ j : ℕ, (0 : ℝ) < 4 ^ j := fun j => pow_pos (by norm_num) j
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · refine strong_concave_gap hc1 (hα0 _).le ?_ (hα (Nat.lt_succ_self _))
        have h1 : 2 * j + 2 = 2 * (j + 1) := by ring
        rw [h1]
        simp only [α]
        rw [strongLevel_even, strongLevel_odd, strongLevel_even, pow_succ]
        have := (h4 j).ne'
        field_simp
        ring
      · rw [hf, hf, hf]
        refine strong_concave_gap hc2 (hβ0 _).le ?_ (hβ (Nat.lt_succ_self _))
        have h1 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
        have h2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
        rw [h1, h2]
        simp only [β]
        rw [strongLevel_odd, strongLevel_even, strongLevel_odd, pow_succ]
        have := (h4 j).ne'
        field_simp
        ring
    have hgrow : ∀ n : ℕ, 2 ^ n * (f 0 - f 1) ≤ f n - f (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hdouble n
        rw [pow_succ]
        linarith
    have h0 : 0 < f 0 - f 1 := sub_pos.2 (hdec 0)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((f 0 - u ![1, 0]) / (f 0 - f 1))
      (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ h0] at hn
    linarith [hgrow n, hanti n, hlow (n + 1)]

end CE.RationalDemand

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Concave rationalization with smooth convex budgets

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 56, on a result of Forges and Minelli
(2009) for budget sets `{y | g k y ≤ 0}` with quasiconvex differentiable functions `g k`.

The text says that then some concave utility rationalizes the data whenever some utility does. This
is false (`claim_3_4_concave_printed_false`). What holds is that a concave utility rationalizes the
data iff it rationalizes the linear budgets tangent at the observed bundles
(`claim_3_4_linearized`), so that a concave rationalization exists iff the linearized data have one
(`claim_3_4_concave_iff_linearized`).
-/

namespace CE.RationalDemand

open Filter Topology

variable {κ ι : Type*} [Fintype ι]

/-- The sign of a function near a zero, in a direction with a nonzero derivative. -/
theorem strong_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {L : E →L[ℝ] ℝ} {x v : E}
    (hg : HasFDerivAt g L x) (hx : g x = 0) :
    (0 < L v → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (x + t • v)) ∧
      (L v < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), g (x + t • v) < 0) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hg.hasLineDerivAt v)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) => ht.ne')
  simp only [zero_add, zero_smul, add_zero, hx, sub_zero, smul_eq_mul] at h1
  constructor
  · intro hL
    filter_upwards [h1.eventually (lt_mem_nhds hL), self_mem_nhdsWithin] with t ht ht0
    exact pos_of_mul_pos_right ht (inv_pos.2 ht0).le
  · intro hL
    filter_upwards [h1.eventually (gt_mem_nhds hL), self_mem_nhdsWithin] with t ht ht0
    by_contra hn
    exact absurd ht (not_lt.2 (mul_nonneg (inv_pos.2 ht0).le (not_lt.1 hn)))

/-- For quasiconvex `g k`, zero at the observed bundle and with the price vector as gradient there,
a concave utility on the nonnegative orthant rationalizes the choices from the budgets
`{y | g k y ≤ 0}` iff it rationalizes those from the linear budgets, p. 56. -/
theorem claim_3_4_linearized (D : Dataset κ (Set.Ici (0 : ι → ℝ))) {g : κ → (ι → ℝ) → ℝ}
    (hq : ∀ k, QuasiconvexOn ℝ (Set.Ici 0) (g k)) (h0 : ∀ k, g k (D.x k) = 0)
    {L : κ → (ι → ℝ) →L[ℝ] ℝ} (hg : ∀ k, HasFDerivAt (g k) (L k) (D.x k))
    (hL : ∀ k v, L k v = D.p k ⬝ᵥ v) {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u) :
    (∀ k, ∀ y ∈ Set.Ici (0 : ι → ℝ), g k y ≤ 0 → u y ≤ u (D.x k)) ↔ D.UtilityRationalizes u := by
  have hseg : ∀ (k : κ) (y : ι → ℝ) (t : ℝ),
      D.x k + t • (y - D.x k) = (1 - t) • D.x k + t • y := by
    intro k y t
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  constructor
  · intro h
    have hlt : ∀ k, ∀ y ∈ Set.Ici (0 : ι → ℝ), D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k →
        u y ≤ u (D.x k) := by
      intro k y hy hlt
      have h1 : L k (y - D.x k) < 0 := by
        rw [hL, dotProduct_sub]
        linarith
      obtain ⟨t, ⟨h2, h3⟩, h4⟩ :=
        ((((strong_direction (hg k) (h0 k)).2 h1).and hsmall).and self_mem_nhdsWithin).exists
      have h4 : 0 < t := h4
      rw [hseg] at h2
      have h5 := h k _ ((convex_Ici (0 : ι → ℝ)) (D.mem k) hy (by linarith : 0 ≤ 1 - t) h4.le
        (by ring)) h2.le
      have h6 := hu.2 (D.mem k) hy (by linarith : 0 ≤ 1 - t) h4.le (by ring)
      rw [smul_eq_mul, smul_eq_mul] at h6
      refine le_of_mul_le_mul_left ?_ h4
      linarith
    intro k y hy hle
    rcases hle.lt_or_eq with h1 | h1
    · exact hlt k y hy h1
    · have hx0 : 0 ≤ D.p k ⬝ᵥ D.x k :=
        Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos k i).le (D.mem k i)
      rcases hx0.eq_or_lt with h2 | h2
      · have hz : ∀ z ∈ Set.Ici (0 : ι → ℝ), D.p k ⬝ᵥ z = 0 → z = 0 := by
          intro z hz hz0
          ext i
          have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            mul_nonneg (D.price_pos k i).le (hz i)).1 hz0 i (Finset.mem_univ i)
          exact (mul_eq_zero.1 h3).resolve_left (D.price_pos k i).ne'
        rw [hz y hy (h1.trans h2.symm), hz _ (D.mem k) h2.symm]
      · have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) * u y + t * u 0 ≤ u (D.x k) := by
          filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
          have ht0 : 0 < t := ht0
          have h4 := hu.2 hy (Set.mem_Ici.2 le_rfl) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
          rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at h4
          refine h4.trans (hlt k _ (Set.mem_Ici.2 (smul_nonneg (by linarith) hy)) ?_)
          rw [dotProduct_smul, h1, smul_eq_mul]
          nlinarith
        have h5 : Tendsto (fun t : ℝ => (1 - t) * u y + t * u 0) (𝓝[>] 0) (𝓝 (u y)) := by
          have h6 : Continuous fun t : ℝ => (1 - t) * u y + t * u 0 := by fun_prop
          have h7 := h6.tendsto 0
          rw [sub_zero, one_mul, zero_mul, add_zero] at h7
          exact h7.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto h5 h3
  · intro h k y hy hle
    refine h k y hy (not_lt.1 fun hn => ?_)
    have h1 : 0 < L k (y - D.x k) := by
      rw [hL, dotProduct_sub]
      linarith
    obtain ⟨t, ⟨h2, h3⟩, h4⟩ :=
      ((((strong_direction (hg k) (h0 k)).1 h1).and hsmall).and self_mem_nhdsWithin).exists
    have h4 : 0 < t := h4
    rw [hseg] at h2
    have h5 := (hq k 0 ⟨D.mem k, (h0 k).le⟩ ⟨hy, hle⟩ (by linarith : 0 ≤ 1 - t) h4.le
      (by ring)).2
    exact absurd h2 (not_lt.2 h5)

/-- The corrected claim, p. 56: with quasiconvex functions that are differentiable at the observed
bundles, a concave rationalization exists iff the linearized dataset has one. -/
theorem claim_3_4_concave_iff_linearized (D : Dataset κ (Set.Ici (0 : ι → ℝ)))
    {g : κ → (ι → ℝ) → ℝ} (hq : ∀ k, QuasiconvexOn ℝ (Set.Ici 0) (g k))
    (h0 : ∀ k, g k (D.x k) = 0) {L : κ → (ι → ℝ) →L[ℝ] ℝ}
    (hg : ∀ k, HasFDerivAt (g k) (L k) (D.x k)) (hL : ∀ k v, L k v = D.p k ⬝ᵥ v) :
    (∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ k, ∀ y ∈ Set.Ici (0 : ι → ℝ), g k y ≤ 0 → u y ≤ u (D.x k)) ↔
    ∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      D.UtilityRationalizes u :=
  exists_congr fun _ => and_congr_right fun hu => and_congr_right fun _ =>
    claim_3_4_linearized D hq h0 hg hL hu

/-- The functions `2 x² + 3 y² - 11` and `3 x² + 2 y² - 11`. -/
def strongEllipse (k : Fin 2) (y : Fin 2 → ℝ) : ℝ :=
  if k = 0 then 2 * y 0 ^ 2 + 3 * y 1 ^ 2 - 11 else 3 * y 0 ^ 2 + 2 * y 1 ^ 2 - 11

/-- The bundles `(2, 1)` and `(1, 2)` with the gradients of the two functions there as prices. -/
def strongEllipseData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k = 0 then ![2, 1] else ![1, 2]
  p k := if k = 0 then ![8, 6] else ![6, 8]
  mem k := Set.mem_Ici.2 fun i => by fin_cases k <;> fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

theorem strongEllipse_convex (k : Fin 2) : ConvexOn ℝ Set.univ (strongEllipse k) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 0 - z 0))
  have h1 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 1 - z 1))
  fin_cases k <;> simp only [strongEllipse, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith

theorem strongEllipse_hasFDerivAt (k : Fin 2) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt (strongEllipse k) L (strongEllipseData.x k) ∧
      ∀ v, L v = strongEllipseData.p k ⬝ᵥ v := by
  have h : ∀ i, HasFDerivAt (fun y : Fin 2 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) (strongEllipseData.x k) :=
    fun i => hasFDerivAt_apply i _
  fin_cases k
  · refine ⟨_, ((((h 0).pow 2).const_mul 2).add (((h 1).pow 2).const_mul 3)).sub_const 11,
      fun v => ?_⟩
    norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two]
    ring
  · refine ⟨_, ((((h 0).pow 2).const_mul 3).add (((h 1).pow 2).const_mul 2)).sub_const 11,
      fun v => ?_⟩
    norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two]
    ring

/-- **The claim on p. 56 is false as printed**: for the two convex functions of `strongEllipse` a
continuous and strictly increasing utility rationalizes the data, but no concave and strictly
increasing one does. -/
theorem claim_3_4_concave_printed_false :
    (∀ k, ConvexOn ℝ Set.univ (strongEllipse k)) ∧
    (∀ k, strongEllipse k (strongEllipseData.x k) = 0) ∧
    (∃ u : (Fin 2 → ℝ) → ℝ, Continuous u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ k, ∀ y ∈ Set.Ici (0 : Fin 2 → ℝ), strongEllipse k y ≤ 0 →
        u y ≤ u (strongEllipseData.x k)) ∧
    ¬ ∃ u : (Fin 2 → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ k, ∀ y ∈ Set.Ici (0 : Fin 2 → ℝ), strongEllipse k y ≤ 0 →
        u y ≤ u (strongEllipseData.x k) := by
  have h0 : ∀ k, strongEllipse k (strongEllipseData.x k) = 0 := by
    intro k
    fin_cases k <;> norm_num [strongEllipse, strongEllipseData]
  refine ⟨strongEllipse_convex, h0,
    ⟨fun y => min (strongEllipse 0 y) (strongEllipse 1 y), ?_, ?_, ?_⟩, ?_⟩
  · simp only [strongEllipse, one_ne_zero, ↓reduceIte]
    fun_prop
  · intro y hy z hz hyz
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
    have a0 : y 0 ^ 2 ≤ z 0 ^ 2 := pow_le_pow_left₀ (hy 0) (hle 0) 2
    have a1 : y 1 ^ 2 ≤ z 1 ^ 2 := pow_le_pow_left₀ (hy 1) (hle 1) 2
    have a2 : y i ^ 2 < z i ^ 2 := pow_lt_pow_left₀ hi (hy i) two_ne_zero
    have h2 : ∀ k, strongEllipse k y < strongEllipse k z := by
      intro k
      fin_cases k <;> fin_cases i <;> simp only [strongEllipse, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, ↓reduceIte] at a2 ⊢ <;> linarith
    exact min_lt_min (h2 0) (h2 1)
  · intro k y _ hk
    have h2 : min (strongEllipse 0 (strongEllipseData.x k))
        (strongEllipse 1 (strongEllipseData.x k)) = 0 := by
      fin_cases k <;> norm_num [strongEllipse, strongEllipseData]
    refine le_trans ?_ h2.ge
    fin_cases k
    · exact (min_le_left _ _).trans hk
    · exact (min_le_right _ _).trans hk
  · rintro ⟨u, hu, hm, h⟩
    choose L hL1 hL2 using strongEllipse_hasFDerivAt
    have hr := (claim_3_4_linearized strongEllipseData
      (fun k => ((strongEllipse_convex k).subset (Set.subset_univ _)
        (convex_Ici 0)).quasiconvexOn) h0 hL1 hL2 hu).1 h
    have h1 := hr 1 (strongEllipseData.x 0) (strongEllipseData.mem 0) (by
      norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two])
    have hy : (0 : Fin 2 → ℝ) ≤ ![5 / 4, 2] := fun i => by fin_cases i <;> norm_num
    have h2 := hr 0 ![5 / 4, 2] hy (by
      norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two])
    have h3 : strongEllipseData.x 1 < ![5 / 4, 2] := by
      refine Pi.lt_def.2 ⟨fun i => ?_, 0, ?_⟩
      · fin_cases i <;> norm_num [strongEllipseData]
      · norm_num [strongEllipseData]
    exact absurd (h2.trans h1) (not_le.2 (hm (strongEllipseData.mem 1) hy h3))

end CE.RationalDemand

set_option linter.style.longLine false
#print axioms CE.RationalDemand.IsConsumptionSpace
#print axioms CE.RationalDemand.IsConsumptionSpace.mk
#print axioms CE.RationalDemand.IsConsumptionSpace.nonneg
#print axioms CE.RationalDemand.IsConsumptionSpace.add_mem
#print axioms CE.RationalDemand.Dataset
#print axioms CE.RationalDemand.Dataset.mk
#print axioms CE.RationalDemand.Dataset.x
#print axioms CE.RationalDemand.Dataset.p
#print axioms CE.RationalDemand.Dataset.mem
#print axioms CE.RationalDemand.Dataset.price_pos
#print axioms CE.RationalDemand.Dataset.Revealed
#print axioms CE.RationalDemand.Dataset.StrictlyRevealed
#print axioms CE.RationalDemand.Dataset.WARP
#print axioms CE.RationalDemand.Dataset.GARP
#print axioms CE.RationalDemand.Dataset.WeaklyRationalizes
#print axioms CE.RationalDemand.Dataset.UtilityRationalizes
#print axioms CE.RationalDemand.MatrixGARP
#print axioms CE.RationalDemand.MatrixWARP
#print axioms CE.RationalDemand.AfriatNumbers
#print axioms CE.RationalDemand.AfriatNumbers.mk
#print axioms CE.RationalDemand.AfriatNumbers.value_pos
#print axioms CE.RationalDemand.AfriatNumbers.mult_pos
#print axioms CE.RationalDemand.AfriatNumbers.ineq
#print axioms CE.RationalDemand.matrixGARP_isOrderPair
#print axioms CE.RationalDemand.MatrixGARP.diag_nonneg
#print axioms CE.RationalDemand.MatrixGARP.matrixWARP
#print axioms CE.RationalDemand.matrixGARP_iff_seq
#print axioms CE.RationalDemand.matrixGARP_of_reduced
#print axioms CE.RationalDemand.AfriatNumbers.matrixGARP
#print axioms CE.RationalDemand.exists_afriatNumbers_of_ineq
#print axioms CE.RationalDemand.IsRanking
#print axioms CE.RationalDemand.exists_ranking
#print axioms CE.RationalDemand.IsRanking.aspects
#print axioms CE.RationalDemand.afriat_recursion_solves
#print axioms CE.RationalDemand.stepValue
#print axioms CE.RationalDemand.afriatStep
#print axioms CE.RationalDemand.afriatRun
#print axioms CE.RationalDemand.afriatRun_stable
#print axioms CE.RationalDemand.stepValue_spec
#print axioms CE.RationalDemand.afriat_algorithm
#print axioms CE.RationalDemand.isRanking_instance
#print axioms CE.RationalDemand.matrixGARP_iff_afriatNumbers
#print axioms CE.RationalDemand.afriatNumbers_iff_reduced
#print axioms CE.RationalDemand.afriatNumbers_instance
#print axioms CE.RationalDemand.afriatRow
#print axioms CE.RationalDemand.multRow
#print axioms CE.RationalDemand.AfriatMultipliers
#print axioms CE.RationalDemand.AfriatMultipliers.mk
#print axioms CE.RationalDemand.AfriatMultipliers.nonneg
#print axioms CE.RationalDemand.AfriatMultipliers.diag
#print axioms CE.RationalDemand.AfriatMultipliers.nonneg'
#print axioms CE.RationalDemand.AfriatMultipliers.pos
#print axioms CE.RationalDemand.AfriatMultipliers.col
#print axioms CE.RationalDemand.AfriatMultipliers.col'
#print axioms CE.RationalDemand.afriat_rows_iff
#print axioms CE.RationalDemand.multipliers_iff_rows
#print axioms CE.RationalDemand.AfriatMultipliers.start
#print axioms CE.RationalDemand.AfriatMultipliers.step
#print axioms CE.RationalDemand.zeroCount
#print axioms CE.RationalDemand.AfriatMultipliers.cancel
#print axioms CE.RationalDemand.claim_3_1_1_maximum_zeros
#print axioms CE.RationalDemand.AfriatMultipliers.exists_max
#print axioms CE.RationalDemand.AfriatMultipliers.not_matrixGARP
#print axioms CE.RationalDemand.afriat_alternative
#print axioms CE.RationalDemand.MatrixGARP.exists_afriatNumbers_by_duality
#print axioms CE.RationalDemand.not_matrixGARP_iff_multipliers
#print axioms CE.RationalDemand.claim_3_1_1_minimum_zeros_printed_false
#print axioms CE.RationalDemand.isConsumptionSpace_nonneg
#print axioms CE.RationalDemand.integerBundles
#print axioms CE.RationalDemand.not_isConsumptionSpace_integerBundles
#print axioms CE.RationalDemand.demand
#print axioms CE.RationalDemand.IsDemandFunction
#print axioms CE.RationalDemand.isDemandFunction_one_good
#print axioms CE.RationalDemand.exists_affordable_gt
#print axioms CE.RationalDemand.exists_affordable_better
#print axioms CE.RationalDemand.claim_3_1_income_exhausted
#print axioms CE.RationalDemand.Dataset.bundle
#print axioms CE.RationalDemand.Dataset.excess
#print axioms CE.RationalDemand.Dataset.budget
#print axioms CE.RationalDemand.Dataset.toChoice
#print axioms CE.RationalDemand.Dataset.excess_nonpos_iff
#print axioms CE.RationalDemand.Dataset.excess_neg_iff
#print axioms CE.RationalDemand.Dataset.excess_self
#print axioms CE.RationalDemand.Dataset.revealed_isOrderPair
#print axioms CE.RationalDemand.Dataset.p_mono
#print axioms CE.RationalDemand.Dataset.p_strictMono
#print axioms CE.RationalDemand.Dataset.garp_iff_matrixGARP
#print axioms CE.RationalDemand.Dataset.warp_iff_matrixWARP
#print axioms CE.RationalDemand.Dataset.GARP.warp
#print axioms CE.RationalDemand.Dataset.claim_3_1_warp_iff
#print axioms CE.RationalDemand.Dataset.claim_3_1_garp_iff_transGen
#print axioms CE.RationalDemand.Dataset.claim_3_1_garp_iff_seq
#print axioms CE.RationalDemand.Dataset.claim_3_1_strict_asymm
#print axioms CE.RationalDemand.Dataset.claim_3_1_revealed_iff
#print axioms CE.RationalDemand.Dataset.claim_3_1_strictlyRevealed_iff
#print axioms CE.RationalDemand.Dataset.claim_3_1_strictlyRevealed_iff_strong
#print axioms CE.RationalDemand.Dataset.claim_3_1_comprehensive
#print axioms CE.RationalDemand.Dataset.claim_3_1_weaklyRationalizes_iff
#print axioms CE.RationalDemand.Dataset.claim_3_1_warp_iff_section_2_3
#print axioms CE.RationalDemand.Dataset.claim_3_1_warp_of_weakAxiom
#print axioms CE.RationalDemand.Dataset.claim_3_1_weakAxiom_printed_false
#print axioms CE.RationalDemand.Dataset.claim_3_1_rationalizes_iff_demand
#print axioms CE.RationalDemand.Dataset.claim_3_1_utilityRationalizes_iff
#print axioms CE.RationalDemand.Dataset.claim_3_1_indifference
#print axioms CE.RationalDemand.Dataset.WeaklyRationalizes.of_revealed
#print axioms CE.RationalDemand.Dataset.WeaklyRationalizes.of_strictlyRevealed
#print axioms CE.RationalDemand.Dataset.garp_of_locallyNonsatiated
#print axioms CE.RationalDemand.locallyNonsatiated_of_monotonicPref
#print axioms CE.RationalDemand.exists_monotonic_extension_iff
#print axioms CE.RationalDemand.strictlyMonotonic_rationalizable_iff
#print axioms CE.RationalDemand.remark_3_2_strictlyMonotonic
#print axioms CE.RationalDemand.remark_3_2
#print axioms CE.RationalDemand.theorem_3_1
#print axioms CE.RationalDemand.theorem_3_1_needs_goods
#print axioms CE.RationalDemand.claim_3_1_warp_necessary
#print axioms CE.RationalDemand.figure_3_1
#print axioms CE.RationalDemand.figure_3_1_strict
#print axioms CE.RationalDemand.claim_3_1_figure
#print axioms CE.RationalDemand.claim_3_1_not_strictPart
#print axioms CE.RationalDemand.remark_3_3_data
#print axioms CE.RationalDemand.remark_3_3
#print axioms CE.RationalDemand.Dataset.withMoney
#print axioms CE.RationalDemand.isConsumptionSpace_withMoney
#print axioms CE.RationalDemand.claim_3_1_unspent_income
#print axioms CE.RationalDemand.MatrixCycle
#print axioms CE.RationalDemand.MatrixCycle.mk
#print axioms CE.RationalDemand.MatrixCycle.length_pos
#print axioms CE.RationalDemand.MatrixCycle.periodic
#print axioms CE.RationalDemand.MatrixCycle.weak
#print axioms CE.RationalDemand.MatrixCycle.strict
#print axioms CE.RationalDemand.matrixCycle_of_path
#print axioms CE.RationalDemand.matrixCycle_instance
#print axioms CE.RationalDemand.exists_matrixCycle
#print axioms CE.RationalDemand.MatrixCycle.shortcut
#print axioms CE.RationalDemand.MatrixCycle.chord
#print axioms CE.RationalDemand.MatrixCycle.exists_strict
#print axioms CE.RationalDemand.MatrixCycle.exists_min
#print axioms CE.RationalDemand.two_goods_collinear
#print axioms CE.RationalDemand.garp_of_warp_two_goods
#print axioms CE.RationalDemand.theorem_3_4
#print axioms CE.RationalDemand.parabolaBundle
#print axioms CE.RationalDemand.parabolaPrice
#print axioms CE.RationalDemand.parabolaBundle_nonneg
#print axioms CE.RationalDemand.parabolaPrice_pos
#print axioms CE.RationalDemand.parabola_excess
#print axioms CE.RationalDemand.parabola_compare
#print axioms CE.RationalDemand.dotProduct_extend
#print axioms CE.RationalDemand.longCycleData
#print axioms CE.RationalDemand.longCycleData_injective
#print axioms CE.RationalDemand.longCycleData_compare
#print axioms CE.RationalDemand.longCycleData_cycle
#print axioms CE.RationalDemand.longCycleData_no_short
#print axioms CE.RationalDemand.remark_3_5
#print axioms CE.RationalDemand.claim_3_1_warp_not_sufficient
#print axioms CE.RationalDemand.minUtility
#print axioms CE.RationalDemand.minUtility_le
#print axioms CE.RationalDemand.le_minUtility_iff
#print axioms CE.RationalDemand.minUtility_eq
#print axioms CE.RationalDemand.minUtility_le_of_affordable
#print axioms CE.RationalDemand.minUtility_lt
#print axioms CE.RationalDemand.continuousOn_minUtility
#print axioms CE.RationalDemand.concaveOn_minUtility
#print axioms CE.RationalDemand.afriatUtility
#print axioms CE.RationalDemand.afriatUtility_spec
#print axioms CE.RationalDemand.afriatNumbers_excess_iff
#print axioms CE.RationalDemand.afriat_theorem
#print axioms CE.RationalDemand.remark_3_6
#print axioms CE.RationalDemand.remark_3_6_solutions_differ
#print axioms CE.RationalDemand.afriat_theorem_needs_goods
#print axioms CE.RationalDemand.figure_3_3
#print axioms CE.RationalDemand.claim_3_1_figure_3_3
#print axioms CE.RationalDemand.claim_3_1_first_order
#print axioms CE.RationalDemand.claim_3_1_first_order_afriat
#print axioms CE.RationalDemand.claim_3_1_first_order_instance
#print axioms CE.RationalDemand.multiplierCorr
#print axioms CE.RationalDemand.claim_3_1_string_inequalities
#print axioms CE.RationalDemand.claim_3_1_cyclicallyMonotone_iff
#print axioms CE.RationalDemand.claim_3_1_garp_iff_cyclicallyMonotone
#print axioms CE.RationalDemand.claim_3_1_utility_of_cyclicallyMonotone
#print axioms CE.RationalDemand.remark_3_7_warp
#print axioms CE.RationalDemand.no_monotone_multipliers
#print axioms CE.RationalDemand.remark_3_7
#print axioms CE.RationalDemand.remark_3_7_positive
#print axioms CE.RationalDemand.GeneralDataset
#print axioms CE.RationalDemand.GeneralDataset.mk
#print axioms CE.RationalDemand.GeneralDataset.x
#print axioms CE.RationalDemand.GeneralDataset.g
#print axioms CE.RationalDemand.GeneralDataset.mem
#print axioms CE.RationalDemand.GeneralDataset.mono
#print axioms CE.RationalDemand.GeneralDataset.cont
#print axioms CE.RationalDemand.GeneralDataset.zero
#print axioms CE.RationalDemand.GeneralDataset.bundle
#print axioms CE.RationalDemand.GeneralDataset.budget
#print axioms CE.RationalDemand.GeneralDataset.Revealed
#print axioms CE.RationalDemand.GeneralDataset.StrictlyRevealed
#print axioms CE.RationalDemand.GeneralDataset.GARP
#print axioms CE.RationalDemand.GeneralDataset.WARP
#print axioms CE.RationalDemand.GeneralDataset.WeaklyRationalizes
#print axioms CE.RationalDemand.GeneralDataset.UtilityRationalizes
#print axioms CE.RationalDemand.GeneralDataset.revealed_isOrderPair
#print axioms CE.RationalDemand.GeneralDataset.garp_iff_matrixGARP
#print axioms CE.RationalDemand.GeneralDataset.warp_iff_matrixWARP
#print axioms CE.RationalDemand.GeneralDataset.GARP.warp
#print axioms CE.RationalDemand.GeneralDataset.exists_ball
#print axioms CE.RationalDemand.GeneralDataset.claim_3_1_3_strict_iff
#print axioms CE.RationalDemand.GeneralDataset.garp_of_locallyNonsatiated
#print axioms CE.RationalDemand.GeneralDataset.claim_3_1_3_utility
#print axioms CE.RationalDemand.theorem_3_8
#print axioms CE.RationalDemand.theorem_3_8_concave
#print axioms CE.RationalDemand.Dataset.toGeneral
#print axioms CE.RationalDemand.claim_3_1_3_linear
#print axioms CE.RationalDemand.pairHull
#print axioms CE.RationalDemand.mem_pairHull
#print axioms CE.RationalDemand.pairHull_iff
#print axioms CE.RationalDemand.claim_3_1_3_third_point
#print axioms CE.RationalDemand.hullData
#print axioms CE.RationalDemand.claim_3_1_3_warp_not_garp
#print axioms CE.RationalDemand.claim_3_1_3_three_points
#print axioms CE.RationalDemand.Dataset.StrongStrict
#print axioms CE.RationalDemand.Dataset.SARP
#print axioms CE.RationalDemand.Dataset.StronglyRationalizes
#print axioms CE.RationalDemand.Dataset.StronglyRationalizable
#print axioms CE.RationalDemand.Dataset.UtilityStronglyRationalizes
#print axioms CE.RationalDemand.strong_dot_le
#print axioms CE.RationalDemand.strong_dot_lt
#print axioms CE.RationalDemand.Dataset.strong_isOrderPair
#print axioms CE.RationalDemand.Dataset.garp_isOrderPair
#print axioms CE.RationalDemand.Dataset.revealed_of_le
#print axioms CE.RationalDemand.Dataset.strictlyRevealed_of_lt
#print axioms CE.RationalDemand.Dataset.strongStrict_of_strictlyRevealed
#print axioms CE.RationalDemand.Dataset.SARP.garp
#print axioms CE.RationalDemand.strong_dominance_acyclic
#print axioms CE.RationalDemand.lemma_3_11
#print axioms CE.RationalDemand.garp_dominance_acyclic
#print axioms CE.RationalDemand.strong_exists_preference
#print axioms CE.RationalDemand.strong_locallyNonsatiated
#print axioms CE.RationalDemand.Dataset.StronglyRationalizes.weakly
#print axioms CE.RationalDemand.strong_chain
#print axioms CE.RationalDemand.Dataset.StronglyRationalizes.sarp
#print axioms CE.RationalDemand.remark_3_10
#print axioms CE.RationalDemand.theorem_3_9
#print axioms CE.RationalDemand.claim_3_2_demand_singleton
#print axioms CE.RationalDemand.strongChoice
#print axioms CE.RationalDemand.claim_3_2_consistent_with_2_1
#print axioms CE.RationalDemand.claim_3_2_weak_not_strong
#print axioms CE.RationalDemand.claim_3_2_strictQuasiconcave_single
#print axioms CE.RationalDemand.claim_3_2_strictQuasiconcave_strong
#print axioms CE.RationalDemand.strong_strictQuasiconcaveOn
#print axioms CE.RationalDemand.Dataset.UtilityStronglyRationalizes.preference
#print axioms CE.RationalDemand.Dataset.UtilityStronglyRationalizes.sarp
#print axioms CE.RationalDemand.strong_orthant
#print axioms CE.RationalDemand.strong_matrix_numbers
#print axioms CE.RationalDemand.strong_rank
#print axioms CE.RationalDemand.strong_matrix_iff
#print axioms CE.RationalDemand.strongCurve
#print axioms CE.RationalDemand.strongCurve_pos
#print axioms CE.RationalDemand.strongCurve_sq
#print axioms CE.RationalDemand.strongCurve_abs_lt
#print axioms CE.RationalDemand.strongCurve_tangent
#print axioms CE.RationalDemand.strongCurve_sub_le
#print axioms CE.RationalDemand.strongPert
#print axioms CE.RationalDemand.strongGrad
#print axioms CE.RationalDemand.strongPert_zero
#print axioms CE.RationalDemand.strongGrad_zero
#print axioms CE.RationalDemand.strongGrad_abs_lt
#print axioms CE.RationalDemand.strongPert_tangent
#print axioms CE.RationalDemand.strongPert_pos
#print axioms CE.RationalDemand.strongPert_nonneg
#print axioms CE.RationalDemand.strong_strictConvex_of_tangent
#print axioms CE.RationalDemand.strongPert_strictConvex
#print axioms CE.RationalDemand.strongPert_sub_le
#print axioms CE.RationalDemand.strongCurve_contDiff
#print axioms CE.RationalDemand.strongPert_contDiff
#print axioms CE.RationalDemand.strongPert_continuous
#print axioms CE.RationalDemand.strong_min_utility
#print axioms CE.RationalDemand.strong_index_acyclic
#print axioms CE.RationalDemand.strong_afriat_numbers
#print axioms CE.RationalDemand.strong_utility_of_numbers
#print axioms CE.RationalDemand.theorem_3_12_whole_space
#print axioms CE.RationalDemand.theorem_3_12
#print axioms CE.RationalDemand.strong_footnote_deriv
#print axioms CE.RationalDemand.strong_footnote_deriv_mono
#print axioms CE.RationalDemand.claim_3_2_footnote_5
#print axioms CE.RationalDemand.smoothAverage
#print axioms CE.RationalDemand.smoothAverage_contDiff
#print axioms CE.RationalDemand.smoothAverage_integrable
#print axioms CE.RationalDemand.smoothAverage_affine
#print axioms CE.RationalDemand.smoothAverage_mono
#print axioms CE.RationalDemand.smooth_min_affine
#print axioms CE.RationalDemand.smooth_utility_of_numbers
#print axioms CE.RationalDemand.smoothSub
#print axioms CE.RationalDemand.smoothSub_sarp
#print axioms CE.RationalDemand.theorem_3_13_sufficiency
#print axioms CE.RationalDemand.smooth_gradient
#print axioms CE.RationalDemand.theorem_3_13_necessity
#print axioms CE.RationalDemand.theorem_3_13
#print axioms CE.RationalDemand.smooth_equal_bundles
#print axioms CE.RationalDemand.theorem_3_13_normalized
#print axioms CE.RationalDemand.theorem_3_13_if
#print axioms CE.RationalDemand.smoothExample
#print axioms CE.RationalDemand.smoothExample_contDiff
#print axioms CE.RationalDemand.smoothExample_strictConcave
#print axioms CE.RationalDemand.smoothExample_strictMono
#print axioms CE.RationalDemand.smoothExample_tangent
#print axioms CE.RationalDemand.smoothIncomeData
#print axioms CE.RationalDemand.theorem_3_13_printed_false
#print axioms CE.RationalDemand.smoothBoundaryData
#print axioms CE.RationalDemand.theorem_3_13_printed_false_boundary
#print axioms CE.RationalDemand.smoothKinkData
#print axioms CE.RationalDemand.claim_3_2_1_kink
#print axioms CE.RationalDemand.smoothInstanceData
#print axioms CE.RationalDemand.smooth_instance
#print axioms CE.RationalDemand.strong_positive_alternative
#print axioms CE.RationalDemand.strong_segment
#print axioms CE.RationalDemand.strong_dominating
#print axioms CE.RationalDemand.strong_pos_lower
#print axioms CE.RationalDemand.strong_step
#print axioms CE.RationalDemand.strong_local_slopes
#print axioms CE.RationalDemand.strong_compact_budget
#print axioms CE.RationalDemand.strong_budget_function
#print axioms CE.RationalDemand.StrongBudgetData
#print axioms CE.RationalDemand.StrongBudgetData.mk
#print axioms CE.RationalDemand.StrongBudgetData.x
#print axioms CE.RationalDemand.StrongBudgetData.B
#print axioms CE.RationalDemand.StrongBudgetData.mem
#print axioms CE.RationalDemand.StrongBudgetData.subset
#print axioms CE.RationalDemand.StrongBudgetData.closed
#print axioms CE.RationalDemand.StrongBudgetData.coconvex
#print axioms CE.RationalDemand.StrongBudgetData.upward
#print axioms CE.RationalDemand.StrongBudgetData.exhaust
#print axioms CE.RationalDemand.StrongBudgetData.Revealed
#print axioms CE.RationalDemand.StrongBudgetData.StrongStrict
#print axioms CE.RationalDemand.StrongBudgetData.SARP
#print axioms CE.RationalDemand.StrongBudgetData.UtilityStronglyRationalizes
#print axioms CE.RationalDemand.StrongBudgetData.UtilityStronglyRationalizes.sarp
#print axioms CE.RationalDemand.theorem_3_14_sufficiency
#print axioms CE.RationalDemand.theorem_3_14
#print axioms CE.RationalDemand.theorem_3_14_bounded
#print axioms CE.RationalDemand.strongSlantedSpace
#print axioms CE.RationalDemand.strongHalf_isClosed
#print axioms CE.RationalDemand.strongSlantedData
#print axioms CE.RationalDemand.theorem_3_14_printed_false
#print axioms CE.RationalDemand.strongFunctionData
#print axioms CE.RationalDemand.claim_3_2_2_budget_functions
#print axioms CE.RationalDemand.claim_3_2_2_convex_printed_false
#print axioms CE.RationalDemand.strongDiscountCost
#print axioms CE.RationalDemand.strongDiscountCost_eq
#print axioms CE.RationalDemand.strongDiscountCost_continuous
#print axioms CE.RationalDemand.strongDiscountCost_strictMono
#print axioms CE.RationalDemand.strongDiscountCost_concave
#print axioms CE.RationalDemand.claim_3_2_2_quantity_discount
#print axioms CE.RationalDemand.strong_budget_instance
#print axioms CE.RationalDemand.Dataset.LNSRationalizable
#print axioms CE.RationalDemand.Dataset.LNSRationalizable.garp
#print axioms CE.RationalDemand.partial_lns_iff_garp
#print axioms CE.RationalDemand.partial_dot_sum
#print axioms CE.RationalDemand.PartialPriceData
#print axioms CE.RationalDemand.PartialPriceData.mk
#print axioms CE.RationalDemand.PartialPriceData.x
#print axioms CE.RationalDemand.PartialPriceData.p
#print axioms CE.RationalDemand.PartialPriceData.nonneg
#print axioms CE.RationalDemand.PartialPriceData.price_pos
#print axioms CE.RationalDemand.PartialPriceData.complete
#print axioms CE.RationalDemand.PartialPriceData.slice
#print axioms CE.RationalDemand.partial_slice_garp
#print axioms CE.RationalDemand.partial_prices_exist
#print axioms CE.RationalDemand.theorem_3_15
#print axioms CE.RationalDemand.claim_3_2_3_distinct
#print axioms CE.RationalDemand.partialExample
#print axioms CE.RationalDemand.theorem_3_15_printed_false
#print axioms CE.RationalDemand.claim_3_2_3_wealth_prices
#print axioms CE.RationalDemand.PartialConsumptionData
#print axioms CE.RationalDemand.PartialConsumptionData.mk
#print axioms CE.RationalDemand.PartialConsumptionData.x
#print axioms CE.RationalDemand.PartialConsumptionData.p
#print axioms CE.RationalDemand.PartialConsumptionData.nonneg
#print axioms CE.RationalDemand.PartialConsumptionData.price_pos
#print axioms CE.RationalDemand.PartialConsumptionData.complete
#print axioms CE.RationalDemand.claim_3_2_3_nested
#print axioms CE.RationalDemand.theorem_3_16
#print axioms CE.RationalDemand.claim_3_2_3_wealth_consumption
#print axioms CE.RationalDemand.Dataset.GraphWeak
#print axioms CE.RationalDemand.Dataset.GraphStrict
#print axioms CE.RationalDemand.claim_3_3_graph_orderPair
#print axioms CE.RationalDemand.theorem_3_17
#print axioms CE.RationalDemand.graph_parabola
#print axioms CE.RationalDemand.theorem_3_18_interior
#print axioms CE.RationalDemand.graph_orthant_interior
#print axioms CE.RationalDemand.theorem_3_18
#print axioms CE.RationalDemand.theorem_3_18_printed_false
#print axioms CE.RationalDemand.claim_3_3_unique_maximizers
#print axioms CE.RationalDemand.claim_3_3_unique_minimizers
#print axioms CE.RationalDemand.claim_3_3_sphere
#print axioms CE.RationalDemand.claim_3_3_product
#print axioms CE.RationalDemand.graph_noncollinear_prices
#print axioms CE.RationalDemand.claim_3_4_samuelson
#print axioms CE.RationalDemand.strongCycleData
#print axioms CE.RationalDemand.strongCycleData_cost_lt
#print axioms CE.RationalDemand.strongCycleData_cost_last
#print axioms CE.RationalDemand.strongCycleData_injective
#print axioms CE.RationalDemand.strongCycleData_revealed
#print axioms CE.RationalDemand.strongCycleData_strict
#print axioms CE.RationalDemand.claim_3_4_all_lengths
#print axioms CE.RationalDemand.claim_3_4_kamiya
#print axioms CE.RationalDemand.strongUpper
#print axioms CE.RationalDemand.strongUpper_convex
#print axioms CE.RationalDemand.strongUpper_upward
#print axioms CE.RationalDemand.strongUpper_antitone
#print axioms CE.RationalDemand.strong_reny_sufficiency
#print axioms CE.RationalDemand.claim_3_4_reny
#print axioms CE.RationalDemand.strongLevel
#print axioms CE.RationalDemand.strongLevel_even
#print axioms CE.RationalDemand.strongLevel_odd
#print axioms CE.RationalDemand.strongLevel_gt_one
#print axioms CE.RationalDemand.strongLevel_strictAnti
#print axioms CE.RationalDemand.strongLinesData
#print axioms CE.RationalDemand.strong_concave_gap
#print axioms CE.RationalDemand.claim_3_4_infinite_not_concave
#print axioms CE.RationalDemand.strong_direction
#print axioms CE.RationalDemand.claim_3_4_linearized
#print axioms CE.RationalDemand.claim_3_4_concave_iff_linearized
#print axioms CE.RationalDemand.strongEllipse
#print axioms CE.RationalDemand.strongEllipseData
#print axioms CE.RationalDemand.strongEllipse_convex
#print axioms CE.RationalDemand.strongEllipse_hasFDerivAt
#print axioms CE.RationalDemand.claim_3_4_concave_printed_false
