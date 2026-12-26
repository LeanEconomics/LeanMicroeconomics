/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import ChoicePreferenceUtility.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Databases, case-based rankings and their axioms

Gilboa, pp. 241-243. A database is a counter vector: a function from the set of observations to the
natural numbers with a finite sum, that is, with finite support. A family of rankings assigns to
every database a relation on the set of alternatives. The module defines the axioms A1 to A4, the
representation (27) by a matrix, and diversified matrices, and shows that every matrix gives
rankings that satisfy A1, A2 and A3. Neither the set of alternatives nor the set of observations is
assumed to be finite.
-/

namespace Gilboa.CaseBased

variable {A X : Type*}

/-- **Databases** (Gilboa, p. 241): counter vectors with finitely many observations. -/
abbrev Database (X : Type*) := X →₀ ℕ

/-- A family of rankings of the alternatives, one for each database. -/
abbrev RankingFamily (A X : Type*) := Database X → A → A → Prop

/-- The asymmetric part of the ranking given a database. -/
abbrev StrictAt (r : RankingFamily A X) (I : Database X) (a b : A) : Prop :=
  Kreps.ChoicePreferenceUtility.Strict (r I) a b

/-- **A1 Order** (Gilboa, p. 242): every ranking is complete and transitive. -/
def OrderAxiom (r : RankingFamily A X) : Prop :=
  ∀ I, Kreps.ChoicePreferenceUtility.Rational (r I)

/-- **A2 Combination** (Gilboa, p. 242), with its weak and its strict part. -/
def CombinationAxiom (r : RankingFamily A X) : Prop :=
  ∀ I J a b, (r I a b → r J a b → r (I + J) a b) ∧
    (StrictAt r I a b → r J a b → StrictAt r (I + J) a b)

/-- **A3 Archimedean Axiom** (Gilboa, p. 243). -/
def ArchimedeanAxiom (r : RankingFamily A X) : Prop :=
  ∀ I J a b, StrictAt r I a b → ∃ l : ℕ, 0 < l ∧ StrictAt r (l • I + J) a b

/-- **A4 Diversity** (Gilboa, p. 243). Every list of four distinct alternatives is the strict
ranking given some database; with fewer than four alternatives, every strict ordering of all of
them is. -/
def DiversityAxiom (r : RankingFamily A X) : Prop :=
  (∀ a b c d : A, [a, b, c, d].Nodup →
    ∃ I, StrictAt r I a b ∧ StrictAt r I b c ∧ StrictAt r I c d) ∧
  (ENat.card A < 4 → ∀ s : A → A → Prop, IsStrictTotalOrder A s →
    ∃ I, ∀ a b, StrictAt r I a b ↔ s a b)

/-- **Diversified matrix** (Gilboa, p. 242): no row is dominated by an affine combination of three
(or fewer) other rows. -/
def Diversified (v : A → X → ℝ) : Prop :=
  ¬ ∃ (a b c d : A) (l m t : ℝ), b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ l + m + t = 1 ∧
    ∀ x, v a x ≤ l * v b x + m * v c x + t * v d x

/-- The sum of a function over a database, counting repetitions. -/
noncomputable def total (t : X → ℝ) (I : Database X) : ℝ := I.sum fun x n => (n : ℝ) * t x

/-- **Representation (27)** (Gilboa, p. 243): alternatives are ranked by the sum of their row of
the matrix over the database. -/
def RepresentsRankings (v : A → X → ℝ) (r : RankingFamily A X) : Prop :=
  ∀ I a b, r I a b ↔ total (v b) I ≤ total (v a) I

/-- The family of rankings that a matrix induces through (27). -/
def matrixRanking (v : A → X → ℝ) : RankingFamily A X :=
  fun I a b => total (v b) I ≤ total (v a) I

/-- Counter vectors with a finite sum are exactly those with finite support, so that the databases
of the book are the finitely supported functions. -/
theorem claim_19_1_finite_sum_iff (I : X → ℕ) :
    (∑' x, (I x : ENNReal)) ≠ ⊤ ↔ I.support.Finite := by
  constructor
  · intro h
    have h1 := ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero
    refine h1.subset fun x hx => ?_
    have h2 : 1 ≤ I x := Nat.one_le_iff_ne_zero.mpr hx
    change (1 : ENNReal) ≤ (I x : ENNReal)
    exact_mod_cast h2
  · intro h
    rw [tsum_eq_sum (s := h.toFinset) fun x hx => by simpa using hx]
    exact ENNReal.sum_ne_top.mpr fun x _ => ENNReal.natCast_ne_top _

/-- The sum over the empty database is zero. -/
@[simp] theorem total_zero (t : X → ℝ) : total t 0 = 0 := by simp [total]

/-- The sum over a union of databases is the sum of the sums. -/
@[simp] theorem total_add (t : X → ℝ) (I J : Database X) :
    total t (I + J) = total t I + total t J := by
  classical
  exact Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)

/-- The sum over a replicated database. -/
@[simp] theorem total_nsmul (t : X → ℝ) (k : ℕ) (I : Database X) :
    total t (k • I) = k * total t I := by
  induction k with
  | zero => simp
  | succ n ih => rw [succ_nsmul, total_add, ih]; push_cast; ring

/-- The sum over a database with one type of observation. -/
@[simp] theorem total_single (t : X → ℝ) (x : X) (n : ℕ) :
    total t (Finsupp.single x n) = n * t x := by
  simp [total]

/-- The sum over a database is linear in the function: subtraction. -/
theorem total_sub_fun (s t : X → ℝ) (I : Database X) :
    total (fun x => s x - t x) I = total s I - total t I := by
  simp [total, Finsupp.sum, mul_sub]

/-- The sum over a database is linear in the function: addition. -/
theorem total_add_fun (s t : X → ℝ) (I : Database X) :
    total (fun x => s x + t x) I = total s I + total t I := by
  simp [total, Finsupp.sum, mul_add, Finset.sum_add_distrib]

/-- The sum over a database is linear in the function: multiples. -/
theorem total_const_mul (l : ℝ) (t : X → ℝ) (I : Database X) :
    total (fun x => l * t x) I = l * total t I := by
  simp only [total, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The sum over a database is monotone in the function. -/
theorem total_mono {s t : X → ℝ} (h : ∀ x, s x ≤ t x) (I : Database X) :
    total s I ≤ total t I :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg _)

/-- With finitely many types of observations the sum is over all of them, as in (27). -/
theorem total_eq_sum [Fintype X] (t : X → ℝ) (I : Database X) :
    total t I = ∑ x, (I x : ℝ) * t x :=
  Finsupp.sum_fintype _ _ (by simp)

/-- Strict ranking under a representing matrix. -/
theorem strictAt_iff {v : A → X → ℝ} {r : RankingFamily A X} (h : RepresentsRankings v r)
    (I : Database X) (a b : A) : StrictAt r I a b ↔ total (v b) I < total (v a) I := by
  change r I a b ∧ ¬ r I b a ↔ _
  rw [h, h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- A matrix represents the rankings that it induces. -/
theorem represents_matrixRanking (v : A → X → ℝ) : RepresentsRankings v (matrixRanking v) :=
  fun _ _ _ => Iff.rfl

/-- (27) implies **A1**. -/
theorem claim_19_1_order {v : A → X → ℝ} {r : RankingFamily A X} (h : RepresentsRankings v r) :
    OrderAxiom r := by
  refine fun I => ⟨fun a b => ?_, fun a b c h1 h2 => ?_⟩
  · rw [h, h]
    exact le_total _ _
  · rw [h] at *
    exact h2.trans h1

/-- (27) implies **A2**. -/
theorem claim_19_1_combination {v : A → X → ℝ} {r : RankingFamily A X}
    (h : RepresentsRankings v r) : CombinationAxiom r := by
  refine fun I J a b => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h] at *
    simpa using add_le_add h1 h2
  · rw [strictAt_iff h] at *
    rw [h] at h2
    simpa using add_lt_add_of_lt_of_le h1 h2

/-- (27) implies **A3**. -/
theorem claim_19_1_archimedean {v : A → X → ℝ} {r : RankingFamily A X}
    (h : RepresentsRankings v r) : ArchimedeanAxiom r := by
  intro I J a b h1
  rw [strictAt_iff h] at h1
  have h2 : 0 < total (v a) I - total (v b) I := sub_pos.mpr h1
  obtain ⟨n, hn⟩ := exists_nat_gt ((total (v b) J - total (v a) J) /
    (total (v a) I - total (v b) I))
  refine ⟨n + 1, n.succ_pos, ?_⟩
  rw [strictAt_iff h]
  rw [div_lt_iff₀ h2] at hn
  simp only [total_add, total_nsmul]
  push_cast
  nlinarith

/-- Under Combination it makes no difference to the Archimedean axiom whether zero replications
are allowed. -/
theorem archimedean_iff_allow_zero {r : RankingFamily A X} (hc : CombinationAxiom r) :
    ArchimedeanAxiom r ↔
      ∀ I J a b, StrictAt r I a b → ∃ l : ℕ, StrictAt r (l • I + J) a b := by
  refine ⟨fun h I J a b h1 => ?_, fun h I J a b h1 => ?_⟩
  · obtain ⟨l, _, hl⟩ := h I J a b h1
    exact ⟨l, hl⟩
  · obtain ⟨l, hl⟩ := h I J a b h1
    refine ⟨l + 1, l.succ_pos, ?_⟩
    have h2 := (hc I (l • I + J) a b).2 h1 hl.1
    rwa [show (l + 1) • I + J = I + (l • I + J) by rw [succ_nsmul]; abel]

/-- The counter vector of a finite sequence of observations. -/
noncomputable def countVector (l : List X) : Database X :=
  (l.map fun x => Finsupp.single x 1).sum

/-- The counter vector records how often each observation appears. -/
theorem countVector_apply [DecidableEq X] (l : List X) (x : X) :
    countVector l x = l.count x := by
  induction l with
  | nil => simp [countVector]
  | cons y l ih =>
    have h : countVector (y :: l) = Finsupp.single y 1 + countVector l := by simp [countVector]
    rw [h, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply, add_comm]
    simp

/-- **Union of databases** (Gilboa, p. 242): the union of two disjoint sets of observations is
represented by the sum of the counter vectors. -/
theorem claim_19_1_union (l m : List X) :
    countVector (l ++ m) = countVector l + countVector m := by
  simp [countVector]

/-- The sum over the counter vector of a sequence is the sum over the sequence. -/
theorem total_countVector (t : X → ℝ) (l : List X) :
    total t (countVector l) = (l.map t).sum := by
  induction l with
  | nil => simp [countVector]
  | cons y l ih =>
    have h : countVector (y :: l) = Finsupp.single y 1 + countVector l := by simp [countVector]
    rw [h, total_add, ih, total_single]
    simp

/-- Every database is the counter vector of a sequence. -/
theorem countVector_surjective : Function.Surjective (countVector (X := X)) := by
  classical
  intro I
  refine ⟨I.toMultiset.toList, Finsupp.ext fun x => ?_⟩
  rw [countVector_apply, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

end Gilboa.CaseBased
