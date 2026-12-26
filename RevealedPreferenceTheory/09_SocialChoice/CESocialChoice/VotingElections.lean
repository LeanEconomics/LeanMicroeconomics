/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CESocialChoice.VotingEuclidean
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Elections and the content of the Euclidean model: Theorem 11.13

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 172-173 (Degan and Merlo): an
election is a pair of different positions in `ℝᵈ`, and a voting record is consistent with a sequence
of elections when it contains exactly one vote for each of them. If `k ≤ d`, an open and dense set
of sequences of `k` elections cannot refute the Euclidean model (`theorem_11_13_generic`); if
`d < k`, every sequence of `k` *different* elections admits a consistent record that does
(`theorem_11_13_refutation`). Both halves follow from an exact criterion: for different elections
`{xᵢ, zᵢ}`, all consistent records are Euclidean rationalizable iff the vectors `xᵢ - zᵢ` are
linearly independent (`theorem_11_13_criterion`).

**Corrections.** "Either `(x, z) ∈ V` or `(z, x) ∈ V`" has to be exclusive: a record with both votes
is never rationalizable, and the first half would fail for every `k ≥ 1`
(`theorem_11_13_inclusive_false`). With the exclusive reading the second half needs the elections to
be different (`theorem_11_13_printed_false`: `d = 1` and the same election twice). "An open and
dense set" cannot be replaced by all sequences of different elections
(`claim_11_2_generic_needed`).

Elections are unordered pairs in the book and are given here by ordered pairs `(xᵢ, zᵢ)`. The open
dense set of the first half does not depend on the order in the pairs.
-/

namespace CE.SocialChoice

open Topology

/-- Sequences of `k` elections in `ℝᵈ`, p. 172: pairs of different positions. The topology is the
one of `(ℝᵈ × ℝᵈ)ᵏ`. -/
abbrev ElectionSequence (d k : ℕ) : Type :=
  {e : Fin k → PolicySpace d × PolicySpace d // ∀ i, (e i).1 ≠ (e i).2}

/-- The election as an unordered pair. -/
def electionSet {A : Type*} (e : A × A) : Set A := {e.1, e.2}

/-- `V` is consistent with the elections `e i`, p. 172: every vote belongs to an election, and in
every election exactly one of the two votes was cast. -/
structure ConsistentRecord {A ι : Type*} (e : ι → A × A) (V : Set (A × A)) : Prop where
  covered : ∀ v ∈ V, ∃ i, electionSet v = electionSet (e i)
  voted : ∀ i, (e i ∈ V ∧ (e i).swap ∉ V) ∨ (e i ∉ V ∧ (e i).swap ∈ V)

/-- The two orders of a pair give the same election. -/
theorem electionSet_swap {A : Type*} (e : A × A) : electionSet e.swap = electionSet e :=
  Set.pair_comm _ _

/-- Two pairs give the same election iff they are equal up to order. -/
theorem electionSet_eq_iff {A : Type*} {v e : A × A} :
    electionSet v = electionSet e ↔ v = e ∨ v = e.swap := by
  constructor
  · intro h
    rcases Set.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · rfl
    · exact electionSet_swap e

/-- For different elections `e i`, any choice of one vote in each of them is a consistent record. -/
theorem consistentRecord_range {A ι : Type*} {e w : ι → A × A} (hne : ∀ i, (e i).1 ≠ (e i).2)
    (hinj : Function.Injective fun i => electionSet (e i))
    (hw : ∀ i, w i = e i ∨ w i = (e i).swap) :
    ConsistentRecord e (Set.range w) := by
  have hs : ∀ i, electionSet (w i) = electionSet (e i) := fun i => electionSet_eq_iff.2 (hw i)
  have hmem : ∀ i v, electionSet v = electionSet (e i) → v ∈ Set.range w → v = w i := by
    rintro i _ hv ⟨j, rfl⟩
    rw [hinj ((hs j).symm.trans hv)]
  have hsw : ∀ i, (e i).swap ≠ e i := fun i h => hne i (congrArg Prod.snd h)
  refine ⟨?_, fun i => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, hs i⟩
  · rcases hw i with h | h
    · refine Or.inl ⟨⟨i, h⟩, fun hm => hsw i ?_⟩
      exact (hmem i _ (electionSet_swap _) hm).trans h
    · refine Or.inr ⟨fun hm => hsw i ?_, ⟨i, h⟩⟩
      exact ((hmem i _ rfl hm).trans h).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the vectors `λᵢ` are linearly independent, `y ↦ (λᵢ · y)ᵢ` maps onto `ℝᵏ`, p. 173. -/
theorem claim_11_2_range_full {κ : Type*} [Finite κ] {w : κ → E} (hw : LinearIndependent ℝ w)
    (c : κ → ℝ) : ∃ y, ∀ i, inner ℝ (w i) y = c i := by
  have := Fintype.ofFinite κ
  have key := CE.Foundations.motzkin_functional_affine (K := ℝ) (V := E)
    (fun l : Empty => l.elim) (fun l : Empty => l.elim) (fun i => innerFunctional (w i))
    (fun l => l.elim) (fun l => l.elim) c
  simp only [innerFunctional_apply, IsEmpty.forall_iff, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add, true_and, inner_combination_eq_zero] at key
  refine key.2 ?_
  rintro ⟨_, _, ν, h0, hs⟩
  have hz := Fintype.linearIndependent_iff.1 hw ν h0
  rcases hs with hs | ⟨⟨l, -⟩, -⟩
  · simp [hz] at hs
  · exact l.elim

/-- If the vectors `xᵢ - zᵢ` are linearly independent, every consistent record is rationalized by a
Euclidean preference. -/
theorem rationalizable_of_linearIndependent {κ : Type*} [Finite κ] {e : κ → E × E}
    (hl : LinearIndependent ℝ fun i => (e i).1 - (e i).2) {V : Set (E × E)}
    (hV : ConsistentRecord e V) : ∃ b, EuclideanRationalizesRecord b V := by
  classical
  let c : κ → ℝ := fun i => (inner ℝ (e i).1 (e i).1 - inner ℝ (e i).2 (e i).2) / 2
  obtain ⟨b, hb⟩ := claim_11_2_range_full hl fun i => if e i ∈ V then c i + 1 else c i - 1
  refine ⟨b, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := hV.covered v hv
  have hbi := hb i
  rcases electionSet_eq_iff.1 hi with rfl | rfl
  · simp only [hv, ↓reduceIte] at hbi
    rw [(claim_11_2_election_halfspace _ _ _).1, hbi]
    exact lt_add_one (c i)
  · have hn : e i ∉ V := by
      rcases hV.voted i with h | h
      · exact (h.2 hv).elim
      · exact h.1
    simp only [hn, ↓reduceIte] at hbi
    refine (claim_11_2_election_halfspace (e i).1 (e i).2 b).2.1.2 ?_
    rw [hbi]
    exact sub_one_lt (c i)

/-- If the vectors `xᵢ - zᵢ` of different elections are linearly dependent, some consistent record
is not Euclidean rationalizable. -/
theorem refutation_of_not_linearIndependent {κ : Type*} [Finite κ] {e : κ → E × E}
    (hne : ∀ i, (e i).1 ≠ (e i).2) (hinj : Function.Injective fun i => electionSet (e i))
    (hl : ¬ LinearIndependent ℝ fun i => (e i).1 - (e i).2) :
    ∃ V, ConsistentRecord e V ∧ ¬ ∃ b, EuclideanRationalizesRecord b V := by
  classical
  have := Fintype.ofFinite κ
  let c : κ → ℝ := fun i => (inner ℝ (e i).1 (e i).1 - inner ℝ (e i).2 (e i).2) / 2
  obtain ⟨α, h0, ⟨j, hj⟩, hc⟩ : ∃ α : κ → ℝ, ∑ i, α i • ((e i).1 - (e i).2) = 0 ∧
      (∃ j, α j ≠ 0) ∧ 0 ≤ ∑ i, α i * c i := by
    obtain ⟨g, hg, hj⟩ := Fintype.not_linearIndependent_iff.1 hl
    rcases le_total 0 (∑ i, g i * c i) with h | h
    · exact ⟨g, hg, hj, h⟩
    · refine ⟨fun i => -g i, ?_, by simpa using hj, ?_⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
      · simpa only [neg_mul, Finset.sum_neg_distrib, Left.nonneg_neg_iff] using h
  let w : κ → E × E := fun i => if 0 ≤ α i then e i else (e i).swap
  refine ⟨Set.range w, consistentRecord_range hne hinj fun i => ?_, ?_⟩
  · by_cases h : 0 ≤ α i
    · exact Or.inl (by simp only [w, h, ↓reduceIte])
    · exact Or.inr (by simp only [w, h, ↓reduceIte])
  rintro ⟨b, hb⟩
  have hterm : ∀ i, 0 ≤ α i * (inner ℝ ((e i).1 - (e i).2) b - c i) ∧
      (α i ≠ 0 → 0 < α i * (inner ℝ ((e i).1 - (e i).2) b - c i)) := by
    intro i
    have hbi := hb (w i) ⟨i, rfl⟩
    by_cases h : 0 ≤ α i
    · simp only [w, h, ↓reduceIte] at hbi
      have h1 : 0 < inner ℝ ((e i).1 - (e i).2) b - c i :=
        sub_pos.2 ((claim_11_2_election_halfspace _ _ _).1.1 hbi)
      exact ⟨mul_nonneg h h1.le, fun h2 => mul_pos (lt_of_le_of_ne h h2.symm) h1⟩
    · simp only [w, h, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] at hbi
      have h1 : inner ℝ ((e i).1 - (e i).2) b - c i < 0 :=
        sub_neg.2 ((claim_11_2_election_halfspace _ _ _).2.1.1 hbi)
      have h2 := mul_pos_of_neg_of_neg (not_le.1 h) h1
      exact ⟨h2.le, fun _ => h2⟩
  have hpos := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) => (hterm i).1)
    ⟨j, Finset.mem_univ j, (hterm j).2 hj⟩
  simp only [mul_sub, Finset.sum_sub_distrib, (inner_combination_eq_zero α _).2 h0 b] at hpos
  linarith

/-- **The criterion behind Theorem 11.13.** For finitely many different elections `{xᵢ, zᵢ}`, in any
real inner product space, every consistent voting record is Euclidean rationalizable iff the vectors
`xᵢ - zᵢ` are linearly independent. -/
theorem theorem_11_13_criterion {κ : Type*} [Finite κ] {e : κ → E × E}
    (hne : ∀ i, (e i).1 ≠ (e i).2) (hinj : Function.Injective fun i => electionSet (e i)) :
    (∀ V, ConsistentRecord e V → ∃ b, EuclideanRationalizesRecord b V) ↔
      LinearIndependent ℝ fun i => (e i).1 - (e i).2 := by
  refine ⟨fun h => ?_, fun hl V hV => rationalizable_of_linearIndependent hl hV⟩
  by_contra hl
  obtain ⟨V, hV, hn⟩ := refutation_of_not_linearIndependent hne hinj hl
  exact hn (h V hV)

/-- Records consistent with elections between different positions are voting records. -/
theorem ConsistentRecord.isVotingRecord {A κ : Type*} [Finite κ] {e : κ → A × A}
    (hne : ∀ i, (e i).1 ≠ (e i).2) {V : Set (A × A)} (hV : ConsistentRecord e V) :
    IsVotingRecord V := by
  refine ⟨((Set.finite_range e).union (Set.finite_range fun i => (e i).swap)).subset fun v hv => ?_,
    fun v hv => ?_⟩ <;> obtain ⟨i, hi⟩ := hV.covered v hv <;>
    rcases electionSet_eq_iff.1 hi with rfl | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact hne i
  · exact (hne i).symm

/-! ### Genericity -/

/-- For `k ≤ d` vectors, a perturbation along the first `k` unit vectors makes them linearly
independent, except for finitely many sizes of the perturbation. -/
theorem finite_dependent_perturbations {d k : ℕ} (h : k ≤ d) (w : Fin k → PolicySpace d) :
    {t : ℝ | ¬ LinearIndependent ℝ fun i =>
      w i + t • (EuclideanSpace.single (Fin.castLE h i) 1 : PolicySpace d)}.Finite := by
  let f : Module.End ℝ (Fin k → ℝ) :=
    { toFun := fun g j => ∑ i, g i * w i (Fin.castLE h j)
      map_add' := fun a b => by
        funext j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  refine (f.finite_hasEigenvalue.preimage neg_injective.injOn).subset fun t ht => ?_
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.1 ht
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := g)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_,
      fun h0 => hj (congrFun h0 j)⟩)
  funext l
  have h1 := congrArg (fun v : PolicySpace d => v (Fin.castLE h l)) hg
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.single_apply, PiLp.zero_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Fin.castLE_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h1
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The sequences of `k ≤ d` elections with linearly independent `xᵢ - zᵢ` form an open and dense
set. -/
theorem generic_elections {d k : ℕ} (h : k ≤ d) :
    IsOpen {e : ElectionSequence d k | LinearIndependent ℝ fun i => (e.1 i).1 - (e.1 i).2} ∧
      Dense {e : ElectionSequence d k |
        LinearIndependent ℝ fun i => (e.1 i).1 - (e.1 i).2} := by
  have hcont : Continuous fun (e : Fin k → PolicySpace d × PolicySpace d) i =>
      (e i).1 - (e i).2 := by fun_prop
  have hopen : IsOpen {e : Fin k → PolicySpace d × PolicySpace d | ∀ i, (e i).1 ≠ (e i).2} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hdense : Dense {e : Fin k → PolicySpace d × PolicySpace d |
      LinearIndependent ℝ fun i => (e i).1 - (e i).2} := by
    intro e
    let u : Fin k → PolicySpace d := fun i => EuclideanSpace.single (Fin.castLE h i) 1
    let γ : ℝ → Fin k → PolicySpace d × PolicySpace d := fun t i => ((e i).1 + t • u i, (e i).2)
    have hγ : Continuous γ := by fun_prop
    have hF := finite_dependent_perturbations h fun i => (e i).1 - (e i).2
    have h0 : γ 0 = e := by
      funext i
      simp [γ]
    rw [← h0]
    refine map_mem_closure hγ (hF.countable.dense_compl ℝ 0) fun t ht => ?_
    have h1 := not_not.1 ht
    have h2 : (fun i => (γ t i).1 - (γ t i).2) = fun i => (e i).1 - (e i).2 + t • u i := by
      funext i
      simp only [γ]
      abel
    change LinearIndependent ℝ fun i => (γ t i).1 - (γ t i).2
    rw [h2]
    exact h1
  exact ⟨isOpen_setOfPred_linearIndependent.preimage (hcont.comp continuous_subtype_val),
    hdense.preimage hopen.isOpenMap_subtype_val⟩

/-! ### Theorem 11.13 -/

/-- **Theorem 11.13**, first half (Chambers-Echenique, p. 172; Degan and Merlo). If `k ≤ d`, there
is an open and dense set `O` of sequences of `k` elections in `ℝᵈ` such that every voting record
consistent with a sequence in `O` is rationalized by a Euclidean preference. Whether a sequence
belongs to `O` depends only on the elections as unordered pairs. -/
theorem theorem_11_13_generic {d k : ℕ} (h : k ≤ d) :
    ∃ O : Set (ElectionSequence d k), IsOpen O ∧ Dense O ∧
      (∀ e e' : ElectionSequence d k, (∀ i, electionSet (e.1 i) = electionSet (e'.1 i)) →
        (e ∈ O ↔ e' ∈ O)) ∧
      ∀ e ∈ O, ∀ V, ConsistentRecord e.1 V → ∃ b, EuclideanRationalizesRecord b V := by
  refine ⟨_, (generic_elections h).1, (generic_elections h).2, ?_,
    fun e he V hV => rationalizable_of_linearIndependent he hV⟩
  have key : ∀ e e' : ElectionSequence d k, (∀ i, electionSet (e.1 i) = electionSet (e'.1 i)) →
      LinearIndependent ℝ (fun i => (e.1 i).1 - (e.1 i).2) →
        LinearIndependent ℝ fun i => (e'.1 i).1 - (e'.1 i).2 := by
    intro e e' hee hl
    rw [Fintype.linearIndependent_iff] at hl ⊢
    intro g hg i
    have hs : ∀ i, ∃ s : ℝ, s ≠ 0 ∧ (e'.1 i).1 - (e'.1 i).2 = s • ((e.1 i).1 - (e.1 i).2) := by
      intro i
      rcases electionSet_eq_iff.1 (hee i) with h | h
      · exact ⟨1, one_ne_zero, by rw [h, one_smul]⟩
      · exact ⟨-1, neg_ne_zero.2 one_ne_zero, by simp [h]⟩
    choose s hs0 hs using hs
    have := hl (fun i => g i * s i) (by simpa only [mul_smul, ← hs] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (hs0 i)
  exact fun e e' hee => ⟨key e e' hee, key e' e fun i => (hee i).symm⟩

/-- **Theorem 11.13**, second half, corrected (Chambers-Echenique, pp. 172-173). If `d < k`, then
for every sequence of `k` different elections in `ℝᵈ` some consistent voting record is not
rationalizable by Euclidean preferences. -/
theorem theorem_11_13_refutation {d k : ℕ} (h : d < k) (e : ElectionSequence d k)
    (hinj : Function.Injective fun i => electionSet (e.1 i)) :
    ∃ V, ConsistentRecord e.1 V ∧ ¬ ∃ b, EuclideanRationalizesRecord b V := by
  refine refutation_of_not_linearIndependent e.2 hinj fun hl => ?_
  have := hl.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  exact absurd this (not_le.2 h)

/-- The second half of Theorem 11.13 is false as printed, for all election sequences: on the line,
when the same election is held twice, both consistent records are Euclidean rationalizable. -/
theorem theorem_11_13_printed_false : ∃ e : ElectionSequence 1 2,
    ∀ V, ConsistentRecord e.1 V → ∃ b, EuclideanRationalizesRecord b V := by
  let u : PolicySpace 1 := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := fun h => by
    have : ‖u‖ = 1 := by simp [u]
    simp [h] at this
  refine ⟨⟨fun _ => (u, 0), fun _ => hu⟩, fun V hV => ?_⟩
  refine rationalizable_of_linearIndependent (κ := Fin 1) (e := fun _ => (u, 0)) ?_
    ⟨fun v hv => ?_, fun _ => hV.voted 0⟩
  · exact linearIndependent_unique_iff.2 (by simpa using hu)
  · obtain ⟨_, hi⟩ := hV.covered v hv
    exact ⟨0, hi⟩

/-- If "either ... or" in the definition of consistency is read inclusively, the first half of
Theorem 11.13 fails for every `k ≥ 1`: every sequence of elections has a record, with both votes in
every election, that no utility function rationalizes. -/
theorem theorem_11_13_inclusive_false {d k : ℕ} (hk : 1 ≤ k) (e : ElectionSequence d k) :
    ∃ V : Set (PolicySpace d × PolicySpace d), IsVotingRecord V ∧
      (∀ v ∈ V, ∃ i, electionSet v = electionSet (e.1 i)) ∧
      (∀ i, e.1 i ∈ V ∨ (e.1 i).swap ∈ V) ∧ ¬ StronglyPairRationalizable V ∧
      ¬ ∃ b, EuclideanRationalizesRecord b V := by
  refine ⟨Set.range e.1 ∪ Set.range fun i => (e.1 i).swap,
    ⟨(Set.finite_range _).union (Set.finite_range _), ?_⟩, ?_, fun i => Or.inl (Or.inl ⟨i, rfl⟩),
    ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact e.2 i
    · exact (e.2 i).symm
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨i, electionSet_swap _⟩
  · rintro ⟨u, hu⟩
    exact lt_asymm (hu (e.1 ⟨0, hk⟩) (Or.inl ⟨_, rfl⟩))
      (hu (e.1 ⟨0, hk⟩).swap (Or.inr ⟨_, rfl⟩))
  · rintro ⟨b, hb⟩
    have h1 := hb (e.1 ⟨0, hk⟩) (Or.inl ⟨_, rfl⟩)
    have h2 := hb (e.1 ⟨0, hk⟩).swap (Or.inr ⟨_, rfl⟩)
    exact lt_asymm h1 h2

/-- The restriction to an open and dense set in the first half of Theorem 11.13 is needed: in every
dimension there are two different elections, between points on one line, with a consistent record
that is not Euclidean rationalizable. -/
theorem claim_11_2_generic_needed {d : ℕ} (hd : 2 ≤ d) : ∃ e : ElectionSequence d 2,
    Function.Injective (fun i => electionSet (e.1 i)) ∧
      ∃ V, ConsistentRecord e.1 V ∧ ¬ ∃ b, EuclideanRationalizesRecord b V := by
  let u : PolicySpace d := EuclideanSpace.single ⟨0, by lia⟩ 1
  have hu : u ≠ 0 := fun h => by
    have : ‖u‖ = 1 := by simp [u]
    simp [h] at this
  have h2 : (2 : ℝ) • u ≠ 0 := smul_ne_zero two_ne_zero hu
  have hne : ∀ i, ((![(u, 0), ((2 : ℝ) • u, 0)] : Fin 2 → PolicySpace d × PolicySpace d) i).1 ≠
      ((![(u, 0), ((2 : ℝ) • u, 0)] : Fin 2 → PolicySpace d × PolicySpace d) i).2 := by
    intro i
    fin_cases i
    · exact hu
    · exact h2
  have h12 : (u, (0 : PolicySpace d)) ≠ ((2 : ℝ) • u, 0) := fun h => by
    have h3 : u = (2 : ℝ) • u := congrArg Prod.fst h
    have h4 : (1 : ℝ) • u = (2 : ℝ) • u := by rwa [one_smul]
    exact absurd (smul_left_injective ℝ hu h4) (by norm_num)
  have hs : electionSet (u, (0 : PolicySpace d)) ≠ electionSet ((2 : ℝ) • u, 0) := fun h => by
    rcases electionSet_eq_iff.1 h with h | h
    · exact h12 h
    · exact hu (congrArg Prod.fst h)
  have hinj : Function.Injective fun i =>
      electionSet ((![(u, 0), ((2 : ℝ) • u, 0)] : Fin 2 → PolicySpace d × PolicySpace d) i) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hs hij).elim
    · exact (hs hij.symm).elim
    · rfl
  refine ⟨⟨_, hne⟩, hinj, refutation_of_not_linearIndependent hne hinj fun hl => ?_⟩
  have := Fintype.linearIndependent_iff.1 hl ![2, -1] (by simp [Fin.sum_univ_two]) 1
  norm_num at this

/-- Concrete elections in general position: in `ℝᵈ` the elections between the unit vectors and the
origin are different, and every consistent record is Euclidean rationalizable. -/
theorem theorem_11_13_instance (d : ℕ) : ∃ e : ElectionSequence d d,
    Function.Injective (fun i => electionSet (e.1 i)) ∧ (∃ V, ConsistentRecord e.1 V) ∧
      ∀ V, ConsistentRecord e.1 V → ∃ b, EuclideanRationalizesRecord b V := by
  let u : Fin d → PolicySpace d := fun i => EuclideanSpace.single i 1
  have hl : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun v : PolicySpace d => v i) hg
    simpa [u, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply] using this
  have hne : ∀ i, u i ≠ 0 := hl.ne_zero
  have hinj : Function.Injective fun i => electionSet (u i, (0 : PolicySpace d)) := by
    intro i j hij
    rcases electionSet_eq_iff.1 hij with h | h
    · exact hl.injective (congrArg Prod.fst h)
    · exact (hne i (congrArg Prod.fst h)).elim
  refine ⟨⟨fun i => (u i, 0), hne⟩, hinj, ⟨_, consistentRecord_range hne hinj fun i => Or.inl rfl⟩,
    fun V hV => rationalizable_of_linearIndependent (by simpa using hl) hV⟩

end CE.SocialChoice
