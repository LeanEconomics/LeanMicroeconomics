/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Voting records and Proposition 11.8

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 168-169: a voting record is a
finite set of pairs `(y, n)` with `y ≠ n`, where `y` was chosen over `n`. Every record is weakly
rationalizable; it is strongly pair rationalizable iff the relation "chosen over" is acyclic, iff no
nonempty subrecord has the same winners and losers (Proposition 11.8).

Nothing here uses the structure of `ℝᵈ`, so records live on an arbitrary type of alternatives. The
condition `y ≠ n` is part of the definition but follows from each of the equivalent conditions, so
the theorems only use finiteness, which cannot be dropped (`claim_11_2_infinite_record`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {A : Type*}

/-- A voting record, p. 168: a finite set of pairs (chosen, rejected) of different alternatives. -/
structure IsVotingRecord (V : Set (A × A)) : Prop where
  finite : V.Finite
  ne : ∀ v ∈ V, v.1 ≠ v.2

/-- `Y(V)`, the alternatives chosen in some pair of `V`, p. 169. -/
def votedYes (V : Set (A × A)) : Set A := Prod.fst '' V

/-- `N(V)`, the alternatives rejected in some pair of `V`, p. 169. -/
def votedNo (V : Set (A × A)) : Set A := Prod.snd '' V

/-- `X(V) = Y(V) ∪ N(V)`, p. 169. -/
def votedItems (V : Set (A × A)) : Set A := votedYes V ∪ votedNo V

/-- `u` strongly pair rationalizes `V`, p. 168: chosen alternatives have higher utility. -/
def StronglyPairRationalizes (u : A → ℝ) (V : Set (A × A)) : Prop := ∀ v ∈ V, u v.2 < u v.1

/-- `V` is strongly pair rationalizable, p. 168. -/
def StronglyPairRationalizable (V : Set (A × A)) : Prop := ∃ u : A → ℝ, StronglyPairRationalizes u V

/-- The strict revealed preference relation of a record, p. 168. -/
def VotedOver (V : Set (A × A)) (x y : A) : Prop := (x, y) ∈ V

/-- The weak revealed preference relation of a record: the strict one together with equality,
p. 168. -/
def VotedWeakly (V : Set (A × A)) (x y : A) : Prop := VotedOver V x y ∨ x = y

/-- The items of a voting record form a finite set. -/
theorem votedItems_finite {V : Set (A × A)} (hV : V.Finite) : (votedItems V).Finite :=
  (hV.image _).union (hV.image _)

/-- Every voting record is weakly rationalizable, by complete indifference, p. 168. -/
theorem claim_11_2_weakly_rationalizable (V : Set (A × A)) (c : ℝ) :
    ∀ v ∈ V, (fun _ : A => c) v.2 ≤ (fun _ : A => c) v.1 := fun _ _ => le_refl c

/-- Acyclicity of the revealed preference pair is acyclicity of its strict part, p. 168. -/
theorem claim_11_2_acyclic_pair_iff (V : Set (A × A)) :
    AcyclicPair (VotedWeakly V) (VotedOver V) ↔ AcyclicRel (VotedOver V) := by
  constructor
  · exact fun h x y hxy => h x y (Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ hxy)
  · intro h x y hxy
    refine h x y ?_
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with hbc | rfl
      · exact ih.tail hbc
      · exact ih

/-- If every nonempty part of a finite record has different sets of winners and losers, the record
is acyclic: a cycle would give a part with equal sets. -/
theorem acyclic_of_votedYes_ne {V : Set (A × A)}
    (h : ∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V') : AcyclicRel (VotedOver V) := by
  intro x y hxy hyx
  let C : Set A := {z | Relation.ReflTransGen (VotedOver V) x z ∧
    Relation.ReflTransGen (VotedOver V) z y}
  have hx : x ∈ C := ⟨Relation.ReflTransGen.refl, hxy⟩
  have hy : y ∈ C := ⟨hxy, Relation.ReflTransGen.refl⟩
  let W : Set (A × A) := {v ∈ V | v.1 ∈ C ∧ v.2 ∈ C}
  have h0 : ((y, x) : A × A) ∈ W := ⟨hyx, hy, hx⟩
  refine h W (fun _ hv => hv.1) ⟨_, h0⟩ ?_
  have h1 : votedYes W = C := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2.1
    · intro hz
      rcases Relation.ReflTransGen.cases_head hz.2 with rfl | ⟨w, hzw, hwy⟩
      · exact ⟨_, h0, rfl⟩
      · exact ⟨(z, w), ⟨hzw, hz, hz.1.tail hzw, hwy⟩, rfl⟩
  have h2 : votedNo W = C := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2.2
    · intro hz
      rcases Relation.ReflTransGen.cases_tail hz.1 with rfl | ⟨w, hxw, hwz⟩
      · exact ⟨_, h0, rfl⟩
      · exact ⟨(w, z), ⟨hwz, ⟨hxw, Relation.ReflTransGen.head hwz hz.2⟩, hz⟩, rfl⟩
  rw [h1, h2]

/-- An acyclic finite record has a utility: count the alternatives that are, directly or
indirectly, revealed worse. -/
theorem exists_utility_of_acyclic_record {V : Set (A × A)} (hV : V.Finite)
    (h : AcyclicRel (VotedOver V)) : StronglyPairRationalizable V := by
  let S : A → Set A := fun x => {z | Relation.TransGen (VotedOver V) x z}
  have hS : ∀ x, (S x).Finite := fun x => (hV.image Prod.snd).subset fun z hz => by
    obtain ⟨w, -, hw⟩ := Relation.TransGen.tail'_iff.1 hz
    exact ⟨_, hw, rfl⟩
  refine ⟨fun x => ((S x).ncard : ℝ), fun v hv => Nat.cast_lt.2 (Set.ncard_lt_ncard ?_ (hS _))⟩
  have h1 : VotedOver V v.1 v.2 := hv
  refine ⟨fun z hz => Relation.TransGen.head h1 hz, fun hsub => ?_⟩
  have h2 : Relation.TransGen (VotedOver V) v.2 v.2 := hsub (Relation.TransGen.single h1)
  obtain ⟨w, hw, hw'⟩ := Relation.TransGen.tail'_iff.1 h2
  exact h _ _ hw hw'

/-- **Proposition 11.8** (Chambers-Echenique, p. 169; Kalandrakis). A voting record is strongly pair
rationalizable iff no nonempty subrecord has the same set of winners as of losers. -/
theorem proposition_11_8 {V : Set (A × A)} (hV : IsVotingRecord V) :
    StronglyPairRationalizable V ↔
      ∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V' := by
  refine ⟨?_, fun h => exists_utility_of_acyclic_record hV.finite (acyclic_of_votedYes_ne h)⟩
  rintro ⟨u, hu⟩ V' hsub hne he
  obtain ⟨y, ⟨v, hv, rfl⟩, hmin⟩ := Set.exists_min_image (votedYes V') u
    ((hV.finite.subset hsub).image _) (hne.image _)
  have : v.2 ∈ votedYes V' := he ▸ ⟨v, hv, rfl⟩
  exact absurd (hu v (hsub hv)) (not_lt.2 (hmin _ this))

/-- A voting record is strongly rationalizable iff its revealed preference pair has no cycles,
p. 168. -/
theorem claim_11_2_strongly_iff_acyclic {V : Set (A × A)} (hV : IsVotingRecord V) :
    StronglyPairRationalizable V ↔ AcyclicPair (VotedWeakly V) (VotedOver V) := by
  rw [claim_11_2_acyclic_pair_iff]
  exact ⟨fun h => acyclic_of_votedYes_ne ((proposition_11_8 hV).1 h),
    exists_utility_of_acyclic_record hV.finite⟩

/-- Finiteness of the record is needed in Proposition 11.8: on the line, "`n + 1` beats `n` for all
integers `n`" is rationalized by the identity, but every integer is a winner and a loser. -/
theorem claim_11_2_infinite_record : ∃ V : Set (ℝ × ℝ), V.Nonempty ∧ (∀ v ∈ V, v.1 ≠ v.2) ∧
    StronglyPairRationalizable V ∧ votedYes V = votedNo V := by
  refine ⟨Set.range fun n : ℤ => ((n : ℝ) + 1, (n : ℝ)), Set.range_nonempty _, ?_, ⟨id, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp
  · rintro _ ⟨n, rfl⟩
    simp
  · ext x
    simp only [votedYes, votedNo, ← Set.range_comp, Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n - 1, by push_cast; ring⟩

/-- A concrete voting record that is not strongly pair rationalizable: a cycle of length three. -/
theorem claim_11_2_cyclic_record : ∃ V : Set (Fin 3 × Fin 3), IsVotingRecord V ∧
    ¬ StronglyPairRationalizable V := by
  refine ⟨{(0, 1), (1, 2), (2, 0)}, ⟨Set.toFinite _, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl) <;> decide
  · rintro ⟨u, hu⟩
    have h1 : u 1 < u 0 := hu (0, 1) (by simp)
    have h2 : u 2 < u 1 := hu (1, 2) (by simp)
    have h3 : u 0 < u 2 := hu (2, 0) (by simp)
    exact lt_irrefl _ (h1.trans (h3.trans h2))

end CE.SocialChoice
