/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import Mathlib.Logic.Relation
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Fin.VecNotation

/-!
# Order pairs, acyclicity and extension theorems

Chambers and Echenique, *Revealed Preference Theory*, §1.3, pp. 5-9: Observation 1.2, Lemma 1.3
(extension lemma), Theorem 1.4 (Szpilrajn), Theorem 1.5 (an order pair is acyclic iff some
preference relation extends it), Corollary 1.6, Lemmas 1.7 and 1.8. The set of alternatives is
arbitrary.

An order pair is given by two relations `R`, `P` with `IsOrderPair R P`, that is `P ⊆ R`. Acyclicity
is defined through the reflexive transitive closure of `R`, and `claim_1_3_acyclic_iff_no_cycle`
proves that this is the book's definition by finite sequences.

Departures. Sequences in the definitions of the transitive closure and of quasi-acyclicity have at
least two members: `claim_1_3_transClosure_printed_false` and `lemma_1_7_printed_false` show what
goes wrong with sequences of one member.
-/

namespace CE.Foundations

open Relation

variable {X : Type*}

/-- `⟨R, P⟩` is an order pair: `P ⊆ R`, p. 5. -/
def IsOrderPair (R P : X → X → Prop) : Prop := ∀ x y, P x y → R x y

/-- `⟨R', P'⟩` is an order pair extension of `⟨R, P⟩`, p. 5. -/
def OrderPairExtends (R' P' R P : X → X → Prop) : Prop :=
  (∀ x y, R x y → R' x y) ∧ ∀ x y, P x y → P' x y

/-- The sequence `x 0, …, x (L - 1)` is a cycle of length `L` of `⟨R, P⟩`: consecutive members are
related by `R` and the last is related to the first by `P`, p. 5. -/
def IsCycle (R P : X → X → Prop) (L : ℕ) (x : ℕ → X) : Prop :=
  1 ≤ L ∧ (∀ i, i + 1 < L → R (x i) (x (i + 1))) ∧ P (x (L - 1)) (x 0)

/-- `⟨R, P⟩` is acyclic, p. 5: no chain of `R`-comparisons is closed by a `P`-comparison. -/
def AcyclicPair (R P : X → X → Prop) : Prop := ∀ x y, ReflTransGen R x y → ¬ P y x

/-- A single relation `R` is acyclic when `⟨R, R⟩` is, p. 5. -/
def AcyclicRel (R : X → X → Prop) : Prop := AcyclicPair R R

/-- `⟨R, P⟩` is quasi-acyclic, p. 8: no chain of one or more `P`-comparisons is closed by an
`R`-comparison. -/
def QuasiAcyclicPair (R P : X → X → Prop) : Prop := ∀ x y, TransGen P x y → ¬ R y x

/-- `⟨R, P⟩` is asymmetric, p. 9. -/
def AsymmetricPair (R P : X → X → Prop) : Prop := ∀ x y, P x y → ¬ R y x

/-- `R ∪ {(a, b)}`. -/
def AddPair (R : X → X → Prop) (a b : X) (x y : X) : Prop := R x y ∨ (x = a ∧ y = b)

variable {R P R' P' B : X → X → Prop}

/-- `⟨R, P_R⟩` is an order pair, p. 5. -/
theorem claim_1_3_strictPart_isOrderPair (R : X → X → Prop) : IsOrderPair R (StrictPart R) :=
  fun _ _ h => h.1

/-- `B` extends `R` iff `⟨B, P_B⟩` is an order pair extension of `⟨R, P_R⟩`, p. 5. The book prints
the two pairs in the opposite order. -/
theorem claim_1_3_extension_iff :
    IsExtension B R ↔ OrderPairExtends B (StrictPart B) R (StrictPart R) := Iff.rfl

/-- The parenthesis on p. 5, read literally, makes `⟨R, P_R⟩` the larger pair: false. -/
theorem claim_1_3_extension_printed_false :
    ∃ B R : Bool → Bool → Prop, IsExtension B R ∧
      ¬ OrderPairExtends R (StrictPart R) B (StrictPart B) :=
  ⟨fun _ _ => True, fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ h => h.1.elim⟩,
    fun h => h.1 true true trivial⟩

theorem OrderPairExtends.trans {R'' P'' : X → X → Prop} (h : OrderPairExtends R'' P'' R' P')
    (h' : OrderPairExtends R' P' R P) : OrderPairExtends R'' P'' R P :=
  ⟨fun x y hxy => h.1 x y (h'.1 x y hxy), fun x y hxy => h.2 x y (h'.2 x y hxy)⟩

/-! ### Sequences and closures -/

/-- The reflexive transitive closure through finite sequences `x 0, …, x n`. -/
theorem reflTransGen_iff_seq {x y : X} : ReflTransGen R x y ↔
    ∃ (n : ℕ) (s : ℕ → X), s 0 = x ∧ s n = y ∧ ∀ i, i < n → R (s i) (s (i + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, s, h0, hn, hs⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then s i else c, by simp [h0], by simp, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · have h1 : i + 1 ≤ n := hlt
        simpa [hlt.le, h1] using hs i hlt
      · simpa [hn] using hbc
  · rintro ⟨n, s, rfl, rfl, hs⟩
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih =>
      exact (ih fun i hi => hs i (hi.trans n.lt_succ_self)).tail (hs n n.lt_succ_self)

/-- The transitive closure through finite sequences with at least two members, pp. 5-6. -/
theorem claim_1_3_transGen_iff_seq {x y : X} : TransGen R x y ↔
    ∃ (n : ℕ) (s : ℕ → X), 1 ≤ n ∧ s 0 = x ∧ s n = y ∧ ∀ i, i < n → R (s i) (s (i + 1)) := by
  rw [TransGen.head'_iff]
  constructor
  · rintro ⟨b, hxb, hby⟩
    obtain ⟨n, s, h0, hn, hs⟩ := reflTransGen_iff_seq.1 hby
    refine ⟨n + 1, fun i => if i = 0 then x else s (i - 1), by lia, by simp, by simp [hn], ?_⟩
    rintro (_ | i) hi
    · simpa [h0] using hxb
    · simpa using hs i (by lia)
  · rintro ⟨n, s, hn, rfl, rfl, hs⟩
    refine ⟨s 1, hs 0 (by lia), reflTransGen_iff_seq.2 ⟨n - 1, fun i => s (i + 1), rfl, ?_, ?_⟩⟩
    · simp only
      congr 1
      lia
    · exact fun i hi => hs (i + 1) (by lia)

/-- The transitive closure is the smallest transitive relation containing `R`: the intersection of
all of them, p. 6. -/
theorem claim_1_3_transGen_eq_inter {x y : X} : TransGen R x y ↔
    ∀ Q : X → X → Prop, TransitiveRel Q → (∀ a b, R a b → Q a b) → Q x y := by
  constructor
  · intro h Q hQ hRQ
    induction h with
    | single h => exact hRQ _ _ h
    | tail _ h ih => exact hQ _ _ _ ih (hRQ _ _ h)
  · exact fun h => h _ (fun _ _ _ => TransGen.trans) (fun _ _ => TransGen.single)

theorem claim_1_3_transGen_transitive (R : X → X → Prop) : TransitiveRel (TransGen R) :=
  fun _ _ _ => TransGen.trans

/-- If sequences with a single member were allowed in the definition on p. 5, every `x` would be
related to itself, and the closure would not be the smallest transitive relation containing `R`. -/
theorem claim_1_3_transClosure_printed_false :
    ∃ (R : Bool → Bool → Prop) (x : Bool),
      (∃ (n : ℕ) (s : ℕ → Bool), s 0 = x ∧ s n = x ∧ ∀ i, i < n → R (s i) (s (i + 1))) ∧
      ¬ ∀ Q : Bool → Bool → Prop, TransitiveRel Q → (∀ a b, R a b → Q a b) → Q x x :=
  ⟨fun _ _ => False, true, ⟨0, fun _ => true, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    fun h => h (fun _ _ => False) (fun _ _ _ h _ => h) fun _ _ h => h⟩

/-! ### Acyclic pairs -/

/-- The definition of acyclicity on p. 5: there is no cycle of any length. -/
theorem claim_1_3_acyclic_iff_no_cycle : AcyclicPair R P ↔ ¬ ∃ L x, IsCycle R P L x := by
  constructor
  · rintro h ⟨L, x, hL, hR, hP⟩
    exact h _ _ (reflTransGen_iff_seq.2 ⟨L - 1, x, rfl, rfl, fun i hi => hR i (by lia)⟩) hP
  · intro h x y hxy hP
    obtain ⟨n, s, rfl, rfl, hs⟩ := reflTransGen_iff_seq.1 hxy
    exact h ⟨n + 1, s, by lia, fun i hi => hs i (by lia), by simpa using hP⟩

/-- An order pair is acyclic iff no `x`, `y` satisfy `x R^T y` and `y P x`, p. 6. -/
theorem claim_1_3_acyclic_iff_transGen (hRP : IsOrderPair R P) :
    AcyclicPair R P ↔ ¬ ∃ x y, TransGen R x y ∧ P y x := by
  constructor
  · rintro h ⟨x, y, hxy, hP⟩
    exact h x y hxy.to_reflTransGen hP
  · intro h x y hxy hP
    rcases reflTransGen_iff_eq_or_transGen.1 hxy with rfl | hT
    · exact h ⟨y, y, TransGen.single (hRP _ _ hP), hP⟩
    · exact h ⟨x, y, hT, hP⟩

/-- `⟨R, P⟩` is acyclic iff `⟨R^T, P⟩` is, p. 6. -/
theorem claim_1_3_acyclic_transGen_iff : AcyclicPair (TransGen R) P ↔ AcyclicPair R P := by
  constructor
  · exact fun h x y hxy => h x y (ReflTransGen.mono (fun _ _ => TransGen.single) _ _ hxy)
  · intro h x y hxy
    refine h x y ?_
    induction hxy with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.trans h.to_reflTransGen

/-- A pair with an acyclic extension is acyclic. -/
theorem AcyclicPair.of_extends (h : AcyclicPair R' P') (he : OrderPairExtends R' P' R P) :
    AcyclicPair R P :=
  fun x y hxy hP => h x y (ReflTransGen.mono (fun a b => he.1 a b) _ _ hxy) (he.2 _ _ hP)

/-- A reflexive transitive relation equals its closure. -/
theorem reflTransGen_eq_of_refl_trans (hr : ReflexiveRel R) (ht : TransitiveRel R) {x y : X}
    (h : ReflTransGen R x y) : R x y := by
  induction h with
  | refl => exact hr x
  | tail _ h ih => exact ht _ _ _ ih h

/-- A transitive relation with its strict part is an acyclic pair. -/
theorem TransitiveRel.acyclicPair (h : TransitiveRel R) : AcyclicPair R (StrictPart R) := by
  intro x y hxy hP
  rcases reflTransGen_iff_eq_or_transGen.1 hxy with rfl | hT
  · exact hP.2 hP.1
  · exact hP.2 (claim_1_3_transGen_eq_inter.1 hT R h fun _ _ => id)

/-- A complete relation is transitive, hence a preference relation, iff it forms an acyclic pair
with its strict part, p. 6. -/
theorem claim_1_3_complete_transitive_iff (h : CompleteRel R) :
    TransitiveRel R ↔ AcyclicPair R (StrictPart R) := by
  refine ⟨TransitiveRel.acyclicPair, fun ha x y z hxy hyz => ?_⟩
  by_contra hxz
  exact ha x z ((ReflTransGen.single hxy).tail hyz) (h.strictPart_iff.2 hxz)

/-- The same remark, stated for preference relations. -/
theorem claim_1_3_complete_preference_iff (h : CompleteRel R) :
    IsPreference R ↔ AcyclicPair R (StrictPart R) :=
  ⟨fun hp => (claim_1_3_complete_transitive_iff h).1 hp.trans,
    fun ha => ⟨h, (claim_1_3_complete_transitive_iff h).2 ha⟩⟩

/-- Acyclic pairs are quasi-acyclic. -/
theorem AcyclicPair.quasiAcyclicPair (hRP : IsOrderPair R P) (h : AcyclicPair R P) :
    QuasiAcyclicPair R P := by
  intro x y hxy hyx
  obtain ⟨b, hxb, hby⟩ := TransGen.tail'_iff.1 hxy
  exact h y b (ReflTransGen.head hyx (ReflTransGen.mono (fun a b => hRP a b) _ _ hxb)) hby

/-- Quasi-acyclic pairs are asymmetric. -/
theorem QuasiAcyclicPair.asymmetricPair (h : QuasiAcyclicPair R P) : AsymmetricPair R P :=
  fun x y hxy => h x y (TransGen.single hxy)

/-! ### Observation 1.2 and Lemma 1.3 -/

/-- **Observation 1.2** (Chambers-Echenique, p. 5), first sentence. -/
theorem observation_1_2 (h : AcyclicPair R P) (a : X) : AcyclicPair (AddPair R a a) P := by
  intro x y hxy
  refine h x y ?_
  induction hxy with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with hbc | ⟨rfl, rfl⟩
    · exact ih.tail hbc
    · exact ih

/-- **Observation 1.2** (Chambers-Echenique, p. 5), second sentence: an acyclic order pair has an
acyclic order pair extension whose first relation is reflexive. -/
theorem observation_1_2_reflexive (hRP : IsOrderPair R P) (h : AcyclicPair R P) :
    ∃ R' P' : X → X → Prop, IsOrderPair R' P' ∧ OrderPairExtends R' P' R P ∧
      AcyclicPair R' P' ∧ ReflexiveRel R' := by
  refine ⟨ReflTransGen R, P, fun x y hxy => ReflTransGen.single (hRP x y hxy),
    ⟨fun _ _ => ReflTransGen.single, fun _ _ => id⟩, fun x y hxy => h x y ?_,
    fun _ => ReflTransGen.refl⟩
  rwa [reflTransGen_eq_self] at hxy

/-- A chain in `R ∪ {(a, b)}` is a chain in `R` or passes from `a` to `b`. -/
theorem reflTransGen_addPair {a b x y : X} (h : ReflTransGen (AddPair R a b) x y) :
    ReflTransGen R x y ∨ (ReflTransGen R x a ∧ ReflTransGen R b y) := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with hbc | ⟨rfl, rfl⟩
    · exact ih.imp (fun h => h.tail hbc) fun h => ⟨h.1, h.2.tail hbc⟩
    · exact Or.inr ⟨ih.elim id fun h => h.1, ReflTransGen.refl⟩

/-- Adding a strict comparison `(a, b)` keeps an order pair acyclic when no `R`-chain leads from `b`
to `a`. -/
theorem AcyclicPair.addPair (hRP : IsOrderPair R P) (h : AcyclicPair R P) {a b : X}
    (hba : ¬ ReflTransGen R b a) : AcyclicPair (AddPair R a b) (AddPair P a b) := by
  intro x y hxy hyx
  rcases reflTransGen_addPair hxy with hc | ⟨hxa, hby⟩ <;> rcases hyx with hyx | ⟨rfl, rfl⟩
  · exact h x y hc hyx
  · exact hba hc
  · exact hba ((hby.tail (hRP _ _ hyx)).trans hxa)
  · exact hba hxa

/-- **Lemma 1.3**, the extension lemma (Chambers-Echenique, p. 6). One can add `x` above `y`
strictly, or `y` above `x` strictly, or make them indifferent, and stay acyclic. The book asks that
`x` and `y` be distinct and unordered by `R`; the statement holds without either. -/
theorem lemma_1_3 (hRP : IsOrderPair R P) (h : AcyclicPair R P) (x y : X) :
    AcyclicPair (AddPair R x y) (AddPair P x y) ∨
      AcyclicPair (AddPair R y x) (AddPair P y x) ∨
      AcyclicPair (AddPair (AddPair R x y) y x) P := by
  by_cases h1 : ReflTransGen R y x
  · by_cases h2 : ReflTransGen R x y
    · refine Or.inr (Or.inr fun a b hab => h a b ?_)
      induction hab with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with (hbc | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · exact ih.tail hbc
        · exact ih.trans h2
        · exact ih.trans h1
    · exact Or.inr (Or.inl (h.addPair hRP h2))
  · exact Or.inl (h.addPair hRP h1)

/-- In an antisymmetric relation that is acyclic with its strict part, distinct elements are not
connected both ways. -/
theorem AcyclicPair.not_both_of_antisymm (hR : AntisymmetricRel R)
    (h : AcyclicPair R (StrictPart R)) {x y : X} (hne : x ≠ y) (hxy : ReflTransGen R x y) :
    ¬ ReflTransGen R y x := by
  intro hyx
  have key : ∀ z, ReflTransGen R x z → z = x ∨
      ∃ a b, ReflTransGen R x a ∧ StrictPart R a b ∧ ReflTransGen R b z := by
    intro z hz
    induction hz with
    | refl => exact Or.inl rfl
    | @tail b c hxb hbc ih =>
      by_cases hbc' : b = c
      · exact hbc' ▸ ih
      · exact Or.inr ⟨b, c, hxb, ⟨hbc, hR b c hbc' hbc⟩, ReflTransGen.refl⟩
  rcases key y hxy with hy | ⟨a, b, hxa, hab, hby⟩
  · exact hne hy.symm
  · exact h b a ((hby.trans hyx).trans hxa) hab

/-- The claim in the proof of Theorem 1.4 (p. 7): for an antisymmetric relation and its strict part,
case (I) or case (II) of Lemma 1.3 holds. -/
theorem claim_1_3_antisymmetric_cases (hR : AntisymmetricRel R)
    (h : AcyclicPair R (StrictPart R)) {x y : X} (hne : x ≠ y) :
    AcyclicPair (AddPair R x y) (AddPair (StrictPart R) x y) ∨
      AcyclicPair (AddPair R y x) (AddPair (StrictPart R) y x) := by
  by_cases h1 : ReflTransGen R x y
  · exact Or.inl (h.addPair (claim_1_3_strictPart_isOrderPair R) (h.not_both_of_antisymm hR hne h1))
  · exact Or.inr (h.addPair (claim_1_3_strictPart_isOrderPair R) h1)

/-! ### Theorems 1.4 and 1.5 -/

/-- **Theorem 1.4** (Szpilrajn; Chambers-Echenique, p. 7), for an arbitrary set: a partial order has
an extension, in the sense of p. 1, that is a linear order. -/
theorem theorem_1_4 (h : IsPartialOrderRel R) :
    ∃ B : X → X → Prop, IsStrictPreference B ∧ IsExtension B R := by
  have hR : IsPartialOrder X R :=
    { refl := h.refl
      trans := h.trans
      antisymm := fun x y hxy hyx => by
        by_contra hne
        exact h.antisymm x y hne hxy hyx }
  obtain ⟨B, hB, hRB⟩ := extend_partialOrder R
  have hanti : AntisymmetricRel B := fun x y hne hxy hyx => hne (hB.antisymm x y hxy hyx)
  exact ⟨B, ⟨fun x y => hB.total x y, fun x y z => hB.trans x y z, hanti⟩,
    isExtension_of_antisymm hanti hRB⟩

/-- **Theorem 1.5** (Chambers-Echenique, p. 7), for an arbitrary set: an order pair `⟨R, P⟩` has an
order pair extension `⟨≽, ≻⟩` with `≽` a preference relation iff it is acyclic. -/
theorem theorem_1_5 (hRP : IsOrderPair R P) :
    (∃ B : X → X → Prop, IsPreference B ∧ OrderPairExtends B (StrictPart B) R P) ↔
      AcyclicPair R P := by
  constructor
  · rintro ⟨B, hB, he⟩
    exact hB.trans.acyclicPair.of_extends he
  · intro h
    let _ : Preorder X :=
      { le := fun x y => ReflTransGen R y x
        le_refl := fun _ => ReflTransGen.refl
        le_trans := fun _ _ _ hxy hyz => hyz.trans hxy }
    let f : X → LinearExtension (Antisymmetrization X (· ≤ ·)) :=
      fun x => toLinearExtension (toAntisymmetrization (· ≤ ·) x)
    have hmono : ∀ x y : X, ReflTransGen R y x → f x ≤ f y := fun x y hxy =>
      toLinearExtension.monotone (toAntisymmetrization_le_toAntisymmetrization_iff.2 hxy)
    have hinj : ∀ x y : X, f x = f y → ReflTransGen R y x := fun x y hxy =>
      toAntisymmetrization_le_toAntisymmetrization_iff.1
        (le_of_eq (show toAntisymmetrization (· ≤ ·) x = toAntisymmetrization (· ≤ ·) y from hxy))
    refine ⟨fun x y => f y ≤ f x, ⟨fun x y => le_total _ _, fun _ _ _ hxy hyz => hyz.trans hxy⟩,
      fun x y hxy => hmono y x (ReflTransGen.single hxy), fun x y hxy => ?_⟩
    refine (strictPart_ge (f x) (f y)).2 (lt_of_le_of_ne ?_ fun he => ?_)
    · exact hmono y x (ReflTransGen.single (hRP x y hxy))
    · exact h y x (hinj x y he.symm) hxy

/-- Without `P ⊆ R` acyclicity is not enough in Theorem 1.5: the order pair assumption is used. -/
theorem theorem_1_5_needs_order_pair :
    ∃ R P : Bool → Bool → Prop, AcyclicPair R P ∧
      ¬ ∃ B : Bool → Bool → Prop, IsPreference B ∧ OrderPairExtends B (StrictPart B) R P := by
  refine ⟨fun _ _ => False, fun x y => x ≠ y, fun x y hxy hP => ?_, ?_⟩
  · rcases ReflTransGen.cases_head hxy with rfl | ⟨_, h, _⟩
    · exact hP rfl
    · exact h
  · rintro ⟨B, -, he⟩
    exact (he.2 true false (by decide)).2 (he.2 false true (by decide)).1

/-- A transitive relation has an extension that is a preference relation. -/
theorem exists_preference_extension (h : TransitiveRel R) :
    ∃ B : X → X → Prop, IsPreference B ∧ IsExtension B R :=
  (theorem_1_5 (claim_1_3_strictPart_isOrderPair R)).2 h.acyclicPair

/-- An acyclic single relation is contained in a strict preference relation. If `x R y` then `x` is
strictly preferred to `y`. -/
theorem exists_strictPreference_of_acyclicRel (h : AcyclicRel R) :
    ∃ B : X → X → Prop, IsStrictPreference B ∧ ∀ x y, R x y → StrictPart B x y := by
  have hne : ∀ x y, R x y → x ≠ y := by
    rintro x _ hxy rfl
    exact h x x ReflTransGen.refl hxy
  have hpo : IsPartialOrderRel (ReflTransGen R) := by
    refine ⟨fun _ => ReflTransGen.refl, fun _ _ _ => ReflTransGen.trans, fun x y hxy' hxy hyx => ?_⟩
    rcases ReflTransGen.cases_tail hyx with rfl | ⟨c, hyc, hcx⟩
    · exact hxy' rfl
    · exact h x c (hxy.trans hyc) hcx
  obtain ⟨B, hB, he⟩ := theorem_1_4 hpo
  exact ⟨B, hB, fun x y hxy =>
    hB.strict_of_ne (hne x y hxy) (he.1 x y (ReflTransGen.single hxy))⟩

/-- **Corollary 1.6** (Chambers-Echenique, p. 8): one preference relation extends every order pair
of a family iff the pair of unions is an acyclic order pair. The index set is arbitrary. -/
theorem corollary_1_6 {Λ : Type*} (R P : Λ → X → X → Prop) (hRP : ∀ l, IsOrderPair (R l) (P l)) :
    (∃ B : X → X → Prop, IsPreference B ∧ ∀ l, OrderPairExtends B (StrictPart B) (R l) (P l)) ↔
      IsOrderPair (fun x y => ∃ l, R l x y) (fun x y => ∃ l, P l x y) ∧
        AcyclicPair (fun x y => ∃ l, R l x y) (fun x y => ∃ l, P l x y) := by
  have hU : IsOrderPair (fun x y => ∃ l, R l x y) (fun x y => ∃ l, P l x y) :=
    fun x y ⟨l, hl⟩ => ⟨l, hRP l x y hl⟩
  rw [and_iff_right hU, ← theorem_1_5 hU]
  constructor
  · rintro ⟨B, hB, he⟩
    exact ⟨B, hB, fun x y ⟨l, hl⟩ => (he l).1 x y hl, fun x y ⟨l, hl⟩ => (he l).2 x y hl⟩
  · rintro ⟨B, hB, he⟩
    exact ⟨B, hB, fun l => ⟨fun x y hl => he.1 x y ⟨l, hl⟩, fun x y hl => he.2 x y ⟨l, hl⟩⟩⟩

/-! ### Quasi-acyclic and asymmetric pairs -/

/-- The definition of quasi-acyclicity on p. 8, with sequences of at least two members. -/
theorem claim_1_3_quasiAcyclic_iff_no_seq : QuasiAcyclicPair R P ↔
    ¬ ∃ (L : ℕ) (x : ℕ → X), 2 ≤ L ∧ (∀ i, i + 1 < L → P (x i) (x (i + 1))) ∧
      R (x (L - 1)) (x 0) := by
  constructor
  · rintro h ⟨L, x, hL, hP, hR⟩
    exact h _ _ (claim_1_3_transGen_iff_seq.2
      ⟨L - 1, x, by lia, rfl, rfl, fun i hi => hP i (by lia)⟩) hR
  · intro h x y hxy hR
    obtain ⟨n, s, hn, rfl, rfl, hs⟩ := claim_1_3_transGen_iff_seq.1 hxy
    exact h ⟨n + 1, s, by lia, fun i hi => hs i (by lia), by simpa using hR⟩

/-- **Lemma 1.7** (Chambers-Echenique, p. 8): an order pair has an order pair extension `⟨≽, ≻⟩`
with `≽` complete and quasitransitive iff it is quasi-acyclic. -/
theorem lemma_1_7 (hRP : IsOrderPair R P) :
    (∃ B : X → X → Prop, CompleteRel B ∧ Quasitransitive B ∧
      OrderPairExtends B (StrictPart B) R P) ↔ QuasiAcyclicPair R P := by
  constructor
  · rintro ⟨B, -, hq, he⟩ x y hxy hyx
    have : StrictPart B x y := claim_1_3_transGen_eq_inter.1 hxy _ hq he.2
    exact this.2 (he.1 y x hyx)
  · intro h
    have hirr : ∀ x y, TransGen P x y → ¬ TransGen P y x := by
      intro x y hxy hyx
      obtain ⟨b, hxb, hbx⟩ := TransGen.tail'_iff.1 (hxy.trans hyx)
      rcases reflTransGen_iff_eq_or_transGen.1 hxb with rfl | hT
      · exact h _ _ (TransGen.single hbx) (hRP _ _ hbx)
      · exact h _ _ hT (hRP _ _ hbx)
    have hstrict : ∀ x y, StrictPart (fun x y => ¬ TransGen P y x) x y ↔ TransGen P x y :=
      fun x y => ⟨fun hs => not_not.1 hs.2, fun hT => ⟨hirr x y hT, not_not.2 hT⟩⟩
    refine ⟨fun x y => ¬ TransGen P y x, fun x y => ?_, fun x y z hxy hyz => ?_,
      fun x y hxy hT => h y x hT hxy, fun x y hxy => (hstrict x y).2 (TransGen.single hxy)⟩
    · by_contra hn
      rw [not_or, not_not, not_not] at hn
      exact hirr y x hn.1 hn.2
    · exact (hstrict x z).2 (((hstrict x y).1 hxy).trans ((hstrict y z).1 hyz))

/-- Read with sequences of a single member, the definition of quasi-acyclicity on p. 8 forbids
`x R x`, and Lemma 1.7 fails: a preference relation is an extension of itself. -/
theorem lemma_1_7_printed_false :
    ∃ R P : Bool → Bool → Prop, IsOrderPair R P ∧
      (∃ B : Bool → Bool → Prop, CompleteRel B ∧ Quasitransitive B ∧
        OrderPairExtends B (StrictPart B) R P) ∧
      ∃ (L : ℕ) (x : ℕ → Bool), 1 ≤ L ∧ (∀ i, i + 1 < L → P (x i) (x (i + 1))) ∧
        R (x (L - 1)) (x 0) := by
  have hp := isPreference_true Bool
  exact ⟨fun _ _ => True, StrictPart fun _ _ => True, claim_1_3_strictPart_isOrderPair _,
    ⟨fun _ _ => True, hp.complete, hp.trans.quasitransitive, fun _ _ => id, fun _ _ => id⟩,
    1, fun _ => true, le_rfl, fun i hi => by lia, trivial⟩

/-- **Lemma 1.8** (Chambers-Echenique, p. 9): an order pair has an order pair extension `⟨≽, ≻⟩`
with `≽` complete iff it is asymmetric. -/
theorem lemma_1_8 (hRP : IsOrderPair R P) :
    (∃ B : X → X → Prop, CompleteRel B ∧ OrderPairExtends B (StrictPart B) R P) ↔
      AsymmetricPair R P := by
  constructor
  · rintro ⟨B, -, he⟩ x y hxy hyx
    exact (he.2 x y hxy).2 (he.1 y x hyx)
  · intro h
    refine ⟨fun x y => ¬ P y x, fun x y => ?_, fun x y hxy hyx => h y x hyx hxy,
      fun x y hxy => ⟨fun hyx => h x y hxy (hRP y x hyx), not_not.2 hxy⟩⟩
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    exact h y x hn.1 (hRP x y hn.2)

/-- An asymmetric order pair has no cycle of length two (nor one), p. 9. -/
theorem claim_1_3_asymmetric_no_short_cycle (hRP : IsOrderPair R P) (h : AsymmetricPair R P)
    {L : ℕ} (hL : L ≤ 2) (x : ℕ → X) : ¬ IsCycle R P L x := by
  rintro ⟨h1, hR, hP⟩
  obtain rfl | rfl : L = 1 ∨ L = 2 := by lia
  · exact h _ _ hP (hRP _ _ hP)
  · exact h _ _ hP (hR 0 (by lia))

/-- An asymmetric order pair may have cycles, p. 9: a cycle of length three. The pair is not even
quasi-acyclic. -/
theorem claim_1_3_asymmetric_with_cycle :
    ∃ R : Fin 3 → Fin 3 → Prop, IsOrderPair R R ∧ AsymmetricPair R R ∧
      ¬ QuasiAcyclicPair R R ∧ ∃ x, IsCycle R R 3 x := by
  refine ⟨fun a b => b = a + 1, fun _ _ => id, by unfold AsymmetricPair; decide, fun h => ?_,
    fun i => Fin.ofNat 3 i, by lia, fun i hi => ?_, by decide⟩
  · exact h 0 2 ((TransGen.single (b := 1) (by decide)).tail (by decide)) (by decide)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
    · decide
    · decide

/-- A quasi-acyclic order pair that is not acyclic: `a` strictly above `b`, both indifferent to a
third alternative. -/
theorem claim_1_3_quasiAcyclic_not_acyclic :
    ∃ R P : Fin 3 → Fin 3 → Prop, IsOrderPair R P ∧ QuasiAcyclicPair R P ∧ ¬ AcyclicPair R P := by
  have hc : CompleteRel fun a b : Fin 3 => ¬ (b = 0 ∧ a = 1) := by unfold CompleteRel; decide
  have hq : Quasitransitive fun a b : Fin 3 => ¬ (b = 0 ∧ a = 1) := by
    unfold Quasitransitive TransitiveRel StrictPart
    decide
  have hp := claim_1_3_strictPart_isOrderPair fun a b : Fin 3 => ¬ (b = 0 ∧ a = 1)
  refine ⟨_, _, hp, (lemma_1_7 hp).1 ⟨_, hc, hq, fun _ _ => id, fun _ _ => id⟩, fun h => ?_⟩
  exact h 1 0 ((ReflTransGen.single (b := 2) (by decide)).tail (by decide))
    (by unfold StrictPart; decide)

/-- An acyclic order pair that is neither complete nor transitive, and whose second relation is not
the strict part of the first. -/
theorem claim_1_3_acyclic_instance :
    ∃ R P : Fin 3 → Fin 3 → Prop, IsOrderPair R P ∧ AcyclicPair R P ∧ ¬ CompleteRel R ∧
      ¬ TransitiveRel R ∧ ∃ x y, StrictPart R x y ∧ ¬ P x y := by
  refine ⟨fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2), fun a b => a = 0 ∧ b = 1,
    fun _ _ => Or.inl, ?_, ?_, ?_, 1, 2, ?_, by decide⟩
  · refine AcyclicPair.of_extends (R' := fun a b : Fin 3 => a ≤ b)
      (P' := StrictPart fun a b : Fin 3 => a ≤ b)
      (TransitiveRel.acyclicPair fun _ _ _ => le_trans) ⟨by decide, ?_⟩
    unfold StrictPart
    decide
  · unfold CompleteRel
    decide
  · unfold TransitiveRel
    decide
  · unfold StrictPart
    decide

end CE.Foundations
