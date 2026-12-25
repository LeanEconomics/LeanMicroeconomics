/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CESocialChoice.PreferenceAggregation

/-!
# Unanimity rationalization

Chambers and Echenique, *Revealed Preference Theory*, §11.1, pp. 160-161: Theorem 11.2 (a complete
relation is unanimity rationalizable iff it is quasitransitive) and Theorem 11.3 (Dushnik and
Miller: two agents suffice iff, moreover, the indifference part is oriented by a partial order).

Theorem 11.2 needs a finite set of alternatives, as does McGarvey's theorem: on every infinite set
some quasitransitive complete relation is not unanimity rationalizable
(`theorem_11_2_infinite_false`, `theorem_11_2_iff_finite`). Theorem 11.3 holds on every set.

The relation used for the failure is the crown: `inl i` is strictly above `inr j` for `i ≠ j` and
everything else is a tie. With `m` pairs it cannot be produced by fewer than `m` agents
(`crownRel_card_le`), so there is no bound on the size of the group that Theorem 11.2 requires.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X : Type*}

/-! ### Theorem 11.2 -/

/-- The easy half of Theorem 11.2, on any set: a unanimity relation is quasitransitive. -/
theorem NUnanimityRationalizable.quasitransitive {n : ℕ} {R : X → X → Prop}
    (h : NUnanimityRationalizable n R) : Quasitransitive R := by
  obtain ⟨P, hP, h⟩ := h
  obtain rfl : R = UnanimityRule P := by
    funext x y
    exact propext (h x y)
  intro x y z hxy hyz
  obtain ⟨i, -⟩ := hxy.1
  have : Nonempty (Fin n) := ⟨i⟩
  rw [claim_11_1_unanimity_strict hP] at hxy hyz ⊢
  exact fun j => (hP j).trans.quasitransitive _ _ _ (hxy j) (hyz j)

/-- The step left out on p. 160. If `x` and `y` are unranked by `≻₀`, the transitive closure of
`≻₀ ∪ = ∪ {(x, y)}` is a partial order. Transitivity is immediate and antisymmetry needs the
argument; the book says the opposite. -/
theorem claim_11_2_closure {R : X → X → Prop} (hq : Quasitransitive R) {x y : X}
    (hyx : ¬ StrictPart R y x) :
    IsPartialOrderRel
      (Relation.TransGen fun a b => StrictPart R a b ∨ a = b ∨ (a = x ∧ b = y)) := by
  let W : X → X → Prop := fun a b => StrictPart R a b ∨ a = b
  have hW : ∀ {a b c}, W a b → W b c → W a c := by
    rintro a b c (h | rfl) (h' | rfl)
    · exact Or.inl (hq _ _ _ h h')
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr rfl
  have hWW : ∀ {a b}, W a b → W b a → a = b := by
    rintro a b (h | rfl) h'
    · exact h'.elim (fun h' => absurd h' (strictPart_asymm _ _ h)) Eq.symm
    · rfl
  have hWyx : W y x → x = y := fun h => h.elim (fun h => absurd h hyx) Eq.symm
  have key : ∀ {a b}, Relation.TransGen
      (fun a b => StrictPart R a b ∨ a = b ∨ (a = x ∧ b = y)) a b → W a b ∨ (W a x ∧ W y b) := by
    intro a b h
    have step : ∀ {a b}, (StrictPart R a b ∨ a = b ∨ (a = x ∧ b = y)) →
        W a b ∨ (W a x ∧ W y b) := by
      rintro a b (h | h | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
    induction h with
    | single h => exact step h
    | tail _ h ih =>
      rcases ih with h1 | ⟨h1, h2⟩ <;> rcases step h with h3 | ⟨h3, h4⟩
      · exact Or.inl (hW h1 h3)
      · exact Or.inr ⟨hW h1 h3, h4⟩
      · exact Or.inr ⟨h1, hW h2 h3⟩
      · exact Or.inr ⟨h1, h4⟩
  refine ⟨fun a => Relation.TransGen.single (Or.inr (Or.inl rfl)),
    claim_1_3_transGen_transitive _, fun a b hne h h' => hne ?_⟩
  rcases key h with h1 | ⟨h1, h2⟩ <;> rcases key h' with h3 | ⟨h3, h4⟩
  · exact hWW h1 h3
  · obtain rfl := hWyx (hW h4 (hW h1 h3))
    exact hWW h1 (hW h3 h4)
  · obtain rfl := hWyx (hW h2 (hW h3 h1))
    exact hWW (hW h1 h2) h3
  · obtain rfl := hWyx (hW h2 h3)
    exact hWW (hW h1 h2) (hW h3 h4)

/-- If `y ≻₀ x` fails, some linear order extends `≻₀` and ranks `x` at least as high as `y`. -/
theorem exists_linear_extension {R : X → X → Prop} (hq : Quasitransitive R) {x y : X}
    (hyx : ¬ StrictPart R y x) : ∃ L : X → X → Prop, IsStrictPreference L ∧
      (∀ a b, StrictPart R a b → StrictPart L a b) ∧ L x y := by
  obtain ⟨L, hL, he⟩ := theorem_1_4 (claim_11_2_closure hq hyx)
  refine ⟨L, hL, fun a b h => hL.strict_of_ne ?_ (he.1 a b (Relation.TransGen.single (Or.inl h))),
    he.1 x y (Relation.TransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  rintro rfl
  exact strictPart_irrefl _ h

/-- The construction in the proof of Theorem 11.2 for a set `T` of unranked pairs that contains all
unranked pairs of distinct alternatives and is nonempty when `X` is: two agents for each pair. -/
theorem nUnanimityRationalizable_of_pairs [Finite X] {R : X → X → Prop} (hR : CompleteRel R)
    (hq : Quasitransitive R) (T : X × X → Prop)
    (hT : ∀ p, T p → ¬ StrictPart R p.1 p.2 ∧ ¬ StrictPart R p.2 p.1)
    (hT' : ∀ x y, x ≠ y → ¬ StrictPart R x y → ¬ StrictPart R y x → T (x, y))
    (hne : Nonempty X → ∃ p, T p) :
    NUnanimityRationalizable (2 * Nat.card {p : X × X // T p}) R := by
  classical
  cases nonempty_fintype X
  choose L hL hLs hLp using fun p : {p : X × X // T p} =>
    exists_linear_extension hq (hT p.1 p.2).2
  choose L' hL' hLs' hLp' using fun p : {p : X × X // T p} =>
    exists_linear_extension hq (hT p.1 p.2).1
  let P : {p : X × X // T p} × Bool → X → X → Prop := fun q => if q.2 then L q.1 else L' q.1
  have hP : IsProfile P := by
    rintro ⟨q, _ | _⟩
    · exact hL' q
    · exact hL q
  have hPs : ∀ q a b, StrictPart R a b → StrictPart (P q) a b := by
    rintro ⟨q, _ | _⟩
    · exact hLs' q
    · exact hLs q
  have key := nUnanimityRationalizable_of_fintype (R := R) hP
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm, ← Nat.card_eq_fintype_card] at key
  refine key fun a b => ⟨fun h => ?_, fun ⟨q, hqab⟩ => ?_⟩
  · by_cases hs : StrictPart R a b
    · obtain ⟨p, hp⟩ := hne ⟨a⟩
      exact ⟨(⟨p, hp⟩, true), (hPs _ a b hs).1⟩
    · rcases eq_or_ne a b with rfl | hab
      · obtain ⟨p, hp⟩ := hne ⟨a⟩
        exact ⟨(⟨p, hp⟩, true), claim_1_1_complete_reflexive (hP _).complete a⟩
      · exact ⟨(⟨(a, b), hT' a b hab hs fun h' => h'.2 h⟩, true), hLp _⟩
  · by_contra h
    exact (hPs q b a (hR.strictPart_iff.2 h)).2 hqab

/-- **Theorem 11.2** with the size of the group of the book's proof, p. 160: two agents for every
ordered pair that `≻₀` leaves unranked, the pairs `(x, x)` included. -/
theorem theorem_11_2_size [Finite X] {R : X → X → Prop} (hR : CompleteRel R)
    (hq : Quasitransitive R) : NUnanimityRationalizable
      (2 * Nat.card {p : X × X // ¬ StrictPart R p.1 p.2 ∧ ¬ StrictPart R p.2 p.1}) R :=
  nUnanimityRationalizable_of_pairs hR hq _ (fun _ h => h) (fun _ _ _ h h' => ⟨h, h'⟩)
    fun ⟨x⟩ => ⟨(x, x), strictPart_irrefl x, strictPart_irrefl x⟩

/-- The pairs `(x, x)` may be left out of the count when some two distinct alternatives are
unranked. -/
theorem theorem_11_2_size_distinct [Finite X] {R : X → X → Prop} (hR : CompleteRel R)
    (hq : Quasitransitive R) (hne : ∃ x y, x ≠ y ∧ IndiffPart R x y) : NUnanimityRationalizable
      (2 * Nat.card {p : X × X // p.1 ≠ p.2 ∧ IndiffPart R p.1 p.2}) R := by
  refine nUnanimityRationalizable_of_pairs hR hq _
    (fun _ h => ⟨fun h' => h'.2 h.2.2, fun h' => h'.2 h.2.1⟩)
    (fun x y hxy h h' => ⟨hxy, hR.not_strictPart_iff.1 h', hR.not_strictPart_iff.1 h⟩) ?_
  obtain ⟨x, y, h⟩ := hne
  exact fun _ => ⟨(x, y), h⟩

/-- When `≻₀` ranks all distinct alternatives there is no unranked pair of distinct ones. The count
without the pairs `(x, x)` is then zero, and a group without agents does not rationalize `≽₀`. -/
theorem claim_11_2_size_distinct_false [Nonempty X] {R : X → X → Prop}
    (hR : IsStrictPreference R) :
    Nat.card {p : X × X // p.1 ≠ p.2 ∧ IndiffPart R p.1 p.2} = 0 ∧
      ¬ NUnanimityRationalizable 0 R := by
  constructor
  · have : IsEmpty {p : X × X // p.1 ≠ p.2 ∧ IndiffPart R p.1 p.2} :=
      ⟨fun p => hR.antisymm _ _ p.2.1 p.2.2.1 p.2.2.2⟩
    exact Nat.card_of_isEmpty
  · rintro ⟨P, -, h⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i, -⟩ := (h x x).1 (claim_1_1_complete_reflexive hR.complete x)
    exact i.elim0

/-- **Theorem 11.2** (Chambers-Echenique, p. 160): on a finite set a complete relation is unanimity
rationalizable iff it is quasitransitive. -/
theorem theorem_11_2 [Finite X] {R : X → X → Prop} (hR : CompleteRel R) :
    UnanimityRationalizable R ↔ Quasitransitive R :=
  ⟨fun ⟨_, h⟩ => h.quasitransitive, fun h => ⟨_, theorem_11_2_size hR h⟩⟩

/-! ### The number of agents -/

/-- One agent rationalizes exactly the linear orders. -/
theorem nUnanimityRationalizable_one_iff {R : X → X → Prop} :
    NUnanimityRationalizable 1 R ↔ IsStrictPreference R := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain rfl : R = P 0 := by
      funext x y
      refine propext ((h x y).trans ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨0, h⟩⟩)
      rwa [Subsingleton.elim i 0] at hi
    exact hP 0
  · exact fun h => ⟨fun _ => R, fun _ => h, fun x y => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- More agents can always be added, by repeating a preference: `n` agents are also an upper bound,
p. 160. -/
theorem NUnanimityRationalizable.mono {R : X → X → Prop} {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (h : NUnanimityRationalizable n R) : NUnanimityRationalizable m R := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨fun i => P ⟨min i.val (n - 1), by lia⟩, fun i => hP _, fun x y => (h x y).trans ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, i.isLt.trans_le hnm⟩, ?_⟩
    have e : min i.val (n - 1) = i.val := by lia
    simpa only [e] using hi
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩

/-! ### The crown -/

/-- The crown over `I`: `inl i` is strictly above `inr j` for `i ≠ j`, all else is a tie. -/
def crownRel {I : Type*} : I ⊕ I → I ⊕ I → Prop
  | Sum.inr j, Sum.inl i => i = j
  | Sum.inl _, Sum.inl _ => True
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inr _ => True

theorem crownRel_complete {I : Type*} : CompleteRel (crownRel (I := I)) := by
  rintro (i | i) (j | j)
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inl trivial

theorem crownRel_strict {I : Type*} {u v : I ⊕ I} (h : StrictPart crownRel u v) :
    ∃ i j, i ≠ j ∧ u = Sum.inl i ∧ v = Sum.inr j := by
  obtain ⟨-, h⟩ := h
  rcases u with i | i <;> rcases v with j | j
  · exact absurd trivial h
  · exact ⟨i, j, h, rfl, rfl⟩
  · exact absurd trivial h
  · exact absurd trivial h

theorem crownRel_quasitransitive {I : Type*} : Quasitransitive (crownRel (I := I)) := by
  intro u v w h h'
  obtain ⟨-, j, -, -, rfl⟩ := crownRel_strict h
  obtain ⟨i, -, -, h, -⟩ := crownRel_strict h'
  exact absurd h (by simp)

/-- In a unanimity rationalization of the crown no agent reverses two of the pairs `(i, i)`. -/
theorem crownRel_injection {I : Type*} {n : ℕ}
    (h : NUnanimityRationalizable n (crownRel (I := I))) :
    ∃ f : I → Fin n, Function.Injective f := by
  obtain ⟨P, hP, h⟩ := h
  have h1 : ∀ i : I, ∃ k, P k (Sum.inr i) (Sum.inl i) := fun i =>
    (h (Sum.inr i) (Sum.inl i)).1 (rfl : i = i)
  choose f hf using h1
  refine ⟨f, fun i j hij => ?_⟩
  by_contra hne
  have h2 : ∀ {a b : I}, a ≠ b → ¬ P (f i) (Sum.inr b) (Sum.inl a) := fun hab hp =>
    hab ((h (Sum.inr _) (Sum.inl _)).2 ⟨_, hp⟩)
  have h3 : P (f i) (Sum.inl j) (Sum.inr i) :=
    ((hP (f i)).complete _ _).resolve_right (h2 (Ne.symm hne))
  have h4 : P (f i) (Sum.inr j) (Sum.inl j) := hij ▸ hf j
  exact h2 hne ((hP (f i)).trans _ _ _ h4 ((hP (f i)).trans _ _ _ h3 (hf i)))

/-- The crown over `m` pairs needs at least `m` agents: the groups in Theorem 11.2 have to be
large, as remarked on p. 160. -/
theorem crownRel_card_le {m n : ℕ} (h : NUnanimityRationalizable n (crownRel (I := Fin m))) :
    m ≤ n := by
  obtain ⟨f, hf⟩ := crownRel_injection h
  simpa using Fintype.card_le_of_injective f hf

/-- **Theorem 11.2 fails on every infinite set** (p. 160, as printed): some complete
quasitransitive relation is not unanimity rationalizable. -/
theorem theorem_11_2_infinite_false (X : Type*) [Infinite X] :
    ∃ R : X → X → Prop, CompleteRel R ∧ Quasitransitive R ∧ ¬ UnanimityRationalizable R := by
  let e : ℕ ⊕ ℕ → X := fun a => Infinite.natEmbedding X (Encodable.encode a)
  have he : Function.Injective e :=
    (Infinite.natEmbedding X).injective.comp Encodable.encode_injective
  obtain ⟨R, hR, h, hs⟩ := exists_complete_extension (crownRel_complete (I := ℕ)) he
  refine ⟨R, hR, fun u v w huv hvw => ?_, ?_⟩
  · obtain ⟨a, b, rfl, rfl, hab⟩ := hs _ _ huv
    obtain ⟨b', c, hb, rfl, hbc⟩ := hs _ _ hvw
    obtain rfl := he hb
    have := crownRel_quasitransitive _ _ _ hab hbc
    exact ⟨(h _ _).2 this.1, fun h' => this.2 ((h _ _).1 h')⟩
  · rintro ⟨n, P, hP, hn⟩
    obtain ⟨f, hf⟩ := crownRel_injection (I := ℕ) (n := n)
      ⟨fun i a b => P i (e a) (e b), fun i => ⟨fun a b => (hP i).complete _ _,
        fun a b c => (hP i).trans _ _ _, fun a b hab => (hP i).antisymm _ _ (he.ne hab)⟩,
        fun a b => (h a b).symm.trans (hn _ _)⟩
    exact not_injective_infinite_finite f hf

/-- Theorem 11.2 holds for `X` iff `X` is finite. -/
theorem theorem_11_2_iff_finite (X : Type*) :
    (∀ R : X → X → Prop, CompleteRel R → (UnanimityRationalizable R ↔ Quasitransitive R)) ↔
      Finite X := by
  constructor
  · intro h
    by_contra hf
    have := not_finite_iff_infinite.1 hf
    obtain ⟨R, hR, hq, hn⟩ := theorem_11_2_infinite_false X
    exact hn ((h R hR).2 hq)
  · exact fun _ R hR => theorem_11_2 hR

/-! ### Theorem 11.3 -/

/-- The linear order built in the proof of Theorem 11.3, p. 161: `≻₀`, completed by `≽*` on the
pairs that `≽₀` leaves indifferent. -/
theorem theorem_11_3_order {R Q : X → X → Prop} (hR : CompleteRel R) (hq : Quasitransitive R)
    (hQ : IsPartialOrderRel Q) (h : ∀ x y, IndiffPart R x y ↔ Q x y ∨ Q y x) :
    IsStrictPreference fun x y => StrictPart R x y ∨ Q x y := by
  have hex : ∀ {x y}, StrictPart R x y → ¬ Q x y ∧ ¬ Q y x := fun {x y} hs => by
    have : ¬ IndiffPart R x y := fun hi => hs.2 hi.2
    rw [h] at this
    exact not_or.1 this
  have hc : ∀ x y, (StrictPart R x y ∨ Q x y) ∨ (StrictPart R y x ∨ Q y x) := by
    intro x y
    by_cases h1 : StrictPart R x y
    · exact Or.inl (Or.inl h1)
    by_cases h2 : StrictPart R y x
    · exact Or.inr (Or.inl h2)
    rcases (h x y).1 ⟨hR.not_strictPart_iff.1 h2, hR.not_strictPart_iff.1 h1⟩ with h3 | h3
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (Or.inr h3)
  refine ⟨hc, ?_, ?_⟩
  · rintro x y z (h1 | h1) (h2 | h2)
    · exact Or.inl (hq _ _ _ h1 h2)
    · refine (hc x z).resolve_right ?_
      rintro (h3 | h3)
      · exact (hex (hq _ _ _ h3 h1)).2 h2
      · exact (hex h1).2 (hQ.trans _ _ _ h2 h3)
    · refine (hc x z).resolve_right ?_
      rintro (h3 | h3)
      · exact (hex (hq _ _ _ h2 h3)).2 h1
      · exact (hex h2).2 (hQ.trans _ _ _ h3 h1)
    · exact Or.inr (hQ.trans _ _ _ h1 h2)
  · rintro x y hne (h1 | h1) (h2 | h2)
    · exact strictPart_asymm _ _ h1 h2
    · exact (hex h1).2 h2
    · exact (hex h2).2 h1
    · exact hQ.antisymm x y hne h1 h2

/-- **Theorem 11.3** (Dushnik and Miller; Chambers-Echenique, p. 161): a complete relation, on any
set, is unanimity rationalizable by two agents iff it is quasitransitive and there is a partial
order `≽*` with `x ∼₀ y` iff `x ≽* y` or `y ≽* x`. -/
theorem theorem_11_3 {R : X → X → Prop} (hR : CompleteRel R) :
    NUnanimityRationalizable 2 R ↔ Quasitransitive R ∧
      ∃ Q : X → X → Prop, IsPartialOrderRel Q ∧ ∀ x y, IndiffPart R x y ↔ Q x y ∨ Q y x := by
  constructor
  · intro h
    refine ⟨h.quasitransitive, ?_⟩
    obtain ⟨P, hP, h⟩ := h
    have h' : ∀ x y, R x y ↔ P 0 x y ∨ P 1 x y := fun x y =>
      (h x y).trans ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp_all, fun h =>
        h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩⟩
    refine ⟨fun x y => P 0 x y ∧ P 1 y x, ⟨fun x =>
      ⟨claim_1_1_complete_reflexive (hP 0).complete x,
        claim_1_1_complete_reflexive (hP 1).complete x⟩,
      fun x y z h h' => ⟨(hP 0).trans _ _ _ h.1 h'.1, (hP 1).trans _ _ _ h'.2 h.2⟩,
      fun x y hne h h' => (hP 0).antisymm x y hne h.1 h'.1⟩, fun x y => ?_⟩
    unfold IndiffPart
    rw [h', h']
    rcases eq_or_ne x y with rfl | hne
    · have h0 := claim_1_1_complete_reflexive (hP 0).complete x
      have h1 := claim_1_1_complete_reflexive (hP 1).complete x
      tauto
    · have h0 := (hP 0).antisymm x y hne
      have h1 := (hP 1).antisymm x y hne
      tauto
  · rintro ⟨hq, Q, hQ, h⟩
    have hQ' : IsPartialOrderRel fun x y => Q y x :=
      ⟨hQ.refl, fun x y z h h' => hQ.trans z y x h' h, fun x y hne h h' =>
        hQ.antisymm x y hne h' h⟩
    refine ⟨![fun x y => StrictPart R x y ∨ Q x y, fun x y => StrictPart R x y ∨ Q y x],
      fun i => ?_, fun x y => ?_⟩
    · fin_cases i
      · exact theorem_11_3_order hR hq hQ h
      · exact theorem_11_3_order hR hq hQ' fun x y => (h x y).trans or_comm
    · constructor
      · intro hxy
        by_cases hyx : R y x
        · rcases (h x y).1 ⟨hxy, hyx⟩ with h1 | h1
          · exact ⟨0, Or.inr h1⟩
          · exact ⟨1, Or.inr h1⟩
        · exact ⟨0, Or.inl ⟨hxy, hyx⟩⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact hi.elim (fun h => h.1) fun h1 => ((h x y).2 (Or.inl h1)).1
        · exact hi.elim (fun h => h.1) fun h1 => ((h x y).2 (Or.inr h1)).1

/-- The end of the proof of Theorem 11.3, p. 161: for two agents and distinct alternatives, `x ≻ y`
iff both strictly prefer `x`, and `x ∼ y` iff they disagree. -/
theorem claim_11_3_disagree {P : Fin 2 → X → X → Prop} (hP : IsProfile P) {x y : X}
    (hne : x ≠ y) :
    (StrictPart (UnanimityRule P) x y ↔ StrictPart (P 0) x y ∧ StrictPart (P 1) x y) ∧
      (IndiffPart (UnanimityRule P) x y ↔ (StrictPart (P 0) x y ∧ StrictPart (P 1) y x) ∨
        (StrictPart (P 0) y x ∧ StrictPart (P 1) x y)) := by
  have h0 := (hP 0).complete x y
  have h1 := (hP 1).complete x y
  have h2 := (hP 0).antisymm x y hne
  have h3 := (hP 1).antisymm x y hne
  have hex : ∀ a b, UnanimityRule P a b ↔ P 0 a b ∨ P 1 a b := fun a b =>
    ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp_all, fun h =>
      h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩⟩
  constructor
  · rw [claim_11_1_unanimity_strict hP]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h i => by fin_cases i <;> simp [h.1, h.2]⟩
  · simp only [IndiffPart, StrictPart, hex]
    tauto

/-- The crown over two pairs is rationalized by two agents, with the rankings
`l₀, r₁, l₁, r₀` and `l₁, r₀, l₀, r₁`: an instance of Theorem 11.3 with strict comparisons and
ties. -/
theorem crownRel_two_instance : NUnanimityRationalizable 2 (crownRel (I := Fin 2)) := by
  let s : Fin 2 → Fin 2 ⊕ Fin 2 → ℕ :=
    ![Sum.elim ![3, 1] ![0, 2], Sum.elim ![1, 3] ![2, 0]]
  have hs : ∀ i, Function.Injective (s i) := by decide
  refine ⟨fun i x y => s i y ≤ s i x, fun i => isStrictPreference_of_score (hs i), ?_⟩
  have key : ∀ i j : Fin 2, i = j ↔ ∃ k, s k (Sum.inl i) ≤ s k (Sum.inr j) := by decide
  have h1 : ∀ i j : Fin 2, ∃ k, s k (Sum.inl i) ≤ s k (Sum.inl j) := by decide
  have h2 : ∀ i j : Fin 2, ∃ k, s k (Sum.inr j) ≤ s k (Sum.inl i) := by decide
  have h3 : ∀ i j : Fin 2, ∃ k, s k (Sum.inr i) ≤ s k (Sum.inr j) := by decide
  rintro (i | i) (j | j)
  · exact ⟨fun _ => h1 j i, fun _ => trivial⟩
  · exact ⟨fun _ => h2 i j, fun _ => trivial⟩
  · exact key j i
  · exact ⟨fun _ => h3 j i, fun _ => trivial⟩

/-- Theorem 11.3 is a real restriction: the crown over three pairs is unanimity rationalizable, but
not by two agents. -/
theorem claim_11_3_restriction : UnanimityRationalizable (crownRel (I := Fin 3)) ∧
    ¬ NUnanimityRationalizable 2 (crownRel (I := Fin 3)) :=
  ⟨(theorem_11_2 crownRel_complete).2 crownRel_quasitransitive,
    fun h => absurd (crownRel_card_le h) (by norm_num)⟩

end CE.SocialChoice
