/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transitive orientations of graphs

The graph theorem behind Theorem 11.4 of Chambers and Echenique, *Revealed Preference Theory*,
pp. 161-162. The book proves the easy half and cites Ghouila-Houri (1962) and Gilmore and Hoffman
(1964) for the other half; a full proof is given here.

A graph has a transitive orientation iff every closed walk of odd length has a triangular chord,
that is, an edge joining two vertices at distance two along the walk
(`orientation_iff_oddCycles`). The vertex set is arbitrary, finite or not. It is enough to look at
closed walks that use no edge twice in the same direction (`orientation_iff_oddCycles_simple`),
which is the form of Gilmore and Hoffman.

The proof of sufficiency. An oriented edge forces another one when they share their first vertex or
share their second vertex and the two other ends are not adjacent. If a chain of forcings leads from
an oriented edge to its reverse, the chain unfolds to an odd closed walk without triangular chords.
Otherwise well-order the vertices, order the oriented edges lexicographically, and in each forcing
class or its reverse choose the one that contains the smallest edge of the two. The choice is
transitive: a cyclic triangle of chosen edges can be moved, by Golumbic's triangle lemma, to one
that contains the smallest edge of its three classes, and there it contradicts itself.
-/

namespace CE.SocialChoice

variable {X : Type*} {G : SimpleGraph X}

/-- `F` is a transitive orientation of the graph `G`: it orients every edge in exactly one
direction, orients nothing else, and is transitive. -/
structure IsTransitiveOrientation (G : SimpleGraph X) (F : X → X → Prop) : Prop where
  adj_iff : ∀ x y, G.Adj x y ↔ F x y ∨ F y x
  asymm : ∀ x y, F x y → ¬ F y x
  trans : ∀ x y z, F x y → F y z → F x z

/-- `x` is a closed walk of length `k` in `G`; indices are taken modulo `k` and vertices may be
repeated. -/
def IsClosedWalk (G : SimpleGraph X) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∀ i, G.Adj (x i) (x (i + 1))

/-- The closed walk `x` has a triangular chord: an edge joining `x i` and `x (i + 2)`. -/
def HasTriangularChord (G : SimpleGraph X) (k : ℕ) (x : ZMod k → X) : Prop :=
  ∃ i, G.Adj (x i) (x (i + 2))

/-- The closed walk `x` uses no edge twice in the same direction. -/
def EdgeSimple (k : ℕ) (x : ZMod k → X) : Prop :=
  ∀ i j, x i = x j → x (i + 1) = x (j + 1) → i = j

/-! ### Necessity -/

/-- A property that alternates along the integers cannot have an odd period. -/
theorem orientation_no_odd_alternation {f : ℕ → Prop} {k : ℕ} (hk : Odd k)
    (h : ∀ n, f (n + 1) ↔ ¬ f n) (hp : f k ↔ f 0) : False := by
  have h2 : ∀ m, f (2 * m) ↔ f 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h, h, not_not, ih]
  obtain ⟨m, rfl⟩ := hk
  rw [h, h2] at hp
  tauto

/-- In a graph with a transitive orientation every odd closed walk has a triangular chord. -/
theorem IsTransitiveOrientation.hasTriangularChord {F : X → X → Prop}
    (hF : IsTransitiveOrientation G F) {k : ℕ} (hk : Odd k) {x : ZMod k → X}
    (hx : IsClosedWalk G k x) : HasTriangularChord G k x := by
  by_contra hc
  have hc' : ∀ i, ¬ G.Adj (x i) (x (i + 2)) := fun i hi => hc ⟨i, hi⟩
  refine orientation_no_odd_alternation
    (f := fun n => F (x (n : ZMod k)) (x ((n : ZMod k) + 1))) hk (fun n => ?_) (by simp)
  have h1 := (hF.adj_iff _ _).1 (hx (n : ZMod k))
  have h2 := (hF.adj_iff _ _).1 (hx ((n : ZMod k) + 1))
  have h3 := hc' (n : ZMod k)
  rw [hF.adj_iff] at h3
  have e : (n : ZMod k) + 1 + 1 = n + 2 := by ring
  rw [e] at h2
  push_cast
  rw [e]
  constructor
  · exact fun h h' => h3 (Or.inl (hF.trans _ _ _ h' h))
  · intro h
    refine h2.resolve_right fun h' => h3 (Or.inr (hF.trans _ _ _ h' (h1.resolve_left h)))

/-! ### Forcing -/

/-- The oriented edge `p` forces the oriented edge `q`: they share the first or the second vertex
and the other two ends are not adjacent (possibly equal). -/
def Forces (G : SimpleGraph X) (p q : X × X) : Prop :=
  G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧
    ((p.1 = q.1 ∧ ¬ G.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ ¬ G.Adj p.1 q.1))

/-- `q` lies in the forcing class of `p`. -/
def SameClass (G : SimpleGraph X) : X × X → X × X → Prop := Relation.ReflTransGen (Forces G)

theorem Forces.symm {p q : X × X} (h : Forces G p q) : Forces G q p :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩)
    fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩

theorem Forces.swap {p q : X × X} (h : Forces G p q) : Forces G p.swap q.swap :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem SameClass.symm {p q : X × X} (h : SameClass G p q) : SameClass G q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih

theorem SameClass.swap {p q : X × X} (h : SameClass G p q) : SameClass G p.swap q.swap :=
  Relation.ReflTransGen.lift Prod.swap (fun _ _ => Forces.swap) _ _ h

theorem SameClass.trans {p q r : X × X} (h : SameClass G p q) (h' : SameClass G q r) :
    SameClass G p r := Relation.ReflTransGen.trans h h'

theorem SameClass.adj {p q : X × X} (h : SameClass G p q) (hp : G.Adj p.1 p.2) :
    G.Adj q.1 q.2 := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h⟩
  · exact hp
  · exact h.2.1

/-! ### Closed walks from integer-indexed ones -/

/-- An integer-indexed walk without triangular chords that returns to its first two vertices after
`d` steps is a closed walk of length `d` without triangular chords. -/
theorem closedWalk_of_seq {y : ℕ → X} {d : ℕ} (hd : 0 < d) (h0 : y d = y 0)
    (h1 : y (d + 1) = y 1) (hadj : ∀ i, G.Adj (y i) (y (i + 1)))
    (hc : ∀ i, ¬ G.Adj (y i) (y (i + 2))) :
    IsClosedWalk G d (fun i => y i.val) ∧ ¬ HasTriangularChord G d (fun i => y i.val) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hmod : ∀ n, n ≤ d + 1 → y (n % d) = y n := by
    intro n hn
    rcases lt_trichotomy n d with h | rfl | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_self, h0]
    · obtain rfl : n = d + 1 := by lia
      rw [h1, Nat.add_mod_left]
      rcases Nat.lt_or_ge 1 d with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain rfl : d = 1 := by lia
        rw [Nat.mod_self, h0]
  have hval : ∀ (i : ZMod d) (c : ℕ), c ≤ 2 → y (i + (c : ZMod d)).val = y (i.val + c) := by
    intro i c hc
    have hi := i.val_lt
    have e : i + (c : ZMod d) = ((i.val + c : ℕ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast, hmod _ (by lia)]
  constructor
  · intro i
    have := hval i 1 (by norm_num)
    rw [Nat.cast_one] at this
    simp only [this]
    exact hadj _
  · rintro ⟨i, hi⟩
    have := hval i 2 le_rfl
    rw [Nat.cast_ofNat] at this
    simp only [this] at hi
    exact hc _ hi

/-- One step along a walk without triangular chords, seen on its oriented edges. -/
def WalkStep (G : SimpleGraph X) (p q : X × X) : Prop :=
  G.Adj p.1 p.2 ∧ q.1 = p.2 ∧ G.Adj q.1 q.2 ∧ ¬ G.Adj p.1 q.2

/-- A forcing is a pair of steps along a walk without triangular chords. -/
theorem Forces.walkStep {p q : X × X} (h : Forces G p q) :
    ∃ r, WalkStep G p r ∧ WalkStep G r q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨h1, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩ := h
  · exact ⟨(b, a), ⟨h1, rfl, h1.symm, G.irrefl⟩, h1.symm, rfl, h2, h3⟩
  · exact ⟨(b, c), ⟨h1, rfl, h2.symm, h3⟩, h2.symm, rfl, h2, G.irrefl⟩

/-- A chain of forcings unfolds to a walk of even length without triangular chords. -/
theorem SameClass.exists_seq {p q : X × X} (h : SameClass G p q) :
    ∃ (m : ℕ) (s : ℕ → X × X), s 0 = p ∧ s (2 * m) = q ∧
      ∀ i, i < 2 * m → WalkStep G (s i) (s (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => q, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | @head a c hac _ ih =>
    obtain ⟨m, s, h0, hm, hs⟩ := ih
    obtain ⟨r, h1, h2⟩ := hac.walkStep
    refine ⟨m + 1, fun i => match i with
      | 0 => a
      | 1 => r
      | (i + 2) => s i, rfl, hm, ?_⟩
    rintro (_ | _ | i) hi
    · exact h1
    · simpa [h0] using h2
    · exact hs i (by lia)

/-- If an oriented edge is linked by forcings to its reverse, there is an odd closed walk without
triangular chords. -/
theorem exists_oddCycle_of_sameClass_swap {a b : X} (hab : G.Adj a b)
    (h : SameClass G (a, b) (b, a)) :
    ∃ (k : ℕ) (x : ZMod k → X), Odd k ∧ IsClosedWalk G k x ∧ ¬ HasTriangularChord G k x := by
  obtain ⟨m, s, h0, hm, hs⟩ := h.exists_seq
  have hd : 0 < 2 * m + 1 := by lia
  have hstep : ∀ n, WalkStep G (s (n % (2 * m + 1))) (s ((n + 1) % (2 * m + 1))) := by
    intro n
    have hr := Nat.mod_lt n hd
    rw [Nat.add_mod n 1, Nat.add_mod_mod]
    rcases Nat.lt_or_ge (n % (2 * m + 1)) (2 * m) with h' | h'
    · rw [Nat.mod_eq_of_lt (a := n % (2 * m + 1) + 1) (by lia)]
      exact hs _ h'
    · have e : n % (2 * m + 1) = 2 * m := by lia
      rw [e, Nat.mod_self, h0, hm]
      exact ⟨hab.symm, rfl, hab, G.irrefl⟩
  refine ⟨2 * m + 1, _, ⟨m, rfl⟩, closedWalk_of_seq (y := fun n => (s (n % (2 * m + 1))).1) hd
    (by simp) (by simp) (fun i => ?_) fun i => ?_⟩
  · have h1 := hstep i
    simp only [h1.2.1]
    exact h1.1
  · have h1 := hstep i
    have h2 := hstep (i + 1)
    have e := h2.2.1
    rw [show i + 1 + 1 = i + 2 by ring] at e
    simp only [e]
    exact h1.2.2.2

/-! ### Sufficiency -/

/-- **Triangle lemma** (Golumbic). Let `a` be adjacent to `b` and `c`, and let the class of `(b, c)`
contain neither `(b, a)` nor `(a, c)`. Then every edge `q` of that class forms a triangle with `a`,
whose two other sides lie in the classes of `(a, b)` and `(c, a)`. -/
theorem triangle_lemma {a b c : X} (hab : G.Adj a b) (hca : G.Adj c a)
    (h1 : ¬ SameClass G (b, c) (b, a)) (h2 : ¬ SameClass G (b, c) (a, c)) {q : X × X}
    (hq : SameClass G (b, c) q) :
    SameClass G (a, b) (a, q.1) ∧ SameClass G (c, a) (q.2, a) := by
  induction hq with
  | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail q r hq hqr ih =>
    obtain ⟨u, v⟩ := q
    obtain ⟨w, z⟩ := r
    have hr : SameClass G (b, c) (w, z) := Relation.ReflTransGen.tail hq hqr
    have hau : G.Adj a u := ih.1.adj hab
    have hva : G.Adj v a := ih.2.adj hca
    obtain ⟨huv, hwz, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩ := hqr
    · refine ⟨ih.1, ?_⟩
      have haz : G.Adj z a := by
        by_contra hza
        have h3 : Forces G (u, z) (u, a) := ⟨hwz, hau.symm, Or.inl ⟨rfl, hza⟩⟩
        exact h1 ((Relation.ReflTransGen.tail hr h3).trans ih.1.symm.swap)
      exact Relation.ReflTransGen.tail ih.2 ⟨hva, haz, Or.inr ⟨rfl, hn⟩⟩
    · refine ⟨?_, ih.2⟩
      have haw : G.Adj a w := by
        by_contra hwa
        have h3 : Forces G (w, v) (a, v) :=
          ⟨hwz, hva.symm, Or.inr ⟨rfl, fun h => hwa h.symm⟩⟩
        exact h2 ((Relation.ReflTransGen.tail hr h3).trans ih.2.symm.swap)
      exact Relation.ReflTransGen.tail ih.1 ⟨hau, haw, Or.inl ⟨rfl, hn⟩⟩

/-- The chosen edges: `p` is chosen when the lexicographically smallest edge of its class and of the
reversed class lies in its class. -/
def Chosen (G : SimpleGraph X) [LinearOrder X] (p : X × X) : Prop :=
  G.Adj p.1 p.2 ∧ ∃ m, SameClass G p m ∧
    ∀ q, SameClass G p q ∨ SameClass G p q.swap → toLex m ≤ toLex q

theorem Chosen.of_sameClass [LinearOrder X] {p q : X × X} (h : Chosen G p)
    (hpq : SameClass G p q) : Chosen G q := by
  obtain ⟨hp, m, hm, hmin⟩ := h
  exact ⟨hpq.adj hp, m, hpq.symm.trans hm, fun r hr =>
    hmin r (hr.imp hpq.trans hpq.trans)⟩

theorem chosen_or_swap [LinearOrder X] [WellFoundedLT X] {p : X × X} (hp : G.Adj p.1 p.2) :
    Chosen G p ∨ Chosen G p.swap := by
  obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := X ×ₗ X))
    {q | SameClass G p (ofLex q) ∨ SameClass G p (ofLex q).swap}
    ⟨toLex p, Or.inl Relation.ReflTransGen.refl⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨hp, ofLex m, hm, fun q hq => not_lt.1 (hmin (toLex q) hq)⟩
  · refine Or.inr ⟨hp.symm, ofLex m, by simpa using hm.swap, fun q hq =>
      not_lt.1 (hmin (toLex q) ?_)⟩
    exact hq.symm.imp (fun h => by simpa using h.swap) fun h => by simpa using h.swap

theorem Chosen.not_swap [LinearOrder X]
    (hG : ∀ a b, G.Adj a b → ¬ SameClass G (a, b) (b, a)) {p : X × X} (h : Chosen G p) :
    ¬ Chosen G p.swap := by
  rintro ⟨-, m', hm', hmin'⟩
  obtain ⟨hp, m, hm, hmin⟩ := h
  have h1 := hmin m' (Or.inr (by simpa using hm'.swap))
  have h2 := hmin' m (Or.inr hm.swap)
  obtain rfl : m = m' := toLex.injective (le_antisymm h1 h2)
  exact hG p.1 p.2 hp (hm.trans hm'.symm)

/-- No cyclic triangle of chosen edges contains the smallest edge of its three classes. -/
theorem no_cyclic_triangle_min [LinearOrder X]
    (hG : ∀ a b, G.Adj a b → ¬ SameClass G (a, b) (b, a)) {a b c : X}
    (hab : Chosen G (a, b)) (hbc : Chosen G (b, c)) (hca : Chosen G (c, a)) {m : X × X}
    (hm : SameClass G (b, c) m)
    (h1 : ∀ q, SameClass G (a, b) q ∨ SameClass G (a, b) q.swap → toLex m ≤ toLex q)
    (h2 : ∀ q, SameClass G (b, c) q ∨ SameClass G (b, c) q.swap → toLex m ≤ toLex q)
    (h3 : ∀ q, SameClass G (c, a) q ∨ SameClass G (c, a) q.swap → toLex m ≤ toLex q) :
    False := by
  have key : ∀ {a b c : X}, Chosen G (a, b) → Chosen G (b, c) → Chosen G (c, a) →
      ∀ {q : X × X}, SameClass G (b, c) q →
        SameClass G (a, b) (a, q.1) ∧ SameClass G (c, a) (q.2, a) :=
    fun hab hbc hca _ hq => triangle_lemma hab.1 hca.1
      (fun h => hab.not_swap hG (hbc.of_sameClass h))
      (fun h => hca.not_swap hG (hbc.of_sameClass h)) hq
  obtain ⟨u, v⟩ := m
  obtain ⟨hau, hva⟩ := key hab hbc hca hm
  have cau := hab.of_sameClass hau
  have cva := hca.of_sameClass hva
  have cuv := hbc.of_sameClass hm
  simp only at hau hva cau cva
  have huv : u ≤ v := by
    have := h2 (v, u) (Or.inr hm)
    rcases (Prod.Lex.toLex_le_toLex).1 this with h | h
    · exact h.le
    · exact h.1.le
  have hva' : v ≤ a := by
    have := h1 (u, a) (Or.inr hau)
    rcases (Prod.Lex.toLex_le_toLex).1 this with h | h
    · exact absurd h (lt_irrefl _)
    · exact h.2
  obtain ⟨-, ⟨p, q⟩, hpq, hmin⟩ := cau
  have h4 := h1 (p, q) (Or.inl (hau.trans hpq))
  have h5 := hmin (u, a) (Or.inr Relation.ReflTransGen.refl)
  obtain rfl : p = u := by
    refine le_antisymm ?_ ?_
    · rcases (Prod.Lex.toLex_le_toLex).1 h5 with h | h
      · exact h.le
      · exact h.1.le
    · rcases (Prod.Lex.toLex_le_toLex).1 h4 with h | h
      · exact h.le
      · exact h.1.le
  have h6 := (key cva (hab.of_sameClass hau) cuv hpq).1
  exact cuv.not_swap hG (cva.of_sameClass h6)

/-- If no oriented edge is linked by forcings to its reverse, the graph has a transitive
orientation. -/
theorem exists_orientation_of_forcing (hG : ∀ a b, G.Adj a b → ¬ SameClass G (a, b) (b, a)) :
    ∃ F, IsTransitiveOrientation G F := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT (α := X)
  refine ⟨fun x y => Chosen G (x, y), fun x y => ⟨fun h => chosen_or_swap (p := (x, y)) h, ?_⟩,
    fun x y h => h.not_swap hG, fun a b c hab hbc => ?_⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm
  · by_contra hac
    have hadj : G.Adj a c := by
      by_contra hn
      exact hab.not_swap hG
        (hbc.of_sameClass (Relation.ReflTransGen.single
          ⟨hbc.1, hab.1.symm, Or.inl ⟨rfl, fun h => hn h.symm⟩⟩))
    have hca : Chosen G (c, a) := (chosen_or_swap (p := (a, c)) hadj).resolve_left hac
    obtain ⟨-, m1, hm1, hmin1⟩ := id hab
    obtain ⟨-, m2, hm2, hmin2⟩ := id hbc
    obtain ⟨-, m3, hm3, hmin3⟩ := id hca
    rcases le_total (toLex m1) (toLex m2) with h12 | h12
    · rcases le_total (toLex m1) (toLex m3) with h13 | h13
      · exact no_cyclic_triangle_min hG hca hab hbc hm1 (fun q hq => h13.trans (hmin3 q hq))
          hmin1 fun q hq => h12.trans (hmin2 q hq)
      · exact no_cyclic_triangle_min hG hbc hca hab hm3
          (fun q hq => (h13.trans h12).trans (hmin2 q hq)) hmin3
          fun q hq => h13.trans (hmin1 q hq)
    · rcases le_total (toLex m2) (toLex m3) with h23 | h23
      · exact no_cyclic_triangle_min hG hab hbc hca hm2 (fun q hq => h12.trans (hmin1 q hq))
          hmin2 fun q hq => h23.trans (hmin3 q hq)
      · exact no_cyclic_triangle_min hG hbc hca hab hm3 (fun q hq => h23.trans (hmin2 q hq))
          hmin3 fun q hq => (h23.trans h12).trans (hmin1 q hq)

/-- **Transitive orientation theorem** (Ghouila-Houri 1962; Gilmore and Hoffman 1964). A graph, on
any set of vertices, has a transitive orientation iff every closed walk of odd length has a
triangular chord. -/
theorem orientation_iff_oddCycles :
    (∃ F, IsTransitiveOrientation G F) ↔
      ∀ (k : ℕ) (x : ZMod k → X), Odd k → IsClosedWalk G k x → HasTriangularChord G k x := by
  refine ⟨fun ⟨F, hF⟩ k x hk hx => hF.hasTriangularChord hk hx, fun h => ?_⟩
  refine exists_orientation_of_forcing fun a b hab hs => ?_
  obtain ⟨k, x, hk, hx, hc⟩ := exists_oddCycle_of_sameClass_swap hab hs
  exact hc (h k x hk hx)

/-! ### Closed walks without repeated edges -/

/-- A shortest odd closed walk without triangular chords uses no edge twice in the same
direction. -/
theorem exists_edgeSimple_of_oddCycle {k : ℕ} {x : ZMod k → X} (hk : Odd k)
    (hx : IsClosedWalk G k x) (hc : ¬ HasTriangularChord G k x) :
    ∃ (k' : ℕ) (x' : ZMod k' → X), Odd k' ∧ IsClosedWalk G k' x' ∧
      ¬ HasTriangularChord G k' x' ∧ EdgeSimple k' x' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hs : EdgeSimple k x
    · exact ⟨k, x, hk, hx, hc, hs⟩
    unfold EdgeSimple at hs
    push Not at hs
    obtain ⟨i, j, h0, h1, hij⟩ := hs
    have hkpos : 0 < k := hk.pos
    have : NeZero k := ⟨hkpos.ne'⟩
    have hadj : ∀ n : ℕ, G.Adj (x (i + (n : ZMod k))) (x (i + ((n + 1 : ℕ) : ZMod k))) := by
      intro n
      have := hx (i + n)
      rwa [add_assoc, ← Nat.cast_succ] at this
    have hch : ∀ n : ℕ, ¬ G.Adj (x (i + (n : ZMod k))) (x (i + ((n + 2 : ℕ) : ZMod k))) := by
      intro n h
      refine hc ⟨i + n, ?_⟩
      rw [add_assoc]
      push_cast at h
      exact h
    set d := (j - i).val with hd
    have hdk : d < k := ZMod.val_lt _
    have hdc : (d : ZMod k) = j - i := ZMod.natCast_zmod_val _
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, Nat.cast_zero] at hdc
        exact absurd (sub_eq_zero.1 hdc.symm).symm hij
      · exact h
    have hyd : x (i + (d : ZMod k)) = x i := by rw [hdc, add_sub_cancel, h0]
    have hyd1 : x (i + ((d + 1 : ℕ) : ZMod k)) = x (i + 1) := by
      rw [Nat.cast_succ, hdc, ← add_assoc, add_sub_cancel, h1]
    rcases Nat.even_or_odd d with he | ho
    · have hodd : Odd (k - d) := Nat.Odd.sub_even hdk.le hk he
      have hkd : d + (k - d) = k := by lia
      obtain ⟨hw, hw'⟩ := closedWalk_of_seq (G := G)
        (y := fun n : ℕ => x (i + ((d + n : ℕ) : ZMod k))) (d := k - d) (by lia)
        (by simp only [hkd, hyd, ZMod.natCast_self, add_zero])
        (by
          simp only [hyd1, ← add_assoc, hkd]
          rw [Nat.cast_succ, ZMod.natCast_self, zero_add])
        (fun n => hadj (d + n)) fun n => hch (d + n)
      exact ih (k - d) (by lia) hodd hw hw'
    · obtain ⟨hw, hw'⟩ := closedWalk_of_seq (G := G)
        (y := fun n : ℕ => x (i + (n : ZMod k))) (d := d) hdpos
        (by simpa using hyd) (by simpa using hyd1) hadj hch
      exact ih d hdk ho hw hw'

/-- The orientation theorem in the form of Gilmore and Hoffman: only closed walks that use no edge
twice in the same direction need to be inspected. -/
theorem orientation_iff_oddCycles_simple :
    (∃ F, IsTransitiveOrientation G F) ↔
      ∀ (k : ℕ) (x : ZMod k → X), Odd k → IsClosedWalk G k x → EdgeSimple k x →
        HasTriangularChord G k x := by
  rw [orientation_iff_oddCycles]
  refine ⟨fun h k x hk hx _ => h k x hk hx, fun h k x hk hx => ?_⟩
  by_contra hc
  obtain ⟨k', x', hk', hx', hc', hs⟩ := exists_edgeSimple_of_oddCycle hk hx hc
  exact hc' (h k' x' hk' hx' hs)

/-- In a finite graph a closed walk without repeated edges has at most `|X|²` steps, so the
condition of `orientation_iff_oddCycles_simple` is a finite check. -/
theorem edgeSimple_card_le [Finite X] {k : ℕ} [NeZero k] {x : ZMod k → X}
    (h : EdgeSimple k x) : k ≤ Nat.card X * Nat.card X := by
  have hinj : Function.Injective fun i => (x i, x (i + 1)) := fun i j hij =>
    h i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod, Nat.card_zmod] at this

/-- Every order is a transitive orientation of its comparability graph; here the order of `Fin 3`
orients the triangle. -/
theorem orientation_triangle_instance :
    IsTransitiveOrientation (⊤ : SimpleGraph (Fin 3)) (fun x y => x < y) :=
  ⟨fun _ _ => by rw [SimpleGraph.top_adj]; exact lt_or_lt_iff_ne.symm, fun _ _ => lt_asymm,
    fun _ _ _ => lt_trans⟩

/-- The pentagon has no transitive orientation: running once around it is an odd closed walk without
triangular chords. -/
theorem orientation_pentagon_instance {C : SimpleGraph (ZMod 5)}
    (hC : ∀ x y, C.Adj x y ↔ y = x + 1 ∨ x = y + 1) : ¬ ∃ F, IsTransitiveOrientation C F := by
  rw [orientation_iff_oddCycles]
  intro h
  obtain ⟨i, hi⟩ := h 5 id (by decide) fun i => (hC _ _).2 (Or.inl rfl)
  rw [hC] at hi
  revert i
  decide

end CE.SocialChoice
