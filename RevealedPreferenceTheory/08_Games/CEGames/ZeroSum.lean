/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.TwoPlayerGrid

/-!
# Zero-sum rationalization

Chambers and Echenique, *Revealed Preference Theory*, §10.1.3 (p. 147). Two players, choice from all
game forms. Theorem 10.6 (SangMok Lee), whose proof the book omits: a choice function is strongly
Nash rationalizable by a zero-sum game iff it satisfies persistence under expansion, persistence
under contraction, and is interchangeable. The strategy sets may be infinite.

Proof of sufficiency: Theorem 10.1 gives a preference for each player. Order profiles that differ
in one coordinate by the preference of player 1, or by the reversed preference of player 2.
Existence of an equilibrium in every `2 × 2` form and interchangeability are exactly the
two conditions on squares of `twoPlayer_preference`, so one preference relation contains everything.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

variable {A : Fin 2 → Type*} {c : ChoiceFunction (∀ i, A i)}
  {V : (∀ i, A i) → (∀ i, A i) → Prop}

/-- The zero-sum game of `V` (p. 147): player 1 has the preference `V`, player 2 its dual. -/
def zeroSum (V : (∀ i, A i) → (∀ i, A i) → Prop) :
    Fin 2 → (∀ i, A i) → (∀ i, A i) → Prop := ![V, fun s t => V t s]

/-- `c` is **interchangeable** (p. 147): `{s} ∨ {s'} = ∏ {s_i, s_i'}` is contained in `c(S)` for all
`s, s' ∈ c(S)`. -/
def Interchangeable {ι : Type*} {A : ι → Type*} (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ s ∈ c.choice B, ∀ t ∈ c.choice B,
    Set.univ.pi (fun i => ({s i, t i} : Set (A i))) ⊆ c.choice B

theorem zeroSum_isPreference (hV : IsPreference V) (i : Fin 2) : IsPreference (zeroSum V i) := by
  fin_cases i
  · exact hV
  · exact ⟨fun s t => hV.complete t s, fun s t u h h' => hV.trans _ _ _ h' h⟩

/-- Equilibria of zero-sum games are interchangeable (pp. 147, 156). -/
theorem claim_10_1_zeroSum_interchangeable (hV : IsPreference V) {B : Set (∀ i, A i)}
    (hB : IsGameForm B) {s t : ∀ i, A i} (hs : IsNash (zeroSum V) B s)
    (ht : IsNash (zeroSum V) B t) {u : ∀ i, A i} (hu : ∀ i, u i = s i ∨ u i = t i) :
    IsNash (zeroSum V) B u := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ext' : ∀ {u v : ∀ i, A i}, u 0 = v 0 → u 1 = v 1 → u = v := fun h0 h1 => by
    funext i
    fin_cases i
    exacts [h0, h1]
  obtain ⟨S, -, rfl⟩ := hB
  -- the mixed profile `(s 0, t 1)` for any two equilibria
  have key : ∀ {s t : ∀ i, A i}, IsNash (zeroSum V) (Set.univ.pi S) s →
      IsNash (zeroSum V) (Set.univ.pi S) t →
      IsNash (zeroSum V) (Set.univ.pi S) (Function.update s 1 (t 1)) := by
    intro s t hs ht
    have ms := Set.mem_univ_pi.1 hs.1
    have mt := Set.mem_univ_pi.1 ht.1
    set p := Function.update s 1 (t 1) with hp
    set q := Function.update t 1 (s 1) with hq
    have p0 : p 0 = s 0 := by simp [hp]
    have p1 : p 1 = t 1 := by simp [hp]
    have q0 : q 0 = t 0 := by simp [hq]
    have q1 : q 1 = s 1 := by simp [hq]
    have mp : p ∈ Set.univ.pi S := Set.mem_univ_pi.2 (Fin.forall_fin_two.2
      ⟨p0 ▸ ms 0, p1 ▸ mt 1⟩)
    have mq : q ∈ Set.univ.pi S := Set.mem_univ_pi.2 (Fin.forall_fin_two.2
      ⟨q0 ▸ mt 0, q1 ▸ ms 1⟩)
    have dev0 : ∀ {u v : ∀ i, A i}, v 1 = u 1 → Deviates 0 u v := fun h j hj => by
      obtain rfl : j = 1 := by lia
      exact h
    have dev1 : ∀ {u v : ∀ i, A i}, v 0 = u 0 → Deviates 1 u v := fun h j hj => by
      obtain rfl : j = 0 := by lia
      exact h
    have h1 : V s q := hs.2 0 q mq (dev0 q1)
    have h2 : V p s := hs.2 1 p mp (dev1 p0)
    have h3 : V t p := ht.2 0 p mp (dev0 p1)
    have h4 : V q t := ht.2 1 q mq (dev1 q0)
    have hpt : V p t := hV.trans _ _ _ h2 (hV.trans _ _ _ h1 h4)
    have hsp : V s p := hV.trans _ _ _ h1 (hV.trans _ _ _ h4 h3)
    refine ⟨mp, fun i v hv hd => ?_⟩
    fin_cases i
    · have : v 1 = p 1 := hd 1 (by decide)
      exact hV.trans _ _ _ hpt (ht.2 0 v hv (dev0 (this.trans p1)))
    · have : v 0 = p 0 := hd 0 (by decide)
      exact hV.trans _ _ _ (hs.2 1 v hv (dev1 (this.trans p0))) hsp
  rcases hu 0 with h0 | h0 <;> rcases hu 1 with h1 | h1
  · rwa [ext' h0 h1]
  · have e : u = Function.update s 1 (t 1) := ext' (by simp [h0]) (by simp [h1])
    rw [e]
    exact key hs ht
  · have e : u = Function.update t 1 (s 1) := ext' (by simp [h0]) (by simp [h1])
    rw [e]
    exact key ht hs
  · rwa [ext' h0 h1]

/-- **Theorem 10.6** (SangMok Lee; Chambers-Echenique, p. 147): a choice function on all game forms
of two players is strongly Nash rationalizable by a zero-sum game iff it satisfies persistence
under expansion and under contraction and is interchangeable. -/
theorem theorem_10_6 (hc : ObservesAllForms c) :
    (∃ V, IsPreference V ∧ StronglyNash (zeroSum V) c) ↔
      PersistentExpansion c ∧ PersistentContraction c ∧ Interchangeable c := by
  constructor
  · rintro ⟨V, hV, h⟩
    refine ⟨claim_10_1_expansion_necessary hc h,
      claim_10_1_contraction_necessary (zeroSum_isPreference hV) h, fun B hB s hs t ht u hu => ?_⟩
    rw [h B hB] at hs ht ⊢
    exact claim_10_1_zeroSum_interchangeable hV ((hc B).1 hB) hs ht fun i => by
      simpa using Set.mem_univ_pi.1 hu i
  · rintro ⟨hE, hC, hI⟩
    obtain ⟨R, hR, h⟩ := (theorem_10_1 hc).2 ⟨hE, hC⟩
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    obtain ⟨V, hV, v0, v1⟩ := twoPlayer_preference (A := A) hne hall
      (U₀ := fun s t => R 0 t s) (U₁ := R 1)
      ⟨fun s t => (hR 0).complete t s, fun s t u h h' => (hR 0).trans _ _ _ h' h⟩ (hR 1)
      (fun a b d e hs x1 x2 x3 x4 => by
        have hB := (hc _).2 (hs.isGameForm hne hall)
        obtain ⟨na, nb, nd, ne⟩ := hs.isNash_iff hne hall hR
        obtain ⟨x, hx⟩ := c.choice_nonempty _ hB
        have hxB := c.choice_subset _ hB hx
        rw [h _ hB] at hx
        rcases hxB with rfl | rfl | rfl | rfl
        exacts [x3 (na.1 hx).2, x1 (nb.1 hx).1, x4 (nd.1 hx).2, x2 (ne.1 hx).1])
      (fun a b d e hs x1 x2 x3 x4 => by
        have hB := (hc _).2 (hs.isGameForm hne hall)
        obtain ⟨na, nb, nd, -⟩ := hs.isNash_iff hne hall hR
        have ha : a ∈ c.choice (corners a b d e) := by
          rw [h _ hB]
          exact na.2 ⟨x1, x4⟩
        have hd : d ∈ c.choice (corners a b d e) := by
          rw [h _ hB]
          exact nd.2 ⟨x3, x2⟩
        have hb := hI _ hB a ha d hd (a := b) (Set.mem_univ_pi.2 fun i => by
          rcases hall i with rfl | rfl
          · exact Or.inl (hs.ab 0 hne)
          · exact Or.inr (hs.bd 1 hne.symm).symm)
        rw [h _ hB] at hb
        exact nb.1 hb)
    refine ⟨V, hV, fun B hB => ?_⟩
    rw [h B hB]
    ext s
    refine and_congr_right fun _ => ⟨fun hn i t ht hd => ?_, fun hn i t ht hd => ?_⟩
    · have := hn i t ht hd
      rcases hall i with rfl | rfl
      · exact (v0 t s hd.symm this).1
      · exact (v1 s t hd this).1
    · have := hn i t ht hd
      by_contra hcon
      rcases hall i with rfl | rfl
      · exact (v0 s t hd (((hR 0).complete s t).resolve_left hcon)).2 hcon this
      · exact (v1 t s hd.symm (((hR 1).complete s t).resolve_left hcon)).2 hcon this

end CE.Games
