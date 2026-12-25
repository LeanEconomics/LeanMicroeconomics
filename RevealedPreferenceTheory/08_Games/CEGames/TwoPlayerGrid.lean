/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.GridCycles
import CEGames.NashRationalization

/-!
# Two players: squares of profiles and a common preference

Tool for Theorems 10.4 and 10.6 of Chambers and Echenique, *Revealed Preference Theory*
(pp. 146-147). With two players `i₀ ≠ i₁` the profiles form a grid. `twoPlayer_preference` restates
`grid_exists_preference` for profiles: comparisons `U₀` along deviations of `i₀` and `U₁` along
deviations of `i₁` are contained in one preference relation when they satisfy two conditions on
squares `a, b, d, e` of profiles.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

variable {ι : Type*} {A : ι → Type*} {i₀ i₁ : ι}

theorem exists_two_players (h : Nat.card ι = 2) :
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ ∀ i, i = i₀ ∨ i = i₁ := by
  obtain ⟨x, y, hne, hu⟩ := Nat.card_eq_two_iff.1 h
  exact ⟨x, y, hne, fun i => by simpa using hu.symm.subset (Set.mem_univ i)⟩

/-- A profile that arises from `s` by a deviation of `i` and also by one of `j ≠ i` is `s`. -/
theorem Deviates.eq_of_ne {i j : ι} (hij : i ≠ j) {s t : ∀ i, A i} (h : Deviates i s t)
    (h' : Deviates j s t) : t = s := h.eq (h' i hij)

/-- The four corners `a, b, d, e` of a square of profiles, in cyclic order. -/
structure IsSquare (i₀ i₁ : ι) (a b d e : ∀ i, A i) : Prop where
  ab : Deviates i₁ a b
  bd : Deviates i₀ b d
  de : Deviates i₁ d e
  ea : Deviates i₀ e a

/-- The set of corners. -/
def corners (a b d e : ∀ i, A i) : Set (∀ i, A i) := {a, b, d, e}

/-- The corners of a square form a game form. -/
theorem IsSquare.isGameForm (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {a b d e : ∀ i, A i} (h : IsSquare i₀ i₁ a b d e) : IsGameForm (corners a b d e) := by
  refine ⟨fun i => {a i, d i}, fun i => ⟨a i, by simp⟩, ?_⟩
  have ext' : ∀ {u v : ∀ i, A i}, u i₀ = v i₀ → u i₁ = v i₁ → u = v := fun h0 h1 => by
    funext i
    rcases hall i with rfl | rfl
    exacts [h0, h1]
  have b0 := h.ab i₀ hne
  have b1 := h.bd i₁ hne.symm
  have e0 := h.de i₀ hne
  have e1 := h.ea i₁ hne.symm
  ext u
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ_pi]
  constructor
  · rintro (rfl | rfl | rfl | rfl) i
    · exact Or.inl rfl
    · rcases hall i with rfl | rfl
      exacts [Or.inl b0, Or.inr b1.symm]
    · exact Or.inr rfl
    · rcases hall i with rfl | rfl
      exacts [Or.inr e0, Or.inl e1.symm]
  · intro hu
    rcases hu i₀ with h0 | h0 <;> rcases hu i₁ with h1 | h1
    · exact Or.inl (ext' h0 h1)
    · exact Or.inr (Or.inl (ext' (h0.trans b0.symm) (h1.trans b1)))
    · exact Or.inr (Or.inr (Or.inr (ext' (h0.trans e0.symm) (h1.trans e1))))
    · exact Or.inr (Or.inr (Or.inl (ext' h0 h1)))

/-- Nash equilibria among the corners of a square: only the two neighbours matter. -/
theorem IsSquare.isNash_iff (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {R : ι → (∀ i, A i) → (∀ i, A i) → Prop} (hR : ∀ i, IsPreference (R i))
    {a b d e : ∀ i, A i} (h : IsSquare i₀ i₁ a b d e) :
    (IsNash R (corners a b d e) a ↔ R i₁ a b ∧ R i₀ a e) ∧
      (IsNash R (corners a b d e) b ↔ R i₁ b a ∧ R i₀ b d) ∧
      (IsNash R (corners a b d e) d ↔ R i₁ d e ∧ R i₀ d b) ∧
      (IsNash R (corners a b d e) e ↔ R i₁ e d ∧ R i₀ e a) := by
  have gen : ∀ {x y z w : ∀ i, A i} {B : Set (∀ i, A i)}, Deviates i₁ x y → Deviates i₀ x z →
      Deviates i₀ y w → Deviates i₁ z w → x ∈ B → y ∈ B → z ∈ B →
      (∀ t ∈ B, t = x ∨ t = y ∨ t = z ∨ t = w) → (IsNash R B x ↔ R i₁ x y ∧ R i₀ x z) := by
    intro x y z w B hxy hxz hyw hzw hx hy hz hB
    refine ⟨fun hn => ⟨hn.2 _ _ hy hxy, hn.2 _ _ hz hxz⟩, fun ⟨h1, h0⟩ => ⟨hx, fun i t ht hd => ?_⟩⟩
    rcases hall i with rfl | rfl
    · rcases hB t ht with rfl | rfl | rfl | rfl
      · exact (hR _).refl _
      · rw [hxy.eq_of_ne hne.symm hd]
        exact (hR _).refl _
      · exact h0
      · rwa [hzw.eq_of_ne hne.symm (hxz.symm.trans hd)]
    · rcases hB t ht with rfl | rfl | rfl | rfl
      · exact (hR _).refl _
      · exact h1
      · rw [hxz.eq_of_ne hne hd]
        exact (hR _).refl _
      · rwa [hyw.eq_of_ne hne (hxy.symm.trans hd)]
  refine ⟨gen h.ab h.ea.symm h.bd h.de.symm ?_ ?_ ?_ ?_,
    gen h.ab.symm h.bd h.ea.symm h.de ?_ ?_ ?_ ?_, gen h.de h.bd.symm h.ea h.ab.symm ?_ ?_ ?_ ?_,
    gen h.de.symm h.ea h.bd.symm h.ab ?_ ?_ ?_ ?_⟩ <;>
    simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

/-- One preference relation contains the comparisons along the deviations of both players. -/
theorem twoPlayer_preference (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {U₀ U₁ : (∀ i, A i) → (∀ i, A i) → Prop} (h0 : IsPreference U₀) (h1 : IsPreference U₁)
    (hcross : ∀ a b d e, IsSquare i₀ i₁ a b d e → ¬ U₁ b a → ¬ U₁ e d → ¬ U₀ e a → ¬ U₀ b d →
      False)
    (hsq : ∀ a b d e, IsSquare i₀ i₁ a b d e → U₁ a b → U₀ b d → U₁ d e → U₀ e a →
      U₁ b a ∧ U₀ d b) :
    ∃ V : (∀ i, A i) → (∀ i, A i) → Prop, IsPreference V ∧
      (∀ s t, Deviates i₀ s t → U₀ s t → V t s ∧ (¬ U₀ t s → ¬ V s t)) ∧
      ∀ s t, Deviates i₁ s t → U₁ s t → V t s ∧ (¬ U₁ t s → ¬ V s t) := by
  classical
  rcases isEmpty_or_nonempty (∀ i, A i) with hE | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ _ => True, isPreference_true _, fun s => hE.elim s, fun s => hE.elim s⟩
  let mk : A i₀ → A i₁ → ∀ i, A i := fun x y =>
    Function.update (Function.update s₀ i₀ x) i₁ y
  have m0 : ∀ x y, mk x y i₀ = x := fun x y => by simp [mk, Function.update_of_ne hne]
  have m1 : ∀ x y, mk x y i₁ = y := fun x y => by simp [mk]
  have ext' : ∀ {u v : ∀ i, A i}, u i₀ = v i₀ → u i₁ = v i₁ → u = v := fun h0 h1 => by
    funext i
    rcases hall i with rfl | rfl
    exacts [h0, h1]
  have eta : ∀ s : ∀ i, A i, mk (s i₀) (s i₁) = s := fun s => ext' (m0 _ _) (m1 _ _)
  have d1 : ∀ x y y', Deviates i₁ (mk x y) (mk x y') := fun x y y' j hj => by
    obtain rfl := (hall j).resolve_right hj
    rw [m0, m0]
  have d0 : ∀ x x' y, Deviates i₀ (mk x y) (mk x' y) := fun x x' y j hj => by
    obtain rfl := (hall j).resolve_left hj
    rw [m1, m1]
  have hG : GridOrders (fun r c c' => U₁ (mk r c) (mk r c'))
      (fun c r r' => U₀ (mk r c) (mk r' c)) :=
    { row := fun r => ⟨fun _ _ => h1.complete _ _, fun _ _ _ => h1.trans _ _ _⟩
      col := fun c => ⟨fun _ _ => h0.complete _ _, fun _ _ _ => h0.trans _ _ _⟩
      crossing := fun r r' c c' => hcross (mk r c) (mk r c') (mk r' c') (mk r' c)
        ⟨d1 _ _ _, d0 _ _ _, d1 _ _ _, d0 _ _ _⟩
      square := fun r r' c c' => hsq (mk r c) (mk r c') (mk r' c') (mk r' c)
        ⟨d1 _ _ _, d0 _ _ _, d1 _ _ _, d0 _ _ _⟩ }
  obtain ⟨V, hV, w, st⟩ := grid_exists_preference hG
  refine ⟨fun s t => V (s i₀, s i₁) (t i₀, t i₁), ⟨fun _ _ => hV.complete _ _,
    fun _ _ _ => hV.trans _ _ _⟩, fun s t hd hs => ?_, fun s t hd hs => ?_⟩
  · have e : t i₁ = s i₁ := hd i₁ hne.symm
    have hg : GridStep (fun r c c' => U₁ (mk r c) (mk r c'))
        (fun c r r' => U₀ (mk r c) (mk r' c)) (s i₀, s i₁) (t i₀, t i₁) := by
      refine ⟨?_, ?_⟩
      · simp only [e]
        exact h1.refl _
      · change U₀ (mk (s i₀) (t i₁)) (mk (t i₀) (t i₁))
        rwa [eta, e, eta]
    refine ⟨w _ _ hg, fun hn => (st _ _ hg fun hf => hn ?_).2⟩
    have := hf.2
    change U₀ (mk (t i₀) (t i₁)) (mk (s i₀) (t i₁)) at this
    rwa [eta, e, eta] at this
  · have e : t i₀ = s i₀ := hd i₀ hne
    have hg : GridStep (fun r c c' => U₁ (mk r c) (mk r c'))
        (fun c r r' => U₀ (mk r c) (mk r' c)) (s i₀, s i₁) (t i₀, t i₁) := by
      refine ⟨?_, ?_⟩
      · change U₁ (mk (s i₀) (s i₁)) (mk (s i₀) (t i₁))
        rwa [eta, ← e, eta]
      · simp only [e]
        exact h0.refl _
    refine ⟨w _ _ hg, fun hn => (st _ _ hg fun hf => hn ?_).2⟩
    have := hf.1
    change U₁ (mk (s i₀) (t i₁)) (mk (s i₀) (s i₁)) at this
    rwa [eta, ← e, eta] at this

end CE.Games
