/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Fintype.Lattice
import StrzaleckiLogitMixtures.LuceLogit

/-!
# The ordinal form of IIA

Strzalecki, *Stochastic Choice Theory*, Section 3.1.6 (p. 31): the axiom of Gul, Natenzon and
Pesendorfer (Axiom 3.7) and Theorem 3.8. The book marks the theorem with a dagger and does not state
the richness condition. **The condition `IsRich` below is our own**: for every menu `A`, every
number `δ` strictly between zero and one and every finite set `F` there is a menu `C`, disjoint from
`A` and `F`, such that `A` is chosen from `A ∪ C` with probability `δ`.

Proof of the direction from the axiom to the Luce model. The axiom makes "`A` is at least as strong
as `B`" independent of the menu `C` with which `A` and `B` are compared. Richness gives disjoint
copies of every menu, and with them the strength of a union depends only on the strengths of its
parts and is strictly monotone in them. So `A` can be divided into `n` equally strong parts, every
other menu can be measured in these parts up to one part, and the ratio of the probabilities of `x`
and `y` does not depend on the menu up to an error of order `1/n`.

The axiom is stated for menus, that is, for nonempty `A`, `B`, `C` and `D`.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} [DecidableEq X]

/-- The probability `ρ(A, A ∪ C)` that something from `A` is chosen from `A ∪ C`. -/
def share (ρ : SCF X) (A C : Finset X) : ℝ := chosenFrom ρ A (A ∪ C)

/-- **Axiom 3.7, the IIA of Gul, Natenzon and Pesendorfer** (Strzalecki, p. 31): if `A ∪ B` and
`C ∪ D` are disjoint, then `ρ(A, A ∪ C) ≥ ρ(B, B ∪ C)` implies `ρ(A, A ∪ D) ≥ ρ(B, B ∪ D)`. -/
def GNPIIA (ρ : SCF X) : Prop := ∀ A B C D : Finset X, A.Nonempty → B.Nonempty → C.Nonempty →
  D.Nonempty → Disjoint (A ∪ B) (C ∪ D) → share ρ B C ≤ share ρ A C → share ρ B D ≤ share ρ A D

/-- **Our richness condition** for Theorem 3.8 (the book only says "a richness condition",
Strzalecki, p. 31): for every menu `A`, every `δ` strictly between zero and one and every finite set
`F` there is a menu `C`, disjoint from `A` and `F`, with `ρ(A, A ∪ C) = δ`. -/
def IsRich (ρ : SCF X) : Prop := ∀ (A F : Finset X) (δ : ℝ), A.Nonempty → 0 < δ → δ < 1 →
  ∃ C : Finset X, C.Nonempty ∧ Disjoint C (A ∪ F) ∧ share ρ A C = δ

/-! ### Shares -/

omit [DecidableEq X] in
theorem chosenFrom_nonneg (ρ : SCF X) (A B : Finset X) : 0 ≤ chosenFrom ρ A B :=
  Finset.sum_nonneg fun x _ => ρ.nonneg B x

theorem share_nonneg (ρ : SCF X) (A C : Finset X) : 0 ≤ share ρ A C := chosenFrom_nonneg ρ _ _

theorem share_add (ρ : SCF X) {A C : Finset X} (h : Disjoint A C) (hA : A.Nonempty) :
    share ρ A C + share ρ C A = 1 := by
  rw [share, share, Finset.union_comm C A, chosenFrom, chosenFrom, ← Finset.sum_union h]
  exact ρ.sum_eq_one _ (hA.mono Finset.subset_union_left)

theorem share_add_three (ρ : SCF X) {A C E : Finset X} (h1 : Disjoint A C) (h2 : Disjoint A E)
    (h3 : Disjoint C E) (hA : A.Nonempty) :
    share ρ A (C ∪ E) + share ρ C (A ∪ E) + share ρ E (A ∪ C) = 1 := by
  have e1 : C ∪ (A ∪ E) = A ∪ (C ∪ E) := Finset.union_left_comm C A E
  have e2 : E ∪ (A ∪ C) = A ∪ (C ∪ E) := by rw [Finset.union_comm, Finset.union_assoc]
  rw [share, share, share, e1, e2, chosenFrom, chosenFrom, chosenFrom, ← Finset.sum_union h1,
    ← Finset.sum_union (Finset.disjoint_union_left.2 ⟨h2, h3⟩), Finset.union_assoc]
  exact ρ.sum_eq_one _ (hA.mono Finset.subset_union_left)

/-! ### The Luce model satisfies the axiom -/

/-- In a Luce model `ρ(A, A ∪ C) = w(A) / (w(A) + w(C))` for disjoint `A` and `C`. -/
theorem IsLuceRep.share {w : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ) {A C : Finset X}
    (hd : Disjoint A C) : share ρ A C = (∑ x ∈ A, w x) / (∑ x ∈ A, w x + ∑ x ∈ C, w x) := by
  rw [LogitMixtures.share, chosenFrom, ← Finset.sum_union hd, Finset.sum_div]
  exact Finset.sum_congr rfl fun x hx => h.2 _ x (Finset.mem_union_left C hx)

/-- **Every Luce model satisfies the axiom of Gul, Natenzon and Pesendorfer** (Strzalecki, p. 31);
no richness is needed. -/
theorem theorem_3_8_necessity {w : X → ℝ} {ρ : SCF X} (h : IsLuceRep w ρ) : GNPIIA ρ := by
  intro A B C D hA hB hC hD hdis hle
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right] at hdis
  have pos : ∀ {S : Finset X}, S.Nonempty → 0 < ∑ x ∈ S, w x := fun hS =>
    Finset.sum_pos (fun x _ => h.1 x) hS
  have a := pos hA
  have b := pos hB
  have c := pos hC
  have d := pos hD
  rw [h.share hdis.1.1, h.share hdis.2.1, div_le_div_iff₀ (by positivity) (by positivity)] at hle
  rw [h.share hdis.1.2, h.share hdis.2.2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ∑ x ∈ B, w x ≤ ∑ x ∈ A, w x := by nlinarith
  nlinarith

/-! ### Strength of menus -/

/-- `A` is at most as strong as `B`: it does not win more often against any menu. -/
def WeakerEq (ρ : SCF X) (A B : Finset X) : Prop :=
  ∀ C : Finset X, C.Nonempty → Disjoint C (A ∪ B) → share ρ A C ≤ share ρ B C

/-- `A` is strictly weaker than `B`: it wins less often against every menu. -/
def Weaker (ρ : SCF X) (A B : Finset X) : Prop :=
  ∀ C : Finset X, C.Nonempty → Disjoint C (A ∪ B) → share ρ A C < share ρ B C

variable {ρ : SCF X}

theorem GNPIIA.weakerEq (hG : GNPIIA ρ) {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint C (A ∪ B)) (h : share ρ A C ≤ share ρ B C) :
    WeakerEq ρ A B := fun D hD hd' => by
  refine hG B A C D hB hA hC hD ?_ h
  rw [Finset.union_comm B A]
  exact Finset.disjoint_union_right.2 ⟨hd.symm, hd'.symm⟩

theorem GNPIIA.weaker (hG : GNPIIA ρ) {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint C (A ∪ B)) (h : share ρ A C < share ρ B C) :
    Weaker ρ A B := fun D hD hd' => by
  by_contra hn
  refine absurd ?_ (not_le.2 h)
  refine hG A B D C hA hB hD hC ?_ (not_lt.1 hn)
  exact Finset.disjoint_union_right.2 ⟨hd'.symm, hd.symm⟩

theorem WeakerEq.refl (ρ : SCF X) (A : Finset X) : WeakerEq ρ A A := fun _ _ _ => le_rfl

theorem weakerEq_empty (ρ : SCF X) (A : Finset X) : WeakerEq ρ ∅ A := fun C _ _ => by
  rw [share, chosenFrom, Finset.sum_empty]
  exact share_nonneg ρ A C

theorem Weaker.weakerEq {A B : Finset X} (h : Weaker ρ A B) : WeakerEq ρ A B :=
  fun C h1 h2 => (h C h1 h2).le

/-- There is a menu that is disjoint from a given finite set. -/
theorem IsRich.exists_fresh (hR : IsRich ρ) {A : Finset X} (hA : A.Nonempty) (F : Finset X) :
    ∃ C : Finset X, C.Nonempty ∧ Disjoint C (A ∪ F) :=
  let ⟨C, h1, h2, _⟩ := hR A F (1 / 2) hA (by norm_num) (by norm_num)
  ⟨C, h1, h2⟩

theorem WeakerEq.trans (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hC : C.Nonempty)
    (h1 : WeakerEq ρ A B) (h2 : WeakerEq ρ B C) : WeakerEq ρ A C := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact weakerEq_empty ρ C
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA (B ∪ C)
  simp only [Finset.disjoint_union_right] at hd
  refine hG.weakerEq hA hC hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.2⟩) ?_
  exact (h1 D hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.1⟩)).trans
    (h2 D hD (Finset.disjoint_union_right.2 hd.2))

/-- Any two menus can be compared. -/
theorem weaker_or_weakerEq (hG : GNPIIA ρ) (hR : IsRich ρ) {A B : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) : Weaker ρ A B ∨ WeakerEq ρ B A := by
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA B
  rcases lt_or_ge (share ρ A D) (share ρ B D) with h | h
  · exact Or.inl (hG.weaker hA hB hD hd h)
  · exact Or.inr (hG.weakerEq hB hA hD (Finset.union_comm A B ▸ hd) h)

theorem not_weaker_of_weakerEq (hR : IsRich ρ) {A B : Finset X} (hA : A.Nonempty)
    (h : WeakerEq ρ B A) : ¬ Weaker ρ A B := fun h' => by
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA B
  exact absurd (h D hD (Finset.union_comm A B ▸ hd)) (not_le.2 (h' D hD hd))

/-- `A` and `B` are equally strong. -/
def SameStrength (ρ : SCF X) (A B : Finset X) : Prop :=
  ∀ C : Finset X, C.Nonempty → Disjoint C (A ∪ B) → share ρ A C = share ρ B C

theorem SameStrength.symm {A B : Finset X} (h : SameStrength ρ A B) : SameStrength ρ B A :=
  fun C h1 h2 => (h C h1 (Finset.union_comm A B ▸ h2)).symm

theorem SameStrength.weakerEq {A B : Finset X} (h : SameStrength ρ A B) : WeakerEq ρ A B :=
  fun C h1 h2 => (h C h1 h2).le

theorem GNPIIA.sameStrength (hG : GNPIIA ρ) {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint C (A ∪ B)) (h : share ρ A C = share ρ B C) :
    SameStrength ρ A B := fun D hD hd' =>
  le_antisymm (hG.weakerEq hA hB hC hd h.le D hD hd')
    (hG.weakerEq hB hA hC (Finset.union_comm A B ▸ hd) h.ge D hD (Finset.union_comm A B ▸ hd'))

theorem SameStrength.trans (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hC : C.Nonempty) (h1 : SameStrength ρ A B) (h2 : SameStrength ρ B C) :
    SameStrength ρ A C := by
  have h3 := h1.weakerEq.trans hG hR hC h2.weakerEq
  have h4 := h2.symm.weakerEq.trans hG hR hA h1.symm.weakerEq
  exact fun D hD hd => le_antisymm (h3 D hD hd) (h4 D hD (Finset.union_comm A C ▸ hd))

/-- **Disjoint copies**: every menu has an equally strong copy that is disjoint from any given
finite set. -/
theorem exists_copy (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X} (hE : E.Nonempty)
    (F : Finset X) : ∃ K : Finset X, K.Nonempty ∧ Disjoint K (E ∪ F) ∧ SameStrength ρ E K := by
  obtain ⟨C, hC, hCd, h1⟩ := hR E F (1 / 2) hE (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKd, h2⟩ := hR C (E ∪ F) (1 / 2) hC (by norm_num) (by norm_num)
  rw [Finset.disjoint_union_right] at hKd hCd
  have hKE := (Finset.disjoint_union_right.1 hKd.2).1
  refine ⟨K, hK, hKd.2, hG.sameStrength hE hK hC
    (Finset.disjoint_union_right.2 ⟨hCd.1, hKd.1.symm⟩) ?_⟩
  have h3 := share_add ρ hKd.1.symm hC
  linarith

/-- **Positivity**: every menu wins with positive probability against every other one. -/
theorem share_pos (hG : GNPIIA ρ) (hR : IsRich ρ) {A C : Finset X} (hA : A.Nonempty)
    (hC : C.Nonempty) (hd : Disjoint A C) : 0 < share ρ A C := by
  refine lt_of_le_of_ne (share_nonneg ρ A C) fun h0 => ?_
  obtain ⟨E, hE, hEd, h1⟩ := hR A C (1 / 2) hA (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKd, h2⟩ := hR E (A ∪ C) (3 / 4) hE (by norm_num) (by norm_num)
  simp only [Finset.disjoint_union_right] at hKd hEd
  have h3 := share_add ρ hKd.1.symm hE
  have h4 : Weaker ρ K A := hG.weaker hK hA hE
    (Finset.disjoint_union_right.2 ⟨hKd.1.symm, hEd.1⟩) (by linarith)
  have h5 := h4 C hC (Finset.disjoint_union_right.2 ⟨hKd.2.2.symm, hd.symm⟩)
  have := share_nonneg ρ K C
  linarith

/-! ### Unions -/

/-- If `A` and `B` are equally strong, a difference between `A ∪ C` and `B ∪ C` is reversed when `C`
is replaced by a disjoint menu `E`. -/
theorem weaker_union_flip (hG : GNPIIA ρ) {A B C E : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hE : E.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAE : Disjoint A E) (hBE : Disjoint B E) (hCE : Disjoint C E) (h : SameStrength ρ A B)
    (hw : Weaker ρ (A ∪ C) (B ∪ C)) : Weaker ρ (B ∪ E) (A ∪ E) := by
  have h1 := share_add_three ρ hAC hAE hCE hA
  have h2 := share_add_three ρ hBC hBE hCE hB
  have h3 := h (C ∪ E) (hC.mono Finset.subset_union_left)
    (by simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨hAC.symm, hAE.symm⟩, hBC.symm, hBE.symm⟩)
  have h4 := hw E hE (by
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hAE.symm, hCE.symm⟩, hBE.symm, hCE.symm⟩)
  have h5 := share_add ρ (A := E) (C := A ∪ C)
    (Finset.disjoint_union_right.2 ⟨hAE.symm, hCE.symm⟩) hE
  have h6 := share_add ρ (A := E) (C := B ∪ C)
    (Finset.disjoint_union_right.2 ⟨hBE.symm, hCE.symm⟩) hE
  have h7 := share_add ρ (A := C) (C := A ∪ E)
    (Finset.disjoint_union_right.2 ⟨hAC.symm, hCE⟩) hC
  have h8 := share_add ρ (A := C) (C := B ∪ E)
    (Finset.disjoint_union_right.2 ⟨hBC.symm, hCE⟩) hC
  refine hG.weaker (hB.mono Finset.subset_union_left) (hA.mono Finset.subset_union_left) hC ?_ ?_
  · simp only [Finset.disjoint_union_right]
    exact ⟨⟨hBC.symm, hCE⟩, hAC.symm, hCE⟩
  · linarith

/-- The strength of a union depends only on the strengths of its parts: no strict difference. -/
theorem not_weaker_union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (h : SameStrength ρ A B) : ¬ Weaker ρ (A ∪ C) (B ∪ C) := by
  intro hw
  obtain ⟨E, hE, hEd⟩ := hR.exists_fresh hA (B ∪ C)
  obtain ⟨K, hK, hKd⟩ := hR.exists_fresh hA (B ∪ C ∪ E)
  simp only [Finset.disjoint_union_right] at hEd hKd
  have h1 := weaker_union_flip hG hA hB hC hE hAC hBC hEd.1.symm hEd.2.1.symm hEd.2.2.symm h hw
  have h2 := weaker_union_flip hG hA hB hC hK hAC hBC hKd.1.symm hKd.2.1.1.symm hKd.2.1.2.symm h hw
  have h3 := weaker_union_flip hG hB hA hE hK hEd.2.1.symm hEd.1.symm hKd.2.1.1.symm hKd.1.symm
    hKd.2.2.symm h.symm h1
  exact not_weaker_of_weakerEq hR (hB.mono Finset.subset_union_left) h3.weakerEq h2

/-- **The strength of a union depends only on the strengths of its parts.** -/
theorem SameStrength.union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C) (h : SameStrength ρ A B) :
    SameStrength ρ (A ∪ C) (B ∪ C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa using h
  have hA' : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have hB' : (B ∪ C).Nonempty := hB.mono Finset.subset_union_left
  have h1 := (weaker_or_weakerEq hG hR hA' hB').resolve_left
    (not_weaker_union hG hR hA hB hC hAC hBC h)
  have h2 := (weaker_or_weakerEq hG hR hB' hA').resolve_left
    (not_weaker_union hG hR hB hA hC hBC hAC h.symm)
  exact fun D hD hd => le_antisymm (h2 D hD hd) (h1 D hD (Finset.union_comm (A ∪ C) (B ∪ C) ▸ hd))

/-- A strict comparison can be transferred to equally strong menus. -/
theorem Weaker.congr (hG : GNPIIA ρ) (hR : IsRich ρ) {A B A' B' : Finset X} (hA : A.Nonempty)
    (hA' : A'.Nonempty) (hB' : B'.Nonempty) (h1 : SameStrength ρ A A')
    (h2 : SameStrength ρ B B') (h : Weaker ρ A B) : Weaker ρ A' B' := by
  obtain ⟨D, hD, hd⟩ := hR.exists_fresh hA (B ∪ (A' ∪ B'))
  simp only [Finset.disjoint_union_right] at hd
  refine hG.weaker hA' hB' hD (Finset.disjoint_union_right.2 hd.2.2) ?_
  rw [← h1 D hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.2.1⟩),
    ← h2 D hD (Finset.disjoint_union_right.2 ⟨hd.2.1, hd.2.2.2⟩)]
  exact h D hD (Finset.disjoint_union_right.2 ⟨hd.1, hd.2.1⟩)

/-- **A menu is strictly weaker than a larger one.** -/
theorem weaker_union_right (hG : GNPIIA ρ) (hR : IsRich ρ) {A D : Finset X} (hA : A.Nonempty)
    (hD : D.Nonempty) (hAD : Disjoint A D) : Weaker ρ A (A ∪ D) := by
  have hAD' : (A ∪ D).Nonempty := hA.mono Finset.subset_union_left
  refine (weaker_or_weakerEq hG hR hA hAD').resolve_right fun hle => ?_
  obtain ⟨E, hE, hEd, hAE⟩ := exists_copy hG hR hA D
  rw [Finset.disjoint_union_right] at hEd
  have h1 := share_add_three ρ hAD hEd.1.symm hEd.2.symm hA
  have h2 := share_add ρ (A := E) (C := A ∪ D) (Finset.disjoint_union_right.2 hEd) hE
  have h3 := hle E hE (by simp only [Finset.disjoint_union_right]; exact ⟨hEd, hEd.1⟩)
  have h4 := share_pos hG hR hD (hA.mono (Finset.subset_union_left (s₂ := E)))
    (Finset.disjoint_union_right.2 ⟨hAD.symm, hEd.2.symm⟩)
  have h5 := share_add ρ (A := A) (C := E) hEd.1.symm hA
  have h6 := share_add ρ (A := A) (C := E ∪ D)
    (Finset.disjoint_union_right.2 ⟨hEd.1.symm, hAD⟩) hA
  rw [Finset.union_comm D E] at h1
  have h7 : Weaker ρ E (E ∪ D) := hG.weaker hE (hE.mono Finset.subset_union_left) hA
    (by simp only [Finset.disjoint_union_right]; exact ⟨hEd.1.symm, hEd.1.symm, hAD⟩) (by linarith)
  have h8 : SameStrength ρ (E ∪ D) (A ∪ D) := hAE.symm.union hG hR hE hA hEd.2 hAD
  exact not_weaker_of_weakerEq hR hA hle
    (h7.congr hG hR hE hA hAD' hAE.symm h8)

/-- **The strength of a union is monotone in the strengths of its parts.** -/
theorem WeakerEq.union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hB : B.Nonempty)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (h : WeakerEq ρ A B) :
    WeakerEq ρ (A ∪ C) (B ∪ C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa using h
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Finset.empty_union, Finset.union_comm]
    exact (weaker_union_right hG hR hC hB hBC.symm).weakerEq
  have hA' : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have hB' : (B ∪ C).Nonempty := hB.mono Finset.subset_union_left
  refine (weaker_or_weakerEq hG hR hB' hA').resolve_left fun hlt => ?_
  obtain ⟨E, hE, hEd, hCE⟩ := exists_copy hG hR hC (A ∪ B)
  simp only [Finset.disjoint_union_right] at hEd
  obtain ⟨hEC, hEA, hEB⟩ := hEd
  have h1 := share_add_three ρ hAC hEA.symm hEC.symm hA
  have h2 := share_add_three ρ hBC hEB.symm hEC.symm hB
  have h3 := h (C ∪ E) (hC.mono Finset.subset_union_left)
    (by simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨hAC.symm, hEA⟩, hBC.symm, hEB⟩)
  have h4 := hlt E hE (by
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hEB, hEC⟩, hEA, hEC⟩)
  have h5 := share_add ρ (A := E) (C := A ∪ C) (Finset.disjoint_union_right.2 ⟨hEA, hEC⟩) hE
  have h6 := share_add ρ (A := E) (C := B ∪ C) (Finset.disjoint_union_right.2 ⟨hEB, hEC⟩) hE
  have h7 := share_add ρ (A := C) (C := A ∪ E)
    (Finset.disjoint_union_right.2 ⟨hAC.symm, hEC.symm⟩) hC
  have h8 := share_add ρ (A := C) (C := B ∪ E)
    (Finset.disjoint_union_right.2 ⟨hBC.symm, hEC.symm⟩) hC
  have hAE' : (A ∪ E).Nonempty := hA.mono Finset.subset_union_left
  have hBE' : (B ∪ E).Nonempty := hB.mono Finset.subset_union_left
  have h9 : Weaker ρ (A ∪ E) (B ∪ E) := by
    refine hG.weaker hAE' hBE' hC ?_ (by linarith)
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hAC.symm, hEC.symm⟩, hBC.symm, hEC.symm⟩
  have e1 : SameStrength ρ (A ∪ E) (A ∪ C) := by
    rw [Finset.union_comm A E, Finset.union_comm A C]
    exact hCE.symm.union hG hR hE hC hEA hAC.symm
  have e2 : SameStrength ρ (B ∪ E) (B ∪ C) := by
    rw [Finset.union_comm B E, Finset.union_comm B C]
    exact hCE.symm.union hG hR hE hC hEB hBC.symm
  exact not_weaker_of_weakerEq hR hB' (h9.congr hG hR hAE' hA' hB' e1 e2).weakerEq hlt

theorem WeakerEq.union_union (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C D : Finset X}
    (hB : B.Nonempty) (hD : D.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hBD : Disjoint B D) (h1 : WeakerEq ρ A B) (h2 : WeakerEq ρ C D) :
    WeakerEq ρ (A ∪ C) (B ∪ D) := by
  refine (h1.union hG hR hB hAC hBC).trans hG hR (hB.mono Finset.subset_union_left) ?_
  rw [Finset.union_comm B C, Finset.union_comm B D]
  exact h2.union hG hR hD hBC.symm hBD.symm

/-- Shares are monotone in the strengths of both sides. -/
theorem share_mono {A A' C C' : Finset X} (hC : C.Nonempty) (hA' : A'.Nonempty)
    (hAC : Disjoint A C) (hA'C' : Disjoint A' C') (hA'C : Disjoint A' C) (h1 : WeakerEq ρ A A')
    (h2 : WeakerEq ρ C' C) :
    share ρ A C ≤ share ρ A' C' := by
  have e1 := h1 C hC (Finset.disjoint_union_right.2 ⟨hAC.symm, hA'C.symm⟩)
  have e2 := h2 A' hA' (Finset.disjoint_union_right.2 ⟨hA'C', hA'C⟩)
  have e3 := share_add ρ hA'C' hA'
  have e4 := share_add ρ hA'C hA'
  linarith

/-! ### Equal parts -/

/-- A sequence of disjoint copies of `E`, all disjoint from the finite set `F`. -/
theorem exists_copies (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X} (hE : E.Nonempty)
    (F : Finset X) : ∃ K : ℕ → Finset X, (∀ i, (K i).Nonempty) ∧ (∀ i, SameStrength ρ E (K i)) ∧
      (∀ i, Disjoint (K i) (E ∪ F)) ∧ ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
  choose c h1 h2 h3 using fun G : Finset X => exists_copy hG hR hE G
  let V : ℕ → Finset X := fun n => Nat.rec F (fun _ G => G ∪ c G) n
  have hV : ∀ n, V (n + 1) = V n ∪ c (V n) := fun n => rfl
  have hmono : Monotone V := monotone_nat_of_le_succ fun n => by
    rw [hV]
    exact Finset.subset_union_left
  have hd := fun n => Finset.disjoint_union_right.1 (h2 (V n))
  have hlt : ∀ i j, i < j → Disjoint (c (V i)) (c (V j)) := fun i j hij => by
    refine ((hd j).2.mono_right ?_).symm
    refine Finset.Subset.trans ?_ (hmono hij)
    rw [hV]
    exact Finset.subset_union_right
  refine ⟨fun n => c (V n), fun n => h1 _, fun n => h3 _, fun n => ?_, fun i j hij => ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(hd n).1, (hd n).2.mono_right (hmono (Nat.zero_le n))⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm

/-- The union of the copies with indices in `s`. -/
def copyUnion (K : ℕ → Finset X) (s : Finset ℕ) : Finset X := s.biUnion K

theorem disjoint_copyUnion {K : ℕ → Finset X} (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (copyUnion K s) (copyUnion K t) := by
  rw [copyUnion, copyUnion, Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.disjoint_biUnion_right]
  exact fun j hj => hK i j fun he => (Finset.disjoint_left.1 h hi) (he ▸ hj)

/-- **Equal parts are chosen with equal probabilities.** -/
theorem chosenFrom_copyUnion (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X}
    {K : ℕ → Finset X} (h0 : ∀ i, (K i).Nonempty) (h1 : ∀ i, SameStrength ρ E (K i))
    (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {s t : Finset ℕ} (hs : s.Nonempty) (hts : t ⊆ s) :
    chosenFrom ρ (copyUnion K t) (copyUnion K s) = (t.card : ℝ) / s.card := by
  have hsame : ∀ i j, SameStrength ρ (K i) (K j) := fun i j =>
    (h1 i).symm.trans hG hR (h0 i) (h0 j) (h1 j)
  have key : ∀ i ∈ s, ∀ j ∈ s, chosenFrom ρ (K i) (copyUnion K s) =
      chosenFrom ρ (K j) (copyUnion K s) := by
    intro i hi j hj
    by_cases hij : i = j
    · rw [hij]
    let R := copyUnion K ((s.erase i).erase j)
    have hu : ∀ a b, a ∈ s → b ∈ s → a ≠ b →
        copyUnion K s = K a ∪ (K b ∪ copyUnion K ((s.erase a).erase b)) := by
      intro a b ha hb hab
      rw [copyUnion, copyUnion, ← Finset.biUnion_insert,
        Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), ← Finset.biUnion_insert,
        Finset.insert_erase ha]
    have hRi : ∀ a, a ∉ (s.erase i).erase j → Disjoint (K a) R := by
      intro a ha
      have h2 := disjoint_copyUnion hK (Finset.disjoint_singleton_left.2 ha)
      rwa [copyUnion, Finset.singleton_biUnion] at h2
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    have hkj : k ≠ j := fun h => hk (h ▸ hj)
    have dk := hRi k fun h => hk (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have di := hRi i (by simp)
    have dj := hRi j (by simp)
    have e1 : chosenFrom ρ (K i) (copyUnion K s) = share ρ (K i) (K j ∪ R) := by
      rw [share, ← hu i j hi hj hij]
    have e2 : chosenFrom ρ (K j) (copyUnion K s) = share ρ (K j) (K i ∪ R) := by
      rw [share, hu j i hj hi (Ne.symm hij), Finset.erase_right_comm]
    have n1 : ∀ a, (K a ∪ R).Nonempty := fun a => (h0 a).mono Finset.subset_union_left
    have e3 := hsame i k (K j ∪ R) (n1 j) (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hK j i (Ne.symm hij), di.symm⟩, hK j k hkj.symm, dk.symm⟩)
    have e4 := hsame j k (K i ∪ R) (n1 i) (by
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hK i j hij, dj.symm⟩, hK i k hki.symm, dk.symm⟩)
    have e5 := (hsame i j).union hG hR (h0 i) (h0 j) di dj (K k) (h0 k) (by
      simp only [Finset.disjoint_union_right]
      exact ⟨⟨hK k i hki, dk⟩, hK k j hkj, dk⟩)
    have e6 := share_add ρ (A := K k) (C := K i ∪ R)
      (Finset.disjoint_union_right.2 ⟨hK k i hki, dk⟩) (h0 k)
    have e7 := share_add ρ (A := K k) (C := K j ∪ R)
      (Finset.disjoint_union_right.2 ⟨hK k j hkj, dk⟩) (h0 k)
    rw [e1, e2, e3, e4]
    linarith
  have hsum : ∀ r : Finset ℕ, chosenFrom ρ (copyUnion K r) (copyUnion K s) =
      ∑ i ∈ r, chosenFrom ρ (K i) (copyUnion K s) := fun r =>
    Finset.sum_biUnion fun i _ j _ hij => hK i j hij
  obtain ⟨i₀, hi₀⟩ := hs
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i₀, hi₀⟩).ne'
  have h2 := hsum s
  rw [Finset.sum_congr rfl fun i hi => key i hi i₀ hi₀, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : chosenFrom ρ (copyUnion K s) (copyUnion K s) = 1 :=
    ρ.sum_eq_one _ ((h0 i₀).mono (Finset.subset_biUnion_of_mem K hi₀))
  rw [h3] at h2
  rw [hsum t, Finset.sum_congr rfl fun i hi => key i (hts hi) i₀ hi₀, Finset.sum_const,
    nsmul_eq_mul, eq_div_iff hc]
  linear_combination -(t.card : ℝ) * h2

/-- `s` copies win against `t` copies with probability `|s| / (|s| + |t|)`. -/
theorem share_copyUnion (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X}
    {K : ℕ → Finset X} (h0 : ∀ i, (K i).Nonempty) (h1 : ∀ i, SameStrength ρ E (K i))
    (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {s t : Finset ℕ} (hst : Disjoint s t)
    (hne : (s ∪ t).Nonempty) :
    share ρ (copyUnion K s) (copyUnion K t) = (s.card : ℝ) / (s.card + t.card) := by
  have h2 : copyUnion K s ∪ copyUnion K t = copyUnion K (s ∪ t) := Finset.union_biUnion.symm
  rw [share, h2, chosenFrom_copyUnion hG hR h0 h1 hK hne Finset.subset_union_left,
    Finset.card_union_of_disjoint hst, Nat.cast_add]

/-- **Every menu can be measured in copies of `E`, up to one copy.** -/
theorem exists_measure (hG : GNPIIA ρ) (hR : IsRich ρ) {E : Finset X}
    {K : ℕ → Finset X} (h0 : ∀ i, (K i).Nonempty) (h1 : ∀ i, SameStrength ρ E (K i))
    (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {B : Finset X} (hB : B.Nonempty)
    (hBK : ∀ i, Disjoint (K i) B) : ∃ q : ℕ,
      (∀ s : Finset ℕ, s.card = q → WeakerEq ρ (copyUnion K s) B) ∧
        ∀ s : Finset ℕ, s.card = q + 1 → WeakerEq ρ B (copyUnion K s) := by
  have hne : ∀ s : Finset ℕ, s.Nonempty → (copyUnion K s).Nonempty := fun s ⟨i, hi⟩ =>
    (h0 i).mono (Finset.subset_biUnion_of_mem K hi)
  have hone : ∀ k, copyUnion K {k} = K k := fun k => Finset.singleton_biUnion
  have hsame : ∀ s t : Finset ℕ, s.card = t.card → s.Nonempty →
      SameStrength ρ (copyUnion K s) (copyUnion K t) := by
    intro s t hst hs
    have ht : t.Nonempty := Finset.card_pos.1 (hst ▸ Finset.card_pos.2 hs)
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (s ∪ t)
    rw [Finset.notMem_union] at hk
    have ds := Finset.disjoint_singleton_right.2 hk.1
    have dt := Finset.disjoint_singleton_right.2 hk.2
    refine hG.sameStrength (hne s hs) (hne t ht) (h0 k) ?_ ?_
    · rw [← hone k]
      exact Finset.disjoint_union_right.2
        ⟨(disjoint_copyUnion hK ds).symm, (disjoint_copyUnion hK dt).symm⟩
    · rw [← hone k, share_copyUnion hG hR h0 h1 hK ds (by simp),
        share_copyUnion hG hR h0 h1 hK dt (by simp), hst]
  have hex : ∃ n, ¬ WeakerEq ρ (copyUnion K (Finset.range n)) B := by
    by_contra hall
    push Not at hall
    have hpos := share_pos hG hR (h0 0) hB (hBK 0)
    have hadd := share_add ρ (hBK 0) (h0 0)
    obtain ⟨n, hn⟩ := exists_nat_gt (share ρ B (K 0) / share ρ (K 0) B)
    rw [div_lt_iff₀ hpos] at hn
    have d1 : Disjoint (Finset.range n) {n} := by simp
    have h2 := hall n (K n) (h0 n) (Finset.disjoint_union_right.2
      ⟨hone n ▸ (disjoint_copyUnion hK d1).symm, hBK n⟩)
    have h3 := share_copyUnion hG hR h0 h1 hK d1 (by simp)
    rw [hone, Finset.card_range, Finset.card_singleton, Nat.cast_one] at h3
    have h4 : share ρ B (K n) = share ρ B (K 0) := by
      have e1 := share_add ρ (hBK n) (h0 n)
      have e2 := ((h1 n).symm.trans hG hR (h0 n) (h0 0) (h1 0)) B hB
        (Finset.disjoint_union_right.2 ⟨(hBK n).symm, (hBK 0).symm⟩)
      linarith
    rw [h3, h4, div_le_iff₀ (by positivity)] at h2
    have h5 : share ρ B (K 0) = 1 - share ρ (K 0) B := by linarith
    rw [h5] at h2 hn
    nlinarith
  classical
  have hf0 : Nat.find hex ≠ 0 := fun h => by
    have h2 := Nat.find_spec hex
    rw [h] at h2
    exact h2 (weakerEq_empty ρ B)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hf0
  refine ⟨q, fun s hs => ?_, fun s hs => ?_⟩
  · have h2 := not_not.1 (Nat.find_min hex (show q < Nat.find hex by omega))
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact weakerEq_empty ρ B
    · exact (hsame s (Finset.range q) (by rw [hs, Finset.card_range]) hsne).weakerEq.trans hG hR
        hB h2
  · have h2 := Nat.find_spec hex
    rw [hq] at h2
    have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
    have hr : (Finset.range q.succ).Nonempty := by simp
    have h3 : WeakerEq ρ B (copyUnion K (Finset.range q.succ)) :=
      ((weaker_or_weakerEq hG hR hB (hne _ hr)).resolve_right h2).weakerEq
    exact h3.trans hG hR (hne s hsne)
      (hsame _ s (by rw [hs, Finset.card_range]) hr).weakerEq

/-- **The ratio of two shares hardly depends on the rest of the menu**: with `n` equal parts of `A`
the error is at most `2/n`. -/
theorem ratio_bound (hG : GNPIIA ρ) (hR : IsRich ρ) {A B C : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {n : ℕ} (hn : 0 < n) :
    |share ρ B (A ∪ C) / share ρ A (B ∪ C) - share ρ B A / share ρ A B| ≤ 2 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨E, hE, hEd, hAE⟩ := hR A (B ∪ C) (n / (n + 1)) hA (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))
  obtain ⟨K, h0, h1, h2, hK⟩ := exists_copies hG hR hE (A ∪ (B ∪ C))
  simp only [Finset.disjoint_union_right] at h2 hEd
  have hKA : ∀ i, Disjoint (K i) A := fun i => (h2 i).2.1
  have hKB : ∀ i, Disjoint (K i) B := fun i => (h2 i).2.2.1
  have hKC : ∀ i, Disjoint (K i) C := fun i => (h2 i).2.2.2
  have hcu : ∀ (s : Finset ℕ) {D : Finset X}, (∀ i, Disjoint (K i) D) →
      Disjoint (copyUnion K s) D := fun s D hD =>
    (Finset.disjoint_biUnion_left _ _ _).2 fun i _ => hD i
  have hne : ∀ s : Finset ℕ, s.Nonempty → (copyUnion K s).Nonempty := fun s ⟨i, hi⟩ =>
    (h0 i).mono (Finset.subset_biUnion_of_mem K hi)
  have hval := fun {s t : Finset ℕ} => share_copyUnion hG hR h0 h1 hK (s := s) (t := t)
  have hun : ∀ s t, copyUnion K s ∪ copyUnion K t = copyUnion K (s ∪ t) := fun s t =>
    Finset.union_biUnion.symm
  obtain ⟨q, hq0, hq1⟩ := exists_measure hG hR h0 h1 hK hB hKB
  obtain ⟨r, hr0, hr1⟩ := exists_measure hG hR h0 h1 hK hC hKC
  -- index blocks
  let sA := Finset.Ico 0 n
  let sB₀ := Finset.Ico n (n + q)
  let sB₁ := Finset.Ico n (n + q + 1)
  let sC₀ := Finset.Ico (n + q + 1) (n + q + 1 + r)
  let sC₁ := Finset.Ico (n + q + 1) (n + q + 1 + (r + 1))
  have cA : sA.card = n := by simp [sA]
  have cB₀ : sB₀.card = q := by simp [sB₀]
  have cB₁ : sB₁.card = q + 1 := by simp [sB₁, add_assoc]
  have cC₀ : sC₀.card = r := by simp [sC₀]
  have cC₁ : sC₁.card = r + 1 := by simp [sC₁]
  have nA : sA.Nonempty := Finset.card_pos.1 (by omega)
  have nB₁ : sB₁.Nonempty := Finset.card_pos.1 (by omega)
  have nC₁ : sC₁.Nonempty := Finset.card_pos.1 (by omega)
  have dAB₀ : Disjoint sA sB₀ := Finset.Ico_disjoint_Ico_consecutive _ _ _
  have dAB₁ : Disjoint sA sB₁ := Finset.Ico_disjoint_Ico_consecutive _ _ _
  have dd : ∀ a b c d : ℕ, b ≤ c → Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
    intro a b c d h
    refine Finset.disjoint_left.2 fun i hi hj => ?_
    rw [Finset.mem_Ico] at hi hj
    omega
  have dAC₀ : Disjoint sA sC₀ := dd _ _ _ _ (by omega)
  have dAC₁ : Disjoint sA sC₁ := dd _ _ _ _ (by omega)
  have dB₀C₀ : Disjoint sB₀ sC₀ := dd _ _ _ _ (by omega)
  have dB₀C₁ : Disjoint sB₀ sC₁ := dd _ _ _ _ (by omega)
  have dB₁C₀ : Disjoint sB₁ sC₀ := dd _ _ _ _ (by omega)
  have dB₁C₁ : Disjoint sB₁ sC₁ := dd _ _ _ _ (by omega)
  have dK := fun {s t : Finset ℕ} (h : Disjoint s t) => disjoint_copyUnion hK h
  -- `A` consists of exactly `n` parts
  have hAA : SameStrength ρ A (copyUnion K sA) := by
    have d1 : Disjoint sA {n} := by simp [sA]
    have h3 := hval d1 (by simp)
    rw [cA, copyUnion, copyUnion, Finset.singleton_biUnion, Finset.card_singleton,
      Nat.cast_one] at h3
    refine hG.sameStrength hA (hne _ nA) (h0 n) (Finset.disjoint_union_right.2 ⟨hKA n, ?_⟩) ?_
    · have := (dK d1).symm
      rwa [copyUnion, Finset.singleton_biUnion] at this
    · refine Eq.trans ?_ h3.symm
      rw [← hAE]
      have e1 := share_add ρ (hKA n) (h0 n)
      have e2 := share_add ρ hEd.1 hE
      have e3 := h1 n A hA (Finset.disjoint_union_right.2 ⟨hEd.1.symm, (hKA n).symm⟩)
      linarith
  -- the six comparisons
  have a_up : share ρ A B ≤ n / (n + q) := by
    have := share_mono (C' := copyUnion K sB₀) hB (hne _ nA) hAB (dK dAB₀) (hcu _ hKB)
      hAA.weakerEq (hq0 _ cB₀)
    rwa [hval dAB₀ (nA.mono Finset.subset_union_left), cA, cB₀] at this
  have a_lo : n / (n + (q + 1 : ℕ)) ≤ share ρ A B := by
    have := share_mono (hne _ nB₁) hA (dK dAB₁) hAB (hcu _ hKA).symm hAA.symm.weakerEq
      (hq1 _ cB₁)
    rwa [hval dAB₁ (nA.mono Finset.subset_union_left), cA, cB₁] at this
  have nBC : (B ∪ C).Nonempty := hB.mono Finset.subset_union_left
  have nAC : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have dA' : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  have dB' : Disjoint B (A ∪ C) := Finset.disjoint_union_right.2 ⟨hAB.symm, hBC⟩
  have a'_up : share ρ A (B ∪ C) ≤ n / (n + (q + r : ℕ)) := by
    have := share_mono (C' := copyUnion K sB₀ ∪ copyUnion K sC₀) nBC (hne _ nA) dA'
      (Finset.disjoint_union_right.2 ⟨dK dAB₀, dK dAC₀⟩)
      (Finset.disjoint_union_right.2 ⟨hcu _ hKB, hcu _ hKC⟩) hAA.weakerEq
      ((hq0 _ cB₀).union_union hG hR hB hC (dK dB₀C₀) (hcu _ hKB).symm hBC (hr0 _ cC₀))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₀, dAC₀⟩)
      (nA.mono Finset.subset_union_left), Finset.card_union_of_disjoint dB₀C₀, cA, cB₀, cC₀] at this
  have a'_lo : n / (n + (q + 1 + (r + 1) : ℕ)) ≤ share ρ A (B ∪ C) := by
    have := share_mono (C := copyUnion K sB₁ ∪ copyUnion K sC₁)
      ((hne _ nB₁).mono Finset.subset_union_left) hA
      (Finset.disjoint_union_right.2 ⟨dK dAB₁, dK dAC₁⟩) dA'
      (Finset.disjoint_union_right.2 ⟨(hcu _ hKA).symm, (hcu _ hKA).symm⟩) hAA.symm.weakerEq
      ((hq1 _ cB₁).union_union hG hR (hne _ nB₁) (hne _ nC₁) hBC (hcu _ hKC) (dK dB₁C₁)
        (hr1 _ cC₁))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₁, dAC₁⟩)
      (nA.mono Finset.subset_union_left), Finset.card_union_of_disjoint dB₁C₁, cA, cB₁, cC₁] at this
  have b'_up : share ρ B (A ∪ C) ≤ (q + 1 : ℕ) / ((q + 1 : ℕ) + (n + r : ℕ)) := by
    have := share_mono (C' := copyUnion K sA ∪ copyUnion K sC₀) nAC (hne _ nB₁) dB'
      (Finset.disjoint_union_right.2 ⟨(dK dAB₁).symm, dK dB₁C₀⟩)
      (Finset.disjoint_union_right.2 ⟨hcu _ hKA, hcu _ hKC⟩) (hq1 _ cB₁)
      (hAA.symm.weakerEq.union_union hG hR hA hC (dK dAC₀) (hcu _ hKA).symm hAC (hr0 _ cC₀))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₁.symm, dB₁C₀⟩)
      (nB₁.mono Finset.subset_union_left), Finset.card_union_of_disjoint dAC₀, cA, cB₁, cC₀] at this
  have b'_lo : q / (q + (n + (r + 1) : ℕ)) ≤ share ρ B (A ∪ C) := by
    have := share_mono (C := copyUnion K sA ∪ copyUnion K sC₁)
      ((hne _ nA).mono Finset.subset_union_left) hB
      (Finset.disjoint_union_right.2 ⟨(dK dAB₀).symm, dK dB₀C₁⟩) dB'
      (Finset.disjoint_union_right.2 ⟨(hcu _ hKB).symm, (hcu _ hKB).symm⟩) (hq0 _ cB₀)
      (hAA.weakerEq.union_union hG hR (hne _ nA) (hne _ nC₁) hAC (hcu _ hKC) (dK dAC₁)
        (hr1 _ cC₁))
    rwa [hun, hval (Finset.disjoint_union_right.2 ⟨dAB₀.symm, dB₀C₁⟩)
      ((nA.mono Finset.subset_union_left).mono Finset.subset_union_right),
      Finset.card_union_of_disjoint dAC₁, cA, cB₀, cC₁] at this
  have pa := share_pos hG hR hA hB hAB
  have pa' := share_pos hG hR hA nBC dA'
  have hs := share_add ρ hAB hA
  generalize share ρ A B = a at *
  generalize share ρ A (B ∪ C) = a' at *
  generalize share ρ B (A ∪ C) = b' at *
  generalize share ρ B A = b at *
  push_cast at a_up a_lo a'_up a'_lo b'_up b'_lo
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  generalize (q : ℝ) = q at *
  generalize (r : ℝ) = r at *
  generalize (n : ℝ) = n at *
  rw [le_div_iff₀ (by positivity)] at a_up a'_up b'_up
  rw [div_le_iff₀ (by positivity)] at a_lo a'_lo b'_lo
  have f1 : q / n ≤ b / a := by
    rw [div_le_div_iff₀ hn' pa]
    nlinarith
  have f2 : b / a ≤ (q + 1) / n := by
    rw [div_le_div_iff₀ pa hn']
    nlinarith
  have f3 : b' / a' ≤ (q + 2) / n := by
    rw [div_le_div_iff₀ pa' hn']
    have g1 : (n + q + r + 1) * (b' * n) ≤ (n + q + r + 1) * ((q + 2) * a') := by
      have g2 : (q + 1) * n ≤ (q + 1) * (a' * (n + (q + 1 + (r + 1)))) :=
        mul_le_mul_of_nonneg_left a'_lo (by linarith)
      have g3 := mul_le_mul_of_nonneg_right b'_up hn'.le
      have g4 : 0 ≤ a' * (n + r) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left g1 (by positivity)
  have f4 : (q - 1) / n ≤ b' / a' := by
    rw [div_le_div_iff₀ hn' pa']
    have g1 : (n + q + r + 1) * ((q - 1) * a') ≤ (n + q + r + 1) * (b' * n) := by
      have g2 : q * (a' * (n + (q + r))) ≤ q * n := mul_le_mul_of_nonneg_left a'_up q0
      have g3 := mul_le_mul_of_nonneg_right b'_lo hn'.le
      have g4 : 0 ≤ a' * (n + r + 1) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left g1 (by positivity)
  have e1 : (q + 2) / n = q / n + 2 / n := add_div _ _ _
  have e2 : (q + 1) / n = (q - 1) / n + 2 / n := by rw [← add_div]; congr 1; ring
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 3.8, the axiom implies the Luce model** (Gul, Natenzon and Pesendorfer; Strzalecki,
p. 31), under our richness condition `IsRich`. -/
theorem theorem_3_8_sufficiency (hR : IsRich ρ) (hG : GNPIIA ρ) : ∃ w, IsLuceRep w ρ := by
  have hsing : ∀ (x : X) (C : Finset X), share ρ {x} C = ρ.P (insert x C) x := fun x C => by
    rw [share, chosenFrom, Finset.sum_singleton]
    rfl
  have hpos : Positivity ρ := by
    intro A x hx
    rcases (A.erase x).eq_empty_or_nonempty with h | h
    · have h1 : A = {x} := by
        rw [← Finset.insert_erase hx, h]
        rfl
      rw [h1, ρ.singleton]
      exact one_pos
    · have h1 := share_pos hG hR (Finset.singleton_nonempty x) h (by simp)
      rwa [hsing, Finset.insert_erase hx] at h1
  suffices h : ρ.LIIA by
    obtain ⟨w, hw⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).2 ⟨h, hpos⟩
    exact ⟨w, (isLuceRep_iff w ρ).2 hw⟩
  intro M x hx y hy
  by_cases hxy : x = y
  · subst hxy
    ring
  rcases ((M.erase x).erase y).eq_empty_or_nonempty with h | h
  · have h1 : M = {x, y} := by
      rw [← Finset.insert_erase hx, ← Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩), h]
      rfl
    rw [h1]
  · set C := (M.erase x).erase y
    have hM : M = insert x (insert y C) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩), Finset.insert_erase hx]
    have hxC : x ∉ C := by simp [C]
    have hyC : y ∉ C := by simp [C]
    have h1 : share ρ {y} ({x} ∪ C) / share ρ {x} ({y} ∪ C) =
        share ρ {y} {x} / share ρ {x} {y} := by
      refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
      refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ratio_bound hG hR (Finset.singleton_nonempty x) (Finset.singleton_nonempty y) h
        (Finset.disjoint_singleton.2 hxy) (Finset.disjoint_singleton_left.2 hxC)
        (Finset.disjoint_singleton_left.2 hyC) hn
    simp only [hsing, ← Finset.insert_eq] at h1
    rw [Finset.insert_comm y x, ← hM, Finset.pair_comm y x,
      div_eq_div_iff (hpos _ _ hx).ne' (hpos _ _ (by simp)).ne'] at h1
    linarith

/-- **Theorem 3.8** (Gul, Natenzon and Pesendorfer; Strzalecki, p. 31), with our own richness
condition `IsRich`: for a rich stochastic choice function the axiom of Gul, Natenzon and Pesendorfer
holds iff `ρ` has a Luce representation. -/
theorem theorem_3_8 (hR : IsRich ρ) : GNPIIA ρ ↔ ∃ w, IsLuceRep w ρ :=
  ⟨theorem_3_8_sufficiency hR, fun ⟨_, hw⟩ => theorem_3_8_necessity hw⟩

omit [DecidableEq X] in
open Classical in
/-- **Rich Luce models exist**: `X = ℕ × ℝ₊₊` with `w(n, r) = r`. -/
theorem theorem_3_8_instance : ∃ ρ : SCF (ℕ × {r : ℝ // 0 < r}),
    IsLuceRep (fun x => x.2.1) ρ ∧ IsRich ρ ∧ GNPIIA ρ := by
  have hw : ∀ x : ℕ × {r : ℝ // 0 < r}, 0 < x.2.1 := fun x => x.2.2
  have hL : IsLuceRep (fun x : ℕ × {r : ℝ // 0 < r} => x.2.1)
      (CE.StochasticChoice.luceSystem _ hw) :=
    (isLuceRep_iff _ _).2 (CE.StochasticChoice.luceSystem_index _ hw)
  refine ⟨_, hL, fun A F δ hA h0 h1 => ?_, theorem_3_8_necessity hL⟩
  have hs : 0 < ∑ x ∈ A, x.2.1 := Finset.sum_pos (fun x _ => hw x) hA
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ((A ∪ F).image Prod.fst)
  have hr : 0 < (∑ x ∈ A, x.2.1) * (1 - δ) / δ := div_pos (mul_pos hs (by linarith)) h0
  have hd : Disjoint {(n, ⟨_, hr⟩)} (A ∪ F) :=
    Finset.disjoint_singleton_left.2 fun h => hn (Finset.mem_image_of_mem Prod.fst h)
  refine ⟨{(n, ⟨_, hr⟩)}, Finset.singleton_nonempty _, hd, ?_⟩
  rw [hL.share (Finset.disjoint_union_right.1 hd).1.symm, Finset.sum_singleton]
  field_simp
  ring

omit [DecidableEq X] in
/-- **Some richness is needed in Theorem 3.8**: on two alternatives the axiom is empty, and the
choice function that always takes the second one satisfies it but has no Luce representation. -/
theorem theorem_3_8_richness_needed : ∃ ρ : SCF (Fin 2), GNPIIA ρ ∧ ¬ ∃ w, IsLuceRep w ρ := by
  refine ⟨CE.StochasticChoice.deterministicPair, fun A B C D hA hB hC hD hd h => ?_, ?_⟩
  · have key : ∀ A B C D : Finset (Fin 2), A.Nonempty → B.Nonempty → C.Nonempty →
        Disjoint (A ∪ B) (C ∪ D) → A = B := by decide
    rw [key A B C D hA hB hC hd]
  · rintro ⟨w, hw⟩
    exact CE.StochasticChoice.claim_7_2_positivity_needed.2 ⟨w, (isLuceRep_iff w _).1 hw⟩

end Strzalecki.LogitMixtures
