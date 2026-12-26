/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.Acts
import Mathlib.Data.Fintype.Lattice

/-!
# Certainty equivalents of acts

Gilboa, *Theory of Decision under Uncertainty*, Section 16.4 (pp. 215-216).

Suppose that a preference over acts satisfies AA1, AA2 and AA4, that some act is strictly better
than another one, and that expected utility represents the ranking of constant acts. Then every
act is indifferent to a constant act, and the utility of this constant act represents the whole
preference. Independence is not used, so the module applies to every theory in this set-up that
keeps these axioms.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S X : Type*} {R : Act S X → Act S X → Prop} {u : X → ℝ}

/-- With no states there is only one act, so nontriviality implies that there is a state. -/
theorem ActNontrivial.nonempty (h : ActNontrivial R) : Nonempty S := by
  obtain ⟨f, g, hfg⟩ := h
  by_contra hn
  have := not_nonempty_iff.1 hn
  have e : f = g := funext fun s => isEmptyElim s
  subst e
  exact hfg.2 hfg.1

/-- An act with weakly higher expected utility in every state is weakly better. -/
theorem weak_of_utility_le (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {f g : Act S X} (h : ∀ s, utilityOf u g s ≤ utilityOf u f s) : R f g :=
  h4 f g fun s => (hu _ _).2 (h s)

/-- **Every act has a certainty equivalent**: it is indifferent to a constant act. -/
theorem exists_certainty_equivalent [Finite S] [Nonempty S] (h1 : ActWeakOrder R)
    (h2 : ActContinuity R) (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    (f : Act S X) : ∃ P : SimpleLottery X, IndiffPart R f (constAct S P) := by
  have := Fintype.ofFinite S
  obtain ⟨sM, hM⟩ := Finite.exists_max (utilityOf u f)
  obtain ⟨sm, hm⟩ := Finite.exists_min (utilityOf u f)
  let P1 := f sM
  let P2 := f sm
  have h1f : R (constAct S P1) f := weak_of_utility_le h4 hu hM
  have hf2 : R f (constAct S P2) := weak_of_utility_le h4 hu hm
  by_cases hn1 : R f (constAct S P1)
  · exact ⟨P1, hn1, h1f⟩
  by_cases hn2 : R (constAct S P2) f
  · exact ⟨P2, hf2, hn2⟩
  have hlt : ExpectedUtility u P2 < ExpectedUtility u P1 := by
    by_contra hle
    exact hn1 (h1.trans _ _ _ hf2 ((hu _ _).2 (not_lt.1 hle)))
  have hd := sub_pos.2 hlt
  let A : Set ℝ := {x | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, R (constAct S (Mix ⟨x, hx⟩ P1 P2)) f}
  have hA1 : (1 : ℝ) ∈ A := by
    refine ⟨⟨zero_le_one, le_rfl⟩, h1.trans _ _ _ ((hu _ _).2 (le_of_eq ?_)) h1f⟩
    rw [expectedUtility_affine]
    simp
  have hbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  have ha0 : 0 ≤ sInf A := le_csInf ⟨1, hA1⟩ fun x hx => hx.1.1
  have ha1 : sInf A ≤ 1 := csInf_le hbdd hA1
  let a : Weight := ⟨sInf A, ha0, ha1⟩
  have hEU : ∀ b : Weight, ExpectedUtility u (Mix b P1 P2) =
      ExpectedUtility u P2 + b.val * (ExpectedUtility u P1 - ExpectedUtility u P2) := fun b => by
    rw [expectedUtility_affine]
    ring
  refine ⟨Mix a P1 P2, ?_, ?_⟩
  · -- otherwise the mixture is strictly better, and so is one with a smaller weight
    by_contra hn
    obtain ⟨b, -, hb, -, h5, -⟩ := h2 (constAct S (Mix a P1 P2)) f (constAct S P2)
      (h1.complete.strictPart_iff.2 hn) (h1.complete.strictPart_iff.2 hn2)
    rw [mix_constAct] at h5
    have hc : b.val * sInf A ∈ A := by
      refine ⟨⟨mul_nonneg b.2.1 ha0,
        (mul_le_mul b.2.2 ha1 ha0 zero_le_one).trans_eq (one_mul 1)⟩,
        h1.trans _ _ _ ((hu _ _).2 (le_of_eq ?_)) h5.1⟩
      rw [expectedUtility_affine u b, hEU, hEU]
      change _ = _ + b.val * sInf A * _
      ring
    have h6 := csInf_le hbdd hc
    have h7 : sInf A = 0 := by
      by_contra h0
      have : 0 < sInf A := lt_of_le_of_ne ha0 (Ne.symm h0)
      nlinarith [hb.2]
    refine hn (h1.trans _ _ _ hf2 ((hu _ _).2 (le_of_eq ?_)))
    rw [hEU]
    change _ + sInf A * _ = _
    rw [h7]
    ring
  · -- otherwise the mixture is strictly worse, and so is one with a larger weight
    by_contra hn
    obtain ⟨-, b, -, hb, -, h5⟩ := h2 (constAct S P1) f (constAct S (Mix a P1 P2))
      (h1.complete.strictPart_iff.2 hn1) (h1.complete.strictPart_iff.2 hn)
    rw [mix_constAct] at h5
    have h6 : b.val + (1 - b.val) * sInf A ≤ sInf A := by
      refine le_csInf ⟨1, hA1⟩ fun x hx => ?_
      obtain ⟨hx, hxf⟩ := hx
      have h7 := (hu _ _).1 (h1.trans _ _ _ hxf h5.1)
      rw [expectedUtility_affine u b, hEU, hEU] at h7
      change _ + (1 - b.val) * (_ + sInf A * _) ≤ _ + x * _ at h7
      by_contra hlt'
      have h8 := mul_lt_mul_of_pos_right (not_le.1 hlt') hd
      linarith
    have h7 : sInf A = 1 := by
      by_contra h0
      have : sInf A < 1 := lt_of_le_of_ne ha1 h0
      nlinarith [hb.1]
    refine hn (h1.trans _ _ _ ((hu _ _).2 (le_of_eq ?_)) h1f)
    rw [hEU]
    change _ = _ + sInf A * _
    rw [h7]
    ring

/-- **A utility functional on acts**: under AA1, AA2, AA4 and with expected utility `u` on constant
acts there is a functional on acts that represents the preference, extends expected utility from
constant acts and gives every act the utility of its certainty equivalent. -/
theorem exists_act_functional [Finite S] [Nonempty S] (h1 : ActWeakOrder R)
    (h2 : ActContinuity R) (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    ∃ I : Act S X → ℝ, (∀ f g, R f g ↔ I g ≤ I f) ∧
      (∀ P, I (constAct S P) = ExpectedUtility u P) ∧
      ∀ f, ∃ P, IndiffPart R f (constAct S P) ∧ I f = ExpectedUtility u P := by
  choose c hc using exists_certainty_equivalent h1 h2 h4 hu
  refine ⟨fun f => ExpectedUtility u (c f), fun f g => ?_, fun P => ?_, fun f => ⟨c f, hc f, rfl⟩⟩
  · rw [← hu]
    exact ⟨fun h => h1.trans _ _ _ (hc f).2 (h1.trans _ _ _ h (hc g).1),
      fun h => h1.trans _ _ _ (hc f).1 (h1.trans _ _ _ h (hc g).2)⟩
  · exact le_antisymm ((hu _ _).1 (hc (constAct S P)).1) ((hu _ _).1 (hc (constAct S P)).2)

end Gilboa.ChoquetUtility
