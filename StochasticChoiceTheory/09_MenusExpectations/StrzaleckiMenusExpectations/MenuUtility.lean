/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import ChoiceUnderUncertainty.AffineUniqueness
import ChoiceUnderUncertainty.AlternativeRepresentation
import ChoiceUnderUncertainty.MixtureRepresentation
import StrzaleckiMenusExpectations.LotteryMenus

/-!
# Axioms for preferences over menus of lotteries, and a linear utility for menus

Strzalecki, *Stochastic Choice Theory*, Section 8.2.2 (p. 116): Preference for Flexibility
(Axiom 8.4), Menu Independence (8.8) and Archimedean Continuity (8.9) for a preference over
nonempty compact menus of lotteries, and the first half of the proof of Theorem 8.10:

* a menu is indifferent to its convex hull (`indiff_hull`);
* a menu that is worse for every expected utility function is worse (`rel_of_menuMax_le`);
* the preference is represented by a function `V` on menus that is linear in mixtures
  (`exists_linear_value`). This is the theorem of von Neumann and Morgenstern for mixture spaces, in
  the formalisation of Kreps, *Microeconomic Foundations I* (Propositions 5.4 and 5.11), applied to
  the convex set of the support functions of the menus.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk CE.Foundations

universe u

variable {Z : Type u} [Fintype Z]

/-! ### Axioms -/

/-- **Axiom 8.4, Preference for Flexibility** (Strzalecki, p. 115), for menus of lotteries: if
`A ⊇ B`, then `A ≽ B`. -/
def FlexibilityLM (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∀ A B : LotteryMenu Z, B.1 ⊆ A.1 → R A B

/-- **Axiom 8.8, Menu Independence** (Strzalecki, p. 116): if `A ≻ B`, then
`a A + (1 - a) C ≻ a B + (1 - a) C` for all menus `C` and all `a ∈ (0, 1]`. -/
def MenuIndependence (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∀ A B : LotteryMenu Z, StrictPart R A B → ∀ (C : LotteryMenu Z) (a : unitInterval),
    0 < (a : ℝ) → StrictPart R (mixLM a A C) (mixLM a B C)

/-- **Axiom 8.9, Archimedean Continuity** (Strzalecki, p. 116): if `A ≻ B ≻ C`, then there are
`a, b ∈ (0, 1)` with `a A + (1 - a) C ≻ B ≻ b A + (1 - b) C`. -/
def MenuArchimedean (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∀ A B C : LotteryMenu Z, StrictPart R A B → StrictPart R B C →
    ∃ a b : unitInterval, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ (0 < (b : ℝ) ∧ (b : ℝ) < 1) ∧
      StrictPart R (mixLM a A C) B ∧ StrictPart R B (mixLM b A C)

variable {R : LotteryMenu Z → LotteryMenu Z → Prop}

/-! ### Convex hulls -/

/-- **A menu is indifferent to its convex hull.** If `co A ≻ A`, then Independence with the common
menu `co A` gives `co A = ε co A + (1 - ε) co A ≻ ε A + (1 - ε) co A = co A`. -/
theorem indiff_hull [Nonempty Z] (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) (A : LotteryMenu Z) : IndiffPart R A (hullLM A) := by
  have h3 : R (hullLM A) A := h1 _ _ (subset_hullLM A)
  refine ⟨?_, h3⟩
  by_contra hne
  obtain ⟨a, h0, -, h4⟩ := exists_mix_hull (Z := Z)
  have h5 := h2 _ _ ⟨h3, hne⟩ (hullLM A) a h0
  rw [mixLM_hull_self, h4] at h5
  exact h5.2 h5.1

/-- **The comparison of support functions**: if every expected utility function has a larger maximum
on `A` than on `B`, then `A ≽ B`. -/
theorem rel_of_menuMax_le [Nonempty Z] (hR : IsPreference R) (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) {A B : LotteryMenu Z}
    (h : ∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) : R A B :=
  hR.trans _ _ _ (indiff_hull h1 h2 A).1 (h1 _ _ (subset_hull_of_menuMax_le h))

/-! ### The linear utility -/

/-- The support function `u ↦ max_{p ∈ A} E_p u` of a menu. -/
noncomputable def supportFn (A : LotteryMenu Z) : (Z → ℝ) → ℝ := fun u => menuMax (EU u) A

theorem supportFn_mix (a : unitInterval) (A B : LotteryMenu Z) :
    supportFn (mixLM a A B) = (a : ℝ) • supportFn A + (1 - (a : ℝ)) • supportFn B :=
  funext fun u => menuMax_mix u a A B

theorem isConvexSet_supportFn :
    Convexity.IsConvexSet ℝ (Set.range (supportFn (Z := Z))) := by
  refine Convexity.IsConvexSet.of_convexCombPair_mem ?_
  rintro a b ha hb hab _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  rw [Convexity.convexCombPair_eq_sum]
  refine ⟨mixLM ⟨a, ha, by linarith⟩ A B, ?_⟩
  rw [supportFn_mix]
  change a • _ + (1 - a) • _ = _
  rw [← hab, add_sub_cancel_left]

/-- **A linear utility for menus**: a preference over menus of lotteries that satisfies Preference
for Flexibility, Menu Independence and Archimedean Continuity is represented by a function `V` with
`V(a A + (1 - a) B) = a V(A) + (1 - a) V(B)`. -/
theorem exists_linear_value [Nonempty Z] (hR : IsPreference R) (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) (h3 : MenuArchimedean R) : ∃ V : LotteryMenu Z → ℝ,
      (∀ A B, R A B ↔ V B ≤ V A) ∧
      ∀ (a : unitInterval) (A B : LotteryMenu Z), V (mixLM a A B) = a * V A + (1 - a) * V B := by
  let S : Set ((Z → ℝ) → ℝ) := Set.range (supportFn (Z := Z))
  let _ : Convexity.ConvexSpace ℝ S := .subtype S isConvexSet_supportFn
  let e : LotteryMenu Z → S := fun A => ⟨supportFn A, A, rfl⟩
  have he : Function.Surjective e := by
    rintro ⟨_, A, rfl⟩
    exact ⟨A, rfl⟩
  have hmix : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      Kreps.ChoiceUnderUncertainty.Mix a (e A) (e B) = e (mixLM a A B) := by
    intro a A B
    refine Subtype.ext ?_
    rw [Kreps.ChoiceUnderUncertainty.Mix, Convexity.subtypeVal_convexCombPair,
      Convexity.convexCombPair_eq_sum]
    exact (supportFn_mix a A B).symm
  let r : S → S → Prop := fun f g => ∃ A B, e A = f ∧ e B = g ∧ R A B
  have hle : ∀ {A B}, e A = e B → R A B := fun {A B} h =>
    rel_of_menuMax_le hR h1 h2 fun u => (congrFun (congrArg Subtype.val h) u).ge
  have hr : ∀ A B, r (e A) (e B) ↔ R A B := by
    intro A B
    constructor
    · rintro ⟨A', B', hA, hB, h⟩
      exact hR.trans _ _ _ (hR.trans _ _ _ (hle hA.symm) h) (hle hB)
    · exact fun h => ⟨A, B, rfl, rfl, h⟩
  have hs : ∀ A B, Kreps.ChoiceUnderUncertainty.Strict r (e A) (e B) ↔ StrictPart R A B :=
    fun A B => and_congr (hr A B) (not_congr (hr B A))
  have hrat : Kreps.ChoicePreferenceUtility.Rational r := by
    constructor
    · intro f g
      obtain ⟨A, rfl⟩ := he f
      obtain ⟨B, rfl⟩ := he g
      rw [hr, hr]
      exact hR.complete A B
    · intro f g k
      obtain ⟨A, rfl⟩ := he f
      obtain ⟨B, rfl⟩ := he g
      obtain ⟨C, rfl⟩ := he k
      rw [hr, hr, hr]
      exact hR.trans A B C
  have hax := (Kreps.ChoiceUnderUncertainty.proposition_5_11 hrat).2 ⟨by
    intro f g hfg a h0 _ k
    obtain ⟨A, rfl⟩ := he f
    obtain ⟨B, rfl⟩ := he g
    obtain ⟨C, rfl⟩ := he k
    rw [hmix, hmix, hs]
    exact h2 A B ((hs A B).1 hfg) C a h0, by
    intro f g k hfg hgk
    obtain ⟨A, rfl⟩ := he f
    obtain ⟨B, rfl⟩ := he g
    obtain ⟨C, rfl⟩ := he k
    obtain ⟨a, b, ha, hb, h4, h5⟩ := h3 A B C ((hs A B).1 hfg) ((hs B C).1 hgk)
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · rw [hmix, hs]
      exact h4
    · rw [hmix, hs]
      exact h5⟩
  obtain ⟨V, hV, hV'⟩ := Kreps.ChoiceUnderUncertainty.proposition_5_4.1 ⟨hrat, hax.1, hax.2⟩
  exact ⟨fun A => V (e A), fun A B => (hr A B).symm.trans (hV _ _), fun a A B => by
    change V (e _) = _
    rw [← hmix]
    exact hV' a _ _⟩

/-- Two linear utilities for the same preference over menus are positive affine transformations of
each other. -/
theorem linear_value_unique [Nonempty Z] {V W : LotteryMenu Z → ℝ}
    (hV : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      V (mixLM a A B) = a * V A + (1 - a) * V B)
    (hW : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      W (mixLM a A B) = a * W A + (1 - a) * W B)
    (hVs : ∀ A B, supportFn A = supportFn B → V A = V B)
    (h : ∀ A B, V A ≤ V B ↔ W A ≤ W B) : ∃ c > 0, ∃ d : ℝ, ∀ A, W A = c * V A + d := by
  have hWs : ∀ A B, supportFn A = supportFn B → W A = W B := fun A B he =>
    le_antisymm ((h A B).1 (hVs A B he).le) ((h B A).1 (hVs A B he).ge)
  let S : Set ((Z → ℝ) → ℝ) := Set.range (supportFn (Z := Z))
  let _ : Convexity.ConvexSpace ℝ S := .subtype S isConvexSet_supportFn
  let e : LotteryMenu Z → S := fun A => ⟨supportFn A, A, rfl⟩
  have he : Function.Surjective e := by
    rintro ⟨_, A, rfl⟩
    exact ⟨A, rfl⟩
  have hmix : ∀ (a : unitInterval) (A B : LotteryMenu Z),
      Kreps.ChoiceUnderUncertainty.Mix a (e A) (e B) = e (mixLM a A B) := by
    intro a A B
    refine Subtype.ext ?_
    rw [Kreps.ChoiceUnderUncertainty.Mix, Convexity.subtypeVal_convexCombPair,
      Convexity.convexCombPair_eq_sum]
    exact (supportFn_mix a A B).symm
  choose s hs using he
  have hVe : ∀ A, V (s (e A)) = V A := fun A => hVs _ _ (congrArg Subtype.val (hs (e A)))
  have hWe : ∀ A, W (s (e A)) = W A := fun A => hWs _ _ (congrArg Subtype.val (hs (e A)))
  obtain ⟨c, hc, d, h1⟩ := Kreps.ChoiceUnderUncertainty.affineInMix_unique
    (u := fun f => V (s f)) (v := fun f => W (s f))
    (fun a f g => by
      obtain ⟨A, rfl⟩ : ∃ A, e A = f := ⟨s f, hs f⟩
      obtain ⟨B, rfl⟩ : ∃ B, e B = g := ⟨s g, hs g⟩
      simp only [hmix, hVe, hV])
    (fun a f g => by
      obtain ⟨A, rfl⟩ : ∃ A, e A = f := ⟨s f, hs f⟩
      obtain ⟨B, rfl⟩ : ∃ B, e B = g := ⟨s g, hs g⟩
      simp only [hmix, hWe, hW])
    fun f g => h _ _
  exact ⟨c, hc, d, fun A => by
    have := h1 (e A)
    simp only [hVe, hWe] at this
    exact this⟩

end Strzalecki.MenusExpectations
