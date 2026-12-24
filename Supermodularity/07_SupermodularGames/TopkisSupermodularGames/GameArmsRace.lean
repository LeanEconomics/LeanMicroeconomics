/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.ConvexComposition
import TopkisSupermodularGames.GameTools

/-!
# The arms race game

Topkis, *Supermodularity and Complementarity*, Section 4.4.4 (pp. 200-201).

Country `i` chooses an arms level `xᵢ` in `Tᵢ ⊆ ℝ`, and `S = ×ᵢ Tᵢ`. The payoff functions are
arbitrary functions `fᵢ` such that `fᵢ(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, x₋ᵢ)`. The game
is `Game.box T f`.

The book calls the least equilibrium point desirable but states no comparison of payoffs. It is
proved here that each country prefers the least equilibrium point if its payoff decreases with the
arms of the other countries (`claim_4_4_4_least_preferred`).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι]

/-- **Arms race game** (Topkis, p. 200): if `fᵢ(yᵢ, x₋ᵢ)` has increasing differences in
`(yᵢ, x₋ᵢ)`, then the game is supermodular. The sets `Tᵢ` are arbitrary subsets of `ℝ`. -/
theorem claim_4_4_4_supermodular {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) : (Game.box T f).IsSupermodular :=
  box_supermodular (fun i => example_2_2_5_a (T i)) (fun _ _ _ => (example_2_6_2_a _ _).1) hd

/-- The arms race game has an equilibrium point, and a greatest and a least one, if the sets `Tᵢ`
are nonempty and compact and `fᵢ(yᵢ, x₋ᵢ)` is upper semicontinuous in `yᵢ` (Topkis, p. 200). -/
theorem claim_4_4_4_equilibria [Finite ι] {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) (hne : ∀ i, (T i).Nonempty)
    (hc : ∀ i, IsCompact (T i)) (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).HasExtremeEquilibria :=
  box_equilibria (claim_4_4_4_supermodular hd) hne hc husc

/-- If the payoff of each country decreases with the arms of the other countries, then each country
prefers the least equilibrium point to every other equilibrium point. -/
theorem claim_4_4_4_least_preferred {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → x ≤ z → f i z ≤ f i x)
    {l e : ι → ℝ} (hl : IsLeast {x | (Game.box T f).IsEquilibrium x} l)
    (he : (Game.box T f).IsEquilibrium e) (i : ι) : f i e ≤ f i l :=
  (equilibrium_preferred hl.1 he (hl.2 he)).1 hf i

/-- Conditions for the arms levels in the greatest (least) equilibrium point to increase as
countries enter the arms race (Topkis, p. 200): a country that has not entered has its least arms
level. -/
theorem claim_4_4_4_entry [Finite ι] {T : ι → Set ℝ} {f : ι → (ι → ℝ) → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) (hne : ∀ i, (T i).Nonempty)
    (hc : ∀ i, IsCompact (T i)) (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).EntryMonotone :=
  box_entry (claim_4_4_4_supermodular hd) hne hc husc

/-- **Arms race game with a parameter** (Topkis, p. 201): if also `fᵢᵗ(yᵢ, x₋ᵢ)` has increasing
differences in `(yᵢ, t)`, then the greatest (least) equilibrium point increases with `t`. -/
theorem claim_4_4_4_parametric [Finite ι] {τ : Type*} [PartialOrder τ] {T : ι → Set ℝ}
    {f : τ → ι → (ι → ℝ) → ℝ} (hd : ∀ t i, IncreasingDiffOthers T (f t i) i)
    (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ t i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f t i (Function.update x i y)) (T i))
    (hdt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => f t i (Function.update x i y)) (T i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => Game.box T (f t) :=
  box_parametric (fun t => claim_4_4_4_supermodular (hd t)) hne hc husc hdt

/-! ### The model of Milgrom and Roberts -/

/-- For a concave function `g` on the line, `g(y - x)` has increasing differences in `(y, x)`
(Lemma 2.6.2(b)). -/
theorem concave_sub_increasingDiff {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {a b x z : ℝ}
    (hab : a ≤ b) (hxz : x ≤ z) : g (b - x) - g (a - x) ≤ g (b - z) - g (a - z) := by
  have := convexOn_increment hg.neg (p := a - z) (q := a - x) (d := b - a) trivial trivial
    (by linarith) (by linarith)
  simp only [Pi.neg_apply, show a - z + (b - a) = b - z by ring,
    show a - x + (b - a) = b - x by ring] at this
  linarith

/-- The payoff functions of the model of Milgrom and Roberts with two countries (Topkis, p. 200):
`fᵢ(x) = gᵢ(xᵢ - x₋ᵢ) - cᵢ(xᵢ)`. For `i` in `Fin 2` the other country is `1 - i`. -/
def armsPayoff (g c : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  g i (x i - x (1 - i)) - c i (x i)

/-- The payoff after a change of the own arms level. -/
theorem armsPayoff_update (g c : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) (y : ℝ) :
    armsPayoff g c i (Function.update x i y) = g i (y - x (1 - i)) - c i y := by
  have h : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  simp [armsPayoff, h]

/-- The model of Milgrom and Roberts is a special case of the arms race game (Topkis, p. 200): if
each `gᵢ` is concave, then the payoffs have increasing differences, and the game is supermodular.
The cost functions are arbitrary. -/
theorem claim_4_4_4_milgrom_roberts (T : Fin 2 → Set ℝ) {g : Fin 2 → ℝ → ℝ} (c : Fin 2 → ℝ → ℝ)
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) :
    (∀ i, IncreasingDiffOthers T (armsPayoff g c i) i) ∧
      (Game.box T (armsPayoff g c)).IsSupermodular := by
  have hd : ∀ i, IncreasingDiffOthers T (armsPayoff g c i) i := by
    intro i a _ b _ hab x _ z _ hxz
    have h : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    simp only [armsPayoff_update]
    have := concave_sub_increasingDiff (hg i) hab (hxz _ h)
    linarith
  exact ⟨hd, claim_4_4_4_supermodular hd⟩

/-- An instance with more than one equilibrium point: arms levels in `[0, 1]`, `g(z) = -z²` and no
cost. The equilibrium points are the pairs of equal arms levels; the least one is `(0, 0)` and the
greatest one is `(1, 1)`. -/
theorem claim_4_4_4_instance :
    let G := Game.box (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
      (armsPayoff (fun _ z => -z ^ 2) fun _ _ => 0)
    G.IsSupermodular ∧ {x | G.IsEquilibrium x} = {x | x 0 = x 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1} ∧
      IsLeast {x | G.IsEquilibrium x} (fun _ => 0) ∧
      IsGreatest {x | G.IsEquilibrium x} fun _ => 1 := by
  intro G
  have hg : ConcaveOn ℝ Set.univ fun z : ℝ => -z ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).neg
  have hu : ∀ i x y, G.f i (Function.update x i y) = -(y - x (1 - i)) ^ 2 := fun i x y => by
    simpa using armsPayoff_update (fun _ z => -z ^ 2) (fun _ _ => 0) i x y
  have hs : ∀ i x, G.f i x = -(x i - x (1 - i)) ^ 2 := fun i x => by simp [G, armsPayoff]
  have hE : {x | G.IsEquilibrium x} = {x | x 0 = x 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have h1 := h 0 (x 1) (box_update hx (hx 1 trivial))
      rw [hu, hs] at h1
      simp only [sub_zero, sub_self] at h1
      refine ⟨?_, hx 0 trivial⟩
      have h2 : (x 0 - x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1)]
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h2]
    · rintro ⟨h1, h2⟩
      refine ⟨fun i _ => ?_, fun i y _ => ?_⟩
      · fin_cases i
        · exact h2
        · exact h1 ▸ h2
      · have h3 : x i - x (1 - i) = 0 := by fin_cases i <;> simp [h1]
        rw [hu, hs, h3]
        nlinarith [sq_nonneg (y - x (1 - i))]
  refine ⟨(claim_4_4_4_milgrom_roberts _ _ fun _ => hg).2, hE, ?_, ?_⟩
  · rw [hE]
    refine ⟨⟨rfl, by simp⟩, fun x hx i => ?_⟩
    fin_cases i
    · exact hx.2.1
    · exact hx.1 ▸ hx.2.1
  · rw [hE]
    refine ⟨⟨rfl, by simp⟩, fun x hx i => ?_⟩
    fin_cases i
    · exact hx.2.2
    · exact hx.1 ▸ hx.2.2

end Topkis.SupermodularGames
