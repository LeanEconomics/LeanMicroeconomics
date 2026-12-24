/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularGames.GameTools

/-!
# The trading partner search game

Topkis, *Supermodularity and Complementarity*, Section 4.4.5 (pp. 201-202).

Firm `i` chooses a level of search `xᵢ` in `Tᵢ ⊆ ℝ`, has the expected return `gᵢ(x)` and the cost
`cᵢ(xᵢ)`. The payoff is `gᵢ(x) - cᵢ(xᵢ)` and `S = ×ᵢ Tᵢ`.

The symmetric model of Milgrom and Roberts, `α xᵢ ∑_{k ≠ i} x_k - c(xᵢ)`, needs `α ≥ 0`, which the
book leaves implicit (`claim_4_4_5_negative_alpha`).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The payoff functions of the trading partner search game (Topkis, p. 201):
`fᵢ(x) = gᵢ(x) - cᵢ(xᵢ)`. -/
def searchPayoff (g : ι → (ι → ℝ) → ℝ) (c : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  g i x - c i (x i)

/-- **Trading partner search game** (Topkis, p. 201): if each `gᵢ(x)` has increasing differences in
`(xᵢ, x₋ᵢ)`, then the game is supermodular. -/
theorem claim_4_4_5_supermodular {T : ι → Set ℝ} {g : ι → (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (g i) i) :
    (Game.box T (searchPayoff g c)).IsSupermodular := by
  refine box_supermodular (fun i => example_2_2_5_a (T i))
    (fun _ _ _ => (example_2_6_2_a _ _).1) fun i a ha b hb hab x hx z hz hxz => ?_
  have := hd i a ha b hb hab x hx z hz hxz
  simp only [searchPayoff, Function.update_self]
  linarith

/-- The payoffs are upper semicontinuous in the own level of search. -/
theorem searchPayoff_usc {T : ι → Set ℝ} {g : ι → (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ}
    (hg : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => g i (Function.update x i y)) (T i))
    (hc : ∀ i, LowerSemicontinuousOn (c i) (T i)) : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => searchPayoff g c i (Function.update x i y)) (T i) := by
  intro i x hx
  simpa [searchPayoff, sub_eq_add_neg] using (hg i x hx).add (usc_neg (hc i))

/-- Conditions for the level of search of each firm in the greatest (least) equilibrium point to
increase as firms enter the economy (Topkis, p. 201): a firm that has not entered has its least
level of search. The equilibrium points for all sets of firms exist. -/
theorem claim_4_4_5_entry [Finite ι] {T : ι → Set ℝ} {g : ι → (ι → ℝ) → ℝ} {c : ι → ℝ → ℝ}
    (hd : ∀ i, IncreasingDiffOthers T (g i) i) (hne : ∀ i, (T i).Nonempty)
    (hT : ∀ i, IsCompact (T i)) (hg : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => g i (Function.update x i y)) (T i))
    (hc : ∀ i, LowerSemicontinuousOn (c i) (T i)) :
    (Game.box T (searchPayoff g c)).EntryMonotone :=
  box_entry (claim_4_4_5_supermodular hd) hne hT (searchPayoff_usc hg hc)

/-- The parameterized payoffs have increasing differences in `(xᵢ, t)` (Topkis, p. 202). -/
theorem claim_4_4_5_increasing_differences {τ : Type*} [Preorder τ] {T : ι → Set ℝ}
    {g : τ → ι → (ι → ℝ) → ℝ} {c : τ → ι → ℝ → ℝ}
    (hgt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => g t i (Function.update x i y)) (T i ×ˢ Set.univ))
    (hct : ∀ i, DecreasingDiffOn (fun y t => c t i y) (T i ×ˢ Set.univ)) :
    ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => searchPayoff (g t) (c t) i (Function.update x i y)) (T i ×ˢ Set.univ) := by
  intro i x hx a b s t hab hst h1 h2 h3 h4
  have k1 := hgt i x hx hab hst h1 h2 h3 h4
  have k2 := hct i hab hst h1 h2 h3 h4
  simp only [searchPayoff, Function.update_self] at k1 k2 ⊢
  linarith

/-- **Trading partner search game with a parameter** (Topkis, pp. 201-202): the greatest (least)
equilibrium point for each `t` exists and increases with `t`. -/
theorem claim_4_4_5_parametric [Finite ι] {τ : Type*} [PartialOrder τ] {T : ι → Set ℝ}
    {g : τ → ι → (ι → ℝ) → ℝ} {c : τ → ι → ℝ → ℝ}
    (hd : ∀ t i, IncreasingDiffOthers T (g t i) i) (hne : ∀ i, (T i).Nonempty)
    (hT : ∀ i, IsCompact (T i)) (hc : ∀ t i, LowerSemicontinuousOn (c t i) (T i))
    (hg : ∀ t i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => g t i (Function.update x i y)) (T i))
    (hct : ∀ i, DecreasingDiffOn (fun y t => c t i y) (T i ×ˢ Set.univ))
    (hgt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => g t i (Function.update x i y)) (T i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => Game.box T (searchPayoff (g t) (c t)) :=
  box_parametric (fun t => claim_4_4_5_supermodular (hd t)) hne hT
    (fun t => searchPayoff_usc (hg t) (hc t)) (claim_4_4_5_increasing_differences hgt hct)

/-! ### The model of Milgrom and Roberts -/

/-- The return `α xᵢ ∑_{k ≠ i} x_k` in the symmetric model of Milgrom and Roberts
(Topkis, p. 201). -/
def searchReturn [Fintype ι] (α : ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  α * x i * ∑ k ∈ Finset.univ.erase i, x k

/-- The return after a change of the own level of search. -/
theorem searchReturn_update [Fintype ι] (α : ℝ) (i : ι) (x : ι → ℝ) (y : ℝ) :
    searchReturn α i (Function.update x i y) =
      α * y * ∑ k ∈ Finset.univ.erase i, x k := by
  rw [searchReturn, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _

/-- The model of Milgrom and Roberts is a special case of the search game (Topkis, p. 201): for
`α ≥ 0` the return has increasing differences in `(xᵢ, x₋ᵢ)`, so the game is supermodular. -/
theorem claim_4_4_5_milgrom_roberts [Fintype ι] (T : ι → Set ℝ) {α : ℝ} (hα : 0 ≤ α)
    (c : ℝ → ℝ) : (∀ i, IncreasingDiffOthers T (searchReturn α i) i) ∧
      (Game.box T (searchPayoff (searchReturn α) fun _ => c)).IsSupermodular := by
  have hd : ∀ i, IncreasingDiffOthers T (searchReturn α i) i := by
    intro i a _ b _ hab x _ z _ hxz
    simp only [searchReturn_update]
    have h1 : ∑ k ∈ Finset.univ.erase i, x k ≤ ∑ k ∈ Finset.univ.erase i, z k :=
      Finset.sum_le_sum fun k hk => hxz k (Finset.ne_of_mem_erase hk)
    nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hab)) (sub_nonneg.2 h1)]
  exact ⟨hd, claim_4_4_5_supermodular hd⟩

/-- The condition `α ≥ 0`, which the book does not state, is needed: for `α = -1` and two firms with
levels of search `0` and `1` the game is not supermodular. -/
theorem claim_4_4_5_negative_alpha : ¬ (Game.box (fun _ : Fin 2 => ({0, 1} : Set ℝ))
    (searchPayoff (searchReturn (-1)) fun _ _ => 0)).IsSupermodular := by
  intro h
  have h0 : (fun _ => 0 : Fin 2 → ℝ) ∈ Set.univ.pi fun _ => ({0, 1} : Set ℝ) := fun _ _ => by simp
  have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ Set.univ.pi fun _ => ({0, 1} : Set ℝ) := fun _ _ => by simp
  have := h.increasingDiff 0 0 ⟨_, h0, rfl⟩ 1 ⟨_, h1, rfl⟩ zero_le_one _ (Game.mem_others h0 0)
    _ (Game.mem_others h1 0) fun _ _ => zero_le_one
  simp only [searchPayoff, searchReturn_update, Finset.sum_const] at this
  norm_num at this

/-- An instance of the search game: levels of search in `[0, 1]`, `α = 1` and the cost `y²`. All
hypotheses hold, so there are extreme equilibrium points, and entry of firms raises them. -/
theorem claim_4_4_5_instance [Fintype ι] :
    let G := Game.box (fun _ : ι => Set.Icc (0 : ℝ) 1)
      (searchPayoff (searchReturn 1) fun _ y => y ^ 2)
    G.IsSupermodular ∧ G.HasExtremeEquilibria ∧ G.EntryMonotone := by
  intro G
  have h := claim_4_4_5_milgrom_roberts (fun _ : ι => Set.Icc (0 : ℝ) 1) zero_le_one fun y => y ^ 2
  have hne : ∀ _ : ι, (Set.Icc (0 : ℝ) 1).Nonempty := fun _ => ⟨0, by simp⟩
  have hu : ∀ i : ι, ∀ x ∈ Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1, UpperSemicontinuousOn
      (fun y => searchReturn 1 i (Function.update x i y)) (Set.Icc (0 : ℝ) 1) := by
    intro i x _
    simp only [searchReturn_update]
    exact (by fun_prop : Continuous _).continuousOn.upperSemicontinuousOn
  have hl : ∀ _ : ι, LowerSemicontinuousOn (fun y : ℝ => y ^ 2) (Set.Icc 0 1) := fun _ =>
    (continuous_pow 2).continuousOn.lowerSemicontinuousOn
  exact ⟨h.2, box_equilibria h.2 hne (fun _ => isCompact_Icc) (searchPayoff_usc hu hl),
    claim_4_4_5_entry h.1 hne (fun _ => isCompact_Icc) hu hl⟩

end Topkis.SupermodularGames
