/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.Purification

/-!
# Perturbed two-by-two games: Exercise 42.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.2.4 (pp. 42-43).

* **The perturbations of Exercise 42.1** (`IsDiffPerturbation E L`): `εᵢ(aᵢ, x) - εᵢ(bᵢ, x) = δⁱ`
  for both opponent actions `x`, `δⁱ` with law `Lᵢ` (uniform on `[-1, 1]`: `uniformPM`, with
  `Prob(δ ≥ τ) = tailProb τ`); an instance is `exr421Perturbation`.
* **Equilibria of `G(γε)` are cutoff equilibria.** In every equilibrium, type `δⁱ` of player `i`
  chooses `aᵢ` if `δⁱ > τᵢ = -gᵢ/γ` and `bᵢ` if `δⁱ < τᵢ` (`cutoff_of_isPerturbedEq`), so the
  probabilities of the first actions solve `wᵢ = Prob(δⁱ ≥ -gᵢ(w₋ᵢ)/γ)`
  (`isCutoffFixedPoint_of_isPerturbedEq`); conversely every solution is the profile of an
  equilibrium in which almost every type is strictly optimal (`exists_strictEq_of_cutoff`,
  `exists_strictEq_of_fixedPoint`).
* **Exercise 42.1 (c)** zero game: only `((1/2, 1/2), (1/2, 1/2))` is approachable
  (`exercise_42_1_c`). **(b)**: only `(a₁, a₂)` (`exercise_42_1_b`; for `γ < 1/2` the equilibrium
  of `G(γε)` is unique, `exercise_42_1_b_eq`). **(a)** BoS: all three equilibria are approachable
  (`exercise_42_1_a`; the interior cutoff equilibrium has probabilities of Bach
  `(γ + 2)/(2γ + 3)` and `(γ + 1)/(2γ + 3)`), and the approachable profiles are exactly the
  equilibria (`exercise_42_1_a_iff`).
* **Literal reading** of "each type strictly optimal" makes (a) fail for the mixed equilibrium
  (`exercise_42_1_a_every_type`).
* **Claim 3.2 (h)**: in the zero game every profile is approachable under some perturbation
  (`claim_3_2_h`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function MeasureTheory
open Filter Topology
open scoped ENNReal

/-! ### The uniform distribution on `[-1, 1]` -/

/-- The uniform distribution on `[-1, 1]` (density `1/2` on `[-1, 1]`). -/
noncomputable def uniformPM : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- `Prob(δ ≥ τ)` for `δ` uniform on `[-1, 1]`: `1` for `τ ≤ -1`, `(1 - τ)/2` on `[-1, 1]` and `0`
for `τ ≥ 1`. -/
noncomputable def tailProb (τ : ℝ) : ℝ := max 0 (1 - max τ (-1)) / 2

theorem tailProb_of_le {τ : ℝ} (h : τ ≤ -1) : tailProb τ = 1 := by
  rw [tailProb, max_eq_right h]
  norm_num

theorem tailProb_of_ge {τ : ℝ} (h : 1 ≤ τ) : tailProb τ = 0 := by
  rw [tailProb, max_eq_left (show (-1 : ℝ) ≤ τ by linarith),
    max_eq_left (show 1 - τ ≤ 0 by linarith)]
  norm_num

theorem tailProb_of_mem {τ : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 1) : tailProb τ = (1 - τ) / 2 := by
  rw [tailProb, max_eq_left h1, max_eq_right (by linarith)]

theorem tailProb_nonneg (τ : ℝ) : 0 ≤ tailProb τ :=
  div_nonneg (le_max_left _ _) (by norm_num)

theorem tailProb_le_one (τ : ℝ) : tailProb τ ≤ 1 := by
  rw [tailProb, div_le_one (by norm_num)]
  exact max_le (by norm_num) (by linarith [le_max_right τ (-1)])

/-- `Prob(δ ≥ τ) ≥ 1/2` for `τ ≤ 0`. -/
theorem half_le_tailProb {τ : ℝ} (h : τ ≤ 0) : 1 / 2 ≤ tailProb τ := by
  rw [tailProb, div_le_div_iff_of_pos_right (by norm_num)]
  exact le_max_of_le_right (by linarith [max_le h (by norm_num : (-1 : ℝ) ≤ 0)])

theorem uniformPM_apply {s : Set ℝ} (hs : MeasurableSet s) :
    uniformPM s = 2⁻¹ * volume (s ∩ Set.Icc (-1 : ℝ) 1) := by
  rw [uniformPM, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]

theorem isProbabilityMeasure_uniformPM : IsProbabilityMeasure uniformPM := by
  constructor
  rw [uniformPM_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem uniformPM_singleton (τ : ℝ) : uniformPM {τ} = 0 := by
  rw [uniformPM_apply (measurableSet_singleton τ)]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)

theorem uniformPM_Ici (τ : ℝ) : uniformPM (Set.Ici τ) = ENNReal.ofReal (tailProb τ) := by
  rw [uniformPM_apply measurableSet_Ici]
  have hset : Set.Ici τ ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (max τ (-1)) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, max_le_iff]
    tauto
  rw [hset, Real.volume_Icc, tailProb, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  congr 1
  by_cases h : 0 ≤ 1 - max τ (-1)
  · rw [max_eq_right h]
  · push Not at h
    rw [max_eq_left h.le, ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_zero]

theorem uniformPM_Ioi (τ : ℝ) : uniformPM (Set.Ioi τ) = ENNReal.ofReal (tailProb τ) := by
  rw [← uniformPM_Ici]
  refine le_antisymm (measure_mono Set.Ioi_subset_Ici_self) ?_
  calc uniformPM (Set.Ici τ) = uniformPM ({τ} ∪ Set.Ioi τ) := by
        rw [← Set.insert_eq, Set.Ioi_insert]
    _ ≤ uniformPM {τ} + uniformPM (Set.Ioi τ) := measure_union_le _ _
    _ = uniformPM (Set.Ioi τ) := by rw [uniformPM_singleton, zero_add]

/-- The sandwich: if `S` contains the types with `d > τ` and only types with `d ≥ τ` (up to a
null set), its measure lies between `Prob(d > τ)` and `Prob(d ≥ τ)`. -/
theorem measure_sandwich_of_cutoff {T : Type*} [MeasurableSpace T] (ν : Measure T) {d : T → ℝ}
    (hd : Measurable d) {L : Measure ℝ} (hmap : ν.map d = L) {G : Set T} (hG : ∀ᵐ t ∂ν, t ∈ G)
    {S : Set T} {τ : ℝ} (h1 : ∀ t ∈ G, τ < d t → t ∈ S) (h2 : ∀ t ∈ G, t ∈ S → τ ≤ d t) :
    L (Set.Ioi τ) ≤ ν S ∧ ν S ≤ L (Set.Ici τ) := by
  have hGc : ν Gᶜ = 0 := ae_iff.mp hG
  refine ⟨?_, ?_⟩
  · rw [← hmap, Measure.map_apply hd measurableSet_Ioi, ← measure_inter_conull hGc]
    exact measure_mono fun t ht => h1 t ht.2 ht.1
  · rw [← hmap, Measure.map_apply hd measurableSet_Ici]
    calc ν S ≤ ν (d ⁻¹' Set.Ici τ ∪ Gᶜ) := measure_mono fun t ht => by
          by_cases hg : t ∈ G
          · exact Or.inl (h2 t hg ht)
          · exact Or.inr hg
      _ ≤ ν (d ⁻¹' Set.Ici τ) + ν Gᶜ := measure_union_le _ _
      _ = ν (d ⁻¹' Set.Ici τ) := by rw [hGc, add_zero]

/-! ### Two-by-two games with the perturbations of Exercise 42.1 -/

/-- `δⁱ` read off player `i`'s perturbation vector `t`: `εᵢ(aᵢ, a₋ᵢ) - εᵢ(bᵢ, a₋ᵢ)` (the
difference at the opponent's first action). Action `0` is `aᵢ`, action `1` is `bᵢ`. -/
def pertDelta : Fin 2 → (Profile (fun _ : Fin 2 => Fin 2) → ℝ) → ℝ :=
  ![fun t => t ![0, 0] - t ![1, 0], fun t => t ![0, 0] - t ![0, 1]]

/-- The same difference at the opponent's second action: `εᵢ(aᵢ, b₋ᵢ) - εᵢ(bᵢ, b₋ᵢ)`. -/
def pertDelta' : Fin 2 → (Profile (fun _ : Fin 2 => Fin 2) → ℝ) → ℝ :=
  ![fun t => t ![0, 1] - t ![1, 1], fun t => t ![1, 0] - t ![1, 1]]

theorem measurable_pertDelta (i : Fin 2) : Measurable (pertDelta i) := by
  fin_cases i <;> exact (measurable_pi_apply _).sub (measurable_pi_apply _)

theorem measurable_pertDelta' (i : Fin 2) : Measurable (pertDelta' i) := by
  fin_cases i <;> exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- **Exercise 42.1** (O&R, p. 42). The perturbations of Exercise 42.1 with laws `Lᵢ` of `δⁱ`:
almost surely `ε₁(a₁, x) - ε₁(b₁, x) = δ¹` and `ε₂(x, a₂) - ε₂(x, b₂) = δ²` for both actions `x`
of the opponent, where `δⁱ` has distribution `Lᵢ` (in the exercise, uniform on `[-1, 1]`:
`L = fun _ => uniformPM`). The levels of the `εᵢ(a)` are arbitrary. -/
def IsDiffPerturbation (E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2)
    (L : Fin 2 → Measure ℝ) : Prop :=
  ∀ i, (E.dist i).map (pertDelta i) = L i ∧ ∀ᵐ t ∂E.dist i, pertDelta' i t = pertDelta i t

/-- Player `i`'s gain in `G` from his first action over his second when the opponent plays her
first action with probability `r`: `r (u₁(a₁,a₂) - u₁(b₁,a₂)) + (1 - r) (u₁(a₁,b₂) - u₁(b₁,b₂))`
for player 1, and symmetrically for player 2. -/
def gainOf (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (r : ℝ) : ℝ :=
  if i = 0 then r * (u₁ 0 0 - u₁ 1 0) + (1 - r) * (u₁ 0 1 - u₁ 1 1)
  else r * (u₂ 0 0 - u₂ 0 1) + (1 - r) * (u₂ 1 0 - u₂ 1 1)

/-- An element of `Fin 2` is `0` or `1`. -/
theorem fin_two_cases (y : Fin 2) : y = 0 ∨ y = 1 := by
  fin_cases y <;> simp

/-- In a two-player table the perturbed game is again a table. -/
theorem perturbedForm_payoffTable (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (t : Profile (fun _ : Fin 2 => Fin 2) → ℝ) :
    perturbedForm (payoffTable u₁ u₂) γ t =
      payoffTable (fun x y => u₁ x y + γ * t ![x, y]) (fun x y => u₂ x y + γ * t ![x, y]) := by
  simp only [perturbedForm, payoffTable]
  congr 1
  funext i a
  have ha : ![a 0, a 1] = a := by
    funext k
    fin_cases k <;> rfl
  rw [ha]
  split_ifs <;> rfl

/-- The payoff difference of a type: in `G(γε)` type `t` of player `i` gains
`gᵢ(r) + γ (r δ + (1 - r) δ')` from his first action over his second, where `r` is the
opponent's probability of her first action and `δ`, `δ'` are the differences of `t`. -/
theorem perturbedTypePayoff_sub (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (t : Profile (fun _ : Fin 2 => Fin 2) → ℝ) (α : MixedProfile fun _ : Fin 2 => Fin 2)
    (i : Fin 2) :
    perturbedTypePayoff (payoffTable u₁ u₂) γ t α i 0 -
        perturbedTypePayoff (payoffTable u₁ u₂) γ t α i 1 =
      gainOf u₁ u₂ i ((α (1 - i)).1 0) + γ * ((α (1 - i)).1 0 * pertDelta i t +
        (1 - (α (1 - i)).1 0) * pertDelta' i t) := by
  rcases fin_two_cases i with rfl | rfl
  · simp only [perturbedTypePayoff, perturbedForm_payoffTable,
      expectedPayoff_payoffTable_dev_zero, Fin.sum_univ_two, mixedStrategy_fin_two_one (α 1)]
    simp [gainOf, pertDelta, pertDelta']
    ring
  · simp only [perturbedTypePayoff, perturbedForm_payoffTable,
      expectedPayoff_payoffTable_dev_one, Fin.sum_univ_two, mixedStrategy_fin_two_one (α 0)]
    simp [gainOf, pertDelta, pertDelta']
    ring

/-- **Exercise 42.1** (O&R, pp. 42-43), equilibrium of `G(γε)`, cutoff form. In every pure
strategy equilibrium of `G(γε)` (`γ > 0`) almost every type of player `i` with
`δⁱ > τᵢ = -gᵢ(r)/γ` chooses `aᵢ` and almost every type with `δⁱ < τᵢ` chooses `bᵢ`; hence the
probability of `aᵢ` lies between `Prob(δⁱ > τᵢ)` and `Prob(δⁱ ≥ τᵢ)`. -/
theorem cutoff_of_isPerturbedEq {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2} {L : Fin 2 → Measure ℝ}
    (hE : IsDiffPerturbation E L) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq (payoffTable u₁ u₂) E γ σ)
    (i : Fin 2) :
    L i (Set.Ioi (-gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ)) ≤
        E.dist i (σ.act i ⁻¹' {0}) ∧
      E.dist i (σ.act i ⁻¹' {0}) ≤
        L i (Set.Ici (-gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ)) := by
  refine measure_sandwich_of_cutoff (E.dist i) (measurable_pertDelta i) (hE i).1
    (G := {t | t ∈ perturbCube _ ∧ pertDelta' i t = pertDelta i t})
    ((E.ae_mem_cube i).and (hE i).2) ?_ ?_
  · rintro t ⟨htc, htd⟩ hlt
    rw [div_lt_iff₀ hγ] at hlt
    rcases fin_two_cases (σ.act i t) with h0 | h1
    · exact h0
    · exfalso
      have hle := h i t htc 0
      rw [h1] at hle
      have hd := perturbedTypePayoff_sub u₁ u₂ γ t (σ.induced E) i
      rw [htd] at hd
      have hring : ∀ r : ℝ, r * pertDelta i t + (1 - r) * pertDelta i t = pertDelta i t :=
        fun r => by ring
      rw [hring] at hd
      nlinarith
  · rintro t ⟨htc, htd⟩ hS
    have hS' : σ.act i t = 0 := hS
    rw [div_le_iff₀ hγ]
    have hle := h i t htc 1
    rw [hS'] at hle
    have hd := perturbedTypePayoff_sub u₁ u₂ γ t (σ.induced E) i
    rw [htd] at hd
    have hring : ∀ r : ℝ, r * pertDelta i t + (1 - r) * pertDelta i t = pertDelta i t :=
      fun r => by ring
    rw [hring] at hd
    nlinarith

/-- The fixed point condition of Exercise 42.1: with `δⁱ` uniform on `[-1, 1]`, the
probabilities `wᵢ` of the first actions satisfy `wᵢ = Prob(δⁱ ≥ -gᵢ(w₋ᵢ)/γ)`. -/
def IsCutoffFixedPoint (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) : Prop :=
  ∀ i, w i = tailProb (-gainOf u₁ u₂ i (w (1 - i)) / γ)

/-- **Exercise 42.1** (O&R, pp. 42-43). With `δⁱ` uniform on `[-1, 1]`, the profile associated
with any pure strategy equilibrium of `G(γε)` (`γ > 0`) is a solution of the cutoff fixed point
condition. -/
theorem isCutoffFixedPoint_of_isPerturbedEq {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq (payoffTable u₁ u₂) E γ σ) :
    IsCutoffFixedPoint u₁ u₂ γ fun i => (σ.induced E i).1 0 := by
  intro i
  obtain ⟨h1, h2⟩ := cutoff_of_isPerturbedEq hE hγ h i
  rw [uniformPM_Ioi] at h1
  rw [uniformPM_Ici] at h2
  change (σ.induced E i).1 0 = _
  rw [PerturbedProfile.induced_apply, le_antisymm h2 h1,
    ENNReal.toReal_ofReal (tailProb_nonneg _)]

/-- The payoff gain from the first action of type `t` of player `i` in `G(γε)` when the
opponent's first action has probability `w (1 - i)`. -/
noncomputable def cutoffGap (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) (i : Fin 2)
    (t : Profile (fun _ : Fin 2 => Fin 2) → ℝ) : ℝ :=
  gainOf u₁ u₂ i (w (1 - i)) +
    γ * (w (1 - i) * pertDelta i t + (1 - w (1 - i)) * pertDelta' i t)

theorem measurable_cutoffGap (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (cutoffGap u₁ u₂ γ w i) :=
  measurable_const.add (measurable_const.mul ((measurable_const.mul (measurable_pertDelta i)).add
    (measurable_const.mul (measurable_pertDelta' i))))

/-- The cutoff (best response) strategies against the target probabilities `w`: type `t` of
player `i` chooses `aᵢ` iff its gain from `aᵢ` is nonnegative. -/
noncomputable def cutoffProfile (u₁ u₂ : Fin 2 → Fin 2 → ℝ) (γ : ℝ) (w : Fin 2 → ℝ) :
    PerturbedProfile (Fin 2) fun _ => Fin 2 where
  act i t := if 0 ≤ cutoffGap u₁ u₂ γ w i t then 0 else 1
  measurableSet_act i x := by
    have hm : Measurable fun t => if 0 ≤ cutoffGap u₁ u₂ γ w i t then (0 : Fin 2) else 1 :=
      Measurable.ite (measurableSet_le measurable_const (measurable_cutoffGap u₁ u₂ γ w i))
        measurable_const measurable_const
    exact hm (measurableSet_singleton x)

/-- **Exercise 42.1** (O&R, pp. 42-43), equilibrium of `G(γε)`, converse. If the target
probabilities `wᵢ` satisfy `wᵢ = Prob(δⁱ ≥ τᵢ)` with `τᵢ = -gᵢ(w₋ᵢ)/γ` and `δⁱ` has no atom at
`τᵢ`, the cutoff strategies form a pure strategy equilibrium of `G(γε)` in which almost every
type's action is strictly optimal, and its associated profile is `w`. -/
theorem exists_strictEq_of_cutoff {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2} {L : Fin 2 → Measure ℝ}
    (hE : IsDiffPerturbation E L) {γ : ℝ} (hγ : 0 < γ) (w : Fin 2 → ℝ)
    (hw : ∀ i, w i = (L i (Set.Ici (-gainOf u₁ u₂ i (w (1 - i)) / γ))).toReal)
    (hat : ∀ i, L i {-gainOf u₁ u₂ i (w (1 - i)) / γ} = 0) :
    IsStrictPerturbedEq (payoffTable u₁ u₂) E γ (cutoffProfile u₁ u₂ γ w) ∧
      ∀ i, ((cutoffProfile u₁ u₂ γ w).induced E i).1 0 = w i := by
  set σ := cutoffProfile u₁ u₂ γ w with hσ
  have hgood : ∀ i t, pertDelta' i t = pertDelta i t →
      cutoffGap u₁ u₂ γ w i t = gainOf u₁ u₂ i (w (1 - i)) + γ * pertDelta i t := by
    intro i t h
    simp only [cutoffGap, h]
    ring
  have hact0 : ∀ i t, 0 ≤ cutoffGap u₁ u₂ γ w i t → σ.act i t = 0 := by
    intro i t h
    simp only [hσ, cutoffProfile, h, ↓reduceIte]
  have hact1 : ∀ i t, ¬0 ≤ cutoffGap u₁ u₂ γ w i t → σ.act i t = 1 := by
    intro i t h
    simp only [hσ, cutoffProfile, h, ↓reduceIte]
  have hind : ∀ i, (σ.induced E i).1 0 = w i := by
    intro i
    obtain ⟨h1, h2⟩ := measure_sandwich_of_cutoff (E.dist i) (measurable_pertDelta i) (hE i).1
      (G := {t | pertDelta' i t = pertDelta i t}) (hE i).2 (S := σ.act i ⁻¹' {0})
      (τ := -gainOf u₁ u₂ i (w (1 - i)) / γ) (fun t ht hlt => by
        rw [div_lt_iff₀ hγ] at hlt
        refine hact0 i t ?_
        rw [hgood i t ht]
        nlinarith) (fun t ht hS => by
        rw [div_le_iff₀ hγ]
        have h0 : 0 ≤ cutoffGap u₁ u₂ γ w i t := by
          by_contra hneg
          have hS' : σ.act i t = 0 := hS
          rw [hact1 i t hneg] at hS'
          exact absurd hS' (by decide)
        rw [hgood i t ht] at h0
        nlinarith)
    have heq : L i (Set.Ici (-gainOf u₁ u₂ i (w (1 - i)) / γ)) ≤
        L i (Set.Ioi (-gainOf u₁ u₂ i (w (1 - i)) / γ)) := by
      calc L i (Set.Ici (-gainOf u₁ u₂ i (w (1 - i)) / γ)) =
            L i ({-gainOf u₁ u₂ i (w (1 - i)) / γ} ∪
              Set.Ioi (-gainOf u₁ u₂ i (w (1 - i)) / γ)) := by
            rw [← Set.insert_eq, Set.Ioi_insert]
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hat i, zero_add]
    rw [PerturbedProfile.induced_apply, le_antisymm h2 (heq.trans h1), hw i]
  have hdiff : ∀ i t, perturbedTypePayoff (payoffTable u₁ u₂) γ t (σ.induced E) i 0 -
      perturbedTypePayoff (payoffTable u₁ u₂) γ t (σ.induced E) i 1 =
        cutoffGap u₁ u₂ γ w i t := by
    intro i t
    rw [perturbedTypePayoff_sub, hind (1 - i)]
    rfl
  refine ⟨⟨fun i t _ x => ?_, fun i => ?_⟩, hind⟩
  · have hd := hdiff i t
    by_cases hg : 0 ≤ cutoffGap u₁ u₂ γ w i t
    · rw [hact0 i t hg]
      rcases fin_two_cases x with rfl | rfl
      · exact le_rfl
      · linarith
    · rw [hact1 i t hg]
      rcases fin_two_cases x with rfl | rfl
      · linarith
      · exact le_rfl
  · have hnull : ∀ᵐ t ∂E.dist i, pertDelta i t ≠ -gainOf u₁ u₂ i (w (1 - i)) / γ := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      have hm := Measure.map_apply (μ := E.dist i) (measurable_pertDelta i)
        (measurableSet_singleton (-gainOf u₁ u₂ i (w (1 - i)) / γ))
      rw [(hE i).1, hat i] at hm
      exact hm.symm
    filter_upwards [(hE i).2, hnull] with t ht hne x hx
    have hd := hdiff i t
    have hg := hgood i t ht
    have hne' : cutoffGap u₁ u₂ γ w i t ≠ 0 := by
      rw [hg]
      intro h0
      apply hne
      rw [eq_div_iff hγ.ne']
      linarith
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have ha := hact1 i t (not_le.mpr hlt)
      rw [ha] at hx ⊢
      rcases fin_two_cases x with rfl | rfl
      · linarith
      · exact absurd rfl hx
    · have ha := hact0 i t hgt.le
      rw [ha] at hx ⊢
      rcases fin_two_cases x with rfl | rfl
      · exact absurd rfl hx
      · linarith

/-- **Exercise 42.1** (O&R, pp. 42-43). With `δⁱ` uniform on `[-1, 1]`, every solution `w` of
the cutoff fixed point condition is the profile associated with a pure strategy equilibrium of
`G(γε)` in which almost every type's action is strictly optimal (the cutoff strategies). -/
theorem exists_strictEq_of_fixedPoint {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ) {w : Fin 2 → ℝ}
    (hw : IsCutoffFixedPoint u₁ u₂ γ w) :
    IsStrictPerturbedEq (payoffTable u₁ u₂) E γ (cutoffProfile u₁ u₂ γ w) ∧
      ∀ i, ((cutoffProfile u₁ u₂ γ w).induced E i).1 0 = w i :=
  exists_strictEq_of_cutoff hE hγ w
    (fun i => by
      simp only [uniformPM_Ici, ENNReal.toReal_ofReal (tailProb_nonneg _)]
      exact hw i)
    fun i => uniformPM_singleton _

/-- The sizes `γₖ = 1/(k+1)` of the perturbations. -/
noncomputable def gammaSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem gammaSeq_pos (k : ℕ) : 0 < gammaSeq k := by
  unfold gammaSeq
  positivity

theorem gammaSeq_le_one (k : ℕ) : gammaSeq k ≤ 1 := by
  unfold gammaSeq
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem tendsto_gammaSeq : Tendsto gammaSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Approachability from fixed points: if `wₖ` solve the cutoff fixed point conditions for
`γₖ > 0`, `γₖ → 0`, and `wₖ` converges to the probabilities of the first actions in `α`, then
`α` is approachable under `ε`. -/
theorem isApproachable_of_fixedPoints {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (γ : ℕ → ℝ) (hγ0 : ∀ k, 0 < γ k)
    (hγ : Tendsto γ atTop (𝓝 0)) (w : ℕ → Fin 2 → ℝ)
    (hw : ∀ k, IsCutoffFixedPoint u₁ u₂ (γ k) (w k)) (α : MixedProfile fun _ : Fin 2 => Fin 2)
    (hα : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 ((α i).1 0))) :
    IsApproachable (payoffTable u₁ u₂) E α := by
  refine ⟨γ, fun k => cutoffProfile u₁ u₂ (γ k) (w k), hγ0, hγ,
    fun k => (exists_strictEq_of_fixedPoint hE (hγ0 k) (hw k)).1, fun i x => ?_⟩
  have hk : ∀ k, ((cutoffProfile u₁ u₂ (γ k) (w k)).induced E i).1 0 = w k i :=
    fun k => (exists_strictEq_of_fixedPoint hE (hγ0 k) (hw k)).2 i
  rcases fin_two_cases x with rfl | rfl
  · simpa only [hk] using hα i
  · simp only [mixedStrategy_fin_two_one, hk]
    exact (hα i).const_sub 1

/-- Fixed points from approachability: an approachable `α` is the limit of solutions of the
cutoff fixed point conditions for some `γₖ > 0`, `γₖ → 0`. -/
theorem fixedPoints_of_isApproachable {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {α : MixedProfile fun _ : Fin 2 => Fin 2}
    (h : IsApproachable (payoffTable u₁ u₂) E α) :
    ∃ γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧ Tendsto γ atTop (𝓝 0) ∧ ∃ w : ℕ → Fin 2 → ℝ,
      (∀ k, IsCutoffFixedPoint u₁ u₂ (γ k) (w k)) ∧
        ∀ i, Tendsto (fun k => w k i) atTop (𝓝 ((α i).1 0)) := by
  obtain ⟨γ, σ, hγ0, hγ, heq, hconv⟩ := h
  exact ⟨γ, hγ0, hγ, fun k i => ((σ k).induced E i).1 0,
    fun k => isCutoffFixedPoint_of_isPerturbedEq hE (hγ0 k) (heq k).1, fun i => hconv i 0⟩

/-! ### The perturbation of Exercise 42.1 exists -/

/-- The perturbation vector with `εᵢ(aᵢ, x) = δ` and `εᵢ(bᵢ, x) = 0`. -/
noncomputable def pertEmbed (i : Fin 2) (δ : ℝ) : Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  fun a => if a i = 0 then δ else 0

theorem measurable_pertEmbed (i : Fin 2) : Measurable (pertEmbed i) := by
  refine measurable_pi_iff.mpr fun a => ?_
  by_cases h : a i = 0
  · simp only [pertEmbed, h, ↓reduceIte]
    exact measurable_id
  · simp only [pertEmbed, h, ↓reduceIte]
    exact measurable_const

theorem pertDelta_pertEmbed (i : Fin 2) (δ : ℝ) :
    pertDelta i (pertEmbed i δ) = δ ∧ pertDelta' i (pertEmbed i δ) = δ := by
  rcases fin_two_cases i with rfl | rfl <;> simp [pertDelta, pertDelta', pertEmbed]

theorem pertEmbed_mem_perturbCube {i : Fin 2} {δ : ℝ} (h : δ ∈ Set.Icc (-1 : ℝ) 1) :
    pertEmbed i δ ∈ perturbCube _ := by
  intro a
  unfold pertEmbed
  split_ifs
  · exact h
  · norm_num

theorem measurableSet_perturbCube : MeasurableSet (perturbCube fun _ : Fin 2 => Fin 2) := by
  have h : perturbCube (fun _ : Fin 2 => Fin 2) = Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
    exact Set.ext fun t => ⟨fun h a _ => h a, fun h a => h a (Set.mem_univ a)⟩
  rw [h]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The perturbation in which `δⁱ` has law `Lᵢ` (concentrated on `[-1, 1]`), with
`εᵢ(aᵢ, x) = δⁱ` and `εᵢ(bᵢ, x) = 0`. -/
noncomputable def diffPerturbation (L : Fin 2 → Measure ℝ) (hL : ∀ i, IsProbabilityMeasure (L i))
    (hLc : ∀ i, ∀ᵐ x ∂L i, x ∈ Set.Icc (-1 : ℝ) 1) :
    HarsanyiPerturbation (Fin 2) fun _ => Fin 2 where
  dist i := (L i).map (pertEmbed i)
  isProbabilityMeasure_dist i :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pertEmbed i).aemeasurable).mpr (hL i)
  ae_mem_cube i := by
    rw [ae_map_iff (measurable_pertEmbed i).aemeasurable (p := fun t => t ∈ perturbCube _)
      measurableSet_perturbCube]
    filter_upwards [hLc i] with x hx
    exact pertEmbed_mem_perturbCube hx

theorem isDiffPerturbation_diffPerturbation (L : Fin 2 → Measure ℝ)
    (hL : ∀ i, IsProbabilityMeasure (L i)) (hLc : ∀ i, ∀ᵐ x ∂L i, x ∈ Set.Icc (-1 : ℝ) 1) :
    IsDiffPerturbation (diffPerturbation L hL hLc) L := by
  intro i
  refine ⟨?_, ?_⟩
  · change ((L i).map (pertEmbed i)).map (pertDelta i) = L i
    rw [Measure.map_map (measurable_pertDelta i) (measurable_pertEmbed i)]
    have h : pertDelta i ∘ pertEmbed i = id := funext fun δ => (pertDelta_pertEmbed i δ).1
    rw [h, Measure.map_id]
  · change ∀ᵐ t ∂(L i).map (pertEmbed i), pertDelta' i t = pertDelta i t
    rw [ae_map_iff (measurable_pertEmbed i).aemeasurable
      (measurableSet_eq_fun (measurable_pertDelta' i) (measurable_pertDelta i))]
    exact Filter.Eventually.of_forall fun δ => by
      rw [(pertDelta_pertEmbed i δ).1, (pertDelta_pertEmbed i δ).2]

/-- The uniform distribution is concentrated on `[-1, 1]`. -/
theorem ae_mem_Icc_uniformPM : ∀ᵐ x ∂uniformPM, x ∈ Set.Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- **Exercise 42.1** (O&R, p. 42). A perturbation as in Exercise 42.1: `δ¹`, `δ²` independent
and uniform on `[-1, 1]`, `εᵢ(aᵢ, x) = δⁱ` and `εᵢ(bᵢ, x) = 0`. -/
noncomputable def exr421Perturbation : HarsanyiPerturbation (Fin 2) fun _ => Fin 2 :=
  diffPerturbation (fun _ => uniformPM) (fun _ => isProbabilityMeasure_uniformPM)
    fun _ => ae_mem_Icc_uniformPM

/-- **Exercise 42.1** (O&R, p. 42). `exr421Perturbation` has the properties required in the
exercise (an instance of the hypothesis of `exercise_42_1_a`, `_b`, `_c`). -/
theorem isDiffPerturbation_exr421 :
    IsDiffPerturbation exr421Perturbation fun _ => uniformPM :=
  isDiffPerturbation_diffPerturbation _ _ _

/-! ### Exercise 42.1 (c): the zero game -/

/-- The mixed strategy profile `((1/2, 1/2), (1/2, 1/2))`. -/
noncomputable def halfProfile : MixedProfile fun _ : Fin 2 => Fin 2 :=
  fun _ => mix2 (1 / 2) (by norm_num) (by norm_num)

/-- In the zero game every mixed strategy profile is a mixed strategy Nash equilibrium. -/
theorem zeroTable_isMixedNE (α : MixedProfile fun _ : Fin 2 => Fin 2) : IsMixedNE zeroTable α := by
  rw [zeroTable, isMixedNE_payoffTable_iff]
  simp

/-- In the zero game the cutoff fixed point is `(1/2, 1/2)` for every `γ`. -/
theorem zero_fixedPoint {γ : ℝ} {w : Fin 2 → ℝ}
    (hw : IsCutoffFixedPoint (fun _ _ => 0) (fun _ _ => 0) γ w) (i : Fin 2) : w i = 1 / 2 := by
  rw [hw i]
  simp only [gainOf, sub_self, mul_zero, add_zero, ite_self, neg_zero, zero_div]
  rw [tailProb_of_mem (by norm_num) (by norm_num)]
  norm_num

/-- **Exercise 42.1 (c)** (O&R, p. 43), the perturbed games. In the zero game, for every `γ > 0`,
the profile associated with every pure strategy equilibrium of `G(γε)` is
`((1/2, 1/2), (1/2, 1/2))`: each type `δⁱ > 0` strictly prefers `aᵢ`, each type `δⁱ < 0`
strictly prefers `bᵢ`. -/
theorem exercise_42_1_c_eq {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq zeroTable E γ σ) :
    σ.induced E = halfProfile := by
  have hw := zero_fixedPoint (isCutoffFixedPoint_of_isPerturbedEq hE hγ h)
  rw [mixedProfile_fin_two_eq_iff]
  exact ⟨hw 0, hw 1⟩

/-- **Exercise 42.1 (c)** (O&R, p. 43). In the game in which every payoff is `0` (every mixed
strategy profile is a mixed strategy Nash equilibrium, `zeroTable_isMixedNE`), only the
equilibrium `α` with `αᵢ(aᵢ) = αᵢ(bᵢ) = 1/2` is approachable under `ε`. -/
theorem exercise_42_1_c {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsApproachable zeroTable E α ↔ α = halfProfile := by
  constructor
  · intro h
    obtain ⟨γ, -, -, w, hw, hα⟩ := fixedPoints_of_isApproachable hE h
    have hlim : ∀ i, (α i).1 0 = 1 / 2 := fun i =>
      tendsto_nhds_unique (hα i) (by simp only [fun k => zero_fixedPoint (hw k) i]; exact
        tendsto_const_nhds)
    rw [mixedProfile_fin_two_eq_iff]
    exact ⟨hlim 0, hlim 1⟩
  · rintro rfl
    refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 1 / 2) (fun k i => ?_) halfProfile fun i => tendsto_const_nhds
    simp only [gainOf, sub_self, mul_zero, add_zero, ite_self, neg_zero, zero_div]
    rw [tailProb_of_mem (by norm_num) (by norm_num)]
    norm_num

/-! ### Exercise 42.1 (b): a coordination game -/

/-- The payoffs of Exercise 42.1 (b): `uᵢ(a₁, a₂) = 1`, all other payoffs `0`. -/
def coordU (x y : Fin 2) : ℝ := if x = 0 ∧ y = 0 then 1 else 0

/-- The game of Exercise 42.1 (b). -/
def coordGame : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable coordU coordU

theorem gainOf_coord (i : Fin 2) (r : ℝ) : gainOf coordU coordU i r = r := by
  rcases fin_two_cases i with rfl | rfl <;> simp [gainOf, coordU]

/-- The mixed strategy Nash equilibria of the game of Exercise 42.1 (b) are exactly `(a₁, a₂)`
and `(b₁, b₂)`. -/
theorem coordGame_isMixedNE_iff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE coordGame α ↔ ((α 0).1 0 = 1 ∧ (α 1).1 0 = 1) ∨ ((α 0).1 0 = 0 ∧ (α 1).1 0 = 0) := by
  have hx0 := (α 0).2.1 0
  have hx1 := (α 0).2.1 1
  have hy0 := (α 1).2.1 0
  have hy1 := (α 1).2.1 1
  rw [mixedStrategy_fin_two_one] at hx1 hy1
  rw [coordGame, isMixedNE_payoffTable_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, coordU]
  simp only [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
  norm_num
  generalize (α 0).1 0 = p at *
  generalize (α 1).1 0 = q at *
  constructor
  · rintro ⟨⟨h1, -⟩, h2, -⟩
    rcases hy0.eq_or_lt with hq | hq
    · subst hq
      right
      exact ⟨by nlinarith, rfl⟩
    · left
      have hp : p = 1 := by nlinarith
      subst hp
      exact ⟨rfl, by nlinarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- For `γ < 1/2` the cutoff fixed point of the game of Exercise 42.1 (b) is unique: both
players choose their first action with probability one. -/
theorem coord_fixedPoint_unique {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 1 / 2) {w : Fin 2 → ℝ}
    (hw : IsCutoffFixedPoint coordU coordU γ w) : ∀ i, w i = 1 := by
  have hhalf : ∀ i, 1 / 2 ≤ w i := by
    intro i
    rw [hw i, gainOf_coord]
    refine half_le_tailProb ?_
    rw [hw (1 - i), gainOf_coord]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tailProb_nonneg _)) hγ.le
  intro i
  rw [hw i, gainOf_coord]
  refine tailProb_of_le ?_
  rw [div_le_iff₀ hγ]
  linarith [hhalf (1 - i)]

/-- **Exercise 42.1 (b)** (O&R, p. 43), the perturbed games: for `γ < 1/2` the unique
equilibrium of `G(γε)` has both players choosing `aᵢ` with probability one. -/
theorem exercise_42_1_b_eq {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 1 / 2)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2} (h : IsPerturbedEq coordGame E γ σ) :
    σ.induced E = fun _ => degenerate 0 := by
  have hw := coord_fixedPoint_unique hγ hγ2 (isCutoffFixedPoint_of_isPerturbedEq hE hγ h)
  rw [mixedProfile_fin_two_eq_iff]
  exact ⟨(hw 0).trans (degenerate_apply_self 0).symm, (hw 1).trans (degenerate_apply_self 0).symm⟩

/-- **Exercise 42.1 (b)** (O&R, p. 43). In the game with `uᵢ(a₁, a₂) = 1` and all other payoffs
`0` (whose mixed strategy Nash equilibria are `(a₁, a₂)` and `(b₁, b₂)`,
`coordGame_isMixedNE_iff`), only the equilibrium `(a₁, a₂)` is approachable under `ε`. -/
theorem exercise_42_1_b {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsApproachable coordGame E α ↔ α = fun _ => degenerate 0 := by
  constructor
  · intro h
    obtain ⟨γ, hγ0, hγ, w, hw, hα⟩ := fixedPoints_of_isApproachable hE h
    have hev : ∀ᶠ k in atTop, γ k < 1 / 2 := hγ.eventually (gt_mem_nhds (by norm_num))
    have hlim : ∀ i, (α i).1 0 = 1 := fun i => by
      refine tendsto_nhds_unique (hα i) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev] with k hk
      exact (coord_fixedPoint_unique (hγ0 k) hk (hw k) i).symm
    rw [mixedProfile_fin_two_eq_iff]
    exact ⟨(hlim 0).trans (degenerate_apply_self 0).symm,
      (hlim 1).trans (degenerate_apply_self 0).symm⟩
  · rintro rfl
    refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 1) (fun k i => ?_) _ fun i => ?_
    · rw [gainOf_coord, tailProb_of_le]
      rw [div_le_iff₀ (gammaSeq_pos k)]
      linarith [gammaSeq_le_one k]
    · rw [degenerate_apply_self]
      exact tendsto_const_nhds

/-! ### Exercise 42.1 (a): BoS -/

theorem gainOf_bos_zero (r : ℝ) : gainOf bosU₁ bosU₂ 0 r = 3 * r - 1 := by
  simp [gainOf, bosU₁]
  ring

theorem gainOf_bos_one (r : ℝ) : gainOf bosU₁ bosU₂ 1 r = 3 * r - 2 := by
  simp [gainOf, bosU₂]
  ring

/-- In BoS, `(B, B)` gives a cutoff fixed point for every `γ ≤ 1`. -/
theorem bos_fixedPoint_bach {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    IsCutoffFixedPoint bosU₁ bosU₂ γ fun _ => 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [gainOf_bos_zero, tailProb_of_le]
    rw [div_le_iff₀ hγ]
    linarith
  · rw [gainOf_bos_one, tailProb_of_le]
    rw [div_le_iff₀ hγ]
    linarith

/-- In BoS, `(S, S)` gives a cutoff fixed point for every `γ ≤ 1`. -/
theorem bos_fixedPoint_stravinsky {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    IsCutoffFixedPoint bosU₁ bosU₂ γ fun _ => 0 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [gainOf_bos_zero, tailProb_of_ge]
    rw [le_div_iff₀ hγ]
    linarith
  · rw [gainOf_bos_one, tailProb_of_ge]
    rw [le_div_iff₀ hγ]
    linarith

/-- In BoS the interior cutoff fixed point: for every `γ > 0`, player 1 chooses Bach with
probability `(γ + 2)/(2γ + 3)` (her cutoff is `δ¹ ≥ -1/(2γ + 3)`) and player 2 with probability
`(γ + 1)/(2γ + 3)` (cutoff `δ² ≥ 1/(2γ + 3)`). -/
theorem bos_fixedPoint_mixed {γ : ℝ} (hγ : 0 < γ) :
    IsCutoffFixedPoint bosU₁ bosU₂ γ ![(γ + 2) / (2 * γ + 3), (γ + 1) / (2 * γ + 3)] := by
  have h3 : 0 < 2 * γ + 3 := by linarith
  intro i
  rcases fin_two_cases i with rfl | rfl
  · have hτ : -gainOf bosU₁ bosU₂ 0 ((γ + 1) / (2 * γ + 3)) / γ = -1 / (2 * γ + 3) := by
      rw [gainOf_bos_zero]
      field_simp
      ring
    have hb1 : -1 ≤ -1 / (2 * γ + 3) := by
      rw [le_div_iff₀ h3]
      linarith
    have hb2 : -1 / (2 * γ + 3) ≤ 1 := by
      rw [div_le_iff₀ h3]
      linarith
    simp only [Matrix.cons_val_zero, show (1 : Fin 2) - 0 = 1 from rfl, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hτ, tailProb_of_mem hb1 hb2]
    field_simp
    ring
  · have hτ : -gainOf bosU₁ bosU₂ 1 ((γ + 2) / (2 * γ + 3)) / γ = 1 / (2 * γ + 3) := by
      rw [gainOf_bos_one]
      field_simp
      ring
    have hb1 : -1 ≤ 1 / (2 * γ + 3) := by
      rw [le_div_iff₀ h3]
      linarith
    have hb2 : 1 / (2 * γ + 3) ≤ 1 := by
      rw [div_le_iff₀ h3]
      linarith
    simp only [Matrix.cons_val_zero, show (1 : Fin 2) - 1 = 0 from rfl, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hτ, tailProb_of_mem hb1 hb2]
    field_simp
    ring

theorem bosMixedNE_apply_zero : (bosMixedNE 0).1 0 = 2 / 3 := by
  simp [bosMixedNE, mix2, prof2]

theorem bosMixedNE_apply_one : (bosMixedNE 1).1 0 = 1 / 3 := by
  simp [bosMixedNE, mix2, prof2]

/-- **Exercise 42.1 (a)** (O&R, p. 42). All the mixed strategy Nash equilibria of BoS (the two
pure equilibria and `((2/3, 1/3), (1/3, 2/3))`, Example 34.1) are approachable under `ε`. For
the mixed equilibrium, `G(γε)` has the cutoff equilibrium with probabilities of Bach
`(γ + 2)/(2γ + 3) → 2/3` and `(γ + 1)/(2γ + 3) → 1/3` (`bos_fixedPoint_mixed`). -/
theorem exercise_42_1_a {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2)
    (h : IsMixedNE bosPayoff α) : IsApproachable bosPayoff E α := by
  rcases (example_34_1_iff α).mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 1) (fun k => bos_fixedPoint_bach (gammaSeq_pos k) (gammaSeq_le_one k)) α
      fun i => ?_
    rcases fin_two_cases i with rfl | rfl
    · rw [h0]
      exact tendsto_const_nhds
    · rw [h1]
      exact tendsto_const_nhds
  · refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun _ _ => 0) (fun k => bos_fixedPoint_stravinsky (gammaSeq_pos k) (gammaSeq_le_one k))
      α fun i => ?_
    rcases fin_two_cases i with rfl | rfl
    · rw [h0]
      exact tendsto_const_nhds
    · rw [h1]
      exact tendsto_const_nhds
  · refine isApproachable_of_fixedPoints hE gammaSeq gammaSeq_pos tendsto_gammaSeq
      (fun k => ![(gammaSeq k + 2) / (2 * gammaSeq k + 3), (gammaSeq k + 1) / (2 * gammaSeq k + 3)])
      (fun k => bos_fixedPoint_mixed (gammaSeq_pos k)) α fun i => ?_
    have hden : Tendsto (fun k => 2 * gammaSeq k + 3) atTop (𝓝 (2 * 0 + 3)) :=
      (tendsto_gammaSeq.const_mul 2).add_const 3
    rcases fin_two_cases i with rfl | rfl
    · rw [h0]
      have h2 : Tendsto (fun k => (gammaSeq k + 2) / (2 * gammaSeq k + 3)) atTop
          (𝓝 ((0 + 2) / (2 * 0 + 3))) := (tendsto_gammaSeq.add_const 2).div hden (by norm_num)
      rw [show (2 : ℝ) / 3 = (0 + 2) / (2 * 0 + 3) by norm_num]
      exact h2
    · rw [h1]
      have h2 : Tendsto (fun k => (gammaSeq k + 1) / (2 * gammaSeq k + 3)) atTop
          (𝓝 ((0 + 1) / (2 * 0 + 3))) := (tendsto_gammaSeq.add_const 1).div hden (by norm_num)
      rw [show (1 : ℝ) / 3 = (0 + 1) / (2 * 0 + 3) by norm_num]
      exact h2

/-- **Exercise 42.1 (a)** (O&R, p. 42), with Harsanyi's Theorem 5 (`claim_3_2_g`): in BoS the
profiles approachable under `ε` are exactly the mixed strategy Nash equilibria. -/
theorem exercise_42_1_a_iff {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsApproachable bosPayoff E α ↔ IsMixedNE bosPayoff α :=
  ⟨isMixedNE_of_isApproachable, exercise_42_1_a hE α⟩

/-! ### "Each type strictly optimal", read literally -/

/-- With `δⁱ` uniform on `[-1, 1]`, in a pure strategy equilibrium of `G(γε)` in which *every*
type in `[-1, 1]^A` has a strictly optimal action, each player chooses one action with
probability one: an interior cutoff `τᵢ ∈ [-1, 1]` would be an indifferent type. -/
theorem induced_pure_of_everyTypeStrict {u₁ u₂ : Fin 2 → Fin 2 → ℝ}
    {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) {γ : ℝ} (hγ : 0 < γ)
    {σ : PerturbedProfile (Fin 2) fun _ => Fin 2}
    (h : IsEveryTypeStrictPerturbedEq (payoffTable u₁ u₂) E γ σ) (i : Fin 2) :
    (σ.induced E i).1 0 = 0 ∨ (σ.induced E i).1 0 = 1 := by
  have heq : IsPerturbedEq (payoffTable u₁ u₂) E γ σ := by
    intro j t ht x
    by_cases hx : x = σ.act j t
    · rw [hx]
    · exact (h j t ht x hx).le
  have hf : (σ.induced E i).1 0 =
      tailProb (-gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ) :=
    isCutoffFixedPoint_of_isPerturbedEq hE hγ heq i
  set τ := -gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) / γ with hτ
  rcases lt_or_ge τ (-1) with hlo | hlo
  · exact Or.inr (hf.trans (tailProb_of_le hlo.le))
  rcases lt_or_ge 1 τ with hhi | hhi
  · exact Or.inl (hf.trans (tailProb_of_ge hhi.le))
  exfalso
  -- the type `δⁱ = τ` is indifferent
  have hc := pertEmbed_mem_perturbCube (i := i) ⟨hlo, hhi⟩
  have hd := perturbedTypePayoff_sub u₁ u₂ γ (pertEmbed i τ) (σ.induced E) i
  rw [(pertDelta_pertEmbed i τ).1, (pertDelta_pertEmbed i τ).2] at hd
  have hzero : gainOf u₁ u₂ i ((σ.induced E (1 - i)).1 0) + γ * τ = 0 := by
    rw [hτ]
    field_simp
    ring
  have hring : ∀ r : ℝ, r * τ + (1 - r) * τ = τ := fun r => by ring
  rw [hring, hzero] at hd
  rcases fin_two_cases (σ.act i (pertEmbed i τ)) with ha | ha
  · have := h i _ hc 1 (by rw [ha]; simp)
    rw [ha] at this
    linarith
  · have := h i _ hc 0 (by rw [ha]; simp)
    rw [ha] at this
    linarith

/-- **Exercise 42.1 (a)** (O&R, p. 42), printed reading of "the action chosen by each type is
strictly optimal" (p. 42): if strict optimality is required of *every* type, the mixed strategy
equilibrium `((2/3, 1/3), (1/3, 2/3))` of BoS is not approachable under `ε` (the profiles of such
equilibria are pure). Hence approachability is defined with almost every type
(`IsStrictPerturbedEq`). -/
theorem exercise_42_1_a_every_type {E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2}
    (hE : IsDiffPerturbation E fun _ => uniformPM) :
    ¬∃ (γ : ℕ → ℝ) (σ : ℕ → PerturbedProfile (Fin 2) fun _ => Fin 2), (∀ k, 0 < γ k) ∧
      Tendsto γ atTop (𝓝 0) ∧ (∀ k, IsEveryTypeStrictPerturbedEq bosPayoff E (γ k) (σ k)) ∧
      ∀ i x, Tendsto (fun k => ((σ k).induced E i).1 x) atTop (𝓝 ((bosMixedNE i).1 x)) := by
  rintro ⟨γ, σ, hγ0, -, hs, hconv⟩
  have hev : ∀ᶠ k in atTop, ((σ k).induced E 0).1 0 ∈ Set.Ioo (1 / 2 : ℝ) (5 / 6) := by
    refine (hconv 0 0).eventually (Ioo_mem_nhds ?_ ?_) <;> rw [bosMixedNE_apply_zero] <;> norm_num
  obtain ⟨k, hk⟩ := hev.exists
  rcases induced_pure_of_everyTypeStrict hE (hγ0 k) (hs k) 0 with h0 | h1
  · rw [h0] at hk
    norm_num at hk
  · rw [h1] at hk
    norm_num at hk

/-! ### Other perturbations (claim 3.2 (h)) -/

/-- The law of `(δ - (1 - 2p))/2` for `δ` uniform on `[-1, 1]`: uniform on `[p - 1, p]`, so
that `Prob(δ' ≥ 0) = p`. -/
noncomputable def shiftedLaw (p : ℝ) : Measure ℝ :=
  uniformPM.map fun δ => (δ - (1 - 2 * p)) / 2

theorem measurable_shift (p : ℝ) : Measurable fun δ : ℝ => (δ - (1 - 2 * p)) / 2 := by
  fun_prop

theorem shiftedLaw_Ici_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (shiftedLaw p (Set.Ici 0)).toReal = p := by
  rw [shiftedLaw, Measure.map_apply (measurable_shift p) measurableSet_Ici]
  have h : (fun δ : ℝ => (δ - (1 - 2 * p)) / 2) ⁻¹' Set.Ici 0 = Set.Ici (1 - 2 * p) := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [h, uniformPM_Ici, tailProb_of_mem (by linarith) (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

theorem shiftedLaw_zero (p : ℝ) : shiftedLaw p {0} = 0 := by
  rw [shiftedLaw, Measure.map_apply (measurable_shift p) (measurableSet_singleton 0)]
  have h : (fun δ : ℝ => (δ - (1 - 2 * p)) / 2) ⁻¹' {0} = {1 - 2 * p} := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [h, uniformPM_singleton]

theorem isProbabilityMeasure_shiftedLaw (p : ℝ) : IsProbabilityMeasure (shiftedLaw p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_shift p).aemeasurable).mpr
    isProbabilityMeasure_uniformPM

theorem ae_mem_Icc_shiftedLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂shiftedLaw p, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [shiftedLaw, ae_map_iff (measurable_shift p).aemeasurable
    (p := fun x => x ∈ Set.Icc (-1 : ℝ) 1) measurableSet_Icc]
  filter_upwards [ae_mem_Icc_uniformPM] with δ hδ
  exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

/-- **Claim** (O&R, §3.2.4, p. 43): "Other equilibria are approachable under other
perturbations." In the zero game (where every mixed strategy profile is a mixed strategy Nash
equilibrium) *every* profile `α` is approachable under a suitable perturbation of the form of
Exercise 42.1: take `δⁱ` uniform on `[αᵢ(aᵢ) - 1, αᵢ(aᵢ)]`. -/
theorem claim_3_2_h (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    ∃ E : HarsanyiPerturbation (Fin 2) fun _ => Fin 2, IsApproachable zeroTable E α := by
  have hp0 : ∀ i, 0 ≤ (α i).1 0 := fun i => (α i).2.1 0
  have hp1 : ∀ i, (α i).1 0 ≤ 1 := fun i => by
    have := (α i).2.1 1
    rw [mixedStrategy_fin_two_one] at this
    linarith
  set L : Fin 2 → Measure ℝ := fun i => shiftedLaw ((α i).1 0)
  set E := diffPerturbation L (fun i => isProbabilityMeasure_shiftedLaw _)
    fun i => ae_mem_Icc_shiftedLaw (hp0 i) (hp1 i)
  have hE := isDiffPerturbation_diffPerturbation L (fun i => isProbabilityMeasure_shiftedLaw _)
    fun i => ae_mem_Icc_shiftedLaw (hp0 i) (hp1 i)
  have hgain : ∀ γ i (r : ℝ), -gainOf (fun _ _ => 0) (fun _ _ => 0) i r / γ = 0 := by
    intro γ i r
    simp [gainOf]
  have hk : ∀ k, IsStrictPerturbedEq zeroTable E (gammaSeq k)
      (cutoffProfile (fun _ _ => 0) (fun _ _ => 0) (gammaSeq k) fun i => (α i).1 0) ∧
      ∀ i, ((cutoffProfile (fun _ _ => 0) (fun _ _ => 0) (gammaSeq k)
        fun i => (α i).1 0).induced E i).1 0 = (α i).1 0 := fun k =>
    exists_strictEq_of_cutoff hE (gammaSeq_pos k) _
      (fun i => by rw [hgain]; exact (shiftedLaw_Ici_zero (hp0 i) (hp1 i)).symm)
      fun i => by rw [hgain]; exact shiftedLaw_zero _
  refine ⟨E, gammaSeq, fun k => cutoffProfile (fun _ _ => 0) (fun _ _ => 0) (gammaSeq k)
    fun i => (α i).1 0, gammaSeq_pos, tendsto_gammaSeq, fun k => (hk k).1, fun i x => ?_⟩
  rcases fin_two_cases x with rfl | rfl
  · simp only [(hk _).2 i]
    exact tendsto_const_nhds
  · simp only [mixedStrategy_fin_two_one, (hk _).2 i]
    exact tendsto_const_nhds

end OR.MixedCorrelatedEvolutionary
