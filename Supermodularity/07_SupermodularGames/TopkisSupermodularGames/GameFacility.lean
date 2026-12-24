/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.SupermodularExamples
import TopkisSupermodularGames.GameTools

/-!
# The facility location game

Topkis, *Supermodularity and Complementarity*, Section 4.4.7 (pp. 203-204).

`J` is the finite set of new facilities and `own j` is the firm that locates facility `j`, so that
`Qᵢ = {j | own j = i}`. A strategy of firm `i` is a location in `ℝ²` for each facility in `Qᵢ`, in
the set `L j` for facility `j`; `facilityLocation own x j` is the location of facility `j`. `P` is
the set of existing facilities, with locations `t k`. The distance is any function `d(z', z'')`.

The payoff functions are supermodular in the joint strategy and the parameter `t` together
(`claim_4_4_7_joint`), and everything follows from this.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι J P : Type*} (own : J → ι)

/-- The location of facility `j` in a joint strategy. -/
def facilityLocation (x : ∀ i, {j // own j = i} → Fin 2 → ℝ) (j : J) : Fin 2 → ℝ :=
  x (own j) ⟨j, rfl⟩

/-- The set `×_{j ∈ Qᵢ} Lⱼ` of strategies of firm `i`. -/
def facilityStrategies (L : J → Set (Fin 2 → ℝ)) (i : ι) : Set ({j // own j = i} → Fin 2 → ℝ) :=
  Set.univ.pi fun j => L j

variable [Fintype J] [Fintype P] [DecidableEq ι]

/-- The payoff functions of the facility location game (Topkis, p. 203): minus the cost
`∑_{j' ∈ Qᵢ} ∑_{j''} c_{j' j''} d(x^{j'}, x^{j''}) + ∑_{j ∈ Qᵢ} ∑ₖ b_{j k} d(xʲ, tᵏ)`. -/
def facilityPayoff (d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (c : J → J → ℝ) (b : J → P → ℝ)
    (t : P → Fin 2 → ℝ) (i : ι) (x : ∀ i, {j // own j = i} → Fin 2 → ℝ) : ℝ :=
  -(∑ j with own j = i, ∑ j', c j j' * d (facilityLocation own x j) (facilityLocation own x j')) -
    ∑ j with own j = i, ∑ k, b j k * d (facilityLocation own x j) (t k)

/-- **Facility location game** (Topkis, p. 203). -/
abbrev facilityGame (L : J → Set (Fin 2 → ℝ)) (d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (c : J → J → ℝ) (b : J → P → ℝ) (t : P → Fin 2 → ℝ) :
    Game ι fun i => {j // own j = i} → Fin 2 → ℝ :=
  Game.box (facilityStrategies own L) (facilityPayoff own d c b t)

/-- If the distance is submodular on `ℝ⁴` and the coefficients are nonnegative, then the payoff of
each firm is supermodular in the pair of the joint strategy and the vector of locations of the
existing facilities. -/
theorem claim_4_4_7_joint {d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} {c : J → J → ℝ} {b : J → P → ℝ}
    (hd : SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2) Set.univ)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) (i : ι) :
    SupermodularOn (fun p : (∀ i, {j // own j = i} → Fin 2 → ℝ) × (P → Fin 2 → ℝ) =>
      facilityPayoff own d c b p.2 i p.1) Set.univ := by
  have h1 : ∀ j j', SupermodularOn (fun p : (∀ i, {j // own j = i} → Fin 2 → ℝ) ×
      (P → Fin 2 → ℝ) => c j j' * -d (facilityLocation own p.1 j) (facilityLocation own p.1 j'))
      Set.univ := fun j j' => SupermodularOn.const_mul (fun p _ q _ =>
        hd (Set.mem_univ (facilityLocation own p.1 j, facilityLocation own p.1 j'))
          (Set.mem_univ (facilityLocation own q.1 j, facilityLocation own q.1 j'))) (hc j j')
  have h2 : ∀ j k, SupermodularOn (fun p : (∀ i, {j // own j = i} → Fin 2 → ℝ) ×
      (P → Fin 2 → ℝ) => b j k * -d (facilityLocation own p.1 j) (p.2 k)) Set.univ :=
    fun j k => SupermodularOn.const_mul (fun p _ q _ =>
        hd (Set.mem_univ (facilityLocation own p.1 j, p.2 k))
          (Set.mem_univ (facilityLocation own q.1 j, q.2 k))) (hb j k)
  have h3 := lemma_2_6_1_b
    (supermodularOn_sum (Finset.univ.filter fun j => own j = i) fun j _ =>
      supermodularOn_sum Finset.univ fun j' _ => h1 j j')
    (supermodularOn_sum (Finset.univ.filter fun j => own j = i) fun j _ =>
      supermodularOn_sum Finset.univ fun k _ => h2 j k)
  simpa only [facilityPayoff, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using h3

variable {own} {L : J → Set (Fin 2 → ℝ)} {d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} {c : J → J → ℝ}
  {b : J → P → ℝ}

/-- **Facility location game** (Topkis, p. 203): if each `Lⱼ` is a sublattice of `ℝ²` and the
distance `d(z', z'')` is submodular on `ℝ⁴`, then the game is supermodular. -/
theorem claim_4_4_7_supermodular (hL : ∀ j, IsSublattice (L j))
    (hd : SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2) Set.univ)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) (t : P → Fin 2 → ℝ) :
    (facilityGame own L d c b t).IsSupermodular := by
  refine supermodular_of_joint (isSublattice_box fun i => isSublattice_box fun j => hL j)
    fun i p _ q _ => ?_
  have h := claim_4_4_7_joint own hd hc hb i (Set.mem_univ (p, t)) (Set.mem_univ (q, t))
  simpa using h

/-- The payoffs are upper semicontinuous if the distance is lower semicontinuous. -/
theorem facilityPayoff_usc (hdl : LowerSemicontinuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      d p.1 p.2) (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) (t : P → Fin 2 → ℝ) (i : ι)
    (x : ∀ i, {j // own j = i} → Fin 2 → ℝ) : UpperSemicontinuousOn
      (fun y => facilityPayoff own d c b t i (Function.update x i y))
      (facilityStrategies own L i) := by
  have hupd : Continuous fun y => Function.update x i y := continuous_const.update i continuous_id
  have hloc : ∀ j, Continuous fun y => facilityLocation own (Function.update x i y) j := fun j =>
    (continuous_apply (⟨j, rfl⟩ : {j' // own j' = own j})).comp
      ((continuous_apply (own j)).comp hupd)
  have key : ∀ (r : ℝ) (φ ψ : ({j // own j = i} → Fin 2 → ℝ) → Fin 2 → ℝ), 0 ≤ r →
      Continuous φ → Continuous ψ →
      UpperSemicontinuousOn (fun y => r * -d (φ y) (ψ y)) (facilityStrategies own L i) :=
    fun r φ ψ hr hφ hψ => usc_mul continuousOn_const (fun _ _ => hr)
      (usc_neg ((hdl.comp (hφ.prodMk hψ)).lowerSemicontinuousOn _))
  have h := (upperSemicontinuousOn_sum (a := Finset.univ.filter fun j => own j = i) fun j _ =>
      upperSemicontinuousOn_sum (a := Finset.univ) fun j' _ =>
        key (c j j') _ _ (hc j j') (hloc j) (hloc j')).add
    (upperSemicontinuousOn_sum (a := Finset.univ.filter fun j => own j = i) fun j _ =>
      upperSemicontinuousOn_sum (a := Finset.univ) fun k _ =>
        key (b j k) _ (fun _ => t k) (hb j k) (hloc j) continuous_const)
  simpa only [facilityPayoff, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-- **The locations of the existing facilities as a parameter** (Topkis, p. 204): if also each `Lⱼ`
is nonempty and compact and `d(z', z'')` is lower semicontinuous, then there are a greatest and a
least equilibrium point for each vector `t` of locations of the existing facilities, and both
increase with `t`. -/
theorem claim_4_4_7_parametric [Finite ι] (hL : ∀ j, IsSublattice (L j))
    (hne : ∀ j, (L j).Nonempty) (hcp : ∀ j, IsCompact (L j))
    (hd : SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2) Set.univ)
    (hdl : LowerSemicontinuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => d p.1 p.2)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) :
    EquilibriaMonotone fun t : P → Fin 2 → ℝ => facilityGame own L d c b t := by
  refine box_parametric (fun t => claim_4_4_7_supermodular hL hd hc hb t)
    (fun i => Set.univ_pi_nonempty_iff.2 fun j => hne j)
    (fun i => isCompact_univ_pi fun j => hcp j)
    (fun t i x _ => facilityPayoff_usc hdl hc hb t i x) fun i x _ p q s t hpq hst _ _ _ _ => ?_
  have h := claim_4_4_7_joint own hd hc hb i (Set.mem_univ (Function.update x i q, s))
    (Set.mem_univ (Function.update x i p, t))
  have h1 : Function.update x i p ≤ Function.update x i q :=
    update_le_update_iff.2 ⟨hpq, fun _ _ => le_rfl⟩
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h1, inf_eq_right.2 h1, sup_eq_right.2 hst,
    inf_eq_left.2 hst] at h
  simp only at h ⊢
  linarith

/-! ### Measures of distance -/

/-- The rectilinear distance `|z'₁ - z''₁| + |z'₂ - z''₂|` (Topkis, p. 203). -/
def rectilinearDistance (z w : Fin 2 → ℝ) : ℝ := |z 0 - w 0| + |z 1 - w 1|

/-- The squared Euclidean distance `(z'₁ - z''₁)² + (z'₂ - z''₂)²` (Topkis, p. 204). -/
def squaredDistance (z w : Fin 2 → ℝ) : ℝ := (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2

/-- The rectilinear distance and the squared Euclidean distance are submodular on `ℝ⁴`, and the
Euclidean distance is not (Topkis, pp. 203-204, with Example 2.6.2(g), (h)). -/
theorem claim_4_4_7_distances :
    SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => rectilinearDistance p.1 p.2) Set.univ ∧
    SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => squaredDistance p.1 p.2) Set.univ ∧
    ¬ SubmodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      Real.sqrt (squaredDistance p.1 p.2)) Set.univ := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simpa only [SubmodularOn, rectilinearDistance, Fin.sum_univ_two] using
      example_2_6_2_g (ι := Fin 2)
  · simpa only [SubmodularOn, squaredDistance, Fin.sum_univ_two] using
      example_2_6_2_h (ι := Fin 2)
  · refine example_2_6_2_h_distance (le_refl 2) ?_
    simpa only [SubmodularOn, squaredDistance, Fin.sum_univ_two] using h

/-- The facility location game with rectangles as sets of locations, for the rectilinear distance
and for the squared Euclidean distance: all hypotheses hold, so the extreme equilibrium points exist
and increase with the locations of the existing facilities. -/
theorem claim_4_4_7_instance [Finite ι] {l u : J → Fin 2 → ℝ} (hlu : ∀ j, l j ≤ u j)
    (hc : ∀ j j', 0 ≤ c j j') (hb : ∀ j k, 0 ≤ b j k) :
    (EquilibriaMonotone fun t : P → Fin 2 → ℝ =>
      facilityGame own (fun j => Set.Icc (l j) (u j)) rectilinearDistance c b t) ∧
    EquilibriaMonotone fun t : P → Fin 2 → ℝ =>
      facilityGame own (fun j => Set.Icc (l j) (u j)) squaredDistance c b t := by
  have h1 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => rectilinearDistance p.1 p.2 := by
    simp only [rectilinearDistance]; fun_prop
  have h2 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => squaredDistance p.1 p.2 := by
    simp only [squaredDistance]; fun_prop
  exact ⟨claim_4_4_7_parametric (fun _ => box_Icc_sublattice _ _)
      (fun j => Set.nonempty_Icc.2 (hlu j))
      (fun _ => isCompact_Icc) claim_4_4_7_distances.1 h1.lowerSemicontinuous hc hb,
    claim_4_4_7_parametric (fun _ => box_Icc_sublattice _ _) (fun j => Set.nonempty_Icc.2 (hlu j))
      (fun _ => isCompact_Icc) claim_4_4_7_distances.2.1 h2.lowerSemicontinuous hc hb⟩

end Topkis.SupermodularGames
