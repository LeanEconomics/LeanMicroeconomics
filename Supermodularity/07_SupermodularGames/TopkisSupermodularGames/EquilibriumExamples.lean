/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import TopkisSupermodularGames.EquilibriumExistence

/-!
# Examples 4.2.1-4.2.3

Topkis, *Supermodularity and Complementarity*, pp. 182-183: supermodular games in which the set of
equilibrium points is not closed (Example 4.2.1), is not a sublattice (Example 4.2.2), and in which
there is no strong equilibrium point (Example 4.2.3). In each game `mᵢ = 1`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Example 4.2.1 -/

/-- The game of Example 4.2.1: `S` is the union of the diagonal of `[0, 1)²` and `[1, 2]²`, and each
player maximizes the own strategy. -/
abbrev game421 : Game (Fin 2) fun _ => ℝ where
  S := {x | (x 0 = x 1 ∧ 0 ≤ x 1 ∧ x 1 < 1) ∨ ((1 ≤ x 0 ∧ x 0 ≤ 2) ∧ 1 ≤ x 1 ∧ x 1 ≤ 2)}
  f i x := x i

/-- The game of Example 4.2.1 is supermodular. -/
theorem example_4_2_1_supermodular : game421.IsSupermodular := by
  refine ⟨⟨?_, ?_⟩, fun i x _ a _ b _ => ?_, fun i a _ b _ _ x _ z _ _ => by simp⟩
  · rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) q (⟨k1, k2, k3⟩ | ⟨k1, k2⟩)
    · exact Or.inl ⟨by simp [h1, k1], le_sup_of_le_left h2, sup_lt_iff.2 ⟨h3, k3⟩⟩
    · have : p ⊔ q = q := sup_eq_right.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inr ⟨k1, k2⟩
    · have : p ⊔ q = p := sup_eq_left.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨⟨le_sup_of_le_left h1.1, sup_le h1.2 k1.2⟩,
        le_sup_of_le_left h2.1, sup_le h2.2 k2.2⟩
  · rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) q (⟨k1, k2, k3⟩ | ⟨k1, k2⟩)
    · exact Or.inl ⟨by simp [h1, k1], le_inf h2 k2, inf_lt_of_left_lt h3⟩
    · have : p ⊓ q = p := inf_eq_left.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inl ⟨h1, h2, h3⟩
    · have : p ⊓ q = q := inf_eq_right.2 (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
      rw [this]; exact Or.inl ⟨k1, k2, k3⟩
    · exact Or.inr ⟨⟨le_inf h1.1 k1.1, inf_le_of_left_le h1.2⟩,
        le_inf h2.1 k2.1, inf_le_of_left_le h2.2⟩
  · simp only [Function.update_self]
    exact (max_add_min a b).ge

/-- The other hypotheses of Theorem 4.2.1 hold in Example 4.2.1. -/
theorem example_4_2_1_regular : game421.S.Nonempty ∧ IsCompact game421.S ∧
    ∀ i, ∀ x ∈ game421.others i,
      UpperSemicontinuousOn (fun y => game421.f i (Function.update x i y))
        (game421.feasible i x) := by
  refine ⟨⟨fun _ => 0, Or.inl ⟨rfl, le_rfl, one_pos⟩⟩, ?_, fun i x _ => ?_⟩
  · have hS : game421.S = {x : Fin 2 → ℝ | x 0 = x 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} ∪
        {x : Fin 2 → ℝ | (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ 1 ≤ x 1 ∧ x 1 ≤ 2} := by
      ext x
      constructor
      · rintro (⟨h1, h2, h3⟩ | h)
        · exact Or.inl ⟨h1, h2, h3.le⟩
        · exact Or.inr h
      · rintro (⟨h1, h2, h3⟩ | h)
        · rcases h3.lt_or_eq with h3 | h3
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr ⟨by constructor <;> linarith, by constructor <;> linarith⟩
        · exact Or.inr h
    have c0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
    have c1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
    refine (isCompact_Icc (a := (fun _ => 0 : Fin 2 → ℝ)) (b := fun _ => 2)).of_isClosed_subset
      ?_ ?_
    · rw [hS]
      refine IsClosed.union ?_ ?_
      · exact (isClosed_eq c0 c1).inter
          ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))
      · exact ((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const)).inter
          ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))
    · rintro x (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩,
          Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩,
          Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩⟩
  · simp only [Function.update_self]
    exact continuous_id.continuousOn.upperSemicontinuousOn

/-- The equilibrium points of Example 4.2.1 are the points `(z, z)` with `z` in `[0, 1) ∪ {2}`. -/
theorem example_4_2_1_equilibria :
    {x | game421.IsEquilibrium x} = (fun z : ℝ => (fun _ => z : Fin 2 → ℝ)) ''
      (Set.Ico 0 1 ∪ {2}) := by
  ext x
  constructor
  · rintro ⟨hx | ⟨h1, h2⟩, h⟩
    · refine ⟨x 1, Or.inl hx.2, ?_⟩
      funext i
      fin_cases i
      · exact hx.1.symm
      · rfl
    · have h3 := h 0 2 (Or.inr (by simpa using h2))
      have h4 := h 1 2 (Or.inr (by simpa using h1))
      simp only [Function.update_self] at h3 h4
      refine ⟨2, Or.inr rfl, ?_⟩
      funext i
      fin_cases i
      · exact le_antisymm h3 h1.2
      · exact le_antisymm h4 h2.2
  · rintro ⟨z, hz | hz, rfl⟩
    · refine ⟨Or.inl ⟨rfl, hz.1, hz.2⟩, Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
      · rcases hy with ⟨h1, -⟩ | ⟨-, h2, -⟩
        · simpa using h1.le
        · exact absurd hz.2 (not_lt.2 (by simpa using h2))
      · rcases hy with ⟨h1, -⟩ | ⟨⟨h2, -⟩, -⟩
        · simpa using h1.ge
        · exact absurd hz.2 (not_lt.2 (by simpa using h2))
    · obtain rfl : z = 2 := hz
      refine ⟨Or.inr (by norm_num), Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
      · rcases hy with ⟨h1, -, h2⟩ | ⟨⟨-, h2⟩, -⟩
        · norm_num at h2
        · simpa using h2
      · rcases hy with ⟨h1, -, h2⟩ | ⟨-, -, h2⟩
        · simp only [Function.update_self] at h2 ⊢
          linarith
        · simpa using h2

/-- **Example 4.2.1** (Topkis, p. 182). The hypotheses of Theorem 4.2.1 hold and the set of
equilibrium points is `{(z, z) : z ∈ [0, 1) ∪ {2}}`. This set is not closed. It is a complete
lattice and a sublattice of `ℝ²`, but it is not subcomplete. -/
theorem example_4_2_1 :
    game421.IsSupermodular ∧ game421.S.Nonempty ∧ IsCompact game421.S ∧
    (∀ i, ∀ x ∈ game421.others i,
      UpperSemicontinuousOn (fun y => game421.f i (Function.update x i y))
        (game421.feasible i x)) ∧
    {x | game421.IsEquilibrium x} = (fun z : ℝ => (fun _ => z : Fin 2 → ℝ)) ''
      (Set.Ico 0 1 ∪ {2}) ∧
    ¬ IsClosed {x | game421.IsEquilibrium x} ∧
    IsCompleteLatticeOn {x | game421.IsEquilibrium x} ∧
    IsSublattice {x | game421.IsEquilibrium x} ∧ ¬ IsSubcomplete {x | game421.IsEquilibrium x} := by
  obtain ⟨h1, h2, h3⟩ := example_4_2_1_regular
  have hcl : ¬ IsClosed {x | game421.IsEquilibrium x} := by
    intro h
    have hc : Continuous fun z : ℝ => (fun _ => z : Fin 2 → ℝ) :=
      continuous_pi fun _ => continuous_id
    have h4 := h.preimage hc
    have hinj : Function.Injective fun z : ℝ => (fun _ => z : Fin 2 → ℝ) :=
      fun a b hab => congrFun hab 0
    rw [example_4_2_1_equilibria, Set.preimage_image_eq _ hinj] at h4
    have h5 : closure (Set.Ico (0 : ℝ) 1) ⊆ Set.Ico 0 1 ∪ {2} :=
      closure_minimal Set.subset_union_left h4
    rw [closure_Ico zero_ne_one] at h5
    rcases h5 (Set.right_mem_Icc.2 zero_le_one) with h6 | h6
    · exact lt_irrefl _ h6.2
    · norm_num at h6
  have hsub : IsSublattice {x | game421.IsEquilibrium x} := by
    rw [example_4_2_1_equilibria]
    constructor
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases le_total a b with h | h
      · exact ⟨b, hb, by funext i; simp [h]⟩
      · exact ⟨a, ha, by funext i; simp [h]⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases le_total a b with h | h
      · exact ⟨a, ha, by funext i; simp [h]⟩
      · exact ⟨b, hb, by funext i; simp [h]⟩
  refine ⟨example_4_2_1_supermodular, h1, h2, h3, example_4_2_1_equilibria, hcl,
    (theorem_4_2_1 example_4_2_1_supermodular h1 h2 h3).2.1, hsub, fun h => hcl ?_⟩
  exact ((theorem_2_3_1 hsub).1 h).isClosed

/-- In Example 4.2.1 the correspondence `S₁(x₋₁)` is not lower semicontinuous, so the condition of
`claim_4_2_equilibria_compact` that fails is this one (Topkis, p. 182). -/
theorem claim_4_2_example_not_lsc :
    ¬ IsLscCorrOn (game421.feasible 0) (game421.others 0) ∧
      ∀ i, Continuous (game421.f i) := by
  refine ⟨fun h => ?_, fun i => continuous_apply i⟩
  have hlt : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) < 1 := fun k => by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hnn : ∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 1) := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    linarith
  have hlim : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  obtain ⟨w, hw, hw2⟩ := h (fun k _ => 1 - 1 / ((k : ℝ) + 1))
    (fun k => ⟨1 - 1 / ((k : ℝ) + 1), Or.inl ⟨by simp, by simpa using hnn k,
      by simpa using hlt k⟩⟩) (fun _ => 1) ⟨1, Or.inr (by norm_num)⟩
    (tendsto_pi_nhds.2 fun _ => hlim) 2 (Or.inr (by norm_num))
  have hw3 : ∀ k, w k ≤ 1 := fun k => by
    rcases hw k with ⟨h1, -, h2⟩ | ⟨-, h2, -⟩
    · have h1' : w k = 1 - 1 / ((k : ℝ) + 1) := by simpa using h1
      rw [h1']; exact (hlt k).le
    · exact absurd (hlt k) (not_lt.2 (by simpa using h2))
  have := le_of_tendsto' hw2 hw3
  norm_num at this

/-! ### Example 4.2.2 -/

/-- The game of Example 4.2.2: three players, `S = [0, 1]³` and `fᵢ(x) = x₁ x₂ x₃` for each `i`. -/
abbrev game422 : Game (Fin 3) fun _ => ℝ where
  S := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  f _ x := x 0 * x 1 * x 2

/-- In Example 4.2.2 the strategies of the players other than `i` lie in `[0, 1]`. -/
theorem example_4_2_2_others {i j : Fin 3} {x : Fin 3 → ℝ} (hx : x ∈ game422.others i)
    (hj : j ≠ i) : 0 ≤ x j ∧ x j ≤ 1 := by
  obtain ⟨y, hy⟩ := hx
  have h : 0 ≤ Function.update x i y j ∧ Function.update x i y j ≤ 1 := hy j
  rwa [Function.update_of_ne hj] at h

/-- The game of Example 4.2.2 is supermodular. -/
theorem example_4_2_2_supermodular : game422.IsSupermodular := by
  refine ⟨⟨fun p hp q hq i => ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2 (hq i).2⟩,
    fun p hp q hq i => ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2⟩⟩, ?_, ?_⟩
  · intro i x _ a _ b _
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ hab x hx z hz hxz
    have key : ∀ j k : Fin 3, j ≠ i → k ≠ i → (b - a) * (x j * x k) ≤ (b - a) * (z j * z k) :=
      fun j k hj hk => mul_le_mul_of_nonneg_left (mul_le_mul (hxz j hj) (hxz k hk)
        (example_4_2_2_others hx hk).1 (example_4_2_2_others hz hj).1) (sub_nonneg.2 hab)
    fin_cases i
    · have := key 1 2 (by decide) (by decide)
      simp [Function.update]
      linarith
    · have := key 0 2 (by decide) (by decide)
      simp [Function.update]
      linarith
    · have := key 0 1 (by decide) (by decide)
      simp [Function.update]
      linarith

/-- The other hypotheses of Theorem 4.2.1 hold in Example 4.2.2; `S` is a product. -/
theorem example_4_2_2_regular : game422.S.Nonempty ∧ IsCompact game422.S ∧ game422.IsProduct ∧
    ∀ i, ∀ x ∈ game422.others i,
      UpperSemicontinuousOn (fun y => game422.f i (Function.update x i y))
        (game422.feasible i x) := by
  refine ⟨⟨fun _ => 0, fun i => ⟨le_rfl, zero_le_one⟩⟩, ?_, ?_, fun i x _ => ?_⟩
  · have : game422.S = Set.Icc (fun _ => 0) fun _ => 1 := by
      ext x
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [this]
    exact isCompact_Icc
  · refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx i => ?_
    obtain ⟨w, hw, hwi⟩ := hx i trivial
    have hwi' : w i = x i := hwi
    rw [← hwi']
    exact hw i
  · have hc : Continuous fun y : ℝ => Function.update x i y :=
      continuous_const.update i continuous_id
    exact ((((continuous_apply 0).comp hc).mul ((continuous_apply 1).comp hc)).mul
      ((continuous_apply 2).comp hc)).continuousOn.upperSemicontinuousOn

/-- The equilibrium points of Example 4.2.2. -/
theorem example_4_2_2_equilibria :
    {x | game422.IsEquilibrium x} = {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![z, 0, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, z, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, 0, z]} ∪ {![1, 1, 1]} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    have hf : ∀ i, (1 : ℝ) ∈ game422.feasible i x := fun i j => by
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using hx j
    have h0 : 1 * x 1 * x 2 ≤ x 0 * x 1 * x 2 := h 0 1 (hf 0)
    have h1 : x 0 * 1 * x 2 ≤ x 0 * x 1 * x 2 := h 1 1 (hf 1)
    have h2 : x 0 * x 1 * 1 ≤ x 0 * x 1 * x 2 := h 2 1 (hf 2)
    have ext3 : ∀ a b c : ℝ, x 0 = a → x 1 = b → x 2 = c → x = ![a, b, c] := by
      intro a b c ha hb hc
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    rcases (hx 0).1.eq_or_lt with e0 | e0
    · rcases (hx 1).1.eq_or_lt with e1 | e1
      · exact Or.inl (Or.inr ⟨x 2, hx 2, ext3 _ _ _ e0.symm e1.symm rfl⟩)
      · rcases (hx 2).1.eq_or_lt with e2 | e2
        · exact Or.inl (Or.inl (Or.inr ⟨x 1, hx 1, ext3 _ _ _ e0.symm rfl e2.symm⟩))
        · rw [← e0] at h0
          have := mul_pos e1 e2
          linarith
    · rcases (hx 1).1.eq_or_lt with e1 | e1
      · rcases (hx 2).1.eq_or_lt with e2 | e2
        · exact Or.inl (Or.inl (Or.inl ⟨x 0, hx 0, ext3 _ _ _ rfl e1.symm e2.symm⟩))
        · rw [← e1] at h1
          have := mul_pos e0 e2
          linarith
      · rcases (hx 2).1.eq_or_lt with e2 | e2
        · rw [← e2] at h2
          have := mul_pos e0 e1
          linarith
        · refine Or.inr (ext3 _ _ _ ?_ ?_ ?_)
          · refine le_antisymm (hx 0).2 (le_of_mul_le_mul_right ?_ (mul_pos e1 e2))
            linarith
          · refine le_antisymm (hx 1).2 (le_of_mul_le_mul_right ?_ (mul_pos e0 e2))
            linarith
          · refine le_antisymm (hx 2).2 (le_of_mul_le_mul_right ?_ (mul_pos e0 e1))
            linarith
  · rintro (((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | rfl)
    · refine ⟨fun i => by fin_cases i <;> simp [hz.1, hz.2], fun i y _ => ?_⟩
      fin_cases i <;> simp [Function.update]
    · refine ⟨fun i => by fin_cases i <;> simp [hz.1, hz.2], fun i y _ => ?_⟩
      fin_cases i <;> simp [Function.update]
    · refine ⟨fun i => by fin_cases i <;> simp [hz.1, hz.2], fun i y _ => ?_⟩
      fin_cases i <;> simp [Function.update]
    · refine ⟨fun i => by fin_cases i <;> simp, fun i y hy => ?_⟩
      have h1 : y ≤ 1 := by simpa using (hy i).2
      fin_cases i <;> simpa [Function.update] using h1

/-- **Example 4.2.2** (Topkis, p. 182). The hypotheses of Theorem 4.2.1 hold. The set of equilibrium
points is a (complete) lattice, but not a sublattice of `ℝ³`: `(1, 0, 0)` and `(0, 1, 0)` are
equilibrium points and `(1, 1, 0)` is not. -/
theorem example_4_2_2 :
    game422.IsSupermodular ∧ game422.S.Nonempty ∧ IsCompact game422.S ∧
    (∀ i, ∀ x ∈ game422.others i,
      UpperSemicontinuousOn (fun y => game422.f i (Function.update x i y))
        (game422.feasible i x)) ∧
    {x | game422.IsEquilibrium x} = {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![z, 0, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, z, 0]} ∪
      {x | ∃ z ∈ Set.Icc (0 : ℝ) 1, x = ![0, 0, z]} ∪ {![1, 1, 1]} ∧
    IsCompleteLatticeOn {x | game422.IsEquilibrium x} ∧
    game422.IsEquilibrium ![1, 0, 0] ∧ game422.IsEquilibrium ![0, 1, 0] ∧
    (![1, 0, 0] ⊔ ![0, 1, 0] : Fin 3 → ℝ) = ![1, 1, 0] ∧ ¬ game422.IsEquilibrium ![1, 1, 0] ∧
    ¬ IsSublattice {x | game422.IsEquilibrium x} := by
  obtain ⟨h1, h2, -, h3⟩ := example_4_2_2_regular
  have ha : (![1, 0, 0] : Fin 3 → ℝ) ∈ {x | game422.IsEquilibrium x} := by
    rw [example_4_2_2_equilibria]
    exact Or.inl (Or.inl (Or.inl ⟨1, by simp, rfl⟩))
  have hb : (![0, 1, 0] : Fin 3 → ℝ) ∈ {x | game422.IsEquilibrium x} := by
    rw [example_4_2_2_equilibria]
    exact Or.inl (Or.inl (Or.inr ⟨1, by simp, rfl⟩))
  have hs : (![1, 0, 0] ⊔ ![0, 1, 0] : Fin 3 → ℝ) = ![1, 1, 0] := by
    funext i
    fin_cases i <;> simp
  have hn : ¬ game422.IsEquilibrium ![1, 1, 0] := by
    rintro ⟨-, h⟩
    have := h 2 1 fun j => by fin_cases j <;> simp [Function.update]
    norm_num [Function.update] at this
  refine ⟨example_4_2_2_supermodular, h1, h2, h3, example_4_2_2_equilibria,
    (theorem_4_2_1 example_4_2_2_supermodular h1 h2 h3).2.1, ha, hb, hs, hn, fun h => hn ?_⟩
  have := h.supClosed ha hb
  rwa [hs] at this

/-! ### Strong equilibrium points and Example 4.2.3 -/

/-- A **strong equilibrium point** (Topkis, pp. 182-183): no set `N'` of players can strictly
increase the sum of their payoffs with another feasible joint strategy that leaves the strategies of
the other players unchanged. -/
def Game.IsStrongEquilibrium {ι : Type*} {X : ι → Type*} (G : Game ι X) (x : ∀ i, X i) : Prop :=
  x ∈ G.S ∧ ¬ ∃ N' : Finset ι, ∃ y ∈ G.S, (∀ j, j ∉ N' → y j = x j) ∧
    ∑ i ∈ N', G.f i x < ∑ i ∈ N', G.f i y

/-- A strong equilibrium point is an equilibrium point. -/
theorem claim_4_2_strong_equilibrium {ι : Type*} [DecidableEq ι] {X : ι → Type*} {G : Game ι X}
    {x : ∀ i, X i} (h : G.IsStrongEquilibrium x) : G.IsEquilibrium x := by
  refine ⟨h.1, fun i y hy => ?_⟩
  by_contra hlt
  refine h.2 ⟨{i}, _, hy, fun j hj => ?_, by simpa using hlt⟩
  exact Function.update_of_ne (by simpa using hj) _ _

/-- The game of Example 4.2.3: `S = [0, 1]²`, `f₁(x) = -x₁² + x₂` and `f₂(x) = -x₂² + x₁`. -/
abbrev game423 : Game (Fin 2) fun _ => ℝ where
  S := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  f i x := -(x i) ^ 2 + x (1 - i)

/-- **Example 4.2.3** (Topkis, p. 183). The game is supermodular with concave payoff functions, and
`(0, 0)` is the unique equilibrium point. The joint strategy `(1/2, 1/2)` gives players 1 and 2 a
strictly larger sum of payoffs, so there is no strong equilibrium point. -/
theorem example_4_2_3 :
    game423.IsSupermodular ∧ (∀ i, ConcaveOn ℝ game423.S (game423.f i)) ∧
    {x | game423.IsEquilibrium x} = {fun _ => 0} ∧
    (fun _ => 1 / 2) ∈ game423.S ∧
    ∑ i, game423.f i (fun _ => 0) < ∑ i, game423.f i (fun _ => 1 / 2) ∧
    ¬ ∃ x, game423.IsStrongEquilibrium x := by
  have hne : ∀ i : Fin 2, 1 - i ≠ i := by decide
  have hE : {x | game423.IsEquilibrium x} = {fun _ => 0} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      funext i
      have h1 := h i 0 fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using hx j
      simp only [Function.update_self, Function.update_of_ne (hne i)] at h1
      have h2 : x i ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    · rintro rfl
      refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun i y _ => ?_⟩
      simp only [Function.update_self, Function.update_of_ne (hne i)]
      nlinarith [sq_nonneg y]
  have hhalf : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ game423.S := fun _ => by norm_num
  have hsum : ∑ i, game423.f i (fun _ => 0) < ∑ i, game423.f i (fun _ => 1 / 2) := by
    norm_num [Fin.sum_univ_two]
  refine ⟨⟨⟨fun p hp q hq i => ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2 (hq i).2⟩,
    fun p hp q hq i => ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2⟩⟩, ?_, ?_⟩,
    ?_, hE, hhalf, hsum, ?_⟩
  · intro i x _ a _ b _
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · intro i a _ b _ _ x _ z _ _
    simp only [Function.update_self, Function.update_of_ne (hne i)]
    linarith
  · intro i
    refine ⟨fun x hx y hy a b ha hb hab j => ⟨?_, ?_⟩, fun x _ y _ a b ha hb hab => ?_⟩
    · exact add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1)
    · have h1 := mul_le_mul_of_nonneg_left (hx j).2 ha
      have h2 := mul_le_mul_of_nonneg_left (hy j).2 hb
      change a * x j + b * y j ≤ 1
      linarith
    · change a * (-(x i) ^ 2 + x (1 - i)) + b * (-(y i) ^ 2 + y (1 - i)) ≤
        -(a * x i + b * y i) ^ 2 + (a * x (1 - i) + b * y (1 - i))
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  · rintro ⟨x, hx⟩
    have h1 : x ∈ {x | game423.IsEquilibrium x} := claim_4_2_strong_equilibrium hx
    rw [hE] at h1
    obtain rfl : x = fun _ => 0 := h1
    exact hx.2 ⟨Finset.univ, _, hhalf, fun j hj => absurd (Finset.mem_univ j) hj, hsum⟩

end Topkis.SupermodularGames
