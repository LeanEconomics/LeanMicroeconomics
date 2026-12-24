/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.ActivityParameters
import TopkisSupermodularFunctions.ConvexComposition

/-!
# The production game with common procurement of inputs

Topkis, *Supermodularity and Complementarity*, Section 5.5.2 (pp. 250-252), after some lemmas that
all examples of Section 5.5 use.

Firm `i` produces `x i ∈ Λ i` and has the return `r i (x i)`; each unit of its product needs
`a i j` units of input `j`, and `z` units of input `j` cost `c j z`. The activities are the
production levels, so the activities are the firms, and each firm owns its activity.

* `procurementReturn`, `IsProcurementModel`: the model; `claim_5_5_2_game`, `claim_5_5_2_charFn`.
* `claim_5_5_2_playable`, `claim_5_5_2_complementarity`, `claim_5_5_2_statics`: with concave costs
  the game is convex and optimal production levels increase with the coalition.
* `claim_5_5_2_parameter`, `claim_5_5_2_parameter_statics`, `claim_5_5_2_supermodular`,
  `claim_5_5_2_separate_components`: games with a parameter.
* `procurementInstance_model` and the theorems after it: a concrete game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι κ T : Type*}

/-! ### Lemmas for the examples -/

/-- The negative of a lower semicontinuous function is upper semicontinuous. -/
theorem tool_usc_neg {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    (h : LowerSemicontinuousOn f s) : UpperSemicontinuousOn (fun x => -f x) s := by
  intro x hx r hr
  filter_upwards [h x hx (-r) (by linarith)] with y hy
  linarith

/-- A function of one real variable is a valuation. -/
theorem tool_chain (f : ℝ → ℝ) (u v : ℝ) : f (u ⊔ v) + f (u ⊓ v) = f u + f v := by
  rcases le_total u v with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- A sum over the players outside the coalition is a valuation of the coalition. -/
theorem tool_sum_compl [Fintype ι] [DecidableEq ι] (F : ι → ℝ) (S S' : Finset ι) :
    ∑ i ∈ (S ∪ S')ᶜ, F i + ∑ i ∈ (S ∩ S')ᶜ, F i = ∑ i ∈ Sᶜ, F i + ∑ i ∈ S'ᶜ, F i := by
  have h1 := Finset.sum_add_sum_compl (S ∪ S') F
  have h2 := Finset.sum_add_sum_compl (S ∩ S') F
  have h3 := Finset.sum_add_sum_compl S F
  have h4 := Finset.sum_add_sum_compl S' F
  have h5 := Finset.sum_union_inter (s₁ := S) (s₂ := S') (f := F)
  linarith

/-- A sum of nonnegative terms over the players outside the coalition falls when the coalition
grows. -/
theorem tool_sum_compl_anti [Fintype ι] [DecidableEq ι] {F : ι → ℝ} (hF : ∀ i, 0 ≤ F i)
    {S S' : Finset ι} (h : S ⊆ S') : ∑ i ∈ S'ᶜ, F i ≤ ∑ i ∈ Sᶜ, F i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.2 h) fun i _ _ => hF i

/-- Terms outside the coalition cancel. -/
theorem tool_sum_cancel [Fintype ι] [DecidableEq ι] {F G : ι → ℝ} {S : Finset ι}
    (h : ∀ i, i ∉ S → F i = G i) : ∑ i, F i - ∑ i ∈ Sᶜ, G i = ∑ i ∈ S, F i := by
  rw [← Finset.sum_add_sum_compl S F,
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_compl.1 hi)]
  ring

/-- Terms outside the coalition that are zero can be left out. -/
theorem tool_sum_zero {M : Type*} [AddCommMonoid M] [Fintype ι] {F : ι → M} {S : Finset ι}
    (h : ∀ i, i ∉ S → F i = 0) : ∑ i, F i = ∑ i ∈ S, F i :=
  (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => h i hi).symm

/-- Two optimization problems with the same attainable returns have the same value. -/
theorem tool_sSup_image_eq {α β : Type*} {X : Set α} {Y : Set β} {u : α → ℝ} {v : β → ℝ}
    (h1 : ∀ x ∈ X, ∃ y ∈ Y, v y = u x) (h2 : ∀ y ∈ Y, ∃ x ∈ X, u x = v y) :
    sSup (u '' X) = sSup (v '' Y) := by
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h1 x hx
  · rintro ⟨y, hy, rfl⟩
    exact h2 y hy

/-- A box in `ℝ^ι` is a sublattice. -/
theorem tool_box_sublattice (Λ : ι → Set ℝ) : IsSublattice (Set.univ.pi Λ) := by
  refine ⟨fun x hx y hy i hi => ?_, fun x hx y hy i hi => ?_⟩
  · rcases le_total (x i) (y i) with h | h
    · rw [Pi.sup_apply, sup_eq_right.2 h]
      exact hy i hi
    · rw [Pi.sup_apply, sup_eq_left.2 h]
      exact hx i hi
  · rcases le_total (x i) (y i) with h | h
    · rw [Pi.inf_apply, inf_eq_left.2 h]
      exact hx i hi
    · rw [Pi.inf_apply, inf_eq_right.2 h]
      exact hy i hi

/-! ### The model -/

/-- The return `g(x, S)` in the production game with common procurement (Topkis, p. 251). -/
noncomputable def procurementReturn [Fintype ι] [DecidableEq ι] [Fintype κ] (a : ι → κ → ℝ)
    (r : ι → ℝ → ℝ) (c : κ → ℝ → ℝ) (x : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, r i (x i) - ∑ i ∈ Sᶜ, r i 0 - ∑ j, c j (∑ i, a i j * x i)

variable (a : ι → κ → ℝ) (r : ι → ℝ → ℝ) (c : κ → ℝ → ℝ) (Λ : ι → Set ℝ)

/-- The assumptions on the **production game with common procurement** (Topkis, pp. 250-251). -/
structure IsProcurementModel [Fintype ι] [DecidableEq ι] [Fintype κ] : Prop where
  zero_mem : ∀ i, 0 ∈ Λ i
  nonneg : ∀ i, ∀ u ∈ Λ i, 0 ≤ u
  input_nonneg : ∀ i j, 0 ≤ a i j
  cost_zero : ∀ j, c j 0 = 0
  bddAbove : ∀ S, BddAbove ((fun x => procurementReturn a r c x S) '' Set.univ.pi Λ)

variable {a r c Λ} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem procurementReturn_eq {x : ι → ℝ} {S : Finset ι} (hx : ∀ i, i ∉ S → x i = 0) :
    procurementReturn a r c x S =
      ∑ i ∈ S, r i (x i) - ∑ j, c j (∑ i ∈ S, a i j * x i) := by
  have h1 : ∑ i, r i (x i) - ∑ i ∈ Sᶜ, r i 0 = ∑ i ∈ S, r i (x i) :=
    tool_sum_cancel fun i hi => by rw [hx i hi]
  have h2 : ∀ j, ∑ i, a i j * x i = ∑ i ∈ S, a i j * x i := fun j =>
    tool_sum_zero fun i hi => by rw [hx i hi, mul_zero]
  simp only [procurementReturn, h1, h2]

omit [Fintype ι] [DecidableEq ι] in
/-- The levels of the firms outside the coalition are zero. -/
theorem coalitionSet_some_apply {L : Set (ι → ℝ)} {S : Finset ι} {x : ι → ℝ}
    (hx : x ∈ coalitionSet some L S) (i : ι) (hi : i ∉ S) : x i = 0 :=
  hx.2 i i rfl hi

/-- **The production game with common procurement is an activity optimization game** (Topkis,
p. 251). -/
theorem claim_5_5_2_game (h : IsProcurementModel a r c Λ) :
    IsActivityGame some (procurementReturn a r c) (Set.univ.pi Λ) where
  zero_mem := fun i _ => h.zero_mem i
  nonneg := fun x hx i => h.nonneg i _ (hx i trivial)
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    rw [procurementReturn_eq (x := 0) fun _ _ => rfl]
    simp [h.cost_zero]
  public_return := fun x hx => by
    rw [procurementReturn_eq (coalitionSet_some_apply hx)]
    simp [h.cost_zero]

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 251). -/
theorem claim_5_5_2_charFn (h : IsProcurementModel a r c Λ) (S : Finset ι) :
    charFn some (procurementReturn a r c) (Set.univ.pi Λ) S =
      sSup ((fun x : ι → ℝ => ∑ i ∈ S, r i (x i) - ∑ j, c j (∑ i ∈ S, a i j * x i)) ''
        {x | ∀ i ∈ S, x i ∈ Λ i}) := by
  refine tool_sSup_image_eq (fun x hx => ⟨x, fun i _ => hx.1 i trivial,
    (procurementReturn_eq (coalitionSet_some_apply hx)).symm⟩) fun y hy => ?_
  have h0 : ∀ i, i ∉ S → S.piecewise y 0 i = 0 := fun i hi => by simp [hi]
  refine ⟨S.piecewise y 0, ⟨fun i _ => ?_, fun i k hk hi => ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · simpa [hi] using hy i hi
    · simpa [hi] using h.zero_mem i
  · obtain rfl : i = k := Option.some.inj hk
    exact h0 i hi
  · rw [procurementReturn_eq h0]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- The game is **playable** if the sets `Λ i` are compact, the returns are upper semicontinuous and
the input costs are lower semicontinuous (Topkis, p. 251). Boundedness of the return is then
automatic, see `IsPlayable.bddAbove`. -/
theorem claim_5_5_2_playable (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j)
    (hΛ : ∀ i, IsCompact (Λ i)) (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hc : ∀ j, LowerSemicontinuousOn (c j) (Set.Ici 0)) :
    IsPlayable some (procurementReturn a r c) (Set.univ.pi Λ) := by
  refine ⟨isCompact_univ_pi hΛ, fun S => ?_⟩
  have h1 : UpperSemicontinuousOn (fun x : ι → ℝ => ∑ i, r i (x i)) (coalitionSet some
      (Set.univ.pi Λ) S) := upperSemicontinuousOn_sum fun i _ =>
    (hr i).comp (g := fun x : ι → ℝ => x i) (continuous_apply i).continuousOn
      fun x hx => hx.1 i trivial
  have h2 : LowerSemicontinuousOn (fun x : ι → ℝ => ∑ j, c j (∑ i, a i j * x i))
      (coalitionSet some (Set.univ.pi Λ) S) := lowerSemicontinuousOn_sum fun j _ =>
    (hc j).comp (g := fun x : ι → ℝ => ∑ i, a i j * x i)
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).continuousOn
      fun x hx => Finset.sum_nonneg fun i _ => mul_nonneg (ha i j) (h0 i _ (hx.1 i trivial))
  have h3 := (h1.add (upperSemicontinuousOn_const (z := -∑ i ∈ Sᶜ, r i 0))).add (tool_usc_neg h2)
  have h4 : (fun x => procurementReturn a r c x S) = fun x => ∑ i, r i (x i) +
      -∑ i ∈ Sᶜ, r i 0 + -∑ j, c j (∑ i, a i j * x i) :=
    funext fun x => by simp only [procurementReturn]; ring
  rw [h4]
  exact h3

/-- **Complementarity** (Topkis, p. 251): with concave input costs the production game with common
procurement is an activity optimization game with complementarity. -/
theorem claim_5_5_2_complementarity (h : IsProcurementModel a r c Λ)
    (hc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (c j)) :
    IsComplementaryActivityGame some (procurementReturn a r c) (Set.univ.pi Λ) := by
  refine ⟨claim_5_5_2_game h, tool_box_sublattice Λ, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, r i ((x ⊔ y) i) + ∑ i, r i ((x ⊓ y) i) = ∑ i, r i (x i) + ∑ i, r i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain (r i) (x i) (y i)
  have h2 := tool_sum_compl (fun i => r i 0) S S'
  have h3 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun j _ =>
    lemma_2_6_2_a_concave (a := fun i => a i j) (tool_box_sublattice Λ)
      (fun x hx => Finset.sum_nonneg fun i _ =>
        mul_nonneg (h.input_nonneg i j) (h.nonneg i _ (hx i trivial)))
      (fun i => h.input_nonneg i j) (hc j)) hx.1 hy.1
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, procurementReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  linarith

/-- **Consequences** (Topkis, p. 251): with concave costs and the conditions for a playable game,
the game is convex, the values are attained, and optimal production levels increase with the
coalition, as do the greatest and the least optimal levels. -/
theorem claim_5_5_2_statics (h : IsProcurementModel a r c Λ)
    (hc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (c j)) (hΛ : ∀ i, IsCompact (Λ i))
    (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hl : ∀ j, LowerSemicontinuousOn (c j) (Set.Ici 0)) :
    IsConvexGame (charFn some (procurementReturn a r c) (Set.univ.pi Λ)) ∧
      (∀ S, IsGreatest ((fun x => procurementReturn a r c x S) ''
        coalitionSet some (Set.univ.pi Λ) S)
          (charFn some (procurementReturn a r c) (Set.univ.pi Λ) S)) ∧
        IncreasingCorrOn (optimalLevels some (procurementReturn a r c) (Set.univ.pi Λ)) Set.univ ∧
          IncreasingExtremes (optimalLevels some (procurementReturn a r c) (Set.univ.pi Λ))
            Set.univ :=
  claim_5_4_statics (claim_5_5_2_complementarity h hc)
    (claim_5_5_2_playable h.nonneg h.input_nonneg hΛ hr hl)

/-! ### Games with a parameter -/

variable {R : T → ι → ℝ → ℝ} {C : T → κ → ℝ → ℝ}

/-- **Complementary parameter** (Topkis, p. 251): the parameter is complementary if the returns have
increasing differences in the production level and the parameter, the input costs have decreasing
differences in the quantity and the parameter, and the returns at level `0` increase with the
parameter. -/
theorem claim_5_5_2_parameter [Preorder T] (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j)
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ j, DecreasingDiffOn (fun z t => C t j z) (Set.Ici 0 ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) :
    IsActivityParameter some (fun t => procurementReturn a (R t) (C t)) (Set.univ.pi Λ) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have h1 : ∑ i, (R t' i (x i) - R t i (x i)) ≤ ∑ i, (R t' i (y i) - R t i (y i)) :=
    Finset.sum_le_sum fun i _ => hR i (hxy i) ht ⟨hx.1 i trivial, trivial⟩
      ⟨hy.1 i trivial, trivial⟩ ⟨hx.1 i trivial, trivial⟩ ⟨hy.1 i trivial, trivial⟩
  have h2 : ∑ i ∈ S'ᶜ, (R t' i 0 - R t i 0) ≤ ∑ i ∈ Sᶜ, (R t' i 0 - R t i 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have hn : ∀ z ∈ Set.univ.pi Λ, ∀ j, 0 ≤ ∑ i, a i j * z i := fun z hz j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i j) (h0 i _ (hz i trivial))
  have h3 : ∑ j, (-C t' j (∑ i, a i j * x i) - -C t j (∑ i, a i j * x i)) ≤
      ∑ j, (-C t' j (∑ i, a i j * y i) - -C t j (∑ i, a i j * y i)) :=
    Finset.sum_le_sum fun j _ => hC j
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (ha i j)) ht
      ⟨hn x hx.1 j, trivial⟩ ⟨hn y hy.1 j, trivial⟩ ⟨hn x hx.1 j, trivial⟩ ⟨hn y hy.1 j, trivial⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1 h2 h3
  simp only [procurementReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, pp. 251-252): optimal production levels, the extreme
points of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_2_parameter_statics [Preorder T]
    (h : ∀ t, IsProcurementModel a (R t) (C t) Λ)
    (hc : ∀ t j, ConcaveOn ℝ (Set.Ici 0) (C t j))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ j, DecreasingDiffOn (fun z t => C t j z) (Set.Ici 0 ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn some (procurementReturn a (R t) (C t)) (Set.univ.pi Λ)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels some (procurementReturn a (R t) (C t))
      (Set.univ.pi Λ) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨fun S t => hT.elim t, fun π t => hT.elim t, fun t => hT.elim t, fun t => hT.elim t⟩
  · exact claim_5_4_parameter_statics (fun t => claim_5_5_2_complementarity (h t) (hc t))
      (claim_5_5_2_parameter (h t₀).nonneg (h t₀).input_nonneg hR hC hz)

/-- **Supermodular parameter** (Topkis, p. 252): if moreover the returns are supermodular and the
input costs submodular in the parameter, and the returns at level `0` are submodular in it (the book
assumes that they do not depend on it), then the parameter is supermodular. -/
theorem claim_5_5_2_supermodular [Lattice T] (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u)
    (ha : ∀ i j, 0 ≤ a i j)
    (hR : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC : ∀ j, ∀ z, 0 ≤ z → SubmodularOn (fun t => C t j z) Set.univ)
    (hz : ∀ i, SubmodularOn (fun t => R t i 0) Set.univ) :
    IsSupermodularParameter some (fun t => procurementReturn a (R t) (C t)) (Set.univ.pi Λ) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum Finset.univ (fun i _ => hR i (x i) (hx.1 i trivial))
    (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Sᶜ fun i _ => hz i)
    (Set.mem_univ t) (Set.mem_univ t')
  have h3 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun j _ =>
    hC j (∑ i, a i j * x i) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha i j) (h0 i _ (hx.1 i trivial)))) (Set.mem_univ t) (Set.mem_univ t')
  simp only [procurementReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 252). -/
theorem claim_5_5_2_supermodular_charFn [Lattice T]
    (h : ∀ t, IsProcurementModel a (R t) (C t) Λ)
    (hc : ∀ t j, ConcaveOn ℝ (Set.Ici 0) (C t j))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ j, DecreasingDiffOn (fun z t => C t j z) (Set.Ici 0 ×ˢ Set.univ))
    (hR' : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC' : ∀ j, ∀ z, 0 ≤ z → SubmodularOn (fun t => C t j z) Set.univ)
    (hz : ∀ i t t', R t i 0 = R t' i 0) (S : Finset ι) :
    SupermodularOn (fun t => charFn some (procurementReturn a (R t) (C t)) (Set.univ.pi Λ) S)
      Set.univ := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact fun t => hT.elim t
  · refine theorem_5_4_5 (fun t => claim_5_5_2_complementarity (h t) (hc t))
      (claim_5_5_2_parameter (h t₀).nonneg (h t₀).input_nonneg hR hC fun i t t' _ =>
        (hz i t t').le) (claim_5_5_2_supermodular (h t₀).nonneg (h t₀).input_nonneg hR' hC'
          fun i => submodularOn_iff.2 fun t _ t' _ => ?_) S
    simp only [hz i _ t₀, le_refl]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- A function of one component of a vector parameter is a valuation. -/
theorem tool_component (F : ℝ → ℝ) (P : Sublattice (ι → ℝ)) (i : ι) :
    SupermodularOn (fun t : P => F (t.1 i)) Set.univ ∧
      SubmodularOn (fun t : P => F (t.1 i)) Set.univ :=
  ⟨fun t _ t' _ => (tool_chain F (t.1 i) (t'.1 i)).ge,
    submodularOn_iff.2 fun t _ t' _ => (tool_chain F (t.1 i) (t'.1 i)).le⟩

/-- **Parameters with separate components** (Topkis, p. 252): the conditions for a supermodular
parameter hold if `T` is a sublattice of `ℝ^{n+k}`, the return of firm `i` depends only on the
component `i` and the cost of input `j` only on the component `n + j` of the parameter. The returns
at level `0` may depend on the parameter here. -/
theorem claim_5_5_2_separate_components (P : Sublattice (ι ⊕ κ → ℝ)) (ρ : ι → ℝ → ℝ → ℝ)
    (γ : κ → ℝ → ℝ → ℝ) (h0 : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j) :
    IsSupermodularParameter some (fun t : P => procurementReturn a
      (fun i u => ρ i (t.1 (Sum.inl i)) u) fun j z => γ j (t.1 (Sum.inr j)) z)
        (Set.univ.pi Λ) :=
  claim_5_5_2_supermodular h0 ha
    (fun i u _ => (tool_component (fun s => ρ i s u) P (Sum.inl i)).1)
    (fun j z _ => (tool_component (fun s => γ j s z) P (Sum.inr j)).2)
    fun i => (tool_component (fun s => ρ i s 0) P (Sum.inl i)).2

/-! ### An instance -/

/-- The cost `2 z` for `z ≤ 1` and `1 + z` for more: a concave cost function. -/
noncomputable def discountCost (z : ℝ) : ℝ := min (2 * z) (1 + z)

/-- The cost function `discountCost` is concave. -/
theorem discountCost_concave : ConcaveOn ℝ (Set.Ici 0) discountCost := by
  have h1 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun z => 2 * z :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h2 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun z => 1 + z :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]; linear_combination hab)⟩
  exact h1.inf h2

/-- An instance of the model with a parameter: production levels in `[0, 1]`, one unit of one input
for each unit of output, returns `(t + 1) u` for `t ≥ 0`, and the input cost `discountCost`. -/
theorem procurementInstance_model (t : NNReal) :
    IsProcurementModel (ι := ι) (κ := Unit) (fun _ _ => 1) (fun _ u => ((t : ℝ) + 1) * u)
      (fun _ => discountCost) fun _ => Set.Icc 0 1 where
  zero_mem := fun _ => ⟨le_rfl, zero_le_one⟩
  nonneg := fun _ _ hu => hu.1
  input_nonneg := fun _ _ => zero_le_one
  cost_zero := fun _ => by simp [discountCost]
  bddAbove := fun S => by
    refine (isCompact_univ_pi fun _ : ι => isCompact_Icc).bddAbove_image ?_
    unfold procurementReturn discountCost
    fun_prop

/-- The instance satisfies all conditions of Section 5.5.2, so that all consequences hold for it. -/
theorem procurementInstance_statics :
    (∀ t : NNReal, IsConvexGame (charFn some (procurementReturn (ι := ι) (κ := Unit)
      (fun _ _ => 1) (fun _ u => ((t : ℝ) + 1) * u) fun _ => discountCost)
        (Set.univ.pi fun _ => Set.Icc 0 1))) ∧
      Monotone fun t : NNReal => shapley (charFn some (procurementReturn (ι := ι) (κ := Unit)
        (fun _ _ => 1) (fun _ u => ((t : ℝ) + 1) * u) fun _ => discountCost)
          (Set.univ.pi fun _ => Set.Icc 0 1)) := by
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_2_complementarity (procurementInstance_model t)
    fun _ => discountCost_concave), (claim_5_5_2_parameter_statics procurementInstance_model
      (fun _ _ => discountCost_concave) (fun i u v s t huv hst _ _ _ _ => ?_)
      (fun j u v s t _ _ _ _ _ _ => by simp) (fun i s t _ => by simp) _ rfl).2.2.2⟩
  have : (s : ℝ) ≤ t := hst
  nlinarith

/-- In the instance with `t = 1` a nonempty coalition earns the number of its members minus `1`: a
firm alone earns nothing, and joint procurement pays. -/
theorem procurementInstance_values {S : Finset ι} (hS : S.Nonempty) :
    charFn some (procurementReturn (ι := ι) (κ := Unit) (fun _ _ => 1)
      (fun _ u => (((1 : NNReal) : ℝ) + 1) * u) fun _ => discountCost)
        (Set.univ.pi fun _ => Set.Icc 0 1) S = (S.card : ℝ) - 1 := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h0 : ∀ i, i ∉ S → S.piecewise (1 : ι → ℝ) 0 i = 0 := fun i hi => by simp [hi]
  have h1 : ∑ i ∈ S, S.piecewise (1 : ι → ℝ) 0 i = S.card := by
    have h : ∀ i ∈ S, S.piecewise (1 : ι → ℝ) 0 i = 1 := fun i hi => by simp [hi]
    rw [Finset.sum_congr rfl h]
    simp
  have h2 : procurementReturn (ι := ι) (κ := Unit) (fun _ _ => 1)
      (fun _ u => (((1 : NNReal) : ℝ) + 1) * u) (fun _ => discountCost)
        (S.piecewise 1 0) S = S.card - 1 := by
    rw [procurementReturn_eq h0]
    simp only [← Finset.mul_sum, h1, Finset.univ_unique, Finset.sum_singleton, discountCost,
      NNReal.coe_one, one_mul]
    rw [min_eq_right (by linarith)]
    ring
  rw [← h2]
  refine charFn_eq_of_optimal ⟨⟨fun i _ => ?_, fun i k hk hi => ?_⟩, fun y hy => ?_⟩
  · by_cases hi : i ∈ S <;> simp [hi]
  · obtain rfl : i = k := Option.some.inj hk
    exact h0 i hi
  · simp only [h2]
    rw [procurementReturn_eq (coalitionSet_some_apply hy)]
    have h3 : ∑ i ∈ S, y i ≤ S.card := by
      simpa using Finset.sum_le_card_nsmul S y 1 fun i _ => (hy.1 i trivial).2
    simp only [← Finset.mul_sum, Finset.univ_unique, Finset.sum_singleton, discountCost,
      NNReal.coe_one, one_mul]
    rcases min_choice (2 * ∑ i ∈ S, y i) (1 + ∑ i ∈ S, y i) with h | h <;> rw [h] <;> linarith

end Topkis.ActivityGames
