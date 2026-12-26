/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.ProcurementGame

/-!
# The waste disposal game

Topkis, *Supermodularity and Complementarity*, Section 5.5.5 (pp. 256-258).

Firm `i` generates `w i` units of waste, treats `x i ∈ [0, w i]` of them at the cost `b i (x i)`,
and pays `c i z` for the purification of its water if `z` units of untreated waste are in the lake.
The activities are the treatment levels, and each firm owns its activity.

* `wasteReturn`, `IsWasteModel`: the model; `claim_5_5_5_game`, `claim_5_5_5_charFn`.
* `claim_5_5_5_playable`, `claim_5_5_5_complementarity`, `claim_5_5_5_statics`: if the purification
  costs are increasing and concave the game is convex and optimal treatment levels increase with the
  coalition.
* `claim_5_5_5_parameter`, `claim_5_5_5_parameter_statics`, `claim_5_5_5_supermodular`: games with
  a parameter.
* `claim_5_5_5_linear`, `claim_5_5_5_linear_values`: the linear model of Shapley and Shubik, which
  is the instance of the model given here.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι T : Type*} [Fintype ι] [DecidableEq ι]

/-- The set `L` of the feasible treatment levels (Topkis, p. 257). -/
def wasteSet (w : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun i => Set.Icc 0 (w i)

/-- The return `g(x, S)` in the waste disposal game (Topkis, p. 257). -/
noncomputable def wasteReturn (r : ι → ℝ) (b c : ι → ℝ → ℝ) (w : ι → ℝ) (x : ι → ℝ)
    (S : Finset ι) : ℝ :=
  ∑ i ∈ S, r i - ∑ i, b i (x i) + ∑ i ∈ Sᶜ, b i 0 - ∑ i ∈ S, c i (∑ k, w k - ∑ k, x k)

/-- The assumptions on the **waste disposal game** (Topkis, pp. 256-257). -/
structure IsWasteModel (r : ι → ℝ) (b c : ι → ℝ → ℝ) (w : ι → ℝ) : Prop where
  waste_nonneg : ∀ i, 0 ≤ w i
  treatment_zero : ∀ i, b i 0 = 0
  bddAbove : ∀ S, BddAbove ((fun x => wasteReturn r b c w x S) '' wasteSet w)

variable {r : ι → ℝ} {b c : ι → ℝ → ℝ} {w : ι → ℝ}

omit [DecidableEq ι] in
/-- The untreated waste lies between `0` and the total waste. -/
theorem untreated_mem {x : ι → ℝ} (hx : x ∈ wasteSet w) :
    ∑ k, w k - ∑ k, x k ∈ Set.Icc 0 (∑ k, w k) :=
  ⟨sub_nonneg.2 (Finset.sum_le_sum fun i _ => (hx i trivial).2),
    sub_le_self _ (Finset.sum_nonneg fun i _ => (hx i trivial).1)⟩

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem wasteReturn_eq (hb : ∀ i, b i 0 = 0) {x : ι → ℝ} {S : Finset ι}
    (hx : ∀ i, i ∉ S → x i = 0) : wasteReturn r b c w x S =
      ∑ i ∈ S, r i - ∑ i ∈ S, b i (x i) - ∑ i ∈ S, c i (∑ k, w k - ∑ k ∈ S, x k) := by
  have h1 : ∑ i, b i (x i) = ∑ i ∈ S, b i (x i) :=
    tool_sum_zero fun i hi => by rw [hx i hi, hb]
  have h2 : ∑ i, x i = ∑ i ∈ S, x i := tool_sum_zero hx
  have h3 : ∑ i ∈ Sᶜ, b i 0 = 0 := Finset.sum_eq_zero fun i _ => hb i
  rw [wasteReturn, h1, h2, h3, add_zero]

/-- **The waste disposal game is an activity optimization game** (Topkis, p. 257). -/
theorem claim_5_5_5_game (h : IsWasteModel r b c w) :
    IsActivityGame some (wasteReturn r b c w) (wasteSet w) where
  zero_mem := fun i _ => ⟨le_rfl, h.waste_nonneg i⟩
  nonneg := fun _ hx i => (hx i trivial).1
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    rw [wasteReturn_eq h.treatment_zero (x := 0) fun _ _ => rfl]
    simp
  public_return := fun x hx => by
    rw [wasteReturn_eq h.treatment_zero (coalitionSet_some_apply hx)]
    simp

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 257). -/
theorem claim_5_5_5_charFn (h : IsWasteModel r b c w) (S : Finset ι) :
    charFn some (wasteReturn r b c w) (wasteSet w) S =
      sSup ((fun x : ι → ℝ => ∑ i ∈ S, r i - ∑ i ∈ S, b i (x i) -
        ∑ i ∈ S, c i (∑ k, w k - ∑ k ∈ S, x k)) '' {x | ∀ i ∈ S, x i ∈ Set.Icc 0 (w i)}) := by
  refine tool_sSup_image_eq (fun x hx => ⟨x, fun i _ => hx.1 i trivial,
    (wasteReturn_eq h.treatment_zero (coalitionSet_some_apply hx)).symm⟩) fun y hy => ?_
  have h0 : ∀ i, i ∉ S → S.piecewise y 0 i = 0 := fun i hi => by simp [hi]
  refine ⟨S.piecewise y 0, ⟨fun i _ => ?_, fun i k hk hi => ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · simpa [hi] using hy i hi
    · simpa [hi] using h.waste_nonneg i
  · obtain rfl : i = k := Option.some.inj hk
    exact h0 i hi
  · have h1 : ∑ i ∈ S, S.piecewise y 0 i = ∑ i ∈ S, y i :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    have h2 : ∑ i ∈ S, b i (S.piecewise y 0 i) = ∑ i ∈ S, b i (y i) :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [wasteReturn_eq h.treatment_zero h0, h1, h2]

/-- The game is **playable** if the treatment costs and the purification costs are lower
semicontinuous (Topkis, p. 257). -/
theorem claim_5_5_5_playable (hb : ∀ i, LowerSemicontinuousOn (b i) (Set.Icc 0 (w i)))
    (hc : ∀ i, LowerSemicontinuousOn (c i) (Set.Icc 0 (∑ k, w k))) :
    IsPlayable some (wasteReturn r b c w) (wasteSet w) := by
  refine ⟨isCompact_univ_pi fun _ => isCompact_Icc, fun S => ?_⟩
  have h1 : LowerSemicontinuousOn (fun x : ι → ℝ => ∑ i, b i (x i))
      (coalitionSet some (wasteSet w) S) := lowerSemicontinuousOn_sum fun i _ =>
    (hb i).comp (g := fun x : ι → ℝ => x i) (continuous_apply i).continuousOn
      fun x hx => hx.1 i trivial
  have h2 : LowerSemicontinuousOn (fun x : ι → ℝ => ∑ i ∈ S, c i (∑ k, w k - ∑ k, x k))
      (coalitionSet some (wasteSet w) S) := lowerSemicontinuousOn_sum fun i _ =>
    (hc i).comp (g := fun x : ι → ℝ => ∑ k, w k - ∑ k, x k)
      (continuous_const.sub (continuous_finsetSum _ fun k _ => continuous_apply k)).continuousOn
      fun x hx => untreated_mem hx.1
  have h3 := ((tool_usc_neg h1).add (tool_usc_neg h2)).add
    (upperSemicontinuousOn_const (z := ∑ i ∈ S, r i + ∑ i ∈ Sᶜ, b i 0))
  have h4 : (fun x => wasteReturn r b c w x S) = fun x => -∑ i, b i (x i) +
      -∑ i ∈ S, c i (∑ k, w k - ∑ k, x k) + (∑ i ∈ S, r i + ∑ i ∈ Sᶜ, b i 0) :=
    funext fun x => by simp only [wasteReturn]; ring
  rw [h4]
  exact h3

/-- **Complementarity** (Topkis, pp. 257-258): if each purification cost is increasing and concave
in the amount of untreated waste, the waste disposal game is an activity optimization game with
complementarity. -/
theorem claim_5_5_5_complementarity (h : IsWasteModel r b c w)
    (hm : ∀ i, MonotoneOn (c i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (c i)) :
    IsComplementaryActivityGame some (wasteReturn r b c w) (wasteSet w) := by
  refine ⟨claim_5_5_5_game h, tool_box_sublattice _, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, b i ((x ⊔ y) i) + ∑ i, b i ((x ⊓ y) i) = ∑ i, b i (x i) + ∑ i, b i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain (b i) (x i) (y i)
  have h2 := tool_sum_compl (fun i => b i 0) S S'
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := S') (f := r)
  have h4 : ∑ i, (x ⊔ y) i + ∑ i, (x ⊓ y) i = ∑ i, x i + ∑ i, y i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain id (x i) (y i)
  have mj := untreated_mem ((tool_box_sublattice _).supClosed hx.1 hy.1)
  have mm := untreated_mem ((tool_box_sublattice _).infClosed hx.1 hy.1)
  have mx := untreated_mem hx.1
  have my := untreated_mem hy.1
  have l1 : ∑ i, x i ≤ ∑ i, (x ⊔ y) i := Finset.sum_le_sum fun i _ => le_sup_left
  have l2 : ∑ i, y i ≤ ∑ i, (x ⊔ y) i := Finset.sum_le_sum fun i _ => le_sup_right
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, wasteReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  set W := ∑ k, w k
  set p := W - ∑ i, (x ⊔ y) i
  set q := W - ∑ i, (x ⊓ y) i
  set u := W - ∑ i, x i
  set v := W - ∑ i, y i
  have hpq : p + q = u + v := by simp only [p, q, u, v]; linarith
  have hpu : p ≤ u := by simp only [p, u]; linarith
  have hpv : p ≤ v := by simp only [p, v]; linarith
  have h5 : ∑ i ∈ S ∪ S', c i p + ∑ i ∈ S ∩ S', c i q ≤ ∑ i ∈ S, c i u + ∑ i ∈ S', c i v := by
    rw [← Finset.univ_inter (S ∪ S'), ← Finset.univ_inter (S ∩ S'), ← Finset.univ_inter S,
      ← Finset.univ_inter S', ← Finset.sum_ite_mem, ← Finset.sum_ite_mem, ← Finset.sum_ite_mem,
      ← Finset.sum_ite_mem, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 := hm i mj mx hpu
    have e2 := hm i mj my hpv
    have e3 := convexOn_increment (hc i).neg (p := p) (q := v) (d := u - p) mj
      (by rwa [show v + (u - p) = q by linarith]) hpv (sub_nonneg.2 hpu)
    rw [show p + (u - p) = u by ring, show v + (u - p) = q by linarith] at e3
    simp only [Pi.neg_apply] at e3
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp [hi, hi'] <;> linarith
  linarith

/-- **Consequences** (Topkis, p. 258): the game is convex, the values are attained, and the optimal
treatment levels of all firms increase with the coalition, as do the greatest and the least optimal
levels. -/
theorem claim_5_5_5_statics (h : IsWasteModel r b c w)
    (hm : ∀ i, MonotoneOn (c i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (c i))
    (hlb : ∀ i, LowerSemicontinuousOn (b i) (Set.Icc 0 (w i)))
    (hlc : ∀ i, LowerSemicontinuousOn (c i) (Set.Icc 0 (∑ k, w k))) :
    IsConvexGame (charFn some (wasteReturn r b c w) (wasteSet w)) ∧
      (∀ S, IsGreatest ((fun x => wasteReturn r b c w x S) '' coalitionSet some (wasteSet w) S)
        (charFn some (wasteReturn r b c w) (wasteSet w) S)) ∧
        IncreasingCorrOn (optimalLevels some (wasteReturn r b c w) (wasteSet w)) Set.univ ∧
          IncreasingExtremes (optimalLevels some (wasteReturn r b c w) (wasteSet w)) Set.univ :=
  claim_5_4_statics (claim_5_5_5_complementarity h hm hc) (claim_5_5_5_playable hlb hlc)

/-! ### Games with a parameter -/

variable {R : T → ι → ℝ} {B C : T → ι → ℝ → ℝ}

/-- **Complementary parameter** (Topkis, p. 258): the parameter is complementary if the net returns
increase with it, the treatment costs have decreasing differences in the parameter and the level and
fall with the parameter at level `0`, and the purification costs fall with the parameter and have
increasing differences in the parameter and the amount of waste. -/
theorem claim_5_5_5_parameter [Preorder T] (hR : ∀ i, Monotone fun t => R t i)
    (hB : ∀ i, DecreasingDiffOn (fun t u => B t i u) (Set.univ ×ˢ Set.Icc 0 (w i)))
    (hz : ∀ i, Antitone fun t => B t i 0)
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k))) :
    IsActivityParameter some (fun t => wasteReturn (R t) (B t) (C t) w) (wasteSet w) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have mx := untreated_mem hx.1
  have my := untreated_mem hy.1
  have hle : ∑ k, w k - ∑ k, y k ≤ ∑ k, w k - ∑ k, x k :=
    sub_le_sub_left (Finset.sum_le_sum fun i _ => hxy i) _
  have h1 : ∑ i ∈ S, (R t' i - R t i) ≤ ∑ i ∈ S', (R t' i - R t i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sub_nonneg.2 (hR i ht)
  have h2 : ∑ i, (B t' i (y i) - B t i (y i)) ≤ ∑ i, (B t' i (x i) - B t i (x i)) :=
    Finset.sum_le_sum fun i _ => by
      have := hB i ht (hxy i) ⟨trivial, hx.1 i trivial⟩ ⟨trivial, hx.1 i trivial⟩
        ⟨trivial, hy.1 i trivial⟩ ⟨trivial, hy.1 i trivial⟩
      simp only at this
      linarith
  have h3 : ∑ i ∈ S'ᶜ, (B t i 0 - B t' i 0) ≤ ∑ i ∈ Sᶜ, (B t i 0 - B t' i 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have h4 : ∑ i ∈ S, (C t i (∑ k, w k - ∑ k, y k) - C t' i (∑ k, w k - ∑ k, y k)) ≤
      ∑ i ∈ S', (C t i (∑ k, w k - ∑ k, y k) - C t' i (∑ k, w k - ∑ k, y k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sub_nonneg.2 (hC i _ my ht)
  have h5 : ∑ i ∈ S, (C t i (∑ k, w k - ∑ k, x k) - C t' i (∑ k, w k - ∑ k, x k)) ≤
      ∑ i ∈ S, (C t i (∑ k, w k - ∑ k, y k) - C t' i (∑ k, w k - ∑ k, y k)) :=
    Finset.sum_le_sum fun i _ => by
      have := hC' i ht hle ⟨trivial, my⟩ ⟨trivial, my⟩ ⟨trivial, mx⟩ ⟨trivial, mx⟩
      simp only at this
      linarith
  simp only [Finset.sum_sub_distrib] at h1 h2 h3 h4 h5
  simp only [wasteReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, p. 258): optimal treatment levels, the extreme
points of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_5_parameter_statics [Preorder T]
    (h : ∀ t, IsWasteModel (R t) (B t) (C t) w)
    (hm : ∀ t i, MonotoneOn (C t i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ t i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (C t i))
    (hR : ∀ i, Monotone fun t => R t i)
    (hB : ∀ i, DecreasingDiffOn (fun t u => B t i u) (Set.univ ×ˢ Set.Icc 0 (w i)))
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k)))
    (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn some (wasteReturn (R t) (B t) (C t) w) (wasteSet w)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels some (wasteReturn (R t) (B t) (C t) w)
      (wasteSet w) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  exact claim_5_4_parameter_statics (fun t => claim_5_5_5_complementarity (h t) (hm t) (hc t))
    (claim_5_5_5_parameter hR hB (fun i t t' _ => by
      simp only [(h t).treatment_zero, (h t').treatment_zero, le_refl]) hC hC')

/-- **Supermodular parameter** (Topkis, p. 258): if moreover the net returns are supermodular, and
the treatment and the purification costs submodular in the parameter, and the treatment costs at
level `0` are supermodular in it (the book assumes that they do not depend on it), then the
parameter is supermodular. -/
theorem claim_5_5_5_supermodular [Lattice T]
    (hR : ∀ i, SupermodularOn (fun t => R t i) Set.univ)
    (hB : ∀ i, ∀ u ∈ Set.Icc 0 (w i), SubmodularOn (fun t => B t i u) Set.univ)
    (hz : ∀ i, SupermodularOn (fun t => B t i 0) Set.univ)
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), SubmodularOn (fun t => C t i z) Set.univ) :
    IsSupermodularParameter some (fun t => wasteReturn (R t) (B t) (C t) w) (wasteSet w) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum S (fun i _ => hR i) (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun i _ =>
    hB i (x i) (hx.1 i trivial)) (Set.mem_univ t) (Set.mem_univ t')
  have h3 := supermodularOn_sum Sᶜ (fun i _ => hz i) (Set.mem_univ t) (Set.mem_univ t')
  have h4 := submodularOn_iff.1 (submodularOn_sum S fun i _ => hC i _ (untreated_mem hx.1))
    (Set.mem_univ t) (Set.mem_univ t')
  simp only [wasteReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 258). -/
theorem claim_5_5_5_supermodular_charFn [Lattice T]
    (h : ∀ t, IsWasteModel (R t) (B t) (C t) w)
    (hm : ∀ t i, MonotoneOn (C t i) (Set.Icc 0 (∑ k, w k)))
    (hc : ∀ t i, ConcaveOn ℝ (Set.Icc 0 (∑ k, w k)) (C t i))
    (hR : ∀ i, Monotone fun t => R t i)
    (hB : ∀ i, DecreasingDiffOn (fun t u => B t i u) (Set.univ ×ˢ Set.Icc 0 (w i)))
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k)))
    (hR' : ∀ i, SupermodularOn (fun t => R t i) Set.univ)
    (hB' : ∀ i, ∀ u ∈ Set.Icc 0 (w i), SubmodularOn (fun t => B t i u) Set.univ)
    (hC'' : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), SubmodularOn (fun t => C t i z) Set.univ)
    (S : Finset ι) :
    SupermodularOn (fun t => charFn some (wasteReturn (R t) (B t) (C t) w) (wasteSet w) S)
      Set.univ :=
  theorem_5_4_5 (fun t => claim_5_5_5_complementarity (h t) (hm t) (hc t))
    (claim_5_5_5_parameter hR hB (fun i t t' _ => by
      simp only [(h t).treatment_zero, (h t').treatment_zero, le_refl]) hC hC')
    (claim_5_5_5_supermodular hR' hB' (fun i t _ t' _ => by
      simp only [(h _).treatment_zero, le_refl]) hC'') S

omit [DecidableEq ι] in
/-- **How far the conditions on the purification costs reach.** The book assumes that `c i z` falls
with the parameter for each `z` and has increasing differences in the parameter and `z` (Topkis,
p. 258). If the cost of clean water, `z = 0`, does not depend on the parameter, then these two
conditions hold only if the cost does not depend on the parameter for any `z`. -/
theorem claim_5_5_5_parameter_constant [Preorder T] (hw : ∀ i, 0 ≤ w i)
    (hC : ∀ i, ∀ z ∈ Set.Icc 0 (∑ k, w k), Antitone fun t => C t i z)
    (hC' : ∀ i, IncreasingDiffOn (fun t z => C t i z) (Set.univ ×ˢ Set.Icc 0 (∑ k, w k)))
    (h0 : ∀ i t t', C t i 0 = C t' i 0) (i : ι) {z : ℝ} (hz : z ∈ Set.Icc 0 (∑ k, w k)) {t t' : T}
    (ht : t ≤ t') : C t' i z = C t i z := by
  have m0 : (0 : ℝ) ∈ Set.Icc 0 (∑ k, w k) := ⟨le_rfl, Finset.sum_nonneg fun k _ => hw k⟩
  have h1 := hC i z hz ht
  have h2 := hC' i ht hz.1 ⟨trivial, m0⟩ ⟨trivial, m0⟩ ⟨trivial, hz⟩ ⟨trivial, hz⟩
  simp only [h0 i t t'] at h1 h2
  linarith

/-! ### The linear model -/

/-- With linear costs the return is bounded, so the assumptions of the model hold. -/
theorem wasteLinear_model (r β γ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsWasteModel r (fun i u => β i * u) (fun i z => γ i * z) w where
  waste_nonneg := hw
  treatment_zero := fun _ => mul_zero _
  bddAbove := fun S => by
    refine (isCompact_univ_pi fun i : ι => isCompact_Icc).bddAbove_image ?_
    unfold wasteReturn
    fun_prop

/-- **The model of Shapley and Shubik** (Topkis, p. 257) has linear treatment costs `β i u` and
linear purification costs `γ i z` with `γ i ≥ 0`. It is a special case, hence a convex game with the
monotonicity properties of `claim_5_5_5_statics`; no inequality between the slopes is needed. -/
theorem claim_5_5_5_linear (r β : ι → ℝ) {γ : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hγ : ∀ i, 0 ≤ γ i) :
    IsConvexGame (charFn some (wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w)
      (wasteSet w)) ∧
      IncreasingExtremes (optimalLevels some
        (wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w) (wasteSet w)) Set.univ := by
  have h := claim_5_5_5_statics (wasteLinear_model r β γ hw)
    (fun i u _ v _ huv => mul_le_mul_of_nonneg_left huv (hγ i))
    (fun i => ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => le_of_eq (by
      simp only [smul_eq_mul]; ring)⟩)
    (fun i => (continuous_const.mul continuous_id).continuousOn.lowerSemicontinuousOn)
    fun i => (continuous_const.mul continuous_id).continuousOn.lowerSemicontinuousOn
  exact ⟨h.1, h.2.2.2⟩

/-- The characteristic function of the linear model: with `Γ` the sum of the purification slopes of
the members, a coalition treats all waste of the members with `β i < Γ` and no other waste. The
value is not additive in the coalition. -/
theorem claim_5_5_5_linear_values (r β γ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    charFn some (wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w) (wasteSet w) S =
      ∑ i ∈ S, r i - (∑ i ∈ S, γ i) * ∑ i, w i +
        ∑ i ∈ S, w i * max 0 (∑ k ∈ S, γ k - β i) := by
  have h2 : ∀ x ∈ coalitionSet some (wasteSet w) S,
      wasteReturn r (fun i u => β i * u) (fun i z => γ i * z) w x S =
        ∑ i ∈ S, r i - (∑ i ∈ S, γ i) * ∑ i, w i +
          ∑ i ∈ S, x i * (∑ k ∈ S, γ k - β i) := fun x hx => by
    rw [wasteReturn_eq (fun _ => mul_zero _) (coalitionSet_some_apply hx), ← Finset.sum_mul]
    have : ∑ i ∈ S, x i * (∑ k ∈ S, γ k - β i) =
        (∑ i ∈ S, x i) * ∑ k ∈ S, γ k - ∑ i ∈ S, β i * x i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  let z : ι → ℝ := fun i => if i ∈ S ∧ 0 < ∑ k ∈ S, γ k - β i then w i else 0
  have hz : z ∈ coalitionSet some (wasteSet w) S := by
    refine ⟨fun i _ => ?_, fun i k hk hi => ?_⟩
    · simp only [z]
      split_ifs
      · exact ⟨hw i, le_rfl⟩
      · exact ⟨le_rfl, hw i⟩
    · obtain rfl : i = k := Option.some.inj hk
      simp [z, hi]
  have h3 : ∑ i ∈ S, z i * (∑ k ∈ S, γ k - β i) =
      ∑ i ∈ S, w i * max 0 (∑ k ∈ S, γ k - β i) := Finset.sum_congr rfl fun i hi => by
    by_cases h : 0 < ∑ k ∈ S, γ k - β i
    · rw [max_eq_right h.le]
      simp only [z, hi, h, and_self, ↓reduceIte]
    · rw [max_eq_left (not_lt.1 h)]
      simp only [z, h, and_false, ↓reduceIte, zero_mul, mul_zero]
  rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2 z hz, h3]
  simp only
  rw [h2 z hz, h3, h2 y hy]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have h5 := hy.1 i trivial
  calc y i * (∑ k ∈ S, γ k - β i) ≤ y i * max 0 (∑ k ∈ S, γ k - β i) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) h5.1
    _ ≤ _ := mul_le_mul_of_nonneg_right h5.2 (le_max_left _ _)

/-- An instance with a parameter `t ≥ 0` in which each condition is used: net returns `t`, treatment
costs `(1 - t) u`, and purification costs `z + t (z - W)` with `W` the total waste. All games are
convex and the Shapley value increases with `t`. -/
theorem wasteInstance_statics (hw : ∀ i, 0 ≤ w i) :
    (∀ t : NNReal, IsConvexGame (charFn some (wasteReturn (fun _ : ι => (t : ℝ))
      (fun _ u => (1 - t) * u) (fun _ z => z + t * (z - ∑ k, w k)) w) (wasteSet w))) ∧
      Monotone fun t : NNReal => shapley (charFn some (wasteReturn (fun _ : ι => (t : ℝ))
        (fun _ u => (1 - t) * u) (fun _ z => z + t * (z - ∑ k, w k)) w) (wasteSet w)) := by
  have h : ∀ t : NNReal, IsWasteModel (fun _ : ι => (t : ℝ))
      (fun _ u => (1 - t) * u) (fun _ z => z + t * (z - ∑ k, w k)) w := fun t =>
    ⟨hw, fun _ => mul_zero _, fun S => by
      refine (isCompact_univ_pi fun i : ι => isCompact_Icc).bddAbove_image ?_
      unfold wasteReturn
      fun_prop⟩
  have hm : ∀ (t : NNReal) (_ : ι), MonotoneOn (fun z : ℝ => z + t * (z - ∑ k, w k))
      (Set.Icc 0 (∑ k, w k)) := fun t _ z _ z' _ hz =>
    add_le_add hz (mul_le_mul_of_nonneg_left (sub_le_sub_right hz _) t.2)
  have hc : ∀ (t : NNReal) (_ : ι), ConcaveOn ℝ (Set.Icc 0 (∑ k, w k))
      (fun z : ℝ => z + t * (z - ∑ k, w k)) := fun t _ =>
    ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]; linear_combination (-(t : ℝ) * ∑ k, w k) * hab)⟩
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_5_complementarity (h t) (hm t) (hc t)),
    (claim_5_5_5_parameter_statics h hm hc (fun i s t hst => hst) (fun i s t u v hst huv _ _ _ _ =>
      ?_) (fun i z hz s t hst => ?_) (fun i s t z z' hst hz _ _ _ _ => ?_) _ rfl).2.2.2⟩ <;>
    have hst' : (s : ℝ) ≤ t := hst
  · nlinarith
  · have := mul_le_mul_of_nonneg_right hst' (sub_nonneg.2 hz.2)
    simp only
    linarith
  · nlinarith

end Topkis.ActivityGames
