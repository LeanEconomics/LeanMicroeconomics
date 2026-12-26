/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.ProcurementGame

/-!
# The investment and production game

Topkis, *Supermodularity and Complementarity*, Section 5.5.3 (pp. 252-253).

A coalition invests `x none ∈ Λ₀` in shared production facilities, and firm `i` produces
`x (some i) ∈ Λ i` with return `r i (x (some i))` and production cost `c i (x (some i)) (x none)`.
The activities are `Option ι`: the investment is a public activity and the owner of the activity
`some i` is firm `i`, so the owner function is the identity.

* `investmentReturn`, `IsInvestmentModel`: the model; `claim_5_5_3_game`, `claim_5_5_3_charFn`.
* `claim_5_5_3_playable`, `claim_5_5_3_complementarity`, `claim_5_5_3_statics`: with submodular
  production costs the game is convex, and investment and production increase with the coalition.
* `claim_5_5_3_parameter`, `claim_5_5_3_parameter_statics`, `claim_5_5_3_supermodular`: games with
  a parameter.
* `investmentInstance_model` and the theorems after it: a concrete game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι T : Type*}

/-- The set `L` of the feasible investment and production levels (Topkis, p. 252). -/
def investmentSet (Λ₀ : Set ℝ) (Λ : ι → Set ℝ) : Set (Option ι → ℝ) :=
  Set.univ.pi fun k => k.elim Λ₀ Λ

/-- The return `g(x, S)` in the investment and production game (Topkis, p. 252). -/
noncomputable def investmentReturn [Fintype ι] [DecidableEq ι] (r : ι → ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (x : Option ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, r i (x (some i)) - ∑ i ∈ Sᶜ, r i 0 - ∑ i, c i (x (some i)) (x none) - x none

variable (r : ι → ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (Λ₀ : Set ℝ) (Λ : ι → Set ℝ)

/-- The assumptions on the **investment and production game** (Topkis, p. 252). -/
structure IsInvestmentModel [Fintype ι] [DecidableEq ι] : Prop where
  zero_mem_investment : 0 ∈ Λ₀
  zero_mem : ∀ i, 0 ∈ Λ i
  nonneg_investment : ∀ z ∈ Λ₀, 0 ≤ z
  nonneg : ∀ i, ∀ u ∈ Λ i, 0 ≤ u
  cost_nonneg : ∀ i, ∀ u ∈ Λ i, ∀ z ∈ Λ₀, 0 ≤ c i u z
  cost_zero : ∀ i, ∀ z ∈ Λ₀, c i 0 z = 0
  bddAbove : ∀ S, BddAbove ((fun x => investmentReturn r c x S) '' investmentSet Λ₀ Λ)

variable {r c Λ₀ Λ}

/-- The production levels of the firms outside the coalition are zero. -/
theorem coalitionSet_id_apply {L : Set (Option ι → ℝ)} {S : Finset ι} {x : Option ι → ℝ}
    (hx : x ∈ coalitionSet id L S) (i : ι) (hi : i ∉ S) : x (some i) = 0 :=
  hx.2 (some i) i rfl hi

/-- The feasible investment. -/
theorem investmentSet_none {x : Option ι → ℝ} (hx : x ∈ investmentSet Λ₀ Λ) : x none ∈ Λ₀ :=
  hx none trivial

/-- The feasible production levels. -/
theorem investmentSet_some {x : Option ι → ℝ} (hx : x ∈ investmentSet Λ₀ Λ) (i : ι) :
    x (some i) ∈ Λ i :=
  hx (some i) trivial

variable [Fintype ι] [DecidableEq ι]

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem investmentReturn_eq {x : Option ι → ℝ} {S : Finset ι}
    (hx : ∀ i, i ∉ S → x (some i) = 0) (hc : ∀ i, c i 0 (x none) = 0) :
    investmentReturn r c x S =
      ∑ i ∈ S, r i (x (some i)) - ∑ i ∈ S, c i (x (some i)) (x none) - x none := by
  have h1 : ∑ i, r i (x (some i)) - ∑ i ∈ Sᶜ, r i 0 = ∑ i ∈ S, r i (x (some i)) :=
    tool_sum_cancel fun i hi => by rw [hx i hi]
  have h2 : ∑ i, c i (x (some i)) (x none) = ∑ i ∈ S, c i (x (some i)) (x none) :=
    tool_sum_zero fun i hi => by rw [hx i hi, hc]
  rw [investmentReturn, h1, h2]

/-- **The investment and production game is an activity optimization game** (Topkis, p. 253). -/
theorem claim_5_5_3_game (h : IsInvestmentModel r c Λ₀ Λ) :
    IsActivityGame id (investmentReturn r c) (investmentSet Λ₀ Λ) where
  zero_mem := fun k _ => by
    cases k with
    | none => exact h.zero_mem_investment
    | some i => exact h.zero_mem i
  nonneg := fun x hx k => by
    cases k with
    | none => exact h.nonneg_investment _ (investmentSet_none hx)
    | some i => exact h.nonneg i _ (investmentSet_some hx i)
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    rw [investmentReturn_eq (x := 0) (fun _ _ => rfl)
      fun i => h.cost_zero i _ h.zero_mem_investment]
    simp
  public_return := fun x hx => by
    rw [investmentReturn_eq (coalitionSet_id_apply hx)
      fun i => h.cost_zero i _ (investmentSet_none hx.1)]
    simpa using h.nonneg_investment _ (investmentSet_none hx.1)

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 252). -/
theorem claim_5_5_3_charFn (h : IsInvestmentModel r c Λ₀ Λ) (S : Finset ι) :
    charFn id (investmentReturn r c) (investmentSet Λ₀ Λ) S =
      sSup ((fun p : ℝ × (ι → ℝ) => ∑ i ∈ S, r i (p.2 i) - ∑ i ∈ S, c i (p.2 i) p.1 - p.1) ''
        {p | p.1 ∈ Λ₀ ∧ ∀ i ∈ S, p.2 i ∈ Λ i}) := by
  refine tool_sSup_image_eq (fun x hx => ⟨(x none, fun i => x (some i)),
    ⟨investmentSet_none hx.1, fun i _ => investmentSet_some hx.1 i⟩,
    (investmentReturn_eq (coalitionSet_id_apply hx)
      fun i => h.cost_zero i _ (investmentSet_none hx.1)).symm⟩) ?_
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  simp only at hz hy
  have h0 : ∀ i, i ∉ S → S.piecewise y 0 i = 0 := fun i hi => by simp [hi]
  refine ⟨fun k => k.elim z (S.piecewise y 0), ⟨fun k _ => ?_, fun k i hk hi => ?_⟩, ?_⟩
  · cases k with
    | none => exact hz
    | some i =>
      by_cases hi : i ∈ S
      · simpa [hi] using hy i hi
      · simpa [hi] using h.zero_mem i
  · obtain rfl : k = some i := hk
    exact h0 i hi
  · rw [investmentReturn_eq h0 fun i => h.cost_zero i _ hz]
    simp only [Option.elim]
    congr 2
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]
    · exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- The game is **playable** if the sets `Λ₀` and `Λ i` are compact, the returns are upper
semicontinuous and the production costs are lower semicontinuous (Topkis, p. 253). -/
theorem claim_5_5_3_playable (hΛ₀ : IsCompact Λ₀) (hΛ : ∀ i, IsCompact (Λ i))
    (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hc : ∀ i, LowerSemicontinuousOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) :
    IsPlayable id (investmentReturn r c) (investmentSet Λ₀ Λ) := by
  refine ⟨isCompact_univ_pi fun k => ?_, fun S => ?_⟩
  · cases k with
    | none => exact hΛ₀
    | some i => exact hΛ i
  have h1 : UpperSemicontinuousOn (fun x : Option ι → ℝ => ∑ i, r i (x (some i)))
      (coalitionSet id (investmentSet Λ₀ Λ) S) := upperSemicontinuousOn_sum fun i _ =>
    (hr i).comp (g := fun x : Option ι → ℝ => x (some i)) (continuous_apply _).continuousOn
      fun x hx => investmentSet_some hx.1 i
  have h2 : LowerSemicontinuousOn (fun x : Option ι → ℝ => ∑ i, c i (x (some i)) (x none))
      (coalitionSet id (investmentSet Λ₀ Λ) S) := lowerSemicontinuousOn_sum fun i _ =>
    (hc i).comp (g := fun x : Option ι → ℝ => (x (some i), x none))
      ((continuous_apply _).prodMk (continuous_apply _)).continuousOn
      fun x hx => ⟨investmentSet_some hx.1 i, investmentSet_none hx.1⟩
  have h3 : UpperSemicontinuousOn (fun x : Option ι → ℝ => -x none)
      (coalitionSet id (investmentSet Λ₀ Λ) S) :=
    (continuous_apply _).neg.continuousOn.upperSemicontinuousOn
  have h4 := ((h1.add (upperSemicontinuousOn_const (z := -∑ i ∈ Sᶜ, r i 0))).add
    (tool_usc_neg h2)).add h3
  have h5 : (fun x => investmentReturn r c x S) = fun x => ∑ i, r i (x (some i)) +
      -∑ i ∈ Sᶜ, r i 0 + -∑ i, c i (x (some i)) (x none) + -x none :=
    funext fun x => by simp only [investmentReturn]; ring
  rw [h5]
  exact h4

/-- **Complementarity** (Topkis, p. 253): with production costs that are submodular in the
production level and the investment, the game is an activity optimization game with
complementarity. -/
theorem claim_5_5_3_complementarity (h : IsInvestmentModel r c Λ₀ Λ)
    (hc : ∀ i, SubmodularOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) :
    IsComplementaryActivityGame id (investmentReturn r c) (investmentSet Λ₀ Λ) := by
  refine ⟨claim_5_5_3_game h, tool_box_sublattice _, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, r i ((x ⊔ y) (some i)) + ∑ i, r i ((x ⊓ y) (some i)) =
      ∑ i, r i (x (some i)) + ∑ i, r i (y (some i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tool_chain (r i) (x (some i)) (y (some i))
  have h2 := tool_sum_compl (fun i => r i 0) S S'
  have h3 : ∑ i, c i ((x ⊔ y) (some i)) ((x ⊔ y) none) +
      ∑ i, c i ((x ⊓ y) (some i)) ((x ⊓ y) none) ≤
        ∑ i, c i (x (some i)) (x none) + ∑ i, c i (y (some i)) (y none) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => submodularOn_iff.1 (hc i)
      (x := (x (some i), x none)) ⟨investmentSet_some hx.1 i, investmentSet_none hx.1⟩
      (y := (y (some i), y none)) ⟨investmentSet_some hy.1 i, investmentSet_none hy.1⟩
  have h4 := tool_chain id (x none) (y none)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, investmentReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  simp only [id, ← Pi.sup_apply, ← Pi.inf_apply] at h4
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Marginal production cost** (Topkis, p. 253): with submodular production costs the cost of an
increase of the production level decreases with the investment in shared facilities. -/
theorem claim_5_5_3_marginal_cost
    (hc : ∀ i, SubmodularOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) (i : ι) {u v : ℝ}
    (hu : u ∈ Λ i) (hv : v ∈ Λ i) (huv : u ≤ v) :
    AntitoneOn (fun z => c i v z - c i u z) Λ₀ := by
  intro z hz z' hz' hzz
  have h1 := theorem_2_6_1_prod (f := fun u z => -c i u z) (hc i) huv hzz ⟨hu, hz⟩ ⟨hv, hz⟩
    ⟨hu, hz'⟩ ⟨hv, hz'⟩
  simp only at h1 ⊢
  linarith

/-- **Consequences** (Topkis, p. 253): the game is convex, the values are attained, and optimal
investment and production levels increase with the coalition, as do the greatest and the least
optimal levels. -/
theorem claim_5_5_3_statics (h : IsInvestmentModel r c Λ₀ Λ)
    (hc : ∀ i, SubmodularOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) (hΛ₀ : IsCompact Λ₀)
    (hΛ : ∀ i, IsCompact (Λ i)) (hr : ∀ i, UpperSemicontinuousOn (r i) (Λ i))
    (hl : ∀ i, LowerSemicontinuousOn (fun p : ℝ × ℝ => c i p.1 p.2) (Λ i ×ˢ Λ₀)) :
    IsConvexGame (charFn id (investmentReturn r c) (investmentSet Λ₀ Λ)) ∧
      (∀ S, IsGreatest ((fun x => investmentReturn r c x S) ''
        coalitionSet id (investmentSet Λ₀ Λ) S)
          (charFn id (investmentReturn r c) (investmentSet Λ₀ Λ) S)) ∧
        IncreasingCorrOn (optimalLevels id (investmentReturn r c) (investmentSet Λ₀ Λ)) Set.univ ∧
          IncreasingExtremes (optimalLevels id (investmentReturn r c) (investmentSet Λ₀ Λ))
            Set.univ :=
  claim_5_4_statics (claim_5_5_3_complementarity h hc) (claim_5_5_3_playable hΛ₀ hΛ hr hl)

/-! ### Games with a parameter -/

variable {R : T → ι → ℝ → ℝ} {C : T → ι → ℝ → ℝ → ℝ}

/-- **Complementary parameter** (Topkis, p. 253): the parameter is complementary if the returns have
increasing differences in the production level and the parameter, the production costs have
decreasing differences in the levels and the parameter, and the returns at level `0` increase with
the parameter. -/
theorem claim_5_5_3_parameter [Preorder T]
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ i, DecreasingDiffOn (fun (p : ℝ × ℝ) t => C t i p.1 p.2) ((Λ i ×ˢ Λ₀) ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) :
    IsActivityParameter id (fun t => investmentReturn (R t) (C t)) (investmentSet Λ₀ Λ) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have mx := fun i => investmentSet_some hx.1 i
  have my := fun i => investmentSet_some hy.1 i
  have nx := investmentSet_none hx.1
  have ny := investmentSet_none hy.1
  have h1 : ∑ i, (R t' i (x (some i)) - R t i (x (some i))) ≤
      ∑ i, (R t' i (y (some i)) - R t i (y (some i))) :=
    Finset.sum_le_sum fun i _ => hR i (hxy _) ht ⟨mx i, trivial⟩ ⟨my i, trivial⟩ ⟨mx i, trivial⟩
      ⟨my i, trivial⟩
  have h2 : ∑ i ∈ S'ᶜ, (R t' i 0 - R t i 0) ≤ ∑ i ∈ Sᶜ, (R t' i 0 - R t i 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have h3 : ∑ i, (-C t' i (x (some i)) (x none) - -C t i (x (some i)) (x none)) ≤
      ∑ i, (-C t' i (y (some i)) (y none) - -C t i (y (some i)) (y none)) :=
    Finset.sum_le_sum fun i _ => hC i (x := (x (some i), x none)) (y := (y (some i), y none))
      ⟨hxy _, hxy _⟩ ht ⟨⟨mx i, nx⟩, trivial⟩ ⟨⟨my i, ny⟩, trivial⟩ ⟨⟨mx i, nx⟩, trivial⟩
      ⟨⟨my i, ny⟩, trivial⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1 h2 h3
  simp only [investmentReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, p. 253): optimal investment and production levels,
the extreme points of the core and the Shapley value increase with the parameter. -/
theorem claim_5_5_3_parameter_statics [Preorder T]
    (h : ∀ t, IsInvestmentModel (R t) (C t) Λ₀ Λ)
    (hc : ∀ t i, SubmodularOn (fun p : ℝ × ℝ => C t i p.1 p.2) (Λ i ×ˢ Λ₀))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ i, DecreasingDiffOn (fun (p : ℝ × ℝ) t => C t i p.1 p.2) ((Λ i ×ˢ Λ₀) ×ˢ Set.univ))
    (hz : ∀ i, Monotone fun t => R t i 0) (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn id (investmentReturn (R t) (C t)) (investmentSet Λ₀ Λ)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels id (investmentReturn (R t) (C t))
      (investmentSet Λ₀ Λ) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  exact claim_5_4_parameter_statics (fun t => claim_5_5_3_complementarity (h t) (hc t))
    (claim_5_5_3_parameter hR hC hz)

/-- **Supermodular parameter** (Topkis, p. 253): if moreover the returns are supermodular and the
production costs submodular in the parameter, and the returns at level `0` are submodular in it (the
book assumes that they do not depend on it), then the parameter is supermodular. -/
theorem claim_5_5_3_supermodular [Lattice T]
    (hR : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC : ∀ i, ∀ u ∈ Λ i, ∀ z ∈ Λ₀, SubmodularOn (fun t => C t i u z) Set.univ)
    (hz : ∀ i, SubmodularOn (fun t => R t i 0) Set.univ) :
    IsSupermodularParameter id (fun t => investmentReturn (R t) (C t))
      (investmentSet Λ₀ Λ) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum Finset.univ
    (fun i _ => hR i (x (some i)) (investmentSet_some hx.1 i)) (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Sᶜ fun i _ => hz i)
    (Set.mem_univ t) (Set.mem_univ t')
  have h3 := submodularOn_iff.1 (submodularOn_sum Finset.univ fun i _ =>
    hC i (x (some i)) (investmentSet_some hx.1 i) (x none) (investmentSet_none hx.1))
      (Set.mem_univ t) (Set.mem_univ t')
  simp only [investmentReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 253). -/
theorem claim_5_5_3_supermodular_charFn [Lattice T]
    (h : ∀ t, IsInvestmentModel (R t) (C t) Λ₀ Λ)
    (hc : ∀ t i, SubmodularOn (fun p : ℝ × ℝ => C t i p.1 p.2) (Λ i ×ˢ Λ₀))
    (hR : ∀ i, IncreasingDiffOn (fun u t => R t i u) (Λ i ×ˢ Set.univ))
    (hC : ∀ i, DecreasingDiffOn (fun (p : ℝ × ℝ) t => C t i p.1 p.2) ((Λ i ×ˢ Λ₀) ×ˢ Set.univ))
    (hR' : ∀ i, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i u) Set.univ)
    (hC' : ∀ i, ∀ u ∈ Λ i, ∀ z ∈ Λ₀, SubmodularOn (fun t => C t i u z) Set.univ)
    (hz : ∀ i t t', R t i 0 = R t' i 0) (S : Finset ι) :
    SupermodularOn (fun t => charFn id (investmentReturn (R t) (C t)) (investmentSet Λ₀ Λ) S)
      Set.univ := by
  refine theorem_5_4_5 (fun t => claim_5_5_3_complementarity (h t) (hc t))
    (claim_5_5_3_parameter hR hC fun i t t' _ => (hz i t t').le)
      (claim_5_5_3_supermodular hR' hC' fun i => submodularOn_iff.2 fun t _ t' _ => ?_) S
  simp only [hz i _ t, le_refl]

/-! ### An instance -/

/-- An instance of the model with a parameter: investment and production levels in `[0, 1]`, returns
`(t + 1) u` for `t ≥ 0`, and production costs `u (1 - z)`, which the investment `z` reduces. -/
theorem investmentInstance_model (t : NNReal) :
    IsInvestmentModel (ι := ι) (fun _ u => ((t : ℝ) + 1) * u) (fun _ u z => u * (1 - z))
      (Set.Icc 0 1) fun _ => Set.Icc 0 1 where
  zero_mem_investment := ⟨le_rfl, zero_le_one⟩
  zero_mem := fun _ => ⟨le_rfl, zero_le_one⟩
  nonneg_investment := fun _ hz => hz.1
  nonneg := fun _ _ hu => hu.1
  cost_nonneg := fun _ _ hu _ hz => mul_nonneg hu.1 (sub_nonneg.2 hz.2)
  cost_zero := fun _ _ _ => zero_mul _
  bddAbove := fun S => by
    refine (isCompact_univ_pi fun k : Option ι => ?_).bddAbove_image ?_
    · cases k <;> exact isCompact_Icc
    · unfold investmentReturn
      fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- The production costs of the instance are submodular. -/
theorem investmentInstance_submodular :
    SubmodularOn (fun p : ℝ × ℝ => p.1 * (1 - p.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  rw [submodularOn_iff]
  rintro ⟨u, z⟩ - ⟨u', z'⟩ -
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total u u' with h | h <;> rcases le_total z z' with h' | h' <;>
    simp only [h, h', sup_eq_left.2, sup_eq_right.2, inf_eq_left.2, inf_eq_right.2] <;> nlinarith

/-- The instance satisfies the conditions of Section 5.5.3: the games are convex and the Shapley
value increases with the parameter. -/
theorem investmentInstance_statics :
    (∀ t : NNReal, IsConvexGame (charFn id (investmentReturn (ι := ι)
      (fun _ u => ((t : ℝ) + 1) * u) fun _ u z => u * (1 - z))
        (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1))) ∧
      Monotone fun t : NNReal => shapley (charFn id (investmentReturn (ι := ι)
        (fun _ u => ((t : ℝ) + 1) * u) fun _ u z => u * (1 - z))
          (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1)) := by
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_3_complementarity (investmentInstance_model t)
    fun _ => investmentInstance_submodular), (claim_5_5_3_parameter_statics
      investmentInstance_model (fun _ _ => investmentInstance_submodular)
      (fun i u v s t huv hst _ _ _ _ => ?_) (fun j u v s t _ _ _ _ _ _ => by simp)
      (fun i s t _ => by simp) _ rfl).2.2.2⟩
  have : (s : ℝ) ≤ t := hst
  nlinarith

/-- In the instance with `t = 0` a nonempty coalition earns the number of its members minus `1`: the
investment pays only if at least two firms share it. -/
theorem investmentInstance_values {S : Finset ι} (hS : S.Nonempty) :
    charFn id (investmentReturn (ι := ι) (fun _ u => (((0 : NNReal) : ℝ) + 1) * u)
      fun _ u z => u * (1 - z)) (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1) S =
        (S.card : ℝ) - 1 := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h2 : ∀ x ∈ coalitionSet id (investmentSet (Set.Icc (0 : ℝ) 1) fun _ : ι => Set.Icc 0 1) S,
      investmentReturn (ι := ι) (fun _ u => (((0 : NNReal) : ℝ) + 1) * u)
        (fun _ u z => u * (1 - z)) x S = x none * (∑ i ∈ S, x (some i) - 1) := fun x hx => by
    rw [investmentReturn_eq (c := fun _ u z => u * (1 - z)) (coalitionSet_id_apply hx)
      fun i => zero_mul _]
    simp only [NNReal.coe_zero, zero_add, one_mul, ← Finset.sum_mul]
    ring
  let z : Option ι → ℝ := fun k => k.elim 1 fun i => if i ∈ S then 1 else 0
  have hz : z ∈ coalitionSet id (investmentSet (Set.Icc 0 1) fun _ => Set.Icc 0 1) S := by
    refine ⟨fun k _ => ?_, fun k i hk hi => ?_⟩
    · cases k with
      | none => exact ⟨zero_le_one, le_rfl⟩
      | some i => by_cases hi : i ∈ S <;> simp [z, hi]
    · obtain rfl : k = some i := hk
      simp [z, hi]
  have h3 : z none * (∑ i ∈ S, z (some i) - 1) = S.card - 1 := by
    simp [z]
  rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2 z hz, h3]
  simp only
  rw [h2 z hz, h3, h2 y hy]
  have h4 : ∑ i ∈ S, y (some i) ≤ S.card := by
    simpa using Finset.sum_le_card_nsmul S (fun i => y (some i)) 1
      fun i _ => (investmentSet_some hy.1 i).2
  have h5 := investmentSet_none hy.1
  nlinarith [h5.1, h5.2]

end Topkis.ActivityGames
