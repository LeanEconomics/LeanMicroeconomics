/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.ProcurementGame
import TopkisSupermodularFunctions.CostFunctions

/-!
# The general welfare game

Topkis, *Supermodularity and Complementarity*, Section 5.5.1 (pp. 249-250).

Consumers `i` consume a vector `z ∈ L₀` of public goods, the same for all members of a coalition,
and vectors `u i ∈ Λ i` of private goods, with utility `r i z (u i)`. The public goods cost `c z`
and the production of the vector `v` of private goods costs `b v`. The activities are
`κ₀ ⊕ ι × κ`: public goods, and private goods for each consumer.

* `welfareReturn`, `IsWelfareModel`: the model; `claim_5_5_1_game`, `claim_5_5_1_charFn`.
* `claim_5_5_1_playable`, `claim_5_5_1_complementarity`, `claim_5_5_1_statics`: with supermodular
  utilities, a submodular cost of public goods and cost complementarity for private goods the game
  is convex and optimal consumption increases with the coalition. The book states cost
  complementarity as concavity in each component together with submodularity;
  `claim_5_5_1_cost_condition` derives it from these.
* `claim_5_5_1_consumption_bounds`, `claim_5_5_1_marginal_cost`, `claim_5_5_1_scope`,
  `claim_5_5_1_returns_to_scale`, `claim_5_5_1_marginal_utility`: the remarks on p. 250.
* `claim_5_5_1_parameter`, `claim_5_5_1_parameter_statics`, `claim_5_5_1_supermodular`: games with
  a parameter.
* `welfareInstance_model` and the theorems after it: a concrete game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι κ₀ κ T : Type*}

/-- The owner of an activity in the general welfare game: no owner for a public good, and consumer
`i` for the private goods that `i` consumes. -/
def welfareOwner : κ₀ ⊕ ι × κ → Option ι
  | Sum.inl _ => none
  | Sum.inr p => some p.1

/-- The vector of public goods. -/
def publicGoods (x : κ₀ ⊕ ι × κ → ℝ) : κ₀ → ℝ := fun l => x (Sum.inl l)

/-- The vector of private goods of consumer `i`. -/
def privateGoods (x : κ₀ ⊕ ι × κ → ℝ) (i : ι) : κ → ℝ := fun l => x (Sum.inr (i, l))

/-- The set `L` of the feasible consumption vectors (Topkis, p. 249). -/
def welfareSet (L₀ : Set (κ₀ → ℝ)) (Λ : ι → Set (κ → ℝ)) : Set (κ₀ ⊕ ι × κ → ℝ) :=
  {x | publicGoods x ∈ L₀ ∧ ∀ i, privateGoods x i ∈ Λ i}

/-- The return `g(x, S)` in the general welfare game (Topkis, p. 249). -/
noncomputable def welfareReturn [Fintype ι] [DecidableEq ι] (r : ι → (κ₀ → ℝ) → (κ → ℝ) → ℝ)
    (c : (κ₀ → ℝ) → ℝ) (b : (κ → ℝ) → ℝ) (x : κ₀ ⊕ ι × κ → ℝ) (S : Finset ι) : ℝ :=
  ∑ i, r i (publicGoods x) (privateGoods x i) - ∑ i ∈ Sᶜ, r i 0 0 - c (publicGoods x) -
    b (∑ i, privateGoods x i)

variable [Fintype ι] [DecidableEq ι]

variable (r : ι → (κ₀ → ℝ) → (κ → ℝ) → ℝ) (c : (κ₀ → ℝ) → ℝ) (b : (κ → ℝ) → ℝ)
  (L₀ : Set (κ₀ → ℝ)) (Λ : ι → Set (κ → ℝ))

/-- The assumptions on the **general welfare game** (Topkis, p. 249). -/
structure IsWelfareModel : Prop where
  zero_mem_public : 0 ∈ L₀
  zero_mem : ∀ i, 0 ∈ Λ i
  nonneg_public : ∀ z ∈ L₀, 0 ≤ z
  nonneg : ∀ i, ∀ u ∈ Λ i, 0 ≤ u
  public_cost_nonneg : ∀ z ∈ L₀, 0 ≤ c z
  public_cost_zero : c 0 = 0
  private_cost_zero : b 0 = 0
  utility_zero : ∀ i, ∀ z ∈ L₀, r i z 0 = 0
  bddAbove : ∀ S, BddAbove ((fun x => welfareReturn r c b x S) '' welfareSet L₀ Λ)

variable {r c b L₀ Λ}

omit [Fintype ι] [DecidableEq ι] in
/-- The consumers outside the coalition consume no private goods. -/
theorem coalitionSet_welfare_apply {L : Set (κ₀ ⊕ ι × κ → ℝ)} {S : Finset ι}
    {x : κ₀ ⊕ ι × κ → ℝ} (hx : x ∈ coalitionSet welfareOwner L S) (i : ι) (hi : i ∉ S) :
    privateGoods x i = 0 :=
  funext fun l => hx.2 (Sum.inr (i, l)) i rfl hi

/-- The return of a coalition with levels in `X(S)` contains only its members. -/
theorem welfareReturn_eq {x : κ₀ ⊕ ι × κ → ℝ} {S : Finset ι}
    (hx : ∀ i, i ∉ S → privateGoods x i = 0) (h0 : ∀ i, r i 0 0 = 0)
    (hr : ∀ i, r i (publicGoods x) 0 = 0) : welfareReturn r c b x S =
      ∑ i ∈ S, r i (publicGoods x) (privateGoods x i) - c (publicGoods x) -
        b (∑ i ∈ S, privateGoods x i) := by
  have h1 : ∑ i, r i (publicGoods x) (privateGoods x i) =
      ∑ i ∈ S, r i (publicGoods x) (privateGoods x i) :=
    tool_sum_zero fun i hi => by rw [hx i hi, hr]
  have h2 : ∑ i, privateGoods x i = ∑ i ∈ S, privateGoods x i := tool_sum_zero hx
  have h3 : ∑ i ∈ Sᶜ, r i 0 0 = 0 := Finset.sum_eq_zero fun i _ => h0 i
  rw [welfareReturn, h1, h2, h3, sub_zero]

/-- **The general welfare game is an activity optimization game** (Topkis, p. 249). -/
theorem claim_5_5_1_game (h : IsWelfareModel r c b L₀ Λ) :
    IsActivityGame welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) where
  zero_mem := ⟨h.zero_mem_public, h.zero_mem⟩
  nonneg := fun x hx k => by
    cases k with
    | inl l => exact h.nonneg_public _ hx.1 l
    | inr p => exact h.nonneg p.1 _ (hx.2 p.1) p.2
  bddAbove := fun S => (h.bddAbove S).mono (Set.image_mono fun _ hx => hx.1)
  zero_return := by
    have h0 := fun i => h.utility_zero i 0 h.zero_mem_public
    rw [welfareReturn_eq (x := 0) (fun _ _ => rfl) h0 h0]
    have h1 : publicGoods (0 : κ₀ ⊕ ι × κ → ℝ) = 0 := rfl
    simp [h1, h.public_cost_zero, h.private_cost_zero]
  public_return := fun x hx => by
    rw [welfareReturn_eq (coalitionSet_welfare_apply hx)
      (fun i => h.utility_zero i 0 h.zero_mem_public) fun i => h.utility_zero i _ hx.1.1]
    simpa [h.private_cost_zero] using h.public_cost_nonneg _ hx.1.1

/-- The characteristic function in terms of the members of the coalition only (Topkis, p. 249). -/
theorem claim_5_5_1_charFn (h : IsWelfareModel r c b L₀ Λ) (S : Finset ι) :
    charFn welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) S =
      sSup ((fun p : (κ₀ → ℝ) × (ι → κ → ℝ) => ∑ i ∈ S, r i p.1 (p.2 i) - c p.1 -
        b (∑ i ∈ S, p.2 i)) '' {p | p.1 ∈ L₀ ∧ ∀ i ∈ S, p.2 i ∈ Λ i}) := by
  have h0 := fun i => h.utility_zero i 0 h.zero_mem_public
  refine tool_sSup_image_eq (fun x hx => ⟨(publicGoods x, privateGoods x),
    ⟨hx.1.1, fun i _ => hx.1.2 i⟩, (welfareReturn_eq (coalitionSet_welfare_apply hx) h0
      fun i => h.utility_zero i _ hx.1.1).symm⟩) ?_
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  simp only at hz hy
  let x : κ₀ ⊕ ι × κ → ℝ := Sum.elim z fun p => S.piecewise y 0 p.1 p.2
  have hx0 : publicGoods x = z := rfl
  have hx1 : ∀ i, privateGoods x i = S.piecewise y 0 i := fun _ => rfl
  have hi0 : ∀ i, i ∉ S → privateGoods x i = 0 := fun i hi => by simp [hx1, hi]
  have hi1 : ∀ i ∈ S, privateGoods x i = y i := fun i hi => by simp [hx1, hi]
  refine ⟨x, ⟨⟨hz, fun i => ?_⟩, fun k i hk hi => ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · rw [hi1 i hi]
      exact hy i hi
    · rw [hi0 i hi]
      exact h.zero_mem i
  · cases k with
    | inl l => exact absurd hk (by simp [welfareOwner])
    | inr p =>
      obtain rfl : p.1 = i := Option.some.inj hk
      exact congrFun (hi0 p.1 hi) p.2
  · rw [welfareReturn_eq hi0 h0 fun i => h.utility_zero i _ hz, hx0, Finset.sum_congr rfl hi1,
      Finset.sum_congr rfl fun i hi => by rw [hi1 i hi]]

omit [Fintype ι] [DecidableEq ι] in
/-- The set of the feasible consumption vectors is compact if the sets for the public goods and for
each consumer are compact. -/
theorem welfareSet_isCompact (h0 : IsCompact L₀) (hΛ : ∀ i, IsCompact (Λ i)) :
    IsCompact (welfareSet L₀ Λ) := by
  have h1 := (h0.prod (isCompact_univ_pi hΛ)).image
    (f := fun p : (κ₀ → ℝ) × (ι → κ → ℝ) =>
      (Sum.elim p.1 fun q => p.2 q.1 q.2 : κ₀ ⊕ ι × κ → ℝ)) (by
        refine continuous_pi fun k => ?_
        cases k with
        | inl l => exact (continuous_apply l).comp continuous_fst
        | inr q =>
          exact (continuous_apply q.2).comp ((continuous_apply q.1).comp continuous_snd))
  refine (congrArg IsCompact ?_).mp h1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1, fun i => hp.2 i trivial⟩
  · intro hx
    refine ⟨(publicGoods x, privateGoods x), ⟨hx.1, fun i _ => hx.2 i⟩, funext fun k => ?_⟩
    cases k <;> rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The vector of public goods depends continuously on the activity levels. -/
theorem publicGoods_continuous :
    Continuous (publicGoods : (κ₀ ⊕ ι × κ → ℝ) → κ₀ → ℝ) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype ι] [DecidableEq ι] in
/-- The private goods of a consumer depend continuously on the activity levels. -/
theorem privateGoods_continuous (i : ι) :
    Continuous fun x : κ₀ ⊕ ι × κ → ℝ => privateGoods x i :=
  continuous_pi fun _ => continuous_apply _

omit [DecidableEq ι] in
/-- The total production of private goods is nonnegative. -/
theorem privateGoods_sum_nonneg (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) {x : κ₀ ⊕ ι × κ → ℝ}
    (hx : x ∈ welfareSet L₀ Λ) : 0 ≤ ∑ i, privateGoods x i :=
  Finset.sum_nonneg fun i _ => h i _ (hx.2 i)

/-- The game is **playable** if `L₀` and the sets `Λ i` are compact, the costs are lower
semicontinuous, and the utilities are upper semicontinuous (Topkis, p. 249). -/
theorem claim_5_5_1_playable (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u) (h0 : IsCompact L₀)
    (hΛ : ∀ i, IsCompact (Λ i)) (hc : LowerSemicontinuousOn c L₀)
    (hb : LowerSemicontinuousOn b {v | 0 ≤ v}) (hr : ∀ i, UpperSemicontinuousOn
      (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i)) :
    IsPlayable welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) := by
  refine ⟨welfareSet_isCompact h0 hΛ, fun S => ?_⟩
  have h1 : UpperSemicontinuousOn (fun x : κ₀ ⊕ ι × κ → ℝ =>
      ∑ i, r i (publicGoods x) (privateGoods x i))
      (coalitionSet welfareOwner (welfareSet L₀ Λ) S) := upperSemicontinuousOn_sum fun i _ =>
    (hr i).comp (g := fun x : κ₀ ⊕ ι × κ → ℝ => (publicGoods x, privateGoods x i))
      (publicGoods_continuous.prodMk (privateGoods_continuous i)).continuousOn
      fun x hx => ⟨hx.1.1, hx.1.2 i⟩
  have h2 : LowerSemicontinuousOn (fun x : κ₀ ⊕ ι × κ → ℝ => c (publicGoods x))
      (coalitionSet welfareOwner (welfareSet L₀ Λ) S) :=
    hc.comp publicGoods_continuous.continuousOn fun x hx => hx.1.1
  have h3 : LowerSemicontinuousOn (fun x : κ₀ ⊕ ι × κ → ℝ => b (∑ i, privateGoods x i))
      (coalitionSet welfareOwner (welfareSet L₀ Λ) S) :=
    hb.comp (g := fun x : κ₀ ⊕ ι × κ → ℝ => ∑ i, privateGoods x i)
      (continuous_finsetSum _ fun i _ => privateGoods_continuous i).continuousOn
      fun x hx => privateGoods_sum_nonneg h hx.1
  have h4 := ((h1.add (upperSemicontinuousOn_const (z := -∑ i ∈ Sᶜ, r i 0 0))).add
    (tool_usc_neg h2)).add (tool_usc_neg h3)
  have h5 : (fun x => welfareReturn r c b x S) = fun x =>
      ∑ i, r i (publicGoods x) (privateGoods x i) + -∑ i ∈ Sᶜ, r i 0 0 +
        -c (publicGoods x) + -b (∑ i, privateGoods x i) :=
    funext fun x => by simp only [welfareReturn]; ring
  rw [h5]
  exact h4

omit [Fintype ι] [DecidableEq ι] in
/-- The condition on the cost of private goods in the form of the book (Topkis, p. 250):
submodularity and concavity in each component imply cost complementarity. -/
theorem claim_5_5_1_cost_condition [Finite κ] [DecidableEq κ] (h1 : SubmodularOn b {v | 0 ≤ v})
    (h2 : ∀ v : κ → ℝ, 0 ≤ v → ∀ l,
      ConcaveOn ℝ (Set.Ici 0) fun s => b (Function.update v l s)) : CostComplementarity b :=
  claim_2_6_costComplementarity_of_concave h1 h2

omit [DecidableEq ι] in
/-- With cost complementarity the cost of the total production of private goods is submodular in the
consumption vectors of all consumers. -/
theorem cost_of_sum_submodular (hb : CostComplementarity b) {u v : ι → κ → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    b (∑ i, (u ⊔ v) i) + b (∑ i, (u ⊓ v) i) ≤ b (∑ i, u i) + b (∑ i, v i) := by
  have h1 := hb (∑ i, (u ⊓ v) i) (∑ i, (u i - (u ⊓ v) i)) (∑ i, (v i - (u ⊓ v) i))
    (Finset.sum_nonneg fun i _ => le_inf (hu i) (hv i))
    (Finset.sum_nonneg fun i _ => sub_nonneg.2 inf_le_left)
    (Finset.sum_nonneg fun i _ => sub_nonneg.2 inf_le_right)
  have h2 : ∑ i, (u ⊔ v) i + ∑ i, (u ⊓ v) i = ∑ i, u i + ∑ i, v i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.sup_apply, Pi.inf_apply, add_comm]
      exact inf_add_sup _ _
  simp only [Finset.sum_sub_distrib] at h1
  rw [add_sub_cancel, add_sub_cancel, show ∑ i, u i + (∑ i, v i - ∑ i, (u ⊓ v) i) =
    ∑ i, (u ⊔ v) i by rw [← add_sub_assoc, ← h2, add_sub_cancel_right]] at h1
  linarith

/-- **Complementarity** (Topkis, p. 250): if `L₀` and the sets `Λ i` are sublattices, the cost of
the public goods is submodular, the cost of the private goods has cost complementarity, and the
utilities are supermodular, then the general welfare game is an activity optimization game with
complementarity. -/
theorem claim_5_5_1_complementarity (h : IsWelfareModel r c b L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : SubmodularOn c L₀) (hb : CostComplementarity b)
    (hr : ∀ i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i)) :
    IsComplementaryActivityGame welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) := by
  refine ⟨claim_5_5_1_game h, ⟨fun x hx y hy => ⟨h0.supClosed hx.1 hy.1,
    fun i => (hΛ i).supClosed (hx.2 i) (hy.2 i)⟩, fun x hx y hy => ⟨h0.infClosed hx.1 hy.1,
      fun i => (hΛ i).infClosed (hx.2 i) (hy.2 i)⟩⟩, ?_⟩
  rintro ⟨x, S⟩ hx ⟨y, S'⟩ hy
  have h1 : ∑ i, r i (publicGoods x) (privateGoods x i) +
      ∑ i, r i (publicGoods y) (privateGoods y i) ≤
        ∑ i, r i (publicGoods (x ⊔ y)) (privateGoods (x ⊔ y) i) +
          ∑ i, r i (publicGoods (x ⊓ y)) (privateGoods (x ⊓ y) i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hr i (x := (publicGoods x, privateGoods x i))
      ⟨hx.1.1, hx.1.2 i⟩ (y := (publicGoods y, privateGoods y i)) ⟨hy.1.1, hy.1.2 i⟩
  have h2 := tool_sum_compl (fun i => r i 0 0) S S'
  have h3 : c (publicGoods (x ⊔ y)) + c (publicGoods (x ⊓ y)) ≤
      c (publicGoods x) + c (publicGoods y) := submodularOn_iff.1 hc hx.1.1 hy.1.1
  have h4 : b (∑ i, privateGoods (x ⊔ y) i) + b (∑ i, privateGoods (x ⊓ y) i) ≤
      b (∑ i, privateGoods x i) + b (∑ i, privateGoods y i) :=
    cost_of_sum_submodular hb (fun i => h.nonneg i _ (hx.1.2 i)) fun i => h.nonneg i _ (hy.1.2 i)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, welfareReturn, Finset.sup_eq_union,
    Finset.inf_eq_inter]
  linarith

/-- **Consequences** (Topkis, p. 250): the game is convex, the values are attained, and the optimal
levels of public and private goods increase with the coalition, as do the greatest and the least
optimal levels. -/
theorem claim_5_5_1_statics (h : IsWelfareModel r c b L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : SubmodularOn c L₀) (hb : CostComplementarity b)
    (hr : ∀ i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i))
    (k0 : IsCompact L₀) (kΛ : ∀ i, IsCompact (Λ i)) (lc : LowerSemicontinuousOn c L₀)
    (lb : LowerSemicontinuousOn b {v | 0 ≤ v}) (ur : ∀ i, UpperSemicontinuousOn
      (fun p : (κ₀ → ℝ) × (κ → ℝ) => r i p.1 p.2) (L₀ ×ˢ Λ i)) :
    IsConvexGame (charFn welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ)) ∧
      (∀ S, IsGreatest ((fun x => welfareReturn r c b x S) ''
        coalitionSet welfareOwner (welfareSet L₀ Λ) S)
          (charFn welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ) S)) ∧
        IncreasingCorrOn (optimalLevels welfareOwner (welfareReturn r c b) (welfareSet L₀ Λ))
          Set.univ ∧
          IncreasingExtremes (optimalLevels welfareOwner (welfareReturn r c b)
            (welfareSet L₀ Λ)) Set.univ :=
  claim_5_4_statics (claim_5_5_1_complementarity h h0 hΛ hc hb hr)
    (claim_5_5_1_playable h.nonneg k0 kΛ lc lb ur)

/-! ### Remarks on p. 250 -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Restrictions on consumption** (Topkis, p. 250): bounds on the difference between the
consumption of one good and a nonnegative multiple of the consumption of another good define a
sublattice. -/
theorem claim_5_5_1_consumption_bounds (j k : κ) {a : ℝ} (ha : 0 ≤ a) (d d' : ℝ) :
    IsSublattice {v : κ → ℝ | d ≤ v j - a * v k ∧ v j - a * v k ≤ d'} := by
  refine ⟨fun u hu v hv => ?_, fun u hu v hv => ?_⟩ <;>
    simp only [Set.mem_ofPred_eq, Pi.sup_apply, Pi.inf_apply] at hu hv ⊢ <;>
    rcases le_total (u j) (v j) with h | h <;> rcases le_total (u k) (v k) with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
    have := mul_le_mul_of_nonneg_left h' ha <;> constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Marginal cost** (Topkis, p. 250): the cost of an additional production `e` of private goods
decreases with the existing levels of production. -/
theorem claim_5_5_1_marginal_cost (hb : CostComplementarity b) {e : κ → ℝ} (he : 0 ≤ e) :
    AntitoneOn (fun v => b (v + e) - b v) {v | 0 ≤ v} := by
  intro v hv v' _ hvv
  have h1 := hb v e (v' - v) hv he (sub_nonneg.2 hvv)
  rw [add_sub_cancel, show v + e + (v' - v) = v' + e by abel] at h1
  exact h1

omit [Fintype ι] [DecidableEq ι] in
/-- **Economies of scope** for public and private goods (Topkis, p. 250), if the cost of public
goods is submodular for all nonnegative vectors. -/
theorem claim_5_5_1_scope (hc : SubmodularOn c {z | 0 ≤ z}) (c0 : c 0 = 0)
    (hb : CostComplementarity b) (b0 : b 0 = 0) : EconomiesOfScope c ∧ EconomiesOfScope b :=
  ⟨claim_2_6_weakCostComplementarity_economiesOfScope
      (claim_2_6_weakCostComplementarity_iff_submodular.2 hc) c0.ge,
    claim_2_6_weakCostComplementarity_economiesOfScope hb.weak b0.ge⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Increasing returns to scale** in the production of private goods (Topkis, p. 250): if all
quantities are multiplied by `s ≤ 1`, the cost falls by less, `s b(v) ≤ b(s v)`; so the cost per
unit falls as the scale grows. -/
theorem claim_5_5_1_returns_to_scale [Finite κ] [DecidableEq κ]
    (h1 : SubmodularOn b {v | 0 ≤ v}) (h2 : ∀ v : κ → ℝ, 0 ≤ v → ∀ l,
      ConcaveOn ℝ (Set.Ici 0) fun s => b (Function.update v l s)) (b0 : b 0 = 0)
    {v : κ → ℝ} (hv : 0 ≤ v) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s * b v ≤ b (s • v) := by
  cases nonempty_fintype κ
  have hb := claim_5_5_1_cost_condition h1 h2
  have key : ∀ A : Finset κ, s * b (A.piecewise v 0) ≤ b (s • A.piecewise v 0) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [b0]
    | insert l A hl ih =>
      set p : κ → ℝ := A.piecewise v 0 with hp
      have hpl : p l = 0 := by simp [hp, hl]
      have hp0 : 0 ≤ p := fun k => by
        by_cases hk : k ∈ A
        · simpa [hp, hk] using hv k
        · simp [hp, hk]
      have hq : (insert l A).piecewise v 0 = p + Pi.single l (v l) := by
        funext k
        by_cases hk : k = l
        · subst hk
          simp [hpl]
        · simp [hp, hk, Finset.piecewise]
      have hu : ∀ e : ℝ, Function.update p l e = p + Pi.single l e := fun e => by
        funext k
        by_cases hk : k = l
        · subst hk
          simp [hpl]
        · simp [hk]
      have h3 := (h2 p hp0 l).2 (x := v l) (hv l) (y := 0) (Set.mem_Ici.2 le_rfl) hs0
        (sub_nonneg.2 hs1) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, hu, Pi.single_zero] at h3
      have h4 := hb (s • p) (Pi.single l (s * v l)) ((1 - s) • p) (smul_nonneg hs0 hp0)
        (Pi.single_nonneg.2 (mul_nonneg hs0 (hv l))) (smul_nonneg (sub_nonneg.2 hs1) hp0)
      have h5 : s • p + (1 - s) • p = p := by rw [← add_smul]; simp
      rw [add_right_comm, h5] at h4
      have h6 : s • (p + Pi.single l (v l)) = s • p + Pi.single l (s * v l) := by
        rw [smul_add, ← Pi.single_smul, smul_eq_mul]
      rw [hq, h6]
      linarith
  simpa using key Finset.univ

omit [Fintype ι] [DecidableEq ι] in
/-- **Complementary goods** (Topkis, p. 250): if the utility of a consumer is supermodular, then the
marginal utility of each good increases with the consumption of each of the other goods, public or
private. -/
theorem claim_5_5_1_marginal_utility [DecidableEq κ₀] [DecidableEq κ]
    {ρ : (κ₀ → ℝ) → (κ → ℝ) → ℝ} {D : Set (κ → ℝ)}
    (h : SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => ρ p.1 p.2) (L₀ ×ˢ D)) :
    IncreasingDiffOn ρ (L₀ ×ˢ D) ∧ (∀ z ∈ L₀, IncreasingDiffPiOn (ρ z) D) ∧
      ∀ u ∈ D, IncreasingDiffPiOn (fun z => ρ z u) L₀ := by
  refine ⟨theorem_2_6_1_prod h, fun z hz => theorem_2_6_1 fun u hu v hv => ?_,
    fun u hu => theorem_2_6_1 fun z hz z' hz' => ?_⟩
  · simpa using h (x := (z, u)) ⟨hz, hu⟩ (y := (z, v)) ⟨hz, hv⟩
  · simpa using h (x := (z, u)) ⟨hz, hu⟩ (y := (z', u)) ⟨hz', hu⟩

/-! ### Games with a parameter -/

variable {R : T → ι → (κ₀ → ℝ) → (κ → ℝ) → ℝ} {C : T → (κ₀ → ℝ) → ℝ} {B : T → (κ → ℝ) → ℝ}

/-- **Complementary parameter** (Topkis, p. 250): the parameter is complementary if the costs have
decreasing differences in the quantities and the parameter, and the utilities have increasing
differences in the consumption and the parameter and increase with the parameter at zero
consumption. -/
theorem claim_5_5_1_parameter [Preorder T] (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u)
    (hC : DecreasingDiffOn (fun z t => C t z) (L₀ ×ˢ Set.univ))
    (hB : DecreasingDiffOn (fun v t => B t v) ({v | 0 ≤ v} ×ˢ Set.univ))
    (hR : ∀ i, IncreasingDiffOn (fun (p : (κ₀ → ℝ) × (κ → ℝ)) t => R t i p.1 p.2)
      ((L₀ ×ˢ Λ i) ×ˢ Set.univ)) (hz : ∀ i, Monotone fun t => R t i 0 0) :
    IsActivityParameter welfareOwner (fun t => welfareReturn (R t) (C t) (B t))
      (welfareSet L₀ Λ) := by
  rw [activityParameter_iff]
  intro S S' x y t t' hS hxy ht hx hy
  have h0 : publicGoods x ≤ publicGoods y := fun l => hxy _
  have hi : ∀ i, privateGoods x i ≤ privateGoods y i := fun i l => hxy _
  have h1 : ∑ i, (R t' i (publicGoods x) (privateGoods x i) -
      R t i (publicGoods x) (privateGoods x i)) ≤
        ∑ i, (R t' i (publicGoods y) (privateGoods y i) -
          R t i (publicGoods y) (privateGoods y i)) :=
    Finset.sum_le_sum fun i _ => hR i (x := (publicGoods x, privateGoods x i))
      (y := (publicGoods y, privateGoods y i)) ⟨h0, hi i⟩ ht ⟨⟨hx.1.1, hx.1.2 i⟩, trivial⟩
      ⟨⟨hy.1.1, hy.1.2 i⟩, trivial⟩ ⟨⟨hx.1.1, hx.1.2 i⟩, trivial⟩ ⟨⟨hy.1.1, hy.1.2 i⟩, trivial⟩
  have h2 : ∑ i ∈ S'ᶜ, (R t' i 0 0 - R t i 0 0) ≤ ∑ i ∈ Sᶜ, (R t' i 0 0 - R t i 0 0) :=
    tool_sum_compl_anti (fun i => sub_nonneg.2 (hz i ht)) hS
  have h3 := hC h0 ht ⟨hx.1.1, trivial⟩ ⟨hy.1.1, trivial⟩ ⟨hx.1.1, trivial⟩ ⟨hy.1.1, trivial⟩
  have mx := privateGoods_sum_nonneg h hx.1
  have my := privateGoods_sum_nonneg h hy.1
  have h4 := hB (Finset.sum_le_sum fun i _ => hi i) ht ⟨mx, trivial⟩ ⟨my, trivial⟩ ⟨mx, trivial⟩
    ⟨my, trivial⟩
  simp only [Finset.sum_sub_distrib] at h1 h2 h3 h4
  simp only [welfareReturn]
  linarith

/-- **Consequences for the parameter** (Topkis, p. 250): the optimal levels of public and private
goods, the extreme points of the core and the Shapley value increase with the parameter. The
condition on the utilities at zero consumption follows from the model, where they are `0`. -/
theorem claim_5_5_1_parameter_statics [Preorder T]
    (h : ∀ t, IsWelfareModel (R t) (C t) (B t) L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : ∀ t, SubmodularOn (C t) L₀)
    (hb : ∀ t, CostComplementarity (B t))
    (hr : ∀ t i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => R t i p.1 p.2) (L₀ ×ˢ Λ i))
    (hC : DecreasingDiffOn (fun z t => C t z) (L₀ ×ˢ Set.univ))
    (hB : DecreasingDiffOn (fun v t => B t v) ({v | 0 ≤ v} ×ˢ Set.univ))
    (hR : ∀ i, IncreasingDiffOn (fun (p : (κ₀ → ℝ) × (κ → ℝ)) t => R t i p.1 p.2)
      ((L₀ ×ˢ Λ i) ×ˢ Set.univ)) (f : T → Finset ι → ℝ)
    (hf : f = fun t => charFn welfareOwner (welfareReturn (R t) (C t) (B t)) (welfareSet L₀ Λ)) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels welfareOwner
      (welfareReturn (R t) (C t) (B t)) (welfareSet L₀ Λ) S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (f t) π) ∧
        (∀ t, (core (f t)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (f t) π) ∧
            Monotone fun t => shapley (f t) := by
  subst hf
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨fun S t => hT.elim t, fun π t => hT.elim t, fun t => hT.elim t, fun t => hT.elim t⟩
  · exact claim_5_4_parameter_statics
      (fun t => claim_5_5_1_complementarity (h t) h0 hΛ (hc t) (hb t) (hr t))
      (claim_5_5_1_parameter (h t₀).nonneg hC hB hR fun i t t' _ => by
        simp only [(h _).utility_zero i 0 (h t₀).zero_mem_public, le_refl])

/-- **Supermodular parameter** (Topkis, p. 250): if moreover the costs are submodular and the
utilities supermodular in the parameter, and the utilities at zero consumption are submodular in it
(the book assumes that they do not depend on it), then the parameter is supermodular. -/
theorem claim_5_5_1_supermodular [Lattice T] (h : ∀ i, ∀ u ∈ Λ i, 0 ≤ u)
    (hC : ∀ z ∈ L₀, SubmodularOn (fun t => C t z) Set.univ)
    (hB : ∀ v, 0 ≤ v → SubmodularOn (fun t => B t v) Set.univ)
    (hR : ∀ i, ∀ z ∈ L₀, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i z u) Set.univ)
    (hz : ∀ i, SubmodularOn (fun t => R t i 0 0) Set.univ) :
    IsSupermodularParameter welfareOwner (fun t => welfareReturn (R t) (C t) (B t))
      (welfareSet L₀ Λ) := by
  intro S x hx t _ t' _
  have h1 := supermodularOn_sum Finset.univ (fun i _ => hR i _ hx.1.1 _ (hx.1.2 i))
    (Set.mem_univ t) (Set.mem_univ t')
  have h2 := submodularOn_iff.1 (submodularOn_sum Sᶜ fun i _ => hz i)
    (Set.mem_univ t) (Set.mem_univ t')
  have h3 := submodularOn_iff.1 (hC _ hx.1.1) (Set.mem_univ t) (Set.mem_univ t')
  have h4 := submodularOn_iff.1 (hB _ (privateGoods_sum_nonneg h hx.1))
    (Set.mem_univ t) (Set.mem_univ t')
  simp only [welfareReturn]
  linarith

/-- **The characteristic function is supermodular in the parameter** (Topkis, p. 250). -/
theorem claim_5_5_1_supermodular_charFn [Lattice T]
    (h : ∀ t, IsWelfareModel (R t) (C t) (B t) L₀ Λ) (h0 : IsSublattice L₀)
    (hΛ : ∀ i, IsSublattice (Λ i)) (hc : ∀ t, SubmodularOn (C t) L₀)
    (hb : ∀ t, CostComplementarity (B t))
    (hr : ∀ t i, SupermodularOn (fun p : (κ₀ → ℝ) × (κ → ℝ) => R t i p.1 p.2) (L₀ ×ˢ Λ i))
    (hC : DecreasingDiffOn (fun z t => C t z) (L₀ ×ˢ Set.univ))
    (hB : DecreasingDiffOn (fun v t => B t v) ({v | 0 ≤ v} ×ˢ Set.univ))
    (hR : ∀ i, IncreasingDiffOn (fun (p : (κ₀ → ℝ) × (κ → ℝ)) t => R t i p.1 p.2)
      ((L₀ ×ˢ Λ i) ×ˢ Set.univ))
    (hC' : ∀ z ∈ L₀, SubmodularOn (fun t => C t z) Set.univ)
    (hB' : ∀ v, 0 ≤ v → SubmodularOn (fun t => B t v) Set.univ)
    (hR' : ∀ i, ∀ z ∈ L₀, ∀ u ∈ Λ i, SupermodularOn (fun t => R t i z u) Set.univ)
    (S : Finset ι) :
    SupermodularOn (fun t => charFn welfareOwner (welfareReturn (R t) (C t) (B t))
      (welfareSet L₀ Λ) S) Set.univ := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact fun t => hT.elim t
  · have hu : ∀ i t, R t i 0 0 = 0 := fun i t => (h t).utility_zero i 0 (h t).zero_mem_public
    exact theorem_5_4_5
      (fun t => claim_5_5_1_complementarity (h t) h0 hΛ (hc t) (hb t) (hr t))
      (claim_5_5_1_parameter (h t₀).nonneg hC hB hR fun i t t' _ => by simp only [hu, le_refl])
      (claim_5_5_1_supermodular (h t₀).nonneg hC' hB' hR' fun i =>
        submodularOn_iff.2 fun t _ t' _ => by simp only [hu, le_refl]) S

/-! ### An instance -/

/-- An instance of the model with a parameter: one public good and one private good with levels in
`[0, 1]` and unit costs `1`, and utility `(t + 2) z u` for `t ≥ 0`. -/
theorem welfareInstance_model (t : NNReal) :
    IsWelfareModel (ι := ι) (κ₀ := Unit) (κ := Unit) (fun _ z u => ((t : ℝ) + 2) * (z () * u ()))
      (fun z => z ()) (fun v => v ()) (Set.univ.pi fun _ => Set.Icc 0 1)
        fun _ => Set.univ.pi fun _ => Set.Icc 0 1 where
  zero_mem_public := fun _ _ => ⟨le_rfl, zero_le_one⟩
  zero_mem := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  nonneg_public := fun _ hz l => (hz l trivial).1
  nonneg := fun _ _ hu l => (hu l trivial).1
  public_cost_nonneg := fun _ hz => (hz () trivial).1
  public_cost_zero := rfl
  private_cost_zero := rfl
  utility_zero := fun _ _ _ => by simp
  bddAbove := fun S => by
    refine (welfareSet_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun _ => isCompact_univ_pi fun _ => isCompact_Icc).bddAbove_image ?_
    unfold welfareReturn publicGoods privateGoods
    simp only [Finset.sum_apply]
    fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- The utilities of the instance are supermodular. -/
theorem welfareInstance_supermodular (t : NNReal) (D : Set ((Unit → ℝ) × (Unit → ℝ))) :
    SupermodularOn (fun p : (Unit → ℝ) × (Unit → ℝ) => ((t : ℝ) + 2) * (p.1 () * p.2 ())) D := by
  rintro ⟨z, u⟩ - ⟨z', u'⟩ -
  have h2 : (0 : ℝ) ≤ (t : ℝ) + 2 := by positivity
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply]
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h2
  rcases le_total (z ()) (z' ()) with h | h <;> rcases le_total (u ()) (u' ()) with h' | h' <;>
    simp only [h, h', sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
    nlinarith

/-- The instance satisfies the conditions of Section 5.5.1: the games are convex and the Shapley
value increases with the parameter. -/
theorem welfareInstance_statics :
    (∀ t : NNReal, IsConvexGame (charFn welfareOwner (welfareReturn (ι := ι) (κ₀ := Unit)
      (κ := Unit) (fun _ z u => ((t : ℝ) + 2) * (z () * u ())) (fun z => z ()) fun v => v ())
        (welfareSet (Set.univ.pi fun _ => Set.Icc 0 1)
          fun _ => Set.univ.pi fun _ => Set.Icc 0 1))) ∧
      Monotone fun t : NNReal => shapley (charFn welfareOwner (welfareReturn (ι := ι)
        (κ₀ := Unit) (κ := Unit) (fun _ z u => ((t : ℝ) + 2) * (z () * u ())) (fun z => z ())
          fun v => v ()) (welfareSet (Set.univ.pi fun _ => Set.Icc 0 1)
            fun _ => Set.univ.pi fun _ => Set.Icc 0 1)) := by
  have hb : CostComplementarity fun v : Unit → ℝ => v () := fun x y z _ _ _ => by
    simp only [Pi.add_apply]
    linarith
  have hc : SubmodularOn (fun z : Unit → ℝ => z ()) (Set.univ.pi fun _ => Set.Icc 0 1) :=
    submodularOn_iff.2 fun z _ z' _ => (tool_chain id (z ()) (z' ())).le
  refine ⟨fun t => theorem_5_4_1 (claim_5_5_1_complementarity (welfareInstance_model t)
    (tool_box_sublattice _) (fun _ => tool_box_sublattice _) hc hb
      fun _ => welfareInstance_supermodular t _),
    (claim_5_5_1_parameter_statics welfareInstance_model
      (tool_box_sublattice _) (fun _ => tool_box_sublattice _) (fun _ => hc) (fun _ => hb)
      (fun t _ => welfareInstance_supermodular t _) (fun z z' s t _ _ _ _ _ _ => by simp)
      (fun z z' s t _ _ _ _ _ _ => by simp) (fun i p q s t hpq hst hp hq _ _ => ?_)
      _ rfl).2.2.2⟩
  have h1 : (s : ℝ) ≤ t := hst
  have h2 : p.1 () * p.2 () ≤ q.1 () * q.2 () :=
    mul_le_mul (hpq.1 ()) (hpq.2 ()) (hp.1.2 () trivial).1 (hq.1.1 () trivial).1
  nlinarith

/-- In the instance with `t = 0` a nonempty coalition earns the number of its members minus `1`: the
public good pays only if at least two consumers share its cost. -/
theorem welfareInstance_values {S : Finset ι} (hS : S.Nonempty) :
    charFn welfareOwner (welfareReturn (ι := ι) (κ₀ := Unit) (κ := Unit)
      (fun _ z u => (((0 : NNReal) : ℝ) + 2) * (z () * u ())) (fun z => z ()) fun v => v ())
        (welfareSet (Set.univ.pi fun _ => Set.Icc 0 1)
          fun _ => Set.univ.pi fun _ => Set.Icc 0 1) S = (S.card : ℝ) - 1 := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have h2 : ∀ x ∈ coalitionSet welfareOwner (welfareSet (Set.univ.pi fun _ : Unit =>
      Set.Icc (0 : ℝ) 1) fun _ : ι => Set.univ.pi fun _ : Unit => Set.Icc (0 : ℝ) 1) S,
      welfareReturn (ι := ι) (κ₀ := Unit) (κ := Unit)
        (fun _ z u => (((0 : NNReal) : ℝ) + 2) * (z () * u ())) (fun z => z ()) (fun v => v ()) x S
          = 2 * (x (Sum.inl ()) * ∑ i ∈ S, x (Sum.inr (i, ()))) - x (Sum.inl ()) -
            ∑ i ∈ S, x (Sum.inr (i, ())) := fun x hx => by
    rw [welfareReturn_eq (r := fun _ z u => (((0 : NNReal) : ℝ) + 2) * (z () * u ()))
      (coalitionSet_welfare_apply hx) (fun i => by simp) fun i => by simp]
    simp only [NNReal.coe_zero, zero_add, ← Finset.mul_sum, publicGoods, privateGoods,
      Finset.sum_apply]
  let z : Unit ⊕ ι × Unit → ℝ := Sum.elim (fun _ => 1) fun p => if p.1 ∈ S then 1 else 0
  have hz : z ∈ coalitionSet welfareOwner (welfareSet (Set.univ.pi fun _ : Unit =>
      Set.Icc (0 : ℝ) 1) fun _ : ι => Set.univ.pi fun _ : Unit => Set.Icc (0 : ℝ) 1) S := by
    refine ⟨⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun i _ _ => ?_⟩, fun k i hk hi => ?_⟩
    · by_cases hi : i ∈ S <;> simp [z, hi, privateGoods]
    · cases k with
      | inl l => exact absurd hk (by simp [welfareOwner])
      | inr p =>
        obtain rfl : p.1 = i := Option.some.inj hk
        simp [z, hi]
  have h3 : 2 * (z (Sum.inl ()) * ∑ i ∈ S, z (Sum.inr (i, ()))) - z (Sum.inl ()) -
      ∑ i ∈ S, z (Sum.inr (i, ())) = S.card - 1 := by
    simp [z]
    ring
  rw [charFn_eq_of_optimal (x := z) ⟨hz, fun y hy => ?_⟩, h2 z hz, h3]
  simp only
  rw [h2 z hz, h3, h2 y hy]
  have h4 : ∑ i ∈ S, y (Sum.inr (i, ())) ≤ S.card := by
    simpa using Finset.sum_le_card_nsmul S (fun i => y (Sum.inr (i, ()))) 1
      fun i _ => (hy.1.2 i () trivial).2
  have h5 : 0 ≤ ∑ i ∈ S, y (Sum.inr (i, ())) :=
    Finset.sum_nonneg fun i _ => (hy.1.2 i () trivial).1
  have h6 : 0 ≤ y (Sum.inl ()) := (hy.1.1 () trivial).1
  have h7 : y (Sum.inl ()) ≤ 1 := (hy.1.1 () trivial).2
  nlinarith [mul_nonneg (sub_nonneg.2 h7) h5, mul_nonneg h6 (sub_nonneg.2 h4)]

end Topkis.ActivityGames
