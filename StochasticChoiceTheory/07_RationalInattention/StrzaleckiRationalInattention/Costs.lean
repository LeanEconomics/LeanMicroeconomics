/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.Laws

/-!
# Costs of information and the problem of the agent

Strzalecki, *Stochastic Choice Theory*, Sections 6.1 and 6.2 (pp. 83-88): the cost form and the
constraint form of the problem of an agent who chooses information, the value of information,
cost functions `c : Δ(Δ(S)) → [0, ∞]`, Definition 6.3, the maximization problem (6.3) and passive
learning as a special case.

* `netValue V x = V - x` is a payoff minus a cost that may be infinite, so values are extended real
  numbers. `IsOptimalLaw c v A hA p μ` says that `μ` solves (6.3): it has the mean `p` and no law
  with this mean gives more.
* The two properties that the book assumes throughout, that more information is more costly and
  that no information is free, are `BlackwellMonotone` and `Normalized`. That they are without loss
  of generality is `claim_6_2_monotone_wlog` and `claim_6_2_normalized_wlog`.
* Prior independence is stated for experiments with finitely many messages.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

/-! ### A value minus a cost -/

/-- The payoff `V` minus the cost `x`, which may be infinite. -/
noncomputable def netValue (V : ℝ) (x : ℝ≥0∞) : EReal := (V : EReal) - (x : EReal)

theorem netValue_top (V : ℝ) : netValue V ⊤ = ⊥ := by simp [netValue]

theorem netValue_of_ne_top (V : ℝ) {x : ℝ≥0∞} (h : x ≠ ⊤) :
    netValue V x = ((V - x.toReal : ℝ) : EReal) := by
  rw [netValue, EReal.coe_sub, EReal.coe_ennreal_toReal h]

theorem netValue_zero (V : ℝ) : netValue V 0 = (V : EReal) := by simp [netValue]

theorem netValue_eq_bot_iff {V : ℝ} {x : ℝ≥0∞} : netValue V x = ⊥ ↔ x = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, netValue_top]⟩
  by_contra hx
  rw [netValue_of_ne_top V hx] at h
  exact EReal.coe_ne_bot _ h

theorem netValue_le_coe_iff {V t : ℝ} {x : ℝ≥0∞} :
    netValue V x ≤ (t : EReal) ↔ ENNReal.ofReal (V - t) ≤ x := by
  by_cases hx : x = ⊤
  · simp [hx, netValue_top]
  · rw [netValue_of_ne_top V hx, EReal.coe_le_coe_iff, ENNReal.ofReal_le_iff_le_toReal hx]
    exact sub_le_comm

theorem netValue_anti {V : ℝ} {x y : ℝ≥0∞} (h : x ≤ y) : netValue V y ≤ netValue V x :=
  EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem netValue_mono {V W : ℝ} {x : ℝ≥0∞} (h : V ≤ W) : netValue V x ≤ netValue W x :=
  EReal.sub_le_sub (EReal.coe_le_coe_iff.2 h) le_rfl

/-- Comparison of net values with finite costs. -/
theorem netValue_le_netValue_iff {V W : ℝ} {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    netValue V x ≤ netValue W y ↔ V - x.toReal ≤ W - y.toReal := by
  rw [netValue_of_ne_top V hx, netValue_of_ne_top W hy, EReal.coe_le_coe_iff]

/-! ### Costs and constraints (Section 6.1) -/

variable {I : Type*}

open Classical in
/-- The cost that expresses the constraint that information must be in `E` (Strzalecki, p. 85):
zero on `E` and infinite otherwise. -/
noncomputable def constraintCost (E : Set I) (i : I) : ℝ≥0∞ := if i ∈ E then 0 else ⊤

/-- **The constraint form is a special case of the cost form** (Strzalecki, p. 85): for every
decision problem `V` and every nonempty set `E` the maximizers of `V(i) - c(i)`, with the cost of
the constraint `E`, are the maximizers of `V` on `E`. -/
theorem claim_6_1_constraint_form (V : I → ℝ) {E : Set I} (hE : E.Nonempty) (i : I) :
    (∀ j, netValue (V j) (constraintCost E j) ≤ netValue (V i) (constraintCost E i)) ↔
      i ∈ E ∧ ∀ j ∈ E, V j ≤ V i := by
  have h1 : ∀ j ∈ E, netValue (V j) (constraintCost E j) = (V j : EReal) := fun j hj => by
    rw [constraintCost, ite_eq_left hj, netValue_zero]
  have h2 : ∀ j ∉ E, netValue (V j) (constraintCost E j) = ⊥ := fun j hj => by
    rw [constraintCost, ite_eq_right hj, netValue_top]
  constructor
  · intro h
    have hi : i ∈ E := by
      by_contra hi
      obtain ⟨j, hj⟩ := hE
      have h3 := h j
      rw [h1 j hj, h2 i hi, le_bot_iff] at h3
      exact EReal.coe_ne_bot _ h3
    refine ⟨hi, fun j hj => ?_⟩
    have h3 := h j
    rwa [h1 j hj, h1 i hi, EReal.coe_le_coe_iff] at h3
  · rintro ⟨hi, h⟩ j
    by_cases hj : j ∈ E
    · rw [h1 j hj, h1 i hi, EReal.coe_le_coe_iff]
      exact h j hj
    · rw [h2 j hj]
      exact bot_le

/-- For a fixed decision problem the cost form is a constraint form as well (Strzalecki, p. 85): the
maximizers of `V(i) - c(i)` are the maximizers of `V` on the set of information that is not more
costly than the maximizer. -/
theorem claim_6_1_cost_as_constraint {V : I → ℝ} {c : I → ℝ≥0∞} {i : I} (hi : c i ≠ ⊤)
    (h : ∀ j, netValue (V j) (c j) ≤ netValue (V i) (c i)) :
    i ∈ {j | c j ≤ c i} ∧ ∀ j ∈ {j | c j ≤ c i}, V j ≤ V i := by
  refine ⟨by simp, fun j hj => ?_⟩
  have h1 := h j
  rw [netValue_le_netValue_iff (ne_top_of_le_ne_top hi hj) hi] at h1
  have h2 := ENNReal.toReal_mono hi hj
  linarith

/-- **Scaling up the payoffs does not change behavior in the constraint form** (Strzalecki,
p. 85). -/
theorem claim_6_1_scale_invariance (V : I → ℝ) (E : Set I) {a : ℝ} (ha : 0 < a) (b : ℝ) (i : I) :
    (i ∈ E ∧ ∀ j ∈ E, a * V j + b ≤ a * V i + b) ↔ i ∈ E ∧ ∀ j ∈ E, V j ≤ V i :=
  and_congr_right fun _ => forall₂_congr fun j _ => by
    rw [add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Payoff monotonicity in the cost form** (Strzalecki, p. 85): if the stakes are raised from `a`
to `b`, then the agent gets (weakly) better information, and so makes (weakly) better choices. -/
theorem claim_6_1_payoff_monotone {V : I → ℝ} {c : I → ℝ≥0∞} {a b : ℝ} (hab : a < b) {i j : I}
    (hfin : ∃ k, c k ≠ ⊤) (hi : ∀ k, netValue (a * V k) (c k) ≤ netValue (a * V i) (c i))
    (hj : ∀ k, netValue (b * V k) (c k) ≤ netValue (b * V j) (c j)) : V i ≤ V j := by
  obtain ⟨k, hk⟩ := hfin
  have hci : c i ≠ ⊤ := fun h => by
    have h1 := hi k
    rw [h, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h1
    exact hk h1
  have hcj : c j ≠ ⊤ := fun h => by
    have h1 := hj k
    rw [h, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h1
    exact hk h1
  have h1 := (netValue_le_netValue_iff hcj hci).1 (hi j)
  have h2 := (netValue_le_netValue_iff hci hcj).1 (hj i)
  have h3 : 0 ≤ (b - a) * (V j - V i) := by linarith
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (sub_pos.2 hab))

/-- **The cost form is more general** (Strzalecki, p. 85): with a cost, scaling up the payoffs can
change behavior, which is not possible in the constraint form. Here `true` is worth one more than
`false` and costs two. -/
theorem claim_6_1_scale_matters : ∃ (V : Bool → ℝ) (c : Bool → ℝ≥0∞),
    (∀ i, (∀ j, netValue (1 * V j) (c j) ≤ netValue (1 * V i) (c i)) ↔ i = false) ∧
      ∀ i, (∀ j, netValue (3 * V j) (c j) ≤ netValue (3 * V i) (c i)) ↔ i = true := by
  have h1 : ∀ i : Bool, (if i then 2 else 0 : ℝ≥0∞) ≠ ⊤ := fun i => by cases i <;> simp
  refine ⟨fun i => if i then 1 else 0, fun i => if i then 2 else 0, fun i => ?_, fun i => ?_⟩
  · simp only [netValue_le_netValue_iff (h1 _) (h1 _), Bool.forall_bool]
    cases i <;> norm_num
  · simp only [netValue_le_netValue_iff (h1 _) (h1 _), Bool.forall_bool]
    cases i <;> norm_num

/-! ### The value of information (Section 6.2.1) -/

variable {S X : Type*} [Fintype S]

/-- The value `V^A(μ) = ∫ v^A(q) μ(dq)` of the information `μ` for the menu `A`, equation (6.2)
(Strzalecki, p. 85); `menuValue v A hA` is the interim utility `v^A`. -/
noncomputable def informedValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (μ : Law S) : ℝ :=
  expect μ (menuValue v A hA)

/-- **Equations (6.1) and (6.2) agree**: `V^A_p(β) = V^A(p ⊕ β)` (Strzalecki, pp. 85-86). -/
theorem claim_6_2_value_forms {M : Type*} [Fintype M] (v : X → S → ℝ) (A : Finset X)
    (hA : A.Nonempty) (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) :
    informedValue v A hA (experimentLaw p β hβ) = experimentValue v A hA (p : S → ℝ) β :=
  expect_experimentLaw p hβ (continuous_menuValue v A hA).continuousOn

/-- Equation (6.1) in the form of the double sum `∑_s ∑_m v^A(q_m) β(m|s) p(s)` that is printed. -/
theorem equation_6_1 {M : Type*} [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) :
    informedValue v A hA (experimentLaw p β hβ) =
      ∑ s, ∑ m, menuValue v A hA (posterior (p : S → ℝ) β m) * β s m * (p : S → ℝ) s := by
  rw [sum_state_message]
  exact expect_experimentLaw_eq p hβ (continuous_menuValue v A hA).continuousOn

/-- **The interim utility is a convex and continuous function of the belief** (Strzalecki, p. 86,
footnote 3, "why?"). -/
theorem claim_6_2_interim_utility (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    ConvexOn ℝ (beliefSet S) (menuValue v A hA) ∧ Continuous (menuValue v A hA) :=
  ⟨convexOn_menuValue v A hA (convex_beliefSet S), continuous_menuValue v A hA⟩

/-- **The benefit of every information is nonnegative** (Strzalecki, p. 86, footnote 3):
`V^A(μ) ≥ v^A(p_μ)`. -/
theorem claim_6_2_benefit_nonneg (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (μ : Law S) :
    menuValue v A hA (barycenter μ) ≤ informedValue v A hA μ :=
  map_barycenter_le μ (claim_6_2_interim_utility v A hA).1
    (continuous_menuValue v A hA).continuousOn

/-- The value of information is monotone in the Blackwell order. -/
theorem MoreInformative.informedValue_le {μ ν : Law S} (h : MoreInformative μ ν) (v : X → S → ℝ)
    (A : Finset X) (hA : A.Nonempty) : informedValue v A hA ν ≤ informedValue v A hA μ :=
  h _ (claim_6_2_interim_utility v A hA).1 (continuous_menuValue v A hA).continuousOn

theorem informedValue_pointLaw (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (q : beliefSet S) : informedValue v A hA (pointLaw q) = menuValue v A hA q :=
  expect_pointLaw q (continuous_menuValue v A hA).continuousOn

theorem continuous_informedValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    Continuous (informedValue v A hA) :=
  continuous_expect (continuous_menuValue v A hA).continuousOn

/-! ### Cost functions (Section 6.2.2) -/

/-- A **cost function** `c : Δ(Δ(S)) → [0, ∞]` on distributions over posteriors (Strzalecki,
pp. 86-87). -/
abbrev CostFunction (S : Type*) [Fintype S] := Law S → ℝ≥0∞

/-- **Blackwell-monotone** cost: more information is more costly (Strzalecki, p. 86). -/
def BlackwellMonotone (c : CostFunction S) : Prop := ∀ μ ν, MoreInformative μ ν → c ν ≤ c μ

/-- **Normalized** cost: no information costs nothing, `c(δ_p) = 0` (Strzalecki, p. 86). -/
def Normalized (c : CostFunction S) : Prop := ∀ p, c (pointLaw p) = 0

/-- A belief with **full support**. -/
def FullSupport (p : beliefSet S) : Prop := ∀ s, 0 < (p : S → ℝ) s

/-- **Definition 6.3** (Strzalecki, p. 87): `c` is **prior-independent** if `c(p ⊕ β) = c(p' ⊕ β)`
for all experiments `β` and all priors `p`, `p'` with full support. The experiments have finitely
many messages. A cost function that is not prior-independent is prior-dependent. -/
def PriorIndependent (c : CostFunction S) : Prop :=
  ∀ (M : Type) (_ : Fintype M) (β : S → M → ℝ) (hβ : IsExperiment β) (p p' : beliefSet S),
    FullSupport p → FullSupport p' → c (experimentLaw p β hβ) = c (experimentLaw p' β hβ)

/-! ### The problem of the agent (Section 6.2.3) -/

/-- `μ` **solves the maximization problem (6.3)** (Strzalecki, p. 87) of an agent with the prior `p`
and the menu `A`: it maximizes `V^A(μ) - c(μ)` over all laws with the mean `p`. -/
def IsOptimalLaw (c : CostFunction S) (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : beliefSet S) (μ : Law S) : Prop :=
  barycenter μ = p ∧ ∀ ν, barycenter ν = p →
    netValue (informedValue v A hA ν) (c ν) ≤ netValue (informedValue v A hA μ) (c μ)

/-- If no information is free, then the cost of an optimal information is finite. -/
theorem IsOptimalLaw.cost_ne_top {c : CostFunction S} (hc : Normalized c) {v : X → S → ℝ}
    {A : Finset X} {hA : A.Nonempty} {p : beliefSet S} {μ : Law S}
    (h : IsOptimalLaw c v A hA p μ) : c μ ≠ ⊤ := by
  intro ht
  have h1 := h.2 (pointLaw p) (barycenter_pointLaw p)
  rw [hc p, netValue_zero, ht, netValue_top, le_bot_iff] at h1
  exact EReal.coe_ne_bot _ h1

/-- **The maximum in (6.3) exists** if the cost is lower semicontinuous (Strzalecki, p. 87). The set
of states is finite, so the space of laws is compact. -/
theorem claim_6_2_maximum_exists {c : CostFunction S} (hc : LowerSemicontinuous c)
    (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (p : beliefSet S) :
    ∃ μ, IsOptimalLaw c v A hA p μ := by
  have := compactSpace_law S
  have hV := continuous_informedValue v A hA
  obtain ⟨C, hC⟩ : ∃ C, ∀ μ, informedValue v A hA μ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range hV).bddAbove
    exact ⟨C, fun μ => hC ⟨μ, rfl⟩⟩
  have hK : IsCompact {μ : Law S | barycenter μ = p} :=
    (isClosed_eq continuous_barycenter continuous_const).isCompact
  let F : Law S → ℝ≥0∞ := fun μ => ENNReal.ofReal (C - informedValue v A hA μ) + c μ
  have hF : LowerSemicontinuous F :=
    (ENNReal.continuous_ofReal.comp (continuous_const.sub hV)).lowerSemicontinuous.add hc
  obtain ⟨μ, hμ, hmin⟩ := (hF.lowerSemicontinuousOn _).exists_isMinOn
    ⟨pointLaw p, barycenter_pointLaw p⟩ hK
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  have h1 : F μ ≤ F ν := hmin hν
  by_cases h2 : c ν = ⊤
  · rw [h2, netValue_top]
    exact bot_le
  have h3 : F ν ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, h2⟩
  have h4 : c μ ≠ ⊤ := (ENNReal.add_ne_top.1 (ne_top_of_le_ne_top h3 h1)).2
  rw [netValue_le_netValue_iff h2 h4]
  have h5 := ENNReal.toReal_mono h3 h1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top h4, ENNReal.toReal_add ENNReal.ofReal_ne_top h2,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hC μ)), ENNReal.toReal_ofReal (sub_nonneg.2 (hC ν))] at h5
  linarith

/-! ### The two properties of cost functions are without loss of generality -/

/-- The **monotone hull** of a cost function (Strzalecki, p. 86, footnote 4): information costs as
much as the cheapest information that is at least as informative. -/
noncomputable def monotoneHull (c : CostFunction S) : CostFunction S :=
  fun μ => ⨅ (ν : Law S) (_ : MoreInformative ν μ), c ν

theorem blackwellMonotone_monotoneHull (c : CostFunction S) :
    BlackwellMonotone (monotoneHull c) := fun _ ν h => le_iInf₂ fun κ hκ =>
  iInf₂_le (f := fun κ (_ : MoreInformative κ ν) => c κ) κ (hκ.trans h)

theorem monotoneHull_le (c : CostFunction S) (μ : Law S) : monotoneHull c μ ≤ c μ :=
  iInf₂_le (f := fun κ (_ : MoreInformative κ μ) => c κ) μ (MoreInformative.refl μ)

/-- **It is without loss of generality that costs are Blackwell-monotone** (Strzalecki, p. 86 and
footnote 4): the monotone hull of `c` is Blackwell-monotone, every solution of (6.3) for the cost
`c` is a solution for the monotone hull, and the maximum is the same. -/
theorem claim_6_2_monotone_wlog (c : CostFunction S) {v : X → S → ℝ} {A : Finset X}
    {hA : A.Nonempty} {p : beliefSet S} {μ : Law S} (h : IsOptimalLaw c v A hA p μ) :
    BlackwellMonotone (monotoneHull c) ∧ IsOptimalLaw (monotoneHull c) v A hA p μ ∧
      netValue (informedValue v A hA μ) (monotoneHull c μ) =
        netValue (informedValue v A hA μ) (c μ) := by
  have key : ∀ ν, barycenter ν = p → netValue (informedValue v A hA ν) (monotoneHull c ν) ≤
      netValue (informedValue v A hA μ) (c μ) := by
    intro ν hν
    have h1 : ∀ κ, MoreInformative κ ν → netValue (informedValue v A hA ν) (c κ) ≤
        netValue (informedValue v A hA μ) (c μ) := fun κ hκ =>
      (netValue_mono (hκ.informedValue_le v A hA)).trans (h.2 κ (hκ.barycenter_eq.trans hν))
    by_cases ht : c μ = ⊤
    · have h2 : monotoneHull c ν = ⊤ := by
        refine iInf₂_eq_top.2 fun κ hκ => ?_
        have h3 := h1 κ hκ
        rwa [ht, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h3
      rw [h2, netValue_top]
      exact bot_le
    · rw [netValue_of_ne_top _ ht, netValue_le_coe_iff]
      refine le_iInf₂ fun κ hκ => ?_
      have h3 := h1 κ hκ
      rwa [netValue_of_ne_top _ ht, netValue_le_coe_iff] at h3
  have h2 := netValue_anti (V := informedValue v A hA μ) (monotoneHull_le c μ)
  exact ⟨blackwellMonotone_monotoneHull c, ⟨h.1, fun ν hν => (key ν hν).trans h2⟩,
    le_antisymm (key μ h.1) h2⟩

/-- The set of laws that are more informative than a given one is closed. -/
theorem isClosed_moreInformative (μ : Law S) : IsClosed {ν | MoreInformative ν μ} := by
  have h : {ν | MoreInformative ν μ} = ⋂ (φ : (S → ℝ) → ℝ) (_ : ConvexOn ℝ (beliefSet S) φ)
      (_ : ContinuousOn φ (beliefSet S)), {ν | expect μ φ ≤ expect ν φ} := by
    ext ν
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun φ => isClosed_iInter fun _ => isClosed_iInter fun hc =>
    isClosed_le continuous_const (continuous_expect hc)

/-- Conversely, if `c` is lower semicontinuous, then for every solution for the monotone hull there
is a more informative one that is a solution for `c` and gives the same net value. -/
theorem claim_6_2_monotone_wlog_converse {c : CostFunction S} (hc : LowerSemicontinuous c)
    {v : X → S → ℝ} {A : Finset X} {hA : A.Nonempty} {p : beliefSet S} {μ : Law S}
    (h : IsOptimalLaw (monotoneHull c) v A hA p μ) : ∃ ν, MoreInformative ν μ ∧
      IsOptimalLaw c v A hA p ν ∧ netValue (informedValue v A hA ν) (c ν) =
        netValue (informedValue v A hA μ) (monotoneHull c μ) := by
  have := compactSpace_law S
  obtain ⟨ν, hν, hmin⟩ := (hc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨μ, MoreInformative.refl μ⟩ (isClosed_moreInformative μ).isCompact
  have h1 : c ν ≤ monotoneHull c μ := le_iInf₂ fun κ hκ => hmin hκ
  have h2 : netValue (informedValue v A hA μ) (monotoneHull c μ) ≤
      netValue (informedValue v A hA ν) (c ν) :=
    (netValue_anti h1).trans (netValue_mono (MoreInformative.informedValue_le hν v A hA))
  have hbar : barycenter ν = p := (MoreInformative.barycenter_eq hν).trans h.1
  have h3 : ∀ κ, barycenter κ = p → netValue (informedValue v A hA κ) (c κ) ≤
      netValue (informedValue v A hA μ) (monotoneHull c μ) := fun κ hκ =>
    (netValue_anti (monotoneHull_le c κ)).trans (h.2 κ hκ)
  exact ⟨ν, hν, ⟨hbar, fun κ hκ => (h3 κ hκ).trans h2⟩, le_antisymm (h3 ν hbar) h2⟩

/-- The mean of a law as a point of `Δ(S)`. -/
noncomputable def meanBelief (μ : Law S) : beliefSet S := ⟨barycenter μ, barycenter_mem μ⟩

theorem meanBelief_eq {μ : Law S} {p : beliefSet S} (h : barycenter μ = p) : meanBelief μ = p :=
  Subtype.ext h

/-- **It is without loss of generality that no information is free** (Strzalecki, p. 86): if the
cost of no information is finite and `c` is Blackwell-monotone, then subtracting it gives a
normalized and Blackwell-monotone cost function with the same solutions of (6.3). -/
theorem claim_6_2_normalized_wlog {c : CostFunction S} (hc : BlackwellMonotone c)
    (hfin : ∀ p, c (pointLaw p) ≠ ⊤) :
    Normalized (fun μ => c μ - c (pointLaw (meanBelief μ))) ∧
      BlackwellMonotone (fun μ => c μ - c (pointLaw (meanBelief μ))) ∧
        ∀ (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (p : beliefSet S) (μ : Law S),
          IsOptimalLaw (fun μ => c μ - c (pointLaw (meanBelief μ))) v A hA p μ ↔
            IsOptimalLaw c v A hA p μ := by
  have hle : ∀ μ, c (pointLaw (meanBelief μ)) ≤ c μ := fun μ =>
    hc _ _ (moreInformative_pointLaw μ rfl)
  refine ⟨fun p => ?_, fun μ ν h => ?_, fun v A hA p μ => and_congr_right fun hμ =>
    forall₂_congr fun ν hν => ?_⟩
  · dsimp only
    rw [meanBelief_eq (barycenter_pointLaw p), tsub_self]
  · dsimp only
    rw [meanBelief_eq (p := meanBelief ν) h.barycenter_eq]
    exact tsub_le_tsub_right (hc _ _ h) _
  · dsimp only
    rw [meanBelief_eq hμ, meanBelief_eq hν]
    have h1 : ∀ {x : ℝ≥0∞}, x - c (pointLaw p) = ⊤ ↔ x = ⊤ := fun {x} => by
      simp [ENNReal.sub_eq_top_iff, hfin p]
    have h2 := hle ν
    have h3 := hle μ
    rw [meanBelief_eq hν] at h2
    rw [meanBelief_eq hμ] at h3
    by_cases hx : c ν = ⊤
    · simp only [hx, h1.2, netValue_top, bot_le]
    by_cases hy : c μ = ⊤
    · simp only [hy, h1.2, netValue_top, le_bot_iff, netValue_eq_bot_iff, h1]
    rw [netValue_le_netValue_iff (mt h1.1 hx) (mt h1.1 hy), netValue_le_netValue_iff hx hy,
      ENNReal.toReal_sub_of_le h2 hx, ENNReal.toReal_sub_of_le h3 hy]
    constructor <;> intro h <;> linarith

/-! ### Passive learning as a special case -/

open Classical in
/-- The cost of **passive learning** (Strzalecki, p. 88): the information `μ₀` and everything that
is less informative is free, everything else is impossible. -/
noncomputable def passiveCost (μ₀ : Law S) : CostFunction S :=
  fun μ => if MoreInformative μ₀ μ then 0 else ⊤

/-- **Passive learning is a special case of active learning** (Strzalecki, p. 88): with the cost
`passiveCost μ₀`, which is Blackwell-monotone and gives no cost to no information at the prior of
`μ₀`, the given information `μ₀` is optimal for every menu. -/
theorem claim_6_2_passive (μ₀ : Law S) : BlackwellMonotone (passiveCost μ₀) ∧
    passiveCost μ₀ (pointLaw (meanBelief μ₀)) = 0 ∧
      ∀ (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty),
        IsOptimalLaw (passiveCost μ₀) v A hA (meanBelief μ₀) μ₀ := by
  have h0 : ∀ μ, MoreInformative μ₀ μ → passiveCost μ₀ μ = 0 := fun μ h => ite_eq_left h
  have h1 : ∀ μ, ¬ MoreInformative μ₀ μ → passiveCost μ₀ μ = ⊤ := fun μ h => ite_eq_right h
  refine ⟨fun μ ν h => ?_, h0 _ (moreInformative_pointLaw μ₀ rfl), fun v A hA =>
    ⟨rfl, fun ν _ => ?_⟩⟩
  · by_cases hμ : MoreInformative μ₀ μ
    · rw [h0 ν (hμ.trans h)]
      exact zero_le
    · rw [h1 μ hμ]
      exact le_top
  · by_cases hν : MoreInformative μ₀ ν
    · rw [h0 ν hν, h0 μ₀ (MoreInformative.refl μ₀)]
      exact netValue_mono (hν.informedValue_le v A hA)
    · rw [h1 ν hν, netValue_top]
      exact bot_le

end Strzalecki.RationalInattention
