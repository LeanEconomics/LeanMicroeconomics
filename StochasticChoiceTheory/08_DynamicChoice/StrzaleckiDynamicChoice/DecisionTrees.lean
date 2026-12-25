/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDynamicChoice.JointChoice

/-!
# Decision trees

Strzalecki, *Stochastic Choice Theory*, Section 7.5 (pp. 108-111).

* The domain of decision trees (`TreeOutcome`, `TreeMenu`) and the simple domain as a part of it
  (`claim_7_5_simple_domain`).
* Random utility in the first two periods of a decision tree (`TreeRep`): utilities of lotteries in
  period 1, and utilities in period 2 that may depend on the consumption `z₁`. Chance moves are
  independent of the utilities, so the choice of period 2 is conditional on the choice event of
  period 1 only (`claim_7_5_consumption_history`).
* Axiom 7.19 is necessary if the utility of period 2 does not depend on `z₁`
  (`axiom_7_19_necessary`), and habit formation violates it (`axiom_7_19_habit`). In the book the
  axiom conditions on histories; `(z₁, A₂)` and `(z₁', A₂)` and the choice of `p₁` must have
  positive probability.
* Example 7.20: with expected utility a lottery between two schools selects the same people as the
  schools themselves, and it shows the choices that are not observed without it (`example_7_20`).

The characterization with Theorem 7.13, which the book cites after Axiom 7.19, is not treated here.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

/-! ### Simple lotteries -/

/-- A simple lottery over an arbitrary set `X`: finitely many outcomes with positive
probabilities. -/
def SimpleLottery (X : Type u) : Type u :=
  {p : X →₀ ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1}

/-- The probability of an outcome. -/
def SimpleLottery.prob {X : Type u} (p : SimpleLottery X) (x : X) : ℝ := p.1 x

/-- The lottery that gives `x` for sure. -/
noncomputable def SimpleLottery.sure {X : Type u} (x : X) : SimpleLottery X :=
  ⟨Finsupp.single x 1, fun y => by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num, by
    rw [Finsupp.support_single x one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]⟩

/-- Lotteries are determined by the probabilities. -/
theorem SimpleLottery.ext_prob {X : Type u} {p q : SimpleLottery X} (h : ∀ x, p.prob x = q.prob x) :
    p = q := Subtype.ext (Finsupp.ext h)

/-- The probabilities of a finite set of outcomes that contains the support have the sum one. -/
theorem SimpleLottery.sum_prob {X : Type u} (p : SimpleLottery X) {s : Finset X}
    (h : p.1.support ⊆ s) : ∑ x ∈ s, p.prob x = 1 := by
  rw [← p.2.2]
  exact (Finset.sum_subset h fun x _ hx => Finsupp.notMem_support_iff.1 hx).symm

/-- The mixture `λ p + (1 - λ) q` of two simple lotteries. -/
noncomputable def SimpleLottery.mix {X : Type u} (t : unitInterval) (p q : SimpleLottery X) :
    SimpleLottery X :=
  ⟨(t : ℝ) • p.1 + (1 - (t : ℝ)) • q.1, fun x =>
    add_nonneg (mul_nonneg t.2.1 (p.2.1 x)) (mul_nonneg (sub_nonneg.2 t.2.2) (q.2.1 x)), by
    classical
    let s := p.1.support ∪ q.1.support
    have hs : ((t : ℝ) • p.1 + (1 - (t : ℝ)) • q.1).support ⊆ s :=
      Finsupp.support_add.trans
        (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
    rw [Finset.sum_subset hs fun x _ hx => Finsupp.notMem_support_iff.1 hx]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := p.sum_prob (s := s) Finset.subset_union_left
    have h2 := q.sum_prob (s := s) Finset.subset_union_right
    simp only [SimpleLottery.prob] at h1 h2
    rw [h1, h2]
    ring⟩

/-- The probabilities of a mixture. -/
theorem SimpleLottery.mix_prob {X : Type u} (t : unitInterval) (p q : SimpleLottery X) (x : X) :
    (mix t p q).prob x = t * p.prob x + (1 - t) * q.prob x := rfl

/-- The expected value of `f`. -/
noncomputable def SimpleLottery.expect {X : Type u} (p : SimpleLottery X) (f : X → ℝ) : ℝ :=
  p.1.sum fun x r => r * f x

/-- The expected value under a sure lottery. -/
theorem SimpleLottery.expect_sure {X : Type u} (x : X) (f : X → ℝ) : (sure x).expect f = f x := by
  simp [expect, sure]

/-- The expected value is linear in the lottery. -/
theorem SimpleLottery.expect_mix {X : Type u} (t : unitInterval) (p q : SimpleLottery X)
    (f : X → ℝ) : (mix t p q).expect f = t * p.expect f + (1 - t) * q.expect f := by
  classical
  simp only [expect, mix]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.sum, Finset.mul_sum]

/-- The product of two simple lotteries. -/
noncomputable def SimpleLottery.prod {X : Type u} {Y : Type v} (p : SimpleLottery X)
    (q : SimpleLottery Y) : SimpleLottery (X × Y) :=
  ⟨Finsupp.onFinset (p.1.support ×ˢ q.1.support) (fun s => p.1 s.1 * q.1 s.2) fun s hs => by
      rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩,
    fun s => mul_nonneg (p.2.1 s.1) (q.2.1 s.2), by
      rw [Finset.sum_subset Finsupp.support_onFinset_subset fun s _ hs =>
        Finsupp.notMem_support_iff.1 hs]
      simp only [Finsupp.onFinset_apply]
      rw [Finset.sum_product]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans p.2.2
      have h : ∑ y ∈ q.1.support, p.1 x * q.1 y = p.1 x := by
        rw [← Finset.mul_sum, q.2.2, mul_one]
      exact h⟩

/-! ### The domain of decision trees -/

/-- **The outcome spaces of decision trees** (Strzalecki, pp. 108-109; Kreps and Porteus 1978), with
`n` periods left after the current one: `X_T = Z` in the last period, and
`X_t = Z × 𝒜(Δ(X_{t+1}))` before, where `𝒜` stands for nonempty finite sets and `Δ` for simple
lotteries. -/
def TreeOutcome (Z : Type u) : ℕ → Type u
  | 0 => Z
  | n + 1 => Z × Menu (SimpleLottery (TreeOutcome Z n))

/-- The menus of decision trees with `n` periods left: nonempty finite sets of lotteries. -/
abbrev TreeMenu (Z : Type u) (n : ℕ) : Type u := Menu (SimpleLottery (TreeOutcome Z n))

/-- A lottery `p` over consumption together with a fixed lottery `π` over the next menu. -/
noncomputable def simpleTree {Z : Type u} {n : ℕ} (π₀ : SimpleLottery (TreeMenu Z n))
    (p : SimpleLottery Z) : SimpleLottery (TreeOutcome Z (n + 1)) := p.prod π₀

/-- **The simple domain is a subset of decision trees** (Strzalecki, p. 109): for a fixed lottery
`π` over the next menu the map `p ↦ p × π` is injective, and whatever the agent chooses, the next
menu has the distribution `π`; so the agent cannot influence it. -/
theorem claim_7_5_simple_domain {Z : Type u} {n : ℕ} (π₀ : SimpleLottery (TreeMenu Z n)) :
    Function.Injective (simpleTree π₀) ∧ ∀ (p : SimpleLottery Z) (A : TreeMenu Z n),
      ∑ z ∈ p.1.support, (simpleTree π₀ p).prob (z, A) = π₀.prob A := by
  constructor
  · intro p q h
    have hne : π₀.1.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h1 := π₀.2.2
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨A, hA⟩ := hne
    refine SimpleLottery.ext_prob fun z => ?_
    have h2 : p.1 z * π₀.1 A = q.1 z * π₀.1 A :=
      congrArg (fun r : SimpleLottery (TreeOutcome Z (n + 1)) => r.prob (z, A)) h
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hA) h2
  · intro p A
    change ∑ z ∈ p.1.support, p.1 z * π₀.1 A = π₀.1 A
    rw [← Finset.sum_mul, p.2.2, one_mul]

/-- **Without lotteries there is only one observable menu after each choice** (Strzalecki, p. 110):
a sure alternative `(z, A₂)` leads to the menu `A₂` with probability one. -/
theorem claim_7_5_one_menu {X : Type u} (x y : X) : 0 < (SimpleLottery.sure x).prob y ↔ y = x := by
  classical
  simp only [SimpleLottery.prob, SimpleLottery.sure, Finsupp.single_apply]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-! ### Random utility in the first two periods -/

variable {Z : Type u} {X : Type v} {Ω : Type*} [MeasurableSpace Ω]

/-- If a random utility almost surely has no ties in `A`, then the events `N(x, A)` have
probabilities with sum one. -/
theorem sum_real_argmaxEvent_of_injOn {W : Type*} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {U : Ω → W → ℝ} (hU : Measurable U) {A : Finset W} (hA : A.Nonempty)
    (h : ∀ᵐ ω ∂Q, Set.InjOn (U ω) A) : ∑ x ∈ A, Q.real (argmaxEvent U A x) = 1 := by
  have hd : Set.Pairwise (A : Set W) fun x y =>
      AEDisjoint Q (argmaxEvent U A x) (argmaxEvent U A y) := by
    intro x hx y hy hxy
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω hω hm
    exact hxy (hω hx hy (le_antisymm (hm.2 x hx) (hm.1 y hy)))
  rw [← measureReal_biUnion_finset₀ hd fun x _ =>
    (measurableSet_argmaxEvent hU A x).nullMeasurableSet, ← probReal_univ (μ := Q)]
  congr 1
  refine Set.eq_univ_of_forall fun ω => ?_
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (U ω) hA
  exact Set.mem_biUnion hx hmax

variable (D : Set (Finset (SimpleLottery (Z × Menu X)))) (P : Measure Ω)
  (U₁ : Ω → SimpleLottery (Z × Menu X) → ℝ) (U₂ : Ω → Z → X → ℝ)
  (ρ₁ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → ℝ)
  (ρ₂ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → Z → Menu X → X → ℝ)

/-- **Random utility in the first two periods of decision trees** (Strzalecki, pp. 109-110). The
menus `A₁ ∈ D` of period 1 are observed. The alternatives `p₁` are lotteries over pairs `(z₁, A₂)`
of consumption and the next menu. `U₁` is the random utility of these lotteries and `U₂ ω z₁` the
utility of the alternatives of period 2 after the consumption `z₁`. There are no ties in the menus
that can occur, `ρ₁(p₁, A₁) = P(N(p₁, A₁))`, and
`ρ₂(p₂, A₂ | z₁, p₁, A₁) = P(U₂(p₂; z₁) = max_{A₂} U₂(·; z₁) | N(p₁, A₁))`. -/
structure TreeRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable₁ : Measurable U₁
  measurable₂ : ∀ z, Measurable fun ω => U₂ ω z
  injOn₁ : ∀ A₁ ∈ D, ∀ᵐ ω ∂P, Set.InjOn (U₁ ω) A₁
  injOn₂ : ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, ∀ z A₂, 0 < p₁.prob (z, A₂) → ∀ᵐ ω ∂P, Set.InjOn (U₂ ω z) A₂.1
  prob₁ : ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, ρ₁ A₁ p₁ = P.real (argmaxEvent U₁ A₁ p₁)
  prob₂ : ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, 0 < ρ₁ A₁ p₁ → ∀ z A₂, 0 < p₁.prob (z, A₂) → ∀ p₂ ∈ A₂.1,
    ρ₂ A₁ p₁ z A₂ p₂ = (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
      (argmaxEvent (fun ω => U₂ ω z) A₂.1 p₂)

variable {D P U₁ U₂ ρ₁ ρ₂}

/-- In a representation the choice probabilities of both periods have the sum one. -/
theorem TreeRep.sum_eq_one (h : TreeRep D P U₁ U₂ ρ₁ ρ₂) {A₁ : Finset (SimpleLottery (Z × Menu X))}
    (hD : A₁ ∈ D) (hA₁ : A₁.Nonempty) : ∑ p₁ ∈ A₁, ρ₁ A₁ p₁ = 1 ∧
      ∀ p₁ ∈ A₁, 0 < ρ₁ A₁ p₁ → ∀ z A₂, 0 < p₁.prob (z, A₂) →
        ∑ p₂ ∈ A₂.1, ρ₂ A₁ p₁ z A₂ p₂ = 1 := by
  have := h.isProb
  constructor
  · rw [Finset.sum_congr rfl fun p₁ hp₁ => h.prob₁ A₁ hD p₁ hp₁]
    exact sum_real_argmaxEvent_of_injOn h.measurable₁ hA₁ (h.injOn₁ A₁ hD)
  · intro p₁ hp₁ hpos z A₂ hz
    have hne : P (argmaxEvent U₁ A₁ p₁) ≠ 0 := by
      intro h0
      rw [h.prob₁ A₁ hD p₁ hp₁, measureReal_def, h0] at hpos
      simp at hpos
    have := ProbabilityTheory.cond_isProbabilityMeasure hne
    rw [Finset.sum_congr rfl fun p₂ hp₂ => h.prob₂ A₁ hD p₁ hp₁ hpos z A₂ hz p₂ hp₂]
    exact sum_real_argmaxEvent_of_injOn (h.measurable₂ z) A₂.2
      (ProbabilityTheory.cond_absolutelyContinuous.ae_le (h.injOn₂ A₁ hD p₁ hp₁ z A₂ hz))

/-- **Consumption histories** (Strzalecki, p. 109). Let `ν` be the distribution of the outcome of
the chosen lottery, which is drawn independently of the utilities. Then conditioning on the choice
event `N` and on an outcome `x` that has positive probability is the same as conditioning on `N`. -/
theorem claim_7_5_consumption_history {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure W) [IsProbabilityMeasure ν] {N E : Set Ω}
    (hN : MeasurableSet N) {x : W} (hx : ν {x} ≠ 0) :
    (ProbabilityTheory.cond (P.prod ν) (N ×ˢ {x})).real (E ×ˢ Set.univ) =
      (ProbabilityTheory.cond P N).real E := by
  rw [measureReal_def, measureReal_def,
    ProbabilityTheory.cond_apply (hN.prod (measurableSet_singleton x)),
    ProbabilityTheory.cond_apply hN, Set.prod_inter_prod, Set.inter_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, mul_inv]
  have h1 : (ν {x}).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hx, measure_ne_top _ _⟩
  field_simp

/-! ### Axiom 7.19 -/

/-- **Axiom 7.19, State Independence** (Strzalecki, p. 110): after the choice of `p₁` the choices
from `A₂` do not depend on the consumption, `ρ₂(·, A₂ | z₁, p₁, A₁) = ρ₂(·, A₂ | z₁', p₁, A₁)`,
whenever `ρ₁(p₁, A₁) > 0` and `p₁` gives positive probability to `(z₁, A₂)` and to `(z₁', A₂)`. -/
def StateIndependence (D : Set (Finset (SimpleLottery (Z × Menu X))))
    (ρ₁ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → ℝ)
    (ρ₂ : Finset (SimpleLottery (Z × Menu X)) → SimpleLottery (Z × Menu X) → Z → Menu X → X → ℝ) :
    Prop :=
  ∀ A₁ ∈ D, ∀ p₁ ∈ A₁, 0 < ρ₁ A₁ p₁ → ∀ (A₂ : Menu X) (z z' : Z), 0 < p₁.prob (z, A₂) →
    0 < p₁.prob (z', A₂) → ∀ p₂ ∈ A₂.1, ρ₂ A₁ p₁ z A₂ p₂ = ρ₂ A₁ p₁ z' A₂ p₂

/-- **Axiom 7.19 is necessary for state-independent utility** (Strzalecki, p. 110): it holds if the
utility of period 2 almost surely does not depend on the consumption of period 1. So a violation
shows state dependence, as in Example 7.17. -/
theorem axiom_7_19_necessary (h : TreeRep D P U₁ U₂ ρ₁ ρ₂)
    (hs : ∀ z z', ∀ᵐ ω ∂P, U₂ ω z = U₂ ω z') : StateIndependence D ρ₁ ρ₂ := by
  intro A₁ hD p₁ hp₁ hpos A₂ z z' hz hz' p₂ hp₂
  rw [h.prob₂ A₁ hD p₁ hp₁ hpos z A₂ hz p₂ hp₂, h.prob₂ A₁ hD p₁ hp₁ hpos z' A₂ hz' p₂ hp₂]
  refine measureReal_congr ?_
  filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le (hs z z')] with ω hω
  exact propext (by simp only [argmaxEvent, Set.mem_ofPred_eq, hω])

/-- **Habit formation violates Axiom 7.19** (Strzalecki, pp. 107, 110). One of two drugs is assigned
by a lottery with equal probabilities, and in period 2 the agent wants the same drug again. -/
theorem axiom_7_19_habit : ∃ (D : Set (Finset (SimpleLottery (Fin 2 × Menu (Fin 2)))))
    (P : Measure Unit) (U₁ : Unit → SimpleLottery (Fin 2 × Menu (Fin 2)) → ℝ)
    (U₂ : Unit → Fin 2 → Fin 2 → ℝ)
    (ρ₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 2))) → SimpleLottery (Fin 2 × Menu (Fin 2)) → ℝ)
    (ρ₂ : Finset (SimpleLottery (Fin 2 × Menu (Fin 2))) → SimpleLottery (Fin 2 × Menu (Fin 2)) →
      Fin 2 → Menu (Fin 2) → Fin 2 → ℝ),
    TreeRep D P U₁ U₂ ρ₁ ρ₂ ∧ ¬ StateIndependence D ρ₁ ρ₂ := by
  let A₂ : Menu (Fin 2) := ⟨Finset.univ, Finset.univ_nonempty⟩
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : SimpleLottery (Fin 2 × Menu (Fin 2)) :=
    SimpleLottery.mix t (SimpleLottery.sure (0, A₂)) (SimpleLottery.sure (1, A₂))
  let P : Measure Unit := Measure.dirac ()
  let U₁ : Unit → SimpleLottery (Fin 2 × Menu (Fin 2)) → ℝ := fun _ _ => 0
  let U₂ : Unit → Fin 2 → Fin 2 → ℝ := fun _ z y => if y = z then 1 else 0
  have hU₂ : ∀ ω z, Function.Injective (U₂ ω z) := by
    intro ω z x y hxy
    fin_cases z <;> fin_cases x <;> fin_cases y <;> simp [U₂] at hxy ⊢
  have hN : argmaxEvent U₁ {p} p = Set.univ := argmaxEvent_singleton U₁ p
  have h1 : P.real (argmaxEvent U₁ {p} p) = 1 := by rw [hN, probReal_univ]
  have hp : ∀ z, 0 < p.prob (z, A₂) := by
    intro z
    have e : ∀ x y : Fin 2 × Menu (Fin 2), 0 ≤ (SimpleLottery.sure x).prob y := fun x y =>
      (SimpleLottery.sure x).2.1 y
    have h2 : ∀ x : Fin 2 × Menu (Fin 2), 0 < (SimpleLottery.sure x).prob x := fun x =>
      (claim_7_5_one_menu x x).2 rfl
    rw [SimpleLottery.mix_prob]
    have ht : (t : ℝ) = 1 / 2 := rfl
    rw [ht]
    revert z
    rw [Fin.forall_fin_two]
    exact ⟨by linarith [h2 (0, A₂), e (1, A₂) (0, A₂)], by linarith [h2 (1, A₂), e (0, A₂) (1, A₂)]⟩
  have hrep : TreeRep {{p}} P U₁ U₂ (fun A₁ p₁ => P.real (argmaxEvent U₁ A₁ p₁))
      (fun A₁ p₁ z A₂ p₂ => (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
        (argmaxEvent (fun ω => U₂ ω z) A₂.1 p₂)) :=
    ⟨inferInstance, measurable_const, fun _ => measurable_const, fun A₁ hA₁ => by
      rw [Set.mem_singleton_iff.1 hA₁, Finset.coe_singleton]
      exact Filter.Eventually.of_forall fun _ => Set.injOn_singleton _ _,
      fun _ _ _ _ z _ _ => Filter.Eventually.of_forall fun ω => (hU₂ ω z).injOn,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  refine ⟨_, P, U₁, U₂, _, _, hrep, fun hS => ?_⟩
  have h2 := hS {p} rfl p (Finset.mem_singleton_self p) (one_pos.trans_eq h1.symm) A₂ 0 1
    (hp 0) (hp 1) 0 (Finset.mem_univ 0)
  have e0 : argmaxEvent (fun ω => U₂ ω 0) A₂.1 0 = Set.univ := by
    ext ω
    simp [argmaxEvent, U₂, A₂]
  have e1 : argmaxEvent (fun ω => U₂ ω 1) A₂.1 0 = ∅ := by
    ext ω
    simp [argmaxEvent, U₂, A₂]
  simp only [hN, e0, e1, ProbabilityTheory.cond_univ, probReal_univ, measureReal_empty] at h2
  exact one_ne_zero h2

/-! ### Example 7.20 -/

omit [MeasurableSpace Ω] in
/-- **The lottery selects the same people** (Strzalecki, p. 111, Example 7.20): with expected
utilities `v` and `λ > 0`, the event that `λ p + (1 - λ) q` is chosen from it and `q` is the event
that `p` is chosen from `p` and `q`. -/
theorem example_7_20_same_event {W : Type*} [DecidableEq (SimpleLottery W)] (v : Ω → W → ℝ)
    {t : unitInterval} (h0 : 0 < (t : ℝ)) (p q : SimpleLottery W) :
    argmaxEvent (fun ω r => SimpleLottery.expect r (v ω)) {SimpleLottery.mix t p q, q}
      (SimpleLottery.mix t p q) =
        argmaxEvent (fun ω r => SimpleLottery.expect r (v ω)) {p, q} p := by
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, le_refl, true_and, SimpleLottery.expect_mix]
  constructor
  · intro h
    have h1 : (t : ℝ) * q.expect (v ω) ≤ t * p.expect (v ω) := by linarith
    exact le_of_mul_le_mul_left h1 h0
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h h0.le
    linarith

/-- **Example 7.20** (Strzalecki, pp. 110-111, Figure 7.5). School 1 is the alternative `(z₁, A)`
and school 2 the alternative `(z₂, B)`, where `A` and `B` are the menus of care options. In the left
tree the parents choose a school. In the right tree they choose between school 2 and a lottery that
gives school 1 with probability `λ` and school 2 otherwise. With expected utility in period 1:
(i) the lottery is chosen as often as school 1; (ii) after the lottery the choices of those at
school 1 are the same as in the left tree, which is the case of Linear History Independence that the
book mentions; (iii) the choices from `B` of those who chose the lottery and were sent to school 2
are the choices from `B` of the parents who select school 1, which are not observed in the left
tree. -/
theorem example_7_20 [DecidableEq (SimpleLottery (Z × Menu X))] {v : Ω → Z × Menu X → ℝ}
    {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) {z₁ z₂ : Z} {A B : Menu X}
    {s₁ s₂ l : SimpleLottery (Z × Menu X)} (hs₁ : s₁ = SimpleLottery.sure (z₁, A))
    (hs₂ : s₂ = SimpleLottery.sure (z₂, B)) (hl : l = SimpleLottery.mix t s₁ s₂)
    (h : TreeRep {{s₁, s₂}, {l, s₂}} P (fun ω r => SimpleLottery.expect r (v ω)) U₂ ρ₁ ρ₂)
    (hpos : 0 < ρ₁ {s₁, s₂} s₁) :
    ρ₁ {l, s₂} l = ρ₁ {s₁, s₂} s₁ ∧
      (∀ p₂ ∈ A.1, ρ₂ {l, s₂} l z₁ A p₂ = ρ₂ {s₁, s₂} s₁ z₁ A p₂) ∧
      ∀ p₂ ∈ B.1, ρ₂ {l, s₂} l z₂ B p₂ =
        (ProbabilityTheory.cond P
          (argmaxEvent (fun ω r => SimpleLottery.expect r (v ω)) {s₁, s₂} s₁)).real
            (argmaxEvent (fun ω => U₂ ω z₂) B.1 p₂) := by
  have he := example_7_20_same_event v h0 s₁ s₂
  rw [← hl] at he
  have m₁ : ({s₁, s₂} : Finset (SimpleLottery (Z × Menu X))) ∈
      ({{s₁, s₂}, {l, s₂}} : Set (Finset (SimpleLottery (Z × Menu X)))) := Or.inl rfl
  have m₂ : ({l, s₂} : Finset (SimpleLottery (Z × Menu X))) ∈
      ({{s₁, s₂}, {l, s₂}} : Set (Finset (SimpleLottery (Z × Menu X)))) := Or.inr rfl
  have i₁ := Finset.mem_insert_self s₁ {s₂}
  have i₂ := Finset.mem_insert_self l {s₂}
  have e1 : ρ₁ {l, s₂} l = ρ₁ {s₁, s₂} s₁ := by
    rw [h.prob₁ _ m₂ _ i₂, h.prob₁ _ m₁ _ i₁, he]
  have n₁ : 0 ≤ s₁.prob (z₂, B) := s₁.2.1 _
  have n₂ : 0 ≤ s₂.prob (z₁, A) := s₂.2.1 _
  have p₁ : 0 < s₁.prob (z₁, A) := by
    rw [hs₁]
    exact (claim_7_5_one_menu _ _).2 rfl
  have p₂ : 0 < s₂.prob (z₂, B) := by
    rw [hs₂]
    exact (claim_7_5_one_menu _ _).2 rfl
  have l₁ : 0 < l.prob (z₁, A) := by
    rw [hl, SimpleLottery.mix_prob]
    have := mul_pos h0 p₁
    have := mul_nonneg (sub_nonneg.2 h1.le) n₂
    linarith
  have l₂ : 0 < l.prob (z₂, B) := by
    rw [hl, SimpleLottery.mix_prob]
    have := mul_pos (sub_pos.2 h1) p₂
    have := mul_nonneg h0.le n₁
    linarith
  refine ⟨e1, fun y hy => ?_, fun y hy => ?_⟩
  · rw [h.prob₂ _ m₂ _ i₂ (e1 ▸ hpos) z₁ A l₁ y hy, h.prob₂ _ m₁ _ i₁ hpos z₁ A p₁ y hy, he]
  · rw [h.prob₂ _ m₂ _ i₂ (e1 ▸ hpos) z₂ B l₂ y hy, he]

/-- **An instance of Example 7.20** with the numbers of the left panel of Figure 7.5: care options
home `0`, high quality `1`, basic `2`; school 1 has all three and school 2 the first two. Of those
at school 1, `10` percent choose home. The lottery shows that `40` percent of them would choose home
without the basic option. -/
theorem example_7_20_instance : ∃ (P : Measure (Fin 6)) (v : Fin 6 → Fin 2 × Menu (Fin 3) → ℝ)
    (U₂ : Fin 6 → Fin 2 → Fin 3 → ℝ)
    (ρ₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) → SimpleLottery (Fin 2 × Menu (Fin 3)) → ℝ)
    (ρ₂ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) → SimpleLottery (Fin 2 × Menu (Fin 3)) →
      Fin 2 → Menu (Fin 3) → Fin 3 → ℝ) (A B : Menu (Fin 3)) (t : unitInterval)
    (s₁ s₂ l : SimpleLottery (Fin 2 × Menu (Fin 3)))
    (_ : DecidableEq (SimpleLottery (Fin 2 × Menu (Fin 3)))),
    A.1 = {0, 1, 2} ∧ B.1 = {0, 1} ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ s₁ = SimpleLottery.sure (0, A) ∧
    s₂ = SimpleLottery.sure (1, B) ∧ l = SimpleLottery.mix t s₁ s₂ ∧
    TreeRep {{s₁, s₂}, {l, s₂}} P (fun ω r => SimpleLottery.expect r (v ω)) U₂ ρ₁ ρ₂ ∧
    ρ₁ {s₁, s₂} s₁ = 1 / 2 ∧ ρ₂ {s₁, s₂} s₁ 0 A 0 = 10 / 100 ∧ ρ₂ {s₁, s₂} s₁ 0 A 1 = 30 / 100 ∧
    ρ₂ {s₁, s₂} s₁ 0 A 2 = 60 / 100 ∧ ρ₂ {s₁, s₂} s₂ 1 B 0 = 80 / 100 ∧
    ρ₂ {s₁, s₂} s₂ 1 B 1 = 20 / 100 ∧ ρ₂ {l, s₂} l 1 B 0 = 40 / 100 := by
  classical
  let w : Fin 6 → ℝ := ![1 / 20, 3 / 20, 3 / 20, 3 / 20, 4 / 10, 1 / 10]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fin.sum_univ_six, Matrix.cons_val]
    norm_num
  let P : Measure (Fin 6) := finiteLaw w
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_finiteLaw hw0 hw1
  let A : Menu (Fin 3) := ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩
  let B : Menu (Fin 3) := ⟨{0, 1}, Finset.insert_nonempty _ _⟩
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : (t : ℝ) = 1 / 2 := rfl
  let a : Fin 6 → Fin 2 → ℕ := ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  let b : Fin 6 → Fin 3 → ℕ :=
    ![![2, 1, 0], ![1, 2, 0], ![1, 0, 2], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0]]
  let v : Fin 6 → Fin 2 × Menu (Fin 3) → ℝ := fun i x => a i x.1
  let U₁ : Fin 6 → SimpleLottery (Fin 2 × Menu (Fin 3)) → ℝ := fun i r => r.expect (v i)
  let U₂ : Fin 6 → Fin 2 → Fin 3 → ℝ := fun i _ y => b i y
  let s₁ : SimpleLottery (Fin 2 × Menu (Fin 3)) := SimpleLottery.sure (0, A)
  let s₂ : SimpleLottery (Fin 2 × Menu (Fin 3)) := SimpleLottery.sure (1, B)
  let l := SimpleLottery.mix t s₁ s₂
  have u₁ : ∀ i, U₁ i s₁ = a i 0 := fun i => SimpleLottery.expect_sure _ _
  have u₂ : ∀ i, U₁ i s₂ = a i 1 := fun i => SimpleLottery.expect_sure _ _
  have ul : ∀ i, U₁ i l = 1 / 2 := fun i => by
    have h1 : U₁ i l = t * U₁ i s₁ + (1 - t) * U₁ i s₂ := SimpleLottery.expect_mix _ _ _ _
    rw [h1, u₁, u₂, ht]
    fin_cases i <;> norm_num [a]
  have ha : ∀ i, a i 0 ≠ a i 1 := by decide
  have ha2 : ∀ i, (a i 1 : ℝ) ≠ 1 / 2 := fun i => by fin_cases i <;> norm_num [a]
  have hb : ∀ i, Function.Injective (b i) := by decide
  have hU₂ : ∀ i z, Function.Injective (U₂ i z) := fun i _ x y hxy => hb i (Nat.cast_injective hxy)
  let ρ₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) →
    SimpleLottery (Fin 2 × Menu (Fin 3)) → ℝ := fun A₁ p₁ => P.real (argmaxEvent U₁ A₁ p₁)
  let ρ₂ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))) →
      SimpleLottery (Fin 2 × Menu (Fin 3)) → Fin 2 → Menu (Fin 3) → Fin 3 → ℝ :=
    fun A₁ p₁ z A₂ p₂ => (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
      (argmaxEvent (fun ω => U₂ ω z) A₂.1 p₂)
  have hrep : TreeRep {{s₁, s₂}, {l, s₂}} P U₁ U₂ ρ₁ ρ₂ := by
    refine ⟨hP, measurable_of_countable _, fun _ => measurable_of_countable _, fun A₁ hA₁ =>
      Filter.Eventually.of_forall fun i => ?_, fun _ _ _ _ z _ _ =>
        Filter.Eventually.of_forall fun i => (hU₂ i z).injOn, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    rcases hA₁ with rfl | hA₁
    · rw [Finset.coe_pair]
      refine (Set.injOn_pair (f := U₁ i)).2 fun he => absurd ?_ (ha i)
      rw [u₁, u₂] at he
      exact Nat.cast_injective he
    · rw [Set.mem_singleton_iff.1 hA₁, Finset.coe_pair]
      refine (Set.injOn_pair (f := U₁ i)).2 fun he => absurd ?_ (ha2 i)
      rw [ul, u₂] at he
      exact he.symm
  have N₁ : argmaxEvent U₁ {s₁, s₂} s₁ = {i | a i 1 ≤ a i 0} := by
    ext i
    simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, le_refl, true_and, u₁, u₂, Nat.cast_le]
  have N₂ : argmaxEvent U₁ {s₁, s₂} s₂ = {i | a i 0 ≤ a i 1} := by
    ext i
    simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, le_refl, and_true, u₁, u₂, Nat.cast_le]
  have Nl : argmaxEvent U₁ {l, s₂} l = {i | a i 1 ≤ a i 0} :=
    (example_7_20_same_event v (by rw [ht]; norm_num) s₁ s₂).trans N₁
  have M : ∀ (z : Fin 2) (C : Menu (Fin 3)) (y : Fin 3),
      argmaxEvent (fun ω => U₂ ω z) C.1 y = {i | ∀ x ∈ C.1, b i x ≤ b i y} := by
    intro z C y
    ext i
    simp only [argmaxEvent, U₂, Set.mem_ofPred_eq, Nat.cast_le]
  have hc : ∀ (p q : Fin 6 → Prop) [DecidablePred p] [DecidablePred q],
      (ProbabilityTheory.cond P {i | p i}).real {i | q i} =
        (∑ i with p i ∧ q i, w i) / ∑ i with p i, w i := by
    intro p q _ _
    rw [measureReal_def, ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, ← finiteLaw_real_setOf hw0,
      ← finiteLaw_real_setOf hw0]
    rfl
  have f₁ : ∑ i with a i 1 ≤ a i 0, w i = 1 / 2 := by
    refine (Finset.sum_congr (s₂ := {0, 1, 2, 3}) (by decide) fun _ _ => rfl).trans ?_
    simp [w]
    norm_num
  have f₂ : ∑ i with a i 0 ≤ a i 1, w i = 1 / 2 := by
    refine (Finset.sum_congr (s₂ := {4, 5}) (by decide) fun _ _ => rfl).trans ?_
    simp [w]
    norm_num
  have g : ∀ (A₁ : Finset (SimpleLottery (Fin 2 × Menu (Fin 3))))
      (p₁ : SimpleLottery (Fin 2 × Menu (Fin 3))) (z : Fin 2) (C : Menu (Fin 3)) (y : Fin 3)
      (p : Fin 6 → Prop) [DecidablePred p] (T : Finset (Fin 6)) (x : ℝ),
      argmaxEvent U₁ A₁ p₁ = {i | p i} → ∑ i with p i, w i = 1 / 2 →
      (Finset.univ.filter fun i => p i ∧ ∀ x ∈ C.1, b i x ≤ b i y) = T → ∑ i ∈ T, w i = x / 2 →
        ρ₂ A₁ p₁ z C y = x := by
    intro A₁ p₁ z C y p _ T x h1 h2 h3 h4
    change (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ p₁)).real
      (argmaxEvent (fun ω => U₂ ω z) C.1 y) = x
    rw [h1, M z, hc, h2, h3, h4]
    ring
  refine ⟨P, v, U₂, ρ₁, ρ₂, A, B, t, s₁, s₂, l, inferInstance, rfl, rfl, by rw [ht]; norm_num,
    by rw [ht]; norm_num, rfl, rfl, rfl, hrep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change P.real (argmaxEvent U₁ {s₁, s₂} s₁) = _
    rw [N₁, finiteLaw_real_setOf hw0, f₁]
  · exact g _ _ 0 A _ _ {0} _ N₁ f₁ (by decide) ((Finset.sum_singleton _ _).trans
      (by norm_num [w]))
  · exact g _ _ 0 A _ _ {1} _ N₁ f₁ (by decide) ((Finset.sum_singleton _ _).trans
      (by norm_num [w]))
  · exact g _ _ 0 A _ _ {2, 3} _ N₁ f₁ (by decide) ((Finset.sum_pair (by decide)).trans
      (by norm_num [w]))
  · exact g _ _ 1 B _ _ {4} _ N₂ f₂ (by decide) ((Finset.sum_singleton _ _).trans
      (by simp only [w, Matrix.cons_val]; norm_num))
  · exact g _ _ 1 B _ _ {5} _ N₂ f₂ (by decide) ((Finset.sum_singleton _ _).trans
      (by simp only [w, Matrix.cons_val]; norm_num))
  · exact g _ _ 1 B _ _ {0, 2} _ Nl f₁ (by decide) ((Finset.sum_pair (by decide)).trans
      (by norm_num [w]))

end Strzalecki.DynamicChoice
