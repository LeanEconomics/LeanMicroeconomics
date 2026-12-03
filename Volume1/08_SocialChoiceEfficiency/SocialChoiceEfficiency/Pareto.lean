/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.StrictPreference
import Mathlib.Order.Preorder.Finite

/-!
# Pareto dominance and efficient states

Kreps I, Definition 8.6, Propositions 8.7–8.9, pp. 175–178, and Problem 8.4.
Nonempty feasible sets are explicit in the finite existence theorem.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*}

/-- **Definition 8.6**, all households weakly improve and at least one strictly improves. -/
def ParetoDominates (p : H → X → X → Prop) (x y : X) : Prop :=
  (∀ h, p h x y) ∧ ∃ h, Strict (p h) x y

/-- **Definition 8.6**, every household strictly improves. -/
def StrictlyParetoDominates (p : H → X → X → Prop) (x y : X) : Prop :=
  ∀ h, Strict (p h) x y

/-- **Definition 8.6**, feasibility and absence of a feasible Pareto improvement. -/
def ParetoEfficient (p : H → X → X → Prop) (A : Set X) (x : X) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, ¬ParetoDominates p y x

/-- The Pareto frontier consists of all efficient feasible states. -/
def ParetoFrontier (p : H → X → X → Prop) (A : Set X) : Set X :=
  {x | ParetoEfficient p A x}

/-- **Proposition 8.7**, transitivity of Pareto superiority. -/
theorem paretoDominates_trans {p : H → X → X → Prop} (ht : ∀ h, TransitivePref (p h))
    {x y z : X} (hxy : ParetoDominates p x y) (hyz : ParetoDominates p y z) :
    ParetoDominates p x z := by
  obtain ⟨i, hi⟩ := hxy.2
  exact ⟨fun h => ht h x y z (hxy.1 h) (hyz.1 h),
    i, strict_weak_trans (ht i) hi (hyz.1 i)⟩

/-- **Proposition 8.7**, asymmetry of Pareto superiority. -/
theorem paretoDominates_asymm {p : H → X → X → Prop} {x y : X}
    (hxy : ParetoDominates p x y) : ¬ParetoDominates p y x := by
  obtain ⟨i, hi⟩ := hxy.2
  exact fun hyx => hi.2 (hyx.1 i)

/-- **Proposition 8.7**, transitivity of strict Pareto superiority. -/
theorem strictlyParetoDominates_trans {p : H → X → X → Prop}
    (ht : ∀ h, TransitivePref (p h)) {x y z : X}
    (hxy : StrictlyParetoDominates p x y) (hyz : StrictlyParetoDominates p y z) :
    StrictlyParetoDominates p x z :=
  fun h => proposition_1_9h (ht h) x y z (hxy h) (hyz h)

/-- **Proposition 8.7**, strict superiority implies Pareto superiority for a nonempty society. -/
theorem strictlyParetoDominates_paretoDominates [Nonempty H]
    {p : H → X → X → Prop} {x y : X} (hxy : StrictlyParetoDominates p x y) :
    ParetoDominates p x y := ⟨fun h => (hxy h).1, ⟨Classical.arbitrary H, hxy _⟩⟩

/-- **Proposition 8.7**, strict Pareto superiority is asymmetric. -/
theorem strictlyParetoDominates_asymm [Nonempty H]
    {p : H → X → X → Prop} {x y : X} (hxy : StrictlyParetoDominates p x y) :
    ¬StrictlyParetoDominates p y x := fun hyx =>
  paretoDominates_asymm (strictlyParetoDominates_paretoDominates hxy)
    (strictlyParetoDominates_paretoDominates hyx)

/-- **Proposition 8.8(a)**, a finite nonempty menu has an efficient point. -/
theorem proposition_8_8_finite {p : H → X → X → Prop} (hr : ∀ h, Rational (p h))
    {A : Set X} (hA : A.Finite) (hne : A.Nonempty) : (ParetoFrontier p A).Nonempty := by
  let : LE X := ⟨fun x y => ∀ h, p h y x⟩
  let : IsTrans X (· ≤ ·) := ⟨fun x y z hxy hyz h =>
    (hr h).2 z y x (hyz h) (hxy h)⟩
  obtain ⟨x, hx, hmax⟩ := hA.exists_maximal hne
  refine ⟨x, hx, fun y hy hdom => ?_⟩
  obtain ⟨i, hi⟩ := hdom.2
  exact hi.2 (hmax hy hdom.1 i)

/-- A utility imputation records each household's utility at the social state. -/
def UtilityImputation (u : H → X → ℝ) (x : X) : H → ℝ := fun h => u h x

/-- Utility representations translate Pareto dominance to coordinatewise improvement. -/
theorem paretoDominates_utility_iff (u : H → X → ℝ) (x y : X) :
    ParetoDominates (fun h => UtilityPref (u h)) x y ↔
      (∀ h, u h y ≤ u h x) ∧ ∃ h, u h y < u h x := by
  simp only [ParetoDominates, Strict, UtilityPref, not_le]
  constructor
  · rintro ⟨hw, i, -, hi⟩
    exact ⟨hw, i, hi⟩
  · rintro ⟨hw, i, hi⟩
    exact ⟨hw, i, hi.le, hi⟩

/-- **Proposition 8.9**, maximizing any strictly increasing welfare functional is efficient. -/
theorem proposition_8_9 {u : H → X → ℝ} {W : (H → ℝ) → ℝ} (hW : StrictMono W)
    {A : Set X} {x : X} (hx : x ∈ A)
    (hmax : ∀ y ∈ A, W (UtilityImputation u y) ≤ W (UtilityImputation u x)) :
    ParetoEfficient (fun h => UtilityPref (u h)) A x := by
  refine ⟨hx, fun y hy hdom => ?_⟩
  obtain ⟨hle, i, hi⟩ := (paretoDominates_utility_iff u y x).mp hdom
  have hlt : UtilityImputation u x < UtilityImputation u y := by
    refine lt_of_le_of_ne hle ?_
    intro he
    exact (ne_of_lt hi) (congrFun he i)
  exact (not_lt_of_ge (hmax y hy)) (hW hlt)

/-- A strictly positive weighted sum of utilities is an increasing welfare functional. -/
theorem positive_weighted_sum_strictMono [Fintype H] {a : H → ℝ} (ha : ∀ h, 0 < a h) :
    StrictMono (fun v : H → ℝ => ∑ h, a h * v h) := by
  intro v w hvw
  obtain ⟨i, hi⟩ : ∃ i, v i < w i := by
    by_contra hn
    push Not at hn
    exact hvw.not_ge hn
  exact Finset.sum_lt_sum (fun h _ => mul_le_mul_of_nonneg_left (hvw.le h) (ha h).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (ha i)⟩

end Kreps.SocialChoiceEfficiency
