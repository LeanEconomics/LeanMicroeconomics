/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.AxiomClaims
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# State-dependent utility

Gilboa, Section 13.2, pp. 179-183: the critique of P3 and P4 and formula (22).

* `claim_13_2_order_on_outcomes`, `claim_13_2_P3_independence`, `claim_13_2_P4_independence`: P2
  gives every event an order on outcomes; P3 says that it does not depend on the event, and P4 that
  the order on events does not depend on the prizes.
* `claim_13_2_swimsuit`: the swimsuit and the umbrella violate P3 and P4, but not P1 and P2.
* `claim_13_2_P4_violation` and `claim_13_2_matching_no_violation`: which preferences between the
  two sure outcomes make the bets of the text contradict P4.
* `claim_13_2_rescaling`, `claim_13_2_any_prior`: in the state-dependent model the probability is
  determined up to its zero events.
* `claim_13_2_zero_events`: these agree if the utility is not constant in any state;
  `claim_13_2_zero_events_printed_false` shows that they need not agree otherwise.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {r : (S → X) → (S → X) → Prop}

/-! ### P3 and P4 as independence -/

/-- The order on outcomes that the event `A` defines (Gilboa, p. 180): `x ≿_A y` iff
`f_A^x ≿ f_A^y` for some act `f`. -/
def outcomeOrder (r : (S → X) → (S → X) → Prop) (A : Set S) (x y : X) : Prop :=
  ∃ f, r (splice f (constAct S x) A) (splice f (constAct S y) A)

/-- **The order defined by an event** (Gilboa, p. 180): under P1 and P2 the choice of the act does
not matter, the relation is complete and transitive, and its strict part is also given by one
act. -/
theorem claim_13_2_order_on_outcomes (h1 : AxiomP1 r) (h2 : AxiomP2 r) (A : Set S) :
    (∀ x y, outcomeOrder r A x y ↔
      ∀ f, r (splice f (constAct S x) A) (splice f (constAct S y) A)) ∧
    IsPreference (outcomeOrder r A) ∧
    ∀ x y, StrictPart (outcomeOrder r A) x y ↔
      ∃ f, StrictPart r (splice f (constAct S x) A) (splice f (constAct S y) A) := by
  have key : ∀ x y f, outcomeOrder r A x y ↔
      r (splice f (constAct S x) A) (splice f (constAct S y) A) := fun x y f =>
    ⟨fun ⟨k, hk⟩ => (condPref_iff_splice h2 A _ _ k).2 hk f, fun h => ⟨f, h⟩⟩
  refine ⟨fun x y => ⟨fun h f => (key x y f).1 h, fun h => ⟨_, h (constAct S x)⟩⟩,
    ⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩, fun x y => ⟨fun h => ⟨constAct S x, ?_⟩, ?_⟩⟩
  · rw [key x y (constAct S x), key y x (constAct S x)]
    exact h1.complete _ _
  · rw [key _ _ (constAct S x)] at hxy hyz ⊢
    exact h1.trans _ _ _ hxy hyz
  · exact ⟨(key _ _ _).1 h.1, fun hc => h.2 ((key _ _ _).2 hc)⟩
  · rintro ⟨f, hf⟩
    exact ⟨(key _ _ _).2 hf.1, fun hc => hf.2 ((key _ _ f).1 hc)⟩

/-- **P3 is independence of the event** (Gilboa, p. 180): under P2, P3 holds iff all events that are
not null define the same order on outcomes. -/
theorem claim_13_2_P3_independence (h2 : AxiomP2 r) : AxiomP3 r ↔
    ∀ A B : Set S, ¬ IsNullEvent r A → ¬ IsNullEvent r B → outcomeOrder r A = outcomeOrder r B := by
  have key : ∀ A x y f, outcomeOrder r A x y ↔
      r (splice f (constAct S x) A) (splice f (constAct S y) A) := fun A x y f =>
    ⟨fun ⟨k, hk⟩ => (condPref_iff_splice h2 A _ _ k).2 hk f, fun h => ⟨f, h⟩⟩
  rw [claim_11_3_P3_measurement]
  constructor
  · intro h A B hA hB
    funext x y
    rw [key A x y (constAct S x), key B x y (constAct S x)]
    exact propext (h _ A B hA hB x y)
  · intro h f A B hA hB x y
    rw [← key A, ← key B, h A B hA hB]

/-- **P4 is independence of the prizes** (Gilboa, p. 180): P4 holds iff all pairs of outcomes
`x ≻ y` define the same relation on events. -/
theorem claim_13_2_P4_independence : AxiomP4 r ↔ ∀ x y z w : X,
    StrictPart r (constAct S x) (constAct S y) → StrictPart r (constAct S z) (constAct S w) →
      betRel r x y = betRel r z w :=
  ⟨fun h x y z w hxy hzw => funext fun A => funext fun B => propext (h A B x y z w hxy hzw),
    fun h A B x y z w hxy hzw => by
      have := congrFun (congrFun (h x y z w hxy hzw) A) B
      exact Iff.of_eq this⟩

/-- Betting on an event is betting against its complement. -/
theorem bet_compl (x y : X) (A : Set S) : bet x y Aᶜ = bet y x A :=
  (claim_11_3_splice_symm (constAct S x) (constAct S y) A).symm

/-- **The violation of P4** (Gilboa, p. 180): `x` is the swimsuit, `y` the umbrella, `A` rain and
`z ≻ w` the neutral prizes. If rain is found less likely by bets on `z` and `w`, the matched act
`x_A^y` is better than the mismatched `x_{Aᶜ}^y`, and the umbrella is better for sure, then P4
fails. -/
theorem claim_13_2_P4_violation {x y z w : X} {A : Set S}
    (hzw : StrictPart r (constAct S z) (constAct S w)) (hB : StrictPart r (bet z w Aᶜ) (bet z w A))
    (hm : StrictPart r (bet y x A) (bet y x Aᶜ))
    (hyx : StrictPart r (constAct S y) (constAct S x)) :
    ¬ AxiomP4 r := fun h4 => hB.2 ((h4 A Aᶜ y x z w hyx hzw).1 hm.1)

/-- If instead the swimsuit is better for sure, the bets of the text on these two outcomes say that
no rain is more likely than rain, in agreement with the neutral prizes: there is no contradiction.
The text leaves the preference between `x` and `y` open. -/
theorem claim_13_2_matching_no_violation {x y : X} {A : Set S}
    (hm : StrictPart r (bet y x A) (bet y x Aᶜ)) : StrictPart (betRel r x y) Aᶜ A := by
  unfold StrictPart betRel
  rw [bet_compl, ← bet_compl y x]
  exact hm

/-! ### State-dependent expected utility with finitely many states -/

/-- State-dependent expected utility, formula (22), with finitely many states. -/
def sdEU [Fintype S] (μ : S → ℝ) (u : X → S → ℝ) (f : S → X) : ℝ := ∑ i, u (f i) i * μ i

/-- The relation given by state-dependent expected utility. -/
def sdPref [Fintype S] (μ : S → ℝ) (u : X → S → ℝ) (f g : S → X) : Prop := sdEU μ u g ≤ sdEU μ u f

theorem sdPref_strict [Fintype S] {μ : S → ℝ} {u : X → S → ℝ} {f g : S → X} :
    StrictPart (sdPref μ u) f g ↔ sdEU μ u g < sdEU μ u f :=
  ⟨fun h => not_le.1 h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-- State-dependent expected utility satisfies P1 and P2. -/
theorem sdPref_p1_p2 [Fintype S] (μ : S → ℝ) (u : X → S → ℝ) :
    AxiomP1 (sdPref μ u) ∧ AxiomP2 (sdPref μ u) := by
  classical
  refine ⟨⟨fun f g => le_total _ _, fun f g k h1 h2 => le_trans h2 h1⟩, ?_⟩
  have key : ∀ (f g k k' : S → X) (A : Set S),
      sdEU μ u (splice f k Aᶜ) - sdEU μ u (splice g k Aᶜ) =
        sdEU μ u (splice f k' Aᶜ) - sdEU μ u (splice g k' Aᶜ) := by
    intro f g k k' A
    unfold sdEU
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Aᶜ
    · simp [splice_mem _ _ hi]
    · simp [splice_notMem _ _ hi]
  intro f g k k' A
  unfold sdPref
  rw [← sub_nonneg, key f g k k' A, sub_nonneg]

/-- **Swimsuit and umbrella** (Gilboa, pp. 179-180): with the states rain (`true`) and no rain and
the outcomes `0` a swimsuit, `1` an umbrella, `2` 100 dollars and `3` 0 dollars, there is a
state-dependent expected utility relation with the preferences of the text. It satisfies P1, P2
and P5, and it violates P3 and P4. -/
theorem claim_13_2_swimsuit : ∃ (μ : Bool → ℝ) (u : Fin 4 → Bool → ℝ),
    (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
      (AxiomP1 (sdPref μ u) ∧ AxiomP2 (sdPref μ u) ∧ AxiomP5 (sdPref μ u)) ∧
      -- umbrella better in rain, swimsuit better without rain
      StrictPart (outcomeOrder (sdPref μ u) {true}) 1 0 ∧
      StrictPart (outcomeOrder (sdPref μ u) {false}) 0 1 ∧
      -- bets on 100 dollars, and the matched against the mismatched act
      StrictPart (sdPref μ u) (bet 2 3 {false}) (bet 2 3 {true}) ∧
      StrictPart (sdPref μ u) (bet 1 0 {true}) (bet 1 0 {false}) ∧
      ¬ AxiomP3 (sdPref μ u) ∧ ¬ AxiomP4 (sdPref μ u) := by
  classical
  let μ : Bool → ℝ := fun i => if i then 2 / 5 else 3 / 5
  let u : Fin 4 → Bool → ℝ := fun x i => if x = 0 then (if i then 0 else 1) else
    if x = 1 then (if i then 4 else 0) else if x = 2 then 1 else 0
  have hU : ∀ f : Bool → Fin 4, sdEU μ u f =
      u (f true) true * (2 / 5) + u (f false) false * (3 / 5) := fun f => by simp [sdEU, μ]
  obtain ⟨h1, h2⟩ := sdPref_p1_p2 μ u
  have hst : ∀ f g : Bool → Fin 4, u (g true) true * (2 / 5) + u (g false) false * (3 / 5) <
      u (f true) true * (2 / 5) + u (f false) false * (3 / 5) → StrictPart (sdPref μ u) f g :=
    fun f g h => sdPref_strict.2 (by rwa [hU, hU])
  have ho := claim_13_2_order_on_outcomes h1 h2
  have a1 : StrictPart (outcomeOrder (sdPref μ u) {true}) 1 0 :=
    ((ho {true}).2.2 1 0).2 ⟨constAct Bool 0, hst _ _ (by norm_num [splice, constAct, u])⟩
  have a2 : StrictPart (outcomeOrder (sdPref μ u) {false}) 0 1 :=
    ((ho {false}).2.2 0 1).2 ⟨constAct Bool 0, hst _ _ (by norm_num [splice, constAct, u])⟩
  have a3 : StrictPart (sdPref μ u) (bet 2 3 {false}) (bet 2 3 {true}) :=
    hst _ _ (by norm_num [bet, splice, constAct, u])
  have a4 : StrictPart (sdPref μ u) (bet 1 0 {true}) (bet 1 0 {false}) :=
    hst _ _ (by norm_num [bet, splice, constAct, u])
  have a5 : StrictPart (sdPref μ u) (constAct Bool 1) (constAct Bool 0) :=
    hst _ _ (by norm_num [constAct, u])
  have a6 : StrictPart (sdPref μ u) (constAct Bool 2) (constAct Bool 3) :=
    hst _ _ (by norm_num [constAct, u])
  have hnull : ∀ (A : Set Bool) (x y : Fin 4), StrictPart (outcomeOrder (sdPref μ u) A) x y →
      ¬ IsNullEvent (sdPref μ u) A := fun A x y hs hN =>
    hs.2 ⟨constAct Bool x, (hN (constAct Bool y) (constAct Bool x)).1 _⟩
  refine ⟨μ, u, fun i => by cases i <;> norm_num [μ], by norm_num [μ], ⟨h1, h2, _, _, a5⟩, a1, a2,
    a3, a4, fun h3 => ?_, fun h4 => ?_⟩
  · have := (claim_13_2_P3_independence h2).1 h3 _ _ (hnull _ _ _ a1) (hnull _ _ _ a2)
    exact a2.2 (this ▸ a1.1)
  · exact a3.2 ((h4 {true} {false} 1 0 2 3 a5 a6).1 a4.1)

/-- **The probability is not unique in (22)** (Gilboa, p. 183): for all `λᵢ > 0`, dividing the
utility in state `i` by `λᵢ` and multiplying its probability by `λᵢ`, with a common factor that
makes the sum one, gives a probability and the same preferences. -/
theorem claim_13_2_rescaling [Fintype S] {μ : S → ℝ} (h0 : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (u : X → S → ℝ) {l : S → ℝ} (hl : ∀ i, 0 < l i) :
    (∀ i, 0 ≤ l i * μ i / ∑ j, l j * μ j) ∧ ∑ i, l i * μ i / ∑ j, l j * μ j = 1 ∧
      ∀ f g : S → X, sdPref (fun i => l i * μ i / ∑ j, l j * μ j) (fun x i => u x i / l i) f g ↔
        sdPref μ u f g := by
  have hD : 0 < ∑ j, l j * μ j := by
    have h1 : ∀ j ∈ Finset.univ, 0 ≤ l j * μ j := fun j _ => mul_nonneg (hl j).le (h0 j)
    refine (Finset.sum_nonneg h1).lt_of_ne fun he => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 he.symm
    have h3 : ∑ i, μ i = 0 := Finset.sum_eq_zero fun i hi =>
      (mul_eq_zero.1 (h2 i hi)).resolve_left (hl i).ne'
    rw [h3] at hs
    norm_num at hs
  refine ⟨fun i => div_nonneg (mul_nonneg (hl i).le (h0 i)) hD.le, ?_, fun f g => ?_⟩
  · rw [← Finset.sum_div, div_self hD.ne']
  · have key : ∀ f : S → X, sdEU (fun i => l i * μ i / ∑ j, l j * μ j) (fun x i => u x i / l i) f =
        sdEU μ u f / ∑ j, l j * μ j := by
      intro f
      unfold sdEU
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hl i).ne'
      field_simp
    unfold sdPref
    rw [key, key, div_le_div_iff_of_pos_right hD]

/-- **Only the zero events are determined** (Gilboa, p. 183): every probability with the same states
of probability zero represents the same preferences, with another state-dependent utility. -/
theorem claim_13_2_any_prior [Fintype S] {μ ν : S → ℝ} (hz : ∀ i, μ i = 0 ↔ ν i = 0)
    (u : X → S → ℝ) : ∃ v : X → S → ℝ, ∀ f g : S → X, sdPref ν v f g ↔ sdPref μ u f g := by
  refine ⟨fun x i => u x i * (μ i / ν i), fun f g => ?_⟩
  have key : ∀ f : S → X, sdEU ν (fun x i => u x i * (μ i / ν i)) f = sdEU μ u f := by
    intro f
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ν i = 0
    · simp [hi, (hz i).2 hi]
    · field_simp
  unfold sdPref
  rw [key, key]

/-- **The zero events agree** (Gilboa, p. 183) if neither utility is constant in any state. -/
theorem claim_13_2_zero_events [Fintype S] {μ ν : S → ℝ} {u v : X → S → ℝ}
    (hu : ∀ i, ∃ x y, u x i ≠ u y i) (hv : ∀ i, ∃ x y, v x i ≠ v y i)
    (h : ∀ f g : S → X, sdPref μ u f g ↔ sdPref ν v f g) (i : S) : μ i = 0 ↔ ν i = 0 := by
  classical
  have key : ∀ {μ ν : S → ℝ} {u v : X → S → ℝ}, (∀ i, ∃ x y, u x i ≠ u y i) →
      (∀ f g : S → X, sdPref μ u f g ↔ sdPref ν v f g) → ν i = 0 → μ i = 0 := by
    intro μ ν u v hu h hi
    obtain ⟨x, y, hxy⟩ := hu i
    have hd : ∀ (μ : S → ℝ) (u : X → S → ℝ), sdEU μ u (Function.update (constAct S x) i x) -
        sdEU μ u (Function.update (constAct S x) i y) = (u x i - u y i) * μ i := by
      intro μ u
      unfold sdEU
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [Function.update_self]
        ring
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
    have h1 := hd ν v
    rw [hi, mul_zero, sub_eq_zero] at h1
    have h2 := (h (Function.update (constAct S x) i x) (Function.update (constAct S x) i y)).2 h1.ge
    have h3 := (h (Function.update (constAct S x) i y) (Function.update (constAct S x) i x)).2 h1.le
    have h4 := hd μ u
    rw [sub_eq_zero.2 (le_antisymm h3 h2)] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left (sub_ne_zero.2 hxy)
  exact ⟨key hv fun f g => (h f g).symm, key hu h⟩

/-- **The agreement on zero events is not guaranteed in general** (against Gilboa, p. 183): if the
utility is constant in a state, the state may have probability one half in one representation and
zero in another one of the same preferences. -/
theorem claim_13_2_zero_events_printed_false : ∃ (μ ν : Bool → ℝ) (u v : Bool → Bool → ℝ),
    (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧
      (∀ f g, sdPref μ u f g ↔ sdPref ν v f g) ∧ (∃ f g, StrictPart (sdPref μ u) f g) ∧
      μ false ≠ 0 ∧ ν false = 0 := by
  let u : Bool → Bool → ℝ := fun x i => if x && i then 1 else 0
  refine ⟨fun _ => 1 / 2, fun i => if i then 1 else 0, u, u, fun _ => by norm_num, by norm_num,
    fun i => by cases i <;> norm_num, by simp, fun f g => ?_, ⟨fun _ => true, fun _ => false,
    sdPref_strict.2 (by simp [sdEU, u])⟩, by norm_num, by simp⟩
  unfold sdPref sdEU
  simp only [Fintype.sum_bool, u, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul,
    add_zero, mul_one]
  constructor <;> intro h <;> linarith

/-- **Mr. Jones** (Gilboa, p. 184): the state `true` is that his wife dies, and money is then worth
half. With probability one half for both states the acts `f` (0 if she survives, 3000 if she dies)
and `g` (1000) are equivalent, both with expected utility 750. An observer who assumes the identity
as utility in both states explains this by exactly one probability of her death, one third. -/
theorem claim_13_2_jones_indifference :
    let u : ℝ → Bool → ℝ := fun x i => if i then x / 2 else x
    let f : Bool → ℝ := fun i => if i then 3000 else 0
    let g : Bool → ℝ := fun _ => 1000
    sdEU (fun _ => 1 / 2) u f = 750 ∧ sdEU (fun _ => 1 / 2) u g = 750 ∧
      ∀ p : ℝ, sdEU (fun i => if i then p else 1 - p) (fun x _ => x) f =
        sdEU (fun i => if i then p else 1 - p) (fun x _ => x) g ↔ p = 1 / 3 := by
  refine ⟨by norm_num [sdEU], by norm_num [sdEU], fun p => ?_⟩
  simp only [sdEU, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

end Gilboa.Savage
