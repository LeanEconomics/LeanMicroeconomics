/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.Menus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Process.Filtration
import StrzaleckiMenusExpectations.DekelLipmanRustichini

/-!
# The Bellman equation

Strzalecki, *Stochastic Choice Theory*, Section 8.1 (pp. 112-114).

In period `t` the agent chooses from the set `X t`; an alternative `x` gives the payoff `flow t x`
today and the continuation menu `next t x` of alternatives in `X (t + 1)`. In the book `X t` is the
set of all pairs of a payoff and a menu; with the two maps we also cover smaller domains, such as
the simple domain. The information of the agent is a filtration. A model with a last period is
included: after the last period there is one alternative with utility zero.

* `BellmanRep` is Definition 8.1.
* `claim_8_1_discount_not_identified` and `claim_8_1_stationary` are footnote 2: the discount factor
  is not identified, but it is under stationarity. For the second statement the choices must be rich
  enough: with lotteries over two or more prizes it holds, with two prizes and no lotteries it is
  false (`claim_8_1_stationary_printed_false`).
* `claim_8_1_simple_domain`: on the simple domain the equation holds vacuously (p. 113).
* `claim_8_1_flexibility`: preference for flexibility (p. 113).
* `example_8_2`, `example_8_2_jensen`, `example_8_2_bellman`, `example_8_2_strict`: the trip of
  Example 8.2, with the two proofs of the book.
-/

namespace Strzalecki.MenusExpectations

open MeasureTheory Kreps.DynamicChoice

universe u

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X Z : ℕ → Type*}

/-! ### The maximum over a menu -/

theorem integrable_menuValue {Y : Type*} {P : Measure Ω} {V : Ω → Y → ℝ} (A : Menu Y)
    (h : ∀ x ∈ A.1, Integrable (fun ω => V ω x) P) :
    Integrable (fun ω => menuValue (V ω) A) P := by
  have h1 : (fun ω => menuValue (V ω) A) = A.1.sup' A.2 fun x ω => V ω x := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [h1]
  exact Finset.sup'_induction A.2 (fun x ω => V ω x) (p := fun f => Integrable f P)
    (fun f hf g hg => Integrable.sup hf hg) h

theorem menuValue_const_mul {Y : Type*} {c : ℝ} (hc : 0 ≤ c) (V : Y → ℝ) (A : Menu Y) :
    menuValue (fun x => c * V x) A = c * menuValue V A := by
  obtain ⟨x, hx, h⟩ := menuValue_attained V A
  refine le_antisymm (Finset.sup'_le _ _ fun y hy =>
    mul_le_mul_of_nonneg_left (Finset.le_sup' V hy) hc) ?_
  rw [h]
  exact Finset.le_sup' (fun x => c * V x) hx

/-! ### Definition 8.1 -/

variable (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (flow : ∀ t, X t → Z t)
  (next : ∀ t, X t → Menu (X (t + 1))) (u : ∀ t, Ω → Z t → ℝ) (U : ∀ t, Ω → X t → ℝ) (δ : ℝ) in
/-- **Definition 8.1** (Strzalecki, p. 112): the random utilities `U t` satisfy the **Bellman
equation** with the random flow utilities `u t` and the discount factor `δ ∈ [0, 1]`:
`U_t(z_t, A_{t+1}) = u_t(z_t) + δ E[max_{x ∈ A_{t+1}} U_{t+1}(x) | ℱ_t]` almost surely. The
utilities of period `t` depend only on the information of period `t` and are integrable. -/
structure BellmanRep : Prop where
  discount_nonneg : 0 ≤ δ
  discount_le_one : δ ≤ 1
  adapted_flow : ∀ t z, StronglyMeasurable[ℱ t] fun ω => u t ω z
  adapted : ∀ t x, StronglyMeasurable[ℱ t] fun ω => U t ω x
  integrable : ∀ t x, Integrable (fun ω => U t ω x) P
  bellman : ∀ t x, (fun ω => U t ω x) =ᵐ[P] fun ω =>
    u t ω (flow t x) + δ * (P[fun ω => menuValue (U (t + 1) ω) (next t x) | ℱ t]) ω

variable {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {flow : ∀ t, X t → Z t}
  {next : ∀ t, X t → Menu (X (t + 1))} {u : ∀ t, Ω → Z t → ℝ} {U : ∀ t, Ω → X t → ℝ} {δ : ℝ}

theorem BellmanRep.integrable_menu (h : BellmanRep P ℱ flow next u U δ) (t : ℕ)
    (A : Menu (X t)) : Integrable (fun ω => menuValue (U t ω) A) P :=
  integrable_menuValue A fun x _ => h.integrable t x

/-- **Preference for flexibility** (Strzalecki, p. 113): with the same payoff today, a larger
continuation menu is weakly better, almost surely. -/
theorem claim_8_1_flexibility (h : BellmanRep P ℱ flow next u U δ) {t : ℕ} {x y : X t}
    (hz : flow t x = flow t y) (hA : (next t y).1 ⊆ (next t x).1) :
    ∀ᵐ ω ∂P, U t ω y ≤ U t ω x := by
  have h1 := condExp_mono (m := ℱ t) (h.integrable_menu (t + 1) (next t y))
    (h.integrable_menu (t + 1) (next t x))
    (Filter.Eventually.of_forall fun ω => menuValue_mono (U (t + 1) ω) hA)
  filter_upwards [h1, h.bellman t x, h.bellman t y] with ω h2 h3 h4
  rw [h3, h4, hz]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h2 h.discount_nonneg) _

/-- **The simple domain** (Strzalecki, p. 113): if the agent cannot affect the continuation menu,
which is a fixed menu `A (t + 1)`, then all adapted and integrable random utilities satisfy the
Bellman equation, with every discount factor. -/
theorem claim_8_1_simple_domain (A : ∀ t, Menu (X t))
    (h1 : ∀ t x, StronglyMeasurable[ℱ t] fun ω => U t ω x)
    (h2 : ∀ t x, Integrable (fun ω => U t ω x) P) (h3 : 0 ≤ δ) (h4 : δ ≤ 1) :
    ∃ u : ∀ t, Ω → X t → ℝ,
      BellmanRep P ℱ (fun _ x => x) (fun t _ => A (t + 1)) u U δ := by
  refine ⟨fun t ω x => U t ω x -
    δ * (P[fun ω => menuValue (U (t + 1) ω) (A (t + 1)) | ℱ t]) ω, h3, h4, fun t x => ?_, h1, h2,
      fun t x => Filter.Eventually.of_forall fun ω => ?_⟩
  · exact (h1 t x).sub (stronglyMeasurable_condExp.const_mul δ)
  · exact (sub_add_cancel _ _).symm

/-- **The discount factor is not identified** (Strzalecki, p. 112, footnote 2): the utilities
`(δ / δ') ^ t U_t`, which represent the same choices in every period, satisfy the Bellman equation
with the discount factor `δ'`, for every `δ' ∈ (0, 1]`. -/
theorem claim_8_1_discount_not_identified (h : BellmanRep P ℱ flow next u U δ) (hδ : 0 < δ)
    {δ' : ℝ} (h0 : 0 < δ') (h1 : δ' ≤ 1) :
    BellmanRep P ℱ flow next (fun t ω z => (δ / δ') ^ t * u t ω z)
        (fun t ω x => (δ / δ') ^ t * U t ω x) δ' ∧
      ∀ t ω x y, (δ / δ') ^ t * U t ω x ≤ (δ / δ') ^ t * U t ω y ↔ U t ω x ≤ U t ω y := by
  have hc : ∀ t, 0 < (δ / δ') ^ t := fun t => pow_pos (div_pos hδ h0) t
  refine ⟨⟨h0.le, h1, fun t z => (h.adapted_flow t z).const_mul _, fun t x =>
    (h.adapted t x).const_mul _, fun t x => (h.integrable t x).const_mul _, fun t x => ?_⟩,
      fun t ω x y => mul_le_mul_iff_right₀ (hc t)⟩
  have h2 : (fun ω => menuValue (fun y => (δ / δ') ^ (t + 1) * U (t + 1) ω y) (next t x)) =
      (δ / δ') ^ (t + 1) • fun ω => menuValue (U (t + 1) ω) (next t x) := by
    funext ω
    exact menuValue_const_mul (hc _).le _ _
  rw [h2]
  filter_upwards [h.bellman t x, condExp_smul (μ := P) ((δ / δ') ^ (t + 1))
    (fun ω => menuValue (U (t + 1) ω) (next t x)) (ℱ t)] with ω h3 h4
  rw [h3, h4, Pi.smul_apply, smul_eq_mul, pow_succ]
  field_simp

/-! ### Stationarity -/

open StochasticRisk in
/-- **The discount factor is identified under stationarity** (Strzalecki, p. 112, footnote 2). In
the deterministic two-period case with lotteries, the Bellman equation with the time-invariant flow
utility gives the utility `E u(p) + δ E u(q)` of the lottery `p` today and `q` tomorrow. If two such
utilities with nonconstant `u` represent the same preference, then the discount factors are
equal. -/
theorem claim_8_1_stationary {Y : Type u} [Finite Y] {v v' : Y → ℝ} {δ δ' : ℝ}
    (hv : ∃ x y, v x ≠ v y) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h0' : 0 ≤ δ') (h1' : δ' ≤ 1)
    (h : ∀ p q p' q' : Lottery Y, EU v p' + δ * EU v q' ≤ EU v p + δ * EU v q ↔
      EU v' p' + δ' * EU v' q' ≤ EU v' p + δ' * EU v' q) : δ = δ' := by
  have _ := Fintype.ofFinite Y
  obtain ⟨x, y, hxy⟩ : ∃ x y, v x < v y := by
    obtain ⟨x, y, hxy⟩ := hv
    rcases lt_or_gt_of_ne hxy with h2 | h2
    exacts [⟨x, y, h2⟩, ⟨y, x, h2⟩]
  have : Nonempty Y := ⟨x⟩
  have h2 : prefOf (EU v) = prefOf (EU v') := by
    funext p q
    have h3 := h p (pointMass x) q (pointMass x)
    rw [add_le_add_iff_right, add_le_add_iff_right] at h3
    exact propext h3
  obtain ⟨c, hc, d, hcd⟩ := prefOf_eq_iff_affine.1 h2
  have h3 : ∀ p : Lottery Y, EU v' p = c * EU v p + d := fun p => by
    rw [show v' = fun z => c * v z + d from funext hcd, EU_affine]
  have hD : 0 < v y - v x := sub_pos.2 hxy
  -- compare a better lottery today with a better prize tomorrow
  have key : ∀ s : unitInterval, (s : ℝ) ≤ δ ↔ (s : ℝ) ≤ δ' := by
    intro s
    have h4 := h (pointMass x) (pointMass y) (mix s (pointMass y) (pointMass x)) (pointMass x)
    simp only [h3, EU_mix, EU_pointMass] at h4
    have h5 : ∀ e : ℝ, (s : ℝ) * v y + (1 - s) * v x + e * v x ≤ v x + e * v y ↔ (s : ℝ) ≤ e :=
      fun e => by
        rw [← sub_nonneg, show v x + e * v y - ((s : ℝ) * v y + (1 - s) * v x + e * v x) =
          (e - s) * (v y - v x) by ring, mul_nonneg_iff_of_pos_right hD, sub_nonneg]
    rw [h5] at h4
    refine h4.trans ?_
    rw [← sub_nonneg, show c * v x + d + δ' * (c * v y + d) -
      (c * ((s : ℝ) * v y + (1 - s) * v x) + d + δ' * (c * v x + d)) =
        c * ((δ' - s) * (v y - v x)) by ring, mul_nonneg_iff_of_pos_left hc,
      mul_nonneg_iff_of_pos_right hD, sub_nonneg]
  exact le_antisymm ((key ⟨δ, h0, h1⟩).1 le_rfl) ((key ⟨δ', h0', h1'⟩).2 le_rfl)

/-- **Stationarity alone does not identify the discount factor** (Strzalecki, p. 112, footnote 2):
with two prizes and no lotteries, the time-invariant flow utility `(1, 0)` gives the same ranking of
the pairs of a prize today and a prize tomorrow for `δ = 1 / 3` and `δ = 1 / 2`. -/
theorem claim_8_1_stationary_printed_false : ∃ v : Bool → ℝ, v true ≠ v false ∧
    ∀ z₁ z₂ z₁' z₂', v z₁' + 1 / 3 * v z₂' ≤ v z₁ + 1 / 3 * v z₂ ↔
      v z₁' + 1 / 2 * v z₂' ≤ v z₁ + 1 / 2 * v z₂ := by
  refine ⟨fun z => if z then 1 else 0, by simp, ?_⟩
  intro z₁ z₂ z₁' z₂'
  cases z₁ <;> cases z₂ <;> cases z₁' <;> cases z₂' <;> norm_num

/-! ### Example 8.2 -/

/-- **Example 8.2 (sun glasses and rain coat)** (Strzalecki, p. 113), by monotonicity of the
conditional expectation: packing both items is at least as good as packing one of them. Here `v` is
the utility on Saturday and `m` is the information on Friday. -/
theorem example_8_2 {P : Measure Ω} {m : MeasurableSpace Ω} {v : Ω → Bool → ℝ}
    (hv : ∀ x, Integrable (fun ω => v ω x) P) : ∀ᵐ ω ∂P,
      max ((P[fun ω => v ω true | m]) ω) ((P[fun ω => v ω false | m]) ω) ≤
        (P[fun ω => max (v ω true) (v ω false) | m]) ω := by
  have hi : Integrable (fun ω => max (v ω true) (v ω false)) P := (hv true).sup (hv false)
  filter_upwards [condExp_mono (m := m) (hv true) hi
    (Filter.Eventually.of_forall fun ω => le_max_left _ _), condExp_mono (m := m) (hv false) hi
      (Filter.Eventually.of_forall fun ω => le_max_right _ _)] with ω h1 h2
  exact max_le h1 h2

/-- **Example 8.2 by the conditional Jensen inequality** (Strzalecki, p. 114), for the convex
function `max`. -/
theorem example_8_2_jensen {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {v : Ω → Bool → ℝ} (hv : ∀ x, Integrable (fun ω => v ω x) P) : ∀ᵐ ω ∂P,
      max ((P[fun ω => v ω true | m]) ω) ((P[fun ω => v ω false | m]) ω) ≤
        (P[fun ω => max (v ω true) (v ω false) | m]) ω := by
  have hi : Integrable (fun ω => max (v ω true) (v ω false)) P := (hv true).sup (hv false)
  have hconv : ConvexOn ℝ Set.univ fun w : Bool → ℝ => max (w true) (w false) :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true).convexOn convex_univ).sup
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false).convexOn convex_univ)
  have hi' : Integrable v P := Integrable.of_eval hv
  have h1 := hconv.map_condExp_le_of_finiteDimensional hm hi' hi
  have h2 : ∀ b, (fun ω => (P[v | m]) ω b) =ᵐ[P] P[fun ω => v ω b | m] := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) b).comp_condExp_comm hi'
  filter_upwards [h1, h2 true, h2 false] with ω h3 h4 h5
  rw [← h4, ← h5]
  exact h3

/-- The alternatives of the trip: menus on Friday, items on Saturday, and nothing afterwards. -/
abbrev TripAlt : ℕ → Type
  | 0 => Menu Bool
  | 1 => Bool
  | _ + 2 => Unit

/-- The menu that is available after each decision of the trip. -/
def tripNext : ∀ t, TripAlt t → Menu (TripAlt (t + 1))
  | 0 => fun A => A
  | 1 => fun _ => ⟨{()}, Finset.singleton_nonempty _⟩
  | _ + 2 => fun _ => ⟨{()}, Finset.singleton_nonempty _⟩

/-- The information of the trip: `m` on Friday and everything from Saturday on. -/
def tripFiltration {m : MeasurableSpace Ω} (hm : m ≤ mΩ) : Filtration ℕ mΩ where
  seq t := if t = 0 then m else mΩ
  mono' s t hst := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · by_cases ht : t = 0
      · rw [ht]
      · simpa [ht] using hm
    · simp [hs.ne', (hs.trans_le hst).ne']
  le' t := by
    by_cases ht : t = 0
    · simpa [ht] using hm
    · simp [ht]

/-- The flow utility of the trip: zero except for the utility `v` of the item on Saturday. -/
def tripFlow (v : Ω → Bool → ℝ) : ∀ t, Ω → TripAlt t → ℝ
  | 0 => fun _ _ => 0
  | 1 => v
  | _ + 2 => fun _ _ => 0

/-- The utility of the trip: on Friday a menu has the conditional expectation of the utility of its
best item. -/
noncomputable def tripUtility (P : Measure Ω) (m : MeasurableSpace Ω) (v : Ω → Bool → ℝ) :
    ∀ t, Ω → TripAlt t → ℝ
  | 0 => fun ω A => (P[fun ω => menuValue (v ω) A | m]) ω
  | 1 => v
  | _ + 2 => fun _ _ => 0

/-- **Example 8.2 is an instance of the Bellman equation** (Strzalecki, p. 113) with `δ = 1`: the
values of the bags are `E[v(g) | ω₁]`, `E[v(c) | ω₁]` and `E[max {v(g), v(c)} | ω₁]`. -/
theorem example_8_2_bellman (P : Measure Ω) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Bool → ℝ} (hv : ∀ x, StronglyMeasurable[mΩ] fun ω => v ω x)
    (hi : ∀ x, Integrable (fun ω => v ω x) P) :
    BellmanRep P (tripFiltration hm) (fun _ x => x) tripNext (tripFlow v)
      (tripUtility P m v) 1 := by
  have h0 : menuValue (fun _ : Unit => (0 : ℝ)) ⟨{()}, Finset.singleton_nonempty _⟩ = 0 :=
    Finset.sup'_const _ 0
  refine ⟨zero_le_one, le_rfl, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | t) z
    exacts [stronglyMeasurable_const, hv z, stronglyMeasurable_const]
  · rintro (_ | _ | t) x
    exacts [stronglyMeasurable_condExp, hv x, stronglyMeasurable_const]
  · rintro (_ | _ | t) x
    exacts [integrable_condExp, hi x, integrable_zero _ _ _]
  · rintro (_ | _ | t) x
    · refine Filter.Eventually.of_forall fun ω => ?_
      change _ = 0 + 1 * _
      rw [zero_add, one_mul]
      rfl
    · refine Filter.Eventually.of_forall fun ω => ?_
      change v ω x = v ω x + 1 * (P[fun _ => menuValue (fun _ : Unit => (0 : ℝ)) _ | _]) ω
      rw [tripNext, h0, condExp_fun_zero]
      simp
    · refine Filter.Eventually.of_forall fun ω => ?_
      change (0 : ℝ) = 0 + 1 * (P[fun _ => menuValue (fun _ : Unit => (0 : ℝ)) _ | _]) ω
      rw [tripNext, h0, condExp_fun_zero]
      simp

/-- **Example 8.2 with numbers**: if on Friday nothing is known, the two kinds of weather are
equally likely and an item is worth `1` in its weather and `0` otherwise, then each single item is
worth `1 / 2` and the bag with both items is worth `1`. -/
theorem example_8_2_strict : ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
    (v : Bool → Bool → ℝ), ∀ ω, (∀ x, (P[fun ω => v ω x | ⊥]) ω = 1 / 2) ∧
      (P[fun ω => max (v ω true) (v ω false) | ⊥]) ω = 1 := by
  have hc : ∀ _s : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hP := isProbabilityMeasure_finMeasure hc (by norm_num)
  refine ⟨finMeasure fun _ => 1 / 2, hP, fun ω x => if x = ω then 1 else 0, fun ω => ⟨fun x => ?_,
    ?_⟩⟩
  · rw [condExp_bot, integral_finMeasure hc, Fintype.sum_bool]
    cases x <;> norm_num
  · rw [condExp_bot, integral_finMeasure hc, Fintype.sum_bool]
    norm_num

end Strzalecki.MenusExpectations
