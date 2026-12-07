import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup
import ORPerfectInformation.Extensions
import ORStrategicGames.Examples
import MWGMarketPower.RepeatedGames
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite
import ORMixedCorrelatedEvolutionary.MixedExtension
import MWGMarketPower.FolkTheorem
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import MWGDynamicGames.Repeated
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Criteria on payoff streams (O&R §8.3, pp. 136-139)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.3 "Infinitely Repeated Games:
Definitions" (pp. 136-139): the three ways of comparing streams of payoffs. This module is pure
real analysis on streams `ℕ → ℝ`; no game appears. Book period `t = 1, 2, …` is Lean index
`t = 0, 1, …`, so the book's `δ^{t-1}` is `δ ^ t` and the book's `∑_{t=1}^T` is
`∑ t ∈ Finset.range T`.

## Contents

* **Payoff-based preferences** (p. 137): `streamRel u R` pulls a relation `R` on payoff streams
  back to outcome paths along a payoff function `u`; `PayoffBased`, `def_8_3_c` ("depends only
  on the payoff streams"). Weak separability (Def 137.1) on streams, `WeaklySeparable`, and its
  transfer to outcome paths, `streamRel_weaklySeparable`.
* **Discounting** (pp. 137-138): `discWeakPref δ` (the book's `≿`), `discPrefers δ` (its strict
  part, `def_8_3_d`), well-definedness for bounded streams (`claim_8_3_e`; for unbounded streams
  the sum may diverge, `claim_8_3_e_unbounded`), the payoff profile `discPayoff`,
  `discPayoffProfile` (`def_8_3_f`, with the sum to `∞`), `discPrefers_iff_discPayoff_lt`.
* **Limit of means** (p. 138): `lomPrefers` (the ε-form), the book's `liminf` form in `EReal`
  (`def_8_3_h`) and in `ℝ` for bounded streams (`claim_8_3_i`); `HasLoMPayoff`,
  `IsLoMPayoffProfile` (`def_8_3_j`); a stream whose averages do not converge (`claim_8_3_g`);
  LoM implies discounting for `δ` close to `1` (`claim_8_3_k`, by Abel summation); a single
  period matters under discounting but finitely many do not under LoM (`claim_8_3_l_disc`,
  `claim_8_3_l_lom`); `claim_8_3_m`.
* **Overtaking** (p. 139): `overtakes` (ε-form; the book's `liminf` form in `EReal`,
  `def_8_3_o`); `claim_8_3_p` (sensitivity to a single period).
* **The three examples** (p. 139): `claim_8_3_q`, `claim_8_3_r`, `claim_8_3_s`.
* **Order properties** (implicit in p. 139, Def 137.1): `claim_8_3_u_*`. Discounting gives a
  weakly separable, complete and (on bounded streams) transitive relation. For the limit of
  means and overtaking the weak relation "not worse" is weakly separable, and the strict
  relations are irreflexive and transitive, but neither indifference nor the weak relation is
  transitive (`claim_8_3_u_lom_counterexample`, `claim_8_3_u_overtakes_counterexample`), so these
  criteria do not define preference relations as Def 137.1 requires.

## Departures

The discounted payoff profile is printed with upper limit `T` (p. 138); it is the infinite sum.
"Payoffs lie in a bounded set" (p. 137) is an assumption on `uᵢ`, not a consequence of compact
`Aᵢ` and continuous `≿ᵢ`; it is a hypothesis (`BoundedStream`) here. See `docs/corrections.md`.
-/

namespace OR.RepeatedGames

/-! ## Bounded streams -/

/-- A payoff stream is bounded: `|v t| ≤ B` for all `t` (the premise of the claim on p. 137
that discounted sums are well defined). -/
def BoundedStream (v : ℕ → ℝ) : Prop := ∃ B, ∀ t, |v t| ≤ B

/-- The difference of two bounded streams is bounded. -/
theorem boundedStream_sub {v w : ℕ → ℝ} (hv : BoundedStream v) (hw : BoundedStream w) :
    BoundedStream (fun t => v t - w t) := by
  obtain ⟨B, hB⟩ := hv
  obtain ⟨C, hC⟩ := hw
  exact ⟨B + C, fun t => (abs_sub (v t) (w t)).trans (add_le_add (hB t) (hC t))⟩

/-- A constant stream is bounded. -/
theorem boundedStream_const (c : ℝ) : BoundedStream (fun _ => c) := ⟨|c|, fun _ => le_rfl⟩

/-- Discounted sums of a bounded stream converge for `0 ≤ δ < 1`. -/
theorem summable_disc {δ : ℝ} {v : ℕ → ℝ} (hv : BoundedStream v) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    Summable (fun t => δ ^ t * v t) := by
  obtain ⟨B, hB⟩ := hv
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left B) fun t => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB t) (pow_nonneg h0 t)

/-! ## Payoff-based preferences and weak separability -/

/-- The relation on outcome paths `ℕ → α` induced by a relation `R` on payoff streams through
the payoff function `u` (O&R p. 137: `(aᵗ) ≿*ᵢ (bᵗ)` is determined by `(uᵢ(aᵗ))`, `(uᵢ(bᵗ))`). -/
def streamRel {α : Type*} (u : α → ℝ) (R : (ℕ → ℝ) → (ℕ → ℝ) → Prop) :
    (ℕ → α) → (ℕ → α) → Prop :=
  fun a b => R (fun t => u (a t)) (fun t => u (b t))

/-- A relation on outcome paths is payoff-based for `u` if it is induced by a relation on payoff
streams. -/
def PayoffBased {α : Type*} (u : α → ℝ) (P : (ℕ → α) → (ℕ → α) → Prop) : Prop :=
  ∃ R : (ℕ → ℝ) → (ℕ → ℝ) → Prop, ∀ a b, P a b ↔ streamRel u R a b

/-- **Definition** (O&R, §8.3, p. 137). "Whether `(aᵗ) ≿*ᵢ (bᵗ)` depends only on the relation
between the corresponding sequences `(uᵢ(aᵗ))` and `(uᵢ(bᵗ))`": a relation is payoff-based iff
paths with the same payoff streams are related in the same way. -/
theorem def_8_3_c {α : Type*} (u : α → ℝ) (P : (ℕ → α) → (ℕ → α) → Prop) :
    PayoffBased u P ↔ ∀ a b a' b' : ℕ → α, (∀ t, u (a t) = u (a' t)) →
      (∀ t, u (b t) = u (b' t)) → (P a b ↔ P a' b') := by
  constructor
  · rintro ⟨R, hR⟩ a b a' b' ha hb
    rw [hR, hR]
    unfold streamRel
    have ea : (fun t => u (a t)) = fun t => u (a' t) := funext ha
    have eb : (fun t => u (b t)) = fun t => u (b' t) := funext hb
    rw [ea, eb]
  · intro h
    refine ⟨fun v w => ∃ a b : ℕ → α, (fun t => u (a t)) = v ∧ (fun t => u (b t)) = w ∧ P a b,
      fun a b => ⟨fun hab => ⟨a, b, rfl, rfl, hab⟩, ?_⟩⟩
    rintro ⟨a', b', ha, hb, hP⟩
    exact (h a' b' a b (fun t => congrFun ha t) (fun t => congrFun hb t)).1 hP

/-- Weak separability (O&R, Def 137.1, p. 137) for a relation on payoff streams: raising the
payoff of a single period never makes a stream worse. -/
def WeaklySeparable (R : (ℕ → ℝ) → (ℕ → ℝ) → Prop) : Prop :=
  ∀ (v : ℕ → ℝ) (t : ℕ) (x y : ℝ), y ≤ x → R (Function.update v t x) (Function.update v t y)

/-- **Def 137.1** (O&R, p. 137), weak separability transferred to paths: if `R` is weakly
separable on payoff streams then the induced relation on outcome paths satisfies the book's
condition: `a ≿ᵢ a'` (i.e. `u a' ≤ u a`) implies
`(a¹, …, aᵗ⁻¹, a, aᵗ⁺¹, …) ≿*ᵢ (a¹, …, aᵗ⁻¹, a', aᵗ⁺¹, …)`. -/
theorem streamRel_weaklySeparable {α : Type*} (u : α → ℝ) {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (hR : WeaklySeparable R) (a : ℕ → α) (t : ℕ) (x y : α) (hxy : u y ≤ u x) :
    streamRel u R (Function.update a t x) (Function.update a t y) := by
  have key : ∀ z, (fun s => u (Function.update a t z s)) =
      Function.update (fun s => u (a s)) t (u z) := by
    intro z
    funext s
    simp only [Function.update_apply]
    split_ifs <;> rfl
  unfold streamRel
  rw [key x, key y]
  exact hR _ t _ _ hxy

/-- The difference of two single-period updates of a stream. -/
theorem update_sub_update (v : ℕ → ℝ) (t : ℕ) (x y : ℝ) (s : ℕ) :
    Function.update v t x s - Function.update v t y s = if s = t then x - y else 0 := by
  simp only [Function.update_apply]
  split_ifs <;> ring

/-! ## Discounting -/

/-- **Discounting** (O&R, §8.3, p. 137): `(vᵗ)` is at least as good as `(wᵗ)` iff
`∑ δᵗ⁻¹ (vᵗ − wᵗ) ≥ 0` (Lean index `t` = book period `t + 1`). -/
def discWeakPref (δ : ℝ) (v w : ℕ → ℝ) : Prop := 0 ≤ ∑' t, δ ^ t * (v t - w t)

/-- The strict discounting preference: `∑ δᵗ⁻¹ (vᵗ − wᵗ) > 0`. -/
def discPrefers (δ : ℝ) (v w : ℕ → ℝ) : Prop := 0 < ∑' t, δ ^ t * (v t - w t)

/-- Swapping the streams negates the discounted sum (no summability needed). -/
theorem disc_tsum_swap (δ : ℝ) (v w : ℕ → ℝ) :
    ∑' t, δ ^ t * (w t - v t) = -∑' t, δ ^ t * (v t - w t) := by
  rw [← tsum_neg]
  congr 1
  funext t
  ring

/-- **Definition** (O&R, §8.3, p. 137), discounting: `discPrefers δ` is the strict part of the
book's relation `discWeakPref δ`. -/
theorem def_8_3_d (δ : ℝ) (v w : ℕ → ℝ) :
    discPrefers δ v w ↔ discWeakPref δ v w ∧ ¬ discWeakPref δ w v := by
  unfold discPrefers discWeakPref
  rw [disc_tsum_swap]
  constructor
  · intro h
    exact ⟨h.le, by linarith⟩
  · rintro ⟨_, h⟩
    linarith [not_le.1 h]

/-- **Claim** (O&R, §8.3, p. 137). "Since … the values of the player's payoffs lie in a bounded
set, this sum is well-defined": for a bounded stream and `δ ∈ (0, 1)` the discounted sum
converges. -/
theorem claim_8_3_e {δ : ℝ} {v : ℕ → ℝ} (hv : BoundedStream v) (h0 : 0 < δ) (h1 : δ < 1) :
    Summable (fun t => δ ^ t * v t) :=
  summable_disc hv h0.le h1

/-- **Claim** (O&R, §8.3, p. 137), the boundedness premise is needed: for every `δ > 0` the
unbounded stream `vᵗ = δ⁻ᵗ` has a divergent discounted sum. -/
theorem claim_8_3_e_unbounded {δ : ℝ} (h0 : 0 < δ) :
    ¬ Summable (fun t : ℕ => δ ^ t * (δ⁻¹) ^ t) := by
  have h : (fun t : ℕ => δ ^ t * (δ⁻¹) ^ t) = fun _ => 1 := by
    funext t
    rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
  rw [h]
  exact fun hs => one_ne_zero ((summable_const_iff 1).1 hs)

/-- For bounded streams the discounted sum of a difference is the difference of the sums. -/
theorem disc_tsum_sub {δ : ℝ} {v w : ℕ → ℝ} (hv : BoundedStream v) (hw : BoundedStream w)
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∑' t, δ ^ t * (v t - w t) = ∑' t, δ ^ t * v t - ∑' t, δ ^ t * w t := by
  rw [← (summable_disc hv h0 h1).tsum_sub (summable_disc hw h0 h1)]
  congr 1
  funext t
  ring

/-- The normalised discounted payoff `(1 − δ) ∑ δᵗ⁻¹ vᵗ` of a stream. -/
noncomputable def discPayoff (δ : ℝ) (v : ℕ → ℝ) : ℝ := (1 - δ) * ∑' t, δ ^ t * v t

/-- The discounted payoff profile of a sequence `(vᵗ)` of payoff profiles. -/
noncomputable def discPayoffProfile {ι : Type*} (δ : ℝ) (v : ℕ → ι → ℝ) : ι → ℝ :=
  fun i => discPayoff δ (fun t => v t i)

/-- **Definition** (O&R, §8.3, p. 138). The payoff profile in the repeated game associated with
`(vᵗ)` under discounting is `((1 − δ) ∑_{t=1}^{∞} δᵗ⁻¹ vᵢᵗ)ᵢ` (printed with upper limit `T`; the
sum is infinite, see `docs/corrections.md`). -/
theorem def_8_3_f {ι : Type*} (δ : ℝ) (v : ℕ → ι → ℝ) (i : ι) :
    discPayoffProfile δ v i = (1 - δ) * ∑' t, δ ^ t * v t i := rfl

/-- The normalisation `1 − δ` makes the payoff of a constant stream `c` equal to `c`. -/
theorem discPayoff_const {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : ℝ) :
    discPayoff δ (fun _ => c) = c := by
  have hne : 1 - δ ≠ 0 := (sub_pos.2 h1).ne'
  unfold discPayoff
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- For bounded streams, `v` is discount-preferred to `w` iff its discounted payoff is higher. -/
theorem discPrefers_iff_discPayoff_lt {δ : ℝ} {v w : ℕ → ℝ} (hv : BoundedStream v)
    (hw : BoundedStream w) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    discPrefers δ v w ↔ discPayoff δ w < discPayoff δ v := by
  have hd : 0 < 1 - δ := sub_pos.2 h1
  unfold discPrefers discPayoff
  rw [disc_tsum_sub hv hw h0 h1]
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    nlinarith

/-- For bounded streams, `v` is weakly discount-preferred to `w` iff its discounted payoff is at
least as high. -/
theorem discWeakPref_iff_discPayoff_le {δ : ℝ} {v w : ℕ → ℝ} (hv : BoundedStream v)
    (hw : BoundedStream w) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    discWeakPref δ v w ↔ discPayoff δ w ≤ discPayoff δ v := by
  have hd : 0 < 1 - δ := sub_pos.2 h1
  unfold discWeakPref discPayoff
  rw [disc_tsum_sub hv hw h0 h1]
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    nlinarith

/-- The strict discounting preference is irreflexive. -/
theorem discPrefers_irrefl (δ : ℝ) (v : ℕ → ℝ) : ¬ discPrefers δ v v := by
  unfold discPrefers
  simp

/-- On bounded streams the strict discounting preference is transitive. -/
theorem discPrefers_trans {δ : ℝ} {u v w : ℕ → ℝ} (hu : BoundedStream u) (hv : BoundedStream v)
    (hw : BoundedStream w) (h0 : 0 ≤ δ) (h1 : δ < 1) (huv : discPrefers δ u v)
    (hvw : discPrefers δ v w) : discPrefers δ u w := by
  rw [discPrefers_iff_discPayoff_lt hu hv h0 h1] at huv
  rw [discPrefers_iff_discPayoff_lt hv hw h0 h1] at hvw
  rw [discPrefers_iff_discPayoff_lt hu hw h0 h1]
  exact hvw.trans huv

/-- **Claim** (O&R, §8.3, p. 139, implicit in Def 137.1): the discounting relation is weakly
separable (for every `δ ≥ 0`, with no boundedness needed). -/
theorem claim_8_3_u_disc_separable {δ : ℝ} (h0 : 0 ≤ δ) : WeaklySeparable (discWeakPref δ) := by
  intro v t x y hxy
  unfold discWeakPref
  simp only [update_sub_update]
  rw [tsum_eq_single t (fun s hs => by simp [hs])]
  simpa using mul_nonneg (pow_nonneg h0 t) (sub_nonneg.2 hxy)

/-- **Claim** (O&R, §8.3, p. 139, implicit in Def 137.1): the discounting relation is complete. -/
theorem claim_8_3_u_disc_total (δ : ℝ) (v w : ℕ → ℝ) :
    discWeakPref δ v w ∨ discWeakPref δ w v := by
  unfold discWeakPref
  rw [disc_tsum_swap δ v w]
  by_cases h : 0 ≤ ∑' t, δ ^ t * (v t - w t)
  · exact Or.inl h
  · exact Or.inr (by linarith [not_le.1 h])

/-- **Claim** (O&R, §8.3, p. 139, implicit in Def 137.1): on bounded streams the discounting
relation is transitive (so it is a preference relation there). -/
theorem claim_8_3_u_disc_trans {δ : ℝ} {u v w : ℕ → ℝ} (hu : BoundedStream u)
    (hv : BoundedStream v) (hw : BoundedStream w) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (huv : discWeakPref δ u v) (hvw : discWeakPref δ v w) : discWeakPref δ u w := by
  rw [discWeakPref_iff_discPayoff_le hu hv h0 h1] at huv
  rw [discWeakPref_iff_discPayoff_le hv hw h0 h1] at hvw
  rw [discWeakPref_iff_discPayoff_le hu hw h0 h1]
  exact hvw.trans huv

/-- **Claim** (O&R, §8.3, p. 138). "Under the discounting criterion a change in the payoff in a
single period can matter": raising the payoff of one period makes any stream strictly better
(every `δ > 0`, no boundedness needed). -/
theorem claim_8_3_l_disc {δ : ℝ} (h0 : 0 < δ) (v : ℕ → ℝ) (t : ℕ) {x y : ℝ} (hxy : y < x) :
    discPrefers δ (Function.update v t x) (Function.update v t y) := by
  unfold discPrefers
  simp only [update_sub_update]
  rw [tsum_eq_single t (fun s hs => by simp [hs])]
  simpa using mul_pos (pow_pos h0 t) (sub_pos.2 hxy)

/-- **Claim** (O&R, §8.3, p. 138), the pointwise form: for bounded streams with `vᵗ ≥ wᵗ` for all
`t`, strictly in some period, `v` is strictly discount-preferred to `w`. -/
theorem claim_8_3_l_disc_of_le {δ : ℝ} {v w : ℕ → ℝ} (hv : BoundedStream v)
    (hw : BoundedStream w) (h0 : 0 < δ) (h1 : δ < 1) (hge : ∀ t, w t ≤ v t) (t₀ : ℕ)
    (hlt : w t₀ < v t₀) : discPrefers δ v w :=
  (summable_disc (boundedStream_sub hv hw) h0.le h1).tsum_pos
    (fun t => mul_nonneg (pow_nonneg h0.le t) (sub_nonneg.2 (hge t))) t₀
    (mul_pos (pow_pos h0 t₀) (sub_pos.2 hlt))

/-! ## Limit of means -/

/-- **Limit of means** (O&R, §8.3, p. 138), in the book's "i.e." form: `(vᵗ)` is preferred to
`(wᵗ)` iff there is `ε > 0` with `∑_{t ≤ T} (vᵗ − wᵗ)/T > ε` for all but finitely many `T`. -/
def lomPrefers (v w : ℕ → ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ)

/-- The weak relation induced by the limit of means: `v` is not worse than `w`. -/
def lomWeakPref (v w : ℕ → ℝ) : Prop := ¬ lomPrefers w v

/-- The `ε`-form of `0 < liminf` in `EReal` (where the `liminf` always exists, possibly `±∞`). -/
theorem eps_iff_liminf_ereal (x : ℕ → ℝ) :
    (∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < x T) ↔
      (0 : EReal) < Filter.liminf (fun T => (x T : EReal)) Filter.atTop := by
  rw [← not_le, Filter.liminf_le_iff]
  simp only [not_forall, Filter.not_frequently, not_lt, exists_prop]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, by exact_mod_cast hε, h.mono fun T hT => by exact_mod_cast hT.le⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨r, hr0, hry⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    exact ⟨r, by exact_mod_cast hr0, h.mono fun T hT => by exact_mod_cast hry.trans_le hT⟩

/-- The `ε`-form of `0 < liminf` in `ℝ` for a bounded sequence. -/
theorem eps_iff_liminf_real {x : ℕ → ℝ} {B : ℝ} (hB : ∀ T, |x T| ≤ B) :
    (∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < x T) ↔ 0 < Filter.liminf x Filter.atTop := by
  have hlo : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop x :=
    Filter.isBoundedUnder_of ⟨-B, fun T => (abs_le.1 (hB T)).1⟩
  have hhi : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop x :=
    (Filter.isBoundedUnder_of ⟨B, fun T => (abs_le.1 (hB T)).2⟩).isCoboundedUnder_ge
  rw [← not_le, Filter.liminf_le_iff hhi hlo]
  simp only [not_forall, Filter.not_frequently, not_lt, exists_prop]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, h.mono fun T hT => hT.le⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y / 2, by linarith, h.mono fun T hT => by linarith⟩

/-- The average of a stream bounded by `B` is bounded by `B`. -/
theorem abs_avg_le {d : ℕ → ℝ} {B : ℝ} (hB : ∀ t, |d t| ≤ B) (T : ℕ) :
    |(∑ t ∈ Finset.range T, d t) / (T : ℝ)| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using hB0
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos]
    calc |∑ t ∈ Finset.range T, d t| ≤ ∑ t ∈ Finset.range T, |d t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range T, B := Finset.sum_le_sum fun t _ => hB t
      _ = B * T := by simp [mul_comm]

/-- **Definition** (O&R, §8.3, p. 138), limit of means as printed: `(vᵗ)` is preferred to
`(wᵗ)` iff `liminf_T ∑_{t ≤ T} (vᵗ − wᵗ)/T > 0` (the `liminf` taken in `EReal`, so no
boundedness is needed). -/
theorem def_8_3_h (v w : ℕ → ℝ) :
    lomPrefers v w ↔ (0 : EReal) < Filter.liminf
      (fun T : ℕ => (((∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ) : ℝ) : EReal))
      Filter.atTop :=
  eps_iff_liminf_ereal _

/-- **Claim** (O&R, §8.3, p. 138), the "i.e.": for bounded streams,
`liminf_T ∑_{t ≤ T} (vᵗ − wᵗ)/T > 0` (real `liminf`) iff there is `ε > 0` with
`∑_{t ≤ T} (vᵗ − wᵗ)/T > ε` for all but finitely many `T`. -/
theorem claim_8_3_i {v w : ℕ → ℝ} (hv : BoundedStream v) (hw : BoundedStream w) :
    lomPrefers v w ↔ 0 < Filter.liminf
      (fun T : ℕ => (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ)) Filter.atTop := by
  obtain ⟨B, hB⟩ := boundedStream_sub hv hw
  exact eps_iff_liminf_real (abs_avg_le hB)

/-- The limit of means payoff of a stream: `lim_T ∑_{t ≤ T} vᵗ/T = x`. -/
def HasLoMPayoff (v : ℕ → ℝ) (x : ℝ) : Prop :=
  Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, v t) / (T : ℝ)) Filter.atTop (nhds x)

/-- `x` is the limit of means payoff profile of the sequence `(vᵗ)` of payoff profiles. -/
def IsLoMPayoffProfile {ι : Type*} (v : ℕ → ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, HasLoMPayoff (fun t => v t i) (x i)

/-- **Definition** (O&R, §8.3, p. 138). The payoff profile under the limit of means is
`lim_T (∑_{t ≤ T} vᵢᵗ/T)ᵢ`, if it exists (a limit in `ℝ^N`). -/
theorem def_8_3_j {ι : Type*} (v : ℕ → ι → ℝ) (x : ι → ℝ) :
    IsLoMPayoffProfile v x ↔ Filter.Tendsto
      (fun T : ℕ => fun i => (∑ t ∈ Finset.range T, v t i) / (T : ℝ)) Filter.atTop (nhds x) := by
  rw [tendsto_pi_nhds]
  rfl

/-- The limit of means payoff is unique when it exists. -/
theorem hasLoMPayoff_unique {v : ℕ → ℝ} {x y : ℝ} (hx : HasLoMPayoff v x)
    (hy : HasLoMPayoff v y) : x = y :=
  tendsto_nhds_unique hx hy

/-- A constant stream `c` has limit of means payoff `c`. -/
theorem hasLoMPayoff_const (c : ℝ) : HasLoMPayoff (fun _ => c) c := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ c hT0]

/-- The average of a difference is the difference of the averages. -/
theorem avg_sub (v w : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ) =
      (∑ t ∈ Finset.range T, v t) / (T : ℝ) - (∑ t ∈ Finset.range T, w t) / (T : ℝ) := by
  rw [Finset.sum_sub_distrib, sub_div]

/-- A higher limit of means payoff gives limit of means preference. -/
theorem lomPrefers_of_hasLoMPayoff {v w : ℕ → ℝ} {x y : ℝ} (hv : HasLoMPayoff v x)
    (hw : HasLoMPayoff w y) (hxy : y < x) : lomPrefers v w := by
  have h : Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ))
      Filter.atTop (nhds (x - y)) := by
    simp only [avg_sub]
    exact hv.sub hw
  refine ⟨(x - y) / 2, by linarith, ?_⟩
  exact (tendsto_order.1 h).1 _ (by linarith)

/-- Limit of means preference between streams with limit of means payoffs implies a weakly
higher payoff. -/
theorem hasLoMPayoff_le_of_lomPrefers {v w : ℕ → ℝ} {x y : ℝ} (hv : HasLoMPayoff v x)
    (hw : HasLoMPayoff w y) (h : lomPrefers v w) : y ≤ x := by
  obtain ⟨ε, hε, hev⟩ := h
  have h' : Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ))
      Filter.atTop (nhds (x - y)) := by
    simp only [avg_sub]
    exact hv.sub hw
  have := ge_of_tendsto h' (hev.mono fun T hT => hT.le)
  linarith

/-- Transfer of an eventual lower bound along sequences whose difference tends to `0`. -/
theorem eps_transfer {x y : ℕ → ℝ}
    (h : Filter.Tendsto (fun T => x T - y T) Filter.atTop (nhds 0)) :
    (∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < x T) → ∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < y T := by
  rintro ⟨ε, hε, hx⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hx, (tendsto_order.1 h).2 (ε / 2) (half_pos hε)] with T h1 h2
  linarith

/-- If the averages of `v − w` tend to `0`, neither stream is LoM-preferred to the other. -/
theorem not_lomPrefers_of_tendsto_zero {v w : ℕ → ℝ}
    (h : Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ))
      Filter.atTop (nhds 0)) : ¬ lomPrefers v w := by
  rintro ⟨ε, hε, hev⟩
  obtain ⟨T, h1, h2⟩ := (hev.and ((tendsto_order.1 h).2 ε hε)).exists
  exact lt_asymm h1 h2

/-- If the partial sums of `v − w` are frequently `≤ 0`, `v` is not LoM-preferred to `w`. -/
theorem not_lomPrefers_of_frequently {v w : ℕ → ℝ}
    (h : ∃ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (v t - w t) ≤ 0) : ¬ lomPrefers v w := by
  rintro ⟨ε, hε, hev⟩
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hev).exists
  have : (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h1 (Nat.cast_nonneg T)
  linarith

/-- Partial sums that are eventually constant have averages tending to `0`. -/
theorem avg_tendsto_zero_of_eventually_const {d : ℕ → ℝ} (c : ℝ)
    (h : ∀ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, d t = c) :
    Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, d t) / (T : ℝ)) Filter.atTop
      (nhds 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat c).congr' ?_
  filter_upwards [h] with T hT
  rw [hT]

/-- Streams that agree from period `N` on have eventually constant partial sums of differences. -/
theorem sum_eventually_const {v v' : ℕ → ℝ} {N : ℕ} (h : ∀ t, N ≤ t → v t = v' t) :
    ∀ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (v t - v' t) =
      ∑ t ∈ Finset.range N, (v t - v' t) := by
  filter_upwards [Filter.eventually_ge_atTop N] with T hT
  have hz : ∑ t ∈ Finset.Ico N T, (v t - v' t) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [h t (Finset.mem_Ico.1 ht).1, sub_self]
  rw [← Finset.sum_range_add_sum_Ico _ hT, hz, add_zero]

/-- **Claim** (O&R, §8.3, p. 138). "Under the limit of means criterion payoff differences in any
finite number of periods do not matter": if `v` and `v'` agree from some period on, then neither
is LoM-preferred to the other, and each compares with any third stream `x` exactly as the
other does (on either side). -/
theorem claim_8_3_l_lom {v v' : ℕ → ℝ} {N : ℕ} (h : ∀ t, N ≤ t → v t = v' t) :
    ¬ lomPrefers v v' ∧ ¬ lomPrefers v' v ∧ (∀ x, lomPrefers v x ↔ lomPrefers v' x) ∧
      ∀ x, lomPrefers x v ↔ lomPrefers x v' := by
  have h' : ∀ t, N ≤ t → v' t = v t := fun t ht => (h t ht).symm
  have hA := avg_tendsto_zero_of_eventually_const _ (sum_eventually_const h)
  have hB := avg_tendsto_zero_of_eventually_const _ (sum_eventually_const h')
  have left : ∀ {a b : ℕ → ℝ} (x : ℕ → ℝ), Filter.Tendsto
      (fun T : ℕ => (∑ t ∈ Finset.range T, (a t - b t)) / (T : ℝ)) Filter.atTop (nhds 0) →
      lomPrefers a x → lomPrefers b x := by
    intro a b x hab hax
    refine eps_transfer ?_ hax
    refine hab.congr fun T => ?_
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have right : ∀ {a b : ℕ → ℝ} (x : ℕ → ℝ), Filter.Tendsto
      (fun T : ℕ => (∑ t ∈ Finset.range T, (a t - b t)) / (T : ℝ)) Filter.atTop (nhds 0) →
      lomPrefers x b → lomPrefers x a := by
    intro a b x hab hxb
    refine eps_transfer ?_ hxb
    refine hab.congr fun T => ?_
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  exact ⟨not_lomPrefers_of_tendsto_zero hA, not_lomPrefers_of_tendsto_zero hB,
    fun x => ⟨left x hA, left x hB⟩, fun x => ⟨right x hB, right x hA⟩⟩

/-- **Claim** (O&R, §8.3, p. 138), the single-period form: changing the payoff of one period
leaves the two streams LoM-indifferent. -/
theorem claim_8_3_l_lom_update (v : ℕ → ℝ) (t : ℕ) (x y : ℝ) :
    ¬ lomPrefers (Function.update v t x) (Function.update v t y) := by
  refine (claim_8_3_l_lom (N := t + 1) fun s hs => ?_).1
  have hst : s ≠ t := by omega
  simp [hst]

/-- The limit of means preference is irreflexive. -/
theorem lomPrefers_irrefl (v : ℕ → ℝ) : ¬ lomPrefers v v :=
  not_lomPrefers_of_frequently
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun T => by simp))

/-- The limit of means preference is transitive. -/
theorem lomPrefers_trans {u v w : ℕ → ℝ} (huv : lomPrefers u v) (hvw : lomPrefers v w) :
    lomPrefers u w := by
  obtain ⟨ε₁, hε₁, e₁⟩ := huv
  obtain ⟨ε₂, hε₂, e₂⟩ := hvw
  refine ⟨ε₁ + ε₂, add_pos hε₁ hε₂, ?_⟩
  filter_upwards [e₁, e₂] with T a b
  have : (∑ t ∈ Finset.range T, (u t - w t)) / (T : ℝ) =
      (∑ t ∈ Finset.range T, (u t - v t)) / (T : ℝ) +
        (∑ t ∈ Finset.range T, (v t - w t)) / (T : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- The weak limit of means relation is complete. -/
theorem lomWeakPref_total (v w : ℕ → ℝ) : lomWeakPref v w ∨ lomWeakPref w v := by
  unfold lomWeakPref
  by_contra h
  push Not at h
  exact lomPrefers_irrefl v (lomPrefers_trans h.2 h.1)

/-- **Claim** (O&R, §8.3, p. 139, implicit in Def 137.1): the weak limit of means relation is
weakly separable. -/
theorem claim_8_3_u_lom_separable : WeaklySeparable lomWeakPref := by
  intro v t x y hxy
  apply not_lomPrefers_of_frequently
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun T => ?_)
  simp only [update_sub_update]
  exact Finset.sum_nonpos fun s _ => by split_ifs <;> linarith

/-- A stream whose differences are bounded below by `−B` and at least `c > 0` from period `M` on
is LoM-preferred. -/
theorem lomPrefers_of_eventually_ge {v w : ℕ → ℝ} {B c : ℝ} {M : ℕ}
    (hlow : ∀ t, -B ≤ v t - w t) (hc : 0 < c) (hM : ∀ t, M ≤ t → c ≤ v t - w t) :
    lomPrefers v w := by
  refine ⟨c / 2, half_pos hc, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (B + c) * M / c)
  filter_upwards [Filter.eventually_ge_atTop (max M (N + 1))] with T hT
  have hMT : M ≤ T := le_of_max_le_left hT
  have hNT : N < T := Nat.lt_of_succ_le (le_of_max_le_right hT)
  have hsum : -B * M + c * (T - M) ≤ ∑ t ∈ Finset.range T, (v t - w t) := by
    rw [← Finset.sum_range_add_sum_Ico _ hMT]
    have h1 : ∑ t ∈ Finset.range M, (-B) ≤ ∑ t ∈ Finset.range M, (v t - w t) :=
      Finset.sum_le_sum fun t _ => hlow t
    have h2 : ∑ t ∈ Finset.Ico M T, c ≤ ∑ t ∈ Finset.Ico M T, (v t - w t) :=
      Finset.sum_le_sum fun t ht => hM t (Finset.mem_Ico.1 ht).1
    simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul] at h1 h2
    rw [Nat.cast_sub hMT] at h2
    linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt hNT)
  have hNT' : (N : ℝ) < T := by exact_mod_cast hNT
  have hbig : 2 * (B + c) * M < T * c := by
    rw [← div_lt_iff₀ hc]
    exact hN.trans hNT'
  rw [lt_div_iff₀ hTpos]
  nlinarith

/-- The limit of means preference implies the overtaking preference (stated after `overtakes`
below as `overtakes_of_lomPrefers`). -/
theorem lomPrefers_sum_gt {v w : ℕ → ℝ} (h : lomPrefers v w) :
    ∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < ∑ t ∈ Finset.range T, (v t - w t) := by
  obtain ⟨ε, hε, hev⟩ := h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with T hT h1
  have hTpos : (0 : ℝ) < T := by exact_mod_cast h1
  have h1' : (1 : ℝ) ≤ T := by exact_mod_cast h1
  rw [lt_div_iff₀ hTpos] at hT
  nlinarith

/-! ## Limit of means implies discounting for `δ` close to `1` (Abel summation) -/

/-- Abel summation for partial sums: with `Sₜ = ∑_{s ≤ t} dₛ`,
`∑_{t < N} δᵗ dₜ = (1 − δ) ∑_{t < N} δᵗ Sₜ₊₁ + δᴺ S_N`. -/
theorem abel_partial (δ : ℝ) (d : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, δ ^ t * d t =
      (1 - δ) * ∑ t ∈ Finset.range N, δ ^ t * ∑ s ∈ Finset.range (t + 1), d s
        + δ ^ N * ∑ s ∈ Finset.range N, d s := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun t => δ ^ t * d t),
      Finset.sum_range_succ (fun t => δ ^ t * ∑ s ∈ Finset.range (t + 1), d s),
      Finset.sum_range_succ d, ih]
    ring

/-- The core of claim 8.3.k for a bounded difference stream `d` whose partial sums eventually
exceed `ε T`: the discounted sum of `d` is positive for all `δ` close enough to `1`. -/
theorem disc_pos_of_partial_sums {d : ℕ → ℝ} {B ε : ℝ} {K : ℕ} (hB : ∀ t, |d t| ≤ B)
    (hε : 0 < ε) (hK : 1 ≤ K) (hev : ∀ T, K ≤ T → ε * T < ∑ t ∈ Finset.range T, d t) :
    ∃ δ₀, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 → 0 < ∑' t, δ ^ t * d t := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hS_abs : ∀ T : ℕ, |∑ t ∈ Finset.range T, d t| ≤ B * T := by
    intro T
    calc |∑ t ∈ Finset.range T, d t| ≤ ∑ t ∈ Finset.range T, |d t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range T, B := Finset.sum_le_sum fun t _ => hB t
      _ = B * T := by simp [mul_comm]
  set C : ℝ := (B + ε) * K with hCdef
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hCpos : 0 < C := mul_pos (by linarith) (by linarith)
  have hSlow : ∀ T : ℕ, ε * T - C ≤ ∑ t ∈ Finset.range T, d t := by
    intro T
    by_cases hT : K ≤ T
    · have := hev T hT
      have hC0 : 0 ≤ C := hCpos.le
      linarith
    · have h1 := (abs_le.1 (hS_abs T)).1
      have hTK : (T : ℝ) ≤ K := by exact_mod_cast (not_le.1 hT).le
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith
  refine ⟨max 0 (1 - ε / C), le_max_left _ _,
    max_lt (by norm_num) (by linarith [div_pos hε hCpos]), ?_⟩
  intro δ hδ hδ1
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  have hgap : 1 - ε / C < δ := lt_of_le_of_lt (le_max_right _ _) hδ
  have h1d : 0 < 1 - δ := sub_pos.2 hδ1
  have hC1 : C * (1 - δ) < ε := by
    have : 1 - δ < ε / C := by linarith
    rw [lt_div_iff₀ hCpos] at this
    linarith
  have hn : ‖δ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hδ0]; exact hδ1
  have hs1 : Summable (fun t : ℕ => (t : ℝ) * δ ^ t) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hs2 : Summable (fun t : ℕ => δ ^ t) := summable_geometric_of_lt_one hδ0.le hδ1
  -- the partial-sum stream `Sₜ₊₁` and its discounted sum
  have hsumS : Summable (fun t : ℕ => δ ^ t * ∑ s ∈ Finset.range (t + 1), d s) := by
    refine Summable.of_norm_bounded ((hs1.mul_left B).add (hs2.mul_left B)) fun t => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ0]
    have := hS_abs (t + 1)
    push_cast at this
    have hp : 0 ≤ δ ^ t := pow_nonneg hδ0.le t
    nlinarith
  have hsumd : Summable (fun t : ℕ => δ ^ t * d t) := summable_disc ⟨B, hB⟩ hδ0.le hδ1
  have hzero : Filter.Tendsto (fun N : ℕ => δ ^ N * ∑ s ∈ Finset.range N, d s) Filter.atTop
      (nhds 0) := by
    have hlim : Filter.Tendsto (fun N : ℕ => B * ((N : ℝ) * δ ^ N)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one hδ0.le hδ1).const_mul B
    refine squeeze_zero_norm (fun N => ?_) hlim
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ0]
    have := hS_abs N
    have hp : 0 ≤ δ ^ N := pow_nonneg hδ0.le N
    nlinarith
  have habel : ∑' t, δ ^ t * d t =
      (1 - δ) * ∑' t, δ ^ t * ∑ s ∈ Finset.range (t + 1), d s := by
    have h2 := (hsumS.hasSum.tendsto_sum_nat.const_mul (1 - δ)).add hzero
    rw [add_zero] at h2
    exact tendsto_nhds_unique hsumd.hasSum.tendsto_sum_nat
      (h2.congr fun N => (abel_partial δ d N).symm)
  have hL : (fun t : ℕ => δ ^ t * (ε * ((t : ℝ) + 1) - C)) =
      fun t : ℕ => ε * ((t : ℝ) * δ ^ t) + (ε - C) * δ ^ t := by
    funext t
    ring
  have hsumL : Summable (fun t : ℕ => δ ^ t * (ε * ((t : ℝ) + 1) - C)) := by
    rw [hL]
    exact (hs1.mul_left ε).add (hs2.mul_left (ε - C))
  have hval : ∑' t : ℕ, δ ^ t * (ε * ((t : ℝ) + 1) - C) =
      ε * (δ / (1 - δ) ^ 2) + (ε - C) * (1 - δ)⁻¹ := by
    rw [hL, (hs1.mul_left ε).tsum_add (hs2.mul_left (ε - C)), tsum_mul_left, tsum_mul_left,
      tsum_coe_mul_geometric_of_norm_lt_one hn, tsum_geometric_of_lt_one hδ0.le hδ1]
  have hlow : ∑' t : ℕ, δ ^ t * (ε * ((t : ℝ) + 1) - C) ≤
      ∑' t, δ ^ t * ∑ s ∈ Finset.range (t + 1), d s := by
    refine hsumL.tsum_le_tsum (fun t => ?_) hsumS
    have := hSlow (t + 1)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this (pow_nonneg hδ0.le t)
  have hform : ε * (δ / (1 - δ) ^ 2) + (ε - C) * (1 - δ)⁻¹ =
      (ε - C * (1 - δ)) / (1 - δ) ^ 2 := by
    field_simp
    ring
  have hpos : 0 < (ε - C * (1 - δ)) / (1 - δ) ^ 2 := div_pos (by linarith) (by positivity)
  rw [habel]
  exact mul_pos h1d (by linarith)

/-- **Claim** (O&R, §8.3, p. 138). "If the sequence `(vᵢᵗ)` is preferred to `(wᵢᵗ)` according to
the limit of means then there is a discount factor `δ` close enough to `1` such that `(vᵢᵗ)` is
preferred to `(wᵢᵗ)` by the discounting criterion." Proved for bounded streams in the strong
form: there is `δ₀ < 1` such that this holds for every `δ ∈ (δ₀, 1)`. -/
theorem claim_8_3_k {v w : ℕ → ℝ} (hv : BoundedStream v) (hw : BoundedStream w)
    (h : lomPrefers v w) :
    ∃ δ₀, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 → discPrefers δ v w := by
  obtain ⟨B, hB⟩ := boundedStream_sub hv hw
  obtain ⟨ε, hε, hev⟩ := h
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine disc_pos_of_partial_sums (d := fun t => v t - w t) hB hε (le_max_right T₀ 1)
    fun T hT => ?_
  have hT1 : 1 ≤ T := le_trans (le_max_right T₀ 1) hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have := hT₀ T (le_trans (le_max_left _ _) hT)
  rw [lt_div_iff₀ hTpos] at this
  linarith

/-! ## Overtaking -/

/-- **Overtaking** (O&R, §8.3, p. 139), in `ε`-form: `(vᵗ)` is preferred to `(wᵗ)` iff there is
`ε > 0` with `∑_{t ≤ T} (vᵗ − wᵗ) > ε` for all but finitely many `T`. -/
def overtakes (v w : ℕ → ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ T in Filter.atTop, ε < ∑ t ∈ Finset.range T, (v t - w t)

/-- The weak relation induced by overtaking: `v` is not overtaken by `w`. -/
def overtakesWeak (v w : ℕ → ℝ) : Prop := ¬ overtakes w v

/-- **Definition** (O&R, §8.3, p. 139), overtaking as printed: `(vᵗ)` is preferred to `(wᵗ)` iff
`liminf_T ∑_{t ≤ T} (vᵗ − wᵗ) > 0`, the `liminf` taken in `EReal` (it may be `+∞`). -/
theorem def_8_3_o (v w : ℕ → ℝ) :
    overtakes v w ↔ (0 : EReal) < Filter.liminf
      (fun T : ℕ => ((∑ t ∈ Finset.range T, (v t - w t) : ℝ) : EReal)) Filter.atTop :=
  eps_iff_liminf_ereal _

/-- The limit of means preference implies the overtaking preference. -/
theorem overtakes_of_lomPrefers {v w : ℕ → ℝ} (h : lomPrefers v w) : overtakes v w :=
  lomPrefers_sum_gt h

/-- If the partial sums of `v − w` are frequently `≤ 0`, `v` does not overtake `w`. -/
theorem not_overtakes_of_frequently {v w : ℕ → ℝ}
    (h : ∃ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (v t - w t) ≤ 0) : ¬ overtakes v w := by
  rintro ⟨ε, hε, hev⟩
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hev).exists
  linarith

/-- **Claim** (O&R, §8.3, pp. 138-139). Overtaking "is sensitive to a change in payoff in a
single period": if `vᵗ ≥ wᵗ` for all `t`, strictly in some period, then `v` overtakes `w` (no
boundedness needed). -/
theorem claim_8_3_p {v w : ℕ → ℝ} (hge : ∀ t, w t ≤ v t) (t₀ : ℕ) (hlt : w t₀ < v t₀) :
    overtakes v w := by
  refine ⟨(v t₀ - w t₀) / 2, by linarith, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop t₀] with T hT
  have : v t₀ - w t₀ ≤ ∑ t ∈ Finset.range T, (v t - w t) :=
    Finset.single_le_sum (f := fun t => v t - w t) (fun t _ => sub_nonneg.2 (hge t))
      (Finset.mem_range.2 hT)
  linarith

/-- The overtaking preference is irreflexive. -/
theorem overtakes_irrefl (v : ℕ → ℝ) : ¬ overtakes v v :=
  not_overtakes_of_frequently
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun T => by simp))

/-- The overtaking preference is transitive. -/
theorem overtakes_trans {u v w : ℕ → ℝ} (huv : overtakes u v) (hvw : overtakes v w) :
    overtakes u w := by
  obtain ⟨ε₁, hε₁, e₁⟩ := huv
  obtain ⟨ε₂, hε₂, e₂⟩ := hvw
  refine ⟨ε₁ + ε₂, add_pos hε₁ hε₂, ?_⟩
  filter_upwards [e₁, e₂] with T a b
  have : ∑ t ∈ Finset.range T, (u t - w t) =
      ∑ t ∈ Finset.range T, (u t - v t) + ∑ t ∈ Finset.range T, (v t - w t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- The weak overtaking relation is complete. -/
theorem overtakesWeak_total (v w : ℕ → ℝ) : overtakesWeak v w ∨ overtakesWeak w v := by
  unfold overtakesWeak
  by_contra h
  push Not at h
  exact overtakes_irrefl v (overtakes_trans h.2 h.1)

/-- **Claim** (O&R, §8.3, p. 139, implicit in Def 137.1): the weak overtaking relation is weakly
separable. -/
theorem claim_8_3_u_overtakes_separable : WeaklySeparable overtakesWeak := by
  intro v t x y hxy
  apply not_overtakes_of_frequently
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun T => ?_)
  simp only [update_sub_update]
  exact Finset.sum_nonpos fun s _ => by split_ifs <;> linarith

/-! ## The examples of p. 138-139 -/

/-- Splitting off the first two terms of a sum over `range (n + 2)`. -/
theorem sum_range_add_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 2), f t = f 0 + f 1 + ∑ t ∈ Finset.range n, f (t + 1 + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add]
  ring

/-- **Claim** (O&R, §8.3, p. 138). "The stream `(0, …, 0, 2, 2, …)` of payoffs is preferred by the
limit of means criterion to the constant stream `(1, 1, …)` independent of the index of the
period in which the player first gets `2`": for every number `M` of initial zeros. -/
theorem claim_8_3_m (M : ℕ) :
    lomPrefers (fun t => if t < M then 0 else 2) (fun _ => 1) := by
  refine lomPrefers_of_eventually_ge (B := 1) (c := 1) (M := M) (fun t => ?_) one_pos
    fun t ht => ?_
  · split_ifs <;> norm_num
  · simp [not_lt.2 ht]
    norm_num

/-- The stream `(1, −1, 0, 0, …)` of the first example on p. 139. -/
def exQ : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | _ => 0

/-- The stream `(−1, 2, 0, 0, …)` of the second example on p. 139. -/
def exR : ℕ → ℝ
  | 0 => -1
  | 1 => 2
  | _ => 0

/-- Partial sums of `exQ` vanish from `T = 2` on. -/
theorem exQ_sum (n : ℕ) : ∑ t ∈ Finset.range (n + 2), exQ t = 0 := by
  have h : ∑ t ∈ Finset.range n, exQ (t + 1 + 1) = 0 := Finset.sum_eq_zero fun t _ => rfl
  rw [sum_range_add_two, h]
  simp [exQ]

/-- Partial sums of `exR` equal `1` from `T = 2` on. -/
theorem exR_sum (n : ℕ) : ∑ t ∈ Finset.range (n + 2), exR t = 1 := by
  have h : ∑ t ∈ Finset.range n, exR (t + 1 + 1) = 0 := Finset.sum_eq_zero fun t _ => rfl
  rw [sum_range_add_two, h]
  simp [exR]
  norm_num

/-- **Claim** (O&R, §8.3, p. 139), first example. "The sequence `(1, −1, 0, 0, …)` is preferred
for any `δ ∈ (0, 1)` by the discounting criterion to the sequence `(0, 0, …)`, but according to
the other two criteria the two sequences are indifferent." -/
theorem claim_8_3_q :
    (∀ δ : ℝ, 0 < δ → δ < 1 → discPrefers δ exQ (fun _ => 0)) ∧
      ¬ lomPrefers exQ (fun _ => 0) ∧ ¬ lomPrefers (fun _ => 0) exQ ∧
      ¬ overtakes exQ (fun _ => 0) ∧ ¬ overtakes (fun _ => 0) exQ := by
  have hev1 : ∀ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (exQ t - 0) ≤ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
    simp [exQ_sum]
  have hev2 : ∀ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (0 - exQ t) ≤ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
    simp [Finset.sum_neg_distrib, exQ_sum]
  refine ⟨fun δ h0 h1 => ?_, not_lomPrefers_of_frequently hev1.frequently,
    not_lomPrefers_of_frequently hev2.frequently, not_overtakes_of_frequently hev1.frequently,
    not_overtakes_of_frequently hev2.frequently⟩
  unfold discPrefers
  rw [tsum_eq_sum (s := Finset.range 2) (fun b hb => ?_)]
  · simp [Finset.sum_range_succ, exQ]
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, b = n + 2 := ⟨b - 2, by simp at hb; omega⟩
    have e : exQ (n + 2) = 0 := rfl
    simp [e]

/-- **Claim** (O&R, §8.3, p. 139), second example. "The sequence `(−1, 2, 0, 0, …)` is preferred
to the sequence `(0, 0, …)` according to the overtaking criterion, but the two sequences are
indifferent according to the limit of means." -/
theorem claim_8_3_r :
    overtakes exR (fun _ => 0) ∧ ¬ lomPrefers exR (fun _ => 0) ∧
      ¬ lomPrefers (fun _ => 0) exR := by
  have hev1 : ∀ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (exR t - 0) = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
    simp [exR_sum]
  have hev2 : ∀ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, (0 - exR t) = -1 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
    simp [Finset.sum_neg_distrib, exR_sum]
  refine ⟨⟨1 / 2, by norm_num, hev1.mono fun T hT => by rw [hT]; norm_num⟩,
    not_lomPrefers_of_tendsto_zero (avg_tendsto_zero_of_eventually_const _ hev1),
    not_lomPrefers_of_tendsto_zero (avg_tendsto_zero_of_eventually_const _ hev2)⟩

/-- The stream `(1, 0, 0, …)` of the third example on p. 139. -/
def exFirst : ℕ → ℝ := fun t => if t = 0 then 1 else 0

/-- The stream `(0, …, 0, 1, 1, …)` with `M` zeros of the third example on p. 139. -/
def exLate (M : ℕ) : ℕ → ℝ := fun t => if t < M then 0 else 1

/-- `exFirst` is bounded. -/
theorem boundedStream_exFirst : BoundedStream exFirst :=
  ⟨1, fun t => by unfold exFirst; split_ifs <;> norm_num⟩

/-- `exLate M` is bounded. -/
theorem boundedStream_exLate (M : ℕ) : BoundedStream (exLate M) :=
  ⟨1, fun t => by unfold exLate; split_ifs <;> norm_num⟩

/-- The discounted sum of `exFirst` is `1`. -/
theorem tsum_exFirst (δ : ℝ) : ∑' t, δ ^ t * exFirst t = 1 := by
  rw [tsum_eq_single 0 (fun b hb => by simp [exFirst, hb])]
  simp [exFirst]

/-- The discounted sum of `exLate M` is `δᴹ / (1 − δ)`. -/
theorem tsum_exLate {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (M : ℕ) :
    ∑' t, δ ^ t * exLate M t = δ ^ M * (1 - δ)⁻¹ := by
  have hs := summable_disc (boundedStream_exLate M) h0 h1
  have hz : ∑ t ∈ Finset.range M, δ ^ t * exLate M t = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [exLate, Finset.mem_range.1 ht]
  have key : ∀ i, δ ^ (i + M) * exLate M (i + M) = δ ^ M * δ ^ i := by
    intro i
    have e : exLate M (i + M) = 1 := by simp [exLate]
    rw [e, pow_add]
    ring
  rw [← hs.sum_add_tsum_nat_add M, hz, zero_add]
  simp only [key]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]

/-- **Claim** (O&R, §8.3, p. 139), third example. "The sequence `(0, …, 0, 1, 1, …)` in which `M`
zeros are followed by a constant sequence of 1's is preferred by the limit of means to
`(1, 0, 0, …)` for every value of `M`, but for every `δ` there exists `M*` large enough that for
all `M > M*` the latter is preferred to the former according to the discounting criterion for
that value of `δ`." -/
theorem claim_8_3_s :
    (∀ M : ℕ, lomPrefers (exLate M) exFirst) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ Mstar : ℕ, ∀ M, Mstar < M → discPrefers δ exFirst (exLate M) := by
  refine ⟨fun M => ?_, fun δ h0 h1 => ?_⟩
  · refine lomPrefers_of_eventually_ge (B := 1) (c := 1) (M := max M 1) (fun t => ?_) one_pos
      fun t ht => ?_
    · unfold exLate exFirst
      split_ifs <;> norm_num
    · have h1 : ¬ t < M := not_lt.2 (le_trans (le_max_left _ _) ht)
      have h2 : t ≠ 0 := by have := le_trans (le_max_right M 1) ht; omega
      simp [exLate, exFirst, h1, h2]
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 h1) h1
    refine ⟨n, fun M hM => ?_⟩
    have hd : 0 < 1 - δ := sub_pos.2 h1
    have hpow : δ ^ M ≤ δ ^ n := pow_le_pow_of_le_one h0.le h1.le hM.le
    unfold discPrefers
    rw [disc_tsum_sub boundedStream_exFirst (boundedStream_exLate M) h0.le h1, tsum_exFirst,
      tsum_exLate h0.le h1, ← div_eq_mul_inv]
    have : δ ^ M / (1 - δ) < 1 := by
      rw [div_lt_one hd]
      linarith
    linarith

/-! ## A stream whose averages oscillate -/

/-- The stream `(-1)^{⌊log₂ t⌋}` (`t ≥ 1`; value `1` at `t = 0`): constant on the dyadic blocks
`[2ᵏ, 2ᵏ⁺¹)` with alternating sign. -/
def oscStream (t : ℕ) : ℝ := (-1) ^ Nat.log 2 t

/-- `oscStream` is bounded. -/
theorem boundedStream_oscStream : BoundedStream oscStream :=
  ⟨1, fun t => by simp [oscStream]⟩

/-- Partial sums of `oscStream` at powers of two: `3 ∑_{t < 2ᵏ} = 4 − (−1)ᵏ 2ᵏ`. -/
theorem oscStream_sum_pow (k : ℕ) :
    3 * ∑ t ∈ Finset.range (2 ^ k), oscStream t = 4 - (-1) ^ k * 2 ^ k := by
  induction k with
  | zero => norm_num [oscStream]
  | succ k ih =>
    have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    have hblock : ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), oscStream t = 2 ^ k * (-1) ^ k := by
      have hc : ∀ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), oscStream t = (-1) ^ k := by
        intro t ht
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
        unfold oscStream
        rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have e : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
      rw [e]
      push_cast
      ring
    rw [← Finset.sum_range_add_sum_Ico _ hle, mul_add, ih, hblock]
    ring

/-- At `T = 2^{2j+2}` the partial sum of `oscStream` is `≤ 0`. -/
theorem oscStream_sum_even (j : ℕ) : ∑ t ∈ Finset.range (2 ^ (2 * j + 2)), oscStream t ≤ 0 := by
  have h := oscStream_sum_pow (2 * j + 2)
  have h1 : ((-1 : ℝ)) ^ (2 * j + 2) = 1 := by
    rw [pow_add, pow_mul]
    norm_num
  have h2 : (4 : ℝ) ≤ 2 ^ (2 * j + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h1] at h
  linarith

/-- At `T = 2^{2j+1}` the partial sum of `oscStream` is `≥ T/3`. -/
theorem oscStream_sum_odd (j : ℕ) :
    ((2 ^ (2 * j + 1) : ℕ) : ℝ) / 3 ≤ ∑ t ∈ Finset.range (2 ^ (2 * j + 1)), oscStream t := by
  have h := oscStream_sum_pow (2 * j + 1)
  have h1 : ((-1 : ℝ)) ^ (2 * j + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [h1] at h
  push_cast
  linarith

/-- The partial sums of `oscStream` are frequently `≤ 0`. -/
theorem oscStream_freq_nonpos :
    ∃ᶠ T in Filter.atTop, ∑ t ∈ Finset.range T, oscStream t ≤ 0 :=
  Filter.frequently_atTop.2 fun N => ⟨2 ^ (2 * N + 2),
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) (by omega)),
    oscStream_sum_even N⟩

/-- The partial sums of `oscStream` are frequently `≥ T/3`. -/
theorem oscStream_freq_ge :
    ∃ᶠ T in Filter.atTop, ((T : ℕ) : ℝ) / 3 ≤ ∑ t ∈ Finset.range T, oscStream t :=
  Filter.frequently_atTop.2 fun N => ⟨2 ^ (2 * N + 1),
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) (by omega)),
    oscStream_sum_odd N⟩

/-- **Claim** (O&R, §8.3, p. 138). The limit `lim_T ∑_{t ≤ T} vᵗ/T` "does not always exist (the
average payoff over `t` periods may continually oscillate as `t` increases)": the bounded stream
`oscStream` (values `±1`) has no limit of means. -/
theorem claim_8_3_g :
    (∀ t, oscStream t = 1 ∨ oscStream t = -1) ∧ ¬ ∃ x, HasLoMPayoff oscStream x := by
  refine ⟨fun t => neg_one_pow_eq_or ℝ _, ?_⟩
  rintro ⟨x, hx⟩
  have hle : x ≤ 0 := le_of_tendsto_of_frequently hx
    (oscStream_freq_nonpos.mono fun T hT => div_nonpos_of_nonpos_of_nonneg hT (Nat.cast_nonneg T))
  have hge : 1 / 3 ≤ x := by
    refine ge_of_tendsto_of_frequently hx ?_
    refine (oscStream_freq_ge.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_
    rintro T ⟨hT, h1⟩
    have hTpos : (0 : ℝ) < T := by exact_mod_cast h1
    rw [le_div_iff₀ hTpos]
    linarith
  linarith

/-! ## Failure of transitivity for the limit of means and overtaking -/

/-- **Claim** (O&R, §8.3, p. 139, implicit in Def 137.1; see `docs/corrections.md`). With
`a = (0, 0, …)`, `b = oscStream` and `c = (1/3, 1/3, …)` (all bounded): `c ≻ a` under the limit
of means, while `a ∼ b` and `b ∼ c`. So LoM indifference is not transitive and LoM preference is
not negatively transitive: the limit of means does not define a preference relation. -/
theorem claim_8_3_u_lom_counterexample :
    lomPrefers (fun _ => 1 / 3) (fun _ => 0) ∧
      ¬ lomPrefers (fun _ => 0) oscStream ∧ ¬ lomPrefers oscStream (fun _ => 0) ∧
      ¬ lomPrefers oscStream (fun _ => 1 / 3) ∧ ¬ lomPrefers (fun _ => 1 / 3) oscStream := by
  refine ⟨lomPrefers_of_hasLoMPayoff (hasLoMPayoff_const _) (hasLoMPayoff_const _)
    (by norm_num), ?_, ?_, ?_, ?_⟩
  · refine not_lomPrefers_of_frequently (oscStream_freq_ge.mono fun T hT => ?_)
    simp only [zero_sub, Finset.sum_neg_distrib]
    have : (0 : ℝ) ≤ T / 3 := by positivity
    linarith
  · refine not_lomPrefers_of_frequently (oscStream_freq_nonpos.mono fun T hT => ?_)
    simpa using hT
  · refine not_lomPrefers_of_frequently (oscStream_freq_nonpos.mono fun T hT => ?_)
    rw [Finset.sum_sub_distrib]
    have : (0 : ℝ) ≤ ∑ t ∈ Finset.range T, (1 / 3 : ℝ) :=
      Finset.sum_nonneg fun _ _ => by norm_num
    linarith
  · refine not_lomPrefers_of_frequently (oscStream_freq_ge.mono fun T hT => ?_)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

/-- **Claim** (O&R, §8.3, p. 139), the weak limit of means relation is not transitive (on bounded
streams): `a ≿ b`, `b ≿ c` but not `a ≿ c`. -/
theorem claim_8_3_u_lom_not_transitive :
    ∃ a b c : ℕ → ℝ, BoundedStream a ∧ BoundedStream b ∧ BoundedStream c ∧
      lomWeakPref a b ∧ lomWeakPref b c ∧ ¬ lomWeakPref a c := by
  obtain ⟨hca, -, hba, -, hcb⟩ := claim_8_3_u_lom_counterexample
  exact ⟨fun _ => 0, oscStream, fun _ => 1 / 3, boundedStream_const 0, boundedStream_oscStream,
    boundedStream_const _, hba, hcb, fun h => h hca⟩

/-- **Claim** (O&R, §8.3, p. 139), the same for overtaking: with `a = 0`, `b = oscStream`,
`c = 1/3`, `c` overtakes `a`, while `a ∼ b` and `b ∼ c` under overtaking. -/
theorem claim_8_3_u_overtakes_counterexample :
    overtakes (fun _ => 1 / 3) (fun _ => 0) ∧
      ¬ overtakes (fun _ => 0) oscStream ∧ ¬ overtakes oscStream (fun _ => 0) ∧
      ¬ overtakes oscStream (fun _ => 1 / 3) ∧ ¬ overtakes (fun _ => 1 / 3) oscStream := by
  obtain ⟨hca, -, -, -, -⟩ := claim_8_3_u_lom_counterexample
  refine ⟨overtakes_of_lomPrefers hca, ?_, ?_, ?_, ?_⟩
  · refine not_overtakes_of_frequently (oscStream_freq_ge.mono fun T hT => ?_)
    simp only [zero_sub, Finset.sum_neg_distrib]
    have : (0 : ℝ) ≤ T / 3 := by positivity
    linarith
  · refine not_overtakes_of_frequently (oscStream_freq_nonpos.mono fun T hT => ?_)
    simpa using hT
  · refine not_overtakes_of_frequently (oscStream_freq_nonpos.mono fun T hT => ?_)
    rw [Finset.sum_sub_distrib]
    have : (0 : ℝ) ≤ ∑ t ∈ Finset.range T, (1 / 3 : ℝ) :=
      Finset.sum_nonneg fun _ _ => by norm_num
    linarith
  · refine not_overtakes_of_frequently (oscStream_freq_ge.mono fun T hT => ?_)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

/-- **Claim** (O&R, §8.3, p. 139), the weak overtaking relation is not transitive (on bounded
streams). -/
theorem claim_8_3_u_overtakes_not_transitive :
    ∃ a b c : ℕ → ℝ, BoundedStream a ∧ BoundedStream b ∧ BoundedStream c ∧
      overtakesWeak a b ∧ overtakesWeak b c ∧ ¬ overtakesWeak a c := by
  obtain ⟨hca, -, hba, -, hcb⟩ := claim_8_3_u_overtakes_counterexample
  exact ⟨fun _ => 0, oscStream, fun _ => 1 / 3, boundedStream_const 0, boundedStream_oscStream,
    boundedStream_const _, hba, hcb, fun h => h hca⟩

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The infinitely repeated game (O&R §8.1-8.3, pp. 133-139)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.1 "The Basic Idea" (pp.
133-134), §8.2 "Infinitely Repeated Games vs. Finitely Repeated Games" (pp. 134-136) and §8.3
"Infinitely Repeated Games: Definitions" (pp. 136-139): the model on which the rest of the
chapter is built. Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Core API (used by every later module)

* **Histories and strategies** (Def 137.1 and the remark after it, p. 137). A history is a list
  of outcomes in BOOK order (`RHist A := List (Profile A)`, `(h, a)` is `h ++ [a]`); a strategy
  of player `i` is any function `RStrategy A i := RHist A → A i`; `RProfile A` is a profile.
* **Play.** `play s h` is the outcome chosen after `h`; `histFrom s h n` is the history after
  `n` further periods (`histFrom_eq`: `h` followed by the first `n` outcomes of the
  continuation path); `pathFrom s h t` is the outcome in the `t`-th period after `h`;
  `outcome s := pathFrom s []` is the outcome path `(aᵗ)` of `s`; `stream u s h i` is player
  `i`'s payoff stream `(uᵢ(aᵗ))` from `h` on.
* **Equilibrium for any criterion.** For a strict relation `R` on payoff streams (the criteria
  `discPrefers δ`, `lomPrefers`, `overtakes` of `ORRepeatedGames.Criteria`): `IsNE R u s` (no
  player has a strategy whose stream from `∅` he prefers) and `IsSPE R u s` (the same after
  every history). Deviations are `Function.update s i τ` with `τ` an arbitrary strategy.
* **Continuations** (`cont s h`, the strategies `h' ↦ s(h, h')` of the subgame after `h`):
  `pathFrom_cont`, `outcome_cont`, `claim_8_9_d` (the continuation of a subgame perfect
  equilibrium is a subgame perfect equilibrium with outcome the continuation path),
  `isSPE_iff_forall_isNE_cont`.
* **Payoff profiles**: `discValue δ u s` (`(1 − δ) ∑ δᵗ⁻¹ uᵢ(aᵗ)`), `HasLoMValue u s w`.

## Definition 137.1 and the bridges

* `repeatedForm ι A`: the repeated game as project 05's `SimultaneousGameForm` (all finite
  sequences are histories, all players move after every history, `comp i a = a i`).
  `claim_8_3_b`: the terminal histories are exactly the infinite ones, after every history each
  player chooses from all of `Aᵢ`, and strategies of the extensive game are exactly the
  functions `RHist A → A i` (`strategyEquiv`, `ofR`, `toR`).
* `RepeatedGameData`: Def 137.1 (stage game, preferences `≿*ᵢ` on `A^∞`, preference relations,
  weak separability); `toSimultaneousGame`, `definition_137_1`.
* The δ-discounted game `discountedGame` (`def_8_3_t`; a repeated game in the sense of Def
  137.1 for bounded payoffs); `isNE_disc_iff_isNashEquilibrium` and
  `isSPE_disc_iff_isSubgamePerfect`: our `IsNE`/`IsSPE` for discounting are project 05's Nash
  and subgame perfect equilibria of `toSimultaneousGame`.
* MWG Chapters 9 and 12: `toOS` (histories reversed, most recent first), `osPath_toOS`,
  `osValue_toOS` (MWG's `osValue` is the discounted sum along `pathFrom`), and
  `isSPE_disc_iff_isRepeatedSPNE` (our discounted SPE is MWG12's `IsRepeatedSPNE`), through which
  MWG9's one-shot deviation principle and MWG12's folk theorems apply.

## Payoff profiles and examples

* `def_8_3_a` (compact action sets and continuous payoffs give bounded payoffs; finite action
  sets, `def_8_3_a_finite`), `payoffVec`, `IsPayoffProfile`, `IsFeasible` (`def_8_3_v`: rational
  convex combinations), `claim_8_3_x` (`(2, 2)` in the Prisoner's Dilemma is feasible but not a
  payoff profile), `exercise_139_1` (different discount factors give an infeasible payoff
  profile).
* The Prisoner's Dilemma of Figure 134.1 (`pdU`, `figure_134_1`, `claim_8_1_a`) and the game
  `G₂` of Figure 146.1 (`gTwoU`, `figure_146_1`).

## Departures

The book's standing assumption (compact `Aᵢ`, continuous `≿ᵢ`) is replaced by explicit bounds on
the payoff functions where needed (`def_8_3_a` derives them from compactness and continuity of
the `uᵢ`). Def 137.1 asks the extensive game to have nonempty action sets implicitly; the bridge
to project 05 assumes `∀ i, Nonempty (A i)` (with an empty `Aᵢ` every finite history would be
terminal). For the limit of means and overtaking criteria the relations are not preference
relations (`ORRepeatedGames.Criteria`, `claim_8_3_u_lom_not_transitive`), so these games do not
give a `RepeatedGameData`; their equilibria are `IsNE`/`IsSPE` with the strict criteria.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation

variable {ι : Type*} {A : ι → Type*}

/-! ## Histories, strategies and play -/

/-- A finite history of an infinitely repeated game (O&R, Def 137.1, p. 137): the outcomes of
the periods played so far, in book order (`(h, a)` is `h ++ [a]`). -/
abbrev RHist (A : ι → Type*) := List (Profile A)

/-- A strategy of player `i` in an infinitely repeated game (O&R, p. 137): "a function that
assigns an action in `Aᵢ` to every finite sequence of outcomes in `G`". -/
abbrev RStrategy (A : ι → Type*) (i : ι) := RHist A → A i

/-- A strategy profile of the repeated game. -/
abbrev RProfile (A : ι → Type*) := (i : ι) → RStrategy A i

/-- The outcome chosen after the history `h` under the profile `s`. -/
def play (s : RProfile A) (h : RHist A) : Profile A := fun i => s i h

/-- The history after `n` further periods of play under `s`, starting from `h`. -/
def histFrom (s : RProfile A) : RHist A → ℕ → RHist A
  | h, 0 => h
  | h, n + 1 => histFrom s (h ++ [play s h]) n

/-- The outcome of the `t`-th period after the history `h` (Lean index `t = 0` is the period
right after `h`) when the players follow `s`. -/
def pathFrom (s : RProfile A) (h : RHist A) (t : ℕ) : Profile A := play s (histFrom s h t)

/-- The outcome path `(aᵗ)` of the profile `s` (O&R, p. 137): `aᵗ` is Lean `outcome s (t - 1)`. -/
def outcome (s : RProfile A) : ℕ → Profile A := pathFrom s []

/-- Player `i`'s payoff stream `(uᵢ(aᵗ))` from the history `h` on (O&R, p. 137). -/
def stream (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) : ℕ → ℝ :=
  fun t => u i (pathFrom s h t)

theorem histFrom_zero (s : RProfile A) (h : RHist A) : histFrom s h 0 = h := rfl

theorem histFrom_succ (s : RProfile A) (h : RHist A) (n : ℕ) :
    histFrom s h (n + 1) = histFrom s (h ++ [play s h]) n := rfl

theorem pathFrom_zero (s : RProfile A) (h : RHist A) : pathFrom s h 0 = play s h := rfl

theorem pathFrom_succ (s : RProfile A) (h : RHist A) (n : ℕ) :
    pathFrom s h (n + 1) = pathFrom s (h ++ [play s h]) n := rfl

/-- One more period of play appends the outcome of that period. -/
theorem histFrom_succ' (s : RProfile A) (h : RHist A) (n : ℕ) :
    histFrom s h (n + 1) = histFrom s h n ++ [pathFrom s h n] := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [histFrom_succ, ih]
    rfl

/-- The history after `n` periods is `h` followed by the first `n` outcomes of the path. -/
theorem histFrom_eq (s : RProfile A) (h : RHist A) (n : ℕ) :
    histFrom s h n = h ++ seqPrefix (pathFrom s h) n := by
  induction n with
  | zero => simp [histFrom_zero, seqPrefix]
  | succ n ih => rw [histFrom_succ', ih, seqPrefix_succ, List.append_assoc]

theorem length_histFrom (s : RProfile A) (h : RHist A) (n : ℕ) :
    (histFrom s h n).length = h.length + n := by
  rw [histFrom_eq, List.length_append, length_seqPrefix]

/-- Profiles that agree after every history extending `h` give the same path from `h`. -/
theorem pathFrom_congr {s r : RProfile A} {h : RHist A}
    (hsr : ∀ g : RHist A, play s (h ++ g) = play r (h ++ g)) : pathFrom s h = pathFrom r h := by
  have key : ∀ n (g : RHist A), histFrom s (h ++ g) n = histFrom r (h ++ g) n := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      rw [histFrom_succ, histFrom_succ, hsr g, List.append_assoc, ih]
  funext t
  have e := key t []
  rw [List.append_nil] at e
  unfold pathFrom
  rw [e]
  have := hsr (seqPrefix (pathFrom r h) t)
  rwa [← histFrom_eq] at this

/-! ## Equilibrium for an arbitrary criterion -/

/-- **Definition** (O&R, §8.3, p. 139, with Definition 93.1 of Chapter 6). A Nash equilibrium of
the infinitely repeated game in which the players compare payoff streams by the strict relation
`R` (`discPrefers δ`, `lomPrefers` or `overtakes`): no player `i` has a strategy `τ` such that
the payoff stream of `(s₋ᵢ, τ)` is preferred to that of `s`. -/
def IsNE [DecidableEq ι] (R : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (u : ι → Profile A → ℝ)
    (s : RProfile A) : Prop :=
  ∀ i (τ : RStrategy A i), ¬ R (stream u (Function.update s i τ) [] i) (stream u s [] i)

/-- **Definition** (O&R, §8.3, p. 139, with Definition 97.2 of Chapter 6). A subgame perfect
equilibrium of the infinitely repeated game with criterion `R`: after every history `h`, no
player `i` has a strategy whose payoff stream from `h` on he prefers to that of `s`. -/
def IsSPE [DecidableEq ι] (R : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (u : ι → Profile A → ℝ)
    (s : RProfile A) : Prop :=
  ∀ (h : RHist A) i (τ : RStrategy A i),
    ¬ R (stream u (Function.update s i τ) h i) (stream u s h i)

/-- A subgame perfect equilibrium is a Nash equilibrium. -/
theorem IsSPE.isNE [DecidableEq ι] {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop} {u : ι → Profile A → ℝ}
    {s : RProfile A} (hs : IsSPE R u s) : IsNE R u s :=
  fun i τ => hs [] i τ

/-! ## Continuations (the subgame after a history) -/

/-- The continuation of `s` after the history `h`: the profile `h' ↦ s(h, h')` of the subgame
after `h`, which is again the repeated game (O&R, p. 154). -/
def cont (s : RProfile A) (h : RHist A) : RProfile A := fun i g => s i (h ++ g)

theorem play_cont (s : RProfile A) (h g : RHist A) : play (cont s h) g = play s (h ++ g) := rfl

theorem histFrom_cont (s : RProfile A) (h g : RHist A) (n : ℕ) :
    h ++ histFrom (cont s h) g n = histFrom s (h ++ g) n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [histFrom_succ, histFrom_succ, ih, play_cont, List.append_assoc]

/-- The path of the continuation from `g` is the path of `s` from `(h, g)`. -/
theorem pathFrom_cont (s : RProfile A) (h g : RHist A) :
    pathFrom (cont s h) g = pathFrom s (h ++ g) := by
  funext n
  unfold pathFrom
  rw [play_cont, histFrom_cont]

/-- **Claim** (O&R, §8.9, p. 154, implicit). The outcome path of the continuation of `s` after
`h` is the path of `s` after `h`. -/
theorem outcome_cont (s : RProfile A) (h : RHist A) : outcome (cont s h) = pathFrom s h := by
  unfold outcome
  rw [pathFrom_cont, List.append_nil]

theorem stream_cont (u : ι → Profile A → ℝ) (s : RProfile A) (h g : RHist A) (i : ι) :
    stream u (cont s h) g i = stream u s (h ++ g) i := by
  unfold stream
  rw [pathFrom_cont]

/-- A deviation in the continuation is the continuation of a deviation. -/
theorem cont_update [DecidableEq ι] (s : RProfile A) (h : RHist A) (i : ι) (τ : RStrategy A i) :
    cont (Function.update s i τ) h = Function.update (cont s h) i (fun g => τ (h ++ g)) := by
  funext j g
  by_cases hj : j = i
  · subst hj
    simp [cont]
  · simp [cont, Function.update_of_ne hj]

/-- **Claim** (O&R, §8.9, p. 154, used in Prop 154.1 and Exercises 146.1, 152.1). The subgame
after any history of the infinitely repeated game is the repeated game itself, so the
continuation `h' ↦ s(h, h')` of a subgame perfect equilibrium `s` after any history `h` is a
subgame perfect equilibrium (for any criterion `R`), and its outcome is the continuation path
of `s` after `h`. -/
theorem claim_8_9_d [DecidableEq ι] {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop} {u : ι → Profile A → ℝ}
    {s : RProfile A} (hs : IsSPE R u s) (h : RHist A) :
    IsSPE R u (cont s h) ∧ outcome (cont s h) = pathFrom s h := by
  refine ⟨fun g i τ' => ?_, outcome_cont s h⟩
  have key := hs (h ++ g) i (fun k => τ' (k.drop h.length))
  have e : Function.update (cont s h) i τ' =
      cont (Function.update s i (fun k => τ' (k.drop h.length))) h := by
    rw [cont_update]
    simp
  rwa [e, stream_cont, stream_cont]

/-- `s` is a subgame perfect equilibrium iff its continuation after every history is a Nash
equilibrium of the repeated game (O&R, Def 97.2: the profile induced in every subgame is a Nash
equilibrium of the subgame). -/
theorem isSPE_iff_forall_isNE_cont [DecidableEq ι] {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    {u : ι → Profile A → ℝ} {s : RProfile A} :
    IsSPE R u s ↔ ∀ h, IsNE R u (cont s h) := by
  refine ⟨fun hs h => (claim_8_9_d hs h).1.isNE, fun hs h i τ => ?_⟩
  have key := hs h i (fun g => τ (h ++ g))
  rwa [← cont_update, stream_cont, stream_cont, List.append_nil] at key

/-! ## Payoff profiles -/

/-- Bounded payoffs give bounded payoff streams. -/
theorem boundedStream_stream {u : ι → Profile A → ℝ} {M : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (s : RProfile A) (h : RHist A) (i : ι) : BoundedStream (stream u s h i) :=
  ⟨M, fun _ => hu i _⟩

/-- **Definition** (O&R, §8.3, p. 138). The payoff profile of `s` in the δ-discounted repeated
game: `((1 − δ) ∑_{t=1}^∞ δᵗ⁻¹ uᵢ(aᵗ))ᵢ` (printed with upper limit `T`; corrected to `∞`). -/
noncomputable def discValue (δ : ℝ) (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι) : ℝ :=
  discPayoff δ (stream u s [] i)

/-- **Definition** (O&R, §8.3, p. 138). `w` is the payoff profile of `s` in the limit of means
repeated game: `w = lim_T (∑_{t ≤ T} uᵢ(aᵗ)/T)ᵢ` (when the limit exists). -/
def HasLoMValue (u : ι → Profile A → ℝ) (s : RProfile A) (w : ι → ℝ) : Prop :=
  IsLoMPayoffProfile (fun t i => u i (outcome s t)) w

/-- Under discounting with bounded payoffs, `s` is a Nash equilibrium iff no unilateral
deviation raises a player's discounted payoff profile entry. -/
theorem isNE_disc_iff_discValue [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsNE (discPrefers δ) u s ↔
      ∀ i (τ : RStrategy A i), discValue δ u (Function.update s i τ) i ≤ discValue δ u s i := by
  refine forall_congr' fun i => forall_congr' fun τ => ?_
  rw [discPrefers_iff_discPayoff_lt (boundedStream_stream hu _ _ _)
    (boundedStream_stream hu _ _ _) h0 h1, not_lt]
  rfl


/-! ## The repeated game as an extensive game with simultaneous moves (project 05) -/

/-- The game form of an infinitely repeated game (O&R, Def 137.1, p. 137) as project 05's
extensive game form with perfect information and simultaneous moves: every finite sequence of
outcomes is a history (`H = {∅} ∪ ⋃ₜ Aᵗ`, the infinite histories being `A^∞`), all players move
after every history (`P(h) = N`), and player `i`'s component of an outcome `a` is `aᵢ`. -/
abbrev repeatedForm (ι : Type*) (A : ι → Type*) : SimultaneousGameForm ι (Profile A) A where
  form :=
    { H := Set.univ
      nil_mem := Set.mem_univ _
      mem_of_append_mem := fun _ _ _ => Set.mem_univ _
      player := fun _ => () }
  players _ := Set.univ
  comp i a := a i
  comp_inj _ _ _ _ _ hc := funext fun i => hc i (Set.mem_univ i)
  comp_prod _ _ x _ := ⟨fun i => x i (Set.mem_univ i), Set.mem_univ _, fun _ _ => rfl⟩

/-- Every infinite sequence of outcomes is an (infinite, hence terminal) history. -/
theorem repeatedForm_isInfiniteHistory (x : ℕ → Profile A) :
    (repeatedForm ι A).form.IsInfiniteHistory x :=
  fun _ => Set.mem_univ _

/-- With nonempty action sets every finite history is nonterminal. -/
theorem repeatedForm_isNonterminal [∀ i, Nonempty (A i)] (h : RHist A) :
    (repeatedForm ι A).form.IsNonterminal h :=
  ⟨Set.mem_univ _, Classical.arbitrary _, Set.mem_univ _⟩

/-- After every history each player may choose any of his actions. -/
theorem repeatedForm_mem_actionSetOf [∀ i, Nonempty (A i)] (i : ι) (h : RHist A) (x : A i) :
    x ∈ (repeatedForm ι A).actionSetOf i h := by
  classical
  exact ⟨Function.update (Classical.arbitrary (Profile A)) i x, Set.mem_univ _, by simp⟩

/-- The infinite history `x` as a terminal history of `repeatedForm`. -/
def infTerminal (x : ℕ → Profile A) : (repeatedForm ι A).form.Terminal :=
  ⟨Sum.inr x, repeatedForm_isInfiniteHistory x⟩

/-- The infinite sequence of outcomes of a terminal history (every terminal history is infinite
when action sets are nonempty, `claim_8_3_b`). -/
noncomputable def termSeq [∀ i, Nonempty (A i)] (z : (repeatedForm ι A).form.Terminal) :
    ℕ → Profile A :=
  Sum.elim (fun _ _ => Classical.arbitrary _) id z.1

theorem termSeq_infTerminal [∀ i, Nonempty (A i)] (x : ℕ → Profile A) :
    termSeq (infTerminal x) = x := rfl

/-- A profile of `RStrategy`s as a profile of strategies of `repeatedForm`. -/
def ofR [∀ i, Nonempty (A i)] (s : RProfile A) : Profile (repeatedForm ι A).Strategy :=
  fun i g => ⟨s i g.1, repeatedForm_mem_actionSetOf i g.1 _⟩

/-- A profile of strategies of `repeatedForm` as a profile of `RStrategy`s. -/
def toR [∀ i, Nonempty (A i)] (σ : Profile (repeatedForm ι A).Strategy) : RProfile A :=
  fun i h => (σ i ⟨h, repeatedForm_isNonterminal h, Set.mem_univ i⟩).1

theorem toR_ofR [∀ i, Nonempty (A i)] (s : RProfile A) : toR (ofR s) = s := rfl

theorem ofR_toR [∀ i, Nonempty (A i)] (σ : Profile (repeatedForm ι A).Strategy) :
    ofR (toR σ) = σ := rfl

/-- The strategies of player `i` in the extensive game `repeatedForm` are exactly the functions
from finite sequences of outcomes to `Aᵢ`. -/
def strategyEquiv [∀ i, Nonempty (A i)] (i : ι) :
    (repeatedForm ι A).Strategy i ≃ RStrategy A i where
  toFun σ h := (σ ⟨h, repeatedForm_isNonterminal h, Set.mem_univ i⟩).1
  invFun τ g := ⟨τ g.1, repeatedForm_mem_actionSetOf i g.1 _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Claim** (O&R, §8.3, p. 137). In the infinitely repeated game (with nonempty action sets)
"a history is terminal if and only if it is infinite. After any nonterminal history every player
`i ∈ N` chooses an action in `Aᵢ`. Thus a strategy of player `i` is a function that assigns an
action in `Aᵢ` to every finite sequence of outcomes in `G`." -/
theorem claim_8_3_b [∀ i, Nonempty (A i)] :
    (∀ z : ActionSeq (Profile A), (repeatedForm ι A).form.IsTerminal z ↔ ∃ x, z = Sum.inr x) ∧
    (∀ (h : RHist A) (i : ι), (repeatedForm ι A).form.IsNonterminal h ∧
      i ∈ (repeatedForm ι A).players h ∧ (repeatedForm ι A).actionSetOf i h = Set.univ) ∧
    ∀ i, Function.Bijective (strategyEquiv (A := A) i) := by
  refine ⟨fun z => ?_, fun h i => ⟨repeatedForm_isNonterminal h, Set.mem_univ i,
    Set.eq_univ_of_forall (repeatedForm_mem_actionSetOf i h)⟩,
    fun i => (strategyEquiv i).bijective⟩
  cases z with
  | inl h =>
    simp only [ExtensiveGameForm.isTerminal_inl, reduceCtorEq, exists_false, iff_false]
    exact fun ht => ht.2 (Classical.arbitrary _) (Set.mem_univ _)
  | inr x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => repeatedForm_isInfiniteHistory x⟩

/-- The action vector chosen by `ofR s` after `h` is `play s h`. -/
theorem jointAct_ofR [∀ i, Nonempty (A i)] (s : RProfile A) (h : RHist A)
    (hh : (repeatedForm ι A).form.IsNonterminal h) :
    (repeatedForm ι A).jointAct (ofR s) h hh = play s h :=
  ((repeatedForm ι A).eq_jointAct (ofR s) hh (b := play s h) (Set.mem_univ _)
    (fun _ _ => rfl)).symm

/-- Play in project 05's sense follows `histFrom`. -/
theorem playFrom_ofR [∀ i, Nonempty (A i)] (s : RProfile A) (h : RHist A) (n : ℕ) :
    (repeatedForm ι A).form.playFrom ((repeatedForm ι A).jointProfile (ofR s)) h n =
      histFrom s h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ExtensiveGameForm.playFrom_succ, ih, ExtensiveGameForm.step_of_isNonterminal _ _
      (repeatedForm_isNonterminal _), SimultaneousGameForm.act_jointProfile, jointAct_ofR,
      histFrom_succ']
    rfl

/-- The terminal history reached by `ofR s` from `h` is `h` followed by the path `pathFrom s h`
(O&R's `(h, (aᵗ))`). -/
theorem outcomeFrom_ofR [∀ i, Nonempty (A i)] (s : RProfile A) (h : RHist A) :
    (repeatedForm ι A).outcomeFrom (ofR s) h (Set.mem_univ _) =
      infTerminal (prependSeq h (pathFrom s h)) := by
  refine ((repeatedForm ι A).form.outcomeFrom_eq_iff _ _).2 fun n => ?_
  change IsSeqPrefix _ (Sum.inr _)
  rw [playFrom_ofR, isSeqPrefix_inr, length_histFrom, seqPrefix_prependSeq, histFrom_eq]

theorem prependSeq_nil (x : ℕ → Profile A) : prependSeq [] x = x := by
  funext n
  simp [prependSeq]

/-- The outcome of `ofR s` in project 05's sense is the outcome path of `s`. -/
theorem outcome_ofR [∀ i, Nonempty (A i)] (s : RProfile A) :
    (repeatedForm ι A).outcome (ofR s) = infTerminal (outcome s) := by
  have := outcomeFrom_ofR s []
  rw [prependSeq_nil] at this
  exact this

/-- Profiles of `repeatedForm` that differ from `ofR s` only in player `i`'s strategy are the
profiles `ofR (update s i τ)`. -/
theorem eq_ofR_update [DecidableEq ι] [∀ i, Nonempty (A i)] (s : RProfile A) (i : ι)
    (t : Profile (repeatedForm ι A).Strategy) (ht : others t i = others (ofR s) i) :
    t = ofR (Function.update s i (toR t i)) := by
  have e : toR t = Function.update s i (toR t i) := by
    funext j g
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact congrArg Subtype.val (congrFun (congrFun ht ⟨j, hj⟩)
        ⟨g, repeatedForm_isNonterminal g, Set.mem_univ j⟩)
  rw [← e]
  rfl

theorem others_ofR_update [DecidableEq ι] [∀ i, Nonempty (A i)] (s : RProfile A) (i : ι)
    (τ : RStrategy A i) : others (ofR (Function.update s i τ)) i = others (ofR s) i := by
  funext j g
  simp [others, ofR, Function.update_of_ne j.2]

/-! ## Definition 137.1 -/

/-- **Definition 137.1** (O&R, p. 137). The data of an infinitely repeated game of the strategic
game `G = ⟨N, (Aᵢ), (≿ᵢ)⟩`: the constituent game `stage` and, for each player, a preference
relation `≿*ᵢ` on `A^∞` (`pref i x y` reads `x ≿*ᵢ y`) that extends `≿ᵢ` in the sense of weak
separability: changing the outcome of a single period `t` from `a'` to `a` with `a ≿ᵢ a'` gives
a path that is at least as good. The game form is `repeatedForm` (`toSimultaneousGame`,
`definition_137_1`). -/
structure RepeatedGameData (ι : Type*) (A : ι → Type*) where
  /-- The constituent game `G`. -/
  stage : StrategicGame ι A
  /-- Player `i`'s preference `≿*ᵢ` over infinite sequences of outcomes. -/
  pref : ι → (ℕ → Profile A) → (ℕ → Profile A) → Prop
  /-- Each `≿*ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)
  /-- Weak separability: `a ≿ᵢ a'` implies `(…, aᵗ⁻¹, a, aᵗ⁺¹, …) ≿*ᵢ (…, aᵗ⁻¹, a', aᵗ⁺¹, …)`. -/
  weaklySeparable : ∀ i (x : ℕ → Profile A) (t : ℕ) (a a' : Profile A), stage.pref i a a' →
    pref i (Function.update x t a) (Function.update x t a')

/-- The infinitely repeated game as project 05's extensive game with perfect information and
simultaneous moves `⟨N, H, P, (≿*ᵢ)⟩` (the preferences read on the infinite sequence of
outcomes of each terminal history). -/
noncomputable def RepeatedGameData.toSimultaneousGame [∀ i, Nonempty (A i)]
    (G : RepeatedGameData ι A) : SimultaneousGame ι (Profile A) A where
  form := repeatedForm ι A
  pref i z z' := G.pref i (termSeq z) (termSeq z')
  isPreference i := (claim_2_1_b termSeq (G.isPreference i)).1

/-- **Definition 137.1** (O&R, p. 137). An infinitely repeated game of `G` is an extensive game
with perfect information and simultaneous moves `⟨N, H, P, (≿*ᵢ)⟩` in which `H = {∅} ∪ (⋃ₜ Aᵗ) ∪
A^∞`, `P(h) = N` for each nonterminal history `h`, and `≿*ᵢ` is a preference relation on `A^∞`
satisfying weak separability: for `G.toSimultaneousGame` all finite sequences are histories,
all infinite sequences are (terminal) histories, all players move after every nonterminal
history, the preference on terminal histories is `≿*ᵢ`, and it is a weakly separable preference
relation. -/
theorem definition_137_1 [∀ i, Nonempty (A i)] (G : RepeatedGameData ι A) :
    G.toSimultaneousGame.form.form.H = Set.univ ∧
    (∀ x, G.toSimultaneousGame.form.form.IsTerminal (Sum.inr x)) ∧
    (∀ h, G.toSimultaneousGame.form.form.IsNonterminal h →
      G.toSimultaneousGame.form.players h = Set.univ) ∧
    (∀ i x y, G.toSimultaneousGame.pref i (infTerminal x) (infTerminal y) ↔ G.pref i x y) ∧
    (∀ i, IsPreference (G.pref i)) ∧
    ∀ i (x : ℕ → Profile A) (t : ℕ) (a a' : Profile A), G.stage.pref i a a' →
      G.pref i (Function.update x t a) (Function.update x t a') :=
  ⟨rfl, repeatedForm_isInfiniteHistory, fun _ _ => rfl, fun _ _ _ => Iff.rfl, G.isPreference,
    G.weaklySeparable⟩

/-! ## The δ-discounted infinitely repeated game -/

/-- The δ-discounted infinitely repeated game of `⟨N, (Aᵢ), (uᵢ)⟩` (O&R, §8.3, p. 139) with
bounded payoffs and `0 ≤ δ < 1`: constituent game `ofPayoff u`, preferences `≿*ᵢ` derived from
`uᵢ` by the discounting criterion. -/
def discountedGame (δ : ℝ) (u : ι → Profile A → ℝ) {M : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) : RepeatedGameData ι A where
  stage := StrategicGame.ofPayoff ⟨u⟩
  pref i := streamRel (u i) (discWeakPref δ)
  isPreference i :=
    ⟨fun _ _ => claim_8_3_u_disc_total δ _ _, fun _ => by simp [streamRel, discWeakPref],
      fun _ _ _ hxy hyz => claim_8_3_u_disc_trans ⟨M, fun _ => hu i _⟩ ⟨M, fun _ => hu i _⟩
        ⟨M, fun _ => hu i _⟩ h0 h1 hxy hyz⟩
  weaklySeparable i x t a a' h :=
    streamRel_weaklySeparable (u i) (claim_8_3_u_disc_separable h0) x t a a' h

/-- The weak discounting relation is the negation of the strict one in the other direction. -/
theorem discWeakPref_iff_not_discPrefers (δ : ℝ) (v w : ℕ → ℝ) :
    discWeakPref δ v w ↔ ¬ discPrefers δ w v := by
  unfold discWeakPref discPrefers
  rw [disc_tsum_swap δ v w, not_lt]
  constructor <;> intro h <;> linarith

/-- **Definition** (O&R, §8.3, p. 139). The δ-discounted infinitely repeated game of
`⟨N, (Aᵢ), (uᵢ)⟩` is an infinitely repeated game in the sense of Def 137.1 (for bounded `uᵢ`):
its constituent game is `⟨N, (Aᵢ), (uᵢ)⟩`, its preferences are `uᵢ` read through the
discounting criterion, and `IsNE (discPrefers δ)` is "no deviation gives a path that is
strictly better according to `≿*ᵢ`". The limit of means and overtaking games are defined the same
way from `lomPrefers`, `overtakes` (`IsNE lomPrefers u`, `IsSPE overtakes u`), but those
criteria are not preference relations (`claim_8_3_u_lom_not_transitive`,
`claim_8_3_u_overtakes_not_transitive`). -/
theorem def_8_3_t [DecidableEq ι] (δ : ℝ) (u : ι → Profile A → ℝ) {M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (discountedGame δ u hu h0 h1).stage = StrategicGame.ofPayoff ⟨u⟩ ∧
    (∀ i x y, (discountedGame δ u hu h0 h1).pref i x y ↔
      discWeakPref δ (fun t => u i (x t)) (fun t => u i (y t))) ∧
    ∀ s : RProfile A, IsNE (discPrefers δ) u s ↔ ∀ i (τ : RStrategy A i),
      (discountedGame δ u hu h0 h1).pref i (outcome s) (outcome (Function.update s i τ)) := by
  refine ⟨rfl, fun _ _ _ => Iff.rfl, fun s => ?_⟩
  refine forall_congr' fun i => forall_congr' fun τ => ?_
  exact (discWeakPref_iff_not_discPrefers δ _ _).symm

/-- Prefixing two streams with the same finite history multiplies the discounted sum of their
difference by `δ^|h|`, so (for `δ > 0`, bounded payoffs) the comparison is unchanged. -/
theorem discWeakPref_prependSeq {δ : ℝ} {M : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {v : Profile A → ℝ}
    (hv : ∀ a, |v a| ≤ M) (h : RHist A) (x y : ℕ → Profile A) :
    discWeakPref δ (fun t => v (prependSeq h x t)) (fun t => v (prependSeq h y t)) ↔
      discWeakPref δ (fun t => v (x t)) (fun t => v (y t)) := by
  unfold discWeakPref
  set d : ℕ → ℝ := fun t => δ ^ t * (v (prependSeq h x t) - v (prependSeq h y t)) with hd
  have hs : Summable d := by
    have := summable_disc (boundedStream_sub (v := fun t => v (prependSeq h x t))
      (w := fun t => v (prependSeq h y t)) ⟨M, fun _ => hv _⟩ ⟨M, fun _ => hv _⟩) h0.le h1
    exact this
  have hz : ∑ t ∈ Finset.range h.length, d t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have ht' : t < h.length := Finset.mem_range.1 ht
      simp [hd, prependSeq, ht']
  have key : ∀ t, d (t + h.length) = δ ^ h.length * (δ ^ t * (v (x t) - v (y t))) := by
    intro t
    simp only [hd, prependSeq, pow_add]
    simp only [show ¬ t + h.length < h.length by omega, dite_false, Nat.add_sub_cancel]
    ring
  rw [← hs.sum_add_tsum_nat_add h.length, hz, zero_add]
  simp only [key]
  rw [tsum_mul_left]
  exact ⟨fun hh => nonneg_of_mul_nonneg_right (by linarith) (pow_pos h0 _),
    fun hh => mul_nonneg (pow_pos h0 _).le hh⟩

/-- Our Nash equilibrium of the δ-discounted game (`0 ≤ δ < 1`, bounded payoffs, nonempty
action sets) is a Nash equilibrium of `discountedGame` viewed as project 05's extensive game
with simultaneous moves. -/
theorem isNE_disc_iff_isNashEquilibrium [DecidableEq ι] [∀ i, Nonempty (A i)] {δ : ℝ}
    {u : ι → Profile A → ℝ} {M : ℝ} (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (s : RProfile A) :
    IsNE (discPrefers δ) u s ↔
      (discountedGame δ u hu h0 h1).toSimultaneousGame.IsNashEquilibrium (ofR s) := by
  constructor
  · intro hs i t ht
    rw [eq_ofR_update s i t ht]
    change streamRel (u i) (discWeakPref δ) (termSeq ((repeatedForm ι A).outcome (ofR s)))
      (termSeq ((repeatedForm ι A).outcome (ofR (Function.update s i (toR t i)))))
    rw [outcome_ofR, outcome_ofR, termSeq_infTerminal, termSeq_infTerminal]
    exact (discWeakPref_iff_not_discPrefers δ _ _).2 (hs i (toR t i))
  · intro hs i τ
    have := hs i (ofR (Function.update s i τ)) (others_ofR_update s i τ)
    change streamRel (u i) (discWeakPref δ) (termSeq ((repeatedForm ι A).outcome (ofR s)))
      (termSeq ((repeatedForm ι A).outcome (ofR (Function.update s i τ)))) at this
    rw [outcome_ofR, outcome_ofR, termSeq_infTerminal, termSeq_infTerminal] at this
    exact (discWeakPref_iff_not_discPrefers δ _ _).1 this

/-- Our subgame perfect equilibrium of the δ-discounted game (`0 < δ < 1`, bounded payoffs,
nonempty action sets) is a subgame perfect equilibrium of `discountedGame` viewed as project
05's extensive game with simultaneous moves (O&R, Def 97.2 with simultaneous moves, p. 102). -/
theorem isSPE_disc_iff_isSubgamePerfect [DecidableEq ι] [∀ i, Nonempty (A i)] {δ : ℝ}
    {u : ι → Profile A → ℝ} {M : ℝ} (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 < δ) (h1 : δ < 1)
    (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔
      (discountedGame δ u hu h0.le h1).toSimultaneousGame.IsSubgamePerfect (ofR s) := by
  constructor
  · intro hs h hh i _ t ht
    rw [eq_ofR_update s i t ht]
    change streamRel (u i) (discWeakPref δ)
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR s) h (Set.mem_univ _)))
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR (Function.update s i (toR t i))) h
        (Set.mem_univ _)))
    rw [outcomeFrom_ofR, outcomeFrom_ofR, termSeq_infTerminal, termSeq_infTerminal]
    unfold streamRel
    rw [discWeakPref_prependSeq h0 h1 (hu i)]
    exact (discWeakPref_iff_not_discPrefers δ _ _).2 (hs h i (toR t i))
  · intro hs h i τ
    have := hs h (repeatedForm_isNonterminal h) i (Set.mem_univ i) (ofR (Function.update s i τ))
      (others_ofR_update s i τ)
    change streamRel (u i) (discWeakPref δ)
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR s) h (Set.mem_univ _)))
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR (Function.update s i τ)) h
        (Set.mem_univ _))) at this
    rw [outcomeFrom_ofR, outcomeFrom_ofR, termSeq_infTerminal, termSeq_infTerminal] at this
    unfold streamRel at this
    rw [discWeakPref_prependSeq h0 h1 (hu i)] at this
    exact (discWeakPref_iff_not_discPrefers δ _ _).1 this

/-! ## Bridge to MWG Chapters 9 and 12 (histories most recent first) -/

/-- MWG's form of a profile (`MWG.DynamicGames.OSProfile`): MWG stores histories most recent
first, so `toOS s` reads the history reversed. -/
def toOS [DecidableEq ι] (s : RProfile A) : MWG.DynamicGames.OSProfile A :=
  fun i h => s i h.reverse

/-- A profile in MWG's form as a profile of `RStrategy`s. -/
def ofOS [DecidableEq ι] (σ : MWG.DynamicGames.OSProfile A) : RProfile A :=
  fun i h => σ i h.reverse

theorem toOS_ofOS [DecidableEq ι] (σ : MWG.DynamicGames.OSProfile A) : toOS (ofOS σ) = σ := by
  funext i h
  simp [toOS, ofOS]

theorem ofOS_toOS [DecidableEq ι] (s : RProfile A) : ofOS (toOS s) = s := by
  funext i h
  simp [toOS, ofOS]

theorem osPlay_toOS [DecidableEq ι] (s : RProfile A) (h : RHist A) :
    MWG.DynamicGames.osPlay (toOS s) h.reverse = play s h := by
  funext i
  simp [MWG.DynamicGames.osPlay, toOS, play]

/-- MWG's play path (histories most recent first) is the reversal of `histFrom`. -/
theorem osPath_toOS [DecidableEq ι] (s : RProfile A) (h : RHist A) (n : ℕ) :
    MWG.DynamicGames.osPath (toOS s) h.reverse n = (histFrom s h n).reverse := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have e : MWG.DynamicGames.osPlay (toOS s) h.reverse :: h.reverse =
        (h ++ [play s h]).reverse := by
      rw [osPlay_toOS]
      simp
    rw [MWG.DynamicGames.osPath, e, ih]
    rfl

/-- MWG's continuation value `osValue` of the stage payoffs is the (unnormalised) discounted sum
of the payoff stream along `pathFrom`. -/
theorem osValue_toOS [DecidableEq ι] (u : ι → Profile A → ℝ) (δ : ℝ) (s : RProfile A)
    (h : RHist A) (i : ι) :
    MWG.DynamicGames.osValue (MWG.MarketPower.stageU u) δ (toOS s) h.reverse i =
      ∑' n, δ ^ n * stream u s h i n := by
  unfold MWG.DynamicGames.osValue MWG.MarketPower.stageU stream pathFrom
  simp only [osPath_toOS, osPlay_toOS]

/-- A deviation in MWG's form is the MWG form of a deviation. -/
theorem toOS_update [DecidableEq ι] (s : RProfile A) (i : ι)
    (τ : MWG.DynamicGames.OSHist A → A i) :
    Function.update (toOS s) i τ = toOS (Function.update s i (fun h => τ h.reverse)) := by
  funext j h
  by_cases hj : j = i
  · subst hj
    simp [toOS]
  · simp [toOS, Function.update_of_ne hj]

/-- The discounted payoff profile is MWG's normalised value at the empty history. -/
theorem discValue_eq_osValue [DecidableEq ι] (u : ι → Profile A → ℝ) (δ : ℝ) (s : RProfile A)
    (i : ι) :
    discValue δ u s i =
      (1 - δ) * MWG.DynamicGames.osValue (MWG.MarketPower.stageU u) δ (toOS s) [] i := by
  rw [show ([] : MWG.DynamicGames.OSHist A) = ([] : RHist A).reverse from rfl, osValue_toOS]
  rfl

/-- Bridge to MWG Chapter 12: for bounded payoffs and `0 ≤ δ < 1`, `s` is a subgame perfect
equilibrium of the δ-discounted repeated game iff `toOS s` is MWG's `IsRepeatedSPNE` (no
player gains at any history by any change of strategy). Through it MWG9's
`oneShot_deviation_principle_discounted_iff` and MWG12's folk theorems apply to `IsSPE`. -/
theorem isSPE_disc_iff_isRepeatedSPNE [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ MWG.MarketPower.IsRepeatedSPNE u δ (toOS s) := by
  have hsub : ∀ (r : RProfile A) (h : RHist A) (i : ι),
      discPrefers δ (stream u r h i) (stream u s h i) ↔
        ∑' n, δ ^ n * stream u s h i n < ∑' n, δ ^ n * stream u r h i n := by
    intro r h i
    unfold discPrefers
    rw [disc_tsum_sub (boundedStream_stream hu _ _ _) (boundedStream_stream hu _ _ _) h0 h1,
      sub_pos]
  constructor
  · intro hs i τ h'
    rw [← List.reverse_reverse h', toOS_update, osValue_toOS, osValue_toOS]
    exact not_lt.1 ((hsub _ _ _).not.1 (hs h'.reverse i (fun h => τ h.reverse)))
  · intro hS h i τ
    have := hS i (fun h' => τ h'.reverse) h.reverse
    rw [toOS_update, osValue_toOS, osValue_toOS] at this
    simp only [List.reverse_reverse] at this
    exact (hsub _ _ _).not.2 (not_lt.2 this)

/-! ## The standing assumption and payoff profiles (pp. 136-139) -/

/-- **Definition** (O&R, §8.3, pp. 136-137), the standing assumption "the action set of each
player is compact and the preference relation of each player is continuous", in the form the
chapter uses it: with finitely many players, compact action sets and continuous payoff
functions, all payoffs lie in a bounded set (the premise of the claim on p. 137 that discounted
sums are well defined). -/
theorem def_8_3_a [Finite ι] [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    (u : ι → Profile A → ℝ) (hu : ∀ i, Continuous (u i)) : ∃ M, ∀ i a, |u i a| ≤ M := by
  have hC : ∀ i, ∃ C, ∀ a, |u i a| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hu i).continuousOn
    exact ⟨C, fun a => by simpa [Real.norm_eq_abs] using hC a (Set.mem_univ a)⟩
  choose C hC using hC
  obtain ⟨B, hB⟩ := Finite.bddAbove_range C
  exact ⟨B, fun i a => (hC i a).trans (hB (Set.mem_range_self i))⟩

/-- The finite case of the standing assumption (finite action sets, as in the folk theorems):
payoffs are bounded. -/
theorem def_8_3_a_finite [Finite ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ) :
    ∃ M, ∀ i a, |u i a| ≤ M := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun p : ι × Profile A => |u p.1 p.2|)
  exact ⟨B, fun i a => hB (Set.mem_range_self (i, a))⟩

/-- `u(a) = (uᵢ(a))_{i ∈ N}` (O&R, §8.3, p. 139). -/
def payoffVec (u : ι → Profile A → ℝ) (a : Profile A) : ι → ℝ := fun i => u i a

/-- **Definition** (O&R, §8.3, p. 139). `v` is a *payoff profile* of `⟨N, (Aᵢ), (uᵢ)⟩` if
`v = u(a)` for some outcome `a`. -/
def IsPayoffProfile (u : ι → Profile A → ℝ) (v : ι → ℝ) : Prop := ∃ a, v = payoffVec u a

/-- **Definition** (O&R, §8.3, p. 139). `v` is a *feasible payoff profile* of `⟨N, (Aᵢ), (uᵢ)⟩`
if `v = ∑_{a ∈ A} αₐ u(a)` for nonnegative RATIONAL weights `αₐ` summing to `1` (finite `A`). -/
def IsFeasible [Fintype (Profile A)] (u : ι → Profile A → ℝ) (v : ι → ℝ) : Prop :=
  ∃ α : Profile A → ℚ, (∀ a, 0 ≤ α a) ∧ ∑ a, α a = 1 ∧ ∀ i, v i = ∑ a, (α a : ℝ) * u i a

/-- **Definition** (O&R, §8.3, p. 139). Every payoff profile `u(a)` is feasible (weight `1` on
`a`); the converse fails (`claim_8_3_x`). -/
theorem def_8_3_v [Fintype (Profile A)] (u : ι → Profile A → ℝ) {v : ι → ℝ}
    (hv : IsPayoffProfile u v) : IsFeasible u v := by
  classical
  obtain ⟨a, rfl⟩ := hv
  refine ⟨fun b => if b = a then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num,
    by simp, fun i => ?_⟩
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h)]
  simp [payoffVec]

/-! ## The Prisoner's Dilemma (Figure 134.1) and the game `G₂` (Figure 146.1) -/

/-- The payoffs of the Prisoner's Dilemma of Figure 134.1: project 01's `prisonersDilemma`
(Example 16.2, the same game), action `0` = `C`, `1` = `D`. -/
def pdU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ := prisonersDilemmaPayoff.payoff

/-- **Figure 134.1** (O&R, p. 134). The Prisoner's Dilemma: `(C, C) ↦ (3, 3)`, `(C, D) ↦ (0, 4)`,
`(D, C) ↦ (4, 0)`, `(D, D) ↦ (1, 1)`; it is project 01's `prisonersDilemma`. -/
theorem figure_134_1 :
    (pdU 0 (prof2 0 0) = 3 ∧ pdU 1 (prof2 0 0) = 3) ∧
    (pdU 0 (prof2 0 1) = 0 ∧ pdU 1 (prof2 0 1) = 4) ∧
    (pdU 0 (prof2 1 0) = 4 ∧ pdU 1 (prof2 1 0) = 0) ∧
    (pdU 0 (prof2 1 1) = 1 ∧ pdU 1 (prof2 1 1) = 1) ∧
    prisonersDilemma = StrategicGame.ofPayoff ⟨pdU⟩ := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

open Kreps.ChoicePreferenceUtility in
/-- **Claim** (O&R, §8.1, p. 133). The Prisoner's Dilemma "has a unique Nash equilibrium, in
which each player chooses `D`; further, for each player the action `D` strictly dominates the
action `C`", and "both players are better off if they cooperate and choose `C`" (project 01's
`example_16_2`, `example_16_2_dominance`, `claim_2_3_c`). -/
theorem claim_8_1_a :
    {a | prisonersDilemma.IsNashEquilibrium a} = {prof2 PD.confess PD.confess} ∧
    ((∀ y, Strict (prisonersDilemma.pref 0) (prof2 PD.confess y) (prof2 PD.dontConfess y)) ∧
      ∀ x, Strict (prisonersDilemma.pref 1) (prof2 x PD.confess) (prof2 x PD.dontConfess)) ∧
    ∀ i, Strict (prisonersDilemma.pref i) (prof2 PD.dontConfess PD.dontConfess)
      (prof2 PD.confess PD.confess) :=
  ⟨example_16_2, example_16_2_dominance, claim_2_3_c⟩

/-- The payoffs of the game `G₂` of Figure 146.1 (action `0` = `A`, `1` = `D`). -/
def gTwoU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  (payoffTable ![![2, 1], ![0, 0]] ![![3, 5], ![1, 1]]).payoff

/-- **Figure 146.1** (O&R, p. 146). The game `G₂`: `(A, A) ↦ (2, 3)`, `(A, D) ↦ (1, 5)`,
`(D, A) ↦ (0, 1)`, `(D, D) ↦ (0, 1)`. -/
theorem figure_146_1 :
    (gTwoU 0 (prof2 0 0) = 2 ∧ gTwoU 1 (prof2 0 0) = 3) ∧
    (gTwoU 0 (prof2 0 1) = 1 ∧ gTwoU 1 (prof2 0 1) = 5) ∧
    (gTwoU 0 (prof2 1 0) = 0 ∧ gTwoU 1 (prof2 1 0) = 1) ∧
    (gTwoU 0 (prof2 1 1) = 0 ∧ gTwoU 1 (prof2 1 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gTwoU]

/-- **Claim** (O&R, §8.3, p. 139). "A feasible payoff profile of `⟨N, (Aᵢ), (uᵢ)⟩` is not
necessarily a payoff profile": in the Prisoner's Dilemma `(2, 2) = ½ u(C, C) + ½ u(D, D)` is
feasible, but no outcome has payoff profile `(2, 2)`. -/
theorem claim_8_3_x : IsFeasible pdU (fun _ => 2) ∧ ¬ IsPayoffProfile pdU (fun _ => 2) := by
  have hne : (prof2 0 0 : Profile (fun _ : Fin 2 => Fin 2)) ≠ prof2 1 1 := by
    simp [prof2_inj]
  refine ⟨⟨fun a => (if a = prof2 0 0 then 1 / 2 else 0) + (if a = prof2 1 1 then 1 / 2 else 0),
    fun a => by dsimp only; split_ifs <;> norm_num, ?_, fun i => ?_⟩, ?_⟩
  · rw [Fintype.sum_eq_add (prof2 0 0) (prof2 1 1) hne (fun x hx => by simp [hx.1, hx.2])]
    simp [hne, hne.symm]
    norm_num
  · rw [Fintype.sum_eq_add (prof2 0 0) (prof2 1 1) hne (fun x hx => by simp [hx.1, hx.2])]
    fin_cases i <;> simp [hne, hne.symm, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
      prisonersDilemmaU₂] <;> norm_num
  · rintro ⟨a, ha⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases x <;> fin_cases y <;>
      simp [payoffVec, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
        prisonersDilemmaU₂] at h0 h1

/-! ## Exercise 139.1: different discount factors -/

/-- The constituent game of Exercise 139.1: player 1 chooses between the outcomes `a`
(`true`, payoffs `(1, 0)`) and `b` (`false`, payoffs `(0, 1)`); player 2's action is
irrelevant. -/
def exr139U : Fin 2 → Profile (fun _ : Fin 2 => Bool) → ℝ :=
  fun i a => if a 0 = true then (if i = 0 then 1 else 0) else (if i = 0 then 0 else 1)

/-- Play `a` in the first `T` periods and `b` afterwards. -/
def exr139Profile (T : ℕ) : RProfile (fun _ : Fin 2 => Bool) := fun _ h => decide (h.length < T)

theorem outcome_exr139Profile (T t : ℕ) :
    outcome (exr139Profile T) t = fun _ => decide (t < T) := by
  funext j
  simp [outcome, pathFrom, play, exr139Profile, length_histFrom]

/-- Every feasible payoff profile of the game of Exercise 139.1 lies on the line
`x₁ + x₂ = 1`. -/
theorem exr139_feasible_sum {v : Fin 2 → ℝ} (hv : IsFeasible exr139U v) : v 0 + v 1 = 1 := by
  obtain ⟨α, -, hsum, hα⟩ := hv
  rw [hα 0, hα 1, ← Finset.sum_add_distrib]
  have e : ∀ a, (α a : ℝ) * exr139U 0 a + (α a : ℝ) * exr139U 1 a = (α a : ℝ) := by
    intro a
    simp only [exr139U]
    split_ifs <;> simp_all
  simp only [e]
  exact_mod_cast hsum

/-- **Exercise 139.1** (O&R, p. 139). With player-specific discount factors the payoff profile
`((1 − δᵢ) ∑ δᵢᵗ⁻¹ uᵢ(aᵗ))ᵢ` of a repeated game need not be a feasible payoff profile of the
constituent game: if `0 < δ₁ < δ₂ < 1` and `T ≥ 1`, the path that plays `a` (`u(a) = (1, 0)`)
for `T` periods and then `b` (`u(b) = (0, 1)`) forever has payoff profile `(1 − δ₁ᵀ, δ₂ᵀ)`,
whose sum exceeds `1`, while every feasible payoff profile has sum `1`. (With a common
discount factor the payoff profile `(1 − δᵀ, δᵀ)` lies on the line of feasible profiles, but it
is a feasible profile in the book's sense only if `δᵀ` is rational, the weights being rational.) -/
theorem exercise_139_1 {δ : Fin 2 → ℝ} (h0 : ∀ i, 0 < δ i) (h1 : ∀ i, δ i < 1)
    (h01 : δ 0 < δ 1) {T : ℕ} (hT : 1 ≤ T) :
    (discPayoff (δ 0) (stream exr139U (exr139Profile T) [] 0) = 1 - δ 0 ^ T ∧
      discPayoff (δ 1) (stream exr139U (exr139Profile T) [] 1) = δ 1 ^ T) ∧
    ¬ IsFeasible exr139U (fun i => discPayoff (δ i) (stream exr139U (exr139Profile T) [] i)) := by
  have hs0 : stream exr139U (exr139Profile T) [] 0 = fun t => 1 - exLate T t := by
    funext t
    change exr139U 0 (outcome (exr139Profile T) t) = _
    rw [outcome_exr139Profile]
    by_cases ht : t < T <;> simp [exr139U, exLate, ht]
  have hs1 : stream exr139U (exr139Profile T) [] 1 = exLate T := by
    funext t
    change exr139U 1 (outcome (exr139Profile T) t) = _
    rw [outcome_exr139Profile]
    by_cases ht : t < T <;> simp [exr139U, exLate, ht]
  have p0 : discPayoff (δ 0) (stream exr139U (exr139Profile T) [] 0) = 1 - δ 0 ^ T := by
    have hne : 1 - δ 0 ≠ 0 := (sub_pos.2 (h1 0)).ne'
    have := disc_tsum_sub (v := fun _ => (1 : ℝ)) (w := exLate T) (boundedStream_const 1)
      (boundedStream_exLate T) (h0 0).le (h1 0)
    rw [hs0, discPayoff, this, tsum_exLate (h0 0).le (h1 0)]
    simp only [mul_one]
    rw [tsum_geometric_of_lt_one (h0 0).le (h1 0)]
    field_simp
  have p1 : discPayoff (δ 1) (stream exr139U (exr139Profile T) [] 1) = δ 1 ^ T := by
    have hne : 1 - δ 1 ≠ 0 := (sub_pos.2 (h1 1)).ne'
    rw [hs1, discPayoff, tsum_exLate (h0 1).le (h1 1)]
    field_simp
  refine ⟨⟨p0, p1⟩, fun hf => ?_⟩
  have hsum := exr139_feasible_sum hf
  simp only [p0, p1] at hsum
  have : δ 0 ^ T < δ 1 ^ T := pow_lt_pow_left₀ h01 (h0 0).le (by omega)
  linarith

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strategies as machines (O&R §8.4, pp. 140-143)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.4 "Strategies as Machines"
(pp. 140-143). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Machines (reused by Chapter 9)

* `Machine Q I O`: a Moore machine with state set `Q`, input alphabet `I` and output alphabet
  `O` (`init`, `out`, `trans`). O&R's machine for player `i` of a repeated game (p. 140,
  `def_8_4_a`) is `RMachine A i Q := Machine Q (Profile A) (A i)`: the input is the whole action
  profile of the period. Chapter 9's machines, whose transitions read only the opponent's action,
  are `Machine Q (A j) (A i)`; `Machine.comap` (input preprocessing) turns them into Chapter 8
  machines: `opponentMachine j M`, with `opponentMachine_act` (actions, states, number of states)
  and `opponentMachine_executes`; `claim_8_4_d` shows the embedding is not onto.
* `Machine.state M h` (the state after the input history `h`, a left fold of `trans`),
  `Machine.act M h` (the action after `h`), `Machine.Executes M s` (`M` carries out the strategy
  `s`: `M.act h = s h` for every history), `Machine.numStates` (`Nat.card Q`),
  `Machine.startAt` (the same machine started in another state; `Machine.act_append`: the
  continuation of `M.act` after `h` is executed by `M` started in `M.state h`), `Machine.ofFun`
  (the history-recording machine, `claim_8_4_i`).
* Joint operation of a machine profile `M : (i : ι) → RMachine A i (Q i)` (`def_8_4_b`):
  `jointStep` (the state profile of the next period is a function of the current one: the profile
  is "Markovian"), `runState M t`, `runPath M t`, and `runPath_eq_outcome`: the outcome path of
  the machine profile is the outcome of the profile of executed strategies `execProfile M`.

## Results

* `def_8_4_a`, `def_8_4_b`; verbal `claim_8_4_c` (state names have no significance).
* `claim_8_4_d`: the grim strategy is executed by no machine whose transition reads only the
  opponent's action (the reason O&R's transitions read the whole profile).
* Example 141.1 (`grimMachine`, `example_141_1`; `claim_8_4_e`: no one-state machine executes the
  grim strategy, so two states is the minimum).
* Example 141.2 (`mOne`, `example_141_2`: every machine executing the strategy of `M₁` has at
  least four states, and `M₁` has four).
* Example 141.3 (`mTwo`, `pdMachines`, `figure_142_2`: the states, outcomes and payoffs of the
  first six periods; `claim_8_4_f`: from period 6 on the play cycles with period 5).
* `claim_8_4_g`: with finitely many players and finitely many states the state profiles and the
  outcomes are eventually periodic (`iterate_eventually_periodic`); `claim_8_4_h`: the cycle
  need not contain period 1.
* `claim_8_4_i`: every strategy is executed by some machine (states = histories).
* Exercise 143.1 (`exercise_143_1`: the "perfect square" strategy is executed by no machine with
  finitely many states), with the hypotheses that player `i` has two distinct actions and every
  action set is nonempty; `exercise_143_1_printed_false` and
  `exercise_143_1_printed_false_empty`: without two distinct actions, or with an empty action
  set, the claim fails (every strategy is then executed by a one-state machine).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation

/-! ## Generic machines -/

/-- A (Moore) machine with state set `Q`, input alphabet `I` and output alphabet `O`: an initial
state, an output function and a transition function. O&R's machine for player `i` (p. 140) has
`I = A` (action profiles) and `O = Aᵢ` (`RMachine`); the machines of Chapter 9 read only the
opponent's action (`I = Aⱼ`). -/
structure Machine (Q I O : Type*) where
  /-- The initial state `qᵢ⁰`. -/
  init : Q
  /-- The output function `fᵢ : Qᵢ → Aᵢ`. -/
  out : Q → O
  /-- The transition function `τᵢ : Qᵢ × A → Qᵢ` (curried). -/
  trans : Q → I → Q

namespace Machine

variable {Q I O I' : Type*}

/-- The state of `M` after reading the inputs `h` (in order) from the initial state. -/
def state (M : Machine Q I O) (h : List I) : Q := h.foldl M.trans M.init

/-- The output of `M` after the input history `h`: the strategy executed by `M` (O&R, p. 140). -/
def act (M : Machine Q I O) (h : List I) : O := M.out (M.state h)

/-- `M` executes (carries out) the strategy `s`: after every history it plays `s h`. -/
def Executes (M : Machine Q I O) (s : List I → O) : Prop := ∀ h, M.act h = s h

/-- The number of states of `M` (`Nat.card Q`; `0` if `Q` is infinite). -/
noncomputable def numStates (_M : Machine Q I O) : ℕ := Nat.card Q

/-- `M` with its inputs preprocessed by `f` (for instance an action profile read through the
opponent's action, which embeds Chapter 9 machines into Chapter 8 machines). -/
def comap (f : I' → I) (M : Machine Q I O) : Machine Q I' O :=
  ⟨M.init, M.out, fun q x => M.trans q (f x)⟩

/-- `M` started in the state `q` instead of its initial state. -/
def startAt (M : Machine Q I O) (q : Q) : Machine Q I O := ⟨q, M.out, M.trans⟩

/-- The history-recording machine of a strategy `s`: its state is the history so far. -/
def ofFun (s : List I → O) : Machine (List I) I O := ⟨[], s, fun h x => h ++ [x]⟩

theorem state_nil (M : Machine Q I O) : M.state [] = M.init := rfl

theorem state_append (M : Machine Q I O) (h g : List I) :
    M.state (h ++ g) = (M.startAt (M.state h)).state g := by
  simp [state, startAt, List.foldl_append]

theorem state_append_singleton (M : Machine Q I O) (h : List I) (x : I) :
    M.state (h ++ [x]) = M.trans (M.state h) x := by
  simp [state, List.foldl_append]

/-- The continuation of the strategy executed by `M` after `h` is executed by `M` started in the
state reached after `h`. -/
theorem act_append (M : Machine Q I O) (h g : List I) :
    M.act (h ++ g) = (M.startAt (M.state h)).act g := by
  simp only [act, state_append]
  rfl

theorem executes_act (M : Machine Q I O) : M.Executes M.act := fun _ => rfl

/-- A machine executes exactly one strategy, namely `M.act`. -/
theorem executes_iff (M : Machine Q I O) (s : List I → O) : M.Executes s ↔ M.act = s :=
  ⟨fun h => funext h, fun h g => congrFun h g⟩

theorem state_comap (f : I' → I) (M : Machine Q I O) (h : List I') :
    (M.comap f).state h = M.state (h.map f) := by
  simp only [state, comap, List.foldl_map]

theorem act_comap (f : I' → I) (M : Machine Q I O) (h : List I') :
    (M.comap f).act h = M.act (h.map f) := by
  simp only [act, state_comap]
  rfl

/-- If `M` executes `s`, then `M` with inputs preprocessed by `f` executes `h ↦ s (f h)`. -/
theorem executes_comap {f : I' → I} {M : Machine Q I O} {s : List I → O} (hM : M.Executes s) :
    (M.comap f).Executes (fun h => s (h.map f)) := fun h => by
  rw [act_comap, hM]

theorem state_ofFun (s : List I → O) (h : List I) : (ofFun s).state h = h := by
  have key : ∀ g : List I, List.foldl (fun h x => h ++ [x]) g h = g ++ h := by
    induction h with
    | nil => simp
    | cons x h ih => intro g; simp [ih]
  simpa [state, ofFun] using key []

theorem executes_ofFun (s : List I → O) : (ofFun s).Executes s := fun h => by
  simp only [act, state_ofFun]
  rfl

end Machine

/-! ## Machines of a repeated game -/

variable {ι : Type*} {A : ι → Type*}

/-- O&R's machine for player `i` in a repeated game (p. 140): states `Q`, input the action profile
of the period, output an action of player `i`. -/
abbrev RMachine (A : ι → Type*) (i : ι) (Q : Type*) := Machine Q (Profile A) (A i)

/-- A Chapter 9 machine of player `i` (transitions read only the action of player `j`, O&R
p. 164) as a Chapter 8 machine: the input profile is read through `a ↦ aⱼ`. -/
def opponentMachine {i : ι} (j : ι) {Q : Type*} (M : Machine Q (A j) (A i)) : RMachine A i Q :=
  M.comap (fun a => a j)

/-- The embedding of Chapter 9 machines: after a history `h` of profiles, the Chapter 8 machine
plays what the Chapter 9 machine plays after the record `h.map (· j)` of `j`'s actions; it has
the same states (so `claim_8_4_g` and every result on `RMachine`s apply to it). -/
theorem opponentMachine_act {i : ι} (j : ι) {Q : Type*} (M : Machine Q (A j) (A i))
    (h : RHist A) : (opponentMachine j M).act h = M.act (h.map (fun a => a j)) ∧
      (opponentMachine j M).state h = M.state (h.map (fun a => a j)) ∧
      (opponentMachine j M).numStates = M.numStates :=
  ⟨Machine.act_comap _ M h, Machine.state_comap _ M h, rfl⟩

/-- If the Chapter 9 machine `M` executes `s` (a function of `j`'s past actions), the embedded
machine executes the repeated-game strategy `h ↦ s (h.map (· j))`. -/
theorem opponentMachine_executes {i : ι} (j : ι) {Q : Type*} {M : Machine Q (A j) (A i)}
    {s : List (A j) → A i} (hM : M.Executes s) :
    (opponentMachine j M).Executes (fun h => s (h.map (fun a => a j))) :=
  Machine.executes_comap hM

/-- **Definition** (O&R, §8.4, p. 140). A machine for player `i` is a tuple
`⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩` with `qᵢ⁰ ∈ Qᵢ`, `fᵢ : Qᵢ → Aᵢ` and `τᵢ : Qᵢ × A → Qᵢ` (curried); every
such tuple is exactly one `RMachine`, whose executed strategy `M.act` is a strategy of the
repeated game. -/
theorem def_8_4_a {i : ι} {Q : Type*} (q0 : Q) (f : Q → A i) (τ : Q → Profile A → Q) :
    ∃! M : RMachine A i Q, M.init = q0 ∧ M.out = f ∧ M.trans = τ := by
  refine ⟨⟨q0, f, τ⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨q', f', τ'⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  rw [h1, h2, h3]

/-- **Claim** (O&R, §8.4, p. 140). Verbal: "the names of the states do not of course have any
significance". Precise kernel: relabelling the states by a bijection does not change the
executed strategy. -/
theorem claim_8_4_c {i : ι} {Q Q' : Type*} (M : RMachine A i Q) (e : Q ≃ Q') :
    (⟨e M.init, fun q => M.out (e.symm q), fun q a => e (M.trans (e.symm q) a)⟩ :
      RMachine A i Q').act = M.act := by
  funext h
  have key : ∀ g : RHist A, ∀ q,
      List.foldl (fun q a => e (M.trans (e.symm q) a)) (e q) g = e (List.foldl M.trans q g) := by
    intro g
    induction g with
    | nil => intro q; rfl
    | cons x g ih => intro q; simp [ih]
  simp only [Machine.act, Machine.state, key, Equiv.symm_apply_apply]

/-- The initial state profile of a machine profile. -/
def jointInit {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) : (i : ι) → Q i :=
  fun i => (M i).init

/-- The outcome chosen when the machines are in the state profile `q`. -/
def jointOut {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (q : (i : ι) → Q i) :
    Profile A := fun i => (M i).out (q i)

/-- The state profile of the next period: a function of the current state profile only (the
machine profile is "Markovian", O&R, p. 143). -/
def jointStep {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (q : (i : ι) → Q i) :
    (i : ι) → Q i := fun i => (M i).trans (q i) (jointOut M q)

/-- The state profile in (Lean) period `t` when the players use the machines `M`. -/
def runState {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) : (i : ι) → Q i :=
  (jointStep M)^[t] (jointInit M)

/-- The outcome in (Lean) period `t` when the players use the machines `M`. -/
def runPath {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) : Profile A :=
  jointOut M (runState M t)

/-- The strategy profile executed by the machine profile `M`. -/
def execProfile {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) : RProfile A :=
  fun i => (M i).act

theorem runState_zero {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) :
    runState M 0 = jointInit M := rfl

theorem runState_succ {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) :
    runState M (t + 1) = jointStep M (runState M t) := by
  rw [runState, runState, Function.iterate_succ_apply']

/-- The state of each machine in period `t` is its state after the history of the first `t`
periods of play of the executed strategies. -/
theorem runState_eq {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) :
    runState M t = fun i => (M i).state (histFrom (execProfile M) [] t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runState_succ, ih, histFrom_succ']
    funext i
    rw [Machine.state_append_singleton]
    rfl

/-- **Definition** (O&R, §8.4, p. 140). The operation of a machine profile: in the first period
each machine is in its initial state; in state `qᵢ` it plays `fᵢ(qᵢ)`; after the outcome `a` its
state becomes `τᵢ(qᵢ, a)`. Equivalently each machine plays, after the history `h`, the action
`fᵢ(τᵢ*(qᵢ⁰, h))` (`Machine.act`), and the outcome path of the machine profile is the outcome
of the profile of executed strategies. -/
theorem def_8_4_b {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) :
    runState M 0 = jointInit M ∧
    (∀ t, runPath M t = fun i => (M i).out (runState M t i)) ∧
    (∀ t i, runState M (t + 1) i = (M i).trans (runState M t i) (runPath M t)) ∧
    (∀ i h, (M i).act h = (M i).out ((M i).state h)) ∧
    runPath M = outcome (execProfile M) := by
  refine ⟨rfl, fun _ => rfl, fun t i => by rw [runState_succ]; rfl, fun _ _ => rfl, ?_⟩
  funext t
  rw [runPath, runState_eq]
  rfl

/-- The outcome path of a machine profile is the outcome of the executed strategy profile. -/
theorem runPath_eq_outcome {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) :
    runPath M = outcome (execProfile M) := (def_8_4_b M).2.2.2.2

/-- The outcome path of a profile of machines executing the strategies `s` is the outcome of `s`.
-/
theorem runPath_eq_outcome_of_executes {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i))
    {s : RProfile A} (hs : ∀ i, (M i).Executes (s i)) : runPath M = outcome s := by
  rw [runPath_eq_outcome]
  congr 1
  funext i h
  exact hs i h

/-! ## Every strategy is executed by a machine; eventual periodicity -/

/-- **Claim** (O&R, §8.4, p. 140: "The set `Qᵢ` is unrestricted"). Every strategy of the repeated
game is executed by some machine: take the finite histories as states, the empty history as
initial state, `τᵢ(h, a) = (h, a)` and `fᵢ = sᵢ`. (Contrast `exercise_143_1`: finitely many states
do not suffice.) -/
theorem claim_8_4_i {i : ι} (s : RStrategy A i) :
    ∃ M : RMachine A i (RHist A), M.Executes s :=
  ⟨Machine.ofFun s, Machine.executes_ofFun s⟩

/-- The iterates of a self-map of a finite set are eventually periodic (pigeonhole). -/
theorem iterate_eventually_periodic {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t → f^[t + p] x = f^[t] x := by
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun n => f^[n] x)
  have key : ∀ m n, m < n → f^[m] x = f^[n] x →
      ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t → f^[t + p] x = f^[t] x := by
    intro m n hlt he
    refine ⟨m, n - m, by omega, fun t ht => ?_⟩
    have h1 : t + (n - m) = (t - m) + n := by omega
    have h2 : t = (t - m) + m := by omega
    rw [h1, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, ← h2]
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h he
  · exact key n m h he.symm

/-- **Claim** (O&R, §8.4, pp. 142-143). "Whenever each player uses a machine with finitely many
states a cycle is eventually reached, though not necessarily in period 1", because each machine
reads only the outcome of the previous period (`jointStep`): with finitely many players and
finitely many states the sequences of state profiles and of outcomes are eventually periodic. -/
theorem claim_8_4_g [Finite ι] {Q : ι → Type*} [∀ i, Finite (Q i)]
    (M : (i : ι) → RMachine A i (Q i)) :
    ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t →
      runState M (t + p) = runState M t ∧ runPath M (t + p) = runPath M t := by
  obtain ⟨t₀, p, hp, h⟩ := iterate_eventually_periodic (jointStep M) (jointInit M)
  exact ⟨t₀, p, hp, fun t ht => ⟨h t ht, by rw [runPath, runPath]; exact congrArg _ (h t ht)⟩⟩

/-- Along the history in which the same input `x` arrives every period, the actions of a finite
machine are eventually periodic. -/
theorem Machine.act_replicate_eventually_periodic {Q I O : Type*} [Finite Q] (M : Machine Q I O)
    (x : I) : ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t →
      M.act (List.replicate (t + p) x) = M.act (List.replicate t x) := by
  have hs : ∀ t, M.state (List.replicate t x) = (fun q => M.trans q x)^[t] M.init := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ', Machine.state_append_singleton, ih,
        Function.iterate_succ_apply']
  obtain ⟨t₀, p, hp, h⟩ := iterate_eventually_periodic (fun q => M.trans q x) M.init
  exact ⟨t₀, p, hp, fun t ht => by simp only [Machine.act, hs, h t ht]⟩

/-! ## Exercise 143.1 -/

/-- The strategy of `exercise_143_1`: play `c` after histories whose length is a perfect square
and `d` otherwise. -/
def squareStrategy {i : ι} (c d : A i) : RStrategy A i := fun h =>
  if Nat.sqrt h.length * Nat.sqrt h.length = h.length then c else d

/-- The indicator of the perfect squares is not eventually periodic. -/
theorem not_eventually_periodic_squares (t₀ p : ℕ) (hp : 0 < p) :
    ∃ t, t₀ ≤ t ∧ (∃ m, m * m = t) ∧ ¬ ∃ m, m * m = t + p := by
  refine ⟨(t₀ + p) * (t₀ + p), by nlinarith, ⟨t₀ + p, rfl⟩, ?_⟩
  rintro ⟨m, hm⟩
  have h1 : t₀ + p < m := by
    by_contra hc'
    have hc : m ≤ t₀ + p := Nat.le_of_not_lt hc'
    nlinarith [Nat.mul_le_mul hc hc]
  have h2 : (t₀ + p + 1) * (t₀ + p + 1) ≤ m * m := Nat.mul_le_mul h1 h1
  nlinarith

/-- **Exercise 143.1** (O&R, p. 143). Not every strategy of an infinitely repeated game can be
executed by a machine with finitely many states: if player `i` has two distinct actions `c ≠ d`
(and every action set is nonempty), the strategy "play `c` iff the number of periods played so
far is a perfect square" (`squareStrategy`) is executed by no machine with a finite set of states.
Along the history in which a fixed profile is played every period, the actions of a finite
machine are eventually periodic, and the perfect squares are not. -/
theorem exercise_143_1 [∀ j, Nonempty (A j)] {i : ι} {c d : A i} (hcd : c ≠ d) (Q : Type*)
    [Finite Q] (M : RMachine A i Q) : ¬ M.Executes (squareStrategy c d) := by
  intro hM
  let x : Profile A := fun j => Classical.arbitrary (A j)
  obtain ⟨t₀, p, hp, hper⟩ := M.act_replicate_eventually_periodic x
  obtain ⟨t, ht, ⟨m, hm⟩, hn⟩ := not_eventually_periodic_squares t₀ p hp
  have e := hper t ht
  rw [hM, hM] at e
  have h1 : ¬ Nat.sqrt (t + p) * Nat.sqrt (t + p) = t + p := by
    rwa [← Nat.exists_mul_self]
  have h2 : Nat.sqrt t * Nat.sqrt t = t := by
    rw [← Nat.exists_mul_self]
    exact ⟨m, hm⟩
  simp only [squareStrategy, List.length_replicate, h1, h2, ↓reduceIte] at e
  exact hcd e.symm

/-- **Exercise 143.1, as printed** (O&R, p. 143): the claim needs some player with two distinct
actions. If every action set has at most one element, every strategy is executed by a machine
with a single state. -/
theorem exercise_143_1_printed_false [∀ j, Subsingleton (A j)] {i : ι} (s : RStrategy A i) :
    ∃ M : RMachine A i Unit, M.numStates = 1 ∧ M.Executes s :=
  ⟨⟨(), fun _ => s [], fun _ _ => ()⟩, by simp [Machine.numStates],
    fun _ => Subsingleton.elim _ _⟩

/-- **Exercise 143.1, as printed** (O&R, p. 143), second missing hypothesis: if some action set is
empty there are no outcomes, the only history is `∅`, and every strategy is executed by a
one-state machine (even if player `i` has two distinct actions). -/
theorem exercise_143_1_printed_false_empty [IsEmpty (Profile A)] {i : ι} (s : RStrategy A i) :
    ∃ M : RMachine A i Unit, M.numStates = 1 ∧ M.Executes s := by
  refine ⟨⟨(), fun _ => s [], fun _ _ => ()⟩, by simp [Machine.numStates], fun h => ?_⟩
  cases h with
  | nil => rfl
  | cons a _ => exact isEmptyElim a

/-! ## Machines in the repeated Prisoner's Dilemma (Examples 141.1-141.3) -/

/-- An outcome of the Prisoner's Dilemma of Figure 134.1 (action `0` is `C`, `1` is `D`). -/
abbrev PDOutcome := Profile (fun _ : Fin 2 => Fin 2)

/-- The grim strategy of the repeated Prisoner's Dilemma (O&R, p. 141; for either player): `C`
so long as both players have chosen `C` in every period in the past, otherwise `D`. -/
def grimStrategy (h : RHist (fun _ : Fin 2 => Fin 2)) : Fin 2 :=
  if ∀ a ∈ h, a = prof2 0 0 then 0 else 1

/-- The machine of Example 141.1 (Figure 141.1): states `𝒞 = 0` and `𝒟 = 1`, initial state `𝒞`,
`fᵢ(𝒞) = C`, `fᵢ(𝒟) = D`, `τᵢ(𝒞, (C, C)) = 𝒞` and `τᵢ(q, a) = 𝒟` otherwise. -/
def grimMachine : Machine (Fin 2) PDOutcome (Fin 2) :=
  ⟨0, id, fun q a => if q = 0 ∧ a = prof2 0 0 then 0 else 1⟩

/-- **Example 141.1** (O&R, p. 141). The two-state machine `grimMachine` carries out the grim
strategy (for either player). -/
theorem example_141_1 : grimMachine.Executes grimStrategy ∧ grimMachine.numStates = 2 := by
  refine ⟨fun h => ?_, by simp [Machine.numStates]⟩
  have key : grimMachine.state h = grimStrategy h := by
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h a ih =>
      rw [Machine.state_append_singleton, ih]
      simp only [grimMachine, grimStrategy, List.forall_mem_append]
      by_cases hh : ∀ b ∈ h, b = prof2 0 0 <;> by_cases ha : a = prof2 0 0 <;> simp [hh, ha]
  simp only [Machine.act, key]
  rfl

/-- **Claim** (O&R, §8.4, p. 141, Example 141.1: the machine is "the simplest one" carrying out the
grim strategy). Every machine executing the grim strategy has at least two states. -/
theorem claim_8_4_e {Q : Type*} (M : Machine Q PDOutcome (Fin 2))
    (hM : M.Executes grimStrategy) : Nontrivial Q ∧ (Finite Q → 2 ≤ Nat.card Q) := by
  have hne : M.state [] ≠ M.state [prof2 1 1] := by
    intro he
    have e1 := hM []
    have e2 := hM [prof2 1 1]
    simp only [Machine.act] at e1 e2
    rw [he, e2] at e1
    revert e1
    decide
  refine ⟨nontrivial_of_ne _ _ hne, fun _ => ?_⟩
  have := nontrivial_of_ne _ _ hne
  exact Finite.one_lt_card

/-- **Claim** (O&R, §8.4, p. 140). The input of the transition function must include the
player's own action: a strategy prescribes actions also after histories inconsistent with the
player's own plan. Precise kernel: for either player, the grim strategy is executed by no machine
whose transition reads only one player's action (`Machine.comap (fun a => a j)`, the form of the
machines of Chapter 9): the histories `((C, C))` and `((D, C))` (or `((C, D))`) look the same to
it, but grim plays `C` after the first and `D` after the second. -/
theorem claim_8_4_d (j : Fin 2) {Q : Type*} (M : Machine Q (Fin 2) (Fin 2)) :
    ¬ (M.comap (fun a : PDOutcome => a j)).Executes grimStrategy := by
  intro hM
  obtain ⟨x, hx, hcc, hg⟩ : ∃ x : PDOutcome, x j = 0 ∧ (prof2 0 0 : PDOutcome) j = 0 ∧
      grimStrategy [x] = 1 := by
    fin_cases j
    · exact ⟨prof2 0 1, rfl, rfl, by decide⟩
    · exact ⟨prof2 1 0, rfl, rfl, by decide⟩
  have e1 := hM [prof2 0 0]
  have e2 := hM [x]
  rw [Machine.act_comap] at e1 e2
  simp only [List.map_cons, List.map_nil, hx, hcc] at e1 e2
  rw [e1, hg] at e2
  revert e2
  decide

/-- The machine `M₁` of Example 141.2 (Figure 141.2) for player 1: states `P₀, …, P₃` (`Fin 4`),
initial state `P₀`; it plays `C` in `P₀` and `D` otherwise; from `P₀` it stays in `P₀` if player
2 plays `C` and moves to `P₁` if he plays `D`; `P₁ → P₂ → P₃ → P₀` whatever the outcome. -/
def mOne : Machine (Fin 4) PDOutcome (Fin 2) :=
  ⟨0, fun q => if q = 0 then 0 else 1, fun q a => if q = 0 then (if a 1 = 0 then 0 else 1)
    else q + 1⟩

/-- **Example 141.2** (O&R, p. 141). The machine `M₁` plays `C` as long as player 2 plays `C`; if
player 2 plays `D` when it should play `C`, it plays `D` for three periods and then reverts to
`C`. It has four states, and "a machine must have at least four states in order to carry out
this strategy": every machine (with finitely many states) executing the strategy of `M₁` has at
least four. (The histories `∅`, `((C, D))`, `((C, D), (C, C))`, `((C, D), (C, C), (C, C))` lead to
pairwise different states, because the continuations of the strategy after them differ.) -/
theorem example_141_2 :
    mOne.numStates = 4 ∧
    (∀ n, mOne.act (List.replicate n (prof2 0 0)) = 0) ∧
    (mOne.act [prof2 0 1] = 1 ∧ mOne.act [prof2 0 1, prof2 0 0] = 1 ∧
      mOne.act [prof2 0 1, prof2 0 0, prof2 0 0] = 1 ∧
      mOne.act [prof2 0 1, prof2 0 0, prof2 0 0, prof2 0 0] = 0) ∧
    ∀ (Q : Type*) [Finite Q] (M : Machine Q PDOutcome (Fin 2)), M.Executes mOne.act →
      4 ≤ Nat.card Q := by
  refine ⟨by simp [Machine.numStates], fun n => ?_, by decide, fun Q _ M hM => ?_⟩
  · have hs : mOne.state (List.replicate n (prof2 0 0)) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ', Machine.state_append_singleton, ih]
        rfl
    simp only [Machine.act, hs]
    rfl
  · let cc : PDOutcome := prof2 0 0
    let cd : PDOutcome := prof2 0 1
    let hs : Fin 4 → RHist (fun _ : Fin 2 => Fin 2) := ![[], [cd], [cd, cc], [cd, cc, cc]]
    let sig : Fin 4 → Fin 2 × Fin 2 × Fin 2 := fun k =>
      (mOne.act (hs k), mOne.act (hs k ++ [cc]), mOne.act (hs k ++ [cc, cc]))
    have hsig : Function.Injective sig := by decide
    have hinj : Function.Injective fun k => M.state (hs k) := by
      intro k l hkl
      apply hsig
      have hg : ∀ g, mOne.act (hs k ++ g) = mOne.act (hs l ++ g) := by
        intro g
        rw [← hM, ← hM, Machine.act_append, Machine.act_append]
        simp only at hkl
        rw [hkl]
      have h0 := hg []
      rw [List.append_nil, List.append_nil] at h0
      simp only [sig, h0, hg [cc], hg [cc, cc]]
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this

/-- The machine `M₂` of Example 141.3 (Figure 142.1) for player 2: states `R₀, R₁` (`Fin 2`),
initial state `R₀`, plays `C` in `R₀` and `D` in `R₁`; it moves to `R₁` whenever player 1 plays
`C` and to `R₀` whenever player 1 plays `D`. -/
def mTwo : Machine (Fin 2) PDOutcome (Fin 2) :=
  ⟨0, id, fun _ a => if a 0 = 0 then 1 else 0⟩

/-- The state sets of `(M₁, M₂)`: `Fin 4` for player 1 and `Fin 2` for player 2. -/
def pdQ : Fin 2 → Type := prof2 (B := fun _ => Type) (Fin 4) (Fin 2)

/-- The machine profile `(M₁, M₂)` of Example 141.3. -/
def pdMachines : (i : Fin 2) → RMachine (fun _ : Fin 2 => Fin 2) i (pdQ i) :=
  prof2 (B := fun i => RMachine (fun _ : Fin 2 => Fin 2) i (pdQ i)) mOne mTwo

/-- **Example 141.3 and Figure 142.2** (O&R, pp. 141-142). When player 1 uses `M₁` and player 2
uses `M₂`, the states, outcomes and payoffs of the first six periods are
`(P₀, R₀), (C, C), (3, 3)`; `(P₀, R₁), (C, D), (0, 4)`; `(P₁, R₁), (D, D), (1, 1)`;
`(P₂, R₀), (D, C), (4, 0)`; `(P₃, R₀), (D, C), (4, 0)`; `(P₀, R₀), (C, C), (3, 3)`. -/
theorem figure_142_2 :
    (runState pdMachines 0 0 = (0 : Fin 4) ∧ runState pdMachines 0 1 = (0 : Fin 2) ∧
      runPath pdMachines 0 = prof2 0 0) ∧
    (runState pdMachines 1 0 = (0 : Fin 4) ∧ runState pdMachines 1 1 = (1 : Fin 2) ∧
      runPath pdMachines 1 = prof2 0 1) ∧
    (runState pdMachines 2 0 = (1 : Fin 4) ∧ runState pdMachines 2 1 = (1 : Fin 2) ∧
      runPath pdMachines 2 = prof2 1 1) ∧
    (runState pdMachines 3 0 = (2 : Fin 4) ∧ runState pdMachines 3 1 = (0 : Fin 2) ∧
      runPath pdMachines 3 = prof2 1 0) ∧
    (runState pdMachines 4 0 = (3 : Fin 4) ∧ runState pdMachines 4 1 = (0 : Fin 2) ∧
      runPath pdMachines 4 = prof2 1 0) ∧
    (runState pdMachines 5 0 = (0 : Fin 4) ∧ runState pdMachines 5 1 = (0 : Fin 2) ∧
      runPath pdMachines 5 = prof2 0 0) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩,
    ⟨rfl, rfl, ?_⟩⟩ <;> funext i <;> fin_cases i <;> rfl

/-- **Figure 142.2** (O&R, p. 142), payoff column: in the first six periods of the play of
`(M₁, M₂)` the payoffs are `(3, 3), (0, 4), (1, 1), (4, 0), (4, 0), (3, 3)`. -/
theorem figure_142_2_payoffs (t : Fin 6) :
    pdU 0 (runPath pdMachines t) = ![3, 0, 1, 4, 4, 3] t ∧
    pdU 1 (runPath pdMachines t) = ![3, 4, 1, 0, 0, 3] t := by
  obtain ⟨⟨-, -, h0⟩, ⟨-, -, h1⟩, ⟨-, -, h2⟩, ⟨-, -, h3⟩, ⟨-, -, h4⟩, ⟨-, -, h5⟩⟩ := figure_142_2
  fin_cases t <;>
    simp [h0, h1, h2, h3, h4, h5, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
      prisonersDilemmaU₂]

/-- **Claim** (O&R, §8.4, p. 142). Under `(M₁, M₂)` the pair of states in period 6 is the same
as in period 1; "subsequently the states and outcomes cycle, following the pattern in the first
five periods". -/
theorem claim_8_4_f :
    runState pdMachines 5 = runState pdMachines 0 ∧
    ∀ t, runState pdMachines (t + 5) = runState pdMachines t ∧
      runPath pdMachines (t + 5) = runPath pdMachines t := by
  have h5 : runState pdMachines 5 = runState pdMachines 0 := by
    funext i
    fin_cases i <;> rfl
  have hs : ∀ t, runState pdMachines (t + 5) = runState pdMachines t := by
    intro t
    rw [runState, Function.iterate_add_apply]
    exact congrArg ((jointStep pdMachines)^[t]) h5
  exact ⟨h5, fun t => ⟨hs t, by rw [runPath, runPath, hs]⟩⟩

/-- The machine of `claim_8_4_h` for player 2: plays `D` in the first period and `C` forever
after (states `0` and `1`, absorbing in `1`). -/
def dOnceMachine : Machine (Fin 2) PDOutcome (Fin 2) :=
  ⟨0, fun q => if q = 0 then 1 else 0, fun _ _ => 1⟩

/-- The machine profile (grim, `dOnceMachine`) of `claim_8_4_h`. -/
def claimHMachines : (i : Fin 2) → RMachine (fun _ : Fin 2 => Fin 2) i (Fin 2) :=
  prof2 (B := fun i => RMachine (fun _ : Fin 2 => Fin 2) i (Fin 2)) grimMachine dOnceMachine

/-- **Claim** (O&R, §8.4, p. 143). A cycle is eventually reached, "though not necessarily in
period 1": if player 1 uses the grim machine and player 2 a machine that plays `D` once and then
`C` forever, the outcomes are `(C, D)` and then `(D, C)` forever, so the outcome path is
eventually periodic (from period 2, with period 1) but no cycle contains period 1. -/
theorem claim_8_4_h :
    runPath claimHMachines 0 = prof2 0 1 ∧ (∀ t, runPath claimHMachines (t + 1) = prof2 1 0) ∧
    ¬ ∃ p, 0 < p ∧ ∀ t, runPath claimHMachines (t + p) = runPath claimHMachines t := by
  have hs : ∀ t, runState claimHMachines (t + 1) = fun _ => 1 := by
    intro t
    induction t with
    | zero => funext i; fin_cases i <;> rfl
    | succ t ih =>
      rw [runState_succ, ih]
      funext i
      fin_cases i <;> rfl
  have h0 : runPath claimHMachines 0 = prof2 0 1 := by
    funext i
    fin_cases i <;> rfl
  have h1 : ∀ t, runPath claimHMachines (t + 1) = prof2 1 0 := by
    intro t
    rw [runPath, hs]
    funext i
    fin_cases i <;> rfl
  refine ⟨h0, h1, ?_⟩
  rintro ⟨p, hp, hper⟩
  have e := hper 0
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.zero_add, h1, h0] at e
  exact absurd (prof2_inj.mp e).1 (by decide)

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Trigger strategies: Nash folk theorems (O&R §8.5, pp. 143-146)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.5 "Trigger Strategies: Nash
Folk Theorems" (pp. 143-146). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Minmax payoffs and punishments
* `def_8_5_b`: player `i`'s minmax payoff `vᵢ = min_{a₋ᵢ} max_{aᵢ} uᵢ(a₋ᵢ, aᵢ)` (143.2) is MWG's
  `minimaxValue u i` (the infimum over full profiles of the best-reply value
  `bestReplyValue u i x`, which ignores `xᵢ`: `bestReplyValue_update_self`); for finite games the
  minimum and maximum are attained (`exists_isMinmaxProfile`, `exists_isBestResp`).
* `IsEnforceable`, `IsStrictlyEnforceable` and the outcome versions (`def_8_5_c`); `punish u j`
  (a profile whose `-j` part is a minmaximiser `p₋ⱼ`) and `bestResp u i x` (`bᵢ(x₋ᵢ)`,
  `def_8_5_d`), with the bridge `isBestResp_iff_mem_bestResponse` to project 01's `Bᵢ`.
* `claim_8_5_e`: minmaximisers and best responses depend only on the preferences.
* `claim_8_5_f`: with mixed punishments (project 02) the minmax payoff can only fall
  (`mixedMinmax_le_minimaxValue`), strictly in Matching Pennies (pure `1`, mixed `≤ 0`).

## Feasible payoffs and cycles
* `isFeasible_iff_nat`: rational weights `αₐ = βₐ/γ` with integers `βₐ`; `claim_8_5_a`: the
  path repeating a cycle with `βₐ` copies of every `a` has limit of means payoff profile
  `w = ∑ₐ (βₐ/γ)u(a)` (`hasLoMPayoff_periodic`).

## Nash folk theorems
* Proposition 144.1 (`proposition_144_1_lom`, `proposition_144_1_disc`): Nash equilibrium payoff
  profiles are enforceable; the subgame perfect version at every history (`minimax_le_discPayoff`)
  is derived from MWG's `minimax_le_spne_value` through the bridge `isSPE_disc_iff_isRepeatedSPNE`.
* Exercise 144.2 (`exercise_144_2`): against any machine of player 2, the machine that copies
  player 2's machine and best-responds to its output gives player 1 at least `v₁` every period.
* The trigger profile `trigger u p` supporting a target path `p` (first single deviant `j ≠ i`
  punished by `p₋ⱼ` forever); `trigger_isNE_lom` (for any target path with limit of means
  payoffs `w ≥ v`), Proposition 144.3 (`proposition_144_3`), Exercise 145.1 (`triggerMachine`,
  `exercise_145_1`), Proposition 145.2 (`proposition_145_2`, with the uniform Abelian limit
  `periodic_disc_uniform`).
* `claim_8_5_g_printed_false` and the corrected inclusions `claim_8_5_g`.
* Claims 8.5 (i)-(k) on `G₁` (the Prisoner's Dilemma) and `G₂` (Figure 146.1): `claim_8_5_i`,
  `claim_8_5_j`, `claim_8_5_k` (the trigger profile `gTwoTrigger` is a Nash equilibrium but not
  subgame perfect), and Exercise 146.1 (`exercise_146_1`, via `minimax_le_discPayoff` at the
  history after player 2's deviation).
* Cross-check with MWG's two-player `folk_theorem`: `proposition_145_2_mwg` (an SPE, hence a Nash
  equilibrium, with payoff profile exactly `w`, for positive real weights).
* Claim 8.5 (h) (other strategies, e.g. those of Proposition 146.2, also prove Proposition 144.3)
  is in the next module.

Departures: the trigger strategy measures deviations against the target path also during a
punishment, and "a single player other than `i` deviated" is read as "exactly one player
deviated, and he is not `i`" (corrections file).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Minmax payoffs (143.2) -/

/-- The best-reply value `max_{aᵢ} uᵢ(x₋ᵢ, aᵢ)` does not depend on `xᵢ`. -/
theorem bestReplyValue_update_self [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι)
    (x : Profile A) (b : A i) :
    bestReplyValue u i (Function.update x i b) = bestReplyValue u i x := by
  simp only [bestReplyValue, Function.update_idem]

/-- `a` is a best response of player `i` to `x₋ᵢ` (payoff form). -/
def IsBestResp [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) (a : A i) : Prop :=
  ∀ b, u i (Function.update x i b) ≤ u i (Function.update x i a)

/-- A best response attains the best-reply value. -/
theorem bestReplyValue_eq_of_isBestResp [DecidableEq ι] {u : ι → Profile A → ℝ} {i : ι}
    {x : Profile A} {a : A i} (ha : IsBestResp u i x a) :
    bestReplyValue u i x = u i (Function.update x i a) :=
  have : Nonempty (A i) := ⟨a⟩
  le_antisymm (ciSup_le ha) (le_ciSup (f := fun b => u i (Function.update x i b))
    ⟨u i (Function.update x i a), by rintro _ ⟨b, rfl⟩; exact ha b⟩ a)

/-- In a finite game every `x₋ᵢ` has a best response. -/
theorem exists_isBestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) : ∃ a, IsBestResp u i x a := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun b => u i (Function.update x i b)
  exact ⟨a, ha⟩

/-- **Definition** (O&R, §8.5, p. 144). `bᵢ(x₋ᵢ)`: a chosen best response of player `i`. -/
noncomputable def bestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) : A i :=
  Classical.choose (exists_isBestResp u i x)

theorem isBestResp_bestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) : IsBestResp u i x (bestResp u i x) :=
  Classical.choose_spec (exists_isBestResp u i x)

/-- Playing `bᵢ(x₋ᵢ)` against `x₋ᵢ` yields the best-reply value. -/
theorem u_update_bestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) :
    u i (Function.update x i (bestResp u i x)) = bestReplyValue u i x :=
  (bestReplyValue_eq_of_isBestResp (isBestResp_bestResp u i x)).symm

/-- Bridge to project 01: `a` is a best response in the payoff sense iff `a ∈ Bᵢ(x₋ᵢ)` in the
strategic game `⟨N, (Aᵢ), (≿ᵢ)⟩` represented by `u`. -/
theorem isBestResp_iff_mem_bestResponse [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι)
    (x : Profile A) (a : A i) :
    IsBestResp u i x a ↔ a ∈ (StrategicGame.ofPayoff ⟨u⟩).bestResponse i (others x i) := by
  rw [StrategicGame.mem_bestResponse_iff_update]
  rfl

/-- With payoffs bounded by `M`, the minmax payoff is at most every best-reply value. -/
theorem minimaxValue_le_bestReplyValue [DecidableEq ι] {u : ι → Profile A → ℝ} {M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (i : ι) (x : Profile A) :
    minimaxValue u i ≤ bestReplyValue u i x :=
  ciInf_le ⟨-M, fun _ ⟨y, hy⟩ => hy ▸ bestReplyValue_ge hu i y⟩ x

/-- `p` attains the minimum in (143.2) (its `-i` part is a minmaximiser `p₋ᵢ`). -/
def IsMinmaxProfile [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι) (p : Profile A) : Prop :=
  ∀ x, bestReplyValue u i p ≤ bestReplyValue u i x

/-- In a finite game the minimum in (143.2) is attained. -/
theorem exists_isMinmaxProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (i : ι) : ∃ p, IsMinmaxProfile u i p :=
  Finite.exists_min (bestReplyValue u i)

/-- A minmax profile attains the minmax payoff (bounded payoffs). -/
theorem bestReplyValue_eq_of_isMinmaxProfile [DecidableEq ι] {u : ι → Profile A → ℝ} {M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) {i : ι} {p : Profile A} (hp : IsMinmaxProfile u i p) :
    bestReplyValue u i p = minimaxValue u i :=
  le_antisymm (by have : Nonempty (Profile A) := ⟨p⟩; exact le_ciInf hp)
    (minimaxValue_le_bestReplyValue hu i p)

/-- **Definition** (O&R, §8.5, p. 143, (143.2)). Player `i`'s minmax payoff
`vᵢ = min_{a₋ᵢ ∈ A₋ᵢ} max_{aᵢ ∈ Aᵢ} uᵢ(a₋ᵢ, aᵢ)` is MWG's (pure) `minimaxValue u i`; in a finite
game the minimum is attained at some `p` and the maximum against `p₋ᵢ` at some `aᵢ`. The
minimisation over full profiles is a minimisation over `A₋ᵢ` (`bestReplyValue_update_self`). -/
theorem def_8_5_b [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) :
    minimaxValue u i = (⨅ x : Profile A, ⨆ a : A i, u i (Function.update x i a)) ∧
      ∃ p a, (∀ x b, u i (Function.update p i b) ≤ bestReplyValue u i x) ∧
        u i (Function.update p i a) = minimaxValue u i := by
  refine ⟨rfl, ?_⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨p, hp⟩ := exists_isMinmaxProfile u i
  obtain ⟨a, ha⟩ := exists_isBestResp u i p
  refine ⟨p, a, fun x b => (ha b).trans ?_, ?_⟩
  · rw [← bestReplyValue_eq_of_isBestResp ha]
    exact hp x
  · rw [← bestReplyValue_eq_of_isBestResp ha, bestReplyValue_eq_of_isMinmaxProfile hM hp]

/-- **Definition** (O&R, §8.5, p. 143). `w` is *enforceable* if `wᵢ ≥ vᵢ` for all `i`. -/
def IsEnforceable [DecidableEq ι] (u : ι → Profile A → ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, minimaxValue u i ≤ w i

/-- **Definition** (O&R, §8.5, p. 143). `w` is *strictly enforceable* if `wᵢ > vᵢ` for all
`i`. -/
def IsStrictlyEnforceable [DecidableEq ι] (u : ι → Profile A → ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, minimaxValue u i < w i

/-- **Definition** (O&R, §8.5, p. 143). An outcome `a` is (strictly) enforceable if `u(a)` is. -/
def IsEnforceableOutcome [DecidableEq ι] (u : ι → Profile A → ℝ) (a : Profile A) : Prop :=
  IsEnforceable u (payoffVec u a)

/-- **Definition** (O&R, §8.5, p. 143). A strictly enforceable outcome. -/
def IsStrictlyEnforceableOutcome [DecidableEq ι] (u : ι → Profile A → ℝ) (a : Profile A) :
    Prop :=
  IsStrictlyEnforceable u (payoffVec u a)

/-- **Definition** (O&R, §8.5, p. 143; footnote 1: "individually rational" in much of the
literature). Strict enforceability implies enforceability, and an outcome is (strictly)
enforceable iff `uᵢ(a) ≥ vᵢ` (`> vᵢ`) for all `i`. -/
theorem def_8_5_c [DecidableEq ι] (u : ι → Profile A → ℝ) (w : ι → ℝ) (a : Profile A) :
    (IsStrictlyEnforceable u w → IsEnforceable u w) ∧
      (IsEnforceableOutcome u a ↔ ∀ i, minimaxValue u i ≤ u i a) ∧
      (IsStrictlyEnforceableOutcome u a ↔ ∀ i, minimaxValue u i < u i a) :=
  ⟨fun h i => (h i).le, Iff.rfl, Iff.rfl⟩

/-- `punish u j`: a profile whose `-j` part is the punishment `p₋ⱼ` of player `j` (a solution of
(143.2) for `j`); its `j` component is irrelevant. -/
noncomputable def punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) : Profile A :=
  Classical.choose (exists_isMinmaxProfile u j)

theorem isMinmaxProfile_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (j : ι) : IsMinmaxProfile u j (punish u j) :=
  Classical.choose_spec (exists_isMinmaxProfile u j)

/-- Against the punishment `p₋ⱼ`, every action of `j` yields at most `vⱼ`. -/
theorem u_update_punish_le [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) (b : A j) :
    u j (Function.update (punish u j) j b) ≤ minimaxValue u j := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  rw [← bestReplyValue_eq_of_isMinmaxProfile hM (isMinmaxProfile_punish u j)]
  exact le_bestReplyValue hM j _ b

/-- **Definition** (O&R, §8.5, pp. 143-144). `p₋ⱼ` holds player `j` down to `vⱼ` whatever he
does, and no other punishment does better: `p₋ⱼ` is the most severe punishment; `bᵢ(x₋ᵢ)` is a
best response, which attains `max_{aᵢ} uᵢ(x₋ᵢ, aᵢ)`. -/
theorem def_8_5_d [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) (x : Profile A) :
    (∀ b, u j (Function.update (punish u j) j b) ≤ minimaxValue u j) ∧
      minimaxValue u j ≤ u j (Function.update x j (bestResp u j x)) ∧
      bestResp u j x ∈ (StrategicGame.ofPayoff ⟨u⟩).bestResponse j (others x j) := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  refine ⟨u_update_punish_le u j, ?_, (isBestResp_iff_mem_bestResponse u j x _).1
    (isBestResp_bestResp u j x)⟩
  rw [u_update_bestResp u j x]
  exact minimaxValue_le_bestReplyValue hM j x

/-- **Claim** (O&R, §8.5, p. 144). `p₋ᵢ` and `bᵢ` depend only on the players' preferences over
`A`, not on the payoff representations: if `uᵢ` and `u'ᵢ` represent the same ordering, they
have the same best responses and the same solutions of (143.2). (The value `vᵢ` itself depends
on the representation.) -/
theorem claim_8_5_e [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u u' : ι → Profile A → ℝ} {i : ι} (hrep : ∀ a b, u i a ≤ u i b ↔ u' i a ≤ u' i b) :
    (∀ x a, IsBestResp u i x a ↔ IsBestResp u' i x a) ∧
      ∀ p, IsMinmaxProfile u i p ↔ IsMinmaxProfile u' i p := by
  have hb : ∀ x a, IsBestResp u i x a ↔ IsBestResp u' i x a :=
    fun x a => forall_congr' fun b => hrep _ _
  refine ⟨hb, fun p => forall_congr' fun x => ?_⟩
  rw [bestReplyValue_eq_of_isBestResp (isBestResp_bestResp u i x),
    bestReplyValue_eq_of_isBestResp (isBestResp_bestResp u i p),
    bestReplyValue_eq_of_isBestResp ((hb x _).1 (isBestResp_bestResp u i x)),
    bestReplyValue_eq_of_isBestResp ((hb p _).1 (isBestResp_bestResp u i p))]
  exact hrep _ _

/-! ## Mixed punishments (claim 8.5 (f)) -/

open OR.MixedCorrelatedEvolutionary in
/-- The mixed minmax payoff `min_{α₋ᵢ} max_{aᵢ} Uᵢ(α₋ᵢ, aᵢ)` (punishers randomise
independently; project 02's mixed profiles and expected payoffs). -/
noncomputable def mixedMinmax [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (u : ι → Profile A → ℝ) (i : ι) : ℝ :=
  ⨅ α : MixedProfile A, ⨆ a : A i, expectedPayoff ⟨u⟩ (Function.update α i (degenerate a)) i

open OR.MixedCorrelatedEvolutionary in
/-- The mixed minmax payoff is at most the value of any mixed punishment. -/
theorem mixedMinmax_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (i : ι)
    (α : MixedProfile A) :
    mixedMinmax u i ≤ ⨆ a : A i, expectedPayoff ⟨u⟩ (Function.update α i (degenerate a)) i := by
  have hK : ∀ β : MixedProfile A, |expectedPayoff ⟨u⟩ β i| ≤ ∑ s, |u i s| := fun β =>
    MWG.SimultaneousMoveGames.abs_mixedPayoff_le _ (isMixedProfile_mixedVals β) i
  refine ciInf_le ⟨-∑ s, |u i s|, ?_⟩ α
  rintro _ ⟨β, rfl⟩
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (A i))
  refine (neg_le_of_abs_le (hK _)).trans (le_ciSup (f := fun a =>
    expectedPayoff ⟨u⟩ (Function.update β i (degenerate a)) i) ⟨∑ s, |u i s|, ?_⟩ a₀)
  rintro _ ⟨a, rfl⟩
  exact (le_abs_self _).trans (hK _)

open OR.MixedCorrelatedEvolutionary in
/-- With randomised punishments the minmax payoff can only fall: `mixed vᵢ ≤ vᵢ` (a pure
punishment is a degenerate mixed one). -/
theorem mixedMinmax_le_minimaxValue [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (i : ι) :
    mixedMinmax u i ≤ minimaxValue u i := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨p, hp⟩ := exists_isMinmaxProfile u i
  refine (mixedMinmax_le u i (fun j => degenerate (p j))).trans (le_of_eq ?_)
  rw [← bestReplyValue_eq_of_isMinmaxProfile hM hp]
  unfold bestReplyValue
  congr 1
  funext a
  exact expectedPayoff_degenerate_update ⟨u⟩ p i a i

/-- Matching Pennies payoffs (project 01, Figure 17.3). -/
def mpU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ := matchingPenniesPayoff.payoff

/-- The uniform mixed strategy on `Fin 2`. -/
noncomputable def halfMixed : OR.MixedCorrelatedEvolutionary.MixedStrategy (Fin 2) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩

open OR.MixedCorrelatedEvolutionary in
/-- **Claim** (O&R, §8.5, p. 144). Punishments are restricted to be deterministic; allowing the
punishers to randomise changes the enforceable payoffs. In general the mixed minmax payoff is
at most the pure one (`mixedMinmax_le_minimaxValue`); in Matching Pennies player 1's pure minmax
payoff is `1` but player 2's uniform randomisation holds him to `0`, so the mixed minmax payoff
is `≤ 0 < 1`. (The remark that randomisation does not change "the structure of the set of
equilibria" is verbal.) -/
theorem claim_8_5_f :
    minimaxValue mpU 0 = 1 ∧ mixedMinmax mpU 0 ≤ 0 ∧ mixedMinmax mpU 0 < minimaxValue mpU 0 := by
  have hbr : ∀ x, bestReplyValue mpU 0 x = 1 := by
    intro x
    have hx : ∀ b, Function.update x 0 b = prof2 b (x 1) := fun b => by
      rw [eq_prof2 x, update_prof2_zero]; rfl
    have hbest : IsBestResp mpU 0 x (x 1) := fun b => by
      simp only [mpU, hx, (matchingPenniesPayoff_apply _ _).1]
      split_ifs <;> norm_num
    rw [bestReplyValue_eq_of_isBestResp hbest, mpU, hx, (matchingPenniesPayoff_apply _ _).1]
    simp
  have h1 : minimaxValue mpU 0 = 1 := by
    simp only [minimaxValue, hbr, ciInf_const]
  have h2 : mixedMinmax mpU 0 ≤ 0 := by
    refine (mixedMinmax_le mpU 0 (fun _ => halfMixed)).trans (le_of_eq ?_)
    have hE : ∀ a : Fin 2, expectedPayoff ⟨mpU⟩
        (Function.update (fun _ => halfMixed) 0 (degenerate a)) 0 = 0 := by
      intro a
      have he : Function.update (fun _ : Fin 2 => halfMixed) 0 (degenerate a) =
          Function.update (fun j => degenerate
            ((prof2 a 0 : Profile (fun _ : Fin 2 => Fin 2)) j)) 1 halfMixed := by
        funext j
        fin_cases j <;> rfl
      rw [he, expectedPayoff_update_eq_sum]
      simp only [expectedPayoff_degenerate_update, Fin.sum_univ_two, update_prof2_one, mpU,
        (matchingPenniesPayoff_apply _ _).1, halfMixed]
      fin_cases a <;> norm_num
    simp only [hE, ciSup_const]
  exact ⟨h1, h2, by linarith⟩

/-! ## Feasible payoff profiles as cycle averages (claim 8.5 (a)) -/

/-- **Definition** (O&R, §8.5, p. 143). A feasible payoff profile has integer weights: `w` is
feasible iff `w = ∑ₐ (βₐ/γ) u(a)` for some natural numbers `βₐ` with `γ = ∑ₐ βₐ > 0`. -/
theorem isFeasible_iff_nat [Fintype (Profile A)] (u : ι → Profile A → ℝ) (w : ι → ℝ) :
    IsFeasible u w ↔ ∃ β : Profile A → ℕ, 0 < ∑ a, β a ∧
      ∀ i, w i = ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a := by
  constructor
  · rintro ⟨α, hα0, hα1, hw⟩
    set D : ℕ := ∏ a, (α a).den with hD
    have hDpos : 0 < D := Finset.prod_pos fun a _ => (α a).den_pos
    set β : Profile A → ℕ := fun a => (α a).num.toNat * (D / (α a).den) with hβ
    have hβq : ∀ a, (β a : ℚ) = α a * D := by
      intro a
      have hdvd : (α a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
      have hnum : (((α a).num.toNat : ℤ) : ℚ) = (α a).num := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hα0 a))]
      have hcancel : ((D / (α a).den : ℕ) : ℚ) * (α a).den = D := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden : ((α a).den : ℚ) ≠ 0 := by exact_mod_cast (α a).den_ne_zero
      simp only [hβ, Nat.cast_mul]
      rw [← Int.cast_natCast, hnum]
      conv_rhs => rw [← Rat.num_div_den (α a)]
      field_simp
      linear_combination ((α a).num : ℚ) * hcancel
    have hsum : ((∑ b, β b : ℕ) : ℚ) = D := by
      push_cast
      simp only [hβq, ← Finset.sum_mul, hα1, one_mul]
    have hsumN : ∑ b, β b = D := by exact_mod_cast hsum
    refine ⟨β, hsumN ▸ hDpos, fun i => ?_⟩
    rw [hw i]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hq : α a = (β a : ℚ) / ((∑ b, β b : ℕ) : ℚ) := by
      rw [hsum, hβq, mul_div_assoc, div_self (by exact_mod_cast hDpos.ne'), mul_one]
    rw [hq]
    push_cast
    ring
  · rintro ⟨β, hpos, hw⟩
    refine ⟨fun a => (β a : ℚ) / ((∑ b, β b : ℕ) : ℚ), fun a => by positivity, ?_, fun i => ?_⟩
    · have hne : ((∑ b, β b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      change ∑ a, (β a : ℚ) / ((∑ b, β b : ℕ) : ℚ) = 1
      rw [← Finset.sum_div, ← Nat.cast_sum, div_self hne]
    · rw [hw i]
      push_cast
      rfl

/-- The path repeating the cycle `c` of length `γ`: `cyclePath hγ c t = c (t mod γ)`. -/
def cyclePath {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (t : ℕ) : Profile A :=
  c ⟨t % γ, Nat.mod_lt t hγ⟩

theorem cyclePath_add {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (t : ℕ) :
    cyclePath hγ c (t + γ) = cyclePath hγ c t := by
  simp [cyclePath]

/-- Sums over a period of the cycle path are sums over the cycle. -/
theorem sum_range_cyclePath {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (f : Profile A → ℝ) :
    ∑ t ∈ Finset.range γ, f (cyclePath hγ c t) = ∑ k, f (c k) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [cyclePath, Nat.mod_eq_of_lt k.2]

/-- Partial sums of a periodic sequence over whole periods. -/
theorem sum_range_mul_periodic {e : ℕ → ℝ} {γ : ℕ} (he : ∀ t, e (t + γ) = e t) (q : ℕ) :
    ∑ t ∈ Finset.range (q * γ), e t = q * ∑ t ∈ Finset.range γ, e t := by
  have hshift : ∀ q x, e (q * γ + x) = e x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => intro x; rw [show (q + 1) * γ + x = (q * γ + x) + γ by ring, he, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [hshift]
    push_cast
    ring

/-- **Cesàro limit of a periodic stream**: a bounded stream with period `γ > 0` has limit of
means payoff equal to its average over one period. -/
theorem hasLoMPayoff_periodic {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t)
    {B : ℝ} (hB : ∀ t, |e t| ≤ B) :
    HasLoMPayoff e ((∑ t ∈ Finset.range γ, e t) / γ) := by
  set S := ∑ t ∈ Finset.range γ, e t with hS
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hSB : |S| ≤ γ * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hB t).trans ?_
    simp
  have hRB : ∀ r, |∑ t ∈ Finset.range r, e t| ≤ r * B := by
    intro r
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hB t).trans ?_
    simp
  unfold HasLoMPayoff
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * γ * B))
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hdecomp : ∑ t ∈ Finset.range T, e t =
      (T / γ : ℕ) * S + ∑ t ∈ Finset.range (T % γ), e t := by
    conv_lhs => rw [← Nat.div_add_mod T γ, mul_comm, Finset.sum_range_add]
    rw [sum_range_mul_periodic he]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hshift : ∀ q x, e (q * γ + x) = e x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => intro x; rw [show (q + 1) * γ + x = (q * γ + x) + γ by ring, he, ih]
    exact hshift _ x
  have hTeq : (T : ℝ) = (T / γ : ℕ) * γ + (T % γ : ℕ) := by
    exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod T γ).symm)
  have hr : ((T % γ : ℕ) : ℝ) ≤ γ := by exact_mod_cast (Nat.mod_lt T hγ).le
  set R := ∑ t ∈ Finset.range (T % γ), e t
  have hkey : (∑ t ∈ Finset.range T, e t) / T - S / γ =
      (R * γ - S * (T % γ : ℕ)) / (T * γ) := by
    rw [hdecomp]
    field_simp
    rw [hTeq]
    ring
  rw [Real.norm_eq_abs, hkey, abs_div, abs_of_pos (by positivity : (0 : ℝ) < T * γ),
    div_le_div_iff₀ (by positivity) hTR]
  have h1 : |R * γ - S * (T % γ : ℕ)| ≤ |R| * γ + |S| * γ := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hγR]
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (T % γ))]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have h2 : |R| ≤ γ * B := (hRB _).trans (mul_le_mul_of_nonneg_right hr hB0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hTR.le, mul_le_mul_of_nonneg_right h2 hγR.le,
    mul_le_mul_of_nonneg_right hSB hγR.le]

/-- A cycle containing `βₐ` copies of every outcome `a`, of length `γ = ∑ₐ βₐ`: sums over the
cycle are `∑ₐ βₐ f(a)`. -/
theorem exists_cycle [Fintype (Profile A)] (β : Profile A → ℕ) :
    ∃ c : Fin (∑ a, β a) → Profile A, ∀ f : Profile A → ℝ, ∑ k, f (c k) = ∑ a, (β a : ℝ) * f a := by
  have hcard : Fintype.card (Sigma fun a => Fin (β a)) = ∑ a, β a := by simp
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun k => (e.symm k).1, fun f => ?_⟩
  rw [Equiv.sum_comp e.symm (fun p => f p.1), Fintype.sum_sigma]
  simp

open Classical in
/-- **Claim** (O&R, §8.5, p. 143). Let `w = ∑ₐ (βₐ/γ) u(a)` with integers `βₐ ≥ 0` and
`γ = ∑ₐ βₐ > 0`. The cycle of length `γ` containing `βₐ` repetitions of each `a` has average
payoff profile `w`, and the outcome path repeating it indefinitely has limit of means payoff
profile `w`. -/
theorem claim_8_5_a [Fintype (Profile A)] (u : ι → Profile A → ℝ) (β : Profile A → ℕ)
    (hγ : 0 < ∑ a, β a) :
    ∃ c : Fin (∑ a, β a) → Profile A,
      (∀ a, ∑ k, (if c k = a then (1 : ℝ) else 0) = β a) ∧
      (∀ i, (∑ k, u i (c k)) / ((∑ a, β a : ℕ) : ℝ) =
        ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a) ∧
      IsLoMPayoffProfile (fun t i => u i (cyclePath hγ c t))
        (fun i => ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a) := by
  classical
  obtain ⟨c, hc⟩ := exists_cycle β
  have havg : ∀ i, (∑ k, u i (c k)) / ((∑ a, β a : ℕ) : ℝ) =
      ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a := by
    intro i
    rw [hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  refine ⟨c, fun a => ?_, havg, fun i => ?_⟩
  · rw [hc (fun b => if b = a then (1 : ℝ) else 0)]
    simp
  · obtain ⟨M, hM⟩ : ∃ M, ∀ a, |u i a| ≤ M :=
      ⟨∑ a, |u i a|, fun a => Finset.single_le_sum (f := fun a => |u i a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)⟩
    have h := hasLoMPayoff_periodic hγ (e := fun t => u i (cyclePath hγ c t))
      (fun t => by simp only [cyclePath_add]) (fun t => hM _)
    rw [sum_range_cyclePath hγ c (u i), havg] at h
    exact h

/-! ## Proposition 144.1: Nash equilibrium payoffs are enforceable -/

/-- A unilateral deviation changes only the deviant's action. -/
theorem play_update [DecidableEq ι] (s : RProfile A) (i : ι) (τ : RStrategy A i) (h : RHist A) :
    play (Function.update s i τ) h = Function.update (play s h) i (τ h) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [play]
  · simp [play, Function.update_of_ne hj]

/-- A stream bounded below by `c` has discounted payoff at least `c`. -/
theorem le_discPayoff {δ c : ℝ} {d : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hd : BoundedStream d)
    (hc : ∀ t, c ≤ d t) : c ≤ discPayoff δ d := by
  conv_lhs => rw [← discPayoff_const h0 h1 c]
  unfold discPayoff
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hc t) (pow_nonneg h0 t))
    (summable_disc (boundedStream_const c) h0 h1) (summable_disc hd h0 h1)

/-- The deviation `s'ᵢ(h) = bᵢ(s₋ᵢ(h))` of the proof of Proposition 144.1 gives player `i` at
least `vᵢ` in every period. -/
theorem minimaxValue_le_stream_bestResp [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι) (h : RHist A)
    (t : ℕ) :
    minimaxValue u i ≤
      stream u (Function.update s i (fun g => bestResp u i (play s g))) h i t := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  simp only [stream, pathFrom, play_update]
  rw [u_update_bestResp u i]
  exact minimaxValue_le_bestReplyValue hM i _

/-- A stream bounded below by `c` has all its averages (from `T = 1` on) at least `c`. -/
theorem le_avg_of_forall_le {d : ℕ → ℝ} {c : ℝ} (hc : ∀ t, c ≤ d t) {T : ℕ} (hT : 1 ≤ T) :
    c ≤ (∑ t ∈ Finset.range T, d t) / T := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ hTR]
  calc c * T = ∑ _t ∈ Finset.range T, c := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun t _ => hc t

/-- **Proposition 144.1** (O&R, p. 144), limit of means. Every Nash equilibrium payoff profile
`w` of the limit of means infinitely repeated game of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` is
enforceable: `wᵢ ≥ vᵢ` for all `i` (the deviation `s'ᵢ(h) = bᵢ(s₋ᵢ(h))` gives `≥ vᵢ` in every
period). -/
theorem proposition_144_1_lom [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {s : RProfile A} {w : ι → ℝ}
    (hs : IsNE lomPrefers u s) (hw : HasLoMValue u s w) : IsEnforceable u w := by
  intro i
  by_contra hlt
  rw [not_le] at hlt
  apply hs i (fun g => bestResp u i (play s g))
  have hge := minimaxValue_le_stream_bestResp u s i []
  set v := minimaxValue u i
  have he : HasLoMPayoff (stream u s [] i) (w i) := hw i
  refine ⟨(v - w i) / 2, by linarith, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1,
    (tendsto_order.1 he).2 (w i + (v - w i) / 2) (by linarith)] with T hT hTe
  rw [avg_sub]
  have := le_avg_of_forall_le hge hT
  linarith

/-- **Proposition 144.1** (O&R, p. 144), discounting. For every `δ` (the book: `δ ∈ (0, 1)`;
here `0 ≤ δ < 1`), the payoff profile of every Nash equilibrium of the δ-discounted infinitely
repeated game of a finite game is enforceable. -/
theorem proposition_144_1_disc [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {s : RProfile A} (hs : IsNE (discPrefers δ) u s) :
    IsEnforceable u (fun i => discValue δ u s i) := by
  intro i
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  refine le_trans ?_
    ((isNE_disc_iff_discValue hM h0 h1 s).1 hs i (fun g => bestResp u i (play s g)))
  exact le_discPayoff h0 h1 (boundedStream_stream hM _ _ _)
    (minimaxValue_le_stream_bestResp u s i [])

/-- Proposition 144.1 for subgame perfect equilibria at every history (used in Exercise 146.1),
from MWG's `minimax_le_spne_value` through the bridge `isSPE_disc_iff_isRepeatedSPNE`: after
every history `h` the normalised discounted payoff of every player is at least `vᵢ`. Only
bounded payoffs are needed (MWG uses ε-best responses). -/
theorem minimax_le_discPayoff [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {s : RProfile A}
    (hs : IsSPE (discPrefers δ) u s) (h : RHist A) (i : ι) :
    minimaxValue u i ≤ discPayoff δ (stream u s h i) := by
  have := minimax_le_spne_value h0 h1 hu ((isSPE_disc_iff_isRepeatedSPNE hu h0 h1 s).1 hs) i
    h.reverse
  rwa [osValue_toOS] at this

/-! ## Exercise 144.2 -/

/-- **Exercise 144.2** (O&R, p. 144). In a two-player infinitely repeated game, for every machine
`M₂` of player 2 there is a machine `M₁` of player 1 (with the same states: it tracks `M₂`'s
state and plays a best response `b₁` to `M₂`'s output) that gives player 1 at least `v₁` in
every period of the play of `(M₁, M₂)`; hence also a discounted payoff `≥ v₁` for every
`δ ∈ [0, 1)`, and a limit of means payoff `≥ v₁` whenever it exists. -/
theorem exercise_144_2 {A : Fin 2 → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {Q : Type*} (M₂ : RMachine A 1 Q) :
    ∃ M₁ : RMachine A 0 Q,
      (∀ t, minimaxValue u 0 ≤ u 0 (runPath (prof2 (B := fun i => RMachine A i Q) M₁ M₂) t)) ∧
      (∀ δ, 0 ≤ δ → δ < 1 → minimaxValue u 0 ≤
        discPayoff δ (fun t => u 0 (runPath (prof2 (B := fun i => RMachine A i Q) M₁ M₂) t))) ∧
      ∀ x, HasLoMPayoff (fun t => u 0 (runPath (prof2 (B := fun i => RMachine A i Q) M₁ M₂) t))
        x → minimaxValue u 0 ≤ x := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  let x₀ : Profile A := Classical.arbitrary _
  let M₁ : RMachine A 0 Q :=
    ⟨M₂.init, fun q => bestResp u 0 (Function.update x₀ 1 (M₂.out q)), M₂.trans⟩
  set MM := prof2 (B := fun i => RMachine A i Q) M₁ M₂ with hMM
  have hsame : ∀ t, runState MM t 0 = runState MM t 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [runState_succ]
      simp only [jointStep]
      rw [ih]
      rfl
  have hper : ∀ t, minimaxValue u 0 ≤ u 0 (runPath MM t) := by
    intro t
    set y := Function.update x₀ 1 (M₂.out (runState MM t 1))
    have hpath : runPath MM t = Function.update y 0 (bestResp u 0 y) := by
      funext j
      fin_cases j
      · change M₁.out (runState MM t 0) = Function.update y 0 (bestResp u 0 y) 0
        rw [hsame t]
        simp [M₁, y]
      · simp [runPath, jointOut, MM, y]
    rw [hpath, u_update_bestResp u 0 y]
    exact minimaxValue_le_bestReplyValue hM 0 _
  refine ⟨M₁, hper, fun δ h0 h1 => le_discPayoff h0 h1 ⟨M, fun t => hM _ _⟩ hper,
    fun x hx => ge_of_tendsto hx ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  exact le_avg_of_forall_le hper hT

/-! ## Trigger strategies (proof of Proposition 144.3) -/

open Classical in
/-- `soleDeviant i b a = some j` iff, measured against the target profile `b`, exactly one player
deviated in `a`, namely `j`, and `j ≠ i` ("a single player other than `i` deviated", O&R,
p. 145, in the reading fixed in the corrections). -/
noncomputable def soleDeviant (i : ι) (b a : Profile A) : Option ι :=
  if h : ∃ j, j ≠ i ∧ a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k then some (Classical.choose h) else none

theorem soleDeviant_self (i : ι) (b : Profile A) : soleDeviant i b b = none := by
  unfold soleDeviant
  split_ifs with h
  · obtain ⟨j, -, hj, -⟩ := h
    exact absurd rfl hj
  · rfl

theorem soleDeviant_eq_some {i j : ι} {b a : Profile A} (hji : j ≠ i) (hj : a j ≠ b j)
    (hk : ∀ k, k ≠ j → a k = b k) : soleDeviant i b a = some j := by
  have hex : ∃ j, j ≠ i ∧ a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k := ⟨j, hji, hj, hk⟩
  unfold soleDeviant
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, -, hk'⟩ := Classical.choose_spec hex
  congr 1
  by_contra hne
  exact hj (hk' j (Ne.symm hne))

/-- The deviant of the first period `t' < |h|` of the history `h` in which a single player other
than `i` deviated from the target path `p` (`none` if there is no such period). -/
noncomputable def firstDev (p : ℕ → Profile A) (i : ι) (h : RHist A) : Option ι :=
  h.zipIdx.findSome? fun x => soleDeviant i (p x.2) x.1

theorem firstDev_nil (p : ℕ → Profile A) (i : ι) : firstDev p i [] = none := rfl

theorem firstDev_append (p : ℕ → Profile A) (i : ι) (h g : RHist A) :
    firstDev p i (h ++ g) =
      (firstDev p i h).or ((g.zipIdx h.length).findSome? fun x => soleDeviant i (p x.2) x.1) := by
  simp [firstDev, List.zipIdx_append]

theorem firstDev_append_singleton (p : ℕ → Profile A) (i : ι) (h : RHist A) (a : Profile A) :
    firstDev p i (h ++ [a]) = (firstDev p i h).or (soleDeviant i (p h.length) a) := by
  rw [firstDev_append]
  simp

theorem firstDev_append_of_eq_some {p : ℕ → Profile A} {i j : ι} {h : RHist A}
    (hj : firstDev p i h = some j) (g : RHist A) : firstDev p i (h ++ g) = some j := by
  rw [firstDev_append, hj]
  rfl

/-- Along the target path nobody deviates. -/
theorem firstDev_seqPrefix (p : ℕ → Profile A) (i : ι) (t : ℕ) :
    firstDev p i (seqPrefix p t) = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [seqPrefix_succ, firstDev_append_singleton, ih, length_seqPrefix, soleDeviant_self]
    rfl

/-- **The trigger strategy profile** of the proof of Proposition 144.3 (O&R, p. 145), for a target
outcome path `p`: player `i` plays `pᵗᵢ` in period `t` unless in some earlier period a single
player `j` other than `i` deviated from the target, in which case he plays `(p₋ⱼ)ᵢ` for `j` the
deviant of the first such period. -/
noncomputable def trigger [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) : RProfile A :=
  fun i h => (firstDev p i h).elim (p h.length i) fun j => punish u j i

/-- The trigger profile follows its target path. -/
theorem outcome_trigger [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) : outcome (trigger u p) = p := by
  have key : ∀ t, histFrom (trigger u p) [] t = seqPrefix p t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [histFrom_succ', ih, seqPrefix_succ]
      congr 2
      funext i
      change trigger u p i (histFrom (trigger u p) [] t) = p t i
      rw [ih]
      simp [trigger, firstDev_seqPrefix]
  funext t
  funext i
  change trigger u p i (histFrom (trigger u p) [] t) = p t i
  rw [key]
  simp [trigger, firstDev_seqPrefix]

/-- **Deviations from the trigger profile.** If player `j` deviates (strategy `τ`), then either
the outcome path is still the target path, or there is a first period `t₀` before which the path
is the target path, and from period `t₀ + 1` on every other player punishes `j`, so that `j`
receives at most `vⱼ` in every period after `t₀`. -/
theorem trigger_deviation [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (j : ι) (τ : RStrategy A j) :
    (∀ t, outcome (Function.update (trigger u p) j τ) t = p t) ∨
      ∃ t₀, (∀ k, k < t₀ → outcome (Function.update (trigger u p) j τ) k = p k) ∧
        ∀ t, t₀ < t → u j (outcome (Function.update (trigger u p) j τ) t) ≤ minimaxValue u j := by
  set s' := Function.update (trigger u p) j τ with hs'
  set x := outcome s' with hx
  have hhist : ∀ t, histFrom s' [] t = seqPrefix x t := fun t => by
    rw [histFrom_eq]
    rfl
  have hother : ∀ t i, i ≠ j → x t i = trigger u p i (seqPrefix x t) := by
    intro t i hij
    change s' i (histFrom s' [] t) = _
    rw [hhist, hs', Function.update_of_ne hij]
  -- before the first deviation the others follow the target
  have hclean : ∀ t, (∀ k, k < t → x k = p k) → ∀ i, i ≠ j → x t i = p t i := by
    intro t ht i hij
    have hpre : seqPrefix x t = seqPrefix p t := by
      unfold seqPrefix
      refine List.map_congr_left fun k hk => ht k (List.mem_range.1 hk)
    rw [hother t i hij, hpre]
    simp [trigger, firstDev_seqPrefix]
  by_cases hall : ∀ t, x t = p t
  · exact Or.inl hall
  · right
    simp only [not_forall] at hall
    classical
    let t₀ := Nat.find hall
    have ht₀ : x t₀ ≠ p t₀ := Nat.find_spec hall
    have hbefore : ∀ k, k < t₀ → x k = p k := fun k hk => by
      by_contra hne
      exact Nat.find_min hall hk hne
    refine ⟨t₀, hbefore, fun t ht => ?_⟩
    have hjdev : x t₀ j ≠ p t₀ j := by
      intro heq
      apply ht₀
      funext i
      by_cases hij : i = j
      · subst hij
        exact heq
      · exact hclean t₀ hbefore i hij
    -- every other player has `j` as the first single deviant from period `t₀ + 1` on
    have hfd : ∀ i, i ≠ j → firstDev p i (seqPrefix x t) = some j := by
      intro i hij
      obtain ⟨g, hg⟩ := seqPrefix_prefix x (Nat.succ_le_of_lt ht)
      rw [← hg, seqPrefix_succ]
      refine firstDev_append_of_eq_some ?_ g
      have hpre : seqPrefix x t₀ = seqPrefix p t₀ := by
        unfold seqPrefix
        refine List.map_congr_left fun k hk => hbefore k (List.mem_range.1 hk)
      rw [firstDev_append_singleton, hpre, firstDev_seqPrefix, length_seqPrefix,
        soleDeviant_eq_some (Ne.symm hij) hjdev (fun k hk => hclean t₀ hbefore k hk)]
      rfl
    have hxt : x t = Function.update (punish u j) j (x t j) := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Function.update_of_ne hij, hother t i hij]
        simp [trigger, hfd i hij]
    rw [hxt]
    exact u_update_punish_le u j _

/-- A stream that is eventually at most `v` is not LoM-preferred to a stream with limit of means
payoff `w ≥ v`. -/
theorem not_lomPrefers_of_eventually_le {d e : ℕ → ℝ} {v w : ℝ} {N : ℕ}
    (hd : ∀ t, N ≤ t → d t ≤ v) (he : HasLoMPayoff e w) (hvw : v ≤ w) : ¬ lomPrefers d e := by
  rintro ⟨ε, hε, hev⟩
  set K := ∑ t ∈ Finset.range N, d t - N * v
  have hK := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat K)).2 (ε / 2) (by linarith)
  have he' := (tendsto_order.1 he).1 (w - ε / 2) (by linarith)
  obtain ⟨T, h1, h2, h3, hT⟩ :=
    (hev.and (hK.and (he'.and (Filter.eventually_ge_atTop (N + 1))))).exists
  have hTR : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hNT : N ≤ T := by omega
  have hsum : ∑ t ∈ Finset.range T, d t ≤ K + T * v := by
    rw [← Finset.sum_range_add_sum_Ico _ hNT]
    have : ∑ t ∈ Finset.Ico N T, d t ≤ ((T - N : ℕ) : ℝ) * v := by
      have := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico N T) => hd t (Finset.mem_Ico.1 ht).1
      simpa using this
    rw [Nat.cast_sub hNT] at this
    simp only [K]
    linarith
  rw [avg_sub] at h1
  have h4 : (∑ t ∈ Finset.range T, d t) / T ≤ K / T + v := by
    rw [div_add' _ _ _ hTR.ne', div_le_div_iff_of_pos_right hTR]
    linarith
  linarith

/-- The trigger profile supporting any target path `p` whose limit of means payoff profile `w`
exists and is enforceable is a Nash equilibrium of the limit of means repeated game with payoff
profile `w`. -/
theorem trigger_isNE_lom [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) {w : ι → ℝ}
    (hw : IsLoMPayoffProfile (fun t i => u i (p t)) w) (hwv : IsEnforceable u w) :
    IsNE lomPrefers u (trigger u p) ∧ HasLoMValue u (trigger u p) w := by
  have hout := outcome_trigger u p
  refine ⟨fun j τ => ?_, by unfold HasLoMValue; rw [hout]; exact hw⟩
  have hon : stream u (trigger u p) [] j = fun t => u j (p t) := by
    funext t
    change u j (outcome (trigger u p) t) = _
    rw [hout]
  rcases trigger_deviation u p j τ with hall | ⟨t₀, -, hafter⟩
  · have : stream u (Function.update (trigger u p) j τ) [] j = stream u (trigger u p) [] j := by
      rw [hon]
      funext t
      exact congrArg (u j) (hall t)
    rw [this]
    exact lomPrefers_irrefl _
  · rw [hon]
    exact not_lomPrefers_of_eventually_le (N := t₀ + 1) (fun t ht => hafter t (by omega))
      (hw j) (hwv j)

/-- **Proposition 144.3** (Nash folk theorem for the limit of means criterion; O&R, p. 144).
Every feasible enforceable payoff profile of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` is a Nash
equilibrium payoff profile of the limit of means infinitely repeated game: it is supported by
the trigger profile whose target path cycles through `βₐ` copies of each `a`
(`w = ∑ₐ (βₐ/γ)u(a)`). -/
theorem proposition_144_3 [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsEnforceable u w) : ∃ s : RProfile A, IsNE lomPrefers u s ∧ HasLoMValue u s w := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, -, -, hlom⟩ := claim_8_5_a u β hγ
  have hw' : (fun i => ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a) = w := by
    funext i
    rw [hw i]
  rw [hw'] at hlom
  exact ⟨_, trigger_isNE_lom u _ hlom he⟩

/-! ## Exercise 145.1: a machine executing the trigger strategy -/

/-- **Exercise 145.1** (O&R, p. 145), the machine. States `Norm_k` (`Sum.inl k`, `k < γ`) and
`P(j)` (`Sum.inr j`); initial state `Norm_1`; output `aᵏᵢ` in `Norm_k` and `(p₋ⱼ)ᵢ` in `P(j)`;
from `Norm_k` move to `P(j)` if a single player `j ≠ i` deviated from `aᵏ`, otherwise to
`Norm_{k+1 (mod γ)}`; `P(j)` is absorbing. (The state `P(i)` is unreachable; the book omits it.) -/
noncomputable def triggerMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A)
    (i : ι) : RMachine A i (Fin γ ⊕ ι) where
  init := Sum.inl ⟨0, hγ⟩
  out := Sum.elim (fun k => c k i) fun j => punish u j i
  trans q a := Sum.elim
    (fun k => (soleDeviant i (c k) a).elim (Sum.inl ⟨(k.1 + 1) % γ, Nat.mod_lt _ hγ⟩) Sum.inr)
    Sum.inr q

/-- The state of the trigger machine after `h`: `P(j)` if `j` is the first single deviant other
than `i`, otherwise `Norm_k` with `k = |h| mod γ`. -/
theorem triggerMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A)
    (i : ι) (h : RHist A) :
    (triggerMachine u hγ c i).state h =
      (firstDev (cyclePath hγ c) i h).elim (Sum.inl ⟨h.length % γ, Nat.mod_lt _ hγ⟩) Sum.inr := by
  induction h using List.reverseRecOn with
  | nil =>
    rw [Machine.state_nil, firstDev_nil]
    simp [triggerMachine, Nat.zero_mod]
  | append_singleton h a ih =>
    rw [Machine.state_append_singleton, ih, firstDev_append_singleton]
    cases hfd : firstDev (cyclePath hγ c) i h with
    | some j => rfl
    | none =>
      simp only [Option.elim, Option.none_or, triggerMachine, Sum.elim_inl]
      cases hsd : soleDeviant i (cyclePath hγ c h.length) a with
      | some j =>
        rw [cyclePath] at hsd
        simp [hsd]
      | none =>
        rw [cyclePath] at hsd
        simp only [hsd, List.length_append, List.length_singleton, Sum.inl.injEq, Fin.mk.injEq]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Exercise 145.1** (O&R, p. 145). The finite machine `triggerMachine` (with `γ + |N|`
states) executes player `i`'s trigger strategy `sᵢ` of the proof of Proposition 144.3 for the
cycle `c`. -/
theorem exercise_145_1 [Fintype ι] [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (i : ι) :
    (triggerMachine u hγ c i).Executes (trigger u (cyclePath hγ c) i) ∧
      (triggerMachine u hγ c i).numStates = γ + Fintype.card ι := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold Machine.act
    rw [triggerMachine_state]
    cases hfd : firstDev (cyclePath hγ c) i h <;> simp [trigger, hfd, triggerMachine, cyclePath]
  · simp [Machine.numStates]

/-! ## Proposition 145.2: the Nash folk theorem for discounting -/

/-- Shifting a periodic sequence by whole periods. -/
theorem periodic_shift {e : ℕ → ℝ} {γ : ℕ} (he : ∀ t, e (t + γ) = e t) (q x : ℕ) :
    e (q * γ + x) = e x := by
  induction q generalizing x with
  | zero => simp
  | succ q ih => rw [show (q + 1) * γ + x = (q * γ + x) + γ by ring, he, ih]

/-- Every window of one period of a periodic sequence has the same sum. -/
theorem sum_range_periodic_window {e : ℕ → ℝ} {γ : ℕ} (he : ∀ t, e (t + γ) = e t) (m : ℕ) :
    ∑ k ∈ Finset.range γ, e (m + k) = ∑ k ∈ Finset.range γ, e k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun k => e (m + k)) γ
    have h2 := Finset.sum_range_succ' (fun k => e (m + k)) γ
    have h3 : e (m + γ) = e (m + 0) := by rw [he, add_zero]
    have h4 : ∑ k ∈ Finset.range γ, e (m + 1 + k) = ∑ k ∈ Finset.range γ, e (m + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by rw [add_assoc, add_comm 1 k]
    rw [h4, ← ih]
    linarith

/-- The normalised discounted value of a periodic stream from period `m` on:
`(1 − δ) ∑ₖ δᵏ e(m + k) = (∑_{k < γ} δᵏ e(m + k)) / (∑_{k < γ} δᵏ)`. -/
theorem disc_periodic {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t) {B : ℝ}
    (hB : ∀ t, |e t| ≤ B) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (m : ℕ) :
    (1 - δ) * ∑' k, δ ^ k * e (m + k) =
      (∑ k ∈ Finset.range γ, δ ^ k * e (m + k)) / (∑ k ∈ Finset.range γ, δ ^ k) := by
  have hs : Summable fun k => δ ^ k * e (m + k) :=
    summable_disc ⟨B, fun k => hB (m + k)⟩ h0 h1
  have hsplit := (hs.sum_add_tsum_nat_add γ).symm
  have htail : ∑' k, δ ^ (k + γ) * e (m + (k + γ)) = δ ^ γ * ∑' k, δ ^ k * e (m + k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show m + (k + γ) = (m + k) + γ by ring, he, pow_add]
    ring
  rw [htail] at hsplit
  set X := ∑' k, δ ^ k * e (m + k)
  set P := ∑ k ∈ Finset.range γ, δ ^ k * e (m + k)
  set G := ∑ k ∈ Finset.range γ, δ ^ k
  have hX : X = P + δ ^ γ * X := hsplit
  have hg : G * (δ - 1) = δ ^ γ - 1 := geom_sum_mul δ γ
  have hG : 0 < G := by
    have : (1 : ℝ) ≤ G := by
      rw [show G = ∑ k ∈ Finset.range γ, δ ^ k from rfl, ← Nat.succ_pred_eq_of_pos hγ,
        Finset.sum_range_succ']
      simp only [pow_zero]
      have : 0 ≤ ∑ k ∈ Finset.range γ.pred, δ ^ (k + 1) :=
        Finset.sum_nonneg fun k _ => pow_nonneg h0 _
      linarith
    linarith
  rw [eq_div_iff hG.ne']
  linear_combination (-X) * hg + hX

/-- **Uniform Abelian limit for periodic streams**: as `δ → 1`, the normalised discounted value
of a bounded periodic stream from any period `m` on converges to its average over one period,
uniformly in `m`. -/
theorem periodic_disc_uniform {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t)
    {B : ℝ} (hB : ∀ t, |e t| ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∀ m,
      |(1 - δ) * ∑' k, δ ^ k * e (m + k) - (∑ t ∈ Finset.range γ, e t) / γ| < η := by
  set S := ∑ t ∈ Finset.range γ, e t
  set g : ℕ → ℝ → ℝ := fun m δ =>
    (∑ k ∈ Finset.range γ, δ ^ k * e (m + k)) / (∑ k ∈ Finset.range γ, δ ^ k)
  have hlim : ∀ m, Filter.Tendsto (g m) (nhds 1) (nhds (S / γ)) := by
    intro m
    have hnum : Filter.Tendsto (fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k * e (m + k)) (nhds 1)
        (nhds S) := by
      have hc : Continuous fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k * e (m + k) := by
        fun_prop
      have := hc.tendsto 1
      simpa [sum_range_periodic_window he m] using this
    have hden : Filter.Tendsto (fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k) (nhds 1)
        (nhds (γ : ℝ)) := by
      have hc : Continuous fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k := by fun_prop
      simpa using hc.tendsto 1
    exact hnum.div hden (by exact_mod_cast hγ.ne')
  have hev : ∀ᶠ δ in nhds (1 : ℝ), ∀ m ∈ Finset.range γ, |g m δ - S / γ| < η := by
    rw [Filter.eventually_all_finset]
    intro m _
    filter_upwards [(hlim m).eventually (Metric.ball_mem_nhds _ hη)] with δ hδ
    rwa [Real.dist_eq] at hδ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨max 0 (1 - r), max_lt (by norm_num) (by linarith), fun δ hδ0 hδ1 m => ?_⟩
  have h0 : 0 ≤ δ := (le_max_left _ _).trans hδ0.le
  have hdist : dist δ 1 < r := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have := (le_max_right 0 (1 - r)).trans_lt hδ0
    linarith
  have hm := hball hdist (m % γ) (Finset.mem_range.2 (Nat.mod_lt m hγ))
  have hshift : ∀ k, e (m + k) = e (m % γ + k) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod m γ, mul_comm, add_assoc, periodic_shift he]
  rw [disc_periodic hγ he hB h0 hδ1 m]
  simp only [hshift]
  exact hm

/-- The discounted comparison behind the Nash folk theorem with discounting: if the deviation
stream `d` agrees with the equilibrium stream `e` before period `t₀`, is at most `v` after `t₀`,
gains at most `2B` in period `t₀`, and the normalised continuation value of `e` after `t₀` is at
least `v + η`, then the deviation does not pay once `2B(1 − δ) ≤ δη`. -/
theorem disc_deviation_nonpos {d e : ℕ → ℝ} {δ v B η : ℝ} {t₀ : ℕ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hd : ∀ t, |d t| ≤ B) (he : ∀ t, |e t| ≤ B) (hbefore : ∀ k, k < t₀ → d k = e k)
    (hafter : ∀ t, t₀ < t → d t ≤ v)
    (htail : v + η ≤ (1 - δ) * ∑' k, δ ^ k * e (t₀ + 1 + k)) (hδ : 2 * B * (1 - δ) ≤ δ * η) :
    ∑' t, δ ^ t * (d t - e t) ≤ 0 := by
  have hD : ∀ t, |d t - e t| ≤ 2 * B := fun t => (abs_sub _ _).trans (by linarith [hd t, he t])
  have hsD : ∀ m, Summable fun k => δ ^ k * (d (m + k) - e (m + k)) :=
    fun m => summable_disc ⟨2 * B, fun k => hD (m + k)⟩ h0 h1
  have hs0 : Summable fun t => δ ^ t * (d t - e t) := summable_disc ⟨2 * B, hD⟩ h0 h1
  -- split off the periods before `t₀`
  have hsplit : ∑' t, δ ^ t * (d t - e t) =
      δ ^ t₀ * ∑' k, δ ^ k * (d (t₀ + k) - e (t₀ + k)) := by
    rw [← hs0.sum_add_tsum_nat_add t₀, Finset.sum_eq_zero fun k hk => by
      rw [hbefore k (Finset.mem_range.1 hk), sub_self, mul_zero], zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [add_comm k t₀, pow_add]
    ring
  have hY0' := (hsD t₀).tsum_eq_zero_add
  have hYt : ∑' k, δ ^ (k + 1) * (d (t₀ + (k + 1)) - e (t₀ + (k + 1))) =
      δ * ∑' k, δ ^ k * (d (t₀ + 1 + k) - e (t₀ + 1 + k)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show t₀ + (k + 1) = t₀ + 1 + k by ring, pow_succ]
    ring
  rw [hYt] at hY0'
  simp only [pow_zero, one_mul, add_zero] at hY0'
  set Y := ∑' k, δ ^ k * (d (t₀ + k) - e (t₀ + k))
  set W := ∑' k, δ ^ k * (d (t₀ + 1 + k) - e (t₀ + 1 + k))
  have hY : Y = (d t₀ - e t₀) + δ * W := hY0'
  -- the continuation after `t₀` loses at least `η` (normalised)
  have hW : (1 - δ) * W ≤ -η := by
    have hse : Summable fun k => δ ^ k * e (t₀ + 1 + k) :=
      summable_disc ⟨B, fun k => he _⟩ h0 h1
    have hsv : Summable fun k => δ ^ k * (v - e (t₀ + 1 + k)) :=
      summable_disc (boundedStream_sub (boundedStream_const v) ⟨B, fun k => he _⟩) h0 h1
    have hle : W ≤ ∑' k, δ ^ k * (v - e (t₀ + 1 + k)) :=
      Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
        (by linarith [hafter (t₀ + 1 + k) (by omega)]) (pow_nonneg h0 k)) (hsD (t₀ + 1)) hsv
    have hsplitv : ∑' k, δ ^ k * (v - e (t₀ + 1 + k)) =
        ∑' k, δ ^ k * v - ∑' k, δ ^ k * e (t₀ + 1 + k) :=
      disc_tsum_sub (boundedStream_const v) ⟨B, fun k => he _⟩ h0 h1
    have hv : (1 - δ) * ∑' k, δ ^ k * v = v := discPayoff_const h0 h1 v
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 - δ)
    rw [hsplitv, mul_sub, hv] at this
    linarith
  have hd0 : d t₀ - e t₀ ≤ 2 * B := (le_abs_self _).trans (hD t₀)
  have hY0 : Y ≤ 0 := by
    have h1δ : 0 < 1 - δ := by linarith
    have : (1 - δ) * Y ≤ 0 := by
      rw [hY, mul_add, show (1 - δ) * (δ * W) = δ * ((1 - δ) * W) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hW h0, mul_le_mul_of_nonneg_left hd0 h1δ.le]
    by_contra hpos
    rw [not_le] at hpos
    linarith [mul_pos h1δ hpos]
  rw [hsplit]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 _) hY0

/-- **Proposition 145.2** (Nash folk theorem for the discounting criterion; O&R, p. 145; proof
left to the reader). Let `w` be a strictly enforceable feasible payoff profile of a finite game.
For every `ε > 0` there is `δ̲ < 1` such that for every `δ ∈ (δ̲, 1)` the δ-discounted
infinitely repeated game has a Nash equilibrium (the trigger profile of the cycle of
Proposition 144.3) whose payoff profile `w'` satisfies `|w'ᵢ − wᵢ| < ε` for all `i`. -/
theorem proposition_145_2 [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ s : RProfile A,
      IsNE (discPrefers δ) u s ∧ ∀ i, |discValue δ u s i - w i| < ε := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, -, havg, -⟩ := claim_8_5_a u β hγ
  obtain ⟨M₁, hM₁⟩ := def_8_3_a_finite u
  set M := max M₁ 0
  have hM : ∀ i a, |u i a| ≤ M := fun i a => (hM₁ i a).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set p := cyclePath hγ c with hp
  have hper : ∀ i t, u i (p (t + ∑ a, β a)) = u i (p t) := fun i t => by
    rw [hp, cyclePath_add]
  have hS : ∀ i, (∑ t ∈ Finset.range (∑ a, β a), u i (p t)) / ((∑ a, β a : ℕ) : ℝ) = w i :=
    fun i => by rw [hp, sum_range_cyclePath hγ c (u i), havg i, hw i]
  set η : ι → ℝ := fun i => min ε ((w i - minimaxValue u i) / 2)
  have hη : ∀ i, 0 < η i := fun i => lt_min hε (by linarith [he i])
  have hδex : ∀ i, ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 →
      (∀ m, |(1 - δ) * ∑' k, δ ^ k * u i (p (m + k)) - w i| < η i) ∧
        2 * M * (1 - δ) ≤ δ * η i := by
    intro i
    obtain ⟨δ₁, hδ₁, h⟩ := periodic_disc_uniform hγ (hper i) (fun t => hM i (p t)) (hη i)
    refine ⟨max δ₁ (2 * M / (2 * M + η i)), max_lt hδ₁ ?_, fun δ hδ0 hδ1 => ⟨fun m => ?_, ?_⟩⟩
    · rw [div_lt_one (by linarith [hη i])]
      linarith [hη i]
    · rw [← hS i]
      exact h δ ((le_max_left _ _).trans_lt hδ0) hδ1 m
    · have hκ := (le_max_right δ₁ _).trans_lt hδ0
      rw [div_lt_iff₀ (by linarith [hη i])] at hκ
      nlinarith
  choose δf hδf1 hδf using hδex
  obtain ⟨δ₀, hδ₀1, hδ₀0, hδ₀⟩ : ∃ δ₀ < 1, 0 ≤ δ₀ ∧ ∀ i, δf i ≤ δ₀ := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max δf
      exact ⟨max (δf i₀) 0, max_lt (hδf1 i₀) (by norm_num), le_max_right _ _,
        fun i => (hi₀ i).trans (le_max_left _ _)⟩
    · exact ⟨0, by norm_num, le_rfl, fun i => absurd ⟨i⟩ hne⟩
  refine ⟨δ₀, hδ₀1, fun δ hδ0 hδ1 => ⟨trigger u p, fun j τ => ?_, fun i => ?_⟩⟩
  · have h0 : 0 ≤ δ := hδ₀0.trans hδ0.le
    have hδj := hδf j δ ((hδ₀ j).trans_lt hδ0) hδ1
    have hon : stream u (trigger u p) [] j = fun t => u j (p t) := by
      funext t
      change u j (outcome (trigger u p) t) = _
      rw [outcome_trigger]
    rcases trigger_deviation u p j τ with hall | ⟨t₀, hbef, haft⟩
    · have : stream u (Function.update (trigger u p) j τ) [] j = stream u (trigger u p) [] j := by
        rw [hon]
        funext t
        exact congrArg (u j) (hall t)
      rw [this]
      exact discPrefers_irrefl _ _
    · unfold discPrefers
      rw [not_lt, hon]
      have htl := hδj.1 (t₀ + 1)
      rw [abs_lt] at htl
      have hηw : η j ≤ (w j - minimaxValue u j) / 2 := min_le_right _ _
      refine disc_deviation_nonpos (e := fun t => u j (p t)) (v := minimaxValue u j)
        (B := M) (η := η j) (t₀ := t₀) h0 hδ1 (fun t => hM j _) (fun t => hM j _)
        (fun k hk => ?_) haft (by linarith [htl.1]) hδj.2
      change u j (outcome _ k) = u j (p k)
      rw [hbef k hk]
  · have hδi := hδf i δ ((hδ₀ i).trans_lt hδ0) hδ1
    have h := hδi.1 0
    simp only [zero_add] at h
    have hval : discValue δ u (trigger u p) i = (1 - δ) * ∑' k, δ ^ k * u i (p k) := by
      change (1 - δ) * ∑' t, δ ^ t * u i (outcome (trigger u p) t) = _
      rw [outcome_trigger]
    rw [hval]
    exact h.trans_le (min_le_left _ _)

/-! ## The games `G₁` (Prisoner's Dilemma) and `G₂` (Figure 146.1) -/

/-- In a two-player game in which each player has two actions, the best-reply value is the
larger of the two payoffs. -/
theorem bestReplyValue_fin2 (u : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ) (i : Fin 2)
    (x : Profile (fun _ : Fin 2 => Fin 2)) :
    bestReplyValue u i x = max (u i (Function.update x i 0)) (u i (Function.update x i 1)) := by
  have hb : BddAbove (Set.range fun a : Fin 2 => u i (Function.update x i a)) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun a => ?_) (max_le (le_ciSup hb 0) (le_ciSup hb 1))
  fin_cases a <;> simp

/-- **Claim** (O&R, §8.5, p. 145). In both `G₁` (the Prisoner's Dilemma) and `G₂` each player's
minmax payoff is `1`, and by playing `D` each player holds the other to this level
(`p₋₁ = p₋₂ = D`: the profile `(D, D)` solves (143.2) for both players). -/
theorem claim_8_5_i :
    ∀ i, (minimaxValue pdU i = 1 ∧ IsMinmaxProfile pdU i (prof2 1 1)) ∧
      (minimaxValue gTwoU i = 1 ∧ IsMinmaxProfile gTwoU i (prof2 1 1)) := by
  obtain ⟨M₁, hM₁⟩ := def_8_3_a_finite pdU
  obtain ⟨M₂, hM₂⟩ := def_8_3_a_finite gTwoU
  have hpd : ∀ i, IsMinmaxProfile pdU i (prof2 1 1) := by
    intro i x
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    rw [bestReplyValue_fin2, bestReplyValue_fin2]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  have hg : ∀ i, IsMinmaxProfile gTwoU i (prof2 1 1) := by
    intro i x
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    rw [bestReplyValue_fin2, bestReplyValue_fin2]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [gTwoU]
  intro i
  refine ⟨⟨?_, hpd i⟩, ⟨?_, hg i⟩⟩
  · rw [← bestReplyValue_eq_of_isMinmaxProfile hM₁ (hpd i), bestReplyValue_fin2]
    fin_cases i <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · rw [← bestReplyValue_eq_of_isMinmaxProfile hM₂ (hg i), bestReplyValue_fin2]
    fin_cases i <;> norm_num [gTwoU]

/-- **Claim** (O&R, §8.5, pp. 145-146). In `G₁` the action `D` strictly dominates `C` for each
player, so that `(D, D)` is a Nash equilibrium of `G₁` (choosing `D` is a "stable order"); in
`G₂` the action `A` strictly dominates `D` for player 1, so that `(D, D)` is not a Nash
equilibrium of `G₂` (player 1 suffers from the punishment he inflicts). -/
theorem claim_8_5_j :
    (∀ i (x : Profile (fun _ : Fin 2 => Fin 2)),
      pdU i (Function.update x i 0) < pdU i (Function.update x i 1)) ∧
    (StrategicGame.ofPayoff ⟨pdU⟩).IsNashEquilibrium (prof2 1 1) ∧
    (∀ x : Profile (fun _ : Fin 2 => Fin 2),
      gTwoU 0 (Function.update x 0 1) < gTwoU 0 (Function.update x 0 0)) ∧
    ¬ (StrategicGame.ofPayoff ⟨gTwoU⟩).IsNashEquilibrium (prof2 1 1) := by
  refine ⟨fun i x => ?_, ?_, fun x => ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · rw [StrategicGame.isNashEquilibrium_iff_update]
    intro i x
    change pdU i (Function.update (prof2 1 1) i x) ≤ pdU i (prof2 1 1)
    fin_cases i <;> fin_cases x <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    fin_cases a <;> fin_cases b <;> norm_num [gTwoU]
  · rw [StrategicGame.isNashEquilibrium_iff_update]
    intro h
    have h0 : gTwoU 0 (Function.update (prof2 1 1) 0 0) ≤ gTwoU 0 (prof2 1 1) := h 0 0
    norm_num [gTwoU] at h0

/-- In `G₂` the punishment of player 2 has player 1 play `D`. -/
theorem punish_gTwoU_one : punish gTwoU 1 0 = 1 := by
  have h := isMinmaxProfile_punish gTwoU 1 (prof2 1 1)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, punish gTwoU 1 = prof2 a b := ⟨_, _, eq_prof2 _⟩
  rw [hab, bestReplyValue_fin2, bestReplyValue_fin2] at h
  rw [hab, prof2_zero]
  fin_cases a
  · fin_cases b <;> norm_num [gTwoU] at h
  · rfl

/-- If player `i` himself deviated, `i` sees no single deviant other than himself. -/
theorem soleDeviant_eq_none_of_ne {i : ι} {b a : Profile A} (h : a i ≠ b i) :
    soleDeviant i b a = none := by
  unfold soleDeviant
  split_ifs with hex
  · obtain ⟨j, hji, -, hk⟩ := hex
    exact absurd (hk i (Ne.symm hji)) h
  · rfl

/-- The outcome `(A, A)` of `G₂`. -/
abbrev gAA : Profile (fun _ : Fin 2 => Fin 2) := prof2 0 0

/-- The outcome `(A, D)` of `G₂`. -/
abbrev gAD : Profile (fun _ : Fin 2 => Fin 2) := prof2 0 1

/-- The trigger profile of `G₂` supporting `(A, A)` forever (O&R, p. 146). -/
noncomputable def gTwoTrigger : RProfile (fun _ : Fin 2 => Fin 2) :=
  trigger gTwoU fun _ => gAA

/-- After player 2's deviation `(A, D)` in period 1, player 1 punishes (plays `D`) forever and
receives `0` in every period. -/
theorem stream_gTwoTrigger_after :
    stream gTwoU gTwoTrigger [gAD] 0 = fun _ => 0 := by
  have hfd : firstDev (fun _ => gAA) (0 : Fin 2) [gAD] = some 1 := by
    rw [show [gAD] = ([] : RHist (fun _ : Fin 2 => Fin 2)) ++ [gAD] from rfl,
      firstDev_append_singleton, firstDev_nil,
      soleDeviant_eq_some (j := 1) (by decide) (by simp) (fun k hk => by fin_cases k <;> simp_all)]
    rfl
  funext t
  have hpl : pathFrom gTwoTrigger [gAD] t 0 = 1 := by
    change gTwoTrigger 0 (histFrom gTwoTrigger [gAD] t) = 1
    rw [histFrom_eq]
    simp only [gTwoTrigger, trigger]
    rw [firstDev_append_of_eq_some hfd]
    exact punish_gTwoU_one
  change gTwoU 0 (pathFrom gTwoTrigger [gAD] t) = 0
  rw [eq_prof2 (pathFrom gTwoTrigger [gAD] t), hpl]
  generalize pathFrom gTwoTrigger [gAD] t 1 = b
  fin_cases b <;> norm_num [gTwoU]

/-- If after `(A, D)` player 1 does not punish but plays `A` forever, player 2 (who ignores his
own deviation) keeps playing `A`, and player 1 receives `2` in every period. -/
theorem stream_gTwoTrigger_after_dev :
    stream gTwoU (Function.update gTwoTrigger 0 fun _ => 0) [gAD] 0 = fun _ => 2 := by
  set s' := Function.update gTwoTrigger 0 fun _ => (0 : Fin 2)
  have hfd : ∀ t, firstDev (fun _ => gAA) (1 : Fin 2)
      ([gAD] ++ seqPrefix (fun _ => gAA) t) = none := by
    intro t
    induction t with
    | zero =>
      rw [seqPrefix_zero, List.append_nil,
        show [gAD] = ([] : RHist (fun _ : Fin 2 => Fin 2)) ++ [gAD] from rfl,
        firstDev_append_singleton, firstDev_nil, soleDeviant_eq_none_of_ne (by simp)]
      rfl
    | succ t ih =>
      rw [seqPrefix_succ, ← List.append_assoc, firstDev_append_singleton, ih, soleDeviant_self]
      rfl
  have hplay : ∀ t, play s' ([gAD] ++ seqPrefix (fun _ => gAA) t) = gAA := by
    intro t
    funext k
    fin_cases k
    · simp [s', play]
    · change gTwoTrigger 1 ([gAD] ++ seqPrefix (fun _ => gAA) t) = gAA 1
      simp only [gTwoTrigger, trigger]
      rw [hfd t]
      rfl
  have hhist : ∀ t, histFrom s' [gAD] t =
      [gAD] ++ seqPrefix (fun _ => gAA) t := by
    intro t
    induction t with
    | zero => simp [histFrom_zero]
    | succ t ih =>
      rw [histFrom_succ', ih, seqPrefix_succ, ← List.append_assoc]
      congr 2
      change play s' (histFrom s' [gAD] t) = gAA
      rw [ih, hplay]
  funext t
  change gTwoU 0 (play s' (histFrom s' [gAD] t)) = 2
  rw [hhist, hplay]
  norm_num [gTwoU]

/-- **Claim** (O&R, §8.5, p. 146). In `G₂` the trigger profile of Proposition 144.3 supporting
`(A, A)` in every period is a Nash equilibrium of the limit of means repeated game (with payoff
profile `(2, 3)`), but its threat is incredible: after player 2 deviates, punishing gives player 1
`0` per period while playing `A` gives him `2`, so the profile is not a subgame perfect
equilibrium, neither under the limit of means nor under discounting with any `δ ∈ [0, 1)`. -/
theorem claim_8_5_k :
    (IsNE lomPrefers gTwoU gTwoTrigger ∧ HasLoMValue gTwoU gTwoTrigger ![2, 3]) ∧
      ¬ IsSPE lomPrefers gTwoU gTwoTrigger ∧
      ∀ δ, 0 ≤ δ → δ < 1 → ¬ IsSPE (discPrefers δ) gTwoU gTwoTrigger := by
  refine ⟨trigger_isNE_lom gTwoU _ (fun i => ?_) (fun i => ?_), fun hs => ?_,
    fun δ h0 h1 hs => ?_⟩
  · fin_cases i
    · simpa [gTwoU] using hasLoMPayoff_const 2
    · simpa [gTwoU] using hasLoMPayoff_const 3
  · rw [(claim_8_5_i i).2.1]
    fin_cases i <;> norm_num
  · apply hs [gAD] 0 fun _ => 0
    rw [stream_gTwoTrigger_after, stream_gTwoTrigger_after_dev]
    exact lomPrefers_of_hasLoMPayoff (hasLoMPayoff_const 2) (hasLoMPayoff_const 0) (by norm_num)
  · apply hs [gAD] 0 fun _ => 0
    rw [stream_gTwoTrigger_after, stream_gTwoTrigger_after_dev,
      discPrefers_iff_discPayoff_lt (boundedStream_const _) (boundedStream_const _) h0 h1,
      discPayoff_const h0 h1, discPayoff_const h0 h1]
    norm_num

/-! ## Exercise 146.1 -/

/-- The discounted payoff is monotone in the stream. -/
theorem discPayoff_mono {δ : ℝ} {v w : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : BoundedStream v)
    (hw : BoundedStream w) (h : ∀ t, v t ≤ w t) : discPayoff δ v ≤ discPayoff δ w := by
  unfold discPayoff
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
    (fun t => mul_le_mul_of_nonneg_left (h t) (pow_nonneg h0 t)) (summable_disc hv h0 h1)
    (summable_disc hw h0 h1)) (by linarith)

/-- Adding a constant to a stream adds it to the discounted payoff. -/
theorem discPayoff_add_const {δ : ℝ} {v : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : BoundedStream v)
    (c : ℝ) : discPayoff δ (fun t => c + v t) = c + discPayoff δ v := by
  have hc := discPayoff_const h0 h1 c
  unfold discPayoff at hc ⊢
  rw [show (fun t => δ ^ t * (c + v t)) = fun t => δ ^ t * c + δ ^ t * v t from
    funext fun t => mul_add _ _ _, (summable_disc (boundedStream_const c) h0 h1).tsum_add
    (summable_disc hv h0 h1), mul_add, hc]

/-- The discounted payoff is a weighted average of the first payoff and the discounted payoff of
the rest of the stream. -/
theorem discPayoff_head {δ : ℝ} {v : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : BoundedStream v) :
    discPayoff δ v = (1 - δ) * v 0 + δ * discPayoff δ (fun t => v (t + 1)) := by
  unfold discPayoff
  rw [(summable_disc hv h0 h1).tsum_eq_zero_add]
  have : ∑' t, δ ^ (t + 1) * v (t + 1) = δ * ∑' t, δ ^ t * v (t + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by rw [pow_succ]; ring
  rw [this]
  ring

/-- **Exercise 146.1** (O&R, p. 146). In the infinitely repeated game of `G₂` with the
discounting criterion and `δ = 1/2`, the path `((A, A), (A, A), …)` is not a subgame perfect
equilibrium outcome path. (In every SPE, after player 2 deviates to `D` player 1's payoff is at
least his minmax payoff `1` (Proposition 144.1 at every history), hence player 2's is at least
`2` since `u₂ ≥ 1 + u₁` in `G₂`; so the deviation yields player 2 at least
`(1 − δ)·5 + δ·2 = 3.5 > 3`.) -/
theorem exercise_146_1 :
    ¬ ∃ s : RProfile (fun _ : Fin 2 => Fin 2),
      IsSPE (discPrefers (1 / 2)) gTwoU s ∧ outcome s = fun _ => gAA := by
  rintro ⟨s, hs, hout⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite gTwoU
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hv1 : 1 ≤ discPayoff (1 / 2) (stream gTwoU s [gAD] 0) := by
    have := minimax_le_discPayoff hM h0 h1 hs [gAD] 0
    rwa [(claim_8_5_i 0).2.1] at this
  have hu : ∀ a, 1 + gTwoU 0 a ≤ gTwoU 1 a := by
    intro a
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    fin_cases x <;> fin_cases y <;> norm_num [gTwoU]
  have hv2 : 2 ≤ discPayoff (1 / 2) (stream gTwoU s [gAD] 1) := by
    have := discPayoff_mono (v := fun t => 1 + stream gTwoU s [gAD] 0 t) h0 h1
      ⟨1 + M, fun t => (abs_add_le _ _).trans (by
        rw [abs_one]; linarith [show |stream gTwoU s [gAD] 0 t| ≤ M from hM 0 _])⟩
      (boundedStream_stream hM s [gAD] 1) (fun t => hu (pathFrom s [gAD] t))
    rw [discPayoff_add_const h0 h1 (boundedStream_stream hM s [gAD] 0)] at this
    linarith
  set τ : RStrategy (fun _ : Fin 2 => Fin 2) 1 := fun g => if g = [] then 1 else s 1 g
  apply hs [] 1 τ
  rw [discPrefers_iff_discPayoff_lt (boundedStream_stream hM _ _ _) (boundedStream_stream hM _ _ _)
    h0 h1]
  have hon : stream gTwoU s [] 1 = fun _ => 3 := funext fun t => by
    change gTwoU 1 (outcome s t) = 3
    rw [hout]
    norm_num [gTwoU]
  have hplay0 : play (Function.update s 1 τ) [] = gAD := by
    rw [play_update, show play s [] = gAA from congrFun hout 0]
    simp [τ]
  have hd0 : stream gTwoU (Function.update s 1 τ) [] 1 0 = 5 := by
    change gTwoU 1 (play (Function.update s 1 τ) []) = 5
    rw [hplay0]
    norm_num [gTwoU]
  have hdt : (fun t => stream gTwoU (Function.update s 1 τ) [] 1 (t + 1)) =
      stream gTwoU s [gAD] 1 := by
    funext t
    change gTwoU 1 (pathFrom (Function.update s 1 τ) [] (t + 1)) = gTwoU 1 (pathFrom s [gAD] t)
    rw [pathFrom_succ, hplay0, List.nil_append]
    congr 1
    refine congrFun (pathFrom_congr fun g => ?_) t
    rw [play_update]
    simp only [τ, List.cons_append, reduceCtorEq, ↓reduceIte]
    exact Function.update_eq_self 1 (play s (gAD :: g))
  rw [hon, discPayoff_const h0 h1, discPayoff_head h0 h1 (boundedStream_stream hM _ _ _), hd0,
    hdt]
  linarith

/-! ## Claim 8.5 (g): the set of Nash equilibrium payoff profiles under the limit of means -/

/-- `⌊t f⌋`, the number of `(C, C)` periods among the first `t` on the path `fracPath f`. -/
noncomputable def fracCount (f : ℝ) (t : ℕ) : ℤ := ⌊(t : ℝ) * f⌋

theorem fracCount_step {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (t : ℕ) :
    0 ≤ fracCount f (t + 1) - fracCount f t ∧ fracCount f (t + 1) - fracCount f t ≤ 1 := by
  unfold fracCount
  push_cast
  rw [add_mul, one_mul]
  constructor
  · have := Int.floor_mono (show (t : ℝ) * f ≤ t * f + f by linarith)
    omega
  · have h1 := Int.floor_mono (show (t : ℝ) * f + f ≤ t * f + 1 by linarith)
    rw [Int.floor_add_one] at h1
    omega

/-- The outcome path of the Prisoner's Dilemma playing `(C, C)` in period `t` iff
`⌊(t+1)f⌋ > ⌊tf⌋` and `(D, D)` otherwise: its frequency of `(C, C)` is `f`. -/
noncomputable def fracPath (f : ℝ) (t : ℕ) : Profile (fun _ : Fin 2 => Fin 2) :=
  if fracCount f (t + 1) = fracCount f t then prof2 1 1 else prof2 0 0

theorem pdU_fracPath {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (i : Fin 2) (t : ℕ) :
    pdU i (fracPath f t) = 1 + 2 * ((fracCount f (t + 1) - fracCount f t : ℤ) : ℝ) := by
  obtain ⟨h0, h1⟩ := fracCount_step hf0 hf1 t
  unfold fracPath
  split_ifs with h
  · rw [h, sub_self]
    fin_cases i <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · have : fracCount f (t + 1) - fracCount f t = 1 := by omega
    rw [this]
    fin_cases i <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- The limit of means payoff of `fracPath f` is `1 + 2f` for both players. -/
theorem hasLoMPayoff_fracPath {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (i : Fin 2) :
    HasLoMPayoff (fun t => pdU i (fracPath f t)) (1 + 2 * f) := by
  have hsum : ∀ T, ∑ t ∈ Finset.range T, pdU i (fracPath f t) = T + 2 * (fracCount f T : ℝ) := by
    intro T
    simp only [pdU_fracPath hf0 hf1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have := Finset.sum_range_sub (fun t => (fracCount f t : ℝ)) T
    push_cast
    rw [this]
    simp [fracCount]
  have hfl : Filter.Tendsto (fun T : ℕ => (fracCount f T : ℝ) / T) Filter.atTop (nhds f) := by
    have hlow : Filter.Tendsto (fun T : ℕ => f - 1 / (T : ℝ)) Filter.atTop (nhds f) := by
      simpa using (tendsto_const_nhds (x := f)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTR : (0 : ℝ) < T := by exact_mod_cast hT
      have h1 : ((T : ℝ) * f - 1) / T ≤ (⌊(T : ℝ) * f⌋ : ℝ) / T :=
        div_le_div_of_nonneg_right (by linarith [Int.sub_one_lt_floor ((T : ℝ) * f)]) hTR.le
      have h2 : ((T : ℝ) * f - 1) / T = f - 1 / T := by field_simp
      unfold fracCount
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTR : (0 : ℝ) < T := by exact_mod_cast hT
      rw [div_le_iff₀ hTR]
      unfold fracCount
      linarith [Int.floor_le ((T : ℝ) * f)]
  unfold HasLoMPayoff
  refine ((tendsto_const_nhds (x := (1 : ℝ))).add (hfl.const_mul 2)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [hsum]
  field_simp

/-- Feasible payoff profiles of the Prisoner's Dilemma are rational. -/
theorem isFeasible_pdU_rat {w : Fin 2 → ℝ} (hf : IsFeasible pdU w) : ∃ q : ℚ, w 0 = q := by
  obtain ⟨α, -, -, hw⟩ := hf
  have hz : ∀ a, ∃ z : ℚ, pdU 0 a = z := by
    intro a
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    refine ⟨((⌊pdU 0 (prof2 x y)⌋ : ℤ) : ℚ), ?_⟩
    fin_cases x <;> fin_cases y <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  choose z hz using hz
  refine ⟨∑ a, α a * z a, ?_⟩
  rw [hw 0]
  push_cast
  simp only [hz]

/-- **Claim** (O&R, §8.5, p. 144), as printed: "the set of Nash equilibrium payoff profiles of
[the limit of means repeated game] is the set of all feasible enforceable payoff profiles" is
FALSE with O&R's rational feasibility. In the Prisoner's Dilemma the trigger profile supporting
a path whose frequency of `(C, C)` is `1/√2` (the rest `(D, D)`) is a Nash equilibrium with
payoff profile `(1 + √2, 1 + √2)`, which is enforceable but not feasible (it is irrational). -/
theorem claim_8_5_g_printed_false :
    ¬ ∀ w : Fin 2 → ℝ, (∃ s, IsNE lomPrefers pdU s ∧ HasLoMValue pdU s w) ↔
      (IsFeasible pdU w ∧ IsEnforceable pdU w) := by
  intro h
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hf0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hf1 : Real.sqrt 2 / 2 < 1 := by linarith
  have hw : IsLoMPayoffProfile (fun t i => pdU i (fracPath (Real.sqrt 2 / 2) t))
      (fun _ => 1 + Real.sqrt 2) := fun i => by
    have := hasLoMPayoff_fracPath hf0 hf1 i
    rwa [show 1 + 2 * (Real.sqrt 2 / 2) = 1 + Real.sqrt 2 by ring] at this
  have he : IsEnforceable pdU (fun _ => 1 + Real.sqrt 2) := fun i => by
    rw [(claim_8_5_i i).1.1]
    linarith [Real.sqrt_nonneg 2]
  obtain ⟨hfeas, -⟩ := (h _).1 ⟨_, trigger_isNE_lom pdU _ hw he⟩
  obtain ⟨q, hq⟩ := isFeasible_pdU_rat hfeas
  exact irrational_sqrt_two ⟨q - 1, by push_cast; linarith⟩

/-- **Claim** (O&R, §8.5, p. 144), corrected. For a finite game, every feasible enforceable
payoff profile is a Nash equilibrium payoff profile of the limit of means repeated game
(Proposition 144.3), and every Nash equilibrium payoff profile is enforceable (Proposition
144.1) and lies in the closed convex hull of the payoff profiles `u(A)` (a limit of averages of
payoff profiles); by `claim_8_5_g_printed_false` the second inclusion cannot be sharpened to
"feasible" with rational weights. -/
theorem claim_8_5_g [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (w : ι → ℝ) :
    (IsFeasible u w ∧ IsEnforceable u w → ∃ s, IsNE lomPrefers u s ∧ HasLoMValue u s w) ∧
      ((∃ s, IsNE lomPrefers u s ∧ HasLoMValue u s w) →
        IsEnforceable u w ∧ w ∈ closure (convexHull ℝ (Set.range (payoffVec u)))) := by
  refine ⟨fun h => proposition_144_3 u h.1 h.2, ?_⟩
  rintro ⟨s, hs, hw⟩
  refine ⟨proposition_144_1_lom hs hw, ?_⟩
  refine mem_closure_of_tendsto ((def_8_3_j _ _).1 hw) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : (fun i => (∑ t ∈ Finset.range T, u i (outcome s t)) / (T : ℝ)) =
      ∑ t ∈ Finset.range T, (1 / (T : ℝ)) • payoffVec u (outcome s t) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, payoffVec, smul_eq_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_
    fun t _ => subset_convexHull ℝ _ ⟨outcome s t, rfl⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-! ## Cross-check with MWG's folk theorem (two players) -/

/-- Cross-check of Proposition 145.2 with MWG's `folk_theorem` (Proposition 12.AA.5, two players):
for a two-player finite game and a strictly enforceable `w = ∑ₗ wtₗ u(aₗ)` with positive real
weights, for all `δ` close to `1` some subgame perfect equilibrium (hence Nash equilibrium) of
the δ-discounted game has payoff profile EXACTLY `w` (MWG's sustaining profile, transported by
`ofOS` and the bridge `isSPE_disc_iff_isRepeatedSPNE`). -/
theorem proposition_145_2_mwg {A : Fin 2 → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {n : ℕ} (a : Fin (n + 1) → Profile A) (wt : Fin (n + 1) → ℝ)
    (hwt : ∀ l, 0 < wt l) (hsum : ∑ l, wt l = 1) (w : Fin 2 → ℝ)
    (hw : ∀ i, w i = ∑ l, wt l * u i (a l)) (hIR : IsStrictlyEnforceable u w) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ s : RProfile A,
      IsSPE (discPrefers δ) u s ∧ IsNE (discPrefers δ) u s ∧ ∀ i, discValue δ u s i = w i := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  have hxs : ∀ i, ∃ p, bestReplyValue u i p = minimaxValue u i := fun i => by
    obtain ⟨p, hp⟩ := exists_isMinmaxProfile u i
    exact ⟨p, bestReplyValue_eq_of_isMinmaxProfile hM hp⟩
  choose xs hxs using hxs
  obtain ⟨δ₀, hδ₀, h⟩ := folk_theorem hM xs hxs a wt hwt hsum w hw hIR
  refine ⟨max δ₀ 0, max_lt hδ₀ (by norm_num), fun δ hδ0 hδ1 => ?_⟩
  have h0 : 0 ≤ δ := (le_max_right _ _).trans hδ0.le
  obtain ⟨σ, hσ, hv⟩ := h δ ((le_max_left _ _).trans_lt hδ0) hδ1
  have hS : IsSPE (discPrefers δ) u (ofOS σ) :=
    (isSPE_disc_iff_isRepeatedSPNE hM h0 hδ1 _).2 (by rwa [toOS_ofOS])
  refine ⟨ofOS σ, hS, hS.isNE, fun i => ?_⟩
  rw [discValue_eq_osValue, toOS_ofOS, hv]

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Punishing for a limited length of time: a perfect folk theorem for the limit of means

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.6 "Punishing for a Limited
Length of Time: A Perfect Folk Theorem for the Limit of Means Criterion" (pp. 146-149), with
claim 8.2 (b) and claim 8.5 (h). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## The averaging lemma
The limit of means criterion has no one-deviation principle, so the proof of Proposition 146.2
(left to the reader in the book) handles arbitrary deviations, in finitely or infinitely many
periods, by blocks: `sum_le_of_blocks` bounds the partial sums of a stream that splits into
blocks of bounded length with nonpositive block sums, and `not_lomPrefers_of_blocks` turns this
into "not preferred under the limit of means" (`hasLoMPayoff_of_blocks`: exact blocks give the
limit of means payoff).

## Proposition 146.2
* The machine (pp. 147-148): states `PFState` (`(Norm_k, d)` and `P(j, t)`), `pfTrans`
  (common to all players; `aloneDeviant` detects a lone deviant), `pfOut`, `pfMachine`,
  `pfProfile`; footnote 2 (`def_8_6_c`, `bookMod`); `g*` (`maxGain`) and `m*` (`claim_8_6_b`).
* Runs: `pf_punish_run`, `pf_norm_run`, `pf_reach` (back in `(Norm_1, 0)` within `γ + m*`
  periods whatever happens), `pf_conform_run` (the cycle repeats), `pf_dev_cycle` and
  `pf_dev_block` (a deviant's total over a cycle with his deviation and the `m*` punishment
  periods is at most `(γ + m*) wᵢ`, because `γ g* + m* vᵢ ≤ m* wᵢ`).
* `claim_8_6_d` (payoff profile `w` after every history), `pfProfile_isSPE`,
  `proposition_146_2_machine`, `proposition_146_2`, `claim_8_5_h` (the profile is also a Nash
  equilibrium proving Proposition 144.3), `claim_8_2_b` (the Prisoner's Dilemma).

## `G₂` (Figure 146.1)
`claim_8_6_f` (`v = (1, 1)`, `g* = 2`, `m* = 2` and not `1`; the profile `gTwoPF` plays `(A, A)`
and punishes for two periods), `claim_8_6_g` (an SPE under the limit of means, not under the
overtaking or discounting criteria) and `claim_8_6_g_streams` (the book's comparison of
`(1, 1, 2, 2, …)` with `(0, 0, 2, 2, …)`).

## Exercise 148.1 (long- and short-lived players)
`IsLongShortSPE` (the game: the long-lived player 1 uses the limit of means, the short-lived
player of each period his stage payoff), `isLongShortSPE_iff` (short-lived players best-respond
after every history); `exercise_148_1_a` (Prisoner's Dilemma: the SPE are the profiles in which
short-lived players always play `D` and player 1 plays `C` with lower density `0` after every
history), `exercise_148_1_a_payoff` (player 1's payoff is `1`; examples); `exercise_148_1_b`
(modified game: every rational `x ∈ [1, 3]` is player 1's payoff in some SPE).

Departures: the machine's state set contains the `|N|` unreachable states `(Norm_1, j)`; `m*`
need not be a multiple of `γ` (`pfProfile_isSPE` takes any `m* ≥ 1` with
`γ g + m* vᵢ ≤ m* wᵢ`); Exercise 148.1 (a) is answered precisely (corrections file).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## An averaging lemma for streams made of blocks -/

/-- **Block lemma.** Let `d` be a bounded stream (`|d t| ≤ D`) and `good` a set of periods such
that some good period comes within the first `L` periods and from every good period `t` a block
of length `1 ≤ ℓ ≤ L` with sum `≤ 0` leads to the next good period `t + ℓ`. Then all partial sums
of `d` are at most `2 L D`. -/
theorem sum_le_of_blocks {d : ℕ → ℝ} {D : ℝ} {L : ℕ} {good : ℕ → Prop}
    (hd : ∀ t, |d t| ≤ D) (h0 : ∃ t₀, t₀ ≤ L ∧ good t₀)
    (hstep : ∀ t, good t → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ good (t + ℓ) ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), d s ≤ 0) (T : ℕ) :
    ∑ s ∈ Finset.range T, d s ≤ 2 * L * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  have hIco : ∀ a b, |∑ s ∈ Finset.Ico a b, d s| ≤ ((b - a : ℕ) : ℝ) * D := by
    intro a b
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => hd s).trans ?_
    simp
  have hrange : ∀ b, ∑ s ∈ Finset.range b, d s = ∑ s ∈ Finset.Ico 0 b, d s := by
    intro b
    rw [Finset.range_eq_Ico]
  have key : ∀ n, ∃ t, good t ∧ n ≤ t ∧ t ≤ n + L ∧ ∑ s ∈ Finset.range t, d s ≤ L * D := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t₀, ht₀, hg⟩ := h0
      refine ⟨t₀, hg, Nat.zero_le _, by omega, ?_⟩
      rw [hrange]
      refine (le_abs_self _).trans ((hIco 0 t₀).trans ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t₀ - 0 ≤ L)) hD
    | succ n ih =>
      obtain ⟨t, hg, hnt, htn, hsum⟩ := ih
      by_cases hlt : n + 1 ≤ t
      · exact ⟨t, hg, hlt, by omega, hsum⟩
      · obtain ⟨ℓ, hℓ1, hℓL, hg', hblock⟩ := hstep t hg
        refine ⟨t + ℓ, hg', by omega, by omega, ?_⟩
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right t ℓ)]
        linarith
  obtain ⟨t, -, hTt, htT, hsum⟩ := key T
  have hsplit := Finset.sum_range_add_sum_Ico d hTt
  have hrest := neg_abs_le (∑ s ∈ Finset.Ico T t, d s)
  have hb := hIco T t
  have hlen : ((t - T : ℕ) : ℝ) * D ≤ L * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t - T ≤ L)) hD
  nlinarith

/-- Partial sums of `d − x` bounded in absolute value give the limit of means payoff `x`. -/
theorem hasLoMPayoff_of_sum_bounded {d : ℕ → ℝ} {x C : ℝ}
    (h : ∀ T, |∑ s ∈ Finset.range T, (d s - x)| ≤ C) : HasLoMPayoff d x := by
  unfold HasLoMPayoff
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : (∑ t ∈ Finset.range T, d t) / T - x = (∑ s ∈ Finset.range T, (d s - x)) / T := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hTR]
  exact div_le_div_of_nonneg_right (h T) hTR.le

/-- **Averaging lemma.** If the partial sums of `d − x` are bounded above and `e` has limit of
means payoff `x`, then `d` is not preferred to `e` under the limit of means. -/
theorem not_lomPrefers_of_sum_le {d e : ℕ → ℝ} {x C : ℝ}
    (h : ∀ T, ∑ s ∈ Finset.range T, (d s - x) ≤ C) (he : HasLoMPayoff e x) :
    ¬ lomPrefers d e := by
  rintro ⟨ε, hε, hev⟩
  have hK := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat C)).2 (ε / 2) (by linarith)
  have he' := (tendsto_order.1 he).1 (x - ε / 2) (by linarith)
  obtain ⟨T, h1, h2, h3, hT⟩ :=
    (hev.and (hK.and (he'.and (Filter.eventually_ge_atTop 1)))).exists
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [avg_sub] at h1
  have hsum := h T
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h4 : (∑ t ∈ Finset.range T, d t) / T ≤ C / T + x := by
    rw [div_add' _ _ _ hTR.ne', div_le_div_iff_of_pos_right hTR]
    linarith
  linarith

/-- **The averaging lemma for blocks** (the heart of Proposition 146.2). A bounded stream that,
after at most `L` initial periods, splits into blocks of length at most `L` in each of which its
total is at most the block length times `x` (in the proof: an unpunished cycle, or a cycle with a
deviation followed by `m*` punishment periods) is not preferred under the limit of means to any
stream with limit of means payoff `x`. -/
theorem not_lomPrefers_of_blocks {d e : ℕ → ℝ} {x D : ℝ} {L : ℕ} {good : ℕ → Prop}
    (hd : ∀ t, |d t - x| ≤ D) (h0 : ∃ t₀, t₀ ≤ L ∧ good t₀)
    (hstep : ∀ t, good t → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ good (t + ℓ) ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), (d s - x) ≤ 0) (he : HasLoMPayoff e x) :
    ¬ lomPrefers d e :=
  not_lomPrefers_of_sum_le (sum_le_of_blocks (d := fun s => d s - x) hd h0 hstep) he

/-- A stream made of blocks in each of which its total is exactly the block length times `x`
has limit of means payoff `x`. -/
theorem hasLoMPayoff_of_blocks {d : ℕ → ℝ} {x D : ℝ} {L : ℕ} {good : ℕ → Prop}
    (hd : ∀ t, |d t - x| ≤ D) (h0 : ∃ t₀, t₀ ≤ L ∧ good t₀)
    (hstep : ∀ t, good t → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ good (t + ℓ) ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), (d s - x) = 0) : HasLoMPayoff d x := by
  have hup := sum_le_of_blocks (d := fun s => d s - x) hd h0
    (fun t ht => (hstep t ht).imp fun ℓ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩)
  have hlo := sum_le_of_blocks (d := fun s => -(d s - x)) (fun t => by rw [abs_neg]; exact hd t)
    h0 (fun t ht => (hstep t ht).imp fun ℓ h =>
      ⟨h.1, h.2.1, h.2.2.1, by rw [Finset.sum_neg_distrib, h.2.2.2, neg_zero]⟩)
  refine hasLoMPayoff_of_sum_bounded (C := 2 * L * D) fun T => abs_le.2 ⟨?_, hup T⟩
  have := hlo T
  rw [Finset.sum_neg_distrib] at this
  linarith

/-! ## Footnote 2: `m (mod γ)` -/

/-- O&R's `m (mod γ)` (p. 147, footnote 2): the integer `q ∈ {1, …, γ}` with `m = ℓγ + q`. -/
def bookMod (γ m : ℕ) : ℕ := (m - 1) % γ + 1

/-- **Definition** (O&R, §8.6, p. 147, footnote 2). For `m ≥ 1`, `m (mod γ)` is the unique
`q` with `1 ≤ q ≤ γ` and `m = ℓγ + q`; in particular `γ (mod γ) = γ`. With the Lean indexing of
cycle positions (`k : Fin γ` is the book's `k + 1`), the book's `(k + 1) + 1 (mod γ)` is the Lean
index `(k + 1) % γ`. -/
theorem def_8_6_c {γ : ℕ} (hγ : 0 < γ) (m : ℕ) (hm : 1 ≤ m) :
    (1 ≤ bookMod γ m ∧ bookMod γ m ≤ γ ∧ m = (m - 1) / γ * γ + bookMod γ m) ∧
    (∀ q ℓ, 1 ≤ q → q ≤ γ → m = ℓ * γ + q → q = bookMod γ m) ∧ bookMod γ γ = γ ∧
    ∀ k : ℕ, bookMod γ (k + 2) - 1 = (k + 1) % γ := by
  have h1 := Nat.mod_lt (m - 1) hγ
  have h2 := Nat.div_add_mod' (m - 1) γ
  refine ⟨⟨Nat.le_add_left _ _, by unfold bookMod; omega, by unfold bookMod; omega⟩,
    fun q ℓ hq1 hqγ hmq => ?_, ?_, fun k => by simp [bookMod]⟩
  · have e : m - 1 = (q - 1) + ℓ * γ := by omega
    unfold bookMod
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bookMod
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The machine of Proposition 146.2 -/

/-- The states of the machine of Proposition 146.2: `Sum.inl (k, d)` is `(Norm_{k+1}, d)` (the
`(k + 1)`th period of the cycle; `d = none` is the book's `d = 0`, `d = some j` means that `j`
deserves punishment) and `Sum.inr (j, r)` is `P(j, r + 1)` (`j` is punished, `r + 1` periods
left). The states `(Norm_1, some j)` are unreachable (the book omits them). -/
abbrev PFState (ι : Type*) (γ m : ℕ) := (Fin γ × Option ι) ⊕ (ι × Fin m)

/-- The initial state `(Norm_1, 0)`. -/
def pfStart {γ : ℕ} (hγ : 0 < γ) (m : ℕ) : PFState ι γ m := Sum.inl (⟨0, hγ⟩, none)

/-- The index `m* − 1` of the first punishment state `P(j, m*)`. -/
def pfLast {m : ℕ} (hm : 0 < m) : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- The state after `(Norm_{k+1}, d)` when the punishment flag becomes `d`: the next period of
the cycle, or (at the end of the cycle) `P(j, m*)` if `j` deserves punishment and `(Norm_1, 0)`
otherwise. -/
def pfNext {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (k : Fin γ) (d : Option ι) : PFState ι γ m :=
  if hk : k.1 + 1 < γ then Sum.inl (⟨k.1 + 1, hk⟩, d)
  else d.elim (pfStart hγ m) fun j => Sum.inr (j, pfLast hm)

open Classical in
/-- `aloneDeviant b a = some j` iff exactly one player, `j`, deviated from `b` in `a` ("player
`j` alone deviated", O&R, p. 148). -/
noncomputable def aloneDeviant (b a : Profile A) : Option ι :=
  if h : ∃ j, a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k then some (Classical.choose h) else none

theorem aloneDeviant_self (b : Profile A) : aloneDeviant b b = (none : Option ι) := by
  unfold aloneDeviant
  split_ifs with h
  · obtain ⟨j, hj, -⟩ := h
    exact absurd rfl hj
  · rfl

theorem aloneDeviant_eq_some {j : ι} {b a : Profile A} (hj : a j ≠ b j)
    (hk : ∀ k, k ≠ j → a k = b k) : aloneDeviant b a = some j := by
  have hex : ∃ j, a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k := ⟨j, hj, hk⟩
  unfold aloneDeviant
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, hk'⟩ := Classical.choose_spec hex
  congr 1
  by_contra hne
  exact hj (hk' j (Ne.symm hne))

/-- The transition function of Proposition 146.2 (common to all players). From `(Norm_k, 0)`
the flag becomes `j` if `j` alone deviated from `aᵏ`; a set flag is kept; at the end of the
cycle the machine moves to `P(j, m*)` or `(Norm_1, 0)`. From `P(j, t)` it moves to `P(j, t − 1)`,
and from `P(j, 1)` to `(Norm_1, 0)`, whatever happens (deviations during punishment are
ignored). -/
noncomputable def pfTrans {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A) :
    PFState ι γ m → Profile A → PFState ι γ m
  | Sum.inl (k, d), a => pfNext hγ hm k (d.elim (aloneDeviant (c k) a) some)
  | Sum.inr (j, r), _ =>
    if r.1 = 0 then pfStart hγ m
    else Sum.inr (j, ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩)

/-- The output function of player `i` in Proposition 146.2: `aᵏᵢ` in `(Norm_k, d)`; in
`P(j, t)`, `(p₋ⱼ)ᵢ` if `i ≠ j` and `bᵢ(p₋ᵢ)` if `i = j`. -/
noncomputable def pfOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (c : Fin γ → Profile A) (i : ι) : PFState ι γ m → A i
  | Sum.inl (k, _) => c k i
  | Sum.inr (j, _) => if i = j then bestResp u i (punish u i) else punish u j i

/-- **The machine of Proposition 146.2** (O&R, pp. 147-148) for player `i`, punishing every
deviant for `m* = m` periods after the end of the cycle `c` of length `γ`. -/
noncomputable def pfMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) (i : ι) : RMachine A i (PFState ι γ m) where
  init := pfStart hγ m
  out := pfOut u c i
  trans := pfTrans hγ hm c

/-- The strategy profile executed by the machines of Proposition 146.2. -/
noncomputable def pfProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) : RProfile A :=
  execProfile (pfMachine u hγ hm c)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def pfState {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    (h : RHist A) : PFState ι γ m :=
  h.foldl (pfTrans hγ hm c) (pfStart hγ m)

theorem pfMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A) (i : ι)
    (h : RHist A) : (pfMachine u hγ hm c i).state h = pfState hγ hm c h := rfl

theorem pfProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A) (i : ι)
    (h : RHist A) : pfProfile u hγ hm c i h = pfOut u c i (pfState hγ hm c h) := rfl

theorem pfState_append_singleton {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    (h : RHist A) (a : Profile A) :
    pfState (ι := ι) hγ hm c (h ++ [a]) = pfTrans hγ hm c (pfState hγ hm c h) a := by
  simp [pfState, List.foldl_append]

/-! ## Runs of the machine -/

/-- A punishment phase: from `P(j, r + 1)` the machine stays in `P(j, ·)` for `r + 1` periods and
then returns to `(Norm_1, 0)`, whatever is played. -/
theorem pf_punish_run {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) {j : ι} :
    ∀ (r : ℕ) (hr : r < m) (s : ℕ), σ s = Sum.inr (j, ⟨r, hr⟩) →
      (∀ n ≤ r, ∃ r', σ (s + n) = Sum.inr (j, r')) ∧ σ (s + r + 1) = pfStart hγ m := by
  intro r
  induction r with
  | zero =>
    intro hr s hs
    refine ⟨fun n hn => ⟨⟨0, hr⟩, by rw [Nat.le_zero.1 hn, Nat.add_zero, hs]⟩, ?_⟩
    rw [Nat.add_zero, hσ, hs]
    simp [pfTrans]
  | succ r ih =>
    intro hr s hs
    have h1 : σ (s + 1) = Sum.inr (j, ⟨r, by omega⟩) := by
      rw [hσ, hs]
      simp [pfTrans]
    obtain ⟨ih1, ih2⟩ := ih (by omega) (s + 1) h1
    refine ⟨fun n hn => ?_, by rw [show s + (r + 1) + 1 = s + 1 + r + 1 by ring]; exact ih2⟩
    rcases n with _ | n
    · exact ⟨_, hs⟩
    · rw [show s + (n + 1) = s + 1 + n by ring]
      exact ih1 n (by omega)

/-- From a normal state, within at most `γ` periods the machine reaches `(Norm_1, 0)` or the
first punishment state `P(j, m*)` of some `j`, whatever is played. -/
theorem pf_norm_run {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) :
    ∀ (N s : ℕ) (k : Fin γ) (d : Option ι), k.1 + N + 1 = γ → σ s = Sum.inl (k, d) →
      ∃ n, 1 ≤ n ∧ n ≤ N + 1 ∧
        (σ (s + n) = pfStart hγ m ∨ ∃ j, σ (s + n) = Sum.inr (j, pfLast hm)) := by
  intro N
  induction N with
  | zero =>
    intro s k d hk hs
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    rw [hσ, hs]
    simp only [pfTrans, pfNext, show ¬ k.1 + 1 < γ by omega, dite_false]
    cases d.elim (aloneDeviant (c k) (x s)) some with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j, rfl⟩
  | succ N ih =>
    intro s k d hk hs
    have h1 : σ (s + 1) = Sum.inl (⟨k.1 + 1, by omega⟩,
        d.elim (aloneDeviant (c k) (x s)) some) := by
      rw [hσ, hs]
      simp only [pfTrans, pfNext, show k.1 + 1 < γ by omega, dite_true]
    obtain ⟨n, hn1, hnN, hn⟩ := ih (s + 1) _ _ (by simp only; omega) h1
    refine ⟨n + 1, by omega, by omega, ?_⟩
    rwa [show s + (n + 1) = s + 1 + n by ring]

/-- From any state the machine reaches `(Norm_1, 0)` within at most `γ + m*` periods, whatever
is played. -/
theorem pf_reach {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) (s : ℕ) :
    ∃ n, n ≤ γ + m ∧ σ (s + n) = pfStart hγ m := by
  rcases hs : σ s with ⟨k, d⟩ | ⟨j, r⟩
  · obtain ⟨n, -, hnN, hn⟩ := pf_norm_run hσ (γ - 1 - k.1) s k d (by omega) hs
    rcases hn with hn | ⟨j, hj⟩
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨-, h2⟩ := pf_punish_run hσ (m - 1) (pfLast hm).2 (s + n) hj
      exact ⟨n + (m - 1) + 1, by omega, by rw [← h2]; ring_nf⟩
  · obtain ⟨-, h2⟩ := pf_punish_run hσ r.1 r.2 s hs
    exact ⟨r.1 + 1, by omega, by rw [← h2]; ring_nf⟩

theorem nat_succ_mod_of_lt {n γ : ℕ} (h : n % γ + 1 < γ) : (n + 1) % γ = n % γ + 1 := by
  have e : n + 1 = (n % γ + 1) + γ * (n / γ) := by have := Nat.mod_add_div n γ; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem nat_succ_mod_of_not_lt {n γ : ℕ} (hγ : 0 < γ) (h : ¬ n % γ + 1 < γ) :
    (n + 1) % γ = 0 := by
  have h2 := Nat.mod_lt n hγ
  have e : n + 1 = γ * (n / γ + 1) := by have := Nat.mod_add_div n γ; rw [Nat.mul_add]; omega
  rw [e, Nat.mul_mod_right]

theorem cyclePath_of_lt {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (k : Fin γ) :
    cyclePath hγ c k.1 = c k := by
  simp [cyclePath, Nat.mod_eq_of_lt k.2]

/-- **Conforming play from `(Norm_1, 0)`.** If from period `t` on the outcome in every normal
state `(Norm_k, d)` is `aᵏ`, the machine cycles through `(Norm_1, 0), …, (Norm_γ, 0)` forever
and the outcome path repeats the cycle. -/
theorem pf_conform_run {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) {t : ℕ} (ht : σ t = pfStart hγ m)
    (hnorm : ∀ s (k : Fin γ) d, t ≤ s → σ s = Sum.inl (k, d) → x s = c k) (n : ℕ) :
    σ (t + n) = Sum.inl (⟨n % γ, Nat.mod_lt _ hγ⟩, none) ∧ x (t + n) = cyclePath hγ c n := by
  have hst : ∀ n, σ (t + n) = Sum.inl (⟨n % γ, Nat.mod_lt _ hγ⟩, none) := by
    intro n
    induction n with
    | zero => simpa [pfStart] using ht
    | succ n ih =>
      have hx := hnorm _ _ _ (Nat.le_add_right t n) ih
      rw [← add_assoc, hσ, ih, hx]
      simp only [pfTrans, Option.elim, aloneDeviant_self, pfNext]
      split_ifs with h
      · simp [nat_succ_mod_of_lt h]
      · simp [pfStart, nat_succ_mod_of_not_lt hγ h]
  exact ⟨hst n, hnorm _ _ _ (Nat.le_add_right t n) (hst n)⟩

/-! ## Unilateral deviations from the machine profile -/

/-- In a normal state `(Norm_k, d)`, if every player other than `i` follows the machine, the
outcome differs from `aᵏ` at most in `i`'s action. -/
theorem pf_eq_update_of_norm [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {γ m : ℕ} {c : Fin γ → Profile A} {i : ι}
    {q : PFState ι γ m} {a : Profile A} (hx : ∀ j, j ≠ i → a j = pfOut u c j q) {k : Fin γ}
    {d : Option ι} (hq : q = Sum.inl (k, d)) : a = Function.update (c k) i (a i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, hx j hj, hq]
    rfl

/-- In a punishment state `P(i, t)` of the deviant `i`, if every other player follows the
machine, the outcome is `p₋ᵢ` with `i`'s own action. -/
theorem pf_eq_update_of_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {γ m : ℕ} {c : Fin γ → Profile A} {i : ι}
    {q : PFState ι γ m} {a : Profile A} (hx : ∀ j, j ≠ i → a j = pfOut u c j q) {r : Fin m}
    (hq : q = Sum.inr (i, r)) : a = Function.update (punish u i) i (a i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, hx j hj, hq]
    simp [pfOut, hj]

/-- One period of a normal state when only `i` may deviate and the flag is `0` or `i`: either
nobody deviated (outcome `aᵏ`, flag stays `0`), or the flag is now `i`. -/
theorem pf_step_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {i : ι} {q : PFState ι γ m} {a : Profile A} (hx : ∀ j, j ≠ i → a j = pfOut u c j q)
    {k : Fin γ} {d : Option ι} (hq : q = Sum.inl (k, d)) (hd : d = none ∨ d = some i) :
    (d = none ∧ a = c k ∧ pfTrans hγ hm c q a = pfNext hγ hm k none) ∨
      pfTrans hγ hm c q a = pfNext hγ hm k (some i) := by
  have ha := pf_eq_update_of_norm hx hq
  subst hq
  by_cases hai : a i = c k i
  · have hac : a = c k := by rw [ha, hai, Function.update_eq_self]
    rcases hd with rfl | rfl
    · left
      refine ⟨rfl, hac, ?_⟩
      simp [pfTrans, hac, aloneDeviant_self]
    · right
      rfl
  · right
    have hdev : aloneDeviant (c k) a = some i := by
      refine aloneDeviant_eq_some hai fun j hj => ?_
      rw [ha, Function.update_of_ne hj]
    rcases hd with rfl | rfl
    · simp [pfTrans, hdev]
    · rfl

/-- **A cycle with a possible deviation by `i`.** From `(Norm_1, 0)`, if every player other than
`i` follows the machine, the machine runs through the normal states of the cycle and then either
returns to `(Norm_1, 0)` (and then nobody deviated during the cycle) or enters `P(i, m*)`. -/
theorem pf_dev_cycle [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {i : ι} {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t))
    (hx : ∀ t j, j ≠ i → x t j = pfOut u c j (σ t)) {t : ℕ} (ht : σ t = pfStart hγ m) :
    (∀ n, n < γ → ∃ k : Fin γ, k.1 = n ∧ ∃ d, σ (t + n) = Sum.inl (k, d)) ∧
      ((σ (t + γ) = pfStart hγ m ∧ ∀ n, n < γ → x (t + n) = cyclePath hγ c n) ∨
        σ (t + γ) = Sum.inr (i, pfLast hm)) := by
  have inv : ∀ n, n < γ → ∃ k : Fin γ, k.1 = n ∧
      ((σ (t + n) = Sum.inl (k, none) ∧ ∀ n', n' < n → x (t + n') = cyclePath hγ c n') ∨
        σ (t + n) = Sum.inl (k, some i)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨⟨0, hγ⟩, rfl, Or.inl ⟨ht, fun n' h => absurd h (Nat.not_lt_zero _)⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨k, hk, hcase⟩ := ih (by omega)
      have hlt : k.1 + 1 < γ := by omega
      refine ⟨⟨k.1 + 1, hlt⟩, by simp [hk], ?_⟩
      rw [← add_assoc, hσ]
      rcases hcase with ⟨hs, hprev⟩ | hs
      · rcases pf_step_dev (hm := hm) (hx (t + n)) hs (Or.inl rfl) with ⟨-, hxc, hnext⟩ | hnext
        · left
          refine ⟨by rw [hnext]; simp [pfNext, hlt], fun n' hn' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hn' with h | rfl
          · exact hprev n' h
          · rw [hxc, ← hk, cyclePath_of_lt]
        · right
          rw [hnext]
          simp [pfNext, hlt]
      · rcases pf_step_dev (hm := hm) (hx (t + n)) hs (Or.inr rfl) with ⟨h, -⟩ | hnext
        · exact absurd h (Option.some_ne_none i)
        · right
          rw [hnext]
          simp [pfNext, hlt]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, hk, hcase⟩ := inv n hn
    rcases hcase with ⟨hs, -⟩ | hs
    · exact ⟨k, hk, _, hs⟩
    · exact ⟨k, hk, _, hs⟩
  · obtain ⟨k, hk, hcase⟩ := inv (γ - 1) (by omega)
    have hnlt : ¬ k.1 + 1 < γ := by omega
    have hγ1 : t + γ = t + (γ - 1) + 1 := by omega
    rw [hγ1, hσ]
    rcases hcase with ⟨hs, hprev⟩ | hs
    · rcases pf_step_dev (hm := hm) (hx (t + (γ - 1))) hs (Or.inl rfl) with
        ⟨-, hxc, hnext⟩ | hnext
      · left
        refine ⟨by rw [hnext]; simp [pfNext, hnlt], fun n' hn' => ?_⟩
        rcases Nat.lt_or_ge n' (γ - 1) with h | h
        · exact hprev n' h
        · obtain rfl : n' = γ - 1 := by omega
          rw [hxc, ← hk, cyclePath_of_lt]
      · right
        rw [hnext]
        simp [pfNext, hnlt]
    · rcases pf_step_dev (hm := hm) (hx (t + (γ - 1))) hs (Or.inr rfl) with ⟨h, -⟩ | hnext
      · exact absurd h (Option.some_ne_none i)
      · right
        rw [hnext]
        simp [pfNext, hnlt]

/-- Over an unperturbed cycle the excess of `i`'s payoff over `wᵢ` sums to zero. -/
theorem pf_sum_cycle {u : ι → Profile A → ℝ} {γ : ℕ} (hγ : 0 < γ) {c : Fin γ → Profile A}
    {i : ι} {w : ℝ} (hw : ∑ k, u i (c k) = γ * w) {x : ℕ → Profile A} {t : ℕ}
    (hx : ∀ n, n < γ → x (t + n) = cyclePath hγ c n) :
    ∑ s ∈ Finset.Ico t (t + γ), (u i (x s) - w) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun n hn => by rw [hx n (Finset.mem_range.1 hn)]]
  rw [Finset.sum_sub_distrib, sum_range_cyclePath hγ c (u i), hw]
  simp

/-- **A deviation block.** From `(Norm_1, 0)`, if only `i` may deviate, the next return to
`(Norm_1, 0)` comes after `γ` periods (no deviation) or `γ + m*` periods (a deviation and its
punishment), and over this block `i`'s total payoff is at most the block length times `wᵢ`:
`γ g* + m* vᵢ ≤ m* wᵢ`. -/
theorem pf_dev_block [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {i : ι} {w g : ℝ} (hw : ∑ k, u i (c k) = γ * w)
    (hg : ∀ k b, u i (Function.update (c k) i b) ≤ u i (c k) + g)
    (hmg : γ * g + m * minimaxValue u i ≤ m * w) {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t))
    (hx : ∀ t j, j ≠ i → x t j = pfOut u c j (σ t)) {t : ℕ} (ht : σ t = pfStart hγ m) :
    ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ γ + m ∧ σ (t + ℓ) = pfStart hγ m ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), (u i (x s) - w) ≤ 0 := by
  obtain ⟨hshape, hend⟩ := pf_dev_cycle hσ hx ht
  rcases hend with ⟨hst, hcyc⟩ | hpun
  · exact ⟨γ, hγ, by omega, hst, (pf_sum_cycle hγ hw hcyc).le⟩
  · obtain ⟨hP, hback⟩ := pf_punish_run hσ (m - 1) (pfLast hm).2 (t + γ) hpun
    refine ⟨γ + m, by omega, le_rfl, by rw [← hback]; congr 1; omega, ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right t γ) (by omega : t + γ ≤ t + (γ + m))]
    have h1 : ∑ s ∈ Finset.Ico t (t + γ), (u i (x s) - w) ≤ γ * g := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hle : ∀ n ∈ Finset.range γ,
          u i (x (t + n)) - w ≤ (u i (cyclePath hγ c n) - w) + g := by
        intro n hn
        obtain ⟨k, rfl, d, hs⟩ := hshape n (Finset.mem_range.1 hn)
        rw [pf_eq_update_of_norm (hx (t + k)) hs, cyclePath_of_lt]
        linarith [hg k (x (t + k) i)]
      refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_range_cyclePath hγ c (u i), hw]
      simp
    have h2 : ∑ s ∈ Finset.Ico (t + γ) (t + (γ + m)), (u i (x s) - w) ≤
        m * (minimaxValue u i - w) := by
      rw [Finset.sum_Ico_eq_sum_range, show t + (γ + m) - (t + γ) = m by omega]
      have hle : ∀ n ∈ Finset.range m, u i (x (t + γ + n)) - w ≤ minimaxValue u i - w := by
        intro n hn
        obtain ⟨r', hs⟩ := hP n (by have := Finset.mem_range.1 hn; omega)
        rw [pf_eq_update_of_punish (hx (t + γ + n)) hs]
        linarith [u_update_punish_le u i (x (t + γ + n) i)]
      refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith

/-- The state sequence along the path of any profile from `h` follows the transition function. -/
theorem pf_run_trans {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    (s : RProfile A) (h : RHist A) (t : ℕ) :
    pfState (ι := ι) hγ hm c (histFrom s h (t + 1)) =
      pfTrans hγ hm c (pfState hγ hm c (histFrom s h t)) (pathFrom s h t) := by
  rw [histFrom_succ', pfState_append_singleton]

/-- Along the path of `(s₋ᵢ, τ)` every player other than `i` follows his machine. -/
theorem pf_run_out [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    {i : ι} (τ : RStrategy A i) (h : RHist A) (t : ℕ) (j : ι) (hj : j ≠ i) :
    pathFrom (Function.update (pfProfile u hγ hm c) i τ) h t j =
      pfOut u c j (pfState hγ hm c (histFrom (Function.update (pfProfile u hγ hm c) i τ) h t)) := by
  simp only [pathFrom, play, Function.update_of_ne hj, pfProfile_apply]

/-- **Claim** (O&R, §8.6, p. 147: "the payoff profile is `w` after every possible history"). Under
the machine profile of Proposition 146.2, after every history `h` the continuation path has limit
of means payoff profile `w`: within `γ + m*` periods the machines are in `(Norm_1, 0)` and the
cycle is repeated forever. -/
theorem claim_8_6_d [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    {w : ι → ℝ} (hw : ∀ i, ∑ k, u i (c k) = γ * w i) (h : RHist A) :
    IsLoMPayoffProfile (fun t i => u i (pathFrom (pfProfile u hγ hm c) h t)) w := by
  intro i
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  set s := pfProfile u hγ hm c
  set σ : ℕ → PFState ι γ m := fun t => pfState hγ hm c (histFrom s h t)
  have hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (pathFrom s h t) :=
    pf_run_trans hγ hm c s h
  have hall : ∀ t j, pathFrom s h t j = pfOut u c j (σ t) := fun t j => rfl
  have hD : ∀ t, |u i (pathFrom s h t) - w i| ≤ M + |w i| :=
    fun t => (abs_sub _ _).trans (by linarith [hM i (pathFrom s h t)])
  refine hasLoMPayoff_of_blocks (L := γ + m) (good := fun t => σ t = pfStart hγ m) hD ?_
    fun t ht => ?_
  · obtain ⟨n, hn, hst⟩ := pf_reach hσ 0
    exact ⟨n, hn, by simpa using hst⟩
  · have hnorm : ∀ s' (k : Fin γ) d, t ≤ s' → σ s' = Sum.inl (k, d) → pathFrom s h s' = c k :=
      fun s' k d _ hs => by funext j; rw [hall, hs]; rfl
    have hrun := pf_conform_run hσ ht hnorm
    refine ⟨γ, hγ, by omega, ?_, pf_sum_cycle hγ (hw i) fun n _ => (hrun n).2⟩
    rw [(hrun γ).1]
    simp [pfStart]

/-- **The machine profile of Proposition 146.2 is a subgame perfect equilibrium** of the limit
of means repeated game, for any cycle `c` with average payoff profile `w`, any bound `g` on the
one-period gains from deviating from the cycle and any punishment length `m* ≥ 1` with
`γ g + m* vᵢ ≤ m* wᵢ`; after every history its payoff profile is `w`. -/
theorem pfProfile_isSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    {w : ι → ℝ} {g : ℝ} (hw : ∀ i, ∑ k, u i (c k) = γ * w i)
    (hg : ∀ i k b, u i (Function.update (c k) i b) ≤ u i (c k) + g)
    (hmg : ∀ i, γ * g + m * minimaxValue u i ≤ m * w i) :
    IsSPE lomPrefers u (pfProfile u hγ hm c) ∧
      ∀ h, IsLoMPayoffProfile (fun t i => u i (pathFrom (pfProfile u hγ hm c) h t)) w := by
  refine ⟨fun h i τ => ?_, claim_8_6_d u hγ hm c hw⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  set s' := Function.update (pfProfile u hγ hm c) i τ
  set σ : ℕ → PFState ι γ m := fun t => pfState hγ hm c (histFrom s' h t)
  have hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (pathFrom s' h t) :=
    pf_run_trans hγ hm c s' h
  have hx : ∀ t j, j ≠ i → pathFrom s' h t j = pfOut u c j (σ t) :=
    fun t j hj => pf_run_out u hγ hm c τ h t j hj
  have hD : ∀ t, |u i (pathFrom s' h t) - w i| ≤ M + |w i| :=
    fun t => (abs_sub _ _).trans (by linarith [hM i (pathFrom s' h t)])
  refine not_lomPrefers_of_blocks (L := γ + m) (good := fun t => σ t = pfStart hγ m) hD ?_
    (fun t ht => pf_dev_block (hw i) (hg i) (hmg i) hσ hx ht)
    (claim_8_6_d u hγ hm c hw h i)
  obtain ⟨n, hn, hst⟩ := pf_reach hσ 0
  exact ⟨n, hn, by simpa using hst⟩

/-! ## Proposition 146.2 -/

/-- `g*`: the maximum of `uᵢ(a₋ᵢ, a'ᵢ) − uᵢ(a)` over all players `i`, outcomes `a` and actions
`a'ᵢ` (O&R, p. 147): the largest one-period gain from a unilateral deviation (`0` if there are
no players). -/
noncomputable def maxGain [DecidableEq ι] (u : ι → Profile A → ℝ) : ℝ :=
  ⨆ p : ((i : ι) × (Profile A × A i)), u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1

theorem le_maxGain [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    (i : ι) (a : Profile A) (b : A i) : u i (Function.update a i b) - u i a ≤ maxGain u :=
  le_ciSup (f := fun p : ((i : ι) × (Profile A × A i)) =>
    u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1) (Set.finite_range _).bddAbove ⟨i, a, b⟩

/-- The punishment length: for any `g` and `vᵢ < wᵢ` for all (finitely many) `i`, some
`m* ≥ 1`, a multiple of `γ`, satisfies `γ g + m* vᵢ ≤ m* wᵢ` for all `i`. -/
theorem exists_punishLength [Finite ι] {γ : ℕ} (hγ : 0 < γ) (g : ℝ) {v w : ι → ℝ}
    (h : ∀ i, v i < w i) :
    ∃ m : ℕ, 1 ≤ m ∧ γ ∣ m ∧ ∀ i, γ * g + m * v i ≤ m * w i := by
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ w i - v i := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => w i - v i
      exact ⟨w i₀ - v i₀, by linarith [h i₀], hi₀⟩
    · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hne⟩
  set N : ℕ := ⌈γ * g / ε⌉₊ + 1
  have hγR : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hN : γ * g / ε ≤ N := (Nat.le_ceil _).trans (by simp [N])
  have hNε : γ * g ≤ N * ε := by rwa [div_le_iff₀ hε] at hN
  refine ⟨γ * N, Nat.one_le_iff_ne_zero.2 (by positivity), dvd_mul_right γ N, fun i => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) * ε ≤ ((γ * N : ℕ) : ℝ) * ε := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hγR (mul_nonneg hN0 hε.le)]
  have h2 : ((γ * N : ℕ) : ℝ) * ε ≤ ((γ * N : ℕ) : ℝ) * (w i - v i) :=
    mul_le_mul_of_nonneg_left (hεle i) (Nat.cast_nonneg _)
  nlinarith

/-- **Claim** (O&R, §8.6, p. 147). For a finite game, `g*` exists (it is a maximum when there
are players, and `g* ≥ 0`); and since `wᵢ > vᵢ` there is an integer `m* ≥ 1`, an integral
multiple of `γ`, with `γ g* + m* vᵢ ≤ m* wᵢ` for all `i ∈ N`. -/
theorem claim_8_6_b [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) {w : ι → ℝ}
    (he : IsStrictlyEnforceable u w) :
    (∀ i a b, u i (Function.update a i b) - u i a ≤ maxGain u) ∧
      (Nonempty ι → ∃ i a b, u i (Function.update a i b) - u i a = maxGain u) ∧
      0 ≤ maxGain u ∧
      ∃ m : ℕ, 1 ≤ m ∧ γ ∣ m ∧ ∀ i, γ * maxGain u + m * minimaxValue u i ≤ m * w i := by
  have hnn : 0 ≤ maxGain u := by
    by_cases hne : Nonempty ι
    · obtain ⟨i⟩ := hne
      obtain ⟨a⟩ : Nonempty (Profile A) := inferInstance
      have := le_maxGain u i a (a i)
      rwa [Function.update_eq_self, sub_self] at this
    · have : IsEmpty ((i : ι) × (Profile A × A i)) := ⟨fun p => hne ⟨p.1⟩⟩
      exact (Real.iSup_of_isEmpty _).ge
  refine ⟨le_maxGain u, fun hne => ?_, hnn, exists_punishLength hγ _ he⟩
  obtain ⟨i⟩ := hne
  obtain ⟨a⟩ : Nonempty (Profile A) := inferInstance
  have : Nonempty ((i : ι) × (Profile A × A i)) := ⟨⟨i, a, a i⟩⟩
  obtain ⟨⟨j, b, c⟩, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : ((i : ι) × (Profile A × A i)) =>
    u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1)
  exact ⟨j, b, c, hp⟩

/-- The machines of Proposition 146.2 have `γ(|N| + 1) + |N| m*` states (the book's set omits the
`|N|` unreachable states `(Norm_1, j)`). -/
theorem pfMachine_numStates [Fintype ι] [DecidableEq ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) (i : ι) :
    (pfMachine u hγ hm c i).numStates = γ * (Fintype.card ι + 1) + Fintype.card ι * m := by
  simp [Machine.numStates, Nat.card_eq_fintype_card]

/-- **Proposition 146.2** (perfect folk theorem for the limit of means criterion; O&R,
pp. 146-148), with the book's machines. Let `w = ∑ₐ (βₐ/γ) u(a)` be feasible and strictly
enforceable and `c` the cycle with `βₐ` copies of each `a`. With `g*` (`maxGain`) and `m*` as in
`claim_8_6_b`, the profile executed by the machines `pfMachine` (punish a lone deviant by `p₋ⱼ`
for `m*` periods from the end of the cycle on, then return to the cycle) is a subgame perfect
equilibrium of the limit of means infinitely repeated game, with payoff profile `w` after every
history. -/
theorem proposition_146_2_machine [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) :
    ∃ (γ m : ℕ) (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A),
      (∀ i, ∑ k, u i (c k) = γ * w i) ∧ γ ∣ m ∧
      (∀ i, γ * maxGain u + m * minimaxValue u i ≤ m * w i) ∧
      IsSPE lomPrefers u (execProfile (pfMachine u hγ hm c)) ∧
      HasLoMValue u (execProfile (pfMachine u hγ hm c)) w ∧
      ∀ h, IsLoMPayoffProfile
        (fun t i => u i (pathFrom (execProfile (pfMachine u hγ hm c)) h t)) w := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, hc⟩ := exists_cycle β
  have hcw : ∀ i, ∑ k, u i (c k) = ((∑ a, β a : ℕ) : ℝ) * w i := by
    intro i
    have hne : ((∑ a, β a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
    rw [hc (u i), hw i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  obtain ⟨-, -, hnn, m, hm1, hdvd, hmg⟩ := claim_8_6_b u hγ he
  have hm : 0 < m := hm1
  have hg : ∀ i k b, u i (Function.update (c k) i b) ≤ u i (c k) + maxGain u :=
    fun i k b => by linarith [le_maxGain u i (c k) b]
  obtain ⟨hspe, hpay⟩ := pfProfile_isSPE u hγ hm c hcw hg hmg
  exact ⟨_, m, hγ, hm, c, hcw, hdvd, hmg, hspe, hpay [], hpay⟩

/-- **Proposition 146.2** (perfect folk theorem for the limit of means criterion; O&R, p. 146).
Every feasible strictly enforceable payoff profile of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` is a
subgame perfect equilibrium payoff profile of the limit of means infinitely repeated game. (The
proof, left to the reader in the book, is `proposition_146_2_machine`: a deviant's total over a
cycle with his deviation and the following `m*` punishment periods is at most `(γ + m*) wᵢ`
(`pf_dev_block`), and such blocks cannot give him more on average (`not_lomPrefers_of_blocks`),
whatever he does in finitely or infinitely many periods.) -/
theorem proposition_146_2 [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) :
    ∃ s : RProfile A, IsSPE lomPrefers u s ∧ HasLoMValue u s w := by
  obtain ⟨_, _, _, _, _, _, _, _, hspe, hval, _⟩ := proposition_146_2_machine u hf he
  exact ⟨_, hspe, hval⟩

/-- **Claim** (O&R, §8.5, p. 145). The trigger strategies are not the only ones that prove
Proposition 144.3: for a feasible strictly enforceable `w`, the machine profile of Proposition
146.2, which punishes a deviant only for `m*` periods and then returns to the cycle (payoff `w`
after every history, `claim_8_6_d`), is a Nash equilibrium of the limit of means repeated game
with payoff profile `w`. -/
theorem claim_8_5_h [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) :
    ∃ (γ m : ℕ) (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A),
      IsNE lomPrefers u (pfProfile u hγ hm c) ∧ HasLoMValue u (pfProfile u hγ hm c) w ∧
      ∀ h, IsLoMPayoffProfile (fun t i => u i (pathFrom (pfProfile u hγ hm c) h t)) w := by
  obtain ⟨γ, m, hγ, hm, c, -, -, -, hspe, hval, hpay⟩ := proposition_146_2_machine u hf he
  exact ⟨γ, m, hγ, hm, c, hspe.isNE, hval, hpay⟩

/-! ## The game `G₂`: limited punishment is not credible under overtaking or discounting -/

/-- The outcome `(D, A)` of `G₂`. -/
abbrev gDA : Profile (fun _ : Fin 2 => Fin 2) := prof2 1 0

/-- In `G₂` the punishment of player 1 has player 2 play `D`. -/
theorem punish_gTwoU_zero : punish gTwoU 0 1 = 1 := by
  have h := isMinmaxProfile_punish gTwoU 0 (prof2 1 1)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, punish gTwoU 0 = prof2 a b := ⟨_, _, eq_prof2 _⟩
  rw [hab, bestReplyValue_fin2, bestReplyValue_fin2] at h
  rw [hab, prof2_one]
  fin_cases b
  · fin_cases a <;> norm_num [gTwoU] at h
  · rfl

/-- The cycle of length `γ = 1` consisting of `(A, A)`. -/
def gTwoCycle : Fin 1 → Profile (fun _ : Fin 2 => Fin 2) := fun _ => gAA

/-- The strategy profile of Proposition 146.2 in `G₂` supporting `(A, A)` in every period, with
`γ = 1` and `m* = 2` (O&R, p. 148). -/
noncomputable def gTwoPF : RProfile (fun _ : Fin 2 => Fin 2) :=
  pfProfile gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle

/-- `g* = 2` in `G₂`. -/
theorem maxGain_gTwoU : maxGain gTwoU = 2 := by
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · obtain ⟨i, a, b⟩ := p
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    change Fin 2 at b
    fin_cases i <;> fin_cases x <;> fin_cases y <;> fin_cases b <;> norm_num [gTwoU]
  · have h := le_maxGain gTwoU 1 gAA 1
    have e : gTwoU 1 (Function.update gAA 1 1) - gTwoU 1 gAA = 2 := by norm_num [gTwoU]
    linarith

theorem pfState_gTwo_dev (a : Profile (fun _ : Fin 2 => Fin 2)) (j : Fin 2) (hj : a j ≠ gAA j)
    (hk : ∀ k, k ≠ j → a k = gAA k) :
    pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a] = Sum.inr (j, ⟨1, by norm_num⟩) := by
  have hdev : aloneDeviant gAA a = some j := aloneDeviant_eq_some hj hk
  change pfTrans Nat.one_pos Nat.zero_lt_two gTwoCycle (pfStart Nat.one_pos 2) a = _
  simp [pfTrans, pfStart, pfNext, gTwoCycle, hdev, pfLast]

theorem pfState_gAD : pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [gAD] =
    Sum.inr ((1 : Fin 2), ⟨1, by norm_num⟩) :=
  pfState_gTwo_dev gAD 1 (by decide) fun k hk => by fin_cases k <;> simp_all

theorem pfState_gDA : pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [gDA] =
    Sum.inr ((0 : Fin 2), ⟨1, by norm_num⟩) :=
  pfState_gTwo_dev gDA 0 (by decide) fun k hk => by fin_cases k <;> simp_all

/-- In `G₂`, after the history `[(A, D)]`, if player 1 plays `A` whenever the machines are in a
normal state, the machines are in `P(2, ·)` for two periods and the outcome is `(A, A)` from the
third period on. -/
theorem gTwoPF_after_gAD (τ : RStrategy (fun _ : Fin 2 => Fin 2) 0)
    (hτ : ∀ g k d, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle g = Sum.inl (k, d) → τ g = 0) :
    (∀ t, t < 2 → ∃ r, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle
        (histFrom (Function.update gTwoPF 0 τ) [gAD] t) = Sum.inr ((1 : Fin 2), r)) ∧
      ∀ t, 2 ≤ t → pathFrom (Function.update gTwoPF 0 τ) [gAD] t = gAA := by
  set s' := Function.update gTwoPF 0 τ
  set σ : ℕ → PFState (Fin 2) 1 2 := fun t =>
    pfState Nat.one_pos Nat.zero_lt_two gTwoCycle (histFrom s' [gAD] t)
  have hσ : ∀ t, σ (t + 1) = pfTrans Nat.one_pos Nat.zero_lt_two gTwoCycle (σ t)
      (pathFrom s' [gAD] t) := pf_run_trans _ _ _ s' [gAD]
  obtain ⟨hP, hback⟩ := pf_punish_run hσ 1 (by norm_num) 0 pfState_gAD
  refine ⟨fun t ht => by simpa using hP t (by omega), fun t ht => ?_⟩
  have hnorm : ∀ s (k : Fin 1) d, 2 ≤ s → σ s = Sum.inl (k, d) →
      pathFrom s' [gAD] s = gTwoCycle k := by
    intro s k d _ hs
    funext j
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
    · simp only [s', pathFrom, play, Function.update_self]
      exact hτ _ k d hs
    · have h1 : pathFrom s' [gAD] s 1 = pfOut gTwoU gTwoCycle 1 (σ s) :=
        pf_run_out gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle τ [gAD] s 1 (by decide)
      rw [h1, hs]
      rfl
  have := (pf_conform_run hσ (t := 2) (by simpa using hback) hnorm (t - 2)).2
  rwa [show 2 + (t - 2) = t by omega] at this

/-- After `[(A, D)]`, player 1's stream under `gTwoPF` is `(0, 0, 2, 2, …)`, and if he plays `A`
in every period it is pointwise at least as large and larger in the first period. -/
theorem gTwoPF_streams :
    (∀ t, stream gTwoU gTwoPF [gAD] 0 t ≤
      stream gTwoU (Function.update gTwoPF 0 fun _ => 0) [gAD] 0 t) ∧
    stream gTwoU gTwoPF [gAD] 0 0 <
      stream gTwoU (Function.update gTwoPF 0 fun _ => 0) [gAD] 0 0 := by
  have hτs : ∀ g k d, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle g = Sum.inl (k, d) →
      gTwoPF 0 g = 0 := by
    intro g k d hs
    change pfOut gTwoU gTwoCycle 0 (pfState Nat.one_pos Nat.zero_lt_two gTwoCycle g) = 0
    rw [hs]
    rfl
  obtain ⟨hP₁, hA₁⟩ := gTwoPF_after_gAD (gTwoPF 0) hτs
  obtain ⟨hP₂, hA₂⟩ := gTwoPF_after_gAD (fun _ => 0) fun _ _ _ _ => rfl
  rw [Function.update_eq_self] at hP₁ hA₁
  have hlow : ∀ t, t < 2 → stream gTwoU gTwoPF [gAD] 0 t = 0 := by
    intro t ht
    obtain ⟨r, hr⟩ := hP₁ t ht
    have h0 : pathFrom gTwoPF [gAD] t 0 = 1 := by
      change pfOut gTwoU gTwoCycle 0 (pfState Nat.one_pos Nat.zero_lt_two gTwoCycle
        (histFrom gTwoPF [gAD] t)) = 1
      rw [hr]
      simpa [pfOut] using punish_gTwoU_one
    change gTwoU 0 (pathFrom gTwoPF [gAD] t) = 0
    rw [eq_prof2 (pathFrom gTwoPF [gAD] t), h0]
    generalize pathFrom gTwoPF [gAD] t 1 = y
    fin_cases y <;> norm_num [gTwoU]
  have hdev : ∀ t, t < 2 → 1 ≤ stream gTwoU (Function.update gTwoPF 0 fun _ => 0) [gAD] 0 t := by
    intro t _
    change 1 ≤ gTwoU 0 (pathFrom (Function.update gTwoPF 0 fun _ => 0) [gAD] t)
    have h0 : pathFrom (Function.update gTwoPF 0 fun _ => (0 : Fin 2)) [gAD] t 0 = 0 := by
      simp [pathFrom, play]
    rw [eq_prof2 (pathFrom _ [gAD] t), h0]
    generalize pathFrom (Function.update gTwoPF 0 fun _ => (0 : Fin 2)) [gAD] t 1 = y
    fin_cases y <;> norm_num [gTwoU]
  refine ⟨fun t => ?_, by linarith [hlow 0 (by norm_num), hdev 0 (by norm_num)]⟩
  rcases Nat.lt_or_ge t 2 with ht | ht
  · linarith [hlow t ht, hdev t ht]
  · change gTwoU 0 (pathFrom gTwoPF [gAD] t) ≤
      gTwoU 0 (pathFrom (Function.update gTwoPF 0 fun _ => 0) [gAD] t)
    rw [hA₁ t ht, hA₂ t ht]

/-- From a history after which the machines are in `(Norm_1, 0)`, the profile of Proposition
146.2 repeats the cycle. -/
theorem pathFrom_pfProfile_of_start [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) {h : RHist A} (hh : pfState hγ hm c h = pfStart hγ m) (n : ℕ) :
    pathFrom (pfProfile u hγ hm c) h n = cyclePath hγ c n := by
  set s := pfProfile u hγ hm c
  set σ : ℕ → PFState ι γ m := fun t => pfState hγ hm c (histFrom s h t)
  have hnorm : ∀ s' (k : Fin γ) d, 0 ≤ s' → σ s' = Sum.inl (k, d) → pathFrom s h s' = c k :=
    fun s' k d _ hs => by funext j; change pfOut u c j (σ s') = _; rw [hs]; rfl
  simpa using (pf_conform_run (pf_run_trans hγ hm c s h) (t := 0) hh hnorm n).2

/-- The profile `gTwoPF` is a subgame perfect equilibrium of the limit of means repeated game of
`G₂` (Proposition 146.2 with `w = (2, 3)`, `g* = 2`, `m* = 2`). -/
theorem gTwoPF_isSPE : IsSPE lomPrefers gTwoU gTwoPF := by
  refine (pfProfile_isSPE gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle (w := payoffVec gTwoU gAA)
    (g := 2) (fun i => ?_) (fun i k b => ?_) fun i => ?_).1
  · simp [gTwoCycle, payoffVec]
  · change Fin 2 at b
    fin_cases i <;> fin_cases b <;> norm_num [gTwoCycle, gTwoU]
  · rw [(claim_8_5_i i).2.1]
    fin_cases i <;> norm_num [payoffVec, gTwoU]

theorem gTwoPF_apply (i : Fin 2) (h : RHist (fun _ : Fin 2 => Fin 2)) :
    gTwoPF i h = pfOut gTwoU gTwoCycle i (pfState Nat.one_pos Nat.zero_lt_two gTwoCycle h) := rfl

/-- **Claim** (O&R, §8.6, p. 148). In `G₂`, `v₁ = v₂ = 1`; for the constant path `(A, A)`
(`γ = 1`, `w = (2, 3)`) the maximal gain is `g* = 2` and `m* = 2` satisfies
`γ g* + m* vᵢ ≤ m* wᵢ` while `m* = 1` does not. The resulting profile `gTwoPF` has the outcome
`(A, A)` in every period; after a deviation by the other player, each player chooses `D` for
`m* = 2` periods (whatever happens) and then reverts to `A`. -/
theorem claim_8_6_f :
    (∀ i, minimaxValue gTwoU i = 1) ∧ maxGain gTwoU = 2 ∧
    (∀ i, 1 * maxGain gTwoU + 2 * minimaxValue gTwoU i ≤ 2 * gTwoU i gAA) ∧
    (∃ i, ¬ 1 * maxGain gTwoU + 1 * minimaxValue gTwoU i ≤ 1 * gTwoU i gAA) ∧
    outcome gTwoPF = (fun _ => gAA) ∧
    (gTwoPF 0 [gAD] = 1 ∧ (∀ a, gTwoPF 0 [gAD, a] = 1) ∧ ∀ a b, gTwoPF 0 [gAD, a, b] = 0) ∧
    (gTwoPF 1 [gDA] = 1 ∧ (∀ a, gTwoPF 1 [gDA, a] = 1) ∧ ∀ a b, gTwoPF 1 [gDA, a, b] = 0) := by
  have hv : ∀ i, minimaxValue gTwoU i = 1 := fun i => (claim_8_5_i i).2.1
  have hP1 : ∀ (a : Profile (fun _ : Fin 2 => Fin 2)) (j : Fin 2),
      pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a] = Sum.inr (j, ⟨1, by norm_num⟩) →
      ∀ b, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a, b] =
        Sum.inr (j, ⟨0, by norm_num⟩) := by
    intro a j ha b
    rw [show [a, b] = [a] ++ [b] from rfl, pfState_append_singleton, ha]
    simp [pfTrans]
  have hP0 : ∀ (a b : Profile (fun _ : Fin 2 => Fin 2)) (j : Fin 2),
      pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a, b] = Sum.inr (j, ⟨0, by norm_num⟩) →
      ∀ e, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a, b, e] =
        pfStart Nat.one_pos 2 := by
    intro a b j hab e
    rw [show [a, b, e] = [a, b] ++ [e] from rfl, pfState_append_singleton, hab]
    simp [pfTrans]
  refine ⟨hv, maxGain_gTwoU, fun i => ?_, ⟨0, ?_⟩, ?_, ⟨?_, fun a => ?_, fun a b => ?_⟩,
    ⟨?_, fun a => ?_, fun a b => ?_⟩⟩
  · rw [hv, maxGain_gTwoU]
    fin_cases i <;> norm_num [gTwoU]
  · rw [hv, maxGain_gTwoU]
    norm_num [gTwoU]
  · funext t
    exact pathFrom_pfProfile_of_start gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle rfl t
  · rw [gTwoPF_apply, pfState_gAD]
    simpa [pfOut] using punish_gTwoU_one
  · rw [gTwoPF_apply, hP1 _ _ pfState_gAD]
    simpa [pfOut] using punish_gTwoU_one
  · rw [gTwoPF_apply, hP0 _ _ _ (hP1 _ _ pfState_gAD a)]
    rfl
  · rw [gTwoPF_apply, pfState_gDA]
    simpa [pfOut] using punish_gTwoU_zero
  · rw [gTwoPF_apply, hP1 _ _ pfState_gDA]
    simpa [pfOut] using punish_gTwoU_zero
  · rw [gTwoPF_apply, hP0 _ _ _ (hP1 _ _ pfState_gDA a)]
    rfl

/-- **Claim** (O&R, pp. 148-149), the payoff streams. The sequence `(1, 1, 2, 2, …)` is preferred
to `(0, 0, 2, 2, …)` under the overtaking criterion and under the discounting criterion for every
`δ ∈ (0, 1)`, while the two are indifferent under the limit of means. -/
theorem claim_8_6_g_streams :
    overtakes (fun t => if t < 2 then 1 else 2) (fun t => if t < 2 then 0 else 2) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      discPrefers δ (fun t => if t < 2 then 1 else 2) (fun t => if t < 2 then 0 else 2)) ∧
    ¬ lomPrefers (fun t => if t < 2 then 1 else 2) (fun t => if t < 2 then 0 else 2) ∧
    ¬ lomPrefers (fun t => if t < 2 then 0 else 2) (fun t => if t < 2 then 1 else 2) := by
  have hge : ∀ t : ℕ, (if t < 2 then (0 : ℝ) else 2) ≤ if t < 2 then 1 else 2 := by
    intro t
    split_ifs <;> norm_num
  have hlt : (if (0 : ℕ) < 2 then (0 : ℝ) else 2) < if (0 : ℕ) < 2 then 1 else 2 := by norm_num
  have hb : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → BoundedStream fun t : ℕ => if t < 2 then c else 2 :=
    fun c h0 h2 => ⟨2, fun t => by
      simp only
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith⟩
  have hl := claim_8_3_l_lom (v := fun t : ℕ => if t < 2 then (1 : ℝ) else 2)
    (v' := fun t : ℕ => if t < 2 then (0 : ℝ) else 2) (N := 2) fun t ht => by
      simp [show ¬ t < 2 by omega]
  exact ⟨claim_8_3_p hge 0 hlt, fun δ h0 h1 => claim_8_3_l_disc_of_le (hb 1 (by norm_num)
    (by norm_num)) (hb 0 le_rfl (by norm_num)) h0 h1 hge 0 hlt, hl.1, hl.2.1⟩

/-- **Claim** (O&R, pp. 148-149). The profile `gTwoPF` of Proposition 146.2 in `G₂` is a subgame
perfect equilibrium under the limit of means, but not under the overtaking criterion and not
under the discounting criterion for any `δ ∈ (0, 1)`: after `(A, D)` (player 2 deviated),
player 1's punishment gives him the stream `(0, 0, 2, 2, …)`, while choosing `A` throughout
gives him at least `1` in the two punishment periods and the same afterwards. -/
theorem claim_8_6_g :
    IsSPE lomPrefers gTwoU gTwoPF ∧ ¬ IsSPE overtakes gTwoU gTwoPF ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ¬ IsSPE (discPrefers δ) gTwoU gTwoPF := by
  obtain ⟨hge, hlt⟩ := gTwoPF_streams
  obtain ⟨M, hM⟩ := def_8_3_a_finite gTwoU
  refine ⟨gTwoPF_isSPE, fun hs => hs [gAD] 0 (fun _ => 0) (claim_8_3_p hge 0 hlt),
    fun δ h0 h1 hs => hs [gAD] 0 (fun _ => 0) ?_⟩
  exact claim_8_3_l_disc_of_le (boundedStream_stream hM _ _ _) (boundedStream_stream hM _ _ _)
    h0 h1 hge 0 hlt

/-! ## Claim 8.2 (b): the infinitely repeated Prisoner's Dilemma -/

/-- **Claim** (O&R, §8.2, pp. 134-135: "in the infinitely repeated game the set of subgame
perfect equilibrium payoff profiles is huge"), limit of means kernel. In the infinitely repeated
Prisoner's Dilemma every feasible payoff profile `w` with `w₁, w₂ > 1` (the minmax payoffs) is a
subgame perfect equilibrium payoff profile of the limit of means repeated game; in particular
`(3, 3)` is. (The discounting kernel, the grim profile for `δ ≥ 1/3`, is `claim_8_1_b`.) -/
theorem claim_8_2_b :
    (∀ w : Fin 2 → ℝ, IsFeasible pdU w → (∀ i, 1 < w i) →
      ∃ s, IsSPE lomPrefers pdU s ∧ HasLoMValue pdU s w) ∧
    ∃ s, IsSPE lomPrefers pdU s ∧ HasLoMValue pdU s fun _ => 3 := by
  have key : ∀ w : Fin 2 → ℝ, IsFeasible pdU w → (∀ i, 1 < w i) →
      ∃ s, IsSPE lomPrefers pdU s ∧ HasLoMValue pdU s w :=
    fun w hf h1 => proposition_146_2 pdU hf fun i => by rw [(claim_8_5_i i).1.1]; exact h1 i
  refine ⟨key, key _ (def_8_3_v pdU ⟨prof2 0 0, ?_⟩) fun i => by norm_num⟩
  funext i
  fin_cases i <;> norm_num [payoffVec, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
    prisonersDilemmaU₂]

/-! ## Exercise 148.1: a long-lived player against short-lived players -/

variable {B : Fin 2 → Type*}

/-- **Exercise 148.1** (O&R, p. 148), the game. The strategic game `G = ⟨{1, 2}, (Bᵢ), (uᵢ)⟩` is
played in every period between the long-lived player 1 and a short-lived player `2_t` who lives
only in period `t` and observes all previous actions. A strategy profile is an `RProfile B`:
`s 0` is player 1's strategy and `s 1 h` is the action of the short-lived player of the period
after `h`. Player 1 compares payoff streams by the limit of means; player `2_t` cares only about
his payoff in period `t`. A subgame perfect equilibrium: after every history `h`, player 1 has no
profitable deviation, and no short-lived player `2_t` who has yet to move (Lean period
`t ≥ |h|`) gains by changing his strategy (his action after histories of length `t`). -/
def IsLongShortSPE (u : Fin 2 → Profile B → ℝ) (s : RProfile B) : Prop :=
  (∀ (h : RHist B) (τ : RStrategy B 0),
      ¬ lomPrefers (stream u (Function.update s 0 τ) h 0) (stream u s h 0)) ∧
    ∀ (h : RHist B) (t : ℕ) (σ : RStrategy B 1), h.length ≤ t →
      u 1 (pathFrom (Function.update s 1 fun g => if g.length = t then σ g else s 1 g) h
        (t - h.length)) ≤ u 1 (pathFrom s h (t - h.length))

/-- The condition on the short-lived players reduces to: after every history, the short-lived
player of that period best-responds to player 1's action. -/
theorem isLongShortSPE_iff (u : Fin 2 → Profile B → ℝ) (s : RProfile B) :
    IsLongShortSPE u s ↔
      (∀ (h : RHist B) (τ : RStrategy B 0),
        ¬ lomPrefers (stream u (Function.update s 0 τ) h 0) (stream u s h 0)) ∧
      ∀ (h : RHist B) (b : B 1), u 1 (Function.update (play s h) 1 b) ≤ u 1 (play s h) := by
  refine and_congr_right fun _ => ⟨fun hs h b => ?_, fun hs h t σ ht => ?_⟩
  · have := hs h h.length (fun _ => b) le_rfl
    rw [Nat.sub_self] at this
    have e1 : pathFrom (Function.update s 1 fun g => if g.length = h.length then b else s 1 g) h 0
        = Function.update (play s h) 1 b := by
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp [pathFrom, play, histFrom]
      · simp [pathFrom, play, histFrom]
    rw [e1] at this
    exact this
  · set s' := Function.update s 1 fun g => if g.length = t then σ g else s 1 g
    have hplay : ∀ g : RHist B, g.length ≠ t → play s' g = play s g := by
      intro g hg
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp [s', play]
      · simp [s', play, hg]
    have hhist : ∀ n, n ≤ t - h.length → histFrom s' h n = histFrom s h n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        rw [histFrom_succ', histFrom_succ', ih (by omega)]
        congr 2
        unfold pathFrom
        rw [ih (by omega), hplay]
        rw [length_histFrom]
        omega
    have hlen : (histFrom s h (t - h.length)).length = t := by
      rw [length_histFrom]
      omega
    unfold pathFrom
    rw [hhist _ le_rfl]
    have hupd : play s' (histFrom s h (t - h.length)) =
        Function.update (play s (histFrom s h (t - h.length))) 1
          (σ (histFrom s h (t - h.length))) := by
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp [s', play]
      · simp [s', play, hlen]
    rw [hupd]
    exact hs _ _

/-- The indicator that player 1 plays `C` (action `0`) in period `t` after `h` under `s`. -/
noncomputable def coopInd (s : RProfile (fun _ : Fin 2 => Fin 2))
    (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ) : ℝ :=
  if pathFrom s h t 0 = 0 then 1 else 0

/-- When the short-lived players always play `D`, player 1's Prisoner's Dilemma payoff is `0`
when he plays `C` and `1` when he plays `D`. -/
theorem stream_pdU_of_shortD {s : RProfile (fun _ : Fin 2 => Fin 2)} (hD : ∀ g, s 1 g = 1)
    (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ) : stream pdU s h 0 t = 1 - coopInd s h t := by
  have h1 : pathFrom s h t 1 = 1 := hD _
  change pdU 0 (pathFrom s h t) = 1 - coopInd s h t
  unfold coopInd
  rw [eq_prof2 (pathFrom s h t), h1]
  simp only [prof2_zero]
  generalize pathFrom s h t 0 = a
  fin_cases a <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁]

/-- **Exercise 148.1 (a)** (O&R, p. 148). With `G` the Prisoner's Dilemma, a profile is a
subgame perfect equilibrium of the game with the long-lived player 1 (limit of means) and the
short-lived players `2_t` iff (i) after every history the short-lived player plays `D`, and (ii)
after every history `h`, along the continuation path player 1 plays `C` with lower asymptotic
density `0`: for every `ε > 0` the fraction of periods up to `T` in which he plays `C` is
infinitely often at most `ε`. (The limit of means does not penalise `C` in a set of periods of
density zero.) -/
theorem exercise_148_1_a (s : RProfile (fun _ : Fin 2 => Fin 2)) :
    IsLongShortSPE pdU s ↔ (∀ h, s 1 h = 1) ∧
      ∀ h, ∀ ε > 0, ∃ᶠ T in Filter.atTop,
        (∑ t ∈ Finset.range T, coopInd s h t) / (T : ℝ) ≤ ε := by
  rw [isLongShortSPE_iff]
  have hdom := (claim_8_5_j).1 1
  have hBR : (∀ (h : RHist (fun _ : Fin 2 => Fin 2)) (b : Fin 2),
      pdU 1 (Function.update (play s h) 1 b) ≤ pdU 1 (play s h)) ↔ ∀ h, s 1 h = 1 := by
    constructor
    · intro hs h
      by_contra hne
      have h0 : s 1 h = 0 := by
        have : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
        exact this _ hne
      have hfix : Function.update (play s h) 1 0 = play s h := by
        rw [Function.update_eq_self_iff]
        exact h0.symm
      have := hdom (play s h)
      rw [hfix] at this
      linarith [hs h 1]
    · intro hD h b
      have hfix : play s h = Function.update (play s h) 1 1 := by
        rw [eq_comm, Function.update_eq_self_iff]
        exact (hD h).symm
      rw [hfix, Function.update_idem]
      fin_cases b
      · exact (hdom _).le
      · exact le_rfl
  rw [hBR, and_comm]
  refine and_congr_right fun hD => ?_
  have hD' : ∀ τ g, Function.update s 0 τ 1 g = 1 := fun τ g => by
    rw [Function.update_of_ne (by decide)]
    exact hD g
  constructor
  · intro hs h ε hε
    by_contra hfreq
    rw [Filter.not_frequently] at hfreq
    refine hs h (fun _ => 1) ⟨ε, hε, ?_⟩
    filter_upwards [hfreq] with T hT
    have hdiff : ∀ t, stream pdU (Function.update s 0 fun _ => 1) h 0 t - stream pdU s h 0 t =
        coopInd s h t := by
      intro t
      rw [stream_pdU_of_shortD (hD' _) h t, stream_pdU_of_shortD hD h t]
      simp [coopInd, pathFrom, play]
    simp only [hdiff]
    exact lt_of_not_ge hT
  · rintro hdens h τ ⟨ε, hε, hev⟩
    obtain ⟨T, h1, h2⟩ := (hev.and_frequently (hdens h ε hε)).exists
    have hle : ∑ t ∈ Finset.range T,
        (stream pdU (Function.update s 0 τ) h 0 t - stream pdU s h 0 t) ≤
        ∑ t ∈ Finset.range T, coopInd s h t := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [stream_pdU_of_shortD (hD' τ) h t, stream_pdU_of_shortD hD h t]
      have : 0 ≤ coopInd (Function.update s 0 τ) h t := by unfold coopInd; split_ifs <;> norm_num
      linarith
    have := div_le_div_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) T)
    linarith

/-- **Exercise 148.1 (a)** (O&R, p. 148), consequences. In every subgame perfect equilibrium of
the game with the Prisoner's Dilemma, player 1's limit of means payoff after any history is `1`
whenever it exists; the profile in which everybody always plays `D` is a subgame perfect
equilibrium, and so is the profile in which player 1 plays `C` in the first period only (so that
the equilibria do not all have player 1 play `D` after every history). -/
theorem exercise_148_1_a_payoff :
    (∀ s : RProfile (fun _ : Fin 2 => Fin 2), IsLongShortSPE pdU s →
      ∀ h x, HasLoMPayoff (stream pdU s h 0) x → x = 1) ∧
    IsLongShortSPE pdU (fun _ _ => 1) ∧
    IsLongShortSPE pdU (fun i h => if i = 0 ∧ h = [] then 0 else 1) := by
  refine ⟨fun s hs h x hx => ?_, ?_, ?_⟩
  · obtain ⟨hD, hdens⟩ := (exercise_148_1_a s).1 hs
    have hstr := stream_pdU_of_shortD hD h
    have hle : x ≤ 1 := by
      refine le_of_tendsto' hx fun T => ?_
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [div_le_one (by exact_mod_cast hT)]
        refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans
          (le_of_eq (by simp))
        rw [hstr t]
        have : 0 ≤ coopInd s h t := by unfold coopInd; split_ifs <;> norm_num
        linarith
    by_contra hne
    have hlt : x < 1 := lt_of_le_of_ne hle hne
    have hev := (tendsto_order.1 hx).2 ((1 + x) / 2) (by linarith)
    obtain ⟨T, h1, h2, hT⟩ := (hev.and_frequently ((hdens h ((1 - x) / 2)
      (by linarith)).and_eventually (Filter.eventually_ge_atTop 1))).exists
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hsum : ∑ t ∈ Finset.range T, stream pdU s h 0 t =
        T - ∑ t ∈ Finset.range T, coopInd s h t := by
      simp [hstr, Finset.sum_sub_distrib]
    rw [hsum, sub_div, div_self hTR.ne'] at h1
    linarith
  · rw [exercise_148_1_a]
    refine ⟨fun _ => rfl, fun h ε hε => Filter.Eventually.frequently ?_⟩
    filter_upwards with T
    have : ∀ t, coopInd (fun _ _ => 1) h t = 0 := fun t => by simp [coopInd, pathFrom, play]
    simp only [this, Finset.sum_const_zero, zero_div]
    exact hε.le
  · rw [exercise_148_1_a]
    refine ⟨fun _ => rfl, fun h ε hε => Filter.Eventually.frequently ?_⟩
    have hzero : ∀ t, 1 ≤ t →
        coopInd (fun i h => if i = 0 ∧ h = [] then 0 else 1) h t = 0 := by
      intro t ht
      have hne : histFrom (fun i (h : RHist (fun _ : Fin 2 => Fin 2)) =>
          if i = 0 ∧ h = [] then (0 : Fin 2) else 1) h t ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [length_histFrom] at this
        simp at this
        omega
      simp [coopInd, pathFrom, play, hne]
    have hsum : ∀ T, ∑ t ∈ Finset.range T,
        coopInd (fun i h => if i = 0 ∧ h = [] then 0 else 1) h t ≤ 1 := by
      intro T
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [← Nat.sub_add_cancel hT, Finset.sum_range_succ']
        rw [Finset.sum_eq_zero fun t _ => hzero (t + 1) (by omega), zero_add]
        unfold coopInd
        split_ifs <;> norm_num
    filter_upwards [(tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).2 ε hε,
      Filter.eventually_ge_atTop 1] with T h1 hT
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    exact (div_le_div_of_nonneg_right (hsum T) hTR.le).trans h1.le

/-- The modified Prisoner's Dilemma of Exercise 148.1 (b): `(C, C) ↦ (3, 3)`, `(C, D) ↦ (0, 0)`,
`(D, C) ↦ (4, 0)`, `(D, D) ↦ (1, 1)` (player 2's payoff at `(C, D)` is `0` instead of `4`). -/
def pdModU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  (payoffTable ![![3, 0], ![4, 1]] ![![3, 0], ![0, 1]]).payoff

/-- Player 1's target action in (Lean) period `n`: `C` if `n mod q < p`, otherwise `D` (a cycle
of length `q` with `p` periods of `C`). -/
def lsTarget (p q n : ℕ) : Fin 2 := if n % q < p then 0 else 1

/-- Player 1 has deviated from his target actions in the history `h`. -/
def LSDev (p q : ℕ) (h : RHist (fun _ : Fin 2 => Fin 2)) : Prop :=
  ∃ k, ∃ hk : k < h.length, h[k] 0 ≠ lsTarget p q k

open Classical in
/-- The profile of Exercise 148.1 (b): player 1 follows his target actions until he first
deviates from them, and plays `D` forever after; each short-lived player plays the action
prescribed for player 1 (his strict best response in the modified game). -/
noncomputable def lsProfile (p q : ℕ) : RProfile (fun _ : Fin 2 => Fin 2) :=
  fun _ h => if LSDev p q h then 1 else lsTarget p q h.length

theorem lsDev_append_singleton (p q : ℕ) (h : RHist (fun _ : Fin 2 => Fin 2))
    (a : Profile (fun _ : Fin 2 => Fin 2)) :
    LSDev p q (h ++ [a]) ↔ LSDev p q h ∨ a 0 ≠ lsTarget p q h.length := by
  constructor
  · rintro ⟨k, hk, hne⟩
    rw [List.getElem_append] at hne
    split_ifs at hne with hkh
    · exact Or.inl ⟨k, hkh, hne⟩
    · right
      simp only [List.length_append, List.length_singleton] at hk
      obtain rfl : k = h.length := by omega
      simpa using hne
  · rintro (⟨k, hk, hne⟩ | hne)
    · refine ⟨k, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hk]
    · exact ⟨h.length, by simp, by simpa using hne⟩

/-- Along any path, once player 1 has deviated he stays a deviant. -/
theorem lsDev_histFrom_mono (p q : ℕ) (r : RProfile (fun _ : Fin 2 => Fin 2))
    (h : RHist (fun _ : Fin 2 => Fin 2)) {t : ℕ} (ht : LSDev p q (histFrom r h t)) (n : ℕ) :
    LSDev p q (histFrom r h (t + n)) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [← add_assoc, histFrom_succ', lsDev_append_singleton]
    exact Or.inl ih

/-- The payoff of player 1 on the target path in (Lean) period `n`. -/
def lsPay (p q n : ℕ) : ℝ := if n % q < p then 3 else 1

theorem pdModU_target (p q n : ℕ) :
    pdModU 0 (prof2 (lsTarget p q n) (lsTarget p q n)) = lsPay p q n := by
  unfold lsTarget lsPay
  split_ifs <;> norm_num [pdModU]

/-- On a path along which player 1 has not deviated, the outcome is the target outcome. -/
theorem ls_path_of_nodev {p q : ℕ} {r : RProfile (fun _ : Fin 2 => Fin 2)}
    (hr : r 1 = lsProfile p q 1) (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ)
    (hn : ¬ LSDev p q (histFrom r h (t + 1))) :
    pathFrom r h t = prof2 (lsTarget p q (h.length + t)) (lsTarget p q (h.length + t)) := by
  rw [histFrom_succ', lsDev_append_singleton, not_or, not_not] at hn
  obtain ⟨hn1, hn2⟩ := hn
  rw [length_histFrom] at hn2
  rw [eq_prof2 (pathFrom r h t), hn2]
  congr 1
  change r 1 (histFrom r h t) = _
  rw [hr]
  simp [lsProfile, hn1, length_histFrom]

/-- Without deviations, `lsProfile` follows the target path. -/
theorem ls_nodev_self {p q : ℕ} {h : RHist (fun _ : Fin 2 => Fin 2)} (hh : ¬ LSDev p q h)
    (t : ℕ) : ¬ LSDev p q (histFrom (lsProfile p q) h t) := by
  induction t with
  | zero => exact hh
  | succ t ih =>
    rw [histFrom_succ', lsDev_append_singleton, not_or, not_not]
    refine ⟨ih, ?_⟩
    change lsProfile p q 0 (histFrom (lsProfile p q) h t) = _
    simp [lsProfile, ih]

/-- The limit of means payoff of player 1 under `lsProfile`: `(2p + q)/q` after a history without
deviation (the average over the cycle) and `1` after a deviation. -/
theorem ls_stream_lom {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) (h : RHist (fun _ : Fin 2 => Fin 2)) :
    (LSDev p q h → HasLoMPayoff (stream pdModU (lsProfile p q) h 0) 1) ∧
      (¬ LSDev p q h → HasLoMPayoff (stream pdModU (lsProfile p q) h 0)
        (((2 * p + q : ℕ) : ℝ) / q)) := by
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have hc : stream pdModU (lsProfile p q) h 0 = fun _ => 1 := by
      funext t
      have hd := lsDev_histFrom_mono p q (lsProfile p q) h (t := 0) hh t
      rw [zero_add] at hd
      change pdModU 0 (pathFrom (lsProfile p q) h t) = 1
      have : pathFrom (lsProfile p q) h t = prof2 1 1 := by
        rw [eq_prof2 (pathFrom (lsProfile p q) h t)]
        simp [pathFrom, play, lsProfile, hd]
      rw [this]
      norm_num [pdModU]
    rw [hc]
    exact hasLoMPayoff_const 1
  · have hs : stream pdModU (lsProfile p q) h 0 = fun t => lsPay p q (h.length + t) := by
      funext t
      change pdModU 0 (pathFrom (lsProfile p q) h t) = _
      rw [ls_path_of_nodev rfl h t (ls_nodev_self hh (t + 1)), pdModU_target]
    have hper : ∀ n, lsPay p q (n + q) = lsPay p q n := fun n => by simp [lsPay]
    have hper' : ∀ t, lsPay p q (h.length + (t + q)) = lsPay p q (h.length + t) :=
      fun t => by rw [← add_assoc, hper]
    have hB : ∀ t, |lsPay p q (h.length + t)| ≤ 3 := fun t => by
      unfold lsPay
      split_ifs <;> norm_num
    have hlom := hasLoMPayoff_periodic hq hper' hB
    have hsum : ∑ t ∈ Finset.range q, lsPay p q (h.length + t) = ((2 * p + q : ℕ) : ℝ) := by
      rw [sum_range_periodic_window hper, ← Finset.sum_range_add_sum_Ico _ hpq]
      have h1 : ∑ t ∈ Finset.range p, lsPay p q t = 3 * p := by
        rw [Finset.sum_congr rfl (g := fun _ => (3 : ℝ)) fun t ht => by
          simp [lsPay, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.1 ht) hpq),
            Finset.mem_range.1 ht]]
        simp [mul_comm]
      have h2 : ∑ t ∈ Finset.Ico p q, lsPay p q t = (q - p : ℕ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun t ht => by
          have := Finset.mem_Ico.1 ht
          simp [lsPay, Nat.mod_eq_of_lt this.2, show ¬ t < p by omega]]
        simp
      rw [h1, h2]
      push_cast [hpq]
      ring
    rw [hs]
    rwa [hsum] at hlom

/-- `lsProfile` is a subgame perfect equilibrium of the game with the long-lived player 1 and
short-lived players, with `G` the modified Prisoner's Dilemma. -/
theorem lsProfile_isLongShortSPE {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    IsLongShortSPE pdModU (lsProfile p q) := by
  rw [isLongShortSPE_iff]
  refine ⟨fun h τ => ?_, fun h b => ?_⟩
  · set r := Function.update (lsProfile p q) 0 τ
    have hr : r 1 = lsProfile p q 1 := by simp [r]
    obtain ⟨y, hy, hval⟩ : ∃ y : ℝ, 1 ≤ y ∧ HasLoMPayoff (stream pdModU (lsProfile p q) h 0) y := by
      by_cases hh : LSDev p q h
      · exact ⟨1, le_rfl, (ls_stream_lom hq hpq h).1 hh⟩
      · refine ⟨_, ?_, (ls_stream_lom hq hpq h).2 hh⟩
        rw [le_div_iff₀ (by exact_mod_cast hq)]
        push_cast
        linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    by_cases hdev : ∃ t₀, LSDev p q (histFrom r h t₀)
    · obtain ⟨t₀, ht₀⟩ := hdev
      refine not_lomPrefers_of_eventually_le (N := t₀) (v := 1) (fun t ht => ?_) hval hy
      have hd := lsDev_histFrom_mono p q r h ht₀ (t - t₀)
      rw [Nat.add_sub_cancel' ht] at hd
      change pdModU 0 (pathFrom r h t) ≤ 1
      have h1 : pathFrom r h t 1 = 1 := by
        change r 1 (histFrom r h t) = 1
        rw [hr]
        simp [lsProfile, hd]
      rw [eq_prof2 (pathFrom r h t), h1]
      generalize pathFrom r h t 0 = a
      fin_cases a <;> norm_num [pdModU]
    · simp only [not_exists] at hdev
      have hh : ¬ LSDev p q h := hdev 0
      have heq : stream pdModU r h 0 = stream pdModU (lsProfile p q) h 0 := by
        funext t
        change pdModU 0 (pathFrom r h t) = pdModU 0 (pathFrom (lsProfile p q) h t)
        rw [ls_path_of_nodev hr h t (hdev (t + 1)),
          ls_path_of_nodev rfl h t (ls_nodev_self hh (t + 1))]
      rw [heq]
      exact lomPrefers_irrefl _
  · have hplay : play (lsProfile p q) h = prof2 (lsProfile p q 0 h) (lsProfile p q 0 h) := by
      rw [eq_prof2 (play (lsProfile p q) h)]
      rfl
    rw [hplay]
    change Fin 2 at b
    generalize lsProfile p q 0 h = a
    fin_cases a <;> fin_cases b <;> norm_num [pdModU]

/-- **Exercise 148.1 (b)** (O&R, p. 148). When `G` is the Prisoner's Dilemma modified so that
player 2's payoff at `(C, D)` is `0`, for every rational `x ∈ [1, 3]` there is a subgame perfect
equilibrium of the game with the long-lived player 1 and short-lived players in which player 1's
average (limit of means) payoff is `x`: player 1 plays `C` in a fraction `(x − 1)/2` of the
periods of a cycle, `D` otherwise, and `D` forever after a deviation; each short-lived player
matches player 1's prescribed action. -/
theorem exercise_148_1_b (x : ℚ) (h1 : 1 ≤ x) (h3 : x ≤ 3) :
    ∃ s : RProfile (fun _ : Fin 2 => Fin 2), IsLongShortSPE pdModU s ∧
      HasLoMPayoff (stream pdModU s [] 0) x := by
  set f : ℚ := (x - 1) / 2
  have hf0 : 0 ≤ f := by simp only [f]; linarith
  have hf1 : f ≤ 1 := by simp only [f]; linarith
  set p := f.num.toNat
  set q := f.den
  have hq : 0 < q := f.den_pos
  have hp : (p : ℤ) = f.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hf0)
  have hfpq : (f : ℝ) = (p : ℝ) / q := by
    rw [Rat.cast_def, ← hp]
    rfl
  have hpq : p ≤ q := by
    have : (p : ℝ) / q ≤ 1 := by rw [← hfpq]; exact_mod_cast hf1
    rw [div_le_one (by exact_mod_cast hq)] at this
    exact_mod_cast this
  refine ⟨lsProfile p q, lsProfile_isLongShortSPE hq hpq, ?_⟩
  have hnd : ¬ LSDev p q [] := fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  have := (ls_stream_lom hq hpq []).2 hnd
  convert this using 1
  have hx : (x : ℝ) = 1 + 2 * (f : ℝ) := by
    simp only [f]
    push_cast
    ring
  rw [hx, hfpq]
  field_simp
  push_cast
  ring

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Punishing the punisher: a perfect folk theorem for the overtaking criterion

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.7 "Punishing the Punisher: A
Perfect Folk Theorem for the Overtaking Criterion" (pp. 149-150). Book period `t = 1, 2, …` is
Lean index `t = 0, 1, …`.

## The machine (pp. 149-150)
* States `OTState ι = Option (ι × ℕ)`: `none` is `Norm`, `some (j, n)` is `P(j, n + 1)` (player
  `j` is to be punished for `n + 1` more periods); exactly the book's state set.
* Output `otOut` (`a*ᵢ` in `Norm`; in `P(j, t)` the profile `punProf u j` = `(p₋ⱼ, bⱼ(p₋ⱼ))`,
  book form `otOut_some`); transitions `otTrans` (common to all players), with the book's clauses
  `otTrans_norm_dev`, `otTrans_norm_stay`, `otTrans_punish_conform`, `otTrans_punish_two`,
  `otTrans_punish_one`, `otTrans_punish_update` (the corrected reading: deviations from `p₋ⱼ`
  are counted among the punishers `ℓ ≠ j` only); `otMachine`, `otProfile`, `otState`.
* `claim_8_7_b`: the numbers are well defined: the least `tⱼ` with `M + tⱼvⱼ < (tⱼ + 1)uⱼ(a*)`
  exists and is `≥ 1`, and a number `T(j, t) ≥ 1` with the property required on p. 150 exists
  (uniformly in the deviating punisher `j*`).

## Proof of Proposition 149.1 (left to the reader in the book)
There is no one-deviation principle for the overtaking criterion, so arbitrary deviations (in
finitely or infinitely many periods) are handled by a potential. For player `i`, `otPot` assigns
to each state the total shortfall, relative to `uᵢ(a*)` in every period, of `i`'s payoffs on the
path the machines prescribe from that state (`0` in `Norm`, `t (uᵢ(a*) − uᵢ(p₋ⱼ, bⱼ))` in
`P(j, t)`). Along the prescribed path the payoff equals `uᵢ(a*)` minus the decrease of the
potential (`ot_step_eq`); along any path on which only `i` deviates it is at most that
(`ot_step_le`): this is exactly where `tⱼ`, `T(j, t)` and `p₋ᵢ` enter. Hence the partial sums of
`i`'s gains are at most the difference of the potentials (`ot_sum_le`), which is `0` whenever both
paths are in `Norm`. The prescribed path is in `Norm` after the current punishment
(`ot_conform_norm`), and the deviation path returns to `Norm` after every punishment
(`ot_reach_norm`: a punishment of `i` cannot be prolonged by `i`, a punishment of `j ≠ i` either
runs out or becomes a punishment of `i`). So the partial sums are `≤ 0` infinitely often
(`claim_8_7_c`), and the deviation does not overtake (`otProfile_isSPE`).

* `proposition_149_1_machine` (the machine profile with any `tⱼ`, `T(j, t)` as on p. 150 is an
  SPE generating `a*` in every period), `proposition_149_1`.
* Claim 8.7 (a) (only constant paths, "for simplicity") is verbal; `claim_8_7_c` proves the
  precise content of the verbal claim 8.7 (c): after any history, any unilateral deviation's
  cumulative gain is `≤ 0` at infinitely many periods, namely whenever both paths are in `Norm`.

Departures (corrections file): the transitions from `P(j, t)` count deviations among the
punishers `ℓ ≠ j` only; `T(j, t)` is chosen uniformly in the deviating punisher `j*` and the
property of p. 150 is written out as an explicit inequality; `M` may be any upper bound on the
payoffs (the book's `M = maxᵢ,ₐ uᵢ(a)` is one).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Lone deviants -/

theorem aloneDeviant_spec {j : ι} {b a : Profile A} (h : aloneDeviant b a = some j) :
    a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k := by
  unfold aloneDeviant at h
  split_ifs at h with hex
  rw [← Option.some_injective _ h]
  exact Classical.choose_spec hex

/-- If two players deviated from `b` in `a`, nobody deviated alone. -/
theorem aloneDeviant_eq_none_of_two {k l : ι} {b a : Profile A} (hkl : k ≠ l) (hk : a k ≠ b k)
    (hl : a l ≠ b l) : aloneDeviant b a = none := by
  cases hd : aloneDeviant b a with
  | none => rfl
  | some j =>
    obtain ⟨-, h⟩ := aloneDeviant_spec hd
    by_cases hkj : k = j
    · subst hkj
      exact absurd (h l (Ne.symm hkl)) hl
    · exact absurd (h k hkj) hk

theorem aloneDeviant_eq_none_of_not {b a : Profile A}
    (h : ¬ ∃ j, a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k) : aloneDeviant b a = (none : Option ι) := by
  unfold aloneDeviant
  simp [h]

/-! ## The machine of Proposition 149.1 -/

/-- The states of the machine of Proposition 149.1: `none` is `Norm` and `some (j, n)` is
`P(j, n + 1)` (player `j` deserves to be punished for `n + 1` more periods). -/
abbrev OTState (ι : Type*) := Option (ι × ℕ)

/-- The profile played in `P(j, t)`: the punishment `p₋ⱼ` by the players `i ≠ j`, and `j`'s best
response `bⱼ(p₋ⱼ)`. -/
noncomputable def punProf [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) : Profile A :=
  Function.update (punish u j) j (bestResp u j (punish u j))

/-- In `P(j, t)` the punished player `j` gets exactly his minmax payoff `vⱼ`. -/
theorem u_punProf_self [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) : u j (punProf u j) = minimaxValue u j := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  unfold punProf
  rw [u_update_bestResp u j (punish u j),
    bestReplyValue_eq_of_isMinmaxProfile hM (isMinmaxProfile_punish u j)]

/-- The transition function of Proposition 149.1 (common to all players; `tN j` is the book's
`tⱼ`, `T j t` its `T(j, t)`). From `Norm`, if `j` alone deviated from `a*` move to `P(j, tⱼ)`,
otherwise stay. From `P(j, t)`: if exactly one punisher `k ≠ j` failed to play `(p₋ⱼ)ₖ` move to
`P(k, T(j, t))`; otherwise (all punishers punish, or at least two do not) move to `P(j, t − 1)`,
or to `Norm` if `t = 1`. The punished player's own action is irrelevant: it is copied into the
reference profile. -/
noncomputable def otTrans [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) :
    OTState ι → Profile A → OTState ι
  | none, b => (aloneDeviant a b).elim none fun j => some (j, tN j - 1)
  | some (j, n), b =>
    (aloneDeviant (Function.update (punish u j) j (b j)) b).elim
      (if n = 0 then none else some (j, n - 1)) fun k => some (k, T j (n + 1) - 1)

/-- The output function of player `i` in Proposition 149.1: `a*ᵢ` in `Norm`, and in `P(j, t)`
the `i`th component of `punProf u j` (book form: `otOut_some`). -/
noncomputable def otOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (i : ι) : OTState ι → A i
  | none => a i
  | some (j, _) => punProf u j i

/-- **The machine of Proposition 149.1** (O&R, pp. 149-150) for player `i`. -/
noncomputable def otMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (i : ι) : RMachine A i (OTState ι) where
  init := none
  out := otOut u a i
  trans := otTrans u a tN T

/-- The strategy profile executed by the machines of Proposition 149.1. -/
noncomputable def otProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) : RProfile A :=
  execProfile (otMachine u a tN T)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def otState [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (h : RHist A) : OTState ι :=
  h.foldl (otTrans u a tN T) none

/-- The output in `P(j, t)` as printed: `(p₋ⱼ)ᵢ` if `i ≠ j` and `bᵢ(p₋ᵢ)` if `i = j`. -/
theorem otOut_some [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (i j : ι) (n : ℕ) :
    otOut u a i (some (j, n)) = if i = j then bestResp u i (punish u i) else punish u j i := by
  by_cases hij : i = j
  · subst hij
    simp [otOut, punProf]
  · simp [otOut, punProf, hij]

theorem otMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι)
    (h : RHist A) : (otMachine u a tN T i).state h = otState u a tN T h := rfl

theorem otProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι)
    (h : RHist A) : otProfile u a tN T i h = otOut u a i (otState u a tN T h) := rfl

/-- Each machine executes its component of the profile. -/
theorem otMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι) :
    (otMachine u a tN T i).Executes (otProfile u a tN T i) := fun _ => rfl

theorem otState_append_singleton [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (h : RHist A) (b : Profile A) :
    otState u a tN T (h ++ [b]) = otTrans u a tN T (otState u a tN T h) b := by
  simp [otState, List.foldl_append]

/-! ## The transitions as printed (with the corrected reading) -/

/-- From `Norm`: if `j` is the only deviant from `a*`, move to `P(j, tⱼ)`. -/
theorem otTrans_norm_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) {b : Profile A}
    {j : ι} (hj : b j ≠ a j) (hk : ∀ k, k ≠ j → b k = a k) :
    otTrans u a tN T none b = some (j, tN j - 1) := by
  simp [otTrans, aloneDeviant_eq_some hj hk]

/-- From `Norm`: unless a single player deviated from `a*`, stay in `Norm`. -/
theorem otTrans_norm_stay [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} (h : ¬ ∃ j, b j ≠ a j ∧ ∀ k, k ≠ j → b k = a k) :
    otTrans u a tN T none b = none := by
  simp [otTrans, aloneDeviant_eq_none_of_not h]

/-- From `P(j, n + 1)`: if all punishers punish (`a₋ⱼ = p₋ⱼ`), move to `P(j, n)` (`Norm` if
`n = 0`). -/
theorem otTrans_punish_conform [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} {j : ι} (n : ℕ) (hb : ∀ k, k ≠ j → b k = punish u j k) :
    otTrans u a tN T (some (j, n)) b = if n = 0 then none else some (j, n - 1) := by
  have hR : Function.update (punish u j) j (b j) = b := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · rw [Function.update_of_ne hk, hb k hk]
  simp only [otTrans, hR, aloneDeviant_self, Option.elim]

/-- From `P(j, n + 1)`: if at least two punishers `k, l ≠ j` fail to punish, move to `P(j, n)`
(`Norm` if `n = 0`). -/
theorem otTrans_punish_two [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} {j k l : ι} (n : ℕ) (hk : k ≠ j) (hl : l ≠ j)
    (hkl : k ≠ l) (hbk : b k ≠ punish u j k) (hbl : b l ≠ punish u j l) :
    otTrans u a tN T (some (j, n)) b = if n = 0 then none else some (j, n - 1) := by
  have h0 : aloneDeviant (Function.update (punish u j) j (b j)) b = none :=
    aloneDeviant_eq_none_of_two hkl (by rwa [Function.update_of_ne hk])
      (by rwa [Function.update_of_ne hl])
  simp only [otTrans, h0, Option.elim]

/-- From `P(j, t)`: if `k ≠ j` is the only punisher who does not punish, move to
`P(k, T(j, t))`. -/
theorem otTrans_punish_one [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} {j k : ι} (n : ℕ) (hk : k ≠ j)
    (hbk : b k ≠ punish u j k) (hl : ∀ l, l ≠ j → l ≠ k → b l = punish u j l) :
    otTrans u a tN T (some (j, n)) b = some (k, T j (n + 1) - 1) := by
  have h1 : aloneDeviant (Function.update (punish u j) j (b j)) b = some k := by
    refine aloneDeviant_eq_some (by rwa [Function.update_of_ne hk]) fun l hlk => ?_
    by_cases hlj : l = j
    · subst hlj
      simp
    · rw [Function.update_of_ne hlj, hl l hlj hlk]
  simp only [otTrans, h1, Option.elim]

theorem aloneDeviant_congr {b a b' a' : Profile A} (h : ∀ k, a k = b k ↔ a' k = b' k) :
    aloneDeviant b a = (aloneDeviant b' a' : Option ι) := by
  have hp : (fun j => a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k) =
      fun j => a' j ≠ b' j ∧ ∀ k, k ≠ j → a' k = b' k :=
    funext fun j => propext (by simp only [ne_eq, h])
  unfold aloneDeviant
  exact congrArg (fun P : ι → Prop => @dite _ (∃ j, P j) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) fun _ => none) hp

/-- In `P(j, t)` the transition does not depend on the punished player's own action (the
corrected reading of p. 150: deviations from `p₋ⱼ` are counted among the punishers only). -/
theorem otTrans_punish_update [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (j : ι) (n : ℕ) (b : Profile A) (c : A j) :
    otTrans u a tN T (some (j, n)) (Function.update b j c) = otTrans u a tN T (some (j, n)) b := by
  have hd : aloneDeviant (Function.update (punish u j) j (Function.update b j c j))
      (Function.update b j c) = aloneDeviant (Function.update (punish u j) j (b j)) b := by
    refine aloneDeviant_congr fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  simp only [otTrans, hd]

/-! ## Runs of the machines -/

/-- The transition when every player follows the machines: the punishment counter is
decremented (`Norm` stays `Norm`). -/
def otDec : OTState ι → OTState ι
  | none => none
  | some (j, n) => if n = 0 then none else some (j, n - 1)

/-- If every player follows the machines, the next state is `otDec` of the current one. -/
theorem otTrans_conform [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) {q : OTState ι}
    {x : Profile A} (hx : ∀ k, x k = otOut u a k q) : otTrans u a tN T q x = otDec q := by
  rcases q with _ | ⟨j, n⟩
  · have hxa : x = a := funext hx
    subst hxa
    simp [otTrans, otDec, aloneDeviant_self]
  · exact otTrans_punish_conform u a tN T n fun k hk => by
      rw [hx k]
      exact Function.update_of_ne hk _ _

/-- In a punishment `P(i, t)` of `i`, if the punishers punish, `i` cannot change the next state. -/
theorem otTrans_self_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {i : ι} {n : ℕ} {x : Profile A}
    (hx : ∀ k, k ≠ i → x k = otOut u a k (some (i, n))) :
    otTrans u a tN T (some (i, n)) x = otDec (some (i, n)) :=
  otTrans_punish_conform u a tN T n fun k hk => by
    rw [hx k hk]
    exact Function.update_of_ne hk _ _

/-- If every player other than `i` follows the machines, the next state is the decrement of the
current one or a punishment of `i`. -/
theorem otTrans_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) {i : ι}
    {q : OTState ι} {x : Profile A} (hx : ∀ k, k ≠ i → x k = otOut u a k q) :
    otTrans u a tN T q x = otDec q ∨ ∃ m, otTrans u a tN T q x = some (i, m) := by
  rcases q with _ | ⟨j, n⟩
  · cases hd : aloneDeviant a x with
    | none =>
      left
      simp [otTrans, hd, otDec]
    | some k =>
      right
      obtain ⟨hk, -⟩ := aloneDeviant_spec hd
      have hki : k = i := by
        by_contra hki
        exact hk (hx k hki)
      rw [hki] at hd
      exact ⟨tN i - 1, by simp [otTrans, hd]⟩
  · cases hd : aloneDeviant (Function.update (punish u j) j (x j)) x with
    | none =>
      left
      simp [otTrans, hd, otDec]
    | some k =>
      right
      obtain ⟨hk, -⟩ := aloneDeviant_spec hd
      have hki : k = i := by
        by_contra hki
        by_cases hkj : k = j
        · subst hkj
          simp at hk
        · apply hk
          rw [Function.update_of_ne hkj, hx k hki]
          exact Function.update_of_ne hkj _ _
      rw [hki] at hd
      exact ⟨T j (n + 1) - 1, by simp [otTrans, hd]⟩

/-- A run that decrements while it is in `P(j, ·)` reaches `Norm` after the `n + 1` periods of
`P(j, n + 1)`. -/
theorem otDec_run {σ : ℕ → OTState ι} {j : ι}
    (h : ∀ s n, σ s = some (j, n) → σ (s + 1) = otDec (σ s)) :
    ∀ n t, σ t = some (j, n) → σ (t + n + 1) = none := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [Nat.add_zero, h t 0 ht, ht]
    rfl
  | succ n ih =>
    intro t ht
    have h1 : σ (t + 1) = some (j, n) := by
      rw [h t (n + 1) ht, ht]
      simp [otDec]
    have := ih (t + 1) h1
    rwa [show t + 1 + n + 1 = t + (n + 1) + 1 by omega] at this

/-- **Back to `Norm`.** If every player other than `i` follows the machines, then from any period
the machines return to `Norm`: a punishment of `i` runs out whatever `i` does, and a punishment of
`j ≠ i` runs out or turns into a punishment of `i`. -/
theorem ot_reach_norm [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {i : ι}
    {σ : ℕ → OTState ι} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = otTrans u a tN T (σ t) (x t))
    (hx : ∀ t k, k ≠ i → x t k = otOut u a k (σ t)) (t : ℕ) : ∃ k, σ (t + k) = none := by
  have hself : ∀ n t, σ t = some (i, n) → σ (t + n + 1) = none :=
    otDec_run fun s n hs => by
      rw [hσ, hs]
      exact otTrans_self_punish u a tN T fun k hk => by rw [hx s k hk, hs]
  have hstep : ∀ t, σ (t + 1) = otDec (σ t) ∨ ∃ m, σ (t + 1) = some (i, m) := fun t => by
    rw [hσ]
    exact otTrans_dev u a tN T (hx t)
  have hB : ∀ n t j, σ t = some (j, n) → ∃ k, σ (t + k) = none := by
    intro n
    induction n with
    | zero =>
      intro t j ht
      rcases hstep t with h1 | ⟨m, h1⟩
      · refine ⟨1, ?_⟩
        rw [h1, ht]
        rfl
      · exact ⟨1 + m + 1, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hself m _ h1⟩
    | succ n ih =>
      intro t j ht
      rcases hstep t with h1 | ⟨m, h1⟩
      · rw [ht] at h1
        simp only [otDec, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
        obtain ⟨k, hk⟩ := ih (t + 1) j h1
        exact ⟨1 + k, by rw [← Nat.add_assoc]; exact hk⟩
      · exact ⟨1 + m + 1, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hself m _ h1⟩
  cases ht : σ t with
  | none => exact ⟨0, ht⟩
  | some p => exact hB p.2 t p.1 ht

/-- Along the prescribed path, the machines are in `Norm` from some period on (after the current
punishment), and stay there. -/
theorem ot_conform_norm {σ : ℕ → OTState ι} (hσ : ∀ t, σ (t + 1) = otDec (σ t)) :
    ∃ K, ∀ t, K ≤ t → σ t = none := by
  have hnone : ∀ t, σ t = none → ∀ k, σ (t + k) = none := fun t ht k => by
    induction k with
    | zero => exact ht
    | succ k ih =>
      rw [← Nat.add_assoc, hσ, ih]
      rfl
  cases h0 : σ 0 with
  | none => exact ⟨0, fun t _ => by simpa using hnone 0 h0 t⟩
  | some p =>
    have hK := otDec_run (j := p.1) (fun s _ _ => hσ s) p.2 0 h0
    refine ⟨0 + p.2 + 1, fun t ht => ?_⟩
    have := hnone _ hK (t - (0 + p.2 + 1))
    rwa [Nat.add_sub_cancel' ht] at this

theorem otState_run [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (s : RProfile A)
    (h : RHist A) (t : ℕ) :
    otState u a tN T (histFrom s h (t + 1)) =
      otTrans u a tN T (otState u a tN T (histFrom s h t)) (pathFrom s h t) := by
  rw [histFrom_succ', otState_append_singleton]

/-- **The machines generate `a*` in every period** (O&R, p. 149). -/
theorem outcome_otProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) :
    outcome (otProfile u a tN T) = fun _ => a := by
  set s := otProfile u a tN T
  have hρ : ∀ t, otState u a tN T (histFrom s [] t) = none := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [otState_run, otTrans_conform u a tN T (q := otState u a tN T (histFrom s [] t))
        (x := pathFrom s [] t) (fun k => rfl), ih]
      rfl
  funext t k
  change otOut u a k (otState u a tN T (histFrom s [] t)) = a k
  rw [hρ]
  rfl

/-! ## The potential -/

/-- Player `i`'s potential: the total shortfall, relative to `uᵢ(a*)` per period, of `i`'s
payoffs on the path prescribed from a state (`0` in `Norm`; in `P(j, n + 1)` the `n + 1`
punishment periods, each `uᵢ(a*) − uᵢ(p₋ⱼ, bⱼ(p₋ⱼ))`). -/
noncomputable def otPot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (i : ι) : OTState ι → ℝ
  | none => 0
  | some (j, n) => ((n : ℝ) + 1) * (u i a - u i (punProf u j))

/-- **Along the prescribed path**, `i`'s payoff is `uᵢ(a*)` minus the decrease of the
potential. -/
theorem ot_step_eq [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι)
    {q : OTState ι} {x : Profile A} (hx : ∀ k, x k = otOut u a k q) :
    u i x - u i a = otPot u a i (otTrans u a tN T q x) - otPot u a i q := by
  rw [otTrans_conform u a tN T hx]
  rcases q with _ | ⟨j, n⟩
  · have hxa : x = a := funext hx
    subst hxa
    simp [otDec, otPot]
  · have hxp : x = punProf u j := funext hx
    subst hxp
    simp only [otDec, otPot]
    split_ifs with hn
    · subst hn
      simp
    · have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
      dsimp only
      rw [hc]
      ring

/-- **The key inequality.** If every player other than `i` follows the machines, `i`'s payoff in
any period is at most `uᵢ(a*)` minus the decrease of the potential. A deviation from `a*` costs
`i` a punishment of `tᵢ` periods (`M + tᵢvᵢ < (tᵢ + 1)uᵢ(a*)`), a deviation from the punishment
of `j` costs him `T(j, t)` periods (the inequality of p. 150), and during his own punishment he
gets at most `vᵢ` whatever he does. -/
theorem ot_step_le [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {M : ℝ} {i : ι}
    (hM : ∀ b, u i b ≤ M) (hv : minimaxValue u i < u i a)
    (htN : M + tN i * minimaxValue u i < (tN i + 1) * u i a)
    (hT : ∀ j t, j ≠ i → 1 ≤ t →
      M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a)
    {q : OTState ι} {x : Profile A} (hx : ∀ k, k ≠ i → x k = otOut u a k q) :
    u i x - u i a ≤ otPot u a i (otTrans u a tN T q x) - otPot u a i q := by
  have hvi := u_punProf_self u i
  have hround : ∀ m : ℕ, (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := fun m => by
    have : m ≤ m - 1 + 1 := by omega
    exact_mod_cast this
  have hxM := hM x
  have hwv : 0 ≤ u i a - minimaxValue u i := sub_nonneg.2 hv.le
  rcases q with _ | ⟨j, n⟩
  · cases hd : aloneDeviant a x with
    | none =>
      have hxa : x = a := by
        funext k
        by_cases hk : k = i
        · subst hk
          by_contra hne
          rw [aloneDeviant_eq_some hne fun l hl => hx l hl] at hd
          cases hd
        · exact hx k hk
      subst hxa
      simp [otTrans, hd, otPot]
    | some k =>
      obtain ⟨hk, -⟩ := aloneDeviant_spec hd
      have hki : k = i := by
        by_contra hki
        exact hk (hx k hki)
      rw [hki] at hd
      simp only [otTrans, hd, Option.elim, otPot, hvi]
      have h2 := mul_le_mul_of_nonneg_right (hround (tN i)) hwv
      nlinarith
  · by_cases hji : j = i
    · rw [hji] at hx ⊢
      rw [otTrans_self_punish u a tN T hx]
      have hxu : x = Function.update (punish u i) i (x i) := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp
        · rw [Function.update_of_ne hk, hx k hk]
          exact Function.update_of_ne hk _ _
      have hle : u i x ≤ minimaxValue u i := by
        rw [hxu]
        exact u_update_punish_le u i (x i)
      simp only [otDec, otPot, hvi]
      split_ifs with hn
      · subst hn
        simp only [Nat.cast_zero, zero_add, one_mul]
        linarith
      · have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
        dsimp only
        rw [hc, hvi]
        nlinarith
    · have hxj : x j = punProf u j j := hx j hji
      have hR : Function.update (punish u j) j (x j) = punProf u j := by
        rw [hxj]
        unfold punProf
        simp
      cases hd : aloneDeviant (Function.update (punish u j) j (x j)) x with
      | none =>
        have hxp : x = punProf u j := by
          funext k
          by_cases hk : k = i
          · subst hk
            by_contra hne
            rw [aloneDeviant_eq_some (by rwa [hR]) fun l hl => by rw [hR]; exact hx l hl] at hd
            cases hd
          · exact hx k hk
        simp only [otTrans, hd, Option.elim, otPot]
        rw [hxp]
        split_ifs with hn
        · subst hn
          simp
        · have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
            exact_mod_cast (by omega : n - 1 + 1 = n)
          dsimp only
          rw [hc]
          linarith
      | some k =>
        obtain ⟨hk, -⟩ := aloneDeviant_spec hd
        have hki : k = i := by
          by_contra hki
          apply hk
          rw [hR]
          exact hx k hki
        rw [hki] at hd
        simp only [otTrans, hd, Option.elim, otPot, hvi]
        have hTi := hT j (n + 1) hji (by omega)
        push_cast at hTi
        have h2 := mul_le_mul_of_nonneg_right (hround (T j (n + 1))) hwv
        nlinarith

/-- Telescoping: if each term is at most the increase of a potential, so is the partial sum. -/
theorem sum_le_of_pot {d Φ : ℕ → ℝ} (h : ∀ t, d t ≤ Φ (t + 1) - Φ t) (n : ℕ) :
    ∑ t ∈ Finset.range n, d t ≤ Φ n - Φ 0 := by
  rw [← Finset.sum_range_sub Φ n]
  exact Finset.sum_le_sum fun t _ => h t

/-- Telescoping, equality version. -/
theorem sum_eq_of_pot {d Φ : ℕ → ℝ} (h : ∀ t, d t = Φ (t + 1) - Φ t) (n : ℕ) :
    ∑ t ∈ Finset.range n, d t = Φ n - Φ 0 := by
  rw [← Finset.sum_range_sub Φ n]
  exact Finset.sum_congr rfl fun t _ => h t

/-! ## Proposition 149.1 -/

/-- **Claim** (O&R, §8.7, p. 150), verbal: "any attempt by a player to increase his payoff by a
unilateral deviation after any history, including one after which punishment is supposed to
occur, is offset by the other players' subsequent punishment". Precise content: with `tⱼ` and
`T(j, t)` as on p. 150 (`M` an upper bound on the payoffs, `a*` strictly enforceable), after
every history `h`, for every player `i` and every strategy `τ` of `i`, from any period `N` on
there is a period `n` at which the machines are in `Norm` both on the path of `(s₋ᵢ, τ)` and on
the path of `s`, and `i`'s total gain from deviating over the first `n` periods is `≤ 0`. -/
theorem claim_8_7_c [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) (ha : IsStrictlyEnforceableOutcome u a)
    (htN : ∀ j, M + tN j * minimaxValue u j < (tN j + 1) * u j a)
    (hT : ∀ j t i, i ≠ j → 1 ≤ t →
      M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a)
    (h : RHist A) (i : ι) (τ : RStrategy A i) (N : ℕ) :
    ∃ n, N ≤ n ∧
      otState u a tN T (histFrom (Function.update (otProfile u a tN T) i τ) h n) = none ∧
      otState u a tN T (histFrom (otProfile u a tN T) h n) = none ∧
      ∑ t ∈ Finset.range n, (stream u (Function.update (otProfile u a tN T) i τ) h i t -
        stream u (otProfile u a tN T) h i t) ≤ 0 := by
  set s := otProfile u a tN T
  set s' := Function.update s i τ
  set σ : ℕ → OTState ι := fun t => otState u a tN T (histFrom s' h t)
  set ρ : ℕ → OTState ι := fun t => otState u a tN T (histFrom s h t)
  have hσ : ∀ t, σ (t + 1) = otTrans u a tN T (σ t) (pathFrom s' h t) :=
    otState_run u a tN T s' h
  have hρ : ∀ t, ρ (t + 1) = otTrans u a tN T (ρ t) (pathFrom s h t) :=
    otState_run u a tN T s h
  have hx : ∀ t k, k ≠ i → pathFrom s' h t k = otOut u a k (σ t) := fun t k hk => by
    simp only [s', pathFrom, play, Function.update_of_ne hk, s, otProfile_apply, σ]
  have hy : ∀ t k, pathFrom s h t k = otOut u a k (ρ t) := fun t k => rfl
  have hρd : ∀ t, ρ (t + 1) = otDec (ρ t) := fun t =>
    (hρ t).trans (otTrans_conform u a tN T (hy t))
  obtain ⟨K, hK⟩ := ot_conform_norm hρd
  obtain ⟨k, hk⟩ := ot_reach_norm hσ hx (max N K)
  refine ⟨max N K + k, by omega, hk, hK _ (by omega), ?_⟩
  set n := max N K + k
  have h1 : ∑ t ∈ Finset.range n, (u i (pathFrom s' h t) - u i a) ≤
      otPot u a i (σ n) - otPot u a i (σ 0) :=
    sum_le_of_pot (d := fun t => u i (pathFrom s' h t) - u i a)
      (Φ := fun t => otPot u a i (σ t)) (fun t => by
      rw [hσ]
      exact ot_step_le (hM i) (ha i) (htN i) (fun j t hj ht => hT j t i (Ne.symm hj) ht)
        (hx t)) n
  have h2 : ∑ t ∈ Finset.range n, (u i (pathFrom s h t) - u i a) =
      otPot u a i (ρ n) - otPot u a i (ρ 0) :=
    sum_eq_of_pot (d := fun t => u i (pathFrom s h t) - u i a)
      (Φ := fun t => otPot u a i (ρ t)) (fun t => by
      rw [hρ]
      exact ot_step_eq u a tN T i (hy t)) n
  have h0 : σ 0 = ρ 0 := rfl
  have hσn : otPot u a i (σ n) = 0 := by
    rw [hk]
    rfl
  have hρn : otPot u a i (ρ n) = 0 := by
    rw [hK n (by omega)]
    rfl
  have hsplit : ∑ t ∈ Finset.range n, (stream u s' h i t - stream u s h i t) =
      ∑ t ∈ Finset.range n, (u i (pathFrom s' h t) - u i a) -
        ∑ t ∈ Finset.range n, (u i (pathFrom s h t) - u i a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp only [stream]; ring
  rw [hsplit]
  rw [h0] at h1
  linarith

/-- **The machine profile of Proposition 149.1 is a subgame perfect equilibrium** of the
overtaking repeated game, for any `tⱼ` and `T(j, t)` with the properties of p. 150 (`M` an upper
bound on the payoffs), and it generates the path `aᵗ = a*` for all `t`. -/
theorem otProfile_isSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) (ha : IsStrictlyEnforceableOutcome u a)
    (htN : ∀ j, M + tN j * minimaxValue u j < (tN j + 1) * u j a)
    (hT : ∀ j t i, i ≠ j → 1 ≤ t →
      M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a) :
    IsSPE overtakes u (otProfile u a tN T) ∧ outcome (otProfile u a tN T) = fun _ => a := by
  refine ⟨fun h i τ => not_overtakes_of_frequently (Filter.frequently_atTop.2 fun N => ?_),
    outcome_otProfile u a tN T⟩
  obtain ⟨n, hn, -, -, hs⟩ := claim_8_7_c hM ha htN hT h i τ N
  exact ⟨n, hn, hs⟩

/-- A uniform natural number: finitely many strict lower bounds by positive multiples. -/
theorem exists_nat_forall_lt [Finite ι] (c d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ i, c i < T * d i := by
  choose f hf using fun i => exists_nat_gt (c i / d i)
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  refine ⟨N + 1, by omega, fun i => ?_⟩
  have h1 : f i ≤ N := hN ⟨i, rfl⟩
  have h2 : (f i : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le h1
  exact (div_lt_iff₀ (hd i)).1 ((hf i).trans h2)

/-- **Claim** (O&R, §8.7, p. 150). The numbers used by the machine are well defined: for a
strictly enforceable `a*` and an upper bound `M` on the payoffs (the book's `M` is the maximum),
(a) for every `j` there is a least integer `tⱼ` with `M + tⱼvⱼ < (tⱼ + 1)uⱼ(a*)`, and `tⱼ ≥ 1`;
(b) for every `j` and `t` there is `T(j, t) ≥ 1` such that, for every punisher `j* ≠ j`, `j*`'s
payoff in `P(j, t)` and the `T(j, t)` subsequent periods if he does not deviate
(`t uⱼ*(p₋ⱼ, bⱼ) + (T(j, t) − t + 1) uⱼ*(a*)`) exceeds the most he can get in the deviation
period plus `T(j, t)vⱼ*` ("since after `t` periods the players were supposed to go back to the
equilibrium outcome `a*` and `uⱼ*(a*) > vⱼ*`"). -/
theorem claim_8_7_b [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (ha : IsStrictlyEnforceableOutcome u a) {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) :
    (∀ j, ∃ t : ℕ, (M + t * minimaxValue u j < (t + 1) * u j a ∧
      ∀ t' : ℕ, t' < t → ¬ M + t' * minimaxValue u j < (t' + 1) * u j a) ∧ 1 ≤ t) ∧
    ∀ j (t : ℕ), ∃ Tjt : ℕ, 1 ≤ Tjt ∧ ∀ i, i ≠ j →
      M + Tjt * minimaxValue u i < t * u i (punProf u j) + ((Tjt : ℝ) - t + 1) * u i a := by
  refine ⟨fun j => ?_, fun j t => ?_⟩
  · classical
    have hex : ∃ t : ℕ, M + t * minimaxValue u j < (t + 1) * u j a := by
      obtain ⟨t, ht⟩ := exists_nat_gt ((M - u j a) / (u j a - minimaxValue u j))
      have hj : minimaxValue u j < u j a := ha j
      have := (div_lt_iff₀ (sub_pos.2 hj)).1 ht
      exact ⟨t, by nlinarith⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t' ht' => Nat.find_min hex ht'⟩, ?_⟩
    by_contra h0
    have h := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at h
    have := hM j a
    simp at h
    linarith
  · obtain ⟨Tjt, hT1, hT⟩ := exists_nat_forall_lt
      (fun i => M - u i a + t * (u i a - u i (punProf u j)))
      (fun i => u i a - minimaxValue u i) fun i => sub_pos.2 (ha i)
    exact ⟨Tjt, hT1, fun i _ => by have := hT i; nlinarith⟩

/-- **Proposition 149.1** (O&R, p. 149; machine form, the proof of pp. 149-150). For a strictly
enforceable outcome `a*` of a finite game, with `M` an upper bound on the payoffs, `tⱼ` the least
integers of p. 150 and `T(j, t) ≥ 1` as on p. 150 (both exist: `claim_8_7_b`), the strategy
profile in which every player uses the machine `otMachine` is a subgame perfect equilibrium of
the overtaking infinitely repeated game that generates the path `aᵗ = a*` for all `t`. -/
theorem proposition_149_1_machine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A)
    (ha : IsStrictlyEnforceableOutcome u a) {M : ℝ} (hM : ∀ i b, u i b ≤ M) :
    ∃ (tN : ι → ℕ) (T : ι → ℕ → ℕ),
      (∀ j, M + tN j * minimaxValue u j < (tN j + 1) * u j a ∧
        ∀ t' : ℕ, t' < tN j → ¬ M + t' * minimaxValue u j < (t' + 1) * u j a) ∧
      (∀ j t, 1 ≤ T j t) ∧
      (∀ j t i, i ≠ j →
        M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a) ∧
      (∀ i, (otMachine u a tN T i).Executes (otProfile u a tN T i)) ∧
      IsSPE overtakes u (otProfile u a tN T) ∧ outcome (otProfile u a tN T) = fun _ => a := by
  obtain ⟨hb1, hb2⟩ := claim_8_7_b u a ha hM
  choose tN htN _ using hb1
  choose T hT1 hT using hb2
  exact ⟨tN, T, htN, hT1, hT, otMachine_executes u a tN T,
    otProfile_isSPE hM ha (fun j => (htN j).1) fun j t i hij _ => hT j t i hij⟩

/-- **Proposition 149.1** (O&R, p. 149; perfect folk theorem for the overtaking criterion). For
any strictly enforceable outcome `a*` of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` there is a subgame
perfect equilibrium of the overtaking infinitely repeated game that generates the path `(aᵗ)`
with `aᵗ = a*` for all `t`. -/
theorem proposition_149_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (ha : IsStrictlyEnforceableOutcome u a) :
    ∃ s : RProfile A, IsSPE overtakes u s ∧ outcome s = fun _ => a := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨tN, T, -, -, -, -, h⟩ :=
    proposition_149_1_machine u a ha (M := M) fun i b => (abs_le.1 (hM i b)).2
  exact ⟨_, h⟩

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rewarding players who punish: a perfect folk theorem for the discounting criterion

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.8 "Rewarding Players Who
Punish: A Perfect Folk Theorem for the Discounting Criterion" (pp. 150-153), Lemma 153.1 and
Exercise 153.2 of §8.9, and the discounting kernels of claims 8.1 (b), 8.2 (b) and notes (b).
Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Lemma 153.1 (the one-deviation property for discounting)
`lemma_153_1` (O&R form: no player gains by a one-period deviation `oneDev s i h a` after any
history `h`) and `lemma_153_1_value` (the same, as an inequality of discounted sums), for any
bounded stage payoffs and `0 ≤ δ < 1` (no finiteness of the action sets is needed); obtained from
MWG Chapter 9's `oneShot_deviation_principle_discounted_iff` through the reversal bridge
`isSPE_disc_iff_isRepeatedSPNE`. `exercise_153_2` is the same statement.

## Proposition 151.1
* States `RWState ι = Option ι ⊕ (ι × ℕ)`: `inl none` is `C(0)`, `inl (some j)` is `C(j)`,
  `inr (j, n)` is `P(j, n + 1)`; output `rwOut` (`a(j)ᵢ` in `C(j)`, `punProf u j` in `P(j, t)`),
  common transitions `rwTrans`, machines `rwMachine`, profile `rwProfile`; only `n < L` is
  reachable (`rwState_good`); the path after any history is the conforming run from the current
  state (`pathFrom_rwProfile`); `outcome_rwProfile`.
* Values of the states (`rwValue_inl`, `rwValue_inr`), the one-deviation check in every state
  (`rw_oneShot`, using the conditions on `L` and `δ`), hence `rwProfile_isSPE` by Lemma 153.1.
* `claim_8_8_c` (the numbers `L`, `δ*`, `δ̲` exist; `rw_cond1_iff`, `rw_cond2_iff` give the
  displayed inequalities in normalised form), `proposition_151_1_machine`, `proposition_151_1`.
* `claim_8_9_a`: after a lone deviation by `k` (not during `k`'s own punishment) the subsequent
  path is the path from `P(k, L)`; `claim_8_9_a_self`: the punished player's own deviation is
  ignored.

## The Prisoner's Dilemma and Exercise 152.1
* `claim_8_1_b` (grim profile is an SPE iff `δ ≥ 1/3`), `claim_8_2_b_disc` (`(3, 3)` is an SPE
  payoff for `δ ≥ 1/3`), `allDProfile_isSPE`, `pd_cc_efficient`, `claim_8_notes_b`.
* Exercise 152.1 with `Aᵢ = [0, 1]` (infinite action sets): `exr_minimaxValue` (`vᵢ = 0`),
  `exercise_152_1_a`, `exercise_152_1_b` (every SPE payoff is `≥ 1/4`, after every history),
  `exercise_152_1_c` (the hypothesis of Proposition 151.1 fails, and the strictly enforceable
  `a* = (9/10, 1/10, 1/2)` is not an SPE path for any `δ`).
* Claims 8.8 (a) (the Prop 149.1 profile may fail under discounting) and 8.8 (b) ("full
  dimensionality") are verbal.

Departures (corrections file): the transitions from `P(j, t)` count deviations among the
punishers only, as in the bullets of p. 152 (the prose says any deviation leads to `P(i, L)`);
claim 8.9 (a) holds for deviants other than the currently punished player; `M` may be any upper
bound on the payoffs, and one threshold `δ̲` serves both conditions of p. 152.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Lemma 153.1 -/

/-- **Lemma 153.1** (O&R, p. 153; value form). For bounded stage payoffs and `0 ≤ δ < 1`, a
strategy profile `s` is a subgame perfect equilibrium of the δ-discounted infinitely repeated
game iff after every history `h` no player `i` gains by playing any action `a` in the next period
and following `sᵢ` thereafter: `uᵢ(x) + δ ∑ₙ δⁿ uᵢ(path of s after (h, x))ₙ ≤ ∑ₙ δⁿ uᵢ(path of
s after h)ₙ` with `x = (s₋ᵢ(h), a)`. -/
theorem lemma_153_1_value [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ ∀ (h : RHist A) (i : ι) (a : A i),
      u i (Function.update (play s h) i a) +
          δ * ∑' n, δ ^ n * stream u s (h ++ [Function.update (play s h) i a]) i n ≤
        ∑' n, δ ^ n * stream u s h i n := by
  rw [isSPE_disc_iff_isRepeatedSPNE hu h0 h1, IsRepeatedSPNE,
    MWG.DynamicGames.oneShot_deviation_principle_discounted_iff (u := stageU u) (M := M) h0 h1
      (fun i _ x => hu i x)]
  constructor
  · intro H h i a
    have := H i h.reverse a
    rw [osPlay_toOS, osValue_toOS, show Function.update (play s h) i a :: h.reverse =
      (h ++ [Function.update (play s h) i a]).reverse by simp, osValue_toOS] at this
    exact this
  · intro H i h a
    have := H h.reverse i a
    rw [← List.reverse_reverse h, osPlay_toOS, osValue_toOS, show
      Function.update (play s h.reverse) i a :: h.reverse.reverse =
        (h.reverse ++ [Function.update (play s h.reverse) i a]).reverse by simp, osValue_toOS]
    exact this

open Classical in
/-- The one-period deviation of player `i` after `h`: play `a` at `h`, follow `sᵢ` elsewhere. -/
noncomputable def oneDev [DecidableEq ι] (s : RProfile A) (i : ι) (h : RHist A) (a : A i) :
    RProfile A :=
  Function.update s i (Function.update (s i) h a)

theorem play_oneDev [DecidableEq ι] (s : RProfile A) (i : ι) (h : RHist A) (a : A i) :
    play (oneDev s i h a) h = Function.update (play s h) i a := by
  classical
  rw [oneDev, play_update, Function.update_self]

/-- After the deviation period, the one-period deviation follows `s`. -/
theorem pathFrom_oneDev [DecidableEq ι] (s : RProfile A) (i : ι) (h : RHist A) (a : A i)
    (x : Profile A) : pathFrom (oneDev s i h a) (h ++ [x]) = pathFrom s (h ++ [x]) := by
  classical
  refine pathFrom_congr fun g => ?_
  have hne : h ++ [x] ++ g ≠ h := by
    intro he
    have := congrArg List.length he
    simp at this
  rw [oneDev, play_update, Function.update_of_ne hne]
  exact Function.update_eq_self _ _

theorem stream_oneDev_zero [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (h : RHist A) (a : A i) :
    stream u (oneDev s i h a) h i 0 = u i (Function.update (play s h) i a) := by
  simp only [stream, pathFrom_zero, play_oneDev]

theorem stream_oneDev_succ [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (h : RHist A) (a : A i) (n : ℕ) :
    stream u (oneDev s i h a) h i (n + 1) =
      stream u s (h ++ [Function.update (play s h) i a]) i n := by
  simp only [stream, pathFrom_succ, play_oneDev, pathFrom_oneDev]

/-- **Lemma 153.1** (O&R, p. 153; the one-deviation property for the discounting criterion). For
bounded stage payoffs (finite action sets are not needed) and `0 ≤ δ < 1`, a strategy profile is
a subgame perfect equilibrium of the δ-discounted infinitely repeated game iff no player can gain
by deviating in a single period after any history: for every history `h`, player `i` and action
`a`, the profile in which `i` plays `a` after `h` and follows `sᵢ` otherwise is not
discount-preferred by `i` (after `h`) to `s`. -/
theorem lemma_153_1 [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ ∀ (h : RHist A) (i : ι) (a : A i),
      ¬ discPrefers δ (stream u (oneDev s i h a) h i) (stream u s h i) := by
  rw [lemma_153_1_value hu h0 h1 s]
  refine forall_congr' fun h => forall_congr' fun i => forall_congr' fun a => ?_
  have hb := boundedStream_stream hu (oneDev s i h a) h i
  unfold discPrefers
  rw [disc_tsum_sub hb (boundedStream_stream hu s h i) h0 h1,
    (summable_disc hb h0 h1).tsum_eq_zero_add]
  have : ∑' n, δ ^ (n + 1) * stream u (oneDev s i h a) h i (n + 1) =
      δ * ∑' n, δ ^ n * stream u s (h ++ [Function.update (play s h) i a]) i n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [stream_oneDev_succ, pow_succ]; ring
  rw [this, stream_oneDev_zero]
  simp only [pow_zero, one_mul, sub_pos, not_lt]

/-- **Exercise 153.2** (O&R, p. 153). "Prove this result" (Lemma 153.1): the statement of
`lemma_153_1`, in O&R's form (one-period deviations after any history), for bounded payoffs. -/
theorem exercise_153_2 [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ ∀ (h : RHist A) (i : ι) (a : A i),
      ¬ discPrefers δ (stream u (oneDev s i h a) h i) (stream u s h i) :=
  lemma_153_1 hu h0 h1 s

/-! ## The machine of Proposition 151.1 -/

/-- The states of the machine of Proposition 151.1: `inl none` is `C(0)`, `inl (some j)` is the
reconciliation state `C(j)`, and `inr (j, n)` is `P(j, n + 1)` (player `j` is to be punished for
`n + 1` more periods). Only `n < L` is reachable (`rwState_good`). -/
abbrev RWState (ι : Type*) := Option ι ⊕ (ι × ℕ)

/-- The outcome `a(c)` chosen in `C(c)`, with `a(0) = a*`. -/
def rwTarget (a0 : Profile A) (a : ι → Profile A) : Option ι → Profile A
  | none => a0
  | some j => a j

/-- The transition function of Proposition 151.1 (common to all players). From `C(c)` stay in
`C(c)` unless a single player `k` deviated from `a(c)`, in which case move to `P(k, L)`. From
`P(j, t)`: if a single player `k ≠ j` deviated from `p₋ⱼ` move to `P(k, L)`, otherwise move to
`P(j, t − 1)`, or to `C(j)` if `t = 1`. The punished player's own action is irrelevant: it is
copied into the reference profile. -/
noncomputable def rwTrans [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) :
    RWState ι → Profile A → RWState ι
  | .inl c, b => (aloneDeviant (rwTarget a0 a c) b).elim (.inl c) fun k => .inr (k, L - 1)
  | .inr (j, n), b =>
    (aloneDeviant (Function.update (punish u j) j (b j)) b).elim
      (if n = 0 then .inl (some j) else .inr (j, n - 1)) fun k => .inr (k, L - 1)

/-- The output function of player `i` in Proposition 151.1: `a(c)ᵢ` in `C(c)`; in `P(j, t)` the
`i`th component of `punProf u j`, i.e. `(p₋ⱼ)ᵢ` if `i ≠ j` and `bᵢ(p₋ᵢ)` if `i = j`. -/
noncomputable def rwOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) : RWState ι → A i
  | .inl c => rwTarget a0 a c i
  | .inr (j, _) => punProf u j i

/-- **The machine of Proposition 151.1** (O&R, pp. 151-152) for player `i`, with punishment
length `L` (`a0` is `a*`, `a j` is the reconciliation outcome `a(j)`). -/
noncomputable def rwMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ)
    (i : ι) : RMachine A i (RWState ι) where
  init := .inl none
  out := rwOut u a0 a i
  trans := rwTrans u a0 a L

/-- The strategy profile executed by the machines of Proposition 151.1. -/
noncomputable def rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) : RProfile A :=
  execProfile (rwMachine u a0 a L)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def rwState [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) (h : RHist A) : RWState ι :=
  h.foldl (rwTrans u a0 a L) (.inl none)

/-- The action profile the machines prescribe in state `q`. -/
noncomputable def rwOutP [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (q : RWState ι) : Profile A :=
  fun k => rwOut u a0 a k q

/-- The next state when every player follows the machines. -/
def rwDec : RWState ι → RWState ι
  | .inl c => .inl c
  | .inr (j, n) => if n = 0 then .inl (some j) else .inr (j, n - 1)

theorem rwMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (i : ι)
    (h : RHist A) : (rwMachine u a0 a L i).state h = rwState u a0 a L h := rfl

theorem rwProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (i : ι)
    (h : RHist A) : rwProfile u a0 a L i h = rwOut u a0 a i (rwState u a0 a L h) := rfl

/-- Each machine executes its component of the profile. -/
theorem rwMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ)
    (i : ι) : (rwMachine u a0 a L i).Executes (rwProfile u a0 a L i) := fun _ => rfl

theorem play_rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A) :
    play (rwProfile u a0 a L) h = rwOutP u a0 a (rwState u a0 a L h) := rfl

theorem rwState_append_singleton [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) (h : RHist A) (b : Profile A) :
    rwState u a0 a L (h ++ [b]) = rwTrans u a0 a L (rwState u a0 a L h) b := by
  simp [rwState, List.foldl_append]

/-- The reference profile of `P(j, t)` with the punished player's prescribed action is
`punProf u j`. -/
theorem update_punish_punProf [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (j : ι) :
    Function.update (punish u j) j (punProf u j j) = punProf u j := by
  simp [punProf]

/-- If every player follows the machines, the next state is `rwDec` of the current one. -/
theorem rwTrans_conform [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (q : RWState ι) :
    rwTrans u a0 a L q (rwOutP u a0 a q) = rwDec q := by
  rcases q with c | ⟨j, n⟩
  · change (aloneDeviant (rwTarget a0 a c) (rwTarget a0 a c)).elim _ _ = _
    rw [aloneDeviant_self]
    rfl
  · change (aloneDeviant (Function.update (punish u j) j (punProf u j j)) (punProf u j)).elim
      _ _ = _
    rw [update_punish_punProf, aloneDeviant_self]
    rfl

/-- In `P(i, t)` the punished player `i` cannot change the next state. -/
theorem rwTrans_self_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) (i : ι) (n : ℕ) (b : A i) :
    rwTrans u a0 a L (.inr (i, n)) (Function.update (rwOutP u a0 a (.inr (i, n))) i b) =
      rwDec (.inr (i, n)) := by
  have hx : Function.update (rwOutP u a0 a (.inr (i, n))) i b =
      Function.update (punish u i) i b := by
    change Function.update (punProf u i) i b = _
    simp [punProf]
  change (aloneDeviant (Function.update (punish u i) i
    (Function.update (rwOutP u a0 a (.inr (i, n))) i b i))
      (Function.update (rwOutP u a0 a (.inr (i, n))) i b)).elim _ _ = _
  rw [hx, Function.update_self, aloneDeviant_self]
  rfl

/-- A lone deviation by a player `i` who is not being punished leads to `P(i, L)`, whatever the
current state (the basis of claim 8.9 (a)). -/
theorem rwTrans_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) {q : RWState ι}
    {i : ι} (hq : ∀ n, q ≠ .inr (i, n)) {b : A i} (hb : b ≠ rwOut u a0 a i q) :
    rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b) = .inr (i, L - 1) := by
  rcases q with c | ⟨j, n⟩
  · have hd : aloneDeviant (rwTarget a0 a c) (Function.update (rwOutP u a0 a (.inl c)) i b) =
        some i :=
      aloneDeviant_eq_some (by rw [Function.update_self]; exact hb) fun k hk => by
        rw [Function.update_of_ne hk]
        rfl
    change (aloneDeviant (rwTarget a0 a c) (Function.update (rwOutP u a0 a (.inl c)) i b)).elim
      _ _ = _
    rw [hd]
    rfl
  · have hij : j ≠ i := fun h => hq n (by rw [h])
    have href : Function.update (punish u j) j
        (Function.update (rwOutP u a0 a (.inr (j, n))) i b j) = punProf u j := by
      rw [Function.update_of_ne hij]
      exact update_punish_punProf u j
    have hd : aloneDeviant (punProf u j) (Function.update (rwOutP u a0 a (.inr (j, n))) i b) =
        some i :=
      aloneDeviant_eq_some (by rw [Function.update_self]; exact hb) fun k hk => by
        rw [Function.update_of_ne hk]
        rfl
    change (aloneDeviant (Function.update (punish u j) j
      (Function.update (rwOutP u a0 a (.inr (j, n))) i b j))
        (Function.update (rwOutP u a0 a (.inr (j, n))) i b)).elim _ _ = _
    rw [href, hd]
    rfl

/-- The path of play after any history: the machines' outputs along the conforming run from the
current state. -/
theorem pathFrom_rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A)
    (t : ℕ) :
    pathFrom (rwProfile u a0 a L) h t = rwOutP u a0 a (rwDec^[t] (rwState u a0 a L h)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [pathFrom_succ, ih, rwState_append_singleton, play_rwProfile, rwTrans_conform,
      Function.iterate_succ_apply]

theorem rwDec_iterate_inl (c : Option ι) (t : ℕ) : rwDec^[t] (.inl c : RWState ι) = .inl c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem rwDec_iterate_inr (j : ι) (n t : ℕ) :
    rwDec^[t] (.inr (j, n) : RWState ι) = if t ≤ n then .inr (j, n - t) else .inl (some j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ht : t ≤ n
    · by_cases ht' : t + 1 ≤ n
      · simp only [ht, ht', ↓reduceIte, rwDec, show n - t ≠ 0 by omega]
        rw [show n - t - 1 = n - (t + 1) by omega]
      · simp only [ht, ht', ↓reduceIte, rwDec, show n - t = 0 by omega]
    · simp only [ht, show ¬ t + 1 ≤ n by omega, ↓reduceIte]
      rfl

/-- The machines generate the path `aᵗ = a*` for all `t`. -/
theorem outcome_rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) : outcome (rwProfile u a0 a L) = fun _ => a0 := by
  funext t
  rw [outcome, pathFrom_rwProfile]
  change rwOutP u a0 a (rwDec^[t] (.inl none)) = a0
  rw [rwDec_iterate_inl]
  rfl

/-- Only the punishment counters `n < L` (`P(j, t)` with `t ≤ L`) are reachable. -/
theorem rwState_good [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {L : ℕ} (hL : 1 ≤ L)
    (h : RHist A) : ∀ j n, rwState u a0 a L h = .inr (j, n) → n < L := by
  have step : ∀ (q : RWState ι) b, (∀ j n, q = .inr (j, n) → n < L) →
      ∀ j n, rwTrans u a0 a L q b = .inr (j, n) → n < L := by
    intro q b hq j n he
    rcases q with c | ⟨k, m⟩
    · cases hd : aloneDeviant (rwTarget a0 a c) b with
      | none => simp [rwTrans, hd] at he
      | some l =>
        simp only [rwTrans, hd, Option.elim, Sum.inr.injEq, Prod.mk.injEq] at he
        omega
    · have hm := hq k m rfl
      cases hd : aloneDeviant (Function.update (punish u k) k (b k)) b with
      | none =>
        simp only [rwTrans, hd, Option.elim] at he
        split_ifs at he with hm0
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        omega
      | some l =>
        simp only [rwTrans, hd, Option.elim, Sum.inr.injEq, Prod.mk.injEq] at he
        omega
  have key : ∀ (g : RHist A) (q : RWState ι), (∀ j n, q = .inr (j, n) → n < L) →
      ∀ j n, g.foldl (rwTrans u a0 a L) q = .inr (j, n) → n < L := by
    intro g
    induction g with
    | nil => exact fun q hq => hq
    | cons b g ih => exact fun q hq => ih _ (step q b hq)
  exact key h _ (by simp)

/-! ## Values of the states and the one-deviation check -/

/-- Player `i`'s discounted payoff (normalised by `1 − δ`) from state `q` on when every player
follows the machines. -/
noncomputable def rwValue [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (δ : ℝ) (i : ι) (q : RWState ι) : ℝ :=
  discPayoff δ (fun t => u i (rwOutP u a0 a (rwDec^[t] q)))

theorem rwValue_head [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i : ι) (q : RWState ι) :
    rwValue u a0 a δ i q = (1 - δ) * u i (rwOutP u a0 a q) + δ * rwValue u a0 a δ i (rwDec q) := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite u
  unfold rwValue
  rw [discPayoff_head h0 h1 ⟨B, fun t => hB i _⟩]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

theorem rwValue_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i : ι) (c : Option ι) :
    rwValue u a0 a δ i (.inl c) = u i (rwTarget a0 a c) := by
  unfold rwValue
  simp only [rwDec_iterate_inl]
  exact discPayoff_const h0 h1 _

/-- The value of `P(j, n + 1)`: `n + 1` periods of `(p₋ⱼ, bⱼ(p₋ⱼ))`, then `a(j)` forever. -/
theorem rwValue_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i j : ι) (n : ℕ) :
    rwValue u a0 a δ i (.inr (j, n)) =
      (1 - δ ^ (n + 1)) * u i (punProf u j) + δ ^ (n + 1) * u i (a j) := by
  induction n with
  | zero =>
    rw [rwValue_head u a0 a h0 h1, show rwDec (.inr (j, 0) : RWState ι) = .inl (some j) from rfl,
      rwValue_inl u a0 a h0 h1]
    change (1 - δ) * u i (punProf u j) + δ * u i (a j) = _
    ring
  | succ n ih =>
    rw [rwValue_head u a0 a h0 h1, show rwDec (.inr (j, n + 1) : RWState ι) = .inr (j, n) from
      rfl, ih]
    change (1 - δ) * u i (punProf u j) + _ = _
    ring

/-- The one-deviation check of the proof of Proposition 151.1, in every reachable state, under
the (normalised) conditions on `L` and `δ` of p. 152. -/
theorem rw_oneShot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {L : ℕ} {δ M : ℝ}
    (hL : 1 ≤ L) (h0 : 0 ≤ δ) (h1 : δ < 1) (hM : ∀ i b, u i b ≤ M)
    (hv : ∀ i, minimaxValue u i < u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (H1 : ∀ i c, (1 - δ) * (M - u i (rwTarget a0 a c)) ≤
      δ * (1 - δ ^ L) * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, i ≠ j →
      (1 - δ ^ L) * (M - u i (punProf u j)) ≤ δ ^ L * (u i (a j) - u i (a i)))
    {q : RWState ι} (hq : ∀ j n, q = .inr (j, n) → n < L) (i : ι) (b : A i) :
    (1 - δ) * u i (Function.update (rwOutP u a0 a q) i b) +
        δ * rwValue u a0 a δ i (rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b)) ≤
      rwValue u a0 a δ i q := by
  have hδ1 : 0 ≤ 1 - δ := by linarith
  have hvM : minimaxValue u i ≤ M := by
    rw [← u_punProf_self u i]
    exact hM i _
  have hux := hM i (Function.update (rwOutP u a0 a q) i b)
  have hD0 : 0 ≤ δ ^ L := pow_nonneg h0 L
  have hDδ : δ ^ L ≤ δ := by
    simpa using pow_le_pow_of_le_one h0 h1.le hL
  by_cases hb : b = rwOut u a0 a i q
  · have hx : Function.update (rwOutP u a0 a q) i b = rwOutP u a0 a q := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hx, rwTrans_conform, ← rwValue_head u a0 a h0 h1]
  rcases q with c | ⟨j, n⟩
  · rw [rwTrans_dev u a0 a L (fun n => Sum.inl_ne_inr) hb, rwValue_inr u a0 a h0 h1,
      Nat.sub_add_cancel hL, rwValue_inl u a0 a h0 h1]
    have hwc : u i (a i) ≤ u i (rwTarget a0 a c) := by
      rcases c with _ | j
      · exact h0i i
      · by_cases hj : j = i
        · rw [hj]
          exact le_rfl
        · exact hji i j hj
    have hH := H1 i c
    rw [u_punProf_self u i]
    nlinarith [mul_le_mul_of_nonneg_left hux hδ1,
      mul_nonneg (mul_nonneg h0 hD0) (sub_nonneg.2 hwc)]
  · by_cases hj : j = i
    · subst hj
      rw [rwTrans_self_punish, rwValue_head u a0 a h0 h1 _ (.inr (j, n))]
      have hx : Function.update (rwOutP u a0 a (.inr (j, n))) j b =
          Function.update (punish u j) j b := by
        change Function.update (punProf u j) j b = _
        simp [punProf]
      have hle : u j (Function.update (rwOutP u a0 a (.inr (j, n))) j b) ≤
          u j (rwOutP u a0 a (.inr (j, n))) := by
        rw [hx]
        change _ ≤ u j (punProf u j)
        rw [u_punProf_self u j]
        exact u_update_punish_le u j b
      nlinarith [mul_le_mul_of_nonneg_left hle hδ1]
    · have hq' : ∀ m, (.inr (j, n) : RWState ι) ≠ .inr (i, m) := fun m hm => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hm
        exact hj hm.1
      rw [rwTrans_dev u a0 a L hq' hb,
        rwValue_inr u a0 a h0 h1, Nat.sub_add_cancel hL, rwValue_inr u a0 a h0 h1,
        u_punProf_self u i]
      have hn := hq j n rfl
      have hdδ : δ ^ (n + 1) ≤ δ := by
        simpa using pow_le_pow_of_le_one h0 h1.le (show 1 ≤ n + 1 by omega)
      have hDd : δ ^ L ≤ δ ^ (n + 1) := pow_le_pow_of_le_one h0 h1.le (by omega)
      have hp := hM i (punProf u j)
      have hvi := hv i
      have hwij := hji i j hj
      have hH := H2 i j (Ne.symm hj)
      nlinarith [mul_le_mul_of_nonneg_left hux hδ1,
        mul_le_mul_of_nonneg_left hvM (sub_nonneg.2 hdδ),
        mul_nonneg (sub_nonneg.2 hDd) (by linarith : 0 ≤ u i (a j) - minimaxValue u i),
        mul_nonneg (sub_nonneg.2 hDd) (by linarith : 0 ≤ M - u i (punProf u j)),
        mul_nonneg (mul_nonneg hδ1 hD0) (by linarith : 0 ≤ u i (a i) - minimaxValue u i),
        mul_nonneg (mul_nonneg h0 hD0) (by linarith : 0 ≤ u i (a j) - u i (a i))]

/-- **The machine profile of Proposition 151.1 is a subgame perfect equilibrium** of the
δ-discounted repeated game whenever `L ≥ 1` and `δ` satisfy the (normalised) inequalities of
p. 152 (`M` an upper bound on the payoffs; the reconciliation outcomes need only weak versions
of the book's preference hypotheses). The proof checks one-period deviations state by state and
concludes by Lemma 153.1. -/
theorem rwProfile_isSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {L : ℕ} {δ M : ℝ}
    (hL : 1 ≤ L) (h0 : 0 ≤ δ) (h1 : δ < 1) (hM : ∀ i b, u i b ≤ M)
    (hv : ∀ i, minimaxValue u i < u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (H1 : ∀ i c, (1 - δ) * (M - u i (rwTarget a0 a c)) ≤
      δ * (1 - δ ^ L) * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, i ≠ j →
      (1 - δ ^ L) * (M - u i (punProf u j)) ≤ δ ^ L * (u i (a j) - u i (a i))) :
    IsSPE (discPrefers δ) u (rwProfile u a0 a L) := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite u
  rw [lemma_153_1_value hB h0 h1]
  intro h i b
  set s := rwProfile u a0 a L
  set q := rwState u a0 a L h
  have hval : ∀ g : RHist A,
      rwValue u a0 a δ i (rwState u a0 a L g) = (1 - δ) * ∑' n, δ ^ n * stream u s g i n := by
    intro g
    unfold rwValue discPayoff
    congr 1
    refine tsum_congr fun n => ?_
    rw [stream, pathFrom_rwProfile]
  have key := rw_oneShot hL h0 h1 hM hv h0i hji H1 H2 (rwState_good u a0 a hL h) i b
  have hs : rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b) =
      rwState u a0 a L (h ++ [Function.update (play s h) i b]) := by
    rw [rwState_append_singleton]
    rfl
  rw [hs, hval, hval] at key
  have hpos : 0 < 1 - δ := by linarith
  change (1 - δ) * u i (Function.update (play s h) i b) + _ ≤ _ at key
  nlinarith

/-! ## The conditions on `L` and `δ` (claim 8.8 (c)) -/

/-- The first condition of p. 152, `M − uᵢ(a(j)) < ∑_{k=2}^{L+1} δ^{k−1}(uᵢ(a(j)) − vᵢ)` (book
index `k = t + 1`), in normalised form. -/
theorem rw_cond1_iff {δ : ℝ} (h1 : δ < 1) (L : ℕ) (M w v : ℝ) :
    M - w < ∑ t ∈ Finset.range L, δ ^ (t + 1) * (w - v) ↔
      (1 - δ) * (M - w) < δ * (1 - δ ^ L) * (w - v) := by
  have hpos : 0 < 1 - δ := by linarith
  have e : (1 - δ) * ∑ t ∈ Finset.range L, δ ^ (t + 1) * (w - v) = δ * (1 - δ ^ L) * (w - v) := by
    have e1 : ∑ t ∈ Finset.range L, δ ^ (t + 1) * (w - v) =
        (∑ t ∈ Finset.range L, δ ^ t) * (δ * (w - v)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, ← mul_assoc, mul_neg_geom_sum]
    ring
  constructor
  · intro h
    rw [← e]
    exact mul_lt_mul_of_pos_left h hpos
  · intro h
    rw [← e] at h
    exact lt_of_mul_lt_mul_left h hpos.le

/-- `∑_{k ≥ L+1} δ^{k−1} c = δ^L c / (1 − δ)`. -/
theorem tsum_pow_add_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (L : ℕ) (c : ℝ) :
    (1 - δ) * ∑' t, δ ^ (L + t) * c = δ ^ L * c := by
  have : ∑' t, δ ^ (L + t) * c = δ ^ L * c * ∑' t, δ ^ t := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by rw [pow_add]; ring
  rw [this, tsum_geometric_of_lt_one h0 h1]
  field_simp [(sub_pos.2 h1).ne']

/-- The second condition of p. 152, `∑_{k=1}^{L} δ^{k−1}(M − uᵢ(p₋ⱼ, bⱼ(p₋ⱼ))) <
∑_{k ≥ L+1} δ^{k−1}(uᵢ(a(j)) − uᵢ(a(i)))`, in normalised form. -/
theorem rw_cond2_iff {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (L : ℕ) (M p wj wi : ℝ) :
    ∑ t ∈ Finset.range L, δ ^ t * (M - p) < ∑' t, δ ^ (L + t) * (wj - wi) ↔
      (1 - δ ^ L) * (M - p) < δ ^ L * (wj - wi) := by
  have hpos : 0 < 1 - δ := by linarith
  have e : (1 - δ) * ∑ t ∈ Finset.range L, δ ^ t * (M - p) = (1 - δ ^ L) * (M - p) := by
    rw [← Finset.sum_mul, ← mul_assoc, mul_neg_geom_sum]
  rw [← e, ← tsum_pow_add_mul h0 h1 L (wj - wi)]
  exact ⟨fun h => mul_lt_mul_of_pos_left h hpos, fun h => lt_of_mul_lt_mul_left h hpos.le⟩

/-- From "for all `δ` close enough to `1`" to a threshold `δ̲ < 1` (with `0 ≤ δ̲`). -/
theorem exists_lt_one_of_eventually {P : ℝ → Prop} (h : ∀ᶠ δ in nhds 1, P δ) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ 0 ≤ δ₀ ∧ ∀ δ, δ₀ < δ → δ < 1 → P δ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨max 0 (1 - ε), max_lt (by norm_num) (by linarith), le_max_left _ _,
    fun δ hδ hδ1 => hP ?_⟩
  have := le_max_right 0 (1 - ε)
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  linarith

/-- **Claim** (O&R, §8.8, p. 152; the numbers `L`, `δ*`, `δ̲` exist). For a strictly enforceable
`a* = a(0)`, strictly enforceable `a(j)` with `uᵢ(a(j)) > uᵢ(a(i))` for `j ≠ i`, and an upper bound
`M` on the payoffs: there is `L ≥ 1` with `M − uᵢ(a(j)) < L(uᵢ(a(j)) − vᵢ)` for all `i` and all
`j ∈ {0} ∪ N`, and for every such `L` there is `δ̲ < 1` such that for all `δ ∈ (δ̲, 1)` both
displayed inequalities of p. 152 hold (book index `k` is `t + 1`). -/
theorem claim_8_8_c [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (ha0 : IsStrictlyEnforceableOutcome u a0) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (hji : ∀ i j, j ≠ i → u i (a i) < u i (a j)) (M : ℝ) :
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ i c, M - u i (rwTarget a0 a c) < L * (u i (rwTarget a0 a c) - minimaxValue u i)) ∧
    ∀ L : ℕ, (∀ i c, M - u i (rwTarget a0 a c) < L * (u i (rwTarget a0 a c) - minimaxValue u i)) →
      ∃ δ₀ : ℝ, δ₀ < 1 ∧ 0 ≤ δ₀ ∧ ∀ δ, δ₀ < δ → δ < 1 →
        (∀ i c, M - u i (rwTarget a0 a c) <
          ∑ t ∈ Finset.range L, δ ^ (t + 1) * (u i (rwTarget a0 a c) - minimaxValue u i)) ∧
        ∀ i j, i ≠ j → ∑ t ∈ Finset.range L, δ ^ t * (M - u i (punProf u j)) <
          ∑' t, δ ^ (L + t) * (u i (a j) - u i (a i)) := by
  have hst : ∀ i c, minimaxValue u i < u i (rwTarget a0 a c) := by
    intro i c
    rcases c with _ | j
    · exact ha0 i
    · exact ha j i
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨L, hL1, hL⟩ := exists_nat_forall_lt (ι := ι × Option ι)
      (fun p => M - u p.1 (rwTarget a0 a p.2))
      (fun p => u p.1 (rwTarget a0 a p.2) - minimaxValue u p.1) fun p => sub_pos.2 (hst p.1 p.2)
    exact ⟨L, hL1, fun i c => hL (i, c)⟩
  have e1 : ∀ᶠ δ in nhds (1 : ℝ), ∀ i c, M - u i (rwTarget a0 a c) <
      ∑ t ∈ Finset.range L, δ ^ (t + 1) * (u i (rwTarget a0 a c) - minimaxValue u i) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun c => ?_
    have hc : ContinuousAt (fun δ : ℝ => ∑ t ∈ Finset.range L,
        δ ^ (t + 1) * (u i (rwTarget a0 a c) - minimaxValue u i)) 1 := by fun_prop
    refine ContinuousAt.eventually_lt continuousAt_const hc ?_
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hL i c
  have e2 : ∀ᶠ δ in nhds (1 : ℝ), ∀ i j, i ≠ j →
      (1 - δ ^ L) * (M - u i (punProf u j)) < δ ^ L * (u i (a j) - u i (a i)) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hc1 : ContinuousAt (fun δ : ℝ => (1 - δ ^ L) * (M - u i (punProf u j))) 1 := by
        fun_prop
      have hc2 : ContinuousAt (fun δ : ℝ => δ ^ L * (u i (a j) - u i (a i))) 1 := by fun_prop
      refine (ContinuousAt.eventually_lt hc1 hc2 ?_).mono fun _ h _ => h
      have := hji i j (Ne.symm hij)
      simp only [one_pow, sub_self, zero_mul, one_mul]
      linarith
  obtain ⟨δ₀, hδ₀1, hδ₀0, hP⟩ := exists_lt_one_of_eventually (e1.and e2)
  refine ⟨δ₀, hδ₀1, hδ₀0, fun δ hδ hδ1 => ⟨(hP δ hδ hδ1).1, fun i j hij => ?_⟩⟩
  exact (rw_cond2_iff (by linarith) hδ1 L _ _ _ _).2 ((hP δ hδ hδ1).2 i j hij)

/-! ## Proposition 151.1 -/

/-- **Proposition 151.1** (O&R, p. 151; machine form, the proof of pp. 151-152). Let `a*` be a
strictly enforceable outcome of a finite game and `(a(i))` strictly enforceable outcomes with
`a* ≻ᵢ a(i)` and `a(j) ≻ᵢ a(i)` for all `j ≠ i` (`uᵢ(a*) > uᵢ(a(i))`, `uᵢ(a(j)) > uᵢ(a(i))`), and
let `M` be an upper bound on the payoffs. Then for some `L ≥ 1` there is `δ̲ < 1` such that for
every `δ ∈ (δ̲, 1)` the profile in which every player uses the machine `rwMachine` (states
`C(j)`, `P(j, t)`) is a subgame perfect equilibrium of the δ-discounted repeated game that
generates the path `aᵗ = a*` for all `t`; `L` and `δ̲` satisfy the conditions of p. 152. -/
theorem proposition_151_1_machine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (ha0 : IsStrictlyEnforceableOutcome u a0) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (h0i : ∀ i, u i (a i) < u i a0) (hji : ∀ i j, j ≠ i → u i (a i) < u i (a j)) {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      (∀ i, (rwMachine u a0 a L i).Executes (rwProfile u a0 a L i)) ∧
      IsSPE (discPrefers δ) u (rwProfile u a0 a L) ∧
      outcome (rwProfile u a0 a L) = fun _ => a0 := by
  obtain ⟨⟨L, hL1, hL⟩, hδ⟩ := claim_8_8_c u a0 a ha0 ha hji M
  obtain ⟨δ₀, hδ₀1, hδ₀0, hP⟩ := hδ L hL
  refine ⟨L, hL1, δ₀, hδ₀1, fun δ hδ hδ1 => ⟨rwMachine_executes u a0 a L,
    rwProfile_isSPE hL1 (by linarith) hδ1 hM (fun i => ha i i) (fun i => (h0i i).le)
      (fun i j hj => (hji i j hj).le) (fun i c => ?_) (fun i j hij => ?_),
    outcome_rwProfile u a0 a L⟩⟩
  · exact ((rw_cond1_iff hδ1 L _ _ _).1 ((hP δ hδ hδ1).1 i c)).le
  · exact ((rw_cond2_iff (by linarith) hδ1 L _ _ _ _).1 ((hP δ hδ hδ1).2 i j hij)).le

/-- **Proposition 151.1** (O&R, p. 151; perfect folk theorem for the discounting criterion). Let
`a*` be a strictly enforceable outcome of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` and suppose there is a
collection `(a(i))_{i ∈ N}` of strictly enforceable outcomes with `a* ≻ᵢ a(i)` and `a(j) ≻ᵢ a(i)`
for every `i` and every `j ≠ i`. Then there is `δ̲ < 1` such that for all `δ ∈ (δ̲, 1)` some
subgame perfect equilibrium of the δ-discounted infinitely repeated game generates the path
`(aᵗ)` with `aᵗ = a*` for all `t`. -/
theorem proposition_151_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (ha0 : IsStrictlyEnforceableOutcome u a0) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (h0i : ∀ i, u i (a i) < u i a0) (hji : ∀ i j, j ≠ i → u i (a i) < u i (a j)) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = fun _ => a0 := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨L, -, δ₀, hδ₀, h⟩ := proposition_151_1_machine u a0 a ha0 ha h0i hji (M := M)
    fun i b => (abs_le.1 (hM i b)).2
  exact ⟨δ₀, hδ₀, fun δ hδ hδ1 => ⟨_, (h δ hδ hδ1).2⟩⟩

/-! ## Claim 8.9 (a): after a deviation, play depends only on the deviant -/

/-- **Claim** (O&R, §8.9, p. 153). In the equilibrium of Proposition 151.1, when a player `k`
deviates alone after any history `h` (in any state other than a punishment of `k` himself), the
subsequent sequence of action profiles depends only on the identity of the deviant: it is the
path the machines generate from `P(k, L)`, whatever the history that preceded the deviation. -/
theorem claim_8_9_a [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A) {k : ι}
    (hk : ∀ n, rwState u a0 a L h ≠ .inr (k, n)) {x : Profile A}
    (hxk : x k ≠ play (rwProfile u a0 a L) h k)
    (hx : ∀ l, l ≠ k → x l = play (rwProfile u a0 a L) h l) :
    pathFrom (rwProfile u a0 a L) (h ++ [x]) =
      fun t => rwOutP u a0 a (rwDec^[t] (.inr (k, L - 1))) := by
  have hxe : x = Function.update (rwOutP u a0 a (rwState u a0 a L h)) k (x k) := by
    funext l
    by_cases hl : l = k
    · subst hl
      simp
    · rw [Function.update_of_ne hl, hx l hl]
      rfl
  funext t
  rw [pathFrom_rwProfile, rwState_append_singleton, hxe, rwTrans_dev u a0 a L hk hxk]

/-- In the equilibrium of Proposition 151.1 a deviation of the punished player `k` during his own
punishment `P(k, t)` is ignored by the transitions (bullet "From `P(j, t)`" of p. 152): the
subsequent play is the same as if he had not deviated. -/
theorem claim_8_9_a_self [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A) {k : ι}
    {n : ℕ} (hk : rwState u a0 a L h = .inr (k, n)) (b : A k) :
    pathFrom (rwProfile u a0 a L) (h ++ [Function.update (play (rwProfile u a0 a L) h) k b]) =
      pathFrom (rwProfile u a0 a L) (h ++ [play (rwProfile u a0 a L) h]) := by
  funext t
  rw [pathFrom_rwProfile, pathFrom_rwProfile, rwState_append_singleton,
    rwState_append_singleton, play_rwProfile, hk, rwTrans_self_punish, rwTrans_conform]

/-! ## The Prisoner's Dilemma: grim trigger and always-defect

Claims 8.1 (b), 8.2 (b) (discounting half) and notes (b). -/

/-- The grim profile of the repeated Prisoner's Dilemma: both players use `grimStrategy`
(Example 141.1). -/
def grimProfile : RProfile (fun _ : Fin 2 => Fin 2) := fun _ => grimStrategy

/-- The profile in which both players choose `D` after every history. -/
def allDProfile : RProfile (fun _ : Fin 2 => Fin 2) := fun _ _ => 1

/-- A history is cooperative if `(C, C)` was played in every period. -/
def PDCoop (h : RHist (fun _ : Fin 2 => Fin 2)) : Prop := ∀ a ∈ h, a = prof2 0 0

theorem pdCoop_append (h : RHist (fun _ : Fin 2 => Fin 2)) (x : PDOutcome) :
    PDCoop (h ++ [x]) ↔ PDCoop h ∧ x = prof2 0 0 := by
  unfold PDCoop
  rw [List.forall_mem_append]
  simp

theorem play_grimProfile_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : PDCoop h) :
    play grimProfile h = prof2 0 0 := by
  funext i
  simp only [play, grimProfile, grimStrategy]
  split_ifs with h'
  · fin_cases i <;> rfl
  · exact absurd hc h'

theorem play_grimProfile_not_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : ¬ PDCoop h) :
    play grimProfile h = prof2 1 1 := by
  funext i
  have hc' : ¬ ∀ a ∈ h, a = prof2 0 0 := hc
  fin_cases i <;> simp only [play, grimProfile, grimStrategy, hc', ↓reduceIte] <;> rfl

/-- Along a cooperative history the grim profile plays `(C, C)` forever. -/
theorem pathFrom_grimProfile_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : PDCoop h) (t : ℕ) :
    pathFrom grimProfile h t = prof2 0 0 := by
  induction t generalizing h with
  | zero => exact play_grimProfile_coop hc
  | succ t ih =>
    rw [pathFrom_succ]
    exact ih ((pdCoop_append _ _).2 ⟨hc, play_grimProfile_coop hc⟩)

/-- After any non-cooperative history the grim profile plays `(D, D)` forever. -/
theorem pathFrom_grimProfile_not_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : ¬ PDCoop h)
    (t : ℕ) : pathFrom grimProfile h t = prof2 1 1 := by
  induction t generalizing h with
  | zero => exact play_grimProfile_not_coop hc
  | succ t ih =>
    rw [pathFrom_succ]
    exact ih fun h' => hc ((pdCoop_append _ _).1 h').1

theorem pathFrom_allDProfile (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ) :
    pathFrom allDProfile h t = prof2 1 1 := by
  funext i
  fin_cases i <;> rfl

/-- The discounted sum of a constant stream. -/
theorem tsum_disc_const {δ c : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {v : ℕ → ℝ} (hv : ∀ n, v n = c) :
    ∑' n, δ ^ n * v n = c * (1 - δ)⁻¹ := by
  simp only [hv]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, mul_comm]

theorem pdU_cc (i : Fin 2) : pdU i (prof2 0 0) = 3 := by
  fin_cases i <;> simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

theorem pdU_dd (i : Fin 2) : pdU i (prof2 1 1) = 1 := by
  fin_cases i <;> simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- A lone defection from `(C, C)` yields `4`. -/
theorem pdU_update_cc (i a : Fin 2) (ha : a ≠ 0) :
    pdU i (Function.update (prof2 0 0 : PDOutcome) i a) = 4 := by
  obtain rfl : a = 1 := by fin_cases a <;> simp_all
  fin_cases i
  · change pdU 0 (Function.update (prof2 0 0 : PDOutcome) 0 1) = 4
    rw [show Function.update (prof2 0 0 : PDOutcome) 0 1 = prof2 1 0 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · change pdU 1 (Function.update (prof2 0 0 : PDOutcome) 1 1) = 4
    rw [show Function.update (prof2 0 0 : PDOutcome) 1 1 = prof2 0 1 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- Against `D`, any action yields at most `1`. -/
theorem pdU_update_dd_le (i a : Fin 2) :
    pdU i (Function.update (prof2 1 1 : PDOutcome) i a) ≤ 1 := by
  fin_cases i <;> fin_cases a
  · change pdU 0 (Function.update (prof2 1 1 : PDOutcome) 0 0) ≤ 1
    rw [show Function.update (prof2 1 1 : PDOutcome) 0 0 = prof2 0 1 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · change pdU 0 (Function.update (prof2 1 1 : PDOutcome) 0 1) ≤ 1
    have hx : Function.update (prof2 1 1 : PDOutcome) 0 1 = prof2 1 1 :=
      Function.update_eq_self_iff.2 rfl
    simp only [hx, pdU_dd, le_refl]
  · change pdU 1 (Function.update (prof2 1 1 : PDOutcome) 1 0) ≤ 1
    rw [show Function.update (prof2 1 1 : PDOutcome) 1 0 = prof2 1 0 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · change pdU 1 (Function.update (prof2 1 1 : PDOutcome) 1 1) ≤ 1
    have hx : Function.update (prof2 1 1 : PDOutcome) 1 1 = prof2 1 1 :=
      Function.update_eq_self_iff.2 rfl
    simp only [hx, pdU_dd, le_refl]

theorem tsum_grimProfile_coop {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : PDCoop h) (i : Fin 2) :
    ∑' n, δ ^ n * stream pdU grimProfile h i n = 3 * (1 - δ)⁻¹ :=
  tsum_disc_const h0 h1 fun n => by rw [stream, pathFrom_grimProfile_coop hc, pdU_cc]

theorem tsum_grimProfile_not_coop {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : ¬ PDCoop h) (i : Fin 2) :
    ∑' n, δ ^ n * stream pdU grimProfile h i n = 1 * (1 - δ)⁻¹ :=
  tsum_disc_const h0 h1 fun n => by rw [stream, pathFrom_grimProfile_not_coop hc, pdU_dd]

theorem pdCoop_nil : PDCoop ([] : RHist (fun _ : Fin 2 => Fin 2)) := by
  simp [PDCoop]

/-- **Claim** (O&R, §8.1, p. 133; precise kernel). In the δ-discounted infinitely repeated
Prisoner's Dilemma of Figure 134.1, "`(C, C)` in every period is stable if each player believes
that a defection will terminate the cooperation": the grim profile (both players use the grim
strategy of Example 141.1) is a subgame perfect equilibrium iff `δ ≥ 1/3`
(`3/(1 − δ) ≥ 4 + δ/(1 − δ)`). -/
theorem claim_8_1_b {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU grimProfile ↔ 1 / 3 ≤ δ := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite pdU
  rw [lemma_153_1_value hB h0 h1]
  have hK : (1 - δ) * (1 - δ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hKpos : 0 < (1 - δ)⁻¹ := inv_pos.2 (by linarith)
  constructor
  · intro H
    have := H [] 0 1
    have hnc : ¬ PDCoop ([] ++ [Function.update (prof2 0 0 : PDOutcome) 0 1]) := by
      rw [pdCoop_append]
      intro h
      have := congrFun h.2 0
      simp at this
    rw [play_grimProfile_coop pdCoop_nil, tsum_grimProfile_not_coop h0 h1 hnc,
      tsum_grimProfile_coop h0 h1 pdCoop_nil, pdU_update_cc 0 1 (by decide)] at this
    nlinarith
  · intro hδ h i a
    by_cases hc : PDCoop h
    · rw [play_grimProfile_coop hc, tsum_grimProfile_coop h0 h1 hc]
      by_cases ha : a = 0
      · subst ha
        have hx : Function.update (prof2 0 0 : PDOutcome) i 0 = prof2 0 0 :=
          Function.update_eq_self_iff.2 (by fin_cases i <;> rfl)
        rw [hx, tsum_grimProfile_coop h0 h1 ((pdCoop_append _ _).2 ⟨hc, rfl⟩), pdU_cc]
        nlinarith
      · have hnc : ¬ PDCoop (h ++ [Function.update (prof2 0 0 : PDOutcome) i a]) := by
          intro h'
          have := congrFun ((pdCoop_append _ _).1 h').2 i
          fin_cases i <;> simp_all
        rw [tsum_grimProfile_not_coop h0 h1 hnc, pdU_update_cc i a ha]
        nlinarith
    · have hnc : ¬ PDCoop (h ++ [Function.update (play grimProfile h) i a]) :=
        fun h' => hc ((pdCoop_append _ _).1 h').1
      rw [tsum_grimProfile_not_coop h0 h1 hnc, tsum_grimProfile_not_coop h0 h1 hc,
        play_grimProfile_not_coop hc]
      have := pdU_update_dd_le i a
      nlinarith

/-- **Claim** (O&R, §8.2, pp. 134-135; discounting half of the precise kernel, the limit of means
half is `claim_8_2_b`). In the δ-discounted infinitely repeated Prisoner's Dilemma with
`δ ≥ 1/3`, `(3, 3)` is a subgame perfect equilibrium payoff profile (of the grim profile). -/
theorem claim_8_2_b_disc {δ : ℝ} (hδ : 1 / 3 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU grimProfile ∧ ∀ i, discValue δ pdU grimProfile i = 3 := by
  have h0 : 0 ≤ δ := by linarith
  refine ⟨(claim_8_1_b h0 h1).2 hδ, fun i => ?_⟩
  rw [discValue, discPayoff, tsum_grimProfile_coop h0 h1 pdCoop_nil]
  field_simp [(sub_pos.2 h1).ne']

theorem play_allDProfile (h : RHist (fun _ : Fin 2 => Fin 2)) :
    play allDProfile h = prof2 1 1 := by
  funext i
  fin_cases i <;> rfl

/-- Always defecting is a subgame perfect equilibrium of the δ-discounted repeated Prisoner's
Dilemma, for every `δ ∈ [0, 1)`. -/
theorem allDProfile_isSPE {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU allDProfile := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite pdU
  rw [lemma_153_1_value hB h0 h1]
  intro h i a
  have hs : ∀ g, ∑' n, δ ^ n * stream pdU allDProfile g i n = 1 * (1 - δ)⁻¹ := fun g =>
    tsum_disc_const h0 h1 fun n => by rw [stream, pathFrom_allDProfile, pdU_dd]
  have hK : (1 - δ) * (1 - δ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hKpos : 0 < (1 - δ)⁻¹ := inv_pos.2 (by linarith)
  rw [hs, hs, play_allDProfile]
  have := pdU_update_dd_le i a
  nlinarith

/-- In the Prisoner's Dilemma `(C, C)` is efficient: no outcome gives both players at least
`3` except `(C, C)` itself. -/
theorem pd_cc_efficient (b : PDOutcome) (hb : ∀ i, pdU i (prof2 0 0) ≤ pdU i b) :
    b = prof2 0 0 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
  have h0 := hb 0
  have h1 := hb 1
  revert h0 h1
  fin_cases x <;> fin_cases y <;>
    norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- **Claim** (O&R, Notes, p. 161; precise kernel). "Equilibria of repeated games are not all
efficient; further, the outcome generated by an equilibrium after a deviation may not be
efficient even if the outcome in the absence of any deviation is efficient." In the δ-discounted
repeated Prisoner's Dilemma: (a) for every `δ ∈ [0, 1)` always defecting is a subgame perfect
equilibrium whose path `(D, D), (D, D), …` is inefficient (both players prefer `(C, C)`); (b) for
`δ ∈ [1/3, 1)` the grim profile is a subgame perfect equilibrium whose path is the efficient
`(C, C), (C, C), …` but after any deviation the path is the inefficient `(D, D), (D, D), …`. -/
theorem claim_8_notes_b :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → IsSPE (discPrefers δ) pdU allDProfile ∧
      outcome allDProfile = fun _ => prof2 1 1) ∧
    (∀ i, pdU i (prof2 1 1) < pdU i (prof2 0 0)) ∧
    (∀ b : PDOutcome, (∀ i, pdU i (prof2 0 0) ≤ pdU i b) → b = prof2 0 0) ∧
    ∀ δ : ℝ, 1 / 3 ≤ δ → δ < 1 → IsSPE (discPrefers δ) pdU grimProfile ∧
      outcome grimProfile = (fun _ => prof2 0 0) ∧
      ∀ h, ¬ PDCoop h → ∀ t, pathFrom grimProfile h t = prof2 1 1 := by
  refine ⟨fun δ h0 h1 => ⟨allDProfile_isSPE h0 h1, funext fun t => pathFrom_allDProfile [] t⟩,
    fun i => by rw [pdU_dd, pdU_cc]; norm_num, pd_cc_efficient, fun δ hδ h1 => ⟨?_, ?_, ?_⟩⟩
  · exact (claim_8_1_b (by linarith) h1).2 hδ
  · exact funext fun t => pathFrom_grimProfile_coop pdCoop_nil t
  · exact fun h hc t => pathFrom_grimProfile_not_coop hc t

/-! ## Exercise 152.1: a three-player game with infinite action sets -/

/-- The action sets of Exercise 152.1: `Aᵢ = [0, 1]` (infinite). -/
abbrev ExrA : Fin 3 → Type := fun _ => Set.Icc (0 : ℝ) 1

/-- The common payoff of Exercise 152.1: `a₁a₂a₃ + (1 − a₁)(1 − a₂)(1 − a₃)`. -/
def exrF (a : Profile ExrA) : ℝ :=
  (a 0 : ℝ) * a 1 * a 2 + (1 - (a 0 : ℝ)) * (1 - (a 1 : ℝ)) * (1 - (a 2 : ℝ))

/-- The payoff functions of Exercise 152.1 (the same for every player). -/
def exrU : Fin 3 → Profile ExrA → ℝ := fun _ => exrF

/-- The action `0 ∈ [0, 1]`. -/
def exrZero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

/-- The action `1 ∈ [0, 1]`. -/
def exrOne : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

theorem exrF_nonneg (a : Profile ExrA) : 0 ≤ exrF a := by
  have h0 := (a 0).2
  have h1 := (a 1).2
  have h2 := (a 2).2
  unfold exrF
  refine add_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h2.1)
    (mul_nonneg (mul_nonneg ?_ ?_) ?_) <;> linarith [h0.2, h1.2, h2.2]

theorem exrF_le_one (a : Profile ExrA) : exrF a ≤ 1 := by
  have h0 := (a 0).2
  have h1 := (a 1).2
  have h2 := (a 2).2
  unfold exrF
  have hyz : (a 1 : ℝ) * a 2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hyz' : (1 - (a 1 : ℝ)) * (1 - (a 2 : ℝ)) ≤ 1 := by
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  nlinarith [mul_le_mul_of_nonneg_left hyz h0.1,
    mul_le_mul_of_nonneg_left hyz' (by linarith [h0.2] : (0 : ℝ) ≤ 1 - a 0)]

theorem exrU_abs_le (i : Fin 3) (a : Profile ExrA) : |exrU i a| ≤ 1 :=
  abs_le.2 ⟨by have := exrF_nonneg a; change -1 ≤ exrF a; linarith, exrF_le_one a⟩

theorem exrF_update_zero (x : Profile ExrA) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update x 0 b) =
      (b : ℝ) * x 1 * x 2 + (1 - (b : ℝ)) * (1 - (x 1 : ℝ)) * (1 - (x 2 : ℝ)) := by
  rw [exrF, Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]

theorem exrF_update_one (x : Profile ExrA) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update x 1 b) =
      (x 0 : ℝ) * b * x 2 + (1 - (x 0 : ℝ)) * (1 - (b : ℝ)) * (1 - (x 2 : ℝ)) := by
  rw [exrF, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]

theorem exrF_update_two (x : Profile ExrA) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update x 2 b) =
      (x 0 : ℝ) * x 1 * b + (1 - (x 0 : ℝ)) * (1 - (x 1 : ℝ)) * (1 - (b : ℝ)) := by
  rw [exrF, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]

/-- The punishment of player `i` in Exercise 152.1: the next player (mod 3) chooses `0`, the
other `1`; then `i`'s payoff is `0` whatever he does. -/
def exrPun (i : Fin 3) : Profile ExrA := fun k => if k = i + 1 then exrZero else exrOne

theorem exrF_update_exrPun (i : Fin 3) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update (exrPun i) i b) = 0 := by
  fin_cases i
  · change exrF (Function.update (exrPun 0) 0 b) = 0
    rw [exrF_update_zero]
    simp [exrPun, exrZero, exrOne]
  · change exrF (Function.update (exrPun 1) 1 b) = 0
    rw [exrF_update_one]
    simp [exrPun, exrZero, exrOne]
  · change exrF (Function.update (exrPun 2) 2 b) = 0
    rw [exrF_update_two]
    simp [exrPun, exrZero, exrOne]

/-- In Exercise 152.1 every player's minmax payoff is `vᵢ = 0`. -/
theorem exr_minimaxValue (i : Fin 3) : minimaxValue exrU i = 0 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨exrZero⟩
  have hne : Nonempty (Profile ExrA) := ⟨fun _ => exrZero⟩
  refine le_antisymm ?_ (le_ciInf fun x => ?_)
  · refine (minimaxValue_le_bestReplyValue exrU_abs_le i (exrPun i)).trans (le_of_eq ?_)
    change (⨆ b, exrF (Function.update (exrPun i) i b)) = 0
    simp only [exrF_update_exrPun, ciSup_const]
  · have := le_bestReplyValue exrU_abs_le i x (x i)
    rw [Function.update_eq_self] at this
    exact (exrF_nonneg x).trans this

/-- The profile `(x, 1, 1)`, whose common payoff is `x`. -/
def exrProf (x : Set.Icc (0 : ℝ) 1) : Profile ExrA := fun k => if k = 0 then x else exrOne

theorem exrF_exrProf (x : Set.Icc (0 : ℝ) 1) : exrF (exrProf x) = x := by
  simp [exrF, exrProf, exrOne]

/-- **Exercise 152.1 (a)** (O&R, pp. 152-153). In the game of Exercise 152.1 every minmax payoff
is `vᵢ = 0`, so the enforceable payoff profiles are `{(x, x, x) : x ∈ [0, 1]}` (all payoff profiles
of the game) and the strictly enforceable ones are those with `x ∈ (0, 1]`. -/
theorem exercise_152_1_a :
    (∀ i, minimaxValue exrU i = 0) ∧
    {w | IsPayoffProfile exrU w ∧ IsEnforceable exrU w} =
      {w | ∃ x ∈ Set.Icc (0 : ℝ) 1, w = fun _ => x} ∧
    {w | IsPayoffProfile exrU w ∧ IsStrictlyEnforceable exrU w} =
      {w | ∃ x ∈ Set.Ioc (0 : ℝ) 1, w = fun _ => x} := by
  refine ⟨exr_minimaxValue, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨⟨a, rfl⟩, -⟩
      exact ⟨exrF a, ⟨exrF_nonneg a, exrF_le_one a⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨exrProf ⟨x, hx⟩, funext fun _ => (exrF_exrProf ⟨x, hx⟩).symm⟩, fun i => ?_⟩
      rw [exr_minimaxValue]
      exact hx.1
  · ext w
    constructor
    · rintro ⟨⟨a, rfl⟩, he⟩
      have := he 0
      rw [exr_minimaxValue] at this
      exact ⟨exrF a, ⟨this, exrF_le_one a⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨exrProf ⟨x, Set.Ioc_subset_Icc_self hx⟩,
        funext fun _ => (exrF_exrProf ⟨x, Set.Ioc_subset_Icc_self hx⟩).symm⟩, fun i => ?_⟩
      rw [exr_minimaxValue]
      exact hx.1

/-- In every action profile of Exercise 152.1 some player can secure at least `1/4` by a change
of his action: two of the three actions lie on the same side of `1/2`. -/
theorem exr_dev (x : Profile ExrA) : ∃ d : Fin 3, ∃ b, 1 / 4 ≤ exrF (Function.update x d b) := by
  have h0 := (x 0).2
  have h1 := (x 1).2
  have h2 := (x 2).2
  rcases le_total (x 1 : ℝ) (1 / 2) with hy | hy <;>
    rcases le_total (x 2 : ℝ) (1 / 2) with hz | hz
  · refine ⟨0, exrZero, ?_⟩
    rw [exrF_update_zero]
    simp only [exrZero]
    nlinarith
  · rcases le_total (x 0 : ℝ) (1 / 2) with hx | hx
    · refine ⟨2, exrZero, ?_⟩
      rw [exrF_update_two]
      simp only [exrZero]
      nlinarith
    · refine ⟨1, exrOne, ?_⟩
      rw [exrF_update_one]
      simp only [exrOne]
      nlinarith
  · rcases le_total (x 0 : ℝ) (1 / 2) with hx | hx
    · refine ⟨1, exrZero, ?_⟩
      rw [exrF_update_one]
      simp only [exrZero]
      nlinarith
    · refine ⟨2, exrOne, ?_⟩
      rw [exrF_update_two]
      simp only [exrOne]
      nlinarith
  · refine ⟨0, exrOne, ?_⟩
    rw [exrF_update_zero]
    simp only [exrOne]
    nlinarith

/-- **Exercise 152.1 (b)** (O&R, p. 153). For any discount factor `δ` (the book: `δ ∈ (0, 1)`;
the proof also covers `δ = 0`) the payoff of any player in any subgame perfect equilibrium of the
δ-discounted repeated game of Exercise 152.1 is at least `1/4` — after every history. The action
sets are infinite. -/
theorem exercise_152_1_b {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile ExrA)
    (hs : IsSPE (discPrefers δ) exrU s) (h : RHist ExrA) (i : Fin 3) :
    1 / 4 ≤ discPayoff δ (stream exrU s h i) := by
  have hos := (lemma_153_1_value exrU_abs_le h0 h1 s).1 hs
  set W : RHist ExrA → ℝ := fun g => discPayoff δ (stream exrU s g 0) with hW
  have hWi : ∀ g j, discPayoff δ (stream exrU s g j) = W g := fun _ _ => rfl
  have hbd : ∀ g, 0 ≤ W g := fun g =>
    le_discPayoff h0 h1 (boundedStream_stream exrU_abs_le s g 0) fun t => exrF_nonneg _
  have hB : BddBelow (Set.range W) := ⟨0, fun _ ⟨g, hg⟩ => hg ▸ hbd g⟩
  set m := ⨅ g, W g with hm
  have hpos : 0 < 1 - δ := by linarith
  have key : ∀ g, (1 - δ) / 4 + δ * m ≤ W g := by
    intro g
    obtain ⟨d, b, hb⟩ := exr_dev (play s g)
    have hd := hos g d b
    have e1 : (1 - δ) * ∑' n, δ ^ n * stream exrU s g d n = W g := (hWi g d).symm.trans rfl
    have e2 : (1 - δ) * ∑' n, δ ^ n * stream exrU s (g ++ [Function.update (play s g) d b]) d n =
        W (g ++ [Function.update (play s g) d b]) := rfl
    have hm' : m ≤ W (g ++ [Function.update (play s g) d b]) := ciInf_le hB _
    have hb' : 1 / 4 ≤ exrU d (Function.update (play s g) d b) := hb
    nlinarith [mul_le_mul_of_nonneg_left hd hpos.le]
  have hm4 : (1 - δ) / 4 + δ * m ≤ m := le_ciInf key
  have hm4' : 1 / 4 ≤ m := by nlinarith
  rw [hWi]
  exact hm4'.trans (ciInf_le hB h)

/-- The outcome `a* = (9/10, 1/10, 1/2)` of Exercise 152.1 (common payoff `9/100`). -/
noncomputable def exrStar : Profile ExrA :=
  fun k => if k = 0 then ⟨9 / 10, by norm_num⟩ else if k = 1 then ⟨1 / 10, by norm_num⟩
    else ⟨1 / 2, by norm_num⟩

theorem exrF_exrStar : exrF exrStar = 9 / 100 := by
  simp [exrF, exrStar]
  norm_num

/-- **Exercise 152.1 (c)** (O&R, p. 153). Reconciliation with Proposition 151.1: (i) no family
`(a(i))` satisfies the hypothesis `a(j) ≻ᵢ a(i)` for `j ≠ i` (the payoffs are common, so
`a(1) ≻₀ a(0)` and `a(0) ≻₁ a(1)` contradict each other); (ii) the outcome
`a* = (9/10, 1/10, 1/2)` is strictly enforceable (payoff `9/100 > 0 = vᵢ`) but, by (b), for no
`δ ∈ [0, 1)` is the path `(a*, a*, …)` generated by a subgame perfect equilibrium; so the
conclusion of Proposition 151.1 fails for `a*` and the proposition's extra hypothesis cannot be
dropped. -/
theorem exercise_152_1_c :
    (∀ a : Fin 3 → Profile ExrA, ¬ ∀ i j, j ≠ i → exrU i (a i) < exrU i (a j)) ∧
    IsStrictlyEnforceableOutcome exrU exrStar ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ¬ ∃ s : RProfile ExrA, IsSPE (discPrefers δ) exrU s ∧ outcome s = fun _ => exrStar) ∧
    ¬ ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      ∃ s : RProfile ExrA, IsSPE (discPrefers δ) exrU s ∧ outcome s = fun _ => exrStar := by
  have hno : ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ¬ ∃ s : RProfile ExrA, IsSPE (discPrefers δ) exrU s ∧ outcome s = fun _ => exrStar := by
    rintro δ h0 h1 ⟨s, hs, ho⟩
    have hb := exercise_152_1_b h0 h1 s hs [] 0
    have : stream exrU s [] 0 = fun _ => exrF exrStar := by
      funext t
      change exrU 0 (outcome s t) = _
      rw [ho]
      rfl
    rw [this, discPayoff_const h0 h1, exrF_exrStar] at hb
    norm_num at hb
  refine ⟨fun a h => ?_, fun i => ?_, hno, ?_⟩
  · have h01 := h 0 1 (by decide)
    have h10 := h 1 0 (by decide)
    exact absurd (h01.trans h10) (lt_irrefl _)
  · rw [exr_minimaxValue]
    change 0 < exrF exrStar
    rw [exrF_exrStar]
    norm_num
  · rintro ⟨δ₀, hδ₀, H⟩
    have hδ : max δ₀ 0 < (max δ₀ 0 + 1) / 2 := by
      have := max_lt hδ₀ (show (0 : ℝ) < 1 by norm_num)
      linarith
    exact hno ((max δ₀ 0 + 1) / 2) (by positivity)
      (by have := max_lt hδ₀ (show (0 : ℝ) < 1 by norm_num); linarith)
      (H _ (lt_of_le_of_lt (le_max_left _ _) hδ)
        (by have := max_lt hδ₀ (show (0 : ℝ) < 1 by norm_num); linarith))

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The structure of subgame perfect equilibria under discounting (penal codes)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.9 "The Structure of Subgame
Perfect Equilibria Under the Discounting Criterion" (pp. 153-154): Lemma 153.3, the minimal
subgame perfect equilibrium payoffs `m(i)` (claim 8.9 (c)) and Proposition 154.1 (Abreu's simple
strategies). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`. (Lemma 153.1 and Exercise
153.2 are in `ORRepeatedGames.PerfectFolkDiscounting`, claim 8.9 (d) in
`ORRepeatedGames.RepeatedGame`.)

## Lemma 153.3 (finite action sets)
With finitely many players and finite (discrete) action sets, strategy profiles form the compact
product space `∏ᵢ ∏ₕ Aᵢ`. Every period's payoff after a fixed history is locally constant in the
profile (`pc_eventually_histFrom_eq`, `pc_continuous_stream`), so discounted sums are continuous
(`pc_continuous_disc`, uniform convergence), the set of subgame perfect equilibria is closed
(`pc_isClosed_isSPE`) hence compact (`pc_isCompact_isSPE`), and its image under the continuous
payoff map is compact: `lemma_153_3_isCompact`, `lemma_153_3_isClosed`, `lemma_153_3` (the
sequential form of the book). `IsSPEPayoff δ u w` says `w` is a subgame perfect equilibrium
payoff profile. This replaces the book's diagonal construction, whose step "the limiting payoff
profile of the subsequence is the same" fails for infinite action sets.

## Lemma 153.3 (compact action sets, continuous payoffs)
The strategy-space argument fails for infinite action sets, so we work with outcome PATHS in the
compact space `ℕ → ∏ᵢ Aᵢ` (Abreu's penal codes). `PCSupported u δ v p`: no one-period deviation
from `p` pays against punishment values `v`. SPE outcomes are supported by any `v` below all
equilibrium values (`pcSupported_of_isSPE`); supported paths with supported punishment paths
give a simple-strategy SPE (`pcProfile_isSPE_of_supported`); the supported set is closed
(`pcc_continuous_tail`, `pcc_isClosed_supported`). Minimising over the closure of the set of
SPE outcome paths gives the penal code (`pcc_exists_penalCode`), whence
`lemma_153_3_isCompact_compact`, `lemma_153_3_isClosed_compact`, `lemma_153_3_compact`,
`claim_8_9_c_compact` and `proposition_154_1_compact`.

## The minimal payoffs `m(i)` (claim 8.9 (c))
`claim_8_9_c` (a payoff-minimising subgame perfect equilibrium for each player), with
`claim_8_9_c_isCompact` and `claim_8_9_c_isLeast`, all assuming that a subgame perfect
equilibrium exists, which the book leaves implicit: `claim_8_9_c_no_spe` (repeated Matching
Pennies with `δ < 1/2` has no subgame perfect equilibrium in pure strategies).

## Proposition 154.1 (simple strategies)
States `PCState ι = ℕ ⊕ (ι × ℕ)` (`inl t` is `Norm_{t+1}`, `inr (j, t)` is `P(j, t + 1)`),
prescribed outcomes `pcTarget`, transitions `pcTrans`, machines `pcMachine`, profile
`pcProfile`; the path after any history (`pathFrom_pcProfile`), the outcome
(`outcome_pcProfile`), and the dependence of the post-deviation path on the deviant only
(`pathFrom_pcProfile_of_aloneDeviant`). `pcProfile_isSPE` checks one-period deviations with
Lemma 153.1 (`pc_support`: the deviation is unprofitable in the supporting equilibrium;
`pc_lower`: the punishment path gives at most every equilibrium continuation). Forms:
`proposition_154_1_given` (paths `(a(j)ᵗ)` as hypotheses; any action sets, bounded payoffs),
`proposition_154_1_iff` (Abreu's characterisation), `proposition_154_1` (finite action sets;
the paths from claim 8.9 (c)), `claim_8_9_b` (one penal code supports every equilibrium outcome)
and the instance `proposition_154_1_pd` (Prisoner's Dilemma, `1/3 ≤ δ < 1`).

Departures: `0 ≤ δ` (the book has `0 < δ`); the existence of a subgame perfect equilibrium is an
explicit hypothesis of claim 8.9 (c).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## The product topology on strategy profiles (finite action sets) -/

/-- With discrete action sets, the outcome chosen after a fixed history is locally constant in
the strategy profile (product topology over histories and players; finitely many players). -/
theorem pc_eventually_play_eq [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] (s₀ : RProfile A) (g : RHist A) :
    ∀ᶠ s in nhds s₀, play s g = play s₀ g := by
  have hev : ∀ᶠ s in nhds s₀, ∀ i, s i g = s₀ i g := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun s : RProfile A => s i g :=
      (continuous_apply g).comp (continuous_apply i)
    exact hc.continuousAt.preimage_mem_nhds (t := {s₀ i g})
      (mem_nhds_discrete.2 (Set.mem_singleton _))
  filter_upwards [hev] with s hs
  exact funext hs

/-- The history after `n` periods is locally constant in the strategy profile. -/
theorem pc_eventually_histFrom_eq [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] (s₀ : RProfile A) (h : RHist A) (n : ℕ) :
    ∀ᶠ s in nhds s₀, histFrom s h n = histFrom s₀ h n := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih, pc_eventually_play_eq s₀ (histFrom s₀ h n)] with s hs hp
    rw [histFrom_succ', histFrom_succ']
    unfold pathFrom
    rw [hs, hp]

/-- Each period's payoff after a fixed history is a continuous (locally constant) function of
the strategy profile. -/
theorem pc_continuous_stream [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] (u : ι → Profile A → ℝ) (h : RHist A) (i : ι) (n : ℕ) :
    Continuous fun s : RProfile A => stream u s h i n := by
  refine continuous_iff_continuousAt.2 fun s₀ =>
    ContinuousAt.congr (f := fun _ => stream u s₀ h i n) continuousAt_const ?_
  filter_upwards [pc_eventually_histFrom_eq s₀ h n,
    pc_eventually_play_eq s₀ (histFrom s₀ h n)] with s hs hp
  unfold stream pathFrom
  rw [hs, hp]

/-- The discounted sum of a player's payoffs after a fixed history is continuous in the strategy
profile (bounded payoffs, `0 ≤ δ < 1`; uniform convergence of the series). -/
theorem pc_continuous_disc [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {F : RProfile A → RProfile A} (hF : Continuous F) (h : RHist A)
    (i : ι) : Continuous fun s => ∑' n, δ ^ n * stream u (F s) h i n := by
  refine continuous_tsum (u := fun n => δ ^ n * M) (fun n => continuous_const.mul
    ((pc_continuous_stream u h i n).comp hF)) ((summable_geometric_of_lt_one h0 h1).mul_right M)
    fun n s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hu i _) (pow_nonneg h0 n)

/-- The discounted sum of the payoff differences between a deviation and the profile, after a
fixed history, is continuous in the strategy profile. -/
theorem pc_continuous_disc_sub [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {F G : RProfile A → RProfile A} (hF : Continuous F)
    (hG : Continuous G) (h : RHist A) (i : ι) :
    Continuous fun s => ∑' n, δ ^ n * (stream u (F s) h i n - stream u (G s) h i n) := by
  refine continuous_tsum (u := fun n => δ ^ n * (M + M)) (fun n => continuous_const.mul
    (((pc_continuous_stream u h i n).comp hF).sub ((pc_continuous_stream u h i n).comp hG)))
    ((summable_geometric_of_lt_one h0 h1).mul_right (M + M)) fun n s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hu i _) (hu i _)))
    (pow_nonneg h0 n)

/-- The set of subgame perfect equilibria of the δ-discounted repeated game is closed in the
product topology (discrete action sets). -/
theorem pc_isClosed_isSPE [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) : IsClosed {s : RProfile A | IsSPE (discPrefers δ) u s} := by
  have e : {s : RProfile A | IsSPE (discPrefers δ) u s} = ⋂ (h : RHist A) (i : ι)
      (τ : RStrategy A i), {s | ∑' n, δ ^ n *
        (stream u (Function.update s i τ) h i n - stream u s h i n) ≤ 0} := by
    ext s
    simp [IsSPE, discPrefers]
  rw [e]
  exact isClosed_iInter fun h => isClosed_iInter fun i => isClosed_iInter fun τ =>
    isClosed_le (pc_continuous_disc_sub hu h0 h1 (continuous_id.update i continuous_const)
      continuous_id h i) continuous_const

/-! ## Lemma 153.3 -/

/-- `w` is a subgame perfect equilibrium payoff profile of the δ-discounted infinitely repeated
game (O&R, p. 153): the payoff profile `((1 − δ) ∑ₜ δᵗ⁻¹ uᵢ(aᵗ))ᵢ` of some subgame perfect
equilibrium. -/
def IsSPEPayoff [DecidableEq ι] (δ : ℝ) (u : ι → Profile A → ℝ) (w : ι → ℝ) : Prop :=
  ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ ∀ i, discValue δ u s i = w i

/-- With finitely many players and finite action sets the set of subgame perfect equilibria of
the δ-discounted repeated game is compact (product topology on `∏ₕ ∏ᵢ Aᵢ`, Tychonoff). -/
theorem pc_isCompact_isSPE [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsCompact {s : RProfile A | IsSPE (discPrefers δ) u s} := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  exact (pc_isClosed_isSPE hu h0 h1).isCompact

/-- Each player's payoff in the δ-discounted game is continuous in the strategy profile. -/
theorem pc_continuous_discValue [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (i : ι) : Continuous fun s : RProfile A => discValue δ u s i :=
  continuous_const.mul (pc_continuous_disc hu h0 h1 continuous_id [] i)

/-- **Lemma 153.3** (O&R, p. 153; compactness form, finite action sets). The set of subgame
perfect equilibrium payoff profiles of the δ-discounted infinitely repeated game of a game with
finitely many players and finite action sets is compact (`0 ≤ δ < 1`). -/
theorem lemma_153_3_isCompact [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsCompact {w : ι → ℝ | IsSPEPayoff δ u w} := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  let _ : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (A i) := fun _ => ⟨rfl⟩
  have hK := (pc_isCompact_isSPE u h0 h1).image
    (continuous_pi fun i => pc_continuous_discValue hu h0 h1 i)
  convert hK using 1
  ext w
  simp only [IsSPEPayoff, Set.mem_image, funext_iff]
  rfl

/-- **Lemma 153.3** (O&R, p. 153; finite action sets). For a fixed `δ`, the limit `w*` of a
sequence `(wᵏ)` of subgame perfect equilibrium payoff profiles of the δ-discounted infinitely
repeated game is a subgame perfect equilibrium payoff profile. Proved for finitely many players
and finite action sets (the compact case with continuous payoffs is `lemma_153_3_compact`).
The proof replaces the book's diagonal construction by compactness of the set of equilibria and
continuity of the discounted payoff in the product topology. -/
theorem lemma_153_3 [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (w : ℕ → ι → ℝ) (wstar : ι → ℝ)
    (hw : ∀ k, IsSPEPayoff δ u (w k)) (hlim : Filter.Tendsto w Filter.atTop (nhds wstar)) :
    IsSPEPayoff δ u wstar :=
  (lemma_153_3_isCompact u h0 h1).isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hw)

/-- **Lemma 153.3** (O&R, p. 153; closedness form, finite action sets). The set of subgame
perfect equilibrium payoff profiles of the δ-discounted game is closed. -/
theorem lemma_153_3_isClosed [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsClosed {w : ι → ℝ | IsSPEPayoff δ u w} :=
  (lemma_153_3_isCompact u h0 h1).isClosed

/-! ## The minimal subgame perfect equilibrium payoffs `m(i)` (claim 8.9 (c)) -/

/-- **Claim** (O&R, §8.9, p. 154; closed and bounded). Player `i`'s set of subgame perfect
equilibrium payoffs in the δ-discounted game is compact (finite action sets). -/
theorem claim_8_9_c_isCompact [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (i : ι) :
    IsCompact {x : ℝ | ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ discValue δ u s i = x} := by
  have hK := (lemma_153_3_isCompact u h0 h1).image (continuous_apply i)
  convert hK using 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun j => discValue δ u s j, ⟨s, hs, fun _ => rfl⟩, rfl⟩
  · rintro ⟨w, ⟨s, hs, hw⟩, rfl⟩
    exact ⟨s, hs, hw i⟩

/-- **Claim** (O&R, §8.9, p. 154). If the δ-discounted game has a subgame perfect equilibrium
(an assumption the book leaves implicit), then each player `i`'s set of subgame perfect
equilibrium payoffs has a minimum `m(i)`, attained by some subgame perfect equilibrium (whose
outcome is the book's `(a(i)ᵗ)`). Finite action sets. -/
theorem claim_8_9_c [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s)
    (i : ι) : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
      ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' → discValue δ u s i ≤ discValue δ u s' i := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  let _ : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (A i) := fun _ => ⟨rfl⟩
  obtain ⟨s, hs, hmin⟩ := (pc_isCompact_isSPE u h0 h1).exists_isMinOn hne
    (pc_continuous_discValue hu h0 h1 i).continuousOn
  exact ⟨s, hs, fun s' hs' => hmin hs'⟩

/-- **Claim** (O&R, §8.9, p. 154; "it has a minimum, which we denote `m(i)`"). If a subgame
perfect equilibrium exists, player `i`'s set of subgame perfect equilibrium payoffs has a least
element `m(i)` (finite action sets). -/
theorem claim_8_9_c_isLeast [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) (i : ι) :
    ∃ m, IsLeast {x : ℝ | ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ discValue δ u s i = x}
      m := by
  obtain ⟨s, hs, hmin⟩ := claim_8_9_c u h0 h1 hne i
  exact ⟨_, ⟨s, hs, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hmin s' hs'⟩

/-! ## The existence assumption behind `m(i)`: Matching Pennies -/

/-- Matching Pennies payoffs lie in `[-1, 1]`. -/
theorem mpU_abs_le (i : Fin 2) (a : Profile (fun _ : Fin 2 => Fin 2)) : |mpU i a| ≤ 1 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁, matchingPenniesU₂]

/-- In every outcome of Matching Pennies some player gets `-1` and could get `1` by changing his
action alone. -/
theorem mpU_loser (a : Profile (fun _ : Fin 2 => Fin 2)) :
    ∃ (i : Fin 2) (b : Fin 2), mpU i a = -1 ∧ mpU i (Function.update a i b) = 1 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  fin_cases x <;> fin_cases y
  · exact ⟨1, 1, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂]⟩
  · exact ⟨0, 1, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁]⟩
  · exact ⟨0, 0, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁]⟩
  · exact ⟨1, 0, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂]⟩

/-- **Claim** (O&R, §8.9, p. 154; the implicit existence assumption of `m(i)`). A subgame perfect
equilibrium in pure strategies need not exist: in the δ-discounted infinitely repeated Matching
Pennies with `0 ≤ δ < 1/2` no strategy profile is a subgame perfect equilibrium (the loser of
the first period gains `2` by a one-period deviation and loses at most `2δ/(1 − δ) < 2` later),
so the set of subgame perfect equilibrium payoffs is empty and has no minimum. -/
theorem claim_8_9_c_no_spe {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (s : RProfile (fun _ : Fin 2 => Fin 2)) : ¬ IsSPE (discPrefers δ) mpU s := by
  intro hs
  have h1 : δ < 1 := by linarith
  rw [lemma_153_1_value mpU_abs_le h0 h1] at hs
  obtain ⟨i, b, hlose, hwin⟩ := mpU_loser (play s [])
  have key := hs [] i b
  rw [hwin] at key
  have hbd : ∀ g, BoundedStream (stream mpU s g i) := fun g => ⟨1, fun _ => mpU_abs_le i _⟩
  have hlo : ∀ g, -1 ≤ discPayoff δ (stream mpU s g i) := fun g =>
    le_discPayoff h0 h1 (hbd g) fun _ => (abs_le.1 (mpU_abs_le i _)).1
  have hhi : ∀ g, discPayoff δ (stream mpU s g i) ≤ 1 := fun g =>
    (discPayoff_mono h0 h1 (hbd g) (boundedStream_const 1)
      fun _ => (abs_le.1 (mpU_abs_le i _)).2).trans (discPayoff_const h0 h1 1).le
  have hdec := discPayoff_head h0 h1 (hbd [])
  have e0 : stream mpU s [] i 0 = -1 := hlose
  have e1 : (fun t => stream mpU s [] i (t + 1)) = stream mpU s [play s []] i := rfl
  rw [e0, e1] at hdec
  have hT : discPayoff δ (stream mpU s [] i) = (1 - δ) * ∑' n, δ ^ n * stream mpU s [] i n := rfl
  have hT' : discPayoff δ (stream mpU s ([] ++ [Function.update (play s []) i b]) i) =
      (1 - δ) * ∑' n, δ ^ n * stream mpU s ([] ++ [Function.update (play s []) i b]) i n := rfl
  have hpos : 0 < 1 - δ := by linarith
  have k2 := mul_le_mul_of_nonneg_left key hpos.le
  have l1 := mul_le_mul_of_nonneg_left (hhi [play s []]) h0
  have l2 := mul_le_mul_of_nonneg_left (hlo ([] ++ [Function.update (play s []) i b])) h0
  rw [hT'] at l2
  rw [hT] at hdec
  nlinarith

/-! ## Proposition 154.1: simple strategy profiles (penal codes) -/

/-- The states of the machine of Proposition 154.1: `inl t` is `Norm_{t+1}` and `inr (j, t)` is
`P(j, t + 1)`. -/
abbrev PCState (ι : Type*) := ℕ ⊕ (ι × ℕ)

/-- The outcome prescribed in a state: `aᵗ` in `Norm_t`, `a(j)ᵗ` in `P(j, t)`. -/
def pcTarget (p : ℕ → Profile A) (q : ι → ℕ → Profile A) : PCState ι → Profile A
  | .inl t => p t
  | .inr (j, t) => q j t

/-- The next state when nobody deviates alone: `Norm_t → Norm_{t+1}`, `P(j, t) → P(j, t + 1)`. -/
def pcNext : PCState ι → PCState ι
  | .inl t => .inl (t + 1)
  | .inr (j, t) => .inr (j, t + 1)

/-- The transition function of Proposition 154.1 (common to all players): move to `P(j, 1)` if
exactly one player `j` deviated from the prescribed outcome, otherwise to the next state. -/
noncomputable def pcTrans (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (σ : PCState ι)
    (b : Profile A) : PCState ι :=
  (aloneDeviant (pcTarget p q σ) b).elim (pcNext σ) fun j => .inr (j, 0)

/-- **The machine of Proposition 154.1** (O&R, p. 154) for player `i`: states `Norm_t`, `P(j, t)`,
initial state `Norm_1`, output `aᵗᵢ` / `a(j)ᵗᵢ`, transitions `pcTrans`. Here `p` is the outcome
path `(aᵗ)` and `q j` the path `(a(j)ᵗ)`. -/
noncomputable def pcMachine (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) :
    RMachine A i (PCState ι) where
  init := .inl 0
  out σ := pcTarget p q σ i
  trans := pcTrans p q

/-- The simple strategy profile of Proposition 154.1 (each player uses `pcMachine`). -/
noncomputable def pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) : RProfile A :=
  execProfile (pcMachine p q)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def pcState (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A) :
    PCState ι :=
  h.foldl (pcTrans p q) (.inl 0)

theorem pcMachine_state (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) (h : RHist A) :
    (pcMachine p q i).state h = pcState p q h := rfl

theorem pcProfile_apply (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) (h : RHist A) :
    pcProfile p q i h = pcTarget p q (pcState p q h) i := rfl

/-- Each machine executes its component of the simple strategy profile. -/
theorem pcMachine_executes (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) :
    (pcMachine p q i).Executes (pcProfile p q i) := fun _ => rfl

theorem play_pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A) :
    play (pcProfile p q) h = pcTarget p q (pcState p q h) := rfl

theorem pcState_append_singleton (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A)
    (b : Profile A) : pcState p q (h ++ [b]) = pcTrans p q (pcState p q h) b := by
  simp [pcState, List.foldl_append]

/-- If nobody deviates the machines move to the next state. -/
theorem pcTrans_conform (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (σ : PCState ι) :
    pcTrans p q σ (pcTarget p q σ) = pcNext σ := by
  unfold pcTrans
  rw [aloneDeviant_self]
  rfl

/-- After a lone deviation by `j` the machines move to `P(j, 1)`, whatever the current state. -/
theorem pcTrans_of_aloneDeviant (p : ℕ → Profile A) (q : ι → ℕ → Profile A) {σ : PCState ι}
    {b : Profile A} {j : ι} (hd : aloneDeviant (pcTarget p q σ) b = some j) :
    pcTrans p q σ b = .inr (j, 0) := by
  unfold pcTrans
  rw [hd]
  rfl

/-- A one-period deviation by `i` leads to `P(i, 1)`. -/
theorem pcTrans_dev [DecidableEq ι] (p : ℕ → Profile A) (q : ι → ℕ → Profile A)
    {σ : PCState ι} {i : ι} {b : A i} (hb : b ≠ pcTarget p q σ i) :
    pcTrans p q σ (Function.update (pcTarget p q σ) i b) = .inr (i, 0) :=
  pcTrans_of_aloneDeviant p q (aloneDeviant_eq_some (by rw [Function.update_self]; exact hb)
    fun _ hk => Function.update_of_ne hk _ _)

theorem pcNext_iterate_inl (t n : ℕ) : pcNext^[n] (.inl t : PCState ι) = .inl (t + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem pcNext_iterate_inr (j : ι) (t n : ℕ) :
    pcNext^[n] (.inr (j, t) : PCState ι) = .inr (j, t + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- The path after any history: the prescribed outcomes along the conforming run from the
current state. -/
theorem pathFrom_pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A) (t : ℕ) :
    pathFrom (pcProfile p q) h t = pcTarget p q (pcNext^[t] (pcState p q h)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [pathFrom_succ, ih, pcState_append_singleton, play_pcProfile, pcTrans_conform,
      Function.iterate_succ_apply]

/-- The simple strategy profile generates the path `(aᵗ)`. -/
theorem outcome_pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) :
    outcome (pcProfile p q) = p := by
  funext t
  rw [outcome, pathFrom_pcProfile]
  change pcTarget p q (pcNext^[t] (.inl 0)) = p t
  rw [pcNext_iterate_inl, zero_add]
  rfl

/-- The feature of the simple strategies stressed on p. 153: after a lone deviation by `j`, from
any state, the subsequent sequence of outcomes is `(a(j)ᵗ)`; it depends only on the identity of
the deviant, not on the history that preceded the deviation. -/
theorem pathFrom_pcProfile_of_aloneDeviant (p : ℕ → Profile A) (q : ι → ℕ → Profile A)
    (h : RHist A) {b : Profile A} {j : ι}
    (hd : aloneDeviant (pcTarget p q (pcState p q h)) b = some j) :
    pathFrom (pcProfile p q) (h ++ [b]) = q j := by
  funext t
  rw [pathFrom_pcProfile, pcState_append_singleton, pcTrans_of_aloneDeviant p q hd,
    pcNext_iterate_inr, zero_add]
  rfl

/-! ### The one-deviation check -/

/-- The path of `s` after its own first `t` periods is its outcome path from period `t` on. -/
theorem pathFrom_histFrom (s : RProfile A) (h : RHist A) (t n : ℕ) :
    pathFrom s (histFrom s h t) n = pathFrom s h (t + n) := by
  induction t generalizing h with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih => rw [histFrom_succ, ih, show t + 1 + n = (t + n) + 1 by omega, pathFrom_succ]

/-- In a subgame perfect equilibrium `s`, at period `t` of its outcome path no player gains by a
one-period deviation (Lemma 153.1 at the history of the first `t` outcomes). -/
theorem pc_support [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {s : RProfile A} (hs : IsSPE (discPrefers δ) u s) (t : ℕ) (i : ι)
    (b : A i) :
    u i (Function.update (outcome s t) i b) + δ * ∑' n, δ ^ n *
        stream u s (histFrom s [] t ++ [Function.update (outcome s t) i b]) i n ≤
      ∑' n, δ ^ n * u i (outcome s (t + n)) := by
  have key := (lemma_153_1_value hu h0 h1 s).1 hs (histFrom s [] t) i b
  have hp : play s (histFrom s [] t) = outcome s t := rfl
  rw [hp] at key
  refine key.trans (le_of_eq (tsum_congr fun n => ?_))
  unfold stream outcome
  rw [pathFrom_histFrom]

/-- If the path `r` gives player `j` a payoff no larger than any subgame perfect equilibrium,
then it gives him no more than the continuation of any subgame perfect equilibrium after any
history (claim 8.9 (d): continuations of equilibria are equilibria). -/
theorem pc_lower [DecidableEq ι] {u : ι → Profile A → ℝ} {δ : ℝ} (h1 : δ < 1) {j : ι}
    {r : ℕ → Profile A} (hmin : ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' →
      discPayoff δ (fun n => u j (r n)) ≤ discValue δ u s' j)
    {s : RProfile A} (hs : IsSPE (discPrefers δ) u s) (g : RHist A) :
    ∑' n, δ ^ n * u j (r n) ≤ ∑' n, δ ^ n * stream u s g j n := by
  have key := hmin (cont s g) (claim_8_9_d hs g).1
  have e : discValue δ u (cont s g) j = discPayoff δ (stream u s g j) := by
    unfold discValue
    rw [stream_cont, List.append_nil]
  rw [e] at key
  unfold discPayoff at key
  exact le_of_mul_le_mul_left key (by linarith)

/-- The value of a state is the current payoff plus `δ` times the value of the next state. -/
theorem pc_tsum_head {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) (σ : PCState ι) :
    ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] σ)) =
      u i (pcTarget p q σ) + δ * ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcNext σ))) := by
  have hs := summable_disc (v := fun n => u i (pcTarget p q (pcNext^[n] σ)))
    ⟨M, fun _ => hu i _⟩ h0 h1
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, Function.iterate_zero_apply, Function.iterate_succ_apply]
  congr 1
  exact tsum_congr fun n => by rw [pow_succ]; ring

/-- **The simple strategy profile is a subgame perfect equilibrium** (Proposition 154.1, the
form with the paths `(a(j)ᵗ)` given). Bounded payoffs, `0 ≤ δ < 1`, any action sets. If `p` is
the outcome of a subgame perfect equilibrium, each `q j` is the outcome of a subgame perfect
equilibrium, and `q j` gives player `j` a payoff no larger than any subgame perfect equilibrium
does (so it is `m(j)`), then `pcProfile p q` is a subgame perfect equilibrium. -/
theorem pcProfile_isSPE [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    {q : ι → ℕ → Profile A} (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p)
    (hq : ∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = q j)
    (hmin : ∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
      discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) :
    IsSPE (discPrefers δ) u (pcProfile p q) := by
  rw [lemma_153_1_value hu h0 h1]
  intro h i b
  have hval : ∀ g : RHist A, ∑' n, δ ^ n * stream u (pcProfile p q) g i n =
      ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q g))) :=
    fun g => tsum_congr fun n => by rw [stream, pathFrom_pcProfile]
  rw [hval, hval, play_pcProfile, pcState_append_singleton]
  have gen : ∀ σ : PCState ι, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
      ∃ t, ∀ n, pcTarget p q (pcNext^[n] σ) = outcome s (t + n) := by
    intro σ
    rcases σ with t | ⟨j, t⟩
    · obtain ⟨s, hs, rfl⟩ := hp
      exact ⟨s, hs, t, fun n => by rw [pcNext_iterate_inl]; rfl⟩
    · obtain ⟨s, hs, hsq⟩ := hq j
      exact ⟨s, hs, t, fun n => by rw [pcNext_iterate_inr, hsq]; rfl⟩
  obtain ⟨s, hs, t, hst⟩ := gen (pcState p q h)
  by_cases hb : b = pcTarget p q (pcState p q h) i
  · subst hb
    rw [Function.update_eq_self, pcTrans_conform]
    exact (pc_tsum_head hu h0 h1 p q i _).ge
  · rw [pcTrans_dev p q hb]
    have hpen : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (.inr (i, 0)))) =
        ∑' n, δ ^ n * u i (q i n) :=
      tsum_congr fun n => by rw [pcNext_iterate_inr, zero_add]; rfl
    have h00 : pcTarget p q (pcState p q h) = outcome s t := by
      simpa using hst 0
    have hrhs : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q h))) =
        ∑' n, δ ^ n * u i (outcome s (t + n)) :=
      tsum_congr fun n => by rw [hst]
    rw [hpen, hrhs, h00]
    have hsup := pc_support hu h0 h1 hs t i b
    have hlow := pc_lower h1 (hmin i) hs
      (histFrom s [] t ++ [Function.update (outcome s t) i b])
    nlinarith [mul_le_mul_of_nonneg_left hlow h0]

/-- **Proposition 154.1** (O&R, p. 154; the paths `(a(j)ᵗ)` given as hypotheses). Let `(aᵗ) = p`
be the outcome of a subgame perfect equilibrium of the δ-discounted infinitely repeated game and,
for each player `j`, let `(a(j)ᵗ) = q j` be the outcome of a subgame perfect equilibrium in which
`j`'s payoff is minimal among subgame perfect equilibria. Then the strategy profile in which each
player uses the machine `pcMachine p q` (states `Norm_t`, `P(j, t)`) is a subgame perfect
equilibrium with outcome `(aᵗ)`. Bounded payoffs and `0 ≤ δ < 1`; no finiteness is needed in
this form. -/
theorem proposition_154_1_given [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    {q : ι → ℕ → Profile A} (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p)
    (hq : ∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = q j)
    (hmin : ∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
      discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) :
    (∀ i, (pcMachine p q i).Executes (pcProfile p q i)) ∧
      IsSPE (discPrefers δ) u (pcProfile p q) ∧ outcome (pcProfile p q) = p :=
  ⟨pcMachine_executes p q, pcProfile_isSPE hu h0 h1 hp hq hmin, outcome_pcProfile p q⟩

/-- **Proposition 154.1** (O&R, p. 154; characterisation form, Abreu's penal codes). With the
paths `(a(j)ᵗ)` as in `proposition_154_1_given`, a path `(aᵗ)` is the outcome of some subgame
perfect equilibrium iff the simple strategy profile `pcProfile p q` is a subgame perfect
equilibrium (its outcome is always `(aᵗ)`). -/
theorem proposition_154_1_iff [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (p : ℕ → Profile A)
    {q : ι → ℕ → Profile A}
    (hq : ∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = q j)
    (hmin : ∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
      discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) :
    (∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) ↔
      IsSPE (discPrefers δ) u (pcProfile p q) := by
  refine ⟨fun hp => pcProfile_isSPE hu h0 h1 hp hq hmin, fun hs => ?_⟩
  exact ⟨pcProfile p q, hs, outcome_pcProfile p q⟩

/-- **Proposition 154.1** (O&R, p. 154; with Lemma 153.3, finite action sets). Let `(aᵗ)` be the
outcome of a subgame perfect equilibrium of the δ-discounted infinitely repeated game of a game
with finitely many players and finite action sets. Then there are paths `(a(j)ᵗ)`, each the
outcome of a subgame perfect equilibrium in which `j`'s payoff is the minimum `m(j)`
(claim 8.9 (c), from Lemma 153.3), such that the profile of machines `pcMachine` is a subgame
perfect equilibrium with outcome `(aᵗ)`. -/
theorem proposition_154_1 [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) :
    ∃ q : ι → ℕ → Profile A, (∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
        outcome s = q j ∧ ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' →
          discValue δ u s j ≤ discValue δ u s' j) ∧
      (∀ i, (pcMachine p q i).Executes (pcProfile p q i)) ∧
      IsSPE (discPrefers δ) u (pcProfile p q) ∧ outcome (pcProfile p q) = p := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  choose r hr hrmin using claim_8_9_c u h0 h1 (hp.imp fun _ hs => hs.1)
  exact ⟨fun j => outcome (r j), fun j => ⟨r j, hr j, rfl, hrmin j⟩,
    proposition_154_1_given hu h0 h1 hp (fun j => ⟨r j, hr j, rfl⟩) fun j s hs => hrmin j s hs⟩

/-- **Claim** (O&R, §8.9, p. 153; the precise content of the section's roadmap). For any
discount factor, if the δ-discounted game (finitely many players, finite action sets) has a
subgame perfect equilibrium, then ONE family of punishment paths `(a(j)ᵗ)` supports every
subgame perfect equilibrium outcome: a path `(aᵗ)` is a subgame perfect equilibrium outcome iff
the simple strategy profile built from it and `(a(j)ᵗ)` is a subgame perfect equilibrium. After
any lone deviation the subsequent path depends only on the deviant
(`pathFrom_pcProfile_of_aloneDeviant`). -/
theorem claim_8_9_b [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) :
    ∃ q : ι → ℕ → Profile A, ∀ p : ℕ → Profile A,
      (∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) ↔
        IsSPE (discPrefers δ) u (pcProfile p q) := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  choose r hr hrmin using claim_8_9_c u h0 h1 hne
  exact ⟨fun j => outcome (r j), fun p => proposition_154_1_iff hu h0 h1 p
    (fun j => ⟨r j, hr j, rfl⟩) fun j s hs => hrmin j s hs⟩

/-- **Proposition 154.1, an instance** (O&R, p. 154, in the Prisoner's Dilemma of Figure 134.1
with `1/3 ≤ δ < 1`). `(D, D)` forever is an equilibrium path giving each player his minimal
equilibrium payoff `1` (the minmax payoff), and `(C, C)` forever is an equilibrium path (grim
trigger, claim 8.1 (b)); so the simple strategy profile with target `(C, C)` forever and every
punishment path `(D, D)` forever is a subgame perfect equilibrium with outcome `(C, C)` forever. -/
theorem proposition_154_1_pd {δ : ℝ} (hδ : 1 / 3 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU (pcProfile (fun _ => (prof2 0 0 : PDOutcome))
        (fun (_ : Fin 2) _ => (prof2 1 1 : PDOutcome))) ∧
      outcome (pcProfile (fun _ => (prof2 0 0 : PDOutcome))
        (fun (_ : Fin 2) _ => (prof2 1 1 : PDOutcome))) = fun _ => prof2 0 0 := by
  have h0 : 0 ≤ δ := by linarith
  obtain ⟨M, hu⟩ := def_8_3_a_finite pdU
  refine (proposition_154_1_given hu h0 h1 ?_ ?_ ?_).2
  · exact ⟨grimProfile, (claim_8_1_b h0 h1).2 hδ,
      funext fun t => pathFrom_grimProfile_coop pdCoop_nil t⟩
  · exact fun _ => ⟨allDProfile, allDProfile_isSPE h0 h1, funext fun t => pathFrom_allDProfile [] t⟩
  · intro j s hs
    have hm := minimax_le_discPayoff hu h0 h1 hs [] j
    rw [(claim_8_5_i j).1.1] at hm
    simp only [pdU_dd, discPayoff_const h0 h1]
    exact hm

/-! ## Lemma 153.3 for compact action sets: outcome paths supported by punishments -/

/-- The outcome path `p` is supported by the punishment values `v` (unnormalised discounted
sums): at every period `t` no player `i` gains by a one-period deviation to `b` followed by a
continuation worth `v i` to him. -/
def PCSupported [DecidableEq ι] (u : ι → Profile A → ℝ) (δ : ℝ) (v : ι → ℝ)
    (p : ℕ → Profile A) : Prop :=
  ∀ (t : ℕ) (i : ι) (b : A i),
    u i (Function.update (p t) i b) + δ * v i ≤ ∑' n, δ ^ n * u i (p (t + n))

/-- The outcome of a subgame perfect equilibrium is supported by any punishment values `v` that
are no larger than every player's (unnormalised) value in every subgame perfect equilibrium. -/
theorem pcSupported_of_isSPE [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {v : ι → ℝ}
    (hv : ∀ i (s : RProfile A), IsSPE (discPrefers δ) u s →
      v i ≤ ∑' n, δ ^ n * u i (outcome s n))
    {s : RProfile A} (hs : IsSPE (discPrefers δ) u s) : PCSupported u δ v (outcome s) := by
  intro t i b
  have hsup := pc_support hu h0 h1 hs t i b
  have hlow := hv i _ (claim_8_9_d hs (histFrom s [] t ++
    [Function.update (outcome s t) i b])).1
  rw [(claim_8_9_d hs _).2] at hlow
  have hlow' : v i ≤ ∑' n, δ ^ n *
      stream u s (histFrom s [] t ++ [Function.update (outcome s t) i b]) i n := hlow
  nlinarith [mul_le_mul_of_nonneg_left hlow' h0]

/-- **Simple strategies from supported paths.** If the path `p` and every punishment path `q j`
are supported by the values `v`, and `q j` is worth at most `v j` to player `j`, the simple
strategy profile `pcProfile p q` of Proposition 154.1 is a subgame perfect equilibrium (bounded
payoffs, any action sets). -/
theorem pcProfile_isSPE_of_supported [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {v : ι → ℝ} {p : ℕ → Profile A}
    {q : ι → ℕ → Profile A} (hp : PCSupported u δ v p) (hq : ∀ j, PCSupported u δ v (q j))
    (hqv : ∀ j, ∑' n, δ ^ n * u j (q j n) ≤ v j) :
    IsSPE (discPrefers δ) u (pcProfile p q) := by
  rw [lemma_153_1_value hu h0 h1]
  intro h i b
  have hval : ∀ g : RHist A, ∑' n, δ ^ n * stream u (pcProfile p q) g i n =
      ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q g))) :=
    fun g => tsum_congr fun n => by rw [stream, pathFrom_pcProfile]
  rw [hval, hval, play_pcProfile, pcState_append_singleton]
  have gen : ∀ σ : PCState ι, ∃ r : ℕ → Profile A, PCSupported u δ v r ∧
      ∃ t, ∀ n, pcTarget p q (pcNext^[n] σ) = r (t + n) := by
    intro σ
    rcases σ with t | ⟨j, t⟩
    · exact ⟨p, hp, t, fun n => by rw [pcNext_iterate_inl]; rfl⟩
    · exact ⟨q j, hq j, t, fun n => by rw [pcNext_iterate_inr]; rfl⟩
  obtain ⟨r, hr, t, hrt⟩ := gen (pcState p q h)
  by_cases hb : b = pcTarget p q (pcState p q h) i
  · subst hb
    rw [Function.update_eq_self, pcTrans_conform]
    exact (pc_tsum_head hu h0 h1 p q i _).ge
  · rw [pcTrans_dev p q hb]
    have hpen : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (.inr (i, 0)))) =
        ∑' n, δ ^ n * u i (q i n) :=
      tsum_congr fun n => by rw [pcNext_iterate_inr, zero_add]; rfl
    have h00 : pcTarget p q (pcState p q h) = r t := by
      simpa using hrt 0
    have hrhs : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q h))) =
        ∑' n, δ ^ n * u i (r (t + n)) :=
      tsum_congr fun n => by rw [hrt]
    rw [hpen, hrhs, h00]
    have key := hr t i b
    nlinarith [mul_le_mul_of_nonneg_left (hqv i) h0]

/-- The discounted sum of a player's payoffs along a path from period `t` on is continuous in
the path (product topology on `ℕ → ∏ᵢ Aᵢ`; continuous bounded stage payoffs). -/
theorem pcc_continuous_tail [∀ i, TopologicalSpace (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (hc : ∀ i, Continuous (u i)) (h0 : 0 ≤ δ) (h1 : δ < 1) (i : ι)
    (t : ℕ) : Continuous fun p : ℕ → Profile A => ∑' n, δ ^ n * u i (p (t + n)) := by
  refine continuous_tsum (u := fun n => δ ^ n * M)
    (fun n => continuous_const.mul ((hc i).comp (continuous_apply (t + n))))
    ((summable_geometric_of_lt_one h0 h1).mul_right M) fun n p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hu i _) (pow_nonneg h0 n)

/-- The set of paths supported by fixed punishment values is closed in the product topology. -/
theorem pcc_isClosed_supported [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M) (hc : ∀ i, Continuous (u i))
    (h0 : 0 ≤ δ) (h1 : δ < 1) (v : ι → ℝ) : IsClosed {p | PCSupported u δ v p} := by
  have e : {p | PCSupported u δ v p} = ⋂ (t : ℕ) (i : ι) (b : A i),
      {p : ℕ → Profile A | u i (Function.update (p t) i b) + δ * v i ≤
        ∑' n, δ ^ n * u i (p (t + n))} := by
    ext p
    simp [PCSupported]
  rw [e]
  exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun b =>
    isClosed_le (((hc i).comp ((continuous_apply t).update i continuous_const)).add
      continuous_const) (pcc_continuous_tail hu hc h0 h1 i t)

/-- **Penal codes for compact action sets** (Abreu 1988; O&R §8.9 with compact `Aᵢ` and
continuous `uᵢ`). If the δ-discounted game has a subgame perfect equilibrium, there are paths
`q j`, each the outcome of a subgame perfect equilibrium giving `j` his least subgame perfect
equilibrium payoff, such that a path is a subgame perfect equilibrium outcome iff it is supported
by the punishment values `∑ₙ δⁿ uⱼ(q j n)`. The proof minimises over the closure of the set of
equilibrium outcome paths, which is compact in `ℕ → ∏ᵢ Aᵢ`. -/
theorem pcc_exists_penalCode [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) :
    ∃ q : ι → ℕ → Profile A, (∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
        outcome s = q j) ∧
      (∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
        discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) ∧
      ∀ p : ℕ → Profile A, (∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) ↔
        PCSupported u δ (fun j => ∑' n, δ ^ n * u j (q j n)) p := by
  obtain ⟨M, hu⟩ := def_8_3_a u hc
  set P : Set (ℕ → Profile A) := {p | ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
    outcome s = p} with hP
  have hK : IsCompact (closure P) := isClosed_closure.isCompact
  obtain ⟨s₀, hs₀⟩ := hne
  have hKne : (closure P).Nonempty := ⟨outcome s₀, subset_closure ⟨s₀, hs₀, rfl⟩⟩
  have hW : ∀ i, Continuous fun p : ℕ → Profile A => ∑' n, δ ^ n * u i (p n) := fun i => by
    simpa using pcc_continuous_tail hu hc h0 h1 i 0
  have hmin := fun i => hK.exists_isMinOn hKne (hW i).continuousOn
  choose q hqK hqmin using hmin
  set v : ι → ℝ := fun j => ∑' n, δ ^ n * u j (q j n) with hvdef
  have hvP : ∀ i (s : RProfile A), IsSPE (discPrefers δ) u s →
      v i ≤ ∑' n, δ ^ n * u i (outcome s n) :=
    fun i s hs => hqmin i (subset_closure ⟨s, hs, rfl⟩)
  have hPS : P ⊆ {p | PCSupported u δ v p} := by
    rintro _ ⟨s, hs, rfl⟩
    exact pcSupported_of_isSPE hu h0 h1 hvP hs
  have hKS : closure P ⊆ {p | PCSupported u δ v p} :=
    closure_minimal hPS (pcc_isClosed_supported hu hc h0 h1 v)
  have hqS : ∀ j, PCSupported u δ v (q j) := fun j => hKS (hqK j)
  have hall : ∀ p, PCSupported u δ v p →
      ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p := fun p hp =>
    ⟨pcProfile p q, pcProfile_isSPE_of_supported hu h0 h1 hp hqS (fun _ => le_rfl),
      outcome_pcProfile p q⟩
  refine ⟨q, fun j => hall (q j) (hqS j), fun j s hs => ?_, fun p => ⟨?_, hall p⟩⟩
  · exact mul_le_mul_of_nonneg_left (hvP j s hs) (by linarith)
  · rintro ⟨s, hs, rfl⟩
    exact pcSupported_of_isSPE hu h0 h1 hvP hs

/-- **Lemma 153.3** (O&R, p. 153; compactness form, compact action sets). With finitely many
players, compact action sets and continuous stage payoffs, the set of subgame perfect equilibrium
payoff profiles of the δ-discounted infinitely repeated game is compact (`0 ≤ δ < 1`): it is the
image of the compact set of supported outcome paths (`pcc_exists_penalCode`). -/
theorem lemma_153_3_isCompact_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) : IsCompact {w : ι → ℝ | IsSPEPayoff δ u w} := by
  by_cases hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s
  · obtain ⟨M, hu⟩ := def_8_3_a u hc
    obtain ⟨q, -, -, hiff⟩ := pcc_exists_penalCode hc h0 h1 hne
    have hS := (pcc_isClosed_supported hu hc h0 h1
      (fun j => ∑' n, δ ^ n * u j (q j n))).isCompact
    have hImg := hS.image (f := fun p i => (1 - δ) * ∑' n, δ ^ n * u i (p n))
      (continuous_pi fun i => continuous_const.mul (by
        simpa using pcc_continuous_tail hu hc h0 h1 i 0))
    convert hImg using 1
    ext w
    constructor
    · rintro ⟨s, hs, hw⟩
      exact ⟨outcome s, (hiff _).1 ⟨s, hs, rfl⟩, funext fun i => hw i⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (hiff p).2 hp
      exact ⟨s, hs, fun i => rfl⟩
  · convert isCompact_empty
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, -⟩
    exact hne ⟨s, hs⟩

/-- **Lemma 153.3** (O&R, p. 153; closedness form, compact action sets). -/
theorem lemma_153_3_isClosed_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) : IsClosed {w : ι → ℝ | IsSPEPayoff δ u w} :=
  (lemma_153_3_isCompact_compact hc h0 h1).isClosed

/-- **Lemma 153.3** (O&R, p. 153; as stated in the book: compact action sets, continuous
payoffs, finitely many players). For a fixed `δ`, the limit `w*` of a sequence `(wᵏ)` of subgame
perfect equilibrium payoff profiles of the δ-discounted infinitely repeated game is a subgame
perfect equilibrium payoff profile. The proof works with outcome paths (Abreu's penal codes)
rather than the book's diagonal construction over strategies. -/
theorem lemma_153_3_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (w : ℕ → ι → ℝ) (wstar : ι → ℝ)
    (hw : ∀ k, IsSPEPayoff δ u (w k)) (hlim : Filter.Tendsto w Filter.atTop (nhds wstar)) :
    IsSPEPayoff δ u wstar :=
  (lemma_153_3_isClosed_compact hc h0 h1).mem_of_tendsto hlim (Filter.Eventually.of_forall hw)

/-- **Claim** (O&R, §8.9, p. 154; compact action sets). If the δ-discounted game has a subgame
perfect equilibrium, each player `i`'s set of subgame perfect equilibrium payoffs has a minimum
`m(i)`, attained by some subgame perfect equilibrium (compact `Aᵢ`, continuous `uᵢ`). -/
theorem claim_8_9_c_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) (i : ι) :
    ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
      ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' → discValue δ u s i ≤ discValue δ u s' i := by
  obtain ⟨q, hq, hmin, -⟩ := pcc_exists_penalCode hc h0 h1 hne
  obtain ⟨s, hs, hsq⟩ := hq i
  refine ⟨s, hs, fun s' hs' => ?_⟩
  change discPayoff δ (fun n => u i (outcome s n)) ≤ _
  rw [hsq]
  exact hmin i s' hs'

/-- **Proposition 154.1** (O&R, p. 154; compact action sets, continuous payoffs). Let `(aᵗ)` be
the outcome of a subgame perfect equilibrium. Then there are paths `(a(j)ᵗ)`, each the outcome
of a subgame perfect equilibrium in which `j`'s payoff is the minimum `m(j)`, such that the
profile of machines `pcMachine` is a subgame perfect equilibrium with outcome `(aᵗ)`. -/
theorem proposition_154_1_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) :
    ∃ q : ι → ℕ → Profile A, (∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
        outcome s = q j ∧ ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' →
          discValue δ u s j ≤ discValue δ u s' j) ∧
      (∀ i, (pcMachine p q i).Executes (pcProfile p q i)) ∧
      IsSPE (discPrefers δ) u (pcProfile p q) ∧ outcome (pcProfile p q) = p := by
  obtain ⟨M, hu⟩ := def_8_3_a u hc
  obtain ⟨q, hq, hmin, -⟩ := pcc_exists_penalCode hc h0 h1 (hp.imp fun _ hs => hs.1)
  refine ⟨q, fun j => ?_, proposition_154_1_given hu h0 h1 hp hq hmin⟩
  obtain ⟨s, hs, hsq⟩ := hq j
  refine ⟨s, hs, hsq, fun s' hs' => ?_⟩
  change discPayoff δ (fun n => u j (outcome s n)) ≤ _
  rw [hsq]
  exact hmin j s' hs'

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finitely repeated games (O&R §8.10, pp. 155-160, and Notes pp. 160-161)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.10 "Finitely Repeated Games"
(pp. 155-160) except Proposition 160.1 (module `FinitePerfectFolk`), and the Notes (pp. 160-161).

## The T-period repeated game (API for later modules)

* Strategies are the `RStrategy`s of the infinitely repeated game (functions of all finite
  histories); only their values after histories of length `< T` matter.
* `finVal u s h i k`: player `i`'s total payoff in the `k` periods after `h`;
  `finPayoff T u s i := finVal u s [] i T / T` is the book's payoff `∑ₜ uᵢ(aᵗ)/T` of `s`.
* `IsFinNE T u s`: no player has a strategy that gives him a higher `finPayoff`
  (`isFinNE_iff_finVal`: equivalently a higher sum).
* `IsFinSPE T u s`: after every history `h` of length `< T` no player gains, in the remaining
  `T − |h|` periods, by switching to another strategy (the first `|h|` periods are common to all
  terminal histories of the subgame, so this is the book's comparison of `∑ₜ uᵢ(aᵗ)/T`).
* One-deviation property: `isFinSPE_iff_oneShot` (`FinOneShot`). Building blocks: `finVal_succ`,
  `finVal_add`, `finVal_oneDev`, `finVal_update_succ`, `finVal_congr`.
* Project 05 bridge (`def_8_10_a`): `finForm T` is the T-period game as an extensive game with
  simultaneous moves (`H = {h | |h| ≤ T}`, finite horizon), `finGame T u` with payoffs
  `∑ₜ uᵢ(aᵗ)/T`; `isFinNE_iff_isNashEquilibrium`, `isFinSPE_iff_isSubgamePerfect`, and
  project 05's one-deviation property `SimultaneousGame.exercise_103_3_1` applies.

## Results

* Nash equilibrium: `claim_8_10_b` (last period), `proposition_155_1`, the end-phase machine
  `frMachine` (cooperation path `p` before period `N`, stage Nash equilibria `q` from `N` on,
  minmax punishment of a lone deviant before `N`), `frProfile_isFinNE`,
  `proposition_156_1` (+ `_machine`), `exercise_157_1`, `claim_8_10_e`.
* Subgame perfect equilibrium: `claim_8_10_f`, `proposition_157_2`, `proposition_157_2_unique`
  (unique stage NE: the unique SPE plays it after every history), the Prisoner's Dilemma
  (`claim_8_2_a`, `claim_8_2_c`, MWG cross-check `claim_8_2_c_mwg`), Figure 158.1
  (`fig158U`, `claim_8_10_i`, `claim_8_10_j`, `claim_8_10_k`).

## Departures

Prop 156.1's machine is ambiguous at `Norm_{T−L}` when a player deviates; we give deviations
precedence (as the prose and the proof need). Only `vᵢ ≤ uᵢ(a*)` is used. The strategy of
Figure 158.1 is unspecified after histories in which some player chose `E` but nobody chose `D`;
we complete it (D in the last three periods unless someone chose D before, then E). See the
corrections file.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## The T-period repeated game -/

/-- Player `i`'s total payoff in the `k` periods following the history `h` when the players
follow `s` (O&R, §8.10.1, p. 155: the numerator of `∑ₜ uᵢ(aᵗ)/T`). -/
def finVal (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, u i (pathFrom s h t)

/-- **Definition** (O&R, §8.10.1, p. 155). Player `i`'s payoff `∑_{t=1}^T uᵢ(aᵗ)/T` in the
`T`-period repeated game of `⟨N, (Aᵢ), (uᵢ)⟩` when the players follow `s`. -/
noncomputable def finPayoff (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι) : ℝ :=
  finVal u s [] i T / T

/-- **Definition** (O&R, §8.10.2, p. 155). A Nash equilibrium of the `T`-period repeated game:
no player has a strategy giving him a higher payoff `∑ₜ uᵢ(aᵗ)/T`. -/
def IsFinNE [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) : Prop :=
  ∀ i (τ : RStrategy A i), finPayoff T u (Function.update s i τ) i ≤ finPayoff T u s i

/-- **Definition** (O&R, §8.10.3, p. 157). A subgame perfect equilibrium of the `T`-period
repeated game: after every nonterminal history `h` (`|h| < T`) no player gains by switching to
another strategy. Payoffs of the subgame after `h` are `∑ₜ uᵢ(aᵗ)/T` on terminal histories
extending `h`; the first `|h|` terms are common, so the comparison is of the sums over the
remaining `T − |h|` periods (`isFinSPE_iff_isSubgamePerfect`). -/
def IsFinSPE [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) : Prop :=
  ∀ h : RHist A, h.length < T → ∀ i (τ : RStrategy A i),
    finVal u (Function.update s i τ) h i (T - h.length) ≤ finVal u s h i (T - h.length)

/-- Nash equilibrium of the `T`-period game in terms of total payoffs. -/
theorem isFinNE_iff_finVal [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinNE T u s ↔ ∀ i (τ : RStrategy A i),
      finVal u (Function.update s i τ) [] i T ≤ finVal u s [] i T := by
  unfold IsFinNE finPayoff
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp [finVal]
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    exact forall_congr' fun i => forall_congr' fun τ => div_le_div_iff_of_pos_right hT'

/-- A subgame perfect equilibrium of the `T`-period game is a Nash equilibrium. -/
theorem IsFinSPE.isFinNE [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinSPE T u s) : IsFinNE T u s := by
  rw [isFinNE_iff_finVal]
  intro i τ
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp [finVal]
  · have := hs [] hT i τ
    simpa using this

theorem finVal_zero (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) :
    finVal u s h i 0 = 0 := by
  simp [finVal]

/-- The first of `k + 1` periods, then the remaining `k` periods. -/
theorem finVal_succ (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (k : ℕ) :
    finVal u s h i (k + 1) = u i (play s h) + finVal u s (h ++ [play s h]) i k := by
  unfold finVal
  rw [Finset.sum_range_succ']
  simp only [pathFrom_succ, pathFrom_zero]
  ring

/-- The first `n` periods, then the `k` periods after them. -/
theorem finVal_add (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (n k : ℕ) :
    finVal u s h i (n + k) = finVal u s h i n + finVal u s (histFrom s h n) i k := by
  unfold finVal
  rw [Finset.sum_range_add]
  simp only [pathFrom_histFrom]

/-- The total payoff after `h` depends only on the strategies after histories extending `h`. -/
theorem finVal_congr {u : ι → Profile A → ℝ} {s r : RProfile A} {h : RHist A}
    (hsr : ∀ g, play s (h ++ g) = play r (h ++ g)) (i : ι) (k : ℕ) :
    finVal u s h i k = finVal u r h i k := by
  unfold finVal
  rw [pathFrom_congr hsr]

/-- The payoff of a one-period deviation: the deviation period, then `s` from the history it
produces. -/
theorem finVal_oneDev [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (h : RHist A) (a : A i) (k : ℕ) :
    finVal u (oneDev s i h a) h i (k + 1) =
      u i (Function.update (play s h) i a) +
        finVal u s (h ++ [Function.update (play s h) i a]) i k := by
  rw [finVal_succ, play_oneDev]
  unfold finVal
  rw [pathFrom_oneDev]

/-- One period of a deviation to `τ`. -/
theorem finVal_update_succ [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (τ : RStrategy A i) (h : RHist A) (k : ℕ) :
    finVal u (Function.update s i τ) h i (k + 1) =
      u i (Function.update (play s h) i (τ h)) +
        finVal u (Function.update s i τ) (h ++ [Function.update (play s h) i (τ h)]) i k := by
  rw [finVal_succ, play_update]

/-- The one-period deviation condition of the `T`-period game (O&R, Lemma 98.2 / Exercise 103.3
for the finite horizon): after no history of length `< T` can a player gain by changing only his
action in that period. -/
def FinOneShot [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) : Prop :=
  ∀ h : RHist A, h.length < T → ∀ i (a : A i),
    u i (Function.update (play s h) i a) +
        finVal u s (h ++ [Function.update (play s h) i a]) i (T - h.length - 1) ≤
      finVal u s h i (T - h.length)

/-- **The one deviation property for the T-period game** (O&R, Lemma 98.2 and Exercise 103.3,
used in §8.10.3): `s` is a subgame perfect equilibrium of the `T`-period repeated game iff no
player can gain by deviating in a single period after a single history. -/
theorem isFinSPE_iff_oneShot [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinSPE T u s ↔ FinOneShot T u s := by
  constructor
  · intro hs h hh i a
    have := hs h hh i (oneDev s i h a i)
    have e : Function.update s i (oneDev s i h a i) = oneDev s i h a := by
      rw [oneDev, Function.update_self]
    have hk : T - h.length = T - h.length - 1 + 1 := by omega
    rw [e, hk, finVal_oneDev] at this
    rw [hk]
    exact this
  · intro hs
    have key : ∀ (i : ι) (τ : RStrategy A i) (k : ℕ) (h : RHist A), h.length + k = T →
        finVal u (Function.update s i τ) h i k ≤ finVal u s h i k := by
      intro i τ k
      induction k with
      | zero => intro h _; simp [finVal_zero]
      | succ k ih =>
        intro h hk
        rw [finVal_update_succ]
        set x := Function.update (play s h) i (τ h)
        have h1 := ih (h ++ [x]) (by simp; omega)
        have h2 := hs h (by omega) i (τ h)
        rw [show T - h.length - 1 = k by omega, show T - h.length = k + 1 by omega] at h2
        linarith
    intro h hh i τ
    exact key i τ (T - h.length) h (by omega)

/-! ## The outcome of a deviation before the deviation period -/

/-- A deviation that agrees with `s i` after every history shorter than `m` leaves the first `m`
periods of the outcome path unchanged. -/
theorem histFrom_update_of_lt [DecidableEq ι] (s : RProfile A) (i : ι) (τ : RStrategy A i)
    {m : ℕ} (hτ : ∀ g : RHist A, g.length < m → τ g = s i g) :
    ∀ r, r ≤ m → histFrom (Function.update s i τ) [] r = histFrom s [] r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [histFrom_succ', histFrom_succ', pathFrom, pathFrom, ih (by omega), play_update,
      hτ _ (by rw [length_histFrom]; simp; omega),
      show s i (histFrom s [] r) = play s (histFrom s [] r) i from rfl, Function.update_eq_self]

/-- Along the outcome path of a Nash equilibrium of the `T`-period game no player gains by a
one-period deviation in period `n < T`. -/
theorem IsFinNE.oneShot [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinNE T u s) {n : ℕ} (hn : n < T) (i : ι) (a : A i) :
    u i (Function.update (outcome s n) i a) +
        finVal u s (histFrom s [] n ++ [Function.update (outcome s n) i a]) i (T - n - 1) ≤
      finVal u s (histFrom s [] n) i (T - n) := by
  classical
  rw [isFinNE_iff_finVal] at hs
  obtain ⟨k, rfl⟩ : ∃ k, T = n + (k + 1) := ⟨T - n - 1, by omega⟩
  set g := histFrom s [] n with hg
  have hd := hs i (oneDev s i g a i)
  have e : Function.update s i (oneDev s i g a i) = oneDev s i g a := by
    rw [oneDev, Function.update_self]
  have hτ : ∀ g' : RHist A, g'.length < n → oneDev s i g a i g' = s i g' := by
    intro g' hg'
    rw [oneDev, Function.update_self]
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    rw [hg, length_histFrom] at hg'
    simp at hg'
  have hH := histFrom_update_of_lt s i _ hτ n le_rfl
  rw [e] at hH hd
  rw [finVal_add u _ [] i n (k + 1), finVal_add u s [] i n (k + 1), hH, finVal_oneDev] at hd
  have he : finVal u (oneDev s i g a) [] i n = finVal u s [] i n := by
    unfold finVal
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < n := Finset.mem_range.1 ht
    have := histFrom_update_of_lt s i _ hτ t ht'.le
    rw [e] at this
    simp only [pathFrom]
    rw [this, ← e, play_update, hτ _ (by rw [length_histFrom]; simp; omega),
      show s i (histFrom s [] t) = play s (histFrom s [] t) i from rfl, Function.update_eq_self]
  rw [he] at hd
  rw [show n + (k + 1) - n - 1 = k by omega, show n + (k + 1) - n = k + 1 by omega]
  have hp : play s g = outcome s n := rfl
  rw [hp] at hd
  linarith

/-! ## The last period (claims 8_10_b, 8_10_f) -/

/-- **Claim** (O&R, §8.10.2, p. 155). "The outcome in the last period of any Nash equilibrium of
any finitely repeated game must be a Nash equilibrium of the constituent game." -/
theorem claim_8_10_b [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinNE T u s) (hT : 0 < T) : IsStageNash u (outcome s (T - 1)) := by
  intro i a
  have := hs.oneShot (n := T - 1) (by omega) i a
  rw [show T - (T - 1) - 1 = 0 by omega, show T - (T - 1) = 0 + 1 by omega, finVal_zero,
    finVal_succ, finVal_zero] at this
  have hp : play s (histFrom s [] (T - 1)) = outcome s (T - 1) := rfl
  rw [hp] at this
  simpa using this

/-- **Claim** (O&R, §8.10.3, p. 157). "In any subgame perfect equilibrium of a finitely repeated
game the outcome in the last period after any history (not just after the history that occurs
if every player adheres to his strategy) is a Nash equilibrium of the constituent game." -/
theorem claim_8_10_f [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinSPE T u s) (h : RHist A) (hh : h.length + 1 = T) : IsStageNash u (play s h) := by
  intro i a
  have := (isFinSPE_iff_oneShot T u s).1 hs h (by omega) i a
  rw [show T - h.length - 1 = 0 by omega, show T - h.length = 0 + 1 by omega, finVal_zero,
    finVal_succ, finVal_zero] at this
  simpa using this

/-! ## Proposition 155.1 -/

/-- Under a deviation that agrees with `s i` after histories shorter than `m`, the outcome of
every period before `m` is unchanged. -/
theorem outcome_update_of_lt [DecidableEq ι] (s : RProfile A) (i : ι) (τ : RStrategy A i)
    {m : ℕ} (hτ : ∀ g : RHist A, g.length < m → τ g = s i g) {r : ℕ} (hr : r < m) :
    outcome (Function.update s i τ) r = outcome s r := by
  change play _ (histFrom _ [] r) = play s (histFrom s [] r)
  rw [histFrom_update_of_lt s i τ hτ r hr.le, play_update,
    hτ _ (by rw [length_histFrom]; simp; omega),
    show s i (histFrom s [] r) = play s (histFrom s [] r) i from rfl, Function.update_eq_self]

/-- **Proposition 155.1** (O&R, pp. 155-156). If the payoff profile in every Nash equilibrium
of the (finite) strategic game `G` is the profile `(vᵢ)` of minmax payoffs, then for any `T` the
outcome `(a¹, …, a^T)` of every Nash equilibrium of the `T`-period repeated game of `G` has `aᵗ`
a Nash equilibrium of `G` for all `t`. (Finite action sets give the myopic best responses of
the book's proof.) -/
theorem proposition_155_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (hG : ∀ a, IsStageNash u a → ∀ i, u i a = minimaxValue u i)
    {T : ℕ} {s : RProfile A} (hs : IsFinNE T u s) : ∀ t < T, IsStageNash u (outcome s t) := by
  classical
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  rw [isFinNE_iff_finVal] at hs
  have key : ∀ k t, t < T → T ≤ t + k → IsStageNash u (outcome s t) := by
    intro k
    induction k with
    | zero => intro t ht hk; omega
    | succ k ih =>
      intro t ht htk
      by_cases htk' : T ≤ t + k
      · exact ih t ht htk'
      by_contra hne
      have hlater : ∀ r, t < r → r < T → IsStageNash u (outcome s r) :=
        fun r hr hrT => ih r hrT (by omega)
      obtain ⟨i, b, hb⟩ : ∃ i b, u i (outcome s t) < u i (Function.update (outcome s t) i b) := by
        by_contra hc
        exact hne fun i b => not_lt.1 fun h => hc ⟨i, b, h⟩
      set τ : RStrategy A i := fun g => if g = histFrom s [] t then b
        else if t < g.length then bestResp u i (play s g) else s i g with hτdef
      have hτ : ∀ g : RHist A, g.length < t → τ g = s i g := by
        intro g hg
        have hne : g ≠ histFrom s [] t := by
          rintro rfl
          rw [length_histFrom] at hg
          simp at hg
        simp [hτdef, hne, not_lt.2 hg.le]
      set X := Function.update s i τ
      have hper : ∀ r ∈ Finset.range T, u i (outcome s r) ≤ u i (outcome X r) := by
        intro r _
        rcases lt_trichotomy r t with hr | rfl | hr
        · rw [outcome_update_of_lt s i τ hτ hr]
        · change _ ≤ u i (play X (histFrom X [] r))
          rw [histFrom_update_of_lt s i τ hτ r le_rfl, play_update]
          simp only [hτdef, ↓reduceIte]
          exact hb.le
        · change _ ≤ u i (play X (histFrom X [] r))
          set g := histFrom X [] r with hg
          have hgl : g.length = r := by rw [hg, length_histFrom]; simp
          have hgne : g ≠ histFrom s [] t := by
            intro he
            have := congrArg List.length he
            rw [hgl, length_histFrom] at this
            simp at this
            omega
          rw [play_update]
          have hτg : τ g = bestResp u i (play s g) := by
            simp [hτdef, hgne, hgl, hr]
          rw [hτg, u_update_bestResp u i (play s g),
            hG _ (hlater r hr (Finset.mem_range.1 ‹_›)) i]
          exact minimaxValue_le_bestReplyValue hM i _
      have hstrict : u i (outcome s t) < u i (outcome X t) := by
        change _ < u i (play X (histFrom X [] t))
        rw [histFrom_update_of_lt s i τ hτ t le_rfl, play_update]
        simp only [hτdef, ↓reduceIte]
        exact hb
      have hsum := Finset.sum_lt_sum hper ⟨t, Finset.mem_range.2 ht, hstrict⟩
      have := hs i τ
      unfold finVal at this
      change ∑ r ∈ Finset.range T, u i (outcome X r) ≤ ∑ r ∈ Finset.range T, u i (outcome s r)
        at this
      linarith
  exact fun t ht => key T t ht (by omega)

/-! ## The end-phase machine (Proposition 156.1, Exercise 157.1, claim 8_10_e) -/

/-- The target outcome of period `t` (Lean index): `p t` before period `N`, `q t` from `N` on. -/
def frTarget (p q : ℕ → Profile A) (N t : ℕ) : Profile A := if t < N then p t else q t

/-- States of the end-phase machine: `inl t` is "period `t`, nobody punished" (the book's
`Norm_{t+1}` for `t < N`; for `t ≥ N` the end phase, the book's state `Nash` in Prop 156.1) and
`inr j` is `P(j)`, punish player `j`. -/
abbrev FRState (ι : Type*) := ℕ ⊕ ι

/-- The (common) transition of the end-phase machine. In period `t < N` a deviation by a single
player `j` from `p t` leads to `P(j)` (this has precedence also in the last period `N − 1` of
the first phase, resolving the ambiguity of the book's bullet list, p. 157); otherwise the
period counter advances. Deviations in the end phase are ignored and `P(j)` is absorbing. -/
noncomputable def frTrans (p : ℕ → Profile A) (N : ℕ) : FRState ι → Profile A → FRState ι
  | Sum.inl t, x =>
    if t < N then (aloneDeviant (p t) x).elim (Sum.inl (t + 1)) Sum.inr else Sum.inl (t + 1)
  | Sum.inr j, _ => Sum.inr j

theorem frTrans_inl_lt (p : ℕ → Profile A) {N t : ℕ} (ht : t < N) (x : Profile A) :
    frTrans (ι := ι) p N (Sum.inl t) x = (aloneDeviant (p t) x).elim (Sum.inl (t + 1)) Sum.inr := by
  simp only [frTrans, ht, ↓reduceIte]

theorem frTrans_inl_ge (p : ℕ → Profile A) {N t : ℕ} (ht : ¬ t < N) (x : Profile A) :
    frTrans (ι := ι) p N (Sum.inl t) x = Sum.inl (t + 1) := by
  simp only [frTrans, ht, ↓reduceIte]

theorem frTrans_inr (p : ℕ → Profile A) (N : ℕ) (j : ι) (x : Profile A) :
    frTrans p N (Sum.inr j) x = Sum.inr j := rfl

/-- The output of player `i`'s end-phase machine: the target outcome, or `(p₋ⱼ)ᵢ` in `P(j)`. -/
noncomputable def frOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) : FRState ι → A i
  | Sum.inl t => frTarget p q N t i
  | Sum.inr j => punish u j i

/-- Player `i`'s end-phase machine (O&R, proof of Prop 156.1, p. 157, with a general first-phase
path `p` and end-phase path `q`). -/
noncomputable def frMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) : RMachine A i (FRState ι) where
  init := Sum.inl 0
  out := frOut u p q N i
  trans := frTrans p N

/-- The strategy profile executed by the end-phase machines. -/
noncomputable def frProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) : RProfile A :=
  execProfile (frMachine u p q N)

/-- The common state of the end-phase machines after `h`. -/
noncomputable def frState (p : ℕ → Profile A) (N : ℕ) (h : RHist A) : FRState ι :=
  h.foldl (frTrans p N) (Sum.inl 0)

theorem frProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) (h : RHist A) :
    frProfile u p q N i h = frOut u p q N i (frState p N h) := rfl

theorem frState_append_singleton (p : ℕ → Profile A) (N : ℕ) (h : RHist A) (x : Profile A) :
    frState (ι := ι) p N (h ++ [x]) = frTrans p N (frState p N h) x := by
  simp [frState, List.foldl_append]

/-- The machine executes `frProfile` and the transitions do not depend on the player. -/
theorem frMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) :
    (frMachine u p q N i).Executes (frProfile u p q N i) := fun _ => rfl

theorem play_frProfile_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) {h : RHist A} {t : ℕ}
    (hh : frState p N h = Sum.inl t) : play (frProfile u p q N) h = frTarget p q N t := by
  funext j
  simp only [play, frProfile_apply, hh, frOut]

theorem play_frProfile_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) {h : RHist A} {j : ι}
    (hh : frState p N h = Sum.inr j) : play (frProfile u p q N) h = punish u j := by
  funext k
  simp only [play, frProfile_apply, hh, frOut]

/-- Without deviations the machines are in state `inl t` in period `t` and play the target. -/
theorem frState_histFrom [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N t : ℕ) :
    frState p N (histFrom (frProfile u p q N) [] t) = Sum.inl t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [histFrom_succ', frState_append_singleton, ih, pathFrom, play_frProfile_inl u p q N ih]
    unfold frTarget
    split_ifs with ht
    · rw [frTrans_inl_lt p ht, aloneDeviant_self]
      rfl
    · rw [frTrans_inl_ge p ht]

/-- The outcome of the end-phase profile is the target path (O&R, p. 157: "`a*` is chosen in
the first `T − L` periods and `â` is chosen in the last `L` periods"). -/
theorem outcome_frProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) :
    outcome (frProfile u p q N) = frTarget p q N := by
  funext t
  exact play_frProfile_inl u p q N (frState_histFrom u p q N t)

/-- **The end-phase machine gives a Nash equilibrium** (O&R, proof of Prop 156.1, p. 157). If
the end-phase outcomes `q t` (`N ≤ t < T`) are Nash equilibria of `G` and, for every player `i`
and every period `r < N`, deviating in period `r` (gaining at most `maxₐ uᵢ(p r₋ᵢ, aᵢ)`) and
then being held to `vᵢ` in each of the remaining `T − r − 1` periods is no better than the
target path from `r` on, then the profile executed by the end-phase machines is a Nash
equilibrium of the `T`-period repeated game. -/
theorem frProfile_isFinNE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N T : ℕ)
    (hq : ∀ t, N ≤ t → t < T → IsStageNash u (q t))
    (hdev : ∀ i r, r < N → r < T →
      bestReplyValue u i (p r) + ((T - r - 1 : ℕ) : ℝ) * minimaxValue u i ≤
        ∑ t ∈ Finset.Ico r T, u i (frTarget p q N t)) :
    IsFinNE T u (frProfile u p q N) := by
  classical
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  rw [isFinNE_iff_finVal]
  intro i τ
  set s := frProfile u p q N
  set X := Function.update s i τ
  have key : ∀ k (h : RHist A), h.length + k = T →
      (frState p N h = Sum.inl h.length →
        finVal u X h i k ≤ ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + t))) ∧
      (frState p N h = Sum.inr i → finVal u X h i k ≤ k * minimaxValue u i) := by
    intro k
    induction k with
    | zero => intro h _; simp [finVal_zero]
    | succ k ih =>
      intro h hk
      rw [finVal_update_succ]
      set x := Function.update (play s h) i (τ h) with hx
      have ih' := ih (h ++ [x]) (by simp; omega)
      have hlen : (h ++ [x]).length = h.length + 1 := by simp
      rw [hlen] at ih'
      constructor
      · intro hst
        have hps : play s h = frTarget p q N h.length := play_frProfile_inl u p q N hst
        rw [Finset.sum_range_succ', add_zero]
        have hshift : ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + (t + 1))) =
            ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + 1 + t)) :=
          Finset.sum_congr rfl fun t _ => by rw [show h.length + (t + 1) = h.length + 1 + t by
            omega]
        rw [hshift]
        have hnext : frState p N (h ++ [x]) = frTrans p N (Sum.inl h.length) x := by
          rw [frState_append_singleton, hst]
        by_cases hN : h.length < N
        · have hpt : frTarget p q N h.length = p h.length := by simp [frTarget, hN]
          rw [hps, hpt] at hx
          by_cases hb : τ h = p h.length i
          · have hxe : x = p h.length := by rw [hx, hb, Function.update_eq_self]
            have hs1 : frState p N (h ++ [x]) = Sum.inl (h.length + 1) := by
              rw [hnext, frTrans_inl_lt p hN, hxe, aloneDeviant_self]
              rfl
            have := ih'.1 hs1
            have hux : u i x = u i (frTarget p q N h.length) := by rw [hxe, hpt]
            linarith
          · have had : aloneDeviant (p h.length) x = some i := by
              refine aloneDeviant_eq_some ?_ fun j hj => ?_
              · rw [hx, Function.update_self]; exact hb
              · rw [hx, Function.update_of_ne hj]
            have hs1 : frState p N (h ++ [x]) = Sum.inr i := by
              rw [hnext, frTrans_inl_lt p hN, had]
              rfl
            have h1 := ih'.2 hs1
            have h2 : u i x ≤ bestReplyValue u i (p h.length) := by
              rw [hx]; exact le_bestReplyValue hM i _ _
            have h3 := hdev i h.length hN (by omega)
            rw [Finset.sum_Ico_eq_sum_range, show T - h.length - 1 = k by omega,
              show T - h.length = k + 1 by omega, Finset.sum_range_succ', add_zero] at h3
            have hshift' : ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + (t + 1))) =
                ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + 1 + t)) :=
              Finset.sum_congr rfl fun t _ => by rw [show h.length + (t + 1) = h.length + 1 + t by
                omega]
            rw [hshift'] at h3
            linarith
        · have hpt : frTarget p q N h.length = q h.length := by simp [frTarget, hN]
          have hs1 : frState p N (h ++ [x]) = Sum.inl (h.length + 1) := by
            rw [hnext, frTrans_inl_ge p hN]
          have h1 := ih'.1 hs1
          have h2 : u i x ≤ u i (q h.length) := by
            rw [hx, hps, hpt]
            exact hq h.length (by omega) (by omega) i _
          rw [hpt]
          linarith
      · intro hst
        have hps : play s h = punish u i := play_frProfile_inr u p q N hst
        have hs1 : frState p N (h ++ [x]) = Sum.inr i := by
          rw [frState_append_singleton, hst]
          rfl
        have h1 := ih'.2 hs1
        have h2 : u i x ≤ minimaxValue u i := by
          rw [hx, hps]
          exact u_update_punish_le u i _
        push_cast
        linarith
  have := (key T [] (by simp)).1 rfl
  simp only [List.length_nil, zero_add] at this
  have hs : finVal u s [] i T = ∑ t ∈ Finset.range T, u i (frTarget p q N t) := by
    unfold finVal
    rw [← outcome_frProfile u p q N]
    rfl
  rw [hs]
  exact this

/-! ## Proposition 156.1 -/

/-- Sums of a function of a two-phase constant target over `[r, T)`. -/
theorem sum_Ico_frTarget_const {B : Type*} (f : Profile A → B) [AddCommMonoid B]
    (a b : Profile A) {r N T : ℕ} (hrN : r ≤ N) (hNT : N ≤ T) :
    ∑ t ∈ Finset.Ico r T, f (frTarget (fun _ => a) (fun _ => b) N t) =
      (N - r) • f a + (T - N) • f b := by
  rw [← Finset.sum_Ico_consecutive _ hrN hNT]
  have h1 : ∑ t ∈ Finset.Ico r N, f (frTarget (fun _ => a) (fun _ => b) N t) =
      ∑ _t ∈ Finset.Ico r N, f a :=
    Finset.sum_congr rfl fun t ht => by
      simp [frTarget, (Finset.mem_Ico.1 ht).2]
  have h2 : ∑ t ∈ Finset.Ico N T, f (frTarget (fun _ => a) (fun _ => b) N t) =
      ∑ _t ∈ Finset.Ico N T, f b :=
    Finset.sum_congr rfl fun t ht => by
      simp [frTarget, not_lt.2 (Finset.mem_Ico.1 ht).1]
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico]

/-- **Proposition 156.1, the machine** (O&R, p. 157). Let `â` be a Nash equilibrium of `G` with
`uᵢ(â) > vᵢ` for all `i` (here only `≥` with the `L`-condition is used), `a*` an outcome with
`uᵢ(a*) ≥ vᵢ` for all `i`, and `L ≤ T` with `maxₐᵢ uᵢ(a*₋ᵢ, aᵢ) − uᵢ(a*) ≤ L (uᵢ(â) − vᵢ)` for
all `i`. Then the machine with states `Norm_t` (`t ≤ T − L`), `Nash` and `P(j)` (deviations in
`Norm_{T−L}` lead to `P(j)`) gives a Nash equilibrium of the `T`-period repeated game with
outcome `a*` in the first `T − L` periods and `â` in the last `L`, so player `i`'s total payoff is
`(T − L) uᵢ(a*) + L uᵢ(â)`. -/
theorem proposition_156_1_machine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {ahat astar : Profile A}
    (hhat : IsStageNash u ahat) (hstar : ∀ i, minimaxValue u i ≤ u i astar) {L T : ℕ}
    (hLT : L ≤ T)
    (hL : ∀ i, bestReplyValue u i astar - u i astar ≤ L * (u i ahat - minimaxValue u i)) :
    IsFinNE T u (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) ∧
    outcome (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) =
      (fun t => if t < T - L then astar else ahat) ∧
    ∀ i, finVal u (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) [] i T =
      ((T - L : ℕ) : ℝ) * u i astar + L * u i ahat := by
  refine ⟨frProfile_isFinNE u _ _ (T - L) T (fun _ _ _ => hhat) fun i r hr _ => ?_,
    outcome_frProfile u _ _ _, fun i => ?_⟩
  · rw [sum_Ico_frTarget_const (u i) astar ahat hr.le (Nat.sub_le T L), nsmul_eq_mul,
      nsmul_eq_mul, show T - (T - L) = L by omega]
    obtain ⟨m, hm⟩ : ∃ m, T - L - r = m + 1 := ⟨T - L - r - 1, by omega⟩
    rw [hm, show T - r - 1 = m + L by omega]
    have h1 := hL i
    have h2 : (m : ℝ) * minimaxValue u i ≤ m * u i astar :=
      mul_le_mul_of_nonneg_left (hstar i) (Nat.cast_nonneg m)
    push_cast
    nlinarith
  · unfold finVal
    change ∑ t ∈ Finset.range T,
      u i (outcome (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) t) = _
    rw [outcome_frProfile]
    rw [Finset.range_eq_Ico, sum_Ico_frTarget_const (u i) astar ahat (Nat.zero_le _)
      (Nat.sub_le T L), nsmul_eq_mul, nsmul_eq_mul, show T - (T - L) = L by omega,
      Nat.sub_zero]

/-- **Proposition 156.1** (Nash folk theorem for finitely repeated games; O&R, p. 156). If
`G = ⟨N, (Aᵢ), (uᵢ)⟩` (finite) has a Nash equilibrium `â` in which the payoff of every player
`i` exceeds his minmax payoff `vᵢ`, then for any strictly enforceable outcome `a*` of `G` and any
`ε > 0` there is an integer `T*` such that if `T > T*` the `T`-period repeated game of `G` has a
Nash equilibrium in which the payoff of each player `i` is within `ε` of `uᵢ(a*)`. -/
theorem proposition_156_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {ahat : Profile A} (hhat : IsStageNash u ahat)
    (hhatv : ∀ i, minimaxValue u i < u i ahat) {astar : Profile A}
    (hstar : IsStrictlyEnforceableOutcome u astar) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinNE T u s ∧
      ∀ i, |finPayoff T u s i - u i astar| < ε := by
  obtain ⟨L, -, hL⟩ := exists_nat_forall_lt (fun i => bestReplyValue u i astar - u i astar)
    (fun i => u i ahat - minimaxValue u i) fun i => sub_pos.2 (hhatv i)
  obtain ⟨T0, -, hT0⟩ := exists_nat_forall_lt (fun i => L * |u i ahat - u i astar|)
    (fun _ => ε) fun _ => hε
  refine ⟨max T0 L, fun T hT => ⟨_, (proposition_156_1_machine u hhat
    (fun i => (hstar i).le) (L := L) (T := T) (by omega) fun i => (hL i).le).1, fun i => ?_⟩⟩
  have hv := (proposition_156_1_machine u hhat (fun i => (hstar i).le) (L := L) (T := T)
    (by omega) fun i => (hL i).le).2.2 i
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0T : (T0 : ℝ) < T := by exact_mod_cast (show T0 < T by omega)
  unfold finPayoff
  rw [hv, Nat.cast_sub (show L ≤ T by omega)]
  have he : (((T : ℝ) - L) * u i astar + L * u i ahat) / T - u i astar =
      L * (u i ahat - u i astar) / T := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hTpos, div_lt_iff₀ hTpos]
  have := hT0 i
  nlinarith

/-! ## Claim 8_10_e and Exercise 157.1: several Nash equilibria and cycles -/

/-- Partial sums of a periodic bounded sequence stay within `2γM` of `m·w` (`w` its average over
a period), uniformly in the starting period. -/
theorem fr_periodic_sum {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t) {w M : ℝ}
    (hw : ∑ t ∈ Finset.range γ, e t = γ * w) (hB : ∀ t, |e t| ≤ M) (hwM : |w| ≤ M) :
    ∀ m r, |∑ t ∈ Finset.range m, e (r + t) - m * w| ≤ 2 * γ * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r
    by_cases hm : m < γ
    · have h1 : |∑ t ∈ Finset.range m, e (r + t)| ≤ m * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ t ∈ Finset.range m, |e (r + t)| ≤ ∑ _t ∈ Finset.range m, M :=
              Finset.sum_le_sum fun t _ => hB _
          _ = m * M := by simp
      have h2 : |(m : ℝ) * w| ≤ m * M := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left hwM (Nat.cast_nonneg _)
      have h3 : (m : ℝ) ≤ γ := by exact_mod_cast hm.le
      calc |∑ t ∈ Finset.range m, e (r + t) - m * w|
          ≤ |∑ t ∈ Finset.range m, e (r + t)| + |(m : ℝ) * w| := abs_sub _ _
        _ ≤ m * M + m * M := add_le_add h1 h2
        _ ≤ 2 * γ * M := by nlinarith
    · obtain ⟨m', rfl⟩ : ∃ m', m = γ + m' := ⟨m - γ, by omega⟩
      rw [Finset.sum_range_add, sum_range_periodic_window he r]
      have := ih m' (by omega) (r + γ)
      have he' : ∑ t ∈ Finset.range m', e (r + (γ + t)) = ∑ t ∈ Finset.range m', e (r + γ + t) :=
        Finset.sum_congr rfl fun t _ => by rw [add_assoc]
      rw [he', hw]
      push_cast
      have hh : γ * w + ∑ t ∈ Finset.range m', e (r + γ + t) - (γ + m') * w =
          ∑ t ∈ Finset.range m', e (r + γ + t) - m' * w := by ring
      rw [hh]
      exact this

/-- **Claim** (O&R, §8.10.2, p. 156; the general Nash folk theorem for finitely repeated games
stated in the text). If for each player `i` the (finite) constituent game has a Nash
equilibrium `â(i)` in which `i`'s payoff exceeds his minmax payoff, then for any feasible
strictly enforceable payoff profile `w` and `ε > 0` there is `T*` such that for every `T > T*`
the `T`-period repeated game has a Nash equilibrium whose payoff profile is within `ε` of `w`
(coordinatewise). The equilibrium: the cycle with average `w` until period `T − Ln`, then the
equilibria `â(1), …, â(n)` in turn, `L` times each; a lone deviant before the end phase is held
to his minmax payoff (`frProfile`). -/
theorem claim_8_10_e [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (hNE : ∀ i, ∃ a, IsStageNash u a ∧ minimaxValue u i < u i a)
    {w : ι → ℝ} (hw : IsFeasible u w) (hwe : IsStrictlyEnforceable u w) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinNE T u s ∧
      ∀ i, |finPayoff T u s i - w i| < ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun T _ => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  choose ahat hahat hahatv using hNE
  obtain ⟨γ, hβ0, c, hcw⟩ : ∃ γ, ∃ hγ : 0 < γ, ∃ c : Fin γ → Profile A,
      ∀ i, ∑ k, u i (c k) = γ * w i := by
    obtain ⟨β, hβ0, hβw⟩ := (isFeasible_iff_nat u w).1 hw
    obtain ⟨c, hc⟩ := exists_cycle β
    have hγR : (0 : ℝ) < ((∑ a, β a : ℕ) : ℝ) := by exact_mod_cast hβ0
    refine ⟨_, hβ0, c, fun i => ?_⟩
    rw [hc, hβw i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hβ0
  set pth := cyclePath hβ0 c with hpth
  set n := Fintype.card ι with hndef
  have hn : 0 < n := Fintype.card_pos
  set eq := Fintype.equivFin ι
  set d : Fin n → Profile A := fun m => ahat (eq.symm m)
  set q := cyclePath hn d with hq
  set S : ι → ℝ := fun i => ∑ j, u i (ahat j) with hS
  have hcyc : ∀ i, ∑ t ∈ Finset.range γ, u i (pth t) = γ * w i := by
    intro i
    rw [hpth, sum_range_cyclePath, hcw]
  have hpper : ∀ i t, u i (pth (t + γ)) = u i (pth t) := fun i t => by
    rw [hpth, cyclePath_add]
  have hqper : ∀ i t, u i (q (t + n)) = u i (q t) := fun i t => by
    rw [hq, cyclePath_add]
  have hwM : ∀ i, |w i| ≤ M := by
    intro i
    have h1 : |∑ t ∈ Finset.range γ, u i (pth t)| ≤ γ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range γ, |u i (pth t)| ≤ ∑ _t ∈ Finset.range γ, M :=
            Finset.sum_le_sum fun t _ => hM i _
        _ = γ * M := by simp
    rw [hcyc, abs_mul, Nat.abs_cast] at h1
    exact le_of_mul_le_mul_left h1 hγR
  have hqsum : ∀ i N L, ∑ t ∈ Finset.range (L * n), u i (q (N + t)) = L * S i := by
    intro i N L
    rw [sum_range_mul_periodic (e := fun t => u i (q (N + t))) (fun t => by
      show u i (q (N + (t + n))) = u i (q (N + t)); rw [← add_assoc, hqper]),
      sum_range_periodic_window (e := fun t => u i (q t)) (hqper i) N, hq,
      sum_range_cyclePath]
    congr 1
    exact Equiv.sum_comp eq.symm (fun j => u i (ahat j))
  have hSpos : ∀ i, 0 < S i - n * minimaxValue u i := by
    intro i
    have hsplit : S i - n * minimaxValue u i = ∑ j, (u i (ahat j) - minimaxValue u i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsplit]
    exact Finset.sum_pos' (fun j _ => sub_nonneg.2 (minimax_le_nash hM (hahat j) i))
      ⟨i, Finset.mem_univ _, sub_pos.2 (hahatv i)⟩
  obtain ⟨L, -, hL⟩ := exists_nat_forall_lt (fun i => M - w i + 2 * γ * M)
    (fun i => S i - n * minimaxValue u i) hSpos
  obtain ⟨T0, -, hT0⟩ := exists_nat_forall_lt
    (fun i => 2 * γ * M + L * |S i| + L * n * |w i|) (fun _ => ε) fun _ => hε
  refine ⟨max T0 (L * n), fun T hT => ?_⟩
  set N := T - L * n with hN
  have hTN : T = N + L * n := by omega
  have hsumT : ∀ i, ∑ t ∈ Finset.Ico N T, u i (frTarget pth q N t) = L * S i := by
    intro i
    rw [Finset.sum_Ico_eq_sum_range, show T - N = L * n by omega, ← hqsum i N L]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [frTarget]
  have hsumN : ∀ i r, r ≤ N → ∑ t ∈ Finset.Ico r N, u i (frTarget pth q N t) =
      ∑ t ∈ Finset.range (N - r), u i (pth (r + t)) := by
    intro i r _
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun t ht => ?_
    have : r + t < N := by have := Finset.mem_range.1 ht; omega
    simp [frTarget, this]
  have hper := fun i => fr_periodic_sum hβ0 (hpper i) (hcyc i) (fun t => hM i (pth t)) (hwM i)
  refine ⟨frProfile u pth q N, frProfile_isFinNE u pth q N T (fun t _ _ => ?_)
    (fun i r hr _ => ?_), fun i => ?_⟩
  · rw [hq]
    exact hahat _
  · rw [← Finset.sum_Ico_consecutive _ hr.le (by omega : N ≤ T), hsumN i r hr.le, hsumT i]
    have h1 := hper i (N - r) r
    have h2 : bestReplyValue u i (pth r) ≤ M := by
      rw [← u_update_bestResp u i (pth r)]
      exact (le_abs_self _).trans (hM i _)
    have h3 := hL i
    obtain ⟨m, hm⟩ : ∃ m, N - r = m + 1 := ⟨N - r - 1, by omega⟩
    rw [hm] at h1 ⊢
    rw [show T - r - 1 = m + L * n by omega]
    have h4 : (m : ℝ) * minimaxValue u i ≤ m * w i :=
      mul_le_mul_of_nonneg_left (hwe i).le (Nat.cast_nonneg m)
    have h5 := (abs_le.1 h1).1
    push_cast at h1 h5 ⊢
    nlinarith
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hT0T : (T0 : ℝ) < T := by exact_mod_cast (show T0 < T by omega)
    have hval : finVal u (frProfile u pth q N) [] i T =
        ∑ t ∈ Finset.range N, u i (pth t) + L * S i := by
      unfold finVal
      change ∑ t ∈ Finset.range T, u i (outcome (frProfile u pth q N) t) = _
      rw [outcome_frProfile, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N)
        (by omega : N ≤ T), hsumN i 0 (Nat.zero_le N), hsumT i, Nat.sub_zero, Finset.range_eq_Ico]
      simp
    unfold finPayoff
    rw [hval]
    have h1 := hper i N 0
    simp only [zero_add] at h1
    have he : (∑ t ∈ Finset.range N, u i (pth t) + L * S i) / T - w i =
        ((∑ t ∈ Finset.range N, u i (pth t) - N * w i) + L * S i - (L * n : ℕ) * w i) / T := by
      rw [eq_div_iff hTpos.ne', sub_mul, div_mul_cancel₀ _ hTpos.ne']
      rw [hTN]
      push_cast
      ring
    rw [he, abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
    have h6 : |∑ t ∈ Finset.range N, u i (pth t) - N * w i + L * S i - (L * n : ℕ) * w i| ≤
        2 * γ * M + L * |S i| + L * n * |w i| := by
      refine (abs_sub _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add h1 ?_)) ?_
      · rw [abs_mul, Nat.abs_cast]
      · rw [abs_mul, Nat.abs_cast]
        push_cast
        exact le_rfl
    have := hT0 i
    nlinarith

/-- **Exercise 157.1** (O&R, p. 157). Extension of Proposition 156.1 to the case in which the
Nash equilibrium of `G` in which player `i`'s payoff exceeds `vᵢ` may depend on `i`: for every
strictly enforceable outcome `a*` and `ε > 0` there is `T*` such that for `T > T*` the
`T`-period repeated game has a Nash equilibrium in which each player's payoff is within `ε` of
`uᵢ(a*)`. (A special case of `claim_8_10_e`: the end phase plays `â(1), …, â(n)` in turn.) -/
theorem exercise_157_1 [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (hNE : ∀ i, ∃ a, IsStageNash u a ∧ minimaxValue u i < u i a)
    {astar : Profile A} (hstar : IsStrictlyEnforceableOutcome u astar) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinNE T u s ∧
      ∀ i, |finPayoff T u s i - u i astar| < ε := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite (A i)
  exact claim_8_10_e u hNE (def_8_3_v u ⟨astar, rfl⟩) hstar hε

/-! ## Subgame perfect equilibrium: Proposition 157.2 -/

/-- MWG12's stage Nash equilibrium (used throughout this module) is project 01's Nash
equilibrium of the strategic game `⟨N, (Aᵢ), (uᵢ)⟩`. -/
theorem isStageNash_iff [DecidableEq ι] (u : ι → Profile A → ℝ) (a : Profile A) :
    IsStageNash u a ↔ (StrategicGame.ofPayoff ⟨u⟩).IsNashEquilibrium a := by
  rw [StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- If the players play `a` after every history of length `< T`, the total payoff of player
`i` in the `k` periods after a history `h` with `|h| + k ≤ T` is `k uᵢ(a)`. -/
theorem finVal_of_play_eq {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A} {a : Profile A}
    (hs : ∀ h : RHist A, h.length < T → play s h = a) (i : ι) :
    ∀ k (h : RHist A), h.length + k ≤ T → finVal u s h i k = k * u i a := by
  intro k
  induction k with
  | zero => intro h _; simp [finVal_zero]
  | succ k ih =>
    intro h hk
    rw [finVal_succ, hs h (by omega), ih _ (by simp; omega)]
    push_cast
    ring

/-- Playing a Nash equilibrium `a` of `G` after every history of length `< T` is a subgame
perfect equilibrium of the `T`-period repeated game. -/
theorem isFinSPE_of_play_eq [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    {a : Profile A} (ha : IsStageNash u a) (hs : ∀ h : RHist A, h.length < T → play s h = a) :
    IsFinSPE T u s := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i b
  rw [hs h hh, finVal_of_play_eq hs i _ _ (by simp; omega),
    finVal_of_play_eq hs i _ _ (by omega), show T - h.length = T - h.length - 1 + 1 by omega]
  push_cast
  have := ha i b
  linarith

/-- The history-independent profile "play `a` after every history". -/
def constProfile (a : Profile A) : RProfile A := fun i _ => a i

/-- If `a` is a Nash equilibrium of `G`, playing `a` after every history is a subgame perfect
equilibrium of every `T`-period repeated game. -/
theorem isFinSPE_constProfile [DecidableEq ι] {u : ι → Profile A → ℝ} {a : Profile A}
    (ha : IsStageNash u a) (T : ℕ) : IsFinSPE T u (constProfile a) :=
  isFinSPE_of_play_eq ha fun _ _ => rfl

/-- **Proposition 157.2** (O&R, pp. 157-158). If the strategic game `G` has a unique Nash
equilibrium payoff profile (here: any two Nash equilibria of `G` give the same payoff profile;
no finiteness is needed), then for any `T` the action profile chosen after any (nonterminal)
history in any subgame perfect equilibrium of the `T`-period repeated game of `G` is a Nash
equilibrium of `G`. (Backward induction: the continuation payoffs after histories of each
length are history-independent, `proposition_157_2_value`.) -/
theorem proposition_157_2 [DecidableEq ι] {u : ι → Profile A → ℝ}
    (hG : ∀ a b, IsStageNash u a → IsStageNash u b → payoffVec u a = payoffVec u b)
    {T : ℕ} {s : RProfile A} (hs : IsFinSPE T u s) :
    ∀ h : RHist A, h.length < T → IsStageNash u (play s h) := by
  rw [isFinSPE_iff_oneShot] at hs
  have key : ∀ k (h h' : RHist A), h.length + k = T → h'.length + k = T →
      (∀ i, finVal u s h i k = finVal u s h' i k) ∧ (0 < k → IsStageNash u (play s h)) := by
    intro k
    induction k with
    | zero =>
      intro h h' _ _
      exact ⟨fun i => by simp [finVal_zero], fun h => absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      have hNE : ∀ h : RHist A, h.length + (k + 1) = T → IsStageNash u (play s h) := by
        intro h hk i b
        have h1 := hs h (by omega) i b
        rw [show T - h.length - 1 = k by omega, show T - h.length = k + 1 by omega,
          finVal_succ, (ih (h ++ [Function.update (play s h) i b]) (h ++ [play s h])
            (by simp; omega) (by simp; omega)).1 i] at h1
        linarith
      intro h h' hk hk'
      refine ⟨fun i => ?_, fun _ => hNE h hk⟩
      rw [finVal_succ, finVal_succ, (ih (h ++ [play s h]) (h' ++ [play s h']) (by simp; omega)
        (by simp; omega)).1 i]
      have := congrFun (hG _ _ (hNE h hk) (hNE h' hk')) i
      simp only [payoffVec] at this
      rw [this]
  intro h hh
  exact (key (T - h.length) h h (by omega) (by omega)).2 (by omega)

/-- **Proposition 157.2, payoffs.** Under the hypothesis of Proposition 157.2, if `w` is the
Nash equilibrium payoff profile of `G`, every subgame perfect equilibrium gives each player `i`
the total `(T − |h|) wᵢ` after every history `h` with `|h| ≤ T`. -/
theorem proposition_157_2_value [DecidableEq ι] {u : ι → Profile A → ℝ} {w : ι → ℝ}
    (hG : ∀ a, IsStageNash u a → payoffVec u a = w) {T : ℕ} {s : RProfile A}
    (hs : IsFinSPE T u s) (i : ι) :
    ∀ k (h : RHist A), h.length + k = T → finVal u s h i k = k * w i := by
  have hNE := proposition_157_2 (fun a b ha hb => (hG a ha).trans (hG b hb).symm) hs
  intro k
  induction k with
  | zero => intro h _; simp [finVal_zero]
  | succ k ih =>
    intro h hk
    rw [finVal_succ, ih _ (by simp; omega)]
    have := congrFun (hG _ (hNE h (by omega))) i
    simp only [payoffVec] at this
    rw [this]
    push_cast
    ring

/-- **Proposition 157.2, unique Nash equilibrium** (O&R, p. 157; the case of MWG Proposition
9.B.4 with a unique pure equilibrium, cf. `MWG.DynamicGames.proposition_9_B_4`). If `a` is the
unique Nash equilibrium of `G`, then playing `a` after every history is a subgame perfect
equilibrium of the `T`-period repeated game, and every subgame perfect equilibrium plays `a`
after every nonterminal history; in particular its outcome is `a` in every period. -/
theorem proposition_157_2_unique [DecidableEq ι] {u : ι → Profile A → ℝ} {a : Profile A}
    (ha : IsStageNash u a) (huniq : ∀ b, IsStageNash u b → b = a) (T : ℕ) :
    IsFinSPE T u (constProfile a) ∧ ∀ s, IsFinSPE T u s →
      (∀ h : RHist A, h.length < T → play s h = a) ∧ ∀ t < T, outcome s t = a := by
  refine ⟨isFinSPE_constProfile ha T, fun s hs => ?_⟩
  have hNE := proposition_157_2 (fun b c hb hc => by rw [huniq b hb, huniq c hc]) hs
  have hplay : ∀ h : RHist A, h.length < T → play s h = a := fun h hh => huniq _ (hNE h hh)
  refine ⟨hplay, fun t ht => hplay _ ?_⟩
  rw [length_histFrom]
  simpa using ht

/-! ## The finitely repeated Prisoner's Dilemma (claims 8_2_a, 8_2_c) -/

/-- The Prisoner's Dilemma has the unique (pure) Nash equilibrium `(D, D)` (in MWG12's form). -/
theorem pd_isStageNash_iff (a : Profile (fun _ : Fin 2 => Fin 2)) :
    IsStageNash pdU a ↔ a = prof2 1 1 := by
  constructor
  · intro ha
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    have h0 := ha 0 1
    have h1 := ha 1 1
    simp only [update_prof2_zero, update_prof2_one] at h0 h1
    revert h0 h1
    fin_cases x <;> fin_cases y <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · rintro rfl i b
    fin_cases i <;> fin_cases b <;>
      simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- **Claim** (O&R, §8.2, p. 134). "If the game is repeated a finite number of times then the
only Nash equilibrium outcome is that in which each player chooses `D` in every period" (via
Proposition 155.1: the unique Nash equilibrium payoff profile `(1, 1)` of the Prisoner's
Dilemma is its minmax profile, `claim_8_5_i`). -/
theorem claim_8_2_a (T : ℕ) (s : RProfile (fun _ : Fin 2 => Fin 2)) (hs : IsFinNE T pdU s) :
    ∀ t < T, outcome s t = prof2 1 1 := by
  have hG : ∀ a, IsStageNash pdU a → ∀ i, pdU i a = minimaxValue pdU i := by
    intro a ha i
    rw [(pd_isStageNash_iff a).1 ha, (claim_8_5_i i).1.1]
    fin_cases i <;> simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  exact fun t ht => (pd_isStageNash_iff _).1 (proposition_155_1 pdU hG hs t ht)

/-- **Claim** (O&R, §8.2, p. 135). "The finitely repeated Prisoner's Dilemma has a unique
subgame perfect equilibrium": a profile is a subgame perfect equilibrium of the `T`-period
repeated Prisoner's Dilemma iff it chooses `(D, D)` after every nonterminal history
(Proposition 157.2). -/
theorem claim_8_2_c (T : ℕ) (s : RProfile (fun _ : Fin 2 => Fin 2)) :
    IsFinSPE T pdU s ↔
      ∀ h : RHist (fun _ : Fin 2 => Fin 2), h.length < T → play s h = prof2 1 1 := by
  have hNE : IsStageNash pdU (prof2 1 1) := (pd_isStageNash_iff _).2 rfl
  refine ⟨fun hs => ?_, isFinSPE_of_play_eq hNE⟩
  exact (((proposition_157_2_unique hNE fun b hb => (pd_isStageNash_iff b).1 hb) T).2 s hs).1

/-- **Claim** (O&R, §8.2, p. 135), MWG cross-check: MWG's `proposition_9_B_4_instance` (MWG's
Prisoner's Dilemma, behaviour strategies, Fin-indexed histories): in the `T`-fold repetition,
confessing after every history is the unique subgame perfect Nash equilibrium even among mixed
behaviour strategy profiles. -/
theorem claim_8_2_c_mwg (T : ℕ) :
    MWG.DynamicGames.IsRSPNE (S := fun _ => MWG.SimultaneousMoveGames.S2 2 2)
      (fun _ => MWG.SimultaneousMoveGames.bimatrix MWG.SimultaneousMoveGames.pdU₁
        MWG.SimultaneousMoveGames.pdU₂) T
      (fun i _ _ => MWG.SimultaneousMoveGames.pureProfile
        (MWG.SimultaneousMoveGames.pp (1 : Fin 2) (1 : Fin 2)) i) ∧
    ∀ F, MWG.DynamicGames.IsRSPNE (S := fun _ => MWG.SimultaneousMoveGames.S2 2 2)
      (fun _ => MWG.SimultaneousMoveGames.bimatrix MWG.SimultaneousMoveGames.pdU₁
        MWG.SimultaneousMoveGames.pdU₂) T F →
      ∀ n < T, ∀ h, MWG.DynamicGames.rstage F n h = MWG.SimultaneousMoveGames.pureProfile
        (MWG.SimultaneousMoveGames.pp (1 : Fin 2) (1 : Fin 2)) :=
  MWG.DynamicGames.proposition_9_B_4_instance T

/-! ## Figure 158.1: a modified Prisoner's Dilemma (claims 8_10_i, j, k) -/

/-- The actions of Figure 158.1: `0` = `C`, `1` = `D`, `2` = `E`. -/
abbrev Fig158A := fun _ : Fin 2 => Fin 3

/-- The payoffs of the game of Figure 158.1 with `(E, E) ↦ (e, e)` (the book's `e = ½`, and
`e = 0` in the remark of p. 159). -/
def fig158U (e : ℝ) : Fin 2 → Profile Fig158A → ℝ :=
  (payoffTable ![![3, 0, 0], ![4, 1, 0], ![0, 0, e]] ![![3, 4, 0], ![0, 1, 0], ![0, 0, e]]).payoff

/-- **Figure 158.1** (O&R, p. 158). The modified Prisoner's Dilemma: `C` and `D` as in the
Prisoner's Dilemma, every outcome with exactly one `E` gives `(0, 0)` and `(E, E)` gives `(½, ½)`.
Its Nash equilibria are `(D, D)` and `(E, E)` (for `e > 0`). -/
theorem figure_158_1 :
    (∀ x y : Fin 2, fig158U (1 / 2) 0 (prof2 (x.castSucc) (y.castSucc)) =
      pdU 0 (prof2 x y) ∧ fig158U (1 / 2) 1 (prof2 (x.castSucc) (y.castSucc)) =
        pdU 1 (prof2 x y)) ∧
    (∀ i (x : Fin 3), x ≠ 2 → fig158U (1 / 2) i (prof2 x 2) = 0 ∧
      fig158U (1 / 2) i (prof2 2 x) = 0) ∧
    (∀ i, fig158U (1 / 2) i (prof2 2 2) = 1 / 2) ∧
    ∀ a, IsStageNash (fig158U (1 / 2)) a ↔ a = prof2 1 1 ∨ a = prof2 2 2 := by
  refine ⟨fun x y => ?_, fun i x hx => ?_, fun i => ?_, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · fin_cases x <;> fin_cases y <;>
      simp [fig158U, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂,
        payoffTable]
  · fin_cases i <;> fin_cases x <;> simp_all [fig158U, payoffTable]
  · fin_cases i <;> simp [fig158U, payoffTable]
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 3, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    have h01 := ha 0 1
    have h02 := ha 0 2
    have h11 := ha 1 1
    have h12 := ha 1 2
    simp only [update_prof2_zero, update_prof2_one] at h01 h02 h11 h12
    revert h01 h02 h11 h12
    fin_cases x <;> fin_cases y <;> norm_num [fig158U, payoffTable, prof2_inj]
  · rintro (rfl | rfl) i b <;> fin_cases i <;> fin_cases b <;>
      simp [fig158U, payoffTable]

/-- The transition of the (completed) strategy of p. 158, as a machine whose state is the pair
(period, "some player chose `D` in one of the first `T − 3` periods"). -/
def fig158Trans (T : ℕ) (q : ℕ × Bool) (x : Profile Fig158A) : ℕ × Bool :=
  (q.1 + 1, q.2 || decide (q.1 < T - 3 ∧ (x 0 = 1 ∨ x 1 = 1)))

/-- The output: `E` once some player chose `D` in one of the first `T − 3` periods, otherwise
`C` through period `T − 3` and `D` in the last three periods. -/
def fig158Out (T : ℕ) (q : ℕ × Bool) : Fin 3 := if q.2 then 2 else if q.1 < T - 3 then 0 else 1

/-- The machine of either player for the strategy of p. 158 (completed as in the corrections:
after a history with `E` but no `D` in the first `T − 3` periods the players continue as if
nothing happened). -/
def fig158Machine (T : ℕ) (i : Fin 2) : RMachine Fig158A i (ℕ × Bool) where
  init := (0, false)
  out := fig158Out T
  trans := fig158Trans T

/-- The strategy profile of p. 158 (both players use `fig158Machine`). -/
def fig158Profile (T : ℕ) : RProfile Fig158A := execProfile (fig158Machine T)

theorem fig158_foldl_fst (T : ℕ) (h : RHist Fig158A) (q : ℕ × Bool) :
    (h.foldl (fig158Trans T) q).1 = q.1 + h.length := by
  induction h generalizing q with
  | nil => simp
  | cons a h ih => rw [List.foldl_cons, ih]; simp [fig158Trans]; omega

theorem fig158_state_fst (T : ℕ) (i : Fin 2) (h : RHist Fig158A) :
    ((fig158Machine T i).state h).1 = h.length := by
  have := fig158_foldl_fst T h (0, false)
  change (h.foldl (fig158Trans T) (0, false)).1 = h.length
  simpa using this

theorem fig158_state_snd (T : ℕ) (i j : Fin 2) (h : RHist Fig158A) :
    ((fig158Machine T i).state h).2 = ((fig158Machine T j).state h).2 := rfl

theorem play_fig158Profile (T : ℕ) (h : RHist Fig158A) :
    play (fig158Profile T) h = prof2 (fig158Out T ((fig158Machine T 0).state h))
      (fig158Out T ((fig158Machine T 0).state h)) := by
  funext j
  fin_cases j <;> rfl

/-- The total payoff in the remaining `k` periods without punishment: `3` per period through
`T − 3` and `1` in each of the last three. -/
noncomputable def fig158V (k : ℕ) : ℝ := if 3 < k then 3 * k - 6 else k

/-- The value of the strategy profile of p. 158 from any history: `k e` once punishment has
started, `fig158V k` otherwise. -/
theorem fig158_value (e : ℝ) (T : ℕ) (i : Fin 2) :
    ∀ k (h : RHist Fig158A), h.length + k = T →
      finVal (fig158U e) (fig158Profile T) h i k =
        if ((fig158Machine T 0).state h).2 then k * e else fig158V k := by
  intro k
  induction k with
  | zero => intro h _; simp [finVal_zero, fig158V]
  | succ k ih =>
    intro h hk
    have hst := fig158_state_fst T 0 h
    rw [finVal_succ, ih _ (by simp; omega), Machine.state_append_singleton,
      play_fig158Profile]
    set q := (fig158Machine T 0).state h with hq
    obtain ⟨t, b⟩ := q
    simp only at hst
    subst hst
    cases b with
    | true =>
      simp only [fig158Machine, fig158Trans, fig158Out, Bool.true_or, ↓reduceIte]
      fin_cases i <;> simp [fig158U, payoffTable] <;> ring
    | false =>
      by_cases ht : h.length < T - 3
      · simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, ht]
        have hk3 : 3 < k + 1 := by omega
        rcases (show 3 < k ∨ k = 3 by omega) with h3 | rfl
        · fin_cases i <;> simp [fig158U, payoffTable, fig158V, hk3, h3] <;> ring
        · fin_cases i <;> simp [fig158U, payoffTable, fig158V] <;> norm_num
      · simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, ht]
        have hk3 : ¬ 3 < k + 1 := by omega
        have hk3' : ¬ 3 < k := by omega
        fin_cases i <;> simp [fig158U, payoffTable, fig158V, hk3, hk3'] <;> ring

/-- The (completed) strategy profile of p. 158 is a subgame perfect equilibrium of every
`T`-period repeated game of the game of Figure 158.1 with `(E, E) ↦ (e, e)`, `0 ≤ e ≤ ½`. -/
theorem fig158Profile_isFinSPE {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (T : ℕ) :
    IsFinSPE T (fig158U e) (fig158Profile T) := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i a
  obtain ⟨k, hk⟩ : ∃ k, T - h.length = k + 1 := ⟨T - h.length - 1, by omega⟩
  rw [hk, show k + 1 - 1 = k by omega, fig158_value e T i (k + 1) h (by omega),
    fig158_value e T i k _ (by simp; omega), Machine.state_append_singleton,
    play_fig158Profile]
  have hst := fig158_state_fst T 0 h
  generalize (fig158Machine T 0).state h = q at hst ⊢
  obtain ⟨t, b⟩ := q
  simp only at hst
  subst hst
  have hke : (k : ℝ) * e ≤ k * (1 / 2) := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg k)
  have hke0 : 0 ≤ (k : ℝ) * e := mul_nonneg (Nat.cast_nonneg k) he0
  cases b with
  | true =>
    simp only [fig158Machine, fig158Trans, fig158Out, Bool.true_or, ↓reduceIte]
    fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable] <;> nlinarith
  | false =>
    by_cases ht : h.length < T - 3
    · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have hk3' : 3 < k + 1 := by omega
      simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, ht]
      rcases (show 3 < k ∨ k = 3 by omega) with h3 | rfl
      · fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable, fig158V, hk3', h3] <;>
          nlinarith
      · fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable, fig158V] <;> nlinarith
    · have hk3 : ¬ 3 < k + 1 := by omega
      have hk3' : ¬ 3 < k := by omega
      simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, ht]
      fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable, fig158V, hk3, hk3'] <;>
        nlinarith

/-- On the equilibrium path of the strategy profile of p. 158 nobody is ever punished. -/
theorem fig158_state_histFrom (T t : ℕ) :
    (fig158Machine T 0).state (histFrom (fig158Profile T) [] t) = (t, false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [histFrom_succ', Machine.state_append_singleton, pathFrom, play_fig158Profile, ih]
    by_cases ht : t < T - 3 <;>
      simp [fig158Machine, fig158Trans, fig158Out, ht]

/-- The outcome of the strategy profile of p. 158: `(C, C)` through period `T − 3`, then
`(D, D)`. -/
theorem outcome_fig158Profile (T t : ℕ) :
    outcome (fig158Profile T) t = if t < T - 3 then prof2 0 0 else prof2 1 1 := by
  change play _ (histFrom _ [] t) = _
  rw [play_fig158Profile, fig158_state_histFrom]
  by_cases ht : t < T - 3 <;> simp [fig158Out, ht]

/-- **Claim** (O&R, §8.10.3, p. 158). In the `T`-period repeated game of the game of Figure
158.1 the strategy profile of p. 158 (completed as in the corrections) is a subgame perfect
equilibrium whose outcome is `(C, C)` in every period but the last three, in which it is
`(D, D)`; for `T ≥ 3` each player's average payoff is `(3(T − 3) + 3)/T`, which tends to `3`. -/
theorem claim_8_10_i :
    (∀ T, IsFinSPE T (fig158U (1 / 2)) (fig158Profile T)) ∧
    (∀ T t, outcome (fig158Profile T) t = if t < T - 3 then prof2 0 0 else prof2 1 1) ∧
    (∀ T i, 3 ≤ T → finPayoff T (fig158U (1 / 2)) (fig158Profile T) i =
      (3 * ((T : ℝ) - 3) + 3) / T) ∧
    ∀ i, Filter.Tendsto (fun T => finPayoff T (fig158U (1 / 2)) (fig158Profile T) i)
      Filter.atTop (nhds 3) := by
  have hpay : ∀ T i, 3 ≤ T → finPayoff T (fig158U (1 / 2)) (fig158Profile T) i =
      (3 * ((T : ℝ) - 3) + 3) / T := by
    intro T i hT
    unfold finPayoff
    rw [fig158_value _ T i T [] (by simp)]
    change (if (false = true) then _ else fig158V T) / T = _
    simp only [Bool.false_eq_true, ↓reduceIte, fig158V]
    rcases (show 3 < T ∨ T = 3 by omega) with h3 | rfl
    · simp only [h3, ↓reduceIte]
      ring
    · norm_num
  refine ⟨fun T => fig158Profile_isFinSPE (by norm_num) le_rfl T, outcome_fig158Profile,
    hpay, fun i => ?_⟩
  have hlim : Filter.Tendsto (fun T : ℕ => (3 : ℝ) - 6 / T) Filter.atTop (nhds (3 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 6)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with T hT
  rw [hpay T i hT]
  have : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  field_simp
  ring

/-- **Claim** (O&R, §8.10.3, p. 158). A player who deviates to `D` in a period up to `T − 3`
after a history in which the outcome was `(C, C)` in every previous period gains one unit of
payoff in that period, but then loses at least `1.5` units: with `k ≥ 3` periods left after the
deviation, the equilibrium gives `fig158V k` and the punishment `(E, E)` gives `k/2`
(`fig158_value`); the threat is credible since `(E, E)` is a Nash equilibrium of `G`. -/
theorem claim_8_10_j :
    (∀ i, fig158U (1 / 2) i (Function.update (prof2 0 0) i 1) - fig158U (1 / 2) i (prof2 0 0) =
      1) ∧
    (∀ k : ℕ, 3 ≤ k → 3 / 2 ≤ fig158V k - k * (1 / 2)) ∧
    IsStageNash (fig158U (1 / 2)) (prof2 2 2) := by
  refine ⟨fun i => ?_, fun k hk => ?_, ((figure_158_1.2.2.2 _).2 (Or.inr rfl))⟩
  · fin_cases i <;> simp [fig158U, payoffTable] <;> norm_num
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    unfold fig158V
    split_ifs <;> linarith

/-- **Claim** (O&R, §8.10.3, pp. 158-159). The same strategy profile is a subgame perfect
equilibrium also if the payoff profile `(½, ½)` is replaced by `(0, 0)`, in which case the
constituent game differs from the Prisoner's Dilemma only in that each player has an
additional weakly dominated action `E` (weakly dominated by `C`). -/
theorem claim_8_10_k :
    (∀ T, IsFinSPE T (fig158U 0) (fig158Profile T)) ∧
    (∀ x y : Fin 2, fig158U 0 0 (prof2 (x.castSucc) (y.castSucc)) = pdU 0 (prof2 x y) ∧
      fig158U 0 1 (prof2 (x.castSucc) (y.castSucc)) = pdU 1 (prof2 x y)) ∧
    (∀ y, fig158U 0 0 (prof2 2 y) ≤ fig158U 0 0 (prof2 0 y)) ∧
      fig158U 0 0 (prof2 2 0) < fig158U 0 0 (prof2 0 0) ∧
    (∀ x, fig158U 0 1 (prof2 x 2) ≤ fig158U 0 1 (prof2 x 0)) ∧
      fig158U 0 1 (prof2 0 2) < fig158U 0 1 (prof2 0 0) := by
  refine ⟨fun T => fig158Profile_isFinSPE le_rfl (by norm_num) T, fun x y => ?_, fun y => ?_,
    ?_, fun x => ?_, ?_⟩
  · fin_cases x <;> fin_cases y <;>
      simp [fig158U, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂,
        payoffTable]
  · fin_cases y <;> simp [fig158U, payoffTable]
  · simp [fig158U, payoffTable]
  · fin_cases x <;> simp [fig158U, payoffTable]
  · simp [fig158U, payoffTable]

/-! ## Definition (§8.10.1): the T-period game as project 05's extensive game -/

/-- The game form of the `T`-period repeated game (O&R, §8.10.1, p. 155): Def 137.1 with `∞`
replaced by `T`; the histories are the sequences of at most `T` outcomes, all players move after
every nonterminal history, and player `i`'s component of an outcome `a` is `aᵢ`. -/
abbrev finForm (ι : Type*) (A : ι → Type*) (T : ℕ) : SimultaneousGameForm ι (Profile A) A where
  form :=
    { H := {h | h.length ≤ T}
      nil_mem := by simp
      mem_of_append_mem := fun h k hk => by
        simp only [Set.mem_ofPred_eq, List.length_append] at hk ⊢
        omega
      player := fun _ => () }
  players _ := Set.univ
  comp i a := a i
  comp_inj _ _ _ _ _ hc := funext fun i => hc i (Set.mem_univ i)
  comp_prod h hh x _ := ⟨fun i => x i (Set.mem_univ i), by
    obtain ⟨-, a, ha⟩ := hh
    simpa using ha, fun _ _ => rfl⟩

theorem finForm_isNonterminal_iff [∀ i, Nonempty (A i)] (T : ℕ) (h : RHist A) :
    (finForm ι A T).form.IsNonterminal h ↔ h.length < T := by
  constructor
  · rintro ⟨-, a, ha⟩
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton] at ha
    omega
  · intro hh
    refine ⟨Set.mem_ofPred.2 hh.le, Classical.arbitrary _, ?_⟩
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
    omega

/-- The `T`-period game has a finite horizon (project 05's `HasFiniteHorizon`). -/
theorem finForm_hasFiniteHorizon (T : ℕ) : (finForm ι A T).form.HasFiniteHorizon :=
  ⟨T, fun _ hh => hh⟩

theorem finForm_isFiniteTerminal (T : ℕ) {h : RHist A} (hh : h.length = T) :
    (finForm ι A T).form.IsFiniteTerminal h :=
  ⟨Set.mem_ofPred.2 hh.le, fun a ha => by
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton] at ha
    omega⟩

theorem finForm_mem_actionSetOf [∀ i, Nonempty (A i)] (T : ℕ) (i : ι) {h : RHist A}
    (hh : h.length < T) (x : A i) : x ∈ (finForm ι A T).actionSetOf i h := by
  classical
  refine ⟨Function.update (Classical.arbitrary (Profile A)) i x, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
  omega

/-- A profile of `RStrategy`s as a profile of strategies of `finForm T` (only histories of length
`< T` are used). -/
def ofF [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) : Profile (finForm ι A T).Strategy :=
  fun i g => ⟨s i g.1, finForm_mem_actionSetOf T i ((finForm_isNonterminal_iff T g.1).1 g.2.1) _⟩

/-- A profile of strategies of `finForm T` as a profile of `RStrategy`s (arbitrary after
histories of length `≥ T`). -/
noncomputable def toF [∀ i, Nonempty (A i)] (T : ℕ) (σ : Profile (finForm ι A T).Strategy) :
    RProfile A :=
  fun i h => if hh : h.length < T then
    (σ i ⟨h, (finForm_isNonterminal_iff T h).2 hh, Set.mem_univ i⟩).1 else Classical.arbitrary _

theorem ofF_toF [∀ i, Nonempty (A i)] (T : ℕ) (σ : Profile (finForm ι A T).Strategy) :
    ofF T (toF T σ) = σ := by
  funext i g
  apply Subtype.ext
  have hg := (finForm_isNonterminal_iff T g.1).1 g.2.1
  simp [ofF, toF, hg]

/-- The action vector played after a nonterminal history is `play s h`. -/
theorem jointAct_ofF [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) (h : RHist A)
    (hh : (finForm ι A T).form.IsNonterminal h) :
    (finForm ι A T).jointAct (ofF T s) h hh = play s h :=
  ((finForm ι A T).eq_jointAct (ofF T s) hh (b := play s h)
    (by simpa using (finForm_isNonterminal_iff T h).1 hh) (fun _ _ => rfl)).symm

/-- The terminal history reached from `h` (`|h| ≤ T`) is `h` followed by the next `T − |h|`
outcomes of the path of `s` from `h`. -/
theorem outcomeFrom_ofF [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) (h : RHist A)
    (hh : h.length ≤ T) :
    ((finForm ι A T).outcomeFrom (ofF T s) h hh).1 = Sum.inl (histFrom s h (T - h.length)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = T - h.length := ⟨_, rfl⟩
  induction k generalizing h with
  | zero =>
    have hT : h.length = T := by omega
    rw [← hk, (finForm ι A T).outcomeFrom_of_isFiniteTerminal (ofF T s)
      (finForm_isFiniteTerminal T hT)]
    rfl
  | succ k ih =>
    have hn : (finForm ι A T).form.IsNonterminal h := (finForm_isNonterminal_iff T h).2 (by omega)
    have hmem : h ++ [play s h] ∈ (finForm ι A T).form.H := by
      simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
      omega
    rw [(finForm ι A T).outcomeFrom_eq_append' (ofF T s) hn hmem (jointAct_ofF T s h hn),
      ih (h ++ [play s h]) hmem (by simp; omega), ← hk, histFrom_succ]
    congr 2
    simp
    omega

/-- The sum of payoffs along `histFrom s h k`: the sum along `h` plus the payoff of the next `k`
periods. -/
theorem sum_map_histFrom (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (k : ℕ) :
    ((histFrom s h k).map (u i)).sum = (h.map (u i)).sum + finVal u s h i k := by
  induction k with
  | zero => simp [finVal_zero, histFrom_zero]
  | succ k ih =>
    rw [histFrom_succ', List.map_append, List.sum_append, ih, finVal, finVal,
      Finset.sum_range_succ]
    simp
    ring

/-- The payoff `∑ₜ uᵢ(aᵗ)/T` of a terminal history of the `T`-period game. -/
noncomputable def finTermPayoff (T : ℕ) (u : ι → Profile A → ℝ) (i : ι)
    (z : (finForm ι A T).form.Terminal) : ℝ :=
  Sum.elim (fun l => (l.map (u i)).sum / T) (fun _ => 0) z.1

/-- The `T`-period repeated game of `⟨N, (Aᵢ), (uᵢ)⟩` as project 05's extensive game with
perfect information and simultaneous moves, preferences represented by `∑ₜ uᵢ(aᵗ)/T`. -/
noncomputable abbrev finGame (T : ℕ) (u : ι → Profile A → ℝ) :
    SimultaneousGame ι (Profile A) A where
  form := finForm ι A T
  pref i := Kreps.ChoicePreferenceUtility.UtilityPref (finTermPayoff T u i)
  isPreference i := isPreference_of_represents (u := finTermPayoff T u i) fun _ _ => Iff.rfl

theorem finTermPayoff_outcomeFrom [∀ i, Nonempty (A i)] (T : ℕ) (u : ι → Profile A → ℝ)
    (s : RProfile A) (h : RHist A) (hh : h.length ≤ T) (i : ι) :
    finTermPayoff T u i ((finGame T u).form.outcomeFrom (ofF T s) h hh) =
      ((h.map (u i)).sum + finVal u s h i (T - h.length)) / T := by
  unfold finTermPayoff
  rw [show ((finGame T u).form.outcomeFrom (ofF T s) h hh).1 = _ from outcomeFrom_ofF T s h hh]
  simp only [Sum.elim_inl]
  rw [sum_map_histFrom]

theorem eq_ofF_update [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) (i : ι)
    (t : Profile (finForm ι A T).Strategy) (ht : others t i = others (ofF T s) i) :
    t = ofF T (Function.update s i (toF T t i)) := by
  funext j g
  apply Subtype.ext
  by_cases hj : j = i
  · subst hj
    have hg := (finForm_isNonterminal_iff T g.1).1 g.2.1
    simp [ofF, toF, hg]
  · rw [show (ofF T (Function.update s i (toF T t i)) j g).1 = s j g.1 by
      simp [ofF, Function.update_of_ne hj]]
    exact congrArg Subtype.val (congrFun (congrFun ht ⟨j, hj⟩) g)

theorem others_ofF_update [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A)
    (i : ι) (τ : RStrategy A i) :
    others (ofF T (Function.update s i τ)) i = others (ofF T s) i := by
  funext j g
  simp [others, ofF, Function.update_of_ne j.2]

/-- Our Nash equilibrium of the `T`-period game is project 05's Nash equilibrium of `finGame`. -/
theorem isFinNE_iff_isNashEquilibrium [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ)
    (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinNE T u s ↔ (finGame T u).IsNashEquilibrium (ofF T s) := by
  have key : ∀ (X : RProfile A) i, finTermPayoff T u i ((finGame T u).form.outcome (ofF T X)) =
      finPayoff T u X i := by
    intro X i
    have := finTermPayoff_outcomeFrom T u X [] (Nat.zero_le T) i
    simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero] at this
    exact this
  constructor
  · intro hs i t ht
    rw [eq_ofF_update T s i t ht]
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _
    rw [key, key]
    exact hs i _
  · intro hs i τ
    have := hs i (ofF T (Function.update s i τ)) (others_ofF_update T s i τ)
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _ at this
    rwa [key, key] at this

/-- Our subgame perfect equilibrium of the `T`-period game is project 05's subgame perfect
equilibrium (Def 97.2 with simultaneous moves) of `finGame`. -/
theorem isFinSPE_iff_isSubgamePerfect [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ)
    (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinSPE T u s ↔ (finGame T u).IsSubgamePerfect (ofF T s) := by
  have hdiv : ∀ (c a b : ℝ) (h : RHist A), h.length < T →
      ((c + a) / T ≤ (c + b) / T ↔ a ≤ b) := by
    intro c a b h hh
    have : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    rw [div_le_div_iff_of_pos_right this]
    constructor <;> intro h <;> linarith
  constructor
  · intro hs h hh i _ t ht
    have hlt := (finForm_isNonterminal_iff T h).1 hh
    rw [eq_ofF_update T s i t ht]
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _
    rw [finTermPayoff_outcomeFrom, finTermPayoff_outcomeFrom, hdiv _ _ _ h hlt]
    exact hs h hlt i _
  · intro hs h hh i τ
    have hn := (finForm_isNonterminal_iff T h).2 hh
    have := hs h hn i (Set.mem_univ i) (ofF T (Function.update s i τ)) (others_ofF_update T s i τ)
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _ at this
    rwa [finTermPayoff_outcomeFrom, finTermPayoff_outcomeFrom, hdiv _ _ _ h hh] at this

/-- **Definition** (O&R, §8.10.1, p. 155). The `T`-period repeated game of `⟨N, (Aᵢ), (uᵢ)⟩`:
the extensive game with perfect information and simultaneous moves `finGame T u` whose
histories are the sequences of at most `T` outcomes (Def 137.1 with `∞` replaced by `T`), in
which all players move after every nonterminal history (those of length `< T`), the terminal
histories are those of length `T`, and preferences are represented by `∑_{t=1}^T uᵢ(aᵗ)/T`. It
has a finite horizon, so project 05's one deviation property (`exercise_103_3_1`) applies; our
`IsFinNE`/`IsFinSPE` are its Nash and subgame perfect equilibria. -/
theorem def_8_10_a [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ) (u : ι → Profile A → ℝ) :
    (finGame T u).form.form.H = {h | h.length ≤ T} ∧
    (∀ h, (finGame T u).form.form.IsNonterminal h ↔ h.length < T) ∧
    (∀ h, h.length = T → (finGame T u).form.form.IsFiniteTerminal h) ∧
    (∀ h, (finGame T u).form.players h = Set.univ) ∧
    (∀ i (l : RHist A) (hl : (finGame T u).form.form.IsTerminal (Sum.inl l)),
      finTermPayoff T u i ⟨Sum.inl l, hl⟩ = (l.map (u i)).sum / T) ∧
    (finGame T u).form.form.HasFiniteHorizon ∧
    (∀ σ, (finGame T u).IsSubgamePerfect σ ↔ (finGame T u).NoProfitableOneDeviation σ) ∧
    (∀ s, IsFinNE T u s ↔ (finGame T u).IsNashEquilibrium (ofF T s)) ∧
    ∀ s, IsFinSPE T u s ↔ (finGame T u).IsSubgamePerfect (ofF T s) :=
  ⟨rfl, finForm_isNonterminal_iff T, fun _ => finForm_isFiniteTerminal T, fun _ => rfl,
    fun _ _ _ => rfl, finForm_hasFiniteHorizon T,
    (finGame T u).exercise_103_3_1 (finForm_hasFiniteHorizon T),
    isFinNE_iff_isNashEquilibrium T u, isFinSPE_iff_isSubgamePerfect T u⟩

end OR.RepeatedGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A perfect folk theorem for finitely repeated games (O&R §8.10.3, pp. 159-160)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.10.3 (pp. 159-160):
claim 8.10 (l) and Proposition 160.1 (Benoît and Krishna's perfect folk theorem for finitely
repeated games, stated without proof in the book), with the three-stage construction sketched
on pp. 159-160 (claim 8.10 (m)). Finite action sets throughout. Book period `t = 1, 2, …` is
Lean index `t = 0, 1, …`.

## Proposition 160.1 (proved in full)
* The three-stage machine `fpMachine` (`fpProfile`, `fpState`): state = (period, state of the
  machine of Proposition 151.1, stage-2 label). Stage 1 (`t < T1`) plays `a*` with the minmax
  punishments `P(j, ·)` and reconciliation states `C(j)` of Proposition 151.1 (`rwTrans`, no
  discounting); these run on through stage 2. A lone deviant `k` in stage 2 (`T1 ≤ t < T2`) is
  labelled and his worst stage Nash equilibrium `wst k` is played in every remaining period.
  Stage 3 (`t ≥ T2`) plays a sequence `e` of stage Nash equilibria (the players' better
  equilibria in turn).
* Finite-horizon sums of the 151.1 machine `rwSum` (`rwSum_inl`, `rwSum_inr`) and its one-shot
  check `rwFin_oneShot`; values `fpVal_some`, `fpVal_late`, `fpVal_early`, `fpVal_start`;
  `fp_oneShot`, `fpProfile_isFinSPE` (by the one deviation property `isFinSPE_iff_oneShot`),
  `fpProfile_finPayoff` (payoff within `2RM/T` of `uᵢ(a*)`).
* `claim_8_10_m`: the stage lengths `L`, `Q`, `R` do not depend on `T`; `proposition_160_1`;
  `proposition_160_1_example` (a game satisfying all hypotheses, `fp160U`).

## Claim 8.10 (l)
Nash reversion machine `nrMachine` (cycle with average `w`, then `â`; `ǎ` for ever after a
deviation before the last `R` periods): `nrProfile_isFinSPE`, `claim_8_10_l_of_le` (needs only
`wᵢ ≥ uᵢ(ǎ)`), `claim_8_10_l` (book form, with "feasible" and "approximately" added),
`claim_8_10_l_fig158`.

## Departures
The book's sketch is not an SPE as literally stated: a stage-2 deviation "ignored until the
beginning of the third stage" leaves the deviant free to deviate again in every remaining
stage-2 period at no extra cost (profitable when `a*ᵢ` is not a best response to `a*₋ᵢ`). We
punish a stage-2 deviant at once with his worst Nash equilibrium. Reconciliation states last
until the end of stage 2. Only `uᵢ(a(i)) ≤ uᵢ(a*)` (weak) is used. See the corrections file.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Finite sums along the conforming run of the machine of Proposition 151.1 -/

/-- Player `i`'s total payoff in `m` periods of the conforming run of the machine of
Proposition 151.1 from the state `σ`. -/
noncomputable def rwSum [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (σ : RWState ι)
    (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, u i (rwOutP u a0 a (rwDec^[n] σ))

theorem rwSum_zero [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (σ : RWState ι) :
    rwSum u a0 a i σ 0 = 0 := by
  simp [rwSum]

theorem rwSum_succ [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (σ : RWState ι)
    (m : ℕ) :
    rwSum u a0 a i σ (m + 1) = u i (rwOutP u a0 a σ) + rwSum u a0 a i (rwDec σ) m := by
  unfold rwSum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

theorem rwOutP_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (c : Option ι) :
    rwOutP u a0 a (.inl c) = rwTarget a0 a c := rfl

theorem rwOutP_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (j : ι) (n : ℕ) :
    rwOutP u a0 a (.inr (j, n)) = punProf u j := rfl

/-- In `C(c)` the conforming run stays in `C(c)`. -/
theorem rwSum_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (c : Option ι)
    (m : ℕ) : rwSum u a0 a i (.inl c) m = m * u i (rwTarget a0 a c) := by
  unfold rwSum
  simp only [rwDec_iterate_inl, rwOutP_inl, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- From `P(j, n + 1)`: `n + 1` periods of punishment of `j`, then `a(j)`. -/
theorem rwSum_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i j : ι) (n r : ℕ) :
    rwSum u a0 a i (.inr (j, n)) (n + 1 + r) = (n + 1) * u i (punProf u j) + r * u i (a j) := by
  induction n with
  | zero =>
    rw [show 0 + 1 + r = r + 1 by omega, rwSum_succ, rwOutP_inr,
      show rwDec (.inr (j, 0) : RWState ι) = .inl (some j) from rfl, rwSum_inl]
    change _ + _ * u i (a j) = _
    push_cast
    ring
  | succ n ih =>
    rw [show n + 1 + 1 + r = (n + 1 + r) + 1 by omega, rwSum_succ, rwOutP_inr,
      show rwDec (.inr (j, n + 1) : RWState ι) = .inr (j, n) from rfl, ih]
    push_cast
    ring

theorem rwSum_ge [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {M : ℝ} (hM : ∀ i b, |u i b| ≤ M) (a0 : Profile A)
    (a : ι → Profile A) (i : ι) (σ : RWState ι) (m : ℕ) : -(m * M) ≤ rwSum u a0 a i σ m := by
  unfold rwSum
  have : ∑ _n ∈ Finset.range m, (-M) ≤ ∑ n ∈ Finset.range m, u i (rwOutP u a0 a (rwDec^[n] σ)) :=
    Finset.sum_le_sum fun n _ => (abs_le.1 (hM i _)).1
  simpa using this

/-- **The one-deviation check of the machine of Proposition 151.1 over a finite horizon** of
`m` periods (total payoffs, no discounting): if at least `D + L + 1` periods remain, where the
punishment length `L` satisfies the first condition (`H1`) and `D` the reward condition
(`H2`), no player gains by a one-period deviation in any reachable state. -/
theorem rwFin_oneShot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {L D m : ℕ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) (hL : 1 ≤ L) (hm : D + L + 1 ≤ m)
    (hv : ∀ i, minimaxValue u i ≤ u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (H1 : ∀ i c, M - u i (rwTarget a0 a c) ≤ L * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, j ≠ i → 2 * L * M ≤ D * (u i (a j) - u i (a i)))
    {σ : RWState ι} (hσ : ∀ j n, σ = .inr (j, n) → n < L) (i : ι) (b : A i) :
    u i (Function.update (rwOutP u a0 a σ) i b) +
        rwSum u a0 a i (rwTrans u a0 a L σ (Function.update (rwOutP u a0 a σ) i b)) (m - 1) ≤
      rwSum u a0 a i σ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i (rwOutP u a0 a σ))
  have hux := (abs_le.1 (hM i (Function.update (rwOutP u a0 a σ) i b))).2
  have hvM : |minimaxValue u i| ≤ M := by
    rw [← u_punProf_self u i]
    exact hM i _
  by_cases hb : b = rwOut u a0 a i σ
  · have hx : Function.update (rwOutP u a0 a σ) i b = rwOutP u a0 a σ := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hx, rwTrans_conform, rwSum_succ]
  obtain ⟨r, rfl⟩ : ∃ r, m' = L + r := ⟨m' - L, by omega⟩
  have hdevsum : ∀ q : RWState ι, (∀ n, q ≠ .inr (i, n)) → b ≠ rwOut u a0 a i q →
      rwSum u a0 a i (rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b)) (L + r) =
        L * minimaxValue u i + r * u i (a i) := by
    intro q hq hbq
    rw [rwTrans_dev u a0 a L hq hbq]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, rwSum_inr, u_punProf_self u i]
    push_cast
    ring
  have hLr : (L : ℝ) ≥ 1 := by exact_mod_cast hL
  have hDr : (D : ℝ) ≤ r := by exact_mod_cast (show D ≤ r by omega)
  rcases σ with c | ⟨j, n⟩
  · rw [hdevsum _ (fun n => Sum.inl_ne_inr) hb, rwSum_inl]
    have hwc : u i (a i) ≤ u i (rwTarget a0 a c) := by
      rcases c with _ | j
      · exact h0i i
      · by_cases hj : j = i
        · rw [hj]
          exact le_rfl
        · exact hji i j hj
    have hH := H1 i c
    rw [rwOutP_inl] at hux ⊢
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hwc (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · by_cases hj : j = i
    · subst hj
      rw [rwTrans_self_punish, rwSum_succ]
      have hx : Function.update (rwOutP u a0 a (.inr (j, n))) j b =
          Function.update (punish u j) j b := by
        change Function.update (punProf u j) j b = _
        simp [punProf]
      have hle : u j (Function.update (rwOutP u a0 a (.inr (j, n))) j b) ≤
          u j (rwOutP u a0 a (.inr (j, n))) := by
        rw [hx, rwOutP_inr, u_punProf_self u j]
        exact u_update_punish_le u j b
      linarith
    · have hq' : ∀ k, (.inr (j, n) : RWState ι) ≠ .inr (i, k) := fun k hk => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
        exact hj hk.1
      have hn := hσ j n rfl
      obtain ⟨s, hs⟩ : ∃ s, L + r + 1 = n + 1 + s := ⟨L + r - n, by omega⟩
      rw [hdevsum _ hq' hb, hs, rwSum_inr]
      have hsr : (s : ℝ) = L + r - n := by
        have : (s : ℝ) + n + 1 = L + r + 1 := by exact_mod_cast (by omega : s + n + 1 = L + r + 1)
        linarith
      have hnL : (n : ℝ) + 1 ≤ L := by exact_mod_cast hn
      have hp := abs_le.1 (hM i (punProf u j))
      have hvi := hv i
      have hwij := hji i j hj
      have hH := H2 i j hj
      have hv' := abs_le.1 hvM
      rw [hsr]
      nlinarith [mul_le_mul_of_nonneg_right hDr (sub_nonneg.2 hwij),
        mul_nonneg (sub_nonneg.2 hnL) hM0, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          (by linarith : 0 ≤ M - minimaxValue u i),
        mul_nonneg (by linarith : (0 : ℝ) ≤ L - n) (by linarith : 0 ≤ u i (a i) - minimaxValue u i),
        mul_nonneg (by linarith : (0 : ℝ) ≤ L - n) (sub_nonneg.2 hwij),
        mul_nonneg (by linarith : (0 : ℝ) ≤ n + 1) (by linarith : 0 ≤ M + u i (punProf u j))]

/-! ## The three-stage machine of Proposition 160.1 -/

/-- The states of the machine of Proposition 160.1: the period `t`, the state `σ` of the
machine of Proposition 151.1 (stages 1 and 2), and the stage-2 label `λ` (`some k` once player
`k` alone has deviated in stage 2). -/
abbrev FPState (ι : Type*) := ℕ × RWState ι × Option ι

/-- The transition function of Proposition 160.1 (common to all players), with stage 1 the
periods `t < T1`, stage 2 the periods `T1 ≤ t < T2`, stage 3 the periods `t ≥ T2`. The
component `σ` follows the transitions of Proposition 151.1 throughout; the label records the
first lone deviant (from the prescribed profile) of stage 2 and is never changed afterwards. -/
noncomputable def fpTrans [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L T1 T2 : ℕ)
    (q : FPState ι) (x : Profile A) : FPState ι :=
  (q.1 + 1, rwTrans u a0 a L q.2.1 x,
    q.2.2.elim (if T1 ≤ q.1 ∧ q.1 < T2 then aloneDeviant (rwOutP u a0 a q.2.1) x else none) some)

/-- The action profile prescribed in a state of the machine of Proposition 160.1: the worst Nash
equilibrium `wst k` of `k` once `k` is labelled; otherwise the output of the machine of
Proposition 151.1 in stages 1 and 2 and the Nash equilibrium `e (t − T2)` in stage 3. -/
noncomputable def fpOutP [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (T2 : ℕ) (q : FPState ι) : Profile A :=
  q.2.2.elim (if q.1 < T2 then rwOutP u a0 a q.2.1 else e (q.1 - T2)) wst

/-- **The machine of Proposition 160.1** (O&R, pp. 159-160) for player `i`. -/
noncomputable def fpMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) :
    RMachine A i (FPState ι) where
  init := (0, .inl none, none)
  out q := fpOutP u a0 a wst e T2 q i
  trans := fpTrans u a0 a L T1 T2

/-- The strategy profile executed by the machines of Proposition 160.1. -/
noncomputable def fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) : RProfile A :=
  execProfile (fpMachine u a0 a wst e L T1 T2)

/-- The (common) state of the machines of Proposition 160.1 after the history `h`. -/
noncomputable def fpState [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L T1 T2 : ℕ) (h : RHist A) : FPState ι :=
  h.foldl (fpTrans u a0 a L T1 T2) (0, .inl none, none)

/-- The next state when every player follows the machines. -/
noncomputable def fpStep [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (q : FPState ι) : FPState ι :=
  fpTrans u a0 a L T1 T2 q (fpOutP u a0 a wst e T2 q)

/-- Player `i`'s total payoff in `k` conforming periods of the machines from the state `q`. -/
noncomputable def fpVal [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (q : FPState ι) (k : ℕ) :
    ℝ :=
  ∑ n ∈ Finset.range k, u i (fpOutP u a0 a wst e T2 ((fpStep u a0 a wst e L T1 T2)^[n] q))

theorem fpMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) :
    (fpMachine u a0 a wst e L T1 T2 i).Executes (fpProfile u a0 a wst e L T1 T2 i) :=
  fun _ => rfl

theorem play_fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (h : RHist A) :
    play (fpProfile u a0 a wst e L T1 T2) h =
      fpOutP u a0 a wst e T2 (fpState u a0 a L T1 T2 h) := rfl

theorem fpState_append_singleton [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L T1 T2 : ℕ) (h : RHist A) (x : Profile A) :
    fpState u a0 a L T1 T2 (h ++ [x]) = fpTrans u a0 a L T1 T2 (fpState u a0 a L T1 T2 h) x := by
  simp [fpState, List.foldl_append]

/-- The period component of the state is the length of the history. -/
theorem fpState_fst [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L T1 T2 : ℕ) (h : RHist A) :
    (fpState u a0 a L T1 T2 h).1 = h.length := by
  have key : ∀ (g : RHist A) (q : FPState ι),
      (g.foldl (fpTrans u a0 a L T1 T2) q).1 = q.1 + g.length := by
    intro g
    induction g with
    | nil => simp
    | cons b g ih =>
      intro q
      rw [List.foldl_cons, ih]
      simp [fpTrans]
      omega
  rw [fpState, key]
  simp

/-- The second component of the state is the state of the machine of Proposition 151.1. -/
theorem fpState_snd [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L T1 T2 : ℕ) (h : RHist A) :
    (fpState u a0 a L T1 T2 h).2.1 = rwState u a0 a L h := by
  have key : ∀ (g : RHist A) (q : FPState ι),
      (g.foldl (fpTrans u a0 a L T1 T2) q).2.1 = g.foldl (rwTrans u a0 a L) q.2.1 := by
    intro g
    induction g with
    | nil => simp
    | cons b g ih =>
      intro q
      rw [List.foldl_cons, ih]
      rfl
  rw [fpState, key]
  rfl

/-- The path of play after any history: the outputs along the conforming run from the current
state. -/
theorem pathFrom_fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (h : RHist A) (t : ℕ) :
    pathFrom (fpProfile u a0 a wst e L T1 T2) h t =
      fpOutP u a0 a wst e T2 ((fpStep u a0 a wst e L T1 T2)^[t] (fpState u a0 a L T1 T2 h)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [pathFrom_succ, ih, fpState_append_singleton, play_fpProfile]
    rfl

theorem finVal_fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (h : RHist A) (i : ι) (k : ℕ) :
    finVal u (fpProfile u a0 a wst e L T1 T2) h i k =
      fpVal u a0 a wst e L T1 T2 i (fpState u a0 a L T1 T2 h) k := by
  unfold finVal fpVal
  exact Finset.sum_congr rfl fun t _ => by rw [pathFrom_fpProfile]

theorem fpVal_succ [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (q : FPState ι) (k : ℕ) :
    fpVal u a0 a wst e L T1 T2 i q (k + 1) =
      u i (fpOutP u a0 a wst e T2 q) +
        fpVal u a0 a wst e L T1 T2 i (fpStep u a0 a wst e L T1 T2 q) k := by
  unfold fpVal
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

/-- Once a player `κ` is labelled, `wst κ` is played in every remaining period. -/
theorem fpVal_some [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i κ : ι) (k t : ℕ) (σ : RWState ι) :
    fpVal u a0 a wst e L T1 T2 i (t, σ, some κ) k = k * u i (wst κ) := by
  induction k generalizing t σ with
  | zero => simp [fpVal]
  | succ k ih =>
    rw [fpVal_succ]
    change u i (wst κ) + fpVal u a0 a wst e L T1 T2 i (t + 1, _, some κ) k = _
    rw [ih]
    push_cast
    ring

/-- In stage 3 without a label the Nash equilibria `e` are played. -/
theorem fpVal_late [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (k : ℕ) :
    ∀ t (σ : RWState ι), T2 ≤ t →
      fpVal u a0 a wst e L T1 T2 i (t, σ, none) k =
        ∑ m ∈ Finset.range k, u i (e (t - T2 + m)) := by
  induction k with
  | zero => simp [fpVal]
  | succ k ih =>
    intro t σ ht
    have hnt : ¬ t < T2 := by omega
    rw [fpVal_succ, Finset.sum_range_succ']
    have hout : fpOutP u a0 a wst e T2 (t, σ, none) = e (t - T2) := by
      simp [fpOutP, hnt]
    have hstep : fpStep u a0 a wst e L T1 T2 (t, σ, none) =
        (t + 1, rwTrans u a0 a L σ (e (t - T2)), none) := by
      simp [fpStep, fpTrans, hout, hnt]
    rw [hout, hstep, ih (t + 1) _ (by omega)]
    have hs : ∀ m, t + 1 - T2 + m = t - T2 + (m + 1) := fun m => by omega
    simp only [hs, add_zero]
    ring

/-- In stages 1 and 2 without a label the conforming run is that of Proposition 151.1. -/
theorem fpStep_early [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) {t : ℕ} (ht : t < T2) (σ : RWState ι) :
    fpStep u a0 a wst e L T1 T2 (t, σ, none) = (t + 1, rwDec σ, none) := by
  have hout : fpOutP u a0 a wst e T2 (t, σ, none) = rwOutP u a0 a σ := by
    simp [fpOutP, ht]
  simp only [fpStep, fpTrans, hout, rwTrans_conform, aloneDeviant_self, ite_self, Option.elim]

theorem fpVal_early [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (m k : ℕ) :
    ∀ t (σ : RWState ι), t + m = T2 →
      fpVal u a0 a wst e L T1 T2 i (t, σ, none) (m + k) =
        rwSum u a0 a i σ m + fpVal u a0 a wst e L T1 T2 i (T2, rwDec^[m] σ, none) k := by
  induction m with
  | zero =>
    intro t σ ht
    simp only [add_zero] at ht
    subst ht
    simp [rwSum_zero]
  | succ m ih =>
    intro t σ ht
    have ht2 : t < T2 := by omega
    have hout : fpOutP u a0 a wst e T2 (t, σ, none) = rwOutP u a0 a σ := by
      simp [fpOutP, ht2]
    rw [show m + 1 + k = (m + k) + 1 by omega, fpVal_succ, fpStep_early u a0 a wst e L T1 T2 ht2,
      ih (t + 1) _ (by omega), rwSum_succ, hout, Function.iterate_succ_apply]
    ring

/-- Player `i`'s total payoff from the start of the `T`-period game:
`T2·uᵢ(a*) + ∑ₘ uᵢ(e m)`. -/
theorem fpVal_start [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 T : ℕ) (hT : T2 ≤ T) (i : ι) :
    finVal u (fpProfile u a0 a wst e L T1 T2) [] i T =
      T2 * u i a0 + ∑ m ∈ Finset.range (T - T2), u i (e m) := by
  rw [finVal_fpProfile, show T = T2 + (T - T2) by omega,
    show fpState u a0 a L T1 T2 [] = (0, .inl none, none) from rfl,
    fpVal_early u a0 a wst e L T1 T2 i T2 (T - T2) 0 _ (by omega), rwSum_inl,
    rwDec_iterate_inl, fpVal_late u a0 a wst e L T1 T2 i _ _ _ le_rfl,
    show T2 + (T - T2) - T2 = T - T2 by omega]
  simp [rwTarget]

/-- **The one-deviation check of the machine of Proposition 160.1** in every reachable state:
stage 3 and labelled states play stage Nash equilibria and the continuation does not depend on
the current actions; a stage-2 deviant is held to his worst Nash equilibrium payoff for the rest
of the game (condition `H3`); a stage-1 deviation is checked by `rwFin_oneShot` (at least
`T2 − T1 + 1` periods remain before stage 3). -/
theorem fp_oneShot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {wst : ι → Profile A}
    {e : ℕ → Profile A} {L T1 T2 T : ℕ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) (hL : 1 ≤ L) (hT12 : T1 + L ≤ T2) (hT2 : T2 ≤ T)
    (hv : ∀ i, minimaxValue u i ≤ u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (hwst : ∀ k, IsStageNash u (wst k)) (he : ∀ m, IsStageNash u (e m))
    (H1 : ∀ i c, M - u i (rwTarget a0 a c) ≤ L * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, j ≠ i → 2 * L * M ≤ ((T2 - T1 - L : ℕ) : ℝ) * (u i (a j) - u i (a i)))
    (H3 : ∀ i, 2 * ((T2 - T1 : ℕ) : ℝ) * M ≤
      ∑ m ∈ Finset.range (T - T2), u i (e m) - ((T - T2 : ℕ) : ℝ) * u i (wst i))
    {t : ℕ} (ht : t < T) {σ : RWState ι} (hσ : ∀ j n, σ = .inr (j, n) → n < L)
    (l : Option ι) (i : ι) (b : A i) :
    u i (Function.update (fpOutP u a0 a wst e T2 (t, σ, l)) i b) +
        fpVal u a0 a wst e L T1 T2 i (fpTrans u a0 a L T1 T2 (t, σ, l)
          (Function.update (fpOutP u a0 a wst e T2 (t, σ, l)) i b)) (T - t - 1) ≤
      fpVal u a0 a wst e L T1 T2 i (t, σ, l) (T - t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i a0)
  obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  by_cases hb : b = fpOutP u a0 a wst e T2 (t, σ, l) i
  · have hxe : Function.update (fpOutP u a0 a wst e T2 (t, σ, l)) i b =
        fpOutP u a0 a wst e T2 (t, σ, l) := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hxe, fpVal_succ]
    exact le_rfl
  rcases l with _ | κ
  swap
  · have hstep : fpTrans u a0 a L T1 T2 (t, σ, some κ)
        (Function.update (fpOutP u a0 a wst e T2 (t, σ, some κ)) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (wst κ) i b), some κ) := rfl
    rw [hstep, fpVal_some, fpVal_succ]
    change _ ≤ u i (wst κ) + fpVal u a0 a wst e L T1 T2 i (t + 1, _, some κ) k
    rw [fpVal_some]
    have hNE : u i (Function.update (wst κ) i b) ≤ u i (wst κ) := hwst κ i b
    change u i (Function.update (wst κ) i b) + _ ≤ _
    linarith
  by_cases ht2 : t < T2
  swap
  · have hout : fpOutP u a0 a wst e T2 (t, σ, none) = e (t - T2) := by
      simp [fpOutP, ht2]
    have hstep : fpTrans u a0 a L T1 T2 (t, σ, none)
        (Function.update (fpOutP u a0 a wst e T2 (t, σ, none)) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (e (t - T2)) i b), none) := by
      simp [fpTrans, ht2, hout]
    rw [hstep, fpVal_late u a0 a wst e L T1 T2 i k (t + 1) _ (by omega),
      fpVal_late u a0 a wst e L T1 T2 i (k + 1) t σ (by omega), Finset.sum_range_succ', hout]
    have hNE : u i (Function.update (e (t - T2)) i b) ≤ u i (e (t - T2)) := he _ i b
    have hs : ∀ m, t + 1 - T2 + m = t - T2 + (m + 1) := fun m => by omega
    simp only [hs, add_zero]
    linarith
  have hout : fpOutP u a0 a wst e T2 (t, σ, none) = rwOutP u a0 a σ := by
    simp [fpOutP, ht2]
  rw [hout] at hb ⊢
  have hval : ∀ σ' : RWState ι, fpVal u a0 a wst e L T1 T2 i (t, σ', none)
      ((T2 - t) + (T - T2)) = rwSum u a0 a i σ' (T2 - t) +
        ∑ m ∈ Finset.range (T - T2), u i (e m) := by
    intro σ'
    rw [fpVal_early u a0 a wst e L T1 T2 i (T2 - t) (T - T2) t σ' (by omega),
      fpVal_late u a0 a wst e L T1 T2 i _ T2 _ le_rfl]
    simp only [Nat.sub_self, zero_add]
  rw [show k + 1 = (T2 - t) + (T - T2) by omega, hval]
  by_cases ht1 : T1 ≤ t
  · have hdev : aloneDeviant (rwOutP u a0 a σ) (Function.update (rwOutP u a0 a σ) i b) =
        some i := by
      refine aloneDeviant_eq_some ?_ fun j hj => Function.update_of_ne hj _ _
      rw [Function.update_self]
      exact hb
    have hstep : fpTrans u a0 a L T1 T2 (t, σ, none) (Function.update (rwOutP u a0 a σ) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (rwOutP u a0 a σ) i b), some i) := by
      simp [fpTrans, ht1, ht2, hdev]
    rw [hstep, fpVal_some]
    have hW := rwSum_ge hM a0 a i σ (T2 - t)
    have hux := (abs_le.1 (hM i (Function.update (rwOutP u a0 a σ) i b))).2
    have hw := (abs_le.1 (hM i (wst i))).2
    have hH := H3 i
    have hkc : (k : ℝ) = ((T2 - t : ℕ) : ℝ) - 1 + ((T - T2 : ℕ) : ℝ) := by
      have h1 : (k : ℝ) + 1 = ((T2 - t : ℕ) : ℝ) + ((T - T2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 = (T2 - t) + (T - T2))
      linarith
    have hQ : ((T2 - t : ℕ) : ℝ) ≤ ((T2 - T1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : T2 - t ≤ T2 - T1)
    have hm1 : (1 : ℝ) ≤ ((T2 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ T2 - t)
    rw [hkc]
    nlinarith [mul_le_mul_of_nonneg_right hQ hM0,
      mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ ((T2 - t : ℕ) : ℝ) - 1)]
  · have hstep : fpTrans u a0 a L T1 T2 (t, σ, none) (Function.update (rwOutP u a0 a σ) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (rwOutP u a0 a σ) i b), none) := by
      simp [fpTrans, ht1]
    rw [hstep, show k = (T2 - (t + 1)) + (T - T2) by omega,
      fpVal_early u a0 a wst e L T1 T2 i (T2 - (t + 1)) (T - T2) (t + 1) _ (by omega),
      fpVal_late u a0 a wst e L T1 T2 i _ T2 _ le_rfl]
    simp only [Nat.sub_self, zero_add]
    have key := rwFin_oneShot (D := T2 - T1 - L) (m := T2 - t) hM hL (by omega) hv h0i hji H1
      H2 hσ i b
    rw [show T2 - t - 1 = T2 - (t + 1) by omega] at key
    linarith

/-- **The machine profile of Proposition 160.1 is a subgame perfect equilibrium** of the
`T`-period repeated game whenever `L ≥ 1`, `T1 + L ≤ T2 ≤ T`, `wst` and `e` are stage Nash
equilibria, and the conditions `H1` (length of punishment), `H2` (length of stage 2) and `H3`
(stage 3 rewards outweigh a stage-2 deviation) hold. -/
theorem fpProfile_isFinSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {wst : ι → Profile A}
    {e : ℕ → Profile A} {L T1 T2 T : ℕ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) (hL : 1 ≤ L) (hT12 : T1 + L ≤ T2) (hT2 : T2 ≤ T)
    (hv : ∀ i, minimaxValue u i ≤ u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (hwst : ∀ k, IsStageNash u (wst k)) (he : ∀ m, IsStageNash u (e m))
    (H1 : ∀ i c, M - u i (rwTarget a0 a c) ≤ L * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, j ≠ i → 2 * L * M ≤ ((T2 - T1 - L : ℕ) : ℝ) * (u i (a j) - u i (a i)))
    (H3 : ∀ i, 2 * ((T2 - T1 : ℕ) : ℝ) * M ≤
      ∑ m ∈ Finset.range (T - T2), u i (e m) - ((T - T2 : ℕ) : ℝ) * u i (wst i)) :
    IsFinSPE T u (fpProfile u a0 a wst e L T1 T2) := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i b
  rw [finVal_fpProfile, finVal_fpProfile, fpState_append_singleton, play_fpProfile]
  have h1 := fpState_fst u a0 a L T1 T2 h
  have h2 := fpState_snd u a0 a L T1 T2 h
  have hgood := rwState_good u a0 a hL h
  generalize fpState u a0 a L T1 T2 h = q at h1 h2 ⊢
  obtain ⟨t, σ, l⟩ := q
  simp only at h1 h2
  subst h1 h2
  exact fp_oneShot hM hL hT12 hT2 hv h0i hji hwst he H1 H2 H3 hh hgood l i b

/-- The payoff of the machine profile of Proposition 160.1 is within `2RM/T` of `uᵢ(a*)`, where
`R = T − T2` is the length of stage 3 and `M` bounds the payoffs. -/
theorem fpProfile_finPayoff [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {M : ℝ} (hM : ∀ i b, |u i b| ≤ M)
    (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A) (e : ℕ → Profile A)
    {L T1 T2 T : ℕ} (hT2 : T2 ≤ T) (hT : 0 < T) (i : ι) :
    |finPayoff T u (fpProfile u a0 a wst e L T1 T2) i - u i a0| ≤
      2 * ((T - T2 : ℕ) : ℝ) * M / T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  unfold finPayoff
  rw [fpVal_start u a0 a wst e L T1 T2 T hT2 i, le_div_iff₀ hTpos]
  have hTe : (T : ℝ) = T2 + ((T - T2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hT2]
    ring
  have hE : |∑ m ∈ Finset.range (T - T2), u i (e m)| ≤ ((T - T2 : ℕ) : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range (T - T2), |u i (e m)| ≤ ∑ _m ∈ Finset.range (T - T2), M :=
          Finset.sum_le_sum fun m _ => hM i _
      _ = ((T - T2 : ℕ) : ℝ) * M := by simp
  have hx := abs_le.1 (hM i a0)
  have hR : (0 : ℝ) ≤ ((T - T2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have heq : (T2 * u i a0 + ∑ m ∈ Finset.range (T - T2), u i (e m)) / T - u i a0 =
      (∑ m ∈ Finset.range (T - T2), u i (e m) - ((T - T2 : ℕ) : ℝ) * u i a0) / T := by
    field_simp
    rw [hTe]
    ring
  rw [heq, abs_div, abs_of_pos hTpos, div_mul_cancel₀ _ hTpos.ne']
  have h1 := abs_le.1 hE
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hR, mul_le_mul_of_nonneg_left hx.2 hR]

/-- **Claim** (O&R, §8.10.3, pp. 159-160; claim 8.10 (m), the precise kernel of the sketch of
the three-stage construction). Under the hypotheses of Proposition 160.1, with the collection
`(a(i))` given, there are stage Nash equilibria `wst k` (the worst one for `k`), a sequence `e`
of stage Nash equilibria (the better equilibria of the players in turn), a punishment length `L`,
a stage-2 length `Q ≥ L` and a stage-3 length `R`, all independent of `T`, and a payoff bound
`M`, such that for every `T ≥ Q + R` the machine profile `fpProfile` with stages
`[0, T − R − Q)`, `[T − R − Q, T − R)`, `[T − R, T)` is a subgame perfect equilibrium of the
`T`-period repeated game in which each player's payoff is within `2RM/T` of `uᵢ(a*)`. Stage 1
plays `a*` with the punishments and reconciliation states of Proposition 151.1 (without
discounting), which run on through stage 2; a lone deviant of stage 2 gets his worst Nash
equilibrium in every remaining period; stage 3 plays `e`. -/
theorem claim_8_10_m [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {astar : Profile A} (hstar : IsStrictlyEnforceableOutcome u astar)
    (hNE : ∀ i, ∃ x y, IsStageNash u x ∧ IsStageNash u y ∧ u i x ≠ u i y)
    (a : ι → Profile A) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (hai : ∀ i, u i (a i) < u i astar ∧ ∀ j, j ≠ i → u i (a i) < u i (a j)) :
    ∃ (wst : ι → Profile A) (e : ℕ → Profile A) (L Q R : ℕ) (M : ℝ),
      (∀ k, IsStageNash u (wst k)) ∧ (∀ m, IsStageNash u (e m)) ∧ 1 ≤ L ∧ L ≤ Q ∧
      ∀ T, Q + R ≤ T → IsFinSPE T u (fpProfile u astar a wst e L (T - R - Q) (T - R)) ∧
        ∀ i, |finPayoff T u (fpProfile u astar a wst e L (T - R - Q) (T - R)) i - u i astar| ≤
          2 * R * M / T := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun i => isEmptyElim i, fun _ i => isEmptyElim i, 1, 1, 0, 0,
      fun i => isEmptyElim i, fun _ i => isEmptyElim i, le_rfl, le_rfl,
      fun _ _ => ⟨fun _ _ i => isEmptyElim i, fun i => isEmptyElim i⟩⟩
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary ι) astar)
  -- worst and better Nash equilibria of each player
  have hworst : ∀ k, ∃ w, IsStageNash u w ∧ ∀ y, IsStageNash u y → u k w ≤ u k y := by
    intro k
    obtain ⟨x, -, hx, -, -⟩ := hNE k
    obtain ⟨w, hw, hmin⟩ :=
      Set.exists_min_image {z | IsStageNash u z} (u k) (Set.toFinite _) ⟨x, hx⟩
    exact ⟨w, hw, hmin⟩
  choose wst hwst hwmin using hworst
  have hbetter : ∀ k, ∃ y, IsStageNash u y ∧ u k (wst k) < u k y := by
    intro k
    obtain ⟨x, y, hx, hy, hxy⟩ := hNE k
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y, hy, lt_of_le_of_lt (hwmin k x hx) h⟩
    · exact ⟨x, hx, lt_of_le_of_lt (hwmin k y hy) h⟩
  choose bst hbst hbstv using hbetter
  -- the stage 3 sequence: the better equilibria of the players in turn
  set n := Fintype.card ι with hndef
  have hn : 0 < n := Fintype.card_pos
  set φ := Fintype.equivFin ι
  set d : Fin n → Profile A := fun m => bst (φ.symm m)
  have he : ∀ m, IsStageNash u (cyclePath hn d m) := fun m => hbst _
  set S : ι → ℝ := fun i => ∑ j, u i (bst j) with hS
  have hsum : ∀ i R0, ∑ m ∈ Finset.range (R0 * n), u i (cyclePath hn d m) = R0 * S i := by
    intro i R0
    rw [sum_range_mul_periodic (e := fun t => u i (cyclePath hn d t)) (fun t => by
      simp only [cyclePath_add]) R0, sum_range_cyclePath]
    congr 1
    exact Equiv.sum_comp φ.symm (fun j => u i (bst j))
  have hSpos : ∀ i, 0 < S i - n * u i (wst i) := by
    intro i
    have hsplit : S i - n * u i (wst i) = ∑ j, (u i (bst j) - u i (wst i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsplit]
    exact Finset.sum_pos' (fun j _ => sub_nonneg.2 (hwmin i _ (hbst j)))
      ⟨i, Finset.mem_univ _, sub_pos.2 (hbstv i)⟩
  -- the length L of the punishments
  have hpos1 : ∀ p : ι × Option ι,
      0 < u p.1 (rwTarget astar a p.2) - minimaxValue u p.1 := by
    rintro ⟨i, c⟩
    rcases c with _ | j
    · exact sub_pos.2 (hstar i)
    · by_cases hj : j = i
      · subst hj
        exact sub_pos.2 (ha j j)
      · exact sub_pos.2 (lt_trans (ha i i) ((hai i).2 j hj))
  obtain ⟨L, hL, hL1⟩ := exists_nat_forall_lt
    (fun p : ι × Option ι => M - u p.1 (rwTarget astar a p.2)) _ hpos1
  -- the length Q' + L of stage 2
  have hpos2 : ∀ p : ι × ι,
      0 < if p.2 = p.1 then (1 : ℝ) else u p.1 (a p.2) - u p.1 (a p.1) := by
    rintro ⟨i, j⟩
    by_cases hj : j = i
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact sub_pos.2 ((hai i).2 j hj)
  obtain ⟨Q', -, hQ'⟩ := exists_nat_forall_lt (fun _ : ι × ι => 2 * L * M) _ hpos2
  -- the length R = R0·n of stage 3
  obtain ⟨R0, -, hR0⟩ := exists_nat_forall_lt (fun _ : ι => 2 * ((Q' + L : ℕ) : ℝ) * M)
    (fun i => S i - n * u i (wst i)) hSpos
  refine ⟨wst, cyclePath hn d, L, Q' + L, R0 * n, M, hwst, he, hL, by omega, fun T hT => ⟨?_, ?_⟩⟩
  · refine fpProfile_isFinSPE hM hL (by omega) (by omega) (fun i => (ha i i).le)
      (fun i => (hai i).1.le) (fun i j hj => ((hai i).2 j hj).le) hwst he
      (fun i c => (hL1 (i, c)).le) (fun i j hj => ?_) (fun i => ?_)
    · rw [show T - R0 * n - (T - R0 * n - (Q' + L)) - L = Q' by omega]
      have := hQ' (i, j)
      simp only [hj, ↓reduceIte] at this
      exact this.le
    · rw [show T - R0 * n - (T - R0 * n - (Q' + L)) = Q' + L by omega,
        show T - (T - R0 * n) = R0 * n by omega, hsum]
      have := hR0 i
      push_cast at this ⊢
      nlinarith
  · intro i
    have h := fpProfile_finPayoff hM astar a wst (cyclePath hn d) (L := L)
      (T1 := T - R0 * n - (Q' + L)) (by omega : T - R0 * n ≤ T) (by omega : 0 < T) i
    rwa [show T - (T - R0 * n) = R0 * n by omega] at h

/-- **Proposition 160.1** (O&R, p. 160; perfect folk theorem for finitely repeated games,
Benoît and Krishna). Let `a*` be a strictly enforceable outcome of a finite game `G`. Assume
(i) for each player `i` there are two Nash equilibria of `G` that differ in the payoff of `i`
and (ii) there is a collection `(a(i))` of strictly enforceable outcomes with
`uᵢ(a*) > uᵢ(a(i))` and `uᵢ(a(j)) > uᵢ(a(i))` for all `j ≠ i`. Then for any `ε > 0` there is
`T*` such that for every `T > T*` the `T`-period repeated game of `G` has a subgame perfect
equilibrium in which the payoff of each player `i` is within `ε` of `uᵢ(a*)`. The book omits the
proof; ours is the three-stage machine of `claim_8_10_m` (`fpMachine`). -/
theorem proposition_160_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {astar : Profile A} (hstar : IsStrictlyEnforceableOutcome u astar)
    (hNE : ∀ i, ∃ x y, IsStageNash u x ∧ IsStageNash u y ∧ u i x ≠ u i y)
    (hii : ∃ a : ι → Profile A, (∀ i, IsStrictlyEnforceableOutcome u (a i)) ∧
      ∀ i, u i (a i) < u i astar ∧ ∀ j, j ≠ i → u i (a i) < u i (a j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinSPE T u s ∧
      ∀ i, |finPayoff T u s i - u i astar| < ε := by
  obtain ⟨a, ha, hai⟩ := hii
  obtain ⟨wst, e, L, Q, R, M, -, -, hL, hLQ, hspe⟩ := claim_8_10_m u hstar hNE a ha hai
  obtain ⟨T0, hT0⟩ := exists_nat_gt (2 * R * M / ε)
  refine ⟨max T0 (Q + R), fun T hT => ?_⟩
  have hQR : Q + R < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hT0T : T0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  obtain ⟨h1, h2⟩ := hspe T hQR.le
  refine ⟨_, h1, fun i => lt_of_le_of_lt (h2 i) ?_⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0r : (T0 : ℝ) < T := by exact_mod_cast hT0T
  rw [div_lt_iff₀ hTr]
  rw [div_lt_iff₀ hε] at hT0
  nlinarith

/-! ## Claim 8.10 (l): two Pareto-ranked Nash equilibria -/

open Classical in
/-- The transition of the Nash-reversion machine of claim 8.10 (l): the state is the period and
a flag "some player deviated from the path `p` before period `N`". -/
noncomputable def nrTrans (p : ℕ → Profile A) (N : ℕ) (q : ℕ × Bool) (x : Profile A) :
    ℕ × Bool :=
  (q.1 + 1, if q.1 < N ∧ x ≠ p q.1 then true else q.2)

/-- The prescribed profile of the Nash-reversion machine: the inferior Nash equilibrium `ǎ` once
the flag is set; otherwise `p t` before period `N` and the superior Nash equilibrium `â` from `N`
on. -/
def nrOut (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (q : ℕ × Bool) : Profile A :=
  if q.2 then acheck else if q.1 < N then p q.1 else ahat

/-- The Nash-reversion machine of claim 8.10 (l) for player `i`. -/
noncomputable def nrMachine (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (i : ι) :
    RMachine A i (ℕ × Bool) where
  init := (0, false)
  out q := nrOut p ahat acheck N q i
  trans := nrTrans p N

/-- The strategy profile executed by the Nash-reversion machines. -/
noncomputable def nrProfile (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) :
    RProfile A :=
  execProfile (nrMachine p ahat acheck N)

/-- The (common) state of the Nash-reversion machines after `h`. -/
noncomputable def nrState (p : ℕ → Profile A) (N : ℕ) (h : RHist A) : ℕ × Bool :=
  h.foldl (nrTrans p N) (0, false)

/-- The conforming successor state. -/
noncomputable def nrStep (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (q : ℕ × Bool) :
    ℕ × Bool :=
  nrTrans p N q (nrOut p ahat acheck N q)

/-- Player `i`'s total payoff in `k` conforming periods from the state `q`. -/
noncomputable def nrVal (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (q : ℕ × Bool) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range k, u i (nrOut p ahat acheck N ((nrStep p ahat acheck N)^[n] q))

theorem play_nrProfile (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (h : RHist A) :
    play (nrProfile p ahat acheck N) h = nrOut p ahat acheck N (nrState p N h) := rfl

theorem nrState_append_singleton (p : ℕ → Profile A) (N : ℕ) (h : RHist A) (x : Profile A) :
    nrState p N (h ++ [x]) = nrTrans p N (nrState p N h) x := by
  simp [nrState, List.foldl_append]

theorem nrState_fst (p : ℕ → Profile A) (N : ℕ) (h : RHist A) :
    (nrState p N h).1 = h.length := by
  have key : ∀ (g : RHist A) (q : ℕ × Bool), (g.foldl (nrTrans p N) q).1 = q.1 + g.length := by
    intro g
    induction g with
    | nil => simp
    | cons b g ih =>
      intro q
      rw [List.foldl_cons, ih]
      simp [nrTrans]
      omega
  rw [nrState, key]
  simp

theorem finVal_nrProfile (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (h : RHist A) (i : ι) (k : ℕ) :
    finVal u (nrProfile p ahat acheck N) h i k = nrVal u p ahat acheck N i (nrState p N h) k := by
  have hpath : ∀ t (g : RHist A), pathFrom (nrProfile p ahat acheck N) g t =
      nrOut p ahat acheck N ((nrStep p ahat acheck N)^[t] (nrState p N g)) := by
    intro t
    induction t with
    | zero => intro g; rfl
    | succ t ih =>
      intro g
      rw [pathFrom_succ, ih, nrState_append_singleton, play_nrProfile]
      rfl
  unfold finVal nrVal
  exact Finset.sum_congr rfl fun t _ => by rw [hpath]

theorem nrVal_succ (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (q : ℕ × Bool) (k : ℕ) :
    nrVal u p ahat acheck N i q (k + 1) =
      u i (nrOut p ahat acheck N q) + nrVal u p ahat acheck N i (nrStep p ahat acheck N q) k := by
  unfold nrVal
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

/-- After a deviation the inferior equilibrium `ǎ` is played forever. -/
theorem nrVal_true (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (k : ℕ) :
    ∀ t, nrVal u p ahat acheck N i (t, true) k = k * u i acheck := by
  induction k with
  | zero => intro t; simp [nrVal]
  | succ k ih =>
    intro t
    rw [nrVal_succ, show nrStep p ahat acheck N (t, true) = (t + 1, true) by
      simp [nrStep, nrTrans], ih]
    simp only [nrOut, ↓reduceIte]
    push_cast
    ring

/-- From period `N` on (no deviation before `N`) the superior equilibrium `â` is played. -/
theorem nrVal_late (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (k : ℕ) :
    ∀ t, N ≤ t → nrVal u p ahat acheck N i (t, false) k = k * u i ahat := by
  induction k with
  | zero => intro t _; simp [nrVal]
  | succ k ih =>
    intro t ht
    have hnt : ¬ t < N := by omega
    rw [nrVal_succ, show nrStep p ahat acheck N (t, false) = (t + 1, false) by
      simp [nrStep, nrTrans, hnt], ih (t + 1) (by omega)]
    simp only [nrOut, hnt, Bool.false_eq_true, ↓reduceIte]
    push_cast
    ring

/-- Before period `N` (no deviation so far) the path `p` is followed until `N`, then `â`. -/
theorem nrVal_early (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (m k : ℕ) :
    ∀ t, t + m = N → nrVal u p ahat acheck N i (t, false) (m + k) =
      ∑ s ∈ Finset.range m, u i (p (t + s)) + k * u i ahat := by
  induction m with
  | zero =>
    intro t ht
    simp only [add_zero] at ht
    rw [zero_add, nrVal_late u p ahat acheck N i k t ht.ge]
    simp
  | succ m ih =>
    intro t ht
    have ht' : t < N := by omega
    have hout : nrOut p ahat acheck N (t, false) = p t := by simp [nrOut, ht']
    rw [show m + 1 + k = (m + k) + 1 by omega, nrVal_succ,
      show nrStep p ahat acheck N (t, false) = (t + 1, false) by simp [nrStep, nrTrans, hout],
      ih (t + 1) (by omega), Finset.sum_range_succ', hout]
    have hs : ∀ s, t + 1 + s = t + (s + 1) := fun s => by omega
    simp only [hs, add_zero]
    ring

/-- **The Nash-reversion profile of claim 8.10 (l) is a subgame perfect equilibrium** of the
`T`-period game: `â`, `ǎ` stage Nash equilibria; the partial sums of the path `p` from any
period `t < N` to `N` are at least `(N − t)·wᵢ − C` with `wᵢ ≥ uᵢ(ǎ)`; and the reward
`(T − N)(uᵢ(â) − uᵢ(ǎ))` of the last `T − N` periods exceeds `M − wᵢ + C`. -/
theorem nrProfile_isFinSPE [DecidableEq ι] {u : ι → Profile A → ℝ} {p : ℕ → Profile A}
    {ahat acheck : Profile A} {N T : ℕ} {M C : ℝ} {w : ι → ℝ} (hM : ∀ i b, |u i b| ≤ M)
    (hNT : N ≤ T) (hhat : IsStageNash u ahat) (hcheck : IsStageNash u acheck)
    (hwc : ∀ i, u i acheck ≤ w i)
    (hp : ∀ i t, t < N → ((N - t : ℕ) : ℝ) * w i - C ≤ ∑ s ∈ Finset.range (N - t), u i (p (t + s)))
    (H : ∀ i, M - w i + C ≤ ((T - N : ℕ) : ℝ) * (u i ahat - u i acheck)) :
    IsFinSPE T u (nrProfile p ahat acheck N) := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i b
  rw [finVal_nrProfile, finVal_nrProfile, nrState_append_singleton, play_nrProfile]
  have h1 := nrState_fst p N h
  generalize nrState p N h = q at h1 ⊢
  obtain ⟨t, f⟩ := q
  simp only at h1
  subst h1
  obtain ⟨k, hk⟩ : ∃ k, T - h.length = k + 1 := ⟨T - h.length - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  set t := h.length
  by_cases hb : b = nrOut p ahat acheck N (t, f) i
  · have hxe : Function.update (nrOut p ahat acheck N (t, f)) i b =
        nrOut p ahat acheck N (t, f) := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hxe, nrVal_succ]
    exact le_rfl
  cases f with
  | true =>
    have hout : nrOut p ahat acheck N (t, true) = acheck := by simp [nrOut]
    rw [hout, show nrTrans p N (t, true) (Function.update acheck i b) = (t + 1, true) by
      simp [nrTrans], nrVal_true, nrVal_succ, hout,
      show nrStep p ahat acheck N (t, true) = (t + 1, true) by simp [nrStep, nrTrans], nrVal_true]
    have := hcheck i b
    linarith
  | false =>
    by_cases ht : t < N
    · have hout : nrOut p ahat acheck N (t, false) = p t := by simp [nrOut, ht]
      rw [hout] at hb ⊢
      have hne : Function.update (p t) i b ≠ p t := by
        intro he
        apply hb
        rw [← he, Function.update_self]
      rw [show nrTrans p N (t, false) (Function.update (p t) i b) = (t + 1, true) by
        simp [nrTrans, ht, hne], nrVal_true,
        show k + 1 = (N - t) + (T - N) by omega,
        nrVal_early u p ahat acheck N i (N - t) (T - N) t (by omega)]
      have hpt := hp i t ht
      have hH := H i
      have hux := (abs_le.1 (hM i (Function.update (p t) i b))).2
      have hkc : (k : ℝ) = ((N - t : ℕ) : ℝ) - 1 + ((T - N : ℕ) : ℝ) := by
        have h1 : (k : ℝ) + 1 = ((N - t : ℕ) : ℝ) + ((T - N : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 = (N - t) + (T - N))
        linarith
      have hm1 : (1 : ℝ) ≤ ((N - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - t)
      rw [hkc]
      nlinarith [mul_le_mul_of_nonneg_left (hwc i) (by linarith : (0 : ℝ) ≤ ((N - t : ℕ) : ℝ) - 1)]
    · have hout : nrOut p ahat acheck N (t, false) = ahat := by simp [nrOut, ht]
      rw [hout, show nrTrans p N (t, false) (Function.update ahat i b) = (t + 1, false) by
        simp [nrTrans, ht], nrVal_late u p ahat acheck N i k (t + 1) (by omega), nrVal_succ, hout,
        show nrStep p ahat acheck N (t, false) = (t + 1, false) by simp [nrStep, nrTrans, hout, ht],
        nrVal_late u p ahat acheck N i k (t + 1) (by omega)]
      have := hhat i b
      linarith

/-- **Claim** (O&R, §8.10.3, p. 159), with the weak inequality `wᵢ ≥ uᵢ(ǎ)`. If `G` (finite) has
two Nash equilibria `â`, `ǎ` with `uᵢ(â) > uᵢ(ǎ)` for every `i`, then every feasible payoff
profile `w` with `wᵢ ≥ uᵢ(ǎ)` for all `i` is, for every `ε > 0` and every `T` large enough,
within `ε` of the payoff profile of a subgame perfect equilibrium of the `T`-period repeated
game: follow the cycle with average `w` until `R` periods before the end, then play `â`; after
any deviation before the last `R` periods play `ǎ` for ever. -/
theorem claim_8_10_l_of_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {ahat acheck : Profile A}
    (hhat : IsStageNash u ahat) (hcheck : IsStageNash u acheck)
    (hdom : ∀ i, u i acheck < u i ahat) {w : ι → ℝ} (hw : IsFeasible u w)
    (hwc : ∀ i, u i acheck ≤ w i) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinSPE T u s ∧
      ∀ i, |finPayoff T u s i - w i| < ε := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨γ, hβ0, c, hcw⟩ : ∃ γ, ∃ hγ : 0 < γ, ∃ c : Fin γ → Profile A,
      ∀ i, ∑ k, u i (c k) = γ * w i := by
    obtain ⟨β, hβ0, hβw⟩ := (isFeasible_iff_nat u w).1 hw
    obtain ⟨c, hc⟩ := exists_cycle β
    have hγR : (0 : ℝ) < ((∑ a, β a : ℕ) : ℝ) := by exact_mod_cast hβ0
    refine ⟨_, hβ0, c, fun i => ?_⟩
    rw [hc, hβw i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hβ0
  set pth := cyclePath hβ0 c with hpth
  have hcyc : ∀ i, ∑ t ∈ Finset.range γ, u i (pth t) = γ * w i := by
    intro i
    rw [hpth, sum_range_cyclePath, hcw]
  have hpper : ∀ i t, u i (pth (t + γ)) = u i (pth t) := fun i t => by
    rw [hpth, cyclePath_add]
  have hwM : ∀ i, |w i| ≤ M := by
    intro i
    have h1 : |∑ t ∈ Finset.range γ, u i (pth t)| ≤ γ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range γ, |u i (pth t)| ≤ ∑ _t ∈ Finset.range γ, M :=
            Finset.sum_le_sum fun t _ => hM i _
        _ = γ * M := by simp
    rw [hcyc, abs_mul, Nat.abs_cast] at h1
    exact le_of_mul_le_mul_left h1 hγR
  have hper := fun i => fr_periodic_sum hβ0 (hpper i) (hcyc i) (fun t => hM i (pth t)) (hwM i)
  obtain ⟨R, -, hR⟩ := exists_nat_forall_lt (fun i => M - w i + 2 * γ * M)
    (fun i => u i ahat - u i acheck) (fun i => sub_pos.2 (hdom i))
  obtain ⟨T0, hT0⟩ := exists_nat_gt ((2 * γ * M + 2 * R * M) / ε)
  refine ⟨max T0 R, fun T hT => ?_⟩
  have hRT : R < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hT0T : T0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  refine ⟨nrProfile pth ahat acheck (T - R), nrProfile_isFinSPE (C := 2 * γ * M) hM
    (by omega) hhat hcheck hwc (fun i t _ => ?_) (fun i => ?_), fun i => ?_⟩
  · have := (abs_le.1 (hper i (T - R - t) t)).1
    linarith
  · rw [show T - (T - R) = R by omega]
    exact (hR i).le
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hval : finVal u (nrProfile pth ahat acheck (T - R)) [] i T =
        ∑ s ∈ Finset.range (T - R), u i (pth s) + R * u i ahat := by
      rw [finVal_nrProfile, show nrState pth (T - R) [] = (0, false) from rfl,
        show T = (T - R) + R by omega, nrVal_early u pth ahat acheck _ i (T - R) R 0 (by omega)]
      simp only [zero_add]
      rw [show T - R + R - R = T - R by omega]
    unfold finPayoff
    rw [hval]
    have h1 := hper i (T - R) 0
    simp only [zero_add] at h1
    have hTe : (T : ℝ) = ((T - R : ℕ) : ℝ) + R := by
      rw [Nat.cast_sub hRT.le]
      ring
    have he : (∑ s ∈ Finset.range (T - R), u i (pth s) + R * u i ahat) / T - w i =
        ((∑ s ∈ Finset.range (T - R), u i (pth s) - ((T - R : ℕ) : ℝ) * w i) +
          R * (u i ahat - w i)) / T := by
      rw [eq_div_iff hTpos.ne', sub_mul, div_mul_cancel₀ _ hTpos.ne', hTe]
      ring
    rw [he, abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
    have h2 : |(R : ℝ) * (u i ahat - w i)| ≤ 2 * R * M := by
      rw [abs_mul, Nat.abs_cast]
      have := abs_sub (u i ahat) (w i)
      have := hM i ahat
      have := hwM i
      nlinarith [Nat.cast_nonneg R (α := ℝ)]
    have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [div_lt_iff₀ hε] at hT0
    have hT0' : (T0 : ℝ) < T := by exact_mod_cast hT0T
    nlinarith

/-- **Claim** (O&R, §8.10.3, p. 159; claim 8.10 (l), precise form). If `G` (finite) has two Nash
equilibria, one of which (`â`) Pareto dominates the other (`ǎ`: `uᵢ(â) > uᵢ(ǎ)` for all `i`),
then any feasible payoff profile in which every player obtains more than his payoff in `ǎ` is,
approximately (within any `ε > 0`), the average payoff profile of a subgame perfect equilibrium
of the `T`-period repeated game for all `T` large enough. (The book omits "feasible" and
"approximately"; `claim_8_10_l_of_le` needs only `wᵢ ≥ uᵢ(ǎ)`.) -/
theorem claim_8_10_l [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {ahat acheck : Profile A} (hhat : IsStageNash u ahat)
    (hcheck : IsStageNash u acheck) (hdom : ∀ i, u i acheck < u i ahat) {w : ι → ℝ}
    (hw : IsFeasible u w) (hwc : ∀ i, u i acheck < w i) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinSPE T u s ∧
      ∀ i, |finPayoff T u s i - w i| < ε :=
  claim_8_10_l_of_le u hhat hcheck hdom hw (fun i => (hwc i).le) hε

/-! ## Examples: the hypotheses have instances -/

/-- A game satisfying the hypotheses of Proposition 160.1: the Prisoner's Dilemma of
Figure 158.1 (actions `0` = `C`, `1` = `D`, `2` = `E`, `(E, E) ↦ (½, ½)`) except that a player
who cooperates against `D` gets `1` instead of `0`. -/
noncomputable def fp160U : Fin 2 → Profile Fig158A → ℝ :=
  (payoffTable ![![3, 1, 0], ![4, 1, 0], ![0, 0, 1 / 2]]
    ![![3, 4, 0], ![1, 1, 0], ![0, 0, 1 / 2]]).payoff

theorem fp160U_minimax_le (i : Fin 2) : minimaxValue fp160U i ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite fp160U
  refine (minimaxValue_le_bestReplyValue hM i (prof2 2 2)).trans (ciSup_le fun b => ?_)
  fin_cases i <;> fin_cases b <;> simp [fp160U, payoffTable]

theorem fp160U_isStageNash_dd : IsStageNash fp160U (prof2 1 1) := by
  intro i b
  fin_cases i <;> fin_cases b <;> simp [fp160U, payoffTable]

theorem fp160U_isStageNash_ee : IsStageNash fp160U (prof2 2 2) := by
  intro i b
  fin_cases i <;> fin_cases b <;> simp [fp160U, payoffTable]

/-- **Proposition 160.1, an instance** (O&R, p. 160). In `fp160U` the outcome `a* = (C, C)` is
strictly enforceable but not a Nash equilibrium, `(D, D)` and `(E, E)` are Nash equilibria that
differ in each player's payoff, and `a(1) = (C, D)`, `a(2) = (D, C)` satisfy condition (ii); so
for every `ε > 0` and all `T` large enough the `T`-period game has a subgame perfect equilibrium
with payoffs within `ε` of `(3, 3)`. -/
theorem proposition_160_1_example :
    IsStrictlyEnforceableOutcome fp160U (prof2 0 0) ∧ ¬ IsStageNash fp160U (prof2 0 0) ∧
    (∀ i, ∃ x y, IsStageNash fp160U x ∧ IsStageNash fp160U y ∧ fp160U i x ≠ fp160U i y) ∧
    (∃ a : Fin 2 → Profile Fig158A, (∀ i, IsStrictlyEnforceableOutcome fp160U (a i)) ∧
      ∀ i, fp160U i (a i) < fp160U i (prof2 0 0) ∧
        ∀ j, j ≠ i → fp160U i (a i) < fp160U i (a j)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile Fig158A,
      IsFinSPE T fp160U s ∧ ∀ i, |finPayoff T fp160U s i - 3| < ε := by
  have hstar : IsStrictlyEnforceableOutcome fp160U (prof2 0 0) := by
    intro i
    refine lt_of_le_of_lt (fp160U_minimax_le i) ?_
    fin_cases i <;> simp [payoffVec, fp160U, payoffTable] <;> norm_num
  have hNE : ∀ i, ∃ x y, IsStageNash fp160U x ∧ IsStageNash fp160U y ∧
      fp160U i x ≠ fp160U i y := fun i =>
    ⟨prof2 1 1, prof2 2 2, fp160U_isStageNash_dd, fp160U_isStageNash_ee, by
      fin_cases i <;> simp [fp160U, payoffTable]⟩
  have hii : ∃ a : Fin 2 → Profile Fig158A, (∀ i, IsStrictlyEnforceableOutcome fp160U (a i)) ∧
      ∀ i, fp160U i (a i) < fp160U i (prof2 0 0) ∧
        ∀ j, j ≠ i → fp160U i (a i) < fp160U i (a j) := by
    refine ⟨![prof2 0 1, prof2 1 0], fun i k => lt_of_le_of_lt (fp160U_minimax_le k) ?_,
      fun i => ⟨?_, fun j hj => ?_⟩⟩
    · fin_cases i <;> fin_cases k <;> simp [payoffVec, fp160U, payoffTable] <;> norm_num
    · fin_cases i <;> simp [fp160U, payoffTable]
    · fin_cases i <;> fin_cases j <;> simp_all [fp160U, payoffTable]
  refine ⟨hstar, fun h => ?_, hNE, hii, fun ε hε => ?_⟩
  · have := h 0 1
    simp [fp160U, payoffTable] at this
    norm_num at this
  · obtain ⟨Tstar, hT⟩ := proposition_160_1 fp160U hstar hNE hii hε
    refine ⟨Tstar, fun T hT' => ?_⟩
    obtain ⟨s, hs, hp⟩ := hT T hT'
    refine ⟨s, hs, fun i => ?_⟩
    have := hp i
    fin_cases i <;> simp_all [fp160U, payoffTable]

/-- **Claim 8.10 (l), an instance** (O&R, p. 159). In the game of Figure 158.1 the Nash
equilibrium `(D, D)` Pareto dominates `(E, E)`, so the payoff profile `(3, 3)` of `(C, C)` is
approximately a subgame perfect equilibrium payoff profile of every long enough finitely
repeated game. -/
theorem claim_8_10_l_fig158 {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile Fig158A,
      IsFinSPE T (fig158U (1 / 2)) s ∧ ∀ i, |finPayoff T (fig158U (1 / 2)) s i - 3| < ε := by
  have hNE := (figure_158_1.2.2.2)
  obtain ⟨Tstar, hT⟩ := claim_8_10_l (fig158U (1 / 2)) ((hNE _).2 (Or.inl rfl))
    ((hNE _).2 (Or.inr rfl)) (fun i => by fin_cases i <;> simp [fig158U, payoffTable] <;> norm_num)
    (def_8_3_v (fig158U (1 / 2)) ⟨prof2 0 0, rfl⟩)
    (fun i => by fin_cases i <;> simp [payoffVec, fig158U, payoffTable] <;> norm_num) hε
  refine ⟨Tstar, fun T hT' => ?_⟩
  obtain ⟨s, hs, hp⟩ := hT T hT'
  refine ⟨s, hs, fun i => ?_⟩
  have := hp i
  fin_cases i <;> simp_all [payoffVec, fig158U, payoffTable]

end OR.RepeatedGames

set_option linter.style.longLine false
#print axioms OR.RepeatedGames.BoundedStream
#print axioms OR.RepeatedGames.boundedStream_sub
#print axioms OR.RepeatedGames.boundedStream_const
#print axioms OR.RepeatedGames.summable_disc
#print axioms OR.RepeatedGames.streamRel
#print axioms OR.RepeatedGames.PayoffBased
#print axioms OR.RepeatedGames.def_8_3_c
#print axioms OR.RepeatedGames.WeaklySeparable
#print axioms OR.RepeatedGames.streamRel_weaklySeparable
#print axioms OR.RepeatedGames.update_sub_update
#print axioms OR.RepeatedGames.discWeakPref
#print axioms OR.RepeatedGames.discPrefers
#print axioms OR.RepeatedGames.disc_tsum_swap
#print axioms OR.RepeatedGames.def_8_3_d
#print axioms OR.RepeatedGames.claim_8_3_e
#print axioms OR.RepeatedGames.claim_8_3_e_unbounded
#print axioms OR.RepeatedGames.disc_tsum_sub
#print axioms OR.RepeatedGames.discPayoff
#print axioms OR.RepeatedGames.discPayoffProfile
#print axioms OR.RepeatedGames.def_8_3_f
#print axioms OR.RepeatedGames.discPayoff_const
#print axioms OR.RepeatedGames.discPrefers_iff_discPayoff_lt
#print axioms OR.RepeatedGames.discWeakPref_iff_discPayoff_le
#print axioms OR.RepeatedGames.discPrefers_irrefl
#print axioms OR.RepeatedGames.discPrefers_trans
#print axioms OR.RepeatedGames.claim_8_3_u_disc_separable
#print axioms OR.RepeatedGames.claim_8_3_u_disc_total
#print axioms OR.RepeatedGames.claim_8_3_u_disc_trans
#print axioms OR.RepeatedGames.claim_8_3_l_disc
#print axioms OR.RepeatedGames.claim_8_3_l_disc_of_le
#print axioms OR.RepeatedGames.lomPrefers
#print axioms OR.RepeatedGames.lomWeakPref
#print axioms OR.RepeatedGames.eps_iff_liminf_ereal
#print axioms OR.RepeatedGames.eps_iff_liminf_real
#print axioms OR.RepeatedGames.abs_avg_le
#print axioms OR.RepeatedGames.def_8_3_h
#print axioms OR.RepeatedGames.claim_8_3_i
#print axioms OR.RepeatedGames.HasLoMPayoff
#print axioms OR.RepeatedGames.IsLoMPayoffProfile
#print axioms OR.RepeatedGames.def_8_3_j
#print axioms OR.RepeatedGames.hasLoMPayoff_unique
#print axioms OR.RepeatedGames.hasLoMPayoff_const
#print axioms OR.RepeatedGames.avg_sub
#print axioms OR.RepeatedGames.lomPrefers_of_hasLoMPayoff
#print axioms OR.RepeatedGames.hasLoMPayoff_le_of_lomPrefers
#print axioms OR.RepeatedGames.eps_transfer
#print axioms OR.RepeatedGames.not_lomPrefers_of_tendsto_zero
#print axioms OR.RepeatedGames.not_lomPrefers_of_frequently
#print axioms OR.RepeatedGames.avg_tendsto_zero_of_eventually_const
#print axioms OR.RepeatedGames.sum_eventually_const
#print axioms OR.RepeatedGames.claim_8_3_l_lom
#print axioms OR.RepeatedGames.claim_8_3_l_lom_update
#print axioms OR.RepeatedGames.lomPrefers_irrefl
#print axioms OR.RepeatedGames.lomPrefers_trans
#print axioms OR.RepeatedGames.lomWeakPref_total
#print axioms OR.RepeatedGames.claim_8_3_u_lom_separable
#print axioms OR.RepeatedGames.lomPrefers_of_eventually_ge
#print axioms OR.RepeatedGames.lomPrefers_sum_gt
#print axioms OR.RepeatedGames.abel_partial
#print axioms OR.RepeatedGames.disc_pos_of_partial_sums
#print axioms OR.RepeatedGames.claim_8_3_k
#print axioms OR.RepeatedGames.overtakes
#print axioms OR.RepeatedGames.overtakesWeak
#print axioms OR.RepeatedGames.def_8_3_o
#print axioms OR.RepeatedGames.overtakes_of_lomPrefers
#print axioms OR.RepeatedGames.not_overtakes_of_frequently
#print axioms OR.RepeatedGames.claim_8_3_p
#print axioms OR.RepeatedGames.overtakes_irrefl
#print axioms OR.RepeatedGames.overtakes_trans
#print axioms OR.RepeatedGames.overtakesWeak_total
#print axioms OR.RepeatedGames.claim_8_3_u_overtakes_separable
#print axioms OR.RepeatedGames.sum_range_add_two
#print axioms OR.RepeatedGames.claim_8_3_m
#print axioms OR.RepeatedGames.exQ
#print axioms OR.RepeatedGames.exR
#print axioms OR.RepeatedGames.exQ_sum
#print axioms OR.RepeatedGames.exR_sum
#print axioms OR.RepeatedGames.claim_8_3_q
#print axioms OR.RepeatedGames.claim_8_3_r
#print axioms OR.RepeatedGames.exFirst
#print axioms OR.RepeatedGames.exLate
#print axioms OR.RepeatedGames.boundedStream_exFirst
#print axioms OR.RepeatedGames.boundedStream_exLate
#print axioms OR.RepeatedGames.tsum_exFirst
#print axioms OR.RepeatedGames.tsum_exLate
#print axioms OR.RepeatedGames.claim_8_3_s
#print axioms OR.RepeatedGames.oscStream
#print axioms OR.RepeatedGames.boundedStream_oscStream
#print axioms OR.RepeatedGames.oscStream_sum_pow
#print axioms OR.RepeatedGames.oscStream_sum_even
#print axioms OR.RepeatedGames.oscStream_sum_odd
#print axioms OR.RepeatedGames.oscStream_freq_nonpos
#print axioms OR.RepeatedGames.oscStream_freq_ge
#print axioms OR.RepeatedGames.claim_8_3_g
#print axioms OR.RepeatedGames.claim_8_3_u_lom_counterexample
#print axioms OR.RepeatedGames.claim_8_3_u_lom_not_transitive
#print axioms OR.RepeatedGames.claim_8_3_u_overtakes_counterexample
#print axioms OR.RepeatedGames.claim_8_3_u_overtakes_not_transitive
#print axioms OR.RepeatedGames.RHist
#print axioms OR.RepeatedGames.RStrategy
#print axioms OR.RepeatedGames.RProfile
#print axioms OR.RepeatedGames.play
#print axioms OR.RepeatedGames.histFrom
#print axioms OR.RepeatedGames.pathFrom
#print axioms OR.RepeatedGames.outcome
#print axioms OR.RepeatedGames.stream
#print axioms OR.RepeatedGames.histFrom_zero
#print axioms OR.RepeatedGames.histFrom_succ
#print axioms OR.RepeatedGames.pathFrom_zero
#print axioms OR.RepeatedGames.pathFrom_succ
#print axioms OR.RepeatedGames.histFrom_succ'
#print axioms OR.RepeatedGames.histFrom_eq
#print axioms OR.RepeatedGames.length_histFrom
#print axioms OR.RepeatedGames.pathFrom_congr
#print axioms OR.RepeatedGames.IsNE
#print axioms OR.RepeatedGames.IsSPE
#print axioms OR.RepeatedGames.IsSPE.isNE
#print axioms OR.RepeatedGames.cont
#print axioms OR.RepeatedGames.play_cont
#print axioms OR.RepeatedGames.histFrom_cont
#print axioms OR.RepeatedGames.pathFrom_cont
#print axioms OR.RepeatedGames.outcome_cont
#print axioms OR.RepeatedGames.stream_cont
#print axioms OR.RepeatedGames.cont_update
#print axioms OR.RepeatedGames.claim_8_9_d
#print axioms OR.RepeatedGames.isSPE_iff_forall_isNE_cont
#print axioms OR.RepeatedGames.boundedStream_stream
#print axioms OR.RepeatedGames.discValue
#print axioms OR.RepeatedGames.HasLoMValue
#print axioms OR.RepeatedGames.isNE_disc_iff_discValue
#print axioms OR.RepeatedGames.repeatedForm
#print axioms OR.RepeatedGames.repeatedForm_isInfiniteHistory
#print axioms OR.RepeatedGames.repeatedForm_isNonterminal
#print axioms OR.RepeatedGames.repeatedForm_mem_actionSetOf
#print axioms OR.RepeatedGames.infTerminal
#print axioms OR.RepeatedGames.termSeq
#print axioms OR.RepeatedGames.termSeq_infTerminal
#print axioms OR.RepeatedGames.ofR
#print axioms OR.RepeatedGames.toR
#print axioms OR.RepeatedGames.toR_ofR
#print axioms OR.RepeatedGames.ofR_toR
#print axioms OR.RepeatedGames.strategyEquiv
#print axioms OR.RepeatedGames.claim_8_3_b
#print axioms OR.RepeatedGames.jointAct_ofR
#print axioms OR.RepeatedGames.playFrom_ofR
#print axioms OR.RepeatedGames.outcomeFrom_ofR
#print axioms OR.RepeatedGames.prependSeq_nil
#print axioms OR.RepeatedGames.outcome_ofR
#print axioms OR.RepeatedGames.eq_ofR_update
#print axioms OR.RepeatedGames.others_ofR_update
#print axioms OR.RepeatedGames.RepeatedGameData
#print axioms OR.RepeatedGames.RepeatedGameData.mk
#print axioms OR.RepeatedGames.RepeatedGameData.stage
#print axioms OR.RepeatedGames.RepeatedGameData.pref
#print axioms OR.RepeatedGames.RepeatedGameData.isPreference
#print axioms OR.RepeatedGames.RepeatedGameData.weaklySeparable
#print axioms OR.RepeatedGames.RepeatedGameData.toSimultaneousGame
#print axioms OR.RepeatedGames.definition_137_1
#print axioms OR.RepeatedGames.discountedGame
#print axioms OR.RepeatedGames.discWeakPref_iff_not_discPrefers
#print axioms OR.RepeatedGames.def_8_3_t
#print axioms OR.RepeatedGames.discWeakPref_prependSeq
#print axioms OR.RepeatedGames.isNE_disc_iff_isNashEquilibrium
#print axioms OR.RepeatedGames.isSPE_disc_iff_isSubgamePerfect
#print axioms OR.RepeatedGames.toOS
#print axioms OR.RepeatedGames.ofOS
#print axioms OR.RepeatedGames.toOS_ofOS
#print axioms OR.RepeatedGames.ofOS_toOS
#print axioms OR.RepeatedGames.osPlay_toOS
#print axioms OR.RepeatedGames.osPath_toOS
#print axioms OR.RepeatedGames.osValue_toOS
#print axioms OR.RepeatedGames.toOS_update
#print axioms OR.RepeatedGames.discValue_eq_osValue
#print axioms OR.RepeatedGames.isSPE_disc_iff_isRepeatedSPNE
#print axioms OR.RepeatedGames.def_8_3_a
#print axioms OR.RepeatedGames.def_8_3_a_finite
#print axioms OR.RepeatedGames.payoffVec
#print axioms OR.RepeatedGames.IsPayoffProfile
#print axioms OR.RepeatedGames.IsFeasible
#print axioms OR.RepeatedGames.def_8_3_v
#print axioms OR.RepeatedGames.pdU
#print axioms OR.RepeatedGames.figure_134_1
#print axioms OR.RepeatedGames.claim_8_1_a
#print axioms OR.RepeatedGames.gTwoU
#print axioms OR.RepeatedGames.figure_146_1
#print axioms OR.RepeatedGames.claim_8_3_x
#print axioms OR.RepeatedGames.exr139U
#print axioms OR.RepeatedGames.exr139Profile
#print axioms OR.RepeatedGames.outcome_exr139Profile
#print axioms OR.RepeatedGames.exr139_feasible_sum
#print axioms OR.RepeatedGames.exercise_139_1
#print axioms OR.RepeatedGames.Machine
#print axioms OR.RepeatedGames.Machine.mk
#print axioms OR.RepeatedGames.Machine.init
#print axioms OR.RepeatedGames.Machine.out
#print axioms OR.RepeatedGames.Machine.trans
#print axioms OR.RepeatedGames.Machine.state
#print axioms OR.RepeatedGames.Machine.act
#print axioms OR.RepeatedGames.Machine.Executes
#print axioms OR.RepeatedGames.Machine.numStates
#print axioms OR.RepeatedGames.Machine.comap
#print axioms OR.RepeatedGames.Machine.startAt
#print axioms OR.RepeatedGames.Machine.ofFun
#print axioms OR.RepeatedGames.Machine.state_nil
#print axioms OR.RepeatedGames.Machine.state_append
#print axioms OR.RepeatedGames.Machine.state_append_singleton
#print axioms OR.RepeatedGames.Machine.act_append
#print axioms OR.RepeatedGames.Machine.executes_act
#print axioms OR.RepeatedGames.Machine.executes_iff
#print axioms OR.RepeatedGames.Machine.state_comap
#print axioms OR.RepeatedGames.Machine.act_comap
#print axioms OR.RepeatedGames.Machine.executes_comap
#print axioms OR.RepeatedGames.Machine.state_ofFun
#print axioms OR.RepeatedGames.Machine.executes_ofFun
#print axioms OR.RepeatedGames.RMachine
#print axioms OR.RepeatedGames.opponentMachine
#print axioms OR.RepeatedGames.opponentMachine_act
#print axioms OR.RepeatedGames.opponentMachine_executes
#print axioms OR.RepeatedGames.def_8_4_a
#print axioms OR.RepeatedGames.claim_8_4_c
#print axioms OR.RepeatedGames.jointInit
#print axioms OR.RepeatedGames.jointOut
#print axioms OR.RepeatedGames.jointStep
#print axioms OR.RepeatedGames.runState
#print axioms OR.RepeatedGames.runPath
#print axioms OR.RepeatedGames.execProfile
#print axioms OR.RepeatedGames.runState_zero
#print axioms OR.RepeatedGames.runState_succ
#print axioms OR.RepeatedGames.runState_eq
#print axioms OR.RepeatedGames.def_8_4_b
#print axioms OR.RepeatedGames.runPath_eq_outcome
#print axioms OR.RepeatedGames.runPath_eq_outcome_of_executes
#print axioms OR.RepeatedGames.claim_8_4_i
#print axioms OR.RepeatedGames.iterate_eventually_periodic
#print axioms OR.RepeatedGames.claim_8_4_g
#print axioms OR.RepeatedGames.Machine.act_replicate_eventually_periodic
#print axioms OR.RepeatedGames.squareStrategy
#print axioms OR.RepeatedGames.not_eventually_periodic_squares
#print axioms OR.RepeatedGames.exercise_143_1
#print axioms OR.RepeatedGames.exercise_143_1_printed_false
#print axioms OR.RepeatedGames.exercise_143_1_printed_false_empty
#print axioms OR.RepeatedGames.PDOutcome
#print axioms OR.RepeatedGames.grimStrategy
#print axioms OR.RepeatedGames.grimMachine
#print axioms OR.RepeatedGames.example_141_1
#print axioms OR.RepeatedGames.claim_8_4_e
#print axioms OR.RepeatedGames.claim_8_4_d
#print axioms OR.RepeatedGames.mOne
#print axioms OR.RepeatedGames.example_141_2
#print axioms OR.RepeatedGames.mTwo
#print axioms OR.RepeatedGames.pdQ
#print axioms OR.RepeatedGames.pdMachines
#print axioms OR.RepeatedGames.figure_142_2
#print axioms OR.RepeatedGames.figure_142_2_payoffs
#print axioms OR.RepeatedGames.claim_8_4_f
#print axioms OR.RepeatedGames.dOnceMachine
#print axioms OR.RepeatedGames.claimHMachines
#print axioms OR.RepeatedGames.claim_8_4_h
#print axioms OR.RepeatedGames.bestReplyValue_update_self
#print axioms OR.RepeatedGames.IsBestResp
#print axioms OR.RepeatedGames.bestReplyValue_eq_of_isBestResp
#print axioms OR.RepeatedGames.exists_isBestResp
#print axioms OR.RepeatedGames.bestResp
#print axioms OR.RepeatedGames.isBestResp_bestResp
#print axioms OR.RepeatedGames.u_update_bestResp
#print axioms OR.RepeatedGames.isBestResp_iff_mem_bestResponse
#print axioms OR.RepeatedGames.minimaxValue_le_bestReplyValue
#print axioms OR.RepeatedGames.IsMinmaxProfile
#print axioms OR.RepeatedGames.exists_isMinmaxProfile
#print axioms OR.RepeatedGames.bestReplyValue_eq_of_isMinmaxProfile
#print axioms OR.RepeatedGames.def_8_5_b
#print axioms OR.RepeatedGames.IsEnforceable
#print axioms OR.RepeatedGames.IsStrictlyEnforceable
#print axioms OR.RepeatedGames.IsEnforceableOutcome
#print axioms OR.RepeatedGames.IsStrictlyEnforceableOutcome
#print axioms OR.RepeatedGames.def_8_5_c
#print axioms OR.RepeatedGames.punish
#print axioms OR.RepeatedGames.isMinmaxProfile_punish
#print axioms OR.RepeatedGames.u_update_punish_le
#print axioms OR.RepeatedGames.def_8_5_d
#print axioms OR.RepeatedGames.claim_8_5_e
#print axioms OR.RepeatedGames.mixedMinmax
#print axioms OR.RepeatedGames.mixedMinmax_le
#print axioms OR.RepeatedGames.mixedMinmax_le_minimaxValue
#print axioms OR.RepeatedGames.mpU
#print axioms OR.RepeatedGames.halfMixed
#print axioms OR.RepeatedGames.claim_8_5_f
#print axioms OR.RepeatedGames.isFeasible_iff_nat
#print axioms OR.RepeatedGames.cyclePath
#print axioms OR.RepeatedGames.cyclePath_add
#print axioms OR.RepeatedGames.sum_range_cyclePath
#print axioms OR.RepeatedGames.sum_range_mul_periodic
#print axioms OR.RepeatedGames.hasLoMPayoff_periodic
#print axioms OR.RepeatedGames.exists_cycle
#print axioms OR.RepeatedGames.claim_8_5_a
#print axioms OR.RepeatedGames.play_update
#print axioms OR.RepeatedGames.le_discPayoff
#print axioms OR.RepeatedGames.minimaxValue_le_stream_bestResp
#print axioms OR.RepeatedGames.le_avg_of_forall_le
#print axioms OR.RepeatedGames.proposition_144_1_lom
#print axioms OR.RepeatedGames.proposition_144_1_disc
#print axioms OR.RepeatedGames.minimax_le_discPayoff
#print axioms OR.RepeatedGames.exercise_144_2
#print axioms OR.RepeatedGames.soleDeviant
#print axioms OR.RepeatedGames.soleDeviant_self
#print axioms OR.RepeatedGames.soleDeviant_eq_some
#print axioms OR.RepeatedGames.firstDev
#print axioms OR.RepeatedGames.firstDev_nil
#print axioms OR.RepeatedGames.firstDev_append
#print axioms OR.RepeatedGames.firstDev_append_singleton
#print axioms OR.RepeatedGames.firstDev_append_of_eq_some
#print axioms OR.RepeatedGames.firstDev_seqPrefix
#print axioms OR.RepeatedGames.trigger
#print axioms OR.RepeatedGames.outcome_trigger
#print axioms OR.RepeatedGames.trigger_deviation
#print axioms OR.RepeatedGames.not_lomPrefers_of_eventually_le
#print axioms OR.RepeatedGames.trigger_isNE_lom
#print axioms OR.RepeatedGames.proposition_144_3
#print axioms OR.RepeatedGames.triggerMachine
#print axioms OR.RepeatedGames.triggerMachine_state
#print axioms OR.RepeatedGames.exercise_145_1
#print axioms OR.RepeatedGames.periodic_shift
#print axioms OR.RepeatedGames.sum_range_periodic_window
#print axioms OR.RepeatedGames.disc_periodic
#print axioms OR.RepeatedGames.periodic_disc_uniform
#print axioms OR.RepeatedGames.disc_deviation_nonpos
#print axioms OR.RepeatedGames.proposition_145_2
#print axioms OR.RepeatedGames.bestReplyValue_fin2
#print axioms OR.RepeatedGames.claim_8_5_i
#print axioms OR.RepeatedGames.claim_8_5_j
#print axioms OR.RepeatedGames.punish_gTwoU_one
#print axioms OR.RepeatedGames.soleDeviant_eq_none_of_ne
#print axioms OR.RepeatedGames.gAA
#print axioms OR.RepeatedGames.gAD
#print axioms OR.RepeatedGames.gTwoTrigger
#print axioms OR.RepeatedGames.stream_gTwoTrigger_after
#print axioms OR.RepeatedGames.stream_gTwoTrigger_after_dev
#print axioms OR.RepeatedGames.claim_8_5_k
#print axioms OR.RepeatedGames.discPayoff_mono
#print axioms OR.RepeatedGames.discPayoff_add_const
#print axioms OR.RepeatedGames.discPayoff_head
#print axioms OR.RepeatedGames.exercise_146_1
#print axioms OR.RepeatedGames.fracCount
#print axioms OR.RepeatedGames.fracCount_step
#print axioms OR.RepeatedGames.fracPath
#print axioms OR.RepeatedGames.pdU_fracPath
#print axioms OR.RepeatedGames.hasLoMPayoff_fracPath
#print axioms OR.RepeatedGames.isFeasible_pdU_rat
#print axioms OR.RepeatedGames.claim_8_5_g_printed_false
#print axioms OR.RepeatedGames.claim_8_5_g
#print axioms OR.RepeatedGames.proposition_145_2_mwg
#print axioms OR.RepeatedGames.sum_le_of_blocks
#print axioms OR.RepeatedGames.hasLoMPayoff_of_sum_bounded
#print axioms OR.RepeatedGames.not_lomPrefers_of_sum_le
#print axioms OR.RepeatedGames.not_lomPrefers_of_blocks
#print axioms OR.RepeatedGames.hasLoMPayoff_of_blocks
#print axioms OR.RepeatedGames.bookMod
#print axioms OR.RepeatedGames.def_8_6_c
#print axioms OR.RepeatedGames.PFState
#print axioms OR.RepeatedGames.pfStart
#print axioms OR.RepeatedGames.pfLast
#print axioms OR.RepeatedGames.pfNext
#print axioms OR.RepeatedGames.aloneDeviant
#print axioms OR.RepeatedGames.aloneDeviant_self
#print axioms OR.RepeatedGames.aloneDeviant_eq_some
#print axioms OR.RepeatedGames.pfTrans
#print axioms OR.RepeatedGames.pfOut
#print axioms OR.RepeatedGames.pfMachine
#print axioms OR.RepeatedGames.pfProfile
#print axioms OR.RepeatedGames.pfState
#print axioms OR.RepeatedGames.pfMachine_state
#print axioms OR.RepeatedGames.pfProfile_apply
#print axioms OR.RepeatedGames.pfState_append_singleton
#print axioms OR.RepeatedGames.pf_punish_run
#print axioms OR.RepeatedGames.pf_norm_run
#print axioms OR.RepeatedGames.pf_reach
#print axioms OR.RepeatedGames.nat_succ_mod_of_lt
#print axioms OR.RepeatedGames.nat_succ_mod_of_not_lt
#print axioms OR.RepeatedGames.cyclePath_of_lt
#print axioms OR.RepeatedGames.pf_conform_run
#print axioms OR.RepeatedGames.pf_eq_update_of_norm
#print axioms OR.RepeatedGames.pf_eq_update_of_punish
#print axioms OR.RepeatedGames.pf_step_dev
#print axioms OR.RepeatedGames.pf_dev_cycle
#print axioms OR.RepeatedGames.pf_sum_cycle
#print axioms OR.RepeatedGames.pf_dev_block
#print axioms OR.RepeatedGames.pf_run_trans
#print axioms OR.RepeatedGames.pf_run_out
#print axioms OR.RepeatedGames.claim_8_6_d
#print axioms OR.RepeatedGames.pfProfile_isSPE
#print axioms OR.RepeatedGames.maxGain
#print axioms OR.RepeatedGames.le_maxGain
#print axioms OR.RepeatedGames.exists_punishLength
#print axioms OR.RepeatedGames.claim_8_6_b
#print axioms OR.RepeatedGames.pfMachine_numStates
#print axioms OR.RepeatedGames.proposition_146_2_machine
#print axioms OR.RepeatedGames.proposition_146_2
#print axioms OR.RepeatedGames.claim_8_5_h
#print axioms OR.RepeatedGames.gDA
#print axioms OR.RepeatedGames.punish_gTwoU_zero
#print axioms OR.RepeatedGames.gTwoCycle
#print axioms OR.RepeatedGames.gTwoPF
#print axioms OR.RepeatedGames.maxGain_gTwoU
#print axioms OR.RepeatedGames.pfState_gTwo_dev
#print axioms OR.RepeatedGames.pfState_gAD
#print axioms OR.RepeatedGames.pfState_gDA
#print axioms OR.RepeatedGames.gTwoPF_after_gAD
#print axioms OR.RepeatedGames.gTwoPF_streams
#print axioms OR.RepeatedGames.pathFrom_pfProfile_of_start
#print axioms OR.RepeatedGames.gTwoPF_isSPE
#print axioms OR.RepeatedGames.gTwoPF_apply
#print axioms OR.RepeatedGames.claim_8_6_f
#print axioms OR.RepeatedGames.claim_8_6_g_streams
#print axioms OR.RepeatedGames.claim_8_6_g
#print axioms OR.RepeatedGames.claim_8_2_b
#print axioms OR.RepeatedGames.IsLongShortSPE
#print axioms OR.RepeatedGames.isLongShortSPE_iff
#print axioms OR.RepeatedGames.coopInd
#print axioms OR.RepeatedGames.stream_pdU_of_shortD
#print axioms OR.RepeatedGames.exercise_148_1_a
#print axioms OR.RepeatedGames.exercise_148_1_a_payoff
#print axioms OR.RepeatedGames.pdModU
#print axioms OR.RepeatedGames.lsTarget
#print axioms OR.RepeatedGames.LSDev
#print axioms OR.RepeatedGames.lsProfile
#print axioms OR.RepeatedGames.lsDev_append_singleton
#print axioms OR.RepeatedGames.lsDev_histFrom_mono
#print axioms OR.RepeatedGames.lsPay
#print axioms OR.RepeatedGames.pdModU_target
#print axioms OR.RepeatedGames.ls_path_of_nodev
#print axioms OR.RepeatedGames.ls_nodev_self
#print axioms OR.RepeatedGames.ls_stream_lom
#print axioms OR.RepeatedGames.lsProfile_isLongShortSPE
#print axioms OR.RepeatedGames.exercise_148_1_b
#print axioms OR.RepeatedGames.aloneDeviant_spec
#print axioms OR.RepeatedGames.aloneDeviant_eq_none_of_two
#print axioms OR.RepeatedGames.aloneDeviant_eq_none_of_not
#print axioms OR.RepeatedGames.OTState
#print axioms OR.RepeatedGames.punProf
#print axioms OR.RepeatedGames.u_punProf_self
#print axioms OR.RepeatedGames.otTrans
#print axioms OR.RepeatedGames.otOut
#print axioms OR.RepeatedGames.otMachine
#print axioms OR.RepeatedGames.otProfile
#print axioms OR.RepeatedGames.otState
#print axioms OR.RepeatedGames.otOut_some
#print axioms OR.RepeatedGames.otMachine_state
#print axioms OR.RepeatedGames.otProfile_apply
#print axioms OR.RepeatedGames.otMachine_executes
#print axioms OR.RepeatedGames.otState_append_singleton
#print axioms OR.RepeatedGames.otTrans_norm_dev
#print axioms OR.RepeatedGames.otTrans_norm_stay
#print axioms OR.RepeatedGames.otTrans_punish_conform
#print axioms OR.RepeatedGames.otTrans_punish_two
#print axioms OR.RepeatedGames.otTrans_punish_one
#print axioms OR.RepeatedGames.aloneDeviant_congr
#print axioms OR.RepeatedGames.otTrans_punish_update
#print axioms OR.RepeatedGames.otDec
#print axioms OR.RepeatedGames.otTrans_conform
#print axioms OR.RepeatedGames.otTrans_self_punish
#print axioms OR.RepeatedGames.otTrans_dev
#print axioms OR.RepeatedGames.otDec_run
#print axioms OR.RepeatedGames.ot_reach_norm
#print axioms OR.RepeatedGames.ot_conform_norm
#print axioms OR.RepeatedGames.otState_run
#print axioms OR.RepeatedGames.outcome_otProfile
#print axioms OR.RepeatedGames.otPot
#print axioms OR.RepeatedGames.ot_step_eq
#print axioms OR.RepeatedGames.ot_step_le
#print axioms OR.RepeatedGames.sum_le_of_pot
#print axioms OR.RepeatedGames.sum_eq_of_pot
#print axioms OR.RepeatedGames.claim_8_7_c
#print axioms OR.RepeatedGames.otProfile_isSPE
#print axioms OR.RepeatedGames.exists_nat_forall_lt
#print axioms OR.RepeatedGames.claim_8_7_b
#print axioms OR.RepeatedGames.proposition_149_1_machine
#print axioms OR.RepeatedGames.proposition_149_1
#print axioms OR.RepeatedGames.lemma_153_1_value
#print axioms OR.RepeatedGames.oneDev
#print axioms OR.RepeatedGames.play_oneDev
#print axioms OR.RepeatedGames.pathFrom_oneDev
#print axioms OR.RepeatedGames.stream_oneDev_zero
#print axioms OR.RepeatedGames.stream_oneDev_succ
#print axioms OR.RepeatedGames.lemma_153_1
#print axioms OR.RepeatedGames.exercise_153_2
#print axioms OR.RepeatedGames.RWState
#print axioms OR.RepeatedGames.rwTarget
#print axioms OR.RepeatedGames.rwTrans
#print axioms OR.RepeatedGames.rwOut
#print axioms OR.RepeatedGames.rwMachine
#print axioms OR.RepeatedGames.rwProfile
#print axioms OR.RepeatedGames.rwState
#print axioms OR.RepeatedGames.rwOutP
#print axioms OR.RepeatedGames.rwDec
#print axioms OR.RepeatedGames.rwMachine_state
#print axioms OR.RepeatedGames.rwProfile_apply
#print axioms OR.RepeatedGames.rwMachine_executes
#print axioms OR.RepeatedGames.play_rwProfile
#print axioms OR.RepeatedGames.rwState_append_singleton
#print axioms OR.RepeatedGames.update_punish_punProf
#print axioms OR.RepeatedGames.rwTrans_conform
#print axioms OR.RepeatedGames.rwTrans_self_punish
#print axioms OR.RepeatedGames.rwTrans_dev
#print axioms OR.RepeatedGames.pathFrom_rwProfile
#print axioms OR.RepeatedGames.rwDec_iterate_inl
#print axioms OR.RepeatedGames.rwDec_iterate_inr
#print axioms OR.RepeatedGames.outcome_rwProfile
#print axioms OR.RepeatedGames.rwState_good
#print axioms OR.RepeatedGames.rwValue
#print axioms OR.RepeatedGames.rwValue_head
#print axioms OR.RepeatedGames.rwValue_inl
#print axioms OR.RepeatedGames.rwValue_inr
#print axioms OR.RepeatedGames.rw_oneShot
#print axioms OR.RepeatedGames.rwProfile_isSPE
#print axioms OR.RepeatedGames.rw_cond1_iff
#print axioms OR.RepeatedGames.tsum_pow_add_mul
#print axioms OR.RepeatedGames.rw_cond2_iff
#print axioms OR.RepeatedGames.exists_lt_one_of_eventually
#print axioms OR.RepeatedGames.claim_8_8_c
#print axioms OR.RepeatedGames.proposition_151_1_machine
#print axioms OR.RepeatedGames.proposition_151_1
#print axioms OR.RepeatedGames.claim_8_9_a
#print axioms OR.RepeatedGames.claim_8_9_a_self
#print axioms OR.RepeatedGames.grimProfile
#print axioms OR.RepeatedGames.allDProfile
#print axioms OR.RepeatedGames.PDCoop
#print axioms OR.RepeatedGames.pdCoop_append
#print axioms OR.RepeatedGames.play_grimProfile_coop
#print axioms OR.RepeatedGames.play_grimProfile_not_coop
#print axioms OR.RepeatedGames.pathFrom_grimProfile_coop
#print axioms OR.RepeatedGames.pathFrom_grimProfile_not_coop
#print axioms OR.RepeatedGames.pathFrom_allDProfile
#print axioms OR.RepeatedGames.tsum_disc_const
#print axioms OR.RepeatedGames.pdU_cc
#print axioms OR.RepeatedGames.pdU_dd
#print axioms OR.RepeatedGames.pdU_update_cc
#print axioms OR.RepeatedGames.pdU_update_dd_le
#print axioms OR.RepeatedGames.tsum_grimProfile_coop
#print axioms OR.RepeatedGames.tsum_grimProfile_not_coop
#print axioms OR.RepeatedGames.pdCoop_nil
#print axioms OR.RepeatedGames.claim_8_1_b
#print axioms OR.RepeatedGames.claim_8_2_b_disc
#print axioms OR.RepeatedGames.play_allDProfile
#print axioms OR.RepeatedGames.allDProfile_isSPE
#print axioms OR.RepeatedGames.pd_cc_efficient
#print axioms OR.RepeatedGames.claim_8_notes_b
#print axioms OR.RepeatedGames.ExrA
#print axioms OR.RepeatedGames.exrF
#print axioms OR.RepeatedGames.exrU
#print axioms OR.RepeatedGames.exrZero
#print axioms OR.RepeatedGames.exrOne
#print axioms OR.RepeatedGames.exrF_nonneg
#print axioms OR.RepeatedGames.exrF_le_one
#print axioms OR.RepeatedGames.exrU_abs_le
#print axioms OR.RepeatedGames.exrF_update_zero
#print axioms OR.RepeatedGames.exrF_update_one
#print axioms OR.RepeatedGames.exrF_update_two
#print axioms OR.RepeatedGames.exrPun
#print axioms OR.RepeatedGames.exrF_update_exrPun
#print axioms OR.RepeatedGames.exr_minimaxValue
#print axioms OR.RepeatedGames.exrProf
#print axioms OR.RepeatedGames.exrF_exrProf
#print axioms OR.RepeatedGames.exercise_152_1_a
#print axioms OR.RepeatedGames.exr_dev
#print axioms OR.RepeatedGames.exercise_152_1_b
#print axioms OR.RepeatedGames.exrStar
#print axioms OR.RepeatedGames.exrF_exrStar
#print axioms OR.RepeatedGames.exercise_152_1_c
#print axioms OR.RepeatedGames.pc_eventually_play_eq
#print axioms OR.RepeatedGames.pc_eventually_histFrom_eq
#print axioms OR.RepeatedGames.pc_continuous_stream
#print axioms OR.RepeatedGames.pc_continuous_disc
#print axioms OR.RepeatedGames.pc_continuous_disc_sub
#print axioms OR.RepeatedGames.pc_isClosed_isSPE
#print axioms OR.RepeatedGames.IsSPEPayoff
#print axioms OR.RepeatedGames.pc_isCompact_isSPE
#print axioms OR.RepeatedGames.pc_continuous_discValue
#print axioms OR.RepeatedGames.lemma_153_3_isCompact
#print axioms OR.RepeatedGames.lemma_153_3
#print axioms OR.RepeatedGames.lemma_153_3_isClosed
#print axioms OR.RepeatedGames.claim_8_9_c_isCompact
#print axioms OR.RepeatedGames.claim_8_9_c
#print axioms OR.RepeatedGames.claim_8_9_c_isLeast
#print axioms OR.RepeatedGames.mpU_abs_le
#print axioms OR.RepeatedGames.mpU_loser
#print axioms OR.RepeatedGames.claim_8_9_c_no_spe
#print axioms OR.RepeatedGames.PCState
#print axioms OR.RepeatedGames.pcTarget
#print axioms OR.RepeatedGames.pcNext
#print axioms OR.RepeatedGames.pcTrans
#print axioms OR.RepeatedGames.pcMachine
#print axioms OR.RepeatedGames.pcProfile
#print axioms OR.RepeatedGames.pcState
#print axioms OR.RepeatedGames.pcMachine_state
#print axioms OR.RepeatedGames.pcProfile_apply
#print axioms OR.RepeatedGames.pcMachine_executes
#print axioms OR.RepeatedGames.play_pcProfile
#print axioms OR.RepeatedGames.pcState_append_singleton
#print axioms OR.RepeatedGames.pcTrans_conform
#print axioms OR.RepeatedGames.pcTrans_of_aloneDeviant
#print axioms OR.RepeatedGames.pcTrans_dev
#print axioms OR.RepeatedGames.pcNext_iterate_inl
#print axioms OR.RepeatedGames.pcNext_iterate_inr
#print axioms OR.RepeatedGames.pathFrom_pcProfile
#print axioms OR.RepeatedGames.outcome_pcProfile
#print axioms OR.RepeatedGames.pathFrom_pcProfile_of_aloneDeviant
#print axioms OR.RepeatedGames.pathFrom_histFrom
#print axioms OR.RepeatedGames.pc_support
#print axioms OR.RepeatedGames.pc_lower
#print axioms OR.RepeatedGames.pc_tsum_head
#print axioms OR.RepeatedGames.pcProfile_isSPE
#print axioms OR.RepeatedGames.proposition_154_1_given
#print axioms OR.RepeatedGames.proposition_154_1_iff
#print axioms OR.RepeatedGames.proposition_154_1
#print axioms OR.RepeatedGames.claim_8_9_b
#print axioms OR.RepeatedGames.proposition_154_1_pd
#print axioms OR.RepeatedGames.PCSupported
#print axioms OR.RepeatedGames.pcSupported_of_isSPE
#print axioms OR.RepeatedGames.pcProfile_isSPE_of_supported
#print axioms OR.RepeatedGames.pcc_continuous_tail
#print axioms OR.RepeatedGames.pcc_isClosed_supported
#print axioms OR.RepeatedGames.pcc_exists_penalCode
#print axioms OR.RepeatedGames.lemma_153_3_isCompact_compact
#print axioms OR.RepeatedGames.lemma_153_3_isClosed_compact
#print axioms OR.RepeatedGames.lemma_153_3_compact
#print axioms OR.RepeatedGames.claim_8_9_c_compact
#print axioms OR.RepeatedGames.proposition_154_1_compact
#print axioms OR.RepeatedGames.finVal
#print axioms OR.RepeatedGames.finPayoff
#print axioms OR.RepeatedGames.IsFinNE
#print axioms OR.RepeatedGames.IsFinSPE
#print axioms OR.RepeatedGames.isFinNE_iff_finVal
#print axioms OR.RepeatedGames.IsFinSPE.isFinNE
#print axioms OR.RepeatedGames.finVal_zero
#print axioms OR.RepeatedGames.finVal_succ
#print axioms OR.RepeatedGames.finVal_add
#print axioms OR.RepeatedGames.finVal_congr
#print axioms OR.RepeatedGames.finVal_oneDev
#print axioms OR.RepeatedGames.finVal_update_succ
#print axioms OR.RepeatedGames.FinOneShot
#print axioms OR.RepeatedGames.isFinSPE_iff_oneShot
#print axioms OR.RepeatedGames.histFrom_update_of_lt
#print axioms OR.RepeatedGames.IsFinNE.oneShot
#print axioms OR.RepeatedGames.claim_8_10_b
#print axioms OR.RepeatedGames.claim_8_10_f
#print axioms OR.RepeatedGames.outcome_update_of_lt
#print axioms OR.RepeatedGames.proposition_155_1
#print axioms OR.RepeatedGames.frTarget
#print axioms OR.RepeatedGames.FRState
#print axioms OR.RepeatedGames.frTrans
#print axioms OR.RepeatedGames.frTrans_inl_lt
#print axioms OR.RepeatedGames.frTrans_inl_ge
#print axioms OR.RepeatedGames.frTrans_inr
#print axioms OR.RepeatedGames.frOut
#print axioms OR.RepeatedGames.frMachine
#print axioms OR.RepeatedGames.frProfile
#print axioms OR.RepeatedGames.frState
#print axioms OR.RepeatedGames.frProfile_apply
#print axioms OR.RepeatedGames.frState_append_singleton
#print axioms OR.RepeatedGames.frMachine_executes
#print axioms OR.RepeatedGames.play_frProfile_inl
#print axioms OR.RepeatedGames.play_frProfile_inr
#print axioms OR.RepeatedGames.frState_histFrom
#print axioms OR.RepeatedGames.outcome_frProfile
#print axioms OR.RepeatedGames.frProfile_isFinNE
#print axioms OR.RepeatedGames.sum_Ico_frTarget_const
#print axioms OR.RepeatedGames.proposition_156_1_machine
#print axioms OR.RepeatedGames.proposition_156_1
#print axioms OR.RepeatedGames.fr_periodic_sum
#print axioms OR.RepeatedGames.claim_8_10_e
#print axioms OR.RepeatedGames.exercise_157_1
#print axioms OR.RepeatedGames.isStageNash_iff
#print axioms OR.RepeatedGames.finVal_of_play_eq
#print axioms OR.RepeatedGames.isFinSPE_of_play_eq
#print axioms OR.RepeatedGames.constProfile
#print axioms OR.RepeatedGames.isFinSPE_constProfile
#print axioms OR.RepeatedGames.proposition_157_2
#print axioms OR.RepeatedGames.proposition_157_2_value
#print axioms OR.RepeatedGames.proposition_157_2_unique
#print axioms OR.RepeatedGames.pd_isStageNash_iff
#print axioms OR.RepeatedGames.claim_8_2_a
#print axioms OR.RepeatedGames.claim_8_2_c
#print axioms OR.RepeatedGames.claim_8_2_c_mwg
#print axioms OR.RepeatedGames.Fig158A
#print axioms OR.RepeatedGames.fig158U
#print axioms OR.RepeatedGames.figure_158_1
#print axioms OR.RepeatedGames.fig158Trans
#print axioms OR.RepeatedGames.fig158Out
#print axioms OR.RepeatedGames.fig158Machine
#print axioms OR.RepeatedGames.fig158Profile
#print axioms OR.RepeatedGames.fig158_foldl_fst
#print axioms OR.RepeatedGames.fig158_state_fst
#print axioms OR.RepeatedGames.fig158_state_snd
#print axioms OR.RepeatedGames.play_fig158Profile
#print axioms OR.RepeatedGames.fig158V
#print axioms OR.RepeatedGames.fig158_value
#print axioms OR.RepeatedGames.fig158Profile_isFinSPE
#print axioms OR.RepeatedGames.fig158_state_histFrom
#print axioms OR.RepeatedGames.outcome_fig158Profile
#print axioms OR.RepeatedGames.claim_8_10_i
#print axioms OR.RepeatedGames.claim_8_10_j
#print axioms OR.RepeatedGames.claim_8_10_k
#print axioms OR.RepeatedGames.finForm
#print axioms OR.RepeatedGames.finForm_isNonterminal_iff
#print axioms OR.RepeatedGames.finForm_hasFiniteHorizon
#print axioms OR.RepeatedGames.finForm_isFiniteTerminal
#print axioms OR.RepeatedGames.finForm_mem_actionSetOf
#print axioms OR.RepeatedGames.ofF
#print axioms OR.RepeatedGames.toF
#print axioms OR.RepeatedGames.ofF_toF
#print axioms OR.RepeatedGames.jointAct_ofF
#print axioms OR.RepeatedGames.outcomeFrom_ofF
#print axioms OR.RepeatedGames.sum_map_histFrom
#print axioms OR.RepeatedGames.finTermPayoff
#print axioms OR.RepeatedGames.finGame
#print axioms OR.RepeatedGames.finTermPayoff_outcomeFrom
#print axioms OR.RepeatedGames.eq_ofF_update
#print axioms OR.RepeatedGames.others_ofF_update
#print axioms OR.RepeatedGames.isFinNE_iff_isNashEquilibrium
#print axioms OR.RepeatedGames.isFinSPE_iff_isSubgamePerfect
#print axioms OR.RepeatedGames.def_8_10_a
#print axioms OR.RepeatedGames.rwSum
#print axioms OR.RepeatedGames.rwSum_zero
#print axioms OR.RepeatedGames.rwSum_succ
#print axioms OR.RepeatedGames.rwOutP_inl
#print axioms OR.RepeatedGames.rwOutP_inr
#print axioms OR.RepeatedGames.rwSum_inl
#print axioms OR.RepeatedGames.rwSum_inr
#print axioms OR.RepeatedGames.rwSum_ge
#print axioms OR.RepeatedGames.rwFin_oneShot
#print axioms OR.RepeatedGames.FPState
#print axioms OR.RepeatedGames.fpTrans
#print axioms OR.RepeatedGames.fpOutP
#print axioms OR.RepeatedGames.fpMachine
#print axioms OR.RepeatedGames.fpProfile
#print axioms OR.RepeatedGames.fpState
#print axioms OR.RepeatedGames.fpStep
#print axioms OR.RepeatedGames.fpVal
#print axioms OR.RepeatedGames.fpMachine_executes
#print axioms OR.RepeatedGames.play_fpProfile
#print axioms OR.RepeatedGames.fpState_append_singleton
#print axioms OR.RepeatedGames.fpState_fst
#print axioms OR.RepeatedGames.fpState_snd
#print axioms OR.RepeatedGames.pathFrom_fpProfile
#print axioms OR.RepeatedGames.finVal_fpProfile
#print axioms OR.RepeatedGames.fpVal_succ
#print axioms OR.RepeatedGames.fpVal_some
#print axioms OR.RepeatedGames.fpVal_late
#print axioms OR.RepeatedGames.fpStep_early
#print axioms OR.RepeatedGames.fpVal_early
#print axioms OR.RepeatedGames.fpVal_start
#print axioms OR.RepeatedGames.fp_oneShot
#print axioms OR.RepeatedGames.fpProfile_isFinSPE
#print axioms OR.RepeatedGames.fpProfile_finPayoff
#print axioms OR.RepeatedGames.claim_8_10_m
#print axioms OR.RepeatedGames.proposition_160_1
#print axioms OR.RepeatedGames.nrTrans
#print axioms OR.RepeatedGames.nrOut
#print axioms OR.RepeatedGames.nrMachine
#print axioms OR.RepeatedGames.nrProfile
#print axioms OR.RepeatedGames.nrState
#print axioms OR.RepeatedGames.nrStep
#print axioms OR.RepeatedGames.nrVal
#print axioms OR.RepeatedGames.play_nrProfile
#print axioms OR.RepeatedGames.nrState_append_singleton
#print axioms OR.RepeatedGames.nrState_fst
#print axioms OR.RepeatedGames.finVal_nrProfile
#print axioms OR.RepeatedGames.nrVal_succ
#print axioms OR.RepeatedGames.nrVal_true
#print axioms OR.RepeatedGames.nrVal_late
#print axioms OR.RepeatedGames.nrVal_early
#print axioms OR.RepeatedGames.nrProfile_isFinSPE
#print axioms OR.RepeatedGames.claim_8_10_l_of_le
#print axioms OR.RepeatedGames.claim_8_10_l
#print axioms OR.RepeatedGames.fp160U
#print axioms OR.RepeatedGames.fp160U_minimax_le
#print axioms OR.RepeatedGames.fp160U_isStageNash_dd
#print axioms OR.RepeatedGames.fp160U_isStageNash_ee
#print axioms OR.RepeatedGames.proposition_160_1_example
#print axioms OR.RepeatedGames.claim_8_10_l_fig158
