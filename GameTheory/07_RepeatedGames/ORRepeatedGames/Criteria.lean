/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup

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
