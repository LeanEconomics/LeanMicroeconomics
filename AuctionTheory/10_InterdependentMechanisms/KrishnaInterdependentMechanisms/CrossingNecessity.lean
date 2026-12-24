/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.GeneralizedVCG
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Is the single crossing condition necessary?

Krishna, *Auction Theory*, pp. 147-148. The section argues that an efficient mechanism with an ex
post equilibrium exists only if the single crossing condition holds.

* `equation_10_1`: the argument itself, for every mechanism and every ex post equilibrium. If buyer
  `i` is pivotal, his value where he should win is at least his value where he should lose.
  `claim_10_monotone`: an increase of his signal cannot make him lose.
* `claim_10_weak_crossing`: what follows for derivatives. At a tie of exactly two buyers, `i` and
  `j`, inside the range of `x_j`, `∂v_j/∂x_j ≥ ∂v_i/∂x_j`.
* The printed conclusion, a strict inequality at every tie at the top, does not follow.
  `claim_10_necessary_printed_false`: the derivatives can be equal at a tie.
  `claim_10_vacuous_printed_false`: a buyer who never has the only highest value can violate even
  the weak inequality at the boundary, and `claim_10_three_way_printed_false`: also in the interior,
  at a tie of three buyers.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Pivotal buyers** (Krishna, p. 147): given the signals of the others, `i` has the only highest
value with the signal `y`, and somebody else has a higher value with the signal `z`. -/
def IsPivotal {X : ι → Type*} (v : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) (y z : X i) : Prop :=
  (∀ k, k ≠ i → v k (Function.update x i y) < v i (Function.update x i y)) ∧
    ∃ k, v i (Function.update x i z) < v k (Function.update x i z)

/-- **(10.1)** (Krishna, p. 147). Let `β` be an efficient ex post equilibrium of any mechanism, and
let `i` be pivotal at `x_{-i}` with the signals `y` and `z`. Then
`v_i(y, x_{-i}) ≥ M_i(y, x_{-i}) - M_i(z, x_{-i}) ≥ v_i(z, x_{-i})`, where `M` are the equilibrium
payments. -/
theorem equation_10_1 {X B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ}
    {β : ∀ i, X i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i : ι} {x : ∀ j, X j} {y z : X i}
    (hp : IsPivotal v i x y z) :
    v i (Function.update x i z) ≤ Γ.pay (playAt β (Function.update x i y)) i -
        Γ.pay (playAt β (Function.update x i z)) i ∧
      Γ.pay (playAt β (Function.update x i y)) i - Γ.pay (playAt β (Function.update x i z)) i ≤
        v i (Function.update x i y) := by
  have hy : Γ.alloc (playAt β (Function.update x i y)) i = 1 := he.eq_one hp.1
  have hz : Γ.alloc (playAt β (Function.update x i z)) i = 0 := he.eq_zero hp.2.choose_spec
  have h1 := h (Function.update x i y) i (β i z)
  have h2 := h (Function.update x i z) i (β i y)
  rw [← playAt_update_signal, Function.update_idem] at h1 h2
  simp only [outcomePayoff, hy, hz] at h1 h2
  constructor <;> linarith

/-- **Efficient ex post equilibria are monotone** (Krishna, p. 147): if `i` is pivotal with the
signals `y` and `z`, then `y > z`. An increase in his signal cannot make him lose. -/
theorem claim_10_monotone {B : ι → Type*} {V : Valuations ι} {Γ : Mechanism B}
    {β : ∀ i, SignalOf V i → B i} (h : IsExPostEq Γ (valueOf V) β)
    (he : EfficientRule (valueOf V) fun x => Γ.alloc (playAt β x)) {i : ι}
    {x : ∀ j, SignalOf V j} {y z : SignalOf V i} (hp : IsPivotal (valueOf V) i x y z) : z < y := by
  have h1 := equation_10_1 h he hp
  have hle := (valueOf_strictMono V x i).le_iff_le.1 (h1.1.trans h1.2)
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨k, hk⟩ := hp.2
  rw [heq] at hk
  by_cases hki : k = i
  · rw [hki] at hk; exact lt_irrefl _ hk
  · exact absurd (hp.1 k hki) (not_lt.2 hk.le)

/-- **What efficiency implies for the derivatives** (Krishna, pp. 147-148). Suppose some mechanism
has an efficient ex post equilibrium. If the values of `i` and `j` are equal at `x` and higher than
all others, and `x_j` is neither `0` nor `ω_j`, then `∂v_i/∂x_j ≤ ∂v_j/∂x_j` at `x`. The book states
a strict inequality at all ties for the highest value; see the counterexamples below. -/
theorem claim_10_weak_crossing {B : ι → Type*} {V : Valuations ι} {Γ : Mechanism B}
    {β : ∀ i, SignalOf V i → B i} (h : IsExPostEq Γ (valueOf V) β)
    (he : EfficientRule (valueOf V) fun x => Γ.alloc (playAt β x)) {i j : ι}
    {x : ι → ℝ} (hx : x ∈ V.box) (h0 : 0 < x j) (h1 : x j < V.ω j) (htie : V.v i x = V.v j x)
    (hothers : ∀ k, k ≠ i → k ≠ j → V.v k x < V.v j x) : V.dv i j x ≤ V.dv j j x := by
  by_contra hlt
  rw [not_le] at hlt
  have hI : Set.Icc 0 (V.ω j) ∈ nhds (x j) := Icc_mem_nhds h0 h1
  set g : ℝ → ℝ := fun t => V.v j (Function.update x j t) - V.v i (Function.update x j t) with hg
  have hder : HasDerivAt g (V.dv j j x - V.dv i j x) (x j) :=
    ((V.equation_9_2 j j hx).sub (V.equation_9_2 i j hx)).hasDerivAt hI
  have hg0 : g (x j) = 0 := by simp [hg, htie]
  -- the difference `v_j - v_i` is decreasing at `x_j`
  have hslope : ∀ᶠ t in nhdsWithin (x j) {x j}ᶜ, slope g (x j) t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hder).eventually_lt_const (sub_neg.2 hlt)
  have hcont : ∀ k, ContinuousAt (fun t => V.v k (Function.update x j t)) (x j) := fun k =>
    ((V.equation_9_2 k j hx).hasDerivAt hI).continuousAt
  have hoth : ∀ᶠ t in nhds (x j), ∀ k, k ≠ i → k ≠ j →
      V.v k (Function.update x j t) < V.v j (Function.update x j t) := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k ≠ i ∧ k ≠ j
    · have := (hcont k).eventually_lt (hcont j) (by simpa using hothers k hk.1 hk.2)
      exact this.mono fun t ht _ _ => ht
    · exact Filter.Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hk
  have hleft := (hslope.filter_mono (nhdsWithin_mono (x j) (show Set.Iio (x j) ⊆ {x j}ᶜ from
    fun t ht => ne_of_lt ht))).and
    (nhdsWithin_le_nhds (s := Set.Iio (x j)) (hoth.and hI))
  have hright := (hslope.filter_mono (nhdsWithin_mono (x j) (show Set.Ioi (x j) ⊆ {x j}ᶜ from
    fun t ht => ne_of_gt ht))).and
    (nhdsWithin_le_nhds (s := Set.Ioi (x j)) hI)
  obtain ⟨a, ⟨ha, ha1, ha2⟩, haj⟩ := (hleft.and (self_mem_nhdsWithin (s := Set.Iio (x j)))).exists
  obtain ⟨b, ⟨hb, hb1⟩, hbj⟩ := (hright.and (self_mem_nhdsWithin (s := Set.Ioi (x j)))).exists
  have haj : a < x j := haj
  have hbj : x j < b := hbj
  rw [slope_def_field, hg0, sub_zero] at ha hb
  have hga : 0 < g a := by
    rcases div_neg_iff.1 ha with h | h
    · exact h.1
    · linarith
  have hgb : g b < 0 := by
    rcases div_neg_iff.1 hb with h | h
    · linarith
    · exact h.1
  let X : ∀ k, SignalOf V k := fun k => ⟨x k, hx.1 k, hx.2 k⟩
  have hp : IsPivotal (valueOf V) j X ⟨a, ha2⟩ ⟨b, hb1⟩ := by
    refine ⟨fun k hk => ?_, i, ?_⟩
    · rw [valueOf_update, valueOf_update]
      by_cases hki : k = i
      · rw [hki]; exact sub_pos.1 hga
      · exact ha1 k hki hk
    · rw [valueOf_update, valueOf_update]
      exact sub_neg.1 hgb
  exact absurd (claim_10_monotone h he hp) (not_lt.2 (haj.trans hbj).le)

/-! ### Counterexamples to the printed conclusion -/

/-- Two buyers with `v_1 = 3 x_1` and `v_2 = 3 x_1 - (x_1 - 1)^3 - 1 + x_2`, and signals in `[0, 2]`
and `[0, 1]`. The difference `v_1 - v_2 = (x_1 - 1)^3 + 1 - x_2` is increasing in `x_1`, but its
derivative is zero at `x_1 = 1`. -/
noncomputable def tangentValues : Valuations (Fin 2) where
  ω := ![2, 1]
  ω_pos i := by fin_cases i <;> simp
  v i x := if i = 0 then 3 * x 0 else 3 * x 0 - (x 0 - 1) ^ 3 - 1 + x 1
  dv i j x := if i = 0 then (if j = 0 then 3 else 0) else
    if j = 0 then 3 - 3 * (x 0 - 1) ^ 2 else 1
  hasFDeriv i x _ := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases i
    · refine (h0.const_mul 3).congr_fderiv ?_
      ext v
      simp
    · refine ((((h0.const_mul 3).sub ((h0.sub_const 1).pow 3)).sub_const 1).add h1).congr_fderiv ?_
      ext v
      simp
      ring
  dv_cont i j := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] <;> fun_prop
  v_zero i := by fin_cases i <;> simp; norm_num
  dv_nonneg i j x hx := by
    have h0 := hx.1 0
    have h1 := hx.2 0
    simp only [Pi.zero_apply, Matrix.cons_val_zero] at h0 h1
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] <;> nlinarith
  dv_own_pos i x _ := by fin_cases i <;> simp

/-- **The single crossing condition is not necessary: tangencies** (Krishna, pp. 147-148). For the
values `tangentValues`, truth-telling is an efficient ex post equilibrium of the generalized VCG
mechanism, but at `x = (1, 1)` both values are `3` and `∂v_1/∂x_1 = ∂v_2/∂x_1 = 3`. -/
theorem claim_10_necessary_printed_false :
    ¬ tangentValues.SingleCrossing ∧
      IsExPostEq (generalizedVCG tangentValues) (valueOf tangentValues)
        (truthful (SignalOf tangentValues)) ∧
      EfficientRule (valueOf tangentValues) (generalizedVCG tangentValues).alloc := by
  have v0 : ∀ x : Fin 2 → ℝ, tangentValues.v 0 x = 3 * x 0 := fun _ => rfl
  have v1 : ∀ x : Fin 2 → ℝ, tangentValues.v 1 x = 3 * x 0 - (x 0 - 1) ^ 3 - 1 + x 1 :=
    fun _ => rfl
  refine ⟨fun h => ?_, proposition_10_1_crossesOnce ?_⟩
  · have hx : (![1, 1] : Fin 2 → ℝ) ∈ tangentValues.box := by
      constructor <;> intro i <;> fin_cases i <;> simp [tangentValues]
    have := h 1 0 (by decide) _ hx (fun k => ?_) fun k => ?_
    · simp [tangentValues] at this
    all_goals fin_cases k <;> simp [tangentValues]
  · intro x _ j hj t ht _ i hij
    have h0 := hj 0
    have h1 := hj 1
    fin_cases j <;> fin_cases i <;>
      simp only [Fin.mk_one, Fin.zero_eta, ne_eq, not_true_eq_false] at hij ht ⊢
    · rw [v0, v1]
      simp only [Fin.zero_eta, v0, v1] at h1
      have : (x 0 - 1) ^ 3 < (t - 1) ^ 3 := Odd.strictMono_pow (by decide) (by linarith)
      simp
      linarith
    · rw [v0, v1]
      simp only [Fin.mk_one, v0, v1] at h0
      simp
      linarith

/-- Two buyers with `v_1 = x_1` and `v_2 = 2 x_1 + x_2`, and signals in `[0, 1]`. -/
def alwaysSecond : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then 2 else 1)
    (fun _ => 1) (fun _ => one_pos) (fun i j => by split_ifs <;> norm_num)
    fun i => by fin_cases i <;> simp

/-- **The condition does not hold vacuously for a buyer who never wins** (Krishna, p. 147). With
`v_1 = x_1` and `v_2 = 2 x_1 + x_2` it is always efficient to give the object to buyer 2, and doing
so for free is a mechanism in which truth-telling is an efficient ex post equilibrium. But at
`x = 0` both values are equal and maximal, and `∂v_1/∂x_1 = 1 < 2 = ∂v_2/∂x_1`, so that even the
weak form of the single crossing condition fails. -/
theorem claim_10_vacuous_printed_false :
    (∃ x ∈ alwaysSecond.box, IsMaximal alwaysSecond.v x 0 ∧ IsMaximal alwaysSecond.v x 1 ∧
      alwaysSecond.dv 0 0 x < alwaysSecond.dv 1 0 x) ∧
    ∃ K : Mechanism (SignalOf alwaysSecond),
      IsExPostEq K (valueOf alwaysSecond) (truthful (SignalOf alwaysSecond)) ∧
        EfficientRule (valueOf alwaysSecond) K.alloc := by
  have hv : ∀ x : Fin 2 → ℝ, alwaysSecond.v 0 x = x 0 ∧ alwaysSecond.v 1 x = 2 * x 0 + x 1 := by
    intro x
    constructor
    · simp [alwaysSecond, Valuations.linear]
    · simp [alwaysSecond, Valuations.linear, Fin.sum_univ_two]
  refine ⟨⟨0, alwaysSecond.zero_mem, fun k => ?_, fun k => ?_, ?_⟩,
    ⟨fun _ i => if i = 1 then 1 else 0, fun _ _ => 0⟩, fun x i b => le_rfl, fun x => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [alwaysSecond.v_zero, alwaysSecond.v_zero]
  · rw [alwaysSecond.v_zero, alwaysSecond.v_zero]
  · change (1 : ℝ) < 2; norm_num
  · intro i; simp only; split_ifs <;> norm_num
  · simp
  · intro i hi k
    have : i = 1 := by by_contra h; simp [h] at hi
    rw [this]
    have h0 := (x 0).2.1
    have h1 := (x 1).2.1
    rw [valueOf, valueOf, (hv _).2]
    fin_cases k
    · refine (hv _).1.trans_le ?_
      linarith
    · exact (hv _).2.le

/-- Three buyers with `v_1 = x_1 + 2 x_3`, `v_2 = x_2 + x_3` and `v_3 = (v_1 + v_2) / 2`, and
signals in `[0, 2]`. -/
noncomputable def averagedThird : Valuations (Fin 3) :=
  Valuations.linear ![![1, 0, 2], ![0, 1, 1], ![1 / 2, 1 / 2, 3 / 2]] (fun _ => 2)
    (fun _ => two_pos) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff])
    fun i => by fin_cases i <;> simp

/-- **Violations in the interior with three buyers** (Krishna, pp. 147-148). With
`v_1 = x_1 + 2 x_3`, `v_2 = x_2 + x_3` and `v_3 = (v_1 + v_2) / 2`, some mechanism has truth-telling
as an efficient ex post equilibrium. At `x = (1/2, 1, 1/2)`, where no signal is extreme, all three
values are equal, but `∂v_3/∂x_3 = 3/2 < 2 = ∂v_1/∂x_3`. -/
theorem claim_10_three_way_printed_false :
    (∃ x ∈ averagedThird.box, (∀ j, 0 < x j ∧ x j < averagedThird.ω j) ∧
      (∀ j, IsMaximal averagedThird.v x j) ∧ averagedThird.dv 2 2 x < averagedThird.dv 0 2 x) ∧
    ∃ K : Mechanism (SignalOf averagedThird),
      IsExPostEq K (valueOf averagedThird) (truthful (SignalOf averagedThird)) ∧
        EfficientRule (valueOf averagedThird) K.alloc := by
  classical
  have hv : ∀ x : Fin 3 → ℝ, averagedThird.v 0 x = x 0 + 2 * x 2 ∧
      averagedThird.v 1 x = x 1 + x 2 ∧
      averagedThird.v 2 x = (x 0 + x 1 + 3 * x 2) / 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> simp [averagedThird, Valuations.linear, Fin.sum_univ_three]
    ring
  refine ⟨⟨![1 / 2, 1, 1 / 2], ⟨fun i => ?_, fun i => ?_⟩, fun j => ?_, fun j k => ?_, ?_⟩,
    ⟨fun x i => if (x 1 : ℝ) ≤ x 0 + x 2 then (if i = 0 then 1 else 0) else if i = 1 then 1 else 0,
      fun x i => if (x 1 : ℝ) ≤ x 0 + x 2 then
        (if i = 0 then max 0 ((x 1 : ℝ) - x 2) + 2 * x 2 else 0) else
        if i = 1 then (x 0 : ℝ) + 2 * x 2 else 0⟩, fun x i b => ?_,
    fun x => ⟨⟨fun i => ?_, ?_⟩, ?_⟩⟩
  · fin_cases i <;> simp
  · change _ ≤ (2 : ℝ); fin_cases i <;> norm_num
  · change _ ∧ _ < (2 : ℝ); fin_cases j <;> norm_num
  · have e0 := (hv ![1 / 2, 1, 1 / 2]).1
    have e1 := (hv ![1 / 2, 1, 1 / 2]).2.1
    have e2 := (hv ![1 / 2, 1, 1 / 2]).2.2
    simp at e0 e1 e2
    fin_cases j <;> fin_cases k <;> simp [e0, e1, e2] <;> norm_num
  · change (3 / 2 : ℝ) < 2; norm_num
  · have h0 := (b).2.1
    have e0 : valueOf averagedThird 0 x = x 0 + 2 * x 2 := (hv _).1
    have e1 : valueOf averagedThird 1 x = x 1 + x 2 := (hv _).2.1
    have h0 := (x 0).2.1
    have h1 := (x 1).2.1
    rw [playAt_truthful]
    fin_cases i
    · simp only [Fin.zero_eta, outcomePayoff, e0, Function.update_self, ne_eq,
        one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, ↓reduceIte,
        (by decide : (2 : Fin 3) ≠ 0)]
      rcases max_cases (0 : ℝ) ((x 1 : ℝ) - x 2) with hm | hm <;> split_ifs <;> linarith
    · simp only [Fin.mk_one, outcomePayoff, e1, Function.update_self, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, Function.update_of_ne, ↓reduceIte,
        (by decide : (2 : Fin 3) ≠ 1)]
      split_ifs <;> linarith
    · simp [outcomePayoff]
  · simp only; split_ifs <;> norm_num
  · simp only; split_ifs <;> simp
  · intro i hi k
    have e0 : valueOf averagedThird 0 x = x 0 + 2 * x 2 := (hv _).1
    have e1 : valueOf averagedThird 1 x = x 1 + x 2 := (hv _).2.1
    have e2 : valueOf averagedThird 2 x = (x 0 + x 1 + 3 * x 2) / 2 := (hv _).2.2
    simp only at hi
    split_ifs at hi with hc h0 h1
    · rw [h0]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] <;> linarith
    · exact absurd hi (lt_irrefl _)
    · rw [h1]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] <;> linarith
    · exact absurd hi (lt_irrefl _)

end Krishna.InterdependentMechanisms
