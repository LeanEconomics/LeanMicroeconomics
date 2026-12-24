/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.Monotonicity

/-!
# A first best that is not monotonic

Laffont and Martimort, Section 6.5 (pp. 246-248) with Figure 6.7 and footnote 7. The principal's
surplus is `S(q) = μ q - λ q²/2` and the cost of an agent of type `(θ1, θ2)` is `θ1 q + θ2 q²/2`.
Each parameter takes the values `L < H`.

* `BidimModel.output_iff`, `claim_6_balance_iff`: the first-best outputs, and the exact condition
  `μ - λ = L + H` under which the states `(L, H)` and `(H, L)` have the same output. It is the
  condition printed on p. 246; the common output is then 1.
* `claim_6_figure_6_7`: outputs, transfers and profits in the four states.
* `claim_6_tangency`, `footnote_6_7`: the indifference curves of the two middle types through the
  allocation `C*` are tangent, and that of `(L, H)` is above.
* `claim_6_not_monotonic`, `claim_6_no_nash`: so the first best is not monotonic, and no mechanism
  implements it uniquely in Nash equilibrium; `claim_6_persistence`: every equilibrium of state
  `(H, L)` that yields the first best is also one of state `(L, H)`.
* `claim_6_weak_reading`: with "for some `θ'`" in Definition 6.6 read literally the rule would be
  monotonic.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- The example of Section 6.5 (Laffont-Martimort, p. 246): `S(q) = μ q - lam q²/2`, two possible
values `L < H` of each cost parameter, and positive first-best outputs (`H < μ`). -/
structure BidimModel where
  /-- The intercept of the marginal surplus. -/
  μ : ℝ
  /-- The slope of the marginal surplus. -/
  lam : ℝ
  /-- The low value of a parameter. -/
  L : ℝ
  /-- The high value of a parameter. -/
  H : ℝ
  lam_pos : 0 < lam
  L_pos : 0 < L
  L_lt : L < H
  H_lt : H < μ

namespace BidimModel

variable (M : BidimModel)

/-- The value of a parameter: `L` for `true`, `H` for `false`. -/
def par (b : Bool) : ℝ := bif b then M.L else M.H

/-- The surplus `S(q) = μ q - lam q²/2`. -/
noncomputable def S (q : ℝ) : ℝ := M.μ * q - M.lam * q ^ 2 / 2

/-- The cost `θ1 q + θ2 q²/2` in state `θ = (θ1, θ2)`. -/
noncomputable def cost (q : ℝ) (θ : Bool × Bool) : ℝ := M.par θ.1 * q + M.par θ.2 * q ^ 2 / 2

/-- The utilities `V = S(q) - t` and `U = t - θ1 q - θ2 q²/2`. -/
noncomputable def env : Env (Bool × Bool) (ℝ × ℝ) := quasi (fun q _ => M.S q) M.cost

/-- The first-best output `(μ - θ1)/(lam + θ2)`. -/
noncomputable def qStar (θ : Bool × Bool) : ℝ := (M.μ - M.par θ.1) / (M.lam + M.par θ.2)

/-- The first-best rule: output `qStar θ`, paid at cost. -/
noncomputable def rule (θ : Bool × Bool) : ℝ × ℝ := (M.qStar θ, M.cost (M.qStar θ) θ)

/-- The condition of p. 246 under which the two middle states have the same first-best output. -/
def Balanced : Prop := M.μ - M.lam = M.L + M.H

variable {M}

theorem H_pos : 0 < M.H := M.L_pos.trans M.L_lt

theorem par_pos (b : Bool) : 0 < M.par b := by
  cases b
  · exact H_pos
  · exact M.L_pos

theorem par_lt (b : Bool) : M.par b < M.μ := by
  cases b
  · exact M.H_lt
  · exact M.L_lt.trans M.H_lt

theorem denom_pos (b : Bool) : 0 < M.lam + M.par b := add_pos M.lam_pos (par_pos b)

theorem qStar_pos (θ : Bool × Bool) : 0 < M.qStar θ :=
  div_pos (sub_pos.2 (par_lt _)) (denom_pos _)

/-- The loss of surplus at output `q` is `(lam + θ2)(q - q*(θ))²/2`. -/
theorem surplus_loss (θ : Bool × Bool) (q : ℝ) :
    (M.S (M.qStar θ) - M.cost (M.qStar θ) θ) - (M.S q - M.cost q θ) =
      (M.lam + M.par θ.2) * (q - M.qStar θ) ^ 2 / 2 := by
  have h : (M.lam + M.par θ.2) * M.qStar θ = M.μ - M.par θ.1 := by
    unfold qStar
    field_simp [(denom_pos (M := M) θ.2).ne']
  unfold S cost
  linear_combination (q - M.qStar θ) * h

/-- **p. 246** (Laffont-Martimort). The first-best output in state `θ` is `(μ - θ1)/(λ + θ2)`: it is
the only maximiser of the surplus, and the only solution of `S'(q) = θ1 + θ2 q`. -/
theorem output_iff {θ : Bool × Bool} {q : ℝ} :
    (OutputMax (fun q => M.S q - M.cost q θ) q ↔ q = M.qStar θ) ∧
      (M.μ - M.lam * q = M.par θ.1 + M.par θ.2 * q ↔ q = M.qStar θ) := by
  have hd := denom_pos (M := M) θ.2
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have h1 := h.2 (M.qStar θ) (qStar_pos θ).le
    have h2 := surplus_loss (M := M) θ q
    simp only at h1
    have h3 : (q - M.qStar θ) ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos hd (not_le.1 hc)
      linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (le_antisymm h3 (sq_nonneg _)))
  · rintro rfl
    refine ⟨(qStar_pos θ).le, fun x _ => ?_⟩
    have h2 := surplus_loss (M := M) θ x
    have := mul_nonneg hd.le (sq_nonneg (x - M.qStar θ))
    simp only
    linarith
  · unfold qStar
    rw [eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith

/-- **p. 246** (Laffont-Martimort). The outputs in the states `(L, H)` and `(H, L)` coincide exactly
when `μ - λ = L + H`. -/
theorem claim_6_balance_iff : M.qStar (true, false) = M.qStar (false, true) ↔ M.Balanced := by
  have h1 := denom_pos (M := M) true
  have h2 := denom_pos (M := M) false
  unfold qStar Balanced
  rw [div_eq_div_iff h2.ne' h1.ne']
  simp only [par, Bool.cond_true, Bool.cond_false]
  have h3 := sub_pos.2 M.L_lt
  constructor
  · intro h
    have : (M.H - M.L) * (M.μ - M.lam - (M.L + M.H)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · intro h
    linear_combination -(M.H - M.L) * h

theorem qStar_mid (h : M.Balanced) :
    M.qStar (true, false) = 1 ∧ M.qStar (false, true) = 1 := by
  have h1 := denom_pos (M := M) true
  have h2 := denom_pos (M := M) false
  unfold Balanced at h
  simp only [par, Bool.cond_true, Bool.cond_false] at h1 h2
  constructor
  · simp only [qStar, par, Bool.cond_true, Bool.cond_false]
    rw [div_eq_one_iff_eq h2.ne']; linarith
  · simp only [qStar, par, Bool.cond_true, Bool.cond_false]
    rw [div_eq_one_iff_eq h1.ne']; linarith

/-- **p. 246 and Figure 6.7** (Laffont-Martimort). Under `μ - λ = L + H` there are three first-best
outputs, `q̄* < 1 < q*`, with `q̄* = (λ + L)/(λ + H)` and `q* = (λ + H)/(λ + L)` its inverse; the
positivity assumed in the book is then automatic. The two middle states have different transfers,
`L + H/2 < H + L/2`, and the principal's profits fall in the order `(L, L)`, `(L, H)`, `(H, L)`,
`(H, H)`. -/
theorem claim_6_figure_6_7 (h : M.Balanced) :
    (M.qStar (true, true) = (M.lam + M.H) / (M.lam + M.L) ∧
      M.qStar (false, false) = (M.lam + M.L) / (M.lam + M.H)) ∧
    (M.qStar (false, false) < 1 ∧ M.qStar (true, false) = 1 ∧ M.qStar (false, true) = 1 ∧
      1 < M.qStar (true, true)) ∧
    ((M.rule (true, false)).2 = M.L + M.H / 2 ∧ (M.rule (false, true)).2 = M.H + M.L / 2 ∧
      (M.rule (true, false)).2 < (M.rule (false, true)).2) ∧
    M.env.V (false, false) (M.rule (false, false)) < M.env.V (false, true) (M.rule (false, true)) ∧
    M.env.V (false, true) (M.rule (false, true)) < M.env.V (true, false) (M.rule (true, false)) ∧
    M.env.V (true, false) (M.rule (true, false)) < M.env.V (true, true) (M.rule (true, true)) := by
  have h1 := denom_pos (M := M) true
  have h2 := denom_pos (M := M) false
  have hL := M.L_lt
  obtain ⟨m1, m2⟩ := qStar_mid h
  have l1 := (output_iff (M := M) (θ := (false, true))).1.2 rfl
  have l2 := (output_iff (M := M) (θ := (true, true))).1.2 rfl
  have p0 := qStar_pos (M := M) (false, false)
  have a1 := l1.2 _ p0.le
  have a2 := l2.2 1 zero_le_one
  have b := h
  unfold Balanced at b
  simp only [par, Bool.cond_true, Bool.cond_false] at h1 h2
  have e1 : M.qStar (true, true) = (M.lam + M.H) / (M.lam + M.L) := by
    simp only [qStar, par, Bool.cond_true]
    congr 1; linarith
  have e2 : M.qStar (false, false) = (M.lam + M.L) / (M.lam + M.H) := by
    simp only [qStar, par, Bool.cond_false]
    congr 1; linarith
  refine ⟨⟨e1, e2⟩, ⟨?_, m1, m2, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e2, div_lt_one h2]; linarith
  · rw [e1, one_lt_div h1]; linarith
  · simp only [rule, m1, cost, par, Bool.cond_true, Bool.cond_false]; ring
  · simp only [rule, m2, cost, par, Bool.cond_true, Bool.cond_false]; ring
  · simp only [rule, m1, m2, cost, par, Bool.cond_true, Bool.cond_false]; linarith
  · have := mul_pos (sub_pos.2 hL) (pow_pos p0 2)
    simp only [cost, par, Bool.cond_true, Bool.cond_false] at a1
    simp only [env, quasi, rule, cost, par, Bool.cond_true, Bool.cond_false]
    linarith
  · simp only [env, quasi, rule, m1, m2, cost, par, Bool.cond_true, Bool.cond_false]; linarith
  · rw [m2] at a1
    simp only [cost, par, Bool.cond_true] at a2
    simp only [env, quasi, rule, m1, cost, par, Bool.cond_true, Bool.cond_false]
    linarith

/-- The indifference curve of type `θ` through the allocation `x`, as a function of output. -/
noncomputable def curve (M : BidimModel) (θ : Bool × Bool) (x : ℝ × ℝ) (q : ℝ) : ℝ :=
  x.2 + M.cost q θ - M.cost x.1 θ

theorem curve_hasDerivAt (θ : Bool × Bool) (x : ℝ × ℝ) (q : ℝ) :
    HasDerivAt (M.curve θ x) (M.par θ.1 + M.par θ.2 * q) q := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
  have h2 := ((((hasDerivAt_id' q).const_mul (M.par θ.1)).fun_add
    ((h1.const_mul (M.par θ.2)).div_const 2)).const_add x.2).sub_const (M.cost x.1 θ)
  exact h2.congr_deriv (by ring)

theorem curve_diff (h : M.Balanced) (q : ℝ) :
    M.curve (true, false) (M.rule (false, true)) q -
        M.curve (false, true) (M.rule (false, true)) q =
      (M.H - M.L) * (q - 1) ^ 2 / 2 := by
  simp only [curve, rule, (qStar_mid h).2, cost, par, Bool.cond_true, Bool.cond_false]
  ring

/-- **p. 247** (Laffont-Martimort). The indifference curve of a `(θ_, θ̄)` agent through
`C* = a*(θ̄, θ_)` is above that of a `(θ̄, θ_)` agent, strictly except at `C*`, where they are
tangent. (The printed sentence says that the curve is tangent "to that of a `(θ_, θ̄)`", that is, to
itself; the other type is meant.) -/
theorem claim_6_tangency (h : M.Balanced) :
    let C := M.rule (false, true)
    M.curve (true, false) C 1 = C.2 ∧ M.curve (false, true) C 1 = C.2 ∧
      (∃ d, HasDerivAt (M.curve (true, false) C) d 1 ∧ HasDerivAt (M.curve (false, true) C) d 1) ∧
      ∀ q, q ≠ 1 → M.curve (false, true) C q < M.curve (true, false) C q := by
  intro C
  have h0 : C.1 = 1 := (qStar_mid h).2
  refine ⟨by simp [curve, h0], by simp [curve, h0], ⟨M.L + M.H, ?_, ?_⟩, fun q hq => ?_⟩
  · refine (curve_hasDerivAt (true, false) C 1).congr_deriv ?_
    simp only [par, Bool.cond_true, Bool.cond_false]; ring
  · refine (curve_hasDerivAt (false, true) C 1).congr_deriv ?_
    simp only [par, Bool.cond_true, Bool.cond_false]; ring
  · have h1 := curve_diff h q
    have h2 := mul_pos (sub_pos.2 M.L_lt) (pow_pos (abs_pos.2 (sub_ne_zero.2 hq)) 2)
    rw [sq_abs] at h2
    simp only [C]
    linarith

/-- **Footnote 7** (Laffont-Martimort, p. 247). The second derivative of an indifference curve of
type `(θ1, θ2)` is `θ2`; so that of the `(θ_, θ̄)` curve, `H`, exceeds that of the `(θ̄, θ_)` curve,
`L`. -/
theorem footnote_6_7 (θ : Bool × Bool) (x : ℝ × ℝ) (q : ℝ) :
    HasDerivAt (M.curve θ x) (M.par θ.1 + M.par θ.2 * q) q ∧
      HasDerivAt (fun q => M.par θ.1 + M.par θ.2 * q) (M.par θ.2) q ∧
      M.par true < M.par false := by
  refine ⟨curve_hasDerivAt θ x q, ?_, M.L_lt⟩
  simpa using ((hasDerivAt_id q).const_mul (M.par θ.2)).const_add (M.par θ.1)

/-- If the type `(H, L)` weakly prefers `C* = a*(H, L)` to `x`, so does the type `(L, H)`. -/
theorem claim_6_no_reversal (h : M.Balanced) {x : ℝ × ℝ}
    (hx : M.env.U (false, true) x ≤ M.env.U (false, true) (M.rule (false, true))) :
    M.env.U (true, false) x ≤ M.env.U (true, false) (M.rule (false, true)) := by
  have h1 := curve_diff h x.1
  have h2 := mul_nonneg (sub_pos.2 M.L_lt).le (sq_nonneg (x.1 - 1))
  simp only [env, quasi, curve] at hx h1 ⊢
  linarith

theorem rule_mid_ne (h : M.Balanced) : M.rule (false, true) ≠ M.rule (true, false) :=
  fun e => (claim_6_figure_6_7 h).2.2.1.2.2.ne' (congrArg Prod.snd e)

/-- **p. 247** (Laffont-Martimort). Condition (A) of Definition 6.6 fails for `θ = (H, L)` and
`θ' = (L, H)`, whatever the allocation, and so does (P). The first-best rule is not monotonic, even
if all pairs of real numbers, also with negative outputs, are feasible. -/
theorem claim_6_not_monotonic (h : M.Balanced) (F : Set (ℝ × ℝ)) :
    (∀ x, ¬ CondA M.env M.rule (false, true) (true, false) x) ∧
      (∀ θ θ' x, ¬ CondP M.env M.rule θ θ' x) ∧ ¬ Monotonic F M.env M.rule := by
  have hA : ∀ x, ¬ CondA M.env M.rule (false, true) (true, false) x := fun x ⟨h1, h2⟩ =>
    absurd (claim_6_no_reversal h h1) (not_le.2 h2)
  have hP : ∀ θ θ' x, ¬ CondP M.env M.rule θ θ' x := fun θ θ' x => claim_6_no_condP rfl x
  refine ⟨hA, hP, fun hm => ?_⟩
  obtain ⟨x, -, hx | hx⟩ := hm _ _ (rule_mid_ne h)
  · exact hP _ _ _ hx
  · exact hA _ hx

/-- **pp. 247-248** (Laffont-Martimort). In any mechanism, a pair of messages that is an equilibrium
in state `(H, L)` with allocation `a*(H, L)` remains an equilibrium in state `(L, H)`. -/
theorem claim_6_persistence (h : M.Balanced) {Ma Mp : Type*}
    {g : TwoPartyMechanism Ma Mp (ℝ × ℝ)} {ma : Ma} {mp : Mp}
    (hN : IsNash M.env g (false, true) ma mp) (hg : g ma mp = M.rule (false, true)) :
    IsNash M.env g (true, false) ma mp := by
  obtain ⟨h1, h2⟩ := hN
  refine ⟨h1, fun ma' => ?_⟩
  have := h2 ma'
  rw [hg] at this ⊢
  exact claim_6_no_reversal h this

/-- **p. 247** (Laffont-Martimort). No mechanism implements the first best of this example fully,
hence none uniquely, in Nash equilibrium. -/
theorem claim_6_no_nash (h : M.Balanced) {Ma Mp : Type*} (g : TwoPartyMechanism Ma Mp (ℝ × ℝ)) :
    ¬ FullyImplements M.env g M.rule ∧ ¬ UniquelyImplements M.env g M.rule := by
  have : ¬ FullyImplements M.env g M.rule := fun hf => by
    obtain ⟨⟨ma, mp, h1⟩, h2⟩ := hf (false, true)
    have h3 := h2 ma mp h1
    have h4 := (hf (true, false)).2 ma mp (claim_6_persistence h h1 h3)
    exact rule_mid_ne h (h3.symm.trans h4)
  exact ⟨this, fun hu => this hu.fully⟩

/-- The difference of the costs of the extreme types increases with output. -/
theorem cost_lt (θ : Bool × Bool) (hθ : θ ≠ (false, false)) {q : ℝ} (hq : 0 < q) :
    M.cost q θ < M.cost q (false, false) := by
  have h1 := mul_pos (sub_pos.2 M.L_lt) hq
  have h2 := mul_pos (sub_pos.2 M.L_lt) (pow_pos hq 2)
  obtain ⟨a, b⟩ := θ
  cases a <;> cases b
  · exact absurd rfl hθ
  all_goals simp only [cost, par, Bool.cond_true, Bool.cond_false]; linarith

/-- **Definition 6.6** (Laffont-Martimort, p. 244), the reading to be avoided. If the condition is
asked only for *some* `θ'` with `a(θ') ≠ a(θ)`, then the first-best rule of Section 6.5 is
monotonic, in contradiction with p. 247. So the definition must be read for all pairs of states. -/
theorem claim_6_weak_reading (h : M.Balanced) :
    WeaklyMonotonic nonnegOutput M.env M.rule ∧ ¬ Monotonic nonnegOutput M.env M.rule := by
  refine ⟨fun θ _ => ?_, (claim_6_not_monotonic h _).2.2⟩
  obtain ⟨-, ⟨q1, q2, q3, q4⟩, -⟩ := claim_6_figure_6_7 h
  have h0 : ∀ θ, M.env.U θ (M.rule θ) = 0 := fun θ => sub_self _
  by_cases hθ : θ = (false, false)
  · subst hθ
    refine ⟨(true, true), fun e => ?_, (2, M.cost 2 (false, false)), ?_, Or.inr ⟨?_, ?_⟩⟩
    · have := congrArg Prod.fst e
      simp only [rule] at this
      linarith
    · change (0 : ℝ) ≤ 2; norm_num
    · rw [h0]; exact (sub_self _).le
    · have p0 := qStar_pos (M := M) (false, false)
      simp only [env, quasi, rule, cost, par, Bool.cond_true, Bool.cond_false]
      set q := M.qStar (false, false)
      have : 0 < (M.H - M.L) * ((2 - q) * (1 + (2 + q) / 2)) :=
        mul_pos (sub_pos.2 M.L_lt) (mul_pos (by linarith) (by linarith))
      linarith
  · refine ⟨(false, false), fun e => ?_, (0, 0), ?_, Or.inr ⟨?_, ?_⟩⟩
    · have := congrArg Prod.fst e
      simp only [rule] at this
      obtain ⟨a, b⟩ := θ
      cases a <;> cases b
      · exact hθ rfl
      all_goals linarith
    · exact le_refl (0 : ℝ)
    · rw [h0]; simp [env, quasi, cost]
    · have := cost_lt (M := M) θ hθ (qStar_pos (M := M) θ)
      simp only [env, quasi, rule]
      simp only [cost] at this ⊢
      linarith

end BidimModel

/-- An instance of the example: `L = 1`, `H = 2`, `λ = 1`, `μ = 4`. -/
def bidimExample : BidimModel where
  μ := 4
  lam := 1
  L := 1
  H := 2
  lam_pos := one_pos
  L_pos := one_pos
  L_lt := one_lt_two
  H_lt := by norm_num

theorem bidimExample_balanced : bidimExample.Balanced := by
  simp only [BidimModel.Balanced, bidimExample]; norm_num

end Incentives.NonVerifiability
