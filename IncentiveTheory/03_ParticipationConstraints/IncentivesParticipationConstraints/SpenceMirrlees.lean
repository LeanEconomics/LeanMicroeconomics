/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The Spence-Mirrlees condition

Laffont and Martimort, Section 3.2.3 (pp. 98-100) and the first part of Appendix 3.2 (p. 142): the
agent has a utility function `U(q, t, θ)` with `U_t > 0`.

* `AgentUtility`: `U` with its partial derivatives; `mrs`: the marginal rate of substitution
  `U_q/U_t`; `equation_3_18`: from the derivative condition (3.18) to monotonicity of `mrs` in `θ`.
* `claim_3_single_crossing`: (3.18) implies that indifference curves of two types cross at most
  once, in the form needed for incentive constraints. The proof follows an indifference curve, so
  it assumes that any change of output can be compensated by a transfer (`AgentUtility.reach`).
* `Crosses`, `claim_3_finite_local_global`: for finitely many ordered types the local incentive
  constraints imply monotone outputs and all global incentive constraints.
* `linearUtility`: the utility `t - θ q` of the book, with `∂(U_q/U_t)/∂θ = -1`.
-/

namespace Incentives.ParticipationConstraints

/-- **Section 3.2.3** (Laffont-Martimort, p. 98). A utility function `u q t θ` on a type set `Θ`,
with partial derivatives `uq` and `ut > 0` in output and transfer. `reach`: every change of output
can be compensated by a transfer. -/
structure AgentUtility (Θ : Set ℝ) (u uq ut : ℝ → ℝ → ℝ → ℝ) : Prop where
  diff : ∀ θ ∈ Θ, ∀ q t, HasStrictFDerivAt (fun p : ℝ × ℝ => u p.1 p.2 θ)
    (uq q t θ • ContinuousLinearMap.fst ℝ ℝ ℝ + ut q t θ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, t)
  ut_pos : ∀ θ ∈ Θ, ∀ q t, 0 < ut q t θ
  reach : ∀ θ ∈ Θ, ∀ q t q', ∃ t', u q' t' θ = u q t θ

/-- The marginal rate of substitution `U_q/U_t` between output and money. -/
noncomputable def mrs (uq ut : ℝ → ℝ → ℝ → ℝ) (q t θ : ℝ) : ℝ := uq q t θ / ut q t θ

/-- **(3.18)** (Laffont-Martimort, p. 98), the case `> 0`: if `∂(U_q/U_t)/∂θ > 0` at every point,
then the marginal rate of substitution is strictly increasing in the type. -/
theorem equation_3_18 {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {m m' : ℝ → ℝ}
    (hd : ∀ θ ∈ Θ, HasDerivAt m (m' θ) θ) (hp : ∀ θ ∈ Θ, 0 < m' θ) : StrictMonoOn m Θ :=
  strictMonoOn_of_deriv_pos hΘ (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
    fun θ hθ => by rw [(hd θ (interior_subset hθ)).deriv]; exact hp θ (interior_subset hθ)

/-- **(3.18)** (Laffont-Martimort, p. 98), the case `< 0`. -/
theorem equation_3_18_neg {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {m m' : ℝ → ℝ}
    (hd : ∀ θ ∈ Θ, HasDerivAt m (m' θ) θ) (hp : ∀ θ ∈ Θ, m' θ < 0) : StrictAntiOn m Θ :=
  strictAntiOn_of_deriv_neg hΘ (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
    fun θ hθ => by rw [(hd θ (interior_subset hθ)).deriv]; exact hp θ (interior_subset hθ)

namespace AgentUtility

variable {Θ : Set ℝ} {u uq ut : ℝ → ℝ → ℝ → ℝ}

/-- The derivative of the utility along a differentiable path `(q(s), t(s))`. -/
theorem path_deriv (h : AgentUtility Θ u uq ut) {θ : ℝ} (hθ : θ ∈ Θ) {q t : ℝ → ℝ} {q' t' s : ℝ}
    {A : Set ℝ} (hq : HasDerivWithinAt q q' A s) (ht : HasDerivWithinAt t t' A s) :
    HasDerivWithinAt (fun s => u (q s) (t s) θ)
      (uq (q s) (t s) θ * q' + ut (q s) (t s) θ * t') A s := by
  have h1 := (h.diff θ hθ (q s) (t s)).hasFDerivAt.comp_hasDerivWithinAt s (hq.prodMk ht)
  exact h1.congr_deriv (by simp)

/-- The utility is strictly increasing in the transfer. -/
theorem strictMono_t (h : AgentUtility Θ u uq ut) {θ : ℝ} (hθ : θ ∈ Θ) (q : ℝ) :
    StrictMono (fun t => u q t θ) := by
  refine strictMono_of_hasDerivAt_pos (f' := fun t => ut q t θ) (fun t => ?_)
    fun t => h.ut_pos θ hθ q t
  have := h.path_deriv hθ (q := fun _ => q) (t := fun s => s) (A := Set.univ)
    (hasDerivWithinAt_const t _ q) (hasDerivWithinAt_id t _)
  simpa [hasDerivWithinAt_univ] using this

/-- The indifference curve of type `θ` through `(q, t)`, as a function of output: it is
differentiable with slope `-U_q/U_t`. -/
theorem exists_indifference (h : AgentUtility Θ u uq ut) {θ : ℝ} (hθ : θ ∈ Θ) (q t : ℝ) :
    ∃ τ : ℝ → ℝ, τ q = t ∧ (∀ s, u s (τ s) θ = u q t θ) ∧
      ∀ s, HasDerivAt τ (-mrs uq ut s (τ s) θ) s := by
  choose τ hτ using h.reach θ hθ q t
  have inj := fun s => (h.strictMono_t hθ s).injective
  refine ⟨τ, inj q (hτ q), hτ, fun s => ?_⟩
  have hs := h.diff θ hθ s (τ s)
  have hpos := h.ut_pos θ hθ s (τ s)
  have hinv : ((uq s (τ s) θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ut s (τ s) θ • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne'), ?_⟩
    ext
    simp
  have e1 := hs.eventually_apply_implicitFunctionOfProdDomain hinv
  have e2 := (hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
  set ψ := hs.implicitFunctionOfProdDomain hinv
  have e3 : ψ =ᶠ[nhds s] τ := by
    filter_upwards [e1] with x hx
    refine inj x ?_
    simp only at hx ⊢
    rw [hx, hτ s, hτ x]
  obtain ⟨d, e4⟩ : ∃ d, HasDerivAt τ d s := ⟨_, e2.congr_of_eventuallyEq e3.symm⟩
  have e5 := h.path_deriv hθ (q := fun s => s) (t := τ) (A := Set.univ) (s := s)
    (hasDerivWithinAt_id s _) e4.hasDerivWithinAt
  have e6 : (fun s => u s (τ s) θ) = fun _ => u q t θ := funext hτ
  rw [hasDerivWithinAt_univ, e6] at e5
  have e7 := e5.unique (hasDerivAt_const s _)
  have : d = -mrs uq ut s (τ s) θ := by
    unfold mrs; field_simp; linarith
  rwa [← this]

/-- **The Spence-Mirrlees condition gives single crossing** (Laffont-Martimort, p. 98 and Figure
3.1). Let the marginal rate of substitution be strictly increasing in the type. If type `θ` weakly
prefers `(q', t')` to `(q, t)` with `q < q'`, then every higher type strictly prefers it. -/
theorem claim_3_single_crossing (h : AgentUtility Θ u uq ut)
    (hsm : ∀ q t, StrictMonoOn (mrs uq ut q t) Θ) {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (hlt : θ < θ') {q t q' t' : ℝ} (hq : q < q') (hp : u q t θ ≤ u q' t' θ) :
    u q t θ' < u q' t' θ' := by
  obtain ⟨τ, h0, h1, h2⟩ := h.exists_indifference hθ q t
  have hd : ∀ s, HasDerivAt (fun s => u s (τ s) θ')
      (ut s (τ s) θ' * (mrs uq ut s (τ s) θ' - mrs uq ut s (τ s) θ)) s := fun s => by
    have e := h.path_deriv hθ' (q := fun s => s) (t := τ) (A := Set.univ) (s := s)
      (hasDerivWithinAt_id s _) (h2 s).hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at e
    convert e using 1
    have := (h.ut_pos θ' hθ' s (τ s)).ne'
    unfold mrs; field_simp; ring
  have hm := strictMono_of_hasDerivAt_pos hd fun s =>
    mul_pos (h.ut_pos θ' hθ' s (τ s)) (sub_pos.2 (hsm s (τ s) hθ hθ' hlt))
  have a := hm hq
  simp only [h0] at a
  refine a.trans_le ((h.strictMono_t hθ' q').monotone ?_)
  refine (h.strictMono_t hθ q').le_iff_le.1 ?_
  simpa [h1 q'] using hp

/-- The mirror image of `claim_3_single_crossing`: if the marginal rate of substitution is strictly
decreasing in the type, then a preference for the larger output is inherited by lower types. -/
theorem claim_3_single_crossing_neg (h : AgentUtility Θ u uq ut)
    (hsm : ∀ q t, StrictAntiOn (mrs uq ut q t) Θ) {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (hlt : θ' < θ) {q t q' t' : ℝ} (hq : q < q') (hp : u q t θ ≤ u q' t' θ) :
    u q t θ' < u q' t' θ' := by
  have h' : AgentUtility {x | -x ∈ Θ} (fun q t x => u q t (-x)) (fun q t x => uq q t (-x))
      (fun q t x => ut q t (-x)) :=
    ⟨fun x hx => h.diff _ hx, fun x hx => h.ut_pos _ hx, fun x hx => h.reach _ hx⟩
  have := h'.claim_3_single_crossing (θ := -θ) (θ' := -θ') (t := t) (t' := t')
    (fun q t x hx y hy hxy => hsm q t hy hx (neg_lt_neg hxy)) (by simpa using hθ)
    (by simpa using hθ') (neg_lt_neg hlt) hq (by simpa using hp)
  simpa using this

end AgentUtility

/-- Ordered types `0, 1, ..., N` with utilities `v i q t`: a type's preference for a larger output
is inherited, strictly, by all types with a smaller index. This is the single crossing property for
finitely many types. -/
def Crosses (v : ℕ → ℝ → ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ N → ∀ q t q' t', q < q' → v j q t ≤ v j q' t' → v i q t < v i q' t'

/-- **Finitely many types: local incentive constraints suffice** (Laffont-Martimort, p. 98). Let the
types `0, ..., N` have the single crossing property and utilities strictly increasing in the
transfer. A direct mechanism `(q, t)` satisfies all incentive constraints iff it satisfies those
between adjacent types; and then outputs are nonincreasing in the index. -/
theorem claim_3_finite_local_global {v : ℕ → ℝ → ℝ → ℝ} {N : ℕ} (hc : Crosses v N)
    (hm : ∀ i ≤ N, ∀ q, StrictMono (v i q)) (q t : ℕ → ℝ) :
    ((∀ i ≤ N, ∀ j ≤ N, v i (q j) (t j) ≤ v i (q i) (t i)) ↔
      ∀ i < N, v i (q (i + 1)) (t (i + 1)) ≤ v i (q i) (t i) ∧
        v (i + 1) (q i) (t i) ≤ v (i + 1) (q (i + 1)) (t (i + 1))) ∧
    ((∀ i ≤ N, ∀ j ≤ N, v i (q j) (t j) ≤ v i (q i) (t i)) →
      ∀ i j, i ≤ j → j ≤ N → q j ≤ q i) := by
  have mono : (∀ i < N, v i (q (i + 1)) (t (i + 1)) ≤ v i (q i) (t i) ∧
      v (i + 1) (q i) (t i) ≤ v (i + 1) (q (i + 1)) (t (i + 1))) →
      ∀ i < N, q (i + 1) ≤ q i := by
    intro h i hi
    by_contra hlt
    exact absurd (h i hi).1 (not_le.2
      (hc i (i + 1) i.lt_succ_self hi _ _ _ _ (not_le.1 hlt) (h i hi).2))
  have adj : (∀ i ≤ N, ∀ j ≤ N, v i (q j) (t j) ≤ v i (q i) (t i)) →
      ∀ i < N, v i (q (i + 1)) (t (i + 1)) ≤ v i (q i) (t i) ∧
        v (i + 1) (q i) (t i) ≤ v (i + 1) (q (i + 1)) (t (i + 1)) :=
    fun h i hi => ⟨h i hi.le _ hi, h _ hi i hi.le⟩
  refine ⟨⟨adj, fun h => ?_⟩, fun h i j hij hj => ?_⟩
  · have up : ∀ i j, i ≤ j → j ≤ N → v i (q j) (t j) ≤ v i (q i) (t i) := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hij ih =>
        intro hj
        refine le_trans ?_ (ih (Nat.le_of_succ_le hj))
        rcases hij.lt_or_eq with hlt | rfl
        · rcases (mono h j hj).lt_or_eq with hq | hq
          · exact (hc i j hlt (Nat.le_of_succ_le hj) _ _ _ _ hq (h j hj).1).le
          · have h1 := (h j hj).1
            rw [hq] at h1 ⊢
            exact (hm i (hij.trans (Nat.le_of_succ_le hj)) _).monotone
              ((hm j (Nat.le_of_succ_le hj) _).le_iff_le.1 h1)
        · exact (h i hj).1
    have down : ∀ k i, i + k ≤ N → v (i + k) (q i) (t i) ≤ v (i + k) (q (i + k)) (t (i + k)) := by
      intro k
      induction k with
      | zero => exact fun _ _ => le_rfl
      | succ k ih =>
        intro i hi
        have h2 := ih (i + 1) (by omega)
        have e : i + 1 + k = i + (k + 1) := by omega
        rw [e] at h2
        refine le_trans ?_ h2
        have hi' : i < N := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact (h i hi').2
        · rcases (mono h i hi').lt_or_eq with hq | hq
          · by_contra hcon
            exact absurd (h i hi').2 (not_le.2
              (hc (i + 1) (i + (k + 1)) (by omega) hi _ _ _ _ hq (not_le.1 hcon).le))
          · have h1 := (h i hi').2
            rw [hq] at h1 ⊢
            exact (hm _ hi _).monotone ((hm (i + 1) hi' _).le_iff_le.1 h1)
    intro i hi j hj
    rcases le_total i j with hij | hij
    · exact up i j hij hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact down k j hi
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (mono (adj h) j hj).trans (ih (Nat.le_of_succ_le hj))

/-- **p. 99** (Laffont-Martimort). The utility `t - θ q` satisfies the standing assumptions, its
marginal rate of substitution is `-θ`, and `∂(U_q/U_t)/∂θ = -1`. -/
theorem linearUtility (Θ : Set ℝ) :
    AgentUtility Θ (fun q t θ => t - θ * q) (fun _ _ θ => -θ) (fun _ _ _ => 1) ∧
      (∀ q t θ, mrs (fun _ _ θ => -θ) (fun _ _ _ => 1) q t θ = -θ) ∧
      ∀ q t θ, HasDerivAt (mrs (fun _ _ θ => -θ) (fun _ _ _ => 1) q t) (-1) θ := by
  have e : ∀ q t : ℝ, mrs (fun _ _ θ => -θ) (fun _ _ _ => 1) q t = fun θ => -θ := by
    intro q t; funext θ; simp [mrs]
  refine ⟨⟨fun θ _ q t => ?_, fun _ _ _ _ => one_pos, fun θ _ q t q' =>
    ⟨t - θ * q + θ * q', by ring⟩⟩, fun q t θ => by rw [e], fun q t θ => ?_⟩
  · have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2 - θ * p.1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - θ • ContinuousLinearMap.fst ℝ ℝ ℝ) (q, t) :=
      hasStrictFDerivAt_snd.sub (hasStrictFDerivAt_fst.const_mul θ)
    convert h1 using 1
    ext <;> simp
  · rw [e]; exact hasDerivAt_neg θ

/-- The types `t - θ i q` with increasing marginal costs `θ 0 < ... < θ N` have the single crossing
property. -/
theorem linear_crosses {θ : ℕ → ℝ} {N : ℕ} (h : ∀ i j, i < j → j ≤ N → θ i < θ j) :
    Crosses (fun i q t => t - θ i * q) N := by
  intro i j hij hj q t q' t' hq hp
  have := mul_pos (sub_pos.2 (h i j hij hj)) (sub_pos.2 hq)
  simp only at hp ⊢
  nlinarith

end Incentives.ParticipationConstraints
