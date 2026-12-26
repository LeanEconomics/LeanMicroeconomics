/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.Identifiability

/-!
# Budget balance with correlated types: the theorem of Kosenok and Severinov

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.5, Proposition 6.6
(p. 127), which the book states without a proof.

* `proposition_6_6`: under the Crémer-McLean condition and identifiability every ex ante budget
  balanced direct mechanism has an equivalent one (with the same interim expected payments of
  truthful agents) which is Bayesian incentive-compatible and ex post budget balanced.
* `proposition_6_6_individual_rationality`: individual rationality is preserved.
* `proposition_6_6_iff`: with at least two agents and a prior of full support the two conditions are
  also necessary.

The proof is our own. The payments to be added are the solution of a finite system of linear
equations and inequalities, and `affine_alternative` gives multipliers if there is none. The
multipliers of the budget equations, after a multiple of the prior has been added, are proportional
to a distribution of full support that is reproducible from the prior. So identifiability says that
they are proportional to the prior; then the Crémer-McLean condition makes all multipliers of the
incentive constraints vanish, and ex ante budget balance contradicts the choice of the multipliers.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne glue_eta sum_glue)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ} {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
  {t : ι → ((i : ι) → Θ i) → ℝ}

omit [Fintype ι] [∀ i, Fintype (Θ i)] in
/-- `glue i r o` determines `r` and `o`. -/
theorem glue_eq_iff (i : ι) (r r' : Θ i) (o o' : Others Θ i) :
    glue i r o = glue i r' o' ↔ r = r' ∧ o = o' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← glue_self i r o, h, glue_self]
    · rw [← others_glue i r o, h, others_glue]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The multipliers vanish.** If `ν(glue i r o) = ∑ x, m i x r P(glue i x o)` with `m ≥ 0` for a
positive function `ν`, then identifiability implies `ν = S P` for a constant `S`, and the
Crémer-McLean condition implies `m i x r = 0` for `x ≠ r`. -/
theorem multipliers_vanish (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P) (hI : Identifiable P)
    {ν : ((i : ι) → Θ i) → ℝ} (hν : ∀ θ, 0 < ν θ) {m : (i : ι) → Θ i → Θ i → ℝ}
    (hm : ∀ i x r, 0 ≤ m i x r)
    (h : ∀ i r o, ν (glue i r o) = ∑ x, m i x r * P.p (glue i x o)) :
    (∃ S, ∀ θ, ν θ = S * P.p θ) ∧ ∀ i x r, x ≠ r → m i x r = 0 := by
  have hpos := marginal_pos hP
  have hne : Nonempty ((i : ι) → Θ i) := by
    by_contra h1
    have := not_nonempty_iff.1 h1
    simpa using P.total
  have hS : 0 < ∑ θ, ν θ := Finset.sum_pos (fun θ _ => hν θ) Finset.univ_nonempty
  let Q : SignalLaw Θ :=
    { p := fun θ => ν θ / ∑ θ, ν θ
      nonneg := fun θ => (div_pos (hν θ) hS).le
      total := by rw [← Finset.sum_div, div_self hS.ne'] }
  have hQ : ∀ θ, 0 < Q.p θ := fun θ => div_pos (hν θ) hS
  have hR : Reproducible P Q := by
    rw [reproducible_iff_joint hpos (marginal_pos hQ)]
    refine fun i r => ⟨fun x => m i x r / ∑ θ, ν θ, fun x => div_nonneg (hm i x r) hS.le,
      fun o => ?_⟩
    change ν (glue i r o) / _ = _
    rw [h, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 : ∀ θ, ν θ = (∑ θ, ν θ) * P.p θ := fun θ => by
    have := congrFun (identifiable_iff.1 hI Q hQ hR) θ
    change ν θ / _ = _ at this
    rw [← this, mul_div_cancel₀ _ hS.ne']
  refine ⟨⟨_, h1⟩, fun i x r hxr => ?_⟩
  obtain ⟨z, hz0, hz⟩ := exists_beliefScheme hc i r
  have h2 : ∀ y, ∑ o, P.p (glue i y o) * z o = P.marginal i y * interimMean P i y z := fun y =>
    (marginal_mul_interimMean i y z).symm
  have h3 : ∑ y, m i y r * (P.marginal i y * interimMean P i y z) = 0 := by
    have e1 : ∑ o, ν (glue i r o) * z o = 0 := by
      have e2 : ∑ o, ν (glue i r o) * z o = (∑ θ, ν θ) * ∑ o, P.p (glue i r o) * z o := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by rw [h1 (glue i r o), mul_assoc]
      rw [e2, h2, hz0, mul_zero, mul_zero]
    rw [← e1]
    simp only [h, Finset.sum_mul, ← h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∀ y ∈ Finset.univ, 0 ≤ m i y r * (P.marginal i y * interimMean P i y z) := by
    intro y _
    refine mul_nonneg (hm i y r) (mul_nonneg (hpos i y).le ?_)
    by_cases hy : y = r
    · rw [hy, hz0]
    · exact (hz y hy).le
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 h3 x (Finset.mem_univ x)
  exact (mul_eq_zero.1 h5).resolve_right (mul_pos (hpos i x) (hz x hxr)).ne'

/-- The gain of the type `x` of agent `i` from the report `r`, times the probability of `x`. -/
noncomputable def reportGain (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (x r : Θ i) : ℝ :=
  P.marginal i x * (interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) -
    interimMean P i x fun o => u i (q (glue i x o)) x - t i (glue i x o))

/-- **Proposition 6.6** (Kosenok and Severinov; Börgers, p. 127), with a proof. Let the prior have
full support and satisfy the Crémer-McLean condition and the identifiability condition. For every
ex ante budget balanced direct mechanism `(q, t)` there are payments `t'` with the same interim
expected payments of truthful agents such that `(q, t')` is Bayesian incentive-compatible and ex
post budget balanced. The alternatives, the utilities and the decision rule are arbitrary. -/
theorem proposition_6_6 (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P) (hI : Identifiable P)
    (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) {t : ι → ((i : ι) → Θ i) → ℝ}
    (hBB : IsExAnteBBFin P t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧
      IsExPostBB t' := by
  classical
  have hpos := marginal_pos hP
  let e : ((i : ι) → Θ i) ⊕ (Σ i, Θ i) → (ι × ((i : ι) → Θ i) → ℝ) → ℝ := fun j x =>
    Sum.elim (fun θ => ∑ i, x (i, θ))
      (fun s => ∑ o, P.p (glue s.1 s.2 o) * x (s.1, glue s.1 s.2 o)) j
  let d : ((i : ι) → Θ i) ⊕ (Σ i, Θ i) → ℝ := Sum.elim (fun θ => -∑ i, t i θ) fun _ => 0
  let g : (Σ i, Θ i × Θ i) → (ι × ((i : ι) → Θ i) → ℝ) → ℝ := fun s x =>
    ∑ o, P.p (glue s.1 s.2.1 o) * x (s.1, glue s.1 s.2.2 o)
  let c : (Σ i, Θ i × Θ i) → ℝ := fun s => reportGain P u q t s.1 s.2.1 s.2.2
  have he : ∀ j, IsLinearMap ℝ (e j) := by
    rintro (θ | s)
    · constructor
      · intro x y; simp [e, Finset.sum_add_distrib]
      · intro a x; simp [e, Finset.mul_sum]
    · constructor
      · intro x y; simp [e, mul_add, Finset.sum_add_distrib]
      · intro a x
        simp only [e, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
  have hg : ∀ j, IsLinearMap ℝ (g j) := by
    intro s
    constructor
    · intro x y; simp [g, mul_add, Finset.sum_add_distrib]
    · intro a x
      simp only [g, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
  rcases affine_alternative he d hg c with ⟨x, hx1, hx2⟩ | ⟨ρ, lam, hlam, hz, hv⟩
  · have hm : ∀ i (y r : Θ i), P.marginal i y * interimMean P i y (fun o => x (i, glue i r o)) =
        ∑ o, P.p (glue i y o) * x (i, glue i r o) := fun i y r => marginal_mul_interimMean i y _
    have h0 : ∀ i (r : Θ i), interimMean P i r (fun o => x (i, glue i r o)) = 0 := by
      intro i r
      have h1 := hx1 (Sum.inr ⟨i, r⟩)
      simp only [e, d, Sum.elim_inr] at h1
      rw [← hm] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hpos i r).ne'
    refine ⟨fun i θ => t i θ + x (i, θ), ⟨rfl, fun i r => ?_⟩, fun i y r => ?_, fun θ => ?_⟩
    · rw [interimMean_add, h0, add_zero]
    · have h1 := hx2 ⟨i, y, r⟩
      simp only [g, c, reportGain] at h1
      rw [← hm] at h1
      have h2 := le_of_mul_le_mul_left h1 (hpos i y)
      have h3 : ∀ s, interimMean P i y (fun o => u i (q (glue i s o)) y -
          (t i (glue i s o) + x (i, glue i s o))) =
          interimMean P i y (fun o => u i (q (glue i s o)) y - t i (glue i s o)) -
            interimMean P i y fun o => x (i, glue i s o) := by
        intro s
        rw [← interimMean_sub]
        congr 1
        funext o
        ring
      rw [h3, h3, h0]
      linarith
    · have h1 := hx1 (Sum.inl θ)
      simp only [e, d, Sum.elim_inl] at h1
      rw [Finset.sum_add_distrib, h1, add_neg_cancel]
  · exfalso
    let κ : ℝ := 1 + ∑ θ, |ρ (Sum.inl θ)| / P.p θ + ∑ s : Σ i, Θ i, |ρ (Sum.inr s)|
    have hκ1 : ∀ θ, 0 < -ρ (Sum.inl θ) + κ * P.p θ := by
      intro θ
      have h1 : |ρ (Sum.inl θ)| / P.p θ < κ := by
        have h2 := Finset.single_le_sum (f := fun θ => |ρ (Sum.inl θ)| / P.p θ)
          (fun θ _ => div_nonneg (abs_nonneg _) (hP θ).le) (Finset.mem_univ θ)
        have h3 := Finset.sum_nonneg fun s (_ : s ∈ (Finset.univ : Finset (Σ i, Θ i))) =>
          abs_nonneg (ρ (Sum.inr s))
        simp only [κ]
        linarith
      rw [div_lt_iff₀ (hP θ)] at h1
      linarith [le_abs_self (ρ (Sum.inl θ))]
    have hκ2 : ∀ s, 0 ≤ ρ (Sum.inr s) + κ := by
      intro s
      have h2 := Finset.single_le_sum (f := fun s : Σ i, Θ i => |ρ (Sum.inr s)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      have h3 := Finset.sum_nonneg fun θ (_ : θ ∈ Finset.univ) =>
        div_nonneg (abs_nonneg (ρ (Sum.inl θ))) (hP θ).le
      have h4 := neg_abs_le (ρ (Sum.inr s))
      simp only [κ]
      linarith
    have hdual : ∀ i (r : Θ i) o, ρ (Sum.inl (glue i r o)) + ρ (Sum.inr ⟨i, r⟩) * P.p (glue i r o) +
        ∑ x, lam ⟨i, x, r⟩ * P.p (glue i x o) = 0 := by
      intro i r o
      have h1 := hz fun k => if k = (i, glue i r o) then 1 else 0
      rw [Fintype.sum_sum_type] at h1
      simp only [e, g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h1
      have e1 : ∑ θ, ρ (Sum.inl θ) * ∑ j, (if j = i ∧ θ = glue i r o then (1 : ℝ) else 0) =
          ρ (Sum.inl (glue i r o)) := by
        rw [Finset.sum_eq_single (glue i r o) (fun θ _ hθ => by simp [hθ]) (by simp)]
        simp
      have e2 : ∑ s : Σ i, Θ i, ρ (Sum.inr s) * ∑ o', P.p (glue s.1 s.2 o') *
          (if s.1 = i ∧ glue s.1 s.2 o' = glue i r o then (1 : ℝ) else 0) =
          ρ (Sum.inr ⟨i, r⟩) * P.p (glue i r o) := by
        rw [Finset.sum_eq_single (⟨i, r⟩ : Σ i, Θ i) ?_ (by simp)]
        · simp [glue_eq_iff]
        · rintro ⟨j, s⟩ _ hs
          rw [Finset.sum_eq_zero, mul_zero]
          intro o' _
          rw [ite_eq_right, mul_zero]
          rintro ⟨h2, h3⟩
          dsimp only at h2
          subst h2
          have h4 : s = r := ((glue_eq_iff _ _ _ _ _).1 h3).1
          exact hs (by rw [h4])
      have e3 : ∑ s : Σ i, Θ i × Θ i, lam s * ∑ o', P.p (glue s.1 s.2.1 o') *
          (if s.1 = i ∧ glue s.1 s.2.2 o' = glue i r o then (1 : ℝ) else 0) =
          ∑ x, lam ⟨i, x, r⟩ * P.p (glue i x o) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single i ?_ (by simp)]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single r (fun s _ hs => ?_) (by simp)]
          · simp [glue_eq_iff]
          · simp [glue_eq_iff, hs]
        · intro j _ hj
          simp [hj]
      rw [e1, e2, e3] at h1
      exact h1
    obtain ⟨⟨S, hS⟩, h0⟩ := multipliers_vanish hP hc hI (ν := fun θ => -ρ (Sum.inl θ) + κ * P.p θ)
      hκ1 (m := fun i x r => lam ⟨i, x, r⟩ + if x = r then ρ (Sum.inr ⟨i, r⟩) + κ else 0)
      (fun i x r => add_nonneg (hlam _) (by split_ifs; exacts [hκ2 _, le_rfl]))
      (fun i r o => by
        have := hdual i r o
        simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        linarith)
    have h1 : ∀ s, lam s * c s = 0 := by
      rintro ⟨i, x, r⟩
      by_cases hxr : x = r
      · subst hxr
        simp [c, reportGain]
      · have := h0 i x r hxr
        simp only [hxr, ↓reduceIte, add_zero] at this
        rw [this, zero_mul]
    rw [Fintype.sum_sum_type] at hv
    simp only [h1, d, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero] at hv
    have h2 : ∀ θ, ρ (Sum.inl θ) = (κ - S) * P.p θ := fun θ => by
      have := hS θ
      linarith
    have h3 : ∑ θ, ρ (Sum.inl θ) * -∑ i, t i θ = -((κ - S) * ∑ θ, P.p θ * ∑ i, t i θ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun θ _ => by rw [h2]; ring
    rw [h3, hBB, mul_zero, neg_zero] at hv
    exact lt_irrefl _ hv

/-- **Proposition 6.6 with individual rationality** (Börgers, pp. 126-127): if the mechanism is also
individually rational, so is its equivalent. So under the two conditions every decision rule that
can be combined with ex ante budget balanced and individually rational payments has payments which
are Bayesian incentive-compatible, individually rational and ex post budget balanced. -/
theorem proposition_6_6_individual_rationality (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P)
    (hI : Identifiable P) {w : (i : ι) → Θ i → ℝ} (hBB : IsExAnteBBFin P t)
    (hIR : IsIRFin P u q t w) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧
      IsExPostBB t' ∧ IsIRFin P u q t' w := by
  obtain ⟨t', h1, h2, h3⟩ := proposition_6_6 hP hc hI u q hBB
  exact ⟨t', h1, h2, h3, (h1.isIRFin_iff w).2 hIR⟩

/-- **The two conditions are necessary** for the conclusion of Proposition 6.6, if the prior has
full support and there are at least two agents. The mechanisms that show this let the type vector be
the decision and have no payments. -/
theorem proposition_6_6_iff [Nontrivial ι] (hP : ∀ θ, 0 < P.p θ) :
    (CremerMcLean P ∧ Identifiable P) ↔
      ∀ (u : (i : ι) → ((i : ι) → Θ i) → Θ i → ℝ) (q : ((i : ι) → Θ i) → (i : ι) → Θ i)
        (t : ι → ((i : ι) → Θ i) → ℝ), IsExAnteBBFin P t →
          ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧
            IsExPostBB t' := by
  classical
  refine ⟨fun h u q t hBB => proposition_6_6 hP h.1 h.2 u q hBB, fun h => ?_⟩
  have hpos := marginal_pos hP
  have key : ∀ i (x r : Θ i), x ≠ r → ∃ t' : ι → ((i : ι) → Θ i) → ℝ,
      (∀ j y, interimMean P j y (fun o => t' j (glue j y o)) = 0) ∧
      (∀ j y s, 0 ≤ interimMean P j y (fun o => t' j (glue j s o))) ∧
      1 ≤ interimMean P i x (fun o => t' i (glue i r o)) ∧ IsExPostBB t' := by
    intro i x r hxr
    obtain ⟨t', ⟨-, h1⟩, h2, h3⟩ := h
      (fun j a y => if ∃ hj : j = i, hj ▸ y = x ∧ a i = r then 1 else 0) id (fun _ _ => 0)
      (by simp [IsExAnteBBFin])
    have h4 : ∀ j y, interimMean P j y (fun o => t' j (glue j y o)) = 0 := by
      intro j y
      rw [h1, interimMean_const (hpos j y).ne']
    have h5 : ∀ j y s, interimMean P j y (fun o => if ∃ hj : j = i, hj ▸ y = x ∧
        glue j s o i = r then (1 : ℝ) else 0) ≤
          interimMean P j y (fun o => t' j (glue j s o)) := by
      intro j y s
      have h6 := h2 j y s
      simp only [id_eq] at h6
      rw [interimMean_sub, interimMean_sub, h4] at h6
      have h7 : interimMean P j y (fun o => if ∃ hj : j = i, hj ▸ y = x ∧
          glue j y o i = r then (1 : ℝ) else 0) = 0 := by
        rw [interimMean]
        refine Finset.sum_eq_zero fun o _ => ?_
        rw [ite_eq_right, mul_zero]
        rintro ⟨rfl, h8, h9⟩
        rw [glue_self] at h9
        exact hxr (h8.symm.trans h9)
      rw [h7] at h6
      linarith
    refine ⟨t', h4, fun j y s => le_trans ?_ (h5 j y s), le_trans ?_ (h5 i x r), h3⟩
    · exact Finset.sum_nonneg fun o _ => mul_nonneg (P.beliefs_nonneg j y o)
        (by dsimp only; split_ifs <;> norm_num)
    · simp only [exists_prop_of_true, true_and, glue_self, ↓reduceIte]
      exact (interimMean_const (hpos i x).ne' 1).ge
  constructor
  · intro i r
    rintro ⟨lam, h0, hr, hl⟩
    have h1 : ∀ x, x ≠ r → lam x = 0 := by
      intro x hx
      obtain ⟨t', h2, h3, h4, -⟩ := key i x r hx
      have h5 := interimMean_of_weights hl fun o => t' i (glue i r o)
      rw [h2] at h5
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (h0 y) (h3 i y r)).1 h5.symm x (Finset.mem_univ x)
      exact (mul_eq_zero.1 h6).resolve_right (by linarith)
    have h2 := sum_weights_eq_one hpos hl
    rw [Finset.sum_eq_zero fun x _ => ?_] at h2
    · norm_num at h2
    · by_cases hx : x = r
      · rw [hx, hr]
      · exact h1 x hx
  · rw [identifiable_iff]
    intro Q hQ hR
    rw [reproducible_iff_joint hpos (marginal_pos hQ)] at hR
    choose c h0 hc using hR
    have hoff : ∀ i r x, x ≠ r → c i r x = 0 := by
      intro i r x hx
      obtain ⟨t', -, h3, h4, h5⟩ := key i x r hx
      have h6 : ∑ j, ∑ s, ∑ y, c j s y *
          (P.marginal j y * interimMean P j y fun o => t' j (glue j s o)) = 0 := by
        have h7 : ∑ j, ∑ θ, Q.p θ * t' j θ = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun θ _ => ?_
          rw [← Finset.mul_sum, h5 θ, mul_zero]
        rw [← h7]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_glue j]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [marginal_mul_interimMean, hc j s, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => by ring
      have hnn : ∀ j s y, 0 ≤ c j s y *
          (P.marginal j y * interimMean P j y fun o => t' j (glue j s o)) := fun j s y =>
        mul_nonneg (h0 j s y) (mul_nonneg (hpos j y).le (h3 j y s))
      have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun y _ => hnn j s y).1 h6 i (Finset.mem_univ i)
      have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
        Finset.sum_nonneg fun y _ => hnn i s y).1 h8 r (Finset.mem_univ r)
      have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn i r y).1 h9 x
        (Finset.mem_univ x)
      exact (mul_eq_zero.1 h10).resolve_right
        (mul_pos (hpos i x) (lt_of_lt_of_le one_pos h4)).ne'
    have hdiag : ∀ i θ, Q.p θ = c i (θ i) (θ i) * P.p θ := by
      intro i θ
      have h1 := hc i (θ i) (others i θ)
      rw [glue_others] at h1
      rw [h1, Finset.sum_eq_single (θ i) (fun y _ hy => by rw [hoff i _ y hy, zero_mul]) (by simp),
        glue_others]
    have hratio : ∀ i θ, Q.p θ / P.p θ = c i (θ i) (θ i) := fun i θ => by
      rw [hdiag i θ, mul_div_assoc, div_self (hP θ).ne', mul_one]
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hconst : ∀ θ θ' : (i : ι) → Θ i, Q.p θ / P.p θ = Q.p θ' / P.p θ' := by
      intro θ θ'
      have h1 := hratio i θ
      have h2 := hratio i (Function.update θ' i (θ i))
      have h3 := hratio j (Function.update θ' i (θ i))
      have h4 := hratio j θ'
      rw [Function.update_self] at h2
      rw [Function.update_of_ne hij.symm] at h3
      rw [h1, ← h2, h3, h4]
    funext θ
    have h1 : ∀ θ', Q.p θ' = Q.p θ / P.p θ * P.p θ' := fun θ' => by
      rw [hconst θ θ', div_mul_cancel₀ _ (hP θ').ne']
    have h2 : Q.p θ / P.p θ = 1 := by
      have h3 := Q.total
      rw [Finset.sum_congr rfl fun θ' _ => h1 θ', ← Finset.mul_sum, P.total, mul_one] at h3
      exact h3
    rw [h1 θ, h2, one_mul]

end Borgers.BayesianDesign
