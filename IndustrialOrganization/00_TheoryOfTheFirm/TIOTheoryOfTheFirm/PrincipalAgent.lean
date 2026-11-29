/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGPrincipalAgent.HANecessity
import MWGPrincipalAgent.RiskAverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Supplementary section: the principal-agent relationship

Tirole, *The Theory of the Firm*, §3, pp. 51-54, with footnotes 103-104.

Tirole's parametrized-distribution formulation (profit with density `f(Π; e)`) is MWG's
hidden-action model `HAModel` (MWG Ch. 14), whose definitions we use; profits have a density with
respect to an arbitrary measure `ν` (Tirole: Lebesgue measure on `[Π̲, Π̄]`).

* `footnote_103`: with observable effort the risk-neutral shareholders give the manager full
  insurance (MWG, Proposition 14.B.1 and its uniqueness).
* `claim_3_a`: with fewer observables the shareholders can expect at most their full-information
  profit.
* `claim_3_b`: a risk-neutral manager (`U = w - Φ(e)`): the participation constraint binds, and
  selling the firm at `p = EΠ(e*) - Φ(e*) - U₀` attains the full-information profit (MWG,
  Proposition 14.B.2).
* `claim_3_c`, `footnote_104`: an infinitely risk-averse manager chooses the lowest effort when
  the support of profit does not move with effort; with a moving support, a penalty below the
  presumed lower bound implements any effort.
* `eq_10`: the manager's first-order condition.
* `eq_12`: the pointwise first-order condition `1/u'(w(Π)) = λ + η f_e/f` characterizes the
  maximizer of the Lagrangian integrand; `claim_3_d`: the second-order condition in `w(Π)` holds.
* `claim_3_e`: the multipliers are strictly positive ("as can easily be shown"), when the induced
  effort has `Φ'(e) > 0`.
* `eq_12'`, `claim_3_f`: two efforts: (12') with `λ, η > 0` at every optimal scheme (MWG,
  Lemma 14.B.1), and the optimal wage is increasing iff the likelihood ratio is decreasing.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory MWG.PrincipalAgent

/-- **Footnote 103** (Tirole, p. 52). Fix the effort `e` (observable). The risk-neutral
shareholders maximize `E[Π - w(Π)]` subject to `E Ũ(w(Π)) ≥ U₀`, i.e. minimize the expected wage:
the constant wage `w̄` with `Ũ(w̄) = U₀` (here `v(w̄) = ū + g(e)`) is optimal, and if `Ũ` is
strictly concave every optimal scheme equals it almost everywhere ("the wage is independent of
profit").
-/
theorem footnote_103 {ε : Type*} {M : HAModel ε} (hM : M.Standing)
    (hsc : StrictConcaveOn ℝ Set.univ M.v) {e : ε} {wbar : ℝ}
    (hwbar : M.v wbar = M.ubar + M.g e) :
    M.IsCostMin e (fun _ => wbar) ∧ ∀ w, M.IsCostMin e w → ∀ᵐ x ∂M.ν, w x = wbar :=
  ⟨HAModel.ha_fixed_wage_costMin hM hwbar, fun _ hw => HAModel.ha_costMin_unique hM hsc hw hwbar⟩

/-- **Claim** (Tirole, §3, p. 52). "Because the contract is contingent on fewer variables, the
shareholders have less control and therefore can expect, at most, their expected full-information
profit": every effort and scheme feasible when only profit is observed gives at most the profit of
an optimal full-information contract. -/
theorem claim_3_a {ε : Type*} {M : HAModel ε} {e₀ e : ε} {w₀ w : ℝ → ℝ}
    (hobs : M.IsObsOptimal e₀ w₀) (h : M.HAFeasible e w) : M.OP e w ≤ M.OP e₀ w₀ :=
  hobs.2 e w (HAModel.ha_value_le_obs h)

/-- **Claim** (Tirole, §3, p. 52). A risk-neutral manager, `U(w, e) = w - Φ(e)`. Every contract
giving him at least `U₀` yields the shareholders at most `EΠ(e) - Φ(e) - U₀` ("the individual
rationality constraint … can easily be shown to be binding"), hence at most the full-information
profit `EΠ(e*) - Φ(e*) - U₀`. Selling the firm at `p = EΠ(e*) - Φ(e*) - U₀` (wage `w(Π) = Π - p`)
is accepted (his payoff is exactly `U₀`), induces `e*`, and gives the shareholders exactly the
full-information profit. -/
theorem claim_3_b {ε : Type*} {M : HAModel ε} (hM : M.Standing) (hv : ∀ w, M.v w = w)
    {estar : ε} (hmax : ∀ e, M.GP e - M.g e - M.ubar ≤ M.GP estar - M.g estar - M.ubar) :
    (∀ e w, M.ObsFeasible e w → M.OP e w ≤ M.GP e - M.g e - M.ubar ∧
        (M.OP e w = M.GP e - M.g e - M.ubar ↔ M.EU e w = M.ubar)) ∧
      let p := M.GP estar - M.g estar - M.ubar
      M.IsHAOptimal estar (fun x => x - p) ∧ M.EU estar (fun x => x - p) = M.ubar ∧
        M.OP estar (fun x => x - p) = p := by
  refine ⟨fun e w hw => ?_, HAModel.proposition_14_B_2 hM hv hmax⟩
  have hOP := HAModel.ha_OP_eq hM hw.1 e
  have hEV : M.EV e w = M.EW e w := by
    unfold HAModel.EV HAModel.EW; simp only [hv]
  have hEU : M.EU e w = M.EW e w - M.g e := by unfold HAModel.EU; rw [hEV]
  have h2 := hw.2
  rw [hEU] at h2
  rw [hOP, hEU]
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

/-- The lexicographic preference of an infinitely income-risk-averse manager (Tirole, p. 53): the
pair (minimum wage `m₁`, effort `e₁`) is strictly preferred to (`m₂`, `e₂`) iff `m₁ > m₂`, or
`m₁ = m₂` and `e₁ < e₂`. -/
def LexPrefers (m₁ e₁ m₂ e₂ : ℝ) : Prop := m₂ < m₁ ∨ (m₁ = m₂ ∧ e₁ < e₂)

/-- **Claim** (Tirole, §3, p. 53). An infinitely income-risk-averse manager facing a scheme `w`
when the support `S` of profit does not depend on effort: his lowest possible wage
`inf w(S)` is effort-independent, so he strictly prefers the lowest effort `e̲` to any higher
effort. No incentive can be given; the shareholders pay a constant wage. -/
theorem claim_3_c (w : ℝ → ℝ) (S : Set ℝ) {el e : ℝ} (he : el < e) :
    LexPrefers (sInf (w '' S)) el (sInf (w '' S)) e :=
  Or.inr ⟨rfl, he⟩

/-- **Footnote 104** (Tirole, p. 53). A moving support: the support of profit under effort `e` is
`[Π̲(e), Π̄]` with `Π̲` strictly increasing. The scheme paying `w̄` when `Π ≥ Π̲(e₀)` and a penalty
`P < w̄` otherwise gives minimum wage `w̄` under every `e ≥ e₀` and `P` under every `e < e₀`; an
infinitely risk-averse manager therefore strictly prefers `e₀` to every other effort ("a moving
support is basically equivalent to full information"). -/
theorem footnote_104 {Pl : ℝ → ℝ} (hPl : StrictMono Pl) {Pbar wbar P e₀ : ℝ} (hP : P < wbar)
    (hsupp : ∀ e, Pl e ≤ Pbar) :
    let w : ℝ → ℝ := fun x => if Pl e₀ ≤ x then wbar else P
    (∀ e, e₀ ≤ e → sInf (w '' Set.Icc (Pl e) Pbar) = wbar) ∧
      (∀ e, e < e₀ → sInf (w '' Set.Icc (Pl e) Pbar) = P) ∧
      ∀ e, e ≠ e₀ → LexPrefers wbar e₀ (sInf (w '' Set.Icc (Pl e) Pbar)) e := by
  intro w
  have hge : ∀ e, e₀ ≤ e → w '' Set.Icc (Pl e) Pbar = {wbar} := by
    intro e he
    ext z
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨x, ⟨hx1, -⟩, rfl⟩
      simp only [(hPl.monotone he).trans hx1, ↓reduceIte]
    · rintro rfl
      exact ⟨Pl e, ⟨le_rfl, hsupp e⟩, by simp only [hPl.monotone he, ↓reduceIte]⟩
  have hlt : ∀ e, e < e₀ → sInf (w '' Set.Icc (Pl e) Pbar) = P := by
    intro e he
    have hmem : P ∈ w '' Set.Icc (Pl e) Pbar :=
      ⟨Pl e, ⟨le_rfl, hsupp e⟩, by simp only [w, not_le.mpr (hPl he), ↓reduceIte]⟩
    refine le_antisymm (csInf_le ⟨P, ?_⟩ hmem) (le_csInf ⟨P, hmem⟩ ?_)
    · rintro z ⟨x, -, rfl⟩
      simp only [w]; split_ifs <;> linarith
    · rintro z ⟨x, -, rfl⟩
      simp only [w]; split_ifs <;> linarith
  refine ⟨fun e he => by rw [hge e he, csInf_singleton], hlt, fun e hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hlt e h]; exact Or.inl hP
  · rw [hge e h.le, csInf_singleton]; exact Or.inr ⟨rfl, h⟩

/-- **Equation (10)** (Tirole, §3, p. 53). If the manager's expected utility of income
`E(e) = ∫ u(w(Π)) f(Π; e) dΠ` has derivative `∫ u(w(Π)) f_e(Π; e) dΠ` at an effort `e` that
maximizes `E(e) - Φ(e)` over an open set of efforts, then
`∫ u(w(Π)) f_e(Π; e) dΠ - Φ'(e) = 0`. -/
theorem eq_10 {ν : Measure ℝ} {u w : ℝ → ℝ} {f fe : ℝ → ℝ → ℝ} {Φ dΦ : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) {e : ℝ} (he : e ∈ D)
    (hdiff : HasDerivAt (fun e' => ∫ x, u (w x) * f x e' ∂ν) (∫ x, u (w x) * fe x e ∂ν) e)
    (hΦ : HasDerivAt Φ (dΦ e) e)
    (hmax : ∀ e' ∈ D, (∫ x, u (w x) * f x e' ∂ν) - Φ e' ≤ (∫ x, u (w x) * f x e ∂ν) - Φ e) :
    (∫ x, u (w x) * fe x e ∂ν) - dΦ e = 0 := by
  have hloc : IsLocalMax (fun e' => (∫ x, u (w x) * f x e' ∂ν) - Φ e') e :=
    Filter.eventually_of_mem (hD.mem_nhds he) hmax
  exact hloc.hasDerivAt_eq_zero (hdiff.sub hΦ)

/-- The Lagrangian integrand of §3 at a profit level with density `f`, derivative `f_e`, as a
function of the wage `w` there (Tirole, p. 53). -/
noncomputable def laIntegrand (u : ℝ → ℝ) (prof f fe lam eta Φe dΦe U₀ w : ℝ) : ℝ :=
  (prof - w) * f + lam * (u w - Φe - U₀) * f + eta * (u w * fe - dΦe * f)

/-- **Equation (12)** (Tirole, §3, p. 53). At a profit level where `f(Π; e) > 0`, the wage `w₀`
maximizes the Lagrangian integrand over all wages if and only if
`1/u'(w₀) = λ + η f_e(Π; e)/f(Π; e)` (for `u` differentiable, `u' > 0`, `u` concave). -/
theorem eq_12 {u du : ℝ → ℝ} (hu : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w)
    (hconc : ConcaveOn ℝ Set.univ u) {prof f fe lam eta Φe dΦe U₀ : ℝ} (hf : 0 < f) (w₀ : ℝ) :
    (∀ w, laIntegrand u prof f fe lam eta Φe dΦe U₀ w ≤
        laIntegrand u prof f fe lam eta Φe dΦe U₀ w₀) ↔ 1 / du w₀ = lam + eta * (fe / f) := by
  have hderiv : HasDerivAt (laIntegrand u prof f fe lam eta Φe dΦe U₀)
      (-f + (lam * f + eta * fe) * du w₀) w₀ := by
    have h1 := ((hasDerivAt_const w₀ prof).sub (hasDerivAt_id w₀)).mul_const f
    have h2 := ((((hu w₀).sub_const Φe).sub_const U₀).const_mul lam).mul_const f
    have h3 := (((hu w₀).mul_const fe).sub_const (dΦe * f)).const_mul eta
    unfold laIntegrand
    convert (h1.add h2).add h3 using 1
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  constructor
  · intro hmax
    have hloc : IsLocalMax (laIntegrand u prof f fe lam eta Φe dΦe U₀) w₀ :=
      Filter.Eventually.of_forall hmax
    have h0 := hloc.hasDerivAt_eq_zero hderiv
    have hd := hdu w₀
    field_simp
    have : (lam * f + eta * fe) * du w₀ = f := by linarith
    nlinarith [this]
  · intro hfoc w
    have hd := hdu w₀
    have hk : lam * f + eta * fe = f / du w₀ := by
      have : lam + eta * (fe / f) = 1 / du w₀ := hfoc.symm
      field_simp at this ⊢
      linarith
    have hkpos : 0 ≤ lam * f + eta * fe := by rw [hk]; positivity
    have ht := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ w₀) (Set.mem_univ w)
      (hu w₀).hasDerivWithinAt
    have key : laIntegrand u prof f fe lam eta Φe dΦe U₀ w - laIntegrand u prof f fe lam eta Φe dΦe
        U₀ w₀ = -(w - w₀) * f + (lam * f + eta * fe) * (u w - u w₀) := by
      unfold laIntegrand; ring
    have : (lam * f + eta * fe) * (u w - u w₀) ≤ (lam * f + eta * fe) * (du w₀ * (w - w₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos
    have e2 : (lam * f + eta * fe) * (du w₀ * (w - w₀)) = f * (w - w₀) := by
      rw [hk]; field_simp
    linarith

/-- **Claim** (Tirole, §3, p. 53): the second-order condition for the choice of `w(Π)`. If (12)
holds at `w₀` (with `f > 0`, `u' > 0`) and `u''(w₀) < 0`, the coefficient `λf + ηf_e = f/u'(w₀)` is
positive, so the second derivative `(λf + ηf_e)u''(w₀)` of the Lagrangian integrand is negative. -/
theorem claim_3_d {du : ℝ → ℝ} {f fe lam eta w₀ d2u : ℝ} (hf : 0 < f) (hdu : 0 < du w₀)
    (hd2 : d2u < 0) (hfoc : 1 / du w₀ = lam + eta * (fe / f)) :
    0 < lam * f + eta * fe ∧ (lam * f + eta * fe) * d2u < 0 := by
  have hk : lam * f + eta * fe = f / du w₀ := by
    have : lam + eta * (fe / f) = 1 / du w₀ := hfoc.symm
    field_simp at this ⊢
    linarith
  have hpos : 0 < lam * f + eta * fe := by rw [hk]; positivity
  exact ⟨hpos, mul_neg_of_pos_of_neg hpos hd2⟩

/-- **Equation (12')** (Tirole, §3, p. 54). Two efforts `e_L`, `e_H`: at every optimal scheme for
inducing `e_H` (strict first-order stochastic dominance, `Φ(e_H) > Φ(e_L)`, `u'` strictly
decreasing) there are `λ, η > 0` with `1/u'(w(Π)) = λ + η(1 - f_L(Π)/f_H(Π))` almost everywhere
(MWG, Lemma 14.B.1 and (14.B.10)). -/
theorem eq_12' {ε : Type*} {M : HAModel ε} (hM : M.Standing) {eL eH : ε}
    (hE : ∀ e, e = eL ∨ e = eH) (hfosd : M.FOSD eH eL) (hg : M.g eL < M.g eH)
    (hda : StrictAnti M.dv) {w : ℝ → ℝ} (hw : M.IsHACostMin eH w) :
    ∃ lam eta : ℝ, 0 < lam ∧ 0 < eta ∧
      ∀ᵐ x ∂M.ν, 1 / M.dv (w x) = lam + eta * (1 - M.f eL x / M.f eH x) :=
  HAModel.lemma_14_B_1_every hM hE hfosd hg hda hw

/-- **Claim** (Tirole, §3, p. 54). "The optimal wage function is increasing with the realized
profit if the likelihood ratio is decreasing" (and conversely): under (12') with `η > 0` and `u'`
strictly decreasing, `w` is nondecreasing iff `f_L/f_H` is nonincreasing (MWG, p. 485). -/
theorem claim_3_f {ε : Type*} {M : HAModel ε} (hda : StrictAnti M.dv)
    (hdv : ∀ w, 0 < M.dv w) {eL eH : ε} {w : ℝ → ℝ} {lam eta : ℝ} (heta : 0 < eta)
    (hfoc : ∀ x, 1 / M.dv (w x) = lam + eta * (1 - M.f eL x / M.f eH x)) :
    Monotone w ↔ Antitone fun x => M.f eL x / M.f eH x :=
  HAModel.ha_monotone_iff_mlrp hda hdv heta hfoc

end TIO.TheoryOfTheFirm
