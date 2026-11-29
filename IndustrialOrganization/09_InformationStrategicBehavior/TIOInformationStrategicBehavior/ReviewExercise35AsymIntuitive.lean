/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.ReviewExercise35Asymmetric

/-!
# Review Exercise 35(ii): the intuitive criterion in the asymmetric game

Tirole, Review Exercise 35(ii), p. 470. The Cho-Kreps criterion applied to each firm's off-path
prices, given the rival's strategy (`RE35FirmIntuitive`, `RE35AsymIntuitive`); for a symmetric
profile it is `RE35Intuitive` (`re35AsymIntuitive_iff_sym`). In reduced form it is the criterion
of the reduced problem at the rival's mean price (`RE35RedIntuitive`, `re35FirmIntuitive_iff`).

* **Per-firm selection.** All the selection results hold in the reduced problem at an ARBITRARY
  mean price `m`: a shared price needs `Y(c) ≤ 2x + κ(c)` (`re35RedEq_shared_intuitive`); without
  shared prices the low type plays `BR_L(m)` and the high type `BR_L(m) + gap`, each for sure,
  and `RE35HIC` holds (`re35RedEq_intuitive_sep`); under `RE35SC` that is the only possibility
  (`re35RedEq_intuitive`).
* **No shifted condition is needed.** `RE35SC`, `re35Gap` and `RE35HIC` involve only distances to
  the best responses and reputations, never the mean price, so the translation
  `re35RedEq_shift` leaves them unchanged: the same `RE35SC` works at every rival mean, and the
  selection cannot fail asymmetrically when it holds symmetrically.
* **Asymmetric selection.** Under `RE35SC`, every asymmetric equilibrium passing the criterion has
  both firms playing the least-cost separating profile `re35LCL`, `re35LCH`: it is the symmetric
  least-cost equilibrium (`review_exercise_35_ii_asym_intuitive`; the two mean prices coincide,
  `re35_asym_sym_means`). Without single crossing, among equilibria where neither firm has a
  shared price the same conclusion holds (`review_exercise_35_ii_asym_intuitive_sep`). The
  least-cost profile passes the criterion iff `RE35HIC` (`review_exercise_35_ii_asym_least_cost`).
* The asymmetric equilibrium of `review_exercise_35_ii_asym_instance` (firm 2 pools) FAILS the
  criterion (`review_exercise_35_ii_asym_instance_not_intuitive`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- **The intuitive criterion for one firm** (two-type Cho-Kreps, as `RE35Intuitive`): the firm
uses `(S, σ)` with beliefs `μ` about it; its payoffs are evaluated against the rival's profile
`(S', σ', μ')`. At an off-path price `q` of the firm: if `q` is equilibrium-dominated for the low
type, the high type must not gain with belief "high cost", and symmetrically. -/
def RE35FirmIntuitive (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ)
    (S' : Finset ℝ) (σ' : Bool → ℝ → ℝ) (μ' : ℝ → ℝ) : Prop :=
  ∀ q, (∀ t, q ∈ S → σ t q = 0) → ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S' σ' μ' true q ν <
        re35MixPay a b d cL cH δ S' σ' μ' true pL (μ pL)) →
      re35MixPay a b d cL cH δ S' σ' μ' false q 0 ≤
        re35MixPay a b d cL cH δ S' σ' μ' false pH (μ pH)) ∧
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S' σ' μ' false q ν <
        re35MixPay a b d cL cH δ S' σ' μ' false pH (μ pH)) →
      re35MixPay a b d cL cH δ S' σ' μ' true q 1 ≤
        re35MixPay a b d cL cH δ S' σ' μ' true pL (μ pL))

/-- **The intuitive criterion in the asymmetric game**: each firm passes it given the rival's
strategy. -/
def RE35AsymIntuitive (a b d cL cH δ : ℝ) (S₁ : Finset ℝ) (σ₁ : Bool → ℝ → ℝ) (μ₁ : ℝ → ℝ)
    (S₂ : Finset ℝ) (σ₂ : Bool → ℝ → ℝ) (μ₂ : ℝ → ℝ) : Prop :=
  RE35FirmIntuitive a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂ ∧
    RE35FirmIntuitive a b d cL cH δ S₂ σ₂ μ₂ S₁ σ₁ μ₁

/-- For a symmetric profile the asymmetric criterion is `RE35Intuitive`. -/
theorem re35AsymIntuitive_iff_sym (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    RE35AsymIntuitive a b d cL cH δ S σ μ S σ μ ↔ RE35Intuitive a b d cL cH δ S σ μ :=
  ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- The intuitive criterion in the reduced problem at an exogenous rival mean price `m`. -/
def RE35RedIntuitive (a b d cL cH δ m : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    Prop :=
  ∀ q, (∀ t, q ∈ S → σ t q = 0) → ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
    (re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true pL (saiExpCost (μ pL) cL cH) →
      re35R a b d cL cH δ m false q cH ≤ re35R a b d cL cH δ m false pH (saiExpCost (μ pH) cL cH)) ∧
    (re35R a b d cL cH δ m false q cH < re35R a b d cL cH δ m false pH (saiExpCost (μ pH) cL cH) →
      re35R a b d cL cH δ m true q cL ≤ re35R a b d cL cH δ m true pL (saiExpCost (μ pL) cL cH))

/-- The firm's criterion is the reduced criterion at the rival's mean price. -/
theorem re35FirmIntuitive_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    {S' : Finset ℝ} {σ' : Bool → ℝ → ℝ} {μ' : ℝ → ℝ} (h' : RE35MixProfile S' σ' μ') :
    RE35FirmIntuitive a b d cL cH δ S σ μ S' σ' μ' ↔
      RE35RedIntuitive a b d cL cH δ (re35MixMean S' σ') S σ μ := by
  have hdom : ∀ t q p, (∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S' σ' μ' t q ν <
      re35MixPay a b d cL cH δ S' σ' μ' t p (μ p)) ↔
      re35R a b d cL cH δ (re35MixMean S' σ') t q cH <
        re35R a b d cL cH δ (re35MixMean S' σ') t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    simp only [re35MixPay_eq hb hd h']
    constructor
    · intro H
      have := H 0 le_rfl zero_le_one
      rw [re35ExpCost_zero] at this
      linarith
    · intro H ν h0 h1
      have hmem := re35ExpCost_mem hc h0 h1
      have := re35R_mono (δ := δ) hb hd hc hδ hm (re35MixMean S' σ') t q hmem.1 hmem.2
      linarith
  have e0 : ∀ t q p, re35MixPay a b d cL cH δ S' σ' μ' t q 0 ≤
      re35MixPay a b d cL cH δ S' σ' μ' t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S' σ') t q cH ≤
        re35R a b d cL cH δ (re35MixMean S' σ') t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h', re35MixPay_eq hb hd h', re35ExpCost_zero]
    constructor <;> intro H <;> linarith
  have e1 : ∀ t q p, re35MixPay a b d cL cH δ S' σ' μ' t q 1 ≤
      re35MixPay a b d cL cH δ S' σ' μ' t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S' σ') t q cL ≤
        re35R a b d cL cH δ (re35MixMean S' σ') t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h', re35MixPay_eq hb hd h', re35ExpCost_one]
    constructor <;> intro H <;> linarith
  unfold RE35FirmIntuitive RE35RedIntuitive
  simp only [hdom, e0, e1]


/-- **The intuitive criterion against shared prices, at any rival mean price `m`**
(`review_exercise_35_ii_shared_intuitive` for the reduced problem). -/
theorem re35RedEq_shared_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) (hI : RE35RedIntuitive a b d cL cH δ m S σ μ)
    {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hH : 0 < σ false p) :
    re35Y a b d cL cH (saiExpCost (μ p) cL cH) ≤
      2 * (p - saiBR a b d cH m) + re35Kap b d cH δ (saiExpCost (μ p) cL cH) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have h := hE.1
  set c := saiExpCost (μ p) cL cH with hcdef
  by_contra hlt
  push Not at hlt
  have hμ := re35Mix_shared_mu h hp hL hH
  have hcL : cL ≤ c := (re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2).1
  have hcH : c < cH := by rw [hcdef]; unfold saiExpCost; nlinarith
  have he := re35E_pos hb hd hd0
  have hκ : 0 < re35Kap b d cH δ c := by
    unfold re35Kap; exact div_pos (mul_pos (mul_pos hδ he) (by linarith)) (by linarith)
  have hY : 0 ≤ re35Y a b d cL cH c := by
    unfold re35Y
    have h1 := re35X_nonneg hb hd hc.le hm hc.le false
    have h2 := re35X_nonneg hb hd hc.le hm hcL false
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h1 h2
    positivity
  set x := p - saiBR a b d cH m
  set κ := re35Kap b d cH δ c
  set Y := re35Y a b d cL cH c
  set ρ := √(x ^ 2 + κ * Y)
  have hρ2 : ρ ^ 2 = x ^ 2 + κ * Y := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hxk : (x + κ) ^ 2 < ρ ^ 2 := by rw [hρ2]; nlinarith
  have hxρ : |x + κ| < ρ := abs_lt_of_sq_lt_sq hxk hρ0
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hxρ
  have hγ : 0 < ρ - (x + κ) := by linarith [le_abs_self (x + κ)]
  set γ := ρ - (x + κ)
  set Δ := cH - cL
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hden : 0 < 2 * ρ + Δ := by linarith
  set ε := min ρ (Δ * γ / (2 * ρ + Δ)) / 2
  have hε0 : 0 < ε := by
    have : 0 < min ρ (Δ * γ / (2 * ρ + Δ)) := lt_min hρpos (div_pos (mul_pos hΔ hγ) hden)
    simp only [ε]; linarith
  have hερ : ε ≤ ρ / 2 := by
    have := min_le_left ρ (Δ * γ / (2 * ρ + Δ)); simp only [ε]; linarith
  have hεγ : ε * (2 * ρ + Δ) ≤ Δ * γ / 2 := by
    have h1 := min_le_right ρ (Δ * γ / (2 * ρ + Δ))
    have h2 : Δ * γ / (2 * ρ + Δ) * (2 * ρ + Δ) = Δ * γ := div_mul_cancel₀ _ hden.ne'
    have h3 : ε ≤ Δ * γ / (2 * ρ + Δ) / 2 := by simp only [ε]; linarith
    nlinarith
  set q := saiBR a b d cH m + (ρ - ε)
  obtain ⟨eH, eL⟩ := re35R_shared_eq (δ := δ) (a := a) (cL := cL) (cH := cH) hb hd m p q c
  have hqy : q - saiBR a b d cH m = ρ - ε := by simp only [q]; ring
  rw [hqy] at eH eL
  have hRH : re35R a b d cL cH δ m false p c < re35R a b d cL cH δ m false q cH := by
    have : 0 < b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2) := by
      apply mul_pos hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 = ε * (2 * ρ - ε) := by ring
      rw [e]
      exact mul_pos hε0 (by linarith)
    linarith
  have hRL : re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true p c := by
    have : b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2 +
        Δ * ((p - saiBR a b d cH m) + κ - (ρ - ε))) < 0 := by
      apply mul_neg_of_pos_of_neg hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have : (p - saiBR a b d cH m) + κ = ρ - γ := by simp only [γ, x]; ring
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 + Δ * (ρ - γ - (ρ - ε)) = ε * (2 * ρ + Δ) - ε ^ 2 - Δ * γ := by
        ring
      rw [e]
      have h1 := sq_nonneg ε
      have h2 := mul_pos hΔ hγ
      linarith
    linarith
  have hLq : q ∈ S → σ true q = 0 := by
    intro hqS
    by_contra hne
    have hpos : 0 < σ true q := lt_of_le_of_ne (h.1 true q) (Ne.symm hne)
    have hind := re35RedEq_indiff hE hqS hpos hp hL
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 q).1 (h.2.2.1 q).2
    have := re35R_mono (δ := δ) hb hd hc.le hδ.le hm m true q hmem.1 hmem.2
    linarith
  have hoff : ∀ t, q ∈ S → σ t q = 0 := by
    intro t hqS
    cases t
    · by_contra hne
      have hpos : 0 < σ false q := lt_of_le_of_ne (h.1 false q) (Ne.symm hne)
      have hind := re35RedEq_indiff hE hqS hpos hp hH
      rw [re35Mix_high_only_mu h hqS (hLq hqS) hpos, re35ExpCost_zero] at hind
      linarith
    · exact hLq hqS
  have := (hI q hoff p hp hL p hp hH).1 hRL
  linarith

/-- **The intuitive criterion among separating outcomes, at any rival mean price `m`**: if no
price is shared, the low type plays `BR_L(m)` and the high type `BR_L(m) + gap`, each for sure,
the firm's mean price is `BR_L(m) + gap/2`, and `RE35HIC` holds. -/
theorem re35RedEq_intuitive_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) (hI : RE35RedIntuitive a b d cL cH δ m S σ μ)
    (hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0) :
    saiBR a b d cL m ∈ S ∧ saiBR a b d cL m + re35Gap a b d cL cH δ ∈ S ∧
      σ true (saiBR a b d cL m) = 1 ∧ σ false (saiBR a b d cL m + re35Gap a b d cL cH δ) = 1 ∧
      re35MixMean S σ = saiBR a b d cL m + re35Gap a b d cL cH δ / 2 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have h := hE.1
  have hIC := hE.2
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  have hLp : ∀ p ∈ S, 0 < σ true p → p = saiBR a b d cL m := fun p hp hL =>
    re35RedEq_low_only hb hd hc.le hδ hm hE hp hL (hns p hp hL)
  set qL := saiBR a b d cL m with hqLdef
  -- the low type plays `qL` for sure
  have hL0 : ∀ p ∈ S, p ≠ qL → σ true p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hLp p hp (hpos true p h0))
  have hqLS : qL ∈ S := by
    by_contra hq
    have := h.2.1 true
    rw [Finset.sum_eq_zero (fun p hp => hL0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσL : σ true qL = 1 := by
    have := h.2.1 true
    rwa [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => hL0 p hp hne)] at this
  have hσLpos : 0 < σ true qL := by rw [hσL]; norm_num
  have hμL : μ qL = 1 := re35Mix_low_only_mu h hqLS hσLpos (hns qL hqLS hσLpos)
  -- the high type plays `qL + gap` for sure
  have hBRH : saiBR a b d cH m = qL + (cH - cL) / 2 := re35BR_sub hb m
  have hGL := re35G_mono hb hd hc.le hm true le_rfl hc.le
  simp only [saiCost, ↓reduceIte] at hGL
  set s := √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)
    with hsdef
  have hs2 : s ^ 2 =
      δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ (by linarith)) hb.le)
  have eL : ∀ q, re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true qL cL =
      b * (s ^ 2 - (q - qL) ^ 2) := by
    intro q
    rw [hs2]
    exact re35_low_eq hb m q
  have hgapS : ∀ p ∈ S, 0 < σ false p → p = qL + re35Gap a b d cL cH δ := by
    intro p hp hH
    have hLp0 : σ true p = 0 := by
      by_contra h0
      have := hns p hp (hpos true p h0)
      linarith
    have hμp := re35Mix_high_only_mu h hp hLp0 hH
    have hf := hIC true qL hqLS hσLpos p
    rw [hμp, hμL, re35ExpCost_zero, re35ExpCost_one] at hf
    have hic : ∀ q, re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true qL cL →
        re35R a b d cL cH δ m false q cH ≤ re35R a b d cL cH δ m false p cH := by
      intro q hq
      by_cases hoff : ∀ t, q ∈ S → σ t q = 0
      · have := (hI q hoff qL hqLS hσLpos p hp
          hH).1
        rw [hμL, hμp, re35ExpCost_one, re35ExpCost_zero] at this
        exact this hq
      · push Not at hoff
        obtain ⟨t, hqS, hne⟩ := hoff
        cases t
        · have hHq := hpos false q hne
          have hLq0 : σ true q = 0 := by
            by_contra h0
            have := hns q hqS (hpos true q h0)
            linarith
          have hμq := re35Mix_high_only_mu h hqS hLq0 hHq
          have := re35RedEq_indiff hE hqS hHq hp hH
          rw [hμq, hμp, re35ExpCost_zero] at this
          exact this.le
        · have := hLp q hqS (hpos true q hne)
          rw [this] at hq
          have := re35R_mono (δ := δ) hb hd hc.le hδ hm m true qL le_rfl hc.le
          linarith
    have hz : s ^ 2 ≤ (p - qL) ^ 2 := by
      have := eL p
      have : b * (s ^ 2 - (p - qL) ^ 2) ≤ b * 0 := by linarith
      have := le_of_mul_le_mul_left this hb
      linarith
    have hw : ∀ w, s ^ 2 < w ^ 2 → (p - qL - (cH - cL) / 2) ^ 2 ≤ (w - (cH - cL) / 2) ^ 2 := by
      intro w hw
      have h1 := eL (qL + w)
      have h2 := hic (qL + w) (by
        have : b * (s ^ 2 - (qL + w - qL) ^ 2) < 0 :=
          mul_neg_of_pos_of_neg hb (by ring_nf; nlinarith)
        linarith)
      rw [re35R_sq' hb, re35R_sq' hb] at h2
      simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h2
      rw [hBRH] at h2
      have h3 : b * (p - (qL + (cH - cL) / 2)) ^ 2 ≤ b * (qL + w - (qL + (cH - cL) / 2)) ^ 2 := by
        linarith
      have h4 := le_of_mul_le_mul_left h3 hb
      have e1 : (p - (qL + (cH - cL) / 2)) ^ 2 = (p - qL - (cH - cL) / 2) ^ 2 := by ring
      have e2 : (qL + w - (qL + (cH - cL) / 2)) ^ 2 = (w - (cH - cL) / 2) ^ 2 := by ring
      linarith
    have := re35_gap_eq (by linarith) (Real.sqrt_nonneg _) hz hw
    unfold re35Gap
    rw [← hsdef]
    linarith
  set gap := re35Gap a b d cL cH δ with hgapdef
  have hgap0 : 0 < gap := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set qH := qL + gap with hqHdef
  have hH0 : ∀ p ∈ S, p ≠ qH → σ false p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hgapS p hp (hpos false p h0))
  have hqHS : qH ∈ S := by
    by_contra hq
    have := h.2.1 false
    rw [Finset.sum_eq_zero (fun p hp => hH0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσH : σ false qH = 1 := by
    have := h.2.1 false
    rwa [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => hH0 p hp hne)] at this
  have hσHpos : 0 < σ false qH := by rw [hσH]; norm_num
  -- the mean price
  have hmean : re35MixMean S σ = qL + gap / 2 := by
    have e1 : ∑ p ∈ S, σ true p * p = qL := by
      rw [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => by rw [hL0 p hp hne, zero_mul]),
        hσL, one_mul]
    have e2 : ∑ p ∈ S, σ false p * p = qH := by
      rw [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => by rw [hH0 p hp hne, zero_mul]),
        hσH, one_mul]
    unfold re35MixMean
    rw [e1, e2]
    simp only [qH]
    ring
  -- the high type's incentive constraint
  have hLqH : σ true qH = 0 := hL0 qH hqHS (by simp only [qH]; linarith)
  have hx := re35RedEq_dev_bound (t := false) hb hd hc.le hδ hm hE hqHS hσHpos
  rw [re35Mix_high_only_mu h hqHS hLqH hσHpos, re35ExpCost_zero] at hx
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
  rw [hBRH] at hx
  refine ⟨hqLS, hqHS, hσL, hσH, hmean, ?_⟩
  unfold RE35HIC
  rw [← hgapdef]
  have e : qH - (qL + (cH - cL) / 2) = gap - (cH - cL) / 2 := by simp only [qH]; ring
  rwa [e] at hx

/-- **The selection at any rival mean price `m`** under `RE35SC` (which does not depend on `m`):
the conclusion of `re35RedEq_intuitive_sep`. -/
theorem re35RedEq_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hSC : RE35SC a b d cL cH δ) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) (hI : RE35RedIntuitive a b d cL cH δ m S σ μ) :
    saiBR a b d cL m ∈ S ∧ saiBR a b d cL m + re35Gap a b d cL cH δ ∈ S ∧
      σ true (saiBR a b d cL m) = 1 ∧ σ false (saiBR a b d cL m + re35Gap a b d cL cH δ) = 1 ∧
      re35MixMean S σ = saiBR a b d cL m + re35Gap a b d cL cH δ / 2 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have h := hE.1
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  -- no price is played by both types
  have hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0 := by
    intro p hp hL
    by_contra hne
    have hH := hpos false p hne
    have h1 := re35RedEq_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hE hI hp hL hH
    have hμ := re35Mix_shared_mu h hp hL hH
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2
    have hcH : saiExpCost (μ p) cL cH < cH := by unfold saiExpCost; nlinarith
    have hx := re35RedEq_dev_bound (t := false) hb hd hc.le hδ.le hm hE hp hH
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    have := hSC _ hmem.1 hcH _ hx
    linarith
  exact re35RedEq_intuitive_sep hb hd1 hd2 hc hδ.le hm hE hI hns

/-- Two firms whose mean prices are both `BR_L(rival mean) + gap/2` have equal mean prices, and
the low type's best response is `re35LCL`. -/
theorem re35_asym_sym_means (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) {m₁ m₂ g : ℝ}
    (h1 : m₁ = saiBR a b d cL m₂ + g / 2) (h2 : m₂ = saiBR a b d cL m₁ + g / 2) :
    m₁ = m₂ ∧ saiBR a b d cL m₁ = (a + b * cL + d * g / 2) / (2 * b - d) := by
  have h2b : (2 * b) ≠ 0 := by positivity
  unfold saiBR at h1 h2 ⊢
  have e : (m₁ - m₂) * (2 * b + d) = 0 := by
    field_simp at h1 h2
    linear_combination h1 - h2
  have hm : m₁ = m₂ := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd h (by linarith)
  refine ⟨hm, ?_⟩
  rw [eq_div_iff (by linarith)]
  rw [← hm] at h1
  have hx : (a + d * m₁ + b * cL) / (2 * b) = m₁ - g / 2 := by linarith
  rw [hx]
  have h1' : m₁ * (2 * b) = a + d * m₁ + b * cL + b * g := by
    have := congrArg (· * (2 * b)) hx
    rw [div_mul_cancel₀ _ h2b] at this
    linarith
  linear_combination h1'

/-- **Review Exercise 35(ii)**, the intuitive criterion in the asymmetric game, among outcomes in
which no firm has a shared price (no single-crossing condition): both firms play the least-cost
separating profile, so the equilibrium is the symmetric least-cost one. -/
theorem review_exercise_35_ii_asym_intuitive_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {S₁ : Finset ℝ} {σ₁ : Bool → ℝ → ℝ} {μ₁ : ℝ → ℝ} {S₂ : Finset ℝ} {σ₂ : Bool → ℝ → ℝ}
    {μ₂ : ℝ → ℝ} (hE : IsRE35AsymPBE a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂)
    (hI : RE35AsymIntuitive a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂)
    (hns₁ : ∀ p ∈ S₁, 0 < σ₁ true p → σ₁ false p = 0)
    (hns₂ : ∀ p ∈ S₂, 0 < σ₂ true p → σ₂ false p = 0) :
    re35LCL a b d cL cH δ ∈ S₁ ∧ re35LCH a b d cL cH δ ∈ S₁ ∧
      σ₁ true (re35LCL a b d cL cH δ) = 1 ∧ σ₁ false (re35LCH a b d cL cH δ) = 1 ∧
      re35LCL a b d cL cH δ ∈ S₂ ∧ re35LCH a b d cL cH δ ∈ S₂ ∧
      σ₂ true (re35LCL a b d cL cH δ) = 1 ∧ σ₂ false (re35LCH a b d cL cH δ) = 1 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨R₁, R₂⟩ := (isRE35AsymPBE_iff hb hd _ _ _ _ _ _).1 hE
  have I₁ := (re35FirmIntuitive_iff hb hd hc.le hδ hm R₂.1).1 hI.1
  have I₂ := (re35FirmIntuitive_iff hb hd hc.le hδ hm R₁.1).1 hI.2
  obtain ⟨a1, a2, a3, a4, a5, hH⟩ := re35RedEq_intuitive_sep hb hd1 hd2 hc hδ hm R₁ I₁ hns₁
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := re35RedEq_intuitive_sep hb hd1 hd2 hc hδ hm R₂ I₂ hns₂
  obtain ⟨hmm, hL⟩ := re35_asym_sym_means hb hd1 hd2 a5 b5
  have hL₁ : saiBR a b d cL (re35MixMean S₂ σ₂) = re35LCL a b d cL cH δ := by
    rw [← hmm]; exact hL
  have hL₂ : saiBR a b d cL (re35MixMean S₁ σ₁) = re35LCL a b d cL cH δ := hL
  rw [hL₁] at a1 a2 a3 a4
  rw [hL₂] at b1 b2 b3 b4
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, hH⟩

/-- **Review Exercise 35(ii)**, the selection in the asymmetric game. Under the same
single-crossing condition `RE35SC` as in the symmetric game (with `d ≠ 0`, `δ > 0`,
`c_L < c_H`), every asymmetric equilibrium passing the intuitive criterion has both firms playing
the least-cost separating profile `re35LCL`, `re35LCH` for sure (so it is the symmetric
least-cost equilibrium), and `RE35HIC` holds. -/
theorem review_exercise_35_ii_asym_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hSC : RE35SC a b d cL cH δ)
    {S₁ : Finset ℝ} {σ₁ : Bool → ℝ → ℝ} {μ₁ : ℝ → ℝ} {S₂ : Finset ℝ} {σ₂ : Bool → ℝ → ℝ}
    {μ₂ : ℝ → ℝ} (hE : IsRE35AsymPBE a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂)
    (hI : RE35AsymIntuitive a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂) :
    re35LCL a b d cL cH δ ∈ S₁ ∧ re35LCH a b d cL cH δ ∈ S₁ ∧
      σ₁ true (re35LCL a b d cL cH δ) = 1 ∧ σ₁ false (re35LCH a b d cL cH δ) = 1 ∧
      re35LCL a b d cL cH δ ∈ S₂ ∧ re35LCH a b d cL cH δ ∈ S₂ ∧
      σ₂ true (re35LCL a b d cL cH δ) = 1 ∧ σ₂ false (re35LCH a b d cL cH δ) = 1 ∧
      RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨R₁, R₂⟩ := (isRE35AsymPBE_iff hb hd _ _ _ _ _ _).1 hE
  have I₁ := (re35FirmIntuitive_iff hb hd hc.le hδ.le hm R₂.1).1 hI.1
  have I₂ := (re35FirmIntuitive_iff hb hd hc.le hδ.le hm R₁.1).1 hI.2
  have ns : ∀ {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ},
      RE35RedEq a b d cL cH δ m S σ μ → RE35RedIntuitive a b d cL cH δ m S σ μ →
      ∀ p ∈ S, 0 < σ true p → σ false p = 0 := by
    intro m S σ μ hR hRI p hp hL
    by_contra hne
    have hH : 0 < σ false p := lt_of_le_of_ne (hR.1.1 false p) (Ne.symm hne)
    have h1 := re35RedEq_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hR hRI hp hL hH
    have hμ := re35Mix_shared_mu hR.1 hp hL hH
    have hmem := re35ExpCost_mem hc.le (hR.1.2.2.1 p).1 (hR.1.2.2.1 p).2
    have hcH : saiExpCost (μ p) cL cH < cH := by unfold saiExpCost; nlinarith
    have hx := re35RedEq_dev_bound (t := false) hb hd hc.le hδ.le hm hR hp hH
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    have := hSC _ hmem.1 hcH _ hx
    linarith
  exact review_exercise_35_ii_asym_intuitive_sep hb hd1 hd2 hc hδ.le hm hE hI (ns R₁ I₁)
    (ns R₂ I₂)

/-- **Review Exercise 35(ii)**, the symmetric least-cost profile, used by both firms, is an
asymmetric equilibrium passing the criterion iff `RE35HIC` holds. -/
theorem review_exercise_35_ii_asym_least_cost (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (IsRE35AsymPBE a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)
        {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ) ∧
      RE35AsymIntuitive a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)
        {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)) ↔ RE35HIC a b d cL cH δ := by
  rw [← isRE35MixPBE_iff_asym, re35AsymIntuitive_iff_sym]
  exact review_exercise_35_ii_least_cost hb hd1 hd2 hc hδ hm

/-- **Review Exercise 35(ii)**, the asymmetric equilibrium of `review_exercise_35_ii_asym_instance`
(firm 1 separates, firm 2 pools) fails the intuitive criterion: `RE35SC` holds at these
parameters, so a passing equilibrium would have firm 2 use two prices. -/
theorem review_exercise_35_ii_asym_instance_not_intuitive :
    RE35SC 1 1 (1 / 2) 0 (1 / 10) 1 ∧
      ¬ RE35AsymIntuitive 1 1 (1 / 2) 0 (1 / 10) 1 {203 / 300, 233 / 300}
        (re35SepSigma (203 / 300) (233 / 300)) (re35SepBel (233 / 300)) {53 / 75}
        (fun _ _ => 1) (re35PoolBel (53 / 75)) := by
  have hSC : RE35SC 1 1 (1 / 2) 0 (1 / 10) 1 :=
    re35SC_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])
      (by norm_num [re35Kap, re35Y, re35E, re35X, re35P2])
      (by norm_num [re35G, saiProfit, saiBR, re35P2, re35Y, re35Kap, re35E, re35X])
  refine ⟨hSC, fun hI => ?_⟩
  obtain ⟨-, -, -, -, h1, h2, -, -, -⟩ := review_exercise_35_ii_asym_intuitive (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [re35X, re35P2]) hSC review_exercise_35_ii_asym_instance.1 hI
  rw [Finset.mem_singleton] at h1 h2
  have hg : (0 : ℝ) < re35Gap 1 1 (1 / 2) 0 (1 / 10) 1 :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold re35LCH at h2
  linarith

end TIO.InformationStrategicBehavior
