/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOResearchDevelopment.ValueOfInnovation

/-!
# Patent licensing and research joint ventures

Tirole, §10.8 (Supplementary Section, pp. 410-414), footnotes 51-56, Exercises 10.9 and 10.10
and their Answers (p. 418).

* **Drastic innovation, monopoly manufacturer** (§10.8.2.1). A licensor without production
  capability offers a two-part tariff `A + Rq`; the licensee keeps the old technology, so its
  effective cost is `min(c̲ + R, c̄)`. The contract `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` is globally
  optimal over all `(A, R)` (`claim_10_8_a`); under a unique monopoly price and a strictly
  monotone `pᵐ` every optimal contract has `R = 0` (`exercise_10_9`), with a linear instance.
  Joint profit is maximal at `R = 0` (`claim_10_8_b`); the patent's value is `Vᵐ`
  (`claim_10_8_c`). With several manufacturers industry profit is at most `Πᵐ(c̲)`, attained by
  an exclusive transfer, while licensing two Bertrand competitors dissipates the rent
  (`claim_10_8_d`, via Ch 5's Bertrand equilibrium).
* **Nondrastic innovation, Cournot duopoly** (§10.8.2.2). A royalty `R = c̄ − c̲` leaves the
  Cournot equilibrium unchanged and raises the licensor's payoff by `(c̄ − c̲)q₂`
  (`claim_10_8_e`, Ch 5's `IsCourEqm`). Fixed-fee licensing occurs iff it raises industry
  profit (`claim_10_8_f`); it never does for a drastic innovation; in linear Cournot it does
  iff `c̄ − c̲ < 2(a − c̲)/5`; nor for almost-drastic innovations, by continuity of the profits
  in `c̄` at the drastic boundary (`claim_10_8_f_almost_drastic`, linear instance
  `claim_10_8_f_almost_drastic_linear`). Exercise 10.10 is proved to first order from Fréchet
  differentiability of industry profit at `(c̄, c̄)` and symmetry (`exercise_10_10`), with a
  linear Cournot instance.
* **Welfare** (p. 413). Privately desirable licensing is socially desirable when output does not
  fall (`claim_10_8_g`); the converse fails (`claim_10_8_g_converse`, linear Cournot); footnote
  55's derivative is the left derivative at `c₂ = pᵐ(c₁)` (`footnote_10_55`, with instance).
* **Ex ante licensing** (§10.8.3) in present-value units (`claim_10_8_i`); research joint
  ventures (§10.8.4): the Bertrand ancillary-restraint example (`claim_10_8_k`) and footnote 56
  (`footnote_10_56`).

Departures (see the corrections file): the participation constraint uses the old-technology
option `min(c̲ + R, c̄)`; the auction of §10.8.2.1 is represented by the bidders' common
willingness to pay; "almost-drastic" and Exercise 10.10 are made precise as above; footnote 55
shows that licensing can be socially undesirable, not the converse stated in the text.
-/

namespace TIO.ResearchDevelopment

/-! ### §10.8.2.1 Drastic innovation: two-part tariffs (p. 411) -/

/-- The licensee's effective unit cost under royalty `R`: `min(c̲ + R, c̄)` (it may keep using
the old technology, available to all at `c̄`). -/
noncomputable def licEffCost (cl ch R : ℝ) : ℝ := min (cl + R) ch

/-- The licensee's profit flow net of the fixed fee under the contract `(A, R)`:
`Πᵐ(min(c̲ + R, c̄)) − A`. -/
noncomputable def licLicensee (D pm : ℝ → ℝ) (cl ch A R : ℝ) : ℝ :=
  viMonoProfit D pm (licEffCost cl ch R) - A

/-- The licensor's revenue flow under `(A, R)`: `A + R qᵐ(c̲ + R)` when the licensee uses the
new technology (`c̲ + R ≤ c̄`), `A` otherwise. -/
noncomputable def licLicensor (D pm : ℝ → ℝ) (cl ch A R : ℝ) : ℝ :=
  if cl + R ≤ ch then A + R * D (pm (cl + R)) else A

/-- The licensee accepts `(A, R)`: its profit is at least `Πᵐ(c̄)` (old technology). -/
def LicAccepts (D pm : ℝ → ℝ) (cl ch A R : ℝ) : Prop :=
  viMonoProfit D pm ch ≤ licLicensee D pm cl ch A R

/-- `(A, R)` is an optimal licensing contract: accepted, and no accepted contract gives the
licensor more revenue. -/
def LicOptimal (D pm : ℝ → ℝ) (cl ch A R : ℝ) : Prop :=
  LicAccepts D pm cl ch A R ∧
    ∀ A' R', LicAccepts D pm cl ch A' R' → licLicensor D pm cl ch A' R' ≤ licLicensor D pm cl ch A R

/-- With the new technology in use, the licensor's revenue under an accepted contract is at
most `(pᵐ(c̲ + R) − c̲)D(pᵐ(c̲ + R)) − Πᵐ(c̄)` (the integrated profit at the distorted price). -/
theorem lic_rev_le_new {D pm : ℝ → ℝ} {cl ch A R : ℝ} (h : cl + R ≤ ch)
    (hacc : LicAccepts D pm cl ch A R) :
    licLicensor D pm cl ch A R ≤
      (pm (cl + R) - cl) * D (pm (cl + R)) - viMonoProfit D pm ch := by
  unfold LicAccepts licLicensee licEffCost at hacc
  rw [min_eq_left h] at hacc
  unfold licLicensor viMonoProfit at *
  simp only [h, ↓reduceIte]
  linarith

/-- With the old technology in use, an accepted contract gives the licensor `A ≤ 0`. -/
theorem lic_rev_le_old {D pm : ℝ → ℝ} {cl ch A R : ℝ} (h : ¬ cl + R ≤ ch)
    (hacc : LicAccepts D pm cl ch A R) : licLicensor D pm cl ch A R ≤ 0 := by
  unfold LicAccepts licLicensee licEffCost at hacc
  rw [min_eq_right (le_of_lt (not_le.1 h))] at hacc
  unfold licLicensor
  simp only [h, ↓reduceIte]
  linarith

/-- The licensor's revenue under any accepted contract is at most `Πᵐ(c̲) − Πᵐ(c̄)`. -/
theorem lic_rev_le {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch)
    (hnn : 0 ≤ D (pm ch)) {A R : ℝ} (hacc : LicAccepts D pm cl ch A R) :
    licLicensor D pm cl ch A R ≤ viMonoProfit D pm cl - viMonoProfit D pm ch := by
  by_cases h : cl + R ≤ ch
  · have h1 := lic_rev_le_new h hacc
    have h2 := hm cl (pm (cl + R))
    unfold viMonoProfit at *
    linarith
  · have h1 := lic_rev_le_old h hacc
    have h2 := vi_monoProfit_anti hm hle hnn
    linarith

/-- The contract `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` is accepted (with equality) and gives the
licensor `Πᵐ(c̲) − Πᵐ(c̄)`. -/
theorem lic_star {D pm : ℝ → ℝ} {cl ch : ℝ} (hle : cl ≤ ch) :
    licLicensee D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 =
        viMonoProfit D pm ch ∧
      licLicensor D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 =
        viMonoProfit D pm cl - viMonoProfit D pm ch := by
  have h : cl + 0 ≤ ch := by linarith
  refine ⟨?_, ?_⟩
  · unfold licLicensee licEffCost
    rw [min_eq_left h, add_zero]
    ring
  · unfold licLicensor
    simp only [zero_mul, add_zero, ite_self]

/-- **Claim** (Tirole, §10.8.2.1, p. 411). A firm specialising in R&D licenses a process
innovation `c̲ ≤ c̄` to a monopoly manufacturer with a two-part tariff `A + Rq`. The optimal
licensing contract is `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}`: it is accepted, and it maximises the
licensor's revenue over ALL contracts `(A, R)` satisfying the participation constraint
`Πᵐ(min(c̲ + R, c̄)) − A ≥ Πᵐ(c̄)` (the licensee may keep the old technology). Hypotheses:
`pᵐ` is a monopoly price function and `D(pᵐ(c̄)) ≥ 0`. -/
theorem claim_10_8_a {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch)
    (hnn : 0 ≤ D (pm ch)) :
    LicOptimal D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 ∧
      licLicensor D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 =
        viMonoProfit D pm cl - viMonoProfit D pm ch := by
  obtain ⟨h1, h2⟩ := lic_star (D := D) (pm := pm) hle
  refine ⟨⟨by unfold LicAccepts; rw [h1], fun A' R' hacc => ?_⟩, h2⟩
  rw [h2]
  exact lic_rev_le hm hle hnn hacc

/-- **Exercise 10.9** (Tirole, p. 411; Answer p. 418). The optimal licensing contract includes
`R = 0`. Precisely: `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` is optimal (`claim_10_8_a`), and if moreover
`pᵐ(c̲)` is the unique maximiser of `(p − c̲)D(p)`, `R ↦ pᵐ(c̲ + R)` takes the value `pᵐ(c̲)` only
at `R = 0`, and the innovation is valuable (`Πᵐ(c̄) < Πᵐ(c̲)`), then EVERY optimal contract has
`R = 0` and `A = Πᵐ(c̲) − Πᵐ(c̄)`. -/
theorem exercise_10_9 {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch)
    (hnn : 0 ≤ D (pm ch)) :
    LicOptimal D pm cl ch (viMonoProfit D pm cl - viMonoProfit D pm ch) 0 ∧
      ((∀ p, (p - cl) * D p = viMonoProfit D pm cl → p = pm cl) →
        (∀ R, pm (cl + R) = pm cl → R = 0) →
        viMonoProfit D pm ch < viMonoProfit D pm cl →
        ∀ A R, LicOptimal D pm cl ch A R →
          R = 0 ∧ A = viMonoProfit D pm cl - viMonoProfit D pm ch) := by
  refine ⟨(claim_10_8_a hm hle hnn).1, fun hU hinj hgain A R hopt => ?_⟩
  have hge := hopt.2 _ 0 (claim_10_8_a hm hle hnn).1.1
  rw [(lic_star (D := D) (pm := pm) hle).2] at hge
  by_cases h : cl + R ≤ ch
  · have h1 := lic_rev_le_new h hopt.1
    have h2 := hm cl (pm (cl + R))
    have heq : (pm (cl + R) - cl) * D (pm (cl + R)) = viMonoProfit D pm cl := by
      unfold viMonoProfit at *
      linarith
    have hR : R = 0 := hinj R (hU _ heq)
    subst hR
    refine ⟨rfl, ?_⟩
    have hacc := hopt.1
    unfold LicAccepts licLicensee licEffCost at hacc
    rw [min_eq_left h, add_zero] at hacc
    unfold licLicensor at hge
    simp only [zero_mul, add_zero, ite_self] at hge
    linarith
  · have := lic_rev_le_old h hopt.1
    linarith

/-- Linear instance of the hypotheses of `exercise_10_9`: `D(p) = a − bp`, `b > 0`,
`c̲ < c̄`, `a > bc̄`. -/
theorem exercise_10_9_instance {a b cl ch : ℝ} (hb : 0 < b) (hlt : cl < ch) (hA : b * ch < a) :
    IsMonoPriceFn (viLinD a b) (viLinPm a b) ∧ 0 ≤ viLinD a b (viLinPm a b ch) ∧
      (∀ p, (p - cl) * viLinD a b p = viMonoProfit (viLinD a b) (viLinPm a b) cl →
        p = viLinPm a b cl) ∧
      (∀ R, viLinPm a b (cl + R) = viLinPm a b cl → R = 0) ∧
      viMonoProfit (viLinD a b) (viLinPm a b) ch < viMonoProfit (viLinD a b) (viLinPm a b) cl := by
  obtain ⟨hm, hprof⟩ := vi_lin_isMonoPriceFn (a := a) hb
  refine ⟨hm, ?_, fun p hp => ?_, fun R hR => ?_, ?_⟩
  · unfold viLinD viLinPm
    rw [mul_div_assoc', sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hprof] at hp
    have key : (p - cl) * viLinD a b p =
        (a - b * cl) ^ 2 / (4 * b) - b * (p - viLinPm a b cl) ^ 2 := by
      unfold viLinD viLinPm; field_simp; ring
    rw [key] at hp
    have h0 : b * (p - viLinPm a b cl) ^ 2 = 0 := by linarith
    have : (p - viLinPm a b cl) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hb.ne'
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · unfold viLinPm at hR
    rw [div_left_inj' (by positivity)] at hR
    have : b * R = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb.ne'
    · exact h
  · rw [hprof, hprof]
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_left hlt hb]

/-- **Claim** (Tirole, §10.8.2.1, p. 411), the bilateral-monopoly remark, with the Answer to
Exercise 10.9 (p. 418). For a contract under which the new technology is used
(`c̲ + R ≤ c̄`), the two firms' total profit `licensor + licensee` is
`(pᵐ(c̲ + R) − c̲)D(pᵐ(c̲ + R))`, whatever `A`; it is at most `Πᵐ(c̲)` and equals `Πᵐ(c̲)`, the
vertically integrated profit, at `R = 0`. With `R = 0` every fee
`A ∈ [0, Πᵐ(c̲) − Πᵐ(c̄)]` gives the licensor at least `0` and the licensee at least `Πᵐ(c̄)`:
haggling is over `A`, not `R`. -/
theorem claim_10_8_b {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl ch : ℝ} (hle : cl ≤ ch) :
    (∀ A R, cl + R ≤ ch →
      licLicensor D pm cl ch A R + licLicensee D pm cl ch A R =
          (pm (cl + R) - cl) * D (pm (cl + R)) ∧
        licLicensor D pm cl ch A R + licLicensee D pm cl ch A R ≤ viMonoProfit D pm cl) ∧
      (∀ A, licLicensor D pm cl ch A 0 + licLicensee D pm cl ch A 0 = viMonoProfit D pm cl) ∧
      ∀ A, 0 ≤ A → A ≤ viMonoProfit D pm cl - viMonoProfit D pm ch →
        0 ≤ licLicensor D pm cl ch A 0 ∧ LicAccepts D pm cl ch A 0 := by
  have hsum : ∀ A R, cl + R ≤ ch → licLicensor D pm cl ch A R + licLicensee D pm cl ch A R =
      (pm (cl + R) - cl) * D (pm (cl + R)) := fun A R h => by
    unfold licLicensor licLicensee licEffCost viMonoProfit
    rw [min_eq_left h]
    simp only [h, ↓reduceIte]
    ring
  have h0 : cl + 0 ≤ ch := by linarith
  refine ⟨fun A R h => ⟨hsum A R h, by rw [hsum A R h]; exact hm cl _⟩, fun A => ?_,
    fun A hA0 hA1 => ⟨?_, ?_⟩⟩
  · rw [hsum A 0 h0, add_zero]; rfl
  · unfold licLicensor; simp only [zero_mul, add_zero, ite_self]; exact hA0
  · unfold LicAccepts licLicensee licEffCost
    rw [min_eq_left h0, add_zero]
    linarith

/-- **Claim** (Tirole, §10.8.2.1, p. 412). The value of the patent for the R&D firm is `A` per
unit of time, i.e. `∫₀^∞ e^{−rt}A dt = A/r`. If the licensor appropriates the whole surplus
`A = Πᵐ(c̲) − Πᵐ(c̄)`, this is `Vᵐ`, the incentive of a firm merged with the manufacturer
(§10.1.2); if the manufacturer captures part of it (`A < Πᵐ(c̲) − Πᵐ(c̄)`), the incentive is
strictly smaller. -/
theorem claim_10_8_c {r : ℝ} (hr : 0 < r) (D pm : ℝ → ℝ) (cl ch : ℝ) :
    TIO.EntryAccommodationExit.pvTail r 0 (viMonoProfit D pm cl - viMonoProfit D pm ch) =
        viValueMonopoly r D pm cl ch ∧
      ∀ A, A < viMonoProfit D pm cl - viMonoProfit D pm ch →
        TIO.EntryAccommodationExit.pvTail r 0 A < viValueMonopoly r D pm cl ch := by
  refine ⟨vi_pvTail_zero hr _, fun A hA => ?_⟩
  rw [vi_pvTail_zero hr, viValueMonopoly]
  exact div_lt_div_of_pos_right hA hr

/-! ### §10.8.2.1 Drastic innovation, several manufacturers (p. 412) -/

/-- Industry profit (licensor plus manufacturers, royalties and fees being transfers) when the
market price is `p` and manufacturer `i` produces `qᵢ` at unit cost `cᵢ`:
`p D(p) − Σ cᵢqᵢ` with `Σ qᵢ = D(p)`. -/
noncomputable def licIndustry {ι : Type*} (s : Finset ι) (D : ℝ → ℝ) (p : ℝ) (q c : ι → ℝ) : ℝ :=
  p * D p - ∑ i ∈ s, c i * q i

/-- The upper bound on industry profit (Tirole, p. 412): whatever the licensing configuration,
if every unit is produced at a cost at least `c̲`, industry profit is at most `Πᵐ(c̲)`. -/
theorem lic_industry_le {ι : Type*} (s : Finset ι) {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm)
    {cl p : ℝ} {q c : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) (hc : ∀ i ∈ s, cl ≤ c i)
    (hsum : ∑ i ∈ s, q i = D p) : licIndustry s D p q c ≤ viMonoProfit D pm cl := by
  have h1 : cl * D p ≤ ∑ i ∈ s, c i * q i := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (hq i hi)
  have h2 := hm cl p
  unfold licIndustry viMonoProfit
  nlinarith

open TIO.ShortRunPriceCompetition MWG.MarketPower in
/-- **Claim** (Tirole, §10.8.2.1, p. 412), a drastic innovation (`pᵐ(c̲) ≤ c̄`) and `n > 1`
manufacturers at `c̄` competing in prices. (i) The specialised firm's profit is bounded by
`Πᵐ(c̲)`: industry profit is at most `Πᵐ(c̲)` in every licensing configuration. (ii) Before
the transfer two Bertrand manufacturers at `c̄` earn `0` (Ch 5's Bertrand paradox). (iii) After an
exclusive transfer at `R = 0` the licensee prices at `pᵐ(c̲)` and earns `Πᵐ(c̲)`, the rival `0`
(a Bertrand equilibrium for every rival price `p₂ > pᵐ(c̲)`, `p₂ ≥ c̄`): each manufacturer's
willingness to pay is `Πᵐ(c̲) − 0`, which an auction among them extracts, so the exclusive
transfer attains the bound. (iv) Licensing two manufacturers at `R = 0` gives the unique
Bertrand equilibrium price `c̲` and zero profit: the rent is dissipated. -/
theorem claim_10_8_d {D pm : ℝ → ℝ} (hT : IsTiroleDemand D) (hm : IsMonoPriceFn D pm)
    {cl ch : ℝ} (hdr : IsDrastic pm cl ch) (hDh : 0 < D ch) (hDl : 0 < D cl) :
    (∀ (s : Finset (Fin 2)) (p : ℝ) (q c : Fin 2 → ℝ), (∀ i ∈ s, 0 ≤ q i) →
        (∀ i ∈ s, cl ≤ c i) → ∑ i ∈ s, q i = D p → licIndustry s D p q c ≤ viMonoProfit D pm cl) ∧
      (IsBertrandEqm D ch ch ch ch ∧ mbProfit D ch ch ch = 0) ∧
      (∀ p₂, pm cl < p₂ → ch ≤ p₂ → IsBertrandEqm D cl ch (pm cl) p₂ ∧
        mbProfit D cl (pm cl) p₂ = viMonoProfit D pm cl ∧ mbProfit D ch p₂ (pm cl) = 0) ∧
      (IsBertrandEqm D cl cl cl cl ∧ (∀ p₁ p₂, IsBertrandEqm D cl cl p₁ p₂ → p₁ = cl ∧ p₂ = cl) ∧
        mbProfit D cl cl cl + mbProfit D cl cl cl = 0) := by
  obtain ⟨e1, -, e2⟩ := claim_5_1_c hT hDh
  obtain ⟨f1, f2, f3⟩ := claim_5_1_c hT hDl
  refine ⟨fun s p q c hq hc hs => lic_industry_le s hm hq hc hs, ⟨e1, e2⟩,
    fun p₂ h1 h2 => (exercise_5_1_iv_drastic hT (hm cl) hdr).1 p₂ h1 h2, f1, f2, by rw [f3]; ring⟩

/-! ### §10.8.2.2 Nondrastic innovation: royalties under Cournot (p. 412) -/

/-- The licensor's payoff in the Cournot duopoly when it licenses at the per-unit royalty `R`:
its own Cournot profit plus the royalty income `R q₂`. -/
def licRoyaltyPay (P C₁ : ℝ → ℝ) (R q₁ q₂ : ℝ) : ℝ :=
  TIO.ShortRunPriceCompetition.courProfit P C₁ q₁ q₂ + R * q₂

open TIO.ShortRunPriceCompetition in
/-- A Cournot equilibrium of the royalty-licensing market: the licensor's output maximises its
payoff including royalties (among nonnegative outputs), and the licensee's output is a Cournot
best response for its cost `C₂`, which includes the royalty. -/
def IsLicRoyaltyEqm (P C₁ C₂ : ℝ → ℝ) (R q₁ q₂ : ℝ) : Prop :=
  (0 ≤ q₁ ∧ ∀ y, 0 ≤ y → licRoyaltyPay P C₁ R y q₂ ≤ licRoyaltyPay P C₁ R q₁ q₂) ∧
    IsCourBR P C₂ q₁ q₂

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 412). Cournot duopoly, any inverse demand `P`; the patent
holder (firm 1) has unit cost `c̲`, the rival `c̄`. Licensing the technology at the royalty
`R = c̄ − c̲` (no fixed fee) leaves the licensee's marginal cost `c̲ + R = c̄` unchanged; since the
royalty income `R q₂` does not depend on the licensor's own output, the Cournot equilibria with
licensing are exactly those without; the licensee's profit is unchanged and the licensor's rises
by `(c̄ − c̲)q₂`, strictly when `c̲ < c̄` and the licensee produces. So a licensing contract
Pareto-dominates no licensing. -/
theorem claim_10_8_e (P : ℝ → ℝ) (cl ch q₁ q₂ : ℝ) :
    (IsLicRoyaltyEqm P (fun x => cl * x) (fun x => (cl + (ch - cl)) * x) (ch - cl) q₁ q₂ ↔
      IsCourEqm P (fun x => cl * x) (fun x => ch * x) q₁ q₂) ∧
    licRoyaltyPay P (fun x => cl * x) (ch - cl) q₁ q₂ =
      courProfit P (fun x => cl * x) q₁ q₂ + (ch - cl) * q₂ ∧
    courProfit P (fun x => (cl + (ch - cl)) * x) q₂ q₁ = courProfit P (fun x => ch * x) q₂ q₁ ∧
    (cl < ch → 0 < q₂ → courProfit P (fun x => cl * x) q₁ q₂ <
      licRoyaltyPay P (fun x => cl * x) (ch - cl) q₁ q₂) := by
  have hC : (fun x : ℝ => (cl + (ch - cl)) * x) = fun x => ch * x := by funext x; ring
  rw [hC]
  refine ⟨?_, rfl, rfl, fun h1 h2 => ?_⟩
  · unfold IsLicRoyaltyEqm licRoyaltyPay IsCourEqm IsCourBR
    constructor
    · rintro ⟨⟨h0, h⟩, h'⟩
      exact ⟨⟨h0, fun y hy => by linarith [h y hy]⟩, h'⟩
    · rintro ⟨⟨h0, h⟩, h'⟩
      exact ⟨⟨h0, fun y hy => by linarith [h y hy]⟩, h'⟩
  · unfold licRoyaltyPay
    nlinarith [mul_pos (sub_pos.2 h1) h2]

open TIO.ShortRunPriceCompetition in
/-- Linear instance of `claim_10_8_e`: `P = a − Q`, a nondrastic innovation
(`pᵐ(c̲) = (a + c̲)/2 > c̄`, i.e. `a − 2c̄ + c̲ > 0`). The Cournot equilibrium
`((a − 2c̲ + c̄)/3, (a − 2c̄ + c̲)/3)` (Ch 8's `pp_cournot_lin`) is the licensing equilibrium, the
licensee produces a positive amount and the licensor strictly gains. -/
theorem claim_10_8_e_linear {a cl ch : ℝ} (hlt : cl < ch) (hnd : 0 < a - 2 * ch + cl) :
    ¬ IsDrastic (viLinPm a 1) cl ch ∧
    IsLicRoyaltyEqm (fun Q => a - Q) (fun x => cl * x) (fun x => (cl + (ch - cl)) * x) (ch - cl)
        ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) ∧
      0 < (a - 2 * ch + cl) / 3 ∧
      courProfit (fun Q => a - Q) (fun x => cl * x) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3) <
        licRoyaltyPay (fun Q => a - Q) (fun x => cl * x) (ch - cl) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3) := by
  obtain ⟨heq, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl) (c₂ := ch)
    (by linarith) hnd.le
  have hq : 0 < (a - 2 * ch + cl) / 3 := by linarith
  have e := claim_10_8_e (fun Q => a - Q) cl ch ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3)
  refine ⟨fun h => ?_, e.1.2 heq, hq, e.2.2.2 hlt hq⟩
  unfold IsDrastic viLinPm at h
  rw [div_le_iff₀ (by norm_num)] at h
  linarith

/-! ### §10.8.2.2 Fixed-fee licensing (pp. 412-413) -/

/-- **Claim** (Tirole, §10.8.2.2, p. 412), Katz-Shapiro: with a fixed fee `F` only, licensing
moves the two firms from profits `(Π₁, Π₂)` to `(L₁ + F, L₂ − F)`. A fee making both weakly
better off exists iff industry profit does not fall, and one making both strictly better off
exists iff industry profit rises: franchising occurs iff it raises industry profit. -/
theorem claim_10_8_f {P1 P2 L1 L2 : ℝ} :
    ((∃ F, P1 ≤ L1 + F ∧ P2 ≤ L2 - F) ↔ P1 + P2 ≤ L1 + L2) ∧
      ((∃ F, P1 < L1 + F ∧ P2 < L2 - F) ↔ P1 + P2 < L1 + L2) :=
  ⟨⟨fun ⟨_, h1, h2⟩ => by linarith, fun _ => ⟨P1 - L1, by linarith, by linarith⟩⟩,
    ⟨fun ⟨_, h1, h2⟩ => by linarith,
      fun _ => ⟨(P1 - L1 + L2 - P2) / 2, by linarith, by linarith⟩⟩⟩

/-- **Claim** (Tirole, §10.8.2.2, p. 412), the drastic case: "licensing would reduce industry
profit". A patent-holding manufacturer at `c̲` facing a rival at `c̄ ≥ pᵐ(c̲)` earns `Πᵐ(c̲)`
(the rival `0`, `claim_10_8_d`); after licensing, whatever the market outcome (price `p`, outputs
`qᵢ ≥ 0` at costs `cᵢ ≥ c̲`), the two firms' profits sum to at most `Πᵐ(c̲)`, so no fixed fee makes
both strictly better off: the invention is not licensed. -/
theorem claim_10_8_f_drastic {D pm : ℝ → ℝ} (hm : IsMonoPriceFn D pm) {cl p : ℝ}
    {q c : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, cl ≤ c i) (hs : ∑ i, q i = D p)
    {L1 L2 : ℝ} (hL : L1 + L2 = licIndustry Finset.univ D p q c) :
    ¬ ∃ F, viMonoProfit D pm cl < L1 + F ∧ 0 < L2 - F := by
  rw [claim_10_8_f.2, add_zero, hL, not_lt]
  exact lic_industry_le Finset.univ hm (fun i _ => hq i) (fun i _ => hc i) hs

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 412), the drastic case in linear Cournot `P = a − Q`,
`c̲ < a`, `(a + c̲)/2 ≤ c̄`: without licensing the Cournot equilibrium is the monopoly
`((a − c̲)/2, 0)`; licensing at `c̲` gives `((a − c̲)/3, (a − c̲)/3)`, and industry profit falls
strictly, from `((a − c̲)/2)²` to `2((a − c̲)/3)²`. -/
theorem claim_10_8_f_drastic_linear {a cl ch : ℝ} (hcl : cl < a) (hdr : (a + cl) / 2 ≤ ch) :
    IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - cl) / 2) 0 ∧
      IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) ∧
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
          ((a - cl) / 3) <
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - cl) / 2) 0 := by
  obtain ⟨heq, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl) (c₂ := cl)
    (by linarith) (by linarith)
  have e2 : (a - 2 * cl + cl) / 3 = (a - cl) / 3 := by ring
  rw [e2] at heq
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨le_rfl, fun y hy => ?_⟩⟩, heq, ?_⟩
  · simp only [courProfit]
    nlinarith [sq_nonneg (y - (a - cl) / 2)]
  · simp only [courProfit]
    nlinarith [mul_nonneg hy (by linarith : (0 : ℝ) ≤ ch - (a + cl) / 2)]
  · simp only [courIndustry, courProfit]
    nlinarith [sq_pos_of_pos (sub_pos.2 hcl)]

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, pp. 412-413), nondrastic innovations in linear Cournot
`P = a − Q` with `c̲ ≤ c̄` and `a − 2c̄ + c̲ ≥ 0`. Fixed-fee licensing changes industry profit by
`(c̄ − c̲)(2(a − c̲) − 5(c̄ − c̲))/9`: it raises industry profit (licensing occurs, Katz-Shapiro's
"very similar costs") iff `0 < c̄ − c̲ < 2(a − c̲)/5`, and it lowers it for the almost-drastic
innovations `2(a − c̲)/5 < c̄ − c̲ ≤ (a − c̲)/2`. -/
theorem claim_10_8_f_linear {a cl ch : ℝ} (hle : cl ≤ ch) (hnd : 0 ≤ a - 2 * ch + cl) :
    IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
        ((a - 2 * ch + cl) / 3) ∧
      IsCourEqm (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) ∧
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
          ((a - cl) / 3) -
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
          ((a - 2 * ch + cl) / 3) = (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) / 9 ∧
      (0 < ch - cl → ch - cl < 2 * (a - cl) / 5 →
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
            ((a - 2 * ch + cl) / 3) <
          courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
            ((a - cl) / 3)) ∧
      (2 * (a - cl) / 5 < ch - cl →
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
            ((a - cl) / 3) <
          courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
            ((a - 2 * ch + cl) / 3)) := by
  obtain ⟨heq1, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl)
    (c₂ := ch) (by linarith) hnd
  obtain ⟨heq2, -, -⟩ := TIO.EntryAccommodationExit.pp_cournot_lin (a := a) (c₁ := cl)
    (c₂ := cl) (by linarith) (by linarith)
  have e2 : (a - 2 * cl + cl) / 3 = (a - cl) / 3 := by ring
  rw [e2] at heq2
  have hdiff : courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) -
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
        ((a - 2 * ch + cl) / 3) = (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) / 9 := by
    simp only [courIndustry, courProfit]; ring
  refine ⟨heq1, heq2, hdiff, fun h1 h2 => ?_, fun h => ?_⟩
  · have : 0 < (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) := mul_pos h1 (by linarith)
    linarith
  · have h0 : 0 < ch - cl := by linarith
    have : (ch - cl) * (2 * (a - cl) - 5 * (ch - cl)) < 0 := mul_neg_of_pos_of_neg h0 (by linarith)
    linarith

/-- **Claim** (Tirole, §10.8.2.2, p. 412), "also for almost-drastic innovations": a continuity
version for general demand. Let `Π₁(c̄), Π₂(c̄)` be the two firms' profits without licensing and
`L₁(c̄), L₂(c̄)` with licensing, as functions of the old cost `c̄`, continuous from the
nondrastic side (`c̄ ≤ c̄₀`) at the drastic boundary `c̄₀ = pᵐ(c̲)`, where licensing strictly
lowers industry profit (as in the drastic case, `claim_10_8_f_drastic_linear`). Then for all
`c̄ ≤ c̄₀` close enough to `c̄₀` licensing still strictly lowers industry profit, so no fixed fee
makes both firms even weakly better off: the innovation is not licensed. -/
theorem claim_10_8_f_almost_drastic {P1 P2 L1 L2 : ℝ → ℝ} {c0 : ℝ}
    (hP1 : ContinuousWithinAt P1 (Set.Iic c0) c0) (hP2 : ContinuousWithinAt P2 (Set.Iic c0) c0)
    (hL1 : ContinuousWithinAt L1 (Set.Iic c0) c0) (hL2 : ContinuousWithinAt L2 (Set.Iic c0) c0)
    (hstrict : L1 c0 + L2 c0 < P1 c0 + P2 c0) :
    ∀ᶠ ch in nhdsWithin c0 (Set.Iic c0), L1 ch + L2 ch < P1 ch + P2 ch ∧
      ¬ ∃ F, P1 ch ≤ L1 ch + F ∧ P2 ch ≤ L2 ch - F := by
  have hc : ContinuousWithinAt (fun ch => P1 ch + P2 ch - (L1 ch + L2 ch)) (Set.Iic c0) c0 :=
    (hP1.add hP2).sub (hL1.add hL2)
  have hev := Filter.Tendsto.eventually hc (lt_mem_nhds (sub_pos.2 hstrict))
  filter_upwards [hev] with ch h
  have h' : L1 ch + L2 ch < P1 ch + P2 ch := by linarith
  refine ⟨h', fun hF => ?_⟩
  have := claim_10_8_f.1.1 hF
  linarith

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 412), almost-drastic innovations in linear Cournot
`P = a − Q`, `c̲ < a`: the hypotheses of `claim_10_8_f_almost_drastic` hold at the drastic
boundary `c̄₀ = (a + c̲)/2` (interior Cournot profits without licensing, `((a − c̲)/3)²` each with
licensing; industry profit `(a − c̲)²/4 > 2(a − c̲)²/9` at `c̄₀`), so licensing does not occur for
`c̄ ≤ c̄₀` near `c̄₀`. In agreement with `claim_10_8_f_linear`, the one-sided neighbourhood
`(c̲ + 2(a − c̲)/5, c̄₀]` qualifies explicitly. -/
theorem claim_10_8_f_almost_drastic_linear {a cl : ℝ} (hcl : cl < a) :
    (∀ᶠ ch in nhdsWithin ((a + cl) / 2) (Set.Iic ((a + cl) / 2)),
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
          ((a - cl) / 3) <
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x)
          ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) ∧
      ¬ ∃ F, courProfit (fun Q => a - Q) (fun x => cl * x) ((a - 2 * cl + ch) / 3)
            ((a - 2 * ch + cl) / 3) ≤
          courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3) + F ∧
        courProfit (fun Q => a - Q) (fun x => ch * x) ((a - 2 * ch + cl) / 3)
            ((a - 2 * cl + ch) / 3) ≤
          courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3) - F) ∧
      Set.Ioc (cl + 2 * (a - cl) / 5) ((a + cl) / 2) ∈
        nhdsWithin ((a + cl) / 2) (Set.Iic ((a + cl) / 2)) ∧
      ∀ ch ∈ Set.Ioc (cl + 2 * (a - cl) / 5) ((a + cl) / 2),
        courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
            ((a - cl) / 3) <
          courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x)
            ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) := by
  have hcont : ∀ f : ℝ → ℝ, Continuous f →
      ContinuousWithinAt f (Set.Iic ((a + cl) / 2)) ((a + cl) / 2) :=
    fun f hf => hf.continuousWithinAt
  have hm := claim_10_8_f_almost_drastic (c0 := (a + cl) / 2)
    (P1 := fun ch => courProfit (fun Q => a - Q) (fun x => cl * x) ((a - 2 * cl + ch) / 3)
      ((a - 2 * ch + cl) / 3))
    (P2 := fun ch => courProfit (fun Q => a - Q) (fun x => ch * x) ((a - 2 * ch + cl) / 3)
      ((a - 2 * cl + ch) / 3))
    (L1 := fun _ => courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3))
    (L2 := fun _ => courProfit (fun Q => a - Q) (fun x => cl * x) ((a - cl) / 3) ((a - cl) / 3))
    (hcont _ (by unfold courProfit; fun_prop)) (hcont _ (by unfold courProfit; fun_prop))
    (hcont _ continuous_const) (hcont _ continuous_const) (by
      simp only [courProfit]
      nlinarith [sq_pos_of_pos (sub_pos.2 hcl)])
  refine ⟨hm, Ioc_mem_nhdsLE (by linarith), fun ch hch => ?_⟩
  exact (claim_10_8_f_linear (a := a) (cl := cl) (ch := ch) (by linarith [hch.1])
    (by linarith [hch.2])).2.2.2.2 (by linarith [hch.1])

/-! ### Exercise 10.10 (p. 413; Answer p. 418) -/

/-- The value of a continuous linear map `ℝ × ℝ → ℝ` in terms of its two partial values. -/
theorem lic_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Exercise 10.10** (Tirole, p. 413; Answer p. 418). Symmetric Cournot duopoly: firm `i`'s
equilibrium profit at costs `(c₁, c₂)` is `Πⁱ(c₁, c₂)`, with the symmetry
`Π²(c₁, c₂) = Π¹(c₂, c₁)`; industry profit `Π¹ + Π²` is (Fréchet) differentiable at `(c̄, c̄)`
with derivative `L`, and a small symmetric cost reduction raises industry profit:
`d/dc[Π¹(c, c) + Π²(c, c)] = L(1, 1) < 0`. Then (Answer) `∂/∂c₂[Π¹ + Π²] = L(0, 1) = L(1, 1)/2 < 0`,
and for every small `ε > 0`, after firm 1 innovates at `c̲ = c̄ − ε`, licensing (bringing firm
2's cost to `c̄ − ε`) strictly raises industry profit, so a fixed fee making both firms strictly
better off exists: licensing occurs. -/
theorem exercise_10_10 {prof1 prof2 : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ch : ℝ}
    (hsym : ∀ x y, prof2 (x, y) = prof1 (y, x))
    (hd : HasFDerivAt (fun z => prof1 z + prof2 z) L (ch, ch)) (hneg : L (1, 1) < 0) :
    L (0, 1) = L (1, 1) / 2 ∧ L (0, 1) < 0 ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        prof1 (ch - ε, ch) + prof2 (ch - ε, ch) < prof1 (ch - ε, ch - ε) + prof2 (ch - ε, ch - ε) ∧
        ∃ F, prof1 (ch - ε, ch) < prof1 (ch - ε, ch - ε) + F ∧
          prof2 (ch - ε, ch) < prof2 (ch - ε, ch - ε) - F := by
  set G : ℝ × ℝ → ℝ := fun z => prof1 z + prof2 z with hG
  have g1 : HasDerivAt (fun t : ℝ => (ch + t, ch)) ((1 : ℝ), (0 : ℝ)) 0 :=
    ((hasDerivAt_id' 0).const_add ch).prodMk (hasDerivAt_const 0 ch)
  have g2 : HasDerivAt (fun t : ℝ => (ch, ch + t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 ch).prodMk ((hasDerivAt_id' 0).const_add ch)
  have g3 : HasDerivAt (fun t : ℝ => (ch - t, ch - t)) ((-1 : ℝ), (-1 : ℝ)) 0 :=
    ((hasDerivAt_id' 0).const_sub ch).prodMk ((hasDerivAt_id' 0).const_sub ch)
  have g4 : HasDerivAt (fun t : ℝ => (ch - t, ch)) ((-1 : ℝ), (0 : ℝ)) 0 :=
    ((hasDerivAt_id' 0).const_sub ch).prodMk (hasDerivAt_const 0 ch)
  have d1 := hd.comp_hasDerivAt_of_eq 0 g1 (by simp)
  have d2 := hd.comp_hasDerivAt_of_eq 0 g2 (by simp)
  have d3 := hd.comp_hasDerivAt_of_eq 0 g3 (by simp)
  have d4 := hd.comp_hasDerivAt_of_eq 0 g4 (by simp)
  have hfun : (G ∘ fun t : ℝ => (ch + t, ch)) = G ∘ fun t : ℝ => (ch, ch + t) := by
    funext t
    simp only [Function.comp_apply, hG, hsym]
    ring
  rw [hfun] at d1
  have h10 : L (1, 0) = L (0, 1) := d1.unique d2
  have h11 := lic_clm_apply L 1 1
  have hhalf : L (0, 1) = L (1, 1) / 2 := by linarith
  have hneg01 : L (0, 1) < 0 := by linarith
  refine ⟨hhalf, hneg01, ?_⟩
  have hh := d3.sub d4
  have hpos : 0 < L (-1, -1) - L (-1, 0) := by
    rw [lic_clm_apply L (-1) (-1), lic_clm_apply L (-1) 0]
    linarith
  rw [hasDerivAt_iff_tendsto_slope] at hh
  have hev := hh.eventually (lt_mem_nhds hpos)
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt ht
  have hev' := nhdsWithin_mono (0 : ℝ) hsub hev
  filter_upwards [hev', self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field] at ht
  simp only [Pi.sub_apply, Function.comp_apply, hG, sub_zero, sub_self] at ht
  have ht0' : (0 : ℝ) < t := ht0
  have hgt : prof1 (ch - t, ch) + prof2 (ch - t, ch) <
      prof1 (ch - t, ch - t) + prof2 (ch - t, ch - t) := by
    have := (div_pos_iff_of_pos_right ht0').1 ht
    linarith
  exact ⟨hgt, claim_10_8_f.2.2 hgt⟩

/-- Linear Cournot equilibrium profit of firm 1 at costs `z = (c₁, c₂)`, `P = a − Q`, interior
region: `((a − 2c₁ + c₂)/3)²`. -/
noncomputable def licLinProf1 (a : ℝ) (z : ℝ × ℝ) : ℝ := ((a - 2 * z.1 + z.2) / 3) ^ 2

/-- Linear Cournot equilibrium profit of firm 2 at costs `z = (c₁, c₂)`: `((a − 2c₂ + c₁)/3)²`. -/
noncomputable def licLinProf2 (a : ℝ) (z : ℝ × ℝ) : ℝ := ((a - 2 * z.2 + z.1) / 3) ^ 2

open TIO.ShortRunPriceCompetition in
/-- Instance of the hypotheses of `exercise_10_10`: linear Cournot `P = a − Q` with `a > c̄`.
On the region `a − 2cᵢ + cⱼ ≥ 0` the Cournot equilibrium profits are `licLinProf1`,
`licLinProf2` (Ch 8's `pp_cournot_lin`); they satisfy the symmetry, industry profit is
differentiable at `(c̄, c̄)` and `d/dc[Π¹(c, c) + Π²(c, c)] = −4(a − c̄)/9 < 0`. -/
theorem exercise_10_10_instance {a ch : ℝ} (hA : ch < a) :
    (∀ c₁ c₂, 0 ≤ a - 2 * c₁ + c₂ → 0 ≤ a - 2 * c₂ + c₁ →
      IsCourEqm (fun Q => a - Q) (fun q => c₁ * q) (fun q => c₂ * q) ((a - 2 * c₁ + c₂) / 3)
          ((a - 2 * c₂ + c₁) / 3) ∧
        courProfit (fun Q => a - Q) (fun q => c₁ * q) ((a - 2 * c₁ + c₂) / 3)
          ((a - 2 * c₂ + c₁) / 3) = licLinProf1 a (c₁, c₂) ∧
        courProfit (fun Q => a - Q) (fun q => c₂ * q) ((a - 2 * c₂ + c₁) / 3)
          ((a - 2 * c₁ + c₂) / 3) = licLinProf2 a (c₁, c₂)) ∧
      (∀ x y, licLinProf2 a (x, y) = licLinProf1 a (y, x)) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun z => licLinProf1 a z + licLinProf2 a z) L (ch, ch) ∧
        L (1, 1) = -4 * (a - ch) / 9 ∧ L (1, 1) < 0 := by
  refine ⟨fun c₁ c₂ h1 h2 => TIO.EntryAccommodationExit.pp_cournot_lin h1 h2,
    fun _ _ => rfl, ?_⟩
  set G : ℝ × ℝ → ℝ := fun z => licLinProf1 a z + licLinProf2 a z with hG
  have hdiff : DifferentiableAt ℝ G (ch, ch) := by
    rw [hG]; unfold licLinProf1 licLinProf2; fun_prop
  have hval : fderiv ℝ G (ch, ch) (1, 1) = -4 * (a - ch) / 9 := by
    have g : HasDerivAt (fun t : ℝ => (ch + t, ch + t)) ((1 : ℝ), (1 : ℝ)) 0 :=
      ((hasDerivAt_id' 0).const_add ch).prodMk ((hasDerivAt_id' 0).const_add ch)
    have d1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 g (by simp)
    have hfun : (G ∘ fun t : ℝ => (ch + t, ch + t)) = fun t => 2 * (((a - ch) - t) / 3) ^ 2 := by
      funext t
      simp only [Function.comp_apply, hG, licLinProf1, licLinProf2]
      ring
    rw [hfun] at d1
    have d2 : HasDerivAt (fun t : ℝ => 2 * (((a - ch) - t) / 3) ^ 2)
        (2 * ((2 : ℕ) * (((a - ch) - 0) / 3) ^ (2 - 1) * (-1 / 3))) 0 :=
      ((((hasDerivAt_id' 0).const_sub (a - ch)).div_const 3).pow 2).const_mul 2 |>.congr_deriv
        (by ring)
    rw [d1.unique d2]
    norm_num
    ring
  refine ⟨fderiv ℝ G (ch, ch), hdiff.hasFDerivAt, hval, ?_⟩
  rw [hval]
  linarith

/-- `exercise_10_10` applied to the linear Cournot instance: for small `ε > 0`, licensing the
innovation `c̄ − ε` to the rival strictly raises industry profit and a fixed fee makes both
firms strictly better off. -/
theorem exercise_10_10_linear {a ch : ℝ} (hA : ch < a) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      licLinProf1 a (ch - ε, ch) + licLinProf2 a (ch - ε, ch) <
          licLinProf1 a (ch - ε, ch - ε) + licLinProf2 a (ch - ε, ch - ε) ∧
        ∃ F, licLinProf1 a (ch - ε, ch) < licLinProf1 a (ch - ε, ch - ε) + F ∧
          licLinProf2 a (ch - ε, ch) < licLinProf2 a (ch - ε, ch - ε) - F := by
  obtain ⟨-, hsym, L, hL, -, hneg⟩ := exercise_10_10_instance hA
  exact (exercise_10_10 hsym hL hneg).2.2

/-! ### Social desirability of licensing (p. 413) -/

/-- Total surplus with outputs `q₁`, `q₂` at unit costs `c₁`, `c₂` and inverse demand `P`:
`∫₀^{q₁+q₂} P(Q) dQ − c₁q₁ − c₂q₂` (fees and royalties are transfers). -/
noncomputable def licWelfare (P : ℝ → ℝ) (q₁ q₂ c₁ c₂ : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(q₁ + q₂), P x) - c₁ * q₁ - c₂ * q₂

/-- Consumer surplus at total output `Q`: `∫₀^Q P − Q P(Q)`. -/
noncomputable def licCS (P : ℝ → ℝ) (Q : ℝ) : ℝ := (∫ x in (0 : ℝ)..Q, P x) - Q * P Q

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 413), Katz-Shapiro. (i) Welfare is consumer surplus plus
industry profit. (ii) With a nonincreasing inverse demand, consumer surplus does not fall when
total output grows. (iii) Hence if licensing is privately desirable (industry profit does not
fall, resp. rises) and industry output does not fall, welfare does not fall (resp. rises). -/
theorem claim_10_8_g {P : ℝ → ℝ} (hP : Antitone P) :
    (∀ q₁ q₂ c₁ c₂, licWelfare P q₁ q₂ c₁ c₂ = licCS P (q₁ + q₂) +
        courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂) ∧
      (∀ Q Q', 0 ≤ Q → Q ≤ Q' → licCS P Q ≤ licCS P Q') ∧
      ∀ q₁ q₂ c₁ c₂ q₁' q₂' c₁' c₂', 0 ≤ q₁ + q₂ → q₁ + q₂ ≤ q₁' + q₂' →
        (courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂ ≤
            courIndustry P (fun x => c₁' * x) (fun x => c₂' * x) q₁' q₂' →
          licWelfare P q₁ q₂ c₁ c₂ ≤ licWelfare P q₁' q₂' c₁' c₂') ∧
        (courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂ <
            courIndustry P (fun x => c₁' * x) (fun x => c₂' * x) q₁' q₂' →
          licWelfare P q₁ q₂ c₁ c₂ < licWelfare P q₁' q₂' c₁' c₂') := by
  have hdec : ∀ q₁ q₂ c₁ c₂, licWelfare P q₁ q₂ c₁ c₂ = licCS P (q₁ + q₂) +
      courIndustry P (fun x => c₁ * x) (fun x => c₂ * x) q₁ q₂ := fun q₁ q₂ c₁ c₂ => by
    simp only [licWelfare, licCS, courIndustry, courProfit]
    rw [add_comm q₂ q₁]
    ring
  have hcs : ∀ Q Q', 0 ≤ Q → Q ≤ Q' → licCS P Q ≤ licCS P Q' := fun Q Q' h0 hle => by
    have h1 := intervalIntegral.integral_mono_on hle (vi_iic Q Q' (P Q'))
      (hP.intervalIntegrable (a := Q) (b := Q')) (fun x hx => hP hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := Q))
      (hP.intervalIntegrable (μ := MeasureTheory.volume) (a := Q) (b := Q'))
    have h3 : P Q' ≤ P Q := hP hle
    unfold licCS
    nlinarith
  refine ⟨hdec, hcs, fun q₁ q₂ c₁ c₂ q₁' q₂' c₁' c₂' h0 hQ => ⟨fun hI => ?_, fun hI => ?_⟩⟩
  · rw [hdec, hdec]; linarith [hcs _ _ h0 hQ]
  · rw [hdec, hdec]; linarith [hcs _ _ h0 hQ]

/-- Welfare in linear Cournot `P = a − Q`: `a(q₁ + q₂) − (q₁ + q₂)²/2 − c₁q₁ − c₂q₂`. -/
theorem lic_lin_welfare (a q₁ q₂ c₁ c₂ : ℝ) :
    licWelfare (fun Q => a - Q) q₁ q₂ c₁ c₂ =
      a * (q₁ + q₂) - (q₁ + q₂) ^ 2 / 2 - c₁ * q₁ - c₂ * q₂ := by
  have := vi_lin_integral a 1 0 (q₁ + q₂)
  unfold viLinD at this
  simp only [one_mul] at this
  unfold licWelfare
  rw [this]
  ring

open TIO.ShortRunPriceCompetition in
/-- **Claim** (Tirole, §10.8.2.2, p. 413): "the converse does not hold; socially desirable
licensing may not occur". Linear Cournot `P = a − Q`, almost-drastic innovation
`2(a − c̲)/5 < c̄ − c̲` with `a − 2c̄ + c̲ ≥ 0`: fixed-fee licensing strictly lowers industry
profit (so it does not occur, `claim_10_8_f`), but strictly raises welfare, by
`(c̄ − c̲)(8(a − c̲) − 11(c̄ − c̲))/18`. -/
theorem claim_10_8_g_converse {a cl ch : ℝ} (hd : 2 * (a - cl) / 5 < ch - cl)
    (hnd : 0 ≤ a - 2 * ch + cl) :
    courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => cl * x) ((a - cl) / 3)
        ((a - cl) / 3) <
      courIndustry (fun Q => a - Q) (fun x => cl * x) (fun x => ch * x) ((a - 2 * cl + ch) / 3)
        ((a - 2 * ch + cl) / 3) ∧
    licWelfare (fun Q => a - Q) ((a - cl) / 3) ((a - cl) / 3) cl cl -
        licWelfare (fun Q => a - Q) ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) cl ch =
      (ch - cl) * (8 * (a - cl) - 11 * (ch - cl)) / 18 ∧
    licWelfare (fun Q => a - Q) ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) cl ch <
      licWelfare (fun Q => a - Q) ((a - cl) / 3) ((a - cl) / 3) cl cl := by
  have hpos : 0 < ch - cl := by linarith
  obtain ⟨-, -, -, -, hlow⟩ := claim_10_8_f_linear (a := a) (cl := cl) (ch := ch) (by linarith) hnd
  have hw : licWelfare (fun Q => a - Q) ((a - cl) / 3) ((a - cl) / 3) cl cl -
      licWelfare (fun Q => a - Q) ((a - 2 * cl + ch) / 3) ((a - 2 * ch + cl) / 3) cl ch =
      (ch - cl) * (8 * (a - cl) - 11 * (ch - cl)) / 18 := by
    rw [lic_lin_welfare, lic_lin_welfare]; ring
  refine ⟨hlow hd, hw, ?_⟩
  have : 0 < (ch - cl) * (8 * (a - cl) - 11 * (ch - cl)) := mul_pos hpos (by linarith)
  linarith

/-- The region of `claim_10_8_g_converse` is nonempty: `a = 10`, `c̲ = 0`, `c̄ = 9/2`. -/
theorem claim_10_8_g_converse_instance :
    2 * ((10 : ℝ) - 0) / 5 < 9 / 2 - 0 ∧ (0 : ℝ) ≤ 10 - 2 * (9 / 2) + 0 := by norm_num

/-- **Footnote 55** (Tirole, p. 413). Firm 1 has cost `c₁`; firm 2's cost `c₂` is lowered by
licensing to just under `pᵐ(c₁)`. Let `q₁(c₂)`, `q₂(c₂)` be the Cournot outputs, with
`q₂(pᵐ(c₁)) = 0` and market price `P(q₁ + q₂) = pᵐ(c₁)` at `c₂ = pᵐ(c₁)`. If `P` is continuous
and `q₁`, `q₂` have left derivatives `q₁'`, `q₂'` at `pᵐ(c₁)`, welfare
`W(c₂) = ∫₀^{q₁+q₂} P − c₁q₁ − c₂q₂` has left derivative `q₁'(pᵐ(c₁) − c₁)` there. Under
`q₁' > 0` and `pᵐ(c₁) > c₁`, welfare is strictly lower for every `c₂` slightly below
`pᵐ(c₁)`: such licensing is not socially desirable. (The derivative is one-sided: for
`c₂ ≥ pᵐ(c₁)`, `q₂ ≡ 0` and welfare is constant.) -/
theorem footnote_10_55 {P q₁ q₂ : ℝ → ℝ} (hP : Continuous P) {c₁ pm1 q₁' q₂' : ℝ}
    (hq₁ : HasDerivWithinAt q₁ q₁' (Set.Iic pm1) pm1)
    (hq₂ : HasDerivWithinAt q₂ q₂' (Set.Iic pm1) pm1) (h0 : q₂ pm1 = 0)
    (hprice : P (q₁ pm1 + q₂ pm1) = pm1) :
    HasDerivWithinAt (fun c₂ => licWelfare P (q₁ c₂) (q₂ c₂) c₁ c₂) (q₁' * (pm1 - c₁))
        (Set.Iic pm1) pm1 ∧
      (0 < q₁' → c₁ < pm1 → ∀ᶠ c₂ in nhdsWithin pm1 (Set.Iio pm1),
        licWelfare P (q₁ c₂) (q₂ c₂) c₁ c₂ < licWelfare P (q₁ pm1) (q₂ pm1) c₁ pm1) := by
  have hI : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, P x) (P (q₁ pm1 + q₂ pm1))
      (q₁ pm1 + q₂ pm1) := (hP.integral_hasStrictDerivAt 0 _).hasDerivAt
  have H := ((hI.comp_hasDerivWithinAt pm1 (hq₁.add hq₂)).sub (hq₁.const_mul c₁)).sub
    ((hasDerivWithinAt_id (s := Set.Iic pm1) (x := pm1)).mul hq₂)
  have hW : HasDerivWithinAt (fun c₂ => licWelfare P (q₁ c₂) (q₂ c₂) c₁ c₂) (q₁' * (pm1 - c₁))
      (Set.Iic pm1) pm1 := by
    unfold licWelfare
    refine H.congr_deriv ?_
    rw [hprice, h0, id]
    ring
  refine ⟨hW, fun hq hc => ?_⟩
  have hpos : 0 < q₁' * (pm1 - c₁) := mul_pos hq (by linarith)
  have hs := (hasDerivWithinAt_iff_tendsto_slope.1 hW)
  rw [Set.Iic_sdiff_right] at hs
  filter_upwards [hs.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with c ht hc2
  rw [slope_def_field] at ht
  have hlt : c - pm1 < 0 := by have : c < pm1 := hc2; linarith
  have e : (licWelfare P (q₁ c) (q₂ c) c₁ c - licWelfare P (q₁ pm1) (q₂ pm1) c₁ pm1) /
      (c - pm1) * (c - pm1) =
      licWelfare P (q₁ c) (q₂ c) c₁ c - licWelfare P (q₁ pm1) (q₂ pm1) c₁ pm1 :=
    div_mul_cancel₀ _ hlt.ne
  have := mul_neg_of_pos_of_neg ht hlt
  linarith

/-- Firm 1's Cournot output in linear Cournot `P = a − Q` as a function of firm 2's cost `c₂`
(firm 1's cost `c₁`): `(a − 2c₁ + c₂)/3` if `c₂ ≤ pᵐ(c₁) = (a + c₁)/2`, else the monopoly
output `(a − c₁)/2`. -/
noncomputable def licQ1 (a c₁ c₂ : ℝ) : ℝ :=
  if c₂ ≤ (a + c₁) / 2 then (a - 2 * c₁ + c₂) / 3 else (a - c₁) / 2

/-- Firm 2's Cournot output: `(a − 2c₂ + c₁)/3` if `c₂ ≤ (a + c₁)/2`, else `0`. -/
noncomputable def licQ2 (a c₁ c₂ : ℝ) : ℝ :=
  if c₂ ≤ (a + c₁) / 2 then (a - 2 * c₂ + c₁) / 3 else 0

open TIO.ShortRunPriceCompetition in
/-- Instance of footnote 55: linear Cournot `P = a − Q`, `c₁ < a`. For every `c₂ ≥ c₁` the
outputs `licQ1`, `licQ2` form the Cournot equilibrium; at `c₂ = pᵐ(c₁) = (a + c₁)/2` (Ch 10's
`viLinPm`), `q₂ = 0`, the price is `pᵐ(c₁)`, and the left derivatives are `q₁' = 1/3 > 0`,
`q₂' = −2/3`. Hence welfare has left derivative `(pᵐ(c₁) − c₁)/3 > 0` and is strictly lower
for `c₂` slightly below `pᵐ(c₁)`. -/
theorem footnote_10_55_instance {a c₁ : ℝ} (hc : c₁ < a) :
    (∀ c₂, c₁ ≤ c₂ → IsCourEqm (fun Q => a - Q) (fun x => c₁ * x) (fun x => c₂ * x)
      (licQ1 a c₁ c₂) (licQ2 a c₁ c₂)) ∧
    viLinPm a 1 c₁ = (a + c₁) / 2 ∧ c₁ < (a + c₁) / 2 ∧
    licQ2 a c₁ ((a + c₁) / 2) = 0 ∧
    a - (licQ1 a c₁ ((a + c₁) / 2) + licQ2 a c₁ ((a + c₁) / 2)) = (a + c₁) / 2 ∧
    HasDerivWithinAt (licQ1 a c₁) (1 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) ∧
    HasDerivWithinAt (licQ2 a c₁) (-2 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) ∧
    HasDerivWithinAt (fun c₂ => licWelfare (fun Q => a - Q) (licQ1 a c₁ c₂) (licQ2 a c₁ c₂) c₁ c₂)
      (1 / 3 * ((a + c₁) / 2 - c₁)) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) ∧
    0 < 1 / 3 * ((a + c₁) / 2 - c₁) ∧
    ∀ᶠ c₂ in nhdsWithin ((a + c₁) / 2) (Set.Iio ((a + c₁) / 2)),
      licWelfare (fun Q => a - Q) (licQ1 a c₁ c₂) (licQ2 a c₁ c₂) c₁ c₂ <
        licWelfare (fun Q => a - Q) (licQ1 a c₁ ((a + c₁) / 2)) (licQ2 a c₁ ((a + c₁) / 2)) c₁
          ((a + c₁) / 2) := by
  have hq1 : HasDerivWithinAt (licQ1 a c₁) (1 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) := by
    have h : HasDerivAt (fun x => (a - 2 * c₁ + x) / 3) (1 / 3) ((a + c₁) / 2) :=
      ((hasDerivAt_id' ((a + c₁) / 2)).const_add (a - 2 * c₁)).div_const 3
    refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · simp only [licQ1, Set.mem_Iic.1 hy, ↓reduceIte]
    · simp only [licQ1, le_refl, ↓reduceIte]
  have hq2 : HasDerivWithinAt (licQ2 a c₁) (-2 / 3) (Set.Iic ((a + c₁) / 2)) ((a + c₁) / 2) := by
    have h : HasDerivAt (fun x => (a - 2 * x + c₁) / 3) (-2 / 3) ((a + c₁) / 2) := by
      have := ((((hasDerivAt_id' ((a + c₁) / 2)).const_mul 2).const_sub a).add_const c₁).div_const 3
      convert this using 1
      ring
    refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · simp only [licQ2, Set.mem_Iic.1 hy, ↓reduceIte]
    · simp only [licQ2, le_refl, ↓reduceIte]
  have hz : licQ2 a c₁ ((a + c₁) / 2) = 0 := by
    simp only [licQ2, le_refl, ↓reduceIte]; ring
  have hpr : a - (licQ1 a c₁ ((a + c₁) / 2) + licQ2 a c₁ ((a + c₁) / 2)) = ((a + c₁) / 2) := by
    rw [hz]; simp only [licQ1, le_refl, ↓reduceIte]; ring
  have hcont : Continuous fun Q : ℝ => a - Q := by fun_prop
  obtain ⟨hW, hev⟩ := footnote_10_55 hcont (c₁ := c₁) hq1 hq2 hz hpr
  have hlt : c₁ < ((a + c₁) / 2) := by linarith
  refine ⟨fun c₂ hc₂ => ?_, by unfold viLinPm; ring, hlt, hz, hpr, hq1, hq2, hW,
    mul_pos (by norm_num) (by linarith), hev (by norm_num) hlt⟩
  by_cases h : c₂ ≤ ((a + c₁) / 2)
  · simp only [licQ1, licQ2, h, ↓reduceIte]
    exact (TIO.EntryAccommodationExit.pp_cournot_lin (by linarith)
      (by linarith)).1
  · simp only [licQ1, licQ2, h, ↓reduceIte]
    exact (claim_10_8_f_drastic_linear hc (by linarith)).1

/-! ### §10.8.3 Ex ante licensing (p. 413) -/

/-- **Claim** (Tirole, §10.8.3, p. 413), Gallini, Gallini-Winter. Firm 1 is a monopolist at
`c̲`; firm 2 can spend `K` (at date 0) to invent around the patent and obtain `c̲`; each
duopolist then earns the flow `Πᵈ`, worth `Πᵈ/r` (present-value units; Tirole's "`Πᵈ > K`"
compares `K` with this value). If `Πᵈ/r > K`, (i) firm 2 undertakes the R&D (it earns
`Πᵈ/r − K > 0` rather than `0`); (ii) an ex ante license for a per-period fee `f`, worth `f/r`,
with `0 ≤ f/r ≤ K` makes both firms weakly better off, and strictly when `0 < f/r < K`; joint
profit rises by exactly `K`; (iii) once licensed, firm 2 has no incentive to do the R&D. -/
theorem claim_10_8_i {r pd K f : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hpd : K < TIO.EntryAccommodationExit.pvTail r 0 pd) :
    0 < TIO.EntryAccommodationExit.pvTail r 0 pd - K ∧
      (0 ≤ f / r → f / r ≤ K →
        pd / r ≤ TIO.EntryAccommodationExit.pvTail r 0 pd + f / r ∧
        pd / r - K ≤ TIO.EntryAccommodationExit.pvTail r 0 pd - f / r) ∧
      (0 < f / r → f / r < K →
        pd / r < TIO.EntryAccommodationExit.pvTail r 0 pd + f / r ∧
        pd / r - K < TIO.EntryAccommodationExit.pvTail r 0 pd - f / r) ∧
      (pd / r + f / r) + (pd / r - f / r) - (pd / r + (pd / r - K)) = K ∧
      pd / r - f / r - K < pd / r - f / r := by
  have e := vi_pvTail_zero hr pd
  refine ⟨by linarith, fun h1 h2 => ⟨by linarith, by linarith⟩,
    fun h1 h2 => ⟨by linarith, by linarith⟩, by ring, by linarith⟩

/-! ### §10.8.4 Research joint ventures (pp. 413-414) -/

open TIO.ShortRunPriceCompetition MWG.MarketPower in
/-- **Claim** (Tirole, §10.8.4, p. 414). A process innovation giving `c̲` to two firms that
compete à la Bertrand creates no profit: the unique Bertrand equilibrium is `(c̲, c̲)` with zero
profits, so an RJV with R&D cost `K > 0` does not undertake the R&D. An ancillary restraint,
a royalty `ρ = pᵐ(c̲) − c̲` per unit paid to the venture, raises both marginal costs to `pᵐ(c̲)`:
the unique Bertrand equilibrium price is `pᵐ(c̲)`, the firms' operating profits are `0` and the
venture's royalty income on the total output `D(pᵐ(c̲))` is `Πᵐ(c̲)`, so the RJV undertakes the
R&D whenever `Πᵐ(c̲) > K`. -/
theorem claim_10_8_k {D pm : ℝ → ℝ} (hT : IsTiroleDemand D) {cl K : ℝ}
    (hDl : 0 < D cl) (hDm : 0 < D (pm cl)) :
    (IsBertrandEqm D cl cl cl cl ∧ (∀ p₁ p₂, IsBertrandEqm D cl cl p₁ p₂ → p₁ = cl ∧ p₂ = cl) ∧
      (0 < K → mbProfit D cl cl cl + mbProfit D cl cl cl - K < 0)) ∧
    (IsBertrandEqm D (cl + (pm cl - cl)) (cl + (pm cl - cl)) (pm cl) (pm cl) ∧
      (∀ p₁ p₂, IsBertrandEqm D (cl + (pm cl - cl)) (cl + (pm cl - cl)) p₁ p₂ →
        p₁ = pm cl ∧ p₂ = pm cl) ∧
      mbProfit D (pm cl) (pm cl) (pm cl) = 0 ∧
      (pm cl - cl) * (tieDemand D (pm cl) (pm cl) + tieDemand D (pm cl) (pm cl)) =
        viMonoProfit D pm cl ∧
      (K < viMonoProfit D pm cl →
        0 < mbProfit D (pm cl) (pm cl) (pm cl) + mbProfit D (pm cl) (pm cl) (pm cl) +
          (pm cl - cl) * (tieDemand D (pm cl) (pm cl) + tieDemand D (pm cl) (pm cl)) - K)) := by
  obtain ⟨e1, e2, e3⟩ := claim_5_1_c hT hDl
  have hc : cl + (pm cl - cl) = pm cl := by ring
  rw [hc]
  obtain ⟨f1, f2, f3⟩ := claim_5_1_c hT hDm
  have ht : (pm cl - cl) * (tieDemand D (pm cl) (pm cl) + tieDemand D (pm cl) (pm cl)) =
      viMonoProfit D pm cl := by
    simp only [tieDemand, lt_irrefl, ↓reduceIte, viMonoProfit]
    ring
  refine ⟨⟨e1, e2, fun hK => by rw [e3]; linarith⟩, f1, f2, f3, ht, fun hK => ?_⟩
  rw [f3, ht]
  linarith

/-- The two members' joint payoff in a patent race (footnote 56): R&D spendings `x₁`, `x₂`;
firm 1 wins with probability `ρ₁(x₁, x₂)`, firm 2 with `ρ₂(x₁, x₂)`, nobody otherwise; gross
profits `(W₁, L₂)`, `(L₁, W₂)`, `(N₁, N₂)` in the three outcomes. -/
def licRJVJoint (ρ₁ ρ₂ : ℝ → ℝ → ℝ) (W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ : ℝ) : ℝ :=
  ρ₁ x₁ x₂ * (W₁ + L₂) + ρ₂ x₁ x₂ * (L₁ + W₂) + (1 - ρ₁ x₁ x₂ - ρ₂ x₁ x₂) * (N₁ + N₂) - x₁ - x₂

/-- **Footnote 56** (Tirole, p. 414). If the innovation merely redistributes profit (as in
Exercise 10.7, `exercise_10_7`: the innovator's gain equals the rival's loss, so industry
gross profit is the same `G` whoever wins or if nobody does), an RJV maximising the members'
joint profit does no R&D: the joint payoff is `G − x₁ − x₂`, uniquely maximised over
`x₁, x₂ ≥ 0` at `x₁ = x₂ = 0`, whatever the race technology `ρ₁`, `ρ₂`. -/
theorem footnote_10_56 (ρ₁ ρ₂ : ℝ → ℝ → ℝ) {W₁ L₁ W₂ L₂ N₁ N₂ G : ℝ} (h1 : W₁ + L₂ = G)
    (h2 : L₁ + W₂ = G) (h0 : N₁ + N₂ = G) :
    (∀ x₁ x₂, licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ = G - x₁ - x₂) ∧
      (∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
        licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ ≤ licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ 0 0) ∧
      ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
        licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ = licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ 0 0 →
          x₁ = 0 ∧ x₂ = 0 := by
  have hj : ∀ x₁ x₂, licRJVJoint ρ₁ ρ₂ W₁ L₁ W₂ L₂ N₁ N₂ x₁ x₂ = G - x₁ - x₂ := fun x₁ x₂ => by
    unfold licRJVJoint; rw [h1, h2, h0]; ring
  refine ⟨hj, fun x₁ x₂ h₁ h₂ => ?_, fun x₁ x₂ h₁ h₂ he => ?_⟩
  · rw [hj, hj]; linarith
  · rw [hj, hj] at he
    exact ⟨by linarith, by linarith⟩

end TIO.ResearchDevelopment
