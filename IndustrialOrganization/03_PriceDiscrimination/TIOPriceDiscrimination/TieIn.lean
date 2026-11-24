/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.TwoPartTariff

/-!
# Tie-in sales as a metering device

Tirole, §3.3.1.5, pp. 146-148, with Exercises 3.5 and 3.6 and the Answers and Hints to
Exercise 3.5 (p. 164). A consumer buys one unit of a basic good (made by a monopolist at cost
`c₀` per customer) and `q` units of a complementary good (competitive, marginal cost `c`).

* Tie-in (`tieInPayoff`, `tieInProfit`): the monopolist sells the basic good at `A` and the
  complement at `p`; this is the two-part tariff of §3.3.1.3 less `c₀` (`claim_3_3_1_5_a`), so
  `c₀` is irrelevant when both types are served (`claim_3_3_1_5_b`).
* No tie-in (`noTiePayoff`, `noTieProfit`, `noTieWelfare`): the consumer buys the complement at
  `c`, so his willingness to pay for the basic good is `S(c)` (`claim_3_3_1_5_c`); the monopolist
  charges `S₁(c)` or `S₂(c)` (`claim_3_3_1_5_d`, `footnote_3_24`).
* `claim_3_3_1_5_e`: every optimal tie-in marginal price exceeds `c`, and the basic good's
  price `S₁(p)` is below `S₁(c)`; example case `claim_3_3_1_5_e_example`.
* Welfare: `claim_3_3_1_5_f` (no tie-in serving both is first best; a tie-in serving both
  lowers welfare), `claim_3_3_1_5_f_example` (strictly), `footnote_3_26`; the caveat
  `claim_3_3_1_5_g` (whenever both types are served without a tie-in, serving both is also
  optimal under a tie-in).
* Exercise 3.5: `exercise_3_5_i`, `exercise_3_5_ii`, `exercise_3_5_ii_tiebreak`,
  `exercise_3_5_answer_price`.

Departures (docs/corrections.md): at the numbers of Exercise 3.5(ii) `S₁(c) = (1 − lam)S₂(c)`
exactly, so the monopolist is indifferent without tie-ins; prohibiting tie-ins lowers welfare
only if he then serves the high type alone (`exercise_3_5_ii`), and raises it if he serves both
(`exercise_3_5_ii_tiebreak`). The Answers' optimal price `p = 7/8` is wrong: it is `7/6`
(`exercise_3_5_answer_price`). The curiosum about `c₀` is cropped in the source copy (OPEN).
-/

namespace TIO.PriceDiscrimination

/-! ### The tie-in model -/

/-- Payoff of a type-`θ` consumer who buys the basic good at `A` and `q` units of the tied
complement at `p` (Tirole, §3.3.1.5, p. 147): `θV(q) − A − pq` (not buying gives `0`). -/
def tieInPayoff (V : ℝ → ℝ) (θ A p q : ℝ) : ℝ := θ * V q - A - p * q

/-- The manufacturer's tie-in profit when both types buy, the type-`θᵢ` consumers buying
`Dᵢ(p)` (Tirole, p. 147): `lam(A − c₀ + (p − c)D₁(p)) + (1 − lam)(A − c₀ + (p − c)D₂(p))`. -/
def tieInProfit (lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c₀ c A p : ℝ) : ℝ :=
  lam * (A - c₀ + (p - c) * D₁ p) + (1 - lam) * (A - c₀ + (p - c) * D₂ p)

/-- Payoff of a type-`θ` consumer who, without a tie-in, buys the basic good at `P` and `q`
units of the complement on the competitive market at `c` (Tirole, p. 147). -/
def noTiePayoff (V : ℝ → ℝ) (θ P c q : ℝ) : ℝ := θ * V q - P - c * q

open Classical in
/-- The manufacturer's profit without a tie-in at the basic-good price `P` (Tirole, p. 147):
type `θᵢ` buys iff `P ≤ Sᵢ(c)` (the arguments `S₁c`, `S₂c`), each sale earning `P − c₀`. -/
noncomputable def noTieProfit (lam S₁c S₂c c₀ P : ℝ) : ℝ :=
  lam * (if P ≤ S₁c then P - c₀ else 0) + (1 - lam) * (if P ≤ S₂c then P - c₀ else 0)

open Classical in
/-- Aggregate social surplus without a tie-in at the basic-good price `P` (Tirole, p. 147,
fn. 26): each type that buys generates `Sᵢ(c) − c₀`. -/
noncomputable def noTieWelfare (lam S₁c S₂c c₀ P : ℝ) : ℝ :=
  lam * (if P ≤ S₁c then S₁c - c₀ else 0) + (1 - lam) * (if P ≤ S₂c then S₂c - c₀ else 0)

/-- **Claim** (Tirole, §3.3.1.5, p. 147), the tie-in is the two-part tariff of §3.3.1.3. Let
`q` be a demand of type `θ` at `p`. (i) Buying is worth `typeNetSurplus − A`; (ii) the consumer
buys (some bundle gives at least `0`) iff `A ≤ S(p)`; (iii) with both types buying `Dᵢ(p)`, a
fee `A ≤ S₁(p)` earns at most `S₁(p) + (p − c)D(p) − c₀`, with equality at `A = S₁(p)`. -/
theorem claim_3_3_1_5_a {V : ℝ → ℝ} {θ θ₁ lam c₀ c A p q : ℝ} {D₁ D₂ : ℝ → ℝ}
    (h : IsTypeDemand V θ p q) :
    (∀ y, tieInPayoff V θ A p y = typeNetSurplus V θ p y - A) ∧
      ((∃ x, 0 ≤ x ∧ 0 ≤ tieInPayoff V θ A p x) ↔ A ≤ typeNetSurplus V θ p q) ∧
      (A ≤ typeSurplus V θ₁ D₁ p →
        tieInProfit lam D₁ D₂ c₀ c A p ≤ twoPartProfit V θ₁ lam D₁ D₂ c p - c₀) ∧
      tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ p) p =
        twoPartProfit V θ₁ lam D₁ D₂ c p - c₀ := by
  have e : ∀ y, tieInPayoff V θ A p y = typeNetSurplus V θ p y - A := by
    intro y; unfold tieInPayoff typeNetSurplus; ring
  have eP : ∀ B, tieInProfit lam D₁ D₂ c₀ c B p =
      B + (p - c) * twoTypeDemand lam D₁ D₂ p - c₀ := by
    intro B; unfold tieInProfit twoTypeDemand; ring
  refine ⟨e, ⟨?_, fun hA => ⟨q, h.1, ?_⟩⟩, fun hA => ?_, ?_⟩
  · rintro ⟨x, hx, h0⟩
    rw [e] at h0
    linarith [h.2 x hx]
  · rw [e]; linarith
  · rw [eP]; unfold twoPartProfit; linarith
  · rw [eP]; rfl

/-- **Claim** (Tirole, §3.3.1.5, p. 147). When both types are served "the magnitude of `c₀` is
irrelevant": a marginal price maximises the tie-in profit `S₁(p) + (p − c)D(p) − c₀` on any set
iff it maximises the two-part profit `S₁(p) + (p − c)D(p)`. -/
theorem claim_3_3_1_5_b {V : ℝ → ℝ} {θ₁ lam c₀ c p : ℝ} {D₁ D₂ : ℝ → ℝ} (s : Set ℝ) :
    IsMaxOn (fun r => tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ r) r) s p ↔
      IsMaxOn (twoPartProfit V θ₁ lam D₁ D₂ c) s p := by
  have e : ∀ r, tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ r) r =
      twoPartProfit V θ₁ lam D₁ D₂ c r - c₀ := by
    intro r; unfold tieInProfit twoPartProfit twoTypeDemand; ring
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, e, sub_le_sub_iff_right]

/-- **Claim** (Tirole, §3.3.1.5, p. 147). Without a tie-in, a type-`θ` consumer buys the
complement on the competitive market at `c`; with `q` a demand at `c`, buying the basic good at
`P` is worth at most `S(c) − P` (attained at `q`), so he buys iff `P ≤ S(c)`: his willingness to
pay for the basic good is `S(c) = max {θV(q) − cq}`. -/
theorem claim_3_3_1_5_c {V : ℝ → ℝ} {θ P c q : ℝ} (h : IsTypeDemand V θ c q) :
    (∀ y, 0 ≤ y → noTiePayoff V θ P c y ≤ typeNetSurplus V θ c q - P) ∧
      noTiePayoff V θ P c q = typeNetSurplus V θ c q - P ∧
      ((∃ x, 0 ≤ x ∧ 0 ≤ noTiePayoff V θ P c x) ↔ P ≤ typeNetSurplus V θ c q) := by
  have e : ∀ y, noTiePayoff V θ P c y = typeNetSurplus V θ c y - P := by
    intro y; unfold noTiePayoff typeNetSurplus; ring
  refine ⟨fun y hy => by rw [e]; linarith [h.2 y hy], e q, ⟨?_, fun hP => ⟨q, h.1, ?_⟩⟩⟩
  · rintro ⟨x, hx, h0⟩
    rw [e] at h0
    linarith [h.2 x hx]
  · rw [e]; linarith

/-- The no-tie-in profit at `P = S₁(c)` (both types buy) and at `P = S₂(c)` (only type `θ₂`
buys, when `S₁(c) < S₂(c)`). -/
theorem tiein_noTieProfit_values {lam S₁c S₂c c₀ : ℝ} (h12 : S₁c < S₂c) :
    noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ ∧
      noTieProfit lam S₁c S₂c c₀ S₂c = (1 - lam) * (S₂c - c₀) := by
  have h' : ¬ S₂c ≤ S₁c := not_le.2 h12
  unfold noTieProfit
  simp only [le_refl, ↓reduceIte, h12.le, h']
  constructor <;> ring

/-- **Claim** (Tirole, §3.3.1.5, p. 147). Without a tie-in, "he charges a price equal to the
lower willingness to pay `S₁(c)`" (or `S₂(c)` to the high types only, fn. 24): for
`lam ≤ 1` and `S₁(c) < S₂(c)` every basic-good price earns at most the best of
`S₁(c) − c₀` (charge `S₁(c)`, both buy), `(1 − lam)(S₂(c) − c₀)` (charge `S₂(c)`) and `0`. -/
theorem claim_3_3_1_5_d {lam S₁c S₂c c₀ : ℝ} (hl1 : lam ≤ 1) (h12 : S₁c < S₂c)
    (P : ℝ) :
    noTieProfit lam S₁c S₂c c₀ P ≤
        max (max (noTieProfit lam S₁c S₂c c₀ S₁c) (noTieProfit lam S₁c S₂c c₀ S₂c)) 0 ∧
      noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ ∧
      noTieProfit lam S₁c S₂c c₀ S₂c = (1 - lam) * (S₂c - c₀) := by
  obtain ⟨v1, v2⟩ := tiein_noTieProfit_values (lam := lam) (c₀ := c₀) h12
  refine ⟨?_, v1, v2⟩
  rw [v1, v2]
  have hl1' : 0 ≤ 1 - lam := sub_nonneg.2 hl1
  rcases le_or_gt P S₁c with h1 | h1
  · have : noTieProfit lam S₁c S₂c c₀ P = P - c₀ := by
      unfold noTieProfit; simp only [h1, h1.trans h12.le, ↓reduceIte]; ring
    rw [this]
    exact le_max_of_le_left (le_max_of_le_left (by linarith))
  · rcases le_or_gt P S₂c with h2 | h2
    · have : noTieProfit lam S₁c S₂c c₀ P = (1 - lam) * (P - c₀) := by
        unfold noTieProfit; simp only [not_le.2 h1, h2, ↓reduceIte]; ring
      rw [this]
      exact le_max_of_le_left (le_max_of_le_right
        (mul_le_mul_of_nonneg_left (by linarith) hl1'))
    · have : noTieProfit lam S₁c S₂c c₀ P = 0 := by
        unfold noTieProfit; simp only [not_le.2 h1, not_le.2 h2, ↓reduceIte]; ring
      rw [this]; exact le_max_right _ _

/-- **Footnote 24** (Tirole, p. 147). "When `lam` is small, the manufacturer w[ants to serve only
the high types]. He then charges `S₂(c)`": if `c₀ < S₁(c) < S₂(c)` and
`lam < (S₂(c) − S₁(c))/(S₂(c) − c₀)`, the price `S₂(c)` is optimal without a tie-in, it
earns a positive profit, and strictly more than serving both at `S₁(c)`. The rest of the
footnote is cropped in the source copy. -/
theorem footnote_3_24 {lam S₁c S₂c c₀ : ℝ} (h0 : c₀ < S₁c) (h12 : S₁c < S₂c)
    (hsmall : lam < (S₂c - S₁c) / (S₂c - c₀)) :
    (∀ P, noTieProfit lam S₁c S₂c c₀ P ≤ noTieProfit lam S₁c S₂c c₀ S₂c) ∧
      noTieProfit lam S₁c S₂c c₀ S₁c < noTieProfit lam S₁c S₂c c₀ S₂c ∧
      0 < noTieProfit lam S₁c S₂c c₀ S₂c := by
  have hd : 0 < S₂c - c₀ := by linarith
  have hlt : lam * (S₂c - c₀) < S₂c - S₁c := by rwa [lt_div_iff₀ hd] at hsmall
  have hl1 : lam < 1 := by
    have : (S₂c - S₁c) / (S₂c - c₀) < 1 := by rw [div_lt_one hd]; linarith
    linarith
  obtain ⟨v1, v2⟩ := tiein_noTieProfit_values (lam := lam) (c₀ := c₀) h12
  have hlt2 : S₁c - c₀ < (1 - lam) * (S₂c - c₀) := by linarith
  have hpos : 0 < (1 - lam) * (S₂c - c₀) := mul_pos (by linarith) hd
  refine ⟨fun P => ?_, by rw [v1, v2]; exact hlt2, by rw [v2]; exact hpos⟩
  have hb := (claim_3_3_1_5_d (c₀ := c₀) hl1.le h12 P).1
  rw [v1, v2] at hb
  rw [v2]
  have : max (max (S₁c - c₀) ((1 - lam) * (S₂c - c₀))) 0 = (1 - lam) * (S₂c - c₀) := by
    rw [max_eq_right hlt2.le, max_eq_left hpos.le]
  linarith

/-- **Claim** (Tirole, §3.3.1.5, p. 147), "the price of the complementary good exceeds `c` under
a tie-in sale" (general model, both types served). Take `0 < c`, `lam < 1`, demands at all
prices in `[0, c]` with `D₁ ≤ D₂` there and `D₁(c) < D₂(c)`, `D₁`, `D₂` differentiable at `c`
and the envelope `S₁'(c) = −D₁(c)`. Then every marginal price `p ≥ 0` maximising the tie-in
profit `S₁(p) + (p − c)D(p) − c₀` over `p ≥ 0` satisfies `p > c`; if moreover `D₁(p) > 0` is a
demand at `p`, the basic good's price `S₁(p)` is below `S₁(c)`. -/
theorem claim_3_3_1_5_e {V : ℝ → ℝ} {θ₁ lam c₀ c d₁ d₂ p : ℝ} {D₁ D₂ : ℝ → ℝ} (hc : 0 < c)
    (hl1 : lam < 1) (hdem : ∀ r, 0 ≤ r → r ≤ c → IsTypeDemand V θ₁ r (D₁ r))
    (hmono : ∀ r, 0 ≤ r → r ≤ c → D₁ r ≤ D₂ r) (hgap : D₁ c < D₂ c)
    (hD₁ : HasDerivAt D₁ d₁ c) (hD₂ : HasDerivAt D₂ d₂ c)
    (hS : HasDerivAt (typeSurplus V θ₁ D₁) (-D₁ c) c)
    (hmax : IsMaxOn (fun r => tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ r) r)
      (Set.Ici 0) p) (hp0 : 0 ≤ p) :
    c < p ∧ (IsTypeDemand V θ₁ p (D₁ p) → 0 < D₁ p →
      typeSurplus V θ₁ D₁ p < typeSurplus V θ₁ D₁ c) := by
  rw [claim_3_3_1_5_b] at hmax
  have hc' : c < p := by
    by_contra hpc
    rw [not_lt] at hpc
    have hle : twoPartProfit V θ₁ lam D₁ D₂ c p ≤ twoPartProfit V θ₁ lam D₁ D₂ c c := by
      have hs := tt_surplus_le (hdem c hc.le le_rfl) (hdem p hp0 hpc)
      have hm := hmono p hp0 hpc
      unfold twoPartProfit twoTypeDemand typeSurplus
      have hcp : 0 ≤ c - p := sub_nonneg.2 hpc
      nlinarith [mul_nonneg (mul_nonneg hcp (sub_nonneg.2 hl1.le)) (sub_nonneg.2 hm)]
    have hmc : IsMaxOn (twoPartProfit V θ₁ lam D₁ D₂ c) (Set.Ici 0) c := by
      intro r hr
      exact (hmax hr).trans hle
    have hloc : IsLocalMax (twoPartProfit V θ₁ lam D₁ D₂ c) c :=
      hmc.isLocalMax (Ici_mem_nhds hc)
    have hd := (claim_3_3_1_4_f (lam := lam) hD₁ hD₂ hS).2.2
    have := hloc.hasDerivAt_eq_zero hd
    have : 0 < (1 - lam) * (D₂ c - D₁ c) := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨hc', fun hp hpos => ?_⟩
  have hs := tt_surplus_le (hdem c hc.le le_rfl) hp
  unfold typeSurplus
  nlinarith [mul_pos (sub_pos.2 hc') hpos]

/-- **Claim** (Tirole, §3.3.1.5, p. 147), example case of `claim_3_3_1_5_e`: with
`0 < c < θ₁ < θ₂`, `0 < lam < 1` and `c + θ < 2θ₁`, the optimal tie-in marginal price `p₃`
exceeds `c` and the basic good sells at `S₁(p₃) < S₁(c)`. -/
theorem claim_3_3_1_5_e_example {lam θ₁ θ₂ c c₀ : ℝ} (hc : 0 < c) (hc1 : c < θ₁)
    (h12 : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    IsMaxOn (fun r => tieInProfit lam (quadDemand θ₁) (quadDemand θ₂) c₀ c
      (typeSurplus quadV θ₁ (quadDemand θ₁) r) r) (Set.Ici 0) (twoPartPrice lam θ₁ θ₂ c) ∧
      c < twoPartPrice lam θ₁ θ₂ c ∧
      quadSurplus θ₁ (twoPartPrice lam θ₁ θ₂ c) < quadSurplus θ₁ c := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have hb := harmonicMean_mem hl0 hl1 h1 h12
  have hθ : 0 < harmonicMean lam θ₁ θ₂ := h1.trans hb.1
  have h2θ : harmonicMean lam θ₁ θ₂ < 2 * θ₁ := by linarith
  have hmax : IsMaxOn (fun r => tieInProfit lam (quadDemand θ₁) (quadDemand θ₂) c₀ c
      (typeSurplus quadV θ₁ (quadDemand θ₁) r) r) (Set.Ici 0) (twoPartPrice lam θ₁ θ₂ c) := by
    rw [claim_3_3_1_5_b]
    intro r _
    exact claim_3_3_1_3_d h1 hθ h2θ r
  have hpr := claim_3_3_1_4_c hc hc1 h12 hl0 hl1 hboth
  have hp1 : twoPartPrice lam θ₁ θ₂ c < θ₁ := hpr.2.1.trans hpr.2.2.1
  have hgap : quadDemand θ₁ c < quadDemand θ₂ c := by
    have : c / θ₂ < c / θ₁ := div_lt_div_of_pos_left hc h1 h12
    unfold quadDemand; linarith
  have he := claim_3_3_1_5_e (V := quadV) (θ₁ := θ₁) (lam := lam) (c₀ := c₀) hc hl1
    (fun r _ hr => (claim_3_3_1_d h1 (hr.trans hc1.le)).1)
    (fun r hr _ => by
      have : r / θ₂ ≤ r / θ₁ := div_le_div_of_nonneg_left hr h1 h12.le
      unfold quadDemand; linarith)
    hgap (tpt_quadDemand_deriv θ₁ c) (tpt_quadDemand_deriv θ₂ c) (tpt_quadSurplus_deriv h1 c)
    hmax (hc.trans hpr.1).le
  refine ⟨hmax, he.1, ?_⟩
  have := he.2 (claim_3_3_1_d h1 hp1.le).1 (by
    unfold quadDemand; rw [sub_pos, div_lt_one h1]; exact hp1)
  rwa [claim_3_3_1_e h1, claim_3_3_1_e h1] at this

/-- **Claim** (Tirole, §3.3.1.5, p. 147), "the tie-in sale reduces welfare if the manufacturer
serves both types" (general model, `S₁(c) ≤ S₂(c)`, demands at every `r ≥ c`). Without a tie-in
(price `S₁(c)`, both buy) social surplus is `lam S₁(c) + (1 − lam)S₂(c) − c₀`, the first best:
no allocation of the complement does better. Under a tie-in with marginal price `p ≥ c` and
both types buying, social surplus is `lam S₁(p) + (1 − lam)S₂(p) + (p − c)D(p) − c₀`, which is
no larger. -/
theorem claim_3_3_1_5_f {V : ℝ → ℝ} {θ₁ θ₂ lam c c₀ p : ℝ} {D₁ D₂ : ℝ → ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hD₁ : ∀ r, c ≤ r → IsTypeDemand V θ₁ r (D₁ r))
    (hD₂ : ∀ r, c ≤ r → IsTypeDemand V θ₂ r (D₂ r)) (hp : c ≤ p)
    (hS12 : typeSurplus V θ₁ D₁ c ≤ typeSurplus V θ₂ D₂ c) :
    noTieWelfare lam (typeSurplus V θ₁ D₁ c) (typeSurplus V θ₂ D₂ c) c₀
        (typeSurplus V θ₁ D₁ c) =
      lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀ ∧
      (∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → twoTypeWelfare V θ₁ θ₂ lam c y₁ y₂ - c₀ ≤
        lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀) ∧
      twoTypeWelfare V θ₁ θ₂ lam c (D₁ p) (D₂ p) - c₀ =
        lam * typeSurplus V θ₁ D₁ p + (1 - lam) * typeSurplus V θ₂ D₂ p +
          (p - c) * twoTypeDemand lam D₁ D₂ p - c₀ ∧
      twoTypeWelfare V θ₁ θ₂ lam c (D₁ p) (D₂ p) - c₀ ≤
        noTieWelfare lam (typeSurplus V θ₁ D₁ c) (typeSurplus V θ₂ D₂ c) c₀
          (typeSurplus V θ₁ D₁ c) := by
  have hW : noTieWelfare lam (typeSurplus V θ₁ D₁ c) (typeSurplus V θ₂ D₂ c) c₀
      (typeSurplus V θ₁ D₁ c) =
      lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀ := by
    unfold noTieWelfare; simp only [le_refl, hS12, ↓reduceIte]; ring
  have hfb : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → twoTypeWelfare V θ₁ θ₂ lam c y₁ y₂ - c₀ ≤
      lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀ := by
    intro y₁ y₂ hy₁ hy₂
    have h := claim_3_3_1_1_d hl0 hl1 (hD₁ c le_rfl) (hD₂ c le_rfl)
    have := h.1 y₁ y₂ hy₁ hy₂
    rw [h.2] at this
    unfold perfectDiscProfit at this
    linarith
  refine ⟨hW, hfb, ?_, ?_⟩
  · unfold twoTypeWelfare typeSurplus typeNetSurplus twoTypeDemand; ring
  · rw [hW]; exact hfb _ _ (hD₁ p hp).1 (hD₂ p hp).1

/-- **Claim** (Tirole, §3.3.1.5, p. 147), example case of `claim_3_3_1_5_f` with strict
inequality: for `0 ≤ c < θ₁ < θ₂`, `0 < lam < 1` and a tie-in marginal price `p ≠ c`, the
social surplus `lam(θ₁V(D₁(p)) − cD₁(p)) + (1 − lam)(θ₂V(D₂(p)) − cD₂(p)) − c₀` is strictly
below the no-tie-in surplus `lam S₁(c) + (1 − lam)S₂(c) − c₀`. -/
theorem claim_3_3_1_5_f_example {lam θ₁ θ₂ c c₀ p : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁)
    (h12 : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1) (hp : p ≠ c) :
    twoTypeWelfare quadV θ₁ θ₂ lam c (quadDemand θ₁ p) (quadDemand θ₂ p) - c₀ <
      noTieWelfare lam (quadSurplus θ₁ c) (quadSurplus θ₂ c) c₀ (quadSurplus θ₁ c) := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hS := claim_3_3_1_1_b hc hc1 h12
  have hW : noTieWelfare lam (quadSurplus θ₁ c) (quadSurplus θ₂ c) c₀ (quadSurplus θ₁ c) =
      lam * quadSurplus θ₁ c + (1 - lam) * quadSurplus θ₂ c - c₀ := by
    unfold noTieWelfare; simp only [le_refl, hS.le, ↓reduceIte]; ring
  rw [hW]
  unfold twoTypeWelfare
  rw [tpt_quad_welfare_eq h1, tpt_quad_welfare_eq h2]
  unfold quadSurplus
  have hpc : 0 < (p - c) ^ 2 := by
    have : p - c ≠ 0 := sub_ne_zero.2 hp
    positivity
  have a : 0 < lam * ((p - c) ^ 2 / (2 * θ₁)) := by positivity
  have b : 0 < (1 - lam) * ((p - c) ^ 2 / (2 * θ₂)) := mul_pos (by linarith) (by positivity)
  have e : lam * (((θ₁ - c) ^ 2 - (p - c) ^ 2) / (2 * θ₁)) +
      (1 - lam) * (((θ₂ - c) ^ 2 - (p - c) ^ 2) / (2 * θ₂)) =
      lam * ((θ₁ - c) ^ 2 / (2 * θ₁)) + (1 - lam) * ((θ₂ - c) ^ 2 / (2 * θ₂)) -
        (lam * ((p - c) ^ 2 / (2 * θ₁)) + (1 - lam) * ((p - c) ^ 2 / (2 * θ₂))) := by ring
  rw [e]
  have e2 : lam * ((θ₁ - c) ^ 2 / (2 * θ₁)) = lam * (θ₁ - c) ^ 2 / (2 * θ₁) := by ring
  have e3 : (1 - lam) * ((θ₂ - c) ^ 2 / (2 * θ₂)) = (1 - lam) * (θ₂ - c) ^ 2 / (2 * θ₂) := by
    ring
  linarith

/-- **Footnote 26** (Tirole, p. 147). Without a tie-in, serving both types at `S₁(c)`: the
manufacturer's profit `S₁(c) − c₀`, the type-`θ₁` net surplus `0` and the type-`θ₂` net
surplus `S₂(c) − S₁(c)` add up to `S₁(c) − c₀ + (1 − lam)[S₂(c) − S₁(c)] =
lam S₁(c) + (1 − lam)S₂(c) − c₀`, the social surplus (when `S₁(c) ≤ S₂(c)`). -/
theorem footnote_3_26 {lam S₁c S₂c c₀ : ℝ} (h12 : S₁c ≤ S₂c) :
    noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ ∧
      noTieProfit lam S₁c S₂c c₀ S₁c + lam * (S₁c - S₁c) + (1 - lam) * (S₂c - S₁c) =
        noTieWelfare lam S₁c S₂c c₀ S₁c ∧
      S₁c - c₀ + (1 - lam) * (S₂c - S₁c) = lam * S₁c + (1 - lam) * S₂c - c₀ := by
  have hP : noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ := by
    unfold noTieProfit; simp only [le_refl, h12, ↓reduceIte]; ring
  refine ⟨hP, ?_, by ring⟩
  rw [hP]; unfold noTieWelfare; simp only [le_refl, h12, ↓reduceIte]; ring

/-- Under a tie-in, serving only type `θ₂` (fee `A ≤ S₂(p)`, `q_p` a demand at `p`, `q_c` at
`c`) earns at most `(1 − lam)(S₂(c) − c₀)`, attained at `p = c`, `A = S₂(c)`. -/
theorem tiein_highOnly_le {V : ℝ → ℝ} {θ lam c c₀ p A qc qp : ℝ} (hl1 : lam ≤ 1)
    (hc : IsTypeDemand V θ c qc) (hp : IsTypeDemand V θ p qp)
    (hA : A ≤ typeNetSurplus V θ p qp) :
    (1 - lam) * (A - c₀ + (p - c) * qp) ≤ (1 - lam) * (typeNetSurplus V θ c qc - c₀) := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hl1)
  have := hc.2 qp hp.1
  unfold typeNetSurplus at *
  linarith

/-- **Claim** (Tirole, §3.3.1.5, p. 148), the caveat made precise: "the prohibition of a
tie-in sale makes it more likely that the manufacturer serves only the high-demand consumers".
If serving both without a tie-in is optimal, `(1 − lam)(S₂(c) − c₀) ≤ S₁(c) − c₀`, then under a
tie-in serving both (already at the marginal price `c`, earning `S₁(c) − c₀`) beats every
tie-in serving type `θ₂` alone (general model). The converse fails (Exercise 3.5(ii)). -/
theorem claim_3_3_1_5_g {V : ℝ → ℝ} {θ₁ θ₂ lam c c₀ p A qp : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hl1 : lam ≤ 1) (hc : IsTypeDemand V θ₂ c (D₂ c)) (hp : IsTypeDemand V θ₂ p qp)
    (hA : A ≤ typeNetSurplus V θ₂ p qp)
    (hboth : (1 - lam) * (typeSurplus V θ₂ D₂ c - c₀) ≤ typeSurplus V θ₁ D₁ c - c₀) :
    tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ c) c = typeSurplus V θ₁ D₁ c - c₀ ∧
      (1 - lam) * (A - c₀ + (p - c) * qp) ≤
        tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ c) c := by
  have e : tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ c) c = typeSurplus V θ₁ D₁ c - c₀ := by
    unfold tieInProfit; ring
  refine ⟨e, ?_⟩
  rw [e]
  have := tiein_highOnly_le (c₀ := c₀) hl1 hc hp hA
  change _ ≤ (1 - lam) * (typeSurplus V θ₂ D₂ c - c₀) at this
  linarith

/-! ### Exercise 3.5 -/

/-- Exercise 3.5 with `c₀ = 0` (for `lam < 1`, `0 < S₁(c) < S₂(c)`): the profit-maximising
basic-good prices without a tie-in are exactly `S₁(c)` when `(1 − lam)S₂(c) ≤ S₁(c)` and
`S₂(c)` when `S₁(c) ≤ (1 − lam)S₂(c)`. -/
theorem tiein_noTie_isMaxOn_iff {lam S₁c S₂c P : ℝ} (hl1 : lam < 1) (h0 : 0 < S₁c)
    (h12 : S₁c < S₂c) :
    IsMaxOn (noTieProfit lam S₁c S₂c 0) Set.univ P ↔
      (P = S₁c ∧ (1 - lam) * S₂c ≤ S₁c) ∨ (P = S₂c ∧ S₁c ≤ (1 - lam) * S₂c) := by
  obtain ⟨v1, v2⟩ := tiein_noTieProfit_values (lam := lam) (c₀ := 0) h12
  rw [sub_zero] at v1 v2
  have hl1' : 0 < 1 - lam := sub_pos.2 hl1
  constructor
  · intro hmax
    have m1 : noTieProfit lam S₁c S₂c 0 S₁c ≤ noTieProfit lam S₁c S₂c 0 P := hmax (Set.mem_univ _)
    have m2 : noTieProfit lam S₁c S₂c 0 S₂c ≤ noTieProfit lam S₁c S₂c 0 P := hmax (Set.mem_univ _)
    rw [v1] at m1; rw [v2] at m2
    rcases le_or_gt P S₁c with h1 | h1
    · have : noTieProfit lam S₁c S₂c 0 P = P := by
        unfold noTieProfit; simp only [h1, h1.trans h12.le, ↓reduceIte]; ring
      rw [this] at m1 m2
      left; exact ⟨le_antisymm h1 m1, by linarith⟩
    · rcases le_or_gt P S₂c with h2 | h2
      · have : noTieProfit lam S₁c S₂c 0 P = (1 - lam) * P := by
          unfold noTieProfit; simp only [not_le.2 h1, h2, ↓reduceIte]; ring
        rw [this] at m1 m2
        have hP : P = S₂c := le_antisymm h2 (le_of_mul_le_mul_left m2 hl1')
        right
        refine ⟨hP, ?_⟩
        rw [← hP]; exact m1
      · have : noTieProfit lam S₁c S₂c 0 P = 0 := by
          unfold noTieProfit; simp only [not_le.2 h1, not_le.2 h2, ↓reduceIte]; ring
        rw [this] at m1; linarith
  · intro h y _
    have hb := (claim_3_3_1_5_d (lam := lam) (c₀ := 0) hl1.le h12 y).1
    rw [v1, v2] at hb
    rcases h with ⟨hP, h⟩ | ⟨hP, h⟩
    · rw [hP, v1]; rwa [max_eq_left h, max_eq_left h0.le] at hb
    · have hpos : 0 ≤ (1 - lam) * S₂c := mul_nonneg hl1'.le (h0.trans h12).le
      rw [hP, v2]; rwa [max_eq_right h, max_eq_left hpos] at hb

/-- **Exercise 3.5(i)** (Tirole, p. 148; Answers p. 164), `c₀ = 0`, `lam < 1`,
`0 < S₁(c) < S₂(c)`. When tie-ins are prohibited the monopolist either sells to both types
(profit `S₁(c)`) or to the high types only (profit `(1 − lam)S₂(c)`). At any optimal price `P`
the social surplus is `(1 − lam)S₂(c)` if `(1 − lam)S₂(c) > S₁(c)`, and
`lam S₁(c) + (1 − lam)S₂(c)` if `(1 − lam)S₂(c) < S₁(c)`. In the tie `(1 − lam)S₂(c) = S₁(c)`
both prices are optimal: the surplus is `(1 − lam)S₂(c)` exactly when the monopolist serves only
the high types (the printed "`≥`" presumes that tie-break). -/
theorem exercise_3_5_i {lam S₁c S₂c P : ℝ} (hl1 : lam < 1) (h0 : 0 < S₁c) (h12 : S₁c < S₂c)
    (hmax : IsMaxOn (noTieProfit lam S₁c S₂c 0) Set.univ P) :
    (S₁c < (1 - lam) * S₂c → noTieWelfare lam S₁c S₂c 0 P = (1 - lam) * S₂c) ∧
      ((1 - lam) * S₂c < S₁c →
        noTieWelfare lam S₁c S₂c 0 P = lam * S₁c + (1 - lam) * S₂c) ∧
      (S₁c = (1 - lam) * S₂c →
        (P = S₂c ∧ noTieWelfare lam S₁c S₂c 0 P = (1 - lam) * S₂c) ∨
          (P = S₁c ∧ noTieWelfare lam S₁c S₂c 0 P = lam * S₁c + (1 - lam) * S₂c)) := by
  have w1 : noTieWelfare lam S₁c S₂c 0 S₁c = lam * S₁c + (1 - lam) * S₂c := by
    unfold noTieWelfare; simp only [le_refl, h12.le, ↓reduceIte]; ring
  have w2 : noTieWelfare lam S₁c S₂c 0 S₂c = (1 - lam) * S₂c := by
    unfold noTieWelfare; simp only [le_refl, not_le.2 h12, ↓reduceIte]; ring
  have hc := (tiein_noTie_isMaxOn_iff hl1 h0 h12).1 hmax
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hc with ⟨_, h'⟩ | ⟨rfl, _⟩
    · linarith
    · exact w2
  · rcases hc with ⟨rfl, _⟩ | ⟨_, h'⟩
    · exact w1
    · linarith
  · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨rfl, w1⟩
    · exact Or.inl ⟨rfl, w2⟩

/-- The harmonic mean at the numbers of Exercise 3.5(ii): `θ = 16/7`. -/
theorem tiein_ex35_harmonicMean : harmonicMean (5 / 8) 2 3 = 16 / 7 := by
  norm_num [harmonicMean]

/-- The two-part objective at the numbers of Exercise 3.5(ii):
`S₁(p) + (p − 1)(1 − 7p/16)`. -/
theorem tiein_ex35_twoPart (p : ℝ) :
    twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 p =
      quadSurplus 2 p + (p - 1) * quadDemand (16 / 7) p := by
  rw [tpt_twoPart_quad_eq (by norm_num), tiein_ex35_harmonicMean]

/-- The tie-in social surplus at the numbers of Exercise 3.5(ii) and `p = 7/6`. -/
theorem tiein_ex35_tieInWelfare :
    twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) =
      461 / 1152 := by
  norm_num [twoTypeWelfare, quadV, quadDemand]

/-- **Exercise 3.5(ii)** (Tirole, p. 148; Answers p. 164), `c₀ = 0`, `c = 1`, `θ₁ = 2`,
`θ₂ = 3`, `lam = 5/8`, `Dᵢ(p) = 1 − p/θᵢ`. Without tie-ins: `S₁(c) = 1/4`, `S₂(c) = 2/3`, and
`S₁(c) = (1 − lam)S₂(c)` holds with equality, so both `P = 1/4` and `P = 2/3` are optimal;
serving the high types only (`P = 2/3`) gives social surplus `1/4`. With tie-ins: the optimal
marginal price is `p₃ = 7/6`, serving both earns `49/192`, more than the at most `1/4` from
serving type `θ₂` alone (any fee `A ≤ S₂(p)`), and social surplus is `461/1152 > 1/4`. So
prohibiting tie-ins decreases welfare when the indifferent monopolist serves the high types
only (the Answers' tie-break); see `exercise_3_5_ii_tiebreak` for the other one. -/
theorem exercise_3_5_ii :
    quadSurplus 2 1 = 1 / 4 ∧ quadSurplus 3 1 = 2 / 3 ∧
      quadSurplus 2 1 = (1 - 5 / 8) * quadSurplus 3 1 ∧
      (∀ P, IsMaxOn (noTieProfit (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0) Set.univ P ↔
        P = 1 / 4 ∨ P = 2 / 3) ∧
      noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (2 / 3) = 1 / 4 ∧
      twoPartPrice (5 / 8) 2 3 1 = 7 / 6 ∧
      (∀ p, twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 p ≤
        twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6)) ∧
      twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6) = 49 / 192 ∧
      (∀ p A, A ≤ typeNetSurplus quadV 3 p (quadDemandCut 3 p) →
        (1 - 5 / 8) * (A - 0 + (p - 1) * quadDemandCut 3 p) ≤ 1 / 4) ∧
      (1 / 4 : ℝ) < 49 / 192 ∧
      twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) =
        461 / 1152 ∧
      noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (2 / 3) <
        twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) := by
  have s1 : quadSurplus 2 1 = 1 / 4 := by norm_num [quadSurplus]
  have s2 : quadSurplus 3 1 = 2 / 3 := by norm_num [quadSurplus]
  have w : noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (2 / 3) = 1 / 4 := by
    rw [s1, s2]; norm_num [noTieWelfare]
  have hp3 : twoPartPrice (5 / 8) 2 3 1 = 7 / 6 := by
    unfold twoPartPrice; rw [tiein_ex35_harmonicMean]; norm_num
  have hprof : twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6) =
      49 / 192 := by
    rw [tiein_ex35_twoPart]; norm_num [quadSurplus, quadDemand]
  refine ⟨s1, s2, by rw [s1, s2]; norm_num, fun P => ?_, w, hp3, fun p => ?_, hprof,
    fun p A hA => ?_, by norm_num, tiein_ex35_tieInWelfare, by
      rw [w, tiein_ex35_tieInWelfare]; norm_num⟩
  · rw [tiein_noTie_isMaxOn_iff (by norm_num) (by rw [s1]; norm_num)
      (by rw [s1, s2]; norm_num), s1, s2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨h, by norm_num⟩
      · exact Or.inr ⟨h, by norm_num⟩
  · rw [← hp3]
    exact claim_3_3_1_3_d (by norm_num) (by rw [tiein_ex35_harmonicMean]; norm_num)
      (by rw [tiein_ex35_harmonicMean]; norm_num) p
  · have h3 : (0 : ℝ) < 3 := by norm_num
    have hb := tiein_highOnly_le (lam := 5 / 8) (c := 1) (c₀ := 0) (by norm_num)
      (quadDemandCut_isTypeDemand h3 1) (quadDemandCut_isTypeDemand h3 p) hA
    have hc : quadDemandCut 3 1 = quadDemand 3 1 :=
      max_eq_right (claim_3_3_1_d h3 (by norm_num)).1.1
    have hS : typeNetSurplus quadV 3 1 (quadDemandCut 3 1) = 2 / 3 := by
      rw [hc]; have := claim_3_3_1_e h3 1; unfold typeSurplus at this; rw [this, s2]
    rw [hS] at hb
    linarith

/-- **Exercise 3.5(ii)**, the other tie-break (Tirole, p. 148; correction). At the exercise's
numbers the monopolist is indifferent without tie-ins; if he then serves both types
(`P = S₁(c) = 1/4`, also optimal by `exercise_3_5_ii`) the social surplus is the first best
`lam S₁(c) + (1 − lam)S₂(c) = 13/32`, which exceeds the tie-in surplus `461/1152`: prohibiting
tie-ins then increases welfare. -/
theorem exercise_3_5_ii_tiebreak :
    IsMaxOn (noTieProfit (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0) Set.univ (1 / 4) ∧
      noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (1 / 4) = 13 / 32 ∧
      twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) <
        noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (1 / 4) := by
  have s1 : quadSurplus 2 1 = 1 / 4 := by norm_num [quadSurplus]
  have s2 : quadSurplus 3 1 = 2 / 3 := by norm_num [quadSurplus]
  have w : noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (1 / 4) = 13 / 32 := by
    rw [s1, s2]; norm_num [noTieWelfare]
  refine ⟨(exercise_3_5_ii.2.2.2.1 (1 / 4)).2 (Or.inl rfl), w, ?_⟩
  rw [w, tiein_ex35_tieInWelfare]; norm_num

/-- **Exercise 3.5(ii)**, the Answers' price (Tirole, p. 164; correction). The Answers call the
optimal two-part price "`p = 7/8`"; it is `p₃ = c/(2 − θ/θ₁) = 7/6`. The printed value is below
`c = 1` and earns strictly less, `245/1024 < 49/192`. -/
theorem exercise_3_5_answer_price :
    twoPartPrice (5 / 8) 2 3 1 = 7 / 6 ∧ twoPartPrice (5 / 8) 2 3 1 ≠ 7 / 8 ∧ (7 / 8 : ℝ) < 1 ∧
      twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 8) = 245 / 1024 ∧
      twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 8) <
        twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6) := by
  have hp3 := exercise_3_5_ii.2.2.2.2.2.1
  have h78 : twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 8) =
      245 / 1024 := by
    rw [tiein_ex35_twoPart]; norm_num [quadSurplus, quadDemand]
  refine ⟨hp3, by rw [hp3]; norm_num, by norm_num, h78, ?_⟩
  rw [h78, exercise_3_5_ii.2.2.2.2.2.2.2.1]; norm_num

end TIO.PriceDiscrimination
