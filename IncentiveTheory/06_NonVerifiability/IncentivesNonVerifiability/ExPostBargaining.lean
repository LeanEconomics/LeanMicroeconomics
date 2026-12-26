/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte

/-!
# No contract at date 0: ex post offers and ex post bargaining

Laffont and Martimort, Section 6.2 (pp. 233-234): the take-it-or-leave-it offer of Figure 6.1, the
Nash bargaining solution (6.1)-(6.3) of Figure 6.2, and the remark on other ways of sharing the
surplus.

The model is `BasicModel` of Chapter 2. The state is one of the marginal costs `θL`, `θH`; all
results hold for every `θ ≥ θL`, and `output M.S θ` is the first-best output, `qL` or `qH`.

* `IsOfferSPE`, `claim_6_offer_spe`: the ex post game "offer, then accept or reject" and its subgame
  perfect equilibrium outcome.
* `equation_6_1_2`, `equation_6_3`: the maximisation of the Nash product **over individually
  rational agreements**. Without individual rationality program (P) of p. 234 has no solution
  (`equation_6_1_printed_false`): the product is also positive when both parties lose, and it is
  then unbounded.
* `claim_6_efficient_bargaining`: every Pareto efficient individually rational agreement has the
  first-best output, whatever the division of the surplus.
* `claim_6_waiting_detrimental`: if the principal gets only a share of the ex post surplus he
  prefers a contract at the ex ante stage.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- The first-best surplus `W*(θ) = S(q*(θ)) - θ q*(θ)`. -/
noncomputable def bestSurplus (M : BasicModel) (θ : ℝ) : ℝ :=
  M.S (output M.S θ) - θ * output M.S θ

variable {M : BasicModel} {θ : ℝ}

theorem firstBest_spec (hθ : M.θL ≤ θ) : OutputMax (fun x => M.S x - θ * x) (output M.S θ) :=
  M.surplus.output_spec (M.attain_of_le hθ)

theorem bestSurplus_nonneg (hθ : M.θL ≤ θ) : 0 ≤ bestSurplus M θ := by
  have := (firstBest_spec hθ).2 0 le_rfl
  simpa [M.surplus.zero, bestSurplus] using this

theorem surplus_le_best (hθ : M.θL ≤ θ) {q : ℝ} (hq : 0 ≤ q) :
    M.S q - θ * q ≤ bestSurplus M θ := (firstBest_spec hθ).2 q hq

theorem surplus_eq_best_iff (hθ : M.θL ≤ θ) {q : ℝ} (hq : 0 ≤ q) :
    M.S q - θ * q = bestSurplus M θ ↔ q = output M.S θ := by
  refine ⟨fun h => ?_, fun h => by rw [h, bestSurplus]⟩
  by_contra hne
  exact absurd h ((M.surplus.net θ).max_strict (firstBest_spec hθ) hq hne).ne

/-! ### The take-it-or-leave-it offer (Figure 6.1) -/

/-- The principal's payoff from the offer `(q, t)` when the agent accepts exactly the offers in
`acc`; without agreement both parties get zero. -/
noncomputable def offerPayoff (M : BasicModel) (acc : Set (ℝ × ℝ)) (o : ℝ × ℝ) : ℝ :=
  open Classical in if o ∈ acc then M.S o.1 - o.2 else 0

/-- Subgame perfect equilibrium of the ex post game of Figure 6.1 in state `θ`: the agent's
acceptance rule `acc` is optimal after every offer `(q, t)` with `q ≥ 0`, and the principal's offer
`o` is optimal given `acc`. -/
def IsOfferSPE (M : BasicModel) (θ : ℝ) (o : ℝ × ℝ) (acc : Set (ℝ × ℝ)) : Prop :=
  0 ≤ o.1 ∧ (∀ x : ℝ × ℝ, 0 ≤ x.1 → (x ∈ acc → 0 ≤ x.2 - θ * x.1) ∧
    (x ∉ acc → x.2 - θ * x.1 ≤ 0)) ∧
    ∀ x : ℝ × ℝ, 0 ≤ x.1 → offerPayoff M acc x ≤ offerPayoff M acc o

/-- **Section 6.2** (Laffont-Martimort, p. 233). Suppose trade is valuable in state `θ`. The ex post
game has a subgame perfect equilibrium, and in each of them the principal offers the first-best
output with the transfer `θ q*(θ)`, the agent accepts, his rent is zero, and the principal obtains
the whole surplus. -/
theorem claim_6_offer_spe (hθ : M.θL ≤ θ) (hW : 0 < bestSurplus M θ) :
    (∃ o acc, IsOfferSPE M θ o acc) ∧ ∀ o acc, IsOfferSPE M θ o acc →
      o = (output M.S θ, θ * output M.S θ) ∧ o ∈ acc ∧ o.2 - θ * o.1 = 0 ∧
        offerPayoff M acc o = bestSurplus M θ := by
  have hm := firstBest_spec hθ
  constructor
  · refine ⟨(output M.S θ, θ * output M.S θ), {x | 0 ≤ x.2 - θ * x.1}, hm.1, fun x _ =>
      ⟨fun h => h, fun h => (not_le.1 h).le⟩, fun x hx => ?_⟩
    have hin : (output M.S θ, θ * output M.S θ) ∈ {x : ℝ × ℝ | 0 ≤ x.2 - θ * x.1} := by simp
    have h2 : offerPayoff M {x : ℝ × ℝ | 0 ≤ x.2 - θ * x.1} (output M.S θ, θ * output M.S θ) =
        bestSurplus M θ := by simp only [offerPayoff, hin, ↓reduceIte, bestSurplus]
    rw [h2]
    unfold offerPayoff
    split_ifs with h
    · have h3 := surplus_le_best hθ hx
      have h4 : 0 ≤ x.2 - θ * x.1 := h
      linarith
    · exact hW.le
  · rintro o acc ⟨h0, h1, h2⟩
    have hge : bestSurplus M θ ≤ offerPayoff M acc o := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h3 := h2 (output M.S θ, θ * output M.S θ + ε) hm.1
      have h4 : (output M.S θ, θ * output M.S θ + ε) ∈ acc := by
        by_contra hc
        have := (h1 _ hm.1).2 hc
        simp only at this
        linarith
      simp only [offerPayoff, h4, ↓reduceIte] at h3
      unfold offerPayoff bestSurplus
      linarith
    have hacc : o ∈ acc := by
      by_contra hc
      simp only [offerPayoff, hc, ↓reduceIte] at hge
      linarith
    have hpay : offerPayoff M acc o = M.S o.1 - o.2 := by simp only [offerPayoff, hacc, ↓reduceIte]
    rw [hpay] at hge ⊢
    have h5 := (h1 o h0).1 hacc
    have h6 := surplus_le_best hθ h0
    have h7 := (surplus_eq_best_iff hθ h0).1 (by linarith)
    have h8 : o.2 = θ * o.1 := by linarith
    refine ⟨Prod.ext h7 (by rw [h8, h7]), hacc, by linarith, by linarith⟩

/-! ### Ex post bargaining (Figure 6.2) -/

/-- An agreement `(q, t)` is individually rational in state `θ`: `q ≥ 0`, and both parties do at
least as well as without agreement. -/
def IsRational (M : BasicModel) (θ q t : ℝ) : Prop := 0 ≤ q ∧ 0 ≤ M.S q - t ∧ 0 ≤ t - θ * q

/-- **(6.1), (6.2)** (Laffont-Martimort, p. 234), the Nash bargaining solution. Among individually
rational agreements the product `(S(q) - t)(t - θ q)` has exactly one maximiser: the first-best
output with the transfer `(S(q*) + θ q*)/2`. -/
theorem equation_6_1_2 (hθ : M.θL ≤ θ) {q t : ℝ} :
    (IsRational M θ q t ∧ ∀ q' t', IsRational M θ q' t' →
      (M.S q' - t') * (t' - θ * q') ≤ (M.S q - t) * (t - θ * q)) ↔
    q = output M.S θ ∧ t = (M.S (output M.S θ) + θ * output M.S θ) / 2 := by
  have hm := firstBest_spec hθ
  have hW := bestSurplus_nonneg hθ
  have hpq : ∀ q' t', IsRational M θ q' t' →
      (M.S q' - t') * (t' - θ * q') ≤ (bestSurplus M θ / 2) ^ 2 := by
    rintro q' t' ⟨h0, h1, h2⟩
    have h3 := surplus_le_best hθ h0
    nlinarith [sq_nonneg ((M.S q' - t') - (t' - θ * q')),
      mul_self_le_mul_self (add_nonneg h1 h2)
        (show (M.S q' - t') + (t' - θ * q') ≤ bestSurplus M θ by linarith)]
  have hfb : IsRational M θ (output M.S θ) ((M.S (output M.S θ) + θ * output M.S θ) / 2) := by
    unfold bestSurplus at hW
    exact ⟨hm.1, by linarith, by linarith⟩
  have hval : (M.S (output M.S θ) - (M.S (output M.S θ) + θ * output M.S θ) / 2) *
      ((M.S (output M.S θ) + θ * output M.S θ) / 2 - θ * output M.S θ) =
        (bestSurplus M θ / 2) ^ 2 := by
    unfold bestSurplus; ring
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    have h4 := h3 _ _ hfb
    rw [hval] at h4
    have h5 := surplus_le_best hθ h0
    have h6 : (M.S q - t) + (t - θ * q) = bestSurplus M θ := by
      refine le_antisymm (by linarith) ?_
      by_contra hc
      have := mul_self_lt_mul_self (add_nonneg h1 h2) (not_le.1 hc)
      nlinarith [sq_nonneg ((M.S q - t) - (t - θ * q))]
    have h7 : (M.S q - t) - (t - θ * q) = 0 := by
      have : ((M.S q - t) - (t - θ * q)) ^ 2 ≤ 0 := by
        have h8 : (bestSurplus M θ / 2) ^ 2 = ((M.S q - t) + (t - θ * q)) ^ 2 / 4 := by
          rw [h6]; ring
        nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have h8 := (surplus_eq_best_iff hθ h0).1 (by linarith)
    subst h8
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hfb, fun q' t' h => (hpq q' t' h).trans hval.ge⟩

/-- **(6.3)** (Laffont-Martimort, p. 234). At the Nash bargaining solution each party receives half
of the first-best surplus. -/
theorem equation_6_3 :
    let t := (M.S (output M.S θ) + θ * output M.S θ) / 2
    M.S (output M.S θ) - t = bestSurplus M θ / 2 ∧
      t - θ * output M.S θ = bestSurplus M θ / 2 := by
  simp only [bestSurplus]
  constructor <;> ring

/-- **Program (P), p. 234** (Laffont-Martimort), as printed. If the product is maximised over all
outputs `q ≥ 0` and all transfers, without individual rationality, it is unbounded: for large `q`
both parties can lose a lot. So the printed program has no solution. -/
theorem equation_6_1_printed_false (hθ : M.θL ≤ θ) :
    (∀ B : ℝ, ∃ q t, 0 ≤ q ∧ B < (M.S q - t) * (t - θ * q)) ∧
      ¬ ∃ q t, 0 ≤ q ∧ ∀ q' t', 0 ≤ q' →
        (M.S q' - t') * (t' - θ * q') ≤ (M.S q - t) * (t - θ * q) := by
  have key : ∀ B : ℝ, ∃ q t, 0 ≤ q ∧ B < (M.S q - t) * (t - θ * q) := by
    intro B
    obtain ⟨b, hb, hb'⟩ := M.attain_of_le hθ
    set d := θ - M.S' b with hd
    have hd0 : 0 < d := sub_pos.2 hb'
    set D := 2 * (|B| + 1)
    have hD : 0 < D := by positivity
    set q := b + (D + |M.S b - θ * b|) / d with hq
    have hqb : 0 ≤ (D + |M.S b - θ * b|) / d := by positivity
    have hq0 : 0 ≤ q := by linarith
    have h1 := M.surplus.concaveFn.le_tangent hb hq0
    have h2 : d * (q - b) = D + |M.S b - θ * b| := by
      rw [hq, add_sub_cancel_left, mul_div_cancel₀ _ hd0.ne']
    have h3 : M.S q - θ * q ≤ -D := by
      have h4 := le_abs_self (M.S b - θ * b)
      have h5 : M.S' b * (q - b) = θ * (q - b) - d * (q - b) := by rw [hd]; ring
      nlinarith
    refine ⟨q, (M.S q + θ * q) / 2, hq0, ?_⟩
    have h6 : (M.S q - (M.S q + θ * q) / 2) * ((M.S q + θ * q) / 2 - θ * q) =
        (M.S q - θ * q) ^ 2 / 4 := by ring
    rw [h6]
    have h7 : D ^ 2 ≤ (M.S q - θ * q) ^ 2 := by nlinarith
    have h8 : D ^ 2 / 4 = (|B| + 1) ^ 2 := by simp only [D]; ring
    nlinarith [le_abs_self B, abs_nonneg B]
  refine ⟨key, ?_⟩
  rintro ⟨q, t, -, h⟩
  obtain ⟨q', t', h0, h1⟩ := key ((M.S q - t) * (t - θ * q))
  exact absurd (h q' t' h0) (not_le.2 h1)

/-- **Remark, p. 234** (Laffont-Martimort). Any bargaining solution that selects an efficient
agreement gives the first-best volume of trade: an agreement `(q, t)` with `q ≥ 0` is Pareto
efficient (no other agreement is at least as good for both and better for one) iff `q = q*(θ)`. The
transfer is then arbitrary, and it only divides `W*(θ)`. This covers the generalised Nash solution
and the limit of alternating offers, as far as they are efficient. -/
theorem claim_6_efficient_bargaining (hθ : M.θL ≤ θ) {q t : ℝ} (hq : 0 ≤ q) :
    ((¬ ∃ q' t', 0 ≤ q' ∧ M.S q - t ≤ M.S q' - t' ∧ t - θ * q ≤ t' - θ * q' ∧
      (M.S q - t < M.S q' - t' ∨ t - θ * q < t' - θ * q')) ↔ q = output M.S θ) ∧
      (q = output M.S θ → (M.S q - t) + (t - θ * q) = bestSurplus M θ) := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => by rw [h, bestSurplus]; ring⟩
  · by_contra hne
    have h1 := (M.surplus.net θ).max_strict (firstBest_spec hθ) hq hne
    exact h ⟨output M.S θ, t - θ * q + θ * output M.S θ, (firstBest_spec hθ).1, by linarith,
      by linarith, Or.inl (by linarith)⟩
  · rintro rfl ⟨q', t', h0, h1, h2, h3⟩
    have h4 := surplus_le_best hθ h0
    unfold bestSurplus at h4
    rcases h3 with h3 | h3 <;> linarith

theorem firstBestValue_eq :
    M.firstBestValue = M.ν * bestSurplus M M.θL + (1 - M.ν) * bestSurplus M M.θH := rfl

/-- **p. 234** (Laffont-Martimort). Waiting until date 2 is detrimental to the principal if he then
gets only the share `s < 1` of the surplus (`s = 1/2` in (6.3)): a contract signed ex ante with a
risk-neutral agent gives him strictly more. Trade is assumed valuable in the efficient state. -/
theorem claim_6_waiting_detrimental (hL : 0 < M.qL) {s : ℝ} (hs : s < 1) :
    ∃ m, IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ∧
      M.ν * (s * bestSurplus M M.θL) + (1 - M.ν) * (s * bestSurplus M M.θH) < M.payoff m := by
  refine ⟨_, BasicModel.equation_2_61.1, ?_⟩
  rw [(BasicModel.claim_2_exAnte_optimal_iff.2) BasicModel.equation_2_61.1, firstBestValue_eq]
  have h1 := bestSurplus_nonneg (M := M) M.θ_lt.le
  have h2 : 0 < bestSurplus M M.θL := by
    have h3 := (M.surplus.net M.θL).max_strict M.qL_spec le_rfl hL.ne
    change 0 < M.S M.qL - M.θL * M.qL
    simpa [M.surplus.zero] using h3
  have h3 := mul_pos M.ν_pos h2
  have h4 := mul_nonneg M.one_sub_ν_pos.le h1
  nlinarith

end Incentives.NonVerifiability
