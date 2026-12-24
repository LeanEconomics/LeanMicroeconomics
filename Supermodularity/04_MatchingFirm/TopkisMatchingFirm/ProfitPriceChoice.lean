/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmModel
import TopkisSupermodularFunctions.LogSupermodular

/-!
# Choosing the price when demand is log-supermodular

The algebra behind Theorem 3.3.2 and Corollary 3.3.2 of Topkis, *Supermodularity and
Complementarity*, pp. 109-115, on one lattice of variables.

The signs are such that everything increases: `u = -p` is minus the price, `d = -c` is minus the
unit production cost, `w` is the vector of the other variables, `ν u w` is the demand at price
`-u`. Revenue minus production cost is `priceMargin ν u d w = (d - u) ν(u, w)`; it is positive when
`u < d`, that is, when the price is above the unit cost.

* `priceMargin_exchange`: with a log-supermodular demand, the margin is log-supermodular where the
  price is above the cost.
* `priceMargin_max_...`: the maximum over the price is positive, increasing, log-supermodular, and
  so supermodular (Lemma 2.6.6(a)), and convex in `d`.
* `priceMargin_argmax_inducedLE`: the optimal `u` increases with `(d, w)` and the set of prices.
* `priceMargin_joint`: joint optimality of the price and other variables is preserved by meets and
  joins. This gives more than the book states in Theorem 3.3.2(e).
* `twoStage_...`: the two-stage argument of the book for part (e).
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Revenue minus linear production cost, `(p - c) ν`, in the variables `u = -p` and `d = -c`. -/
def priceMargin {L : Type*} (ν : ℝ → L → ℝ) (u d : ℝ) (w : L) : ℝ := (d - u) * ν u w

/-- The function `log (d - u)` is supermodular where `u < d`, in the product form. -/
theorem priceMargin_scalar {u₁ u₂ d₁ d₂ : ℝ} (h₁ : u₁ < d₁) (h₂ : u₂ < d₂) :
    0 < d₁ ⊔ d₂ - u₁ ⊔ u₂ ∧ 0 < d₁ ⊓ d₂ - u₁ ⊓ u₂ ∧
      (d₁ - u₁) * (d₂ - u₂) ≤ (d₁ ⊔ d₂ - u₁ ⊔ u₂) * (d₁ ⊓ d₂ - u₁ ⊓ u₂) := by
  rcases le_total u₁ u₂ with h | h <;> rcases le_total d₁ d₂ with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
    refine ⟨by linarith, by linarith, ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- **The margin is log-supermodular where the price is above the cost.** -/
theorem priceMargin_exchange {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U : Set ℝ} {N : Set L}
    (hN : IsSublattice N) (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    {u₁ u₂ d₁ d₂ : ℝ} {w₁ w₂ : L} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N)
    (h₁ : u₁ < d₁) (h₂ : u₂ < d₂) :
    0 < priceMargin ν (u₁ ⊔ u₂) (d₁ ⊔ d₂) (w₁ ⊔ w₂) ∧
      0 < priceMargin ν (u₁ ⊓ u₂) (d₁ ⊓ d₂) (w₁ ⊓ w₂) ∧
      priceMargin ν u₁ d₁ w₁ * priceMargin ν u₂ d₂ w₂ ≤
        priceMargin ν (u₁ ⊔ u₂) (d₁ ⊔ d₂) (w₁ ⊔ w₂) *
          priceMargin ν (u₁ ⊓ u₂) (d₁ ⊓ d₂) (w₁ ⊓ w₂) := by
  have hU : IsSublattice U := LinearOrder.isSublattice U
  obtain ⟨hpos, hlog⟩ := (claim_2_6_logSupermodular_iff (hU.prod hN)).1 hν
  obtain ⟨h3, h4, h5⟩ := priceMargin_scalar h₁ h₂
  have h6 := hpos (u₁ ⊔ u₂, w₁ ⊔ w₂) ⟨hU.supClosed hu₁ hu₂, hN.supClosed hw₁ hw₂⟩
  have h7 := hpos (u₁ ⊓ u₂, w₁ ⊓ w₂) ⟨hU.infClosed hu₁ hu₂, hN.infClosed hw₁ hw₂⟩
  have h8 := hlog (x := (u₁, w₁)) ⟨hu₁, hw₁⟩ (y := (u₂, w₂)) ⟨hu₂, hw₂⟩
  have h9 := mul_pos (hpos (u₁, w₁) ⟨hu₁, hw₁⟩) (hpos (u₂, w₂) ⟨hu₂, hw₂⟩)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h6 h7 h8 h9
  refine ⟨mul_pos h3 h6, mul_pos h4 h7, ?_⟩
  unfold priceMargin
  calc (d₁ - u₁) * ν u₁ w₁ * ((d₂ - u₂) * ν u₂ w₂)
      = ((d₁ - u₁) * (d₂ - u₂)) * (ν u₁ w₁ * ν u₂ w₂) := by ring
    _ ≤ ((d₁ ⊔ d₂ - u₁ ⊔ u₂) * (d₁ ⊓ d₂ - u₁ ⊓ u₂)) *
        (ν (u₁ ⊔ u₂) (w₁ ⊔ w₂) * ν (u₁ ⊓ u₂) (w₁ ⊓ w₂)) :=
        mul_le_mul h5 h8 h9.le (mul_pos h3 h4).le
    _ = _ := by ring

/-- A margin at least as large as a positive one has the price above the cost. -/
theorem priceMargin_lt_of_pos {L : Type*} {ν : ℝ → L → ℝ} {u d : ℝ} {w : L} (hν : 0 < ν u w)
    (h : 0 < priceMargin ν u d w) : u < d :=
  sub_pos.1 (pos_of_mul_pos_left h hν.le)

/-- The margin is increasing in `(d, w)` where the price is above the cost. -/
theorem priceMargin_mono {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {N : Set L} {u d₁ d₂ : ℝ}
    {w₁ w₂ : L} (hν : ∀ w ∈ N, 0 < ν u w) (hm : MonotoneOn (ν u) N) (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N)
    (h : u < d₁) (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) : priceMargin ν u d₁ w₁ ≤ priceMargin ν u d₂ w₂ :=
  mul_le_mul (by linarith) (hm hw₁ hw₂ hw) (hν _ hw₁).le (by linarith)

/-- The maximal margin over the prices is positive. -/
theorem priceMargin_max_pos {L : Type*} {ν : ℝ → L → ℝ} {U : Set ℝ} {d m : ℝ} {w : L}
    (hν : ∀ u ∈ U, 0 < ν u w) (hd : ∃ u ∈ U, u < d)
    (hm : IsGreatest ((fun u => priceMargin ν u d w) '' U) m) : 0 < m := by
  obtain ⟨u, hu, hud⟩ := hd
  exact (mul_pos (sub_pos.2 hud) (hν u hu)).trans_le (hm.2 ⟨u, hu, rfl⟩)

/-- **The maximal margin over the prices** is increasing, log-supermodular and supermodular in
`(d, w)`: the proof of Theorem 3.3.2(a) (Topkis, p. 110). -/
theorem priceMargin_max_supermodular {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U D : Set ℝ}
    {N : Set L} (hN : IsSublattice N)
    (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    (hm : ∀ u ∈ U, MonotoneOn (ν u) N) (hD : ∀ d ∈ D, ∃ u ∈ U, u < d) {W : ℝ → L → ℝ}
    (hW : ∀ d ∈ D, ∀ w ∈ N, IsGreatest ((fun u => priceMargin ν u d w) '' U) (W d w)) :
    MonotoneOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) ∧
      LogSupermodularOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) ∧
      SupermodularOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) := by
  have hDs : IsSublattice D := LinearOrder.isSublattice D
  have hpos : ∀ d ∈ D, ∀ w ∈ N, 0 < W d w := fun d hd w hw =>
    priceMargin_max_pos (fun u hu => hν.1 (u, w) ⟨hu, hw⟩) (hD d hd) (hW d hd w hw)
  have hopt : ∀ d ∈ D, ∀ w ∈ N, ∃ u ∈ U, u < d ∧ priceMargin ν u d w = W d w := by
    intro d hd w hw
    obtain ⟨u, hu, he⟩ := (hW d hd w hw).1
    simp only at he
    exact ⟨u, hu, priceMargin_lt_of_pos (hν.1 (u, w) ⟨hu, hw⟩) (he ▸ hpos d hd w hw), he⟩
  have h1 : MonotoneOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) := by
    rintro ⟨d, w⟩ ⟨hd, hw⟩ ⟨d', w'⟩ ⟨hd', hw'⟩ ⟨h1, h2⟩
    simp only at hd hw hd' hw' h1 h2 ⊢
    obtain ⟨u, hu, hud, he⟩ := hopt d hd w hw
    rw [← he]
    exact (priceMargin_mono (fun w hw => hν.1 (u, w) ⟨hu, hw⟩) (hm u hu) hw hw' hud h1 h2).trans
      ((hW d' hd' w' hw').2 ⟨u, hu, rfl⟩)
  have h2 : LogSupermodularOn (fun q : ℝ × L => W q.1 q.2) (D ×ˢ N) := by
    refine (claim_2_6_logSupermodular_iff (hDs.prod hN)).2
      ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
    rintro ⟨d, w⟩ ⟨hd, hw⟩ ⟨d', w'⟩ ⟨hd', hw'⟩
    simp only at hd hw hd' hw'
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    obtain ⟨u, hu, hud, he⟩ := hopt d hd w hw
    obtain ⟨u', hu', hud', he'⟩ := hopt d' hd' w' hw'
    obtain ⟨h3, h4, h5⟩ := priceMargin_exchange hN hν hu hu' hw hw' hud hud'
    have hU : IsSublattice U := LinearOrder.isSublattice U
    rw [← he, ← he']
    exact h5.trans (mul_le_mul
      ((hW _ (hDs.supClosed hd hd') _ (hN.supClosed hw hw')).2 ⟨_, hU.supClosed hu hu', rfl⟩)
      ((hW _ (hDs.infClosed hd hd') _ (hN.infClosed hw hw')).2 ⟨_, hU.infClosed hu hu', rfl⟩)
      h4.le (hpos _ (hDs.supClosed hd hd') _ (hN.supClosed hw hw')).le)
  exact ⟨h1, h2, lemma_2_6_6_a (hDs.prod hN) (.inl h1) h2⟩

/-- The maximal margin over the prices is convex in `d`, as a maximum of affine functions (Topkis,
p. 114). -/
theorem priceMargin_max_convex {L : Type*} {ν : ℝ → L → ℝ} {U D : Set ℝ} (hD : Convex ℝ D) {w : L}
    {W : ℝ → ℝ} (hW : ∀ d ∈ D, IsGreatest ((fun u => priceMargin ν u d w) '' U) (W d)) :
    ConvexOn ℝ D W := by
  refine ⟨hD, fun d hd d' hd' a b ha hb hab => ?_⟩
  obtain ⟨u, hu, he⟩ := (hW _ (hD hd hd' ha hb hab)).1
  have h1 := mul_le_mul_of_nonneg_left ((hW d hd).2 ⟨u, hu, rfl⟩) ha
  have h2 := mul_le_mul_of_nonneg_left ((hW d' hd').2 ⟨u, hu, rfl⟩) hb
  rw [← he]
  simp only [priceMargin, smul_eq_mul] at h1 h2 ⊢
  have h3 : (a * d + b * d' - u) * ν u w = a * ((d - u) * ν u w) + b * ((d' - u) * ν u w) := by
    obtain rfl : b = 1 - a := by linarith
    ring
  linarith

/-- **The optimal price** decreases, that is `u = -p` increases, with `(d, w)` and with the set of
prices, when some price is above the cost: Theorem 3.3.2(b) (Topkis, p. 110). -/
theorem priceMargin_argmax_inducedLE {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U : Set ℝ} {N : Set L}
    (hN : IsSublattice N) (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    {U₁ U₂ : Set ℝ} (hU₁ : U₁ ⊆ U) (hU₂ : U₂ ⊆ U) (hU : InducedLE U₁ U₂) {d₁ d₂ : ℝ} {w₁ w₂ : L}
    (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N) (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) (h₁ : ∃ u ∈ U₁, u < d₁)
    (h₂ : ∃ u ∈ U₂, u < d₂) :
    InducedLE (argmaxOn (fun u => priceMargin ν u d₁ w₁) U₁)
      (argmaxOn (fun u => priceMargin ν u d₂ w₂) U₂) := by
  rintro u ⟨hu, hopt⟩ v ⟨hv, hopt'⟩
  have hp : 0 < priceMargin ν u d₁ w₁ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₁) ⟨hU₁ hu, hw₁⟩) h₁
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hopt z hz⟩
  have hp' : 0 < priceMargin ν v d₂ w₂ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₂) ⟨hU₂ hu, hw₂⟩) h₂
    ⟨⟨v, hv, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hopt' z hz⟩
  obtain ⟨h3, h4, h5⟩ := priceMargin_exchange hN hν (hU₁ hu) (hU₂ hv) hw₁ hw₂
    (priceMargin_lt_of_pos (hν.1 (u, w₁) ⟨hU₁ hu, hw₁⟩) hp)
    (priceMargin_lt_of_pos (hν.1 (v, w₂) ⟨hU₂ hv, hw₂⟩) hp')
  rw [sup_eq_right.2 hd, inf_eq_left.2 hd, sup_eq_right.2 hw, inf_eq_left.2 hw] at *
  obtain ⟨hm, hj⟩ := hU hu hv
  have h6 := hopt _ hm
  have h7 := hopt' _ hj
  simp only at h6 h7
  have h8 : priceMargin ν (u ⊓ v) d₁ w₁ = priceMargin ν u d₁ w₁ :=
    le_antisymm h6 (by nlinarith)
  have h9 : priceMargin ν (u ⊔ v) d₂ w₂ = priceMargin ν v d₂ w₂ :=
    le_antisymm h7 (by nlinarith)
  exact ⟨⟨hm, fun z hz => (hopt z hz).trans_eq h8.symm⟩,
    ⟨hj, fun z hz => (hopt' z hz).trans_eq h9.symm⟩⟩

/-- Arithmetic for `priceMargin_joint`: `r₁`, `r₂` are the margins at two optima with other costs
`k₁`, `k₂`; `rm`, `rj` are the margins at the meet and the join, `q` the margin at a third point. -/
theorem priceMargin_arith {r₁ r₂ rj rm q k₁ k₂ kj km : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hm : 0 < rm)
    (hlog : r₁ * r₂ ≤ rj * rm) (hk : kj + km ≤ k₁ + k₂) (hoptm : rm - km ≤ r₁ - k₁)
    (hoptj : rj - kj ≤ r₂ - k₂) (hoptq : q - kj ≤ r₂ - k₂)
    (h : r₁ ≤ rj ∧ r₂ ≤ q ∨ r₂ ≤ rj ∧ r₁ ≤ q) : rm - km = r₁ - k₁ ∧ rj - kj = r₂ - k₂ := by
  have h3 : r₁ ≤ rj ∧ r₂ ≤ rj := by
    rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine ⟨h4, ?_⟩
      by_contra h6
      rw [not_le] at h6
      nlinarith [mul_lt_mul_of_pos_right h6 hm]
    · refine ⟨?_, h4⟩
      by_contra h6
      rw [not_le] at h6
      nlinarith [mul_lt_mul_of_pos_right h6 hm]
  have hj : 0 < rj := h₁.trans_le h3.1
  have h7 : r₁ + r₂ ≤ rj + rm := by
    by_contra h8
    rw [not_le] at h8
    nlinarith [mul_nonneg (sub_nonneg.2 h3.1) (sub_nonneg.2 h3.2), mul_lt_mul_of_pos_left h8 hj]
  constructor <;> linarith

/-- **Meets and joins of joint optima.** Let `(u₁, d₁, w₁)` and `(u₂, d₂, w₂)` be two points, the
first at least as good as every `(u, meet)` and every `(u, d₁, w₁)`, the second at least as good as
every `(u, join)` and every `(u, d₂, w₂)`, where profit is the margin minus a submodular cost `K`.
Then the meet of the two points is as good as the first and the join is as good as the second. -/
theorem priceMargin_joint {L : Type*} [Lattice L] {ν : ℝ → L → ℝ} {U D : Set ℝ} {N : Set L}
    (hN : IsSublattice N) (hν : LogSupermodularOn (fun q : ℝ × L => ν q.1 q.2) (U ×ˢ N))
    (hm : ∀ u ∈ U, MonotoneOn (ν u) N) (hD : ∀ d ∈ D, ∃ u ∈ U, u < d) {K : ℝ → L → ℝ}
    (hK : SubmodularOn (fun q : ℝ × L => K q.1 q.2) (D ×ˢ N)) {u₁ u₂ d₁ d₂ : ℝ} {w₁ w₂ : L}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hw₁ : w₁ ∈ N) (hw₂ : w₂ ∈ N)
    (h1 : ∀ u ∈ U, priceMargin ν u d₁ w₁ ≤ priceMargin ν u₁ d₁ w₁)
    (h2 : ∀ u ∈ U, priceMargin ν u d₂ w₂ ≤ priceMargin ν u₂ d₂ w₂)
    (hmeet : ∀ u ∈ U, priceMargin ν u (d₁ ⊓ d₂) (w₁ ⊓ w₂) - K (d₁ ⊓ d₂) (w₁ ⊓ w₂) ≤
      priceMargin ν u₁ d₁ w₁ - K d₁ w₁)
    (hjoin : ∀ u ∈ U, priceMargin ν u (d₁ ⊔ d₂) (w₁ ⊔ w₂) - K (d₁ ⊔ d₂) (w₁ ⊔ w₂) ≤
      priceMargin ν u₂ d₂ w₂ - K d₂ w₂) :
    priceMargin ν (u₁ ⊓ u₂) (d₁ ⊓ d₂) (w₁ ⊓ w₂) - K (d₁ ⊓ d₂) (w₁ ⊓ w₂) =
        priceMargin ν u₁ d₁ w₁ - K d₁ w₁ ∧
      priceMargin ν (u₁ ⊔ u₂) (d₁ ⊔ d₂) (w₁ ⊔ w₂) - K (d₁ ⊔ d₂) (w₁ ⊔ w₂) =
        priceMargin ν u₂ d₂ w₂ - K d₂ w₂ := by
  have hU : IsSublattice U := LinearOrder.isSublattice U
  have hp₁ : 0 < priceMargin ν u₁ d₁ w₁ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₁) ⟨hu, hw₁⟩) (hD d₁ hd₁)
    ⟨⟨u₁, hu₁, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz⟩
  have hp₂ : 0 < priceMargin ν u₂ d₂ w₂ := priceMargin_max_pos
    (fun u hu => hν.1 (u, w₂) ⟨hu, hw₂⟩) (hD d₂ hd₂)
    ⟨⟨u₂, hu₂, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact h2 z hz⟩
  have hl₁ := priceMargin_lt_of_pos (hν.1 (u₁, w₁) ⟨hu₁, hw₁⟩) hp₁
  have hl₂ := priceMargin_lt_of_pos (hν.1 (u₂, w₂) ⟨hu₂, hw₂⟩) hp₂
  obtain ⟨-, h4, h5⟩ := priceMargin_exchange hN hν hu₁ hu₂ hw₁ hw₂ hl₁ hl₂
  have hk := submodularOn_iff.1 hK (x := (d₁, w₁)) ⟨hd₁, hw₁⟩ (y := (d₂, w₂)) ⟨hd₂, hw₂⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at hk
  have hj := hN.supClosed hw₁ hw₂
  have hr₁ := priceMargin_mono (fun w hw => hν.1 (u₁, w) ⟨hu₁, hw⟩) (hm u₁ hu₁) hw₁ hj hl₁
    (le_sup_left (b := d₂)) (le_sup_left (b := w₂))
  have hr₂ := priceMargin_mono (fun w hw => hν.1 (u₂, w) ⟨hu₂, hw⟩) (hm u₂ hu₂) hw₂ hj hl₂
    (le_sup_right (a := d₁)) (le_sup_right (a := w₁))
  rcases le_total u₁ u₂ with h | h
  · refine priceMargin_arith (q := priceMargin ν u₁ (d₁ ⊔ d₂) (w₁ ⊔ w₂)) hp₁ hp₂ h4 h5 hk
      (hmeet _ (hU.infClosed hu₁ hu₂)) (hjoin _ (hU.supClosed hu₁ hu₂)) (hjoin _ hu₁)
      (.inr ⟨?_, hr₁⟩)
    rw [sup_eq_right.2 h]
    exact hr₂
  · refine priceMargin_arith (q := priceMargin ν u₂ (d₁ ⊔ d₂) (w₁ ⊔ w₂)) hp₁ hp₂ h4 h5 hk
      (hmeet _ (hU.infClosed hu₁ hu₂)) (hjoin _ (hU.supClosed hu₁ hu₂)) (hjoin _ hu₂)
      (.inl ⟨?_, hr₂⟩)
    rw [sup_eq_left.2 h]
    exact hr₁

/-! ### Two-stage optimization -/

/-- A pair is a joint maximizer exactly when its second part maximizes the optimal value and its
first part is optimal given the second. -/
theorem twoStage_mem_iff {υ α : Type*} {G : υ → α → ℝ} {U : Set υ} {X : Set α} {V : α → ℝ}
    (hV : ∀ x ∈ X, IsGreatest ((fun u => G u x) '' U) (V x)) {u : υ} {x : α} :
    (u, x) ∈ argmaxOn (fun q : υ × α => G q.1 q.2) (U ×ˢ X) ↔
      x ∈ argmaxOn V X ∧ u ∈ argmaxOn (fun u => G u x) U := by
  constructor
  · rintro ⟨⟨hu, hx⟩, h⟩
    simp only at hu hx h
    have h1 : G u x = V x := by
      obtain ⟨v, hv, he⟩ := (hV x hx).1
      exact le_antisymm ((hV x hx).2 ⟨u, hu, rfl⟩) (he ▸ h (v, x) ⟨hv, hx⟩)
    refine ⟨⟨hx, fun y hy => ?_⟩, hu, fun v hv => h (v, x) ⟨hv, hx⟩⟩
    obtain ⟨v, hv, he⟩ := (hV y hy).1
    rw [← he, ← h1]
    exact h (v, y) ⟨hv, hy⟩
  · rintro ⟨⟨hx, h1⟩, hu, h2⟩
    refine ⟨⟨hu, hx⟩, fun q hq => ?_⟩
    obtain ⟨v, hv, he⟩ := (hV x hx).1
    calc G q.1 q.2 ≤ V q.2 := (hV q.2 hq.2).2 ⟨q.1, hq.1, rfl⟩
      _ ≤ V x := h1 _ hq.2
      _ ≤ G u x := he ▸ h2 v hv

/-- **The two-stage argument** (Topkis, proof of Theorem 3.3.2(e), p. 110). The optimal second
parts and, for each second part, the optimal first parts are increasing; the sets of joint optima
are nonempty and compact. Then the sets of joint optima have greatest and least elements, and these
are increasing. The indices `1` and `2` are two parameters, in this order. -/
theorem twoStage_extremes {α : Type*} [Lattice α] [TopologicalSpace α] [OrderClosedTopology α]
    {G₁ G₂ : ℝ → α → ℝ} {U : Set ℝ} {X₁ X₂ : Set α} {V₁ V₂ : α → ℝ}
    (hV₁ : ∀ x ∈ X₁, IsGreatest ((fun u => G₁ u x) '' U) (V₁ x))
    (hV₂ : ∀ x ∈ X₂, IsGreatest ((fun u => G₂ u x) '' U) (V₂ x))
    (h11 : InducedLE (argmaxOn V₁ X₁) (argmaxOn V₁ X₁))
    (h12 : InducedLE (argmaxOn V₁ X₁) (argmaxOn V₂ X₂))
    (h22 : InducedLE (argmaxOn V₂ X₂) (argmaxOn V₂ X₂))
    (g11 : ∀ x ∈ X₁, ∀ y ∈ X₁, x ≤ y →
      InducedLE (argmaxOn (fun u => G₁ u x) U) (argmaxOn (fun u => G₁ u y) U))
    (g12 : ∀ x ∈ X₁, ∀ y ∈ X₂, x ≤ y →
      InducedLE (argmaxOn (fun u => G₁ u x) U) (argmaxOn (fun u => G₂ u y) U))
    (g22 : ∀ x ∈ X₂, ∀ y ∈ X₂, x ≤ y →
      InducedLE (argmaxOn (fun u => G₂ u x) U) (argmaxOn (fun u => G₂ u y) U))
    (hne₁ : (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)).Nonempty)
    (hne₂ : (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂)).Nonempty)
    (hc₁ : IsCompact (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)))
    (hc₂ : IsCompact (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂))) :
    (∃ a b, IsGreatest (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)) a ∧
      IsGreatest (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂)) b ∧ a ≤ b) ∧
    ∃ a b, IsLeast (argmaxOn (fun q : ℝ × α => G₁ q.1 q.2) (U ×ˢ X₁)) a ∧
      IsLeast (argmaxOn (fun q : ℝ × α => G₂ q.1 q.2) (U ×ˢ X₂)) b ∧ a ≤ b := by
  have key : ∀ {G : ℝ → α → ℝ} {X : Set α} {V : α → ℝ},
      (∀ x ∈ X, IsGreatest ((fun u => G u x) '' U) (V x)) →
      (argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X)).Nonempty →
      IsCompact (argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X)) →
      (argmaxOn V X).Nonempty ∧ IsCompact (argmaxOn V X) ∧ ∀ x ∈ argmaxOn V X,
        (∃ u, IsGreatest (argmaxOn (fun u => G u x) U) u) ∧
          ∃ u, IsLeast (argmaxOn (fun u => G u x) U) u := by
    intro G X V hV hne hc
    have him : argmaxOn V X = Prod.snd '' argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, he⟩ := (hV x hx.1).1
        exact ⟨(u, x), (twoStage_mem_iff hV).2 ⟨hx, hu, fun v hv => by
          simp only at he ⊢
          rw [he]
          exact (hV x hx.1).2 ⟨v, hv, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨u, y⟩, h, rfl⟩
        exact ((twoStage_mem_iff hV).1 h).1
    refine ⟨him ▸ hne.image _, him ▸ hc.image continuous_snd, fun x hx => ?_⟩
    have hs : argmaxOn (fun u => G u x) U = (fun u => (u, x)) ⁻¹'
        argmaxOn (fun q : ℝ × α => G q.1 q.2) (U ×ˢ X) := by
      ext u
      exact ⟨fun h => (twoStage_mem_iff hV).2 ⟨hx, h⟩, fun h => ((twoStage_mem_iff hV).1 h).2⟩
    have hs1 : IsClosed (argmaxOn (fun u => G u x) U) :=
      hs ▸ hc.isClosed.preimage (Continuous.prodMk_left x)
    have hs2 : IsCompact (argmaxOn (fun u => G u x) U) :=
      (hc.image continuous_fst).of_isClosed_subset hs1 fun u hu =>
        ⟨(u, x), (twoStage_mem_iff hV).2 ⟨hx, hu⟩, rfl⟩
    have hs3 : (argmaxOn (fun u => G u x) U).Nonempty := by
      obtain ⟨u, hu, he⟩ := (hV x hx.1).1
      exact ⟨u, hu, fun v hv => by
        simp only at he ⊢
        rw [he]
        exact (hV x hx.1).2 ⟨v, hv, rfl⟩⟩
    exact ⟨hs2.exists_isGreatest hs3, hs2.exists_isLeast hs3⟩
  obtain ⟨m1, m2, m3⟩ := key hV₁ hne₁ hc₁
  obtain ⟨n1, n2, n3⟩ := key hV₂ hne₂ hc₂
  obtain ⟨⟨x, y, hx, hy, hxy⟩, ⟨x', y', hx', hy', hxy'⟩⟩ :=
    firm_extremes_pair (inducedLE_self_iff.1 h11) (inducedLE_self_iff.1 h22) h12 m1 n1 m2 n2
  constructor
  · obtain ⟨u, hu⟩ := (m3 x hx.1).1
    obtain ⟨v, hv⟩ := (n3 y hy.1).1
    refine ⟨(u, x), (v, y), ⟨(twoStage_mem_iff hV₁).2 ⟨hx.1, hu.1⟩, ?_⟩,
      ⟨(twoStage_mem_iff hV₂).2 ⟨hy.1, hv.1⟩, ?_⟩,
      ⟨extremes_greatest_le (g12 x hx.1.1 y hy.1.1 hxy) hu hv, hxy⟩⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₁).1 h
      have h3 := hx.2 h1
      exact ⟨le_sup_left.trans (hu.2 (g11 z h1.1 x hx.1.1 h3 h2 hu.1).2), h3⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₂).1 h
      have h3 := hy.2 h1
      exact ⟨le_sup_left.trans (hv.2 (g22 z h1.1 y hy.1.1 h3 h2 hv.1).2), h3⟩
  · obtain ⟨u, hu⟩ := (m3 x' hx'.1).2
    obtain ⟨v, hv⟩ := (n3 y' hy'.1).2
    refine ⟨(u, x'), (v, y'), ⟨(twoStage_mem_iff hV₁).2 ⟨hx'.1, hu.1⟩, ?_⟩,
      ⟨(twoStage_mem_iff hV₂).2 ⟨hy'.1, hv.1⟩, ?_⟩,
      ⟨extremes_least_le (g12 x' hx'.1.1 y' hy'.1.1 hxy') hu hv, hxy'⟩⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₁).1 h
      have h3 := hx'.2 h1
      exact ⟨(hu.2 (g11 x' hx'.1.1 z h1.1 h3 hu.1 h2).1).trans inf_le_right, h3⟩
    · rintro ⟨w, z⟩ h
      obtain ⟨h1, h2⟩ := (twoStage_mem_iff hV₂).1 h
      have h3 := hy'.2 h1
      exact ⟨(hv.2 (g22 y' hy'.1.1 z h1.1 h3 hv.1 h2).1).trans inf_le_right, h3⟩

end Topkis.MatchingFirm
