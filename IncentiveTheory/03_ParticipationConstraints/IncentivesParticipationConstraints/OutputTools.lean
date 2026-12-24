/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OutputChoice

/-!
# Output choice with ordering constraints and kinked objectives

Laffont and Martimort, Chapter 3. The reduced programs of the chapter are separable in outputs, with
one of two complications: an ordering constraint between two outputs (bunching, Sections 3.2, 3.3)
or a kink, produced by a participation or liability constraint that starts to bind (Sections 3.4,
3.6). Both are solved here without calculus of variations.

* `conc_*`: the facts on `output S c` of `IncentivesRentExtraction.OutputChoice` for a gross surplus
  `S` that need not be increasing (`ConcaveFn S S'`).
* `StrictMax J q`: `q` is the only maximiser of `J` over `q ≥ 0`.
* `orderedMax`, `ordered_max`: maximising `a (S x - c x) + b (S y - d y)` over `x ≥ y ≥ 0`. If
  `c ≤ d` the two outputs are chosen separately, otherwise they are equal and chosen for the average
  cost.
* `kink_low`, `kink_mid`, `kink_high`: maximising `S x - c x - k max(T, x)`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

variable {S S' : ℝ → ℝ}

/-- `output S c` maximises `S(q) - c q` when `S'` falls below `c` somewhere. -/
theorem conc_spec (h : ConcaveFn S S') {c : ℝ} (hb : ∃ b, 0 < b ∧ S' b < c) :
    OutputMax (fun x => S x - c * x) (output S c) := by
  have hex := (h.sub_linear c).exists_max (hb.imp fun _ hx => ⟨hx.1, sub_neg.2 hx.2⟩)
  rw [output, dite_eq_left hex]
  exact hex.choose_spec

/-- A maximiser of `S(q) - c q` equals `output S c`. -/
theorem conc_eq (h : ConcaveFn S S') {c q : ℝ} (hq : OutputMax (fun x => S x - c * x) q) :
    output S c = q := by
  have hex : ∃ q, OutputMax (fun x => S x - c * x) q := ⟨q, hq⟩
  refine (h.sub_linear c).max_unique ?_ hq
  rw [output, dite_eq_left hex]
  exact hex.choose_spec

/-- A positive output maximises `S(q) - c q` iff `S'(q) = c`. -/
theorem conc_iff_foc (h : ConcaveFn S S') {c q : ℝ} (hq : 0 < q) :
    OutputMax (fun x => S x - c * x) q ↔ S' q = c :=
  ((h.sub_linear c).max_iff_foc hq).trans sub_eq_zero

/-- A positive solution of `S'(q) = c` equals `output S c`. -/
theorem conc_eq_of_foc (h : ConcaveFn S S') {c q : ℝ} (hq : 0 < q) (hd : S' q = c) :
    output S c = q := conc_eq h ((conc_iff_foc h hq).2 hd)

/-- The output is positive iff `S'` exceeds the marginal cost somewhere. -/
theorem conc_pos_iff (h : ConcaveFn S S') {c q : ℝ} (hq : OutputMax (fun x => S x - c * x) q) :
    0 < q ↔ ∃ a, 0 < a ∧ c < S' a :=
  ((h.sub_linear c).max_pos_iff hq).trans
    (exists_congr fun _ => and_congr_right fun _ => sub_pos)

/-- Outputs weakly decrease with the marginal cost. -/
theorem conc_anti (h : ConcaveFn S S') {c d q x : ℝ} (hcd : c ≤ d)
    (hq : OutputMax (fun x => S x - c * x) q) (hx : OutputMax (fun x => S x - d * x) x) :
    x ≤ q := by
  rcases hcd.lt_or_eq with hlt | rfl
  · have h1 := hq.2 x hx.1
    have h2 := hx.2 q hq.1
    simp only at h1 h2
    by_contra hc
    nlinarith [not_le.1 hc]
  · exact ((h.sub_linear c).max_unique hx hq).le

/-- A positive output strictly decreases with the marginal cost. -/
theorem conc_strictAnti (h : ConcaveFn S S') {c d q x : ℝ} (hcd : c < d)
    (hq : OutputMax (fun x => S x - c * x) q) (hx : OutputMax (fun x => S x - d * x) x)
    (hq0 : 0 < q) : x < q := by
  refine lt_of_le_of_ne (conc_anti h hcd.le hq hx) ?_
  rintro rfl
  have h1 := (conc_iff_foc h hq0).1 hq
  have h2 := (conc_iff_foc h hq0).1 hx
  linarith

/-- Any other output does strictly worse than `output S c`. -/
theorem conc_strict (h : ConcaveFn S S') {c q x : ℝ}
    (hq : OutputMax (fun x => S x - c * x) q) (hx : 0 ≤ x) (hne : x ≠ q) :
    S x - c * x < S q - c * q := (h.sub_linear c).max_strict hq hx hne

/-- `q` is the only maximiser of `J` over nonnegative outputs. -/
def StrictMax (J : ℝ → ℝ) (q : ℝ) : Prop := 0 ≤ q ∧ ∀ x, 0 ≤ x → x ≠ q → J x < J q

theorem StrictMax.le {J : ℝ → ℝ} {q x : ℝ} (h : StrictMax J q) (hx : 0 ≤ x) : J x ≤ J q := by
  rcases eq_or_ne x q with rfl | hne
  · exact le_rfl
  · exact (h.2 x hx hne).le

theorem StrictMax.eq {J : ℝ → ℝ} {q x : ℝ} (h : StrictMax J q) (hx : 0 ≤ x) (he : J q ≤ J x) :
    x = q := by
  by_contra hne
  exact absurd (h.2 x hx hne) (not_lt.2 he)

/-- A strictly concave surplus net of a linear cost has `output S c` as its strict maximiser. -/
theorem conc_strictMax (h : ConcaveFn S S') {c : ℝ} (hb : ∃ b, 0 < b ∧ S' b < c) :
    StrictMax (fun x => S x - c * x) (output S c) :=
  ⟨(conc_spec h hb).1, fun _ hx hne => conc_strict h (conc_spec h hb) hx hne⟩

/-! ## Two outputs with an ordering constraint -/

/-- The common cost of two pooled outputs: the average of `c` and `d` with weights `a`, `b`. -/
noncomputable def poolCost (a b c d : ℝ) : ℝ := (a * c + b * d) / (a + b)

/-- The output pair `(x, y)`, `x ≥ y`, that maximises `a (S x - c x) + b (S y - d y)`: separate
outputs if `c ≤ d`, a common output for the average cost otherwise. -/
noncomputable def orderedMax (S : ℝ → ℝ) (a b c d : ℝ) : ℝ × ℝ :=
  open Classical in
  if c ≤ d then (output S c, output S d)
  else (output S (poolCost a b c d), output S (poolCost a b c d))

theorem orderedMax_sep {a b c d : ℝ} (hcd : c ≤ d) :
    orderedMax S a b c d = (output S c, output S d) := by
  rw [orderedMax, ite_eq_left hcd]

theorem orderedMax_pool {a b c d : ℝ} (hcd : d < c) :
    orderedMax S a b c d = (output S (poolCost a b c d), output S (poolCost a b c d)) := by
  rw [orderedMax, ite_eq_right (not_le.2 hcd)]

theorem poolCost_between {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hcd : d < c) :
    d < poolCost a b c d ∧ poolCost a b c d < c := by
  have h := add_pos ha hb
  unfold poolCost
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

/-- **Bunching of two outputs.** Let `a, b > 0` and let `S'` fall below both costs somewhere. Among
all pairs `x ≥ y ≥ 0` the pair `orderedMax` is the only maximiser of
`a (S x - c x) + b (S y - d y)`. -/
theorem ordered_max (h : ConcaveFn S S') {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∃ z, 0 < z ∧ S' z < c) (hd : ∃ z, 0 < z ∧ S' z < d) :
    (0 ≤ (orderedMax S a b c d).2 ∧ (orderedMax S a b c d).2 ≤ (orderedMax S a b c d).1) ∧
    ∀ x y, 0 ≤ y → y ≤ x →
      a * (S x - c * x) + b * (S y - d * y) ≤
        a * (S (orderedMax S a b c d).1 - c * (orderedMax S a b c d).1) +
          b * (S (orderedMax S a b c d).2 - d * (orderedMax S a b c d).2) ∧
      (a * (S (orderedMax S a b c d).1 - c * (orderedMax S a b c d).1) +
          b * (S (orderedMax S a b c d).2 - d * (orderedMax S a b c d).2) ≤
        a * (S x - c * x) + b * (S y - d * y) →
          x = (orderedMax S a b c d).1 ∧ y = (orderedMax S a b c d).2) := by
  rcases le_or_gt c d with hcd | hcd
  · rw [orderedMax_sep hcd]
    have h1 := conc_strictMax h hc
    have h2 := conc_strictMax h hd
    refine ⟨⟨h2.1, conc_anti h hcd (conc_spec h hc) (conc_spec h hd)⟩, fun x y hy hyx => ?_⟩
    have hx := hy.trans hyx
    have e1 := mul_le_mul_of_nonneg_left (h1.le hx) ha.le
    have e2 := mul_le_mul_of_nonneg_left (h2.le hy) hb.le
    simp only at e1 e2 ⊢
    refine ⟨by linarith, fun he => ⟨h1.eq hx ?_, h2.eq hy ?_⟩⟩
    · exact le_of_mul_le_mul_left (by linarith) ha
    · exact le_of_mul_le_mul_left (by linarith) hb
  · rw [orderedMax_pool hcd]
    have hm := poolCost_between ha hb hcd
    have hab := add_pos ha hb
    have hp : a * c + b * d = poolCost a b c d * (a + b) := by
      unfold poolCost; field_simp
    set p := poolCost a b c d
    have h1 := conc_strictMax h (c := p) (hd.imp fun _ hz => ⟨hz.1, hz.2.trans hm.1⟩)
    refine ⟨⟨h1.1, le_rfl⟩, fun x y hy hyx => ?_⟩
    have hx := hy.trans hyx
    have e1 := mul_le_mul_of_nonneg_left (h1.le hx) ha.le
    have e2 := mul_le_mul_of_nonneg_left (h1.le hy) hb.le
    simp only at e1 e2 ⊢
    set P := output S p
    have k : a * (c - p) = b * (p - d) := by linarith
    have k0 : 0 ≤ a * (c - p) * (x - y) :=
      mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)
    have r1 : a * (S x - c * x) + b * (S y - d * y) =
        a * (S x - p * x) + b * (S y - p * y) - a * (c - p) * (x - y) := by
      linear_combination (-y) * k
    have r2 : a * (S P - c * P) + b * (S P - d * P) =
        a * (S P - p * P) + b * (S P - p * P) := by
      linear_combination (-P) * k
    rw [r1, r2]
    refine ⟨by linarith, fun he => ⟨h1.eq hx ?_, h1.eq hy ?_⟩⟩
    · exact le_of_mul_le_mul_left (by linarith) ha
    · exact le_of_mul_le_mul_left (by linarith) hb

/-! ## A kinked objective -/

/-- The objective `S x - c x - k max(T, x)`: the marginal cost is `c` below the kink `T` and `c + k`
above it. -/
noncomputable def kinkObj (S : ℝ → ℝ) (c k T x : ℝ) : ℝ := S x - c * x - k * max T x

theorem kinkObj_le_right {c k T x : ℝ} (hk : 0 ≤ k) :
    kinkObj S c k T x ≤ S x - (c + k) * x := by
  have := mul_le_mul_of_nonneg_left (le_max_right T x) hk
  unfold kinkObj; linarith

theorem kinkObj_le_left {c k T x : ℝ} (hk : 0 ≤ k) : kinkObj S c k T x ≤ S x - c * x - k * T := by
  have := mul_le_mul_of_nonneg_left (le_max_left T x) hk
  unfold kinkObj; linarith

/-- If the kink lies below the output for the high marginal cost `c + k`, that output is the
maximiser. -/
theorem kink_low (h : ConcaveFn S S') {c k T a : ℝ} (hk : 0 ≤ k)
    (ha : OutputMax (fun x => S x - (c + k) * x) a) (hT : T ≤ a) :
    StrictMax (kinkObj S c k T) a := by
  refine ⟨ha.1, fun x hx hne => ?_⟩
  have h1 := conc_strict h ha hx hne
  have h2 : kinkObj S c k T a = S a - (c + k) * a := by
    unfold kinkObj; rw [max_eq_right hT]; ring
  rw [h2]
  exact (kinkObj_le_right hk).trans_lt h1

/-- If the kink lies above the output for the low marginal cost `c`, that output is the
maximiser. -/
theorem kink_high (h : ConcaveFn S S') {c k T b : ℝ} (hk : 0 ≤ k)
    (hb : OutputMax (fun x => S x - c * x) b) (hT : b ≤ T) : StrictMax (kinkObj S c k T) b := by
  refine ⟨hb.1, fun x hx hne => ?_⟩
  have h1 := conc_strict h hb hx hne
  have h2 : kinkObj S c k T b = S b - c * b - k * T := by
    unfold kinkObj; rw [max_eq_left hT]
  rw [h2]
  exact (kinkObj_le_left hk).trans_lt (by linarith)

/-- `S x - c x` is strictly increasing on `[0, T]` if `S' > c` on `(0, T)`. -/
theorem conc_strictMonoOn (h : ConcaveFn S S') {c T : ℝ} (hd : ∀ x, 0 < x → x < T → c < S' x) :
    StrictMonoOn (fun x => S x - c * x) (Set.Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
    ((h.sub_linear c).cont.mono fun x hx => hx.1) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [((h.sub_linear c).deriv x hx.1).deriv]
  exact sub_pos.2 (hd x hx.1 hx.2)

/-- If the kink lies above the output `a` for the high marginal cost, and `S'` exceeds the low
marginal cost everywhere below the kink, the maximiser is the kink. -/
theorem kink_mid (h : ConcaveFn S S') {c k T a : ℝ} (hk : 0 ≤ k)
    (ha : OutputMax (fun x => S x - (c + k) * x) a) (hT : a ≤ T)
    (hd : ∀ x, 0 < x → x < T → c < S' x) : StrictMax (kinkObj S c k T) T := by
  have hT0 := ha.1.trans hT
  refine ⟨hT0, fun x hx hne => ?_⟩
  have h2 : kinkObj S c k T T = S T - (c + k) * T := by
    unfold kinkObj; rw [max_self]; ring
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := conc_strictMonoOn h hd ⟨hx, hlt.le⟩ ⟨hT0, le_rfl⟩ hlt
    refine (kinkObj_le_left hk).trans_lt ?_
    rw [h2]; linarith
  · have := (h.sub_linear (c + k)).lt_of_max_lt ha hT hlt
    rw [h2]
    exact (kinkObj_le_right hk).trans_lt this

/-- `S'` exceeds `c` to the left of the output for the marginal cost `c`. -/
theorem conc_deriv_gt (h : ConcaveFn S S') {c b x : ℝ}
    (hb : OutputMax (fun x => S x - c * x) b) (h0 : 0 < x) (hx : x < b) : c < S' x :=
  sub_pos.1 ((h.sub_linear c).deriv_pos_of_lt hb h0 hx)

/-- `S'` is below `c` to the right of the output for the marginal cost `c`. -/
theorem conc_deriv_lt (h : ConcaveFn S S') {c b x : ℝ}
    (hb : OutputMax (fun x => S x - c * x) b) (hx : b < x) : S' x < c :=
  sub_neg.1 ((h.sub_linear c).deriv_neg_of_gt hb hx)

end Incentives.ParticipationConstraints
