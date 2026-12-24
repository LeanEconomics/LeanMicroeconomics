/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.ProfitPriceChoice
import TopkisSupermodularFunctions.ConvexComposition

/-!
# Necessity of a log-supermodular demand, and the three degrees of generality

Topkis, *Supermodularity and Complementarity*, pp. 104-105 and 123-124.

* `theorem_3_3_7`: if the set of optimal prices decreases with the parameter for each unit cost and
  each set of prices, then demand is log-supermodular in `(-p, t)`. The hypothesis is used only for
  sets of prices that contain a price above the unit cost, and with this restriction
  `theorem_3_3_7_iff` gives an equivalence.
* `claim_3_3_three_degrees`: the remark on pp. 104-105 that the general model is not tractable with
  a variable price, a nonlinear production cost and a demand that depends on all variables. For the
  production costs `c(z)` that are continuous, profit is supermodular in `(p, x, t)` for each of the
  linear demands `β (1 - p) + x + t` if and only if the production cost is linear. With any two of
  the three degrees of generality there are Theorems 3.3.1, 3.3.3 and 3.3.4.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### Theorem 3.3.7 -/

/-- The choice of the unit cost in (3.3.11) of the proof of Theorem 3.3.7 (Topkis, p. 124). For the
prices `p₂ < p₁` and the demands `a = μ(p₁, t)`, `d = μ(p₂, t)`, `e = μ(p₁, s)`, `b = μ(p₂, s)` with
`d e < a b`, there is a unit cost below `p₂` for which `p₁` is better at `t` and `p₂` at `s`. -/
theorem demand_unit_cost {p₁ p₂ a b d e : ℝ} (hp : p₂ < p₁) (ha : 0 < a) (he : 0 < e) (had : a ≤ d)
    (h : d * e < a * b) :
    ∃ c < p₂, (p₂ - c) * d < (p₁ - c) * a ∧ (p₁ - c) * e < (p₂ - c) * b := by
  have h1 : d / a < b / e := by
    rw [div_lt_div_iff₀ ha he]
    linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between h1
  have h2 : 1 < s := ((one_le_div ha).2 had).trans_lt hs1
  have h3 : d < s * a := (div_lt_iff₀ ha).1 hs1
  have h4 : s * e < b := (lt_div_iff₀ he).1 hs2
  have h5 : 0 < s - 1 := sub_pos.2 h2
  have h6 : 0 < (p₁ - p₂) / (s - 1) := div_pos (sub_pos.2 hp) h5
  have h7 : (p₁ - p₂) / (s - 1) * (s - 1) = p₁ - p₂ := div_mul_cancel₀ _ h5.ne'
  refine ⟨p₂ - (p₁ - p₂) / (s - 1), by linarith, ?_, ?_⟩
  · have h8 := mul_lt_mul_of_pos_left h3 h6
    have h9 : (p₁ - (p₂ - (p₁ - p₂) / (s - 1))) = (p₁ - p₂) / (s - 1) * s := by linarith
    rw [h9, sub_sub_cancel]
    linarith
  · have h8 := mul_lt_mul_of_pos_left h4 h6
    have h9 : (p₁ - (p₂ - (p₁ - p₂) / (s - 1))) = (p₁ - p₂) / (s - 1) * s := by linarith
    rw [h9, sub_sub_cancel]
    linarith

/-- **Theorem 3.3.7 from a weaker hypothesis**: the set of optimal prices has to decrease with the
parameter only for sets `P'` that contain a price above the unit cost `c`. -/
theorem demand_log_necessary {τ : Type*} [Lattice τ] {μ : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hpos : ∀ p ∈ P, ∀ t ∈ T, 0 < μ p t)
    (ha : ∀ t ∈ T, AntitoneOn (fun p => μ p t) P)
    (h : ∀ c : ℝ, ∀ P' ⊆ P, (∃ p ∈ P', c < p) →
      DecreasingCorrOn (fun t => argmaxOn (fun p => (p - c) * μ p t) P') T) :
    LogSupermodularOn (fun q : ℝ × τ => μ (-q.1) q.2) ((-P) ×ˢ T) := by
  have hTs : IsSublattice T := by
    constructor
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · intro s hs t ht
      rcases hT.total hs ht with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  have key : ∀ u ∈ -P, ∀ v ∈ -P, u ≤ v → ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      μ (-u) t * μ (-v) s ≤ μ (-v) t * μ (-u) s := by
    intro u hu v hv huv s hs t ht hst
    rcases huv.eq_or_lt with rfl | huv
    · exact le_rfl
    by_contra hcon
    rw [not_le] at hcon
    have hu' : -u ∈ P := hu
    have hv' : -v ∈ P := hv
    have hlt : -v < -u := neg_lt_neg huv
    obtain ⟨c, hc, h1, h2⟩ := demand_unit_cost hlt (hpos _ hu' t ht) (hpos _ hu' s hs)
      (ha t ht hv' hu' hlt.le) hcon
    have h3 := h c {-u, -v} (by rintro p (rfl | rfl) <;> assumption) ⟨-v, .inr rfl, hc⟩ hs ht hst
    have h4 : -u ∈ argmaxOn (fun p => (p - c) * μ p t) {-u, -v} := by
      refine ⟨.inl rfl, ?_⟩
      rintro p (rfl | rfl)
      exacts [le_rfl, h1.le]
    have h5 : -v ∈ argmaxOn (fun p => (p - c) * μ p s) {-u, -v} := by
      refine ⟨.inr rfl, ?_⟩
      rintro p (rfl | rfl)
      exacts [h2.le, le_rfl]
    have h6 := (h3 h4 h5).2.2 (-v) (.inr rfl)
    rw [sup_eq_left.2 hlt.le] at h6
    exact absurd h6 (not_le.2 h2)
  refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice (-P)).prod hTs)).2
    ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨v, t⟩ ⟨hv, ht⟩
  simp only at hu hs hv ht
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total u v with h1 | h1 <;> rcases hT.total hs ht with h2 | h2 <;>
    simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
      sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2]
  · exact (mul_comm _ _).le
  · exact key u hu v hv h1 t ht s hs h2
  · rw [mul_comm]
    exact key v hv u hu h1 s hs t ht h2
  · exact le_rfl

/-- **Theorem 3.3.7** (Topkis, p. 124). Let `T` be a chain, and let demand `μ(p, t)` be positive and
decreasing in the price. If for each unit cost `c` and each set `P'` of prices in `P` the set of
optimal prices is decreasing in `t`, then demand is log-supermodular in `(-p, t)`. -/
theorem theorem_3_3_7 {τ : Type*} [Lattice τ] {μ : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hpos : ∀ p ∈ P, ∀ t ∈ T, 0 < μ p t)
    (ha : ∀ t ∈ T, AntitoneOn (fun p => μ p t) P)
    (h : ∀ c : ℝ, ∀ P' ⊆ P,
      DecreasingCorrOn (fun t => argmaxOn (fun p => (p - c) * μ p t) P') T) :
    LogSupermodularOn (fun q : ℝ × τ => μ (-q.1) q.2) ((-P) ×ˢ T) :=
  demand_log_necessary hT hpos ha fun c P' hP' _ => h c P' hP'

/-- **Theorem 3.3.7 as an equivalence**: for a positive demand that is decreasing in the price, and
a chain of parameters, demand is log-supermodular in `(-p, t)` if and only if the set of optimal
prices is decreasing in `t` for each unit cost and each set of prices with a price above the unit
cost. The other implication is Theorem 3.3.2(b). -/
theorem theorem_3_3_7_iff {τ : Type*} [Lattice τ] {μ : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hT : IsChain (· ≤ ·) T) (hTs : IsSublattice T) (hpos : ∀ p ∈ P, ∀ t ∈ T, 0 < μ p t)
    (ha : ∀ t ∈ T, AntitoneOn (fun p => μ p t) P) :
    LogSupermodularOn (fun q : ℝ × τ => μ (-q.1) q.2) ((-P) ×ˢ T) ↔
      ∀ c : ℝ, ∀ P' ⊆ P, (∃ p ∈ P', c < p) →
        DecreasingCorrOn (fun t => argmaxOn (fun p => (p - c) * μ p t) P') T := by
  refine ⟨fun hlog c P' hP' ⟨r, hr, hcr⟩ s hs t ht hst => ?_, demand_log_necessary hT hpos ha⟩
  have hm : ∃ u ∈ -P', u < -c := ⟨-r, by simpa using hr, by linarith⟩
  have h1 := priceMargin_argmax_inducedLE (ν := fun u t => μ (-u) t) hTs hlog
    (Set.neg_subset_neg.2 hP') (Set.neg_subset_neg.2 hP')
    (inducedLE_self_iff.2 (LinearOrder.isSublattice (-P'))) hs ht (le_refl (-c)) hst hm hm
  have key : ∀ (p : ℝ) (t : τ), p ∈ argmaxOn (fun p => (p - c) * μ p t) P' ↔
      -p ∈ argmaxOn (fun u => priceMargin (fun u t => μ (-u) t) u (-c) t) (-P') := by
    intro p t
    constructor
    · rintro ⟨hp, ho⟩
      refine ⟨by simpa using hp, fun u hu => ?_⟩
      have h2 := ho (-u) hu
      simp only [priceMargin, neg_neg]
      linarith
    · rintro ⟨hp, ho⟩
      have hp' : - -p ∈ P' := hp
      rw [neg_neg] at hp'
      refine ⟨hp', fun r hr => ?_⟩
      have h2 := ho (-r) (by simpa using hr)
      simp only [priceMargin, neg_neg] at h2
      linarith
  intro p hp r hr
  obtain ⟨h2, h3⟩ := h1 ((key r s).1 hr) ((key p t).1 hp)
  constructor
  · rw [key, inf_comm, neg_inf]
    exact h3
  · rw [key, sup_comm, neg_sup]
    exact h2

/-- **An instance of Theorem 3.3.7**, for the equivalence `theorem_3_3_7_iff`: demand `(5 - p) t`
for prices in `[0, 4]` and `t` in `[1, 2]`. -/
theorem theorem_3_3_7_instance :
    (∀ p ∈ Set.Icc (0 : ℝ) 4, ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < (5 - p) * t) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, AntitoneOn (fun p => (5 - p) * t) (Set.Icc 0 4)) ∧
      ∀ c : ℝ, ∀ P' ⊆ Set.Icc (0 : ℝ) 4, (∃ p ∈ P', c < p) →
        DecreasingCorrOn (fun t : ℝ => argmaxOn (fun p => (p - c) * ((5 - p) * t)) P')
          (Set.Icc 1 2) := by
  have hpos : ∀ p ∈ Set.Icc (0 : ℝ) 4, ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < (5 - p) * t :=
    fun p hp t ht => mul_pos (by linarith [hp.2]) (by linarith [ht.1])
  have ha : ∀ t ∈ Set.Icc (1 : ℝ) 2, AntitoneOn (fun p => (5 - p) * t) (Set.Icc 0 4) :=
    fun t ht p _ r _ h => mul_le_mul_of_nonneg_right (by linarith) (by linarith [ht.1])
  refine ⟨hpos, ha, (theorem_3_3_7_iff (μ := fun p t => (5 - p) * t)
    (fun _ _ _ _ _ => le_total _ _) (LinearOrder.isSublattice _) hpos ha).1 ?_⟩
  refine (claim_2_6_logSupermodular_iff
    ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _))).2
      ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  rintro ⟨u, s⟩ - ⟨v, t⟩ -
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  apply le_of_eq
  rcases le_total u v with h | h <;> rcases le_total s t with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
    ring

/-! ### The three degrees of generality -/

/-- The profit with the linear demand `β (1 - p) + x + t` and the production cost `c(z)`. -/
def degreesProfit (c : ℝ → ℝ) (β : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.1 * (β * (1 - q.1) + q.2.1 + q.2.2) - c (β * (1 - q.1) + q.2.1 + q.2.2)

/-- **The general model is not tractable with all three degrees of generality** (Topkis,
pp. 104-105), made precise. Let the production cost `c(z)` be continuous for `z ≥ 0`. Profit is
supermodular in `(p, x, t)`, for prices in `[0, 1]` and for `x, t ≥ 0`, with each of the linear and
nonnegative demands `β (1 - p) + x + t`, `β > 0`, if and only if the production cost is affine. -/
theorem claim_3_3_three_degrees {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Ici 0)) :
    (∀ β > 0, SupermodularOn (degreesProfit c β)
      (Set.Icc 0 1 ×ˢ Set.Ici 0 ×ˢ Set.Ici 0)) ↔ IsAffineOn c (Set.Ici 0) := by
  constructor
  · intro h
    have m0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
    have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine isAffineOn_of_convexOn_concaveOn ?_ (neg_convexOn_iff.1 ?_)
    · refine convexOn_of_midpoint (convex_Ici 0) (hc.mono interior_subset) fun y hy z _ hyz => ?_
      by_contra hcon
      rw [not_le] at hcon
      have hy : (0 : ℝ) ≤ y := hy
      set d := (z - y) / 2 with hd
      have hd0 : 0 < d := by linarith
      set g := 2 * c ((y + z) / 2) - (c y + c z) with hg
      have hg0 : 0 < g := by linarith
      set β := d + d ^ 2 / g + 1 with hβ
      have hdg : 0 ≤ d ^ 2 / g := div_nonneg (sq_nonneg d) hg0.le
      have hβ0 : 0 < β := by linarith
      have hdβ : d / β ≤ 1 := by
        rw [div_le_one hβ0]
        linarith
      have hdβ0 : 0 ≤ d / β := div_nonneg hd0.le hβ0.le
      have h1 := h β hβ0 (x := (1 - d / β, y + d, 0))
        ⟨⟨by linarith, by linarith⟩, Set.mem_Ici.2 (by linarith), m0⟩ (y := (1, y, 0))
        ⟨m1, hy, m0⟩
      have h2 : β * (1 - (1 - d / β)) = d := by
        rw [sub_sub_cancel]
        exact mul_div_cancel₀ _ hβ0.ne'
      have e1 : d + (y + z) / 2 = z := by linarith
      have e2 : d + y = (y + z) / 2 := by linarith
      have e3 : y + d = (y + z) / 2 := by linarith
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 (show 1 - d / β ≤ 1 by linarith),
        inf_eq_left.2 (show 1 - d / β ≤ 1 by linarith),
        sup_eq_left.2 (show y ≤ y + d by linarith), inf_eq_right.2 (show y ≤ y + d by linarith),
        sup_idem, inf_idem, degreesProfit, h2, sub_self, mul_zero, zero_add, add_zero] at h1
      simp only [e2, e3, e1] at h1
      have h3 : d * (d / β) < g := by
        have h4 : d ^ 2 / g < β := by linarith
        rw [div_lt_iff₀ hg0] at h4
        rw [← mul_div_assoc, div_lt_iff₀ hβ0]
        linarith
      have h5 : (1 - d / β) * z - (1 - d / β) * ((y + z) / 2) = d - d * (d / β) := by
        rw [hd]
        ring
      linarith
    · refine convexOn_of_midpoint (convex_Ici 0) (hc.neg.mono interior_subset)
        fun y hy z _ hyz => ?_
      have hy : (0 : ℝ) ≤ y := hy
      set d := (z - y) / 2 with hd
      have hd0 : 0 < d := by linarith
      have h1 := h 1 one_pos (x := (1, y + d, 0)) ⟨m1, Set.mem_Ici.2 (by linarith), m0⟩
        (y := (1, y, d)) ⟨m1, hy, hd0.le⟩
      have e1 : (y + z) / 2 + d = z := by linarith
      have e3 : y + d = (y + z) / 2 := by linarith
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 (show y ≤ y + d by linarith),
        inf_eq_right.2 (show y ≤ y + d by linarith), sup_eq_right.2 hd0.le, inf_eq_left.2 hd0.le,
        sup_idem, inf_idem, degreesProfit, sub_self, mul_zero, zero_add, add_zero] at h1
      simp only [e3, e1] at h1
      simp only [Pi.neg_apply]
      linarith
  · rintro ⟨m, b, hmb⟩ β hβ
    have hF : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
        degreesProfit c β q = (q.1 - m) * (β * (1 - q.1) + q.2.1 + q.2.2) - b := by
      rintro ⟨p, x, s⟩ ⟨⟨_, hp⟩, hx, hs⟩
      have h1 := mul_nonneg hβ.le (sub_nonneg.2 hp)
      have h2 := hmb (β * (1 - p) + x + s) (add_nonneg (add_nonneg h1 hx) hs)
      simp only [degreesProfit, h2]
      ring
    refine SupermodularOn.congr (f := fun q => (q.1 - m) * (β * (1 - q.1) + q.2.1 + q.2.2) - b) ?_
      ((LinearOrder.isSublattice _).prod
        ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _)))
      fun q hq => (hF q hq).symm
    rintro ⟨p, x, s⟩ - ⟨r, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total p r with h1 | h1 <;> rcases le_total x y with h2 | h2 <;>
      rcases le_total s t with h3 | h3 <;>
      simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
        sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2,
        sup_eq_right.2 h3, inf_eq_left.2 h3, sup_eq_left.2 h3, inf_eq_right.2 h3] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

end Topkis.MatchingFirm
