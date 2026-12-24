/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.LackOfAffiliation
import KrishnaPrivateValues.RevenueComparison

/-!
# Problem 6.3: the bidding gap above a reserve price

Krishna, *Auction Theory*, p. 103. Two bidders with independent signals, uniform on `[0, 1]`, have
the common value `V = (X₁ + X₂) / 2` in a second-price auction with the reserve price `r`.

* `problem_6_3_a`: it is an equilibrium to bid `β(x) = x` if `x ≥ 4r / 3`, and to stay out
  otherwise. The bidder with signal `4r / 3` who wins at the price `r` learns that the rival stayed
  out, and the object is then worth `r` to him on average. So nobody bids between `r` and `4r / 3`.
* `problem_6_3_a_gap`: there is a gap in every nondecreasing symmetric equilibrium: signals below
  `4r / 3` stay out and signals above `4r / 3` bid at least `4r / 3`.
* `problem_6_3_b`: the optimal reserve price is `3 / 10`. The expected revenue is then `9 / 25`,
  compared with `1 / 3` without a reserve price.

The printed part (a) asks to show "that there is no bid"; the statement above is what is meant,
since signals above `4r / 3` do bid if `r < 3 / 4` (`problem_6_3_a_printed_false`).
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The uniform density on the unit square. -/
noncomputable def squareDens : ℝ × ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator fun _ => 1

theorem squareDens_slice {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    squareDens (t, s) = (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1) s := by
  unfold squareDens
  by_cases h : s ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod ht h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hc => h hc.2]

theorem squareDens_out {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) (s : ℝ) : squareDens (t, s) = 0 :=
  Set.indicator_of_notMem (fun hc => ht hc.1) _

theorem integral_squareDens {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) :
    ∫ s, g s * squareDens (t, s) = ∫ s in Set.Ioo 0 1, g s := by
  have e : (fun s => g s * squareDens (t, s)) = (Set.Icc (0 : ℝ) 1).indicator g := by
    funext s
    rw [squareDens_slice ht]
    by_cases h : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]

theorem squareDens_mass {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ s, squareDens (t, s) = 1 := by
  have := integral_squareDens ht fun _ => 1
  simp only [one_mul] at this
  rw [this]
  simp

theorem measurable_squareDens : Measurable squareDens :=
  measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)

theorem integrable_squareDens : Integrable squareDens :=
  (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

/-- Two independent signals, uniform on `[0, 1]`. -/
theorem squarePair : PairDensity squareDens where
  meas := measurable_squareDens
  nonneg p := Set.indicator_nonneg (fun _ _ => zero_le_one) p
  one := by
    have hi := integrable_squareDens
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    have e : ∀ t, ∫ s, squareDens (t, s) = (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1) t :=
      fun t => by
        by_cases h : t ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem h, squareDens_mass h]
        · simp only [Set.indicator_of_notMem h, squareDens_out h, integral_zero]
    simp only [e]
    rw [integral_indicator measurableSet_Icc]
    simp
  symm a b := by
    unfold squareDens
    by_cases h : (a, b) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod h.2 h.1)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem fun hc => h (Set.mk_mem_prod hc.2 hc.1)]

/-- The second-price auction of Problem 6.3 with the reserve price `r`. -/
noncomputable def gapGame (r : ℝ) : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction (secondPrice (Fin 2) r) squarePair fun p => (p.1 + p.2) / 2

/-- The profit of a bidder with signal `t` from the bid `b` if the rival has the signal `s`. -/
noncomputable def gapProfit (r : ℝ) (β : ℝ → ℝ) (t b s : ℝ) : ℝ :=
  winShare (b - r) (β s - r) * ((t + s) / 2 - max r (β s))

theorem gapGame_interim (r : ℝ) (β : ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (b : ℝ) : (gapGame r).interim (fun _ => β) i t b =
      ∫ s in Set.Ioo 0 1, gapProfit r β t b s := by
  have hm := squareDens_mass ht
  refine (pairAuction_secondPrice_interim squarePair _ r _ i (by rw [hm]; exact one_pos) b).trans ?_
  simp only [hm, div_one]
  exact integral_squareDens ht _

theorem gapProfit_low {r b : ℝ} (hb : b < r) (β : ℝ → ℝ) (t s : ℝ) : gapProfit r β t b s = 0 := by
  rw [gapProfit, winShare_of_neg (by linarith), zero_mul]

theorem gapProfit_win {r b s : ℝ} {β : ℝ → ℝ} (hb : r ≤ b) (h : β s < b) (t : ℝ) :
    gapProfit r β t b s = (t + s) / 2 - max r (β s) := by
  rw [gapProfit, winShare_of_lt (by linarith) (by linarith), one_mul]

theorem gapProfit_tie {r s : ℝ} {β : ℝ → ℝ} {b : ℝ} (hb : r ≤ b) (h : β s = b) (t : ℝ) :
    gapProfit r β t b s = ((t + s) / 2 - b) / 2 := by
  rw [gapProfit, h, winShare_self (by linarith), max_eq_right hb]
  ring

theorem gapProfit_lose {r b s : ℝ} {β : ℝ → ℝ} (h : b < β s) (t : ℝ) :
    gapProfit r β t b s = 0 := by
  rw [gapProfit, winShare_of_gt (by linarith), zero_mul]

theorem integrable_gapProfit {β : ℝ → ℝ} (h : MeasurableOnUnit β) (r t b : ℝ) :
    IntegrableOn (gapProfit r β t b) (Set.Ioo 0 1) := by
  have hm : AEMeasurable (gapProfit r β t b) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ((measurable_winShare (b - r)).comp_aemeasurable (h.sub_const r)).mul ?_
    exact ((measurable_const.add measurable_id).div_const 2).aemeasurable.sub
      (aemeasurable_const.max h)
  refine Integrable.mono' (g := fun _ => |t| + 1 + |r| + |b|) (integrable_const _)
    hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_))
  have h0 : 0 ≤ |t| + 1 + |r| + |b| := by positivity
  rcases lt_or_ge b (β s) with h1 | h1
  · rw [gapProfit_lose h1, norm_zero]; exact h0
  · obtain ⟨w0, w1⟩ := winShare_mem (b - r) (β s - r)
    rw [gapProfit, norm_mul, Real.norm_of_nonneg w0]
    have h2 : |(t + s) / 2 - max r (β s)| ≤ |t| + 1 + |r| + |b| := by
      have a1 := le_max_left r (β s)
      have a2 : max r (β s) ≤ max r b := max_le_max le_rfl h1
      have a3 : max r b ≤ |r| + |b| := max_le (by linarith [le_abs_self r, abs_nonneg b])
        (by linarith [le_abs_self b, abs_nonneg r])
      rw [abs_le]
      constructor
      · linarith [neg_abs_le t, hs.1, abs_nonneg t]
      · linarith [le_abs_self t, hs.2, neg_abs_le r, abs_nonneg t, abs_nonneg b]
    calc _ ≤ 1 * |(t + s) / 2 - max r (β s)| := mul_le_mul_of_nonneg_right w1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2

open Classical in
/-- The strategy `β(x) = x` for `x ≥ 4r / 3`, and no participation (a bid below `r`) for `x < 4r /
3`.
-/
noncomputable def gapBid (r x : ℝ) : ℝ := if 4 * r / 3 ≤ x then x else r - 1

theorem gapBid_of_le {r x : ℝ} (h : 4 * r / 3 ≤ x) : gapBid r x = x := by
  simp only [gapBid, h, ↓reduceIte]

theorem gapBid_of_lt {r x : ℝ} (h : x < 4 * r / 3) : gapBid r x = r - 1 := by
  simp only [gapBid, not_le.2 h, ↓reduceIte]

theorem measurable_gapBid (r : ℝ) : Measurable (gapBid r) :=
  Measurable.ite measurableSet_Ici measurable_id measurable_const

/-- The value of the object, net of the price `r`, on the event that the rival's signal is below
`p`. -/
theorem integral_net_value (t r : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ s in Set.Ioo 0 p, ((t + s) / 2 - r) = p * (t / 2 + p / 4 - r) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp]
  have e : ∀ s : ℝ, (t + s) / 2 - r = (1 / 2) * s + (t / 2 - r) := fun s => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (by simp), intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem integrable_net_value (t r p : ℝ) :
    IntegrableOn (fun s : ℝ => (t + s) / 2 - r) (Set.Ioo 0 p) :=
  ((by fun_prop : Continuous fun s : ℝ => (t + s) / 2 - r).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self

/-- The integral over `(0, 1)` of a function that vanishes outside `(0, p)`. -/
theorem setIntegral_lower {g : ℝ → ℝ} {p : ℝ} (hp : p ≤ 1) :
    ∫ s in Set.Ioo 0 1, (Set.Ioo 0 p).indicator g s = ∫ s in Set.Ioo 0 p, g s := by
  rw [setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right hp)]

theorem gapGame_equilibrium {r : ℝ} (hr : 0 ≤ r) :
    (gapGame r).IsBNEOn (fun _ => Set.Icc 0 1) fun _ => gapBid r := by
  intro i t ht b
  simp only at ht
  rw [gapGame_interim r _ i ht, gapGame_interim r _ i ht]
  change _ ≤ ∫ s in Set.Ioo 0 1, gapProfit r (gapBid r) t (gapBid r t) s
  have hi := fun b => integrable_gapProfit (measurable_gapBid r).aemeasurable r t b
  have key : ∀ b, r ≤ b → ∀ s, gapProfit r (gapBid r) t b s ≤
      if 4 * r / 3 ≤ s then max 0 ((t - s) / 2) else (t + s) / 2 - r := fun b hb s => by
    by_cases h : 4 * r / 3 ≤ s
    · simp only [h, ↓reduceIte]
      obtain ⟨w0, w1⟩ := winShare_mem (b - r) (gapBid r s - r)
      rw [gapProfit, gapBid_of_le h, max_eq_right (by linarith : r ≤ s)] at *
      rw [show (t + s) / 2 - s = (t - s) / 2 by ring]
      rcases le_total 0 ((t - s) / 2) with h1 | h1
      · exact (mul_le_of_le_one_left h1 w1).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos w0 h1).trans (le_max_left _ _)
    · simp only [h, ↓reduceIte]
      rw [gapProfit_win hb (by rw [gapBid_of_lt (not_le.1 h)]; linarith),
        gapBid_of_lt (not_le.1 h), max_eq_left (by linarith)]
  rcases le_or_gt (4 * r / 3) t with h | h
  · rw [gapBid_of_le h]
    have e : ∀ s, gapProfit r (gapBid r) t t s =
        if 4 * r / 3 ≤ s then max 0 ((t - s) / 2) else (t + s) / 2 - r := fun s => by
      by_cases h1 : 4 * r / 3 ≤ s
      · simp only [h1, ↓reduceIte]
        have h2 := gapBid_of_le h1
        rcases lt_trichotomy s t with h3 | h3 | h3
        · rw [gapProfit_win (by linarith) (by rw [h2]; exact h3), h2, max_eq_right (by linarith),
            max_eq_right (by linarith)]
          ring
        · rw [gapProfit_tie (by linarith) (by rw [h2]; exact h3), h3]
          simp
        · rw [gapProfit_lose (by rw [h2]; exact h3), max_eq_left (by linarith)]
      · simp only [h1, ↓reduceIte]
        rw [gapProfit_win (by linarith) (by rw [gapBid_of_lt (not_le.1 h1)]; linarith),
          gapBid_of_lt (not_le.1 h1), max_eq_left (by linarith)]
    rcases lt_or_ge b r with hb | hb
    · simp only [gapProfit_low hb, integral_zero]
      have h2 : ∫ s in Set.Ioo 0 1, (Set.Ioo 0 (4 * r / 3)).indicator (fun s => (t + s) / 2 - r) s ≤
          ∫ s in Set.Ioo 0 1, gapProfit r (gapBid r) t t s := by
        refine setIntegral_mono_on
          ((integrable_net_value t r _).integrable_indicator measurableSet_Ioo).integrableOn (hi t)
          measurableSet_Ioo fun s hs => ?_
        rw [e]
        by_cases h1 : 4 * r / 3 ≤ s
        · rw [Set.indicator_of_notMem fun hc => absurd hc.2 (not_lt.2 h1)]
          simp only [h1, ↓reduceIte]
          exact le_max_left _ _
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 (4 * r / 3) from ⟨hs.1, not_le.1 h1⟩)]
          simp only [h1, ↓reduceIte, le_refl]
      refine le_trans ?_ h2
      rw [setIntegral_lower (h.trans ht.2), integral_net_value t r (by linarith)]
      exact mul_nonneg (by linarith) (by linarith)
    · refine setIntegral_mono_on (hi b) (hi t) measurableSet_Ioo fun s _ => ?_
      rw [e]
      exact key b hb s
  · have h0 : ∀ s, gapProfit r (gapBid r) t (gapBid r t) s = 0 :=
      fun s =>
      gapProfit_low (by rw [gapBid_of_lt h]; linarith) _ _ s
    simp only [h0, integral_zero]
    rcases lt_or_ge b r with hb | hb
    · simp only [gapProfit_low hb, integral_zero, le_refl]
    · set p := min (4 * r / 3) 1
      have h2 : ∫ s in Set.Ioo 0 1, gapProfit r (gapBid r) t b s ≤
          ∫ s in Set.Ioo 0 1, (Set.Ioo 0 p).indicator (fun s => (t + s) / 2 - r) s := by
        refine setIntegral_mono_on (hi b)
          ((integrable_net_value t r _).integrable_indicator measurableSet_Ioo).integrableOn
          measurableSet_Ioo fun s hs => (key b hb s).trans ?_
        by_cases h1 : 4 * r / 3 ≤ s
        · rw [Set.indicator_of_notMem fun hc =>
            absurd (hc.2.trans_le (min_le_left _ _)) (not_lt.2 h1)]
          simp only [h1, ↓reduceIte]
          exact max_le le_rfl (by linarith)
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 p from ⟨hs.1, lt_min (not_le.1 h1) hs.2⟩)]
          simp only [h1, ↓reduceIte, le_refl]
      refine h2.trans ?_
      have p0 : 0 ≤ p := le_min (by linarith) zero_le_one
      have p1 : p ≤ 4 * r / 3 := min_le_left _ _
      rw [setIntegral_lower (min_le_right _ _), integral_net_value t r p0]
      exact mul_nonpos_of_nonneg_of_nonpos p0 (by linarith)

/-- **Problem 6.3 (a)** (Krishna, p. 103). In the second-price auction with the reserve price
`r ≥ 0` it is a symmetric equilibrium to bid `x` with a signal `x ≥ 4r / 3` and to stay out with a
lower signal. The signal `4r / 3` is indifferent. If `r > 0`, no bid lies between the reserve price
and `4r / 3`, although a win at the price `r` is possible. -/
theorem problem_6_3_a {r : ℝ} (hr : 0 ≤ r) :
    (gapGame r).IsBNEOn (fun _ => Set.Icc 0 1) (fun _ => gapBid r) ∧
      (∀ x, 4 * r / 3 ≤ x → gapBid r x = x) ∧ (∀ x, x < 4 * r / 3 → gapBid r x < r) ∧
      ∀ x, gapBid r x ∉ Set.Ico r (4 * r / 3) := by
  refine ⟨gapGame_equilibrium hr, fun x h => gapBid_of_le h, fun x h => ?_, fun x hx => ?_⟩
  · rw [gapBid_of_lt h]; linarith
  · rcases le_or_gt (4 * r / 3) x with h | h
    · rw [gapBid_of_le h] at hx; exact absurd hx.2 (not_lt.2 h)
    · rw [gapBid_of_lt h] at hx; linarith [hx.1]

/-- The printed part (a), "show that there is no bid", is not meant literally: with a reserve price
`r < 3 / 4` the signals above `4r / 3` bid more than `r` in the equilibrium. -/
theorem problem_6_3_a_printed_false {r : ℝ} (h0 : 0 < r) (h1 : r < 3 / 4) :
    (gapGame r).IsBNEOn (fun _ => Set.Icc 0 1) (fun _ => gapBid r) ∧
      ∀ x ∈ Set.Icc (4 * r / 3) 1, r < gapBid r x ∧ (4 * r / 3) < 1 := by
  refine ⟨gapGame_equilibrium h0.le, fun x hx => ⟨?_, by linarith⟩⟩
  rw [gapBid_of_le hx.1]; linarith [hx.1]

/-! ### The gap in every nondecreasing equilibrium -/

/-- A set of signals below `c` that contains with a signal all lower ones is an interval. -/
theorem exists_interval_of_lower {D : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hD : D ⊆ Set.Ioc 0 c)
    (hl : ∀ s ∈ D, ∀ s', 0 < s' → s' ≤ s → s' ∈ D) :
    ∃ p ∈ Set.Icc 0 c, Set.Ioo 0 p ⊆ D ∧ D ⊆ Set.Ioc 0 p := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ⟨le_rfl, hc⟩, by simp, Set.empty_subset _⟩
  have hb : BddAbove D := ⟨c, fun s hs => (hD hs).2⟩
  refine ⟨sSup D, ⟨?_, csSup_le hne fun s hs => (hD hs).2⟩, fun s hs => ?_, fun s hs =>
    ⟨(hD hs).1, le_csSup hb hs⟩⟩
  · obtain ⟨s, hs⟩ := hne
    exact (hD hs).1.le.trans (le_csSup hb hs)
  · obtain ⟨s', hs', h⟩ := exists_lt_of_lt_csSup hne hs.2
    exact hl s' hs' s hs.1 h.le

/-- `β` is optimal in the auction of Problem 6.3 against a rival who also follows `β`, at all
signals in `(0, 1)`. -/
def GapBest (r : ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ b, ∫ s in Set.Ioo 0 1, gapProfit r β t b s ≤
    ∫ s in Set.Ioo 0 1, gapProfit r β t (β t) s

theorem GapBest.nonneg {r : ℝ} {β : ℝ → ℝ} (h : GapBest r β) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ ∫ s in Set.Ioo 0 1, gapProfit r β t (β t) s := by
  have := h t ht (r - 1)
  simpa only [gapProfit_low (show r - 1 < r by linarith), integral_zero] using this

/-- Ties are never profitable: otherwise a slightly higher bid would win them all. -/
theorem GapBest.tie {r : ℝ} {β : ℝ → ℝ} (h : GapBest r β) (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : r ≤ β t) :
    ∫ s in Set.Ioo 0 1, (β ⁻¹' {β t}).indicator (fun s => (t + s) / 2 - β t) s ≤ 0 := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  set c := β t
  by_contra hc
  push Not at hc
  obtain ⟨s', hs', h1, h2⟩ : ∃ s' ∈ Set.Ioo (0 : ℝ) 1, β s' = c ∧ c < (t + s') / 2 := by
    by_contra hn
    push Not at hn
    refine absurd hc (not_lt.2 (setIntegral_nonpos measurableSet_Ioo fun s hs => ?_))
    by_cases h3 : s ∈ β ⁻¹' {c}
    · rw [Set.indicator_of_mem h3]
      exact sub_nonpos.2 (hn s hs h3)
    · rw [Set.indicator_of_notMem h3]
  set b := (c + (t + s') / 2) / 2
  have hcb : c < b := by simp only [b]; linarith
  have hbs : b < (t + s') / 2 := by simp only [b]; linarith
  have hic := integrable_gapProfit hm r t c
  have hib := integrable_gapProfit hm r t b
  have hie : IntegrableOn (fun s => (β ⁻¹' {c}).indicator (fun s => (t + s) / 2 - c) s)
      (Set.Ioo 0 1) := by
    refine not_imp_comm.1 integral_undef (ne_of_gt hc)
  have h4 : ∫ s in Set.Ioo 0 1, (gapProfit r β t c s +
      1 / 2 * (β ⁻¹' {c}).indicator (fun s => (t + s) / 2 - c) s) ≤
        ∫ s in Set.Ioo 0 1, gapProfit r β t b s := by
    refine setIntegral_mono_on (hic.add (hie.const_mul _)) hib measurableSet_Ioo fun s hs => ?_
    rcases lt_trichotomy (β s) c with h5 | h5 | h5
    · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne), gapProfit_win hr h5,
        gapProfit_win (hr.trans hcb.le) (h5.trans hcb), mul_zero, add_zero]
    · rw [Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5), gapProfit_tie hr h5,
        gapProfit_win (hr.trans hcb.le) (h5 ▸ hcb), h5, max_eq_right hr]
      linarith
    · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne'), gapProfit_lose h5, mul_zero,
        add_zero]
      rcases lt_or_ge b (β s) with h6 | h6
      · rw [gapProfit_lose h6]
      · have h7 : s' ≤ s := by
          by_contra h8
          have := hβ hs hs' (not_le.1 h8).le
          linarith
        rw [gapProfit, max_eq_right (hr.trans h5.le)]
        exact mul_nonneg (winShare_mem _ _).1 (by linarith)
  rw [integral_add hic (hie.const_mul _), integral_const_mul] at h4
  linarith [h t ht b]

/-- In a nondecreasing symmetric equilibrium only signals of at least `4r / 3` take part. -/
theorem GapBest.participate {r : ℝ} {β : ℝ → ℝ} (h : GapBest r β)
    (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : r ≤ β t) :
    4 * r / 3 ≤ t := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  by_contra hc
  push Not at hc
  set c := β t
  set D : Set ℝ := {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ β s < c}
  have hDt : D ⊆ Set.Ioc 0 t := fun s hs => ⟨hs.1.1, by
    by_contra h1
    have := hβ ht hs.1 (not_le.1 h1).le
    exact absurd hs.2 (not_lt.2 this)⟩
  obtain ⟨p, hp, p1, p2⟩ := exists_interval_of_lower ht.1.le hDt fun s hs s' h0 h1 =>
    ⟨⟨h0, h1.trans_lt hs.1.2⟩, (hβ ⟨h0, h1.trans_lt hs.1.2⟩ hs.1 h1).trans_lt hs.2⟩
  have hie : ∀ x, IntegrableOn (fun s => (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s)
      (Set.Ioo 0 1) := fun x => by
    have hae : AEMeasurable (fun s => (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have e : (fun s => (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s) =
          fun s => ((x + s) / 2 - c) * ({c} : Set ℝ).indicator (fun _ => 1) (β s) := by
        funext s
        by_cases h1 : β s = c
        · rw [Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h1),
            Set.indicator_of_mem (show β s ∈ ({c} : Set ℝ) from h1), mul_one]
        · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h1),
            Set.indicator_of_notMem (show β s ∉ ({c} : Set ℝ) from h1), mul_zero]
      rw [e]
      exact (by fun_prop : Measurable fun s : ℝ => (x + s) / 2 - c).aemeasurable.mul
        ((measurable_const.indicator (measurableSet_singleton c)).comp_aemeasurable hm)
    refine Integrable.mono' (g := fun _ => |x| + 1 + |c|) (integrable_const _)
      hae.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_))
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, hs.1, hs.2, neg_abs_le c, le_abs_self c,
      abs_nonneg x]
  have hU : ∀ x ∈ Set.Ioo (0 : ℝ) 1, β x = c →
      0 ≤ p * (x / 2 + p / 4 - r) + 1 / 2 * ∫ s in Set.Ioo 0 1,
        (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s := fun x hx hxc => by
    have h1 := h.nonneg hx
    rw [hxc] at h1
    refine h1.trans ?_
    rw [← integral_net_value x r hp.1, ← setIntegral_lower (hp.2.trans ht.2.le),
      ← integral_const_mul, ← integral_add
        ((integrable_net_value x r p).integrable_indicator measurableSet_Ioo).integrableOn
        ((hie x).const_mul _)]
    refine setIntegral_mono_ae_restrict (integrable_gapProfit hm r x c)
      (((integrable_net_value x r p).integrable_indicator measurableSet_Ioo).integrableOn.add
        ((hie x).const_mul _)) ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) p)]
      with s hsp hs
    rcases lt_trichotomy (β s) c with h5 | h5 | h5
    · have h6 := p2 ⟨hs, h5⟩
      rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 p from ⟨h6.1, lt_of_le_of_ne h6.2 hsp⟩),
        Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne), gapProfit_win hr h5]
      linarith [le_max_left r (β s)]
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioo 0 p from fun h7 => (p1 h7).2.ne h5),
        Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5), gapProfit_tie hr h5]
      linarith
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioo 0 p from fun h7 => (p1 h7).2.not_gt h5),
        Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne'), gapProfit_lose h5]
      simp
  have hT := h.tie hβ ht hr
  have hU1 := hU t ht rfl
  rcases hp.1.eq_or_lt with h0 | h0
  · have hall : ∀ s ∈ Set.Ioc 0 t, β s = c := fun s hs => by
      have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt ht.2⟩
      refine le_antisymm (hβ hs1 ht hs.2) (not_lt.1 fun h1 => ?_)
      have := p2 ⟨hs1, h1⟩
      rw [← h0] at this
      exact absurd this.1 (not_lt.2 this.2)
    have ht2 : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, ht.1]⟩
    have hU2 := hU (t / 2) ht2 (hall _ ⟨ht2.1, by linarith [ht.1]⟩)
    have h3 : ∫ s in Set.Ioo 0 1, ((β ⁻¹' {c}).indicator (fun s => (t / 2 + s) / 2 - c) s +
        (Set.Ioo 0 t).indicator (fun _ => t / 4) s) ≤
        ∫ s in Set.Ioo 0 1, (β ⁻¹' {c}).indicator (fun s => (t + s) / 2 - c) s := by
      refine setIntegral_mono_on ((hie _).add
        ((integrable_const _).indicator measurableSet_Ioo)) (hie t) measurableSet_Ioo
        fun s hs => ?_
      by_cases h5 : β s = c
      · rw [Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5),
          Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5)]
        have : (Set.Ioo 0 t).indicator (fun _ => t / 4) s ≤ t / 4 :=
          Set.indicator_le_self' (fun _ _ => by linarith [ht.1]) s
        linarith
      · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5),
          Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5),
          Set.indicator_of_notMem fun h6 => h5 (hall s ⟨h6.1, h6.2.le⟩), add_zero]
    rw [integral_add (hie _) ((integrable_const _).indicator measurableSet_Ioo),
      setIntegral_lower ht.2.le] at h3
    have h4 : ∫ s in Set.Ioo 0 t, t / 4 = t * (t / 4) := by simp [ht.1.le]
    rw [h4] at h3
    rw [← h0] at hU2
    nlinarith [ht.1]
  · have h1 : p * (t / 2 + p / 4 - r) < 0 := mul_neg_of_pos_of_neg h0 (by linarith [hp.2])
    linarith

/-- In a nondecreasing symmetric equilibrium all signals above `4r / 3` take part. -/
theorem GapBest.stay_in {r : ℝ} (r0 : 0 ≤ r) {β : ℝ → ℝ} (h : GapBest r β)
    (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : 4 * r / 3 < t) : r ≤ β t := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  by_contra hc
  push Not at hc
  have h2 := h t ht r
  simp only [gapProfit_low hc, integral_zero] at h2
  have h3 : ∫ s in Set.Ioo 0 1, (Set.Ioo 0 t).indicator (fun s => (t + s) / 2 - r) s ≤
      ∫ s in Set.Ioo 0 1, gapProfit r β t r s := by
    refine setIntegral_mono_on
      ((integrable_net_value t r _).integrable_indicator measurableSet_Ioo).integrableOn
      (integrable_gapProfit hm r t r) measurableSet_Ioo fun s hs => ?_
    by_cases h4 : s < t
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 t from ⟨hs.1, h4⟩)]
      have h5 := (hβ hs ht h4.le).trans_lt hc
      rw [gapProfit_win le_rfl h5, max_eq_left h5.le]
    · rw [Set.indicator_of_notMem fun h5 => h4 h5.2]
      rcases lt_trichotomy (β s) r with h5 | h5 | h5
      · rw [gapProfit_win le_rfl h5, max_eq_left h5.le]; linarith
      · rw [gapProfit_tie le_rfl h5]; linarith
      · rw [gapProfit_lose h5]
  rw [setIntegral_lower ht.2.le, integral_net_value t r ht.1.le] at h3
  have : 0 < t * (t / 2 + t / 4 - r) := mul_pos ht.1 (by linarith)
  linarith

/-- In a nondecreasing symmetric equilibrium signals above `4r / 3` bid at least `4r / 3`. -/
theorem GapBest.above_gap {r : ℝ} (r0 : 0 ≤ r) {β : ℝ → ℝ} (h : GapBest r β)
    (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : 4 * r / 3 < t) : 4 * r / 3 ≤ β t := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  by_contra hc
  push Not at hc
  set z := 4 * r / 3 with hz
  have hz0 : r ≤ z := by linarith
  have ht' : (z + t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set t' := (z + t) / 2 with ht'e
  have h2 : r ≤ β t' := h.stay_in r0 hβ ht' (by linarith)
  have h3 : β t' ≤ β t := hβ ht' ht (by linarith)
  set b := (β t + z) / 2 with hb
  have h4 : ∫ s in Set.Ioo 0 1, (gapProfit r β t' (β t') s +
      (Set.Ioo t' t).indicator (fun _ => (z - b) / 2) s) ≤
        ∫ s in Set.Ioo 0 1, gapProfit r β t' b s := by
    refine setIntegral_mono_on ((integrable_gapProfit hm r t' _).add
      ((integrable_const _).indicator measurableSet_Ioo)) (integrable_gapProfit hm r t' b)
      measurableSet_Ioo fun s hs => ?_
    have hrb : r ≤ b := by linarith
    have hind : (Set.Ioo t' t).indicator (fun _ => (z - b) / 2) s ≤ (z - b) / 2 :=
      Set.indicator_le_self' (fun _ _ => by linarith) s
    rcases lt_or_ge (β s) (β t') with h5 | h5
    · rw [Set.indicator_of_notMem fun h6 => absurd (hβ ht' hs h6.1.le) (not_le.2 h5), add_zero,
        gapProfit_win h2 h5, gapProfit_win hrb (by linarith)]
    · have h6 : z ≤ s := h.participate hβ hs (h2.trans h5)
      rcases lt_trichotomy (β s) b with h7 | h7 | h7
      · rw [gapProfit_win hrb h7, max_eq_right (h2.trans h5)]
        rcases h5.eq_or_lt with h8 | h8
        · rw [gapProfit_tie h2 h8.symm]; linarith
        · rw [gapProfit_lose h8]; linarith
      · rw [gapProfit_tie hrb h7, gapProfit_lose (by linarith)]
        linarith
      · rw [gapProfit_lose h7, gapProfit_lose (by linarith), Set.indicator_of_notMem fun h8 =>
          absurd (hβ hs ht h8.2.le) (by linarith), add_zero]
  rw [integral_add (integrable_gapProfit hm r t' _)
    ((integrable_const _).indicator measurableSet_Ioo), setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo ht'.1.le ht.2.le)] at h4
  have h5 : ∫ s in Set.Ioo t' t, (z - b) / 2 = (t - t') * ((z - b) / 2) := by
    simp [show t' ≤ t by linarith]
  rw [h5] at h4
  have h6 := h t' ht' b
  have h7 : 0 < (t - t') * ((z - b) / 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- **Problem 6.3 (a), the gap in every equilibrium** (Krishna, p. 103). Let `β` be any
nondecreasing symmetric equilibrium with the reserve price `r ≥ 0`. Signals below `4r / 3` do not
take part, and signals above `4r / 3` bid at least `4r / 3`. So nobody, except perhaps the single
signal `4r / 3`, bids in `[r, 4r / 3)`. -/
theorem problem_6_3_a_gap {r : ℝ} (hr : 0 ≤ r) {β : ℝ → ℝ} (hβ : MonotoneOn β (Set.Ioo 0 1))
    (hE : (gapGame r).IsBNEOn (fun _ => Set.Ioo 0 1) fun _ => β) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t < 4 * r / 3 → β t < r) ∧ (4 * r / 3 < t → 4 * r / 3 ≤ β t) := by
  have h : GapBest r β := fun t ht b => by
    have h1 := hE 0 t ht b
    rwa [gapGame_interim r β 0 (Set.Ioo_subset_Icc_self ht),
      gapGame_interim r β 0 (Set.Ioo_subset_Icc_self ht)] at h1
  refine fun t ht => ⟨fun h1 => ?_, h.above_gap hr hβ ht⟩
  by_contra hc
  exact absurd (h.participate hβ ht (not_lt.1 hc)) (not_le.2 h1)

/-! ### The optimal reserve price -/

/-- The expected revenue in the equilibrium of Problem 6.3 (a). -/
noncomputable def gapRevenue (r : ℝ) : ℝ :=
  ∫ x, (secondPrice (Fin 2) r).revenueAt (fun j => gapBid r (x j)) ∂(gapGame r).prior

/-- `E[R] = 1/3 + s² / 2 - 5 s³ / 6`, where `s = 4r / 3` is the lowest signal that takes part. -/
theorem gapRevenue_eq {r : ℝ} (hr : 0 ≤ r) (h1 : 4 * r / 3 ≤ 1) :
    gapRevenue r = 1 / 3 + (4 * r / 3) ^ 2 / 2 - 5 * (4 * r / 3) ^ 3 / 6 := by
  set z := 4 * r / 3 with hz
  set R : ℝ × ℝ → ℝ := fun p =>
    if r ≤ max (gapBid r p.1) (gapBid r p.2) then max r (min (gapBid r p.1) (gapBid r p.2)) else 0
  have e : gapRevenue r = ∫ p, R p * squareDens p := by
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
      (pairAuction_prior (secondPrice (Fin 2) r) squarePair (fun p => (p.1 + p.2) / 2) R)
    simp only [R]
    rw [secondPrice_revenueAt_reserve, (orderStat_pair _).1, (orderStat_pair _).2]
  have hRm : Measurable R := by
    have a1 : Measurable fun p : ℝ × ℝ => gapBid r p.1 := (measurable_gapBid r).comp measurable_fst
    have a2 : Measurable fun p : ℝ × ℝ => gapBid r p.2 := (measurable_gapBid r).comp measurable_snd
    exact Measurable.ite (measurableSet_le measurable_const (a1.max a2))
      (measurable_const.max (a1.min a2)) measurable_const
  have hb1 : ∀ x ≤ (1 : ℝ), gapBid r x ≤ 1 := fun x hx => by
    unfold gapBid
    split_ifs
    · exact hx
    · linarith
  have hi : Integrable fun p => R p * squareDens p := by
    refine integrable_squareDens.mono (hRm.mul measurable_squareDens).aestronglyMeasurable
      (.of_forall fun p => ?_)
    by_cases h : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      simp only [R]
      split_ifs
      · rw [Real.norm_of_nonneg (hr.trans (le_max_left _ _))]
        exact max_le (by linarith) ((min_le_left _ _).trans (hb1 _ h.1.2))
      · simp
    · rw [show squareDens p = 0 from Set.indicator_of_notMem h _, mul_zero]
  rw [e, integral_triangle hi fun a b => by
    rw [squarePair.symm a b]; simp only [R, max_comm, min_comm]]
  have hin : ∀ x, ∫ y in Set.Iio x, R (x, y) * squareDens (x, y) =
      (Set.Icc z 1).indicator (fun x => r * z + (x ^ 2 - z ^ 2) / 2) x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have h2 : ∫ y in Set.Iio x, R (x, y) * squareDens (x, y) = ∫ y in Set.Ioo 0 x, R (x, y) := by
        rw [← integral_indicator measurableSet_Iio, ← integral_Ico_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ico]
        refine integral_congr_ae (.of_forall fun y => ?_)
        by_cases hy : y < x
        · rw [Set.indicator_of_mem (show y ∈ Set.Iio x from hy), squareDens_slice hx]
          by_cases hy0 : 0 ≤ y
          · rw [Set.indicator_of_mem (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy0, hy.le.trans hx.2⟩),
              Set.indicator_of_mem (show y ∈ Set.Ico 0 x from ⟨hy0, hy⟩), mul_one]
          · rw [Set.indicator_of_notMem (show y ∉ Set.Icc (0 : ℝ) 1 from fun h => hy0 h.1),
              Set.indicator_of_notMem (show y ∉ Set.Ico 0 x from fun h => hy0 h.1), mul_zero]
        · rw [Set.indicator_of_notMem (show y ∉ Set.Iio x from hy),
            Set.indicator_of_notMem (show y ∉ Set.Ico 0 x from fun h => hy h.2)]
      rw [h2]
      by_cases hzx : z ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Icc z 1 from ⟨hzx, hx.2⟩)]
        have h3 : ∀ y ∈ Set.Ioo 0 x, R (x, y) = if z ≤ y then y else r := fun y hy => by
          simp only [R]
          rw [gapBid_of_le hzx]
          by_cases h4 : z ≤ y
          · rw [gapBid_of_le h4]
            simp only [h4, ↓reduceIte]
            rw [max_eq_left hy.2.le, min_eq_right hy.2.le]
            simp only [show r ≤ x by linarith, ↓reduceIte]
            exact max_eq_right (by linarith)
          · rw [gapBid_of_lt (not_le.1 h4)]
            simp only [h4, ↓reduceIte, show r ≤ max x (r - 1) from
              (show r ≤ x by linarith).trans (le_max_left _ _)]
            exact max_eq_left ((min_le_right _ _).trans (by linarith))
        have hc1 : IntervalIntegrable (fun y => if z ≤ y then y else r) volume 0 z := by
          refine (intervalIntegrable_const (c := r)).congr_ae ?_
          refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)]
            with y hy hy'
          rw [Set.uIoc_of_le (by linarith)] at hy'
          simp only [not_le.2 (lt_of_le_of_ne hy'.2 hy), ↓reduceIte]
        have hc2 : IntervalIntegrable (fun y => if z ≤ y then y else r) volume z x := by
          refine (intervalIntegral.intervalIntegrable_id).congr fun y hy => ?_
          rw [Set.uIoc_of_le hzx] at hy
          simp only [hy.1.le, ↓reduceIte]
        rw [setIntegral_congr_fun measurableSet_Ioo h3, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hx.1,
          ← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
        have i1 : ∫ y in (0 : ℝ)..z, (if z ≤ y then y else r) = ∫ y in (0 : ℝ)..z, r := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)]
            with y hy hy'
          rw [Set.uIoc_of_le (by linarith)] at hy'
          simp only [not_le.2 (lt_of_le_of_ne hy'.2 hy), ↓reduceIte]
        have i2 : ∫ y in z..x, (if z ≤ y then y else r) = ∫ y in z..x, y := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le hzx] at hy
          simp only [hy.1, ↓reduceIte]
        rw [i1, i2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · rw [Set.indicator_of_notMem (show x ∉ Set.Icc z 1 from fun h => hzx h.1)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        simp only [R]
        rw [gapBid_of_lt (not_le.1 hzx), gapBid_of_lt (hy.2.trans (not_le.1 hzx)), max_self]
        simp only [show ¬ r ≤ r - 1 by linarith, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Icc z 1 from
        fun h => hx ⟨by linarith [h.1], h.2⟩)]
      simp only [squareDens_out hx, mul_zero, integral_zero]
  simp only [hin]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h1]
  have e2 : ∀ x : ℝ, r * z + (x ^ 2 - z ^ 2) / 2 = 1 / 2 * x ^ 2 + (r * z - z ^ 2 / 2) :=
    fun x => by ring
  simp only [e2]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul, show r = 3 * z / 4 by linarith]
  norm_num
  ring

/-- With a reserve price of at least `3 / 4` nobody bids, and the revenue is zero. -/
theorem gapRevenue_high {r : ℝ} (h1 : 1 < 4 * r / 3) : gapRevenue r = 0 := by
  have h : ∀ᵐ x ∂(gapGame r).prior, ∀ j, x j ≤ 1 := by
    refine (ae_withDensity_iff ((measurable_squareDens.comp
      measurable_pairOf).ennreal_ofReal)).2 (.of_forall fun x hx => ?_)
    have h2 : (x 0, x 1) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      by_contra hc
      exact hx (by simp only [Function.comp, squareDens, Set.indicator_of_notMem hc,
        ENNReal.ofReal_zero])
    intro j
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · exact h2.1.2
    · exact h2.2.2
  refine integral_eq_zero_of_ae (h.mono fun x hx => ?_)
  simp only [Pi.zero_apply]
  rw [secondPrice_revenueAt_reserve, (orderStat_pair _).1, gapBid_of_lt ((hx 0).trans_lt h1),
    gapBid_of_lt ((hx 1).trans_lt h1), max_self]
  simp only [show ¬ r ≤ r - 1 by linarith, ↓reduceIte]

/-- **Problem 6.3 (b)** (Krishna, p. 103): the optimal reserve price is `r* = 3 / 10`, at which
signals above `2 / 5` take part. The expected revenue is `9 / 25` at `r*`, `1 / 3` without a reserve
price, and less than `9 / 25` at every other `r ≥ 0`. -/
theorem problem_6_3_b :
    gapRevenue (3 / 10) = 9 / 25 ∧ gapRevenue 0 = 1 / 3 ∧
      ∀ r, 0 ≤ r → r ≠ 3 / 10 → gapRevenue r < gapRevenue (3 / 10) := by
  have h1 : gapRevenue (3 / 10) = 9 / 25 := by
    rw [gapRevenue_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨h1, by rw [gapRevenue_eq le_rfl (by norm_num)]; norm_num, fun r hr hne => ?_⟩
  rw [h1]
  rcases le_or_gt (4 * r / 3) 1 with h | h
  · rw [gapRevenue_eq hr h]
    set z := 4 * r / 3 with hz
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z - 2 / 5 ≠ 0 := fun h2 => hne (by linarith)
    have : 9 / 25 - (1 / 3 + z ^ 2 / 2 - 5 * z ^ 3 / 6) =
        5 / 6 * ((z - 2 / 5) ^ 2 * (z + 1 / 5)) := by ring
    have h3 : 0 < (z - 2 / 5) ^ 2 * (z + 1 / 5) := mul_pos (by positivity) (by linarith)
    linarith
  · rw [gapRevenue_high h]; norm_num

end Krishna.InterdependentValues
