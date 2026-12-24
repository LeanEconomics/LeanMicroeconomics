/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.TwoBidderBeliefs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Problem 6.2: a first-price auction without affiliation

Krishna, *Auction Theory*, p. 103. Two bidders have private values that are uniformly distributed on
the triangle `x₁ + x₂ ≤ 1`, so a higher own value means a lower value of the rival. The first-price
auction has no monotonic pure strategy equilibrium.

`problem_6_2` proves this for all pairs of strategies, not only symmetric ones, in which each
strategy is nondecreasing or nonincreasing on `(0, 1)`; the strategies may be flat, may be
discontinuous and may stay out of the auction by a negative bid. The equilibrium condition is only
used for the values in `(0, 1)`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The triangle `{(x₁, x₂) ∈ [0, 1]² : x₁ + x₂ ≤ 1}` of Problem 6.2. -/
def triangleSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The uniform density on the triangle, which has area `1/2`. -/
noncomputable def triangleDensity : ℝ × ℝ → ℝ := triangleSet.indicator fun _ => 2

theorem measurableSet_triangleSet : MeasurableSet triangleSet :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

theorem triangleDensity_slice {t : ℝ} (h0 : 0 ≤ t) (s : ℝ) :
    triangleDensity (t, s) = (Set.Icc 0 (1 - t)).indicator (fun _ => 2) s := by
  have h : (t, s) ∈ triangleSet ↔ s ∈ Set.Icc 0 (1 - t) := by
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h0, h1, by simp only; linarith⟩
  unfold triangleDensity
  by_cases h2 : (t, s) ∈ triangleSet
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h.1 h2)]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (h.not.1 h2)]

theorem integral_triangleDensity {t : ℝ} (h0 : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ s, g s * triangleDensity (t, s) = 2 * ∫ s in Set.Ioo 0 (1 - t), g s := by
  have e : (fun s => g s * triangleDensity (t, s)) =
      (Set.Icc 0 (1 - t)).indicator fun s => 2 * g s := by
    funext s
    rw [triangleDensity_slice h0]
    by_cases h : s ∈ Set.Icc 0 (1 - t)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]

theorem triangleDensity_mass {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ s, triangleDensity (t, s) = 2 * (1 - t) := by
  have := integral_triangleDensity h0 fun _ => 1
  simp only [one_mul] at this
  rw [this]
  simp [h1]

/-- The uniform distribution on the triangle. -/
theorem trianglePair : PairDensity triangleDensity where
  meas := measurable_const.indicator measurableSet_triangleSet
  nonneg p := Set.indicator_nonneg (fun _ _ => by norm_num) p
  one := by
    have hi : Integrable triangleDensity := by
      refine (integrable_indicator_iff measurableSet_triangleSet).2 (integrableOn_const ?_)
      refine ne_top_of_le_ne_top (b := volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ?_
        (measure_mono fun p hp => ?_)
      · exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top
      · obtain ⟨h1, h2, h3⟩ := hp
        exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    have e : ∀ t, ∫ s, triangleDensity (t, s) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) t := fun t => by
      by_cases h : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem h, triangleDensity_mass h.1 h.2]
      · rw [Set.indicator_of_notMem h]
        refine integral_eq_zero_of_ae (.of_forall fun s => Set.indicator_of_notMem (fun hc => h
            ?_) _)
        obtain ⟨h1, h2, h3⟩ := hc
        exact ⟨h1, by simp only at h1 h2 h3; linarith⟩
    simp only [e]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    norm_num
  symm a b := by
    have h : (a, b) ∈ triangleSet ↔ (b, a) ∈ triangleSet := by
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by simp only at h3 ⊢; linarith⟩
    unfold triangleDensity
    by_cases h1 : (a, b) ∈ triangleSet
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h.1 h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (h.not.1 h1)]

/-- The density of Problem 6.2 is not affiliated. -/
theorem triangleDensity_not_affiliated : ¬ Affiliated triangleDensity := fun h => by
  have h1 := h (1, 0) (0, 1)
  have e1 : triangleDensity (1, 0) = 2 := Set.indicator_of_mem (by simp [triangleSet]) _
  have e2 : triangleDensity (0, 1) = 2 := Set.indicator_of_mem (by simp [triangleSet]) _
  have e3 : triangleDensity ((1, 0) ⊔ (0, 1)) = 0 :=
    Set.indicator_of_notMem (by simp [triangleSet]) _
  rw [e1, e2, e3] at h1
  norm_num at h1

/-- The measure of the rival's values in `(0, 1 - t)` against which the bid `b` wins. -/
noncomputable def triangleWin (β : ℝ → ℝ) (t b : ℝ) : ℝ :=
  ∫ s in Set.Ioo 0 (1 - t), winShare b (β s)

/-- The first-price auction of Problem 6.2: the values are private. -/
noncomputable def triangleGame : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairGame trianglePair Prod.fst

theorem triangleGame_interim (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (b : ℝ) : triangleGame.interim β i t b = (t - b) * triangleWin (β i.rev) t b / (1 - t) := by
  have hm := triangleDensity_mass h0.le h1.le
  have ht : 1 - t ≠ 0 := by linarith
  refine (pairGame_interim trianglePair Prod.fst β i (by rw [hm]; linarith) b).trans ?_
  rw [hm]
  have e : ∀ s, winShare b (β i.rev s) * ((t, s).1 - b) * (triangleDensity (t, s) / (2 * (1 - t))) =
      (t - b) / (2 * (1 - t)) * (winShare b (β i.rev s) * triangleDensity (t, s)) := fun s => by
    ring
  simp only [e]
  rw [integral_const_mul, integral_triangleDensity h0.le, triangleWin]
  field_simp

/-- Strategies that can be integrated against the values of the rival. -/
def MeasurableOnUnit (β : ℝ → ℝ) : Prop :=
  AEMeasurable β (volume.restrict (Set.Ioo (0 : ℝ) 1))

theorem integrable_winShare {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t : ℝ} (h0 : 0 < t) (b : ℝ) :
    IntegrableOn (fun s => winShare b (β s)) (Set.Ioo 0 (1 - t)) := by
  have hm : AEMeasurable β (volume.restrict (Set.Ioo 0 (1 - t))) :=
    h.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right (by linarith)) le_rfl)
  refine Integrable.mono' (g := fun _ => 1) (integrable_const _)
    ((measurable_winShare b).comp_aemeasurable hm).aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (winShare_mem _ _).1]
  exact (winShare_mem _ _).2

theorem triangleWin_nonneg (β : ℝ → ℝ) (t b : ℝ) : 0 ≤ triangleWin β t b :=
  integral_nonneg fun _ => (winShare_mem _ _).1

theorem triangleWin_of_neg (β : ℝ → ℝ) (t : ℝ) {b : ℝ} (h : b < 0) : triangleWin β t b = 0 := by
  simp only [triangleWin, winShare_of_neg h, integral_zero]

theorem triangleWin_of_lt {β : ℝ → ℝ} {t b : ℝ} (h1 : t < 1) (hb : 0 ≤ b)
    (h : ∀ s ∈ Set.Ioo 0 (1 - t), β s < b) : triangleWin β t b = 1 - t := by
  rw [triangleWin, setIntegral_congr_fun measurableSet_Ioo fun s hs => winShare_of_lt hb (h s hs)]
  simp [h1.le]

theorem triangleWin_le {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (b : ℝ) : triangleWin β t b ≤ 1 - t := by
  calc triangleWin β t b ≤ ∫ s in Set.Ioo 0 (1 - t), (1 : ℝ) :=
        integral_mono (integrable_winShare h h0 b) (integrable_const _)
          fun _ => (winShare_mem _ _).2
    _ = 1 - t := by simp [h1.le]

/-- A nonnegative bid that never wins is below almost all of the rival's bids. -/
theorem triangleWin_eq_zero {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t b : ℝ} (h0 : 0 < t)
    (hb : 0 ≤ b) (hw : triangleWin β t b = 0) : ∀ᵐ s, s ∈ Set.Ioo 0 (1 - t) → b < β s := by
  have := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => (winShare_mem _ _).1)
    (integrable_winShare h h0 b)).1 hw
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 this] with s hs hmem
  have h2 : winShare b (β s) = 0 := hs hmem
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h3 | h3
  · rw [winShare_of_lt hb h3] at h2; exact one_ne_zero h2
  · rw [h3, winShare_self hb] at h2; norm_num at h2

/-- A bid that always wins is above almost all of the rival's bids. -/
theorem triangleWin_eq_one {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t b : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (hw : 1 - t ≤ triangleWin β t b) :
    ∀ᵐ s, s ∈ Set.Ioo 0 (1 - t) → β s < b := by
  have hi := integrable_winShare h h0 b
  have h3 : ∫ s in Set.Ioo 0 (1 - t), (1 - winShare b (β s)) = 0 := by
    rw [integral_sub (integrable_const _) hi]
    have := triangleWin_le h h0 h1 b
    have h4 : ∫ s in Set.Ioo 0 (1 - t), (1 : ℝ) = 1 - t := by simp [h1.le]
    rw [h4]
    change 1 - t - triangleWin β t b = 0
    linarith
  have := (setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun s => sub_nonneg.2 (winShare_mem b (β s)).2)
    ((integrable_const _).sub hi)).1 h3
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 this] with s hs hmem
  have h2 : 1 - winShare b (β s) = 0 := hs hmem
  by_contra hc
  have h5 : winShare b (β s) ≤ 1 / 2 := by
    rcases (not_lt.1 hc).lt_or_eq with h3 | h3
    · rw [winShare_of_gt h3]; norm_num
    · rcases lt_or_ge b 0 with hb | hb
      · rw [winShare_of_neg hb]; norm_num
      · rw [← h3, winShare_self hb]
  linarith

theorem exists_of_ae_Ioo {P : ℝ → Prop} {a b c : ℝ} (h : ∀ᵐ s, s ∈ Set.Ioo 0 c → P s)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ c) : ∃ s ∈ Set.Ioo a b, P s := by
  by_contra hc
  push Not at hc
  have h1 : volume (Set.Ioo a b) = 0 := measure_mono_null
    (fun s hs h2 => hc s hs (h2 ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩)) (t := {s | ¬(s ∈ Set.Ioo 0
      c → P s)})
    (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- `α` is optimal against `β` at every value in `(0, 1)`. -/
def TriangleBest (α β : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ b, (t - b) * triangleWin β t b ≤ (t - α t) * triangleWin β t (α t)

theorem TriangleBest.nonneg {α β : ℝ → ℝ} (h : TriangleBest α β) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ (t - α t) * triangleWin β t (α t) := by
  have := h t ht (-1)
  rwa [triangleWin_of_neg β t (by norm_num), mul_zero] at this

/-- A bid above the own value never wins. -/
theorem TriangleBest.never_wins {α β : ℝ → ℝ} (h : TriangleBest α β) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hb : t < α t) : triangleWin β t (α t) = 0 :=
  le_antisymm (by nlinarith [h.nonneg ht, triangleWin_nonneg β t (α t)]) (triangleWin_nonneg _ _ _)

/-- Against a rival who never bids more than `0`, the only optimal bid is `0`, and it is optimal
only if the rival bids less than `0`. -/
theorem TriangleBest.of_nonpos {α β : ℝ → ℝ} (h : TriangleBest α β) (hβ : MeasurableOnUnit β)
    (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, β s ≤ 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    α t = 0 ∧ ∀ᵐ s, s ∈ Set.Ioo 0 (1 - t) → β s < 0 := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : t * (1 - t) ≤ (t - α t) * triangleWin β t (α t) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h3 := h t ht ε
    rw [triangleWin_of_lt ht.2 hε.le fun s hs =>
      (h0 s ⟨hs.1, hs.2.trans (by linarith [ht.1])⟩).trans_lt hε] at h3
    nlinarith [ht.1]
  have h3 := triangleWin_le hβ ht.1 ht.2 (α t)
  have h4 := triangleWin_nonneg β t (α t)
  have h5 : 0 < t * (1 - t) := mul_pos ht.1 h1
  have h6 : 0 ≤ α t := by
    by_contra hc
    rw [triangleWin_of_neg β t (not_le.1 hc), mul_zero] at h2
    linarith
  have h7 : α t ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < t - α t := by
      by_contra hc'
      nlinarith
    nlinarith
  have h8 : α t = 0 := le_antisymm h7 h6
  refine ⟨h8, ?_⟩
  rw [h8, sub_zero] at h2
  exact triangleWin_eq_one hβ ht.1 ht.2 (le_of_mul_le_mul_left h2 ht.1)

/-- No equilibrium has a strategy that never bids more than `0`. -/
theorem TriangleBest.not_nonpos {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β)
    (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, β s ≤ 0) : False := by
  have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, α t = 0 := fun t ht => (h.of_nonpos hβ h0 ht).1
  have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨s, hs, h2⟩ := exists_of_ae_Ioo (h.of_nonpos hβ h0 hh).2 le_rfl
    (b := 1 / 2) (by norm_num) (by norm_num)
  have h3 := (h'.of_nonpos hα (fun t ht => (h1 t ht).le)
    (t := s) ⟨hs.1, hs.2.trans (by norm_num)⟩).1
  linarith

/-- No equilibrium has a nonincreasing strategy. -/
theorem TriangleBest.not_antitone {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β)
    (ha : AntitoneOn β (Set.Ioo (0 : ℝ) 1)) : False := by
  refine h.not_nonpos h' hα hβ fun s0 hs0 => ?_
  by_contra hc
  push Not at hc
  set d := β s0
  set m := min (min s0 d) (1 / 2)
  have hm0 : 0 < m := lt_min (lt_min hs0.1 hc) (by norm_num)
  have m1 : m ≤ s0 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ 1 / 2 := min_le_right _ _
  have hs1 : m / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : d ≤ β (m / 2) := ha hs1 hs0 (by linarith)
  have h2 := triangleWin_eq_zero hα hs1.1 (hc.le.trans h1) (h'.never_wins hs1 (by linarith))
  obtain ⟨x, hx, h3⟩ := exists_of_ae_Ioo h2 le_rfl hm0 (by linarith)
  have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have h4 := triangleWin_eq_zero hβ hx.1 (hc.le.trans (h1.trans h3.le))
    (h.never_wins hx1 (by linarith [hx.2]))
  obtain ⟨r, hr, h5⟩ := exists_of_ae_Ioo h4 hs1.1.le (b := 1 / 2) (by linarith)
    (by linarith [hx.2])
  have h6 := ha hs1 ⟨hs1.1.trans hr.1, by linarith [hr.2]⟩ hr.1.le
  linarith

/-- With nondecreasing strategies nobody stays out. -/
theorem TriangleBest.nonneg_bid {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β) (ma : MonotoneOn α (Set.Ioo (0 : ℝ) 1))
    (mb : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {s0 : ℝ} (hs0 : s0 ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ β s0 := by
  by_contra hc
  push Not at hc
  have h1 := h' s0 hs0 (s0 / 2)
  rw [triangleWin_of_neg α s0 hc, mul_zero] at h1
  have h2 : triangleWin α s0 (s0 / 2) = 0 :=
    le_antisymm (by nlinarith [hs0.1]) (triangleWin_nonneg _ _ _)
  have h3 := triangleWin_eq_zero hα hs0.1 (by linarith [hs0.1]) h2
  have hx : s0 / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
  obtain ⟨x, hx', h4⟩ := exists_of_ae_Ioo h3 le_rfl (b := min (s0 / 4) (1 - s0))
    (lt_min hx.1 (by linarith [hs0.2])) (min_le_right _ _)
  have h5 : x < s0 / 4 := hx'.2.trans_le (min_le_left _ _)
  have h6 := ma ⟨hx'.1, h5.trans hx.2⟩ hx h5.le
  have h7 := triangleWin_eq_zero hβ hx.1 (by linarith [hs0.1])
    (h.never_wins hx (by linarith [hs0.1]))
  obtain ⟨s, hs, h8⟩ := exists_of_ae_Ioo h7 le_rfl (b := min s0 (1 - s0 / 4))
    (lt_min hs0.1 (by linarith [hs0.2])) (min_le_right _ _)
  have h9 : s < s0 := hs.2.trans_le (min_le_left _ _)
  have h10 := mb ⟨hs.1, h9.trans hs0.2⟩ hs0 h9.le
  linarith [hs0.1]

/-- With nondecreasing strategies, no bid of one bidder is above a bid of the other. -/
theorem TriangleBest.bid_le {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β) (ma : MonotoneOn α (Set.Ioo (0 : ℝ) 1))
    (mb : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {x s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : α x ≤ β s := by
  have hy : max x (1 - s) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left hx.1, max_lt hx.2 (by linarith [hs.1])⟩
  refine (ma hx hy (le_max_left _ _)).trans ?_
  have hy' : 1 - s ≤ max x (1 - s) := le_max_right _ _
  set y := max x (1 - s)
  by_contra hc
  push Not at hc
  have h0 := h.nonneg_bid h' hα hβ ma mb hs
  have hw : ∀ b, β s < b → triangleWin β y b = 1 - y := fun b hb =>
    triangleWin_of_lt hy.2 (h0.trans hb.le) fun r hr =>
      (mb ⟨hr.1, by linarith [hr.2, hy.1]⟩ hs (by linarith [hr.2])).trans_lt hb
  have h1 := h y hy ((β s + α y) / 2)
  rw [hw _ (by linarith), hw _ hc] at h1
  nlinarith [hy.2]

/-- **Problem 6.2** (Krishna, p. 103): the first-price auction in which the two private values are
uniformly distributed on `x₁ + x₂ ≤ 1` has no equilibrium in monotonic pure strategies. The
strategies of the two bidders may be different, and each may be nondecreasing or nonincreasing. -/
theorem problem_6_2 {β : Fin 2 → ℝ → ℝ}
    (hβ : ∀ i, MonotoneOn (β i) (Set.Ioo 0 1) ∨ AntitoneOn (β i) (Set.Ioo 0 1)) :
    ¬ triangleGame.IsBNEOn (fun _ => Set.Ioo 0 1) β := fun h => by
  have hm : ∀ i, MeasurableOnUnit (β i) := fun i => (hβ i).elim
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo)
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo)
  have hb : ∀ i, TriangleBest (β i) (β i.rev) := fun i t ht b => by
    have h1 := h i t ht b
    rw [triangleGame_interim β i ht.1 ht.2, triangleGame_interim β i ht.1 ht.2] at h1
    exact (div_le_div_iff_of_pos_right (by linarith [ht.2])).1 h1
  have b0 : TriangleBest (β 0) (β 1) := hb 0
  have b1 : TriangleBest (β 1) (β 0) := hb 1
  rcases hβ 0 with m0 | a0
  · rcases hβ 1 with m1 | a1
    · have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      set c := β 0 (1 / 2)
      have e1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, β 1 s = c := fun s hs =>
        le_antisymm (b1.bid_le b0 (hm 1) (hm 0) m1 m0 hs hh)
          (b0.bid_le b1 (hm 0) (hm 1) m0 m1 hh hs)
      have e0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, β 0 t = c := fun t ht =>
        le_antisymm ((b0.bid_le b1 (hm 0) (hm 1) m0 m1 ht hh).trans (e1 _ hh).le)
          ((e1 _ hh).ge.trans (b1.bid_le b0 (hm 1) (hm 0) m1 m0 hh ht))
      have c0 : 0 ≤ c := b1.nonneg_bid b0 (hm 1) (hm 0) m1 m0 hh
      have hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, triangleWin (β 1) t c = (1 - t) / 2 := fun t ht => by
        rw [triangleWin, setIntegral_congr_fun (g := fun _ => 1 / 2) measurableSet_Ioo fun s hs =>
            by
          simp only [e1 s ⟨hs.1, hs.2.trans (by linarith [ht.1])⟩, winShare_self c0]]
        have := ht.2.le
        simp [this]
        ring
      rcases lt_or_ge c 1 with c1 | c1
      · have ht : (1 + c) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h1 := b0 _ ht (c + (1 - c) / 8)
        rw [e0 _ ht, hw _ ht, triangleWin_of_lt ht.2 (by linarith) fun s hs => by
          rw [e1 s ⟨hs.1, hs.2.trans (by linarith)⟩]; linarith] at h1
        nlinarith
      · have h1 := b0.nonneg hh
        rw [e0 _ hh, hw _ hh] at h1
        norm_num at h1
        linarith
    · exact b0.not_antitone b1 (hm 0) (hm 1) a1
  · exact b1.not_antitone b0 (hm 1) (hm 0) a0

end Krishna.InterdependentValues
