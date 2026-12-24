/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricRegularity

/-!
# The differential equations of an asymmetric first-price auction

Krishna, *Auction Theory*, §4.3.1 (pp. 46-47): the necessary conditions (4.16), (4.17) and (4.18)
for an equilibrium `(β_1, β_2)` with inverse strategies `φ_i = β_i⁻¹`. The book supposes that the
strategies are increasing and differentiable. Both properties are consequences of optimality:

* `equation_4_16`: the bidders make the same highest bid;
* `firstPriceEq_no_gap`, `firstPriceEq_image`, `firstPriceEq_continuousOn`: there are no gaps in the
  bids, so that the strategies are continuous and every bid in `(0, b̄]` is made by both bidders;
* `equation_4_17`, `equation_4_18`: the distribution functions of the bids and the inverse
  strategies are differentiable on `(0, b̄)` and satisfy the differential equations.

An inverse strategy is any function `φ_i` with `φ_i(β_i(x)) = x` for `x ∈ (0, ω_i]`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- `H(b) = Prob[β(X) ≤ b]`, the distribution function of the bids of a bidder with values from `D`
who follows `β` (Krishna, p. 46). -/
noncomputable def bidDist (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : ℝ := D.law.real {t | β t ≤ b}

/-- The distribution function of the bids is the distribution function of the law of the bids. -/
theorem bidDist_eq_cdf {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) :
    bidDist D β = ProbabilityTheory.cdf (D.law.map β) := by
  have := D.isProbabilityMeasure_law
  funext b
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply_of_aemeasurable hβ measurableSet_Iic]
  rfl

theorem bidDist_mono (D : ValueDist) (β : ℝ → ℝ) : Monotone (bidDist D β) := by
  have := D.isProbabilityMeasure_law
  exact fun a b hab => measureReal_mono fun t (ht : β t ≤ a) => ht.trans hab

/-- A slightly higher bid wins with a slightly higher probability. -/
theorem exists_bidDist_lt {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (d : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ ε, 0 < ε ∧ bidDist D β (d + ε) < bidDist D β d + η := by
  have h1 := (ProbabilityTheory.cdf (D.law.map β)).right_continuous d
  rw [← bidDist_eq_cdf hβ] at h1
  have h2 := h1.tendsto (Iio_mem_nhds (lt_add_of_pos_right (bidDist D β d) hη))
  obtain ⟨u, hu, hus⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
  refine ⟨(u - d) / 2, half_pos (sub_pos.2 hu), ?_⟩
  exact hus ⟨by linarith [sub_pos.2 (show d < u from hu)],
    by linarith [sub_pos.2 (show d < u from hu)]⟩

variable {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

theorem ae_mem_Ioo (hw : ∀ i, (D i).ω = (w i : EReal)) (i : Fin 2) :
    ∀ᵐ t ∂(D i).law, t ∈ Set.Ioo 0 (w i) := by
  have := (D i).ae_mem_openSupport
  rwa [hw, openSupport_coe] at this

/-! ### No gaps -/

/-- In equilibrium there are no ties, so that a bid `b` wins against bidder `i` with probability
`H_i(b)`. -/
theorem firstPriceEq_bidWin (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) (b : ℝ) :
    bidWin (D i) (β i) b = bidDist (D i) (β i) b := by
  have h1 := firstPriceEq_no_atoms hw hβ h i b
  rw [bidDist, law_real_le_eq (hβ i), bidWin, h1]
  ring

/-- **p. 46** (Krishna): the expected profit of bidder `i` with value `x` from any bid `b ≥ 0` is
`H_j(b) (x - b)`. -/
theorem firstPriceEq_profit (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (j : Fin 2) (x : ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    bidProfit (D j) (β j) x b = bidDist (D j) (β j) b * (x - b) := by
  rw [bidProfit_of_nonneg _ _ _ hb, firstPriceEq_bidWin hw hβ h]

/-- The equilibrium condition in terms of the distributions of the bids. -/
theorem firstPriceEq_optimal (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) {b : ℝ} (hb : 0 ≤ b) :
    bidDist (D j) (β j) b * (x - b) ≤ bidDist (D j) (β j) (β i x) * (x - β i x) := by
  have h1 := firstPriceEq_le hw hβ h hij ⟨hx.1.le, hx.2⟩ b
  rwa [firstPriceEq_profit hw hβ h _ _ hb,
    firstPriceEq_profit hw hβ h _ _ (firstPriceEq_bounds hw hβ h hij hx).1] at h1

theorem firstPriceEq_bidDist_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (j : Fin 2) {b : ℝ}
    (hb : 0 < b) : 0 < bidDist (D j) (β j) b := by
  rw [← firstPriceEq_bidWin hw hβ h]
  exact firstPriceEq_bidWin_pos hw hβ h j hb

/-- A positive value makes a positive bid. -/
theorem firstPriceEq_bid_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (w i)) : 0 < β i x := by
  have hx2 : x / 2 ∈ Set.Ioc 0 (w i) := ⟨half_pos hx.1, (half_le_self hx.1.le).trans hx.2⟩
  exact (firstPriceEq_bounds hw hβ h (rival_ne i) hx2).1.trans_lt
    (firstPriceEq_strictMonoOn hw hβ h i hx2 hx (half_lt_self hx.1))

/-- `H_i(β_i(x)) = F_i(x)`. -/
theorem firstPriceEq_bidDist_bid (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (w i)) : bidDist (D i) (β i) (β i x) = (D i).F x := by
  rw [(D i).F_eq_measureReal]
  refine measureReal_congr ?_
  filter_upwards [ae_mem_Ioo hw i] with t ht
  exact propext ((firstPriceEq_strictMonoOn hw hβ h i).le_iff_le ⟨ht.1, ht.2.le⟩ hx)

/-- The highest bid of bidder `i` wins against bidder `j` for sure only if it is not higher than
`j`'s highest bid. -/
theorem firstPriceEq_top_le (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2}
    (hij : j ≠ i) : β i (w i) ≤ β j (w j) := by
  have hlaw := (D j).isProbabilityMeasure_law
  by_contra! hn
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  have hwj : w j ∈ Set.Ioc 0 (w j) := ⟨width_pos hw j, le_rfl⟩
  have h0 := firstPriceEq_bid_pos hw hβ h j hwj
  have h1 : ∀ b, β j (w j) ≤ b → bidDist (D j) (β j) b = 1 := fun b hb => by
    rw [← probReal_univ (μ := (D j).law)]
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ioo hw j] with t ht
    exact propext ⟨fun _ => trivial, fun _ => ((firstPriceEq_monotoneOn hw hβ h j)
      ⟨ht.1, ht.2.le⟩ hwj ht.2.le).trans hb⟩
  have h2 := firstPriceEq_optimal hw hβ h hij hwi h0.le
  rw [h1 _ le_rfl, h1 _ hn.le] at h2
  linarith

/-- **(4.16)** (Krishna, p. 46): both bidders make the same highest bid,
`b̄ = β_1(ω_1) = β_2(ω_2)`. -/
theorem equation_4_16 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i j : Fin 2) :
    β i (w i) = β j (w j) := by
  by_cases hij : j = i
  · rw [hij]
  · exact le_antisymm (firstPriceEq_top_le hw hβ h hij) (firstPriceEq_top_le hw hβ h (Ne.symm hij))

/-- If nobody bids between `a` and `d`, the bids in `(a, d]` win with the same probability. -/
theorem firstPriceEq_const_of_gap (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i : Fin 2} {a d : ℝ}
    (hgap : ∀ x ∈ Set.Ioc 0 (w i), ¬ (a < β i x ∧ β i x < d)) {u v : ℝ} (hu : a < u)
    (hv : v ≤ d) (huv : u < v) : bidDist (D i) (β i) v = bidDist (D i) (β i) u := by
  rw [← firstPriceEq_bidWin hw hβ h i v, bidWin, firstPriceEq_no_atoms hw hβ h i v, mul_zero,
    add_zero]
  refine measureReal_congr ?_
  filter_upwards [ae_mem_Ioo hw i] with t ht
  refine propext ⟨fun (h1 : β i t < v) => ?_, fun (h1 : β i t ≤ u) => h1.trans_lt huv⟩
  by_contra! hn
  have h2 : u < β i t := by simpa using hn
  exact hgap t ⟨ht.1, ht.2.le⟩ ⟨hu.trans h2, h1.trans_le hv⟩

/-- If one bidder never bids in `(a, d)`, the other never bids in `(a, d]`. -/
theorem firstPriceEq_gap_rival (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {a d : ℝ} (ha : 0 < a) (hgap : ∀ x ∈ Set.Ioc 0 (w i), ¬ (a < β i x ∧ β i x < d)) :
    ∀ y ∈ Set.Ioc 0 (w j), ¬ (a < β j y ∧ β j y ≤ d) := by
  rintro y hy ⟨h1, h2⟩
  have h3 := firstPriceEq_optimal hw hβ h hij.symm hy (b := (a + β j y) / 2) (by linarith)
  rw [firstPriceEq_const_of_gap hw hβ h hgap (u := (a + β j y) / 2) (by linarith) h2
    (by linarith)] at h3
  have h4 := firstPriceEq_bidDist_pos hw hβ h i (b := (a + β j y) / 2) (by linarith)
  nlinarith

/-- **There are no gaps in the equilibrium bids**: below the highest bid each interval contains
bids of both bidders. -/
theorem firstPriceEq_no_gap (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β i (w i)) :
    ∃ x ∈ Set.Ioc 0 (w i), a < β i x ∧ β i x < b := by
  by_contra! hn
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  have hji := rival_ne i
  set j := rival i
  set c := (a + b) / 2 with hc
  have hc0 : 0 < c := by linarith
  have hcb : c < b := by linarith
  set S : Set ℝ := {d | b ≤ d ∧ ∀ x ∈ Set.Ioc 0 (w i), ¬ (c < β i x ∧ β i x < d)} with hS
  have hbS : b ∈ S := ⟨le_rfl, fun x hx hh => absurd (hn x hx (by linarith [hh.1]))
    (not_le.2 hh.2)⟩
  have hbdd : BddAbove S := ⟨β i (w i), fun d hd => by
    by_contra! hlt
    exact hd.2 _ hwi ⟨hcb.trans_le hb, hlt⟩⟩
  set d := sSup S with hd
  have hbd : b ≤ d := le_csSup hbdd hbS
  have hgap : ∀ x ∈ Set.Ioc 0 (w i), ¬ (c < β i x ∧ β i x < d) := by
    rintro x hx ⟨h1, h2⟩
    obtain ⟨e, he, hxe⟩ := exists_lt_of_lt_csSup ⟨b, hbS⟩ h2
    exact he.2 x hx ⟨h1, hxe⟩
  have hgapj := firstPriceEq_gap_rival hw hβ h hji hc0 hgap
  have hgapi := firstPriceEq_gap_rival hw hβ h hji.symm hc0
    fun y hy hh => hgapj y hy ⟨hh.1, hh.2.le⟩
  set m := (c + d) / 2 with hm
  have hW := firstPriceEq_bidDist_pos hw hβ h j (b := m) (by linarith)
  have hWd : bidDist (D j) (β j) d = bidDist (D j) (β j) m :=
    firstPriceEq_const_of_gap hw hβ h (fun y hy hh => hgapj y hy ⟨hh.1, hh.2.le⟩)
      (by linarith) le_rfl (by linarith)
  have hwpos := width_pos hw i
  obtain ⟨ε, hε, hεd⟩ := exists_bidDist_lt (hβ j) d
    (show 0 < bidDist (D j) (β j) m * (d - m) / w i from
      div_pos (mul_pos hW (by linarith)) hwpos)
  obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ Set.Ioc 0 (w i), c < β i x ∧ β i x < d + ε := by
    by_contra! hcon
    have : d + ε ∈ S := ⟨by linarith, fun x hx hh => absurd (hcon x hx hh.1) (not_le.2 hh.2)⟩
    linarith [le_csSup hbdd this]
  have hx3 : d < β i x := by
    by_contra! hle
    exact hgapi x hx ⟨hx1, hle⟩
  have h1 := firstPriceEq_optimal hw hβ h hji hx (b := m) (by linarith)
  have h2 := (bidDist_mono (D j) (β j) hx2.le).trans_lt hεd
  rw [hWd] at h2
  have h3 := (firstPriceEq_bounds hw hβ h hji hx).2.1
  have h4 : bidDist (D j) (β j) m * (d - m) / w i * (x - β i x) ≤
      bidDist (D j) (β j) m * (d - m) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hwpos]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hW.le (by linarith))
  nlinarith

/-- Every bid in `(0, b̄]` is made by each of the bidders at some value. -/
theorem firstPriceEq_surj (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : ∃ x ∈ Set.Ioc 0 (w i), β i x = b := by
  have hmono := firstPriceEq_strictMonoOn hw hβ h i
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  set S : Set ℝ := {x | x ∈ Set.Ioc 0 (w i) ∧ β i x ≤ b} with hS
  have h0 : min b (w i) ∈ S := by
    have : min b (w i) ∈ Set.Ioc 0 (w i) := ⟨lt_min hb.1 hwi.1, min_le_right _ _⟩
    exact ⟨this, (firstPriceEq_bounds hw hβ h (rival_ne i) this).2.1.le.trans (min_le_left _ _)⟩
  have hbdd : BddAbove S := ⟨w i, fun x hx => hx.1.2⟩
  have hx0 : sSup S ∈ Set.Ioc 0 (w i) :=
    ⟨(lt_min hb.1 hwi.1).trans_le (le_csSup hbdd h0), csSup_le ⟨_, h0⟩ fun x hx => hx.1.2⟩
  refine ⟨sSup S, hx0, ?_⟩
  rcases lt_trichotomy (β i (sSup S)) b with hlt | heq | hgt
  · obtain ⟨x, hx, h1, h2⟩ := firstPriceEq_no_gap hw hβ h i
      (firstPriceEq_bid_pos hw hβ h i hx0).le hlt hb.2
    exact absurd (le_csSup hbdd (show x ∈ S from ⟨hx, h2.le⟩))
      (not_le.2 ((hmono.lt_iff_lt hx0 hx).1 h1))
  · exact heq
  · obtain ⟨x, hx, h1, h2⟩ := firstPriceEq_no_gap hw hβ h i hb.1.le hgt
      (hmono.monotoneOn hx0 hwi hx0.2)
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, h0⟩ ((hmono.lt_iff_lt hx hx0).1 h2)
    exact absurd (hmono hx hy.1 hxy) (not_lt.2 (hy.2.trans h1.le))

/-- The equilibrium bids of the positive values are exactly the bids in `(0, b̄]`. -/
theorem firstPriceEq_image (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    β i '' Set.Ioc 0 (w i) = Set.Ioc 0 (β i (w i)) := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨firstPriceEq_bid_pos hw hβ h i hx, firstPriceEq_monotoneOn hw hβ h i hx
      ⟨width_pos hw i, le_rfl⟩ hx.2⟩
  · intro hb
    obtain ⟨x, hx, hxb⟩ := firstPriceEq_surj hw hβ h i hb
    exact ⟨x, hx, hxb⟩

/-- An increasing function that maps `(0, a]` onto `(0, c]` is continuous on `(0, a]`. -/
theorem continuousOn_of_image_Ioc {g : ℝ → ℝ} {a c : ℝ} (hg : StrictMonoOn g (Set.Ioc 0 a))
    (him : g '' Set.Ioc 0 a = Set.Ioc 0 c) : ContinuousOn g (Set.Ioc 0 a) := by
  intro x hx
  have hgx : g x ∈ Set.Ioc 0 c := him ▸ ⟨x, hx, rfl⟩
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro u hu
    obtain ⟨y, hy, hyu⟩ : max u (g x / 2) ∈ g '' Set.Ioc 0 a := by
      rw [him]
      exact ⟨lt_max_of_lt_right (half_pos hgx.1),
        max_le (hu.le.trans hgx.2) ((half_le_self hgx.1.le).trans hgx.2)⟩
    have hyx : y < x := (hg.lt_iff_lt hy hx).1 (hyu ▸ max_lt hu (half_lt_self hgx.1))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyx)]
      with t ht hyt
    exact (le_max_left u (g x / 2)).trans_lt (hyu ▸ hg hy ht hyt)
  · intro u hu
    rcases le_or_gt u c with huc | huc
    · obtain ⟨y, hy, hyu⟩ : u ∈ g '' Set.Ioc 0 a := by
        rw [him]; exact ⟨hgx.1.trans hu, huc⟩
      have hxy : x < y := (hg.lt_iff_lt hx hy).1 (hyu ▸ hu)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)]
        with t ht hyt
      exact hyu ▸ hg ht hy hyt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : g t ∈ Set.Ioc 0 c := him ▸ ⟨t, ht, rfl⟩
      exact this.2.trans_lt huc

/-- **The equilibrium strategies are continuous** at every positive value. (At the value `0` a
bidder can stay out; the bids of low values tend to `0` because they are below the values.) -/
theorem firstPriceEq_continuousOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    ContinuousOn (β i) (Set.Ioc 0 (w i)) :=
  continuousOn_of_image_Ioc (firstPriceEq_strictMonoOn hw hβ h i) (firstPriceEq_image hw hβ h i)

/-- If the bidders only make nonnegative bids, then `β_i(0) = 0`, as the book has it (p. 46), and
the strategies are continuous and strictly increasing on all of `[0, ω_i]`. -/
theorem firstPriceEq_closed (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2)
    (h0 : 0 ≤ β i 0) :
    β i 0 = 0 ∧ StrictMonoOn (β i) (Set.Icc 0 (w i)) ∧ ContinuousOn (β i) (Set.Icc 0 (w i)) := by
  have hz : β i 0 = 0 := le_antisymm (firstPriceEq_zero hw hβ h i) h0
  refine ⟨hz, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, hz]
      exact firstPriceEq_bid_pos hw hβ h i ⟨h1 ▸ hxy, hy.2⟩
    · exact firstPriceEq_strictMonoOn hw hβ h i ⟨h1, hx.2⟩ ⟨h1.trans hxy, hy.2⟩ hxy
  · intro x hx
    rcases hx.1.eq_or_lt with h1 | h1
    · subst h1
      rw [ContinuousWithinAt, hz]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with h2 | h2
        · rw [← h2, hz]
        · exact (firstPriceEq_bid_pos hw hβ h i ⟨h2, ht.2⟩).le
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with h2 | h2
        · rw [← h2, hz]; rfl
        · exact (firstPriceEq_bounds hw hβ h (rival_ne i) ⟨h2, ht.2⟩).2.1.le
    · refine (firstPriceEq_continuousOn hw hβ h i x ⟨h1, hx.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)]
        with t ht h2
      exact ⟨h2, ht.2⟩

/-! ### The inverse strategies -/

/-- Inverse strategies exist. -/
theorem firstPriceEq_exists_inverse (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) :
    ∃ φ : Fin 2 → ℝ → ℝ, ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x :=
  ⟨fun i => Function.invFunOn (β i) (Set.Ioc 0 (w i)), fun i _ hx =>
    (firstPriceEq_strictMonoOn hw hβ h i).injOn.leftInvOn_invFunOn hx⟩

variable {φ : Fin 2 → ℝ → ℝ}

theorem firstPriceEq_inverse_mem (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : φ i b ∈ Set.Ioc 0 (w i) ∧ β i (φ i b) = b := by
  obtain ⟨x, hx, rfl⟩ := firstPriceEq_surj hw hβ h i hb
  rw [hφ i x hx]
  exact ⟨hx, rfl⟩

theorem firstPriceEq_inverse_strictMonoOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    StrictMonoOn (φ i) (Set.Ioc 0 (β i (w i))) := by
  intro b hb c hc hbc
  obtain ⟨h1, h2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb
  obtain ⟨h3, h4⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hc
  exact ((firstPriceEq_strictMonoOn hw hβ h i).lt_iff_lt h1 h3).1 (by rwa [h2, h4])

theorem firstPriceEq_inverse_top (hw : ∀ i, (D i).ω = (w i : EReal))
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) : φ i (β i (w i)) = w i :=
  hφ i _ ⟨width_pos hw i, le_rfl⟩

theorem firstPriceEq_inverse_continuousOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    ContinuousOn (φ i) (Set.Ioc 0 (β i (w i))) := by
  refine continuousOn_of_image_Ioc (c := w i)
    (firstPriceEq_inverse_strictMonoOn hw hβ h hφ i) ?_
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (firstPriceEq_inverse_mem hw hβ h hφ i hb).1
  · intro hx
    refine ⟨β i x, ?_, hφ i x hx⟩
    rw [← firstPriceEq_image hw hβ h i]
    exact ⟨x, hx, rfl⟩

/-- The bidder who bids `b` has a value above `b`. -/
theorem firstPriceEq_lt_inverse (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : b < φ i b := by
  obtain ⟨h1, h2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb
  have := (firstPriceEq_bounds hw hβ h (rival_ne i) h1).2.1
  rwa [h2] at this

/-- `φ_i(b) → 0` as `b → 0`. -/
theorem firstPriceEq_inverse_tendsto_zero (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    Tendsto (φ i) (𝓝[>] 0) (𝓝 0) := by
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  rw [tendsto_order]
  constructor
  · intro u hu
    filter_upwards [Ioc_mem_nhdsGT (firstPriceEq_bid_pos hw hβ h i hwi)] with b hb
    exact hu.trans (firstPriceEq_inverse_mem hw hβ h hφ i hb).1.1
  · intro u hu
    have hm : min u (w i) ∈ Set.Ioc 0 (w i) := ⟨lt_min hu hwi.1, min_le_right _ _⟩
    have hm0 := firstPriceEq_bid_pos hw hβ h i hm
    have hmt : β i (min u (w i)) ≤ β i (w i) := firstPriceEq_monotoneOn hw hβ h i hm hwi hm.2
    filter_upwards [Ioo_mem_nhdsGT hm0] with b hb
    have := firstPriceEq_inverse_strictMonoOn hw hβ h hφ i ⟨hb.1, hb.2.le.trans hmt⟩ ⟨hm0, hmt⟩ hb.2
    rw [hφ i _ hm] at this
    exact this.trans_le (min_le_left _ _)

/-- **p. 46** (Krishna): `H_i(b) = F_i(φ_i(b))` is the distribution function of bidder `i`'s
bids. -/
theorem firstPriceEq_bidDist_eq (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : bidDist (D i) (β i) b = (D i).F (φ i b) := by
  obtain ⟨h1, h2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb
  rw [← firstPriceEq_bidDist_bid hw hβ h i h1, h2]

/-! ### The differential equations -/

/-- The slope of a function that lies between two quantities with the same limit. -/
theorem hasDerivAt_of_slope_mem {H A B : ℝ → ℝ} {b L : ℝ} (hA : Tendsto A (𝓝[≠] b) (𝓝 L))
    (hB : Tendsto B (𝓝[≠] b) (𝓝 L))
    (h : ∀ᶠ c in 𝓝[≠] b, min (A c) (B c) ≤ slope H b c ∧ slope H b c ≤ max (A c) (B c)) :
    HasDerivAt H L b := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hA.min hB
  have h2 := hA.max hB
  rw [min_self] at h1
  rw [max_self] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (h.mono fun _ hc => hc.1)
    (h.mono fun _ hc => hc.2)

/-- The distribution function of the bids of bidder `j` is differentiable on `(0, b̄)`. -/
theorem firstPriceEq_bidDist_hasDerivAt (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (bidDist (D j) (β j)) (bidDist (D j) (β j) b / (φ i b - b)) b := by
  set H := bidDist (D j) (β j) with hH
  have hb' : b ∈ Set.Ioc 0 (β i (w i)) := ⟨hb.1, hb.2.le⟩
  have hgt := firstPriceEq_lt_inverse hw hβ h hφ i hb'
  have hφc : ContinuousAt (φ i) b := (firstPriceEq_inverse_continuousOn hw hβ h hφ i).continuousAt
    (Ioc_mem_nhds hb.1 hb.2)
  have hid : Tendsto (fun c : ℝ => c) (𝓝[≠] b) (𝓝 b) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hφt : Tendsto (φ i) (𝓝[≠] b) (𝓝 (φ i b)) := tendsto_nhdsWithin_of_tendsto_nhds hφc
  have hne : φ i b - b ≠ 0 := (sub_pos.2 hgt).ne'
  have hAlim : Tendsto (fun c => φ i b - c) (𝓝[≠] b) (𝓝 (φ i b - b)) :=
    tendsto_const_nhds.sub hid
  have hBlim : Tendsto (fun c => φ i c - c) (𝓝[≠] b) (𝓝 (φ i b - b)) := hφt.sub hid
  refine hasDerivAt_of_slope_mem (A := fun c => H b / (φ i b - c))
    (B := fun c => H b / (φ i c - c)) (tendsto_const_nhds.div hAlim hne)
    (tendsto_const_nhds.div hBlim hne) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb.1 hb.2),
    hAlim.eventually (lt_mem_nhds (sub_pos.2 hgt)), hBlim.eventually (lt_mem_nhds (sub_pos.2 hgt))]
    with c hcb hc hA hB
  have hc' : c ∈ Set.Ioc 0 (β i (w i)) := ⟨hc.1, hc.2.le⟩
  obtain ⟨m1, e1⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb'
  obtain ⟨m2, e2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hc'
  have k1 := firstPriceEq_optimal hw hβ h hij m1 hc.1.le
  have k2 := firstPriceEq_optimal hw hβ h hij m2 hb.1.le
  rw [e1, ← hH] at k1
  rw [e2, ← hH] at k2
  have j1 : (H c - H b) * (φ i b - c) ≤ H b * (c - b) := by linarith
  have j2 : H b * (c - b) ≤ (H c - H b) * (φ i c - c) := by linarith
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show c ≠ b from hcb) with hlt | hlt
  · have hneg : c - b < 0 := sub_neg.2 hlt
    constructor
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff_of_neg hneg, div_mul_eq_mul_div, le_div_iff₀ hA]
      exact j1
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff_of_neg hneg, div_mul_eq_mul_div, div_le_iff₀ hB]
      exact j2
  · have hpos : 0 < c - b := sub_pos.2 hlt
    constructor
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ hpos, div_mul_eq_mul_div, div_le_iff₀ hB]
      exact j2
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff₀ hpos, div_mul_eq_mul_div, le_div_iff₀ hA]
      exact j1

/-- **(4.17)** (Krishna, p. 46). For `0 < b < b̄` the distribution `H_j = F_j ∘ φ_j` of bidder `j`'s
bids has a derivative `h_j(b)`, and

`h_j(b) (φ_i(b) - b) = H_j(b)`.

Neither monotonicity nor differentiability of the strategies has to be assumed. -/
theorem equation_4_17 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    ∃ hj, HasDerivAt (fun c => (D j).F (φ j c)) hj b ∧
      hj * (φ i b - b) = (D j).F (φ j b) := by
  have htop := equation_4_16 hw hβ h i j
  have hgt := firstPriceEq_lt_inverse hw hβ h hφ i ⟨hb.1, hb.2.le⟩
  have h1 := firstPriceEq_bidDist_hasDerivAt hw hβ h hφ hij hb
  have h2 : bidDist (D j) (β j) =ᶠ[𝓝 b] fun c => (D j).F (φ j c) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with c hc
    exact firstPriceEq_bidDist_eq hw hβ h hφ j ⟨hc.1, htop ▸ hc.2.le⟩
  refine ⟨_, h1.congr_of_eventuallyEq h2.symm, ?_⟩
  rw [div_mul_cancel₀ _ (sub_pos.2 hgt).ne', h2.eq_of_nhds]

/-- **(4.18)** (Krishna, p. 47). For `0 < b < b̄` the inverse strategies are differentiable and

`φ_j'(b) = F_j(φ_j(b)) / f_j(φ_j(b)) · 1 / (φ_i(b) - b)`. -/
theorem equation_4_18 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (φ j) ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b := by
  have htop := equation_4_16 hw hβ h i j
  have hbj : ∀ c ∈ Set.Ioo 0 (β i (w i)), φ j c ∈ openSupport (D j).ω := fun c hc => by
    have hc' : c ∈ Set.Ioc 0 (β j (w j)) := ⟨hc.1, htop ▸ hc.2.le⟩
    have h1 := (firstPriceEq_inverse_mem hw hβ h hφ j hc').1
    rw [hw, openSupport_coe]
    refine ⟨h1.1, ?_⟩
    have := firstPriceEq_inverse_strictMonoOn hw hβ h hφ j hc'
      ⟨hc'.1.trans_le hc'.2, le_rfl⟩ (htop ▸ hc.2)
    rwa [firstPriceEq_inverse_top hw hφ] at this
  have h1 := firstPriceEq_bidDist_hasDerivAt hw hβ h hφ hij hb
  have hHb : ∀ c ∈ Set.Ioo 0 (β i (w i)), bidDist (D j) (β j) c = (D j).F (φ j c) := fun c hc =>
    firstPriceEq_bidDist_eq hw hβ h hφ j ⟨hc.1, htop ▸ hc.2.le⟩
  have hq := (D j).hasDerivAt_quantile ((D j).F_mem_Ioo (hbj b hb))
  rw [← hHb b hb] at hq
  have h2 := hq.comp b h1
  have h3 : φ j =ᶠ[𝓝 b] (D j).quantile ∘ bidDist (D j) (β j) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with c hc
    rw [Function.comp_apply, hHb c hc, (D j).quantile_F (hbj c hc)]
  refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [hHb b hb, (D j).quantile_F (hbj b hb)]
  ring

end Krishna.Extensions
