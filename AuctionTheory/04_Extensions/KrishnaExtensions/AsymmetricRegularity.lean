/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricAuctions

/-!
# Equilibria of asymmetric first-price auctions are increasing

Krishna, *Auction Theory*, §4.3.1 (p. 46). Two bidders with independent values distributed according
to `F_i` on `[0, ω_i]` take part in a first-price auction. The book supposes that the equilibrium
strategies are increasing and differentiable. Here nothing is assumed about an equilibrium except
that the strategies are measurable, and it is shown that every bidder with a positive value

* has a positive expected profit (`firstPriceEq_profit_pos`), and bids less than his value;
* bids strictly more the higher his value (`firstPriceEq_strictMonoOn`), so that no bid is made with
  positive probability.

A bidder with value `0` does not make a positive bid (`firstPriceEq_zero`). The random tie-break is
essential for these results.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### The equilibrium conditions -/

/-- **An equilibrium of the first-price auction with two asymmetric bidders** (Krishna, §4.3.1,
p. 46): the values are independent draws from `F_1` on `[0, ω_1]` and `F_2` on `[0, ω_2]`, there is
no reserve price, and `β_i(x)` is optimal for bidder `i` at every value `x ∈ [0, ω_i]` against all
bids. -/
def IsFirstPriceEq (D : Fin 2 → ValueDist) (β : Fin 2 → ℝ → ℝ) : Prop :=
  @IsAsymmetricEq (Fin 2) _ _ (firstPrice (Fin 2) 0) (fun i => (D i).law)
    (fun i => (D i).isProbabilityMeasure_law) (fun i => closedSupport (D i).ω) β

/-- The probability that the bid `b` wins against a rival with values from `D` who follows `β`: he
bids less, or he bids the same and loses the toss. -/
noncomputable def bidWin (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  D.law.real {t | β t < b} + 1 / 2 * D.law.real {t | β t = b}

/-- The expected profit of a bidder with value `x` from the bid `b`; a negative bid stands for
staying out. -/
noncomputable def bidProfit (D : ValueDist) (β : ℝ → ℝ) (x b : ℝ) : ℝ :=
  if b < 0 then 0 else bidWin D β b * (x - b)

theorem bidProfit_of_neg (D : ValueDist) (β : ℝ → ℝ) (x : ℝ) {b : ℝ} (hb : b < 0) :
    bidProfit D β x b = 0 := by simp [bidProfit, hb]

theorem bidProfit_of_nonneg (D : ValueDist) (β : ℝ → ℝ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    bidProfit D β x b = bidWin D β b * (x - b) := by simp [bidProfit, not_lt.2 hb]

theorem isFirstPriceEq_iff {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ}
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) :
    IsFirstPriceEq D β ↔ ∀ i j, j ≠ i → ∀ x ∈ closedSupport (D i).ω, ∀ b,
      bidProfit (D j) (β j) x b ≤ bidProfit (D j) (β j) x (β i x) := by
  have : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have h : ∀ i x b, (firstPrice (Fin 2) 0).interimPayoff (fun i => (D i).law) β i x b =
      bidProfit (D (rival i)) (β (rival i)) x b := fun i x b => by
    rcases lt_or_ge b 0 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb, bidProfit_of_neg _ _ _ hb]
    · rw [firstPrice_interimPayoff_two hβ _ _ hb, bidProfit_of_nonneg _ _ _ hb, bidWin]
  unfold IsFirstPriceEq
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 0) hβ]
  simp only [h]
  constructor
  · intro H i j hj
    rcases eq_or_eq_rival i j with rfl | rfl
    · exact absurd rfl hj
    · exact H i
  · intro H i
    exact H i _ (rival_ne i)

/-! ### Probabilities of winning -/

theorem bidWin_nonneg (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : 0 ≤ bidWin D β b := by
  unfold bidWin; positivity

variable {D : ValueDist} {β : ℝ → ℝ}

theorem law_real_le_eq (hβ : AEMeasurable β D.law) (b : ℝ) :
    D.law.real {t | β t ≤ b} = D.law.real {t | β t < b} + D.law.real {t | β t = b} := by
  have := D.isProbabilityMeasure_law
  have h : {t | β t ≤ b} = {t | β t < b} ∪ {t | β t = b} := by
    ext t; exact (le_iff_lt_or_eq : β t ≤ b ↔ _)
  have hm : NullMeasurableSet (β ⁻¹' {b}) D.law :=
    hβ.nullMeasurableSet_preimage (measurableSet_singleton b)
  rw [h, measureReal_union₀ (t := {t | β t = b}) hm]
  exact (Set.disjoint_left.2 fun t (h1 : β t < b) (h2 : β t = b) => h1.ne h2).aedisjoint

/-- A higher bid wins against all bids up to a lower one. -/
theorem law_real_le_bidWin {a b : ℝ} (hab : a < b) :
    D.law.real {t | β t ≤ a} ≤ bidWin D β b := by
  have := D.isProbabilityMeasure_law
  have h : D.law.real {t | β t ≤ a} ≤ D.law.real {t | β t < b} :=
    measureReal_mono fun t (ht : β t ≤ a) => ht.trans_lt hab
  unfold bidWin
  linarith [measureReal_nonneg (μ := D.law) (s := {t | β t = b})]

theorem bidWin_le_law (hβ : AEMeasurable β D.law) (b : ℝ) :
    bidWin D β b ≤ D.law.real {t | β t ≤ b} := by
  rw [law_real_le_eq hβ, bidWin]
  linarith [measureReal_nonneg (μ := D.law) (s := {t | β t = b})]

theorem bidWin_mono (hβ : AEMeasurable β D.law) : Monotone (bidWin D β) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (bidWin_le_law hβ a).trans (law_real_le_bidWin h)

theorem bidWin_le_one (hβ : AEMeasurable β D.law) (b : ℝ) : bidWin D β b ≤ 1 := by
  have := D.isProbabilityMeasure_law
  exact (bidWin_le_law hβ b).trans measureReal_le_one

/-- If the bid `b` never wins then the rival always bids more. -/
theorem ae_lt_of_bidWin_eq_zero (hβ : AEMeasurable β D.law) {b : ℝ} (h : bidWin D β b = 0) :
    ∀ᵐ t ∂D.law, b < β t := by
  have := D.isProbabilityMeasure_law
  have h1 := measureReal_nonneg (μ := D.law) (s := {t | β t = b})
  have h2 := measureReal_nonneg (μ := D.law) (s := {t | β t < b})
  have h3 : D.law.real {t | β t ≤ b} = 0 := by
    rw [law_real_le_eq hβ]; unfold bidWin at h; linarith
  rw [measureReal_eq_zero_iff] at h3
  rw [ae_iff]
  simpa using h3

/-- Some bid wins with positive probability. -/
theorem exists_bidWin_pos (hβ : AEMeasurable β D.law) : ∃ b, 0 < b ∧ 0 < bidWin D β b := by
  have := D.isProbabilityMeasure_law
  by_contra! h
  have h1 : ∀ᵐ t ∂D.law, ∀ n : ℕ, (n : ℝ) + 1 < β t := ae_all_iff.2 fun n =>
    ae_lt_of_bidWin_eq_zero hβ (le_antisymm (h _ (by positivity)) (bidWin_nonneg _ _ _))
  obtain ⟨t, ht⟩ := h1.exists
  obtain ⟨n, hn⟩ := exists_nat_gt (β t)
  linarith [ht n]

/-- Something that holds for almost every value holds for some value in each interval. -/
theorem exists_mem_Ioo_of_ae {w : ℝ} (hw : D.ω = (w : EReal)) {p : ℝ → Prop}
    (h : ∀ᵐ x ∂D.law, p x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ w) :
    ∃ x ∈ Set.Ioo a b, p x := by
  have hlaw := D.isProbabilityMeasure_law
  have hatom := D.noAtoms_law
  by_contra! hn
  have h0 : D.law (Set.Ioo a b) = 0 := measure_mono_null (fun x hx => hn x hx) (ae_iff.1 h)
  have h1 : D.law.real (Set.Ioc a b) = 0 := by
    rw [measureReal_eq_zero_iff, ← measure_congr Ioo_ae_eq_Ioc, h0]
  rw [D.law_real_Ioc hab.le] at h1
  have hS : ∀ x, 0 ≤ x → x ≤ w → x ∈ closedSupport D.ω := fun x h1 h2 => by
    rw [hw, closedSupport_coe]; exact ⟨h1, h2⟩
  have := D.F_strictMonoOn (hS a ha (hab.le.trans hb)) (hS b (ha.trans hab.le) hb) hab
  linarith

/-! ### Every positive value makes a positive profit -/

variable {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

/-- The equilibrium inequality for a value in `[0, ω_i]`. -/
theorem firstPriceEq_le (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) (b : ℝ) :
    bidProfit (D j) (β j) x b ≤ bidProfit (D j) (β j) x (β i x) :=
  (isFirstPriceEq_iff hβ).1 h i j hij x (by rwa [hw, closedSupport_coe]) b

theorem firstPriceEq_nonneg (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) : 0 ≤ bidProfit (D j) (β j) x (β i x) := by
  have h1 := firstPriceEq_le hw hβ h hij hx (-1)
  rwa [bidProfit_of_neg _ _ _ (by norm_num)] at h1

theorem width_pos (hw : ∀ i, (D i).ω = (w i : EReal)) (i : Fin 2) : 0 < w i := by
  have := (D i).ω_pos
  rw [hw] at this
  exact_mod_cast this

/-- If bids below `c` never win against bidder `j`, then his values below `c` bid at least `c` and
never win. -/
theorem firstPriceEq_low_values (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {c : ℝ} (hc : 0 < c) (h0 : ∀ b, 0 ≤ b → b < c → bidWin (D j) (β j) b = 0) :
    ∀ᵐ y ∂(D j).law, y < c → c ≤ β j y ∧ bidWin (D i) (β i) (β j y) = 0 := by
  have h1 : ∀ᵐ y ∂(D j).law, ∀ n : ℕ, c - c / ((n : ℝ) + 1) < β j y := ae_all_iff.2 fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ae_lt_of_bidWin_eq_zero (hβ j) (h0 _ ?_ ?_)
    · rw [sub_nonneg, div_le_iff₀ hn]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · linarith [div_pos hc hn]
  filter_upwards [h1, (D j).ae_mem_openSupport] with y hy hyS hyc
  rw [hw, openSupport_coe] at hyS
  have h2 : c ≤ β j y := by
    have hlim : Tendsto (fun n : ℕ => c - c / ((n : ℝ) + 1)) atTop (𝓝 (c - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
      simpa [div_eq_mul_inv] using this
    rw [sub_zero] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun n => (hy n).le)
  refine ⟨h2, ?_⟩
  have h3 := firstPriceEq_nonneg hw hβ h hij.symm ⟨hyS.1.le, hyS.2.le⟩
  rw [bidProfit_of_nonneg _ _ _ (hc.le.trans h2)] at h3
  have h4 := bidWin_nonneg (D i) (β i) (β j y)
  nlinarith

/-- In equilibrium low bids win with positive probability against one of the bidders. -/
theorem firstPriceEq_no_common_zero (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {c : ℝ} (hc : 0 < c) :
    ¬ (bidWin (D i) (β i) c = 0 ∧ bidWin (D j) (β j) c = 0) := by
  intro hcc
  set Z : Set ℝ := {b | 0 < b ∧ bidWin (D i) (β i) b = 0 ∧ bidWin (D j) (β j) b = 0} with hZ
  have hcZ : c ∈ Z := ⟨hc, hcc⟩
  obtain ⟨M, hM0, hM⟩ := exists_bidWin_pos (hβ i)
  have hbdd : BddAbove Z := ⟨M, fun b hb => by
    by_contra! hn
    exact absurd ((bidWin_mono (hβ i) hn.le).trans_eq hb.2.1) (not_le.2 hM)⟩
  set s := sSup Z with hs
  have hs0 : 0 < s := hc.trans_le (le_csSup hbdd hcZ)
  have hzero : ∀ b, 0 ≤ b → b < s →
      bidWin (D i) (β i) b = 0 ∧ bidWin (D j) (β j) b = 0 := fun b _ hb => by
    obtain ⟨z, hz, hbz⟩ := exists_lt_of_lt_csSup ⟨c, hcZ⟩ hb
    exact ⟨le_antisymm ((bidWin_mono (hβ i) hbz.le).trans_eq hz.2.1) (bidWin_nonneg _ _ _),
      le_antisymm ((bidWin_mono (hβ j) hbz.le).trans_eq hz.2.2) (bidWin_nonneg _ _ _)⟩
  have hj := firstPriceEq_low_values hw hβ h hij hs0 fun b h0 hb => (hzero b h0 hb).2
  have hi := firstPriceEq_low_values hw hβ h hij.symm hs0 fun b h0 hb => (hzero b h0 hb).1
  have hlt : ∀ k, 0 < min s (w k) := fun k => lt_min hs0 (width_pos hw k)
  have hsi : bidWin (D i) (β i) s = 0 := by
    obtain ⟨y, hy, hyy⟩ := exists_mem_Ioo_of_ae (hw j) hj le_rfl (hlt j) (min_le_right _ _)
    have := hyy (hy.2.trans_le (min_le_left _ _))
    exact le_antisymm ((bidWin_mono (hβ i) this.1).trans_eq this.2) (bidWin_nonneg _ _ _)
  have hsj : bidWin (D j) (β j) s = 0 := by
    obtain ⟨y, hy, hyy⟩ := exists_mem_Ioo_of_ae (hw i) hi le_rfl (hlt i) (min_le_right _ _)
    have := hyy (hy.2.trans_le (min_le_left _ _))
    exact le_antisymm ((bidWin_mono (hβ j) this.1).trans_eq this.2) (bidWin_nonneg _ _ _)
  obtain ⟨y, hy, hy1, hy2⟩ := exists_mem_Ioo_of_ae (hw j)
    (hj.and (ae_lt_of_bidWin_eq_zero (hβ j) hsj)) le_rfl (hlt j) (min_le_right _ _)
  obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_Ioo_of_ae (hw i)
    (hi.and (ae_lt_of_bidWin_eq_zero (hβ i) hsi)) le_rfl (hlt i) (min_le_right _ _)
  have h1 := (hy1 (hy.2.trans_le (min_le_left _ _))).2
  have h2 := (hz1 (hz.2.trans_le (min_le_left _ _))).2
  have h3 : min (β j y) (β i z) ∈ Z := ⟨hs0.trans (lt_min hy2 hz2),
    le_antisymm ((bidWin_mono (hβ i) (min_le_left _ _)).trans_eq h1) (bidWin_nonneg _ _ _),
    le_antisymm ((bidWin_mono (hβ j) (min_le_right _ _)).trans_eq h2) (bidWin_nonneg _ _ _)⟩
  exact absurd (le_csSup hbdd h3) (not_le.2 (lt_min hy2 hz2))

/-- **Every bidder with a positive value has a positive expected profit** in every equilibrium of
the first-price auction, whatever the strategies. -/
theorem firstPriceEq_profit_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) : 0 < bidProfit (D j) (β j) x (β i x) := by
  by_contra! hn
  have h0 : ∀ b, 0 ≤ b → b < x → bidWin (D j) (β j) b = 0 := fun b hb hbx => by
    have h1 := (firstPriceEq_le hw hβ h hij ⟨hx.1.le, hx.2⟩ b).trans hn
    rw [bidProfit_of_nonneg _ _ _ hb] at h1
    have h2 := bidWin_nonneg (D j) (β j) b
    nlinarith
  obtain ⟨y, hy, hyy⟩ := exists_mem_Ioo_of_ae (hw j)
    (firstPriceEq_low_values hw hβ h hij hx.1 h0) le_rfl
    (lt_min hx.1 (width_pos hw j)) (min_le_right _ _)
  obtain ⟨h1, h2⟩ := hyy (hy.2.trans_le (min_le_left _ _))
  refine firstPriceEq_no_common_zero hw hβ h hij (half_pos hx.1) ⟨?_, h0 _ (half_pos hx.1).le
    (half_lt_self hx.1)⟩
  exact le_antisymm ((bidWin_mono (hβ i) ((half_le_self hx.1.le).trans h1)).trans_eq h2)
    (bidWin_nonneg _ _ _)

/-- In equilibrium a bidder with a positive value makes a nonnegative bid below his value that wins
with positive probability. -/
theorem firstPriceEq_bounds (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) :
    0 ≤ β i x ∧ β i x < x ∧ 0 < bidWin (D j) (β j) (β i x) := by
  have h1 := firstPriceEq_profit_pos hw hβ h hij hx
  have h0 : 0 ≤ β i x := by
    by_contra! hn
    rw [bidProfit_of_neg _ _ _ hn] at h1
    exact lt_irrefl _ h1
  rw [bidProfit_of_nonneg _ _ _ h0] at h1
  have h2 := bidWin_nonneg (D j) (β j) (β i x)
  have h3 : 0 < bidWin (D j) (β j) (β i x) := h2.lt_of_ne fun h3 => by
    rw [← h3, zero_mul] at h1; exact lt_irrefl _ h1
  exact ⟨h0, by nlinarith, h3⟩

/-- In equilibrium every positive bid wins with positive probability. -/
theorem firstPriceEq_bidWin_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (j : Fin 2) {b : ℝ}
    (hb : 0 < b) : 0 < bidWin (D j) (β j) b := by
  have hm : 0 < min b (w (rival j)) := lt_min hb (width_pos hw _)
  obtain ⟨-, h2, h3⟩ := firstPriceEq_bounds hw hβ h (rival_ne j).symm ⟨hm, min_le_right _ _⟩
  exact h3.trans_le (bidWin_mono (hβ j) (h2.le.trans (min_le_left _ _)))

/-- **`β_i(0) = 0`** (Krishna, p. 46), as far as it is true: a bidder with value `0` does not make a
positive bid. A bid of `0` and staying out give him the same. -/
theorem firstPriceEq_zero (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    β i 0 ≤ 0 := by
  by_contra! hn
  have h1 := firstPriceEq_nonneg hw hβ h (rival_ne i) ⟨le_rfl, (width_pos hw i).le⟩
  rw [bidProfit_of_nonneg _ _ _ hn.le] at h1
  have h2 := firstPriceEq_bidWin_pos hw hβ h (rival i) hn
  nlinarith

/-! ### The strategies are strictly increasing -/

/-- In equilibrium a bidder with a higher value does not bid less. -/
theorem firstPriceEq_monotoneOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    MonotoneOn (β i) (Set.Ioc 0 (w i)) := by
  intro x hx y hy hxy
  by_contra! hn
  have hlt : x < y := lt_of_le_of_ne hxy fun e => by rw [e] at hn; exact lt_irrefl _ hn
  have hj := rival_ne i
  obtain ⟨hx0, hx1, hx2⟩ := firstPriceEq_bounds hw hβ h hj hx
  obtain ⟨hy0, hy1, hy2⟩ := firstPriceEq_bounds hw hβ h hj hy
  have h1 := firstPriceEq_le hw hβ h hj ⟨hx.1.le, hx.2⟩ (β i y)
  have h2 := firstPriceEq_le hw hβ h hj ⟨hy.1.le, hy.2⟩ (β i x)
  rw [bidProfit_of_nonneg _ _ _ hy0, bidProfit_of_nonneg _ _ _ hx0] at h1
  rw [bidProfit_of_nonneg _ _ _ hx0, bidProfit_of_nonneg _ _ _ hy0] at h2
  have h3 := bidWin_mono (hβ (rival i)) hn.le
  have h4 : bidWin (D (rival i)) (β (rival i)) (β i x) ≤
      bidWin (D (rival i)) (β (rival i)) (β i y) := by nlinarith
  rw [le_antisymm h3 h4] at h1
  nlinarith

/-- If a bid of bidder `i` has positive probability, then bidder `j` never makes it. -/
theorem firstPriceEq_atom_disjoint (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {b : ℝ} (hq : 0 < (D i).law.real {t | β i t = b}) {y : ℝ} (hy : y ∈ Set.Ioc 0 (w j)) :
    β j y ≠ b := by
  intro hyb
  obtain ⟨h0, h1, h2⟩ := firstPriceEq_bounds hw hβ h hij.symm hy
  rw [hyb] at h0 h1 h2
  set q := (D i).law.real {t | β i t = b} with hqd
  have h3 : ∀ ε, 0 < ε → (bidWin (D i) (β i) b + 1 / 2 * q) * (y - (b + ε)) ≤
      bidWin (D i) (β i) b * (y - b) := fun ε hε => by
    have h4 := firstPriceEq_le hw hβ h hij.symm ⟨hy.1.le, hy.2⟩ (b + ε)
    rw [bidProfit_of_nonneg _ _ _ (by linarith), hyb, bidProfit_of_nonneg _ _ _ h0] at h4
    have h5 := law_real_le_bidWin (D := D i) (β := β i) (lt_add_of_pos_right b hε)
    rw [law_real_le_eq (hβ i)] at h5
    have h6 : bidWin (D i) (β i) b + 1 / 2 * q ≤ bidWin (D i) (β i) (b + ε) := by
      unfold bidWin at h5 ⊢; linarith
    rcases le_or_gt 0 (y - (b + ε)) with h7 | h7
    · exact (mul_le_mul_of_nonneg_right h6 h7).trans h4
    · have : 0 < bidWin (D i) (β i) b + 1 / 2 * q := by positivity
      nlinarith
  have h4 : (bidWin (D i) (β i) b + 1 / 2 * q) * (y - b) ≤ bidWin (D i) (β i) b * (y - b) := by
    have hW : 0 < bidWin (D i) (β i) b + 1 / 2 * q := by positivity
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := h3 (δ / (bidWin (D i) (β i) b + 1 / 2 * q)) (by positivity)
    have e : (bidWin (D i) (β i) b + 1 / 2 * q) *
        (δ / (bidWin (D i) (β i) b + 1 / 2 * q)) = δ := by field_simp
    linarith [e, mul_sub (bidWin (D i) (β i) b + 1 / 2 * q) (y - b)
      (δ / (bidWin (D i) (β i) b + 1 / 2 * q)), show y - (b + δ / (bidWin (D i) (β i) b +
        1 / 2 * q)) = y - b - δ / (bidWin (D i) (β i) b + 1 / 2 * q) by ring]
  nlinarith

/-- **In equilibrium no bid is made with positive probability**, except that a bidder may stay out
when his value is `0`. -/
theorem firstPriceEq_no_atoms (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) (b : ℝ) :
    (D i).law.real {t | β i t = b} = 0 := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  by_contra hne
  set j := rival i with hj
  have hji : j ≠ i := rival_ne i
  have hq : 0 < (D i).law.real {t | β i t = b} := measureReal_nonneg.lt_of_ne (Ne.symm hne)
  have hS : ∀ᵐ t ∂(D i).law, t ∈ Set.Ioo 0 (w i) := by
    have := (D i).ae_mem_openSupport
    rwa [hw, openSupport_coe] at this
  have hSj : ∀ᵐ t ∂(D j).law, t ∈ Set.Ioo 0 (w j) := by
    have := (D j).ae_mem_openSupport
    rwa [hw, openSupport_coe] at this
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ Set.Ioo 0 (w i), β i x = b := by
    by_contra! hn
    refine hne ?_
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun t (ht : β i t = b) hts => hn t hts ht) (ae_iff.1 hS)
  obtain ⟨h0, h1, h2⟩ := firstPriceEq_bounds hw hβ h hji ⟨hx.1, hx.2.le⟩
  rw [hxb] at h0 h1 h2
  have hdis : ∀ y ∈ Set.Ioo 0 (w j), β j y ≠ b := fun y hy =>
    firstPriceEq_atom_disjoint hw hβ h hji hq ⟨hy.1, hy.2.le⟩
  have hzero : (D j).law.real {t | β j t = b} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun t (ht : β j t = b) hts => hdis t hts ht) (ae_iff.1 hSj)
  have hb0 : 0 < b := by
    refine h0.lt_of_ne fun hb => ?_
    have : ∀ᵐ t ∂(D j).law, 0 ≤ β j t := hSj.mono fun t ht =>
      (firstPriceEq_bounds hw hβ h hji.symm ⟨ht.1, ht.2.le⟩).1
    have h3 : (D j).law.real {t | β j t < b} = 0 := by
      rw [measureReal_eq_zero_iff, ← hb]
      exact measure_mono_null (fun t (ht : β j t < 0) => by simpa using ht) (ae_iff.1 this)
    unfold bidWin at h2
    rw [hzero, h3] at h2
    norm_num at h2
  -- values of bidder `j` who bid just below `b` would rather outbid the atom
  set W := bidWin (D i) (β i) (b / 2) with hWd
  have hW : 0 < W := firstPriceEq_bidWin_pos hw hβ h i (half_pos hb0)
  set q := (D i).law.real {t | β i t = b} with hqd
  have hq1 : q ≤ 1 := measureReal_le_one
  obtain ⟨δ, hδ0, hδb, hδ⟩ : ∃ δ, 0 < δ ∧ δ < b / 4 ∧ δ * (1 + 1 / q) < W * (b / 4) := by
    refine ⟨min (b / 8) (W * (b / 8) / (1 + 1 / q)), ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (by positivity)
    · exact (min_le_left _ _).trans_lt (by linarith)
    · calc min (b / 8) (W * (b / 8) / (1 + 1 / q)) * (1 + 1 / q)
          ≤ W * (b / 8) / (1 + 1 / q) * (1 + 1 / q) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = W * (b / 8) := by field_simp
        _ < W * (b / 4) := by nlinarith [mul_pos hW hb0]
  have hgap : ∀ y ∈ Set.Ioo 0 (w j), ¬ (b - δ < β j y ∧ β j y < b) := by
    rintro y hy ⟨hy1, hy2⟩
    obtain ⟨g0, g1, g2⟩ := firstPriceEq_bounds hw hβ h hji.symm ⟨hy.1, hy.2.le⟩
    have hyI : y ∈ Set.Icc 0 (w j) := ⟨hy.1.le, hy.2.le⟩
    set u := β j y with hu
    have k1 : ∀ ε, 0 < ε → (bidWin (D i) (β i) u + q) * (y - (b + ε)) ≤
        bidWin (D i) (β i) u * (y - u) := fun ε hε => by
      have h4 := firstPriceEq_le hw hβ h hji.symm hyI (b + ε)
      rw [bidProfit_of_nonneg _ _ _ (by linarith), ← hu, bidProfit_of_nonneg _ _ _ g0] at h4
      have h5 := law_real_le_bidWin (D := D i) (β := β i) (lt_add_of_pos_right b hε)
      rw [law_real_le_eq (hβ i)] at h5
      have h6 : bidWin (D i) (β i) u ≤ (D i).law.real {t | β i t < b} :=
        (bidWin_le_law (hβ i) u).trans (measureReal_mono fun t (ht : β i t ≤ u) => ht.trans_lt hy2)
      rcases le_or_gt 0 (y - (b + ε)) with h7 | h7
      · exact (mul_le_mul_of_nonneg_right (by linarith) h7).trans h4
      · have : 0 < bidWin (D i) (β i) u + q := by positivity
        nlinarith
    have hU1 : bidWin (D i) (β i) u ≤ 1 := bidWin_le_one (hβ i) u
    have k2 : q * (y - b) ≤ b - u := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := k1 (ε / 2) (by positivity)
      nlinarith
    have k3 : y - u ≤ δ * (1 + 1 / q) := by
      have k4 : y - b ≤ (b - u) / q := by rw [le_div_iff₀ hq]; linarith
      have k5 : (b - u) / q ≤ δ / q := div_le_div_of_nonneg_right (by linarith) hq.le
      have : δ * (1 + 1 / q) = δ + δ / q := by ring
      linarith
    have k6 := firstPriceEq_le hw hβ h hji.symm hyI (b / 2)
    rw [bidProfit_of_nonneg _ _ _ (by positivity), ← hu, bidProfit_of_nonneg _ _ _ g0] at k6
    have k7 : W * (b / 4) ≤ W * (y - b / 2) := by nlinarith
    have k8 : bidWin (D i) (β i) u * (y - u) ≤ y - u := by nlinarith
    linarith
  -- hence bidder `i` can lower the bid `b`
  have hc0 : 0 ≤ b - δ / 2 := by linarith
  have h3 := firstPriceEq_le hw hβ h hji ⟨hx.1.le, hx.2.le⟩ (b - δ / 2)
  rw [bidProfit_of_nonneg _ _ _ hc0, hxb, bidProfit_of_nonneg _ _ _ h0] at h3
  have h4 : bidWin (D j) (β j) b ≤ bidWin (D j) (β j) (b - δ / 2) := by
    have h5 : bidWin (D j) (β j) b = (D j).law.real {t | β j t < b} := by
      unfold bidWin; rw [hzero]; ring
    rw [h5]
    refine le_trans (le_of_eq ?_) (law_real_le_bidWin (show b - 3 / 4 * δ < b - δ / 2 by linarith))
    refine measureReal_congr ?_
    filter_upwards [hSj] with y hy
    refine propext ⟨fun (h6 : β j y < b) => ?_, fun (h6 : β j y ≤ b - 3 / 4 * δ) =>
      show β j y < b by linarith⟩
    by_contra! hn
    exact hgap y hy ⟨by linarith, h6⟩
  nlinarith

/-- **In every equilibrium the bidding strategies are strictly increasing**: the book assumes this
(p. 46), and it follows from optimality alone. -/
theorem firstPriceEq_strictMonoOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    StrictMonoOn (β i) (Set.Ioc 0 (w i)) := by
  have hlaw := (D i).isProbabilityMeasure_law
  intro x hx y hy hxy
  refine lt_of_le_of_ne (firstPriceEq_monotoneOn hw hβ h i hx hy hxy.le) fun he => ?_
  have h1 := firstPriceEq_no_atoms hw hβ h i (β i x)
  rw [measureReal_eq_zero_iff] at h1
  obtain ⟨t, ht, htt⟩ := exists_mem_Ioo_of_ae (hw i) (measure_eq_zero_iff_ae_notMem.1 h1)
    hx.1.le hxy hy.2
  have ht' : t ∈ Set.Ioc 0 (w i) := ⟨hx.1.trans ht.1, ht.2.le.trans hy.2⟩
  exact htt (le_antisymm ((firstPriceEq_monotoneOn hw hβ h i ht' hy ht.2.le).trans_eq he.symm)
    (firstPriceEq_monotoneOn hw hβ h i hx ht' ht.1.le))

end Krishna.Extensions
