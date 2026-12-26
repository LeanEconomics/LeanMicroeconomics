/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricAggression

/-!
# Efficiency with asymmetric bidders

Krishna, *Auction Theory*, §4.3.3 (p. 53), Proposition 4.5.

* `proposition_4_5_second`: truthful bidding in a second-price auction allocates the object
  efficiently, for any number of bidders and any laws of the values.
* `proposition_4_5_first`: if the value distributions of the two bidders differ, then in every
  equilibrium of the first-price auction the bidder with the lower value wins outright with positive
  probability.
* `proposition_4_5_iff`: an equilibrium of the first-price auction is efficient iff the two
  distributions are the same; in that case the strategies are the same (`firstPriceEq_symmetric`).

The book infers `β_1 ≠ β_2` from the fact that the distributions differ. The missing argument is
`firstPriceEq_F_eq`: by (4.17), equal strategies make the distributions of the bids satisfy the same
differential equation with the same value at `b̄`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- **Proposition 4.5** (Krishna, p. 53), first part: with asymmetrically distributed private values
the second-price auction, in which it is optimal to bid one's value (`claim_4_3_a`), allocates the
object efficiently. Any number of bidders and any nonnegative values are allowed. -/
theorem proposition_4_5_second {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x) :
    (secondPrice ι 0).IsEfficient μ fun _ x => x := by
  have h1 : ∀ᵐ x ∂(Measure.pi μ), ∀ i, 0 ≤ x i := ae_all_iff.2 fun i => ae_pi_of_ae (h0 i)
  filter_upwards [h1] with x hx
  exact ⟨⟨Classical.arbitrary ι, hx _⟩, fun i hi =>
    (mem_winners.1 (winProb_pos_iff.1 hi)).2⟩

variable {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

/-- If the two distributions are the same, so are the supports. -/
theorem width_eq_of_F_eq (hw : ∀ i, (D i).ω = (w i : EReal)) (hF : (D 0).F = (D 1).F) :
    w 0 = w 1 := by
  have key : ∀ i j, (D i).F = (D j).F → w j ≤ w i := fun i j hij => by
    by_contra! hn
    have h1 := (D j).F_lt_one (x := w i) (by rw [hw]; exact_mod_cast hn)
    rw [← hij, (D i).F_eq_one (by rw [hw])] at h1
    exact lt_irrefl _ h1
  exact le_antisymm (key 1 0 hF.symm) (key 0 1 hF)

/-- **Equal strategies force equal distributions**: if in an equilibrium of the first-price auction
both bidders use the same strategy at all values in both supports, then the values have the same
distribution. -/
theorem firstPriceEq_F_eq (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (he : ∀ x, 0 < x → x < w 0 → x < w 1 → β 0 x = β 1 x) : (D 0).F = (D 1).F := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop := equation_4_16 hw hβ h 0 1
  -- the supports are the same
  have hle : ∀ i j, j ≠ i → (∀ x, 0 < x → x < w i → x < w j → β i x = β j x) → w j ≤ w i := by
    intro i j hij he'
    by_contra! hn
    have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
    have hwj : w i ∈ Set.Ioc 0 (w j) := ⟨width_pos hw i, hn.le⟩
    have hs : Set.Ioo 0 (w i) ∈ 𝓝[<] (w i) := Ioo_mem_nhdsLT hwi.1
    have h1 : Tendsto (β i) (𝓝[<] (w i)) (𝓝 (β i (w i))) :=
      (firstPriceEq_continuousOn hw hβ h i _ hwi).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset hs Set.Ioo_subset_Ioc_self))
    have h2 : Tendsto (β j) (𝓝[<] (w i)) (𝓝 (β j (w i))) :=
      (firstPriceEq_continuousOn hw hβ h j _ hwj).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset hs fun t ht => ⟨ht.1, ht.2.le.trans hn.le⟩))
    have h3 : β i (w i) = β j (w i) := tendsto_nhds_unique (h1.congr' (by
      filter_upwards [hs] with t ht using he' t ht.1 ht.2 (ht.2.trans hn))) h2
    have h4 := firstPriceEq_strictMonoOn hw hβ h j hwj ⟨width_pos hw j, le_rfl⟩ hn
    rw [← h3, equation_4_16 hw hβ h i j] at h4
    exact lt_irrefl _ h4
  have hww : w 0 = w 1 := le_antisymm (hle 1 0 h01 fun x h1 h2 h3 => (he x h1 h3 h2).symm)
    (hle 0 1 h01.symm he)
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  set B := β 0 (w 0) with hB
  have hφeq : ∀ b ∈ Set.Ioo 0 B, φ 0 b = φ 1 b := fun b hb => by
    obtain ⟨m, e⟩ := firstPriceEq_inverse_mem hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩
    have hlt : φ 0 b < w 0 := lt_of_le_of_ne m.2 fun e' => by
      rw [e'] at e; exact hb.2.ne' e
    have h1 := he _ m.1 hlt (hww ▸ hlt)
    rw [e] at h1
    conv_rhs => rw [h1]
    exact (hφ 1 _ (hww ▸ m)).symm
  obtain ⟨k1, k2, k3⟩ := aggression_log_ratio hw hβ h hφ h01.symm
  have hBpos : 0 < B := firstPriceEq_bid_pos hw hβ h 0 ⟨width_pos hw 0, le_rfl⟩
  have hzero : ∀ b ∈ Set.Ioc 0 B, (D 0).F (φ 0 b) = (D 1).F (φ 1 b) := fun b hb => by
    have hsub : Set.Icc b B ⊆ Set.Ioc 0 B := fun t ht => ⟨hb.1.trans_le ht.1, ht.2⟩
    have h3 : ∀ t ∈ Set.Ioo b B, HasDerivAt
        (fun b => Real.log ((D 0).F (φ 0 b)) - Real.log ((D 1).F (φ 1 b))) 0 t := fun t ht => by
      have ht' : t ∈ Set.Ioo 0 B := ⟨hb.1.trans ht.1, ht.2⟩
      refine (k3 t ht').congr_deriv ?_
      rw [hφeq t ht', sub_self]
    have h5 : MonotoneOn (fun b => Real.log ((D 0).F (φ 0 b)) - Real.log ((D 1).F (φ 1 b)))
        (Set.Icc b B) := monotoneOn_of_deriv_nonneg (convex_Icc b B) (k1.mono hsub)
      (by rw [interior_Icc]
          exact fun t ht => (h3 t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht => (h3 t ht).deriv.ge)
    have h6 : AntitoneOn (fun b => Real.log ((D 0).F (φ 0 b)) - Real.log ((D 1).F (φ 1 b)))
        (Set.Icc b B) := antitoneOn_of_deriv_nonpos (convex_Icc b B) (k1.mono hsub)
      (by rw [interior_Icc]
          exact fun t ht => (h3 t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht => (h3 t ht).deriv.le)
    have h7 := le_antisymm (h5 ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
      (h6 ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
    simp only [← hB] at k2
    simp only [k2] at h7
    exact Real.log_injOn_pos (aggression_F_pos hw hβ h hφ 0 hb)
      (aggression_F_pos hw hβ h hφ 1 (by rw [← htop]; exact hb)) (sub_eq_zero.1 h7)
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [(D 0).F_eq_zero hx, (D 1).F_eq_zero hx]
  rcases le_or_gt (w 0) x with hx2 | hx2
  · rw [(D 0).F_eq_one (by rw [hw]; exact_mod_cast hx2),
      (D 1).F_eq_one (by rw [hw, ← hww]; exact_mod_cast hx2)]
  · have m0 : x ∈ Set.Ioc 0 (w 0) := ⟨hx, hx2.le⟩
    have m1 : x ∈ Set.Ioc 0 (w 1) := hww ▸ m0
    have h1 := hzero (β 0 x) ⟨firstPriceEq_bid_pos hw hβ h 0 m0,
      firstPriceEq_monotoneOn hw hβ h 0 m0 ⟨width_pos hw 0, le_rfl⟩ hx2.le⟩
    rw [hφ 0 x m0, he x hx hx2 (hww ▸ hx2), hφ 1 x m1] at h1
    exact h1

/-- If the values have the same distribution, then every equilibrium of the first-price auction with
two bidders is symmetric. -/
theorem firstPriceEq_symmetric (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (hF : (D 0).F = (D 1).F) :
    ∀ x ∈ Set.Ioc 0 (w 0), β 0 x = β 1 x := by
  have hww := width_eq_of_F_eq hw hF
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  have hFF : ∀ i j, (D i).F = (D j).F := fun i j => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact hF | exact hF.symm
  have hW : ∀ i j, w i = w j := fun i j => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact hww | exact hww.symm
  have key : ∀ i j, j ≠ i → ∀ c ∈ Set.Ioc 0 (β i (w i)), φ j c ≤ φ i c := by
    intro i j hij c hc
    by_contra! hn
    have htop := equation_4_16 hw hβ h i j
    set B := β i (w i) with hB
    set g : ℝ → ℝ := fun t => φ j t - φ i t with hg
    have hgB : g B = 0 := by
      simp only [hg]
      rw [firstPriceEq_inverse_top hw hφ i, htop, firstPriceEq_inverse_top hw hφ j, hW i j,
        sub_self]
    have hgc : ContinuousOn g (Set.Icc c B) := by
      have k1 := firstPriceEq_inverse_continuousOn hw hβ h hφ j
      rw [← htop] at k1
      exact (k1.sub (firstPriceEq_inverse_continuousOn hw hβ h hφ i)).mono
        fun t ht => ⟨hc.1.trans_le ht.1, ht.2⟩
    set S : Set ℝ := {t | t ∈ Set.Icc c B ∧ g t ≤ 0} with hS
    have hBS : B ∈ S := ⟨⟨hc.2, le_rfl⟩, hgB.le⟩
    have hbdd : BddBelow S := ⟨c, fun t ht => ht.1.1⟩
    have hclosed : IsClosed S :=
      hgc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
    have hd := hclosed.csInf_mem ⟨B, hBS⟩ hbdd
    set d := sInf S
    have hcd : c < d := lt_of_le_of_ne hd.1.1 fun e => by
      have : g c ≤ 0 := by rw [e]; exact hd.2
      exact absurd (sub_nonpos.1 this) (not_le.2 hn)
    have hbefore : ∀ t ∈ Set.Ioo c d, φ i t < φ j t := fun t ht => by
      by_contra! hle
      exact absurd (csInf_le hbdd (show t ∈ S from
        ⟨⟨ht.1.le, ht.2.le.trans hd.1.2⟩, sub_nonpos.2 hle⟩)) (not_le.2 ht.2)
    have h1 := aggression_strictAntiOn hw hβ h hφ hij hc.1 hd.1.2 hbefore ⟨le_rfl, hcd.le⟩
      ⟨hcd.le, le_rfl⟩ hcd
    have hdI : d ∈ Set.Ioc 0 B := ⟨hc.1.trans hcd, hd.1.2⟩
    have h2 := (D i).F_mono (sub_nonpos.1 hd.2)
    have Fi := aggression_F_pos hw hβ h hφ i hdI
    have Fj := aggression_F_pos hw hβ h hφ j (b := d) (by rw [← htop]; exact hdI)
    have Fic := aggression_F_pos hw hβ h hφ i hc
    have Fjc := aggression_F_pos hw hβ h hφ j (b := c) (by rw [← htop]; exact hc)
    have h3 : Real.log ((D j).F (φ j d)) ≤ Real.log ((D i).F (φ i d)) :=
      Real.log_le_log Fj (by rw [hFF j i]; exact h2)
    have h4 : Real.log ((D i).F (φ i c)) ≤ Real.log ((D j).F (φ j c)) :=
      Real.log_le_log Fic (by rw [hFF i j]; exact (D j).F_mono hn.le)
    simp only at h1
    linarith
  intro x hx
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hb : β 0 x ∈ Set.Ioc 0 (β 0 (w 0)) := ⟨firstPriceEq_bid_pos hw hβ h 0 hx,
    firstPriceEq_monotoneOn hw hβ h 0 hx ⟨width_pos hw 0, le_rfl⟩ hx.2⟩
  have hb1 : β 0 x ∈ Set.Ioc 0 (β 1 (w 1)) := by rw [equation_4_16 hw hβ h 1 0]; exact hb
  have h1 := le_antisymm (key 1 0 h01 _ hb1) (key 0 1 h01.symm _ hb)
  have h2 := (firstPriceEq_inverse_mem hw hβ h hφ 1 hb1).2
  rw [← h1, hφ 0 x hx] at h2
  exact h2.symm

/-- An interval of values has positive probability. -/
theorem law_Ioo_pos (hw : ∀ i, (D i).ω = (w i : EReal)) (i : Fin 2) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ w i) : 0 < (D i).law (Set.Ioo a b) := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hxn⟩ := exists_mem_Ioo_of_ae (hw i) (measure_eq_zero_iff_ae_notMem.1 h0) ha hab hb
  exact hxn hx

/-- **Proposition 4.5** (Krishna, p. 53), second part: if the values of the two bidders have
different distributions, then in every equilibrium of the first-price auction there is a positive
probability that a bidder wins for sure although his value is strictly lower than that of his
rival. -/
theorem proposition_4_5_first (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (hF : (D 0).F ≠ (D 1).F) :
    0 < (@Measure.pi (Fin 2) (fun _ => ℝ) _ _ fun i => (D i).law)
      {x | ∃ i, x i < x (rival i) ∧ winProb 0 (fun j => β j (x j)) i = 1} := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  obtain ⟨x, hx0, hxw, hne⟩ : ∃ x, 0 < x ∧ (∀ i, x < w i) ∧ β 0 x ≠ β 1 x := by
    by_contra! hn
    exact hF (firstPriceEq_F_eq hw hβ h fun x h0 h1 h2 => hn x h0 fun i => by
      fin_cases i <;> assumption)
  -- bidder `i` bids more at `x` than his rival
  obtain ⟨i, hi⟩ : ∃ i, β (rival i) x < β i x := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨1, h1⟩
    · exact ⟨0, h1⟩
  set j := rival i with hj
  have hcont : ∀ k, ContinuousAt (β k) x := fun k =>
    (firstPriceEq_continuousOn hw hβ h k).continuousAt (Ioc_mem_nhds hx0 (hxw k))
  obtain ⟨m, hm1, hm2⟩ := exists_between hi
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (((hcont j).eventually (gt_mem_nhds hm1)).and ((hcont i).eventually (lt_mem_nhds hm2)))
  set δ := min (ε / 2) (min (x / 2) ((w j - x) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity)
    (by linarith [hxw j]))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδx : δ ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδw : δ ≤ (w j - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpos : 0 < (Measure.pi fun k => (D k).law)
      (Set.univ.pi fun k => if k = i then Set.Ioo (x - δ) x else Set.Ioo x (x + δ)) := by
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => pos_iff_ne_zero.1 ?_)
    rcases eq_or_eq_rival i k with rfl | hk
    · simp only [↓reduceIte]
      exact law_Ioo_pos hw _ (by linarith) (by linarith) (hxw _).le
    · have hki : k ≠ i := by rw [hk]; exact rival_ne i
      simp only [hki, ↓reduceIte]
      refine law_Ioo_pos hw _ hx0.le (by linarith) ?_
      rw [hk, ← hj]; linarith
  refine hpos.trans_le (measure_mono fun y hy => ?_)
  rw [Set.mem_univ_pi] at hy
  have hyi := hy i
  have hyj := hy j
  simp only [↓reduceIte] at hyi
  simp only [hj, rival_ne i, ↓reduceIte] at hyj
  have h1 := (hball (y := y (rival i)) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyj.1, hyj.2])).1
  have h2 := (hball (y := y i) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyi.1, hyi.2])).2
  refine ⟨i, hyi.2.trans hyj.1, ?_⟩
  rw [winProb_eq_pairWin]
  refine pairWin_of_gt ?_ (h1.trans h2)
  exact (firstPriceEq_bounds hw hβ h (rival_ne i) ⟨by linarith [hyi.1],
    hyi.2.le.trans (hxw i).le⟩).1

/-- **Proposition 4.5** (Krishna, p. 53) as an equivalence: an equilibrium of the first-price
auction with two bidders allocates the object efficiently iff the two value distributions are the
same. -/
theorem proposition_4_5_iff (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) :
    (firstPrice (Fin 2) 0).IsEfficient (fun i => (D i).law) β ↔ (D 0).F = (D 1).F := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  constructor
  · intro heff
    by_contra hF
    refine (proposition_4_5_first hw hβ h hF).ne' ?_
    refine measure_mono_null ?_ (ae_iff.1 heff)
    rintro x ⟨i, hi, hwin⟩ hx
    exact absurd (hx.2 i (by
      change 0 < winProb 0 (fun j => β j (x j)) i
      rw [hwin]; exact one_pos) (rival i)) (not_le.2 hi)
  · intro hF
    have hww := width_eq_of_F_eq hw hF
    have hsym := firstPriceEq_symmetric hw hβ h hF
    have hall : ∀ᵐ x ∂(Measure.pi fun i => (D i).law), ∀ i, x i ∈ Set.Ioo 0 (w i) :=
      ae_all_iff.2 fun i => ae_pi_of_ae (μ := fun i => (D i).law) (ae_mem_Ioo hw i)
    filter_upwards [hall] with x hx
    have hx0 : ∀ i, x i ∈ Set.Ioc 0 (w 0) := fun i => by
      refine ⟨(hx i).1, ?_⟩
      have := (hx i).2.le
      fin_cases i
      · exact this
      · rw [hww]; exact this
    have hall0 : ∀ i, β i (x i) = β 0 (x i) := fun i => by
      fin_cases i
      · rfl
      · exact (hsym _ (hx0 1)).symm
    refine ⟨⟨0, (firstPriceEq_bid_pos hw hβ h 0 (hx0 0)).le⟩, fun i hi j => ?_⟩
    have h1 := (mem_winners.1 (winProb_pos_iff.1 hi)).2 j
    simp only [hall0] at h1
    exact ((firstPriceEq_strictMonoOn hw hβ h 0).le_iff_le (hx0 j) (hx0 i)).1 h1

end Krishna.Extensions
