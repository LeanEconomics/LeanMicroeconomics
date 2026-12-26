/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricInverseBids
import KrishnaFoundations.StochasticOrders

/-!
# Weakness leads to aggression

Krishna, *Auction Theory*, §4.3.1 (pp. 47-49). Bidder `0` of the formalisation is the book's bidder
1, the strong one, and bidder `1` is the book's bidder 2, the weak one. The assumption (4.19) is
`ω_2 ≤ ω_1` and `f_1/F_1 > f_2/F_2` on `(0, ω_2)`.

* `proposition_4_4`: in every equilibrium of the first-price auction the weak bidder bids more than
  the strong one at every value in `(0, ω_2)`.
* `claim_4_3_b`, `claim_4_3_b_dominance`: nevertheless the bids of the strong bidder dominate those
  of the weak one in terms of the reverse hazard rate, and hence stochastically.
* `equation_4_19_dominance`, `equation_4_19_power`: (4.19) implies stochastic dominance, and it
  holds for `F_1 = F_2^θ` with `θ > 1`.
* `claim_4_3_c`, `claim_4_3_c_strict`: a bidder who faces a distribution of competing bids that is
  higher in terms of the reverse hazard rate, or has a higher value, bids at least as much.

The equilibrium is any pair of measurable strategies that are optimal at all values; monotonicity,
continuity and differentiability are not assumed. The book's argument that two strategies which
cross at most once must be ordered near the highest value is made precise by comparing
`log H_1 - log H_2` on the whole interval between a supposed violation and `b̄`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Condition (4.19) -/

/-- **(4.19)** (Krishna, p. 47): `F_1` dominates `F_2` strictly in terms of the reverse hazard rate.
The supports are `[0, w₁]` and `[0, w₂]` with `w₂ ≤ w₁`. -/
def StrictlyReverseHazardDominates (E₁ E₂ : ValueDist) (w₁ w₂ : ℝ) : Prop :=
  w₂ ≤ w₁ ∧ ∀ x ∈ Set.Ioo 0 w₂, E₂.f x / E₂.F x < E₁.f x / E₁.F x

/-- With a common support, (4.19) is a strict form of the order of Appendix B. -/
theorem StrictlyReverseHazardDominates.reverseHazardRateDominates {E₁ E₂ : ValueDist} {w₁ : ℝ}
    (h1 : E₁.ω = (w₁ : EReal)) (h : StrictlyReverseHazardDominates E₁ E₂ w₁ w₁) :
    E₁.ReverseHazardRateDominates E₂ := fun x hx =>
  (h.2 x (by rwa [h1, openSupport_coe] at hx)).le

/-- **p. 47** (Krishna; Appendix B): (4.19) implies that `F_1` stochastically dominates `F_2`, and
in fact strictly at all `x ∈ (0, ω_2)`. The supports can be different. -/
theorem equation_4_19_dominance {E₁ E₂ : ValueDist} {w₁ w₂ : ℝ} (h1 : E₁.ω = (w₁ : EReal))
    (h2 : E₂.ω = (w₂ : EReal)) (h : StrictlyReverseHazardDominates E₁ E₂ w₁ w₂) :
    (∀ x ∈ Set.Ioo 0 w₂, E₁.F x < E₂.F x) ∧ E₁.FirstOrderDominates E₂ := by
  have hlt : ∀ x ∈ Set.Ioo 0 w₂, E₁.F x < E₂.F x := by
    intro x hx
    have hpos : ∀ t ∈ Set.Icc x w₂, 0 < t := fun t ht => hx.1.trans_le ht.1
    have hmono : StrictMonoOn (fun t => Real.log (E₁.F t) - Real.log (E₂.F t)) (Set.Icc x w₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun t ht => ?_
      · exact ((E₁.F_continuous.continuousOn).log fun t ht => (E₁.F_pos (hpos t ht)).ne').sub
          ((E₂.F_continuous.continuousOn).log fun t ht => (E₂.F_pos (hpos t ht)).ne')
      · rw [interior_Icc] at ht
        have ht0 : 0 < t := hx.1.trans ht.1
        have k1 := E₁.hasDerivAt_log_F (x := t) (by
          rw [h1, openSupport_coe]; exact ⟨ht0, ht.2.trans_le h.1⟩)
        have k2 := E₂.hasDerivAt_log_F (x := t) (by
          rw [h2, openSupport_coe]; exact ⟨ht0, ht.2⟩)
        rw [HasDerivAt.deriv (f := fun t => Real.log (E₁.F t) - Real.log (E₂.F t)) (k1.sub k2),
          sub_pos]
        exact h.2 t ⟨ht0, ht.2⟩
    have h3 := hmono ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2
    have h4 : E₂.F w₂ = 1 := E₂.F_eq_one (by rw [h2])
    have h5 : Real.log (E₁.F w₂) ≤ 0 :=
      Real.log_nonpos (E₁.F_nonneg _) (E₁.F_le_one _)
    simp only [h4, Real.log_one, sub_zero] at h3
    exact (Real.log_lt_log_iff (E₁.F_pos hx.1) (E₂.F_pos hx.1)).1 (by linarith)
  refine ⟨hlt, fun x => ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [E₁.F_eq_zero hx, E₂.F_eq_zero hx]
  · rcases lt_or_ge x w₂ with hx2 | hx2
    · exact (hlt x ⟨hx, hx2⟩).le
    · rw [E₂.F_eq_one (by rw [h2]; exact_mod_cast hx2)]
      exact E₁.F_le_one x

/-- **p. 47** (Krishna): distributions with `F_1 = F_2^θ`, `θ > 1`, satisfy (4.19). -/
theorem equation_4_19_power {E₁ E₂ : ValueDist} {w₁ θ : ℝ} (h1 : E₁.ω = (w₁ : EReal))
    (h2 : E₂.ω = (w₁ : EReal)) (hθ : 1 < θ) (h : ∀ x ∈ Set.Ioo 0 w₁, E₁.F x = E₂.F x ^ θ) :
    StrictlyReverseHazardDominates E₁ E₂ w₁ w₁ := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  have hx1 : x ∈ openSupport E₁.ω := by rw [h1, openSupport_coe]; exact hx
  have hx2 : x ∈ openSupport E₂.ω := by rw [h2, openSupport_coe]; exact hx
  have k1 := E₁.hasDerivAt_log_F hx1
  have k2 := (E₂.hasDerivAt_log_F hx2).const_mul θ
  have k3 : (fun t => Real.log (E₁.F t)) =ᶠ[𝓝 x] fun t => θ * Real.log (E₂.F t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [h t ht, Real.log_rpow (E₂.F_pos ht.1)]
  have k4 : E₁.reverseHazardRate x = θ * E₂.reverseHazardRate x :=
    k1.unique (k2.congr_of_eventuallyEq k3)
  have k5 := E₂.reverseHazardRate_pos hx2
  change E₂.reverseHazardRate x < E₁.reverseHazardRate x
  rw [k4]
  nlinarith

/-! ### Comparing the two bidders -/

variable {D : Fin 2 → ValueDist} {β φ : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

theorem aggression_F_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : 0 < (D i).F (φ i b) :=
  (D i).F_pos (firstPriceEq_inverse_mem hw hβ h hφ i hb).1.1

/-- The logarithm of the ratio of the two distributions of bids. -/
theorem aggression_log_ratio (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) :
    ContinuousOn (fun b => Real.log ((D i).F (φ i b)) - Real.log ((D j).F (φ j b)))
        (Set.Ioc 0 (β i (w i))) ∧
      Real.log ((D i).F (φ i (β i (w i)))) - Real.log ((D j).F (φ j (β i (w i)))) = 0 ∧
      ∀ b ∈ Set.Ioo 0 (β i (w i)),
        HasDerivAt (fun b => Real.log ((D i).F (φ i b)) - Real.log ((D j).F (φ j b)))
          (1 / (φ j b - b) - 1 / (φ i b - b)) b := by
  have htop := equation_4_16 hw hβ h i j
  have hc : ∀ k, β k (w k) = β i (w i) → ContinuousOn (fun b => Real.log ((D k).F (φ k b)))
      (Set.Ioc 0 (β i (w i))) := fun k hk => by
    rw [← hk]
    exact ((D k).F_continuous.comp_continuousOn
      (firstPriceEq_inverse_continuousOn hw hβ h hφ k)).log
      fun b hb => (aggression_F_pos hw hβ h hφ k hb).ne'
  have hd : ∀ k l, l ≠ k → β k (w k) = β i (w i) → ∀ b ∈ Set.Ioo 0 (β i (w i)),
      HasDerivAt (fun b => Real.log ((D k).F (φ k b))) (1 / (φ l b - b)) b := by
    intro k l hkl hk b hb
    have hl := equation_4_16 hw hβ h l k
    have hbl : b ∈ Set.Ioo 0 (β l (w l)) := by rw [hl, hk]; exact hb
    obtain ⟨hj, k1, k2⟩ := equation_4_17 hw hβ h hφ hkl.symm hbl
    have k3 := aggression_F_pos hw hβ h hφ k (b := b) ⟨hb.1, hk ▸ hb.2.le⟩
    have k4 := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ l ⟨hbl.1, hbl.2.le⟩)
    refine (k1.log k3.ne').congr_deriv ?_
    rw [← k2]
    have k5 : hj ≠ 0 := fun h0 => by rw [h0, zero_mul] at k2; exact k3.ne k2
    field_simp
  refine ⟨(hc i rfl).sub (hc j htop.symm), ?_, fun b hb =>
    (hd i j hij rfl b hb).sub (hd j i hij.symm htop.symm b hb)⟩
  rw [firstPriceEq_inverse_top hw hφ i, htop, firstPriceEq_inverse_top hw hφ j,
    (D i).F_eq_one (by rw [hw]), (D j).F_eq_one (by rw [hw]), sub_self]

/-- If `φ_i < φ_j` on an interval `(c, d)` with `d ≤ b̄`, then `log H_i - log H_j` is strictly
decreasing there: the bidder who needs the lower value to bid `b` faces the bids that grow
faster. -/
theorem aggression_strictAntiOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {c d : ℝ}
    (hc : 0 < c) (hd : d ≤ β i (w i)) (hlt : ∀ b ∈ Set.Ioo c d, φ i b < φ j b) :
    StrictAntiOn (fun b => Real.log ((D i).F (φ i b)) - Real.log ((D j).F (φ j b)))
      (Set.Icc c d) := by
  obtain ⟨h1, -, h3⟩ := aggression_log_ratio hw hβ h hφ hij
  have hsub : Set.Icc c d ⊆ Set.Ioc 0 (β i (w i)) := fun b hb =>
    ⟨hc.trans_le hb.1, hb.2.trans hd⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc c d) (h1.mono hsub) fun b hb => ?_
  rw [interior_Icc] at hb
  have hb' : b ∈ Set.Ioo 0 (β i (w i)) := ⟨hc.trans hb.1, hb.2.trans_le hd⟩
  rw [(h3 b hb').deriv, sub_neg]
  exact one_div_lt_one_div_of_lt
    (sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ i ⟨hb'.1, hb'.2.le⟩))
    (sub_lt_sub_right (hlt b hb) b)

/-- A continuous function on `[c, d)` that is nonnegative at `c` and increasing wherever it vanishes
is positive on `(c, d)`. -/
theorem pos_of_deriv_pos_at_zeros {g : ℝ → ℝ} {c d : ℝ} (hc : ContinuousOn g (Set.Ico c d))
    (hd : ∀ b ∈ Set.Ico c d, g b = 0 → ∃ g', 0 < g' ∧ HasDerivAt g g' b) (h0 : 0 ≤ g c) :
    ∀ t ∈ Set.Ioo c d, 0 < g t := by
  -- after a zero the function is positive, before a zero it is negative
  have hloc : ∀ b ∈ Set.Ico c d, g b = 0 →
      (∀ᶠ t in 𝓝[>] b, 0 < g t) ∧ ∀ᶠ t in 𝓝[<] b, g t < 0 := by
    intro b hb hgb
    obtain ⟨g', hg', hder⟩ := hd b hb hgb
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hg')
    constructor
    · filter_upwards [h1.filter_mono (nhdsWithin_mono b fun t (ht : b < t) => ht.ne'),
        self_mem_nhdsWithin] with t ht (hbt : b < t)
      rw [slope_def_field, hgb, sub_zero] at ht
      exact (div_pos_iff_of_pos_right (sub_pos.2 hbt)).1 ht
    · filter_upwards [h1.filter_mono (nhdsWithin_mono b fun t (ht : t < b) => ht.ne),
        self_mem_nhdsWithin] with t ht (hbt : t < b)
      rw [slope_def_field, hgb, sub_zero] at ht
      by_contra! hn
      exact absurd ht (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hn (sub_neg.2 hbt).le))
  -- it is never negative
  have hnn : ∀ t ∈ Set.Ioo c d, 0 ≤ g t := by
    intro t ht
    by_contra! hneg
    set S : Set ℝ := {u | u ∈ Set.Icc c t ∧ 0 ≤ g u} with hS
    have hcS : c ∈ S := ⟨⟨le_rfl, ht.1.le⟩, h0⟩
    have hsub : Set.Icc c t ⊆ Set.Ico c d := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
    have hclosed : IsClosed S := by
      exact (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := (0 : ℝ)))
    have hbdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
    have hs := hclosed.csSup_mem ⟨c, hcS⟩ hbdd
    set s := sSup S
    have hst : s < t := lt_of_le_of_ne hs.1.2 fun e => by
      rw [e] at hs; exact absurd hs.2 (not_le.2 hneg)
    have hafter : ∀ u ∈ Set.Ioc s t, g u < 0 := fun u hu => by
      by_contra! hn
      exact absurd (le_csSup hbdd (show u ∈ S from ⟨⟨hs.1.1.trans hu.1.le, hu.2⟩, hn⟩))
        (not_le.2 hu.1)
    have hsI : s ∈ Set.Ico c d := hsub hs.1
    have hgs : g s = 0 := by
      refine le_antisymm ?_ hs.2
      have hcs : Tendsto g (𝓝[Set.Ioc s t] s) (𝓝 (g s)) :=
        (hc s hsI).mono_left (nhdsWithin_mono s fun u hu =>
          ⟨hs.1.1.trans hu.1.le, hu.2.trans_lt ht.2⟩)
      rw [nhdsWithin_Ioc_eq_nhdsGT hst] at hcs
      exact le_of_tendsto hcs (by
        filter_upwards [Ioc_mem_nhdsGT hst] with u hu using (hafter u hu).le)
    obtain ⟨u, hu1, hu2⟩ := ((hloc s hsI hgs).1.and (Ioc_mem_nhdsGT hst)).exists
    exact absurd hu1 (not_lt.2 (hafter u hu2).le)
  intro t ht
  refine (hnn t ht).lt_of_ne fun h1 => ?_
  obtain ⟨u, hu1, hu2⟩ := ((hloc t ⟨ht.1.le, ht.2⟩ h1.symm).2.and (Ioo_mem_nhdsLT ht.1)).exists
  exact absurd hu1 (not_lt.2 (hnn u ⟨hu2.1, hu2.2.trans ht.2⟩))

/-- The core of Proposition 4.4 in terms of the inverse strategies: `φ_1(b) > φ_2(b)` for
`0 < b < b̄`. -/
theorem proposition_4_4_inverse (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) : φ 1 b < φ 0 b := by
  by_contra! hn
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  set B := β 0 (w 0) with hB
  have hcont : ∀ k, ContinuousOn (φ k) (Set.Ioc 0 B) := fun k => by
    have := firstPriceEq_inverse_continuousOn hw hβ h hφ k
    rwa [equation_4_16 hw hβ h k 0] at this
  have hsub : Set.Ico b B ⊆ Set.Ioc 0 B := fun t ht => ⟨hb.1.trans_le ht.1, ht.2.le⟩
  -- from the violation on, `φ_1 < φ_2`
  have hpos : ∀ t ∈ Set.Ioo b B, 0 < φ 1 t - φ 0 t := by
    refine pos_of_deriv_pos_at_zeros (((hcont 1).sub (hcont 0)).mono hsub) (fun t ht h0 => ?_)
      (sub_nonneg.2 hn)
    have ht0 : t ∈ Set.Ioo 0 B := ⟨hb.1.trans_le ht.1, ht.2⟩
    have ht1 : t ∈ Set.Ioo 0 (β 1 (w 1)) := by rw [htop]; exact ht0
    have k1 := equation_4_18 hw hβ h hφ h01.symm ht0
    have k0 := equation_4_18 hw hβ h hφ h01 ht1
    refine ⟨_, ?_, k1.sub k0⟩
    have hz : φ 1 t = φ 0 t := sub_eq_zero.1 h0
    obtain ⟨m1, -⟩ := firstPriceEq_inverse_mem hw hβ h hφ 1 ⟨ht1.1, ht1.2.le⟩
    have hlt1 : φ 1 t < w 1 := by
      have := firstPriceEq_inverse_strictMonoOn hw hβ h hφ 1 ⟨ht1.1, ht1.2.le⟩
        ⟨ht1.1.trans ht1.2, le_rfl⟩ ht1.2
      rwa [firstPriceEq_inverse_top hw hφ] at this
    have hgt := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ 1 ⟨ht1.1, ht1.2.le⟩)
    have h419 := hdom.2 _ ⟨m1.1, hlt1⟩
    rw [← hz]
    set z := φ 1 t
    have f1 : 0 < (D 1).f z := (D 1).f_pos_of_mem (by
      rw [hw, openSupport_coe]; exact ⟨m1.1, hlt1⟩)
    have f0 : 0 < (D 0).f z := (D 0).f_pos_of_mem (by
      rw [hw, openSupport_coe]; exact ⟨m1.1, hlt1.trans_le hdom.1⟩)
    have F1 := (D 1).F_pos m1.1
    have F0 := (D 0).F_pos m1.1
    have h5 : (D 0).F z / (D 0).f z < (D 1).F z / (D 1).f z := by
      rw [div_lt_div_iff₀ F1 F0] at h419
      rw [div_lt_div_iff₀ f0 f1]
      linarith
    exact sub_pos.2 (mul_lt_mul_of_pos_right h5 (one_div_pos.2 hgt))
  have hBpos : 0 < B := hb.1.trans hb.2
  have hBmem : B ∈ Set.Ioc 0 B := ⟨hBpos, le_rfl⟩
  have hφ0 : φ 0 B = w 0 := firstPriceEq_inverse_top hw hφ 0
  have hφ1 : φ 1 B = w 1 := by rw [← htop]; exact firstPriceEq_inverse_top hw hφ 1
  -- near the highest bid the violation persists, so that the supports are equal
  have hww : w 0 = w 1 := by
    refine le_antisymm ?_ hdom.1
    have hlim : ∀ k, Tendsto (φ k) (𝓝[<] B) (𝓝 (φ k B)) := fun k =>
      ((hcont k) B hBmem).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT hBpos) Set.Ioo_subset_Ioc_self))
    have := le_of_tendsto_of_tendsto (hlim 0) (hlim 1) (by
      filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht using (sub_pos.1 (hpos t ht)).le)
    rwa [hφ0, hφ1] at this
  -- hence `H_1 > H_2` close to the highest bid, against stochastic dominance
  obtain ⟨t, ht⟩ : (Set.Ioo b B).Nonempty := Set.nonempty_Ioo.2 hb.2
  have ht0 : t ∈ Set.Ioc 0 B := ⟨hb.1.trans ht.1, ht.2.le⟩
  have hanti := aggression_strictAntiOn hw hβ h hφ h01.symm ht0.1 le_rfl
    fun u hu => sub_pos.1 (hpos u ⟨ht.1.trans hu.1, hu.2⟩)
  have h1 := hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
  have h0 := (aggression_log_ratio hw hβ h hφ h01.symm).2.1
  rw [← hB] at h0
  simp only [h0] at h1
  have F0 := aggression_F_pos hw hβ h hφ 0 ht0
  have F1 := aggression_F_pos hw hβ h hφ 1 (b := t) (by rw [htop]; exact ht0)
  have h2 : (D 1).F (φ 1 t) < (D 0).F (φ 0 t) :=
    (Real.log_lt_log_iff F1 F0).1 (by linarith)
  have h3 := (equation_4_19_dominance (hw 0) (hw 1) hdom).2 (φ 0 t)
  have h4 := (D 1).F_mono (sub_pos.1 (hpos t ht)).le
  linarith

/-- **Proposition 4.4** (Krishna, p. 47). If the value distribution of the strong bidder dominates
that of the weak bidder in terms of the reverse hazard rate, (4.19), then in every equilibrium of
the first-price auction the weak bidder bids more aggressively: `β_1(x) < β_2(x)` for all
`x ∈ (0, ω_2)`. Both `ω_1 > ω_2` and `ω_1 = ω_2` are allowed. -/
theorem proposition_4_4 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (w 1)) : β 0 x < β 1 x := by
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  have hx1 : x ∈ Set.Ioc 0 (w 1) := ⟨hx.1, hx.2.le⟩
  have hx0 : x ∈ Set.Ioc 0 (w 0) := ⟨hx.1, hx.2.le.trans hdom.1⟩
  have hb0 := firstPriceEq_bid_pos hw hβ h 1 hx1
  have hb1 : β 1 x < β 0 (w 0) := by
    rw [← htop]
    exact firstPriceEq_strictMonoOn hw hβ h 1 hx1 ⟨width_pos hw 1, le_rfl⟩ hx.2
  have h1 := proposition_4_4_inverse hw hβ h hφ hdom ⟨hb0, hb1⟩
  rw [hφ 1 x hx1] at h1
  obtain ⟨m, e⟩ := firstPriceEq_inverse_mem hw hβ h hφ 0 ⟨hb0, hb1.le⟩
  have h2 := firstPriceEq_strictMonoOn hw hβ h 0 hx0 m h1
  rwa [e] at h2

/-- **p. 48** (Krishna): under the hypotheses of Proposition 4.4 the bids of the strong bidder
dominate those of the weak bidder in terms of the reverse hazard rate: for `0 < b < b̄`,
`H_2(b)/h_2(b) = φ_1(b) - b > φ_2(b) - b = H_1(b)/h_1(b)`. -/
theorem claim_4_3_b (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) :
    ∃ h₁ h₂, HasDerivAt (bidDist (D 0) (β 0)) h₁ b ∧ HasDerivAt (bidDist (D 1) (β 1)) h₂ b ∧
      0 < h₁ ∧ 0 < h₂ ∧ bidDist (D 1) (β 1) b / h₂ = φ 0 b - b ∧
      bidDist (D 0) (β 0) b / h₁ = φ 1 b - b ∧
      bidDist (D 0) (β 0) b / h₁ < bidDist (D 1) (β 1) b / h₂ ∧
      h₂ / bidDist (D 1) (β 1) b < h₁ / bidDist (D 0) (β 0) b := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  have hb1 : b ∈ Set.Ioo 0 (β 1 (w 1)) := by rw [htop]; exact hb
  have g0 := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩)
  have g1 := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ 1 ⟨hb1.1, hb1.2.le⟩)
  have H0 := firstPriceEq_bidDist_pos hw hβ h 0 hb.1
  have H1 := firstPriceEq_bidDist_pos hw hβ h 1 hb.1
  have hlt := proposition_4_4_inverse hw hβ h hφ hdom hb
  have e1 : bidDist (D 1) (β 1) b / (bidDist (D 1) (β 1) b / (φ 0 b - b)) = φ 0 b - b := by
    field_simp
  have e0 : bidDist (D 0) (β 0) b / (bidDist (D 0) (β 0) b / (φ 1 b - b)) = φ 1 b - b := by
    field_simp
  have e1' : bidDist (D 1) (β 1) b / (φ 0 b - b) / bidDist (D 1) (β 1) b = 1 / (φ 0 b - b) := by
    field_simp
  have e0' : bidDist (D 0) (β 0) b / (φ 1 b - b) / bidDist (D 0) (β 0) b = 1 / (φ 1 b - b) := by
    field_simp
  refine ⟨_, _, firstPriceEq_bidDist_hasDerivAt hw hβ h hφ h01 hb1,
    firstPriceEq_bidDist_hasDerivAt hw hβ h hφ h01.symm hb, by positivity, by positivity,
    e1, e0, ?_, ?_⟩
  · rw [e1, e0]; linarith
  · rw [e1', e0']
    exact one_div_lt_one_div_of_lt g1 (by linarith)

/-- **p. 48** (Krishna): under the hypotheses of Proposition 4.4 the bids of the strong bidder
stochastically dominate those of the weak bidder, `H_1(b) < H_2(b)` for `0 < b < b̄`, although at
every given value the strong bidder bids less. -/
theorem claim_4_3_b_dominance (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) :
    bidDist (D 0) (β 0) b < bidDist (D 1) (β 1) b := by
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  have hanti := aggression_strictAntiOn hw hβ h hφ h01 hb.1 htop.ge
    fun u hu => proposition_4_4_inverse hw hβ h hφ hdom ⟨hb.1.trans hu.1, hu.2⟩
  have h1 := hanti ⟨le_rfl, hb.2.le⟩ ⟨hb.2.le, le_rfl⟩ hb.2
  have h2 := (aggression_log_ratio hw hβ h hφ h01).2.1
  rw [htop] at h2
  simp only [h2] at h1
  have hb1 : b ∈ Set.Ioc 0 (β 1 (w 1)) := by rw [htop]; exact ⟨hb.1, hb.2.le⟩
  have F0 := aggression_F_pos hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩
  have F1 := aggression_F_pos hw hβ h hφ 1 hb1
  rw [firstPriceEq_bidDist_eq hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩,
    firstPriceEq_bidDist_eq hw hβ h hφ 1 hb1]
  exact (Real.log_lt_log_iff F0 F1).1 (by linarith)

/-- **pp. 48-49** (Krishna), the intuition for Proposition 4.4: other things equal, a bidder bids
more if he faces a distribution of competing bids that is higher in terms of the reverse hazard
rate, that is, if `H/G` is strictly increasing, and also if his value is higher. If `b` is optimal
at the value `x` against `G`, and `c` is optimal at the value `y ≥ x` against `H`, then `b ≤ c`. -/
theorem claim_4_3_c {G H : ℝ → ℝ} {S : Set ℝ} (hG : ∀ b ∈ S, 0 < G b) (hH : ∀ b ∈ S, 0 < H b)
    (hmono : MonotoneOn G S)
    (hGH : ∀ b ∈ S, ∀ c ∈ S, b < c → H b / G b < H c / G c) {x y b c : ℝ} (hxy : x ≤ y)
    (hb : b ∈ S) (hc : c ∈ S) (hbx : b < x)
    (hbo : ∀ a ∈ S, G a * (x - a) ≤ G b * (x - b))
    (hco : ∀ a ∈ S, H a * (y - a) ≤ H c * (y - c)) : b ≤ c := by
  by_contra! hn
  have h1 := hbo c hc
  have h2 := hco b hb
  have h3 := hGH c hc b hb hn
  rw [div_lt_div_iff₀ (hG c hc) (hG b hb)] at h3
  have Gb := hG b hb
  have Gc := hG c hc
  have Hb := hH b hb
  have Hc := hH c hc
  have h5 : G c * (y - c) ≤ G b * (y - b) := by
    nlinarith [hmono hc hb hn.le]
  have h6 : 0 < y - c := by linarith
  have h7 : 0 < y - b := by linarith
  have h8 : H b * (y - b) * G b ≤ H c * (y - c) * G b := mul_le_mul_of_nonneg_right h2 Gb.le
  have h9 : H c * G b * (y - c) < H b * G c * (y - c) := mul_lt_mul_of_pos_right h3 h6
  have h10 : H b * (G c * (y - c)) ≤ H b * (G b * (y - b)) := mul_le_mul_of_nonneg_left h5 Hb.le
  linarith

/-- **pp. 48-49** (Krishna), the two forces behind Proposition 4.4, in strict form. Let `b` be
optimal at the value `x` against the distribution `G` of competing bids. Then `b` is not optimal at
a value `y ≥ x` against a distribution `H` whose reverse hazard rate at `b` is higher. Local
optimality is enough. -/
theorem claim_4_3_c_strict {G H : ℝ → ℝ} {g h x y b : ℝ} (hG : HasDerivAt G g b)
    (hH : HasDerivAt H h b) (hG0 : 0 < G b) (hH0 : 0 < H b) (hgh : g / G b < h / H b)
    (hxy : x ≤ y) (hbx : b < x) (hbo : IsLocalMax (fun a => G a * (x - a)) b) :
    ¬ IsLocalMax (fun a => H a * (y - a)) b := by
  intro hco
  have h1 := hbo.hasDerivAt_eq_zero (hG.mul ((hasDerivAt_id b).const_sub x))
  have h2 := hco.hasDerivAt_eq_zero (hH.mul ((hasDerivAt_id b).const_sub y))
  rw [div_lt_div_iff₀ hG0 hH0] at hgh
  have h3 : G b = g * (x - b) := by linarith
  have h4 : H b = h * (y - b) := by linarith
  have hx : 0 < x - b := sub_pos.2 hbx
  have hy : 0 < y - b := by linarith
  have hg : 0 < g := by by_contra! hn; nlinarith
  have hh : 0 < h := by by_contra! hn; nlinarith
  rw [h3, h4] at hgh
  nlinarith [mul_pos hg hh]

end Krishna.Extensions
