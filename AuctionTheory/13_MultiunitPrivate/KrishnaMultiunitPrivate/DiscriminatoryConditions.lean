/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs

/-!
# First-order conditions in the discriminatory auction

Krishna, *Auction Theory*, §13.5 (pp. 197-200), for two units, any number of bidders, and any
equilibrium. `C_1 ≥ C_2` are the two highest competing bids, and `H_1`, `H_2` their distribution
functions, which are assumed to have no mass points.

* `equation_13_8`, `equation_13_9`: the first-order conditions if `b_1 > b_2`;
  `equation_13_10`: the first-order condition if `b_1 = b_2`. `claim_13_flat_direction`: in this
  case the bidder would like to lower the first bid and to raise the second one.
* `claim_13_separable`: if `b_1 > b_2` the bids are separable in the values, provided that the
  first-order conditions determine the bids.
* `claim_13_isobid`: value pairs with the same flat bid `b` are on a line with the slope
  `- h_2(b) / h_1(b)`; `claim_13_isobid_printed_false`: the slope is not `- h_1(b) / h_2(b)`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec 2}
  {β : ∀ i, X i → BidVec 2}

/-- The distribution function of the higher (`k = 0`) and of the lower (`k = 1`) of the two
competing bids that bidder `i` faces: `H_1` and `H_2` in the book. -/
noncomputable def competingCDF (β : ∀ i, X i → BidVec 2) (i : ι) (k : Fin 2) (z : ℝ) : ℝ :=
  (Measure.pi μ).real {x | rivalBid β i k x ≤ z}

omit [Nontrivial ι] [∀ i, MeasurableSingletonClass (X i)] in
/-- **p. 197** (Krishna): "since `β_1(x) ≥ β_2(x)` for all `x`, the distribution `H_1`
stochastically dominates the distribution `H_2`." -/
theorem claim_13_stochastic_dominance [Nontrivial ι] (i : ι) (z : ℝ) :
    competingCDF μ β i 0 z ≤ competingCDF μ β i 1 z :=
  measureReal_mono fun _ hx => (competing_antitone _ i (Fin.zero_le 1)).trans hx

variable {μ}

/-- The expected payoff in the form (13.7), if the competing bids have no mass points. -/
theorem interim_of_noAtoms (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i)) {i : ι}
    (hatom : ∀ k z, Measure.pi μ {x | rivalBid β i k x = z} = 0) (t : X i) (a : BidVec 2) :
    ((discriminatory ι 2).privateGame (SignalStructure.indep μ) val).interim β i t a =
      competingCDF μ β i 1 (a.1 0) * ((val i t).1 0 - a.1 0) +
        competingCDF μ β i 0 (a.1 1) * ((val i t).1 1 - a.1 1) := by
  have h := equation_13_7 μ hval hβ i t a (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hatom 0 (a.1 1)),
      measure_eq_zero_iff_ae_notMem.1 (hatom 1 (a.1 0))] with x h1 h2
    exact ⟨h1, h2⟩)
  exact h.1.trans h.2

variable (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
  (heq : ((discriminatory ι 2).privateGame (SignalStructure.indep μ) val).IsBNE β) {i : ι}
  (hatom : ∀ k z, Measure.pi μ {x | rivalBid β i k x = z} = 0) (t : X i)

include hval hβ heq hatom

/-- No pair of bids `b₁ ≥ b₂ ≥ 0` is better than the equilibrium bids. -/
theorem interim_optimal {b₁ b₂ : ℝ} (h12 : b₂ ≤ b₁) (h2 : 0 ≤ b₂) :
    competingCDF μ β i 1 b₁ * ((val i t).1 0 - b₁) +
        competingCDF μ β i 0 b₂ * ((val i t).1 1 - b₂) ≤
      competingCDF μ β i 1 ((β i t).1 0) * ((val i t).1 0 - (β i t).1 0) +
        competingCDF μ β i 0 ((β i t).1 1) * ((val i t).1 1 - (β i t).1 1) := by
  have h := heq i t (pairBid b₁ b₂ h12 h2)
  rw [interim_of_noAtoms hval hβ hatom, interim_of_noAtoms hval hβ hatom] at h
  exact h

omit hval hβ heq hatom [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [∀ i, MeasurableSingletonClass (X i)] [∀ i, IsProbabilityMeasure (μ i)] in
/-- The derivative of `H(z) (x - z)`. -/
theorem hasDerivAt_bidValue {H : ℝ → ℝ} {h b : ℝ} (hH : HasDerivAt H h b) (x : ℝ) :
    HasDerivAt (fun z => H z * (x - z)) (h * (x - b) - H b) b := by
  refine (hH.mul ((hasDerivAt_const b x).sub (hasDerivAt_id b))).congr_deriv ?_
  simp only [Pi.sub_apply, id]
  ring

/-- **(13.8)** (Krishna, p. 197): in an equilibrium of the discriminatory auction with two units, if
`b_1 > b_2` and `H_2` has the derivative `h₂` at `b_1`, then `h_2(b_1) (x_1 - b_1) = H_2(b_1)`. -/
theorem equation_13_8 (hslope : (β i t).1 1 < (β i t).1 0) {h₂ : ℝ}
    (hd : HasDerivAt (competingCDF μ β i 1) h₂ ((β i t).1 0)) :
    h₂ * ((val i t).1 0 - (β i t).1 0) = competingCDF μ β i 1 ((β i t).1 0) := by
  have h1 : IsLocalMax (fun z => competingCDF μ β i 1 z * ((val i t).1 0 - z)) ((β i t).1 0) := by
    filter_upwards [lt_mem_nhds hslope] with z hz
    have := interim_optimal hval hβ heq hatom t hz.le ((β i t).2.2 1)
    linarith
  linarith [h1.hasDerivAt_eq_zero (hasDerivAt_bidValue hd _)]

/-- **(13.9)** (Krishna, p. 197): in an equilibrium of the discriminatory auction with two units, if
`b_1 > b_2 > 0` and `H_1` has the derivative `h₁` at `b_2`, then
`h_1(b_2) (x_2 - b_2) = H_1(b_2)`. -/
theorem equation_13_9 (hslope : (β i t).1 1 < (β i t).1 0) (hpos : 0 < (β i t).1 1) {h₁ : ℝ}
    (hd : HasDerivAt (competingCDF μ β i 0) h₁ ((β i t).1 1)) :
    h₁ * ((val i t).1 1 - (β i t).1 1) = competingCDF μ β i 0 ((β i t).1 1) := by
  have h1 : IsLocalMax (fun z => competingCDF μ β i 0 z * ((val i t).1 1 - z)) ((β i t).1 1) := by
    filter_upwards [gt_mem_nhds hslope, lt_mem_nhds hpos] with z hz hz0
    have := interim_optimal hval hβ heq hatom t (le_of_lt hz) hz0.le
    linarith
  linarith [h1.hasDerivAt_eq_zero (hasDerivAt_bidValue hd _)]

/-- **(13.10)** (Krishna, p. 197): if the bidder submits a flat demand `b_1 = b_2 = b > 0`, then
`h_2(b) (x_1 - b) + h_1(b) (x_2 - b) = H_2(b) + H_1(b)`. -/
theorem equation_13_10 {b : ℝ} (hflat : (β i t).1 0 = b ∧ (β i t).1 1 = b) (hpos : 0 < b)
    {h₁ h₂ : ℝ} (hd₁ : HasDerivAt (competingCDF μ β i 0) h₁ b)
    (hd₂ : HasDerivAt (competingCDF μ β i 1) h₂ b) :
    h₂ * ((val i t).1 0 - b) + h₁ * ((val i t).1 1 - b) =
      competingCDF μ β i 1 b + competingCDF μ β i 0 b := by
  have h1 : IsLocalMax (fun z => competingCDF μ β i 1 z * ((val i t).1 0 - z) +
      competingCDF μ β i 0 z * ((val i t).1 1 - z)) b := by
    filter_upwards [lt_mem_nhds hpos] with z hz0
    have := interim_optimal hval hβ heq hatom t (le_refl z) (le_of_lt hz0)
    rwa [hflat.1, hflat.2] at this
  linarith [h1.hasDerivAt_eq_zero
    ((hasDerivAt_bidValue hd₂ ((val i t).1 0)).add (hasDerivAt_bidValue hd₁ ((val i t).1 1)))]

/-- When the constraint `b_1 ≥ b_2` binds (Krishna, p. 197), the bidder would gain by lowering only
the first bid or by raising only the second one:
`h_2(b) (x_1 - b) ≤ H_2(b)` and `h_1(b) (x_2 - b) ≥ H_1(b)`. -/
theorem claim_13_flat_direction {b : ℝ} (hflat : (β i t).1 0 = b ∧ (β i t).1 1 = b) (hpos : 0 < b)
    {h₁ h₂ : ℝ} (hd₁ : HasDerivAt (competingCDF μ β i 0) h₁ b)
    (hd₂ : HasDerivAt (competingCDF μ β i 1) h₂ b) :
    h₂ * ((val i t).1 0 - b) ≤ competingCDF μ β i 1 b ∧
      competingCDF μ β i 0 b ≤ h₁ * ((val i t).1 1 - b) := by
  have h10 := equation_13_10 hval hβ heq hatom t hflat hpos hd₁ hd₂
  have h1 : h₂ * ((val i t).1 0 - b) ≤ competingCDF μ β i 1 b := by
    have h2 := (hasDerivAt_bidValue hd₂ ((val i t).1 0)).hasDerivWithinAt (s := Set.Ioi b)
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1 h2
    have h4 := le_of_tendsto h3 (b := 0) (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h5 := interim_optimal hval hβ heq hatom t (le_of_lt hz) hpos.le
      rw [hflat.1, hflat.2] at h5
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (le_of_lt hz)))
    linarith
  exact ⟨h1, by linarith⟩

/-- **p. 197** (Krishna): "whenever `b_1 > b_2`, the bids are completely separable in the values:
`β_1` does not depend on `x_2` and `β_2` does not depend on `x_1`". This is deduced from the
first-order conditions, and so it needs the assumption that for a given value each of these
conditions has at most one solution. -/
theorem claim_13_separable {h : Fin 2 → ℝ → ℝ}
    (hd : ∀ k, ∀ z > 0, HasDerivAt (competingCDF μ β i k) (h k z) z)
    (huniq : ∀ k x, ∀ z > 0, ∀ z' > 0, h k z * (x - z) = competingCDF μ β i k z →
      h k z' * (x - z') = competingCDF μ β i k z' → z = z')
    (t' : X i) (hs : (β i t).1 1 < (β i t).1 0) (hs' : (β i t').1 1 < (β i t').1 0) :
    ((val i t).1 0 = (val i t').1 0 → (β i t).1 0 = (β i t').1 0) ∧
      (0 < (β i t).1 1 → 0 < (β i t').1 1 → (val i t).1 1 = (val i t').1 1 →
        (β i t).1 1 = (β i t').1 1) := by
  have hp := ((β i t).2.2 1).trans_lt hs
  have hp' := ((β i t').2.2 1).trans_lt hs'
  refine ⟨fun hx => ?_, fun h0 h0' hx => ?_⟩
  · have h1 := equation_13_8 hval hβ heq hatom t hs (hd 1 _ hp)
    have h2 := equation_13_8 hval hβ heq hatom t' hs' (hd 1 _ hp')
    rw [← hx] at h2
    exact huniq 1 _ _ hp _ hp' h1 h2
  · have h1 := equation_13_9 hval hβ heq hatom t hs h0 (hd 0 _ h0)
    have h2 := equation_13_9 hval hβ heq hatom t' hs' h0' (hd 0 _ h0')
    rw [← hx] at h2
    exact huniq 0 _ _ h0 _ h0' h1 h2

/-- **p. 200** (Krishna), corrected: the value pairs `(x_1, x_2)` for which the same flat demand
`b > 0` is submitted lie on a line with the slope `- h_2(b) / h_1(b)`, if `x_1` is measured on the
horizontal axis as in Figure 13.5. -/
theorem claim_13_isobid {b : ℝ} (hpos : 0 < b) (hflat : (β i t).1 0 = b ∧ (β i t).1 1 = b)
    (t' : X i) (hflat' : (β i t').1 0 = b ∧ (β i t').1 1 = b) {h₁ h₂ : ℝ} (hh : h₁ ≠ 0)
    (hd₁ : HasDerivAt (competingCDF μ β i 0) h₁ b)
    (hd₂ : HasDerivAt (competingCDF μ β i 1) h₂ b) :
    (val i t').1 1 - (val i t).1 1 = -(h₂ / h₁) * ((val i t').1 0 - (val i t).1 0) := by
  have h1 := equation_13_10 hval hβ heq hatom t hflat hpos hd₁ hd₂
  have h2 := equation_13_10 hval hβ heq hatom t' hflat' hpos hd₁ hd₂
  field_simp
  linarith

omit hval hβ heq hatom [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] in
/-- **p. 200** (Krishna), as printed: "as indicated by (13.10), the iso-bid lines have slope
`- h_1(b) / h_2(b)`". This does not follow from (13.10): for `h_1(b) = 2`, `h_2(b) = 1` the
solutions of (13.10) do not lie on lines with this slope. (With `x_2` on the horizontal axis the
slope would be as printed.) -/
theorem claim_13_isobid_printed_false : ∃ h₁ h₂ H₁ H₂ b x₁ x₂ z₁ z₂ : ℝ,
    0 < h₁ ∧ 0 < h₂ ∧ 0 < H₁ ∧ H₁ < H₂ ∧ H₂ < 1 ∧ 0 < b ∧ b < x₂ ∧ x₂ < x₁ ∧ b < z₂ ∧ z₂ < z₁ ∧
      h₂ * (x₁ - b) + h₁ * (x₂ - b) = H₂ + H₁ ∧ h₂ * (z₁ - b) + h₁ * (z₂ - b) = H₂ + H₁ ∧
        z₂ - x₂ ≠ -(h₁ / h₂) * (z₁ - x₁) :=
  ⟨2, 1, 1 / 4, 1 / 2, 1 / 8, 1 / 8 + 7 / 20, 1 / 8 + 1 / 5, 1 / 8 + 9 / 20, 1 / 8 + 3 / 20,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Krishna.MultiunitPrivate
