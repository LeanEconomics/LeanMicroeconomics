/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.RevenueEnvelope
import BorgersIncentiveCompatibility.RichLotteries
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Affine

/-!
# Revenue equivalence with convex type spaces and convex utility

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.8 (pp. 109-110):
Proposition 5.8 (Krishna and Maenner 2001) and the claims of the text.

* `proposition_5_8_printed_false`: as printed the proposition is false, because a convex function
  can jump at the boundary of its domain.
* `proposition_5_8`: it is true if utility is also continuous in the type. The set of alternatives
  is arbitrary and the type space is a convex subset of any real topological vector space.
  Continuity along line segments suffices (`proposition_5_8_segment`), and no continuity needs to
  be assumed if the type space is open (`proposition_5_8_isOpen`) or if every segment can be
  prolonged in it (`proposition_5_8_prolong`), as in a relatively open convex set.
* `claim_5_8_envelope`: the payoff difference of two types is the integral of the right directional
  derivatives of the utility of the chosen alternatives along the segment between them. No bound on
  the slopes is needed, also when there are infinitely many alternatives.
-/

namespace Borgers.IncentiveCompatibility

variable {A : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The type at the point `s` of the segment from `x` to `y`, constant outside `[0, 1]`. -/
noncomputable def revenueSegment {S : Set E} (hS : Convex ℝ S) (x y : S) (s : ℝ) : S :=
  ⟨AffineMap.lineMap (x : E) (y : E) (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ),
    hS.lineMap_mem x.2 y.2 (Set.projIcc (0 : ℝ) 1 zero_le_one s).2⟩

/-- On `[0, 1]` the segment is the usual affine map. -/
theorem revenueSegment_coe {S : Set E} (hS : Convex ℝ S) (x y : S) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (revenueSegment hS x y s : E) = AffineMap.lineMap (x : E) (y : E) s := by
  simp only [revenueSegment, Set.projIcc_of_mem zero_le_one hs]

/-- A convex function on `S` is convex along segments in `S`. -/
theorem revenue_convexOn_segment {S : Set E} (hS : Convex ℝ S) {f : E → ℝ}
    (hf : ConvexOn ℝ S f) (x y : S) :
    ConvexOn ℝ (Set.Icc 0 1) (fun r : ℝ => f (AffineMap.lineMap (x : E) (y : E) r)) :=
  (hf.comp_affineMap (AffineMap.lineMap (x : E) (y : E))).subset
    (fun _ hr => hS.lineMap_mem x.2 y.2 hr) (convex_Icc 0 1)

/-- The envelope formula along a segment for any selection `g` of subgradients: `g s` is a
subgradient at `s` of the utility of the alternative chosen at the point `s` of the segment. -/
theorem revenue_segment_integral {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a)) {q : S → A} {t : S → ℝ}
    (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t) (x y : S)
    (hcont : ∀ a, ContinuousOn (fun r : ℝ => u a (AffineMap.lineMap (x : E) (y : E) r))
      (Set.Icc 0 1))
    {g : ℝ → ℝ} (hg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      u (q (revenueSegment hS x y s)) (AffineMap.lineMap (x : E) (y : E) s) + g s * (r - s)
        ≤ u (q (revenueSegment hS x y s)) (AffineMap.lineMap (x : E) (y : E) r)) :
    IntervalIntegrable g MeasureTheory.volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, g s = (u (q y) y - t y) - (u (q x) x - t x) := by
  let p : ℝ → S := revenueSegment hS x y
  let W : ℝ → ℝ := fun s => u (q (p s)) (p s) - t (p s)
  let φ : ℝ → ℝ → ℝ := fun z r => u (q (p z)) (AffineMap.lineMap (x : E) (y : E) r) - t (p z)
  have hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, (p s : E) = AffineMap.lineMap (x : E) (y : E) s :=
    fun s hs => revenueSegment_coe hS x y hs
  have heq : ∀ z ∈ Set.Icc (0 : ℝ) 1, φ z z = W z := fun z hz => by simp only [φ, W, hp z hz]
  have hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, φ z r ≤ W r := by
    intro z _ r hr
    have h := hIC (p r) (p z)
    simp only [φ, W]
    rw [← hp r hr]
    exact h
  have hW := (revenue_envelope_continuousOn
    (fun z _ => (revenue_convexOn_segment hS (hconv (q (p z))) x y).add_const (-t (p z)))
    (fun z _ => (hcont (q (p z))).sub continuousOn_const) heq hle).2
  have key := revenue_integral_of_subgradient hW (g := g) (fun s hs r hr => by
    have hs' := Set.Ioo_subset_Icc_self hs
    have h1 := hg s hs r hr
    have h2 := hle s hs' r hr
    rw [← heq s hs']
    simp only [φ] at h2 ⊢
    linarith)
  have e0 : p 0 = x :=
    Subtype.ext (by rw [hp 0 ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero])
  have e1 : p 1 = y :=
    Subtype.ext (by rw [hp 1 ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one])
  simpa only [W, e0, e1] using key

/-- **Section 5.8** (Börgers, pp. 109-110): the envelope formula behind Proposition 5.8. In an
incentive-compatible mechanism the payoff difference between the types `y` and `x` is the integral
over the segment between them of the right directional derivative of the utility of the alternative
chosen at each point. The right side does not depend on the transfers. -/
theorem claim_5_8_envelope {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a)) {q : S → A} {t : S → ℝ}
    (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t) (x y : S)
    (hcont : ∀ a, ContinuousOn (fun r : ℝ => u a (AffineMap.lineMap (x : E) (y : E) r))
      (Set.Icc 0 1)) :
    (u (q y) y - t y) - (u (q x) x - t x) = ∫ s in (0 : ℝ)..1,
      derivWithin (fun r : ℝ => u (q (revenueSegment hS x y s))
        (AffineMap.lineMap (x : E) (y : E) r)) (Set.Ioi s) s :=
  (revenue_segment_integral hS hconv hIC x y hcont fun _ hs _ hr =>
    revenue_rightDeriv_subgradient (revenue_convexOn_segment hS (hconv _) x y) hs hr).2.symm

/-- Adding a constant to the transfers preserves incentive compatibility, for any type space. -/
theorem revenue_translate {Θ : Type*} {u : A → Θ → ℝ} {q : Θ → A} {t t' : Θ → ℝ} {τ : ℝ}
    (hIC : IsIncentiveCompatible u q t) (h : ∀ θ, t' θ = t θ + τ) :
    IsIncentiveCompatible u q t' :=
  fun θ θ' => by rw [h, h]; linarith [hIC θ θ']

/-- **Proposition 5.8** (Börgers, p. 109; Krishna and Maenner 2001), corrected, in the form with the
weakest continuity assumption: `Θ` is a convex subset of a real vector space, and utility is convex
in the type and continuous along each segment in `Θ`. The set of alternatives is arbitrary. -/
theorem proposition_5_8_segment {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a))
    (hcont : ∀ a, ∀ x ∈ S, ∀ y ∈ S,
      ContinuousOn (fun r : ℝ => u a (AffineMap.lineMap x y r)) (Set.Icc 0 1))
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ := by
  refine ⟨fun hIC' => ?_, fun ⟨_, hτ⟩ => revenue_translate hIC hτ⟩
  rcases isEmpty_or_nonempty S with hE | ⟨⟨x⟩⟩
  · exact ⟨0, fun θ => (hE.false θ).elim⟩
  refine ⟨t' x - t x, fun y => ?_⟩
  have h1 := claim_5_8_envelope hS hconv hIC x y fun a => hcont a x x.2 y y.2
  have h2 := claim_5_8_envelope hS hconv hIC' x y fun a => hcont a x x.2 y y.2
  linarith

/-- **Proposition 5.8** (Börgers, p. 109; Krishna and Maenner 2001), corrected. `Θ` is a convex
subset of a real topological vector space, for example a Euclidean space, and `u(a, θ)` is a convex
and *continuous* function of `θ`. If `(q, t)` is incentive-compatible, then `(q, t')` is
incentive-compatible if and only if `t'` and `t` differ by a constant. -/
theorem proposition_5_8 [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ} (hconv : ∀ a, ConvexOn ℝ S (u a))
    (hcont : ∀ a, ContinuousOn (u a) S)
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ :=
  proposition_5_8_segment hS hconv (fun a _ hx _ hy => (hcont a).comp
    AffineMap.lineMap_continuous.continuousOn fun _ hr => hS.lineMap_mem hx hy hr) hIC t'

/-- Proposition 5.8 without a continuity assumption, if every segment in the type space can be
prolonged a little within it. Relatively open convex sets have this property. -/
theorem proposition_5_8_prolong {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a))
    (hopen : ∀ x ∈ S, ∀ y ∈ S, ∃ ε > (0 : ℝ), AffineMap.lineMap x y (-ε) ∈ S)
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ := by
  refine proposition_5_8_segment hS hconv (fun a x hx y hy => ?_) hIC t'
  have hf := (hconv a).comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
  refine hf.continuousOn_interior.mono ?_
  obtain ⟨ε, hε, h1⟩ := hopen x hx y hy
  obtain ⟨δ, hδ, h2⟩ := hopen y hy x hx
  have h3 : AffineMap.lineMap x y (1 + δ) ∈ S := by
    rw [← AffineMap.lineMap_apply_one_sub]
    convert h2 using 2
    ring
  have hsub : Set.Icc (-ε) (1 + δ) ⊆ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) ⁻¹' S :=
    hf.1.ordConnected.out h1 h3
  exact fun r hr => mem_interior.2 ⟨Set.Ioo (-ε) (1 + δ),
    Set.Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, by linarith [hr.1], by linarith [hr.2]⟩

/-- Proposition 5.8 holds as printed, without continuity, if the convex type space is open. -/
theorem proposition_5_8_isOpen [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S) (hO : IsOpen S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a))
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ := by
  refine proposition_5_8_prolong hS hconv (fun x hx y _ => ?_) hIC t'
  have hc : Continuous fun r : ℝ => AffineMap.lineMap x y (-r) :=
    AffineMap.lineMap_continuous.comp continuous_neg
  have hev : ∀ᶠ r in nhds (0 : ℝ), AffineMap.lineMap x y (-r) ∈ S := by
    refine hc.continuousAt.eventually_mem (hO.mem_nhds ?_)
    rwa [neg_zero, AffineMap.lineMap_apply_zero]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- **Section 5.8** (Börgers, p. 110). The transfer rules that implement `q` are one function and
all its translations by constants. -/
theorem claim_5_8_parallel_translations [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a)) (hcont : ∀ a, ContinuousOn (u a) S) {q : S → A}
    (hq : Implementable (fun a (θ : S) => u a θ) q) :
    ∃ t : S → ℝ, {t' | IsIncentiveCompatible (fun a (θ : S) => u a θ) q t'}
      = Set.range fun (τ : ℝ) (θ : S) => t θ + τ := by
  obtain ⟨t, ht⟩ := hq
  refine ⟨t, Set.ext fun t' => (proposition_5_8 hS hconv hcont ht t').trans ?_⟩
  exact exists_congr fun τ => ⟨fun h => funext fun θ => (h θ).symm, fun h θ => (congrFun h θ).symm⟩

/-- **Section 5.8** (Börgers, p. 109). If the alternatives are the lotteries over a finite set of
outcomes and a type is the vector of Bernoulli utilities, then utility is linear in the type, hence
convex and continuous. -/
theorem claim_5_8_lotteries_convex {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (p : RichLottery ι) :
    (∀ (a b : ℝ) (θ θ' : ι → ℝ), richExpectedUtility p (a • θ + b • θ')
        = a * richExpectedUtility p θ + b * richExpectedUtility p θ') ∧
      ConvexOn ℝ S (richExpectedUtility p) ∧ Continuous (richExpectedUtility p) := by
  have hlin : ∀ (a b : ℝ) (θ θ' : ι → ℝ), richExpectedUtility p (a • θ + b • θ')
      = a * richExpectedUtility p θ + b * richExpectedUtility p θ' := by
    intro a b θ θ'
    simp only [richExpectedUtility, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hlin, ⟨hS, fun x _ y _ a b _ _ _ => (hlin a b x y).le⟩, ?_⟩
  unfold richExpectedUtility
  fun_prop

/-- **Section 5.8** (Börgers, p. 109). Revenue equivalence for lotteries: for every convex set of
vectors of Bernoulli utilities the transfers are determined up to a constant. -/
theorem claim_5_8_lotteries {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    {q : S → RichLottery ι} {t : S → ℝ}
    (hIC : IsIncentiveCompatible (fun p (θ : S) => richExpectedUtility p θ) q t) (t' : S → ℝ) :
    IsIncentiveCompatible (fun p (θ : S) => richExpectedUtility p θ) q t' ↔
      ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ :=
  proposition_5_8 hS (fun p => (claim_5_8_lotteries_convex hS p).2.1)
    (fun p => (claim_5_8_lotteries_convex hS p).2.2.continuousOn) hIC t'

/-! ## The printed statement fails -/

open Classical in
/-- Utilities of the counterexample to the printed Proposition 5.8: alternative `false` is worth
nothing, alternative `true` is worth one unit to type `1` only. -/
noncomputable def revenueJumpUtility (a : Bool) (θ : ℝ) : ℝ :=
  if a = true ∧ 1 ≤ θ then 1 else 0

/-- The utilities of the counterexample are convex functions on `[0, 1]`. -/
theorem revenueJumpUtility_convexOn (a : Bool) :
    ConvexOn ℝ (Set.Icc 0 1) (revenueJumpUtility a) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy b c hb hc hbc => ?_⟩
  have h0 : ∀ z, 0 ≤ revenueJumpUtility a z := fun z => by
    unfold revenueJumpUtility; split_ifs <;> norm_num
  simp only [smul_eq_mul]
  by_cases h : a = true ∧ 1 ≤ b * x + c * y
  · have e1 : b * (1 - x) = 0 := le_antisymm (by nlinarith [mul_nonneg hc (sub_nonneg.2 hy.2)])
      (mul_nonneg hb (sub_nonneg.2 hx.2))
    have e2 : c * (1 - y) = 0 := le_antisymm (by nlinarith [mul_nonneg hb (sub_nonneg.2 hx.2)])
      (mul_nonneg hc (sub_nonneg.2 hy.2))
    have f1 : b * revenueJumpUtility a x = b := by
      rcases mul_eq_zero.1 e1 with e | e
      · rw [e, zero_mul]
      · have : (1 : ℝ) ≤ x := by linarith
        simp [revenueJumpUtility, h.1, this]
    have f2 : c * revenueJumpUtility a y = c := by
      rcases mul_eq_zero.1 e2 with e | e
      · rw [e, zero_mul]
      · have : (1 : ℝ) ≤ y := by linarith
        simp [revenueJumpUtility, h.1, this]
    have f3 : revenueJumpUtility a (b * x + c * y) = 1 := by simp [revenueJumpUtility, h]
    rw [f1, f2, f3, hbc]
  · have f3 : revenueJumpUtility a (b * x + c * y) = 0 := by simp only [revenueJumpUtility, h,
      ↓reduceIte]
    rw [f3]
    exact add_nonneg (mul_nonneg hb (h0 x)) (mul_nonneg hc (h0 y))

open Classical in
/-- In the counterexample, the rule that chooses `true` for type `1` only is implemented by every
price for `true` between zero and one. -/
theorem revenueJump_incentiveCompatible {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    IsIncentiveCompatible (fun a (θ : Set.Icc (0 : ℝ) 1) => revenueJumpUtility a θ)
      (fun θ => decide (1 ≤ (θ : ℝ))) (fun θ => if 1 ≤ (θ : ℝ) then c else 0) := by
  intro θ θ'
  by_cases h : 1 ≤ (θ : ℝ) <;> by_cases h' : 1 ≤ (θ' : ℝ) <;>
    simp [revenueJumpUtility, h, h', hc, hc']

/-- **Proposition 5.8** (Börgers, p. 109) is false as printed: with types in `[0, 1]`, two
alternatives and utilities that are convex in the type, two transfer schemes that implement the same
rule need not differ by a constant. -/
theorem proposition_5_8_printed_false :
    ¬ ∀ (A : Type) [Finite A] (S : Set ℝ) (u : A → ℝ → ℝ) (q : S → A) (t t' : S → ℝ),
      Convex ℝ S → (∀ a, ConvexOn ℝ S (u a)) →
      IsIncentiveCompatible (fun a (θ : S) => u a θ) q t →
      (IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ) := by
  intro h
  obtain ⟨τ, hτ⟩ := (h Bool (Set.Icc 0 1) revenueJumpUtility _ _ _ (convex_Icc 0 1)
    revenueJumpUtility_convexOn (revenueJump_incentiveCompatible le_rfl zero_le_one)).1
    (revenueJump_incentiveCompatible zero_le_one le_rfl)
  have h0 := hτ ⟨0, le_rfl, zero_le_one⟩
  have h1 := hτ ⟨1, zero_le_one, le_rfl⟩
  norm_num at h0 h1
  linarith

/-! ## The assumptions of Section 5.8 and an instance -/

/-- **Section 5.8** (Börgers, p. 109, with note 3): on a finite type space transfers need not be
unique up to a constant. Two types, and a good that only the type `true` values: every price
between zero and one implements the same rule. -/
theorem claim_5_8_finite_types :
    let u : Bool → Bool → ℝ := fun a θ => if a = true ∧ θ = true then 1 else 0
    (∀ c : ℝ, 0 ≤ c → c ≤ 1 → IsIncentiveCompatible u id fun θ => if θ = true then c else 0) ∧
      ¬ ∃ τ : ℝ, ∀ θ : Bool, (if θ = true then (1 : ℝ) else 0)
        = (if θ = true then (0 : ℝ) else 0) + τ := by
  intro u
  refine ⟨fun c hc hc' θ θ' => ?_, ?_⟩
  · cases θ <;> cases θ' <;> simp [u, hc, hc']
  · rintro ⟨τ, h⟩
    have h1 := h true
    have h2 := h false
    norm_num at h1 h2
    linarith

/-- **Section 5.8** (Börgers, p. 109): convexity of the type space alone is not enough, even if
utility is Lipschitz continuous in the type. With `u(a, θ) = -|a - θ|` on `[0, 1]` the rule
`q θ = θ` is implemented by the transfers `0` and by the transfers `θ`. -/
theorem claim_5_8_convex_types_not_enough :
    let u : ℝ → Set.Icc (0 : ℝ) 1 → ℝ := fun a θ => -|a - θ|
    (∀ a θ θ', |u a θ - u a θ'| ≤ |(θ : ℝ) - θ'|) ∧
      IsIncentiveCompatible u (fun θ => θ) (fun _ => 0) ∧
      IsIncentiveCompatible u (fun θ => θ) (fun θ => θ) ∧
      ¬ ∃ τ : ℝ, ∀ θ : Set.Icc (0 : ℝ) 1, (θ : ℝ) = 0 + τ := by
  intro u
  refine ⟨fun a θ θ' => ?_, fun θ θ' => ?_, fun θ θ' => ?_, ?_⟩
  · have h := abs_abs_sub_abs_le (a - θ') (a - θ)
    have e : (a - θ' - (a - θ) : ℝ) = θ - θ' := by ring
    rw [e] at h
    have e' : u a θ - u a θ' = |a - θ'| - |a - θ| := by simp only [u]; ring
    rwa [e']
  · simp only [u, sub_self, abs_zero, neg_zero, sub_zero]
    exact neg_nonpos.2 (abs_nonneg _)
  · simp only [u, sub_self, abs_zero, neg_zero]
    linarith [neg_abs_le ((θ' : ℝ) - θ)]
  · rintro ⟨τ, h⟩
    have h0 := h ⟨0, le_rfl, zero_le_one⟩
    have h1 := h ⟨1, zero_le_one, le_rfl⟩
    simp only at h0 h1
    linarith

/-- An instance of the hypotheses of Proposition 5.8 with infinitely many alternatives: types in
`[0, 1]`, quantities `a`, utility `a θ` and the rule `q θ = θ`. The transfers that implement the
rule are exactly the functions `θ ^ 2 / 2 + τ`. -/
theorem revenue_instance (t' : Set.Icc (0 : ℝ) 1 → ℝ) :
    IsIncentiveCompatible (fun (a : ℝ) (θ : Set.Icc (0 : ℝ) 1) => a * θ) (fun θ => θ) t' ↔
      ∃ τ : ℝ, ∀ θ, t' θ = (θ : ℝ) ^ 2 / 2 + τ :=
  proposition_5_8 (convex_Icc (0 : ℝ) 1) (u := fun a θ => a * θ)
    (fun a => ⟨convex_Icc 0 1, fun x _ y _ b c _ _ _ => by
      simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩)
    (fun a => (continuous_const.mul continuous_id).continuousOn)
    (fun θ θ' => by nlinarith [sq_nonneg ((θ : ℝ) - θ')]) t'

end Borgers.IncentiveCompatibility
