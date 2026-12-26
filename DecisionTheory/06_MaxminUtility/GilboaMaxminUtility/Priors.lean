/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.Capacities
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Sets of probabilities and minimal expected values

Gilboa, *Theory of Decision under Uncertainty*, Section 18.2 (pp. 226-227).

A probability on the finite set `S` is a vector `p` with `IsProbVector p` (project
`05_ChoquetUtility`). `IsPriorSet C` says that `C` is a nonempty closed set of probabilities, as
footnote 123 of the book assumes, and `minExp C φ` is the minimal expected value of `φ` over `C`.

* The minimum is attained; for sets that are not closed it is the infimum of footnote 123.
* `minExp C` is monotone, positively homogeneous, additive for constants, superadditive and
  Lipschitz.
* A set and its convex hull, and a set and its closure, have the same value (pp. 227 and 231).
* A closed convex set is determined by its values (separating hyperplanes).
-/

namespace Gilboa.MaxminUtility

open Gilboa.ChoquetUtility

variable {S : Type*} [Fintype S]

/-- The expected value `∫ φ dp` of a function on the finite set `S`. -/
def priorMean (p φ : S → ℝ) : ℝ := ∑ s, p s * φ s

/-- A nonempty closed set of probabilities (Gilboa, p. 227 with footnote 123). -/
structure IsPriorSet (C : Set (S → ℝ)) : Prop where
  nonempty : C.Nonempty
  closed : IsClosed C
  prob : ∀ p ∈ C, IsProbVector p

/-- The minimal expected value `min_{p ∈ C} ∫ φ dp` (Gilboa, p. 227), defined as an infimum. -/
noncomputable def minExp (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ := sInf ((fun p => priorMean p φ) '' C)

/-! ### Expected values -/

theorem priorMean_add (p φ ψ : S → ℝ) :
    priorMean p (fun s => φ s + ψ s) = priorMean p φ + priorMean p ψ := by
  simp only [priorMean, mul_add, Finset.sum_add_distrib]

theorem priorMean_smul (p φ : S → ℝ) (c : ℝ) :
    priorMean p (fun s => c * φ s) = c * priorMean p φ := by
  simp only [priorMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem priorMean_const {p : S → ℝ} (hp : IsProbVector p) (c : ℝ) :
    priorMean p (fun _ => c) = c := by
  rw [priorMean, ← Finset.sum_mul, hp.total, one_mul]

theorem priorMean_affine {p : S → ℝ} (hp : IsProbVector p) (φ : S → ℝ) (a b : ℝ) :
    priorMean p (fun s => a * φ s + b) = a * priorMean p φ + b := by
  rw [priorMean_add p (fun s => a * φ s) fun _ => b, priorMean_smul, priorMean_const hp]

theorem priorMean_mono {p : S → ℝ} (hp : IsProbVector p) {φ ψ : S → ℝ} (h : ∀ s, φ s ≤ ψ s) :
    priorMean p φ ≤ priorMean p ψ :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hp.nonneg s)

theorem priorMean_sub (p φ ψ : S → ℝ) :
    priorMean p (fun s => φ s - ψ s) = priorMean p φ - priorMean p ψ := by
  simp only [priorMean, mul_sub, Finset.sum_sub_distrib]

/-- The expected value is affine in the probability. -/
theorem priorMean_combo (p q φ : S → ℝ) (a b : ℝ) :
    priorMean (a • p + b • q) φ = a * priorMean p φ + b * priorMean q φ := by
  simp only [priorMean, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem priorMean_continuous (φ : S → ℝ) : Continuous fun p => priorMean p φ := by
  unfold priorMean
  fun_prop

/-- The expected value of the indicator function of an event is its probability. -/
theorem priorMean_indicator [DecidableEq S] (p : S → ℝ) (A : Finset S) :
    priorMean p (fun s => if s ∈ A then 1 else 0) = probSet p A := by
  simp [priorMean, probSet]

/-- Every linear functional on functions on `S` is given by a vector of weights. -/
theorem exists_weights (f : (S → ℝ) →ₗ[ℝ] ℝ) : ∃ w : S → ℝ, ∀ x, f x = ∑ s, x s * w s := by
  classical
  exact ⟨fun s => f fun t => if s = t then 1 else 0, fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    rfl⟩

/-! ### Sets of probabilities -/

/-- The set of all probabilities is closed. -/
theorem isClosed_isProbVector : IsClosed {p : S → ℝ | IsProbVector p} := by
  have e : {p : S → ℝ | IsProbVector p} = (⋂ s, {p | 0 ≤ p s}) ∩ {p | ∑ s, p s = 1} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.nonneg, h.total⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- A mixture of probabilities is a probability. -/
theorem isProbVector_combo {p q : S → ℝ} (hp : IsProbVector p) (hq : IsProbVector q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsProbVector (a • p + b • q) := by
  refine ⟨fun s => add_nonneg (mul_nonneg ha (hp.nonneg s)) (mul_nonneg hb (hq.nonneg s)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.total, hq.total, mul_one, hab]

/-- The set of all probabilities is convex. -/
theorem convex_isProbVector : Convex ℝ {p : S → ℝ | IsProbVector p} :=
  fun _ hp _ hq _ _ ha hb hab => isProbVector_combo hp hq ha hb hab

/-- The values of a probability are at most one. -/
theorem isProbVector_le_one {p : S → ℝ} (hp : IsProbVector p) (s : S) : p s ≤ 1 :=
  (Finset.single_le_sum (fun t _ => hp.nonneg t) (Finset.mem_univ s)).trans_eq hp.total

theorem IsPriorSet.isCompact {C : Set (S → ℝ)} (h : IsPriorSet C) : IsCompact C := by
  classical
  exact (isCompact_Icc (a := fun _ : S => (0 : ℝ)) (b := fun _ => 1)).of_isClosed_subset h.closed
    fun p hp => ⟨(h.prob p hp).nonneg, isProbVector_le_one (h.prob p hp)⟩

/-- **The set of all probabilities** is a closed convex set of priors. -/
theorem allPriors_isPriorSet [Nonempty S] :
    IsPriorSet {p : S → ℝ | IsProbVector p} ∧ Convex ℝ {p : S → ℝ | IsProbVector p} := by
  classical
  refine ⟨⟨⟨Pi.single (Classical.arbitrary S) 1, fun s => ?_, ?_⟩, isClosed_isProbVector,
    fun p hp => hp⟩, convex_isProbVector⟩
  · rw [Pi.single_apply]
    split_ifs <;> norm_num
  · simp

/-- A single probability is a closed convex set of priors. -/
theorem singleton_isPriorSet {p : S → ℝ} (hp : IsProbVector p) :
    IsPriorSet {p} ∧ Convex ℝ {p} :=
  ⟨⟨⟨p, rfl⟩, isClosed_singleton, fun _ h => h ▸ hp⟩, convex_singleton p⟩

/-! ### The minimal expected value -/

theorem minExp_bddBelow {C : Set (S → ℝ)} (h : ∀ p ∈ C, IsProbVector p) (φ : S → ℝ) :
    BddBelow ((fun p => priorMean p φ) '' C) := by
  obtain ⟨m, hm⟩ := (Set.finite_range φ).bddBelow
  refine ⟨m, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have := priorMean_mono (h p hp) (φ := fun _ => m) (ψ := φ) fun s => hm ⟨s, rfl⟩
  rwa [priorMean_const (h p hp)] at this

theorem minExp_le {C : Set (S → ℝ)} (h : ∀ p ∈ C, IsProbVector p) (φ : S → ℝ) {p : S → ℝ}
    (hp : p ∈ C) : minExp C φ ≤ priorMean p φ :=
  csInf_le (minExp_bddBelow h φ) ⟨p, hp, rfl⟩

theorem le_minExp {C : Set (S → ℝ)} (h : C.Nonempty) {φ : S → ℝ} {c : ℝ}
    (hc : ∀ p ∈ C, c ≤ priorMean p φ) : c ≤ minExp C φ := by
  refine le_csInf (h.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hc p hp

/-- **The minimum in (25) is attained** (Gilboa, p. 227, footnote 123). -/
theorem claim_18_2_min_attained {C : Set (S → ℝ)} (h : IsPriorSet C) (φ : S → ℝ) :
    IsLeast ((fun p => priorMean p φ) '' C) (minExp C φ) := by
  have h1 : IsCompact ((fun p => priorMean p φ) '' C) :=
    h.isCompact.image (priorMean_continuous φ)
  exact ⟨h1.sInf_mem (h.nonempty.image _), fun _ hx => csInf_le (minExp_bddBelow h.prob φ) hx⟩

theorem IsPriorSet.exists_minimizer {C : Set (S → ℝ)} (h : IsPriorSet C) (φ : S → ℝ) :
    ∃ p ∈ C, priorMean p φ = minExp C φ := (claim_18_2_min_attained h φ).1

theorem minExp_singleton (p φ : S → ℝ) : minExp {p} φ = priorMean p φ := by
  rw [minExp, Set.image_singleton, csInf_singleton]

theorem minExp_const {C : Set (S → ℝ)} (h : IsPriorSet C) (c : ℝ) : minExp C (fun _ => c) = c := by
  obtain ⟨p, hp, e⟩ := h.exists_minimizer fun _ => c
  rw [← e, priorMean_const (h.prob p hp)]

theorem minExp_mono {C : Set (S → ℝ)} (h : IsPriorSet C) {φ ψ : S → ℝ} (hφ : ∀ s, φ s ≤ ψ s) :
    minExp C φ ≤ minExp C ψ :=
  le_minExp h.nonempty fun p hp =>
    (minExp_le h.prob φ hp).trans (priorMean_mono (h.prob p hp) hφ)

theorem minExp_affine {C : Set (S → ℝ)} (h : IsPriorSet C) (φ : S → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : minExp C (fun s => a * φ s + b) = a * minExp C φ + b := by
  refine le_antisymm ?_ (le_minExp h.nonempty fun p hp => ?_)
  · obtain ⟨p, hp, e⟩ := h.exists_minimizer φ
    rw [← e, ← priorMean_affine (h.prob p hp)]
    exact minExp_le h.prob _ hp
  · rw [priorMean_affine (h.prob p hp)]
    exact add_le_add (mul_le_mul_of_nonneg_left (minExp_le h.prob φ hp) ha) le_rfl

theorem minExp_add_const {C : Set (S → ℝ)} (h : IsPriorSet C) (φ : S → ℝ) (b : ℝ) :
    minExp C (fun s => φ s + b) = minExp C φ + b := by
  have := minExp_affine h φ zero_le_one b
  simpa only [one_mul] using this

theorem minExp_smul {C : Set (S → ℝ)} (h : IsPriorSet C) (φ : S → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    minExp C (fun s => a * φ s) = a * minExp C φ := by
  have := minExp_affine h φ ha 0
  simpa only [add_zero] using this

/-- The minimal expected value is superadditive: hedging can only help. -/
theorem minExp_superadditive {C : Set (S → ℝ)} (h : IsPriorSet C) (φ ψ : S → ℝ) :
    minExp C φ + minExp C ψ ≤ minExp C fun s => φ s + ψ s :=
  le_minExp h.nonempty fun p hp => by
    rw [priorMean_add]
    exact add_le_add (minExp_le h.prob φ hp) (minExp_le h.prob ψ hp)

theorem minExp_lipschitz {C : Set (S → ℝ)} (h : IsPriorSet C) (φ ψ : S → ℝ) {d : ℝ}
    (hd : ∀ s, |φ s - ψ s| ≤ d) : |minExp C φ - minExp C ψ| ≤ d := by
  have h1 := minExp_mono h (φ := φ) (ψ := fun s => ψ s + d)
    fun s => by linarith [(abs_le.1 (hd s)).2]
  have h2 := minExp_mono h (φ := ψ) (ψ := fun s => φ s + d)
    fun s => by linarith [(abs_le.1 (hd s)).1]
  rw [minExp_add_const h] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem minExp_continuous {C : Set (S → ℝ)} (h : IsPriorSet C) : Continuous (minExp C) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun φ ψ => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact minExp_lipschitz h φ ψ fun s => by
    simpa [Real.dist_eq] using dist_le_pi_dist φ ψ s

/-- A larger set of priors has smaller values. -/
theorem minExp_anti {C D : Set (S → ℝ)} (hC : C.Nonempty) (hD : ∀ p ∈ D, IsProbVector p)
    (h : C ⊆ D) (φ : S → ℝ) : minExp D φ ≤ minExp C φ :=
  le_minExp hC fun _ hp => minExp_le hD φ (h hp)

/-! ### Convex hull and closure -/

/-- **A set of priors and its convex hull have the same values** (Gilboa, pp. 227 and 231), for
every nonempty set of probabilities, closed or not. -/
theorem claim_18_2_convex_hull {C : Set (S → ℝ)} (hC : C.Nonempty)
    (h : ∀ p ∈ C, IsProbVector p) (φ : S → ℝ) : minExp (convexHull ℝ C) φ = minExp C φ := by
  have hconv : Convex ℝ {p : S → ℝ | IsProbVector p ∧ minExp C φ ≤ priorMean p φ} := by
    rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
    rw [priorMean_combo]
    have h1 := mul_le_mul_of_nonneg_left hp' ha
    have h2 := mul_le_mul_of_nonneg_left hq' hb
    have h3 : minExp C φ = a * minExp C φ + b * minExp C φ := by rw [← add_mul, hab, one_mul]
    linarith
  have hsub : convexHull ℝ C ⊆ {p : S → ℝ | IsProbVector p ∧ minExp C φ ≤ priorMean p φ} :=
    convexHull_min (fun p hp => ⟨h p hp, minExp_le h φ hp⟩) hconv
  exact le_antisymm (minExp_anti hC (fun p hp => (hsub hp).1) (subset_convexHull ℝ C) φ)
    (le_minExp (hC.mono (subset_convexHull ℝ C)) fun p hp => (hsub hp).2)

/-- **The infimum over a set that is not closed** is the minimum over its closure
(Gilboa, p. 227, footnote 123). -/
theorem footnote_123 {C : Set (S → ℝ)} (hC : C.Nonempty) (h : ∀ p ∈ C, IsProbVector p) :
    IsPriorSet (closure C) ∧ ∀ φ, minExp (closure C) φ = minExp C φ := by
  have h1 : closure C ⊆ {p | IsProbVector p} :=
    closure_minimal h isClosed_isProbVector
  refine ⟨⟨hC.closure, isClosed_closure, h1⟩, fun φ => ?_⟩
  refine le_antisymm (minExp_anti hC h1 subset_closure φ) (le_minExp hC.closure fun p hp => ?_)
  exact closure_minimal (fun q hq => minExp_le h φ hq)
    (isClosed_le continuous_const (priorMean_continuous φ)) hp

omit [Fintype S] in
/-- The convex hull of a compact set in `ℝⁿ` is compact (by Carathéodory's theorem). -/
theorem isCompact_convexHull_of_compact [Finite S] {Q : Set (S → ℝ)} (hQ : IsCompact Q) :
    IsCompact (convexHull ℝ Q) := by
  have := Fintype.ofFinite S
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  let N := Fintype.card S + 1
  let F : (Fin N → ℝ) × (Fin N → S → ℝ) → S → ℝ := fun p => ∑ i, p.1 i • p.2 i
  have hF : Continuous F := by fun_prop
  let W : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hW : IsCompact W := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := 1)) ?_ ?_
    · have h1 : W = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
        ext w
        simp [W]
      rw [h1]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · intro w hw
      refine ⟨hw.1, fun i => ?_⟩
      change w i ≤ 1
      rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hK : IsCompact (W ×ˢ Set.univ.pi fun _ : Fin N => Q) :=
    hW.prod (isCompact_univ_pi fun _ => hQ)
  have h : convexHull ℝ Q = F '' (W ×ˢ Set.univ.pi fun _ : Fin N => Q) := by
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨κ, _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card κ ≤ Fintype.card (Fin N) := by
        rw [Fintype.card_fin]
        refine hind.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
        exact (Submodule.finrank_le _).trans (by simp)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have hout : ∀ i ∉ Set.range e, Function.extend e w 0 i = 0 := fun i hi =>
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => q), ⟨⟨fun i => ?_, ?_⟩,
        fun i _ => ?_⟩, ?_⟩
      · by_cases hi : i ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hi
          exact (hw a).le.trans_eq (e.injective.extend_apply w 0 a).symm
        · exact (hout i hi).ge
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w _ hout
          fun a => (e.injective.extend_apply w 0 a).symm).symm
      · by_cases hi : i ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hi
          change Function.extend e z (fun _ => q) (e a) ∈ Q
          rw [e.injective.extend_apply]
          exact hz ⟨a, rfl⟩
        · change Function.extend e z (fun _ => q) i ∈ Q
          rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩]
          exact hq
      · rw [← hsum]
        refine (Fintype.sum_of_injective e e.injective (fun a => w a • z a) _ (fun i hi => ?_)
          fun a => ?_).symm
        · simp only [hout i hi, zero_smul]
        · simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ Q).sum_mem (fun i _ => h0 i) h1
        fun i _ => subset_convexHull ℝ Q (hz i trivial)
  rw [h]
  exact hK.image hF

/-- The convex hull of a closed set of priors is a closed convex set of priors, so in (25) the set
may be taken closed and convex (Gilboa, p. 227). -/
theorem claim_18_2_convex_hull_closed {C : Set (S → ℝ)} (h : IsPriorSet C) :
    IsPriorSet (convexHull ℝ C) ∧ Convex ℝ (convexHull ℝ C) ∧
      ∀ φ, minExp (convexHull ℝ C) φ = minExp C φ := by
  refine ⟨⟨h.nonempty.mono (subset_convexHull ℝ C),
    (isCompact_convexHull_of_compact h.isCompact).isClosed, ?_⟩,
    convex_convexHull ℝ C, claim_18_2_convex_hull h.nonempty h.prob⟩
  exact fun p hp => convexHull_min h.prob convex_isProbVector hp

/-! ### A closed convex set is determined by its values -/

/-- A point outside a closed convex set has a smaller expected value than all points of the set,
for some function. -/
theorem exists_separating {C : Set (S → ℝ)} (hc : IsClosed C) (hC : Convex ℝ C) {q : S → ℝ}
    (hq : q ∉ C) : ∃ (φ : S → ℝ) (c : ℝ), priorMean q φ < c ∧ ∀ p ∈ C, c < priorMean p φ := by
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_point_closed hC hc hq
  obtain ⟨w, hw⟩ := exists_weights f.toLinearMap
  have e : ∀ x, f x = priorMean x w := hw
  exact ⟨w, c, by rwa [← e], fun p hp => by rw [← e]; exact h2 p hp⟩

/-- **Membership in a closed convex set of priors** in terms of its values. -/
theorem mem_iff_minExp_le {C : Set (S → ℝ)} (h : IsPriorSet C) (hC : Convex ℝ C) {q : S → ℝ} :
    q ∈ C ↔ ∀ φ, minExp C φ ≤ priorMean q φ := by
  refine ⟨fun hq φ => minExp_le h.prob φ hq, fun hq => ?_⟩
  by_contra hn
  obtain ⟨φ, c, h1, h2⟩ := exists_separating h.closed hC hn
  exact absurd (h1.trans_le (le_minExp h.nonempty fun p hp => (h2 p hp).le)) (not_lt.2 (hq φ))

/-- One closed convex set contains another one if and only if its values are smaller. -/
theorem subset_iff_minExp_le {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hD : IsPriorSet D)
    (hD' : Convex ℝ D) : C ⊆ D ↔ ∀ φ, minExp D φ ≤ minExp C φ :=
  ⟨fun h φ => minExp_anti hC.nonempty hD.prob h φ, fun h _ hp =>
    (mem_iff_minExp_le hD hD').2 fun φ => (h φ).trans (minExp_le hC.prob φ hp)⟩

/-- **Closed convex sets of priors with the same values are equal.** -/
theorem eq_of_minExp_eq {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hC' : Convex ℝ C)
    (hD : IsPriorSet D) (hD' : Convex ℝ D) (h : ∀ φ, minExp C φ = minExp D φ) : C = D :=
  Set.Subset.antisymm ((subset_iff_minExp_le hC hD hD').2 fun φ => (h φ).ge)
    ((subset_iff_minExp_le hD hC hC').2 fun φ => (h φ).le)

/-- Two closed sets of priors have the same values if and only if they have the same convex hull
(Gilboa, p. 231: a set of priors is observationally equivalent to its convex hull). -/
theorem claim_18_4_same_hull {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hD : IsPriorSet D) :
    (∀ φ, minExp C φ = minExp D φ) ↔ convexHull ℝ C = convexHull ℝ D := by
  obtain ⟨c1, c2, c3⟩ := claim_18_2_convex_hull_closed hC
  obtain ⟨d1, d2, d3⟩ := claim_18_2_convex_hull_closed hD
  exact ⟨fun h => eq_of_minExp_eq c1 c2 d1 d2 fun φ => by rw [c3, d3, h],
    fun h φ => by rw [← c3, h, d3]⟩

end Gilboa.MaxminUtility
