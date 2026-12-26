import GilboaChoquetUtility.Capacities
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Cone.Extension
import GilboaChoquetUtility.Comonotonicity
import TopkisConvexGames.CoreGreedy
import GilboaChoquetUtility.SchmeidlerTheorem
import GilboaChoquetUtility.CertaintyEquivalents
import GilboaChoquetUtility.EventsHedging
import TopkisConvexGames.CoreBasics
import Mathlib.Data.EReal.Operations
import ChoiceUnderUncertainty.EmpiricalCritiques
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Superlinear functionals are minimal expected values

The analytic part of Theorem 9 (Gilboa, *Theory of Decision under Uncertainty*, p. 229), which the
book only cites from Gilboa and Schmeidler (1989). A functional on functions on the finite set `S`
that is monotone, positively homogeneous, superadditive and normalized on the constants `1` and
`-1` is the minimal expected value over a closed convex set of probabilities, and conversely.
The set consists of the probabilities whose expected values are never below the functional. At
every function some of them attains it, by the theorem of Hahn and Banach.
-/

namespace Gilboa.MaxminUtility

open Gilboa.ChoquetUtility

variable {S : Type*} [Fintype S]

/-- A **normalized superlinear functional** on functions on `S`. -/
structure IsSuperlinear (J : (S → ℝ) → ℝ) : Prop where
  mono : ∀ φ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → J φ ≤ J ψ
  smul : ∀ (a : ℝ) (φ : S → ℝ), 0 < a → J (a • φ) = a * J φ
  add : ∀ φ ψ : S → ℝ, J φ + J ψ ≤ J (φ + ψ)
  one : J (fun _ => 1) = 1
  neg_one : J (fun _ => -1) = -1

omit [Fintype S] in
theorem IsSuperlinear.zero {J : (S → ℝ) → ℝ} (h : IsSuperlinear J) : J 0 = 0 := by
  have := h.smul 2 0 two_pos
  rw [smul_zero] at this
  linarith

/-- The set of priors of a functional: the probabilities whose expected values are never below
the functional. -/
def priorsOf (J : (S → ℝ) → ℝ) : Set (S → ℝ) :=
  {p | IsProbVector p ∧ ∀ φ, J φ ≤ priorMean p φ}

/-- A supporting probability exists at every function (Hahn-Banach). -/
theorem IsSuperlinear.exists_prior {J : (S → ℝ) → ℝ} (h : IsSuperlinear J) (φ₀ : S → ℝ) :
    ∃ p ∈ priorsOf J, priorMean p φ₀ = J φ₀ := by
  classical
  -- a linear functional `g ≥ J` with equality at `φ₀`
  obtain ⟨g, hg, hg0⟩ : ∃ g : (S → ℝ) →ₗ[ℝ] ℝ, (∀ φ, J φ ≤ g φ) ∧ g φ₀ = J φ₀ := by
    let N : (S → ℝ) → ℝ := fun φ => -J (-φ)
    have hN1 : ∀ c : ℝ, 0 < c → ∀ φ, N (c • φ) = c * N φ := fun c hc φ => by
      simp only [N]
      rw [← smul_neg, h.smul c _ hc]
      ring
    have hN2 : ∀ φ ψ, N (φ + ψ) ≤ N φ + N ψ := fun φ ψ => by
      simp only [N]
      have := h.add (-φ) (-ψ)
      rw [neg_add]
      linarith
    have hback : ∀ g : (S → ℝ) →ₗ[ℝ] ℝ, (∀ φ, g φ ≤ N φ) → ∀ φ, J φ ≤ g φ := fun g hg φ => by
      have := hg (-φ)
      simp only [N, neg_neg, map_neg] at this
      linarith
    by_cases h0 : φ₀ = 0
    · obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (⊥ : (S → ℝ) →ₗ.[ℝ] ℝ) N hN1 hN2
        fun x => by
          have hx : (x : S → ℝ) = 0 := (Submodule.mem_bot ℝ).1 x.2
          have hx' : x = 0 := Subtype.ext hx
          rw [hx', LinearPMap.map_zero]
          simp [N, h.zero]
      refine ⟨g, hback g hg, ?_⟩
      rw [h0, map_zero, h.zero]
    · obtain ⟨g, hg1, hg⟩ := exists_extension_of_le_sublinear
        (LinearPMap.mkSpanSingleton φ₀ (J φ₀) h0) N hN1 hN2 fun x => by
          obtain ⟨x, hx⟩ := x
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
          rw [LinearPMap.mkSpanSingleton'_apply]
          simp only [N, smul_eq_mul, RingHom.id_apply]
          rcases lt_trichotomy t 0 with ht | rfl | ht
          · rw [← neg_smul, h.smul (-t) _ (neg_pos.2 ht)]
            linarith
          · simp [h.zero]
          · have h1 := h.add (t • φ₀) (-(t • φ₀))
            rw [add_neg_cancel, h.zero, h.smul t _ ht] at h1
            linarith
      refine ⟨g, hback g hg, ?_⟩
      have h1 := hg1 ⟨φ₀, Submodule.mem_span_singleton_self φ₀⟩
      rwa [LinearPMap.mkSpanSingleton_apply] at h1
  obtain ⟨w, hw⟩ := exists_weights g
  have e : ∀ φ, g φ = priorMean w φ := fun φ => by
    rw [hw, priorMean]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  refine ⟨w, ⟨⟨fun s => ?_, le_antisymm ?_ ?_⟩, fun φ => by rw [← e]; exact hg φ⟩,
    by rw [← e, hg0]⟩
  · have h1 := (h.mono 0 (Pi.single s 1) fun t => by
      rw [Pi.single_apply, Pi.zero_apply]
      split_ifs <;> norm_num).trans (hg _)
    rw [h.zero, hw] at h1
    simpa [Pi.single_apply] using h1
  · have h1 := hg fun _ => -1
    rw [h.neg_one, hw] at h1
    simp only [neg_mul, one_mul, Finset.sum_neg_distrib] at h1
    linarith
  · have h1 := hg fun _ => 1
    rw [h.one, hw] at h1
    simpa using h1

/-- **A normalized superlinear functional is a minimal expected value** over a closed convex set
of probabilities. -/
theorem IsSuperlinear.eq_minExp {J : (S → ℝ) → ℝ} (h : IsSuperlinear J) :
    IsPriorSet (priorsOf J) ∧ Convex ℝ (priorsOf J) ∧ ∀ φ, J φ = minExp (priorsOf J) φ := by
  have hne : (priorsOf J).Nonempty := by
    obtain ⟨p, hp, -⟩ := h.exists_prior 0
    exact ⟨p, hp⟩
  have hprob : ∀ p ∈ priorsOf J, IsProbVector p := fun p hp => hp.1
  have e : priorsOf J = {p | IsProbVector p} ∩ ⋂ φ, {p | J φ ≤ priorMean p φ} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  refine ⟨⟨hne, ?_, hprob⟩, ?_, fun φ => le_antisymm (le_minExp hne fun p hp => hp.2 φ) ?_⟩
  · rw [e]
    exact isClosed_isProbVector.inter
      (isClosed_iInter fun φ => isClosed_le continuous_const (priorMean_continuous φ))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, fun φ => ?_⟩
    rw [priorMean_combo]
    have h1 := mul_le_mul_of_nonneg_left (hp' φ) ha
    have h2 := mul_le_mul_of_nonneg_left (hq' φ) hb
    have h3 : J φ = a * J φ + b * J φ := by rw [← add_mul, hab, one_mul]
    linarith
  · obtain ⟨p, hp, hpe⟩ := h.exists_prior φ
    rw [← hpe]
    exact minExp_le hprob φ hp

/-- Every minimal expected value is a normalized superlinear functional. -/
theorem minExp_isSuperlinear {C : Set (S → ℝ)} (h : IsPriorSet C) : IsSuperlinear (minExp C) :=
  ⟨fun _ _ => minExp_mono h, fun _ φ ha => minExp_smul h φ ha.le, minExp_superadditive h,
    minExp_const h 1, minExp_const h (-1)⟩

/-- **Superlinear functionals and closed convex sets of priors correspond to each other**: the
functional is normalized and superlinear iff it is the minimal expected value over a closed convex
set of priors, and this set is unique. -/
theorem superlinear_iff_existsUnique {J : (S → ℝ) → ℝ} : IsSuperlinear J ↔
    ∃! C : Set (S → ℝ), (IsPriorSet C ∧ Convex ℝ C) ∧ ∀ φ, J φ = minExp C φ := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h.eq_minExp
    exact ⟨_, ⟨⟨h1, h2⟩, h3⟩, fun D ⟨⟨d1, d2⟩, d3⟩ =>
      eq_of_minExp_eq d1 d2 h1 h2 fun φ => by rw [← d3, h3]⟩
  · rintro ⟨C, ⟨⟨h1, -⟩, h3⟩, -⟩
    rw [show J = minExp C from funext h3]
    exact minExp_isSuperlinear h1

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Convex games and the core

Gilboa, *Theory of Decision under Uncertainty*, Section 18.1 (pp. 225-226).

* Convexity of a set function is equivalent to increasing marginal contributions of coalitions.
* `priorCore v` is the core of a non-additive probability `v`, the set of probabilities `p` with
  `p(A) ≥ v(A)` for all events `A`. For a capacity it is the core of the game `v` in the sense of
  `Supermodularity/08_ConvexGames`.
* Shapley: a convex game has a nonempty core.
* Schmeidler (1986): `v` is convex iff its core is nonempty and the Choquet integral of every
  function is its minimal expected value over the core. This is stated for games with `v(∅) = 0`,
  whose core may contain vectors with negative components, and for capacities.
* For a concave `v` the Choquet integral is a maximum over the probabilities below `v` (p. 228).
-/

namespace Gilboa.MaxminUtility

open Gilboa.ChoquetUtility Topkis.ConvexGames

variable {S : Type*}

/-- **Convexity as increasing marginal contributions** (Gilboa, p. 225): `v(A) + v(B) ≤ v(A ∪ B) +
v(A ∩ B)` for all events iff `v(T ∪ W) - v(T) ≥ v(R ∪ W) - v(R)` whenever `R ⊆ T` and `W` is
disjoint from `T`. -/
theorem claim_18_1_marginal [DecidableEq S] {v : Finset S → ℝ} :
    (∀ A B : Finset S, v A + v B ≤ v (A ∪ B) + v (A ∩ B)) ↔
      ∀ W R T : Finset S, R ⊆ T → Disjoint W T → v (R ∪ W) - v R ≤ v (T ∪ W) - v T := by
  constructor
  · intro h W R T hRT hWT
    have h1 := h T (R ∪ W)
    have e1 : T ∪ (R ∪ W) = T ∪ W := by
      rw [← Finset.union_assoc, Finset.union_eq_left.2 hRT]
    have e2 : T ∩ (R ∪ W) = R := by
      rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.2 hRT,
        Finset.disjoint_iff_inter_eq_empty.1 hWT.symm, Finset.union_empty]
    rw [e1, e2] at h1
    linarith
  · intro h A B
    have h1 := h (B \ A) (A ∩ B) A Finset.inter_subset_left Finset.sdiff_disjoint
    have e1 : A ∩ B ∪ B \ A = B := by
      ext s
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [e1, Finset.union_sdiff_self_eq_union] at h1
    linarith

/-- Convex games in the sense of Topkis are the set functions with `v(∅) = 0` that satisfy the
inequality of p. 225. -/
theorem isConvexGame_iff [DecidableEq S] {v : Finset S → ℝ} : IsConvexGame v ↔
    v ∅ = 0 ∧ ∀ A B : Finset S, v A + v B ≤ v (A ∪ B) + v (A ∩ B) :=
  ⟨fun h => ⟨h.empty, convexGame_union_inter h⟩, fun h => ⟨h.1, fun A _ B _ => h.2 A B⟩⟩

variable [Fintype S]

/-- The **core** of a non-additive probability (Gilboa, p. 225): the probabilities `p` with
`p(A) ≥ v(A)` for every event `A`. -/
def priorCore (v : Finset S → ℝ) : Set (S → ℝ) :=
  {p | IsProbVector p ∧ ∀ A : Finset S, v A ≤ probSet p A}

/-- For a capacity the core is the core of the game: nonnegativity follows from `v ≥ 0`, and
`p(S) = v(S)` is `p(S) = 1`. -/
theorem priorCore_eq_core {v : Finset S → ℝ} (h : IsCapacity v) : priorCore v = core v := by
  ext p
  rw [mem_core, h.univ]
  refine ⟨fun hp => ⟨hp.1.total, hp.2⟩, fun hp => ⟨⟨fun s => ?_, hp.1⟩, hp.2⟩⟩
  have := hp.2 {s}
  rw [Finset.sum_singleton] at this
  exact (h.mem_Icc {s}).1.trans this

theorem priorCore_isPriorSet {v : Finset S → ℝ} (h : (priorCore v).Nonempty) :
    IsPriorSet (priorCore v) := by
  refine ⟨h, ?_, fun p hp => hp.1⟩
  have e : priorCore v = {p | IsProbVector p} ∩ ⋂ A : Finset S, {p | v A ≤ probSet p A} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [e]
  refine isClosed_isProbVector.inter (isClosed_iInter fun A => isClosed_le continuous_const ?_)
  unfold probSet
  fun_prop

theorem priorCore_convex (v : Finset S → ℝ) : Convex ℝ (priorCore v) := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
  refine ⟨isProbVector_combo hp hq ha hb hab, fun A => ?_⟩
  have e : probSet (a • p + b • q) A = a * probSet p A + b * probSet q A := by
    simp only [probSet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hp' A) ha
  have h2 := mul_le_mul_of_nonneg_left (hq' A) hb
  have h3 : v A = a * v A + b * v A := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Shapley: a convex game has a nonempty core** (Gilboa, p. 225). -/
theorem claim_18_1_shapley [DecidableEq S] {v : Finset S → ℝ} (h : IsConvexGame v) :
    (core v).Nonempty := theorem_5_2_1_b h

/-- The Choquet integral of the sum of two indicator functions. -/
theorem choquet_two_indicators [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0)
    (A B : Finset S) : choquet v (fun s => (if s ∈ A then 1 else 0) + if s ∈ B then 1 else 0) =
      v (A ∪ B) + v (A ∩ B) := by
  have e : (fun s => (if s ∈ A then (1 : ℝ) else 0) + if s ∈ B then 1 else 0) =
      fun s => (if s ∈ A ∪ B then 1 else 0) + if s ∈ A ∩ B then 1 else 0 := by
    funext s
    by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B <;> simp [h1, h2]
  have hc : Comonotonic (fun s => if s ∈ A ∪ B then (1 : ℝ) else 0)
      fun s => if s ∈ A ∩ B then (1 : ℝ) else 0 := by
    rintro ⟨s, t, h1, h2⟩
    by_cases ht : t ∈ A ∩ B
    · have : t ∈ A ∪ B := Finset.mem_union_left _ (Finset.mem_inter.1 ht).1
      simp only [this, ↓reduceIte] at h1
      split_ifs at h1 <;> norm_num at h1
    · simp only [ht, ↓reduceIte] at h2
      split_ifs at h2 <;> norm_num at h2
  rw [e, claim_16_3_comonotonic_additive h0 hc, choquet_indicator h0, choquet_indicator h0]

/-- The Choquet integral with respect to a convex game is the least total weight over the core. -/
theorem choquet_isLeast_core [DecidableEq S] {v : Finset S → ℝ} (h : IsConvexGame v)
    (φ : S → ℝ) : IsLeast ((fun p => priorMean p φ) '' core v) (choquet v φ) := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm φ
  rw [choquet_eq_greedy h.empty hπ]
  refine ⟨⟨_, theorem_5_2_1_a h π, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 := core_weighted_max h.empty (r := fun s => -φ s) (π := π)
    (fun i j hij => neg_le_neg (hπ hij)) hp
  simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h1
  exact h1

/-- **Schmeidler (1986)** (Gilboa, p. 226), for games with `v(∅) = 0`: `v` is convex if and only if
its core is nonempty and `∫ φ dv = min_{p ∈ Core(v)} ∫ φ dp` for every `φ : S → ℝ`. -/
theorem claim_18_1_schmeidler_game [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) :
    IsConvexGame v ↔ (core v).Nonempty ∧
      ∀ φ, IsLeast ((fun p => priorMean p φ) '' core v) (choquet v φ) := by
  refine ⟨fun h => ⟨claim_18_1_shapley h, choquet_isLeast_core h⟩, fun ⟨_, h⟩ => ?_⟩
  refine isConvexGame_iff.2 ⟨h0, fun A B => ?_⟩
  obtain ⟨p, hp, e⟩ := (h fun s => (if s ∈ A then 1 else 0) + if s ∈ B then 1 else 0).1
  dsimp only at e
  rw [choquet_two_indicators h0, priorMean_add p (fun s => if s ∈ A then 1 else 0)
    fun s => if s ∈ B then 1 else 0, priorMean_indicator, priorMean_indicator] at e
  rw [← e]
  exact add_le_add ((mem_core.1 hp).2 A) ((mem_core.1 hp).2 B)

/-- **Schmeidler (1986)** (Gilboa, p. 226), for a non-additive probability: `v` is convex if and
only if (i) its core is nonempty and (ii) the Choquet integral of every `φ : S → ℝ` is the minimal
expected value of `φ` over the core. -/
theorem claim_18_1_schmeidler [DecidableEq S] {v : Finset S → ℝ} (hv : IsCapacity v) :
    IsConvexGame v ↔ (priorCore v).Nonempty ∧ ∀ φ, choquet v φ = minExp (priorCore v) φ := by
  rw [claim_18_1_schmeidler_game hv.empty, ← priorCore_eq_core hv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ => (h2 φ).csInf_eq.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ => by
      rw [h2]
      exact claim_18_2_min_attained (priorCore_isPriorSet h1) φ⟩

/-! ### Concave set functions -/

/-- The Choquet integral is odd in the set function. -/
theorem choquet_neg_set {v : Finset S → ℝ} (h0 : v ∅ = 0) (φ : S → ℝ) :
    choquet (fun A => -v A) φ = -choquet v φ := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm φ
  rw [choquet_eq_greedy h0 hπ, choquet_eq_greedy (by simp [h0]) hπ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [greedy]
  ring

/-- **Concave non-additive probabilities** (Gilboa, p. 228): if `v(A ∪ B) + v(A ∩ B) ≤ v(A) + v(B)`
for all events, the Choquet integral is the maximal expected value over the probabilities that are
nowhere above `v`. -/
theorem claim_18_2_concave [DecidableEq S] {v : Finset S → ℝ} (hv : IsCapacity v)
    (h : ∀ A B : Finset S, v (A ∪ B) + v (A ∩ B) ≤ v A + v B) (φ : S → ℝ) :
    IsGreatest ((fun p => priorMean p φ) '' {p | IsProbVector p ∧ ∀ A, probSet p A ≤ v A})
      (choquet v φ) := by
  have h1 : IsConvexGame fun A => -v A :=
    isConvexGame_iff.2 ⟨by simp [hv.empty], fun A B => by linarith [h A B]⟩
  have h2 := choquet_isLeast_core h1 φ
  rw [choquet_neg_set hv.empty] at h2
  have hneg : ∀ p : S → ℝ, priorMean (-p) φ = -priorMean p φ := fun p => by
    simp [priorMean]
  constructor
  · obtain ⟨q, hq, e⟩ := h2.1
    rw [mem_core] at hq
    have hq2 : ∀ A : Finset S, probSet (-q) A ≤ v A := fun A => by
      have := hq.2 A
      simp only [probSet, Pi.neg_apply, Finset.sum_neg_distrib]
      linarith
    have hq1 : ∑ s, (-q) s = 1 := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, hq.1, hv.univ, neg_neg]
    refine ⟨-q, ⟨⟨fun s => ?_, hq1⟩, hq2⟩, ?_⟩
    · have h3 := hq2 (Finset.univ.erase s)
      have h4 := (hv.mem_Icc (Finset.univ.erase s)).2
      have h5 := Finset.add_sum_erase Finset.univ (-q) (Finset.mem_univ s)
      rw [probSet] at h3
      linarith
    · dsimp only at e ⊢
      rw [hneg, e, neg_neg]
  · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    have h3 : -p ∈ core fun A => -v A := by
      rw [mem_core]
      refine ⟨by simp only [Pi.neg_apply, Finset.sum_neg_distrib, hp.total, hv.univ],
        fun A => ?_⟩
      have := hp' A
      simp only [probSet] at this
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      linarith
    have h4 := h2.2 ⟨-p, h3, rfl⟩
    dsimp only at h4 ⊢
    rw [hneg] at h4
    linarith

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The axioms of maxmin expected utility and their necessity

Gilboa, *Theory of Decision under Uncertainty*, Section 18.3 (pp. 228-229) and formula (25)
(p. 227). Acts and the axioms AA1, AA2, AA4 and AA5 are those of project `05_ChoquetUtility`.

* `CIndependence`, `UncertaintyAversion` and the six axioms of Theorem 9 (`MaxminAxioms`).
* `maxminValue C u f` is `J_{u,C}(f)`, and `IsMaxminRep C u R` is the representation of Theorem 9:
  `C` is a nonempty closed convex set of probabilities and `u` is not constant.
* The axioms are necessary, and every such `C` and `u` give a preference that satisfies them.
* Both new axioms are weaker than Independence; the axioms of Theorem 8 imply C-Independence.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-! ### Axioms -/

/-- **C-Independence** (Gilboa, p. 229): Independence for mixtures with constant acts `h`. -/
def CIndependence (R : Act S X → Act S X → Prop) : Prop :=
  ∀ (f g : Act S X) (P : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
    (R f g ↔ R (Mix a f (constAct S P)) (Mix a g (constAct S P)))

/-- **Uncertainty Aversion** (Gilboa, p. 229): if `f ∼ g`, then `a f + (1 - a) g ≽ f` for every
`a ∈ (0, 1)`. -/
def UncertaintyAversion (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g : Act S X, IndiffPart R f g → ∀ a : Weight, 0 < a.val → a.val < 1 → R (Mix a f g) f

/-- The weight one half. -/
noncomputable def halfWeight : Weight := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Uncertainty Aversion for `a = 1/2` only (Gilboa, p. 229, footnote 124). -/
def HalfUncertaintyAversion (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g : Act S X, IndiffPart R f g → R (Mix halfWeight f g) f

/-- The axioms of Theorem 9 (Gilboa, p. 229). -/
structure MaxminAxioms (R : Act S X → Act S X → Prop) : Prop where
  weakOrder : ActWeakOrder R
  continuity : ActContinuity R
  cIndependence : CIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R
  uncertaintyAversion : UncertaintyAversion R

variable {R : Act S X → Act S X → Prop}

theorem halfWeight_pos : 0 < halfWeight.val ∧ halfWeight.val < 1 := by
  norm_num [halfWeight]

theorem UncertaintyAversion.half (h : UncertaintyAversion R) : HalfUncertaintyAversion R :=
  fun f g hfg => h f g hfg halfWeight halfWeight_pos.1 halfWeight_pos.2

/-- Independence implies C-Independence (Gilboa, p. 228). -/
theorem claim_18_3_independence_cIndependence (h : ActIndependence R) : CIndependence R :=
  fun f g P => h f g (constAct S P)

/-- **Uncertainty Aversion is a weak version of Independence** (Gilboa, p. 229): Independence
requires `a f + (1 - a) g ∼ f` whenever `f ∼ g`. -/
theorem claim_18_3_independence_aversion (h1 : ActWeakOrder R) (h3 : ActIndependence R) :
    (∀ f g : Act S X, IndiffPart R f g → ∀ a : Weight, 0 < a.val → a.val < 1 →
      IndiffPart R (Mix a f g) f) ∧ UncertaintyAversion R := by
  have key : ∀ f g : Act S X, IndiffPart R f g → ∀ a : Weight, 0 < a.val → a.val < 1 →
      IndiffPart R (Mix a f g) f := by
    intro f g hfg a h0 ha
    have e1 := (h3 f g g a h0 ha).1 hfg.1
    have e2 := (h3 g f g a h0 ha).1 hfg.2
    rw [mix_self] at e1 e2
    exact ⟨h1.trans _ _ _ e1 hfg.2, h1.trans _ _ _ hfg.1 e2⟩
  exact ⟨key, fun f g hfg a h0 ha => (key f g hfg a h0 ha).1⟩

/-- The axioms of Theorem 7 imply those of Theorem 9 (Gilboa, pp. 228-229). -/
theorem claim_18_3_anscombeAumann (h : AnscombeAumannAxioms R) : MaxminAxioms R :=
  ⟨h.weakOrder, h.continuity, claim_18_3_independence_cIndependence h.independence,
    h.monotonicity, h.nontrivial, (claim_18_3_independence_aversion h.weakOrder h.independence).2⟩

/-! ### The representation -/

variable [Fintype S]

/-- **Maxmin expected utility** `J(f) = min_{p ∈ C} ∫ E_{f(s)} u dp` (Gilboa, (25), p. 227). -/
noncomputable def maxminValue (C : Set (S → ℝ)) (u : X → ℝ) (f : Act S X) : ℝ :=
  minExp C (utilityOf u f)

/-- `(C, u)` is a **maxmin expected utility representation** of `R` (Gilboa, p. 229). -/
structure IsMaxminRep (C : Set (S → ℝ)) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  priors : IsPriorSet C
  convex : Convex ℝ C
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔ maxminValue C u g ≤ maxminValue C u f

variable {C : Set (S → ℝ)} {u : X → ℝ}

theorem maxminValue_const (hC : IsPriorSet C) (P : SimpleLottery X) :
    maxminValue C u (constAct S P) = ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [maxminValue, e, minExp_const hC]

/-- A positive affine transformation of the utility transforms the maxmin value. -/
theorem maxminValue_affine (hC : IsPriorSet C) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (f : Act S X) :
    maxminValue C (fun x => a * u x + b) f = a * maxminValue C u f + b := by
  have e : utilityOf (fun x => a * u x + b) f = fun s => a * utilityOf u f s + b :=
    funext fun s => expectedUtility_affine_transform u a b (f s)
  rw [maxminValue, e, minExp_affine hC _ ha, maxminValue]

/-- Mixtures are at least as good as the mixture of the values. -/
theorem maxminValue_mix_le (hC : IsPriorSet C) (f g : Act S X) (a : Weight) :
    a.val * maxminValue C u f + (1 - a.val) * maxminValue C u g ≤
      maxminValue C u (Mix a f g) := by
  have h := minExp_superadditive hC (fun s => a.val * utilityOf u f s)
    fun s => (1 - a.val) * utilityOf u g s
  rw [minExp_smul hC _ a.2.1, minExp_smul hC _ (sub_nonneg.2 a.2.2)] at h
  rwa [maxminValue, maxminValue, maxminValue, utilityOf_mix]

/-- The value is affine in mixtures with constant acts. -/
theorem maxminValue_mix_const (hC : IsPriorSet C) (f : Act S X) (P : SimpleLottery X)
    (a : Weight) : maxminValue C u (Mix a f (constAct S P)) =
      a.val * maxminValue C u f + (1 - a.val) * ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [maxminValue, utilityOf_mix, e, minExp_affine hC _ a.2.1, maxminValue]

/-! ### The axioms are necessary -/

theorem IsMaxminRep.const_iff (h : IsMaxminRep C u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  rw [h.represents, maxminValue_const h.priors, maxminValue_const h.priors]

theorem IsMaxminRep.strict_iff (h : IsMaxminRep C u R) (f g : Act S X) :
    StrictPart R f g ↔ maxminValue C u g < maxminValue C u f := by
  rw [StrictPart, h.represents, h.represents, not_le]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

theorem IsMaxminRep.indiff_iff (h : IsMaxminRep C u R) (f g : Act S X) :
    IndiffPart R f g ↔ maxminValue C u f = maxminValue C u g := by
  rw [IndiffPart, h.represents, h.represents]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem IsMaxminRep.weakOrder (h : IsMaxminRep C u R) : ActWeakOrder R :=
  ⟨fun f g => by rw [h.represents, h.represents]; exact le_total _ _, fun f g k h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem IsMaxminRep.outcomeNontrivial (h : IsMaxminRep C u R) : OutcomeNontrivial R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨x, y, (h.strict_iff _ _).2 ?_⟩
  rwa [maxminValue_const h.priors, maxminValue_const h.priors, expectedUtility_pure,
    expectedUtility_pure]

theorem IsMaxminRep.continuity (h : IsMaxminRep C u R) : ActContinuity R := by
  intro f g k hfg hgk
  rw [h.strict_iff] at hfg hgk
  let F : ℝ → ℝ := fun x => minExp C fun s => x * utilityOf u f s + (1 - x) * utilityOf u k s
  have hF : Continuous F := (minExp_continuous h.priors).comp
    (continuous_pi fun s => by fun_prop)
  have hF1 : F 1 = maxminValue C u f := by
    simp only [F, maxminValue, one_mul, sub_self, zero_mul, add_zero]
  have hF0 : F 0 = maxminValue C u k := by
    simp only [F, maxminValue, zero_mul, sub_zero, one_mul, zero_add]
  have hFa : ∀ a : Weight, F a.val = maxminValue C u (Mix a f k) := fun a => by
    rw [maxminValue, utilityOf_mix]
  rw [← hF1] at hfg
  rw [← hF0] at hgk
  obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_interior_weights hF hfg hgk
  rw [hFa] at h1 h2
  exact ⟨a, b, ha, hb, (h.strict_iff _ _).2 h1, (h.strict_iff _ _).2 h2⟩

/-- **Theorem 9, necessity of the axioms** (Gilboa, p. 229). -/
theorem IsMaxminRep.axioms (h : IsMaxminRep C u R) : MaxminAxioms R := by
  obtain ⟨x, y, hxy⟩ := h.outcomeNontrivial
  refine ⟨h.weakOrder, h.continuity, fun f g P a h0 _ => ?_, fun f g hs => ?_, ⟨_, _, hxy⟩,
    fun f g hfg a _ _ => ?_⟩
  · rw [h.represents, h.represents, maxminValue_mix_const h.priors,
      maxminValue_mix_const h.priors, add_le_add_iff_right]
    exact (mul_le_mul_iff_right₀ h0).symm
  · rw [h.represents]
    exact minExp_mono h.priors fun s => (h.const_iff _ _).1 (hs s)
  · rw [h.represents]
    have h1 := maxminValue_mix_le (u := u) h.priors f g a
    rw [← (h.indiff_iff f g).1 hfg] at h1
    linarith

/-- **An instance**: every closed convex set of priors and every non-constant utility define a
preference that satisfies the axioms of Theorem 9. -/
theorem theorem_9_instance (hC : IsPriorSet C) (hC' : Convex ℝ C) (hu : ∃ x y, u x ≠ u y) :
    IsMaxminRep C u (fun f g : Act S X => maxminValue C u g ≤ maxminValue C u f) ∧
    MaxminAxioms (fun f g : Act S X => maxminValue C u g ≤ maxminValue C u f) := by
  have h : IsMaxminRep C u fun f g : Act S X => maxminValue C u g ≤ maxminValue C u f :=
    ⟨hC, hC', hu, fun _ _ => Iff.rfl⟩
  exact ⟨h, h.axioms⟩

omit [Fintype S] in
/-- The axioms of Theorem 8 imply C-Independence, because constant acts are comonotonic with all
acts and the Choquet integral is affine in mixtures with them. -/
theorem claim_18_3_schmeidler_cIndependence [Finite S] (h : SchmeidlerAxioms R) :
    CIndependence R := by
  have := Fintype.ofFinite S
  obtain ⟨v, u, h⟩ := theorem_8.1 h
  have key : ∀ (f : Act S X) (P : SimpleLottery X) (a : Weight),
      choquetValue v u (Mix a f (constAct S P)) =
        a.val * choquetValue v u f + (1 - a.val) * ExpectedUtility u P := fun f P a => by
    rw [choquetValue_mix h.capacity ((h.comonotonic_iff _ _).1
      (claim_16_4_const_comonotonic R P f).symm), choquetValue_const h.capacity]
  intro f g P a h0 _
  rw [h.represents, h.represents, key, key, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 9: maxmin expected utility

Gilboa, *Theory of Decision under Uncertainty*, Section 18.3 (p. 229): the theorem of Gilboa and
Schmeidler (1989), with the uniqueness of the set of priors and of the utility. The book cites
the proof; here it is complete.

* By C-Independence the constant acts satisfy the vNM axioms, which gives `u`.
* Certainty equivalents give a functional `I` on acts. By C-Independence it only depends on the
  utility vector and extends to a functional `J` on all functions on `S` that is positively
  homogeneous and additive for constants.
* Uncertainty Aversion for `a = 1/2` makes `J` superadditive, so `J` is a minimal expected value
  (`SuperlinearFunctionals`). This also proves footnote 124.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*} {R : Act S X → Act S X → Prop} {u : X → ℝ}

/-! ### Preparations -/

/-- The theorem of von Neumann and Morgenstern (Theorem 3 of the book) with the axioms in the form
of AA1, AA2 and AA3, from the Kreps project. -/
theorem exists_lottery_index {r : SimpleLottery X → SimpleLottery X → Prop} (h1 : IsPreference r)
    (h2 : ∀ P Q T, StrictPart r P Q → StrictPart r Q T → ∃ a b : Weight,
      (0 < a.val ∧ a.val < 1) ∧ (0 < b.val ∧ b.val < 1) ∧
        StrictPart r (Mix a P T) Q ∧ StrictPart r Q (Mix b P T))
    (h3 : ∀ (P Q T : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
      (r P Q ↔ r (Mix a P T) (Mix a Q T))) :
    ∃ u : X → ℝ, ∀ P Q : SimpleLottery X, r P Q ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  have hr : Rational r := ⟨fun P Q => h1.complete _ _, fun P Q T => h1.trans _ _ _⟩
  have h4 := (proposition_5_11 hr).2 ⟨fun P Q hPQ a h0 ha T =>
    ⟨(h3 P Q T a h0 ha).1 hPQ.1, fun hn => hPQ.2 ((h3 Q P T a h0 ha).2 hn)⟩, h2⟩
  exact proposition_5_3.1 ⟨hr, h4.1, h4.2⟩

/-- Under AA1, AA2 and C-Independence constant acts are ranked by expected utility. -/
theorem exists_constant_utility (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : CIndependence R) : ∃ u : X → ℝ, ∀ P Q : SimpleLottery X,
      R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  refine exists_lottery_index (r := fun P Q => R (constAct S P) (constAct S Q))
    ⟨fun P Q => h1.complete _ _, fun P Q T => h1.trans _ _ _⟩ (fun P Q T hPQ hQT => ?_)
    fun P Q T a h0 ha => ?_
  · obtain ⟨a, b, ha, hb, h5, h6⟩ := h2 (constAct S P) (constAct S Q) (constAct S T) hPQ hQT
    rw [mix_constAct] at h5 h6
    exact ⟨a, b, ha, hb, h5, h6⟩
  · rw [← mix_constAct, ← mix_constAct]
    exact h3 _ _ T a h0 ha

/-- If some act is not weakly better than another one, the utility of constant acts is not
constant. -/
theorem nonconstant_of_not_weak (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {f g : Act S X} (hfg : ¬ R f g) : ∃ x y, u x ≠ u y := by
  by_contra hc
  push Not at hc
  refine hfg (weak_of_utility_le h4 hu fun s => le_of_eq ?_)
  have key : ∀ P Q : SimpleLottery X, ExpectedUtility u P = ExpectedUtility u Q := by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · intro P Q
      have : P = Q := by
        ext x
        exact isEmptyElim x
      rw [this]
    · have e : u = fun y => 0 * u y + u x := funext fun y => by rw [hc y x]; ring
      intro P Q
      rw [e, expectedUtility_affine_transform, expectedUtility_affine_transform]
      ring
  exact key _ _

/-- Lotteries with prescribed expected utility between two outcomes. The number `t` with
`|t| ≤ M` is mapped to the utility `(u x - u y) / (2 M) * t + (u x + u y) / 2`. -/
theorem exists_lottery_utility (u : X → ℝ) (x y : X) {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M) :
    ∃ P : SimpleLottery X,
      ExpectedUtility u P = (u x - u y) / (2 * M) * t + (u x + u y) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have h3 : -1 ≤ t / M := by rw [le_div_iff₀ hM]; linarith
  have h4 : t / M ≤ 1 := by rw [div_le_iff₀ hM]; linarith
  refine ⟨Mix ⟨1 / 2 + t / M / 2, by linarith, by linarith⟩ (PureLottery x) (PureLottery y), ?_⟩
  rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
  field_simp
  ring

/-- **Acts with prescribed utility up to scale**: for every function `φ` on a finite set and every
bound `M` of `|φ|`, some act has the utility vector `k φ + c` with `k = (u x - u y) / (2 M)` and
`c = (u x + u y) / 2`. -/
theorem exists_act_utility (u : X → ℝ) (x y : X) {M : ℝ} (hM : 0 < M) {φ : S → ℝ}
    (hφ : ∀ s, |φ s| ≤ M) : ∃ f : Act S X, ∀ s,
      utilityOf u f s = (u x - u y) / (2 * M) * φ s + (u x + u y) / 2 := by
  choose f hf using fun s => exists_lottery_utility u x y hM (hφ s)
  exact ⟨f, hf⟩

/-- A common bound of the absolute values of two functions and a number. -/
theorem exists_common_bound [Finite S] (φ ψ : S → ℝ) (b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ (∀ s, |φ s| ≤ M) ∧ (∀ s, |ψ s| ≤ M) ∧ |b| ≤ M := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun s => |φ s|).bddAbove
  obtain ⟨n, hn⟩ := (Set.finite_range fun s => |ψ s|).bddAbove
  refine ⟨max (max m n) (|b| + 1), lt_max_of_lt_right (by positivity), fun s => ?_, fun s => ?_,
    le_max_of_le_right (by linarith)⟩
  · exact le_max_of_le_left (le_max_of_le_left (hm ⟨s, rfl⟩))
  · exact le_max_of_le_left (le_max_of_le_right (hn ⟨s, rfl⟩))

/-! ### The functional on utility vectors -/

/-- **The functional on utility vectors**: under AA1, AA2, AA4, C-Independence and Uncertainty
Aversion for `a = 1/2`, a preference with expected utility `u` on constant acts is represented by
a normalized superlinear functional of the utility vector. -/
theorem exists_superlinear [Finite S] (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : CIndependence R) (h4 : ActMonotonicity R) (h6 : HalfUncertaintyAversion R) [Nonempty S]
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {x y : X} (hxy : u y < u x) : ∃ J : (S → ℝ) → ℝ, IsSuperlinear J ∧
      ∀ f g, R f g ↔ J (utilityOf u g) ≤ J (utilityOf u f) := by
  classical
  obtain ⟨I, hI, hIc, hIe⟩ := exists_act_functional h1 h2 h4 hu
  have hd : 0 < u x - u y := sub_pos.2 hxy
  let c : ℝ := (u x + u y) / 2
  have hImono : ∀ {f g : Act S X}, (∀ s, utilityOf u f s ≤ utilityOf u g s) → I f ≤ I g :=
    fun {f g} e => (hI _ _).1 (weak_of_utility_le h4 hu e)
  -- mixtures with constant acts
  have hmix : ∀ (f : Act S X) (P : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
      I (Mix a f (constAct S P)) = a.val * I f + (1 - a.val) * ExpectedUtility u P := by
    intro f P a h0 ha
    obtain ⟨Q, hQ, hQ'⟩ := hIe f
    have e : I (Mix a f (constAct S P)) = I (Mix a (constAct S Q) (constAct S P)) :=
      le_antisymm ((hI _ _).1 ((h3 _ _ P a h0 ha).1 hQ.2)) ((hI _ _).1 ((h3 _ _ P a h0 ha).1 hQ.1))
    rw [e, mix_constAct, hIc, expectedUtility_affine, hQ']
  obtain ⟨P₀, hP₀⟩ : ∃ P : SimpleLottery X, ExpectedUtility u P = c := by
    obtain ⟨P, hP⟩ := exists_lottery_utility u x y (M := 1) (t := 0) one_pos (by simp)
    exact ⟨P, by rw [hP]; ring⟩
  -- the value of an act with utility vector `k φ + c` is affine in `k`
  have hscale : ∀ (φ : S → ℝ) (f g : Act S X) (k l : ℝ), 0 < k → k < l →
      (∀ s, utilityOf u f s = k * φ s + c) → (∀ s, utilityOf u g s = l * φ s + c) →
      I f = k / l * I g + (1 - k / l) * c := by
    intro φ f g k l hk hkl hf hg
    have hl : 0 < l := hk.trans hkl
    have h0 : 0 < k / l := div_pos hk hl
    have h1' : k / l < 1 := (div_lt_one hl).2 hkl
    have e := hmix g P₀ ⟨k / l, h0.le, h1'.le⟩ h0 h1'
    rw [hP₀] at e
    rw [← e]
    have e' : ∀ s, utilityOf u f s =
        utilityOf u (Mix ⟨k / l, h0.le, h1'.le⟩ g (constAct S P₀)) s := fun s => by
      rw [utilityOf_mix, hf]
      change _ = k / l * utilityOf u g s + (1 - k / l) * ExpectedUtility u P₀
      rw [hg, hP₀]
      field_simp
      ring
    exact le_antisymm (hImono fun s => (e' s).le) (hImono fun s => (e' s).ge)
  have hscale' : ∀ (φ : S → ℝ) (f g : Act S X) (k l : ℝ), 0 < k → 0 < l →
      (∀ s, utilityOf u f s = k * φ s + c) → (∀ s, utilityOf u g s = l * φ s + c) →
      (I f - c) / k = (I g - c) / l := by
    intro φ f g k l hk hl hf hg
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · rw [hscale φ f g k l hk hkl hf hg]
      field_simp
      ring
    · have e : ∀ s, utilityOf u f s = utilityOf u g s := fun s => by rw [hf, hg]
      rw [le_antisymm (hImono fun s => (e s).le) (hImono fun s => (e s).ge)]
    · rw [hscale φ g f l k hl hkl hg hf]
      field_simp
      ring
  have hact : ∀ (φ : S → ℝ) (M : ℝ), 0 < M → (∀ s, |φ s| ≤ M) → ∃ f : Act S X, ∀ s,
      utilityOf u f s = (u x - u y) / (2 * M) * φ s + c :=
    fun φ M hM hφ => exists_act_utility u x y hM hφ
  have hk : ∀ {M : ℝ}, 0 < M → 0 < (u x - u y) / (2 * M) := fun hM => by positivity
  have hex : ∀ φ : S → ℝ, ∃ (k : ℝ) (f : Act S X), 0 < k ∧ ∀ s,
      utilityOf u f s = k * φ s + c := fun φ => by
    obtain ⟨M, hM, h, -⟩ := exists_common_bound φ φ 0
    obtain ⟨f, hf⟩ := hact φ M hM h
    exact ⟨_, f, hk hM, hf⟩
  choose K F hK hF using hex
  let J : (S → ℝ) → ℝ := fun φ => (I (F φ) - c) / K φ
  have hJ : ∀ (φ : S → ℝ) (f : Act S X) (k : ℝ), 0 < k →
      (∀ s, utilityOf u f s = k * φ s + c) → I f = k * J φ + c := by
    intro φ f k hk0 hf
    have := hscale' φ f (F φ) k (K φ) hk0 (hK φ) hf (hF φ)
    simp only [J]
    rw [← this]
    field_simp
    ring
  -- properties of the functional
  have hJmono : ∀ φ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → J φ ≤ J ψ := by
    intro φ ψ h
    obtain ⟨M, hM, hφ, hψ, -⟩ := exists_common_bound φ ψ 0
    obtain ⟨f, hf⟩ := hact φ M hM hφ
    obtain ⟨g, hg⟩ := hact ψ M hM hψ
    have h5 : I f ≤ I g := hImono fun s => by
      rw [hf, hg]
      exact add_le_add (mul_le_mul_of_nonneg_left (h s) (hk hM).le) le_rfl
    rw [hJ φ f _ (hk hM) hf, hJ ψ g _ (hk hM) hg, add_le_add_iff_right] at h5
    exact (mul_le_mul_iff_right₀ (hk hM)).1 h5
  have hJsmul : ∀ (a : ℝ) (φ : S → ℝ), 0 < a → J (a • φ) = a * J φ := by
    intro a φ ha
    have h5 := hJ (a • φ) (F (a • φ)) _ (hK _) (hF _)
    have h6 := hJ φ (F (a • φ)) (K (a • φ) * a) (mul_pos (hK _) ha) fun s => by
      rw [hF, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h5, mul_assoc] at h6
    exact mul_left_cancel₀ (hK _).ne' (add_right_cancel h6)
  have hJconst : ∀ (φ : S → ℝ) (b : ℝ), J (fun s => φ s + b) = J φ + b := by
    intro φ b
    obtain ⟨M, hM, hφ, -, hb⟩ := exists_common_bound φ φ b
    obtain ⟨f, hf⟩ := hact φ M hM hφ
    obtain ⟨P, hP⟩ := exists_lottery_utility u x y hM hb
    have h5 := hmix f P halfWeight halfWeight_pos.1 halfWeight_pos.2
    have h7 := hk hM
    rw [hP, hJ φ f _ h7 hf, hJ (fun s => φ s + b) (Mix halfWeight f (constAct S P))
      ((u x - u y) / (2 * M) / 2) (by linarith) fun s => by
        rw [utilityOf_mix]
        change 1 / 2 * utilityOf u f s + (1 - 1 / 2) * ExpectedUtility u P = _
        rw [hf, hP]
        simp only [c]
        ring] at h5
    change _ = 1 / 2 * _ + (1 - 1 / 2) * _ at h5
    have h8 : (u x - u y) / (2 * M) * J (fun s => φ s + b) =
        (u x - u y) / (2 * M) * (J φ + b) := by
      simp only [c] at h5
      linarith
    exact mul_left_cancel₀ h7.ne' h8
  have hJ0 : J 0 = 0 := by
    have h5 := hJ 0 (constAct S P₀) 1 one_pos fun s => by
      rw [Pi.zero_apply, mul_zero, zero_add]
      exact hP₀
    rw [hIc, hP₀] at h5
    linarith
  have hJc : ∀ b : ℝ, J (fun _ => b) = b := fun b => by
    have h5 := hJconst 0 b
    simpa [hJ0] using h5
  have hJhalf : ∀ φ ψ : S → ℝ, J φ = J ψ → J φ ≤ J fun s => (φ s + ψ s) / 2 := by
    intro φ ψ h
    obtain ⟨M, hM, hφ, hψ, -⟩ := exists_common_bound φ ψ 0
    obtain ⟨f, hf⟩ := hact φ M hM hφ
    obtain ⟨g, hg⟩ := hact ψ M hM hψ
    have e : I f = I g := by rw [hJ φ f _ (hk hM) hf, hJ ψ g _ (hk hM) hg, h]
    have h5 := (hI _ _).1 (h6 f g ⟨(hI _ _).2 e.ge, (hI _ _).2 e.le⟩)
    rw [hJ φ f _ (hk hM) hf, hJ (fun s => (φ s + ψ s) / 2) (Mix halfWeight f g) _ (hk hM)
      fun s => by
        rw [utilityOf_mix]
        change 1 / 2 * utilityOf u f s + (1 - 1 / 2) * utilityOf u g s = _
        rw [hf, hg]
        ring, add_le_add_iff_right] at h5
    exact (mul_le_mul_iff_right₀ (hk hM)).1 h5
  have hJadd : ∀ φ ψ : S → ℝ, J φ + J ψ ≤ J (φ + ψ) := by
    intro φ ψ
    have h5 := hJhalf φ (fun s => ψ s + (J φ - J ψ)) (by rw [hJconst]; ring)
    have e : (fun s => (φ s + (ψ s + (J φ - J ψ))) / 2) =
        fun s => ((1 / 2 : ℝ) • (φ + ψ)) s + (J φ - J ψ) / 2 := by
      funext s
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e, hJconst, hJsmul _ _ (by norm_num)] at h5
    linarith
  refine ⟨J, ⟨hJmono, hJsmul, hJadd, hJc 1, hJc (-1)⟩, fun f g => ?_⟩
  have hIJ : ∀ f, I f = J (utilityOf u f) := fun f => by
    have h5 := hJ (fun s => utilityOf u f s + -c) f 1 one_pos fun s => by ring
    rw [h5, hJconst]
    ring
  rw [hI, hIJ, hIJ]

/-! ### Theorem 9 -/

variable [Fintype S]

/-- The sufficiency part of Theorem 9 for a given utility of constant acts, with Uncertainty
Aversion for `a = 1/2` only. -/
theorem exists_priors_of_axioms (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : CIndependence R) (h4 : ActMonotonicity R) (h5 : ActNontrivial R)
    (h6 : HalfUncertaintyAversion R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    ∃ C : Set (S → ℝ), IsMaxminRep C u R := by
  have hS := h5.nonempty
  obtain ⟨f, g, hfg⟩ := h5
  have hn := nonconstant_of_not_weak h4 hu hfg.2
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hn
  obtain ⟨J, hJ, hR⟩ := exists_superlinear h1 h2 h3 h4 h6 hu hxy
  obtain ⟨c1, c2, c3⟩ := hJ.eq_minExp
  exact ⟨_, c1, c2, hn, fun f g => by rw [hR, c3, c3]; rfl⟩

/-- **Theorem 9, Gilboa and Schmeidler** (Gilboa, p. 229): a preference over acts satisfies AA1,
AA2, C-Independence, AA4, AA5 and Uncertainty Aversion if and only if there are a (nonempty)
closed convex set `C` of probabilities on `S` and a non-constant `u : X → ℝ` such that `f ≽ g` iff
`min_{p ∈ C} ∫ E_{f(s)} u dp ≥ min_{p ∈ C} ∫ E_{g(s)} u dp`. -/
theorem theorem_9 : MaxminAxioms R ↔ ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsMaxminRep C u R := by
  refine ⟨fun h => ?_, fun ⟨C, u, h⟩ => h.axioms⟩
  obtain ⟨u, hu⟩ := exists_constant_utility h.weakOrder h.continuity h.cIndependence
  obtain ⟨C, hC⟩ := exists_priors_of_axioms h.weakOrder h.continuity h.cIndependence
    h.monotonicity h.nontrivial h.uncertaintyAversion.half hu
  exact ⟨C, u, hC⟩

omit [Fintype S] in
/-- **Footnote 124** (Gilboa, p. 229): in Theorem 9 it is enough to require Uncertainty Aversion
for `a = 1/2`. -/
theorem footnote_124 [Finite S] (h1 : ActWeakOrder R) (h2 : ActContinuity R) (h3 : CIndependence R)
    (h4 : ActMonotonicity R) (h5 : ActNontrivial R) :
    HalfUncertaintyAversion R ↔ UncertaintyAversion R := by
  have := Fintype.ofFinite S
  refine ⟨fun h6 => ?_, UncertaintyAversion.half⟩
  obtain ⟨u, hu⟩ := exists_constant_utility h1 h2 h3
  obtain ⟨C, hC⟩ := exists_priors_of_axioms h1 h2 h3 h4 h5 h6 hu
  exact hC.axioms.uncertaintyAversion

/-- Theorem 9 with AA5 read with outcomes, as it is printed on p. 205. -/
theorem theorem_9_outcomes : (ActWeakOrder R ∧ ActContinuity R ∧ CIndependence R ∧
    ActMonotonicity R ∧ OutcomeNontrivial R ∧ UncertaintyAversion R) ↔
      ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsMaxminRep C u R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, ⟨x, y, h5⟩, h6⟩
    exact theorem_9.1 ⟨h1, h2, h3, h4, ⟨_, _, h5⟩, h6⟩
  · rintro ⟨C, u, h⟩
    have h' := h.axioms
    exact ⟨h'.weakOrder, h'.continuity, h'.cIndependence, h'.monotonicity, h.outcomeNontrivial,
      h'.uncertaintyAversion⟩

/-! ### Uniqueness -/

omit [Fintype S] in
/-- Two functionals on functions that are compatible with positive affine transformations agree if
they agree on the utility vectors of acts. -/
theorem eq_of_eq_on_acts [Finite S] {V W : (S → ℝ) → ℝ} (hu : ∃ x y, u x ≠ u y)
    (hV : ∀ (φ : S → ℝ) (a b : ℝ), 0 < a → V (fun s => a * φ s + b) = a * V φ + b)
    (hW : ∀ (φ : S → ℝ) (a b : ℝ), 0 < a → W (fun s => a * φ s + b) = a * W φ + b)
    (h : ∀ f : Act S X, V (utilityOf u f) = W (utilityOf u f)) (φ : S → ℝ) : V φ = W φ := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hu
  obtain ⟨M, hM, hφ, -⟩ := exists_common_bound φ φ 0
  obtain ⟨f, hf⟩ := exists_act_utility u x y hM hφ
  have hk : 0 < (u x - u y) / (2 * M) := div_pos (sub_pos.2 hxy) (by linarith)
  have h1 := h f
  rw [show utilityOf u f = _ from funext hf, hV _ _ _ hk, hW _ _ _ hk] at h1
  exact mul_left_cancel₀ hk.ne' (add_right_cancel h1)

/-- Two representations with the same utility have the same set of priors. -/
theorem IsMaxminRep.priors_unique {C D : Set (S → ℝ)} (h : IsMaxminRep C u R)
    (h' : IsMaxminRep D u R) : D = C := by
  refine eq_of_minExp_eq h'.priors h'.convex h.priors h.convex
    (eq_of_eq_on_acts h.nonconstant (fun φ a b ha => minExp_affine h'.priors φ ha.le b)
      (fun φ a b ha => minExp_affine h.priors φ ha.le b) fun f => ?_)
  have ha := h.axioms
  have hS := ha.nontrivial.nonempty
  obtain ⟨P, hP⟩ := exists_certainty_equivalent ha.weakOrder ha.continuity ha.monotonicity
    h.const_iff f
  have e1 := (h.indiff_iff _ _).1 hP
  have e2 := (h'.indiff_iff _ _).1 hP
  rw [maxminValue_const h.priors] at e1
  rw [maxminValue_const h'.priors] at e2
  exact e2.trans e1.symm

/-- A positive affine transformation of the utility gives a representation of the same
preference. -/
theorem IsMaxminRep.affine {C : Set (S → ℝ)} (h : IsMaxminRep C u R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsMaxminRep C (fun x => a * u x + b) R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨h.priors, h.convex, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
    fun f g => ?_⟩
  rw [h.represents, maxminValue_affine h.priors ha.le, maxminValue_affine h.priors ha.le,
    add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Theorem 9, uniqueness** (Gilboa, p. 229): the closed convex set `C` is unique, and `u` is
unique up to positive affine transformations; every such transformation is again a
representation. -/
theorem theorem_9_unique {C : Set (S → ℝ)} (h : IsMaxminRep C u R) (C' : Set (S → ℝ))
    (u' : X → ℝ) : IsMaxminRep C' u' R ↔
      C' = C ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u) (V := u') h.const_iff h'.const_iff
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact ⟨(h.affine ha b).priors_unique h', a, ha, b, hab⟩
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact h.affine ha b

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Choquet expected utility and maxmin expected utility

Gilboa, *Theory of Decision under Uncertainty*, Sections 18.1 and 18.2 (pp. 225-228).

* For a convex `v` a decision maker with Choquet expected utility is the same as one who maximizes
  the minimal expected utility over the core of `v` (p. 226).
* If `v` is not convex, no set of probabilities gives the Choquet integral, and the preference has
  no maxmin representation at all, whatever the utility (p. 228). The core of `v` may be empty or
  not; both cases have an example.
* A preference with Choquet expected utility is uncertainty averse iff `v` is convex (p. 225), and
  it is uncertainty loving if `v` is concave (p. 228).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility Topkis.ConvexGames

variable {S X : Type*} [Fintype S] {R : Act S X → Act S X → Prop} {u : X → ℝ}
  {v : Finset S → ℝ}

/-! ### Convex capacities -/

/-- **The cognitive interpretation of Choquet expected utility** (Gilboa, p. 226): for a convex
`v` Choquet expected utility is maxmin expected utility over the core of `v`. -/
theorem claim_18_2_cognitive [DecidableEq S] (h : IsChoquetRep v u R) (hv : IsConvexGame v) :
    (∀ f : Act S X, choquetValue v u f = maxminValue (priorCore v) u f) ∧
      IsMaxminRep (priorCore v) u R := by
  obtain ⟨h1, h2⟩ := (claim_18_1_schmeidler h.capacity).1 hv
  exact ⟨fun f => h2 _, priorCore_isPriorSet h1, priorCore_convex v, h.nonconstant, fun f g => by
    rw [h.represents, choquetValue, choquetValue, h2, h2]; rfl⟩

/-- **Without convexity the Choquet integral is not a minimum of expected values** (Gilboa,
p. 228): if `∫ φ dv` is the infimum of the expected values over a nonempty set of probabilities,
closed or not, for every `φ`, then `v` is convex, and the closed convex hull of the set is the
core of `v`. -/
theorem claim_18_2_nonconvex [DecidableEq S] (hv : IsCapacity v) {C : Set (S → ℝ)}
    (hC : C.Nonempty) (hC' : ∀ p ∈ C, IsProbVector p) (h : ∀ φ, choquet v φ = minExp C φ) :
    IsConvexGame v ∧ convexHull ℝ (closure C) = priorCore v := by
  obtain ⟨h1, h2⟩ := footnote_123 hC hC'
  have hconv : IsConvexGame v := by
    refine isConvexGame_iff.2 ⟨hv.empty, fun A B => ?_⟩
    have h3 := minExp_superadditive h1 (fun s => if s ∈ A then 1 else 0)
      fun s => if s ∈ B then 1 else 0
    rw [h2, h2, h2, ← h, ← h, ← h, choquet_two_indicators hv.empty, choquet_indicator hv.empty,
      choquet_indicator hv.empty] at h3
    exact h3
  obtain ⟨h4, h5⟩ := (claim_18_1_schmeidler hv).1 hconv
  obtain ⟨h6, h7, h8⟩ := claim_18_2_convex_hull_closed h1
  exact ⟨hconv, eq_of_minExp_eq h6 h7 (priorCore_isPriorSet h4) (priorCore_convex v)
    fun φ => by rw [h8, h2, ← h, h5]⟩

/-- **A preference with both representations** (Gilboa, p. 228): if a preference has a Choquet
expected utility representation with `v` and a maxmin representation with `C`, then `v` is convex
and `C` is its core. So for a `v` that is not convex the preference has no maxmin representation. -/
theorem claim_18_2_both [DecidableEq S] (h : IsChoquetRep v u R) {C : Set (S → ℝ)} {u' : X → ℝ}
    (h' : IsMaxminRep C u' R) : IsConvexGame v ∧ C = priorCore v := by
  obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
    (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u') (V := u) h'.const_iff h.const_iff
  obtain rfl : u = fun x => a * u' x + b := funext hab
  have h2 := h'.affine ha b
  have key : ∀ φ, choquet v φ = minExp C φ := by
    refine eq_of_eq_on_acts h.nonconstant
      (fun φ a b ha => choquet_affine h.capacity.empty h.capacity.univ φ ha.le b)
      (fun φ a b ha => minExp_affine h2.priors φ ha.le b) fun f => ?_
    have hax := h2.axioms
    have hS := hax.nontrivial.nonempty
    obtain ⟨P, hP⟩ := exists_certainty_equivalent hax.weakOrder hax.continuity hax.monotonicity
      h2.const_iff f
    have e1 := (h2.indiff_iff _ _).1 hP
    rw [maxminValue_const h2.priors] at e1
    have e2 := le_antisymm ((h.represents _ _).1 hP.2) ((h.represents _ _).1 hP.1)
    rw [choquetValue_const h.capacity] at e2
    exact e2.trans e1.symm
  obtain ⟨h3, h4⟩ := claim_18_2_nonconvex h.capacity h2.priors.nonempty h2.priors.prob key
  refine ⟨h3, ?_⟩
  rw [← h4, h2.priors.closed.closure_eq, h2.convex.convexHull_eq]

/-- **Uncertainty aversion is convexity** (Schmeidler; Gilboa, p. 225): a preference with Choquet
expected utility satisfies the axiom Uncertainty Aversion if and only if `v` is convex. -/
theorem claim_18_1_aversion_iff_convex [DecidableEq S] (h : IsChoquetRep v u R) :
    UncertaintyAversion R ↔ IsConvexGame v := by
  constructor
  · intro hU
    have hax := h.axioms
    obtain ⟨C, u', h'⟩ := theorem_9.1 ⟨hax.weakOrder, hax.continuity,
      claim_18_3_schmeidler_cIndependence hax, hax.monotonicity, hax.nontrivial, hU⟩
    exact (claim_18_2_both h h').1
  · exact fun hv => (claim_18_2_cognitive h hv).2.axioms.uncertaintyAversion

/-- **Uncertainty liking** (Gilboa, p. 228): for a concave `v` the preference is averse to
hedging, `f ≽ a f + (1 - a) g` whenever `f ∼ g`. -/
theorem claim_18_2_uncertainty_liking [DecidableEq S] (h : IsChoquetRep v u R)
    (hv : ∀ A B : Finset S, v (A ∪ B) + v (A ∩ B) ≤ v A + v B) (f g : Act S X)
    (hfg : IndiffPart R f g) (a : Weight) : R f (Mix a f g) := by
  have e := le_antisymm ((h.represents _ _).1 hfg.2) ((h.represents _ _).1 hfg.1)
  rw [h.represents]
  obtain ⟨p, hp, hpe⟩ := (claim_18_2_concave h.capacity hv (utilityOf u (Mix a f g))).1
  have h1 := (claim_18_2_concave h.capacity hv (utilityOf u f)).2 ⟨p, hp, rfl⟩
  have h2 := (claim_18_2_concave h.capacity hv (utilityOf u g)).2 ⟨p, hp, rfl⟩
  dsimp only at hpe h1 h2
  rw [utilityOf_mix, priorMean_add p (fun s => a.val * utilityOf u f s)
    fun s => (1 - a.val) * utilityOf u g s, priorMean_smul, priorMean_smul] at hpe
  have h3 := mul_le_mul_of_nonneg_left h1 a.2.1
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a.2.2)
  change choquetValue v u (Mix a f g) ≤ _
  change choquetValue v u f = choquetValue v u g at e
  rw [choquetValue, utilityOf_mix, ← hpe]
  change _ ≤ a.val * choquetValue v u f at h3
  change _ ≤ (1 - a.val) * choquetValue v u g at h4
  rw [← e] at h4
  linarith

/-! ### Examples -/

theorem majorityGame_isCapacity : IsCapacity majorityGame := by
  refine ⟨by simp [majorityGame], fun A B hAB => ?_, by simp [majorityGame]⟩
  have := Finset.card_le_card hAB
  unfold majorityGame
  split_ifs <;> first | omega | norm_num

/-- **A non-additive probability with an empty core** (Gilboa, p. 228): on three states, `v(A) = 1`
if `A` has at least two states and `v(A) = 0` otherwise. There is no candidate for `C`, and the
Choquet preference has no maxmin representation. -/
theorem claim_18_2_empty_core : IsCapacity majorityGame ∧ priorCore majorityGame = ∅ ∧
    ¬ IsConvexGame majorityGame := by
  have h1 : priorCore majorityGame = ∅ := by
    rw [priorCore_eq_core majorityGame_isCapacity, claim_5_1_core_empty.2]
  refine ⟨majorityGame_isCapacity, h1, fun h => ?_⟩
  have := claim_18_1_shapley h
  rw [claim_5_1_core_empty.2] at this
  exact Set.not_nonempty_empty this

/-- **A non-additive probability with a nonempty core that is not convex** (Gilboa, p. 228): the
capacity `urnCapacity` of Ellsberg's urn with three colours. Its core contains the uniform
probability, but the Choquet integral is not a minimum of expected values. -/
theorem claim_18_2_nonconvex_core : IsCapacity urnCapacity ∧
    (fun _ => 1 / 3) ∈ priorCore urnCapacity ∧ ¬ IsConvexGame urnCapacity := by
  refine ⟨urnCapacity_isCapacity, ⟨⟨fun _ => by norm_num, by simp⟩, fun A => ?_⟩, fun h => ?_⟩
  · have h1 : ∀ A : Finset (Fin 3), urnWeight A ≤ 10 * A.card := by decide
    have h2 : (urnWeight A : ℝ) ≤ 10 * A.card := by exact_mod_cast h1 A
    rw [urnCapacity, probSet, Finset.sum_const, nsmul_eq_mul]
    linarith
  · have h1 := (isConvexGame_iff.1 h).2 {0} {1}
    have e1 : urnWeight {0} = 10 := by decide
    have e2 : urnWeight {1} = 6 := by decide
    have e3 : urnWeight ({0} ∪ {1}) = 15 := by decide
    have e4 : urnWeight ({0} ∩ {1}) = 0 := by decide
    simp only [urnCapacity, e1, e2, e3, e4] at h1
    norm_num at h1

/-- **Choquet expected utility is not a special case of maxmin expected utility** (Gilboa,
p. 228): the Choquet preferences of the two examples satisfy the axioms of Theorem 8, but have no
maxmin representation. -/
theorem claim_18_2_choquet_not_maxmin {v : Finset (Fin 3) → ℝ}
    (hv : v = majorityGame ∨ v = urnCapacity) :
    let R : Act (Fin 3) Bool → Act (Fin 3) Bool → Prop := fun f g =>
      choquetValue v prizeUtility g ≤ choquetValue v prizeUtility f
    SchmeidlerAxioms R ∧ ¬ MaxminAxioms R ∧
      ¬ ∃ (C : Set (Fin 3 → ℝ)) (u : Bool → ℝ), IsMaxminRep C u R := by
  intro R
  have h1 : IsCapacity v ∧ ¬ IsConvexGame v := by
    rcases hv with rfl | rfl
    · exact ⟨claim_18_2_empty_core.1, claim_18_2_empty_core.2.2⟩
    · exact ⟨claim_18_2_nonconvex_core.1, claim_18_2_nonconvex_core.2.2⟩
  obtain ⟨h2, h3⟩ := theorem_8_instance (S := Fin 3) (u := prizeUtility) h1.1
    ⟨true, false, by norm_num [prizeUtility]⟩
  have h4 : ¬ ∃ (C : Set (Fin 3 → ℝ)) (u : Bool → ℝ), IsMaxminRep C u R :=
    fun ⟨C, u, h⟩ => h1.2 (claim_18_2_both h2 h).1
  exact ⟨h3, fun h => h4 (theorem_9.1 h), h4⟩

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sets of probabilities that are not cores

Gilboa, *Theory of Decision under Uncertainty*, Section 18.2 (pp. 227-228), on three states.

* `C₁ = {2 p₁ ≥ p₂}` is given by one linear inequality, but it is not the core of any set
  function.
* `C₂` is a disc around `(1/2, 1/2, 0)`. It cannot be described by finitely many linear
  inequalities, weak or strict, so it is not a core. As printed, with a strict inequality, `C₂` is
  not closed; the statements are proved for both versions.
* `C₃` is the set where the sum of the squared distances to `(1/2, 1/2, 0)` and `(0, 1/2, 1/2)` is
  below a bound. This sum is never below `1/4`, so with the printed bound `.1` the set is empty.
  For bounds between `1/4` and `3/8`, for example `.3`, it is a disc and the claims hold.

The states `1, 2, 3` of the book are `0, 1, 2` here.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility Topkis.ConvexGames

/-! ### Sets described by finitely many inequalities -/

variable {S : Type*} [Fintype S]

/-- A set of probabilities that is **described by finitely many linear inequalities**, weak ones
`∫ φ dp ≥ c` for `(φ, c) ∈ W` and strict ones `∫ φ dp > c` for `(φ, c) ∈ W'`
(Gilboa, p. 228). -/
def FinitelyDescribed (C : Set (S → ℝ)) : Prop :=
  ∃ W W' : Finset ((S → ℝ) × ℝ), C = {p | IsProbVector p ∧ (∀ i ∈ W, i.2 ≤ priorMean p i.1) ∧
    ∀ i ∈ W', i.2 < priorMean p i.1}

/-- The core of any set function is described by finitely many inequalities, one for each
event. -/
theorem priorCore_finitelyDescribed (v : Finset S → ℝ) : FinitelyDescribed (priorCore v) := by
  classical
  refine ⟨Finset.univ.image fun A : Finset S => (fun s => if s ∈ A then 1 else 0, v A), ∅, ?_⟩
  ext p
  simp only [priorCore, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.notMem_empty, false_imp_iff, implies_true, and_true]
  refine and_congr_right fun _ => ⟨?_, fun h A => ?_⟩
  · rintro h _ ⟨A, rfl⟩
    rw [priorMean_indicator]
    exact h A
  · have := h _ ⟨A, rfl⟩
    rwa [priorMean_indicator] at this

/-- **A criterion**: if for every `n` there are `n` probabilities outside `C` such that all
midpoints of two different ones are in `C`, then finitely many inequalities do not describe `C`.
Two of the points would violate the same inequality, and then their midpoint violates it. -/
theorem not_finitelyDescribed {C : Set (S → ℝ)} (h : ∀ n : ℕ, ∃ x : Fin n → S → ℝ,
    (∀ i, IsProbVector (x i) ∧ x i ∉ C) ∧
      ∀ i j, i ≠ j → (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x j ∈ C) : ¬ FinitelyDescribed C := by
  classical
  rintro ⟨W, W', hW⟩
  obtain ⟨x, h1, h2⟩ := h ((W.disjSum W').card + 1)
  have key : ∀ i, ∃ k ∈ W.disjSum W', Sum.elim (fun k => priorMean (x i) k.1 < k.2)
      (fun k => priorMean (x i) k.1 ≤ k.2) k := by
    intro i
    by_contra hn
    push Not at hn
    refine (h1 i).2 ?_
    rw [hW]
    refine ⟨(h1 i).1, fun k hk => not_lt.1 ?_, fun k hk => not_le.1 ?_⟩
    · exact hn (Sum.inl k) (Finset.inl_mem_disjSum.2 hk)
    · exact hn (Sum.inr k) (Finset.inr_mem_disjSum.2 hk)
  choose k hk hk' using key
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin ((W.disjSum W').card + 1)))) (t := W.disjSum W')
    (by simp) (f := k) fun i _ => hk i
  have h3 := h2 i j hij
  rw [hW] at h3
  obtain ⟨-, h4, h5⟩ := h3
  have h6 := hk' i
  have h7 := hk' j
  rw [← e] at h7
  have h8 := hk i
  generalize k i = l at h6 h7 h8
  rcases l with l | l
  · have h9 := h4 l (Finset.inl_mem_disjSum.1 h8)
    rw [priorMean_combo] at h9
    simp only [Sum.elim_inl] at h6 h7
    linarith
  · have h9 := h5 l (Finset.inr_mem_disjSum.1 h8)
    rw [priorMean_combo] at h9
    simp only [Sum.elim_inr] at h6 h7
    linarith

/-- The square of the Euclidean distance. -/
def sqDist (p q : S → ℝ) : ℝ := ∑ s, (p s - q s) ^ 2

theorem sqDist_continuous (q : S → ℝ) : Continuous fun p => sqDist p q := by
  unfold sqDist
  fun_prop

/-- Balls are convex. -/
theorem sqDist_combo_le (p p' q : S → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sqDist (a • p + b • p') q ≤ a * sqDist p q + b * sqDist p' q := by
  simp only [sqDist, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p s - p' s))]

/-! ### Discs on three states -/

/-- The second coordinate of the points of the unit circle used below. -/
noncomputable def arcHeight (t : ℝ) : ℝ := √((1 - 2 * t ^ 2) / 6)

/-- Points of the unit circle in the plane of vectors with sum zero. -/
noncomputable def arcPoint (t : ℝ) : Fin 3 → ℝ :=
  ![t - arcHeight t, -t - arcHeight t, 2 * arcHeight t]

theorem arcPoint_apply (t : ℝ) : arcPoint t 0 = t - arcHeight t ∧
    arcPoint t 1 = -t - arcHeight t ∧ arcPoint t 2 = 2 * arcHeight t := ⟨rfl, rfl, rfl⟩

theorem arcHeight_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 ≤ arcHeight t ∧ arcHeight t ≤ 1 / 2 ∧ 6 * arcHeight t ^ 2 = 1 - 2 * t ^ 2 := by
  have h2 : 0 ≤ (1 - 2 * t ^ 2) / 6 := by nlinarith
  have h3 := Real.sq_sqrt h2
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · refine (Real.sqrt_le_left (by norm_num)).2 ?_
    nlinarith
  · rw [arcHeight, h3]
    ring

/-- **A disc is not described by finitely many inequalities**: `D` contains the probabilities at
distance less than `ρ` from `c`, all its points have distance at most `ρ`, and the plane near `c`
contains enough probabilities. -/
theorem disc_not_finitelyDescribed {c : Fin 3 → ℝ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 4)
    (hc : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 / 4 → 0 ≤ t → t ≤ 1 / 2 → IsProbVector (c + r • arcPoint t))
    {D : Set (Fin 3 → ℝ)} (hD : ∀ p, IsProbVector p → sqDist p c < ρ ^ 2 → p ∈ D)
    (hD' : ∀ p ∈ D, sqDist p c ≤ ρ ^ 2) : ¬ FinitelyDescribed D := by
  refine not_finitelyDescribed fun n => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  let t : Fin n → ℝ := fun i => (i : ℝ) / (2 * (n + 1))
  have ht0 : ∀ i, 0 ≤ t i := fun i => by positivity
  have ht1 : ∀ i, t i ≤ 1 / 2 := fun i => by
    have : (i : ℝ) ≤ n + 1 := by
      have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
      linarith
    simp only [t]
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  let δ : ℝ := 1 / (8 * (n + 1) ^ 2)
  have hδ : 0 < δ := by positivity
  have hsep : ∀ i j, i ≠ j → 2 * δ ≤ (t i - t j) ^ 2 := by
    intro i j hij
    have h2 : (1 : ℝ) ≤ ((i : ℝ) - j) ^ 2 := by
      have h3 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := fun h => hij (Fin.ext (by omega))
      have h4 : (1 : ℤ) ≤ (((i : ℕ) : ℤ) - (j : ℕ)) ^ 2 := by
        have := sq_pos_of_ne_zero h3
        omega
      exact_mod_cast h4
    have e : (t i - t j) ^ 2 = ((i : ℝ) - j) ^ 2 * (2 * δ) := by
      simp only [t, δ]
      field_simp
      ring
    rw [e]
    nlinarith
  -- a radius slightly above `ρ`
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r, ρ < r ∧ r ≤ 1 / 4 ∧ r ^ 2 * (1 - δ) < ρ ^ 2 := by
    refine ⟨min (ρ * (1 + δ / 2)) (1 / 4), lt_min (by nlinarith) h1, min_le_right _ _, ?_⟩
    have hδ1 : δ ≤ 1 / 8 := by
      simp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h3 : min (ρ * (1 + δ / 2)) (1 / 4) ^ 2 ≤ (ρ * (1 + δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (le_min (by positivity) (by norm_num)) (min_le_left _ _) 2
    have h4 : (ρ * (1 + δ / 2)) ^ 2 * (1 - δ) = ρ ^ 2 - ρ ^ 2 * (3 / 4 * δ ^ 2 + δ ^ 3 / 4) := by
      ring
    have h5 : 0 < ρ ^ 2 * (3 / 4 * δ ^ 2 + δ ^ 3 / 4) := by positivity
    have h6 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 1 - δ)
    linarith
  have hr : 0 < r := h0.trans hr0
  refine ⟨fun i => c + r • arcPoint (t i), fun i => ⟨hc r _ hr.le hr1 (ht0 i) (ht1 i), fun h => ?_⟩,
    fun i j hij => hD _ (isProbVector_combo (hc r _ hr.le hr1 (ht0 i) (ht1 i))
      (hc r _ hr.le hr1 (ht0 j) (ht1 j)) (by norm_num) (by norm_num) (by norm_num)) ?_⟩
  · have h2 := hD' _ h
    obtain ⟨-, -, h3⟩ := arcHeight_facts (ht0 i) (ht1 i)
    have e : sqDist (c + r • arcPoint (t i)) c =
        r ^ 2 * (2 * t i ^ 2 + 6 * arcHeight (t i) ^ 2) := by
      simp only [sqDist, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        arcPoint_apply]
      ring
    rw [e, h3] at h2
    nlinarith
  · obtain ⟨-, -, h3⟩ := arcHeight_facts (ht0 i) (ht1 i)
    obtain ⟨-, -, h4⟩ := arcHeight_facts (ht0 j) (ht1 j)
    have h5 := hsep i j hij
    have e : sqDist ((1 / 2 : ℝ) • (c + r • arcPoint (t i)) +
        (1 / 2 : ℝ) • (c + r • arcPoint (t j))) c =
        r ^ 2 * (1 - (t i - t j) ^ 2 / 2 - 3 / 2 * (arcHeight (t i) - arcHeight (t j)) ^ 2) := by
      have e1 : sqDist ((1 / 2 : ℝ) • (c + r • arcPoint (t i)) +
          (1 / 2 : ℝ) • (c + r • arcPoint (t j))) c = r ^ 2 *
          ((2 * t i ^ 2 + 6 * arcHeight (t i) ^ 2) / 2 +
            (2 * t j ^ 2 + 6 * arcHeight (t j) ^ 2) / 2 -
            (t i - t j) ^ 2 / 2 - 3 / 2 * (arcHeight (t i) - arcHeight (t j)) ^ 2) := by
        simp only [sqDist, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          arcPoint_apply]
        ring
      rw [e1, h3, h4]
      ring
    rw [e]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)) hr2
    nlinarith [sq_nonneg (arcHeight (t i) - arcHeight (t j))]

/-! ### The number of parameters -/

/-- **A game on three states has six free numbers** (Gilboa, p. 227): there are `2 ^ 3 = 8` events,
and a non-additive probability is determined by its values at the six events other than `∅`
and `S`. -/
theorem claim_18_2_six_numbers : Fintype.card (Finset (Fin 3)) = 8 ∧
    (Finset.univ.filter fun A : Finset (Fin 3) => A ≠ ∅ ∧ A ≠ Finset.univ).card = 6 ∧
    ∀ v w : Finset (Fin 3) → ℝ, IsCapacity v → IsCapacity w →
      (∀ A, A ≠ ∅ → A ≠ Finset.univ → v A = w A) → v = w := by
  refine ⟨by decide, by decide, fun v w hv hw h => funext fun A => ?_⟩
  by_cases h1 : A = ∅
  · rw [h1, hv.empty, hw.empty]
  by_cases h2 : A = Finset.univ
  · rw [h2, hv.univ, hw.univ]
  exact h A h1 h2

/-! ### The set `C₁` -/

/-- The set `C₁` (Gilboa, p. 227): `2 p₁ ≥ p₂`. -/
def priorsC1 : Set (Fin 3 → ℝ) := {p | IsProbVector p ∧ p 1 ≤ 2 * p 0}

theorem priorsC1_isPriorSet : IsPriorSet priorsC1 ∧ Convex ℝ priorsC1 := by
  refine ⟨⟨⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, by norm_num⟩, ?_,
    fun p hp => hp.1⟩, ?_⟩
  · exact isClosed_isProbVector.inter
      (isClosed_le (continuous_apply 1) (continuous_const.mul (continuous_apply 0)))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hp' ha
    have h2 := mul_le_mul_of_nonneg_left hq' hb
    linarith

/-- **`C₁` is given by a linear inequality but it is not a core** (Gilboa, p. 227), of any set
function `v`: the probability `(0, 2/3, 1/3)` satisfies all constraints of the form `p(A) ≥ α`
that hold on `C₁`, but it is not in `C₁`. -/
theorem claim_18_2_C1 : FinitelyDescribed priorsC1 ∧
    ∀ v : Finset (Fin 3) → ℝ, priorsC1 ≠ priorCore v := by
  constructor
  · refine ⟨{(![2, -1, 0], 0)}, ∅, ?_⟩
    ext p
    simp only [priorsC1, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Finset.notMem_empty,
      false_imp_iff, implies_true, and_true]
    refine and_congr_right fun _ => ?_
    have e : priorMean p ![2, -1, 0] = 2 * p 0 - p 1 := by
      simp [priorMean, Fin.sum_univ_three]
      ring
    rw [e]
    exact sub_nonneg.symm
  · intro v hv
    have hprob : ∀ p : Fin 3 → ℝ, 0 ≤ p 0 → 0 ≤ p 1 → 0 ≤ p 2 → p 0 + p 1 + p 2 = 1 →
        IsProbVector p := fun p h0 h1 h2 h3 =>
      ⟨fun s => by fin_cases s <;> assumption, by rw [Fin.sum_univ_three, h3]⟩
    have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ priorCore v := by
      rw [← hv]
      exact ⟨hprob _ (by simp) (by simp) (by simp) (by simp), by simp⟩
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ priorCore v := by
      rw [← hv]
      exact ⟨hprob _ (by simp) (by simp) (by simp) (by simp), by simp⟩
    have h3 : (![1 / 3, 2 / 3, 0] : Fin 3 → ℝ) ∈ priorCore v := by
      rw [← hv]
      exact ⟨hprob _ (by norm_num) (by norm_num) (by simp) (by norm_num), by norm_num⟩
    have h4 : (![0, 2 / 3, 1 / 3] : Fin 3 → ℝ) ∈ priorCore v := by
      refine ⟨hprob _ (by simp) (by norm_num) (by norm_num) (by norm_num), fun A => ?_⟩
      have a1 := h1.2 A
      have a2 := h2.2 A
      have a3 := h3.2 A
      have e : ∀ p : Fin 3 → ℝ, probSet p A = (if 0 ∈ A then p 0 else 0) +
          (if 1 ∈ A then p 1 else 0) + if 2 ∈ A then p 2 else 0 := fun p => by
        rw [probSet, ← Fin.sum_univ_three fun s => if s ∈ A then p s else 0, Finset.sum_ite_mem,
          Finset.univ_inter]
      rw [e] at a1 a2 a3 ⊢
      by_cases b0 : (0 : Fin 3) ∈ A <;> by_cases b1 : (1 : Fin 3) ∈ A <;>
        by_cases b2 : (2 : Fin 3) ∈ A <;> simp [b0, b1, b2] at a1 a2 a3 ⊢ <;> linarith
    rw [← hv] at h4
    have := h4.2
    norm_num at this

/-- **Conditional probabilities** (Gilboa, p. 227): knowing `p({1} | {1, 2}) ≥ 1/3` is the
constraint `2 p₁ ≥ p₂`. -/
theorem claim_18_2_conditional {p : Fin 3 → ℝ} (h : 0 < probSet p {0, 1}) :
    1 / 3 ≤ probSet p {0} / probSet p {0, 1} ↔ p 1 ≤ 2 * p 0 := by
  rw [div_le_div_iff₀ (by norm_num) h]
  simp only [probSet, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  constructor <;> intro h <;> linarith

/-! ### The set `C₂` -/

/-- The set `C₂` as printed (Gilboa, p. 228): the probabilities at Euclidean distance less than
`.2` from `(1/2, 1/2, 0)`. -/
def priorsC2 : Set (Fin 3 → ℝ) := {p | IsProbVector p ∧ √(sqDist p ![1 / 2, 1 / 2, 0]) < 1 / 5}

/-- The set `C₂` with a weak inequality, so that it is closed as p. 227 requires. -/
def priorsC2Closed : Set (Fin 3 → ℝ) :=
  {p | IsProbVector p ∧ √(sqDist p ![1 / 2, 1 / 2, 0]) ≤ 1 / 5}

theorem centre_C2_facts : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 / 4 → 0 ≤ t → t ≤ 1 / 2 →
    IsProbVector ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) + r • arcPoint t) := by
  intro r t hr hr' ht ht'
  obtain ⟨h1, h2, -⟩ := arcHeight_facts ht ht'
  have h3 := mul_nonneg hr h1
  have h4 : r * arcHeight t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' h2 h1 (by norm_num)
  have h5 := mul_nonneg hr ht
  have h6 : r * t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' ht' ht (by norm_num)
  constructor
  · intro s
    fin_cases s <;> simp [arcPoint] <;> nlinarith
  · simp [Fin.sum_univ_three, arcPoint]
    ring

/-- **`C₂` cannot be described by finitely many inequalities** (Gilboa, p. 228), as printed and
with a weak inequality; in particular it is not a core. -/
theorem claim_18_2_C2 : ¬ FinitelyDescribed priorsC2 ∧ ¬ FinitelyDescribed priorsC2Closed ∧
    ∀ v : Finset (Fin 3) → ℝ, priorsC2 ≠ priorCore v ∧ priorsC2Closed ≠ priorCore v := by
  have h1 : ¬ FinitelyDescribed priorsC2 :=
    disc_not_finitelyDescribed (ρ := 1 / 5) (by norm_num) (by norm_num) centre_C2_facts
      (fun p hp h => ⟨hp, (Real.sqrt_lt' (by norm_num)).2 h⟩)
      fun p hp => ((Real.sqrt_lt' (by norm_num)).1 hp.2).le
  have h2 : ¬ FinitelyDescribed priorsC2Closed :=
    disc_not_finitelyDescribed (ρ := 1 / 5) (by norm_num) (by norm_num) centre_C2_facts
      (fun p hp h => ⟨hp, ((Real.sqrt_lt' (by norm_num)).2 h).le⟩)
      fun p hp => (Real.sqrt_le_left (by norm_num)).1 hp.2
  exact ⟨h1, h2, fun v => ⟨fun h => h1 (h ▸ priorCore_finitelyDescribed v),
    fun h => h2 (h ▸ priorCore_finitelyDescribed v)⟩⟩

/-- The version of `C₂` with a weak inequality is a closed convex set of priors. -/
theorem priorsC2Closed_isPriorSet : IsPriorSet priorsC2Closed ∧ Convex ℝ priorsC2Closed := by
  have e : ∀ p, √(sqDist p ![1 / 2, 1 / 2, 0]) ≤ 1 / 5 ↔
      sqDist p ![1 / 2, 1 / 2, 0] ≤ (1 / 5) ^ 2 := fun p => Real.sqrt_le_left (by norm_num)
  refine ⟨⟨⟨![1 / 2, 1 / 2, 0], ⟨fun s => ?_, ?_⟩, ?_⟩, ?_, fun p hp => hp.1⟩, ?_⟩
  · fin_cases s <;> simp
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [sqDist]
  · exact isClosed_isProbVector.inter
      (isClosed_le (Real.continuous_sqrt.comp (sqDist_continuous _)) continuous_const)
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
    rw [e] at hp' hq' ⊢
    refine (sqDist_combo_le p q _ ha hb hab).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hp' ha
    have h2 := mul_le_mul_of_nonneg_left hq' hb
    have h3 : ((1 : ℝ) / 5) ^ 2 = a * (1 / 5) ^ 2 + b * (1 / 5) ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- **`C₂` as printed is not closed** (Gilboa, p. 228), while the maxmin rule on p. 227 is stated
for closed sets of probabilities. The closed version is `priorsC2Closed`. -/
theorem claim_18_2_C2_not_closed : ¬ IsClosed priorsC2 := by
  intro hcl
  let F : ℝ → Fin 3 → ℝ := fun x => ![1 / 2 - x, 1 / 2 + x, 0]
  have hF : Continuous F := by
    refine continuous_pi fun s => ?_
    fin_cases s <;> simp only [F] <;> fun_prop
  have hd : ∀ x, sqDist (F x) ![1 / 2, 1 / 2, 0] = 2 * x ^ 2 := fun x => by
    simp [F, sqDist, Fin.sum_univ_three]
    ring
  have h1 : IsClosed (F ⁻¹' priorsC2) := hcl.preimage hF
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (x ∈ F ⁻¹' priorsC2 ↔ 2 * x ^ 2 < 1 / 25) := by
    intro x h0 h1
    have hp : IsProbVector (F x) := by
      constructor
      · intro s
        fin_cases s <;> simp [F] <;> linarith
      · simp [F, Fin.sum_univ_three]
        ring
    change IsProbVector (F x) ∧ √(sqDist (F x) ![1 / 2, 1 / 2, 0]) < 1 / 5 ↔ _
    rw [hd, Real.sqrt_lt' (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · exact fun h => ⟨hp, by linarith⟩
  -- the boundary point is a limit of points of the set
  let x₀ : ℝ := √(1 / 50)
  have hx0 : 0 < x₀ := Real.sqrt_pos.2 (by norm_num)
  have hx : x₀ ^ 2 = 1 / 50 := Real.sq_sqrt (by norm_num)
  have hx1 : x₀ ≤ 1 / 2 := by nlinarith
  have hmem : x₀ ∈ closure (Set.Ioo 0 x₀) := by
    rw [closure_Ioo hx0.ne]
    exact ⟨hx0.le, le_rfl⟩
  have hsub : Set.Ioo 0 x₀ ⊆ F ⁻¹' priorsC2 := fun x hx' => by
    refine (h2 x hx'.1.le (hx'.2.le.trans hx1)).2 ?_
    nlinarith [hx'.1, hx'.2]
  have h3 := (h2 x₀ hx0.le hx1).1 (closure_minimal hsub h1 hmem)
  rw [hx] at h3
  norm_num at h3

/-! ### The set `C₃` -/

/-- The set `C₃` with a general bound `b` (Gilboa, p. 228, where `b = .1`): the sum of the squared
distances to `(1/2, 1/2, 0)` and `(0, 1/2, 1/2)` is less than `b`. -/
def priorsC3 (b : ℝ) : Set (Fin 3 → ℝ) :=
  {p | IsProbVector p ∧ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] < b}

/-- The set `C₃` with a weak inequality. -/
def priorsC3Closed (b : ℝ) : Set (Fin 3 → ℝ) :=
  {p | IsProbVector p ∧ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] ≤ b}

/-- The sum of the squared distances to two points, in terms of the distance to the midpoint. -/
theorem sqDist_two_points (p : Fin 3 → ℝ) :
    sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] =
      2 * sqDist p ![1 / 4, 1 / 2, 1 / 4] + 1 / 4 := by
  simp [sqDist, Fin.sum_univ_three]
  ring

/-- **`C₃` as printed is empty** (Gilboa, p. 228): the sum of the two squared distances is at least
`1/4` for every vector, so no probability has a sum below `.1`. In particular, against the text,
finitely many inequalities describe it. -/
theorem claim_18_2_C3_printed_false :
    (∀ p : Fin 3 → ℝ, 1 / 4 ≤ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2]) ∧
      priorsC3 (1 / 10) = ∅ ∧ FinitelyDescribed (priorsC3 (1 / 10)) := by
  have h1 : ∀ p : Fin 3 → ℝ,
      1 / 4 ≤ sqDist p ![1 / 2, 1 / 2, 0] + sqDist p ![0, 1 / 2, 1 / 2] := fun p => by
    rw [sqDist_two_points]
    have : 0 ≤ sqDist p ![1 / 4, 1 / 2, 1 / 4] := Finset.sum_nonneg fun s _ => sq_nonneg _
    linarith
  have h2 : priorsC3 (1 / 10) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have := h1 p
    linarith [hp.2]
  refine ⟨h1, h2, ∅, {(fun _ => 0, 1)}, ?_⟩
  rw [h2]
  refine (Set.eq_empty_of_forall_notMem ?_).symm
  rintro p ⟨-, -, hp⟩
  have := hp _ (Finset.mem_singleton_self _)
  simp only [priorMean, mul_zero, Finset.sum_const_zero] at this
  linarith

theorem centre_C3_facts : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 / 4 → 0 ≤ t → t ≤ 1 / 2 →
    IsProbVector ((![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) + r • arcPoint t) := by
  intro r t hr hr' ht ht'
  obtain ⟨h1, h2, -⟩ := arcHeight_facts ht ht'
  have h3 := mul_nonneg hr h1
  have h4 : r * arcHeight t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' h2 h1 (by norm_num)
  have h5 := mul_nonneg hr ht
  have h6 : r * t ≤ 1 / 4 * (1 / 2) := mul_le_mul hr' ht' ht (by norm_num)
  constructor
  · intro s
    fin_cases s <;> simp [arcPoint] <;> nlinarith
  · simp [Fin.sum_univ_three, arcPoint]
    ring

/-- **`C₃` with a corrected bound** (Gilboa, p. 228): for `1/4 < b < 3/8`, for example `b = .3`,
the set cannot be described by finitely many inequalities, with a strict or a weak inequality, and
it is not a core. -/
theorem claim_18_2_C3 {b : ℝ} (h1 : 1 / 4 < b) (h2 : b < 3 / 8) :
    ¬ FinitelyDescribed (priorsC3 b) ∧ ¬ FinitelyDescribed (priorsC3Closed b) ∧
      ∀ v : Finset (Fin 3) → ℝ, priorsC3 b ≠ priorCore v ∧ priorsC3Closed b ≠ priorCore v := by
  have h0 : 0 < (b - 1 / 4) / 2 := by linarith
  have hρ : √((b - 1 / 4) / 2) ^ 2 = (b - 1 / 4) / 2 := Real.sq_sqrt h0.le
  have hρ1 : √((b - 1 / 4) / 2) < 1 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have h3 : ¬ FinitelyDescribed (priorsC3 b) :=
    disc_not_finitelyDescribed (Real.sqrt_pos.2 h0) hρ1 centre_C3_facts
      (fun p hp h => ⟨hp, by rw [sqDist_two_points]; rw [hρ] at h; linarith⟩)
      fun p hp => by
        have := hp.2
        rw [sqDist_two_points] at this
        rw [hρ]
        linarith
  have h4 : ¬ FinitelyDescribed (priorsC3Closed b) :=
    disc_not_finitelyDescribed (Real.sqrt_pos.2 h0) hρ1 centre_C3_facts
      (fun p hp h => ⟨hp, by rw [sqDist_two_points]; rw [hρ] at h; linarith⟩)
      fun p hp => by
        have := hp.2
        rw [sqDist_two_points] at this
        rw [hρ]
        linarith
  exact ⟨h3, h4, fun v => ⟨fun h => h3 (h ▸ priorCore_finitelyDescribed v),
    fun h => h4 (h ▸ priorCore_finitelyDescribed v)⟩⟩

/-- The corrected `C₃` with a weak inequality is a closed convex set of priors. -/
theorem priorsC3Closed_isPriorSet {b : ℝ} (hb : 1 / 4 ≤ b) :
    IsPriorSet (priorsC3Closed b) ∧ Convex ℝ (priorsC3Closed b) := by
  refine ⟨⟨⟨![1 / 4, 1 / 2, 1 / 4], ⟨fun s => ?_, ?_⟩, ?_⟩, ?_, fun p hp => hp.1⟩, ?_⟩
  · fin_cases s <;> simp
  · simp [Fin.sum_univ_three]
    norm_num
  · rw [sqDist_two_points]
    simpa [sqDist] using hb
  · exact isClosed_isProbVector.inter
      (isClosed_le ((sqDist_continuous _).add (sqDist_continuous _)) continuous_const)
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a c ha hc hac
    refine ⟨isProbVector_combo hp hq ha hc hac, ?_⟩
    have h1 := sqDist_combo_le p q ![1 / 2, 1 / 2, 0] ha hc hac
    have h2 := sqDist_combo_le p q ![0, 1 / 2, 1 / 2] ha hc hac
    have h3 := mul_le_mul_of_nonneg_left hp' ha
    have h4 := mul_le_mul_of_nonneg_left hq' hc
    have h5 : b = a * b + c * b := by rw [← add_mul, hac, one_mul]
    linarith

/-! ### Maxmin expected utility is not a special case of Choquet expected utility -/

/-- **Maxmin preferences without a Choquet representation** (Gilboa, pp. 227-228): for each of the
three (closed) sets of the text the maxmin preference satisfies the axioms of Theorem 9, but it
has no Choquet expected utility representation, because the set is not a core. -/
theorem claim_18_2_maxmin_not_choquet {C : Set (Fin 3 → ℝ)}
    (hC : C = priorsC1 ∨ C = priorsC2Closed ∨ C = priorsC3Closed (3 / 10)) :
    let R : Act (Fin 3) Bool → Act (Fin 3) Bool → Prop := fun f g =>
      maxminValue C prizeUtility g ≤ maxminValue C prizeUtility f
    MaxminAxioms R ∧ ¬ SchmeidlerAxioms R := by
  intro R
  have h1 : (IsPriorSet C ∧ Convex ℝ C) ∧ ∀ v : Finset (Fin 3) → ℝ, C ≠ priorCore v := by
    rcases hC with rfl | rfl | rfl
    · exact ⟨priorsC1_isPriorSet, claim_18_2_C1.2⟩
    · exact ⟨priorsC2Closed_isPriorSet, fun v => (claim_18_2_C2.2.2 v).2⟩
    · exact ⟨priorsC3Closed_isPriorSet (by norm_num),
        fun v => ((claim_18_2_C3 (by norm_num) (by norm_num)).2.2 v).2⟩
  obtain ⟨h2, h3⟩ := theorem_9_instance (S := Fin 3) (u := prizeUtility) h1.1.1 h1.1.2
    ⟨true, false, by norm_num [prizeUtility]⟩
  refine ⟨h3, fun h => ?_⟩
  obtain ⟨v, u, h4⟩ := theorem_8.1 h
  exact h1.2 v (claim_18_2_both h4 h2).2

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Interpretation, variations and an application of maxmin expected utility

Gilboa, *Theory of Decision under Uncertainty*, Sections 18.4, 18.5 and 18.8 (pp. 230-238).

* Two states with the probability of the first one in an interval: Ellsberg's unknown urn with all
  probabilities and with `[.4, .6]` (pp. 230-231). The second set is the core of the capacity of
  the unknown coin of p. 208.
* Second-order probabilities without a non-linearity reduce to one prior (p. 232).
* Maxmin expected utility as the case of a cost function with values `0` and `∞` (p. 232). The
  book calls the cost function concave; it is convex.
* Dow and Werlang's interval of prices without trade (pp. 236-237).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility Topkis.ConvexGames

/-! ### Two states -/

/-- The probabilities on two states that give the first state a probability in `[a, b]`. -/
def intervalPriors (a b : ℝ) : Set (Fin 2 → ℝ) := {p | IsProbVector p ∧ a ≤ p 0 ∧ p 0 ≤ b}

theorem isProbVector_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : IsProbVector ![x, 1 - x] := by
  constructor
  · intro s
    fin_cases s
    · exact h0
    · exact sub_nonneg.2 h1
  · simp

theorem priorMean_two {p : Fin 2 → ℝ} (hp : IsProbVector p) (φ : Fin 2 → ℝ) :
    priorMean p φ = p 0 * φ 0 + (1 - p 0) * φ 1 := by
  have := hp.total
  rw [Fin.sum_univ_two] at this
  rw [priorMean, Fin.sum_univ_two, ← this]
  ring

theorem intervalPriors_isPriorSet {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    IsPriorSet (intervalPriors a b) ∧ Convex ℝ (intervalPriors a b) := by
  refine ⟨⟨⟨![a, 1 - a], isProbVector_two h0 (hab.trans h1), le_rfl, hab⟩, ?_, fun p hp => hp.1⟩,
    ?_⟩
  · exact isClosed_isProbVector.inter
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const))
  · rintro p ⟨hp, hp1, hp2⟩ q ⟨hq, hq1, hq2⟩ c d hc hd hcd
    have h2 := mul_le_mul_of_nonneg_left hp1 hc
    have h3 := mul_le_mul_of_nonneg_left hq1 hd
    have h4 := mul_le_mul_of_nonneg_left hp2 hc
    have h5 := mul_le_mul_of_nonneg_left hq2 hd
    have h6 : a = c * a + d * a := by rw [← add_mul, hcd, one_mul]
    have h7 : b = c * b + d * b := by rw [← add_mul, hcd, one_mul]
    refine ⟨isProbVector_combo hp hq hc hd hcd, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith

/-- The minimal expected value over an interval of probabilities is attained at an end point. -/
theorem minExp_intervalPriors {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1)
    (φ : Fin 2 → ℝ) : minExp (intervalPriors a b) φ =
      min (a * φ 0 + (1 - a) * φ 1) (b * φ 0 + (1 - b) * φ 1) := by
  obtain ⟨hC, -⟩ := intervalPriors_isPriorSet h0 hab h1
  refine le_antisymm (le_min ?_ ?_) (le_minExp hC.nonempty fun p hp => ?_)
  · have h2 := isProbVector_two h0 (hab.trans h1)
    have h3 := minExp_le hC.prob φ (p := ![a, 1 - a]) ⟨h2, le_rfl, hab⟩
    rwa [priorMean_two h2] at h3
  · have h2 := isProbVector_two (h0.trans hab) h1
    have h3 := minExp_le hC.prob φ (p := ![b, 1 - b]) ⟨h2, hab, le_rfl⟩
    rwa [priorMean_two h2] at h3
  · rw [priorMean_two hp.1]
    rcases le_total (φ 0) (φ 1) with h | h
    · refine (min_le_right _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hp.2.2) (sub_nonneg.2 h)]
    · refine (min_le_left _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hp.2.1) (sub_nonneg.2 h)]

/-- The interval `[0, 1]` is the set of all probabilities. -/
theorem intervalPriors_zero_one : intervalPriors 0 1 = {p | IsProbVector p} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h.nonneg 0, isProbVector_le_one h 0⟩⟩

/-! ### Interpretation of the set of priors (Section 18.4) -/

theorem utilityOf_coinBet : utilityOf prizeUtility (coinBet 0) = ![100, 0] ∧
    utilityOf prizeUtility (coinBet 1) = ![0, 100] :=
  ⟨claim_16_4_hedging.2.1, claim_16_4_hedging.1⟩

/-- **All probabilities are possible** (Gilboa, pp. 230-231): with `C₁ = {(p, 1 - p) | 0 ≤ p ≤ 1}`
the bet that pays `100` on red and nothing on black is equivalent to getting nothing for sure. -/
theorem claim_18_4_all_priors (s : Fin 2) :
    maxminValue (intervalPriors 0 1) prizeUtility (coinBet s) = 0 ∧
    maxminValue (intervalPriors 0 1) prizeUtility (constAct (Fin 2) (PureLottery false)) = 0 := by
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  constructor
  · fin_cases s
    · change minExp _ (utilityOf prizeUtility (coinBet 0)) = 0
      rw [e0, minExp_intervalPriors le_rfl zero_le_one le_rfl]
      simp
    · change minExp _ (utilityOf prizeUtility (coinBet 1)) = 0
      rw [e1, minExp_intervalPriors le_rfl zero_le_one le_rfl]
      simp
  · rw [maxminValue_const (intervalPriors_isPriorSet le_rfl zero_le_one le_rfl).1,
      expectedUtility_pure]
    simp [prizeUtility]

/-- **A smaller set of priors** (Gilboa, p. 231): with `C₂ = {(p, 1 - p) | .4 ≤ p ≤ .6}` the bets
on the two colours are worth `40`. They are strictly better than nothing and strictly worse than
the same bets on an urn with known probabilities `1/2`, and the preference satisfies the axioms of
Theorem 9. -/
theorem claim_18_4_smaller_set (s : Fin 2) :
    maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility (coinBet s) = 40 ∧
    maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility
      (constAct (Fin 2) (PureLottery false)) = 0 ∧
    maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility
      (constAct (Fin 2) fairLottery) = 50 ∧
    MaxminAxioms fun f g : Act (Fin 2) Bool =>
      maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility g ≤
        maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility f := by
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  obtain ⟨h1, h2⟩ := intervalPriors_isPriorSet (a := 2 / 5) (b := 3 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, (theorem_9_instance h1 h2 ⟨true, false, by norm_num [prizeUtility]⟩).2⟩
  · fin_cases s
    · change minExp _ (utilityOf prizeUtility (coinBet 0)) = 40
      rw [e0, minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · change minExp _ (utilityOf prizeUtility (coinBet 1)) = 40
      rw [e1, minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
      norm_num
  · rw [maxminValue_const h1, expectedUtility_pure]
    simp [prizeUtility]
  · rw [maxminValue_const h1, fairLottery_utility]

/-- **The set `C₂` is a core**: it is the core of the capacity of the unknown coin of p. 208, with
`v(H) = v(T) = .4`, which is convex. So the decision maker of p. 231 is the one of p. 208. -/
theorem claim_18_4_core : IsConvexGame coinCapacity ∧
    priorCore coinCapacity = intervalPriors (2 / 5) (3 / 5) := by
  have h0 := claim_16_1_unknown_coin
  have hu : (Finset.univ : Finset (Fin 2)) = {0} ∪ {1} := by decide
  have hsub : ∀ A : Finset (Fin 2), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by decide
  constructor
  · refine isConvexGame_iff.2 ⟨h0.1.empty, fun A B => ?_⟩
    have hc : ∀ A : Finset (Fin 2), coinCapacity A = (2 * (A.card : ℝ) +
        (if A.card = 2 then 1 else 0 : ℕ)) / 5 := by
      intro A
      rcases hsub A with rfl | rfl | rfl | rfl <;> simp [coinCapacity]
      norm_num
    have h1 : ∀ A B : Finset (Fin 2), 2 * A.card + (if A.card = 2 then 1 else 0) +
        (2 * B.card + (if B.card = 2 then 1 else 0)) ≤
        2 * (A ∪ B).card + (if (A ∪ B).card = 2 then 1 else 0) +
        (2 * (A ∩ B).card + (if (A ∩ B).card = 2 then 1 else 0)) := by decide
    have h2 : (2 * (A.card : ℝ) + (if A.card = 2 then 1 else 0 : ℕ)) +
        (2 * (B.card : ℝ) + (if B.card = 2 then 1 else 0 : ℕ)) ≤
        (2 * ((A ∪ B).card : ℝ) + (if (A ∪ B).card = 2 then 1 else 0 : ℕ)) +
        (2 * ((A ∩ B).card : ℝ) + (if (A ∩ B).card = 2 then 1 else 0 : ℕ)) := by
      exact_mod_cast h1 A B
    rw [hc, hc, hc, hc]
    linarith
  · ext p
    refine and_congr_right fun hp => ?_
    have ht := hp.total
    rw [Fin.sum_univ_two] at ht
    constructor
    · intro h
      have h1 := h {0}
      have h2 := h {1}
      rw [h0.2.1, probSet, Finset.sum_singleton] at h1
      rw [h0.2.2.1, probSet, Finset.sum_singleton] at h2
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩ A
      rcases hsub A with rfl | rfl | rfl | rfl
      · rw [h0.1.empty]
        simp [probSet]
      · rw [h0.2.1, probSet, Finset.sum_singleton]
        exact h1
      · rw [h0.2.2.1, probSet, Finset.sum_singleton]
        linarith
      · rw [h0.1.univ, probSet, hp.total]

/-! ### Variations (Section 18.5) -/

variable {S : Type*} [Fintype S]

/-- **A prior over priors without a non-linearity is one prior** (Gilboa, p. 232): the expectation
with respect to second-order probabilities `μ` of the expected values is the expected value for
the average probability. -/
theorem claim_18_5_second_order {J : Type*} [Fintype J] {μ : J → ℝ} (hμ : IsProbVector μ)
    {p : J → S → ℝ} (hp : ∀ j, IsProbVector (p j)) :
    IsProbVector (fun s => ∑ j, μ j * p j s) ∧
      ∀ φ : S → ℝ, ∑ j, μ j * priorMean (p j) φ = priorMean (fun s => ∑ j, μ j * p j s) φ := by
  refine ⟨⟨fun s => Finset.sum_nonneg fun j _ => mul_nonneg (hμ.nonneg j) ((hp j).nonneg s), ?_⟩,
    fun φ => ?_⟩
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hp _).total, mul_one, hμ.total]
  · simp only [priorMean, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring

/-- The value of a function under a cost of probabilities (Gilboa, p. 232, after Maccheroni,
Marinacci and Rustichini): the infimum of `∫ φ dp + c(p)` over all probabilities `p`. The cost is
in `[0, ∞]`. -/
noncomputable def costValue (c : (S → ℝ) → ENNReal) (φ : S → ℝ) : EReal :=
  ⨅ p : {p : S → ℝ // IsProbVector p}, ((priorMean p.1 φ : ℝ) : EReal) + (c p.1 : EReal)

/-- The cost function with the value `0` on `C` and `∞` elsewhere. -/
noncomputable def indicatorCost (C : Set (S → ℝ)) (p : S → ℝ) : ENNReal := by
  classical exact if p ∈ C then 0 else ⊤

omit [Fintype S] in
theorem indicatorCost_values (C : Set (S → ℝ)) (p : S → ℝ) :
    (p ∈ C → indicatorCost C p = 0) ∧ (p ∉ C → indicatorCost C p = ⊤) :=
  ⟨fun h => by simp [indicatorCost, h], fun h => by simp [indicatorCost, h]⟩

/-- **Maxmin expected utility is the case of a cost function with values `0` and `∞`** (Gilboa,
p. 232): the value for such a cost is the minimal expected value over the set of probabilities
with cost `0`, and every set of priors arises in this way. -/
theorem claim_18_5_cost {C : Set (S → ℝ)} (hC : IsPriorSet C) :
    (∀ φ, costValue (indicatorCost C) φ = ((minExp C φ : ℝ) : EReal)) ∧
      ∀ c : (S → ℝ) → ENNReal, (∀ p, IsProbVector p → c p = 0 ∨ c p = ⊤) →
        (∀ p, p ∈ C ↔ IsProbVector p ∧ c p = 0) →
          ∀ φ, costValue c φ = ((minExp C φ : ℝ) : EReal) := by
  have key : ∀ c : (S → ℝ) → ENNReal, (∀ p, IsProbVector p → c p = 0 ∨ c p = ⊤) →
      (∀ p, p ∈ C ↔ IsProbVector p ∧ c p = 0) →
        ∀ φ, costValue c φ = ((minExp C φ : ℝ) : EReal) := by
    intro c h1 h2 φ
    refine le_antisymm ?_ (le_iInf fun p => ?_)
    · obtain ⟨p, hp, e⟩ := hC.exists_minimizer φ
      refine (iInf_le _ ⟨p, hC.prob p hp⟩).trans (le_of_eq ?_)
      simp only [((h2 p).1 hp).2, e, EReal.coe_ennreal_zero, add_zero]
    · rcases h1 p.1 p.2 with h | h
      · rw [h, EReal.coe_ennreal_zero, add_zero, EReal.coe_le_coe_iff]
        exact minExp_le hC.prob φ ((h2 p.1).2 ⟨p.2, h⟩)
      · rw [h, EReal.coe_ennreal_top, EReal.coe_add_top]
        exact le_top
  refine ⟨key _ (fun p _ => ?_) fun p => ?_, key⟩
  · by_cases hp : p ∈ C
    · exact Or.inl ((indicatorCost_values C p).1 hp)
    · exact Or.inr ((indicatorCost_values C p).2 hp)
  · constructor
    · exact fun hp => ⟨hC.prob p hp, (indicatorCost_values C p).1 hp⟩
    · rintro ⟨-, h⟩
      by_contra hp
      rw [(indicatorCost_values C p).2 hp] at h
      exact ENNReal.top_ne_zero h

/-- A cost function is **convex** on the probabilities. -/
def IsConvexCost (c : (S → ℝ) → ENNReal) : Prop :=
  ∀ p q : S → ℝ, IsProbVector p → IsProbVector q → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    c (a • p + b • q) ≤ ENNReal.ofReal a * c p + ENNReal.ofReal b * c q

/-- A cost function is **concave** on the probabilities. -/
def IsConcaveCost (c : (S → ℝ) → ENNReal) : Prop :=
  ∀ p q : S → ℝ, IsProbVector p → IsProbVector q → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    ENNReal.ofReal a * c p + ENNReal.ofReal b * c q ≤ c (a • p + b • q)

/-- **The cost function of maxmin expected utility is convex**: the cost with values `0` on `C`
and `∞` elsewhere is convex if and only if `C` is convex. The draft (p. 232) speaks of a concave
cost function. -/
theorem claim_18_5_cost_convex {C : Set (S → ℝ)} (hC : ∀ p ∈ C, IsProbVector p) :
    IsConvexCost (indicatorCost C) ↔ Convex ℝ C := by
  constructor
  · intro h
    refine convex_iff_forall_pos.2 fun p hp q hq a b ha hb hab => ?_
    have h1 := h p q (hC p hp) (hC q hq) a b ha hb hab
    rw [(indicatorCost_values C p).1 hp, (indicatorCost_values C q).1 hq, mul_zero, mul_zero,
      add_zero] at h1
    by_contra hn
    rw [(indicatorCost_values C _).2 hn] at h1
    exact ENNReal.top_ne_zero (le_antisymm h1 bot_le)
  · intro h p q _ _ a b ha hb hab
    have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
    have hb' : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
    by_cases hp : p ∈ C
    · by_cases hq : q ∈ C
      · rw [(indicatorCost_values C _).1 (h hp hq ha.le hb.le hab)]
        exact bot_le
      · rw [(indicatorCost_values C q).2 hq, ENNReal.mul_top hb', add_top]
        exact le_top
    · rw [(indicatorCost_values C p).2 hp, ENNReal.mul_top ha', top_add]
      exact le_top

/-- **The printed word "concave" is wrong** (Gilboa, p. 232): for the set with the single prior
`(1/2, 1/2)`, which gives expected utility, the cost function is convex and not concave. -/
theorem claim_18_5_concave_printed_false :
    IsConvexCost (indicatorCost {(fun _ => 1 / 2 : Fin 2 → ℝ)}) ∧
      ¬ IsConcaveCost (indicatorCost {(fun _ => 1 / 2 : Fin 2 → ℝ)}) := by
  have hp : IsProbVector (fun _ => 1 / 2 : Fin 2 → ℝ) := ⟨fun _ => by norm_num, by simp⟩
  refine ⟨(claim_18_5_cost_convex fun p h => h ▸ hp).2 (convex_singleton _), fun h => ?_⟩
  have h1 : IsProbVector ![(1 : ℝ), 1 - 1] := isProbVector_two zero_le_one le_rfl
  have h2 : IsProbVector ![(0 : ℝ), 1 - 0] := isProbVector_two le_rfl zero_le_one
  have h3 := h _ _ h1 h2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • ![(1 : ℝ), 1 - 1] + (1 / 2 : ℝ) • ![(0 : ℝ), 1 - 0] =
      fun _ => 1 / 2 := by
    funext s
    fin_cases s <;> simp
  have h4 : ![(1 : ℝ), 1 - 1] ∉ ({fun _ => 1 / 2} : Set (Fin 2 → ℝ)) := fun h => by
    have := congrFun h 0
    norm_num at this
  rw [e, (indicatorCost_values {fun _ => 1 / 2} _).1 (Set.mem_singleton _),
    (indicatorCost_values _ _).2 h4,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne', top_add] at h3
  exact ENNReal.top_ne_zero (le_antisymm h3 bot_le)

/-! ### Prices without trade (Section 18.8) -/

/-- **Dow and Werlang's interval of prices** (Gilboa, pp. 236-237). An agent with linear utility,
the closed set of priors `C` and no initial position wishes to buy one unit of an asset with
payoffs `X` at the price `π` if `X - π` is better than nothing, and wishes to sell if `π - X` is
better than nothing. The agent buys below `J(X)`, sells above `-J(-X)`, and does neither at the
prices in the interval `[J(X), -J(-X)]`, which is not empty. It is a single price exactly if all
priors agree on the expected value of `X`. -/
theorem claim_18_8_no_trade {C : Set (S → ℝ)} (hC : IsPriorSet C) (X : S → ℝ) :
    (∀ price, 0 < minExp C (fun s => X s - price) ↔ price < minExp C X) ∧
    (∀ price, 0 < minExp C (fun s => price - X s) ↔ -minExp C (fun s => -X s) < price) ∧
    (∀ price, (¬ 0 < minExp C (fun s => X s - price) ∧ ¬ 0 < minExp C fun s => price - X s) ↔
      price ∈ Set.Icc (minExp C X) (-minExp C fun s => -X s)) ∧
    minExp C X ≤ -minExp C (fun s => -X s) ∧
    (minExp C X = -minExp C (fun s => -X s) ↔
      ∀ p ∈ C, ∀ q ∈ C, priorMean p X = priorMean q X) := by
  have hneg : ∀ p, priorMean p (fun s => -X s) = -priorMean p X := fun p => by
    simp [priorMean]
  have h1 : ∀ price, 0 < minExp C (fun s => X s - price) ↔ price < minExp C X := fun price => by
    have := minExp_add_const hC X (-price)
    simp only [← sub_eq_add_neg] at this
    rw [this, sub_pos]
  have h2 : ∀ price, 0 < minExp C (fun s => price - X s) ↔
      -minExp C (fun s => -X s) < price := fun price => by
    have := minExp_add_const hC (fun s => -X s) price
    have e : (fun s => -X s + price) = fun s => price - X s := funext fun s => by ring
    rw [e] at this
    rw [this]
    constructor <;> intro h <;> linarith
  have hlow : ∀ p ∈ C, minExp C X ≤ priorMean p X ∧
      priorMean p X ≤ -minExp C fun s => -X s := fun p hp => by
    have h3 := minExp_le hC.prob (fun s => -X s) hp
    rw [hneg] at h3
    exact ⟨minExp_le hC.prob X hp, by linarith⟩
  obtain ⟨p, hp, hpe⟩ := hC.exists_minimizer X
  obtain ⟨q, hq, hqe⟩ := hC.exists_minimizer fun s => -X s
  rw [hneg] at hqe
  refine ⟨h1, h2, fun price => ?_, (hlow p hp).1.trans (hlow p hp).2, fun h a ha b hb => ?_,
    fun h => ?_⟩
  · rw [h1, h2, not_lt, not_lt]
    exact Iff.rfl
  · exact le_antisymm ((hlow a ha).2.trans (h ▸ (hlow b hb).1))
      ((hlow b hb).2.trans (h ▸ (hlow a ha).1))
  · rw [← hpe, ← hqe, neg_neg]
    exact h p hp q hq

/-- **A single prior** (Gilboa, p. 237): a Bayesian agent switches from buying to selling at one
price, the expected value. -/
theorem claim_18_8_single_prior {p : S → ℝ} (hp : IsProbVector p) (X : S → ℝ) (price : ℝ) :
    (0 < minExp {p} (fun s => X s - price) ↔ price < priorMean p X) ∧
      (0 < minExp {p} (fun s => price - X s) ↔ priorMean p X < price) := by
  obtain ⟨h1, h2, -⟩ := claim_18_8_no_trade (singleton_isPriorSet hp).1 X
  refine ⟨by rw [h1, minExp_singleton], ?_⟩
  rw [h2, minExp_singleton]
  have : priorMean p (fun s => -X s) = -priorMean p X := by simp [priorMean]
  rw [this, neg_neg]

/-- **More uncertainty, less trade** (Gilboa, p. 237): with a larger set of priors the interval of
prices without trade is larger. -/
theorem claim_18_8_more_uncertainty {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hD : IsPriorSet D)
    (h : C ⊆ D) (X : S → ℝ) : Set.Icc (minExp C X) (-minExp C fun s => -X s) ⊆
      Set.Icc (minExp D X) (-minExp D fun s => -X s) :=
  Set.Icc_subset_Icc (minExp_anti hC.nonempty hD.prob h X)
    (neg_le_neg (minExp_anti hC.nonempty hD.prob h _))

/-- **The numerical example** (Gilboa, pp. 236-237): for `p ∈ [.4, .6]` and the asset `X` that pays
`1` in the first state and `-1` in the second, both `X` and `-X` are worth `-.2`, and the agent
does not trade at prices between `-.2` and `.2`. -/
theorem claim_18_8_example :
    minExp (intervalPriors (2 / 5) (3 / 5)) ![1, -1] = -1 / 5 ∧
    minExp (intervalPriors (2 / 5) (3 / 5)) (fun s => -![(1 : ℝ), -1] s) = -1 / 5 ∧
    ∀ price, (¬ 0 < minExp (intervalPriors (2 / 5) (3 / 5)) (fun s => ![1, -1] s - price) ∧
      ¬ 0 < minExp (intervalPriors (2 / 5) (3 / 5)) fun s => price - ![1, -1] s) ↔
        price ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) := by
  have h1 : minExp (intervalPriors (2 / 5) (3 / 5)) ![1, -1] = -1 / 5 := by
    rw [minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h2 : minExp (intervalPriors (2 / 5) (3 / 5)) (fun s => -![(1 : ℝ), -1] s) = -1 / 5 := by
    rw [minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h1, h2, fun price => ?_⟩
  rw [(claim_18_8_no_trade (intervalPriors_isPriorSet (by norm_num) (by norm_num)
    (by norm_num)).1 ![1, -1]).2.2.1 price, h1, h2]
  norm_num

/-- **An uncertain initial position** (Gilboa, p. 237, footnote 132): an agent who holds the asset
of the example does not wish to sell it at the price `-.1` with the single prior `(1/2, 1/2)`, but
strictly prefers to sell it with the larger set of priors `[.4, .6]`. -/
theorem footnote_132 :
    intervalPriors (1 / 2) (1 / 2) ⊆ intervalPriors (2 / 5) (3 / 5) ∧
    -1 / 10 < minExp (intervalPriors (1 / 2) (1 / 2)) ![1, -1] ∧
    minExp (intervalPriors (2 / 5) (3 / 5)) ![1, -1] < -1 / 10 := by
  refine ⟨fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_, ?_⟩
  · rw [minExp_intervalPriors (by norm_num) le_rfl (by norm_num)]
    norm_num
  · rw [claim_18_8_example.1]
    norm_num

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cones of utility differences

Tools for the unanimity representation of Section 18.6 of Gilboa, *Theory of Decision under
Uncertainty*. For a relation on acts that satisfies Independence, `f ≽ g` only depends on the
direction of the difference of the utility vectors, so the relation is given by a convex cone of
functions on `S`.

* `closed_cone_priors`: a closed convex cone that contains the nonnegative functions but not the
  constant `-1` consists of the functions with nonnegative expected value for all priors in a
  closed convex set.
* `open_cone_priors`: the same for an open monotone cone and positive expected values.
* `prefCone u R`: the cone of a relation, and its properties under Independence.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-! ### Cones and priors -/

/-- The priors for which all functions of a set have nonnegative expected values. -/
def dualPriors [Fintype S] (K : Set (S → ℝ)) : Set (S → ℝ) :=
  {p | IsProbVector p ∧ ∀ φ ∈ K, 0 ≤ priorMean p φ}

theorem dualPriors_closed_convex [Fintype S] (K : Set (S → ℝ)) :
    IsClosed (dualPriors K) ∧ Convex ℝ (dualPriors K) := by
  constructor
  · have e : dualPriors K = {p | IsProbVector p} ∩ ⋂ φ ∈ K, {p | 0 ≤ priorMean p φ} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [e]
    exact isClosed_isProbVector.inter (isClosed_iInter fun φ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (priorMean_continuous φ))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, fun φ hφ => ?_⟩
    rw [priorMean_combo]
    exact add_nonneg (mul_nonneg ha (hp' φ hφ)) (mul_nonneg hb (hq' φ hφ))

/-- Nonnegative weights that are not all zero are normalized to a probability. -/
theorem normalize_weights [Fintype S] {w : S → ℝ} (h0 : ∀ s, 0 ≤ w s) (h1 : 0 < ∑ s, w s) :
    IsProbVector (fun s => w s / ∑ t, w t) ∧
      ∀ φ, priorMean (fun s => w s / ∑ t, w t) φ = (∑ s, φ s * w s) / ∑ t, w t := by
  refine ⟨⟨fun s => div_nonneg (h0 s) h1.le, ?_⟩, fun φ => ?_⟩
  · rw [← Finset.sum_div, div_self h1.ne']
  · rw [priorMean, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- **Closed cones**: a closed convex cone of functions that contains all nonnegative functions and
does not contain the constant `-1` is the set of functions with nonnegative expected value for all
priors in a nonempty closed convex set. -/
theorem closed_cone_priors [Fintype S] {K : Set (S → ℝ)}
    (hadd : ∀ φ ∈ K, ∀ ψ ∈ K, φ + ψ ∈ K) (hsmul : ∀ a : ℝ, 0 < a → ∀ φ ∈ K, a • φ ∈ K)
    (hpos : ∀ φ : S → ℝ, (∀ s, 0 ≤ φ s) → φ ∈ K) (hcl : IsClosed K)
    (hne : (fun _ => -1 : S → ℝ) ∉ K) : IsPriorSet (dualPriors K) ∧
      ∀ φ, φ ∈ K ↔ ∀ p ∈ dualPriors K, 0 ≤ priorMean p φ := by
  classical
  have hconv : Convex ℝ K := convex_iff_forall_pos.2 fun φ hφ ψ hψ a b ha hb _ =>
    hadd _ (hsmul a ha φ hφ) _ (hsmul b hb ψ hψ)
  have key : ∀ φ₀ ∉ K, ∃ p ∈ dualPriors K, priorMean p φ₀ < 0 := by
    intro φ₀ h0
    obtain ⟨g, c, h1, h2⟩ := geometric_hahn_banach_point_closed hconv hcl h0
    obtain ⟨w, hw⟩ := exists_weights g.toLinearMap
    have hw' : ∀ φ, g φ = ∑ s, φ s * w s := hw
    have hc : c < 0 := by simpa using h2 0 (hpos 0 fun _ => le_rfl)
    have h3 : ∀ φ ∈ K, 0 ≤ g φ := by
      intro φ hφ
      by_contra hn
      have hn' := not_le.1 hn
      have h4 := h2 _ (hsmul (c / g φ) (div_pos_of_neg_of_neg hc hn') φ hφ)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn'.ne] at h4
      exact lt_irrefl _ h4
    have hw0 : ∀ s, 0 ≤ w s := fun s => by
      have h4 := h3 (Pi.single s 1) (hpos _ fun t => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num)
      rw [hw'] at h4
      simpa [Pi.single_apply] using h4
    have hW : 0 < ∑ s, w s := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hw0 s) fun h => ?_
      have h4 : ∀ s, w s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hw0 s).1 h.symm s (Finset.mem_univ s)
      rw [hw'] at h1
      simp only [h4, mul_zero, Finset.sum_const_zero] at h1
      linarith
    obtain ⟨h4, h5⟩ := normalize_weights hw0 hW
    refine ⟨_, ⟨h4, fun φ hφ => ?_⟩, ?_⟩
    · rw [h5, ← hw']
      exact div_nonneg (h3 φ hφ) hW.le
    · rw [h5, ← hw']
      exact div_neg_of_neg_of_pos (h1.trans hc) hW
  obtain ⟨p, hp, -⟩ := key _ hne
  refine ⟨⟨⟨p, hp⟩, (dualPriors_closed_convex K).1, fun p hp => hp.1⟩, fun φ =>
    ⟨fun hφ p hp => hp.2 φ hφ, fun h => ?_⟩⟩
  by_contra hn
  obtain ⟨q, hq, hq'⟩ := key φ hn
  exact absurd (h q hq) (not_le.2 hq')

/-- **Open cones**: a convex cone of functions that is upward closed, contains the constant `1`,
does not contain `0` and contains with every function a uniformly smaller one is the set of
functions with positive expected value for all priors in a nonempty closed convex set. -/
theorem open_cone_priors [Fintype S] {K : Set (S → ℝ)}
    (hadd : ∀ φ ∈ K, ∀ ψ ∈ K, φ + ψ ∈ K) (hsmul : ∀ a : ℝ, 0 < a → ∀ φ ∈ K, a • φ ∈ K)
    (hmono : ∀ φ ∈ K, ∀ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → ψ ∈ K)
    (hone : (fun _ => 1 : S → ℝ) ∈ K) (hzero : (0 : S → ℝ) ∉ K)
    (hopen : ∀ φ ∈ K, ∃ e > 0, (fun s => φ s - e) ∈ K) : IsPriorSet (dualPriors K) ∧
      ∀ φ, φ ∈ K ↔ ∀ p ∈ dualPriors K, 0 < priorMean p φ := by
  classical
  have hconv : Convex ℝ K := convex_iff_forall_pos.2 fun φ hφ ψ hψ a b ha hb _ =>
    hadd _ (hsmul a ha φ hφ) _ (hsmul b hb ψ hψ)
  have hop : IsOpen K := by
    refine Metric.isOpen_iff.2 fun φ hφ => ?_
    obtain ⟨e, he, h⟩ := hopen φ hφ
    refine ⟨e, he, fun ψ hψ => hmono _ h ψ fun s => ?_⟩
    have h1 := (dist_le_pi_dist ψ φ s).trans_lt hψ
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have key : ∀ φ₀ ∉ K, ∃ p ∈ dualPriors K, priorMean p φ₀ ≤ 0 := by
    intro φ₀ h0
    obtain ⟨g, h1⟩ := geometric_hahn_banach_point_open hconv hop h0
    obtain ⟨w, hw⟩ := exists_weights g.toLinearMap
    have hw' : ∀ φ, g φ = ∑ s, φ s * w s := hw
    have h2 : ∀ φ ∈ K, ∀ a : ℝ, 0 < a → g φ₀ < a * g φ := fun φ hφ a ha => by
      have := h1 _ (hsmul a ha φ hφ)
      rwa [map_smul, smul_eq_mul] at this
    have h3 : ∀ φ ∈ K, 0 ≤ g φ := by
      intro φ hφ
      by_contra hn
      have hn' := neg_pos.2 (not_le.1 hn)
      have h4 := h2 φ hφ ((|g φ₀| + 1) / -g φ) (div_pos (by positivity) hn')
      have h5 : (|g φ₀| + 1) / -g φ * g φ = -(|g φ₀| + 1) := by
        have : g φ ≠ 0 := (not_le.1 hn).ne
        field_simp
      rw [h5] at h4
      linarith [neg_abs_le (g φ₀)]
    have h4 : g φ₀ ≤ 0 := by
      by_contra hn
      have hn' := not_le.1 hn
      have h5 := h2 _ hone 1 one_pos
      rw [one_mul] at h5
      have h6 := hn'.trans h5
      have h7 := h2 _ hone (g φ₀ / g fun _ => 1) (div_pos hn' h6)
      rw [div_mul_cancel₀ _ h6.ne'] at h7
      exact lt_irrefl _ h7
    have h1w : g (fun _ => 1) = ∑ s, w s := by simp [hw']
    have hw0 : ∀ s, 0 ≤ w s := by
      intro s
      by_contra hn
      have hn' := not_le.1 hn
      have hs := h3 _ hone
      rw [h1w] at hs
      let W : ℝ := ∑ s, w s
      have hW : 0 < W + 1 := add_pos_of_nonneg_of_pos hs one_pos
      have he : 0 < -w s / (2 * (W + 1)) := div_pos (neg_pos.2 hn') (by linarith)
      have h5 := h3 (fun t => (Pi.single s 1 : S → ℝ) t + -w s / (2 * (W + 1)))
        (hmono _ (hsmul _ he _ hone) _ fun t => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply]
          split_ifs <;> linarith)
      rw [hw'] at h5
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h5
      have h6 : -w s / (2 * (W + 1)) * W ≤ -w s / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
        nlinarith
      change 0 ≤ w s + -w s / (2 * (W + 1)) * W at h5
      linarith
    have hW : 0 < ∑ s, w s := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hw0 s) fun h => ?_
      have h5 : ∀ s, w s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hw0 s).1 h.symm s (Finset.mem_univ s)
      have h6 := h1 _ hone
      rw [hw', hw'] at h6
      simp only [h5, mul_zero, lt_self_iff_false] at h6
    obtain ⟨h5, h6⟩ := normalize_weights hw0 hW
    refine ⟨_, ⟨h5, fun φ hφ => ?_⟩, ?_⟩
    · rw [h6, ← hw']
      exact div_nonneg (h3 φ hφ) hW.le
    · rw [h6, ← hw']
      exact div_nonpos_of_nonpos_of_nonneg h4 hW.le
  obtain ⟨p, hp, -⟩ := key _ hzero
  refine ⟨⟨⟨p, hp⟩, (dualPriors_closed_convex K).1, fun p hp => hp.1⟩, fun φ =>
    ⟨fun hφ p hp => ?_, fun h => ?_⟩⟩
  · obtain ⟨e, he, h1⟩ := hopen φ hφ
    have h2 := hp.2 _ h1
    have h3 := priorMean_affine hp.1 φ 1 (-e)
    simp only [one_mul, ← sub_eq_add_neg] at h3
    rw [h3] at h2
    linarith
  · by_contra hn
    obtain ⟨q, hq, hq'⟩ := key φ hn
    exact absurd (h q hq) (not_lt.2 hq')

/-! ### Weights near the end points -/

/-- An open set of weights that contains `1` contains a weight in `(0, 1)`. -/
theorem exists_weight_near_one {U : Set Weight} (hU : IsOpen U) (h : (1 : Weight) ∈ U) :
    ∃ a ∈ U, 0 < a.val ∧ a.val < 1 := by
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hU 1 h
  have h1 := lt_min he one_pos
  have h2 := min_le_right e 1
  have h3 := min_le_left e 1
  refine ⟨⟨1 - min e 1 / 2, by linarith, by linarith⟩, hs ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |1 - min e 1 / 2 - 1| < e
    rw [abs_lt]
    constructor <;> linarith
  · dsimp only
    linarith
  · dsimp only
    linarith

/-- An open set of weights that contains `0` contains a weight in `(0, 1)`. -/
theorem exists_weight_near_zero {U : Set Weight} (hU : IsOpen U) (h : (0 : Weight) ∈ U) :
    ∃ a ∈ U, 0 < a.val ∧ a.val < 1 := by
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hU 0 h
  have h1 := lt_min he one_pos
  have h2 := min_le_right e 1
  have h3 := min_le_left e 1
  refine ⟨⟨min e 1 / 2, by linarith, by linarith⟩, hs ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |min e 1 / 2 - 0| < e
    rw [abs_lt]
    constructor <;> linarith
  · dsimp only
    linarith
  · dsimp only
    linarith

/-! ### The cone of a relation on acts -/

/-- The cone of the utility differences `k (u ∘ f - u ∘ g)` with `f ≽ g`. -/
def prefCone (u : X → ℝ) (R : Act S X → Act S X → Prop) : Set (S → ℝ) :=
  {φ | ∃ (k : ℝ) (f g : Act S X), 0 < k ∧ R f g ∧
    ∀ s, φ s = k * (utilityOf u f s - utilityOf u g s)}

variable {R : Act S X → Act S X → Prop} {u : X → ℝ}

theorem prefCone_smul {φ : S → ℝ} (h : φ ∈ prefCone u R) {a : ℝ} (ha : 0 < a) :
    a • φ ∈ prefCone u R := by
  obtain ⟨k, f, g, hk, hR, e⟩ := h
  exact ⟨a * k, f, g, mul_pos ha hk, hR, fun s => by
    rw [Pi.smul_apply, smul_eq_mul, e, mul_assoc]⟩

/-- **The cone determines the relation**: under Independence, and if acts with the same utility
vectors can be exchanged, `f ≽ g` iff the difference of the utility vectors is in the cone. -/
theorem prefCone_mem_iff (hI : ActIndependence R)
    (hE : ∀ f f' g g' : Act S X, utilityOf u f = utilityOf u f' → utilityOf u g = utilityOf u g' →
      R f g → R f' g') (f g : Act S X) :
    (fun s => utilityOf u f s - utilityOf u g s) ∈ prefCone u R ↔ R f g := by
  refine ⟨?_, fun h => ⟨1, f, g, one_pos, h, fun s => (one_mul _).symm⟩⟩
  rintro ⟨k, f', g', hk, hR, e⟩
  -- `a f + (1 - a) g'` and `a g + (1 - a) f'` have the same utility for `a = 1 / (1 + k)`
  have h1 : 0 < 1 + k := by linarith
  let a : Weight := ⟨1 / (1 + k), by positivity, (div_le_one h1).2 (by linarith)⟩
  have ha0 : 0 < a.val := one_div_pos.2 h1
  have ha1 : a.val < 1 := (div_lt_one h1).2 (by linarith)
  have hb0 : 0 < (Complement a).val := sub_pos.2 ha1
  have hb1 : (Complement a).val < 1 := sub_lt_self _ ha0
  have h2 : R (Mix a g f') (Mix a g g') := by
    rw [mix_swap a g f', mix_swap a g g']
    exact (hI f' g' g (Complement a) hb0 hb1).1 hR
  refine (hI f g g' a ha0 ha1).2 (hE _ _ _ _ ?_ rfl h2)
  rw [utilityOf_mix, utilityOf_mix]
  funext s
  have h3 := e s
  have h4 : 1 - a.val = k * a.val := by
    simp only [a]
    field_simp
    ring
  rw [h4]
  have h5 : utilityOf u f s = utilityOf u g s + k * (utilityOf u f' s - utilityOf u g' s) := by
    linarith
  rw [h5]
  ring

/-- Under Independence and transitivity the cone is closed under addition. -/
theorem prefCone_add (hI : ActIndependence R) (hT : TransitiveRel R) {φ ψ : S → ℝ}
    (h1 : φ ∈ prefCone u R) (h2 : ψ ∈ prefCone u R) : φ + ψ ∈ prefCone u R := by
  obtain ⟨k, f, g, hk, hR, e⟩ := h1
  obtain ⟨l, f', g', hl, hR', e'⟩ := h2
  have h1 : 0 < k + l := add_pos hk hl
  let a : Weight := ⟨k / (k + l), by positivity, (div_le_one h1).2 (by linarith)⟩
  have ha0 : 0 < a.val := div_pos hk h1
  have ha1 : a.val < 1 := (div_lt_one h1).2 (by linarith)
  have h3 : R (Mix a g f') (Mix a g g') := by
    rw [mix_swap a g f', mix_swap a g g']
    exact (hI f' g' g (Complement a) (sub_pos.2 ha1) (sub_lt_self _ ha0)).1 hR'
  refine ⟨k + l, Mix a f f', Mix a g g', h1, hT _ _ _ ((hI f g f' a ha0 ha1).1 hR) h3,
    fun s => ?_⟩
  rw [utilityOf_mix, utilityOf_mix, Pi.add_apply, e, e']
  simp only [a]
  field_simp
  ring

/-- Every function is a utility difference between an act and a constant act, up to scale; the
constant act can be chosen strictly between the constant acts of two outcomes. -/
theorem exists_act_difference [Finite S] {x y : X} (hxy : u y < u x) (φ ψ : S → ℝ) :
    ∃ (k : ℝ) (f g : Act S X) (P : SimpleLottery X), 0 < k ∧
      (∀ s, utilityOf u f s = k * φ s + ExpectedUtility u P) ∧
      (∀ s, utilityOf u g s = k * ψ s + ExpectedUtility u P) ∧
      u y < ExpectedUtility u P ∧ ExpectedUtility u P < u x := by
  obtain ⟨M, hM, hφ, hψ, -⟩ := exists_common_bound φ ψ 0
  obtain ⟨f, hf⟩ := exists_act_utility u x y hM hφ
  obtain ⟨g, hg⟩ := exists_act_utility u x y hM hψ
  obtain ⟨P, hP⟩ := exists_lottery_utility u x y (M := 1) (t := 0) one_pos (by simp)
  have hP' : ExpectedUtility u P = (u x + u y) / 2 := by rw [hP]; ring
  refine ⟨(u x - u y) / (2 * M), f, g, P, div_pos (sub_pos.2 hxy) (by linarith), fun s => ?_,
    fun s => ?_, ?_, ?_⟩
  · rw [hP', hf]
  · rw [hP', hg]
  · rw [hP']
    linarith
  · rw [hP']
    linarith

/-- Membership in the cone as a comparison of an act with a constant act. -/
theorem prefCone_mem_iff_const (hI : ActIndependence R)
    (hE : ∀ f f' g g' : Act S X, utilityOf u f = utilityOf u f' → utilityOf u g = utilityOf u g' →
      R f g → R f' g') {φ : S → ℝ} {k : ℝ} (hk : 0 < k) {f : Act S X} {P : SimpleLottery X}
    (hf : ∀ s, utilityOf u f s = k * φ s + ExpectedUtility u P) :
    φ ∈ prefCone u R ↔ R f (constAct S P) := by
  rw [← prefCone_mem_iff hI hE]
  have e : (fun s => utilityOf u f s - utilityOf u (constAct S P) s) = k • φ := by
    funext s
    rw [hf, Pi.smul_apply, smul_eq_mul]
    exact add_sub_cancel_right _ _
  rw [e]
  refine ⟨fun h => prefCone_smul h hk, fun h => ?_⟩
  have := prefCone_smul h (inv_pos.2 hk)
  rwa [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at this

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bewley's representation: unanimity over a set of priors

Gilboa, *Theory of Decision under Uncertainty*, Sections 18.6 and 18.7 (pp. 232-235), formula
(26). The book describes the decision rule of Bewley (2002) and cites the axioms; this module
proves the characterization for weak preference in the form of Gilboa, Maccheroni, Marinacci and
Schmeidler (footnote 130): `f ≽ g` iff the expected utility of `f` is at least that of `g` for
every prior in `C`. The strict version is in `BewleyStrict`.

* The axioms (`ObjectiveAxioms`): a preorder that is complete on constant acts, continuous,
  independent, monotone and nontrivial.
* `claim_18_6_bewley`: they hold iff there is a unanimity representation; `claim_18_6_unique`: the
  closed convex set of priors is unique and the utility is unique up to positive affine
  transformations.
* The relation is complete iff `C` is a single prior (p. 232).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-! ### Axioms and representation -/

/-- **Completeness on constant acts**: the decision maker can compare lotteries. -/
def ConstantCompleteness (R : Act S X → Act S X → Prop) : Prop :=
  ∀ P Q : SimpleLottery X, R (constAct S P) (constAct S Q) ∨ R (constAct S Q) (constAct S P)

/-- **Continuity** for incomplete relations: the sets of weights `a` with `a f + (1 - a) g ≽ h` and
with `h ≽ a f + (1 - a) g` are closed. -/
def ClosedMixtures (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h : Act S X, IsClosed {a : Weight | R (Mix a f g) h} ∧
    IsClosed {a : Weight | R h (Mix a f g)}

/-- The axioms of the unanimity representation (Gilboa, pp. 232-235): AA1 without completeness,
completeness on constant acts, continuity, Independence, Monotonicity and AA5. -/
structure ObjectiveAxioms (R : Act S X → Act S X → Prop) : Prop where
  refl : ReflexiveRel R
  trans : TransitiveRel R
  constantCompleteness : ConstantCompleteness R
  continuity : ClosedMixtures R
  independence : ActIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R

variable [Fintype S]

/-- **The unanimity representation (26)** (Gilboa, p. 235): `C` is a nonempty closed convex set of
probabilities, `u` is not constant, and `f ≽ g` iff `∫ E_{f(s)} u dp ≥ ∫ E_{g(s)} u dp` for all
`p ∈ C`. -/
structure IsUnanimityRep (C : Set (S → ℝ)) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  priors : IsPriorSet C
  convex : Convex ℝ C
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔
    ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f)

variable {R : Act S X → Act S X → Prop} {u : X → ℝ} {C : Set (S → ℝ)}

theorem priorMean_constAct {p : S → ℝ} (hp : IsProbVector p) (u : X → ℝ) (P : SimpleLottery X) :
    priorMean p (utilityOf u (constAct S P)) = ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [e, priorMean_const hp]

/-- Expected utility for a prior is affine in mixtures of acts. -/
theorem priorMean_mix (p : S → ℝ) (u : X → ℝ) (a : Weight) (f g : Act S X) :
    priorMean p (utilityOf u (Mix a f g)) =
      a.val * priorMean p (utilityOf u f) + (1 - a.val) * priorMean p (utilityOf u g) := by
  rw [utilityOf_mix, priorMean_add p (fun s => a.val * utilityOf u f s)
    fun s => (1 - a.val) * utilityOf u g s, priorMean_smul, priorMean_smul]

/-! ### The axioms are necessary -/

theorem IsUnanimityRep.const_iff (h : IsUnanimityRep C u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  rw [h.represents]
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := h.priors.nonempty
    have := h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)] at this
  · intro h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)]

/-- The representation in terms of the minimal expected difference. -/
theorem IsUnanimityRep.iff_minExp (h : IsUnanimityRep C u R) (f g : Act S X) :
    R f g ↔ 0 ≤ minExp C fun s => utilityOf u f s - utilityOf u g s := by
  rw [h.represents]
  constructor
  · intro h1
    refine le_minExp h.priors.nonempty fun p hp => ?_
    rw [priorMean_sub]
    exact sub_nonneg.2 (h1 p hp)
  · intro h1 p hp
    have h2 := h1.trans (minExp_le h.priors.prob _ hp)
    rw [priorMean_sub] at h2
    exact sub_nonneg.1 h2

/-- **Necessity of the axioms** for the unanimity representation. -/
theorem IsUnanimityRep.axioms (h : IsUnanimityRep C u R) : ObjectiveAxioms R := by
  have hc1 : ∀ (p : S → ℝ) (f g : Act S X),
      Continuous fun a : Weight => priorMean p (utilityOf u (Mix a f g)) := fun p f g => by
    simp only [priorMean_mix]
    exact (continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨fun f => (h.represents f f).2 fun _ _ => le_rfl, fun f g k h1 h2 => ?_,
    fun P Q => ?_, fun f g k => ⟨?_, ?_⟩, fun f g k a h0 _ => ?_, fun f g hs => ?_,
    ⟨constAct S (PureLottery x), constAct S (PureLottery y), ?_, ?_⟩⟩
  · rw [h.represents] at h1 h2 ⊢
    exact fun p hp => (h2 p hp).trans (h1 p hp)
  · rw [h.const_iff, h.const_iff]
    exact le_total _ _
  · simp only [h.represents, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hc1 p f g)
  · simp only [h.represents, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (hc1 p f g) continuous_const
  · rw [h.represents, h.represents]
    refine forall₂_congr fun p _ => ?_
    rw [priorMean_mix, priorMean_mix, add_le_add_iff_right]
    exact (mul_le_mul_iff_right₀ h0).symm
  · rw [h.represents]
    exact fun p hp => priorMean_mono (h.priors.prob p hp) fun s => (h.const_iff _ _).1 (hs s)
  · rw [h.const_iff, expectedUtility_pure, expectedUtility_pure]
    exact hxy.le
  · rw [h.const_iff, expectedUtility_pure, expectedUtility_pure]
    exact not_le.2 hxy

/-! ### The axioms are sufficient -/

omit [Fintype S] in
/-- Constant acts are ranked by expected utility. -/
theorem ObjectiveAxioms.exists_utility (h : ObjectiveAxioms R) : ∃ u : X → ℝ,
    ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  have hstrict : ∀ P Q : SimpleLottery X, ¬ R (constAct S P) (constAct S Q) →
      StrictPart (fun P Q => R (constAct S P) (constAct S Q)) Q P := fun P Q hn =>
    ⟨(h.constantCompleteness P Q).resolve_left hn, hn⟩
  refine exists_lottery_index (r := fun P Q => R (constAct S P) (constAct S Q))
    ⟨h.constantCompleteness, fun P Q T => h.trans _ _ _⟩ (fun P Q T hPQ hQT => ?_)
    fun P Q T a h0 ha => ?_
  · have h1 := (h.continuity (constAct S P) (constAct S T) (constAct S Q)).2.isOpen_compl
    have h2 := (h.continuity (constAct S P) (constAct S T) (constAct S Q)).1.isOpen_compl
    obtain ⟨a, ha, ha'⟩ := exists_weight_near_one h1 fun hn => hPQ.2 (by
      have : R (constAct S Q) (Mix 1 (constAct S P) (constAct S T)) := hn
      rwa [mix_one] at this)
    obtain ⟨b, hb, hb'⟩ := exists_weight_near_zero h2 fun hn => hQT.2 (by
      have : R (Mix 0 (constAct S P) (constAct S T)) (constAct S Q) := hn
      rwa [mix_zero] at this)
    refine ⟨a, b, ha', hb', hstrict _ _ fun hn => ha ?_, hstrict _ _ fun hn => hb ?_⟩
    · change R (constAct S Q) (Mix a (constAct S P) (constAct S T))
      rwa [mix_constAct]
    · change R (Mix b (constAct S P) (constAct S T)) (constAct S Q)
      rwa [mix_constAct]
  · rw [← mix_constAct, ← mix_constAct]
    exact h.independence _ _ _ a h0 ha

/-- **Bewley's representation, sufficiency** for a given utility of constant acts. -/
theorem ObjectiveAxioms.exists_priors (h : ObjectiveAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    IsUnanimityRep (dualPriors (prefCone u R)) u R := by
  obtain ⟨f₁, g₁, hfg⟩ := h.nontrivial
  have hn := nonconstant_of_not_weak h.monotonicity hu hfg.2
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hn
  have hS := h.nontrivial.nonempty
  have hE : ∀ f f' g g' : Act S X, utilityOf u f = utilityOf u f' →
      utilityOf u g = utilityOf u g' → R f g → R f' g' := fun f f' g g' e1 e2 hR =>
    h.trans _ _ _ (weak_of_utility_le h.monotonicity hu fun s => (congrFun e1 s).le)
      (h.trans _ _ _ hR (weak_of_utility_le h.monotonicity hu fun s => (congrFun e2 s).ge))
  let K := prefCone u R
  have hpos : ∀ φ : S → ℝ, (∀ s, 0 ≤ φ s) → φ ∈ K := by
    intro φ hφ
    obtain ⟨k, f, -, P, hk, hf, -⟩ := exists_act_difference (S := S) hxy φ φ
    refine (prefCone_mem_iff_const h.independence hE hk hf).2
      (weak_of_utility_le h.monotonicity hu fun s => ?_)
    rw [hf]
    exact le_add_of_nonneg_left (mul_nonneg hk.le (hφ s))
  have hadd : ∀ φ ∈ K, ∀ ψ ∈ K, φ + ψ ∈ K := fun φ h1 ψ h2 =>
    prefCone_add h.independence h.trans h1 h2
  -- a function is in the cone if all uniformly larger functions are
  have hlim : ∀ φ : S → ℝ, (∀ e : ℝ, 0 < e → (fun s => φ s + e) ∈ K) → φ ∈ K := by
    intro φ hφ
    obtain ⟨k, f, -, P, hk, hf, -, -, hP⟩ := exists_act_difference (S := S) hxy φ φ
    refine (prefCone_mem_iff_const h.independence hE hk hf).2 ?_
    by_contra hR
    have h1 := (h.continuity f (constAct S (PureLottery x)) (constAct S P)).1.isOpen_compl
    obtain ⟨a, ha, h0, h1⟩ := exists_weight_near_one h1 fun hn => hR (by
      have : R (Mix 1 f (constAct S (PureLottery x))) (constAct S P) := hn
      rwa [mix_one] at this)
    refine ha ?_
    have he : 0 < (1 - a.val) * (u x - ExpectedUtility u P) / (a.val * k) :=
      div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 hP)) (mul_pos h0 hk)
    refine (prefCone_mem_iff_const h.independence hE (mul_pos h0 hk) fun s => ?_).1 (hφ _ he)
    rw [utilityOf_mix]
    change a.val * utilityOf u f s + (1 - a.val) * ExpectedUtility u (PureLottery x) = _
    rw [hf, expectedUtility_pure]
    field_simp
    ring
  have hcl : IsClosed K := by
    refine isClosed_of_closure_subset fun φ hφ => hlim φ fun e he => ?_
    obtain ⟨ψ, hψ, hd⟩ := Metric.mem_closure_iff.1 hφ e he
    have h1 := hadd ψ hψ (fun s => φ s + e - ψ s) (hpos _ fun s => by
      have h2 := (dist_le_pi_dist φ ψ s).trans_lt hd
      rw [Real.dist_eq, abs_lt] at h2
      linarith [h2.1])
    have e1 : ψ + (fun s => φ s + e - ψ s) = fun s => φ s + e := by
      funext s
      rw [Pi.add_apply]
      ring
    rwa [e1] at h1
  have hne : (fun _ => -1 : S → ℝ) ∉ K := by
    intro hm
    have h1 := prefCone_smul hm (sub_pos.2 hxy)
    have e : (u x - u y) • (fun _ => -1 : S → ℝ) = fun s =>
        utilityOf u (constAct S (PureLottery y)) s -
          utilityOf u (constAct S (PureLottery x)) s := by
      funext s
      change (u x - u y) * -1 =
        ExpectedUtility u (PureLottery y) - ExpectedUtility u (PureLottery x)
      rw [expectedUtility_pure, expectedUtility_pure]
      ring
    rw [e] at h1
    have h2 := (hu _ _).1 ((prefCone_mem_iff h.independence hE _ _).1 h1)
    rw [expectedUtility_pure, expectedUtility_pure] at h2
    exact absurd hxy (not_lt.2 h2)
  obtain ⟨h1, h2⟩ := closed_cone_priors hadd (fun a ha φ hφ => prefCone_smul hφ ha) hpos hcl hne
  refine ⟨h1, (dualPriors_closed_convex _).2, hn, fun f g => ?_⟩
  rw [← prefCone_mem_iff h.independence hE, h2]
  refine forall₂_congr fun p _ => ?_
  rw [priorMean_sub, sub_nonneg]

/-- **Bewley's representation** (Gilboa, pp. 232-235, formula (26)), for weak preference: a
relation on acts satisfies the axioms `ObjectiveAxioms` if and only if there are a nonempty closed
convex set `C` of probabilities and a non-constant `u` such that `f ≽ g` iff the expected utility
of `f` is at least the one of `g` for every prior in `C`. -/
theorem claim_18_6_bewley : ObjectiveAxioms R ↔
    ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsUnanimityRep C u R := by
  refine ⟨fun h => ?_, fun ⟨C, u, h⟩ => h.axioms⟩
  obtain ⟨u, hu⟩ := h.exists_utility
  exact ⟨_, u, h.exists_priors hu⟩

/-- **An instance**: every closed convex set of priors and every non-constant utility define a
unanimity relation that satisfies the axioms. -/
theorem claim_18_6_instance (hC : IsPriorSet C) (hC' : Convex ℝ C) (hu : ∃ x y, u x ≠ u y) :
    IsUnanimityRep C u (fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f)) ∧
    ObjectiveAxioms (fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f)) := by
  have h : IsUnanimityRep C u fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f) :=
    ⟨hC, hC', hu, fun _ _ => Iff.rfl⟩
  exact ⟨h, h.axioms⟩

/-! ### Uniqueness -/

/-- Closed convex sets of priors for which the same functions have nonnegative expected values
are equal. -/
theorem eq_of_nonneg_iff {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hC' : Convex ℝ C)
    (hD : IsPriorSet D) (hD' : Convex ℝ D) (h : ∀ φ, 0 ≤ minExp C φ ↔ 0 ≤ minExp D φ) : C = D := by
  refine eq_of_minExp_eq hC hC' hD hD' fun φ => ?_
  have h1 := h fun s => φ s + -minExp C φ
  have h2 := h fun s => φ s + -minExp D φ
  rw [minExp_add_const hC, minExp_add_const hD] at h1 h2
  have h3 := h1.1 (by linarith)
  have h4 := h2.2 (by linarith)
  linarith

theorem IsUnanimityRep.affine (h : IsUnanimityRep C u R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsUnanimityRep C (fun x => a * u x + b) R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨h.priors, h.convex, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
    fun f g => ?_⟩
  have e : ∀ f : Act S X, utilityOf (fun x => a * u x + b) f = fun s => a * utilityOf u f s + b :=
    fun f => funext fun s => expectedUtility_affine_transform u a b (f s)
  rw [h.represents]
  refine forall₂_congr fun p hp => ?_
  rw [e, e, priorMean_affine (h.priors.prob p hp), priorMean_affine (h.priors.prob p hp),
    add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Bewley's representation, uniqueness**: the closed convex set `C` is unique, and `u` is unique
up to positive affine transformations; every such transformation is again a representation. -/
theorem claim_18_6_unique (h : IsUnanimityRep C u R) (C' : Set (S → ℝ)) (u' : X → ℝ) :
    IsUnanimityRep C' u' R ↔ C' = C ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u) (V := u') h.const_iff h'.const_iff
    obtain rfl : u' = fun x => a * u x + b := funext hab
    refine ⟨?_, a, ha, b, hab⟩
    have h1 := h.affine ha b
    refine eq_of_nonneg_iff h'.priors h'.convex h.priors h.convex fun φ => ?_
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h1.nonconstant
    obtain ⟨k, f, -, P, hk, hf, -⟩ :=
      exists_act_difference (S := S) (u := fun x => a * u x + b) hxy φ φ
    have e : (fun s => utilityOf (fun x => a * u x + b) f s -
        utilityOf (fun x => a * u x + b) (constAct S P) s) = fun s => k * φ s := by
      funext s
      rw [hf]
      exact add_sub_cancel_right _ _
    have h2 := h'.iff_minExp f (constAct S P)
    rw [h1.iff_minExp, e, minExp_smul h.priors _ hk.le, minExp_smul h'.priors _ hk.le,
      mul_nonneg_iff_of_pos_left hk, mul_nonneg_iff_of_pos_left hk] at h2
    exact h2.symm
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact h.affine ha b

/-! ### Incompleteness -/

/-- **The relation is incomplete unless `C` is a singleton** (Gilboa, p. 232): the unanimity
relation is complete if and only if `C` consists of a single prior. -/
theorem claim_18_6_complete_iff (h : IsUnanimityRep C u R) :
    CompleteRel R ↔ ∃ p, C = {p} := by
  constructor
  · intro hc
    obtain ⟨p, hp⟩ := h.priors.nonempty
    refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => ?_⟩⟩
    by_contra hne
    -- the function `q - p`, shifted so that its expected values have opposite signs
    let m : ℝ := (priorMean p (fun s => q s - p s) + priorMean q fun s => q s - p s) / 2
    have hlt : priorMean p (fun s => q s - p s) < priorMean q fun s => q s - p s := by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
      rw [← sub_pos]
      have e : priorMean q (fun s => q s - p s) - priorMean p (fun s => q s - p s) =
          ∑ s, (q s - p s) ^ 2 := by
        rw [priorMean, priorMean, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e]
      exact Finset.sum_pos' (fun s _ => sq_nonneg _)
        ⟨s, Finset.mem_univ s, by have := sub_ne_zero.2 hs; positivity⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    obtain ⟨k, f, -, P, hk, hf, -⟩ :=
      exists_act_difference (S := S) hxy (fun s => q s - p s + -m) (fun s => q s - p s + -m)
    have hv : ∀ r ∈ C, priorMean r (utilityOf u f) =
        k * (priorMean r (fun s => q s - p s) - m) + ExpectedUtility u P := by
      intro r hr
      have h1 := h.priors.prob r hr
      rw [show utilityOf u f = _ from funext hf, priorMean_affine h1]
      have h2 := priorMean_affine h1 (fun s => q s - p s) 1 (-m)
      simp only [one_mul] at h2
      rw [h2]
      ring
    rcases hc f (constAct S P) with h1 | h1
    · have h2 := (h.represents _ _).1 h1 p hp
      rw [priorMean_constAct (h.priors.prob p hp), hv p hp] at h2
      have h3 : 0 ≤ k * (priorMean p (fun s => q s - p s) - m) := by linarith
      have h4 := (mul_nonneg_iff_of_pos_left hk).1 h3
      simp only [m] at h4
      linarith
    · have h2 := (h.represents _ _).1 h1 q hq
      rw [priorMean_constAct (h.priors.prob q hq), hv q hq] at h2
      have h3 : 0 ≤ k * (m - priorMean q (fun s => q s - p s)) := by linarith
      have h4 := (mul_nonneg_iff_of_pos_left hk).1 h3
      simp only [m] at h4
      linarith
  · rintro ⟨p, rfl⟩ f g
    rw [h.represents, h.represents]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact le_total _ _

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bewley's representation for strict preference

Gilboa, *Theory of Decision under Uncertainty*, Section 18.6 (pp. 232-233): act `f` is preferred to
act `g` if and only if, according to each prior `p ∈ C`, the expected utility of `f` is higher than
that of `g`. Footnote 130 stresses that Bewley (2002) represents strict preference by strict
inequalities; the version for weak preference is in `BewleyTheorem`.

* `StrictObjectiveAxioms`: a strict partial order that on constant acts is the strict part of a
  weak order, with open sets of mixtures, Independence, and Monotonicity for acts that are
  strictly better in every state.
* `claim_18_6_bewley_strict` and `claim_18_6_strict_unique`: the representation and its uniqueness.

Acts with the same expected utilities in all states can be exchanged. This is not an axiom but a
consequence of openness and Independence (`StrictObjectiveAxioms.exchange`).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-- **Openness**: the sets of weights `a` with `a f + (1 - a) g ≻ h` and with `h ≻ a f + (1 - a) g`
are open. -/
def OpenMixtures (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h : Act S X, IsOpen {a : Weight | R (Mix a f g) h} ∧ IsOpen {a : Weight | R h (Mix a f g)}

/-- The axioms of Bewley's representation of a strict preference (Gilboa, p. 232). -/
structure StrictObjectiveAxioms (R : Act S X → Act S X → Prop) : Prop where
  irrefl : IrreflexiveRel R
  trans : TransitiveRel R
  constantOrder : ∀ P Q T : SimpleLottery X, R (constAct S P) (constAct S T) →
    R (constAct S P) (constAct S Q) ∨ R (constAct S Q) (constAct S T)
  openMixtures : OpenMixtures R
  independence : ActIndependence R
  strictMonotonicity : ∀ f g : Act S X, (∀ s, R (constAct S (f s)) (constAct S (g s))) → R f g
  nontrivial : ∃ P Q : SimpleLottery X, R (constAct S P) (constAct S Q)

variable [Fintype S]

/-- **Bewley's representation** (Gilboa, p. 232): `C` is a nonempty closed convex set of
probabilities, `u` is not constant, and `f ≻ g` iff `∫ E_{f(s)} u dp > ∫ E_{g(s)} u dp` for all
`p ∈ C`. -/
structure IsBewleyRep (C : Set (S → ℝ)) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  priors : IsPriorSet C
  convex : Convex ℝ C
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔
    ∀ p ∈ C, priorMean p (utilityOf u g) < priorMean p (utilityOf u f)

variable {R : Act S X → Act S X → Prop} {u : X → ℝ} {C : Set (S → ℝ)}

/-! ### The axioms are necessary -/

/-- A closed set of priors gives only positive expected values iff the minimum is positive. -/
theorem minExp_pos_iff (hC : IsPriorSet C) (φ : S → ℝ) :
    0 < minExp C φ ↔ ∀ p ∈ C, 0 < priorMean p φ := by
  constructor
  · exact fun h p hp => h.trans_le (minExp_le hC.prob φ hp)
  · intro h
    obtain ⟨p, hp, e⟩ := hC.exists_minimizer φ
    rw [← e]
    exact h p hp

theorem IsBewleyRep.iff_minExp (h : IsBewleyRep C u R) (f g : Act S X) :
    R f g ↔ 0 < minExp C fun s => utilityOf u f s - utilityOf u g s := by
  rw [h.represents, minExp_pos_iff h.priors]
  refine forall₂_congr fun p _ => ?_
  rw [priorMean_sub, sub_pos]

theorem IsBewleyRep.const_iff (h : IsBewleyRep C u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P := by
  rw [h.represents]
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := h.priors.nonempty
    have := h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)] at this
  · intro h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)]

/-- **Necessity of the axioms** for Bewley's representation; in particular the relation is a strict
partial order (Gilboa, p. 232). -/
theorem IsBewleyRep.axioms (h : IsBewleyRep C u R) : StrictObjectiveAxioms R := by
  obtain ⟨p₀, hp₀⟩ := h.priors.nonempty
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨fun f hf => lt_irrefl _ ((h.represents f f).1 hf p₀ hp₀), fun f g k h1 h2 => ?_,
    fun P Q T h1 => ?_, fun f g k => ⟨?_, ?_⟩, fun f g k a h0 _ => ?_, fun f g hs => ?_,
    ⟨PureLottery x, PureLottery y, ?_⟩⟩
  · rw [h.represents] at h1 h2 ⊢
    exact fun p hp => (h2 p hp).trans (h1 p hp)
  · rw [h.const_iff] at h1 ⊢
    rw [h.const_iff]
    exact (lt_or_ge (ExpectedUtility u Q) (ExpectedUtility u P)).imp_right h1.trans_le
  · simp only [h.iff_minExp, utilityOf_mix]
    refine isOpen_lt continuous_const ((minExp_continuous h.priors).comp
      (continuous_pi fun s => ?_))
    exact ((continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)).sub continuous_const
  · simp only [h.iff_minExp, utilityOf_mix]
    refine isOpen_lt continuous_const ((minExp_continuous h.priors).comp
      (continuous_pi fun s => ?_))
    exact continuous_const.sub ((continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const))
  · rw [h.represents, h.represents]
    refine forall₂_congr fun p _ => ?_
    rw [priorMean_mix, priorMean_mix, add_lt_add_iff_right]
    exact (mul_lt_mul_iff_right₀ h0).symm
  · rw [h.represents]
    intro p hp
    have hp' := h.priors.prob p hp
    have h1 : ∀ s, utilityOf u g s < utilityOf u f s := fun s => (h.const_iff _ _).1 (hs s)
    have h2 : ∃ s, 0 < p s := by
      by_contra hn
      push Not at hn
      have h3 := Finset.sum_nonpos fun s (_ : s ∈ Finset.univ) => hn s
      rw [hp'.total] at h3
      linarith
    obtain ⟨s, hs'⟩ := h2
    exact Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (h1 t).le (hp'.nonneg t))
      ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left (h1 s) hs'⟩
  · rw [h.const_iff, expectedUtility_pure, expectedUtility_pure]
    exact hxy

/-! ### The axioms are sufficient -/

omit [Fintype S] in
/-- Constant acts are ranked by expected utility. -/
theorem StrictObjectiveAxioms.exists_utility (h : StrictObjectiveAxioms R) : ∃ u : X → ℝ,
    ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P := by
  have hs : ∀ P Q : SimpleLottery X, R (constAct S P) (constAct S Q) →
      StrictPart (fun P Q => ¬ R (constAct S Q) (constAct S P)) P Q := fun P Q hR =>
    ⟨fun h' => h.irrefl _ (h.trans _ _ _ hR h'), not_not.2 hR⟩
  suffices hex : ∃ u : X → ℝ, ∀ P Q, ¬ R (constAct S Q) (constAct S P) ↔
      ExpectedUtility u Q ≤ ExpectedUtility u P by
    obtain ⟨u, hu⟩ := hex
    exact ⟨u, fun P Q => by rw [← not_le, ← hu, not_not]⟩
  refine exists_lottery_index (r := fun P Q => ¬ R (constAct S Q) (constAct S P))
    ⟨fun P Q => ?_, fun P Q T h1 h2 h3 => (h.constantOrder T Q P h3).elim h2 h1⟩
    (fun P Q T hPQ hQT => ?_) fun P Q T a h0 ha => ?_
  · by_contra hn
    push Not at hn
    exact h.irrefl _ (h.trans _ _ _ hn.1 hn.2)
  · have hPQ' := not_not.1 hPQ.2
    have hQT' := not_not.1 hQT.2
    obtain ⟨a, ha, ha'⟩ := exists_weight_near_one
      (h.openMixtures (constAct S P) (constAct S T) (constAct S Q)).1 (by
        change R (Mix 1 (constAct S P) (constAct S T)) (constAct S Q)
        rwa [mix_one])
    obtain ⟨b, hb, hb'⟩ := exists_weight_near_zero
      (h.openMixtures (constAct S P) (constAct S T) (constAct S Q)).2 (by
        change R (constAct S Q) (Mix 0 (constAct S P) (constAct S T))
        rwa [mix_zero])
    change R (Mix a (constAct S P) (constAct S T)) (constAct S Q) at ha
    change R (constAct S Q) (Mix b (constAct S P) (constAct S T)) at hb
    rw [mix_constAct] at ha hb
    exact ⟨a, b, ha', hb', hs _ _ ha, hs _ _ hb⟩
  · rw [← mix_constAct, ← mix_constAct]
    exact not_congr (h.independence _ _ _ a h0 ha)

omit [Fintype S] in
/-- A mixture of two mixtures with the same act and the same weight. -/
theorem mix_mix_common (a b : Weight) (f : Act S X) (P Q : SimpleLottery X) :
    Mix b (Mix a f (constAct S P)) (Mix a f (constAct S Q)) =
      Mix a f (constAct S (Mix b P Q)) := by
  funext s
  rw [mix_act_apply, mix_act_apply, mix_act_apply, mix_act_apply]
  ext x
  rw [lottery_mix_weight, lottery_mix_weight, lottery_mix_weight, lottery_mix_weight,
    lottery_mix_weight]
  ring

omit [Fintype S] in
/-- **Acts with the same utility vectors can be exchanged.** -/
theorem StrictObjectiveAxioms.exchange (h : StrictObjectiveAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P)
    {x y : X} (hxy : u y < u x) (f f' g g' : Act S X) (e1 : utilityOf u f = utilityOf u f')
    (e2 : utilityOf u g = utilityOf u g') (hR : R f g) : R f' g' := by
  have hmono : ∀ f g : Act S X, (∀ s, utilityOf u g s < utilityOf u f s) → R f g :=
    fun f g hs => h.strictMonotonicity f g fun s => (hu _ _).2 (hs s)
  have hI := fun f g k => h.independence f g k halfWeight halfWeight_pos.1 halfWeight_pos.2
  have hEU : ∀ (b : Weight) (z w : X), ExpectedUtility u (Mix b (PureLottery z) (PureLottery w)) =
      b.val * u z + (1 - b.val) * u w := fun b z w => by
    rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
  have hU : ∀ (f : Act S X) (P : SimpleLottery X) (s : S),
      utilityOf u (Mix halfWeight f (constAct S P)) s =
        1 / 2 * utilityOf u f s + 1 / 2 * ExpectedUtility u P := fun f P s => by
    rw [utilityOf_mix]
    change 1 / 2 * utilityOf u f s + (1 - 1 / 2) * ExpectedUtility u P = _
    ring
  -- first exchange the better act
  have h1 : R f' g := by
    obtain ⟨b, hb, hb0, -⟩ := exists_weight_near_zero
      (h.openMixtures (Mix halfWeight g (constAct S (PureLottery x)))
        (Mix halfWeight g (constAct S (PureLottery y)))
        (Mix halfWeight f (constAct S (PureLottery y)))).2 (by
          change R _ (Mix 0 _ _)
          rw [mix_zero]
          exact (hI f g _).1 hR)
    change R _ (Mix b _ _) at hb
    rw [mix_mix_common] at hb
    refine (hI f' g (constAct S (Mix b (PureLottery x) (PureLottery y)))).2
      (h.trans _ _ _ (hmono _ _ fun s => ?_) hb)
    rw [hU, hU, e1, hEU, expectedUtility_pure]
    nlinarith [mul_pos hb0 (sub_pos.2 hxy)]
  -- then the worse act
  obtain ⟨b, hb, hb0, -⟩ := exists_weight_near_zero
    (h.openMixtures (Mix halfWeight f' (constAct S (PureLottery y)))
      (Mix halfWeight f' (constAct S (PureLottery x)))
      (Mix halfWeight g (constAct S (PureLottery x)))).1 (by
        change R (Mix 0 _ _) _
        rw [mix_zero]
        exact (hI f' g _).1 h1)
  change R (Mix b _ _) _ at hb
  rw [mix_mix_common] at hb
  refine (hI f' g' (constAct S (Mix b (PureLottery y) (PureLottery x)))).2
    (h.trans _ _ _ hb (hmono _ _ fun s => ?_))
  rw [hU, hU, e2, hEU, expectedUtility_pure]
  nlinarith [mul_pos hb0 (sub_pos.2 hxy)]

/-- **Bewley's representation of strict preference, sufficiency** for a given utility of constant
acts. -/
theorem StrictObjectiveAxioms.exists_priors (h : StrictObjectiveAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P) :
    IsBewleyRep (dualPriors (prefCone u R)) u R := by
  have hn : ∃ x y, u x ≠ u y := by
    obtain ⟨P, Q, hPQ⟩ := h.nontrivial
    by_contra hc
    have hS : Nonempty S := by
      by_contra hS
      have := not_nonempty_iff.1 hS
      exact h.irrefl (constAct S P) (h.strictMonotonicity _ _ fun s => isEmptyElim s)
    refine (nonconstant_of_not_weak (S := S)
      (R := fun f g : Act S X => ∀ s, utilityOf u g s ≤ utilityOf u f s) (u := u)
      (fun f g hs s => hs s s) (fun P Q => ⟨fun h => h hS.some, fun h _ => h⟩)
      (f := constAct S Q) (g := constAct S P) fun hs => ?_) |> hc
    exact absurd ((hu P Q).1 hPQ) (not_lt.2 (hs hS.some))
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hn
  have hmono : ∀ f g : Act S X, (∀ s, utilityOf u g s < utilityOf u f s) → R f g :=
    fun f g hs => h.strictMonotonicity f g fun s => (hu _ _).2 (hs s)
  have hE := h.exchange hu hxy
  let K := prefCone u R
  have hopen : ∀ φ ∈ K, ∃ e > 0, (fun s => φ s - e) ∈ K := by
    intro φ hφ
    obtain ⟨k, f, -, P, hk, hf, -, hP, -⟩ := exists_act_difference (S := S) hxy φ φ
    have hR := (prefCone_mem_iff_const h.independence hE hk hf).1 hφ
    obtain ⟨a, ha, h0, h1⟩ := exists_weight_near_one
      (h.openMixtures f (constAct S (PureLottery y)) (constAct S P)).1 (by
        change R (Mix 1 _ _) _
        rwa [mix_one])
    refine ⟨(1 - a.val) * (ExpectedUtility u P - u y) / (a.val * k),
      div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 hP)) (mul_pos h0 hk),
      (prefCone_mem_iff_const h.independence hE (mul_pos h0 hk) fun s => ?_).2 ha⟩
    rw [utilityOf_mix]
    change a.val * utilityOf u f s + (1 - a.val) * ExpectedUtility u (PureLottery y) = _
    rw [hf, expectedUtility_pure]
    field_simp
    ring
  have hup : ∀ φ ∈ K, ∀ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → ψ ∈ K := by
    intro φ hφ ψ hψ
    obtain ⟨e, he, h1⟩ := hopen φ hφ
    obtain ⟨k, f, g, P, hk, hf, hg, -⟩ :=
      exists_act_difference (S := S) hxy (fun s => φ s - e) ψ
    refine (prefCone_mem_iff_const h.independence hE hk hg).2 (h.trans _ _ _ (hmono _ _ fun s => ?_)
      ((prefCone_mem_iff_const h.independence hE hk hf).1 h1))
    rw [hf, hg, add_lt_add_iff_right]
    exact mul_lt_mul_of_pos_left (by linarith [hψ s]) hk
  have hone : (fun _ => 1 : S → ℝ) ∈ K := by
    obtain ⟨k, f, -, P, hk, hf, -⟩ :=
      exists_act_difference (S := S) hxy (fun _ => 1) fun _ => 1
    refine (prefCone_mem_iff_const h.independence hE hk hf).2 (hmono _ _ fun s => ?_)
    rw [hf]
    exact lt_add_of_pos_left _ (mul_pos hk one_pos)
  have hzero : (0 : S → ℝ) ∉ K := by
    intro h0
    obtain ⟨P, -, -⟩ := h.nontrivial
    refine h.irrefl (constAct S P) ((prefCone_mem_iff h.independence hE _ _).1 ?_)
    have e : (fun s => utilityOf u (constAct S P) s - utilityOf u (constAct S P) s) = 0 :=
      funext fun s => sub_self _
    rwa [e]
  obtain ⟨h1, h2⟩ := open_cone_priors
    (fun φ h1 ψ h2 => prefCone_add h.independence h.trans h1 h2)
    (fun a ha φ hφ => prefCone_smul hφ ha) hup hone hzero hopen
  refine ⟨h1, (dualPriors_closed_convex _).2, hn, fun f g => ?_⟩
  rw [← prefCone_mem_iff h.independence hE, h2]
  refine forall₂_congr fun p _ => ?_
  rw [priorMean_sub, sub_pos]

/-- **Bewley's representation** (Gilboa, p. 232), for strict preference: a relation on acts
satisfies the axioms `StrictObjectiveAxioms` if and only if there are a nonempty closed convex set
`C` of probabilities and a non-constant `u` such that `f ≻ g` iff the expected utility of `f` is
higher than the one of `g` for every prior in `C`. -/
theorem claim_18_6_bewley_strict : StrictObjectiveAxioms R ↔
    ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsBewleyRep C u R := by
  refine ⟨fun h => ?_, fun ⟨C, u, h⟩ => h.axioms⟩
  obtain ⟨u, hu⟩ := h.exists_utility
  exact ⟨_, u, h.exists_priors hu⟩

/-- **An instance**: every closed convex set of priors and every non-constant utility define a
strict unanimity relation that satisfies the axioms. -/
theorem claim_18_6_strict_instance (hC : IsPriorSet C) (hC' : Convex ℝ C)
    (hu : ∃ x y, u x ≠ u y) : StrictObjectiveAxioms (fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) < priorMean p (utilityOf u f)) :=
  IsBewleyRep.axioms ⟨hC, hC', hu, fun _ _ => Iff.rfl⟩

/-! ### Uniqueness -/

/-- **Bewley's representation of strict preference, uniqueness**: the closed convex set `C` is
unique, and `u` is unique up to positive affine transformations; every such transformation is again
a representation. -/
theorem claim_18_6_strict_unique (h : IsBewleyRep C u R) (C' : Set (S → ℝ)) (u' : X → ℝ) :
    IsBewleyRep C' u' R ↔ C' = C ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  have haff : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ, IsBewleyRep C (fun x => a * u x + b) R := by
    intro a ha b
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    refine ⟨h.priors, h.convex, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
      fun f g => ?_⟩
    have e : ∀ f : Act S X, utilityOf (fun x => a * u x + b) f =
        fun s => a * utilityOf u f s + b :=
      fun f => funext fun s => expectedUtility_affine_transform u a b (f s)
    rw [h.represents]
    refine forall₂_congr fun p hp => ?_
    rw [e, e, priorMean_affine (h.priors.prob p hp), priorMean_affine (h.priors.prob p hp),
      add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => ¬ R (constAct S Q) (constAct S P)) (U := u) (V := u')
      (fun P Q => by dsimp only; rw [h.const_iff, not_lt])
      (fun P Q => by dsimp only; rw [h'.const_iff, not_lt])
    obtain rfl : u' = fun x => a * u x + b := funext hab
    refine ⟨?_, a, ha, b, hab⟩
    have h1 := haff ha b
    have key : ∀ φ, 0 < minExp C φ ↔ 0 < minExp C' φ := by
      intro φ
      obtain ⟨x, y, hxy⟩ := exists_better_outcome h1.nonconstant
      obtain ⟨k, f, -, P, hk, hf, -⟩ :=
        exists_act_difference (S := S) (u := fun x => a * u x + b) hxy φ φ
      have e : (fun s => utilityOf (fun x => a * u x + b) f s -
          utilityOf (fun x => a * u x + b) (constAct S P) s) = fun s => k * φ s := by
        funext s
        rw [hf]
        exact add_sub_cancel_right _ _
      have h2 := h'.iff_minExp f (constAct S P)
      rwa [h1.iff_minExp, e, minExp_smul h.priors _ hk.le, minExp_smul h'.priors _ hk.le,
        mul_pos_iff_of_pos_left hk, mul_pos_iff_of_pos_left hk] at h2
    refine eq_of_nonneg_iff h'.priors h'.convex h.priors h.convex fun φ => ?_
    -- a value is nonnegative iff all values after an increase by a positive constant are positive
    have h3 : ∀ {D : Set (S → ℝ)}, IsPriorSet D →
        (0 ≤ minExp D φ ↔ ∀ e : ℝ, 0 < e → 0 < minExp D fun s => φ s + e) := fun hD => by
      simp only [minExp_add_const hD]
      refine ⟨fun h e he => by linarith, fun h => ?_⟩
      by_contra hn
      have := h _ (neg_pos.2 (not_le.1 hn))
      linarith
    rw [h3 h'.priors, h3 h.priors]
    exact forall₂_congr fun e _ => (key _).symm
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact haff ha b

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Objective and subjective rationality

Gilboa, *Theory of Decision under Uncertainty*, Section 18.7 (pp. 233-236), after Gilboa,
Maccheroni, Marinacci and Schmeidler. The objectively rational relation `≽*` has the unanimity
representation (26) with priors `C_obj`, the subjectively rational relation `≽` has the maxmin
representation with priors `C_sub`.

* Consistency (`f ≽* g` implies `f ≽ g`) is equivalent to `C_sub ⊆ C_obj`, and Caution (if not
  `f ≽* c` for a constant act `c`, then `c ≽ f`) is equivalent to `C_obj ⊆ C_sub`. The text uses one
  utility function for both relations. The general versions show that each axiom implies that the
  two utility functions are positive affine transformations of each other.
* Together the axioms give a single set of priors. `C_sub` can be a proper subset of `C_obj`.
* The subjective relation may violate Independence, while the objective one satisfies it (p. 234).
* Choices among acts that `≽*` does not rank can be cyclic (p. 234).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-- **Consistency** (Gilboa, p. 236): `f ≽* g` implies `f ≽ g`. -/
def Consistency (Ro Rs : Act S X → Act S X → Prop) : Prop := ∀ f g, Ro f g → Rs f g

/-- **Caution** (Gilboa, p. 236): if `f ≽* c` does not hold for the constant act `c`, then
`c ≽ f`. -/
def Caution (Ro Rs : Act S X → Act S X → Prop) : Prop :=
  ∀ (f : Act S X) (P : SimpleLottery X), ¬ Ro f (constAct S P) → Rs (constAct S P) f

/-! ### The two axioms for a common utility -/

/-- An act and a constant act whose utilities are, up to a common scale and shift, a given function
and a given number. -/
theorem exists_act_and_constant [Finite S] [Nonempty S] {u : X → ℝ} (hu : ∃ x y, u x ≠ u y)
    (φ : S → ℝ) (t : ℝ) : ∃ (k c : ℝ) (f : Act S X) (P : SimpleLottery X), 0 < k ∧
      utilityOf u f = (fun s => k * φ s + c) ∧ ExpectedUtility u P = k * t + c := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hu
  obtain ⟨k, f, g, P, hk, hf, hg, -⟩ := exists_act_difference (S := S) hxy φ fun _ => t
  exact ⟨k, _, f, g (Classical.arbitrary S), hk, funext hf, hg _⟩

variable [Fintype S] {Ro Rs : Act S X → Act S X → Prop} {u : X → ℝ} {Co Cs : Set (S → ℝ)}

/-- **Consistency is `C_sub ⊆ C_obj`** (Gilboa, p. 236). -/
theorem claim_18_7_consistency (ho : IsUnanimityRep Co u Ro) (hs : IsMaxminRep Cs u Rs) :
    Consistency Ro Rs ↔ Cs ⊆ Co := by
  have hS := hs.axioms.nontrivial.nonempty
  constructor
  · intro h
    rw [subset_iff_minExp_le hs.priors ho.priors ho.convex]
    intro φ
    obtain ⟨k, c, f, P, hk, hf, hP⟩ := exists_act_and_constant (S := S) hs.nonconstant φ
      (minExp Co φ)
    have h1 : Ro f (constAct S P) := (ho.represents _ _).2 fun p hp => by
      have hp' := ho.priors.prob p hp
      rw [priorMean_constAct hp', hf, priorMean_affine hp', hP, add_le_add_iff_right]
      exact mul_le_mul_of_nonneg_left (minExp_le ho.priors.prob φ hp) hk.le
    have h2 := (hs.represents _ _).1 (h _ _ h1)
    rw [maxminValue_const hs.priors, maxminValue, hf, minExp_affine hs.priors _ hk.le, hP,
      add_le_add_iff_right] at h2
    exact (mul_le_mul_iff_right₀ hk).1 h2
  · intro h f g hfg
    rw [hs.represents]
    exact le_minExp hs.priors.nonempty fun p hp =>
      (minExp_le hs.priors.prob _ hp).trans ((ho.represents _ _).1 hfg p (h hp))

/-- **Caution is `C_obj ⊆ C_sub`** (Gilboa, p. 236). -/
theorem claim_18_7_caution (ho : IsUnanimityRep Co u Ro) (hs : IsMaxminRep Cs u Rs) :
    Caution Ro Rs ↔ Co ⊆ Cs := by
  have hS := hs.axioms.nontrivial.nonempty
  constructor
  · intro h
    rw [subset_iff_minExp_le ho.priors hs.priors hs.convex]
    intro φ
    by_contra hn
    obtain ⟨t, h1, h2⟩ := exists_between (not_le.1 hn)
    obtain ⟨k, c, f, P, hk, hf, hP⟩ := exists_act_and_constant (S := S) hs.nonconstant φ t
    have h3 : ¬ Ro f (constAct S P) := fun h3 => by
      obtain ⟨p, hp, e⟩ := ho.priors.exists_minimizer φ
      have hp' := ho.priors.prob p hp
      have h4 := (ho.represents _ _).1 h3 p hp
      rw [priorMean_constAct hp', hf, priorMean_affine hp', hP, add_le_add_iff_right, e] at h4
      exact absurd ((mul_le_mul_iff_right₀ hk).1 h4) (not_le.2 h1)
    have h4 := (hs.represents _ _).1 (h _ _ h3)
    rw [maxminValue_const hs.priors, maxminValue, hf, minExp_affine hs.priors _ hk.le, hP,
      add_le_add_iff_right] at h4
    exact absurd ((mul_le_mul_iff_right₀ hk).1 h4) (not_le.2 h2)
  · intro h f P hn
    rw [ho.represents] at hn
    push Not at hn
    obtain ⟨p, hp, h1⟩ := hn
    rw [priorMean_constAct (ho.priors.prob p hp)] at h1
    rw [hs.represents, maxminValue_const hs.priors]
    exact (minExp_le hs.priors.prob _ (h hp)).trans h1.le

/-- **The two axioms together give one set of probabilities** (Gilboa, p. 236). -/
theorem claim_18_7_both (ho : IsUnanimityRep Co u Ro) (hs : IsMaxminRep Cs u Rs) :
    Consistency Ro Rs ∧ Caution Ro Rs ↔ Co = Cs := by
  rw [claim_18_7_consistency ho hs, claim_18_7_caution ho hs, and_comm,
    Set.Subset.antisymm_iff]

/-! ### The utility functions need not be assumed equal -/

omit [Fintype S] in
/-- If a strict preference between lotteries for `u` is a weak preference for `v`, and neither is
constant, then `v` is a positive affine transformation of `u`. -/
theorem affine_of_strict_imp {u v : X → ℝ} (hu : ∃ x y, u x ≠ u y) (hv : ∃ x y, v x ≠ v y)
    (h : ∀ P Q : SimpleLottery X, ExpectedUtility u Q < ExpectedUtility u P →
      ExpectedUtility v Q ≤ ExpectedUtility v P) :
    ∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b := by
  have hmix : ∀ (w : X → ℝ) (a : Weight) (x : X) (P : SimpleLottery X),
      ExpectedUtility w (Mix a (PureLottery x) P) =
        a.val * w x + (1 - a.val) * ExpectedUtility w P := fun w a x P => by
    rw [expectedUtility_affine, expectedUtility_pure]
  have h1 : ∀ P Q : SimpleLottery X, ExpectedUtility u Q ≤ ExpectedUtility u P →
      ExpectedUtility v Q ≤ ExpectedUtility v P := by
    intro P Q hPQ
    by_contra hn
    obtain ⟨x, y, hxy⟩ := exists_better_outcome hu
    have hd := sub_pos.2 (not_le.1 hn)
    set d := ExpectedUtility v Q - ExpectedUtility v P with hd'
    have hD := abs_nonneg (v x - v y)
    set D := |v x - v y| with hD'
    have hs : 0 < 2 * (d + D) := by linarith
    let a : Weight := ⟨d / (2 * (d + D)), by positivity, (div_le_one hs).2 (by linarith)⟩
    have ha : 0 < a.val := div_pos hd hs
    have ha1 : a.val < 1 := (div_lt_one hs).2 (by linarith)
    have ha2 : a.val * (2 * (d + D)) = d := div_mul_cancel₀ _ hs.ne'
    have h2 := h (Mix a (PureLottery x) P) (Mix a (PureLottery y) Q) (by
      rw [hmix, hmix]
      have h3 := mul_lt_mul_of_pos_left hxy ha
      have h4 := mul_le_mul_of_nonneg_left hPQ (sub_pos.2 ha1).le
      linarith)
    rw [hmix, hmix] at h2
    have h3 : (1 - a.val) * d ≤ a.val * (v x - v y) := by
      rw [hd']
      linarith
    have h4 : a.val * (v x - v y) ≤ a.val * D :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
    nlinarith [mul_pos ha hd]
  refine proposition_5_3_unique (X := X)
    (r := fun P Q => ExpectedUtility u Q ≤ ExpectedUtility u P) (fun _ _ => Iff.rfl)
    fun P Q => ⟨h1 P Q, fun hPQ => ?_⟩
  by_contra hn
  have hlt := not_le.1 hn
  -- a strict preference for `u` that is an indifference for `v` makes `v` constant
  have key : ∀ z w, v w ≤ v z := by
    intro z w
    have hd := sub_pos.2 hlt
    set d := ExpectedUtility u Q - ExpectedUtility u P with hd'
    have hD := abs_nonneg (u w - u z)
    set D := |u w - u z| with hD'
    have hs : 0 < d + D := by linarith
    let a : Weight := ⟨d / (d + D), by positivity, (div_le_one hs).2 (by linarith)⟩
    have ha : 0 < a.val := div_pos hd hs
    have ha2 : a.val * (d + D) = d := div_mul_cancel₀ _ hs.ne'
    have h2 := h1 (Mix a (PureLottery z) Q) (Mix a (PureLottery w) P) (by
      rw [hmix, hmix]
      have h3 : a.val * (u w - u z) ≤ a.val * D :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
      have h4 : (1 - a.val) * d = a.val * D := by linarith
      rw [hd'] at h4
      linarith)
    rw [hmix, hmix] at h2
    have h3 : a.val * v w ≤ a.val * v z := by
      have h4 := mul_le_mul_of_nonneg_left hPQ (sub_nonneg.2 a.2.2)
      linarith
    exact (mul_le_mul_iff_right₀ ha).1 h3
  obtain ⟨x, y, hxy⟩ := hv
  exact hxy (le_antisymm (key y x) (key x y))

/-- **Consistency without a common utility**: for representations with utilities `u` and `v`,
Consistency holds iff `C_sub ⊆ C_obj` and `v` is a positive affine transformation of `u`. -/
theorem claim_18_7_consistency_general {v : X → ℝ} (ho : IsUnanimityRep Co u Ro)
    (hs : IsMaxminRep Cs v Rs) : Consistency Ro Rs ↔
      Cs ⊆ Co ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b := by
  have key : (∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b) → IsUnanimityRep Co v Ro := by
    rintro ⟨a, ha, b, hab⟩
    obtain rfl : v = fun x => a * u x + b := funext hab
    exact ho.affine ha b
  constructor
  · intro h
    have h1 := affine_of_strict_imp ho.nonconstant hs.nonconstant fun P Q hPQ =>
      (hs.const_iff P Q).1 (h _ _ ((ho.const_iff P Q).2 hPQ.le))
    exact ⟨(claim_18_7_consistency (key h1) hs).1 h, h1⟩
  · rintro ⟨h, h1⟩
    exact (claim_18_7_consistency (key h1) hs).2 h

/-- **Caution without a common utility**: for representations with utilities `u` and `v`, Caution
holds iff `C_obj ⊆ C_sub` and `v` is a positive affine transformation of `u`. -/
theorem claim_18_7_caution_general {v : X → ℝ} (ho : IsUnanimityRep Co u Ro)
    (hs : IsMaxminRep Cs v Rs) : Caution Ro Rs ↔
      Co ⊆ Cs ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b := by
  have key : (∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b) → IsUnanimityRep Co v Ro := by
    rintro ⟨a, ha, b, hab⟩
    obtain rfl : v = fun x => a * u x + b := funext hab
    exact ho.affine ha b
  constructor
  · intro h
    have h1 := affine_of_strict_imp ho.nonconstant hs.nonconstant fun P Q hPQ =>
      (hs.const_iff P Q).1 (h _ _ fun hn => absurd ((ho.const_iff Q P).1 hn) (not_le.2 hPQ))
    exact ⟨(claim_18_7_caution (key h1) hs).1 h, h1⟩
  · rintro ⟨h, h1⟩
    exact (claim_18_7_caution (key h1) hs).2 h

/-- **Two rationalities with one utility** (Gilboa, pp. 235-236): if `≽*` satisfies the axioms of
the unanimity representation, `≽` those of Theorem 9, and Consistency holds, then the two relations
have representations with the same utility function and `C_sub ⊆ C_obj`. -/
theorem claim_18_7_representation (ho : ObjectiveAxioms Ro) (hs : MaxminAxioms Rs)
    (h : Consistency Ro Rs) : ∃ (Co Cs : Set (S → ℝ)) (u : X → ℝ),
      IsUnanimityRep Co u Ro ∧ IsMaxminRep Cs u Rs ∧ Cs ⊆ Co := by
  obtain ⟨Co, u, h1⟩ := claim_18_6_bewley.1 ho
  obtain ⟨Cs, v, h2⟩ := theorem_9.1 hs
  obtain ⟨h3, a, ha, b, hab⟩ := (claim_18_7_consistency_general h1 h2).1 h
  obtain rfl : v = fun x => a * u x + b := funext hab
  exact ⟨Co, Cs, _, h1.affine ha b, h2, h3⟩

/-- **One set of probabilities for both rules** (Gilboa, p. 236): under the axioms of the two
representations, Consistency and Caution hold if and only if one set `C` and one utility `u`
describe objective rationality by unanimity and subjective rationality by the maxmin rule. -/
theorem claim_18_7_single_set (ho : ObjectiveAxioms Ro) (hs : MaxminAxioms Rs) :
    Consistency Ro Rs ∧ Caution Ro Rs ↔
      ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsUnanimityRep C u Ro ∧ IsMaxminRep C u Rs := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Co, Cs, u, h3, h4, -⟩ := claim_18_7_representation ho hs h1
    obtain rfl := (claim_18_7_both h3 h4).1 ⟨h1, h2⟩
    exact ⟨Co, u, h3, h4⟩
  · rintro ⟨C, u, h1, h2⟩
    exact (claim_18_7_both h1 h2).2 rfl

/-! ### Examples -/

/-- The unanimity relation on two states for the priors `[a, b]`, with the prize utility. -/
def intervalUnanimity (a b : ℝ) (f g : Act (Fin 2) Bool) : Prop :=
  ∀ p ∈ intervalPriors a b,
    priorMean p (utilityOf prizeUtility g) ≤ priorMean p (utilityOf prizeUtility f)

/-- The maxmin preference on two states for the priors `[a, b]`, with the prize utility. -/
def intervalMaxmin (a b : ℝ) (f g : Act (Fin 2) Bool) : Prop :=
  maxminValue (intervalPriors a b) prizeUtility g ≤ maxminValue (intervalPriors a b) prizeUtility f

theorem interval_reps {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    IsUnanimityRep (intervalPriors a b) prizeUtility (intervalUnanimity a b) ∧
      IsMaxminRep (intervalPriors a b) prizeUtility (intervalMaxmin a b) := by
  obtain ⟨h2, h3⟩ := intervalPriors_isPriorSet h0 hab h1
  have h4 : ∃ x y, prizeUtility x ≠ prizeUtility y := ⟨true, false, by norm_num [prizeUtility]⟩
  exact ⟨⟨h2, h3, h4, fun _ _ => Iff.rfl⟩, ⟨h2, h3, h4, fun _ _ => Iff.rfl⟩⟩

/-- **`C_sub` may be a proper subset of `C_obj`** (Gilboa, p. 236): all probabilities are
objectively possible and the decision maker uses `[.4, .6]`. Consistency holds and Caution does
not. -/
theorem claim_18_7_proper_subset :
    intervalPriors (2 / 5) (3 / 5) ⊂ intervalPriors 0 1 ∧
      Consistency (intervalUnanimity 0 1) (intervalMaxmin (2 / 5) (3 / 5)) ∧
      ¬ Caution (intervalUnanimity 0 1) (intervalMaxmin (2 / 5) (3 / 5)) := by
  have h1 := (interval_reps le_rfl zero_le_one le_rfl).1
  have h2 := (interval_reps (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num)).2
  have h3 : intervalPriors (2 / 5) (3 / 5) ⊆ intervalPriors 0 1 := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have h4 : ¬ intervalPriors 0 1 ⊆ intervalPriors (2 / 5) (3 / 5) := fun h => by
    have h5 := (h (a := ![0, 1 - 0]) ⟨isProbVector_two le_rfl zero_le_one, le_rfl, zero_le_one⟩).2.1
    change (2 : ℝ) / 5 ≤ 0 at h5
    norm_num at h5
  exact ⟨⟨h3, h4⟩, (claim_18_7_consistency h1 h2).2 h3,
    fun h => h4 ((claim_18_7_caution h1 h2).1 h)⟩

/-- **Independence is a rule of inference for `≽*` but not for `≽`** (Gilboa, pp. 234-235): in the
unknown urn with the priors `[.4, .6]` the bets `f` on red and `g` on black are equivalent for `≽`
and not ranked by `≽*`. The mixture of `f` with `h = g` is risky, it pays `50` for every
probability; the mixture of `g` with `h` is the uncertain act `g`. So `≽` prefers the first
mixture and violates Independence, while `≽*` satisfies it. -/
theorem claim_18_7_independence :
    let Rs := intervalMaxmin (2 / 5) (3 / 5)
    let Ro := intervalUnanimity (2 / 5) (3 / 5)
    IndiffPart Rs (coinBet 0) (coinBet 1) ∧ Unordered Ro (coinBet 0) (coinBet 1) ∧
      utilityOf prizeUtility (Mix halfWeight (coinBet 0) (coinBet 1)) = (fun _ => 50) ∧
      Mix halfWeight (coinBet 1) (coinBet 1) = coinBet 1 ∧
      StrictPart Rs (Mix halfWeight (coinBet 0) (coinBet 1))
        (Mix halfWeight (coinBet 1) (coinBet 1)) ∧
      ¬ ActIndependence Rs ∧ ActIndependence Ro := by
  intro Rs Ro
  obtain ⟨ho, hs⟩ := interval_reps (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  have h1 : IndiffPart Rs (coinBet 0) (coinBet 1) := by
    rw [hs.indiff_iff, (claim_18_4_smaller_set 0).1, (claim_18_4_smaller_set 1).1]
  have h2 : utilityOf prizeUtility (Mix halfWeight (coinBet 0) (coinBet 1)) = fun _ => 50 := by
    rw [utilityOf_mix, e0, e1]
    funext s
    fin_cases s <;> norm_num [halfWeight]
  have h3 : StrictPart Rs (Mix halfWeight (coinBet 0) (coinBet 1))
      (Mix halfWeight (coinBet 1) (coinBet 1)) := by
    rw [hs.strict_iff, mix_self, (claim_18_4_smaller_set 1).1, maxminValue, h2,
      minExp_const hs.priors]
    norm_num
  have hp1 : ![2 / 5, 1 - 2 / 5] ∈ intervalPriors (2 / 5) (3 / 5) :=
    ⟨isProbVector_two (by norm_num) (by norm_num), le_rfl, by norm_num [Matrix.cons_val_zero]⟩
  have hp2 : ![3 / 5, 1 - 3 / 5] ∈ intervalPriors (2 / 5) (3 / 5) :=
    ⟨isProbVector_two (by norm_num) (by norm_num), by norm_num [Matrix.cons_val_zero], le_rfl⟩
  refine ⟨h1, ⟨fun h => ?_, fun h => ?_⟩, h2, mix_self _ _, h3, fun h => h3.2 ?_,
    ho.axioms.independence⟩
  · have h4 := h _ hp1
    rw [e0, e1, priorMean_two hp1.1, priorMean_two hp1.1] at h4
    norm_num at h4
  · have h4 := h _ hp2
    rw [e0, e1, priorMean_two hp2.1, priorMean_two hp2.1] at h4
    norm_num at h4
  · exact (h _ _ (coinBet 1) halfWeight halfWeight_pos.1 halfWeight_pos.2).1 h1.2

omit [Fintype S] in
/-- **Unmodelled choices may be cyclic** (Gilboa, p. 234): if `≽*` is reflexive and leaves three
acts pairwise unranked, there is a complete relation that agrees with every ranking of `≽*`, weak
or strict, and still has a strict cycle among the three acts. -/
theorem claim_18_7_cycle (hr : ReflexiveRel Ro) {f g h : Act S X} (h1 : Unordered Ro f g)
    (h2 : Unordered Ro g h) (h3 : Unordered Ro h f) :
    ∃ T : Act S X → Act S X → Prop, CompleteRel T ∧ IsExtension T Ro ∧
      StrictPart T f g ∧ StrictPart T g h ∧ StrictPart T h f ∧ ¬ TransitiveRel T := by
  have n1 : f ≠ g := fun e => h1.1 (e ▸ hr f)
  have n2 : g ≠ h := fun e => h2.1 (e ▸ hr g)
  have n3 : h ≠ f := fun e => h3.1 (e ▸ hr h)
  -- pairs that go against the cycle
  let B : Act S X → Act S X → Prop := fun a b =>
    (a = g ∧ b = f) ∨ (a = h ∧ b = g) ∨ (a = f ∧ b = h)
  let T : Act S X → Act S X → Prop := fun a b => Ro a b ∨ (¬ Ro b a ∧ ¬ B a b)
  have hB : ∀ a b, B a b → ¬ B b a := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
    all_goals first
      | exact n1 e1
      | exact n2 e1
      | exact n3 e1
      | exact n1 e1.symm
      | exact n2 e1.symm
      | exact n3 e1.symm
      | exact n1 e2
      | exact n2 e2
      | exact n3 e2
  have hT : ∀ a b, Unordered Ro a b → B b a → StrictPart T a b := fun a b hu hb =>
    ⟨Or.inr ⟨hu.2, hB _ _ hb⟩, fun h => h.elim hu.2 fun h => h.2 hb⟩
  have c1 := hT f g h1 (Or.inl ⟨rfl, rfl⟩)
  have c2 := hT g h h2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have c3 := hT h f h3 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨T, fun a b => ?_, ⟨fun a b hab => Or.inl hab, fun a b hab =>
    ⟨Or.inl hab.1, fun h => h.elim hab.2 fun h => h.1 hab.1⟩⟩, c1, c2, c3,
    fun ht => c3.2 (ht _ _ _ c1.1 c2.1)⟩
  by_cases h4 : Ro a b
  · exact Or.inl (Or.inl h4)
  by_cases h5 : Ro b a
  · exact Or.inr (Or.inl h5)
  by_cases h6 : B a b
  · exact Or.inr (Or.inr ⟨h4, hB _ _ h6⟩)
  · exact Or.inl (Or.inr ⟨h5, h6⟩)

/-- An instance of `claim_18_7_cycle`: with all probabilities possible, the bets on the two states
and the fair lottery are pairwise unranked by unanimity. -/
theorem claim_18_7_cycle_instance :
    Unordered (intervalUnanimity 0 1) (coinBet 0) (coinBet 1) ∧
    Unordered (intervalUnanimity 0 1) (coinBet 1) (constAct (Fin 2) fairLottery) ∧
    Unordered (intervalUnanimity 0 1) (constAct (Fin 2) fairLottery) (coinBet 0) := by
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  have hp1 : ![0, 1 - 0] ∈ intervalPriors 0 1 :=
    ⟨isProbVector_two le_rfl zero_le_one, le_rfl, zero_le_one⟩
  have hp2 : ![1, 1 - 1] ∈ intervalPriors 0 1 :=
    ⟨isProbVector_two zero_le_one le_rfl, zero_le_one, le_rfl⟩
  have a1 : priorMean ![(0 : ℝ), 1 - 0] ![100, 0] = 0 := by
    rw [priorMean_two hp1.1]
    norm_num
  have a2 : priorMean ![(0 : ℝ), 1 - 0] ![0, 100] = 100 := by
    rw [priorMean_two hp1.1]
    norm_num
  have a3 : priorMean ![(1 : ℝ), 1 - 1] ![100, 0] = 100 := by
    rw [priorMean_two hp2.1]
    norm_num
  have a4 : priorMean ![(1 : ℝ), 1 - 1] ![0, 100] = 0 := by
    rw [priorMean_two hp2.1]
    norm_num
  have key : ∀ f g : Act (Fin 2) Bool, ∀ p ∈ intervalPriors 0 1,
      priorMean p (utilityOf prizeUtility f) < priorMean p (utilityOf prizeUtility g) →
        ¬ intervalUnanimity 0 1 f g := fun f g p hp hlt h => absurd (h p hp) (not_le.2 hlt)
  refine ⟨⟨key _ _ _ hp1 ?_, key _ _ _ hp2 ?_⟩, ⟨key _ _ _ hp2 ?_, key _ _ _ hp1 ?_⟩,
    ⟨key _ _ _ hp2 ?_, key _ _ _ hp1 ?_⟩⟩
  · rw [e0, e1, a1, a2]
    norm_num
  · rw [e0, e1, a3, a4]
    norm_num
  · rw [e1, priorMean_constAct hp2.1, fairLottery_utility, a4]
    norm_num
  · rw [e1, priorMean_constAct hp1.1, fairLottery_utility, a2]
    norm_num
  · rw [e0, priorMean_constAct hp2.1, fairLottery_utility, a3]
    norm_num
  · rw [e0, priorMean_constAct hp1.1, fairLottery_utility, a1]
    norm_num

end Gilboa.MaxminUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ellsberg's paradox

Gilboa, *Theory of Decision under Uncertainty*, Section 13.3 (pp. 187-196): the critique of P1 and
P2. Payoffs are `1` for winning the bet and `0` for losing it, as in the decision matrices of the
book. P2 is `SureThing` of the Kreps project: if two acts are equal outside an event and are
changed there to other values, again equal to each other, the preference is not reversed.

* The two-urn paradox: the state space `{R, B}^{I, II}`, the decision matrix, the violation of P2
  and the impossibility of an explanation by probabilities.
* The single-urn paradox.
* Maxmin preferences explain both patterns.
* Symmetric second-order probabilities (pp. 194-195), P2 in a larger model (p. 196), and the size of
  state spaces (p. 196).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

/-! ### Reasoning with P2 -/

/-- **P2 as an aid to reasoning** (Gilboa, p. 189): "`f` is preferred to `g` given `A` and also
given `Aᶜ`, so I prefer `f` to `g`". The two conditional preferences are stated with some common
values `h` and `k` outside the event. -/
theorem claim_13_3_reasoned_choice {S X : Type*} {r : (S → X) → (S → X) → Prop} (hS : SureThing r)
    (ht : TransitiveRel r) (A : Set S) [DecidablePred (· ∈ A)] {f g : S → X} (h k : S → X)
    (h1 : r (fun s => if s ∈ A then f s else h s) (fun s => if s ∈ A then g s else h s))
    (h2 : r (fun s => if s ∈ A then k s else f s) (fun s => if s ∈ A then k s else g s)) :
    r f g := by
  have h3 : r f fun s => if s ∈ A then g s else f s := by
    refine (hS A _ f _ _ (fun s hs => ?_) fun s hs => ?_).1 h1
    · simp [hs]
    · simp [hs]
  have h4 : r (fun s => if s ∈ A then g s else f s) g := by
    refine (hS Aᶜ _ _ _ g (fun s hs => ?_) fun s hs => ?_).1 h2
    · have hs' : s ∉ A := hs
      simp [hs']
    · have hs' : s ∈ A := not_not.1 hs
      simp [hs']
  exact ht _ _ _ h3 h4

/-! ### The two-urn paradox -/

/-- A state of the two-urn problem (Gilboa, p. 192): for each urn the colour of the ball that would
be drawn from it, `true` for red. Urn I is `0` and urn II is `1`. -/
abbrev UrnState := Fin 2 → Bool

/-- The states `RR, RB, BR, BB` in the order of the decision matrix. -/
def urnStates : Fin 4 → UrnState :=
  ![![true, true], ![true, false], ![false, true], ![false, false]]

/-- The bet on the colour `c` for the ball from urn `i`: it pays `1` or `0`. -/
def urnBet (i : Fin 2) (c : Bool) (s : UrnState) : ℝ := if s i = c then 1 else 0

/-- **The decision matrix of the two-urn problem** (Gilboa, p. 192): there are four states, and the
rows are the payoffs of the acts `IR`, `IB`, `IIR`, `IIB`. -/
theorem claim_13_3_two_urn_matrix : Function.Bijective urnStates ∧
    (fun j => urnBet 0 true (urnStates j)) = ![1, 1, 0, 0] ∧
    (fun j => urnBet 0 false (urnStates j)) = ![0, 0, 1, 1] ∧
    (fun j => urnBet 1 true (urnStates j)) = ![1, 0, 1, 0] ∧
    (fun j => urnBet 1 false (urnStates j)) = ![0, 1, 0, 1] := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;>
  · funext j
    fin_cases j <;> simp [urnBet, urnStates]

/-- **Agreement of the bets** (Gilboa, pp. 192-193): with `A = {RR, BB}` the acts `IR` and `IIB`,
and the acts `IB` and `IIR`, are equal outside `A`; `IR` and `IIR`, and `IB` and `IIB`, are equal
on `A`. -/
theorem claim_13_3_two_urn_agree (s : UrnState) :
    (s 0 ≠ s 1 → urnBet 0 true s = urnBet 1 false s ∧ urnBet 0 false s = urnBet 1 true s) ∧
      (s 0 = s 1 → urnBet 0 true s = urnBet 1 true s ∧ urnBet 0 false s = urnBet 1 false s) := by
  unfold urnBet
  cases s 0 <;> cases s 1 <;> simp

/-- **The implication of P2** (Gilboa, p. 193): `IR ≽ IIB` if and only if `IIR ≽ IB`. -/
theorem claim_13_3_two_urn_p2 {r : (UrnState → ℝ) → (UrnState → ℝ) → Prop} (hS : SureThing r) :
    r (urnBet 0 true) (urnBet 1 false) ↔ r (urnBet 1 true) (urnBet 0 false) := by
  refine hS {s | s 0 = s 1} _ _ _ _ (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨h1, h2⟩ := (claim_13_3_two_urn_agree s).2 hs
    exact ⟨h1, h2.symm⟩
  · obtain ⟨h1, h2⟩ := (claim_13_3_two_urn_agree s).1 hs
    exact ⟨h1, h2.symm⟩

/-- **The preference for black bets follows** (Gilboa, p. 191): for a transitive relation with
indifference between the colours in each urn, a strict preference for the red bet on urn I gives a
strict preference for the black bet on urn I. -/
theorem claim_13_3_two_urn_black {A : Type*} {r : A → A → Prop} (ht : TransitiveRel r)
    {IR IB IIR IIB : A} (h1 : IndiffPart r IR IB) (h2 : IndiffPart r IIR IIB)
    (h3 : StrictPart r IR IIR) : StrictPart r IB IIB :=
  ⟨ht _ _ _ h1.2 (ht _ _ _ h3.1 h2.1), fun h => h3.2 (ht _ _ _ h2.1 (ht _ _ _ h h1.2))⟩

/-- **Ellsberg's two-urn paradox** (Gilboa, p. 193): the modal preferences `IR ∼ IB ≻ IIR ∼ IIB` of
a transitive relation violate P2. -/
theorem claim_13_3_two_urn_paradox {r : (UrnState → ℝ) → (UrnState → ℝ) → Prop}
    (ht : TransitiveRel r) (h1 : IndiffPart r (urnBet 0 true) (urnBet 0 false))
    (h2 : StrictPart r (urnBet 0 false) (urnBet 1 true))
    (h3 : IndiffPart r (urnBet 1 true) (urnBet 1 false)) : ¬ SureThing r := fun hS =>
  h2.2 ((claim_13_3_two_urn_p2 hS).1 (ht _ _ _ h1.1 (ht _ _ _ h2.1 h3.1)))

/-- The probability that the bet on colour `c` from urn `i` wins. -/
noncomputable def winProb (p : UrnState → ℝ) (i : Fin 2) (c : Bool) : ℝ := priorMean p (urnBet i c)

/-- In each urn the probabilities of the two colours add up to one (Gilboa, pp. 191-192). -/
theorem winProb_add {p : UrnState → ℝ} (hp : IsProbVector p) (i : Fin 2) :
    winProb p i true + winProb p i false = 1 := by
  rw [winProb, winProb, ← priorMean_add]
  have e : (fun s => urnBet i true s + urnBet i false s) = fun _ => 1 := by
    funext s
    unfold urnBet
    cases s i <;> simp
  rw [e, priorMean_const hp]

/-- Expected utility of a bet is an affine function of the probability of winning. -/
theorem urnBet_expectedUtility {p : UrnState → ℝ} (hp : IsProbVector p) (U : ℝ → ℝ) (i : Fin 2)
    (c : Bool) : priorMean p (fun s => U (urnBet i c s)) = (U 1 - U 0) * winProb p i c + U 0 := by
  rw [winProb, ← priorMean_affine hp]
  congr 1
  funext s
  unfold urnBet
  split_ifs <;> ring

/-- **No subjective probabilities explain the two-urn pattern** (Gilboa, p. 191): for no probability
on the states and no utility function are both bets on urn I strictly better in expected utility
than the bets of the same colour on urn II. -/
theorem claim_13_3_no_expected_utility {p : UrnState → ℝ} (hp : IsProbVector p) (U : ℝ → ℝ) :
    ¬ ((∑ s, p s * U (urnBet 1 true s) < ∑ s, p s * U (urnBet 0 true s)) ∧
      ∑ s, p s * U (urnBet 1 false s) < ∑ s, p s * U (urnBet 0 false s)) := by
  rintro ⟨h1, h2⟩
  have e := urnBet_expectedUtility hp U
  change priorMean p _ < priorMean p _ at h1 h2
  rw [e, e] at h1 h2
  have h3 := congrArg (fun t => (U 1 - U 0) * t) (winProb_add hp 0)
  have h4 := congrArg (fun t => (U 1 - U 0) * t) (winProb_add hp 1)
  linarith

/-- **No reasonable rule that employs probabilities explains the pattern** (Gilboa, p. 192): this
holds for every rule under which the value of a bet is a nondecreasing function `F` of its
probability of winning. -/
theorem claim_13_3_no_probabilistic_rule {p : UrnState → ℝ} (hp : IsProbVector p) {F : ℝ → ℝ}
    (hF : Monotone F) : ¬ (F (winProb p 1 true) < F (winProb p 0 true) ∧
      F (winProb p 1 false) < F (winProb p 0 false)) := by
  rintro ⟨h1, h2⟩
  linarith [hF.reflect_lt h1, hF.reflect_lt h2, winProb_add hp 0, winProb_add hp 1]

/-! ### The single-urn paradox -/

/-- The bets `red`, `blue`, `not-red`, `not-blue` on the states `R, B, Y`: the decision matrix of
the single-urn problem (Gilboa, p. 194). -/
def singleUrnBet : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]]

/-- **The implication of P2** (Gilboa, p. 194): `red ≽ blue` if and only if
`not-blue ≽ not-red`. -/
theorem claim_13_3_single_urn_p2 {r : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop} (hS : SureThing r) :
    r (singleUrnBet 0) (singleUrnBet 1) ↔ r (singleUrnBet 3) (singleUrnBet 2) := by
  refine hS {s | s ≠ 2} _ _ _ _ (fun s hs => ?_) fun s hs => ?_
  · fin_cases s
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl hs
  · obtain rfl : s = 2 := not_not.1 hs
    exact ⟨rfl, rfl⟩

/-- **Ellsberg's single-urn paradox** (Gilboa, p. 194): the preferences `red ≻ blue` and
`not-red ≻ not-blue` violate P2. -/
theorem claim_13_3_single_urn_paradox {r : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop}
    (h1 : StrictPart r (singleUrnBet 0) (singleUrnBet 1))
    (h2 : StrictPart r (singleUrnBet 2) (singleUrnBet 3)) : ¬ SureThing r := fun hS =>
  h2.2 ((claim_13_3_single_urn_p2 hS).1 h1.1)

/-- Probabilities do not explain the single-urn pattern either: the value of a bet cannot be a
nondecreasing function of its probability of winning. -/
theorem claim_13_3_single_urn_no_rule {p : Fin 3 → ℝ} (hp : IsProbVector p) {F : ℝ → ℝ}
    (hF : Monotone F) :
    ¬ (F (priorMean p (singleUrnBet 1)) < F (priorMean p (singleUrnBet 0)) ∧
      F (priorMean p (singleUrnBet 3)) < F (priorMean p (singleUrnBet 2))) := by
  rintro ⟨h1, h2⟩
  have h3 := hF.reflect_lt h1
  have h4 := hF.reflect_lt h2
  have h5 := hp.total
  simp only [priorMean, singleUrnBet, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h3 h4 h5
  linarith

/-- The probabilities on `R, B, Y` that agree with the information about the single urn: `30` of the
`90` balls are red. -/
def singleUrnPriors : Set (Fin 3 → ℝ) := {p | IsProbVector p ∧ p 0 = 1 / 3}

/-- The four probabilities of winning, for the priors that agree with the information. -/
theorem singleUrn_means {p : Fin 3 → ℝ} (hp : p ∈ singleUrnPriors) :
    priorMean p (singleUrnBet 0) = 1 / 3 ∧ priorMean p (singleUrnBet 1) = p 1 ∧
      priorMean p (singleUrnBet 2) = 2 / 3 ∧ priorMean p (singleUrnBet 3) = 1 - p 1 ∧
      0 ≤ p 1 ∧ p 1 ≤ 2 / 3 := by
  obtain ⟨hp, h0⟩ := hp
  have h1 := hp.total
  rw [Fin.sum_univ_three, h0] at h1
  have h2 := hp.nonneg 1
  have h3 := hp.nonneg 2
  simp only [priorMean, singleUrnBet, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, h2, ?_⟩ <;> linarith

/-- Every probability of blue from `0` to `2/3` agrees with the information. -/
theorem singleUrnPriors_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 3) :
    ![1 / 3, t, 2 / 3 - t] ∈ singleUrnPriors := by
  refine ⟨⟨fun s => ?_, ?_⟩, rfl⟩
  · fin_cases s
    · change (0 : ℝ) ≤ 1 / 3
      norm_num
    · exact h0
    · exact sub_nonneg.2 h1
  · rw [Fin.sum_univ_three]
    change 1 / 3 + t + (2 / 3 - t) = 1
    ring

/-- **Known and unknown probabilities** (Gilboa, pp. 193-194): red has probability `1/3` and not-red
`2/3`; blue can have any probability from `0` to `2/3`, and not-blue any probability from `1/3` to
`1`. -/
theorem claim_13_3_single_urn_ranges :
    (fun p => priorMean p (singleUrnBet 0)) '' singleUrnPriors = {1 / 3} ∧
    (fun p => priorMean p (singleUrnBet 1)) '' singleUrnPriors = Set.Icc 0 (2 / 3) ∧
    (fun p => priorMean p (singleUrnBet 2)) '' singleUrnPriors = {2 / 3} ∧
    (fun p => priorMean p (singleUrnBet 3)) '' singleUrnPriors = Set.Icc (1 / 3) 1 := by
  have hm := singleUrnPriors_mem (t := 0) le_rfl (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (singleUrn_means hp).1
    · rintro rfl
      exact ⟨_, hm, (singleUrn_means hm).1⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, e, -, -, h⟩ := singleUrn_means hp
      dsimp only
      rwa [e]
    · rintro ⟨h0, h1⟩
      have h := singleUrnPriors_mem h0 h1
      exact ⟨_, h, (singleUrn_means h).2.1⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (singleUrn_means hp).2.2.1
    · rintro rfl
      exact ⟨_, hm, (singleUrn_means hm).2.2.1⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, -, -, e, h1, h2⟩ := singleUrn_means hp
      dsimp only
      rw [e]
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      have h := singleUrnPriors_mem (t := 1 - t) (by linarith) (by linarith)
      refine ⟨_, h, ((singleUrn_means h).2.2.2.1).trans ?_⟩
      change 1 - (1 - t) = t
      ring

/-! ### Maxmin preferences explain the patterns -/

/-- A lower bound that is attained by a prior is the minimal expected value. -/
theorem minExp_eq_of_attained {S : Type*} [Fintype S] {C : Set (S → ℝ)}
    (hC : ∀ p ∈ C, IsProbVector p) {φ : S → ℝ} {v : ℝ} (h1 : ∀ p ∈ C, v ≤ priorMean p φ)
    {q : S → ℝ} (hq : q ∈ C) (h2 : priorMean q φ = v) : minExp C φ = v :=
  le_antisymm ((minExp_le hC φ hq).trans h2.le) (le_minExp ⟨q, hq⟩ h1)

theorem singleUrnPriors_isPriorSet : IsPriorSet singleUrnPriors ∧ Convex ℝ singleUrnPriors := by
  refine ⟨⟨⟨_, singleUrnPriors_mem le_rfl (by norm_num)⟩,
    isClosed_isProbVector.inter (isClosed_eq (continuous_apply 0) continuous_const),
    fun p hp => hp.1⟩, ?_⟩
  rintro p ⟨hp, hp0⟩ q ⟨hq, hq0⟩ a b ha hb hab
  refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
  change a * p 0 + b * q 0 = 1 / 3
  rw [hp0, hq0, ← add_mul, hab, one_mul]

/-- **Maxmin preferences explain the single-urn paradox**: with all probabilities that agree with
the information the four bets have the values `1/3`, `0`, `2/3` and `1/3`, so red is better than
blue and not-red is better than not-blue. -/
theorem claim_13_3_single_urn_maxmin :
    minExp singleUrnPriors (singleUrnBet 0) = 1 / 3 ∧
      minExp singleUrnPriors (singleUrnBet 1) = 0 ∧
      minExp singleUrnPriors (singleUrnBet 2) = 2 / 3 ∧
      minExp singleUrnPriors (singleUrnBet 3) = 1 / 3 := by
  have hC := singleUrnPriors_isPriorSet.1.prob
  have h0 := singleUrnPriors_mem (t := 0) le_rfl (by norm_num)
  have h1 := singleUrnPriors_mem (t := 2 / 3) (by norm_num) le_rfl
  refine ⟨minExp_eq_of_attained hC (fun p hp => (singleUrn_means hp).1.ge) h0
      (singleUrn_means h0).1,
    minExp_eq_of_attained hC (fun p hp => ?_) h0 (singleUrn_means h0).2.1,
    minExp_eq_of_attained hC (fun p hp => (singleUrn_means hp).2.2.1.ge) h0
      (singleUrn_means h0).2.2.1,
    minExp_eq_of_attained hC (fun p hp => ?_) h1 ((singleUrn_means h1).2.2.2.1.trans ?_)⟩
  · obtain ⟨-, e, -, -, h, -⟩ := singleUrn_means hp
    rwa [e]
  · obtain ⟨-, -, -, e, -, h⟩ := singleUrn_means hp
    rw [e]
    linarith
  · change (1 : ℝ) - 2 / 3 = 1 / 3
    norm_num

/-- The probabilities on the four states under which red has probability `1/2` in urn I; nothing is
assumed about urn II. -/
def twoUrnPriors : Set (UrnState → ℝ) := {p | IsProbVector p ∧ winProb p 0 true = 1 / 2}

/-- Sums over the four states. -/
theorem sum_urnState (F : UrnState → ℝ) : ∑ s, F s =
    F ![true, true] + F ![true, false] + F ![false, true] + F ![false, false] := by
  rw [← claim_13_3_two_urn_matrix.1.sum_comp F, Fin.sum_univ_four]
  rfl

/-- The prior with probability one half for each colour in urn I and colour `c` for sure in
urn II. -/
noncomputable def sureUrnPrior (c : Bool) (s : UrnState) : ℝ := if s 1 = c then 1 / 2 else 0

theorem sureUrnPrior_mem (c : Bool) : sureUrnPrior c ∈ twoUrnPriors ∧
    winProb (sureUrnPrior c) 1 (!c) = 0 := by
  refine ⟨⟨⟨fun s => ?_, ?_⟩, ?_⟩, ?_⟩
  · unfold sureUrnPrior
    split_ifs <;> norm_num
  · rw [sum_urnState]
    cases c <;> norm_num [sureUrnPrior]
  · rw [winProb, priorMean, sum_urnState]
    cases c <;> norm_num [sureUrnPrior, urnBet]
  · rw [winProb, priorMean, sum_urnState]
    cases c <;> norm_num [sureUrnPrior, urnBet]

theorem twoUrnPriors_isPriorSet : IsPriorSet twoUrnPriors ∧ Convex ℝ twoUrnPriors := by
  refine ⟨⟨⟨_, (sureUrnPrior_mem true).1⟩,
    isClosed_isProbVector.inter (isClosed_eq (priorMean_continuous _) continuous_const),
    fun p hp => hp.1⟩, ?_⟩
  rintro p ⟨hp, hp0⟩ q ⟨hq, hq0⟩ a b ha hb hab
  refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
  rw [winProb] at hp0 hq0 ⊢
  rw [priorMean_combo, hp0, hq0, ← add_mul, hab, one_mul]

/-- **Maxmin preferences explain the two-urn paradox**: with all probabilities that give each colour
probability `1/2` in urn I, both bets on urn I have the value `1/2` and both bets on urn II have the
value `0`. This is the pattern `IR ∼ IB ≻ IIR ∼ IIB`. -/
theorem claim_13_3_two_urn_maxmin (c : Bool) :
    minExp twoUrnPriors (urnBet 0 c) = 1 / 2 ∧ minExp twoUrnPriors (urnBet 1 c) = 0 := by
  have hC := twoUrnPriors_isPriorSet.1.prob
  have h1 : ∀ p ∈ twoUrnPriors, priorMean p (urnBet 0 c) = 1 / 2 := by
    intro p hp
    have h2 := winProb_add hp.1 0
    rw [hp.2] at h2
    cases c
    · change winProb p 0 false = 1 / 2
      linarith
    · exact hp.2
  refine ⟨minExp_eq_of_attained hC (fun p hp => (h1 p hp).ge) (sureUrnPrior_mem true).1
    (h1 _ (sureUrnPrior_mem true).1), ?_⟩
  refine minExp_eq_of_attained hC (fun p hp => ?_) (sureUrnPrior_mem (!c)).1 ?_
  · refine Finset.sum_nonneg fun s _ => mul_nonneg (hp.1.nonneg s) ?_
    unfold urnBet
    split_ifs <;> norm_num
  · have h2 := (sureUrnPrior_mem (!c)).2
    rwa [Bool.not_not] at h2

/-- The maxmin relation of `claim_13_3_two_urn_maxmin` is an instance of the hypotheses of
`claim_13_3_two_urn_paradox`: it is transitive, shows the modal preferences, and violates P2. -/
theorem claim_13_3_two_urn_instance :
    let r : (UrnState → ℝ) → (UrnState → ℝ) → Prop := fun f g =>
      minExp twoUrnPriors g ≤ minExp twoUrnPriors f
    TransitiveRel r ∧ IndiffPart r (urnBet 0 true) (urnBet 0 false) ∧
      StrictPart r (urnBet 0 false) (urnBet 1 true) ∧
      IndiffPart r (urnBet 1 true) (urnBet 1 false) ∧ ¬ SureThing r := by
  intro r
  obtain ⟨a1, a2⟩ := claim_13_3_two_urn_maxmin true
  obtain ⟨b1, b2⟩ := claim_13_3_two_urn_maxmin false
  have ht : TransitiveRel r := fun _ _ _ h1 h2 => le_trans h2 h1
  have h1 : IndiffPart r (urnBet 0 true) (urnBet 0 false) :=
    ⟨(b1.trans a1.symm).le, (a1.trans b1.symm).le⟩
  have h2 : StrictPart r (urnBet 0 false) (urnBet 1 true) := by
    constructor
    · change minExp _ _ ≤ minExp _ _
      rw [b1, a2]
      norm_num
    · change ¬ minExp _ _ ≤ minExp _ _
      rw [b1, a2]
      norm_num
  have h3 : IndiffPart r (urnBet 1 true) (urnBet 1 false) :=
    ⟨(b2.trans a2.symm).le, (a2.trans b2.symm).le⟩
  exact ⟨ht, h1, h2, h3, claim_13_3_two_urn_paradox ht h1 h2 h3⟩

/-! ### Symmetric priors, larger models, and the number of states -/

/-- **Second-order probabilities** (Gilboa, pp. 194-195): with a symmetric prior `μ` over the number
`k` of red balls among the `n` balls of the unknown urn, the overall probability of red is `1/2`,
and so is the one of black. The book has `n = 100`. -/
theorem claim_13_3_symmetric_prior {n : ℕ} (hn : 0 < n) {μ : Fin (n + 1) → ℝ}
    (hμ : IsProbVector μ) (hs : ∀ k, μ (Fin.rev k) = μ k) :
    ∑ k, μ k * ((k : ℝ) / n) = 1 / 2 ∧ ∑ k, μ k * (((n : ℝ) - k) / n) = 1 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ∑ k, μ k * ((k : ℝ) / n) = ∑ k, μ k * (((n : ℝ) - k) / n) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ((Fin.rev k : ℕ) : ℝ) = n - k := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Fin.revPerm_apply, hs, h2]
  have h2 : ∑ k, μ k * ((k : ℝ) / n) + ∑ k, μ k * (((n : ℝ) - k) / n) = 1 := by
    rw [← Finset.sum_add_distrib, ← hμ.total]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  constructor <;> linarith

/-- An instance of `claim_13_3_symmetric_prior`: the uniform prior over the compositions of the urn
with `100` balls. -/
theorem claim_13_3_symmetric_prior_instance :
    IsProbVector (fun _ : Fin 101 => (1 : ℝ) / 101) ∧
      ∀ k, (fun _ : Fin 101 => (1 : ℝ) / 101) (Fin.rev k) = (fun _ => 1 / 101) k :=
  ⟨⟨fun _ => by norm_num, by norm_num⟩, fun _ => rfl⟩

/-- **P2 in a larger model** (Gilboa, p. 196): the choices of the single-urn paradox do not satisfy
P2 in the model with states `R, B, Y`, but they can satisfy it in another model. Here a state only
says which of the four bets win, and the bets win on the events `{0, 1}`, `{0}`, `{0, 1, 2, 3}` and
`{0, 1, 2}` of a four-point space. There is a complete and transitive relation on all acts of this
model that satisfies P2 and has `red ≻ blue` and `not-red ≻ not-blue`. -/
theorem claim_13_3_larger_model :
    ∃ (e : Fin 4 → Fin 4 → ℝ) (r : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop),
      (∀ i s, e i s = 0 ∨ e i s = 1) ∧ IsPreference r ∧ SureThing r ∧
        StrictPart r (e 0) (e 1) ∧ StrictPart r (e 2) (e 3) := by
  refine ⟨![![1, 1, 0, 0], ![1, 0, 0, 0], ![1, 1, 1, 1], ![1, 1, 1, 0]],
    fun f g => ∑ s, g s ≤ ∑ s, f s, fun i s => ?_,
    ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => le_trans h2 h1⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases s <;> simp
  · intro T a a' b b' h1 h2
    have key : ∑ s, a s - ∑ s, b s = ∑ s, a' s - ∑ s, b' s := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ T
      · rw [(h1 s hs).1, (h1 s hs).2]
      · rw [(h2 s hs).1, (h2 s hs).2, sub_self, sub_self]
    change ∑ s, b s ≤ ∑ s, a s ↔ ∑ s, b' s ≤ ∑ s, a' s
    rw [← sub_nonneg, key, sub_nonneg]
  · norm_num [StrictPart, Fin.sum_univ_four]
  · norm_num [StrictPart, Fin.sum_univ_four]

/-- **Exponential growth** (Gilboa, p. 196): `n` binary conditions give `2 ^ n` states, and `n`
candidate predictors give `2 ^ n` different regression models. -/
theorem claim_13_3_exponential (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n ∧ Fintype.card (Finset (Fin n)) = 2 ^ n := by
  simp

end Gilboa.MaxminUtility

set_option linter.style.longLine false
#print axioms Gilboa.MaxminUtility.priorMean
#print axioms Gilboa.MaxminUtility.IsPriorSet
#print axioms Gilboa.MaxminUtility.IsPriorSet.mk
#print axioms Gilboa.MaxminUtility.IsPriorSet.nonempty
#print axioms Gilboa.MaxminUtility.IsPriorSet.closed
#print axioms Gilboa.MaxminUtility.IsPriorSet.prob
#print axioms Gilboa.MaxminUtility.minExp
#print axioms Gilboa.MaxminUtility.priorMean_add
#print axioms Gilboa.MaxminUtility.priorMean_smul
#print axioms Gilboa.MaxminUtility.priorMean_const
#print axioms Gilboa.MaxminUtility.priorMean_affine
#print axioms Gilboa.MaxminUtility.priorMean_mono
#print axioms Gilboa.MaxminUtility.priorMean_sub
#print axioms Gilboa.MaxminUtility.priorMean_combo
#print axioms Gilboa.MaxminUtility.priorMean_continuous
#print axioms Gilboa.MaxminUtility.priorMean_indicator
#print axioms Gilboa.MaxminUtility.exists_weights
#print axioms Gilboa.MaxminUtility.isClosed_isProbVector
#print axioms Gilboa.MaxminUtility.isProbVector_combo
#print axioms Gilboa.MaxminUtility.convex_isProbVector
#print axioms Gilboa.MaxminUtility.isProbVector_le_one
#print axioms Gilboa.MaxminUtility.IsPriorSet.isCompact
#print axioms Gilboa.MaxminUtility.allPriors_isPriorSet
#print axioms Gilboa.MaxminUtility.singleton_isPriorSet
#print axioms Gilboa.MaxminUtility.minExp_bddBelow
#print axioms Gilboa.MaxminUtility.minExp_le
#print axioms Gilboa.MaxminUtility.le_minExp
#print axioms Gilboa.MaxminUtility.claim_18_2_min_attained
#print axioms Gilboa.MaxminUtility.IsPriorSet.exists_minimizer
#print axioms Gilboa.MaxminUtility.minExp_singleton
#print axioms Gilboa.MaxminUtility.minExp_const
#print axioms Gilboa.MaxminUtility.minExp_mono
#print axioms Gilboa.MaxminUtility.minExp_affine
#print axioms Gilboa.MaxminUtility.minExp_add_const
#print axioms Gilboa.MaxminUtility.minExp_smul
#print axioms Gilboa.MaxminUtility.minExp_superadditive
#print axioms Gilboa.MaxminUtility.minExp_lipschitz
#print axioms Gilboa.MaxminUtility.minExp_continuous
#print axioms Gilboa.MaxminUtility.minExp_anti
#print axioms Gilboa.MaxminUtility.claim_18_2_convex_hull
#print axioms Gilboa.MaxminUtility.footnote_123
#print axioms Gilboa.MaxminUtility.isCompact_convexHull_of_compact
#print axioms Gilboa.MaxminUtility.claim_18_2_convex_hull_closed
#print axioms Gilboa.MaxminUtility.exists_separating
#print axioms Gilboa.MaxminUtility.mem_iff_minExp_le
#print axioms Gilboa.MaxminUtility.subset_iff_minExp_le
#print axioms Gilboa.MaxminUtility.eq_of_minExp_eq
#print axioms Gilboa.MaxminUtility.claim_18_4_same_hull
#print axioms Gilboa.MaxminUtility.IsSuperlinear
#print axioms Gilboa.MaxminUtility.IsSuperlinear.mk
#print axioms Gilboa.MaxminUtility.IsSuperlinear.mono
#print axioms Gilboa.MaxminUtility.IsSuperlinear.smul
#print axioms Gilboa.MaxminUtility.IsSuperlinear.add
#print axioms Gilboa.MaxminUtility.IsSuperlinear.one
#print axioms Gilboa.MaxminUtility.IsSuperlinear.neg_one
#print axioms Gilboa.MaxminUtility.IsSuperlinear.zero
#print axioms Gilboa.MaxminUtility.priorsOf
#print axioms Gilboa.MaxminUtility.IsSuperlinear.exists_prior
#print axioms Gilboa.MaxminUtility.IsSuperlinear.eq_minExp
#print axioms Gilboa.MaxminUtility.minExp_isSuperlinear
#print axioms Gilboa.MaxminUtility.superlinear_iff_existsUnique
#print axioms Gilboa.MaxminUtility.claim_18_1_marginal
#print axioms Gilboa.MaxminUtility.isConvexGame_iff
#print axioms Gilboa.MaxminUtility.priorCore
#print axioms Gilboa.MaxminUtility.priorCore_eq_core
#print axioms Gilboa.MaxminUtility.priorCore_isPriorSet
#print axioms Gilboa.MaxminUtility.priorCore_convex
#print axioms Gilboa.MaxminUtility.claim_18_1_shapley
#print axioms Gilboa.MaxminUtility.choquet_two_indicators
#print axioms Gilboa.MaxminUtility.choquet_isLeast_core
#print axioms Gilboa.MaxminUtility.claim_18_1_schmeidler_game
#print axioms Gilboa.MaxminUtility.claim_18_1_schmeidler
#print axioms Gilboa.MaxminUtility.choquet_neg_set
#print axioms Gilboa.MaxminUtility.claim_18_2_concave
#print axioms Gilboa.MaxminUtility.CIndependence
#print axioms Gilboa.MaxminUtility.UncertaintyAversion
#print axioms Gilboa.MaxminUtility.halfWeight
#print axioms Gilboa.MaxminUtility.HalfUncertaintyAversion
#print axioms Gilboa.MaxminUtility.MaxminAxioms
#print axioms Gilboa.MaxminUtility.MaxminAxioms.mk
#print axioms Gilboa.MaxminUtility.MaxminAxioms.weakOrder
#print axioms Gilboa.MaxminUtility.MaxminAxioms.continuity
#print axioms Gilboa.MaxminUtility.MaxminAxioms.cIndependence
#print axioms Gilboa.MaxminUtility.MaxminAxioms.monotonicity
#print axioms Gilboa.MaxminUtility.MaxminAxioms.nontrivial
#print axioms Gilboa.MaxminUtility.MaxminAxioms.uncertaintyAversion
#print axioms Gilboa.MaxminUtility.halfWeight_pos
#print axioms Gilboa.MaxminUtility.UncertaintyAversion.half
#print axioms Gilboa.MaxminUtility.claim_18_3_independence_cIndependence
#print axioms Gilboa.MaxminUtility.claim_18_3_independence_aversion
#print axioms Gilboa.MaxminUtility.claim_18_3_anscombeAumann
#print axioms Gilboa.MaxminUtility.maxminValue
#print axioms Gilboa.MaxminUtility.IsMaxminRep
#print axioms Gilboa.MaxminUtility.IsMaxminRep.mk
#print axioms Gilboa.MaxminUtility.IsMaxminRep.priors
#print axioms Gilboa.MaxminUtility.IsMaxminRep.convex
#print axioms Gilboa.MaxminUtility.IsMaxminRep.nonconstant
#print axioms Gilboa.MaxminUtility.IsMaxminRep.represents
#print axioms Gilboa.MaxminUtility.maxminValue_const
#print axioms Gilboa.MaxminUtility.maxminValue_affine
#print axioms Gilboa.MaxminUtility.maxminValue_mix_le
#print axioms Gilboa.MaxminUtility.maxminValue_mix_const
#print axioms Gilboa.MaxminUtility.IsMaxminRep.const_iff
#print axioms Gilboa.MaxminUtility.IsMaxminRep.strict_iff
#print axioms Gilboa.MaxminUtility.IsMaxminRep.indiff_iff
#print axioms Gilboa.MaxminUtility.IsMaxminRep.weakOrder
#print axioms Gilboa.MaxminUtility.IsMaxminRep.outcomeNontrivial
#print axioms Gilboa.MaxminUtility.IsMaxminRep.continuity
#print axioms Gilboa.MaxminUtility.IsMaxminRep.axioms
#print axioms Gilboa.MaxminUtility.theorem_9_instance
#print axioms Gilboa.MaxminUtility.claim_18_3_schmeidler_cIndependence
#print axioms Gilboa.MaxminUtility.exists_lottery_index
#print axioms Gilboa.MaxminUtility.exists_constant_utility
#print axioms Gilboa.MaxminUtility.nonconstant_of_not_weak
#print axioms Gilboa.MaxminUtility.exists_lottery_utility
#print axioms Gilboa.MaxminUtility.exists_act_utility
#print axioms Gilboa.MaxminUtility.exists_common_bound
#print axioms Gilboa.MaxminUtility.exists_superlinear
#print axioms Gilboa.MaxminUtility.exists_priors_of_axioms
#print axioms Gilboa.MaxminUtility.theorem_9
#print axioms Gilboa.MaxminUtility.footnote_124
#print axioms Gilboa.MaxminUtility.theorem_9_outcomes
#print axioms Gilboa.MaxminUtility.eq_of_eq_on_acts
#print axioms Gilboa.MaxminUtility.IsMaxminRep.priors_unique
#print axioms Gilboa.MaxminUtility.IsMaxminRep.affine
#print axioms Gilboa.MaxminUtility.theorem_9_unique
#print axioms Gilboa.MaxminUtility.claim_18_2_cognitive
#print axioms Gilboa.MaxminUtility.claim_18_2_nonconvex
#print axioms Gilboa.MaxminUtility.claim_18_2_both
#print axioms Gilboa.MaxminUtility.claim_18_1_aversion_iff_convex
#print axioms Gilboa.MaxminUtility.claim_18_2_uncertainty_liking
#print axioms Gilboa.MaxminUtility.majorityGame_isCapacity
#print axioms Gilboa.MaxminUtility.claim_18_2_empty_core
#print axioms Gilboa.MaxminUtility.claim_18_2_nonconvex_core
#print axioms Gilboa.MaxminUtility.claim_18_2_choquet_not_maxmin
#print axioms Gilboa.MaxminUtility.FinitelyDescribed
#print axioms Gilboa.MaxminUtility.priorCore_finitelyDescribed
#print axioms Gilboa.MaxminUtility.not_finitelyDescribed
#print axioms Gilboa.MaxminUtility.sqDist
#print axioms Gilboa.MaxminUtility.sqDist_continuous
#print axioms Gilboa.MaxminUtility.sqDist_combo_le
#print axioms Gilboa.MaxminUtility.arcHeight
#print axioms Gilboa.MaxminUtility.arcPoint
#print axioms Gilboa.MaxminUtility.arcPoint_apply
#print axioms Gilboa.MaxminUtility.arcHeight_facts
#print axioms Gilboa.MaxminUtility.disc_not_finitelyDescribed
#print axioms Gilboa.MaxminUtility.claim_18_2_six_numbers
#print axioms Gilboa.MaxminUtility.priorsC1
#print axioms Gilboa.MaxminUtility.priorsC1_isPriorSet
#print axioms Gilboa.MaxminUtility.claim_18_2_C1
#print axioms Gilboa.MaxminUtility.claim_18_2_conditional
#print axioms Gilboa.MaxminUtility.priorsC2
#print axioms Gilboa.MaxminUtility.priorsC2Closed
#print axioms Gilboa.MaxminUtility.centre_C2_facts
#print axioms Gilboa.MaxminUtility.claim_18_2_C2
#print axioms Gilboa.MaxminUtility.priorsC2Closed_isPriorSet
#print axioms Gilboa.MaxminUtility.claim_18_2_C2_not_closed
#print axioms Gilboa.MaxminUtility.priorsC3
#print axioms Gilboa.MaxminUtility.priorsC3Closed
#print axioms Gilboa.MaxminUtility.sqDist_two_points
#print axioms Gilboa.MaxminUtility.claim_18_2_C3_printed_false
#print axioms Gilboa.MaxminUtility.centre_C3_facts
#print axioms Gilboa.MaxminUtility.claim_18_2_C3
#print axioms Gilboa.MaxminUtility.priorsC3Closed_isPriorSet
#print axioms Gilboa.MaxminUtility.claim_18_2_maxmin_not_choquet
#print axioms Gilboa.MaxminUtility.intervalPriors
#print axioms Gilboa.MaxminUtility.isProbVector_two
#print axioms Gilboa.MaxminUtility.priorMean_two
#print axioms Gilboa.MaxminUtility.intervalPriors_isPriorSet
#print axioms Gilboa.MaxminUtility.minExp_intervalPriors
#print axioms Gilboa.MaxminUtility.intervalPriors_zero_one
#print axioms Gilboa.MaxminUtility.utilityOf_coinBet
#print axioms Gilboa.MaxminUtility.claim_18_4_all_priors
#print axioms Gilboa.MaxminUtility.claim_18_4_smaller_set
#print axioms Gilboa.MaxminUtility.claim_18_4_core
#print axioms Gilboa.MaxminUtility.claim_18_5_second_order
#print axioms Gilboa.MaxminUtility.costValue
#print axioms Gilboa.MaxminUtility.indicatorCost
#print axioms Gilboa.MaxminUtility.indicatorCost_values
#print axioms Gilboa.MaxminUtility.claim_18_5_cost
#print axioms Gilboa.MaxminUtility.IsConvexCost
#print axioms Gilboa.MaxminUtility.IsConcaveCost
#print axioms Gilboa.MaxminUtility.claim_18_5_cost_convex
#print axioms Gilboa.MaxminUtility.claim_18_5_concave_printed_false
#print axioms Gilboa.MaxminUtility.claim_18_8_no_trade
#print axioms Gilboa.MaxminUtility.claim_18_8_single_prior
#print axioms Gilboa.MaxminUtility.claim_18_8_more_uncertainty
#print axioms Gilboa.MaxminUtility.claim_18_8_example
#print axioms Gilboa.MaxminUtility.footnote_132
#print axioms Gilboa.MaxminUtility.dualPriors
#print axioms Gilboa.MaxminUtility.dualPriors_closed_convex
#print axioms Gilboa.MaxminUtility.normalize_weights
#print axioms Gilboa.MaxminUtility.closed_cone_priors
#print axioms Gilboa.MaxminUtility.open_cone_priors
#print axioms Gilboa.MaxminUtility.exists_weight_near_one
#print axioms Gilboa.MaxminUtility.exists_weight_near_zero
#print axioms Gilboa.MaxminUtility.prefCone
#print axioms Gilboa.MaxminUtility.prefCone_smul
#print axioms Gilboa.MaxminUtility.prefCone_mem_iff
#print axioms Gilboa.MaxminUtility.prefCone_add
#print axioms Gilboa.MaxminUtility.exists_act_difference
#print axioms Gilboa.MaxminUtility.prefCone_mem_iff_const
#print axioms Gilboa.MaxminUtility.ConstantCompleteness
#print axioms Gilboa.MaxminUtility.ClosedMixtures
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.mk
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.refl
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.trans
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.constantCompleteness
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.continuity
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.independence
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.monotonicity
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.nontrivial
#print axioms Gilboa.MaxminUtility.IsUnanimityRep
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.mk
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.priors
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.convex
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.nonconstant
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.represents
#print axioms Gilboa.MaxminUtility.priorMean_constAct
#print axioms Gilboa.MaxminUtility.priorMean_mix
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.const_iff
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.iff_minExp
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.axioms
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.exists_utility
#print axioms Gilboa.MaxminUtility.ObjectiveAxioms.exists_priors
#print axioms Gilboa.MaxminUtility.claim_18_6_bewley
#print axioms Gilboa.MaxminUtility.claim_18_6_instance
#print axioms Gilboa.MaxminUtility.eq_of_nonneg_iff
#print axioms Gilboa.MaxminUtility.IsUnanimityRep.affine
#print axioms Gilboa.MaxminUtility.claim_18_6_unique
#print axioms Gilboa.MaxminUtility.claim_18_6_complete_iff
#print axioms Gilboa.MaxminUtility.OpenMixtures
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.mk
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.irrefl
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.trans
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.constantOrder
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.openMixtures
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.independence
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.strictMonotonicity
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.nontrivial
#print axioms Gilboa.MaxminUtility.IsBewleyRep
#print axioms Gilboa.MaxminUtility.IsBewleyRep.mk
#print axioms Gilboa.MaxminUtility.IsBewleyRep.priors
#print axioms Gilboa.MaxminUtility.IsBewleyRep.convex
#print axioms Gilboa.MaxminUtility.IsBewleyRep.nonconstant
#print axioms Gilboa.MaxminUtility.IsBewleyRep.represents
#print axioms Gilboa.MaxminUtility.minExp_pos_iff
#print axioms Gilboa.MaxminUtility.IsBewleyRep.iff_minExp
#print axioms Gilboa.MaxminUtility.IsBewleyRep.const_iff
#print axioms Gilboa.MaxminUtility.IsBewleyRep.axioms
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.exists_utility
#print axioms Gilboa.MaxminUtility.mix_mix_common
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.exchange
#print axioms Gilboa.MaxminUtility.StrictObjectiveAxioms.exists_priors
#print axioms Gilboa.MaxminUtility.claim_18_6_bewley_strict
#print axioms Gilboa.MaxminUtility.claim_18_6_strict_instance
#print axioms Gilboa.MaxminUtility.claim_18_6_strict_unique
#print axioms Gilboa.MaxminUtility.Consistency
#print axioms Gilboa.MaxminUtility.Caution
#print axioms Gilboa.MaxminUtility.exists_act_and_constant
#print axioms Gilboa.MaxminUtility.claim_18_7_consistency
#print axioms Gilboa.MaxminUtility.claim_18_7_caution
#print axioms Gilboa.MaxminUtility.claim_18_7_both
#print axioms Gilboa.MaxminUtility.affine_of_strict_imp
#print axioms Gilboa.MaxminUtility.claim_18_7_consistency_general
#print axioms Gilboa.MaxminUtility.claim_18_7_caution_general
#print axioms Gilboa.MaxminUtility.claim_18_7_representation
#print axioms Gilboa.MaxminUtility.claim_18_7_single_set
#print axioms Gilboa.MaxminUtility.intervalUnanimity
#print axioms Gilboa.MaxminUtility.intervalMaxmin
#print axioms Gilboa.MaxminUtility.interval_reps
#print axioms Gilboa.MaxminUtility.claim_18_7_proper_subset
#print axioms Gilboa.MaxminUtility.claim_18_7_independence
#print axioms Gilboa.MaxminUtility.claim_18_7_cycle
#print axioms Gilboa.MaxminUtility.claim_18_7_cycle_instance
#print axioms Gilboa.MaxminUtility.claim_13_3_reasoned_choice
#print axioms Gilboa.MaxminUtility.UrnState
#print axioms Gilboa.MaxminUtility.urnStates
#print axioms Gilboa.MaxminUtility.urnBet
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_matrix
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_agree
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_p2
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_black
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_paradox
#print axioms Gilboa.MaxminUtility.winProb
#print axioms Gilboa.MaxminUtility.winProb_add
#print axioms Gilboa.MaxminUtility.urnBet_expectedUtility
#print axioms Gilboa.MaxminUtility.claim_13_3_no_expected_utility
#print axioms Gilboa.MaxminUtility.claim_13_3_no_probabilistic_rule
#print axioms Gilboa.MaxminUtility.singleUrnBet
#print axioms Gilboa.MaxminUtility.claim_13_3_single_urn_p2
#print axioms Gilboa.MaxminUtility.claim_13_3_single_urn_paradox
#print axioms Gilboa.MaxminUtility.claim_13_3_single_urn_no_rule
#print axioms Gilboa.MaxminUtility.singleUrnPriors
#print axioms Gilboa.MaxminUtility.singleUrn_means
#print axioms Gilboa.MaxminUtility.singleUrnPriors_mem
#print axioms Gilboa.MaxminUtility.claim_13_3_single_urn_ranges
#print axioms Gilboa.MaxminUtility.minExp_eq_of_attained
#print axioms Gilboa.MaxminUtility.singleUrnPriors_isPriorSet
#print axioms Gilboa.MaxminUtility.claim_13_3_single_urn_maxmin
#print axioms Gilboa.MaxminUtility.twoUrnPriors
#print axioms Gilboa.MaxminUtility.sum_urnState
#print axioms Gilboa.MaxminUtility.sureUrnPrior
#print axioms Gilboa.MaxminUtility.sureUrnPrior_mem
#print axioms Gilboa.MaxminUtility.twoUrnPriors_isPriorSet
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_maxmin
#print axioms Gilboa.MaxminUtility.claim_13_3_two_urn_instance
#print axioms Gilboa.MaxminUtility.claim_13_3_symmetric_prior
#print axioms Gilboa.MaxminUtility.claim_13_3_symmetric_prior_instance
#print axioms Gilboa.MaxminUtility.claim_13_3_larger_model
#print axioms Gilboa.MaxminUtility.claim_13_3_exponential
