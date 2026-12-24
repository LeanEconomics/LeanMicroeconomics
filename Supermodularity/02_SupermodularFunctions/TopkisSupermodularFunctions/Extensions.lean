/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.Preservation
import TopkisLattices.InequalitySystems
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Supermodular extensions and sets of maximizers

Topkis, *Supermodularity and Complementarity*, Section 2.7.2, pp. 73-74: a supermodular function on
a finite sublattice of `ℝⁿ`, or a continuously differentiable one on a compact sublattice, has a
supermodular extension to `ℝⁿ` (Theorem 2.7.8); its application to the edges of an acyclic network
(Example 2.7.4); and each nonempty compact sublattice of `ℝⁿ` is the set of unconstrained maximizers
of a supermodular function on `ℝⁿ` (Theorem 2.7.9).

Both constructions maximize a penalized function `f x - γ ∑ |xᵢ - zᵢ|` over `x` and use Theorem
2.7.6. `extension_of_penalty` does this on any lattice, for any distance whose negative is
supermodular. The extension theorem then needs only the inequality (2.7.5), and Theorem 2.7.9 only
that the sublattice is closed. "`h` is an extension of `f` from `X`" (p. 73) is
`Set.EqOn h f X`.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- The distance `∑ i, |x i - z i|` on `ℝⁿ` that the penalties use (Topkis, p. 73). -/
def l1Dist {ι : Type*} [Fintype ι] (x z : ι → ℝ) : ℝ := ∑ i, |x i - z i|

/-- The scalar inequality behind the supermodularity of `-|a - b|`. -/
theorem extension_abs_max_min (a b c d : ℝ) :
    |max a c - max b d| + |min a c - min b d| ≤ |a - b| + |c - d| := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;>
    rcases abs_cases (a - b) with h3 | h3 <;> rcases abs_cases (c - d) with h4 | h4 <;>
    rcases abs_cases (c - b) with h5 | h5 <;> rcases abs_cases (a - d) with h6 | h6 <;>
    linarith

/-- For an increasing function `u` on a chain, `-|u a - u b|` satisfies the supermodular inequality
in `(a, b)`. -/
theorem extension_abs_chain {α : Type*} [LinearOrder α] {u : α → ℝ} (hu : Monotone u)
    (a b c d : α) :
    |u (a ⊔ c) - u (b ⊔ d)| + |u (a ⊓ c) - u (b ⊓ d)| ≤ |u a - u b| + |u c - u d| := by
  rw [hu.map_sup, hu.map_sup, hu.map_inf, hu.map_inf]
  exact extension_abs_max_min _ _ _ _

/-- The function `-∑ i, |x i - z i|` is supermodular in `(x, z)` on `ℝⁿ × ℝⁿ`, as used in the
proofs of Theorems 2.7.8 and 2.7.9 (Topkis, pp. 73-74). -/
theorem extension_l1_supermodular {ι : Type*} [Fintype ι] :
    SupermodularOn (fun q : (ι → ℝ) × (ι → ℝ) => -l1Dist q.1 q.2) Set.univ := by
  intro p _ q _
  have h : l1Dist (p ⊔ q).1 (p ⊔ q).2 + l1Dist (p ⊓ q).1 (p ⊓ q).2 ≤
      l1Dist p.1 p.2 + l1Dist q.1 q.2 := by
    simp only [l1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => extension_abs_max_min _ _ _ _
  linarith

/-- The distance of a point from itself is zero. -/
theorem l1Dist_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- The distance is symmetric. -/
theorem l1Dist_comm {ι : Type*} [Fintype ι] (x z : ι → ℝ) : l1Dist x z = l1Dist z x :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- The triangle inequality. -/
theorem l1Dist_triangle {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  rw [l1Dist, l1Dist, l1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

/-- The distance is at least the distance in the maximum norm. -/
theorem dist_le_l1Dist {ι : Type*} [Fintype ι] (x z : ι → ℝ) : dist x z ≤ l1Dist x z := by
  refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun i => |x i - z i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)

/-- Distinct points have positive distance. -/
theorem l1Dist_pos {ι : Type*} [Fintype ι] {x z : ι → ℝ} (h : x ≠ z) : 0 < l1Dist x z :=
  (dist_pos.2 h).trans_le (dist_le_l1Dist x z)

/-! ### Theorem 2.7.8 -/

/-- **The construction in Theorem 2.7.8** (Topkis, p. 73) on any lattice. Let `d` be a distance with
`-d` supermodular in the pair of points, let `f` be supermodular on a nonempty sublattice `X`, and
suppose that `f x - γ d(x, z) ≤ f z` on `X`, which is inequality (2.7.5). Then
`h z = sup {f x - γ d(x, z) | x ∈ X}` is a supermodular extension of `f`. -/
theorem extension_of_penalty {α : Type*} [Lattice α] {f : α → ℝ} {X : Set α}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X) {d : α → α → ℝ}
    (hd0 : ∀ x, d x x = 0) (hcomm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsm : SupermodularOn (fun q : α × α => -d q.1 q.2) Set.univ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hpen : ∀ x ∈ X, ∀ z ∈ X, f x - γ * d x z ≤ f z) :
    SupermodularOn (fun z => sSup ((fun x => f x - γ * d x z) '' X)) Set.univ ∧
      Set.EqOn (fun z => sSup ((fun x => f x - γ * d x z) '' X)) f X := by
  obtain ⟨x₀, hx₀⟩ := hne
  constructor
  · refine theorem_2_7_6_prod (f := fun q : α × α => f q.1 - γ * d q.1 q.2) hX
      ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩ ⟨x₀, hx₀⟩ ?_ ?_
    · intro p hp q hq
      have h1 := hf hp.1 hq.1
      have h2 := mul_le_mul_of_nonneg_left (hsm (Set.mem_univ p) (Set.mem_univ q)) hγ
      simp only [mul_add, mul_neg] at h2
      have h3 : f (p.1 ⊔ q.1) = f (p ⊔ q).1 := rfl
      have h4 : f (p.1 ⊓ q.1) = f (p ⊓ q).1 := rfl
      simp only
      linarith
    · intro z _
      refine ⟨f x₀ + γ * d x₀ z, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hpen x hx x₀ hx₀
      have h2 := mul_le_mul_of_nonneg_left (htri x z x₀) hγ
      rw [hcomm z x₀, mul_add] at h2
      simp only
      linarith
  · intro z hz
    have h : IsGreatest ((fun x => f x - γ * d x z) '' X) (f z) :=
      ⟨⟨z, hz, by simp [hd0]⟩, by rintro _ ⟨x, hx, rfl⟩; exact hpen x hx z hz⟩
    exact h.csSup_eq

/-- Inequality (2.7.5) holds for some `γ` on each finite set (Topkis, p. 73). -/
theorem extension_exists_penalty_finite {α : Type*} (f : α → ℝ) {X : Set α} (hX : X.Finite)
    {d : α → α → ℝ} (hd0 : ∀ x, d x x = 0) (hpos : ∀ x y, x ≠ y → 0 < d x y) :
    ∃ γ, 0 ≤ γ ∧ ∀ x ∈ X, ∀ z ∈ X, f x - γ * d x z ≤ f z := by
  obtain ⟨M, hM⟩ := ((hX.prod hX).image fun q : α × α => (f q.1 - f q.2) / d q.1 q.2).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x hx z hz => ?_⟩
  by_cases h : x = z
  · subst h
    simp [hd0]
  · have h1 : (f x - f z) / d x z ≤ max M 0 :=
      (hM ⟨(x, z), ⟨hx, hz⟩, rfl⟩).trans (le_max_left _ _)
    rw [div_le_iff₀ (hpos x z h)] at h1
    linarith

/-- **Theorem 2.7.8** (Topkis, p. 73) under inequality (2.7.5) alone: a supermodular function on a
nonempty sublattice `X` of `ℝⁿ` with `f x - γ ∑ |xᵢ - zᵢ| ≤ f z` on `X` has a supermodular
extension to `ℝⁿ`. -/
theorem theorem_2_7_8_of_penalty {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X) {γ : ℝ} (hγ : 0 ≤ γ)
    (hpen : ∀ x ∈ X, ∀ z ∈ X, f x - γ * ∑ i, |x i - z i| ≤ f z) :
    ∃ h : (ι → ℝ) → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X :=
  ⟨_, extension_of_penalty hX hne hf l1Dist_self l1Dist_comm l1Dist_triangle
    extension_l1_supermodular hγ hpen⟩

/-- **Theorem 2.7.8** (Topkis, p. 73) for a function that is Lipschitz on the sublattice, which need
be neither finite nor compact. -/
theorem theorem_2_7_8_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X) {K : NNReal}
    (hK : LipschitzOnWith K f X) :
    ∃ h : (ι → ℝ) → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X := by
  refine theorem_2_7_8_of_penalty hX hne hf K.2 fun x hx z hz => ?_
  have h1 := hK.dist_le_mul x hx z hz
  have h2 := mul_le_mul_of_nonneg_left (dist_le_l1Dist x z) K.2
  rw [Real.dist_eq] at h1
  have h3 := (le_abs_self _).trans (h1.trans h2)
  rw [l1Dist] at h3
  linarith

/-- **Theorem 2.7.8** (Topkis, p. 73): let `f` be supermodular on a nonempty sublattice `X` of `ℝⁿ`,
and suppose either that `X` is finite, or that `X` is compact and `f` is continuously
differentiable on a compact convex set that contains `X`. Then `f` has a supermodular extension
from `X` to `ℝⁿ`. -/
theorem theorem_2_7_8 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (h : X.Finite ∨ (IsCompact X ∧ ∃ C, IsCompact C ∧ Convex ℝ C ∧ X ⊆ C ∧ ContDiffOn ℝ 1 f C)) :
    ∃ h : (ι → ℝ) → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X := by
  rcases h with hfin | ⟨-, C, hC, hconv, hXC, hdiff⟩
  · obtain ⟨γ, hγ, hpen⟩ := extension_exists_penalty_finite f hfin (d := l1Dist) l1Dist_self
      fun _ _ => l1Dist_pos
    exact theorem_2_7_8_of_penalty hX hne hf hγ hpen
  · obtain ⟨K, hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero hconv hC
    exact theorem_2_7_8_lipschitz hX hne hf (hK.mono hXC)

/-- **The analogue of Theorem 2.7.8 for concave functions** (Topkis, p. 73): a concave function that
is continuously differentiable on a nonempty compact convex set has a concave extension to the
whole space. -/
theorem claim_2_7_concave_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X : Set E} (hne : X.Nonempty) (hc : IsCompact X) (hf : ConcaveOn ℝ X f)
    (hdiff : ContDiffOn ℝ 1 f X) :
    ∃ h : E → ℝ, ConcaveOn ℝ Set.univ h ∧ Set.EqOn h f X := by
  obtain ⟨K, hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero hf.1 hc
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hpen : ∀ x ∈ X, ∀ z ∈ X, f x - K * ‖x - z‖ ≤ f z := fun x hx z hz => by
    have h1 := hK.dist_le_mul x hx z hz
    rw [Real.dist_eq, dist_eq_norm] at h1
    linarith [le_abs_self (f x - f z)]
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun z => sSup ((fun x => f x - K * ‖x - z‖) '' X), ?_, fun z hz => ?_⟩
  · have hconc : ConcaveOn ℝ (X ×ˢ (Set.univ : Set E)) fun q => f q.1 - K * ‖q.1 - q.2‖ := by
      refine ⟨hf.1.prod convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
      have h1 := hf.2 hp.1 hq.1 ha hb hab
      have h2 : ‖(a • p + b • q).1 - (a • p + b • q).2‖ ≤
          a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖ := by
        have h3 : (a • p + b • q).1 - (a • p + b • q).2 =
            a • (p.1 - p.2) + b • (q.1 - q.2) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]
          abel
        rw [h3]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h4 := mul_le_mul_of_nonneg_left h2 hK0
      simp only [smul_eq_mul] at h1 ⊢
      have h5 : f (a • p + b • q).1 = f (a • p.1 + b • q.1) := rfl
      rw [h5]
      linarith
    have h := claim_2_7_concave_partialSup hconc
      (g := fun z => sSup ((fun x => f x - K * ‖x - z‖) '' X)) (by
        intro z _
        have hsec : sectionAt (X ×ˢ (Set.univ : Set E)) z = X :=
          Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
        rw [hsec]
        refine isLUB_csSup (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ⟨f x₀ + K * ‖z - x₀‖, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h1 := hpen x hx x₀ hx₀
        have h2 := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x z x₀) hK0
        simp only
        linarith)
    rwa [Set.snd_image_prod ⟨x₀, hx₀⟩] at h
  · have h : IsGreatest ((fun x => f x - K * ‖x - z‖) '' X) (f z) :=
      ⟨⟨z, hz, by simp⟩, by rintro _ ⟨x, hx, rfl⟩; exact hpen x hx z hz⟩
    exact h.csSup_eq

/-! ### Example 2.7.4 -/

/-- **Finite sublattices of a product of two chains** (the form of Theorem 2.7.8, Topkis, p. 73,
behind Example 2.7.4): if each chain has a strictly increasing real-valued function, then each
supermodular function on a finite sublattice of the product has a supermodular extension to the
product. -/
theorem extension_two_chains {α β : Type*} [LinearOrder α] [LinearOrder β] {u : α → ℝ}
    {v : β → ℝ} (hu : StrictMono u) (hv : StrictMono v) {f : α × β → ℝ} {X : Set (α × β)}
    (hX : IsSublattice X) (hfin : X.Finite) (hf : SupermodularOn f X) :
    ∃ h : α × β → ℝ, SupermodularOn h Set.univ ∧ Set.EqOn h f X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun _ _ _ _ => le_rfl, Set.eqOn_empty _ _⟩
  let d : α × β → α × β → ℝ := fun p q => |u p.1 - u q.1| + |v p.2 - v q.2|
  have hd0 : ∀ p, d p p = 0 := fun p => by simp [d]
  have hpos : ∀ p q, p ≠ q → 0 < d p q := fun p q hpq => by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 (sub_ne_zero.2 (hv.injective.ne h2)))
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 (sub_ne_zero.2 (hu.injective.ne h1))) (abs_nonneg _)
  obtain ⟨γ, hγ, hpen⟩ := extension_exists_penalty_finite f hfin hd0 hpos
  refine ⟨_, extension_of_penalty hX hne hf hd0
    (fun p q => congrArg₂ (· + ·) (abs_sub_comm _ _) (abs_sub_comm _ _)) (fun p q r => ?_)
    (fun p _ q _ => ?_) hγ hpen⟩
  · have h1 := abs_sub_le (u p.1) (u q.1) (u r.1)
    have h2 := abs_sub_le (v p.2) (v q.2) (v r.2)
    simp only [d]
    linarith
  · have h1 := extension_abs_chain hu.monotone p.1.1 p.2.1 q.1.1 q.2.1
    have h2 := extension_abs_chain hv.monotone p.1.2 p.2.2 q.1.2 q.2.2
    simp only [d, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith

/-- The directed edges `(i, j)`, `1 ≤ i < j ≤ n`, of an acyclic network with `n` nodes, as points of
the plane (Topkis, p. 73). -/
def acyclicEdges (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ i j : ℤ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))}

/-- The directed edges `(i, j)`, `1 ≤ i ≤ n` and `1 ≤ j ≤ n`, of the full network with `n` nodes, as
points of the plane (Topkis, p. 73). -/
def fullEdges (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ i j : ℤ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))}

/-- **Example 2.7.4** (Topkis, p. 73): the edges of the acyclic network with `n` nodes form a
sublattice of the plane contained in the edges of the full network, and each supermodular function
on them has an extension to a supermodular function on the edges of the full network. -/
theorem example_2_7_4 (n : ℕ) : IsSublattice (acyclicEdges n) ∧ acyclicEdges n ⊆ fullEdges n ∧
    ∀ f : ℝ × ℝ → ℝ, SupermodularOn f (acyclicEdges n) →
      ∃ h : ℝ × ℝ → ℝ, SupermodularOn h (fullEdges n) ∧ Set.EqOn h f (acyclicEdges n) := by
  have hT : IsSublattice (acyclicEdges n) := example_2_2_7_d n
  refine ⟨hT, ?_, fun f hf => ?_⟩
  · rintro _ ⟨i, j, h1, h2, h3, rfl⟩
    exact ⟨i, j, h1, by omega, by omega, h3, rfl⟩
  · have hfin : (acyclicEdges n).Finite := by
      refine (((Set.finite_Icc (1 : ℤ) n).prod (Set.finite_Icc (1 : ℤ) n)).image
        fun q : ℤ × ℤ => ((q.1 : ℝ), (q.2 : ℝ))).subset ?_
      rintro _ ⟨i, j, h1, h2, h3, rfl⟩
      exact ⟨(i, j), ⟨⟨h1, by omega⟩, ⟨by omega, h3⟩⟩, rfl⟩
    obtain ⟨h, h1, h2⟩ := extension_two_chains strictMono_id strictMono_id hT hfin hf
    exact ⟨h, fun x _ y _ => h1 (Set.mem_univ x) (Set.mem_univ y), h2⟩

/-- **Example 2.7.4** (Topkis, p. 73) with the nodes indexed by `Fin n`: each supermodular function
on the pairs `(i, j)` with `i < j` has a supermodular extension to all pairs. -/
theorem example_2_7_4_fin (n : ℕ) (f : Fin n × Fin n → ℝ)
    (hf : SupermodularOn f {q | q.1 < q.2}) :
    ∃ h : Fin n × Fin n → ℝ, SupermodularOn h Set.univ ∧ ∀ i j, i < j → h (i, j) = f (i, j) := by
  have hu : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i j hij => Nat.cast_lt.2 hij
  have hT : IsSublattice {q : Fin n × Fin n | q.1 < q.2} :=
    ⟨fun p (hp : p.1 < p.2) q (hq : q.1 < q.2) => sup_lt_iff.2
        ⟨hp.trans_le le_sup_left, hq.trans_le le_sup_right⟩,
      fun p (hp : p.1 < p.2) q (hq : q.1 < q.2) => lt_inf_iff.2
        ⟨inf_le_left.trans_lt hp, inf_le_right.trans_lt hq⟩⟩
  obtain ⟨h, h1, h2⟩ := extension_two_chains hu hu hT (Set.toFinite _) hf
  exact ⟨h, h1, fun i j hij => h2 (show (i, j) ∈ {q : Fin n × Fin n | q.1 < q.2} from hij)⟩

/-! ### Theorem 2.7.9 -/

/-- **Theorem 2.7.9** (Topkis, p. 74) for closed sublattices: each nonempty closed sublattice `X` of
`ℝⁿ` is the set of maximizers over `ℝⁿ` of a supermodular function, for example of
`x ↦ sup {-∑ |xᵢ - zᵢ| | z ∈ X}`. -/
theorem theorem_2_7_9_closed {ι : Type*} [Finite ι] {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hne : X.Nonempty) (hcl : IsClosed X) :
    ∃ f : (ι → ℝ) → ℝ, SupermodularOn f Set.univ ∧ argmaxOn f Set.univ = X := by
  have := Fintype.ofFinite ι
  have h := extension_of_penalty (f := fun _ => 0) hX hne (fun _ _ _ _ => le_rfl) l1Dist_self
    l1Dist_comm l1Dist_triangle extension_l1_supermodular zero_le_one fun x _ z _ => by
      have := (dist_nonneg (x := x) (y := z)).trans (dist_le_l1Dist x z)
      simpa using this
  set f : (ι → ℝ) → ℝ := fun z => sSup ((fun x => 0 - 1 * l1Dist x z) '' X) with hfdef
  have hlt : ∀ z, z ∉ X → f z < 0 := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z hz
    have h1 : f z ≤ -ε := csSup_le (hne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      have h2 : ε ≤ dist x z := not_lt.1 fun h2 => hball h2 hx
      linarith [dist_le_l1Dist x z])
    linarith
  have hle : ∀ z, f z ≤ 0 := fun z => by
    by_cases hz : z ∈ X
    · exact (h.2 hz).le
    · exact (hlt z hz).le
  refine ⟨f, h.1, Set.ext fun z => ⟨fun hz => ?_, fun hz => ⟨Set.mem_univ _, fun y _ => ?_⟩⟩⟩
  · by_contra hzX
    obtain ⟨x, hx⟩ := hne
    have h1 := hz.2 x (Set.mem_univ x)
    have h2 : f x = 0 := h.2 hx
    linarith [hlt z hzX]
  · have h2 : f z = 0 := h.2 hz
    rw [h2]
    exact hle y

/-- **Theorem 2.7.9** (Topkis, p. 74): each nonempty compact sublattice `X` of `ℝⁿ` is the set of
maximizers over `ℝⁿ` of some supermodular function. -/
theorem theorem_2_7_9 {ι : Type*} [Finite ι] {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hne : X.Nonempty) (hc : IsCompact X) :
    ∃ f : (ι → ℝ) → ℝ, SupermodularOn f Set.univ ∧ X = argmaxOn f Set.univ :=
  have ⟨f, h1, h2⟩ := theorem_2_7_9_closed hX hne hc.isClosed
  ⟨f, h1, h2.symm⟩

end Topkis.SupermodularFunctions
