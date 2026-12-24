/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.EReal.Operations
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Cyclic monotonicity

Chambers and Echenique, *Revealed Preference Theory*, §1.4, pp. 9-11: cyclically monotone
correspondences, Theorem 1.9 and Corollary 1.10 (Rockafellar), and the remarks on monotone
correspondences and on dropping the hypotheses.

A correspondence `ρ : X ⇉ ℝⁿ` on `X ⊆ ℝⁿ` is a function `ρ` into sets together with the set `X`;
only its values on `X` matter. In the same way a function `u : X → ℝ` is a function on the whole
space of which only the values on `X` matter. Infima are stated as greatest lower bounds
(`IsGLB`), so that they are genuine.

In the second hypothesis of Theorem 1.9 the finiteness of `⋃ ρ(x)` alone is enough
(`theorem_1_9_finite_values`).
-/

namespace CE.Foundations

variable {κ : Type*} [Fintype κ]

/-- `ρ` is cyclically monotone on `X`, p. 9. The cycle is `x 0, …, x n` with `x n = x 0`; the book
writes `x 1, …, x L` with `L = n + 1`. -/
def CyclicallyMonotone (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) : Prop :=
  ∀ (n : ℕ) (x z : ℕ → κ → ℝ), (∀ i < n, x i ∈ X) → (∀ i < n, z i ∈ ρ (x i)) → x n = x 0 →
    0 ≤ ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i)

/-- `ρ` is monotone on `X`, p. 9. -/
def MonotoneCorrespondence (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ zx ∈ ρ x, ∀ zy ∈ ρ y, 0 ≤ zx ⬝ᵥ (y - x) + zy ⬝ᵥ (x - y)

/-- The values `u x + z · (y - x)`, for `x ∈ X` and `z ∈ ρ x`, whose infimum is the potential in
Theorem 1.9 (III). -/
def affineValues (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) (u : (κ → ℝ) → ℝ) (y : κ → ℝ) :
    Set ℝ := {r | ∃ x ∈ X, ∃ z ∈ ρ x, r = u x + z ⬝ᵥ (y - x)}

/-- The values of the paths from `x₀` to `y`: the sums in the definition of `u` on p. 10. -/
def pathValues (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) (x₀ y : κ → ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x z : ℕ → κ → ℝ), (∀ i < n, x i ∈ X) ∧ (∀ i < n, z i ∈ ρ (x i)) ∧ x 0 = x₀ ∧
    x n = y ∧ r = ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i)}

variable {X : Set (κ → ℝ)} {ρ : (κ → ℝ) → Set (κ → ℝ)}

theorem zero_mem_pathValues (x₀ : κ → ℝ) : (0 : ℝ) ∈ pathValues X ρ x₀ x₀ :=
  ⟨0, fun _ => x₀, fun _ => 0, by simp, by simp, rfl, rfl, by simp⟩

/-- Extending a path by one step. -/
theorem pathValues_snoc {x₀ x y z : κ → ℝ} {r : ℝ} (hr : r ∈ pathValues X ρ x₀ x) (hx : x ∈ X)
    (hz : z ∈ ρ x) : r + z ⬝ᵥ (y - x) ∈ pathValues X ρ x₀ y := by
  obtain ⟨n, p, q, hp, hq, h0, hn, rfl⟩ := hr
  refine ⟨n + 1, fun i => if i ≤ n then p i else y, fun i => if i < n then q i else z,
    fun i hi => ?_, fun i hi => ?_, by simpa using h0, by simp, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simpa [h.le] using hp i h
    · simpa [hn] using hx
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simpa [h.le, h] using hq i h
    · simpa [hn] using hz
  · rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.1 hi
      have h' : i + 1 ≤ n := h
      simp [h, h.le, h']
    · simp [hn]

/-- A path is trivial or has a last step. -/
theorem pathValues_cases {x₀ y : κ → ℝ} {r : ℝ} (hr : r ∈ pathValues X ρ x₀ y) :
    (y = x₀ ∧ r = 0) ∨ ∃ x ∈ X, ∃ z ∈ ρ x, ∃ s ∈ pathValues X ρ x₀ x, r = s + z ⬝ᵥ (y - x) := by
  obtain ⟨n, p, q, hp, hq, h0, hn, rfl⟩ := hr
  rcases n with _ | n
  · exact Or.inl ⟨hn.symm.trans h0, by simp⟩
  · refine Or.inr ⟨p n, hp n n.lt_succ_self, q n, hq n n.lt_succ_self, _,
      ⟨n, p, q, fun i hi => hp i (hi.trans n.lt_succ_self),
        fun i hi => hq i (hi.trans n.lt_succ_self), h0, rfl, rfl⟩, ?_⟩
    rw [Finset.sum_range_succ, hn]

/-- Closed paths of a cyclically monotone correspondence have nonnegative value. -/
theorem CyclicallyMonotone.closed_path (h : CyclicallyMonotone X ρ) {x₀ : κ → ℝ} {r : ℝ}
    (hr : r ∈ pathValues X ρ x₀ x₀) : 0 ≤ r := by
  obtain ⟨n, p, q, hp, hq, h0, hn, rfl⟩ := hr
  exact h n p q hp hq (hn.trans h0.symm)

/-- The lower bound of p. 10: a path from `x₀` to `x` costs at least `z · (x - x₀)`, `z ∈ ρ x`. -/
theorem CyclicallyMonotone.path_lower (h : CyclicallyMonotone X ρ) {x₀ x z : κ → ℝ} {r : ℝ}
    (hr : r ∈ pathValues X ρ x₀ x) (hx : x ∈ X) (hz : z ∈ ρ x) : z ⬝ᵥ (x - x₀) ≤ r := by
  have := h.closed_path (pathValues_snoc (y := x₀) hr hx hz)
  have hs : z ⬝ᵥ (x₀ - x) = -(z ⬝ᵥ (x - x₀)) := by rw [← dotProduct_neg, neg_sub]
  linarith

/-- The potential of p. 10: if the values of the paths from `x₀` to each point are bounded below,
the infimum over paths satisfies (III) of Theorem 1.9. -/
theorem exists_potential_of_bddBelow {x₀ z₀ : κ → ℝ} (hx₀ : x₀ ∈ X) (hz₀ : z₀ ∈ ρ x₀)
    (hB : ∀ y ∈ X, BddBelow (pathValues X ρ x₀ y)) :
    ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y) := by
  refine ⟨fun y => sInf (pathValues X ρ x₀ y), fun y hy => ⟨?_, fun b hb => ?_⟩⟩
  · rintro _ ⟨x, hx, z, hz, rfl⟩
    have hne : (pathValues X ρ x₀ x).Nonempty :=
      ⟨_, pathValues_snoc (zero_mem_pathValues x₀) hx₀ hz₀⟩
    have : sInf (pathValues X ρ x₀ y) - z ⬝ᵥ (y - x) ≤ sInf (pathValues X ρ x₀ x) :=
      le_csInf hne fun r hr => by
        have := csInf_le (hB y hy) (pathValues_snoc (y := y) hr hx hz)
        linarith
    linarith
  · refine le_csInf ⟨_, pathValues_snoc (zero_mem_pathValues x₀) hx₀ hz₀⟩ fun r hr => ?_
    rcases pathValues_cases hr with ⟨rfl, rfl⟩ | ⟨x, hx, z, hz, s, hs, rfl⟩
    · have h1 := hb ⟨y, hx₀, z₀, hz₀, rfl⟩
      have h2 := csInf_le (hB y hy) (zero_mem_pathValues y)
      simp only [sub_self, dotProduct_zero, add_zero] at h1
      exact h1.trans h2
    · have h1 := hb ⟨x, hx, z, hz, rfl⟩
      have h2 := csInf_le (hB x hx) hs
      simp only at h1
      linarith

/-- (III) implies (II) in Theorem 1.9, without hypotheses. -/
theorem supergradient_of_isGLB {u : (κ → ℝ) → ℝ}
    (h : ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)) :
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x) := fun x hx y hy z hz => by
  have := (h y hy).1 ⟨x, hx, z, hz, rfl⟩
  linarith

/-- (II) implies (I) in Theorem 1.9, without hypotheses. -/
theorem cyclicallyMonotone_of_supergradient {u : (κ → ℝ) → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x)) : CyclicallyMonotone X ρ := by
  intro n x z hx hz hn
  have hx' : ∀ i < n, x (i + 1) ∈ X := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h1 | h1
    · exact hx _ h1
    · have h2 : i + 1 = n := h1
      rw [h2, hn]
      exact hx 0 (by lia)
  calc (0 : ℝ) = ∑ i ∈ Finset.range n, (u (x (i + 1)) - u (x i)) := by
        rw [Finset.sum_range_sub (fun i => u (x i)), hn, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have hi := Finset.mem_range.1 hi
        exact h _ (hx i hi) _ (hx' i hi) _ (hz i hi)

/-- (I) implies (III) in Theorem 1.9. The second alternative is weaker than the second hypothesis of
the book: only the set of all values of `ρ` has to be finite. -/
theorem CyclicallyMonotone.exists_potential (h : CyclicallyMonotone X ρ) (hX : X.Nonempty)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y) := by
  rcases hyp with hne | ⟨hne, hfin⟩
  · obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨z₀, hz₀⟩ := hne x₀ hx₀
    refine exists_potential_of_bddBelow hx₀ hz₀ fun y hy => ?_
    obtain ⟨z, hz⟩ := hne y hy
    exact ⟨_, fun r hr => h.path_lower hr hy hz⟩
  · obtain ⟨z₀, hz₀⟩ := hne
    simp only [Set.mem_iUnion, exists_prop] at hz₀
    obtain ⟨x₀, hx₀, hz₀⟩ := hz₀
    refine exists_potential_of_bddBelow hx₀ hz₀ fun y _ => ?_
    obtain ⟨b, hb⟩ := (hfin.image fun z => z ⬝ᵥ (y - x₀)).bddBelow
    refine ⟨min b 0, fun r hr => ?_⟩
    rcases pathValues_cases hr with ⟨-, rfl⟩ | ⟨x, hx, z, hz, s, hs, rfl⟩
    · exact min_le_right _ _
    · have h1 := h.path_lower hs hx hz
      have h2 : b ≤ z ⬝ᵥ (y - x₀) := hb ⟨z, by
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨x, hx, hz⟩, rfl⟩
      have h3 : z ⬝ᵥ (y - x₀) = z ⬝ᵥ (x - x₀) + z ⬝ᵥ (y - x) := by
        rw [← dotProduct_add]
        congr 1
        abel
      exact (min_le_left _ _).trans (by linarith)

/-- Theorem 1.9 under the first hypothesis of the book or when `ρ` has finitely many values in
total, at least one. -/
theorem theorem_1_9_finite_values (hX : X.Nonempty)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    [CyclicallyMonotone X ρ,
      ∃ u : (κ → ℝ) → ℝ, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x),
      ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)].TFAE := by
  tfae_have 1 → 3 := fun h => h.exists_potential hX hyp
  tfae_have 3 → 2 := fun ⟨u, hu⟩ => ⟨u, supergradient_of_isGLB hu⟩
  tfae_have 2 → 1 := fun ⟨_, hu⟩ => cyclicallyMonotone_of_supergradient hu
  tfae_finish

/-- **Theorem 1.9** (Chambers-Echenique, pp. 9-10). Suppose that `ρ x ≠ ∅` for all `x ∈ X`, or that
`ρ x ≠ ∅` for finitely many `x ∈ X` only and `⋃ ρ x` is finite and nonempty. Then the following are
equivalent: (I) `ρ` is cyclically monotone; (II) some `u` has `u y - u x ≤ z · (y - x)` for all
`x, y ∈ X` and `z ∈ ρ x`; (III) some `u` has `u y = inf {u x + z · (y - x) : x ∈ X, z ∈ ρ x}` for
all `y ∈ X`. -/
theorem theorem_1_9 (hX : X.Nonempty)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨
      {x ∈ X | (ρ x).Nonempty}.Finite ∧ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    [CyclicallyMonotone X ρ,
      ∃ u : (κ → ℝ) → ℝ, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x),
      ∃ u : (κ → ℝ) → ℝ, ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)].TFAE :=
  theorem_1_9_finite_values hX (hyp.imp id And.right)

/-- A function of the form (III) is concave on a convex set, being a lower envelope of affine
functions, p. 11. -/
theorem concaveOn_of_isGLB (hX : Convex ℝ X) {u : (κ → ℝ) → ℝ}
    (h : ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)) : ConcaveOn ℝ X u := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => (h _ (hX hx hy ha hb hab)).2 ?_⟩
  rintro _ ⟨p, hp, z, hz, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left ((h x hx).1 ⟨p, hp, z, hz, rfl⟩) ha
  have h2 := mul_le_mul_of_nonneg_left ((h y hy).1 ⟨p, hp, z, hz, rfl⟩) hb
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  have e : u p - z ⬝ᵥ p = a * (u p - z ⬝ᵥ p) + b * (u p - z ⬝ᵥ p) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Corollary 1.10** (Chambers-Echenique, p. 11): on a convex set, under either hypothesis of
Theorem 1.9, the function in (II) and in (III) can be taken concave. -/
theorem corollary_1_10 (hX : X.Nonempty) (hconv : Convex ℝ X)
    (hyp : (∀ x ∈ X, (ρ x).Nonempty) ∨
      {x ∈ X | (ρ x).Nonempty}.Finite ∧ (⋃ x ∈ X, ρ x).Nonempty ∧ (⋃ x ∈ X, ρ x).Finite) :
    [CyclicallyMonotone X ρ,
      ∃ u : (κ → ℝ) → ℝ, ConcaveOn ℝ X u ∧
        ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x),
      ∃ u : (κ → ℝ) → ℝ, ConcaveOn ℝ X u ∧
        ∀ y ∈ X, IsGLB (affineValues X ρ u y) (u y)].TFAE := by
  tfae_have 1 → 3 := fun h => by
    obtain ⟨u, hu⟩ := h.exists_potential hX (hyp.imp id And.right)
    exact ⟨u, concaveOn_of_isGLB hconv hu, hu⟩
  tfae_have 3 → 2 := fun ⟨u, hc, hu⟩ => ⟨u, hc, supergradient_of_isGLB hu⟩
  tfae_have 2 → 1 := fun ⟨_, _, hu⟩ => cyclicallyMonotone_of_supergradient hu
  tfae_finish

/-! ### Monotone correspondences and permutations -/

/-- Cyclic monotonicity only concerns the points where `ρ` is nonempty. -/
theorem cyclicallyMonotone_domain_iff :
    CyclicallyMonotone {x ∈ X | (ρ x).Nonempty} ρ ↔ CyclicallyMonotone X ρ :=
  ⟨fun h n x z hx hz => h n x z (fun i hi => ⟨hx i hi, _, hz i hi⟩) hz,
    fun h n x z hx hz => h n x z (fun i hi => (hx i hi).1) hz⟩

/-- A cyclically monotone correspondence is monotone: take cycles of length two, p. 9. -/
theorem claim_1_4_cyclicallyMonotone_monotone (h : CyclicallyMonotone X ρ) :
    MonotoneCorrespondence X ρ := by
  intro x hx y hy zx hzx zy hzy
  have := h 2 (fun i => if i = 1 then y else x) (fun i => if i = 1 then zy else zx)
    (fun i _ => by split_ifs <;> assumption)
    (fun i _ => by split_ifs <;> assumption) (by simp)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_ne_one,
    ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_one] at this
  exact this

/-- For real functions of one real variable the condition `0 ≤ (y - x)(ρ x - ρ y)`, which equals
`ρ x (y - x) + ρ y (x - y)`, says that `ρ` is monotone decreasing, p. 9. -/
theorem claim_1_4_monotone_decreasing (S : Set ℝ) (f : ℝ → ℝ) :
    (AntitoneOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, 0 ≤ (y - x) * (f x - f y)) ∧
      ∀ x y, (y - x) * (f x - f y) = f x * (y - x) + f y * (x - y) := by
  refine ⟨⟨fun h x hx y hy => ?_, fun h x hx y hy hxy => ?_⟩, fun x y => by ring⟩
  · rcases le_total x y with hxy | hxy
    · exact mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (h hx hy hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy) (sub_nonpos.2 (h hy hx hxy))
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (h x hx y hy) (sub_pos.2 hlt))

/-- Cyclic monotonicity through permutations: matching each `z i ∈ ρ (x i)` with its own point is
cheapest among all permutations of finitely many points. -/
theorem cyclicallyMonotone_iff_perm : CyclicallyMonotone X ρ ↔
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x z : Fin n → κ → ℝ), (∀ i, x i ∈ X) →
      (∀ i, z i ∈ ρ (x i)) → 0 ≤ ∑ i, z i ⬝ᵥ (x (σ i) - x i) := by
  constructor
  · intro h n σ x z hx hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨u, hu⟩ := (cyclicallyMonotone_domain_iff.2 h).exists_potential
      ⟨x ⟨0, hn⟩, hx _, _, hz _⟩ (Or.inl fun x hx => hx.2)
    have hu := supergradient_of_isGLB hu
    calc (0 : ℝ) = ∑ i, (u (x (σ i)) - u (x i)) := by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ fun i => u (x i), sub_self]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hu _ ⟨hx i, _, hz i⟩ _ ⟨hx _, _, hz _⟩ _ (hz i)
  · intro h n x z hx hz hn
    rcases n with _ | n
    · simp
    have := h (n + 1) (finRotate (n + 1)) (fun i => x i) (fun i => z i) (fun i => hx i i.2)
      fun i => hz i i.2
    rw [Finset.sum_range]
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have key : x (finRotate (n + 1) i : Fin (n + 1)) = x (i + 1) := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · congr 1
        simp
      · simp [hn]
    rw [key]

/-- In one dimension monotone correspondences are cyclically monotone (Rockafellar; pp. 9 and 13).
The set `X` is an arbitrary subset of the line. -/
theorem claim_1_4_one_dimension [Unique κ] :
    CyclicallyMonotone X ρ ↔ MonotoneCorrespondence X ρ := by
  refine ⟨claim_1_4_cyclicallyMonotone_monotone, fun h => cyclicallyMonotone_iff_perm.2 ?_⟩
  intro n σ x z hx hz
  have hanti : Antivary (fun i => z i default) fun i => x i default := by
    intro i j hij
    have := h _ (hx i) _ (hx j) _ (hz i) _ (hz j)
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at this
    have h1 : 0 < x j default - x i default := sub_pos.2 hij
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right
      (show 0 ≤ (x j default - x i default) * (z i default - z j default) by linarith) h1)
  have := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  linarith

/-! ### Dropping the hypotheses of Theorem 1.9 -/

/-- Without either hypothesis cyclic monotonicity is still equivalent to (III) for an extended
real-valued `u` that is finite wherever `ρ` is nonempty, p. 11. -/
theorem claim_1_4_extended_real : CyclicallyMonotone X ρ ↔
    ∃ v : (κ → ℝ) → EReal, (∀ x ∈ X, (ρ x).Nonempty → v x ≠ ⊥ ∧ v x ≠ ⊤) ∧
      ∀ y ∈ X, v y = ⨅ (x ∈ X) (z ∈ ρ x), v x + ((z ⬝ᵥ (y - x) : ℝ) : EReal) := by
  constructor
  · intro h
    by_cases hD : {x ∈ X | (ρ x).Nonempty}.Nonempty
    · obtain ⟨u, hu⟩ := (cyclicallyMonotone_domain_iff.2 h).exists_potential hD
        (Or.inl fun x hx => hx.2)
      have hv : ∀ y ∈ X, (ρ y).Nonempty →
          (⨅ (x ∈ X) (z ∈ ρ x), ((u x + z ⬝ᵥ (y - x) : ℝ) : EReal)) = (u y : EReal) := by
        intro y hy hne
        refine le_antisymm ?_ ?_
        · by_contra hlt
          obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
          refine absurd ((hu y ⟨hy, hne⟩).2 ?_) (not_le.2 (EReal.coe_lt_coe_iff.1 hr1))
          rintro _ ⟨x, hx, z, hz, rfl⟩
          exact EReal.coe_le_coe_iff.1 (hr2.le.trans
            ((iInf₂_le x hx.1).trans (iInf₂_le z hz)))
        · refine le_iInf₂ fun x hx => le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 ?_
          exact (hu y ⟨hy, hne⟩).1 ⟨x, ⟨hx, z, hz⟩, z, hz, rfl⟩
      refine ⟨fun y => ⨅ (x ∈ X) (z ∈ ρ x), ((u x + z ⬝ᵥ (y - x) : ℝ) : EReal),
        fun x hx hne => ?_, fun y _ => ?_⟩
      · simp only [hv x hx hne]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      · refine iInf_congr fun x => iInf_congr fun hx => iInf_congr fun z => iInf_congr fun hz => ?_
        simp only [hv x hx ⟨z, hz⟩]
        exact EReal.coe_add _ _
    · have hD' : ∀ x ∈ X, ρ x = ∅ := fun x hx => Set.not_nonempty_iff_eq_empty.1
        fun hne => hD ⟨x, hx, hne⟩
      refine ⟨fun _ => ⊤, fun x hx hne => absurd (hD' x hx) hne.ne_empty, fun y _ => ?_⟩
      refine (iInf₂_eq_top.2 fun x hx => iInf₂_eq_top.2 fun z hz => ?_).symm
      simp [hD' x hx] at hz
  · rintro ⟨v, hfin, hv⟩
    refine cyclicallyMonotone_domain_iff.1
      (cyclicallyMonotone_of_supergradient (u := fun x => (v x).toReal) ?_)
    rintro x ⟨hx, hnx⟩ y ⟨hy, hny⟩ z hz
    have hle : v y ≤ v x + ((z ⬝ᵥ (y - x) : ℝ) : EReal) :=
      (hv y hy).trans_le ((iInf₂_le x hx).trans (iInf₂_le z hz))
    have ex := EReal.coe_toReal (hfin x hx hnx).2 (hfin x hx hnx).1
    have ey := EReal.coe_toReal (hfin y hy hny).2 (hfin y hy hny).1
    rw [← ex, ← ey, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith

/-- The hypotheses of Theorem 1.9 cannot be dropped with a real-valued `u`, p. 11: on `[0, 1]` the
derivative `-1/(1-x)²` of the concave function `-1/(1-x)`, with no value at `1`, is cyclically
monotone, but a potential would have to be `-∞` at `1`. -/
theorem claim_1_4_hypotheses_needed :
    ∃ (X : Set (Fin 1 → ℝ)) (ρ : (Fin 1 → ℝ) → Set (Fin 1 → ℝ)), Convex ℝ X ∧ X.Nonempty ∧
      CyclicallyMonotone X ρ ∧ (⋃ x ∈ X, ρ x).Nonempty ∧
      ¬ ∃ u : (Fin 1 → ℝ) → ℝ, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ρ x, u y - u x ≤ z ⬝ᵥ (y - x) := by
  let X : Set (Fin 1 → ℝ) := Set.Icc 0 1
  let ρ : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun x => {z | x 0 < 1 ∧ z = fun _ => -((1 - x 0)⁻¹) ^ 2}
  have h0 : (0 : Fin 1 → ℝ) ∈ X := ⟨le_rfl, zero_le_one⟩
  have hρ0 : (fun _ => -((1 - (0 : ℝ))⁻¹) ^ 2) ∈ ρ 0 := ⟨by simp, rfl⟩
  refine ⟨X, ρ, convex_Icc 0 1, ⟨0, h0⟩, ?_, ⟨_, Set.mem_biUnion h0 hρ0⟩, ?_⟩
  · refine cyclicallyMonotone_domain_iff.1
      (cyclicallyMonotone_of_supergradient (u := fun x => -(1 - x 0)⁻¹) ?_)
    rintro x ⟨-, _, hx, -⟩ y ⟨-, _, hy, -⟩ z ⟨-, rfl⟩
    have ha : 0 < 1 - x 0 := sub_pos.2 hx
    have hb : 0 < 1 - y 0 := sub_pos.2 hy
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply]
    have e : y 0 - x 0 = (1 - x 0) - (1 - y 0) := by ring
    rw [e]
    generalize 1 - x 0 = a at ha ⊢
    generalize 1 - y 0 = b at hb ⊢
    have key : -(a⁻¹) ^ 2 * (a - b) - (-b⁻¹ - -a⁻¹) = (a - b) ^ 2 / (a ^ 2 * b) := by
      field_simp
      ring
    have : 0 ≤ (a - b) ^ 2 / (a ^ 2 * b) := by positivity
    linarith
  · rintro ⟨u, hu⟩
    have h1 : (1 : Fin 1 → ℝ) ∈ X := ⟨zero_le_one, le_rfl⟩
    obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ, 1 ≤ t ∧ u 0 - u 1 < t :=
      ⟨max 1 (u 0 - u 1 + 1), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    have ht0 : 0 < t := by linarith
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have hinv0 : 0 < t⁻¹ := inv_pos.2 ht0
    have hx : (fun _ => 1 - t⁻¹ : Fin 1 → ℝ) ∈ X :=
      ⟨fun _ => sub_nonneg.2 hinv, fun _ => by simpa using hinv0.le⟩
    have hz : (fun _ => -((1 - (1 - t⁻¹))⁻¹) ^ 2 : Fin 1 → ℝ) ∈ ρ fun _ => 1 - t⁻¹ :=
      ⟨by simpa using ht0, rfl⟩
    have g1 := hu _ h0 _ hx _ hρ0
    have g2 := hu _ hx _ h1 _ hz
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply, Pi.zero_apply, Pi.one_apply, sub_zero, inv_one, sub_sub_cancel, inv_inv]
      at g1 g2
    have e : -t ^ 2 * t⁻¹ = -t := by field_simp
    rw [e] at g2
    linarith

/-- An instance of both hypotheses of Theorem 1.9: on the four corners of a square, the gradient
`-x` of `-‖x‖²/2` is a cyclically monotone correspondence with nonempty finite values. -/
theorem theorem_1_9_instance :
    ∃ (X : Set (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → Set (Fin 2 → ℝ)), X.Nonempty ∧
      (∀ x ∈ X, (ρ x).Nonempty) ∧ {x ∈ X | (ρ x).Nonempty}.Finite ∧ (⋃ x ∈ X, ρ x).Nonempty ∧
        (⋃ x ∈ X, ρ x).Finite ∧ CyclicallyMonotone X ρ := by
  have hfin : ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)).Finite := by simp
  refine ⟨{![0, 0], ![0, 1], ![1, 0], ![1, 1]}, fun x => {-x}, ⟨![0, 0], by simp⟩,
    fun x _ => ⟨-x, rfl⟩, hfin.subset fun x hx => hx.1, ⟨-![0, 0], ?_⟩,
    hfin.biUnion fun x _ => Set.finite_singleton _, ?_⟩
  · exact Set.mem_biUnion (x := ![0, 0]) (by simp) rfl
  · refine cyclicallyMonotone_of_supergradient (u := fun x => -(x 0 ^ 2 + x 1 ^ 2) / 2) ?_
    rintro x - y - _ rfl
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

end CE.Foundations
