/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.GeneratingFunctions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Separable functions and systems of inequalities

Topkis, *Supermodularity and Complementarity*, pp. 25-26: Lemma 2.2.7 on separable
sublattice-generating functions, and Example 2.2.7 on systems of inequality constraints whose
solutions form a sublattice of `ℝⁿ`.
-/

namespace Topkis.Lattices

/-! ### Lemma 2.2.7 -/

/-- A real-valued function on a finite product is **separable** (Topkis, p. 25) when it is a sum of
functions of the single components. -/
def IsSeparable {ι : Type*} [Fintype ι] {X : ι → Type*} (f : (∀ i, X i) → ℝ) : Prop :=
  ∃ g : ∀ i, X i → ℝ, ∀ x, f x = ∑ i, g i (x i)

/-- The value of a separable sum when the components `i` and `j` are set to `a` and `b`: a part for
each of the two components and a remainder that does not depend on `a` and `b`. -/
theorem separable_sum_update_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (g : ∀ i, X i → ℝ) (x : ∀ i, X i) {i j : ι} (hij : i ≠ j) :
    ∃ R : ℝ, ∀ a b, ∑ k, g k (Function.update (Function.update x i a) j b k) =
      g i a + g j b + R := by
  refine ⟨∑ k ∈ (Finset.univ \ {j}) \ {i}, g k (x k), fun a b => ?_⟩
  have h1 : ∀ k, g k (Function.update (Function.update x i a) j b k) =
      Function.update (Function.update (fun k => g k (x k)) i (g i a)) j (g j b) k := by
    intro k
    by_cases hj : k = j
    · subst hj
      simp only [Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      by_cases hi : k = i
      · subst hi
        simp only [Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_update_of_mem (by simp [hij] : i ∈ Finset.univ \ {j})]
  ring

/-- **The core of Lemma 2.2.7** (Topkis, p. 25): if a separable function on a nonempty product of
chains is sublattice-generating, then for distinct `i` and `j` it is impossible that both terms
strictly increase somewhere, and impossible that both strictly decrease somewhere. -/
theorem separable_pair_opposite {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    [Nonempty (∀ i, X i)] {g : ∀ i, X i → ℝ}
    (hf : IsSublatticeGenerating fun x : ∀ i, X i => ∑ i, g i (x i)) {i j : ι} (hij : i ≠ j) :
    (Antitone (g i) ∨ Antitone (g j)) ∧ (Monotone (g i) ∨ Monotone (g j)) := by
  classical
  obtain ⟨p⟩ := ‹Nonempty (∀ i, X i)›
  obtain ⟨R, hR⟩ := separable_sum_update_pair g p hij
  have hmin := isSublatticeGenerating_iff_min_le.1 hf
  have hlat : ∀ {a b : X i} {c d : X j}, a < b → c < d →
      Function.update (Function.update p i b) j c ⊔ Function.update (Function.update p i a) j d =
        Function.update (Function.update p i b) j d ∧
      Function.update (Function.update p i b) j c ⊓ Function.update (Function.update p i a) j d =
        Function.update (Function.update p i a) j c := by
    intro a b c d hab hcd
    constructor <;> funext k
    · rw [Pi.sup_apply]
      by_cases hj : k = j
      · subst hj
        simp only [Function.update_self, sup_eq_right.2 hcd.le]
      · simp only [Function.update_of_ne hj]
        by_cases hi : k = i
        · subst hi
          simp only [Function.update_self, sup_eq_left.2 hab.le]
        · simp only [Function.update_of_ne hi, sup_idem]
    · rw [Pi.inf_apply]
      by_cases hj : k = j
      · subst hj
        simp only [Function.update_self, inf_eq_left.2 hcd.le]
      · simp only [Function.update_of_ne hj]
        by_cases hi : k = i
        · subst hi
          simp only [Function.update_self, inf_eq_right.2 hab.le]
        · simp only [Function.update_of_ne hi, inf_idem]
  constructor
  · by_contra h
    simp only [Antitone, not_or, not_forall, not_le] at h
    obtain ⟨⟨a, b, hab, h1⟩, c, d, hcd, h2⟩ := h
    have hab' : a < b := hab.lt_of_ne fun h => by simp [h] at h1
    have hcd' : c < d := hcd.lt_of_ne fun h => by simp [h] at h2
    have h3 := (hmin (Function.update (Function.update p i b) j c)
      (Function.update (Function.update p i a) j d)).2
    rw [(hlat hab' hcd').2] at h3
    simp only [hR] at h3
    rcases min_le_iff.1 h3 with h3 | h3 <;> linarith
  · by_contra h
    simp only [Monotone, not_or, not_forall, not_le] at h
    obtain ⟨⟨a, b, hab, h1⟩, c, d, hcd, h2⟩ := h
    have hab' : a < b := hab.lt_of_ne fun h => by simp [h] at h1
    have hcd' : c < d := hcd.lt_of_ne fun h => by simp [h] at h2
    have h3 := (hmin (Function.update (Function.update p i b) j c)
      (Function.update (Function.update p i a) j d)).1
    rw [(hlat hab' hcd').1] at h3
    simp only [hR] at h3
    rcases min_le_iff.1 h3 with h3 | h3 <;> linarith

/-- **Lemma 2.2.7** (Topkis, p. 25): a real-valued separable sublattice-generating function on the
direct product of a finite nonempty collection of chains is univariate or bimonotone. -/
theorem lemma_2_2_7 {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} (hsep : IsSeparable f) (hf : IsSublatticeGenerating f) :
    IsUnivariate f ∨ IsBimonotoneFun f := by
  obtain ⟨g, hg⟩ := hsep
  obtain rfl : f = fun x => ∑ i, g i (x i) := funext hg
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases isEmpty_or_nonempty (∀ i, X i) with hX | hX
  · exact Or.inl ⟨i₀, fun x => (hX.false x).elim⟩
  have hopp := fun i j (hij : i ≠ j) => separable_pair_opposite hf hij
  have hconst : ∀ i, Monotone (g i) → Antitone (g i) → ∀ a b, g i a = g i b := fun i h1 h2 a b =>
    (le_total a b).elim (fun h => (h1 h).antisymm (h2 h)) fun h => (h2 h).antisymm (h1 h)
  have huni : ∀ i, (∀ k, k ≠ i → Monotone (g k) ∧ Antitone (g k)) →
      IsUnivariate fun x : ∀ i, X i => ∑ i, g i (x i) := fun i h =>
    ⟨i, fun x y hxy => Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = i
      · subst hk
        rw [hxy k rfl]
      · exact hconst k (h k hk).1 (h k hk).2 _ _⟩
  by_cases h1 : ∃ i, ¬Antitone (g i)
  · obtain ⟨i, hi⟩ := h1
    have hi' : ∀ k, k ≠ i → Antitone (g k) := fun k hk => (hopp k i hk).1.resolve_right hi
    by_cases h2 : ∃ j, ¬Monotone (g j)
    · obtain ⟨j, hj⟩ := h2
      have hj' : ∀ k, k ≠ j → Monotone (g k) := fun k hk => (hopp k j hk).2.resolve_right hj
      by_cases hij : i = j
      · subst hij
        exact Or.inl (huni i fun k hk => ⟨hj' k hk, hi' k hk⟩)
      · refine Or.inr ⟨i, j, hij, fun x y hxi hxj => Finset.sum_le_sum fun k _ => ?_⟩
        by_cases hki : k = i
        · subst hki
          exact hj' k hij hxi
        · by_cases hkj : k = j
          · subst hkj
            exact hi' k hki hxj
          · exact (hconst k (hj' k hkj) (hi' k hki) _ _).le
    · push Not at h2
      exact Or.inl (huni i fun k hk => ⟨h2 k, hi' k hk⟩)
  · push Not at h1
    by_cases h2 : ∃ j, ¬Monotone (g j)
    · obtain ⟨j, hj⟩ := h2
      exact Or.inl (huni j fun k hk => ⟨(hopp k j hk).2.resolve_right hj, h1 k⟩)
    · push Not at h2
      exact Or.inl (huni i₀ fun k _ => ⟨h2 k, h1 k⟩)

/-! ### Example 2.2.7 -/

/-- Real numbers satisfy the condition on the range in Theorem 2.2.2. -/
theorem real_exists_isGLB (s : Set ℝ) (hs : s.Nonempty) (hb : BddBelow s) : ∃ a, IsGLB s a :=
  ⟨_, isGLB_csInf hs hb⟩

/-- A real-valued **bimonotone** function of two variables (Topkis, p. 25): increasing in one and
decreasing in the other. -/
def IsBimonotoneTwo {X Y : Type*} [LE X] [LE Y] (F : X → Y → ℝ) : Prop :=
  (∀ a a' b b', a ≤ a' → b' ≤ b → F a b ≤ F a' b') ∨ ∀ a a' b b', a' ≤ a → b ≤ b' → F a b ≤ F a' b'

/-- **Example 2.2.7(a)** (Topkis, p. 25), for any chains: the solutions of a system of constraints
`0 ≤ gᵢ(xᵢ)` and `0 ≤ fᵢⱼ(xᵢ, xⱼ)`, `i ≠ j`, with each `fᵢⱼ` bimonotone, form a sublattice. -/
theorem example_2_2_7_a_chains {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    (g : ∀ i, X i → ℝ) {F : ∀ i j, X i → X j → ℝ} (hF : ∀ i j, i ≠ j → IsBimonotoneTwo (F i j)) :
    IsSublattice {x : ∀ i, X i | (∀ i, 0 ≤ g i (x i)) ∧ ∀ i j, i ≠ j → 0 ≤ F i j (x i) (x j)} := by
  have h1 : ∀ i, IsSublattice (levelSet (fun x : ∀ i, X i => g i (x i)) 0) := fun i =>
    theorem_2_2_2_c ⟨i, fun x y hxy => by rw [hxy i rfl]⟩ 0
  have h2 : ∀ i j, i ≠ j → IsSublattice (levelSet (fun x : ∀ i, X i => F i j (x i) (x j)) 0) := by
    intro i j hij
    refine theorem_2_2_2_d ?_ 0
    rcases hF i j hij with h | h
    · exact ⟨i, j, hij, fun x y h1 h2 => h _ _ _ _ h1 h2⟩
    · exact ⟨j, i, hij.symm, fun x y h1 h2 => h _ _ _ _ h2 h1⟩
  constructor
  · exact fun x hx y hy => ⟨fun i => (h1 i).supClosed (hx.1 i) (hy.1 i),
      fun i j hij => (h2 i j hij).supClosed (hx.2 i j hij) (hy.2 i j hij)⟩
  · exact fun x hx y hy => ⟨fun i => (h1 i).infClosed (hx.1 i) (hy.1 i),
      fun i j hij => (h2 i j hij).infClosed (hx.2 i j hij) (hy.2 i j hij)⟩

/-- **Example 2.2.7(a)** (Topkis, p. 25): the solutions in `ℝⁿ` of a system of constraints
`0 ≤ gᵢ(xᵢ)` and `0 ≤ fᵢⱼ(xᵢ, xⱼ)`, `i ≠ j`, with each `fᵢⱼ` bimonotone, form a sublattice. -/
theorem example_2_2_7_a {n : ℕ} (g : Fin n → ℝ → ℝ) {F : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hF : ∀ i j, i ≠ j → IsBimonotoneTwo (F i j)) :
    IsSublattice {x : Fin n → ℝ | (∀ i, 0 ≤ g i (x i)) ∧ ∀ i j, i ≠ j → 0 ≤ F i j (x i) (x j)} :=
  example_2_2_7_a_chains g hF

/-- **Example 2.2.7(a)**, converse (Topkis, pp. 25-26): for `n ≥ 1`, the real-valued
sublattice-generating functions on `ℝⁿ` that are bounded above are exactly the pointwise infima of
`n²` functions that are bounded above: a function `gᵢ(xᵢ)` for each `i`, and for each ordered pair
of distinct `i`, `j` a function `fᵢⱼ(xᵢ, xⱼ)` that is increasing in `xᵢ` and decreasing in `xⱼ`. -/
theorem example_2_2_7_a_converse {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ℝ) → ℝ) :
    (IsSublatticeGenerating f ∧ BddAbove (Set.range f)) ↔
      ∃ (g : Fin n → ℝ → ℝ) (F : Fin n → Fin n → ℝ → ℝ → ℝ),
        (∀ i, BddAbove (Set.range (g i))) ∧
        (∀ i j, i ≠ j → (∃ M, ∀ a b, F i j a b ≤ M) ∧
          ∀ a a' b b', a ≤ a' → b' ≤ b → F i j a b ≤ F i j a' b') ∧
        ∀ x, IsGLB ({r | ∃ i, r = g i (x i)} ∪ {r | ∃ i j, i ≠ j ∧ r = F i j (x i) (x j)})
          (f x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨G, u, hG, hu, hinf⟩ := theorem_2_2_2_b_explicit real_exists_isGLB hf hb
    refine ⟨fun i t => u i fun _ => t, fun i j a b => G i j (Function.update (fun _ => a) j b),
      fun i => ?_, fun i j hij => ⟨?_, fun a a' b b' h1 h2 => ?_⟩, fun x => ?_⟩
    · obtain ⟨M, hM⟩ := (hu i).2.2
      exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨_, rfl⟩⟩
    · obtain ⟨M, hM⟩ := (hG i j).2.2
      exact ⟨M, fun a b => hM ⟨_, rfl⟩⟩
    · refine (hG i j).1 _ _ ?_ ?_
      · simpa only [Function.update_of_ne hij] using h1
      · simpa only [Function.update_self] using h2
    · have h1 : ∀ i, u i (fun _ => x i) = u i x := fun i =>
        (hu i).1 fun k hk => by rw [Set.mem_singleton_iff.1 hk]
      have h2 : ∀ i j, i ≠ j → G i j (Function.update (fun _ => x i) j (x j)) = G i j x := by
        intro i j hij
        refine le_antisymm ((hG i j).1 _ _ ?_ ?_) ((hG i j).1 _ _ ?_ ?_)
        all_goals simp only [Function.update_of_ne hij, Function.update_self, le_refl]
      have h3 := hinf x
      rw [Set.union_comm] at h3
      convert h3 using 2
      · simp only [h1]
      · ext r
        exact exists₂_congr fun i j => and_congr_right fun hij =>
          iff_of_eq (congrArg _ (h2 i j hij))
  · rintro ⟨g, F, hg, hF, hinf⟩
    constructor
    · have h : IsPointwiseInf (A := Fin n ⊕ {p : Fin n × Fin n // p.1 ≠ p.2})
          (Sum.elim (fun i x => g i (x i)) fun p x => F p.1.1 p.1.2 (x p.1.1) (x p.1.2)) f := by
        intro x
        convert hinf x using 1
        ext r
        constructor
        · rintro ⟨i | ⟨⟨i, j⟩, hij⟩, rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨i, j, hij, rfl⟩
        · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
          · exact ⟨Sum.inl i, rfl⟩
          · exact ⟨Sum.inr ⟨(i, j), hij⟩, rfl⟩
      refine lemma_2_2_6_a h fun a => ?_
      rcases a with i | ⟨⟨i, j⟩, hij⟩
      · exact theorem_2_2_2_c ⟨i, fun x y hxy => by simp only [Sum.elim_inl, hxy i rfl]⟩
      · exact theorem_2_2_2_d ⟨i, j, hij, fun x y h1 h2 => (hF i j hij).2 _ _ _ _ h1 h2⟩
    · obtain ⟨M, hM⟩ := hg ⟨0, hn⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ((hinf x).1 (Or.inl ⟨⟨0, hn⟩, rfl⟩)).trans (hM ⟨_, rfl⟩)

/-- **Example 2.2.7(a)**, the system of `n²` inequalities (Topkis, pp. 25-26): each level set of a
sublattice-generating function on `ℝⁿ` that is bounded above is the solution set of a system of `n`
constraints on one component and `n(n-1)` constraints on two components, each of the latter
increasing in one component and decreasing in the other. The functions do not depend on the
level. -/
theorem example_2_2_7_a_system {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : IsSublatticeGenerating f) (hb : BddAbove (Set.range f)) :
    ∃ (g : Fin n → ℝ → ℝ) (F : Fin n → Fin n → ℝ → ℝ → ℝ),
      (∀ i, BddAbove (Set.range (g i))) ∧
      (∀ i j, i ≠ j → (∃ M, ∀ a b, F i j a b ≤ M) ∧
        ∀ a a' b b', a ≤ a' → b' ≤ b → F i j a b ≤ F i j a' b') ∧
      ∀ y, levelSet f y =
        {x | (∀ i, y ≤ g i (x i)) ∧ ∀ i j, i ≠ j → y ≤ F i j (x i) (x j)} := by
  obtain ⟨g, F, hg, hF, hinf⟩ := (example_2_2_7_a_converse hn f).1 ⟨hf, hb⟩
  refine ⟨g, F, hg, hF, fun y => Set.ext fun x => ⟨fun hx => ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩⟩
  · exact le_trans hx ((hinf x).1 (Or.inl ⟨i, rfl⟩))
  · exact le_trans hx ((hinf x).1 (Or.inr ⟨i, j, hij, rfl⟩))
  · rintro ⟨h1, h2⟩
    refine (hinf x).2 ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact h1 i
    · exact h2 i j hij

/-- A system of constraints `bⱼ ≤ fⱼ(x)` has a sublattice of solutions for every right-hand side
exactly when each `fⱼ` is sublattice-generating. -/
theorem system_isSublattice_iff {X J : Type*} [Lattice X] (f : J → X → ℝ) :
    (∀ b : J → ℝ, IsSublattice {x | ∀ j, b j ≤ f j x}) ↔ ∀ j, IsSublatticeGenerating (f j) := by
  constructor
  · intro h j
    refine isSublatticeGenerating_iff_min_le.2 fun x y => ?_
    have h1 := h fun j => min (f j x) (f j y)
    have hx : x ∈ {z | ∀ j, min (f j x) (f j y) ≤ f j z} := fun j => min_le_left _ _
    have hy : y ∈ {z | ∀ j, min (f j x) (f j y) ≤ f j z} := fun j => min_le_right _ _
    exact ⟨h1.supClosed hx hy j, h1.infClosed hx hy j⟩
  · exact fun h b => ⟨fun x hx y hy j => (h j (b j)).supClosed (hx j) (hy j),
      fun x hx y hy j => (h j (b j)).infClosed (hx j) (hy j)⟩

/-- **Example 2.2.7(b)**, one inequality (Topkis, p. 26): the linear function `x ↦ a · x` on `ℝⁿ`
is sublattice-generating exactly when `a`, if it has more than one nonzero component, has exactly
two, of opposite signs. -/
theorem linear_isSublatticeGenerating_iff {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    IsSublatticeGenerating (fun x : ι → ℝ => ∑ i, a i * x i) ↔
      (1 < {i | a i ≠ 0}.ncard → {i | a i ≠ 0}.ncard = 2 ∧ ∃ i j, 0 < a i ∧ a j < 0) := by
  classical
  constructor
  · intro h hcard
    have hopp : ∀ i j, i ≠ j → (a i ≤ 0 ∨ a j ≤ 0) ∧ (0 ≤ a i ∨ 0 ≤ a j) := by
      intro i j hij
      have h1 := separable_pair_opposite (X := fun _ : ι => ℝ) (g := fun i t => a i * t) h hij
      refine ⟨h1.1.imp (fun h => ?_) fun h => ?_, h1.2.imp (fun h => ?_) fun h => ?_⟩ <;>
        simpa using h zero_le_one
    obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 hcard
    have key : ∀ i j, i ≠ j → 0 < a i → a j < 0 → {i | a i ≠ 0} = {i, j} := by
      intro i j hij hi hj
      ext k
      constructor
      · intro hk
        by_contra hk'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk'
        rcases lt_or_gt_of_ne hk with h1 | h1
        · exact ((hopp k j hk'.2).2).elim (fun h => h.not_gt h1) fun h => h.not_gt hj
        · exact ((hopp k i hk'.1).1).elim (fun h => h.not_gt h1) fun h => h.not_gt hi
      · rintro (rfl | rfl)
        · exact hi.ne'
        · exact hj.ne
    rcases lt_or_gt_of_ne hi with h1 | h1
    · have h2 : 0 < a j := lt_of_le_of_ne ((hopp i j hij).2.resolve_left h1.not_ge) (Ne.symm hj)
      exact ⟨by rw [key j i hij.symm h2 h1, Set.ncard_pair hij.symm], j, i, h2, h1⟩
    · have h2 : a j < 0 := lt_of_le_of_ne ((hopp i j hij).1.resolve_left h1.not_ge) hj
      exact ⟨by rw [key i j hij h1 h2, Set.ncard_pair hij], i, j, h1, h2⟩
  · intro h
    by_cases hcard : 1 < {i | a i ≠ 0}.ncard
    · obtain ⟨h2, i, j, hi, hj⟩ := h hcard
      have hij : i ≠ j := by rintro rfl; exact lt_asymm hi hj
      have hset : ({i, j} : Set ι) = {i | a i ≠ 0} := by
        refine Set.eq_of_subset_of_ncard_le ?_ (by rw [h2, Set.ncard_pair hij]) (Set.toFinite _)
        rintro _ (rfl | rfl)
        · exact hi.ne'
        · exact hj.ne
      refine theorem_2_2_2_d ⟨i, j, hij, fun x y h1 h2 => Finset.sum_le_sum fun k _ => ?_⟩
      by_cases hk : a k = 0
      · rw [hk, zero_mul, zero_mul]
      · rcases (hset ▸ hk : k ∈ ({i, j} : Set ι)) with rfl | rfl
        · exact mul_le_mul_of_nonneg_left h1 hi.le
        · exact mul_le_mul_of_nonpos_left h2 hj.le
    · have hsub := (Set.ncard_le_one (Set.toFinite _)).1 (not_lt.1 hcard)
      by_cases hz : ∃ i, a i ≠ 0
      · obtain ⟨i, hi⟩ := hz
        refine theorem_2_2_2_c ⟨i, fun x y hxy => Finset.sum_congr rfl fun k _ => ?_⟩
        by_cases hk : a k = 0
        · rw [hk, zero_mul, zero_mul]
        · rw [hsub k hk i hi, hxy i rfl]
      · push Not at hz
        refine isSublatticeGenerating_iff_min_le.2 fun x y => ?_
        simp [hz]

/-- **Example 2.2.7(b)** (Topkis, p. 26): the solution set of the system `bⱼ ≤ aʲ · x`,
`j = 1, …, m`, is a sublattice of `ℝⁿ` for every `b` exactly when each `aʲ` with more than one
nonzero component has exactly two nonzero components, and these are of opposite signs. -/
theorem example_2_2_7_b {m n : ℕ} (a : Fin m → Fin n → ℝ) :
    (∀ b : Fin m → ℝ, IsSublattice {x : Fin n → ℝ | ∀ j, b j ≤ ∑ i, a j i * x i}) ↔
      ∀ j, 1 < {i | a j i ≠ 0}.ncard →
        {i | a j i ≠ 0}.ncard = 2 ∧ ∃ i i', 0 < a j i ∧ a j i' < 0 := by
  rw [system_isSublattice_iff fun j (x : Fin n → ℝ) => ∑ i, a j i * x i]
  exact forall_congr' fun j => linear_isSublatticeGenerating_iff (a j)

/-- **Example 2.2.7(c)** (Topkis, p. 26): selections of activities. If activity `i` requires each
activity in `A i`, then the set of indicator vectors of the feasible selections is a sublattice of
`ℝⁿ`; its constraint `0 ≤ x_{i'} - x_i` says that `x_i = 1` only if `x_{i'} = 1`. -/
theorem example_2_2_7_c {n : ℕ} (A : Fin n → Set (Fin n)) :
    IsSublattice {x : Fin n → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ i, ∀ i' ∈ A i, 0 ≤ x i' - x i} ∧
    ∀ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) →
      ((∀ i, ∀ i' ∈ A i, 0 ≤ x i' - x i) ↔ ∀ i, ∀ i' ∈ A i, x i = 1 → x i' = 1) := by
  refine ⟨⟨fun x hx y hy => ⟨fun i => ?_, fun i i' hi => ?_⟩,
    fun x hx y hy => ⟨fun i => ?_, fun i i' hi => ?_⟩⟩, fun x hx => ?_⟩
  · rcases max_choice (x i) (y i) with h | h
    · exact (h.symm ▸ hx.1 i : max (x i) (y i) = 0 ∨ max (x i) (y i) = 1)
    · exact (h.symm ▸ hy.1 i : max (x i) (y i) = 0 ∨ max (x i) (y i) = 1)
  · exact sub_nonneg.2 (sup_le_sup (sub_nonneg.1 (hx.2 i i' hi)) (sub_nonneg.1 (hy.2 i i' hi)))
  · rcases min_choice (x i) (y i) with h | h
    · exact (h.symm ▸ hx.1 i : min (x i) (y i) = 0 ∨ min (x i) (y i) = 1)
    · exact (h.symm ▸ hy.1 i : min (x i) (y i) = 0 ∨ min (x i) (y i) = 1)
  · exact sub_nonneg.2 (inf_le_inf (sub_nonneg.1 (hx.2 i i' hi)) (sub_nonneg.1 (hy.2 i i' hi)))
  · refine forall₃_congr fun i i' _ => ?_
    rcases hx i with h | h <;> rcases hx i' with h' | h' <;> rw [h, h'] <;> norm_num

/-- **Example 2.2.7(d)** (Topkis, p. 26): the edges `(i, j)`, `1 ≤ i < j ≤ n`, of an acyclic network
form a sublattice of `ℝ²`. -/
theorem example_2_2_7_d (n : ℕ) :
    IsSublattice {p : ℝ × ℝ | ∃ i j : ℤ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))} := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨i, j, h1, h2, h3, rfl⟩ _ ⟨k, l, h4, h5, h6, rfl⟩
  refine ⟨⟨max i k, max j l, by omega, by omega, by omega, ?_⟩,
    ⟨min i k, min j l, by omega, by omega, by omega, ?_⟩⟩
  · rw [Prod.mk_sup_mk, Int.cast_max, Int.cast_max]
  · rw [Prod.mk_inf_mk, Int.cast_min, Int.cast_min]

end Topkis.Lattices
