/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Quasisupermodular functions and the single crossing property

Topkis, *Supermodularity and Complementarity*, Section 2.6.3 (pp. 58-64): Lemma 2.6.5,
Examples 2.6.6-2.6.10, Theorems 2.6.5 and 2.6.6 (linear perturbations), and the text claims.

* `f x t` has the single crossing property "in `(t, x)`" when `fun t x => f x t` has it on
  `Prod.swap ⁻¹' S`.
* The functions `f` are defined on the whole type and the properties are asserted on a set `S`.
* Finite examples use `Fin n` for the chains, numbered from `0`.
* Theorem 2.6.6 holds for every subset `S` of `ℝⁿ × T` and every partially ordered `T`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Lemma 2.6.5 -/

/-- **Lemma 2.6.5(a)** (Topkis, p. 60): every function from a chain to a partially ordered set is
quasisupermodular. -/
theorem lemma_2_6_5_a {α β : Type*} [LinearOrder α] [Preorder β] (f : α → β) (S : Set α) :
    QuasisupermodularOn f S := by
  intro x _ y _
  rcases le_total x y with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    exact ⟨id, id⟩

/-- **Lemma 2.6.5(b)** (Topkis, p. 60): a supermodular function is quasisupermodular. -/
theorem lemma_2_6_5_b {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (h : SupermodularOn f S) :
    QuasisupermodularOn f S := fun x hx y hy => by
  have := h hx hy
  constructor <;> intro h' <;> linarith

/-- **Lemma 2.6.5(c)** (Topkis, p. 60): a quasisupermodular function on a sublattice of a product of
two lattices has the single crossing property in `(x₁, x₂)` and in `(x₂, x₁)`. The set may be any
subset. -/
theorem lemma_2_6_5_c {α τ β : Type*} [Lattice α] [Lattice τ] [Preorder β] {f : α → τ → β}
    {S : Set (α × τ)} (h : QuasisupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    SingleCrossingOn f S ∧ SingleCrossingOn (fun t x => f x t) (Prod.swap ⁻¹' S) := by
  constructor
  · intro x y s t hxy hst _ hb hc _
    have := h hb hc
    simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy.le, sup_eq_right.2 hst.le,
      inf_eq_right.2 hxy.le, inf_eq_left.2 hst.le] using this
  · intro s t x y hst hxy _ hb hc _
    have := h (x := (x, t)) hb (y := (y, s)) hc
    simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy.le, sup_eq_left.2 hst.le,
      inf_eq_left.2 hxy.le, inf_eq_right.2 hst.le] using this

/-- **Lemma 2.6.5(d)** (Topkis, p. 60): on a sublattice of a product of two chains, the single
crossing property in `(x₁, x₂)` and in `(x₂, x₁)` implies quasisupermodularity. -/
theorem lemma_2_6_5_d {α τ β : Type*} [LinearOrder α] [LinearOrder τ] [Preorder β]
    {f : α → τ → β} {S : Set (α × τ)} (hS : IsSublattice S) (h1 : SingleCrossingOn f S)
    (h2 : SingleCrossingOn (fun t x => f x t) (Prod.swap ⁻¹' S)) :
    QuasisupermodularOn (fun p : α × τ => f p.1 p.2) S := by
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
  have hj := hS.supClosed hx hy
  have hm := hS.infClosed hx hy
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at hj hm ⊢
  rcases le_total a c with hac | hac
  · rcases le_or_gt b d with hbd | hbd
    · rw [inf_eq_left.2 hac, inf_eq_left.2 hbd, sup_eq_right.2 hac, sup_eq_right.2 hbd]
      exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
    · rw [inf_eq_left.2 hac, inf_eq_right.2 hbd.le, sup_eq_right.2 hac, sup_eq_left.2 hbd.le]
        at *
      rcases hac.eq_or_lt with rfl | hac
      · exact ⟨id, id⟩
      · exact h2 hbd hac hm hx hy hj
  · rcases le_or_gt d b with hbd | hbd
    · rw [inf_eq_right.2 hac, inf_eq_right.2 hbd, sup_eq_left.2 hac, sup_eq_left.2 hbd]
      exact ⟨id, id⟩
    · rw [inf_eq_right.2 hac, inf_eq_left.2 hbd.le, sup_eq_left.2 hac, sup_eq_right.2 hbd.le]
        at *
      rcases hac.eq_or_lt with rfl | hac
      · exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
      · exact h1 hac hbd hm hx hy hj

/-- Increasing differences imply the single crossing property. -/
theorem IncreasingDiffOn.singleCrossingOn {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (h : IncreasingDiffOn f S) : SingleCrossingOn f S :=
  fun _ _ _ _ hxy hst a b c d => by
    have := h hxy.le hst.le a b c d
    constructor <;> intro h' <;> linarith

/-- Strictly increasing differences imply the strict single crossing property. -/
theorem StrictIncreasingDiffOn.strictSingleCrossingOn {α τ : Type*} [Preorder α] [Preorder τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (h : StrictIncreasingDiffOn f S) :
    StrictSingleCrossingOn f S := fun _ _ _ _ hxy hst a b c d h' => by
  have := h hxy hst a b c d
  linarith

/-- The strict single crossing property implies the single crossing property. -/
theorem StrictSingleCrossingOn.singleCrossingOn {α τ β : Type*} [Preorder α] [Preorder τ]
    [Preorder β] {f : α → τ → β} {S : Set (α × τ)} (h : StrictSingleCrossingOn f S) :
    SingleCrossingOn f S := fun _ _ _ _ hxy hst a b c d =>
  ⟨fun h' => (h hxy hst a b c d h').le, fun h' => h hxy hst a b c d h'.le⟩

/-- **Lemma 2.6.5(e)** (Topkis, p. 60): a function with increasing differences on a subset of a
product of two partially ordered sets has the single crossing property in `(x₁, x₂)` and in
`(x₂, x₁)`. -/
theorem lemma_2_6_5_e {α τ : Type*} [Preorder α] [Preorder τ] {f : α → τ → ℝ} {S : Set (α × τ)}
    (h : IncreasingDiffOn f S) :
    SingleCrossingOn f S ∧ SingleCrossingOn (fun t x => f x t) (Prod.swap ⁻¹' S) :=
  ⟨h.singleCrossingOn, (claim_2_6_increasingDiff_symm.1 h).singleCrossingOn⟩

/-- **Lemma 2.6.5(f)** (Topkis, p. 60): a strictly increasing function of a quasisupermodular
function with values in a chain is quasisupermodular. It is enough that `g` is strictly increasing
on the values of `f`. -/
theorem lemma_2_6_5_f {α β γ : Type*} [Lattice α] [LinearOrder β] [Preorder γ] {f : α → β}
    {g : β → γ} {S : Set α} (hS : IsSublattice S) (hf : QuasisupermodularOn f S)
    (hg : StrictMonoOn g (f '' S)) : QuasisupermodularOn (fun x => g (f x)) S := by
  intro x hx y hy
  have mx := Set.mem_image_of_mem f hx
  have my := Set.mem_image_of_mem f hy
  have mj := Set.mem_image_of_mem f (hS.supClosed hx hy)
  have mm := Set.mem_image_of_mem f (hS.infClosed hx hy)
  exact ⟨fun h => (hg.le_iff_le my mj).2 ((hf hx hy).1 ((hg.le_iff_le mm mx).1 h)),
    fun h => (hg.lt_iff_lt my mj).2 ((hf hx hy).2 ((hg.lt_iff_lt mm mx).1 h))⟩

/-- **Lemma 2.6.5(g)** (Topkis, p. 60): a strictly increasing function of a function with the single
crossing property and values in a chain has the single crossing property. -/
theorem lemma_2_6_5_g {α τ β γ : Type*} [Preorder α] [Preorder τ] [LinearOrder β] [Preorder γ]
    {f : α → τ → β} {g : β → γ} {S : Set (α × τ)} (hf : SingleCrossingOn f S)
    (hg : StrictMonoOn g ((fun p : α × τ => f p.1 p.2) '' S)) :
    SingleCrossingOn (fun x t => g (f x t)) S := by
  intro x y s t hxy hst a b c d
  have ma := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) a
  have mb := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) b
  have mc := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) c
  have md := Set.mem_image_of_mem (fun p : α × τ => f p.1 p.2) d
  have h := hf hxy hst a b c d
  exact ⟨fun h' => (hg.le_iff_le mc md).2 (h.1 ((hg.le_iff_le ma mb).1 h')),
    fun h' => (hg.lt_iff_lt mc md).2 (h.2 ((hg.lt_iff_lt ma mb).1 h'))⟩

/-- In parts (f) and (g) of Lemma 2.6.5 the range has to be a chain (Topkis, p. 60, text): a
quasisupermodular function into `ℝ × ℝ` whose values are unordered can be mapped by a strictly
increasing function to a real function that is not quasisupermodular and does not have the single
crossing property. -/
theorem claim_2_6_chain_range_needed : ∃ (f : Fin 2 → Fin 2 → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
    QuasisupermodularOn (fun p : Fin 2 × Fin 2 => f p.1 p.2) Set.univ ∧ StrictMono g ∧
    ¬ SingleCrossingOn (fun x t => g (f x t)) Set.univ ∧
    ¬ QuasisupermodularOn (fun p : Fin 2 × Fin 2 => g (f p.1 p.2)) Set.univ := by
  set v : Fin 2 → Fin 2 → ℝ := fun x t => if x = t then (if x = 0 then 0 else -1) else 1 with hv
  have hns : ¬ SingleCrossingOn (fun x t => 2 * v x t + -v x t) Set.univ := by
    intro h
    have := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) trivial trivial trivial
      trivial).1 (by simp [hv])
    simp [hv] at this
    norm_num at this
  refine ⟨fun x t => (v x t, -v x t), fun p => 2 * p.1 + p.2, ?_, ?_, hns,
    fun h => hns (lemma_2_6_5_c h).1⟩
  · have e : ∀ a b : ℝ, (a, -a) ≤ (b, -b) → a = b := fun a b h =>
      le_antisymm h.1 (neg_le_neg_iff.1 h.2)
    rintro ⟨x, t⟩ _ ⟨x', t'⟩ _
    refine ⟨fun h => ?_, fun h => absurd (e _ _ h.le) fun h' => h.ne (by simp only [h'])⟩
    have := e _ _ h
    revert this
    fin_cases x <;> fin_cases t <;> fin_cases x' <;> fin_cases t' <;> simp [hv] <;> norm_num
  · intro p q hpq
    rcases Prod.lt_iff.1 hpq with h | h <;> simp only <;> linarith [h.1, h.2]

/-! ### Text claims on quasisupermodular functions -/

/-- A strictly increasing function on a lattice is quasisupermodular (Topkis, p. 61, text). -/
theorem claim_2_6_strictMono_quasisupermodular {α β : Type*} [Lattice α] [Preorder β]
    {f : α → β} {S : Set α} (hS : IsSublattice S) (hf : StrictMonoOn f S) :
    QuasisupermodularOn f S := by
  intro x hx y hy
  have hj := hS.supClosed hx hy
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · rcases (le_sup_right : y ≤ x ⊔ y).eq_or_lt with h | h
    · exact (congrArg f h).le
    · exact (hf hy hj h).le
  · rcases (le_sup_right : y ≤ x ⊔ y).eq_or_lt with h' | h'
    · rw [inf_eq_left.2 (sup_eq_right.1 h'.symm)] at h
      exact absurd h (lt_irrefl _)
    · exact hf hy hj h'

/-- A quasisupermodular function from a lattice to a chain is quasisupermodular on the dual lattice
(Topkis, p. 60, text). -/
theorem claim_2_6_quasisupermodular_dual {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β}
    {S : Set α} : QuasisupermodularOn (fun x : αᵒᵈ => f (OrderDual.ofDual x))
      (OrderDual.ofDual ⁻¹' S) ↔ QuasisupermodularOn f S := by
  constructor
  · intro h x hx y hy
    have := h (x := OrderDual.toDual y) hy (y := OrderDual.toDual x) hx
    constructor
    · intro h1
      by_contra h2
      have h3 : f (x ⊔ y) < f y := not_le.1 h2
      have h4 : f x < f (y ⊓ x) := this.2 (by
        change f (y ⊔ x) < f y
        rwa [sup_comm])
      rw [inf_comm] at h4
      exact h4.not_ge h1
    · intro h1
      by_contra h2
      have h3 : f (x ⊔ y) ≤ f y := not_lt.1 h2
      have h4 : f x ≤ f (y ⊓ x) := this.1 (by
        change f (y ⊔ x) ≤ f y
        rwa [sup_comm])
      rw [inf_comm] at h4
      exact h4.not_gt h1
  · intro h x hx y hy
    have := h (x := OrderDual.ofDual y) hy (y := OrderDual.ofDual x) hx
    constructor
    · intro h1
      by_contra h2
      have h3 : f (OrderDual.ofDual y ⊓ OrderDual.ofDual x) < f (OrderDual.ofDual y) := by
        rw [inf_comm]; exact not_le.1 h2
      have h4 := this.2 h3
      rw [sup_comm] at h4
      exact h4.not_ge h1
    · intro h1
      by_contra h2
      have h3 : f (OrderDual.ofDual y ⊓ OrderDual.ofDual x) ≤ f (OrderDual.ofDual y) := by
        rw [inf_comm]; exact not_lt.1 h2
      have h4 := this.1 h3
      rw [sup_comm] at h4
      exact h4.not_gt h1

/-- Every strictly increasing function of a supermodular function is quasisupermodular
(Topkis, p. 60, text). -/
theorem claim_2_6_strictMono_comp_supermodular {α γ : Type*} [Lattice α] [Preorder γ]
    {f : α → ℝ} {g : ℝ → γ} {S : Set α} (hS : IsSublattice S) (hf : SupermodularOn f S)
    (hg : StrictMonoOn g (f '' S)) : QuasisupermodularOn (fun x => g (f x)) S :=
  lemma_2_6_5_f hS (lemma_2_6_5_b hf) hg

/-- The point of a product with the components in `I` taken from `u` and the others from `w`. -/
def joinComponents {ι : Type*} {X : ι → Type*} (I : Set ι) [DecidablePred (· ∈ I)]
    (u : ∀ i : I, X i) (w : ∀ i : {i // i ∉ I}, X i) : ∀ i, X i :=
  fun i => if h : i ∈ I then u ⟨i, h⟩ else w ⟨i, h⟩

/-- Consequence of Lemma 2.6.5 stated on pp. 59-60 of the book: on a product of chains `X i`,
`f` is quasisupermodular if for each proper nonempty set `I` of indices `f (x_I, x_{N \ I})` has
the single crossing property in `(x_I, x_{N \ I})`. The converse holds too, and the number of
chains may be infinite. -/
theorem claim_2_6_singleCrossing_partition {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {β : Type*} [Preorder β] {f : (∀ i, X i) → β} : open Classical in
    QuasisupermodularOn f Set.univ ↔ ∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty →
      SingleCrossingOn (fun (u : ∀ i : I, X i) (w : ∀ i : {i // i ∉ I}, X i) =>
        f (joinComponents I u w)) Set.univ := by
  classical
  constructor
  · intro h I _ _ u u' w w' hu hw _ _ _ _
    have := h (Set.mem_univ (joinComponents I u' w)) (Set.mem_univ (joinComponents I u w'))
    have e1 : joinComponents I u' w ⊔ joinComponents I u w' = joinComponents I u' w' := by
      funext i
      by_cases hi : i ∈ I
      · simp [joinComponents, hi, Pi.le_def.1 hu.le ⟨i, hi⟩]
      · simp [joinComponents, hi, Pi.le_def.1 hw.le ⟨i, hi⟩]
    have e2 : joinComponents I u' w ⊓ joinComponents I u w' = joinComponents I u w := by
      funext i
      by_cases hi : i ∈ I
      · simp [joinComponents, hi, Pi.le_def.1 hu.le ⟨i, hi⟩]
      · simp [joinComponents, hi, Pi.le_def.1 hw.le ⟨i, hi⟩]
    rwa [e1, e2] at this
  · intro h x _ y _
    by_cases hxy : x ≤ y
    · rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy]
      exact ⟨fun _ => le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
    by_cases hyx : y ≤ x
    · rw [inf_eq_right.2 hyx, sup_eq_left.2 hyx]
      exact ⟨id, id⟩
    obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ y i := by simpa [Pi.le_def] using hxy
    obtain ⟨j, hj⟩ : ∃ j, ¬ y j ≤ x j := by simpa [Pi.le_def] using hyx
    set I : Set ι := {i | y i < x i} with hI
    have hiI : i ∈ I := not_le.1 hi
    have hjI : j ∉ I := fun h' => hj (le_of_lt h')
    have hlow : ∀ k, k ∉ I → x k ≤ y k := fun k hk => not_lt.1 hk
    have := h I ⟨i, hiI⟩ ⟨j, hjI⟩ (x := fun k => y k) (y := fun k => x k)
      (s := fun k => x k) (t := fun k => y k)
      (Pi.lt_def.2 ⟨fun k => le_of_lt k.2, ⟨i, hiI⟩, hiI⟩)
      (Pi.lt_def.2 ⟨fun k => hlow k k.2, ⟨j, hjI⟩, not_le.1 hj⟩) trivial trivial trivial trivial
    have e : ∀ (D : DecidablePred (· ∈ I)) (p q r : ∀ i, X i), (∀ k ∈ I, r k = p k) →
        (∀ k, k ∉ I → r k = q k) →
        @joinComponents ι X I D (fun k => p k) (fun k => q k) = r := by
      intro D p q r h1 h2
      funext k
      by_cases hk : k ∈ I
      · simp [joinComponents, hk, h1 k hk]
      · simp [joinComponents, hk, h2 k hk]
    beta_reduce at this
    rw [e _ y x (x ⊓ y) (fun k hk => inf_eq_right.2 (le_of_lt hk))
        (fun k hk => inf_eq_left.2 (hlow k hk)),
      e _ x x x (fun _ _ => rfl) (fun _ _ => rfl), e _ y y y (fun _ _ => rfl) (fun _ _ => rfl),
      e _ x y (x ⊔ y) (fun k hk => sup_eq_left.2 (le_of_lt hk))
        (fun k hk => sup_eq_right.2 (hlow k hk))] at this
    exact this

/-! ### Examples 2.6.6 and 2.6.7 -/

/-- The function of **Example 2.6.6** (Topkis, p. 61), from `{1, 2} × {1, 2, 3, 4}` to the chain
`a < b < c < d < e`; both are numbered from `0`. -/
def milgromShannonExample (p : Fin 2 × Fin 4) : Fin 5 :=
  (![![0, 1, 1, 0], ![2, 3, 4, 2]] : Fin 2 → Fin 4 → Fin 5) p.1 p.2

/-- **Example 2.6.6** (Topkis, p. 61), first claim: the function is quasisupermodular. -/
theorem example_2_6_6_quasisupermodular :
    QuasisupermodularOn milgromShannonExample Set.univ := by
  have h : ∀ x y : Fin 2 × Fin 4,
      (milgromShannonExample (x ⊓ y) ≤ milgromShannonExample x →
        milgromShannonExample y ≤ milgromShannonExample (x ⊔ y)) ∧
      (milgromShannonExample (x ⊓ y) < milgromShannonExample x →
        milgromShannonExample y < milgromShannonExample (x ⊔ y)) := by decide
  exact fun x _ y _ => h x y

/-- **Example 2.6.6** (Topkis, p. 61): no strictly increasing real function `g` on the chain makes
`g (f x)` supermodular. -/
theorem example_2_6_6 (g : Fin 5 → ℝ) (hg : StrictMono g) :
    ¬ SupermodularOn (fun x => g (milgromShannonExample x)) Set.univ := by
  intro h
  have h1 := h (Set.mem_univ ((1, 0) : Fin 2 × Fin 4)) (Set.mem_univ ((0, 1) : Fin 2 × Fin 4))
  have h2 := h (Set.mem_univ ((1, 2) : Fin 2 × Fin 4)) (Set.mem_univ ((0, 3) : Fin 2 × Fin 4))
  have h3 := hg (show (3 : Fin 5) < 4 by decide)
  have e1 : ((1, 0) : Fin 2 × Fin 4) ⊔ (0, 1) = (1, 1) := by decide
  have e2 : ((1, 0) : Fin 2 × Fin 4) ⊓ (0, 1) = (0, 0) := by decide
  have e3 : ((1, 2) : Fin 2 × Fin 4) ⊔ (0, 3) = (1, 3) := by decide
  have e4 : ((1, 2) : Fin 2 × Fin 4) ⊓ (0, 3) = (0, 2) := by decide
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have v : milgromShannonExample (0, 0) = 0 ∧ milgromShannonExample (0, 1) = 1 ∧
      milgromShannonExample (0, 2) = 1 ∧ milgromShannonExample (0, 3) = 0 ∧
      milgromShannonExample (1, 0) = 2 ∧ milgromShannonExample (1, 1) = 3 ∧
      milgromShannonExample (1, 2) = 4 ∧ milgromShannonExample (1, 3) = 2 := by decide
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  simp only [v1, v2, v3, v4, v5, v6, v7, v8] at h1 h2
  linarith

/-- **Example 2.6.6**, conclusion (Topkis, p. 61): the quasisupermodular function `f` is not a
strictly increasing transformation of a supermodular function. -/
theorem example_2_6_6_not_transformation : ¬ ∃ (u : Fin 2 × Fin 4 → ℝ) (h : ℝ → Fin 5),
    SupermodularOn u Set.univ ∧ StrictMonoOn h (Set.range u) ∧
      ∀ x, h (u x) = milgromShannonExample x := by
  rintro ⟨u, h, hu, hh, huh⟩
  -- on the values of `f` the inverse of `h` is strictly increasing
  have hsurj : ∀ c : Fin 5, ∃ x, milgromShannonExample x = c := by decide
  choose s hs using hsurj
  refine example_2_6_6 (fun c => u (s c)) (fun c d hcd => ?_) ?_
  · refine (hh.lt_iff_lt (Set.mem_range_self _) (Set.mem_range_self _)).1 ?_
    rwa [huh, huh, hs, hs]
  · have e : (fun x => u (s (milgromShannonExample x))) = u := by
      funext x
      refine hh.injOn (Set.mem_range_self _) (Set.mem_range_self _) ?_
      rw [huh, huh, hs]
    rw [e]
    exact hu

/-- The remark after Example 2.6.6 (Topkis, p. 61): since the range is a finite chain, the function
can be represented by a real-valued quasisupermodular function. -/
theorem example_2_6_6_real_valued : ∃ g : Fin 5 → ℝ, StrictMono g ∧
    QuasisupermodularOn (fun x => g (milgromShannonExample x)) Set.univ := by
  have hg : StrictMono fun c : Fin 5 => ((c : ℕ) : ℝ) := fun a b hab => Nat.cast_lt.2 hab
  exact ⟨fun c => ((c : ℕ) : ℝ), hg, lemma_2_6_5_f (g := fun c : Fin 5 => ((c : ℕ) : ℝ))
    isSublattice_univ example_2_6_6_quasisupermodular (hg.strictMonoOn _)⟩

/-- There is no strictly increasing real-valued function on the plane with the lexicographic order
(Topkis, pp. 61-62, from Debreu): a rational number between the values at `(z, 0)` and `(z, 1)`
would embed the real numbers in the rational ones. -/
theorem claim_2_6_lex_not_representable : ¬ ∃ g : ℝ ×ₗ ℝ → ℝ, StrictMono g := by
  rintro ⟨g, hg⟩
  have h1 : ∀ z : ℝ, ∃ q : ℚ, g (toLex (z, 0)) < q ∧ (q : ℝ) < g (toLex (z, 1)) := fun z =>
    exists_rat_btwn (hg (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, zero_lt_one⟩)))
  choose q hq using h1
  have hmono : StrictMono q := by
    intro z w hzw
    have h2 : g (toLex (z, 1)) < g (toLex (w, 0)) := hg (Prod.Lex.toLex_lt_toLex.2 (Or.inl hzw))
    exact Rat.cast_lt.1 ((hq z).2.trans (h2.trans (hq w).1))
  have : Countable ℝ := hmono.injective.countable
  exact not_countable (α := ℝ) this

/-- **Example 2.6.7** (Topkis, p. 61): the identity from `ℝ²` with the componentwise order to `ℝ²`
with the lexicographic order is strictly increasing, hence quasisupermodular, and its range is a
chain. It is not a strictly increasing transformation of any real-valued function. -/
theorem example_2_6_7 : StrictMono (toLex : ℝ × ℝ → ℝ ×ₗ ℝ) ∧
    QuasisupermodularOn (toLex : ℝ × ℝ → ℝ ×ₗ ℝ) Set.univ ∧
    ¬ ∃ (g : ℝ × ℝ → ℝ) (h : ℝ → ℝ ×ₗ ℝ), StrictMonoOn h (Set.range g) ∧
      ∀ x, h (g x) = toLex x := by
  have hs : StrictMono (toLex : ℝ × ℝ → ℝ ×ₗ ℝ) := Prod.Lex.toLex_strictMono
  refine ⟨hs, claim_2_6_strictMono_quasisupermodular isSublattice_univ (hs.strictMonoOn _), ?_⟩
  rintro ⟨g, h, hh, hgh⟩
  refine claim_2_6_lex_not_representable ⟨fun x => g (ofLex x), fun x y hxy => ?_⟩
  refine (hh.lt_iff_lt (Set.mem_range_self _) (Set.mem_range_self _)).1 ?_
  rwa [hgh, hgh, toLex_ofLex, toLex_ofLex]

/-! ### Examples 2.6.8, 2.6.9 and 2.6.10 -/

/-- The values of the function of **Example 2.6.8** (Topkis, p. 63) on `{0, 1}³`. -/
def shannonTable (x : Fin 3 → Fin 2) : ℕ :=
  (![![![3, 2], ![2, 4]], ![![2, 0], ![0, 1]]] : Fin 2 → Fin 2 → Fin 2 → ℕ) (x 0) (x 1) (x 2)

/-- **Example 2.6.8** (Topkis, p. 63): a real function on `{0, 1}³` that has the single crossing
property in each pair of components, and is quasisupermodular in each pair, but is not
quasisupermodular. -/
theorem example_2_6_8 : (∀ i j : Fin 3, i ≠ j → ∀ z : Fin 3 → Fin 2,
      SingleCrossingOn (fun a b =>
        (shannonTable (Function.update (Function.update z i a) j b) : ℝ)) Set.univ ∧
      QuasisupermodularOn (fun p : Fin 2 × Fin 2 =>
        (shannonTable (Function.update (Function.update z i p.1) j p.2) : ℝ)) Set.univ) ∧
    ¬ QuasisupermodularOn (fun x => (shannonTable x : ℝ)) Set.univ := by
  have h : ∀ i j : Fin 3, i ≠ j → ∀ z : Fin 3 → Fin 2,
      (shannonTable (Function.update (Function.update z i 0) j 0) ≤
          shannonTable (Function.update (Function.update z i 1) j 0) →
        shannonTable (Function.update (Function.update z i 0) j 1) ≤
          shannonTable (Function.update (Function.update z i 1) j 1)) ∧
      (shannonTable (Function.update (Function.update z i 0) j 0) <
          shannonTable (Function.update (Function.update z i 1) j 0) →
        shannonTable (Function.update (Function.update z i 0) j 1) <
          shannonTable (Function.update (Function.update z i 1) j 1)) := by decide +kernel
  have h01 : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  have hsc : ∀ i j : Fin 3, i ≠ j → ∀ z : Fin 3 → Fin 2, SingleCrossingOn (fun a b =>
      (shannonTable (Function.update (Function.update z i a) j b) : ℝ)) Set.univ := by
    intro i j hij z x y s t hxy hst _ _ _ _
    obtain ⟨rfl, rfl⟩ := h01 x y hxy
    obtain ⟨rfl, rfl⟩ := h01 s t hst
    simpa only [Nat.cast_le, Nat.cast_lt] using h i j hij z
  refine ⟨fun i j hij z => ⟨hsc i j hij z, ?_⟩, fun hq => ?_⟩
  · refine lemma_2_6_5_d (f := fun a b =>
      (shannonTable (Function.update (Function.update z i a) j b) : ℝ)) isSublattice_univ
      (hsc i j hij z) ?_
    have := hsc j i hij.symm z
    simp only [Function.update_comm hij.symm] at this
    exact this
  · have := (hq (Set.mem_univ (![0, 1, 1] : Fin 3 → Fin 2))
      (Set.mem_univ (![1, 0, 0] : Fin 3 → Fin 2))).1
    have e1 : (![0, 1, 1] : Fin 3 → Fin 2) ⊓ ![1, 0, 0] = ![0, 0, 0] := by decide
    have e2 : (![0, 1, 1] : Fin 3 → Fin 2) ⊔ ![1, 0, 0] = ![1, 1, 1] := by decide
    rw [e1, e2] at this
    have v : shannonTable ![0, 0, 0] = 3 ∧ shannonTable ![0, 1, 1] = 4 ∧
        shannonTable ![1, 0, 0] = 2 ∧ shannonTable ![1, 1, 1] = 1 := by decide
    obtain ⟨v1, v2, v3, v4⟩ := v
    simp only [v1, v2, v3, v4] at this
    norm_num at this

/-- **Example 2.6.9** (Topkis, p. 63): with `f(0,0) = 1`, `f(1,0) = 4`, `f(0,1) = 2`,
`f(1,1) = 3` the function `f x t` has the single crossing property in `(x, t)` but not in
`(t, x)`. -/
theorem example_2_6_9 (f : Fin 2 → Fin 2 → ℝ) (h00 : f 0 0 = 1) (h10 : f 1 0 = 4)
    (h01 : f 0 1 = 2) (h11 : f 1 1 = 3) :
    SingleCrossingOn f Set.univ ∧ ¬ SingleCrossingOn (fun t x => f x t) Set.univ := by
  have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  constructor
  · intro x y s t hxy hst _ _ _ _
    obtain ⟨rfl, rfl⟩ := key x y hxy
    obtain ⟨rfl, rfl⟩ := key s t hst
    rw [h00, h10, h01, h11]
    norm_num
  · intro h
    have := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) trivial trivial trivial
      trivial).1
    simp only [h00, h10, h01, h11] at this
    norm_num at this

/-- The functions of **Example 2.6.10** (Topkis, p. 63) on `{0, 1}²`: the value at `(1, 1)` is
`1 + ε`. -/
noncomputable def limitExample (ε : ℝ) (x t : Fin 2) : ℝ :=
  if x = 0 ∧ t = 0 then 0 else if x = 1 ∧ t = 1 then 1 + ε else 1

/-- **Example 2.6.10** (Topkis, p. 63): the functions `f_k`, `k ≥ 1`, are quasisupermodular (and
have the single crossing property), but their pointwise limit is not quasisupermodular and does not
have the single crossing property. -/
theorem example_2_6_10 :
    (∀ k : ℕ, 1 ≤ k → QuasisupermodularOn
      (fun p : Fin 2 × Fin 2 => limitExample (1 / k) p.1 p.2) Set.univ ∧
      SingleCrossingOn (limitExample (1 / k)) Set.univ) ∧
    (∀ x t, Filter.Tendsto (fun k : ℕ => limitExample (1 / k) x t) Filter.atTop
      (nhds (limitExample 0 x t))) ∧
    ¬ QuasisupermodularOn (fun p : Fin 2 × Fin 2 => limitExample 0 p.1 p.2) Set.univ ∧
    ¬ SingleCrossingOn (limitExample 0) Set.univ := by
  have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  have hns : ¬ SingleCrossingOn (limitExample 0) Set.univ := by
    intro h
    have := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) trivial trivial trivial
      trivial).2
    simp [limitExample] at this
  refine ⟨fun k hk => ?_, fun x t => ?_, fun h => hns (lemma_2_6_5_c h).1, hns⟩
  · have hpos : (0 : ℝ) < 1 / k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hsym : ∀ a b, limitExample (1 / k) a b = limitExample (1 / k) b a := fun a b => by
      simp only [limitExample, and_comm]
    have hsc : SingleCrossingOn (limitExample (1 / k)) Set.univ := by
      intro x y s t hxy hst _ _ _ _
      obtain ⟨rfl, rfl⟩ := key x y hxy
      obtain ⟨rfl, rfl⟩ := key s t hst
      have a1 : limitExample (1 / k) 0 1 = 1 := by simp [limitExample]
      have a2 : limitExample (1 / k) 1 1 = 1 + 1 / k := by simp [limitExample]
      rw [a1, a2]
      constructor <;> intro _ <;> linarith
    refine ⟨lemma_2_6_5_d isSublattice_univ hsc ?_, hsc⟩
    simp only [Set.preimage_univ]
    have e : (fun t x => limitExample (1 / k) x t) = limitExample (1 / k) :=
      funext fun a => funext fun b => hsym b a
    rw [e]
    exact hsc
  · have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + 1 / k) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    unfold limitExample
    split_ifs
    · exact tendsto_const_nhds
    · exact h0
    · exact tendsto_const_nhds

/-! ### Theorems 2.6.5 and 2.6.6 -/

/-- For a nonzero vector `v` every number is an inner product `p · v`. -/
theorem exists_dot_eq {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) (r : ℝ) :
    ∃ p : ι → ℝ, ∑ i, p i * v i = r := by
  have hpos : 0 < ∑ i, v i * v i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i,
      mul_self_pos.2 hi⟩
  refine ⟨fun i => r / (∑ i, v i * v i) * v i, ?_⟩
  simp only [mul_assoc]
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hpos.ne']

/-- **Theorem 2.6.5** (Topkis, p. 63): on a sublattice `X` of `ℝⁿ`, the function `f x + p · x` is
quasisupermodular for every `p` if and only if `f` is supermodular. The proof uses no property of
the set `X`. -/
theorem theorem_2_6_5 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} :
    (∀ p : ι → ℝ, QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) X) ↔
      SupermodularOn f X := by
  constructor
  · intro h x hx y hy
    by_contra hcon
    rw [not_le] at hcon
    have hv : y - x ⊔ y ≠ 0 := by
      intro e
      have hle : x ≤ y := by rw [sub_eq_zero.1 e]; exact le_sup_left
      have := add_eq_of_comparable f (Or.inl hle)
      linarith
    obtain ⟨r, hr1, hr2⟩ := exists_between
      (show f (x ⊔ y) - f y < f x - f (x ⊓ y) by linarith)
    obtain ⟨p, hp⟩ := exists_dot_eq hv r
    have hval := valuationOn_iff.1 (valuationOn_linear p X) hx hy
    have hp' : ∑ i, p i * y i - ∑ i, p i * (x ⊔ y) i = r := by
      rw [← hp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    have h2 := (h p hx hy).2 (by simp only; linarith)
    simp only at h2
    linarith
  · exact fun h p => lemma_2_6_5_b (lemma_2_6_1_b h (valuationOn_linear p X).1)

/-- **Theorem 2.6.6** (Topkis, p. 64): `f x t + p · x` has the single crossing property in `(x, t)`
on `S ⊆ ℝⁿ × T` for every `p` if and only if `f` has increasing differences in `(x, t)` on `S`. In
the book `T` is a chain and `S` a sublattice; neither is needed. -/
theorem theorem_2_6_6 {ι τ : Type*} [Fintype ι] [PartialOrder τ] {f : (ι → ℝ) → τ → ℝ}
    {S : Set ((ι → ℝ) × τ)} :
    (∀ p : ι → ℝ, SingleCrossingOn (fun x t => f x t + ∑ i, p i * x i) S) ↔
      IncreasingDiffOn f S := by
  constructor
  · intro h x y s t hxy hst a b c d
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    rcases hst.eq_or_lt with rfl | hst
    · simp
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨r, hr1, hr2⟩ := exists_between
      (show f y t - f x t < f y s - f x s by linarith)
    obtain ⟨p, hp⟩ := exists_dot_eq (sub_ne_zero.2 hxy.ne) r
    have hp' : ∑ i, p i * x i - ∑ i, p i * y i = r := by
      rw [← hp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    have h2 := (h p hxy hst a b c d).2 (by linarith)
    linarith
  · intro h p
    refine IncreasingDiffOn.singleCrossingOn fun x y s t hxy hst a b c d => ?_
    have := h hxy hst a b c d
    linarith

/-- The sum of a quasisupermodular function and a linear function need not be quasisupermodular
(Topkis, p. 62, text). Here `f x = -exp (-(x₀ + x₁))` on `ℝ²`, which is strictly increasing. -/
theorem claim_2_6_sum_quasisupermodular_false : ∃ (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ),
    QuasisupermodularOn f Set.univ ∧
      QuasisupermodularOn (fun x : Fin 2 → ℝ => ∑ i, p i * x i) Set.univ ∧
      ¬ QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) Set.univ := by
  set f : (Fin 2 → ℝ) → ℝ := fun x => -Real.exp (-(x 0 + x 1)) with hf
  have hq : QuasisupermodularOn f Set.univ := by
    refine claim_2_6_strictMono_quasisupermodular isSublattice_univ fun x _ y _ hxy => ?_
    have h1 : x 0 + x 1 < y 0 + y 1 := by
      obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
      have h0 := hle 0
      have h1 := hle 1
      fin_cases i
      · exact add_lt_add_of_lt_of_le hi h1
      · exact add_lt_add_of_le_of_lt h0 hi
    exact neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg h1))
  have hns : ¬ SupermodularOn f Set.univ := by
    intro h
    have h1 := h (Set.mem_univ (![1, 0] : Fin 2 → ℝ)) (Set.mem_univ (![0, 1] : Fin 2 → ℝ))
    have e1 : f ![1, 0] = -Real.exp (-1) := by simp [hf]
    have e2 : f ![0, 1] = -Real.exp (-1) := by simp [hf]
    have e3 : f (![1, 0] ⊔ ![0, 1]) = -(Real.exp (-1) * Real.exp (-1)) := by
      rw [← Real.exp_add]
      simp [hf]
    have e4 : f (![1, 0] ⊓ ![0, 1]) = -1 := by simp [hf]
    rw [e1, e2, e3, e4] at h1
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
  have hex : ¬ ∀ p : Fin 2 → ℝ, QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) Set.univ :=
    fun h => hns (theorem_2_6_5.1 h)
  push Not at hex
  obtain ⟨p, hp⟩ := hex
  exact ⟨f, p, hq, lemma_2_6_5_b (valuationOn_linear p _).1, hp⟩

end Topkis.SupermodularFunctions
