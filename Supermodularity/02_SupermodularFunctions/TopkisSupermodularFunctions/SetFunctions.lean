/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Set.Finite.Lattice
import TopkisLattices.Orders
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Supermodular set functions

Topkis, *Supermodularity and Complementarity*, p. 43 (complementary activities), Example 2.6.2,
parts (b), the last sentence of (f), and (i), pp. 46-47.

* `supermodularOn_indicatorVector_iff`, `example_2_6_2_b_real`: a supermodular function on a
  sublattice of a power set is the same thing as one on a sublattice of `{0, 1}^S`, or of `ℝ^S`.
* For functions on finite subsets: supermodularity is increasing marginal value
  (`supermodularOn_finset_iff_marginal`), and it is enough to add two elements to a set
  (`supermodularOn_finset_iff_pair`).
* The book reads complementarity of the activities in a set `S` as "the additional value of an
  activity increases with the set of activities available". For finite `S` this is the same as
  increasing differences on `{0, 1}^S` (`claim_2_6_marginal_iff`), but not for infinite `S`
  (`claim_2_6_marginal_infinite_false`).
-/

namespace Topkis.SupermodularFunctions

/-! ### Example 2.6.2(b) -/

/-- **Example 2.6.2(b)** (Topkis, p. 46): for a function on a sublattice of a power set ordered by
inclusion, supermodularity is an inequality for unions and intersections. -/
theorem example_2_6_2_b {ι : Type*} {f : Set ι → ℝ} {𝒳 : Set (Set ι)} :
    SupermodularOn f 𝒳 ↔ ∀ A ∈ 𝒳, ∀ B ∈ 𝒳, f A + f B ≤ f (A ∪ B) + f (A ∩ B) :=
  ⟨fun h _ hA _ hB => h hA hB, fun h _ hA _ hB => h _ hA _ hB⟩

/-- The order isomorphism of the subsets of `ι` with `{0, 1}^ι` given by indicator vectors. -/
noncomputable def indicatorIso (ι : Type*) : Set ι ≃o (ι → Fin 2) where
  toEquiv := Equiv.ofBijective Lattices.indicatorVector Lattices.example_2_2_1_d.2.2
  map_rel_iff' := fun {S T} => (Lattices.example_2_2_1_d.2.1 S T).symm

/-- A supermodular function on a sublattice of a power set is the same thing as a supermodular
function on a sublattice of `{0, 1}^S` (Topkis, Example 2.6.2(b), p. 46). -/
theorem supermodularOn_indicatorVector_iff {ι : Type*} {f : (ι → Fin 2) → ℝ}
    {T : Set (ι → Fin 2)} : SupermodularOn (fun A : Set ι => f (Lattices.indicatorVector A))
      (Lattices.indicatorVector ⁻¹' T) ↔ SupermodularOn f T :=
  supermodularOn_comp_orderIso (indicatorIso ι)

/-- The indicator vector of a set as a point of `ℝ^S`, as a lattice homomorphism. -/
noncomputable def indicatorHom (ι : Type*) : LatticeHom (Set ι) (ι → ℝ) where
  toFun A := A.indicator 1
  map_sup' A B := by
    classical
    funext i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  map_inf' A B := by
    classical
    funext i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- The indicator vector determines the set. -/
theorem indicatorHom_injective (ι : Type*) : Function.Injective (indicatorHom ι) := by
  intro A B h
  exact Set.indicator_one_inj ℝ h

/-- **Example 2.6.2(b)** (Topkis, p. 46): a supermodular function on a sublattice of a power set is
equivalent to a supermodular function on a sublattice of `ℝ^S`. Each set function `f` is the
restriction of a function `F` on `ℝ^S` to the indicator vectors, and for each sublattice `𝒳` of sets
the indicator vectors form a sublattice on which `F` is supermodular exactly when `f` is
supermodular on `𝒳`. The index set need not be finite. -/
theorem example_2_6_2_b_real {ι : Type*} (f : Set ι → ℝ) : ∃ F : (ι → ℝ) → ℝ,
    (∀ A, F (indicatorHom ι A) = f A) ∧ ∀ 𝒳 : Set (Set ι), IsSublattice 𝒳 →
      IsSublattice (indicatorHom ι '' 𝒳) ∧
        (SupermodularOn F (indicatorHom ι '' 𝒳) ↔ SupermodularOn f 𝒳) := by
  refine ⟨fun x => f (Function.invFun (indicatorHom ι) x), fun A =>
    congrArg f (Function.leftInverse_invFun (indicatorHom_injective ι) A), fun 𝒳 h𝒳 => ⟨?_, ?_⟩⟩
  · exact h𝒳.image (indicatorHom ι)
  · rw [supermodularOn_image_iff]
    simp only [Function.leftInverse_invFun (indicatorHom_injective ι) _]

/-! ### Marginal values -/

/-- For functions on the finite subsets of a set, supermodularity means that the additional value
of an element is increasing in the set to which it is added. -/
theorem supermodularOn_finset_iff_marginal {ι : Type*} [DecidableEq ι] {g : Finset ι → ℝ} :
    SupermodularOn g Set.univ ↔ ∀ ⦃A B : Finset ι⦄, A ⊆ B → ∀ i, i ∉ B →
      g (insert i A) - g A ≤ g (insert i B) - g B := by
  constructor
  · intro h A B hAB i hi
    have := h (Set.mem_univ (insert i A)) (Set.mem_univ B)
    have e1 : insert i A ⊔ B = insert i B := by
      change insert i A ∪ B = _
      rw [Finset.insert_union, Finset.union_eq_right.2 hAB]
    have e2 : insert i A ⊓ B = A := by
      change insert i A ∩ B = _
      rw [Finset.insert_inter_of_notMem hi, Finset.inter_eq_left.2 hAB]
    rw [e1, e2] at this
    linarith
  · intro h A _ B _
    -- add the elements of `A \ B` one at a time to `A ∩ B` and to `B`
    have key : ∀ D : Finset ι, D ⊆ A \ B → g (A ∩ B ∪ D) - g (A ∩ B) ≤ g (B ∪ D) - g B := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | insert i D hi ih =>
        intro hD
        have h1 := ih ((Finset.subset_insert i D).trans hD)
        have hiB : i ∉ B := (Finset.mem_sdiff.1 (hD (Finset.mem_insert_self i D))).2
        have h2 := h (Finset.union_subset_union_left (t := D)
          (Finset.inter_subset_right : A ∩ B ⊆ B)) i (by simp [hiB, hi])
        rw [Finset.union_insert, Finset.union_insert]
        linarith
    have := key _ subset_rfl
    have e1 : A ∩ B ∪ A \ B = A := by rw [Finset.union_comm, Finset.sdiff_union_inter]
    have e2 : B ∪ A \ B = A ⊔ B := by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]; rfl
    rw [e1, e2] at this
    change g A + g B ≤ g (A ⊔ B) + g (A ∩ B)
    linarith

/-- For functions on the finite subsets of a set, it is enough to compare the effects of adding two
different elements. -/
theorem supermodularOn_finset_iff_pair {ι : Type*} [DecidableEq ι] {g : Finset ι → ℝ} :
    SupermodularOn g Set.univ ↔ ∀ (A : Finset ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      g (insert i A) + g (insert j A) ≤ g (insert i (insert j A)) + g A := by
  rw [supermodularOn_finset_iff_marginal]
  constructor
  · intro h A i j hij hi hj
    have := h (Finset.subset_insert j A) i (by simp [hij, hi])
    linarith
  · intro h A B hAB i hi
    have key : ∀ D : Finset ι, D ⊆ B → g (insert i A) - g A ≤
        g (insert i (A ∪ D)) - g (A ∪ D) := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | insert j D hj ih =>
        intro hD
        have h1 := ih ((Finset.subset_insert j D).trans hD)
        rw [Finset.union_insert]
        by_cases hjA : j ∈ A ∪ D
        · rwa [Finset.insert_eq_of_mem hjA]
        · have hij : i ≠ j := fun e => hi (e ▸ hD (Finset.mem_insert_self j D))
          have hiD : i ∉ A ∪ D := fun h' => hi (Finset.union_subset hAB
            ((Finset.subset_insert j D).trans hD) h')
          have := h (A ∪ D) i j hij hiD hjA
          linarith
    have := key B subset_rfl
    rwa [Finset.union_eq_right.2 hAB] at this

/-- Setting one component of an indicator vector to `1` or to `0`. -/
theorem update_indicatorVector {ι : Type*} [DecidableEq ι] (A : Set ι) (i : ι) :
    Function.update (Lattices.indicatorVector A) i 1 = Lattices.indicatorVector (insert i A) ∧
      Function.update (Lattices.indicatorVector A) i 0 =
        Lattices.indicatorVector (A \ {i}) := by
  constructor <;> funext k <;> by_cases hk : k = i <;> by_cases hA : k ∈ A <;>
    simp [Lattices.indicatorVector, hk, hA]

/-- For a function on `{0, 1}^S`, increasing differences are the comparison of the effects of
adding two different elements to a set. The set `S` may be infinite. -/
theorem increasingDiffPiOn_indicator_iff {ι : Type*} [DecidableEq ι] {f : (ι → Fin 2) → ℝ}
    {g : Set ι → ℝ} (hfg : ∀ A, f (Lattices.indicatorVector A) = g A) :
    IncreasingDiffPiOn f Set.univ ↔ ∀ (A : Set ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      g (insert i A) + g (insert j A) ≤ g (insert i (insert j A)) + g A := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have hlt : ∀ p q : Fin 2, p < q → p = 0 ∧ q = 1 := by decide
  -- the four points over a set `A` that contains neither `i` nor `j`
  have four : ∀ (A : Set ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A →
      f (Function.update (Function.update (Lattices.indicatorVector A) i 0) j 0) = g A ∧
      f (Function.update (Function.update (Lattices.indicatorVector A) i 1) j 0) =
        g (insert i A) ∧
      f (Function.update (Function.update (Lattices.indicatorVector A) i 0) j 1) =
        g (insert j A) ∧
      f (Function.update (Function.update (Lattices.indicatorVector A) i 1) j 1) =
        g (insert i (insert j A)) := by
    intro A i j hij hi hj
    have e1 : A \ {i} = A := Set.sdiff_singleton_eq_self hi
    have e2 : A \ {j} = A := Set.sdiff_singleton_eq_self hj
    have e3 : insert i A \ {j} = insert i A :=
      Set.sdiff_singleton_eq_self (by simp [hij.symm, hj])
    simp only [(update_indicatorVector _ _).1, (update_indicatorVector _ _).2, hfg, e1, e2, e3,
      Set.insert_comm i j A, true_and]
  constructor
  · intro h A i j hij hi hj
    obtain ⟨e1, e2, e3, e4⟩ := four A i j hij hi hj
    have := h hij (Lattices.indicatorVector A) (x := (0 : Fin 2)) (y := (1 : Fin 2))
      (s := (0 : Fin 2)) (t := (1 : Fin 2)) h01 h01 trivial trivial trivial trivial
    simp only [e1, e2, e3, e4] at this
    linarith
  · intro h i j hij z a a' b b' haa hbb _ _ _ _
    rcases haa.eq_or_lt with rfl | haa
    · exact le_rfl
    rcases hbb.eq_or_lt with rfl | hbb
    · simp
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ a' = 1 := hlt a a' haa
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ b' = 1 := hlt b b' hbb
    obtain ⟨A, hA⟩ := Lattices.example_2_2_1_d.2.2.2
      (Function.update (Function.update z i 0) j 0)
    have key : ∀ p q, Function.update (Function.update z i p) j q =
        Function.update (Function.update (Lattices.indicatorVector A) i p) j q := by
      intro p q
      rw [hA]
      funext k
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    have hmem : ∀ k, Lattices.indicatorVector A k = 0 → k ∉ A := fun k hk hkA => by
      simp [Lattices.indicatorVector, hkA] at hk
    have hi : i ∉ A := hmem i (by rw [hA]; simp [hij])
    have hj : j ∉ A := hmem j (by rw [hA]; simp)
    obtain ⟨e1, e2, e3, e4⟩ := four A i j hij hi hj
    simp only [key, e1, e2, e3, e4]
    linarith [h A i j hij hi hj]

/-- **Complementary activities** (Topkis, p. 43): for a finite set `S` of activities, a function on
`{0, 1}^S` has increasing differences if and only if the additional value of each additional
activity is increasing with the set of other activities available. -/
theorem claim_2_6_marginal_iff {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → Fin 2) → ℝ}
    {g : Set ι → ℝ} (hfg : ∀ A, f (Lattices.indicatorVector A) = g A) :
    IncreasingDiffPiOn f Set.univ ↔ ∀ ⦃A B : Set ι⦄, A ⊆ B → ∀ i, i ∉ B →
      g (insert i A) - g A ≤ g (insert i B) - g B := by
  rw [increasingDiffPiOn_indicator_iff hfg]
  constructor
  · intro h A B hAB i hi
    have hfin : ∀ D : Set ι, D.Finite → D ⊆ B →
        g (insert i A) - g A ≤ g (insert i (A ∪ D)) - g (A ∪ D) := by
      intro D hD
      induction D, hD using Set.Finite.induction_on with
      | empty => simp
      | @insert j D _ _ ih =>
        intro hDB
        have h1 := ih ((Set.subset_insert j D).trans hDB)
        rw [Set.union_insert]
        by_cases hjA : j ∈ A ∪ D
        · rwa [Set.insert_eq_of_mem hjA]
        · have hij : i ≠ j := fun e => hi (e ▸ hDB (Set.mem_insert j D))
          have hiD : i ∉ A ∪ D := fun h' => hi (Set.union_subset hAB
            ((Set.subset_insert j D).trans hDB) h')
          have := h (A ∪ D) i j hij hiD hjA
          linarith
    have := hfin B (Set.toFinite B) subset_rfl
    rwa [Set.union_eq_self_of_subset_left hAB] at this
  · intro h A i j hij hi hj
    have := h (Set.subset_insert j A) i (by simp [hij, hi])
    linarith

/-- For infinitely many activities the reading on p. 43 of the book fails: a function on `{0, 1}^S`
can have increasing differences although the additional value of an activity is smaller at a larger
set of other activities. Here activity `0` costs one unit when infinitely many are available. -/
theorem claim_2_6_marginal_infinite_false : ∃ (f : (ℕ → Fin 2) → ℝ) (g : Set ℕ → ℝ),
    (∀ A, f (Lattices.indicatorVector A) = g A) ∧ IncreasingDiffPiOn f Set.univ ∧
      ¬ ∀ ⦃A B : Set ℕ⦄, A ⊆ B → ∀ i, i ∉ B → g (insert i A) - g A ≤ g (insert i B) - g B := by
  classical
  set g : Set ℕ → ℝ := fun A => if 0 ∈ A ∧ A.Infinite then -1 else 0 with hg
  have hfg : ∀ A, g ((indicatorIso ℕ).symm (Lattices.indicatorVector A)) = g A := fun A =>
    congrArg g ((indicatorIso ℕ).symm_apply_apply A)
  refine ⟨fun x => g ((indicatorIso ℕ).symm x), g, hfg, ?_, ?_⟩
  · rw [increasingDiffPiOn_indicator_iff hfg]
    intro A i j hij hi hj
    have hinf : ∀ (B : Set ℕ) (k : ℕ), (insert k B).Infinite ↔ B.Infinite := fun B k => by
      rw [Set.Infinite, Set.Infinite, Set.finite_insert]
    simp only [hg, hinf, Set.mem_insert_iff]
    by_cases h0i : 0 = i
    · have h0j : 0 ≠ j := fun e => hij (h0i.symm.trans e)
      have h0A : 0 ∉ A := h0i ▸ hi
      simp [h0i.symm, h0j, h0A]
    · by_cases h0j : 0 = j
      · have h0A : 0 ∉ A := h0j ▸ hj
        simp [h0i, h0j.symm, h0A]
      · simp [h0i, h0j]
  · intro h
    have := h (Set.empty_subset {n : ℕ | 0 < n}) 0 (by simp)
    have hinf : (insert 0 {n : ℕ | 0 < n}).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := id) Function.injective_id fun n => ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · exact Or.inl h
      · exact Or.inr h
    have a1 : g (insert 0 {n : ℕ | 0 < n}) = -1 := by simp [hg, hinf]
    have a2 : g {n : ℕ | 0 < n} = 0 := by simp [hg]
    have a3 : g (insert 0 ∅) = 0 := by simp [hg]
    have a4 : g ∅ = 0 := by simp [hg]
    rw [a1, a2, a3, a4] at this
    norm_num at this

/-! ### Two supermodular set functions -/

/-- The set function `min {αᵢ : i ∈ A}`, with the value `c` at the empty set. -/
noncomputable def minOver {ι : Type*} (α : ι → ℝ) (c : ℝ) (A : Finset ι) : ℝ :=
  if h : A.Nonempty then A.inf' h α else c

/-- **Example 2.6.2(f)**, last sentence (Topkis, p. 46): `A ↦ min {αᵢ : i ∈ A}` is supermodular on
the finite subsets of a set, when its value at the empty set is at least every `αᵢ`. The book does
not give that value. -/
theorem example_2_6_2_f_sets {ι : Type*} [DecidableEq ι] (α : ι → ℝ) {c : ℝ} (hc : ∀ i, α i ≤ c) :
    SupermodularOn (minOver α c) Set.univ := by
  have hanti : ∀ A B : Finset ι, A ⊆ B → minOver α c B ≤ minOver α c A := by
    intro A B hAB
    unfold minOver
    by_cases hA : A.Nonempty
    · rw [dite_eq_left hA, dite_eq_left (hA.mono hAB)]
      exact Finset.inf'_mono α hAB hA
    · rw [dite_eq_right hA]
      split_ifs with hB
      · obtain ⟨i, hi⟩ := hB
        exact (Finset.inf'_le α hi).trans (hc i)
      · exact le_rfl
  have hunion : ∀ A B : Finset ι, minOver α c A ⊓ minOver α c B ≤ minOver α c (A ∪ B) := by
    intro A B
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · refine le_of_eq ?_
        unfold minOver
        rw [dite_eq_left hA, dite_eq_left hB, dite_eq_left (hA.mono Finset.subset_union_left),
          Finset.inf'_union hA hB]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB, Finset.union_empty]
        exact inf_le_left
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA, Finset.empty_union]
      exact inf_le_right
  intro A _ B _
  have h1 := hunion A B
  have h2 := sup_le (hanti _ _ (Finset.inter_subset_left : A ∩ B ⊆ A))
    (hanti _ _ (Finset.inter_subset_right : A ∩ B ⊆ B))
  have h3 : minOver α c A ⊓ minOver α c B + minOver α c A ⊔ minOver α c B =
      minOver α c A + minOver α c B := min_add_max _ _
  change _ ≤ minOver α c (A ∪ B) + minOver α c (A ∩ B)
  linarith

/-- The condition on the value at the empty set in `example_2_6_2_f_sets` is necessary when there
are at least two indices. -/
theorem example_2_6_2_f_sets_iff {ι : Type*} [DecidableEq ι] [Nontrivial ι] (α : ι → ℝ) {c : ℝ} :
    SupermodularOn (minOver α c) Set.univ ↔ ∀ i, α i ≤ c := by
  refine ⟨fun h i => ?_, example_2_6_2_f_sets α⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := h (Set.mem_univ {i}) (Set.mem_univ {j})
  have e1 : ∀ k, minOver α c {k} = α k := fun k => by simp [minOver]
  have e2 : minOver α c ({i} ⊓ {j}) = c := by
    have : ({i} : Finset ι) ⊓ {j} = ∅ := by
      change ({i} : Finset ι) ∩ {j} = ∅
      simp [hj]
    rw [this]
    simp [minOver]
  have e3 : minOver α c ({i} ⊔ {j}) ≤ α j := by
    have hmem : j ∈ ({i} ⊔ {j} : Finset ι) := Finset.mem_union_right _ (Finset.mem_singleton_self j)
    unfold minOver
    rw [dite_eq_left ⟨j, hmem⟩]
    exact Finset.inf'_le α hmem
  rw [e1, e1, e2] at h1
  linarith

/-- **Example 2.6.2(i)** (Topkis, p. 47): for a fixed set `Q`, the function that is `1` at the sets
that contain `Q` and `0` at the others is supermodular on all subsets of a set. -/
theorem example_2_6_2_i {ι : Type*} (Q : Set ι) (f : Set ι → ℝ) (h1 : ∀ A, Q ⊆ A → f A = 1)
    (h0 : ∀ A, (Q \ A).Nonempty → f A = 0) : SupermodularOn f Set.univ := by
  have h0' : ∀ A, ¬ Q ⊆ A → f A = 0 := fun A h => h0 A (Set.sdiff_nonempty.2 h)
  have hle : ∀ A, 0 ≤ f A := fun A => by
    by_cases h : Q ⊆ A
    · rw [h1 A h]; exact zero_le_one
    · rw [h0' A h]
  intro A _ B _
  change f A + f B ≤ f (A ∪ B) + f (A ∩ B)
  by_cases hA : Q ⊆ A <;> by_cases hB : Q ⊆ B
  · rw [h1 A hA, h1 B hB, h1 _ (Set.subset_inter hA hB),
      h1 _ (hA.trans Set.subset_union_left)]
  · rw [h1 A hA, h0' B hB, h1 _ (hA.trans Set.subset_union_left)]
    linarith [hle (A ∩ B)]
  · rw [h0' A hA, h1 B hB, h1 _ (hB.trans Set.subset_union_right)]
    linarith [hle (A ∩ B)]
  · rw [h0' A hA, h0' B hB]
    linarith [hle (A ∩ B), hle (A ∪ B)]

end Topkis.SupermodularFunctions
