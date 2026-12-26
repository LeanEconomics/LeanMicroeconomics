/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.P7Needed
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Splitting partitions evenly, and a linear limit for all sequences

Two tools for the example of `UnboundedUtility`: P1-P6 with an unbounded utility.

* `density_split`: for three functions `F G H : ℕ → ℕ` the natural numbers have a partition into
  `m` sets that split every level set `F = a`, `G = a`, `H = a` into `m` parts of equal density. A
  finitely additive probability need not have this property for infinitely many events at once; the
  density along an ultrafilter does. The cell of `k` is the number of earlier `k'` with the same
  pattern as `k`, modulo `m`; patterns are truncated at a slowly growing level so that there are few
  of them.
* `exists_limit_functional`: a linear functional on all real sequences that gives the limit of every
  convergent sequence. It is not monotone and has no limit meaning for divergent sequences.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability Filter Topology

/-! ### Counting along the classes of a function -/

open Classical in
/-- The number of earlier elements of the same class. -/
noncomputable def splitRank {T : Type*} (c : ℕ → T) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun l => c l = c k).card

open Classical in
theorem split_count_class {T : Type*} (c : ℕ → T) (t : T) (m j n : ℕ) :
    ((Finset.range n).filter fun k => c k = t ∧ splitRank c k % m = j).card =
      ((Finset.range ((Finset.range n).filter fun k => c k = t).card).filter
        fun i => i % m = j).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases hn : c n = t
    · have hr : splitRank c n = ((Finset.range n).filter fun k => c k = t).card := by
        unfold splitRank
        rw [hn]
      simp only [hn, true_and, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), Finset.range_add_one, Finset.filter_insert, hr]
      split_ifs with hj
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), ih]
      · exact ih
    · simp only [hn, false_and, ↓reduceIte]
      exact ih

theorem split_count_mod {m j : ℕ} (hj : j < m) (n : ℕ) :
    |((((Finset.range n).filter fun i => i % m = j).card : ℕ) : ℝ) - n / m| ≤ 1 := by
  have h1 : ((Finset.range n).filter fun i => i % m = j).card = n.count (· ≡ j [MOD m]) := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp [Nat.ModEq, Nat.mod_eq_of_lt hj]
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h1, Nat.count_modEq_card _ hm]
  have h2 := Nat.div_add_mod n m
  have h3 := Nat.mod_lt n hm
  have h4 : (n : ℝ) = m * (n / m : ℕ) + (n % m : ℕ) := by exact_mod_cast h2.symm
  have h5 : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast h3
  have h6 : (0 : ℝ) ≤ ((n % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have h7 : (n : ℝ) / m = (n / m : ℕ) + ((n % m : ℕ) : ℝ) / m := by
    rw [div_eq_iff hm'.ne', add_mul, div_mul_cancel₀ _ hm'.ne']
    linarith
  have h8 : ((n % m : ℕ) : ℝ) / m < 1 := (div_lt_one hm').2 h5
  have h9 : 0 ≤ ((n % m : ℕ) : ℝ) / m := by positivity
  rw [h7, abs_le]
  push_cast
  split_ifs <;> constructor <;> norm_num <;> linarith

theorem countBelow_fibers {T : Type*} [DecidableEq T] (c : ℕ → T) (A : Set ℕ) (n : ℕ) :
    countBelow A n = ∑ t ∈ (Finset.range n).image c, countBelow (A ∩ c ⁻¹' {t}) n := by
  classical
  unfold countBelow
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := (Finset.range n).image c)
    fun k hk => Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_filter.1 hk).1)]
  refine Finset.sum_congr rfl fun t _ => congrArg Finset.card (Finset.ext fun k => ?_)
  simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  tauto

theorem countBelow_eq_zero {A : Set ℕ} (hA : ∀ k, k ∉ A) (n : ℕ) : countBelow A n = 0 := by
  classical
  unfold countBelow
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ => hA k

open Classical in
theorem split_count {T : Type*} (c : ℕ → T) (C : Set T) {m j : ℕ} (hj : j < m) (n : ℕ) :
    |(countBelow {k | c k ∈ C ∧ splitRank c k % m = j} n : ℝ) -
      (countBelow {k | c k ∈ C} n : ℝ) / m| ≤ ((Finset.range n).image c).card := by
  have e1 : countBelow {k | c k ∈ C ∧ splitRank c k % m = j} n =
      ∑ t ∈ (Finset.range n).image c, if t ∈ C then
        ((Finset.range ((Finset.range n).filter fun k => c k = t).card).filter
          fun i => i % m = j).card else 0 := by
    rw [countBelow_fibers c]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [← split_count_class c t m j n]
      refine congrArg Finset.card (Finset.ext fun k => ?_)
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, ⟨-, h2⟩, h3⟩
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        exact ⟨h1, ⟨show c k ∈ C from h3.symm ▸ ht, h2⟩, h3⟩
    · refine countBelow_eq_zero ?_ n
      rintro k ⟨⟨h1, -⟩, h2⟩
      have h3 : c k = t := h2
      exact ht (h3 ▸ h1)
  have e2 : countBelow {k | c k ∈ C} n = ∑ t ∈ (Finset.range n).image c, if t ∈ C then
        ((Finset.range n).filter fun k => c k = t).card else 0 := by
    rw [countBelow_fibers c]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · refine congrArg Finset.card (Finset.ext fun k => ?_)
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, show c k ∈ C from h3.symm ▸ ht, h3⟩
    · refine countBelow_eq_zero ?_ n
      rintro k ⟨h1, h2⟩
      have h3 : c k = t := h2
      exact ht (h3 ▸ h1)
  rw [e1, e2]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
  split_ifs
  · exact split_count_mod hj _
  · simp

/-- If a function has few classes, the partition by rank splits every union of classes evenly. -/
theorem density_split_classes {T : Type*} [DecidableEq T] (c : ℕ → T)
    (hc : Tendsto (fun n : ℕ => (((Finset.range n).image c).card : ℝ) / n) atTop (𝓝 0))
    (C : Set T) {m j : ℕ} (hj : j < m) :
    density {k | c k ∈ C ∧ splitRank c k % m = j} = density {k | c k ∈ C} / m := by
  have h1 := (tendsto_density {k | c k ∈ C ∧ splitRank c k % m = j}).sub
    ((tendsto_density {k | c k ∈ C}).div_const (m : ℝ))
  have h2 : Tendsto (fun n => frequency {k | c k ∈ C ∧ splitRank c k % m = j} n -
      frequency {k | c k ∈ C} n / m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hc
    have h3 := split_count c C hj n
    have e : frequency {k | c k ∈ C ∧ splitRank c k % m = j} n - frequency {k | c k ∈ C} n / m =
        ((countBelow {k | c k ∈ C ∧ splitRank c k % m = j} n : ℝ) -
          (countBelow {k | c k ∈ C} n : ℝ) / m) / n := by
      unfold frequency
      ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    refine div_le_div_of_nonneg_right (h3.trans (le_of_eq ?_)) (Nat.cast_nonneg n)
    congr 2
    ext
    simp
  have := tendsto_nhds_unique h1 (h2.mono_left Nat.hyperfilter_le_atTop)
  linarith

/-- Events that agree outside a finite set have the same density. -/
theorem density_congr_finite {A B F : Set ℕ} (hF : F.Finite) (h : ∀ k ∉ F, k ∈ A ↔ k ∈ B) :
    density A = density B := by
  have key : ∀ A B : Set ℕ, (∀ k ∉ F, k ∈ A ↔ k ∈ B) → density A ≤ density B := by
    intro A B h
    have h1 := density_isFiniteProb.union_le isSetAlgebra_univ (A := B) (B := F) trivial trivial
    have h2 := prob_mono density_isFiniteProb (A := A) (B := B ∪ F) fun k hk => by
      by_cases hkF : k ∈ F
      · exact Or.inr hkF
      · exact Or.inl ((h k hkF).1 hk)
    rw [density_finite hF, add_zero] at h1
    exact h2.trans h1
  exact le_antisymm (key A B h) (key B A fun k hk => (h k hk).symm)

/-! ### A slowly growing level -/

/-- A level that grows slowly to infinity. -/
def splitLevel (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt k))

theorem splitLevel_mono : Monotone splitLevel := fun _ _ h =>
  Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h))

theorem splitLevel_lt {k b : ℕ} : splitLevel k < b ↔ k < b ^ 8 := by
  unfold splitLevel
  rw [Nat.sqrt_lt, Nat.sqrt_lt, Nat.sqrt_lt]
  ring_nf

theorem tendsto_splitLevel : Tendsto splitLevel atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 8)] with n hn
  by_contra h
  exact absurd (splitLevel_lt.1 (not_le.1 h)) (not_lt.2 hn)

theorem tendsto_splitLevel_ratio :
    Tendsto (fun n : ℕ => (((splitLevel n + 1) ^ 4 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 16 / (splitLevel n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_splitLevel)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb : 1 ≤ splitLevel n := by
    by_contra h
    have := splitLevel_lt.1 (not_le.1 h)
    omega
  have h2 : splitLevel n ^ 8 ≤ n := by
    by_contra h
    exact lt_irrefl _ (splitLevel_lt.2 (not_le.1 h))
  set b := splitLevel n
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2' : (b : ℝ) ^ 8 ≤ n := by exact_mod_cast h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn' (by linarith)]
  push_cast
  have h3 : ((b : ℝ) + 1) ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h4 : (b : ℝ) ^ 5 ≤ b ^ 8 := pow_le_pow_right₀ hb' (by norm_num)
  calc ((b : ℝ) + 1) ^ 4 * b ≤ (2 * b) ^ 4 * b := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 16 * (b : ℝ) ^ 5 := by ring
    _ ≤ 16 * n := by linarith

/-- **An even partition**: for three functions on the natural numbers there is a partition into `m`
sets each of which contains the fraction `1 / m` of every level set. -/
theorem density_split (F G H : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ P : Fin m → Set ℕ, IsEventPartition P ∧ ∀ i a,
      density (F ⁻¹' {a} ∩ P i) = density (F ⁻¹' {a}) / m ∧
      density (G ⁻¹' {a} ∩ P i) = density (G ⁻¹' {a}) / m ∧
      density (H ⁻¹' {a} ∩ P i) = density (H ⁻¹' {a}) / m := by
  let c : ℕ → ℕ × ℕ × ℕ × ℕ := fun k =>
    (splitLevel k, min (F k) (splitLevel k), min (G k) (splitLevel k), min (H k) (splitLevel k))
  have hc : Tendsto (fun n : ℕ => (((Finset.range n).image c).card : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_splitLevel_ratio
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg n)
    let R := Finset.range (splitLevel n + 1)
    have hsub : (Finset.range n).image c ⊆ R ×ˢ R ×ˢ R ×ˢ R := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      have h1 : splitLevel k ≤ splitLevel n := splitLevel_mono (Finset.mem_range.1 hk).le
      simp only [R, c, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨h1, (min_le_right _ _).trans h1, (min_le_right _ _).trans h1,
        (min_le_right _ _).trans h1⟩
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    simp only [R, Finset.card_product, Finset.card_range]
    ring
  let P : Fin m → Set ℕ := fun i => {k | splitRank c k % m = i}
  have key : ∀ (E : ℕ → ℕ) (C : ℕ → Set (ℕ × ℕ × ℕ × ℕ)),
      (∀ k a, c k ∈ C a ↔ a < splitLevel k ∧ min (E k) (splitLevel k) = a) → ∀ i a,
        density (E ⁻¹' {a} ∩ P i) = density (E ⁻¹' {a}) / m := by
    intro E C hC i a
    have hfin : {k | splitLevel k < a + 1}.Finite :=
      (Set.finite_lt_nat ((a + 1) ^ 8)).subset fun k hk => splitLevel_lt.1 hk
    have hiff : ∀ k ∉ {k | splitLevel k < a + 1}, (E k = a ↔ c k ∈ C a) := by
      intro k hk
      have hk' : a < splitLevel k := by
        have : ¬ splitLevel k < a + 1 := hk
        omega
      rw [hC]
      constructor
      · intro h
        exact ⟨hk', by rw [h]; exact min_eq_left hk'.le⟩
      · rintro ⟨-, h⟩
        rcases min_choice (E k) (splitLevel k) with h1 | h1 <;> omega
    have h1 : density (E ⁻¹' {a} ∩ P i) = density {k | c k ∈ C a ∧ splitRank c k % m = i} :=
      density_congr_finite hfin fun k hk => and_congr (hiff k hk) Iff.rfl
    have h2 : density (E ⁻¹' {a}) = density {k | c k ∈ C a} :=
      density_congr_finite hfin fun k hk => hiff k hk
    rw [h1, h2]
    exact density_split_classes c hc (C a) i.2
  refine ⟨P, ⟨fun i j hij => Set.disjoint_left.2 fun k hi hj => hij (Fin.ext (hi.symm.trans hj)),
    Set.eq_univ_of_forall fun k => Set.mem_iUnion.2 ⟨⟨_, Nat.mod_lt _ hm⟩, rfl⟩⟩, fun i a =>
    ⟨key F (fun a => {p | a < p.1 ∧ p.2.1 = a}) (fun _ _ => Iff.rfl) i a,
      key G (fun a => {p | a < p.1 ∧ p.2.2.1 = a}) (fun _ _ => Iff.rfl) i a,
      key H (fun a => {p | a < p.1 ∧ p.2.2.2 = a}) (fun _ _ => Iff.rfl) i a⟩⟩

/-! ### A linear extension of the limit -/

/-- There is a linear functional on all real sequences that extends the limit. -/
theorem exists_limit_functional : ∃ T : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ (s : ℕ → ℝ) (L : ℝ),
    Tendsto s atTop (𝓝 L) → T s = L := by
  let C : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {s | ∃ L, Tendsto s atTop (𝓝 L)}
      add_mem' := by
        rintro s t ⟨L, hL⟩ ⟨K, hK⟩
        exact ⟨L + K, hL.add hK⟩
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      smul_mem' := by
        rintro a s ⟨L, hL⟩
        exact ⟨a * L, hL.const_mul a⟩ }
  have hC : ∀ s : C, ∃ L, Tendsto s.1 atTop (𝓝 L) := fun s => s.2
  choose l hl using hC
  let f : C →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun s t => tendsto_nhds_unique (hl (s + t)) ((hl s).add (hl t))
      map_smul' := fun a s => tendsto_nhds_unique (hl (a • s)) ((hl s).const_mul a) }
  obtain ⟨T, hT⟩ := f.exists_extend
  refine ⟨T, fun s L hs => ?_⟩
  have h1 : T s = l ⟨s, L, hs⟩ := congrArg (fun g : C →ₗ[ℝ] ℝ => g ⟨s, L, hs⟩) hT
  rw [h1]
  exact tendsto_nhds_unique (hl ⟨s, L, hs⟩) hs

end Gilboa.Savage
