/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.MatchingLoose
import TopkisMatchingFirm.MatchingOperations

/-!
# Examples and counterexamples for matchings

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 95-102.

* Instances of the hypotheses: `matching_markets_instance`, `matching_instance_3_2_1`,
  `matching_instance_3_2_2`, `matching_instance_3_2_5`, `matching_instance_3_2_7`.
* The hypotheses of the theorems cannot be weakened to those of the preceding ones:
  `claim_3_2_strict_needed_for_ordered`, `claim_3_2_strict_needed_for_increasing`,
  `claim_3_2_supermodular_needed`, `claim_3_2_tight_needed`.
* `claim_3_2_operational_complementarity_printed_false`: on a sublattice that is not a product set,
  complementarity of each pair of components of `(z, x, j)` does not give supermodularity.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Two types of workers with one worker of quality `1` and one of quality `2` of each type. -/
def twoWorkers : Fin 2 → Multiset ℝ := fun _ => {1, 2}

/-- All qualities of `twoWorkers` are positive. -/
theorem twoWorkers_pos (i : Fin 2) (z : ℝ) (hz : z ∈ twoWorkers i) : 0 < z := by
  rcases (by simpa [twoWorkers] using hz : z = 1 ∨ z = 2) with rfl | rfl <;> norm_num

/-- `twoWorkers` is tight for two firms. -/
theorem twoWorkers_tight : IsTight 2 twoWorkers := fun _ => by simp [twoWorkers]

/-- For two firms the labour market `{1, 2}` for each type is tight and not loose, `{1, 1, 2, 2}` is
loose and not tight, and `{1, 2, 3}` is neither. -/
theorem matching_markets_instance :
    (IsTight 2 twoWorkers ∧ ¬IsLoose 2 twoWorkers) ∧
      (IsLoose 2 (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) ∧
        ¬IsTight 2 (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ))) ∧
      ¬IsTight 2 (fun _ : Fin 2 => ({1, 2, 3} : Multiset ℝ)) ∧
        ¬IsLoose 2 (fun _ : Fin 2 => ({1, 2, 3} : Multiset ℝ)) := by
  refine ⟨⟨twoWorkers_tight, fun h => ?_⟩, ⟨fun i z hz => ?_, fun h => ?_⟩, fun h => ?_,
    fun h => ?_⟩
  · have h1 := h 0 1 (by simp [twoWorkers])
    simp [twoWorkers] at h1
  · rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl <;> simp
  · have h1 := h 0
    simp at h1
  · have h1 := h 0
    simp at h1
  · have h1 := h 0 1 (by simp)
    simp at h1

/-! ### Strictly supermodular profit functions -/

/-- The product of a function of `x` and a function of `t`, both positive, strictly increasing and
strictly supermodular, is strictly supermodular in `(x, t)`. -/
theorem mul_strictSupermodularOn {α τ : Type*} [Lattice α] [Lattice τ] {u : α → ℝ} {v : τ → ℝ}
    {A : Set α} {T : Set τ} (hA : IsSublattice A) (hT : IsSublattice T) (hu0 : ∀ x ∈ A, 0 < u x)
    (hv0 : ∀ t ∈ T, 0 < v t) (hu : StrictMonoOn u A) (hv : StrictMonoOn v T)
    (hus : StrictSupermodularOn u A) (hvs : StrictSupermodularOn v T) :
    StrictSupermodularOn (fun p : α × τ => u p.1 * v p.2) (A ×ˢ T) := by
  refine theorem_2_6_2_prod_strict (f := fun x t => u x * v t) hA hT ?_ (fun t ht => ?_)
    fun x hx => ?_
  · intro x y s t hxy hst h1 h2 h3 _
    have h4 := mul_pos (sub_pos.2 (hu h1.1 h2.1 hxy)) (sub_pos.2 (hv h1.2 h3.2 hst))
    dsimp only
    linarith
  · intro x hx y hy h1 h2
    have h3 := mul_lt_mul_of_pos_right (hus hx hy h1 h2) (hv0 t ht)
    dsimp only
    linarith
  · intro s hs t ht h1 h2
    have h3 := mul_lt_mul_of_pos_left (hvs hs ht h1 h2) (hu0 x hx)
    dsimp only
    linarith

/-- Such a product is strictly increasing. -/
theorem mul_strictMonoOn {α τ : Type*} [PartialOrder α] [PartialOrder τ] {u : α → ℝ} {v : τ → ℝ}
    {A : Set α} {T : Set τ} (hu0 : ∀ x ∈ A, 0 < u x) (hv0 : ∀ t ∈ T, 0 < v t)
    (hu : StrictMonoOn u A) (hv : StrictMonoOn v T) :
    StrictMonoOn (fun p : α × τ => u p.1 * v p.2) (A ×ˢ T) := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy hxy
  rcases Prod.lt_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_lt_mul (hu hx.1 hy.1 h1) (hv.monotoneOn hx.2 hy.2 h2) (hv0 s hx.2) (hu0 y hy.1).le
  · exact mul_lt_mul' (hu.monotoneOn hx.1 hy.1 h1) (hv hx.2 hy.2 h2) (hv0 s hx.2).le (hu0 y hy.1)

/-- The profit function `(∏ᵢ xᵢ) j` of firms `j = 1, …, m` with a Cobb-Douglas technology and
efficiency `j`. -/
def cobbDouglasProfit {ι : Type*} [Fintype ι] {m : ℕ} (x : ι → ℝ) (j : Fin m) : ℝ :=
  (∏ i, x i) * ((j : ℝ) + 1)

/-- The efficiencies of the firms are strictly increasing. -/
theorem efficiency_strictMono {m : ℕ} : StrictMono fun j : Fin m => (j : ℝ) + 1 := fun j k h => by
  have h1 : (j : ℝ) < k := by exact_mod_cast h
  dsimp only
  linarith

/-- With positive qualities `cobbDouglasProfit` is strictly supermodular in `(x, j)`. -/
theorem cobbDouglasProfit_strict {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, ∀ z ∈ X i, 0 < z) :
    StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => cobbDouglasProfit p.1 p.2)
      (qualityBox X ×ˢ Set.univ) := by
  have h1 : qualityBox X ⊆ {x | ∀ i, 0 < x i} := fun x hx i => hX i _ (mem_qualityBox.1 hx i)
  exact mul_strictSupermodularOn (T := (Set.univ : Set (Fin m))) (qualityBox_isSublattice X)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    (fun x hx => Finset.prod_pos fun i _ => h1 hx i) (fun j _ => by positivity)
    (prod_strictMonoOn.mono h1) (efficiency_strictMono.strictMonoOn _)
    (prod_strictSupermodularOn.mono h1) (strictSupermodularOn_of_linearOrder _ _)

/-- An instance of Theorem 3.2.1: the loose labour market `{1, 1, 2, 2}` with two firms and
`cobbDouglasProfit`. -/
theorem matching_instance_3_2_1 :
    IsLoose 2 (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) ∧
      (∀ i, 2 ≤ ((fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) i).card) ∧
      SupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => cobbDouglasProfit p.1 p.2)
        (qualityBox (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ)) ×ˢ Set.univ) := by
  refine ⟨matching_markets_instance.2.1.1, fun i => by simp,
    (cobbDouglasProfit_strict fun i z hz => ?_).supermodularOn⟩
  rcases (by simpa using hz : z = 1 ∨ z = 2) with rfl | rfl <;> norm_num

/-- An instance of Theorem 3.2.2: with `cobbDouglasProfit` before wages the sets of optimal hiring
decisions are increasing in the firm for all wage functions. -/
theorem matching_instance_3_2_2 (w : Fin 2 → ℝ → ℝ) :
    IncreasingCorrOn (hiringDecisions (m := 2) (fun _ : Fin 2 => ({1, 1, 2, 2} : Multiset ℝ))
      fun x j => cobbDouglasProfit x j + ∑ i, w i (x i)) Set.univ :=
  claim_3_2_wages_iff.1 matching_instance_3_2_1.2.2 w

/-- The increasing matching of `twoWorkers`. -/
theorem twoWorkers_increasing :
    IsIncreasingMatching twoWorkers (fun j _ => ![1, 2] j : Fin 2 → Fin 2 → ℝ) := by
  refine ⟨fun i => ?_, Fin.monotone_iff_le_succ.2 fun j => ?_⟩
  · rw [Fin.univ_val_map]
    exact le_refl ({1, 2} : Multiset ℝ)
  · fin_cases j
    intro _
    norm_num

/-- An instance of Theorems 3.2.3-3.2.5: for `twoWorkers`, two firms and `cobbDouglasProfit` the
hypotheses hold, and the only optimal matching gives the two better workers to the second firm. -/
theorem matching_instance_3_2_5 :
    StrictSupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => cobbDouglasProfit p.1 p.2)
        (qualityBox twoWorkers ×ˢ Set.univ) ∧
      optimalMatchings twoWorkers cobbDouglasProfit =
        {(fun j _ => ![1, 2] j : Fin 2 → Fin 2 → ℝ)} := by
  have h1 := cobbDouglasProfit_strict (m := 2) twoWorkers_pos
  refine ⟨h1, Set.ext fun x => ?_⟩
  rw [claim_3_2_tight_optimal_iff_increasing twoWorkers_tight h1, Set.mem_singleton_iff]
  constructor
  · exact fun hx => (claim_3_2_tight_increasing_unique twoWorkers_tight).unique hx
      twoWorkers_increasing
  · rintro rfl
    exact twoWorkers_increasing

/-- An instance of Theorems 3.2.6 and 3.2.7: two operational decisions with levels `1` and `2`, and
the profit `(∏ₖ zₖ) (∏ᵢ xᵢ) j`. -/
theorem matching_instance_3_2_7 :
    ∃ (Sx : (Fin 2 → ℝ) → Fin 2 → Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsOperationalProfit twoWorkers Sx (fun z x j => (∏ k, z k) * cobbDouglasProfit x j) f ∧
      IsSublattice (operationalSet twoWorkers Sx) ∧
      StrictSupermodularOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × Fin 2 =>
        (∏ k, p.1 k) * cobbDouglasProfit p.2.1 p.2.2) (operationalSet twoWorkers Sx) := by
  have hb := qualityBox_isSublattice twoWorkers
  have h1 : qualityBox twoWorkers ⊆ {x | ∀ i, 0 < x i} := fun x hx i =>
    twoWorkers_pos i _ (mem_qualityBox.1 hx i)
  have hne : (qualityBox twoWorkers).Nonempty :=
    ⟨fun _ => 1, mem_qualityBox.2 fun _ => by simp [twoWorkers]⟩
  obtain ⟨f, hf⟩ := operationalProfit_exists (X := twoWorkers) (m := 2)
    (Sx := fun _ _ => qualityBox twoWorkers)
    (g := fun z x j => (∏ k, z k) * cobbDouglasProfit x j)
    fun x _ j => maximizers_nonempty_of_finite (qualityBox_finite _) hne
  have hS : operationalSet twoWorkers (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => qualityBox twoWorkers) =
      qualityBox twoWorkers ×ˢ (qualityBox twoWorkers ×ˢ Set.univ) := by
    ext p
    exact ⟨fun h => ⟨h.2, h.1, trivial⟩, fun h => ⟨h.2.1, h.1⟩⟩
  have h2 : IsSublattice (qualityBox twoWorkers ×ˢ (Set.univ : Set (Fin 2))) :=
    ⟨fun p hp q hq => ⟨hb.supClosed hp.1 hq.1, trivial⟩,
      fun p hp q hq => ⟨hb.infClosed hp.1 hq.1, trivial⟩⟩
  have h0 : ∀ x ∈ qualityBox twoWorkers, 0 < ∏ i, x i := fun x hx =>
    Finset.prod_pos fun i _ => h1 hx i
  refine ⟨_, f, hf, ?_, ?_⟩
  · rw [hS]
    exact ⟨fun p hp q hq => ⟨hb.supClosed hp.1 hq.1, h2.supClosed hp.2 hq.2⟩,
      fun p hp q hq => ⟨hb.infClosed hp.1 hq.1, h2.infClosed hp.2 hq.2⟩⟩
  · rw [hS]
    exact mul_strictSupermodularOn (v := fun p : (Fin 2 → ℝ) × Fin 2 => cobbDouglasProfit p.1 p.2)
      hb h2 h0 (fun p hp => mul_pos (h0 _ hp.1) (by positivity)) (prod_strictMonoOn.mono h1)
      (mul_strictMonoOn h0 (fun j _ => by positivity) (prod_strictMonoOn.mono h1)
        (efficiency_strictMono.strictMonoOn _))
      (prod_strictSupermodularOn.mono h1) (cobbDouglasProfit_strict twoWorkers_pos)

/-! ### Counterexamples -/

/-- The matching of `twoWorkers` in which each firm has one good worker. -/
theorem twoWorkers_mixed :
    IsMatching twoWorkers (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) := by
  intro i
  rw [Fin.univ_val_map]
  fin_cases i
  · exact le_refl ({1, 2} : Multiset ℝ)
  · exact (Multiset.cons_swap (2 : ℝ) 1 0).le

/-- The two vectors of `twoWorkers_mixed` are unordered. -/
theorem twoWorkers_mixed_not_ordered :
    ¬IsOrderedMatching twoWorkers (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) := by
  rintro ⟨-, h⟩
  rcases h 0 1 (by decide) with h1 | h1
  · have h2 := h1 1
    norm_num at h2
  · have h2 := h1 0
    norm_num at h2

/-- Theorem 3.2.4 needs strict supermodularity in `x`: with a constant profit function, which is
supermodular in `(x, j)`, a matching that is not ordered is optimal, also in a tight labour
market. -/
theorem claim_3_2_strict_needed_for_ordered :
    ∃ (X : Fin 2 → Multiset ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      IsTight 2 X ∧ SupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => f p.1 p.2)
        (qualityBox X ×ˢ Set.univ) ∧ x ∈ optimalMatchings X f ∧ ¬IsOrderedMatching X x :=
  ⟨twoWorkers, fun _ _ => 0, ![![1, 2], ![2, 1]], twoWorkers_tight, fun _ _ _ _ => by simp,
    ⟨twoWorkers_mixed, fun _ _ => by simp [totalProfit]⟩, twoWorkers_mixed_not_ordered⟩

/-- Theorem 3.2.5 needs strict supermodularity in `(x, j)`: under the hypotheses of Theorem 3.2.4,
here with homogeneous firms and the profit `x₁ x₂`, an optimal matching is ordered but need not be
increasing. -/
theorem claim_3_2_strict_needed_for_increasing :
    ∃ (X : Fin 2 → Multiset ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      IsTight 2 X ∧ SupermodularOn (fun p : (Fin 2 → ℝ) × Fin 2 => f p.1 p.2)
        (qualityBox X ×ˢ Set.univ) ∧ (∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) ∧
      x ∈ optimalMatchings X f ∧ IsOrderedMatching X x ∧ ¬IsIncreasingMatching X x := by
  have h1 : ∀ _ : Fin 2, StrictSupermodularOn (fun x : Fin 2 → ℝ => ∏ i, x i)
      (qualityBox twoWorkers) := fun _ => prod_strictSupermodularOn.mono fun x hx i =>
    twoWorkers_pos i _ (mem_qualityBox.1 hx i)
  have hh : HomogeneousOn (fun (x : Fin 2 → ℝ) (_ : Fin 2) => ∏ i, x i) (qualityBox twoWorkers) :=
    fun _ _ _ _ => rfl
  have h2 := (claim_3_2_tight_ordered_iff twoWorkers_tight twoWorkers_increasing).2
    ⟨Equiv.swap 0 1, rfl⟩
  refine ⟨twoWorkers, fun x _ => ∏ i, x i, _, twoWorkers_tight,
    hh.supermodularOn (qualityBox_isSublattice _) fun j => (h1 j).supermodularOn, h1,
    claim_3_2_lin_ordered_optimal twoWorkers_tight hh (fun j => (h1 j).supermodularOn) h2, h2,
    fun h => ?_⟩
  have h3 := h.2 (Fin.zero_le 1) 0
  norm_num at h3

/-- Without supermodularity there may be no increasing, and no ordered, optimal matching: for
homogeneous firms with the submodular profit `-x₁ x₂` and `twoWorkers` no optimal matching is
ordered. -/
theorem claim_3_2_supermodular_needed :
    ∃ (X : Fin 2 → Multiset ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ), IsTight 2 X ∧
      HomogeneousOn f (qualityBox X) ∧ (optimalMatchings X f).Nonempty ∧
        ∀ x ∈ optimalMatchings X f, ¬IsOrderedMatching X x := by
  have hh : HomogeneousOn (fun (x : Fin 2 → ℝ) (_ : Fin 2) => -(x 0 * x 1))
      (qualityBox twoWorkers) := fun _ _ _ _ => rfl
  refine ⟨twoWorkers, _, twoWorkers_tight, hh,
    claim_3_2_optimal_exists twoWorkers_tight.le_card _, fun x hx ho => ?_⟩
  obtain ⟨σ, rfl⟩ := (claim_3_2_tight_ordered_iff twoWorkers_tight twoWorkers_increasing).1 ho
  have h1 := hx.2 _ twoWorkers_mixed
  rw [hh.totalProfit_perm twoWorkers_increasing.1.mem_box σ] at h1
  norm_num [totalProfit, Fin.sum_univ_two] at h1

/-- The second part of Theorem 3.2.3 needs a tight labour market: with one firm, one type of
workers, the qualities `1` and `2` and the profit `x`, hiring the worse worker is an increasing
matching that is not optimal. -/
theorem claim_3_2_tight_needed :
    ∃ (X : Fin 1 → Multiset ℝ) (f : (Fin 1 → ℝ) → Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      (∀ i, 1 ≤ (X i).card) ∧ SupermodularOn (fun p : (Fin 1 → ℝ) × Fin 1 => f p.1 p.2)
        (qualityBox X ×ˢ Set.univ) ∧ IsIncreasingMatching X x ∧ x ∉ optimalMatchings X f := by
  refine ⟨fun _ => {1, 2}, fun x _ => x 0, fun _ _ => 1, fun _ => by simp, ?_,
    ⟨fun i => by simp, fun _ _ _ => le_rfl⟩, fun h => ?_⟩
  · rintro ⟨x, s⟩ _ ⟨y, t⟩ _
    have h1 := min_add_max (x 0) (y 0)
    have h2 : (x ⊔ y) 0 = max (x 0) (y 0) := rfl
    have h3 : (x ⊓ y) 0 = min (x 0) (y 0) := rfl
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, h2, h3]
    linarith
  · have h1 := h.2 (fun _ _ => 2) fun i => by simp
    norm_num [totalProfit] at h1

/-- The book says (p. 102) that the supermodularity of `g z x j` in `(z, x, j)` on the sublattice
`S` is equivalent to complementarities between each pair of components of `(z, x, j)`. This needs a
product set, as in `claim_3_2_operational_complementarity_iff`. If firm `j` with the worker `x` can
only choose `z = x`, no two components of `(z, x, j)` can vary with the third fixed unless one of
them is constant, so all pairs have increasing differences for every `g`, but `g z x j = -z j` is
not supermodular on `S`. -/
theorem claim_3_2_operational_complementarity_printed_false :
    ∃ (X : Fin 1 → Multiset ℝ) (Sx : (Fin 1 → ℝ) → Fin 2 → Set (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (f : (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsOperationalProfit X Sx g f ∧ IsSublattice (operationalSet X Sx) ∧
      (∀ j, IncreasingDiffOn (fun z x => g z x j) {p | (p.1, p.2, j) ∈ operationalSet X Sx}) ∧
      (∀ x, IncreasingDiffOn (fun z j => g z x j) {p | (p.1, x, p.2) ∈ operationalSet X Sx}) ∧
      (∀ z, IncreasingDiffOn (fun x j => g z x j) {p | (z, p.1, p.2) ∈ operationalSet X Sx}) ∧
      ¬SupermodularOn (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × Fin 2 => g p.1 p.2.1 p.2.2)
        (operationalSet X Sx) := by
  have hb := qualityBox_isSublattice fun _ : Fin 1 => ({1, 2} : Multiset ℝ)
  refine ⟨fun _ => {1, 2}, fun x _ => {x}, fun z _ j => -(z 0 * (j : ℝ)),
    fun x j => -(x 0 * (j : ℝ)), fun x _ j => by simp, ⟨?_, ?_⟩, ?_, ?_, ?_, fun h => ?_⟩
  · rintro ⟨z, x, s⟩ ⟨h1, h2⟩ ⟨z', y, t⟩ ⟨h3, h4⟩
    obtain rfl : z = x := h2
    obtain rfl : z' = y := h4
    exact ⟨hb.supClosed h1 h3, rfl⟩
  · rintro ⟨z, x, s⟩ ⟨h1, h2⟩ ⟨z', y, t⟩ ⟨h3, h4⟩
    obtain rfl : z = x := h2
    obtain rfl : z' = y := h4
    exact ⟨hb.infClosed h1 h3, rfl⟩
  · intro j z z' x x' _ _ h1 h2 _ _
    obtain rfl : z = x := h1.2
    obtain rfl : z' = z := h2.2
    exact le_rfl
  · intro x z z' s t _ _ h1 h2 _ _
    obtain rfl : z = x := h1.2
    obtain rfl : z' = z := h2.2
    exact le_rfl
  · intro z x x' s t _ _ h1 h2 _ _
    exact le_rfl
  · have h1 := @h (fun _ => 2, fun _ => 2, 0) ⟨mem_qualityBox.2 fun _ => by simp, rfl⟩
      (fun _ => 1, fun _ => 1, 1) ⟨mem_qualityBox.2 fun _ => by simp, rfl⟩
    have h2 : ((fun _ => 2) ⊔ fun _ => 1 : Fin 1 → ℝ) 0 = 2 := by
      norm_num [Pi.sup_apply]
    have h3 : ((0 : Fin 2) ⊔ 1) = 1 := rfl
    have h4 : ((0 : Fin 2) ⊓ 1) = 0 := rfl
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, h2, h3, h4] at h1
    norm_num at h1

end Topkis.MatchingFirm
