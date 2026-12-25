/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.NonAtomicity
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact

/-!
# A non-atomic probability on all subsets of the natural numbers

Gilboa, Sections 11.4.1-11.4.2, pp. 152-154, uses finitely additive probabilities that are defined
on all subsets of `S` and non-atomic. The book does not show that they exist. Here `density A` is
the limit, along an ultrafilter that contains all cofinite sets, of the frequency of `A` among the
first `n` natural numbers.

* `density` is a finitely additive probability on all subsets of `ℕ` and it is non-atomic; a
  residue class modulo `m` has probability `1 / m`.
* It is not σ-additive: every single number has probability zero.
* A set `S` carries a non-atomic finitely additive probability on all its subsets iff `S` is
  infinite (`exists_nonAtomic_iff_infinite`).

The limit operator `ultraLim` is also used for the measure in Savage's theorem.
-/

namespace Gilboa.QualitativeProbability

open Filter Topology

variable {S : Type*}

/-! ### Limits along an ultrafilter -/

/-- The limit of a real sequence along a fixed ultrafilter finer than `atTop`. -/
noncomputable def ultraLim (f : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) f

/-- A bounded sequence converges to its `ultraLim` along the ultrafilter. -/
theorem tendsto_ultraLim {f : ℕ → ℝ} {a b : ℝ} (h : ∀ n, f n ∈ Set.Icc a b) :
    Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 (ultraLim f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map f) (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall h)))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

/-- If a sequence converges in the usual sense, `ultraLim` is its limit. -/
theorem ultraLim_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) : ultraLim f = x :=
  (h.mono_left Nat.hyperfilter_le_atTop).limUnder_eq

/-! ### Density -/

open Classical in
/-- The number of elements of `A` below `n`. -/
noncomputable def countBelow (A : Set ℕ) (n : ℕ) : ℕ := ((Finset.range n).filter (· ∈ A)).card

/-- The frequency of `A` among the first `n` natural numbers. -/
noncomputable def frequency (A : Set ℕ) (n : ℕ) : ℝ := countBelow A n / n

/-- The density of a set of natural numbers along the ultrafilter. -/
noncomputable def density (A : Set ℕ) : ℝ := ultraLim (frequency A)

theorem frequency_mem (A : Set ℕ) (n : ℕ) : frequency A n ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold frequency; positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)⟩
  have := Finset.card_filter_le (Finset.range n) (· ∈ A)
  rw [Finset.card_range] at this
  exact Nat.cast_le.2 (by unfold countBelow; convert this)

theorem tendsto_density (A : Set ℕ) :
    Tendsto (frequency A) (hyperfilter ℕ : Filter ℕ) (𝓝 (density A)) :=
  tendsto_ultraLim (frequency_mem A)

/-- **A finitely additive probability on all subsets of a countable set** (cf. Gilboa, p. 152). -/
theorem density_isFiniteProb : IsFiniteProb Set.univ density := by
  classical
  refine ⟨fun A _ => ge_of_tendsto' (tendsto_density A) fun n => (frequency_mem A n).1,
    fun A _ B _ hd => ?_, ?_⟩
  · refine tendsto_nhds_unique (tendsto_density (A ∪ B))
      (((tendsto_density A).add (tendsto_density B)).congr fun n => ?_)
    have : countBelow (A ∪ B) n = countBelow A n + countBelow B n := by
      unfold countBelow
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
        tauto
      · exact Finset.disjoint_left.2 fun x hx hy =>
          Set.disjoint_left.1 hd (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    unfold frequency
    rw [this]
    push_cast
    ring
  · refine ultraLim_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : countBelow Set.univ n = n := by simp [countBelow]
    unfold frequency
    rw [this, div_self (by positivity)]

/-- A residue class modulo `m` has density `1 / m`. -/
theorem density_residue {m r : ℕ} (hr : r < m) : density {k | k % m = r} = 1 / m := by
  classical
  have hm : 0 < m := by omega
  have hc : ∀ n, countBelow {k | k % m = r} n = n / m + if r < n % m then 1 else 0 := by
    intro n
    have := Nat.count_modEq_card (b := n) (v := r) hm
    rw [Nat.mod_eq_of_lt hr, Nat.count_eq_card_filter_range] at this
    rw [← this]
    unfold countBelow
    congr 1
    ext x
    simp [Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine ultraLim_eq ?_
  have h1 : Tendsto (fun n : ℕ => 1 / (m : ℝ) - 1 / n) atTop (𝓝 (1 / m)) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => 1 / (m : ℝ) + 1 / n) atTop (𝓝 (1 / m)) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiv : (m : ℝ) * (n / m : ℕ) + (n % m : ℕ) = n := by exact_mod_cast Nat.div_add_mod n m
    have hmod : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
    have hmod0 : (0 : ℝ) ≤ (n % m : ℕ) := Nat.cast_nonneg _
    unfold frequency
    rw [hc]
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hmr hnr]
    split_ifs <;> push_cast <;> nlinarith
  · rw [div_add_div _ _ hmr.ne' hnr.ne', div_le_div_iff₀ hnr (by positivity)]
    split_ifs with hlt
    · push_cast
      nlinarith
    · push_cast
      nlinarith

/-- A periodic set of natural numbers has as density the share of its elements in one period. -/
theorem density_periodic {A : Set ℕ} {m : ℕ} (hm : 0 < m) (hA : ∀ k, k ∈ A ↔ k % m ∈ A) :
    density A = countBelow A m / m := by
  classical
  have hU : A = ⋃ r ∈ (Finset.range m).filter (· ∈ A), {k | k % m = r} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      exists_eq_right']
    exact ⟨fun h => ⟨Nat.mod_lt k hm, (hA k).1 h⟩, fun h => (hA k).2 h.2⟩
  have h1 := density_isFiniteProb.biUnion isSetAlgebra_univ ((Finset.range m).filter (· ∈ A))
    (fun r => {k | k % m = r}) (fun _ _ => Set.mem_univ _) fun i _ j _ hij =>
      Set.disjoint_left.2 fun x hx hy => hij (hx.symm.trans hy)
  rw [← hU] at h1
  rw [h1, Finset.sum_congr rfl fun r hr =>
    density_residue (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rfl

/-- The residue classes modulo `m` partition the natural numbers. -/
theorem residue_isEventPartition {m : ℕ} (hm : 0 < m) :
    IsEventPartition fun r : Fin m => {k : ℕ | k % m = r} :=
  ⟨fun _ _ hij => Set.disjoint_left.2 fun _ hx hy => hij (Fin.ext (hx.symm.trans hy)),
    Set.eq_univ_of_forall fun k => Set.mem_iUnion.2 ⟨⟨k % m, Nat.mod_lt k hm⟩, rfl⟩⟩

/-- **Density is non-atomic** in the strongest of the three senses of Gilboa, p. 154: every set of
positive density has subsets of every proportion. -/
theorem density_isNonAtomic : IsNonAtomic Set.univ density := by
  rw [nonAtomic_iff_smallPartitions density_isFiniteProb isSigmaAlgebra_univ]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n + 1, _, fun _ => Set.mem_univ _, residue_isEventPartition n.succ_pos, fun r => ?_⟩
  rw [density_residue r.2]
  exact_mod_cast hn

/-! ### Which sets carry a non-atomic probability -/

/-- Under a non-atomic probability on all subsets every single state has probability zero. -/
theorem IsNonAtomic.singleton {μ : Set S → ℝ} (hn : IsNonAtomic Set.univ μ)
    (h : IsFiniteProb Set.univ μ) (s : S) : μ {s} = 0 := by
  by_contra h0
  have hp : 0 < μ {s} := lt_of_le_of_ne (h.nonneg _ (Set.mem_univ _)) (Ne.symm h0)
  obtain ⟨B, -, hB, he⟩ := hn {s} (Set.mem_univ _) hp (1 / 2) ⟨by norm_num, by norm_num⟩
  rcases Set.subset_singleton_iff_eq.1 hB with rfl | rfl
  · rw [h.empty isSetAlgebra_univ] at he
    linarith
  · linarith

/-- A finitely additive probability on all subsets need not be σ-additive: density is not, since
the natural numbers are a countable union of sets of density zero (cf. Gilboa, pp. 151-153). -/
theorem density_not_sigmaAdditive : ¬ SigmaAdditive Set.univ density := by
  intro h
  have h1 := h (fun n => {n}) (fun _ => Set.mem_univ _) fun i j hij =>
    Set.disjoint_singleton.2 hij
  simp only [density_isNonAtomic.singleton density_isFiniteProb, Set.iUnion_of_singleton,
    density_isFiniteProb.univ_eq] at h1
  exact zero_ne_one (hasSum_zero.unique h1)

/-- The image of a non-atomic probability under an injective map is one on the larger set. -/
theorem exists_nonAtomic_of_injective {T : Type*} {ν : Set T → ℝ} (h : IsFiniteProb Set.univ ν)
    (hn : IsNonAtomic Set.univ ν) {f : T → S} (hf : Function.Injective f) :
    IsFiniteProb Set.univ (fun A : Set S => ν (f ⁻¹' A)) ∧
      IsNonAtomic Set.univ fun A : Set S => ν (f ⁻¹' A) := by
  refine ⟨⟨fun A _ => h.nonneg _ (Set.mem_univ _), fun A _ B _ hd =>
    h.add _ (Set.mem_univ _) _ (Set.mem_univ _) (hd.preimage f), h.univ_eq⟩, ?_⟩
  intro A _ hp r hr
  obtain ⟨B, -, hB, he⟩ := hn _ (Set.mem_univ _) hp r hr
  refine ⟨f '' B, Set.mem_univ _, Set.image_subset_iff.2 hB, ?_⟩
  change ν (f ⁻¹' (f '' B)) = _
  rw [Set.preimage_image_eq B hf, he]

/-- **Existence.** All subsets of `S` can be given a finitely additive probability that is
non-atomic in the sense of the book exactly when `S` is infinite (cf. Gilboa, pp. 148-149, 154). -/
theorem exists_nonAtomic_iff_infinite :
    (∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ) ↔ Infinite S := by
  constructor
  · rintro ⟨μ, h, hn⟩
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    cases nonempty_fintype S
    have h1 := h.iUnion isSetAlgebra_univ (fun s : S => {s}) (fun _ => Set.mem_univ _)
      fun i j hij => Set.disjoint_singleton.2 hij
    simp only [hn.singleton h, Set.iUnion_of_singleton, h.univ_eq, Finset.sum_const_zero] at h1
    exact one_ne_zero h1
  · intro _
    exact ⟨_, exists_nonAtomic_of_injective density_isFiniteProb density_isNonAtomic
      (Infinite.natEmbedding S).injective⟩

end Gilboa.QualitativeProbability
