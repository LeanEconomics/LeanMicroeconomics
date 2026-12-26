/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.StrongRationalization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Revealed preference graphs

Chambers and Echenique, *Revealed Preference Theory*, §3.3, pp. 53-54: the revealed preference graph
of a dataset, Theorem 3.17 (every order pair with a reflexive and an irreflexive member is the graph
of some dataset) and Theorem 3.18 (two graphs that arise in a given consumption space).

Theorem 3.18 is printed for an arbitrary `X ⊆ ℝⁿ₊` with `n ≥ 2`. It fails when `X` is a ray
(`theorem_3_18_printed_false`). It holds whenever `X` has an interior point
(`theorem_3_18_interior`), in particular for `ℝⁿ₊` (`theorem_3_18`). The bundles are
placed on a parabola near the interior point. The constructions of the book, on the unit sphere and
on `∏ xᵢ ≥ 1`, are `claim_3_3_sphere` and `claim_3_3_product`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The weak member of the **revealed preference graph** (Chambers-Echenique, p. 53). -/
def Dataset.GraphWeak (D : Dataset κ X) (i j : κ) : Prop := D.p i ⬝ᵥ D.x j ≤ D.p i ⬝ᵥ D.x i

/-- The strict member of the revealed preference graph (p. 53). -/
def Dataset.GraphStrict (D : Dataset κ X) (i j : κ) : Prop := D.p i ⬝ᵥ D.x j < D.p i ⬝ᵥ D.x i

/-- Every revealed preference graph is an order pair with a reflexive and an irreflexive member: the
converse of Theorem 3.17. -/
theorem claim_3_3_graph_orderPair (D : Dataset κ X) :
    IsOrderPair D.GraphWeak D.GraphStrict ∧ ReflexiveRel D.GraphWeak ∧
      IrreflexiveRel D.GraphStrict :=
  ⟨fun _ _ h => le_of_lt h, fun _ => le_rfl, fun _ h => lt_irrefl _ h⟩

omit [Fintype ι] in
/-- **Theorem 3.17** (Chambers-Echenique, p. 53): every order pair on a finite set with a reflexive
first and an irreflexive second member is the revealed preference graph of a dataset, with one good
for each observation and the nonnegative orthant as consumption space. -/
theorem theorem_3_17 [Fintype κ] {W P : κ → κ → Prop} (hop : IsOrderPair W P)
    (hW : ReflexiveRel W) (hP : IrreflexiveRel P) :
    ∃ D : Dataset κ (Set.Ici (0 : κ → ℝ)),
      (∀ i j, D.GraphWeak i j ↔ W i j) ∧ ∀ i j, D.GraphStrict i j ↔ P i j := by
  classical
  let D : Dataset κ (Set.Ici (0 : κ → ℝ)) :=
    { x := fun i => Pi.single i 1
      p := fun i j => if P i j then 1 / 2 else if W i j then 1 else 2
      mem := fun i => Set.mem_Ici.2 (Pi.single_nonneg.2 zero_le_one)
      price_pos := fun i j => by split_ifs <;> norm_num }
  have hx : ∀ i j, D.p i ⬝ᵥ D.x j = if P i j then 1 / 2 else if W i j then 1 else 2 := fun i j => by
    simp only [D, dotProduct_single, mul_one]
  have hi : ∀ i, D.p i ⬝ᵥ D.x i = 1 := fun i => by
    rw [hx]
    simp only [hP i, hW i, ↓reduceIte]
  refine ⟨D, fun i j => ?_, fun i j => ?_⟩
  · rw [Dataset.GraphWeak, hi, hx]
    by_cases h1 : P i j
    · simp only [h1, hop i j h1, ↓reduceIte]
      norm_num
    · by_cases h2 : W i j <;> simp [h1, h2]
  · rw [Dataset.GraphStrict, hi, hx]
    by_cases h1 : P i j
    · simp only [h1, ↓reduceIte]
      norm_num
    · by_cases h2 : W i j <;> simp [h1, h2]

/-! ### Theorem 3.18 -/

/-- The construction for both parts of Theorem 3.18: near an interior point of `X` the bundles are
placed on a parabola, scaled by `c r` with `r > 0`, and the prices are normal to it. -/
theorem graph_parabola [Finite κ] {a : ι → ℝ} (ha : a ∈ interior X) {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    (c : ℝ) : ∃ (D : Dataset κ X) (r : ℝ) (s : κ → ℝ), 0 < r ∧ Function.Injective s ∧
      ∀ k l, D.p k ⬝ᵥ D.x k - D.p k ⬝ᵥ D.x l = c * r * (s k - s l) ^ 2 := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let s : κ → ℝ := fun k => ((e k : ℕ) : ℝ) + 1
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs : Function.Injective s := fun k l h => by
    simp only [s, add_left_inj, Nat.cast_inj] at h
    exact e.injective (Fin.ext h)
  let v : κ → ι → ℝ := fun k => s k • Pi.single i₀ 1 - s k ^ 2 • Pi.single i₁ 1
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, (∀ k, a + (c * r) • v k ∈ X) ∧ 0 < r := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, a + (c * r) • v k ∈ X := by
      refine eventually_all.2 fun k => ?_
      have hc : Continuous fun r : ℝ => a + (c * r) • v k := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds ((hc.tendsto 0).eventually
        (by simpa using mem_interior_iff_mem_nhds.1 ha))
    exact (h.and self_mem_nhdsWithin).exists
  refine ⟨⟨fun k => a + (c * r) • v k, fun k i => if i = i₀ then 2 * s k else 1, hr,
    fun k i => ?_⟩, r, s, hr0, hs, fun k l => ?_⟩
  · split_ifs
    · linarith [hs0 k]
    · exact one_pos
  · have hv : ∀ l, (fun i => if i = i₀ then 2 * s k else 1) ⬝ᵥ v l = 2 * s k * s l - s l ^ 2 := by
      intro l
      simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, h01.symm, ↓reduceIte,
        smul_eq_mul, mul_one]
      ring
    simp only [dotProduct_add, dotProduct_smul, hv, smul_eq_mul]
    ring

/-- **Theorem 3.18** (Chambers-Echenique, p. 54) for a consumption space in at least two goods with
an interior point: for finitely many observations (I) some dataset has every observation strictly
revealed preferred to every other one, and (II) some dataset has no comparisons between different
observations. -/
theorem theorem_3_18_interior [Finite κ] [Nontrivial ι] (hX : (interior X).Nonempty) :
    (∃ D : Dataset κ X, (∀ i j, D.GraphWeak i j ↔ i = j ∨ i ≠ j) ∧
      ∀ i j, D.GraphStrict i j ↔ i ≠ j) ∧
    ∃ D : Dataset κ X, (∀ i j, D.GraphWeak i j ↔ i = j) ∧ ∀ i j, ¬ D.GraphStrict i j := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne ι
  constructor
  · obtain ⟨D, r, s, hr, hs, h⟩ := graph_parabola (κ := κ) ha h01 1
    have hlt : ∀ i j, i ≠ j → D.GraphStrict i j := by
      intro i j hij
      have h1 := h i j
      have h2 : 0 < 1 * r * (s i - s j) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.2 (hs.ne hij)))
      exact sub_pos.1 (h1 ▸ h2)
    refine ⟨D, fun i j => iff_of_true ?_ (em _), fun i j => ⟨fun hij he => ?_, hlt i j⟩⟩
    · rcases eq_or_ne i j with rfl | hij
      · exact le_refl (D.p i ⬝ᵥ D.x i)
      · exact le_of_lt (hlt i j hij)
    · subst he
      exact lt_irrefl _ hij
  · obtain ⟨D, r, s, hr, hs, h⟩ := graph_parabola (κ := κ) ha h01 (-1)
    have hlt : ∀ i j, i ≠ j → D.p i ⬝ᵥ D.x i < D.p i ⬝ᵥ D.x j := by
      intro i j hij
      have h1 := h i j
      have h2 := mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.2 (hs.ne hij)))
      linarith
    refine ⟨D, fun i j => ⟨fun hij => ?_, ?_⟩, fun i j hij => ?_⟩
    · by_contra hne
      exact absurd (hlt i j hne) (not_lt.2 hij)
    · rintro rfl
      exact le_refl (D.p i ⬝ᵥ D.x i)
    · rcases eq_or_ne i j with rfl | hne
      · exact lt_irrefl _ hij
      · exact lt_asymm hij (hlt i j hne)

omit [Fintype ι] in
theorem graph_orthant_interior [Finite ι] : (interior (Set.Ici (0 : ι → ℝ))).Nonempty := by
  refine ⟨fun _ => 1, mem_interior_iff_mem_nhds.2 ?_⟩
  exact Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : ι => Set.Ioi (0 : ℝ))
    Set.finite_univ fun i _ => Ioi_mem_nhds one_pos) fun y hy => fun i => le_of_lt (hy i trivial)

/-- **Theorem 3.18** (Chambers-Echenique, p. 54), corrected: for `n ≥ 2` goods and any number `K` of
observations, both order pairs are revealed preference graphs of datasets in `ℝⁿ₊`. -/
theorem theorem_3_18 {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    (∃ D : Dataset (Fin K) (Set.Ici (0 : Fin n → ℝ)),
      (∀ i j, D.GraphWeak i j ↔ i = j ∨ i ≠ j) ∧ ∀ i j, D.GraphStrict i j ↔ i ≠ j) ∧
    ∃ D : Dataset (Fin K) (Set.Ici (0 : Fin n → ℝ)),
      (∀ i j, D.GraphWeak i j ↔ i = j) ∧ ∀ i j, ¬ D.GraphStrict i j := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact theorem_3_18_interior graph_orthant_interior

/-- **Theorem 3.18 is false as printed**: the ray `{(t, t) | t ≥ 0}` is a convex consumption space
in `ℝ²₊`, but neither order pair is the graph of two observations in it, because of two bundles on a
ray one is affordable whenever the other is. -/
theorem theorem_3_18_printed_false :
    ∃ X : Set (Fin 2 → ℝ), IsConsumptionSpace X ∧ Convex ℝ X ∧
      (¬ ∃ D : Dataset (Fin 2) X, (∀ i j, D.GraphWeak i j ↔ i = j ∨ i ≠ j) ∧
        ∀ i j, D.GraphStrict i j ↔ i ≠ j) ∧
      ¬ ∃ D : Dataset (Fin 2) X, (∀ i j, D.GraphWeak i j ↔ i = j) ∧
        ∀ i j, ¬ D.GraphStrict i j := by
  refine ⟨{y | 0 ≤ y 0 ∧ y 0 = y 1}, ⟨fun y hy i => ?_, fun y hy ε hε => ⟨ε / 2, by linarith,
    by linarith, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · fin_cases i
    · exact hy.1
    · exact hy.1.trans hy.2.le
  · simp only [Pi.add_apply]
    linarith [hy.1]
  · simp only [Pi.add_apply, hy.2]
  · rintro y ⟨h1, h2⟩ z ⟨h3, h4⟩ a b ha hb -
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h4]
  · rintro ⟨D, -, h⟩
    have h1 := (h 0 1).2 (by decide)
    have h2 := (h 1 0).2 (by decide)
    simp only [Dataset.GraphStrict, dotProduct, Fin.sum_univ_two, ← (D.mem 0).2,
      ← (D.mem 1).2, ← add_mul] at h1 h2
    have p0 := add_pos (D.price_pos 0 0) (D.price_pos 0 1)
    have p1 := add_pos (D.price_pos 1 0) (D.price_pos 1 1)
    exact lt_asymm (lt_of_mul_lt_mul_left h1 p0.le) (lt_of_mul_lt_mul_left h2 p1.le)
  · rintro ⟨D, h, -⟩
    have h1 := (h 0 1).not.2 (by decide)
    have h2 := (h 1 0).not.2 (by decide)
    simp only [Dataset.GraphWeak, dotProduct, Fin.sum_univ_two, ← (D.mem 0).2,
      ← (D.mem 1).2, ← add_mul, not_le] at h1 h2
    have p0 := add_pos (D.price_pos 0 0) (D.price_pos 0 1)
    have p1 := add_pos (D.price_pos 1 0) (D.price_pos 1 1)
    exact lt_asymm (lt_of_mul_lt_mul_left h1 p0.le) (lt_of_mul_lt_mul_left h2 p1.le)

/-! ### The constructions of the book -/

/-- The remark on p. 54 on sets other than the sphere: if the observed bundles are different and
each is the unique most expensive point of a set `S` at its prices, every observation is strictly
revealed preferred to every other one. -/
theorem claim_3_3_unique_maximizers (D : Dataset κ X) {S : Set (ι → ℝ)} (hS : ∀ k, D.x k ∈ S)
    (hinj : Function.Injective D.x)
    (hmax : ∀ k, ∀ y ∈ S, y ≠ D.x k → D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k) (i j : κ) :
    D.GraphStrict i j ↔ i ≠ j := by
  refine ⟨?_, fun hij => hmax i _ (hS j) (hinj.ne hij.symm)⟩
  rintro h rfl
  exact lt_irrefl _ h

/-- The dual remark: if the observed bundles are different and each is the unique cheapest point of
`S` at its prices, no two observations are comparable. -/
theorem claim_3_3_unique_minimizers (D : Dataset κ X) {S : Set (ι → ℝ)} (hS : ∀ k, D.x k ∈ S)
    (hinj : Function.Injective D.x)
    (hmin : ∀ k, ∀ y ∈ S, y ≠ D.x k → D.p k ⬝ᵥ D.x k < D.p k ⬝ᵥ y) (i j : κ) :
    (D.GraphWeak i j ↔ i = j) ∧ ¬ D.GraphStrict i j := by
  have h : i ≠ j → D.p i ⬝ᵥ D.x i < D.p i ⬝ᵥ D.x j := fun hij =>
    hmin i _ (hS j) (hinj.ne hij.symm)
  refine ⟨⟨fun hw => ?_, ?_⟩, fun hs => ?_⟩
  · by_contra hij
    exact absurd (h hij) (not_lt.2 hw)
  · rintro rfl
    exact le_refl (D.p i ⬝ᵥ D.x i)
  · rcases eq_or_ne i j with rfl | hij
    · exact lt_irrefl _ hs
    · exact lt_asymm hs (h hij)

/-- The first construction on p. 54: for pairwise non-collinear strictly positive prices the most
expensive points of the unit sphere are unique, nonnegative and pairwise different, and the dataset
has the graph (I). -/
theorem claim_3_3_sphere [Nonempty ι] (p : κ → ι → ℝ) (hp : ∀ k i, 0 < p k i)
    (hcol : ∀ k l, k ≠ l → ¬ ∃ c : ℝ, 0 < c ∧ p k = c • p l) :
    ∃ D : Dataset κ (Set.Ici (0 : ι → ℝ)), D.p = p ∧ (∀ k, D.x k ⬝ᵥ D.x k = 1) ∧
      (∀ k y, y ⬝ᵥ y = 1 → y ≠ D.x k → p k ⬝ᵥ y < p k ⬝ᵥ D.x k) ∧
      ∀ i j, D.GraphStrict i j ↔ i ≠ j := by
  have hpp : ∀ k, 0 < p k ⬝ᵥ p k := fun k =>
    Finset.sum_pos (fun i _ => mul_pos (hp k i) (hp k i)) Finset.univ_nonempty
  let N : κ → ℝ := fun k => √(p k ⬝ᵥ p k)
  have hN : ∀ k, 0 < N k := fun k => Real.sqrt_pos.2 (hpp k)
  have hN2 : ∀ k, N k * N k = p k ⬝ᵥ p k := fun k => Real.mul_self_sqrt (hpp k).le
  let D : Dataset κ (Set.Ici (0 : ι → ℝ)) :=
    { x := fun k => (N k)⁻¹ • p k
      p := p
      mem := fun k => Set.mem_Ici.2 fun i => (mul_pos (inv_pos.2 (hN k)) (hp k i)).le
      price_pos := hp }
  have hpx : ∀ k, p k = N k • D.x k := fun k => by
    simp only [D]
    rw [smul_smul, mul_inv_cancel₀ (hN k).ne', one_smul]
  have h1 : ∀ k, D.x k ⬝ᵥ D.x k = 1 := fun k => by
    simp only [D, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hN2]
    have := (hN k).ne'
    field_simp
  have hmax : ∀ k y, y ⬝ᵥ y = 1 → y ≠ D.x k → p k ⬝ᵥ y < p k ⬝ᵥ D.x k := by
    intro k y hy hne
    have h2 : 0 < (y - D.x k) ⬝ᵥ (y - D.x k) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.2 (sub_ne_zero.2 hi)⟩
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hy, h1, dotProduct_comm y] at h2
    have h3 : ∀ v, p k ⬝ᵥ v = N k * (D.x k ⬝ᵥ v) := fun v => by
      conv_lhs => rw [hpx k, smul_dotProduct, smul_eq_mul]
    rw [h3, h3, h1]
    exact mul_lt_mul_of_pos_left (by linarith) (hN k)
  have hinj : Function.Injective D.x := by
    intro k l hkl
    by_contra hne
    refine hcol k l hne ⟨N k * (N l)⁻¹, mul_pos (hN k) (inv_pos.2 (hN l)), ?_⟩
    rw [hpx k, hkl, mul_smul]
  exact ⟨D, rfl, h1, hmax, claim_3_3_unique_maximizers D (S := {y | y ⬝ᵥ y = 1}) h1 hinj hmax⟩

/-- The second construction on p. 54: for pairwise non-collinear strictly positive prices the
cheapest points of `{x ≥ 0 | ∏ xᵢ ≥ 1}` are unique and pairwise different, and the dataset has the
graph (II). -/
theorem claim_3_3_product [Nonempty ι] (p : κ → ι → ℝ) (hp : ∀ k i, 0 < p k i)
    (hcol : ∀ k l, k ≠ l → ¬ ∃ c : ℝ, 0 < c ∧ p k = c • p l) :
    ∃ D : Dataset κ (Set.Ici (0 : ι → ℝ)), D.p = p ∧ (∀ k, 1 ≤ ∏ i, D.x k i) ∧
      (∀ k y, 0 ≤ y → 1 ≤ ∏ i, y i → y ≠ D.x k → p k ⬝ᵥ D.x k < p k ⬝ᵥ y) ∧
      ∀ i j, (D.GraphWeak i j ↔ i = j) ∧ ¬ D.GraphStrict i j := by
  have hc : ∀ k, ∃ c : ℝ, 0 < c ∧ c ^ Fintype.card ι = ∏ i, p k i := fun k =>
    have h0 : 0 < ∏ i, p k i := Finset.prod_pos fun i _ => hp k i
    ⟨(∏ i, p k i) ^ ((Fintype.card ι : ℝ)⁻¹), Real.rpow_pos_of_pos h0 _,
      Real.rpow_inv_natCast_pow h0.le Fintype.card_ne_zero⟩
  choose c hc0 hc using hc
  let D : Dataset κ (Set.Ici (0 : ι → ℝ)) :=
    { x := fun k i => c k / p k i
      p := p
      mem := fun k => Set.mem_Ici.2 fun i => (div_pos (hc0 k) (hp k i)).le
      price_pos := hp }
  have hprod : ∀ k, ∏ i, D.x k i = 1 := fun k => by
    simp only [D]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hc k,
      div_self (Finset.prod_pos fun i _ => hp k i).ne']
  have hmin : ∀ k y, 0 ≤ y → 1 ≤ ∏ i, y i → y ≠ D.x k → p k ⬝ᵥ D.x k < p k ⬝ᵥ y := by
    intro k y hy h1 hne
    have hy0 : ∀ i, 0 < y i := by
      intro i
      refine lt_of_le_of_ne (hy i) fun h0 => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0.symm] at h1
      linarith
    let t : ι → ℝ := fun i => p k i * y i / c k
    have ht : ∀ i, 0 < t i := fun i => div_pos (mul_pos (hp k i) (hy0 i)) (hc0 k)
    have htp : 1 ≤ ∏ i, t i := by
      simp only [t]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, hc k, mul_div_cancel_left₀ _ (Finset.prod_pos fun i _ => hp k i).ne']
      exact h1
    have hlog : 0 ≤ ∑ i, Real.log (t i) := by
      rw [← Real.log_prod fun i _ => (ht i).ne']
      exact Real.log_nonneg htp
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have htj : t j ≠ 1 := by
      intro h
      refine hj ?_
      simp only [t, div_eq_one_iff_eq (hc0 k).ne'] at h
      simp only [D]
      rw [eq_div_iff (hp k j).ne', mul_comm]
      exact h
    have hsum : ∑ i, Real.log (t i) < ∑ i, (t i - 1) :=
      Finset.sum_lt_sum (fun i _ => Real.log_le_sub_one_of_pos (ht i))
        ⟨j, Finset.mem_univ j, Real.log_lt_sub_one_of_pos (ht j) htj⟩
    have h2 : p k ⬝ᵥ y - p k ⬝ᵥ D.x k = c k * ∑ i, (t i - 1) := by
      rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hp k i).ne'
      have := (hc0 k).ne'
      simp only [D, t]
      field_simp
    have h3 := mul_pos (hc0 k) (hlog.trans_lt hsum)
    linarith
  have hinj : Function.Injective D.x := by
    intro k l hkl
    by_contra hne
    refine hcol k l hne ⟨c k / c l, div_pos (hc0 k) (hc0 l), funext fun i => ?_⟩
    have h1 : c k / p k i = c l / p l i := congrFun hkl i
    have := (hp k i).ne'
    have := (hp l i).ne'
    have := (hc0 l).ne'
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp at h1 ⊢
    linarith
  exact ⟨D, rfl, fun k => (hprod k).ge, hmin,
    claim_3_3_unique_minimizers D (S := {y | 0 ≤ y ∧ 1 ≤ ∏ i, y i})
      (fun k => ⟨D.mem k, (hprod k).ge⟩) hinj fun k y hy => hmin k y hy.1 hy.2⟩

omit [Fintype ι] in
/-- With at least two goods there are arbitrarily many pairwise non-collinear strictly positive
price vectors, as the two constructions need. -/
theorem graph_noncollinear_prices [Nontrivial ι] (K : ℕ) :
    ∃ p : Fin K → ι → ℝ, (∀ k i, 0 < p k i) ∧
      ∀ k l, k ≠ l → ¬ ∃ c : ℝ, 0 < c ∧ p k = c • p l := by
  classical
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne ι
  refine ⟨fun k i => if i = i₀ then ((k : ℕ) : ℝ) + 1 else 1, fun k i => ?_, ?_⟩
  · simp only
    split_ifs <;> positivity
  · rintro k l hkl ⟨c, -, hc⟩
    have h1 := congrFun hc i₁
    have h0 := congrFun hc i₀
    simp only [h01.symm, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_one] at h0 h1
    rw [← h1, one_mul, add_left_inj, Nat.cast_inj] at h0
    exact hkl (Fin.ext h0)

end CE.RationalDemand
