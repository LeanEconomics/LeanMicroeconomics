/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.QuasilinearRationalization

/-!
# Additive separability with a single observation

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (pp. 64-65): additively separable
preferences over consumption streams and Proposition 4.5, the test with one observation
(Browning).

A stream is a vector `z : τ × ι → ℝ` over a finite set `τ` of periods and a finite set `ι` of goods
per period; `period z t` is the bundle of period `t`.

* `concave_perturbation`: moving from a point in several directions at once; used for the
  necessity parts here and in Theorem 4.4.
* `proposition_4_5`: the data are additively separably rationalizable by a concave and strictly
  increasing utility iff `ρ(x) = ⋃_{t : x = x_t} {p_t}` is cyclically monotone.
* `claim_4_2_one_observation`, `claim_4_2_additive_testable`: general utility maximization is not
  testable with one observation, additive separability is.

Departures. The assumption `x ≫ 0` of Proposition 4.5 is not needed: necessity is proved by a
perturbation toward observed bundles instead of first-order conditions. The sums on p. 64 start at
`t = 1`, not at `t = 0`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- Moving from `x₀` toward the points `x j` with weights `w j ≥ 0` of total at most one keeps in a
convex set, and a concave function increases at least by the weighted sum of its increments. -/
theorem concave_perturbation {E σ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype σ] {S : Set E}
    {h : E → ℝ} (hh : ConcaveOn ℝ S h) {x₀ : E} (h0 : x₀ ∈ S) {x : σ → E} (hx : ∀ j, x j ∈ S)
    {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j ≤ 1) :
    x₀ + ∑ j, w j • (x j - x₀) ∈ S ∧
      h x₀ + ∑ j, w j * (h (x j) - h x₀) ≤ h (x₀ + ∑ j, w j • (x j - x₀)) := by
  let W : Option σ → ℝ := fun o => o.elim (1 - ∑ j, w j) w
  let Y : Option σ → E := fun o => o.elim x₀ x
  have hW : ∀ o ∈ Finset.univ, 0 ≤ W o := by
    rintro (- | j) -
    exacts [sub_nonneg.2 hw1, hw j]
  have hW1 : ∑ o, W o = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have hY : ∀ o ∈ Finset.univ, Y o ∈ S := by
    rintro (- | j) -
    exacts [h0, hx j]
  have e : ∑ o, W o • Y o = x₀ + ∑ j, w j • (x j - x₀) := by
    rw [Fintype.sum_option]
    simp only [W, Y, Option.elim_none, Option.elim_some, smul_sub, Finset.sum_sub_distrib,
      sub_smul, one_smul, Finset.sum_smul]
    abel
  have e' : ∑ o, W o • h (Y o) = h x₀ + ∑ j, w j * (h (x j) - h x₀) := by
    rw [Fintype.sum_option]
    simp only [W, Y, Option.elim_none, Option.elim_some, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, sub_mul, one_mul, Finset.sum_mul]
    ring
  rw [← e, ← e']
  exact ⟨hh.1.sum_mem hW hW1 hY, hh.le_map_sum hW hW1 hY⟩

variable {κ τ ι : Type*}

/-- The bundle consumed in period `t` in the stream `z`. -/
def period (z : τ × ι → ℝ) (t : τ) : ι → ℝ := fun i => z (t, i)

/-- The utility `∑_t u (z_t)` of a stream, p. 64. -/
def additiveUtility [Fintype τ] (u : (ι → ℝ) → ℝ) (z : τ × ι → ℝ) : ℝ := ∑ t, u (period z t)

/-- A preference over streams is **additively separable** (Chambers-Echenique, p. 64). -/
def AdditivelySeparable [Fintype τ] {X : Set (τ × ι → ℝ)} (R : X → X → Prop) : Prop :=
  ∃ u : (ι → ℝ) → ℝ, ∀ x y : X, R x y ↔
    additiveUtility u (y : τ × ι → ℝ) ≤ additiveUtility u (x : τ × ι → ℝ)

/-- The dataset is **additively separably rationalizable** by `u` (p. 64). -/
def AdditivelyRationalizes [Fintype τ] [Fintype ι] {X : Set (τ × ι → ℝ)} (u : (ι → ℝ) → ℝ)
    (D : Dataset κ X) : Prop := D.UtilityRationalizes (additiveUtility u)

/-- Additively separable rationalization in terms of preferences, as on p. 64. -/
theorem claim_4_2_additive_preference [Fintype τ] [Fintype ι] {X : Set (τ × ι → ℝ)}
    (D : Dataset κ X) :
    (∃ R : X → X → Prop, AdditivelySeparable R ∧ D.WeaklyRationalizes R) ↔
      ∃ u, AdditivelyRationalizes u D :=
  ⟨fun ⟨_, ⟨u, hu⟩, h⟩ => ⟨u, (Dataset.claim_3_1_utilityRationalizes_iff hu).2 h⟩,
    fun ⟨u, h⟩ => ⟨fun x y => additiveUtility u (y : τ × ι → ℝ) ≤
      additiveUtility u (x : τ × ι → ℝ), ⟨u, fun _ _ => Iff.rfl⟩,
      fun k y hy => h k y y.2 hy⟩⟩

theorem dotProduct_period [Fintype τ] [Fintype ι] (p z : τ × ι → ℝ) :
    p ⬝ᵥ z = ∑ t, period p t ⬝ᵥ period z t := by
  simp only [dotProduct, Fintype.sum_prod_type, period]

/-- Necessity in Proposition 4.5, without the assumption that `x` is strictly positive. -/
theorem cyclicallyMonotone_of_additive [Fintype τ] [Nonempty τ] [Fintype ι]
    (D : Dataset (Fin 1) {z : τ × ι → ℝ | 0 ≤ z}) {u : (ι → ℝ) → ℝ}
    (hu : ConcaveOn ℝ {x : ι → ℝ | 0 ≤ x} u) (hm : StrictMonoOn u {x : ι → ℝ | 0 ≤ x})
    (h : AdditivelyRationalizes u D) :
    CyclicallyMonotone {x : ι → ℝ | 0 ≤ x} (observedPrices (period (D.x 0)) (period (D.p 0))) := by
  intro n x z hx hz hn
  by_contra hS
  rw [not_le] at hS
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hS
    · exact h
  have hex : ∀ i, ∃ t, i < n → x i = period (D.x 0) t ∧ z i = period (D.p 0) t := fun i => by
    by_cases hi : i < n
    · obtain ⟨t, ht⟩ := hz i hi
      exact ⟨t, fun _ => ht⟩
    · exact ⟨Classical.arbitrary τ, fun h => absurd h hi⟩
  choose t ht using hex
  classical
  have hxS : ∀ i ≤ n, 0 ≤ x i := fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    · exact hx i h
    · rw [hn]
      exact hx 0 hn0
  have hD : ∀ s, 0 ≤ period (D.x 0) s := fun s i => D.mem 0 (s, i)
  let Y : Fin n → τ → ι → ℝ := fun i s => if t i = s then x (i + 1) else period (D.x 0) s
  have hY : ∀ s i, 0 ≤ Y i s := fun s i => by
    dsimp only [Y]
    split_ifs
    exacts [hxS _ i.2, hD s]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have key := fun s => concave_perturbation hu (hD s) (hY s) (w := fun _ => (n : ℝ)⁻¹)
    (fun _ => (inv_pos.2 hn').le) (by simp [hn'.ne'])
  let y : τ × ι → ℝ := fun q => (period (D.x 0) q.1 +
    ∑ i, (n : ℝ)⁻¹ • (Y i q.1 - period (D.x 0) q.1)) q.2
  have hyp : ∀ s, period y s = period (D.x 0) s +
      ∑ i, (n : ℝ)⁻¹ • (Y i s - period (D.x 0) s) := fun s => rfl
  have hy : y ∈ {z : τ × ι → ℝ | 0 ≤ z} := fun q => (key q.1).1 q.2
  have hsum : ∀ (F : τ → (ι → ℝ) → ℝ), (∀ s, F s (period (D.x 0) s) = 0) →
      ∑ s, ∑ i, F s (Y i s) = ∑ i ∈ Finset.range n, F (t i) (x (i + 1)) := by
    intro F hF
    rw [Finset.sum_comm, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (t i)]
    · simp [Y]
    · intro s _ hs
      simp only [Y, hs.symm, ↓reduceIte, hF]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hcost : D.p 0 ⬝ᵥ y < D.p 0 ⬝ᵥ D.x 0 := by
    have h1 : D.p 0 ⬝ᵥ y = D.p 0 ⬝ᵥ D.x 0 +
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i) := by
      rw [dotProduct_period, dotProduct_period (D.p 0) (D.x 0)]
      simp only [hyp, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum (fun s v => period (D.p 0) s ⬝ᵥ (v - period (D.x 0) s)) fun s => by simp]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := ht i (Finset.mem_range.1 hi)
      rw [← h1, ← h2]
    rw [h1]
    linarith [mul_neg_of_pos_of_neg (inv_pos.2 hn') hS]
  have hutil : additiveUtility u (D.x 0) ≤ additiveUtility u y := by
    have h1 : ∑ s, (u (period (D.x 0) s) + ∑ i, (n : ℝ)⁻¹ * (u (Y i s) - u (period (D.x 0) s)))
        = additiveUtility u (D.x 0) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum (fun s v => u v - u (period (D.x 0) s)) fun s => sub_self _]
      have : ∑ i ∈ Finset.range n, (u (x (i + 1)) - u (period (D.x 0) (t i))) = 0 := by
        rw [← sub_self (u (x 0))]
        nth_rewrite 1 [← hn]
        rw [← Finset.sum_range_sub fun i => u (x i)]
        exact Finset.sum_congr rfl fun i hi => by rw [(ht i (Finset.mem_range.1 hi)).1]
      rw [this, mul_zero, add_zero]
      rfl
    rw [← h1]
    exact Finset.sum_le_sum fun s _ => (key s).2
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp [dotProduct] at hcost
  obtain ⟨w, hw, hyw, hwp⟩ := exists_affordable_gt (isConsumptionSpace_nonneg (τ × ι)) hy hcost
  have h1 : additiveUtility u y < additiveUtility u w :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ =>
      hm (fun i => hy (s, i)) (fun i => hw (s, i)) (gt_of_strongLT fun i => hyw (s, i))
  exact (hutil.trans_lt h1).not_ge (h 0 w hw hwp.le)

/-- **Proposition 4.5** (Browning; Chambers-Echenique, p. 65). One observation `(x, p)` of a stream
over `T ≥ 1` periods is additively separably rationalizable by a concave and strictly increasing
utility iff the correspondence `ρ(x) = ⋃_{t : x = x_t} {p_t}` is cyclically monotone. The book
assumes `x ≫ 0`, which is not needed. -/
theorem proposition_4_5 [Fintype τ] [Nonempty τ] [Fintype ι]
    (D : Dataset (Fin 1) {z : τ × ι → ℝ | 0 ≤ z}) :
    (∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ {x : ι → ℝ | 0 ≤ x} u ∧
        StrictMonoOn u {x : ι → ℝ | 0 ≤ x} ∧ AdditivelyRationalizes u D) ↔
      CyclicallyMonotone {x : ι → ℝ | 0 ≤ x}
        (observedPrices (period (D.x 0)) (period (D.p 0))) := by
  refine ⟨fun ⟨u, hu, hm, h⟩ => cyclicallyMonotone_of_additive D hu hm h, fun h => ?_⟩
  let E : Dataset τ {x : ι → ℝ | 0 ≤ x} :=
    ⟨period (D.x 0), period (D.p 0), fun s i => D.mem 0 (s, i), fun s i => D.price_pos 0 (s, i)⟩
  obtain ⟨U, hU⟩ := (observedPrices_cyclicallyMonotone_iff E).1 h
  obtain ⟨u, -, h2, h3, h4, h5⟩ := exists_quasilinear_utility hU
  refine ⟨u, h3.subset (Set.subset_univ _) (convex_Ici 0), h2.strictMonoOn _, fun k y _ hp => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [dotProduct_period, dotProduct_period (D.p 0) (D.x 0)] at hp
  have h6 : ∀ s, u (period y s) ≤ u (period (D.x 0) s) +
      (period (D.p 0) s ⬝ᵥ period y s - period (D.p 0) s ⬝ᵥ period (D.x 0) s) := fun s => by
    have h7 := h5 s (period y s)
    rw [← h4, dotProduct_sub] at h7
    exact h7
  have h7 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h6 s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h7
  simp only [additiveUtility]
  linarith

/-- **General utility maximization is not testable with one observation** (Chambers-Echenique,
p. 65): any single observation is rationalized by a continuous, concave, strictly increasing
utility. -/
theorem claim_4_2_one_observation [Fintype ι] {X : Set (ι → ℝ)} (D : Dataset (Fin 1) X) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      D.UtilityRationalizes u := by
  refine ⟨fun x => D.p 0 ⬝ᵥ x, ?_, ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩,
    fun x y hxy => D.p_strictMono 0 hxy, fun k y _ hp => ?_⟩
  · simp only [dotProduct]
    fun_prop
  · simp only [dotProduct_add, dotProduct_smul]
    exact le_rfl
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hp

/-- **Additive separability is testable with one observation** (Chambers-Echenique, p. 65): with
two periods and one good, consumption `1` at price `1` and `2` at price `2` is not additively
separably rationalizable by any strictly increasing utility, concave or not. With the prices
exchanged it is, by a concave one. -/
theorem claim_4_2_additive_testable :
    (∃ D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z}, (∀ q, 0 < D.x 0 q) ∧
      ¬ ∃ u : (Fin 1 → ℝ) → ℝ, StrictMonoOn u {x : Fin 1 → ℝ | 0 ≤ x} ∧
        AdditivelyRationalizes u D) ∧
    ∃ D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z}, (∀ q, 0 < D.x 0 q) ∧
      ∃ u : (Fin 1 → ℝ) → ℝ, ConcaveOn ℝ {x : Fin 1 → ℝ | 0 ≤ x} u ∧
        StrictMonoOn u {x : Fin 1 → ℝ | 0 ≤ x} ∧ AdditivelyRationalizes u D := by
  have hv : ∀ a b : ℝ, 0 < a → 0 < b → ∀ q : Fin 2 × Fin 1, 0 < ![a, b] q.1 := by
    rintro a b ha hb ⟨s, i⟩
    fin_cases s
    exacts [ha, hb]
  constructor
  · let D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z} :=
      { x := fun _ q => ![1, 2] q.1
        p := fun _ q => ![1, 2] q.1
        mem := fun _ q => (hv 1 2 one_pos two_pos q).le
        price_pos := fun _ q => hv 1 2 one_pos two_pos q }
    refine ⟨D, hv 1 2 one_pos two_pos, ?_⟩
    rintro ⟨u, hm, h⟩
    have h1 := h 0 (fun q => ![3, 1] q.1) (fun q => (hv 3 1 three_pos one_pos q).le) (by
      simp only [D, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
        Finset.sum_singleton]
      norm_num)
    simp only [additiveUtility, Fin.sum_univ_two] at h1
    change u (fun _ => 3) + u (fun _ => 1) ≤ u (fun _ => 1) + u (fun _ => 2) at h1
    have h2 : u (fun _ => 2) < u fun _ => 3 := by
      refine hm (fun _ => zero_le_two) (fun _ => zero_le_three) (gt_of_strongLT fun _ => ?_)
      norm_num
    linarith
  · let D : Dataset (Fin 1) {z : Fin 2 × Fin 1 → ℝ | 0 ≤ z} :=
      { x := fun _ q => ![1, 2] q.1
        p := fun _ q => ![2, 1] q.1
        mem := fun _ q => (hv 1 2 one_pos two_pos q).le
        price_pos := fun _ q => hv 2 1 two_pos one_pos q }
    refine ⟨D, hv 1 2 one_pos two_pos, (proposition_4_5 D).2 ?_⟩
    let E : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
      ⟨period (D.x 0), period (D.p 0), fun s i => D.mem 0 (s, i),
        fun s i => D.price_pos 0 (s, i)⟩
    refine (observedPrices_cyclicallyMonotone_iff E).2 ⟨![0, 1], ?_⟩
    simp only [Fin.forall_fin_two, E, D, period, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, Pi.sub_apply]
    norm_num

end CE.DemandProduction
