/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.CyclicMonotonicity
import CEDemandProduction.ProductionSets
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Unobserved factors of production

Chambers and Echenique, *Revealed Preference Theory*, §6.2.1 (pp. 91-93): partial production
datasets, Theorem 6.10, Corollary 6.11 for conically independent prices and Corollary 6.12 for equal
prices of the unobserved goods, with the use of the Birkhoff-von Neumann theorem.

The observed goods are indexed by `μ` and the unobserved ones by `ν`; production takes place in
`μ ⊕ ν → ℝ`. The prices of the unobserved goods, written with the letter pi in the book, are `q`.
Corollary 6.12 needs at least one unobserved good and holds for any number of observations.
-/

namespace CE.DemandProduction

open CE.Foundations

/-- A **partial production dataset** (Chambers-Echenique, p. 91): net production `y k` of the
observed goods, and strictly positive prices `p k` of the observed and `q k` of the unobserved
goods. -/
structure PartialData (κ μ ν : Type*) where
  /-- the observed net production vectors -/
  y : κ → μ → ℝ
  /-- the prices of the observed goods -/
  p : κ → μ → ℝ
  /-- the prices of the unobserved goods -/
  q : κ → ν → ℝ
  p_pos : ∀ k i, 0 < p k i
  q_pos : ∀ k i, 0 < q k i

/-- Vectors are **conically independent** if none is in the convex cone spanned by the others,
p. 92. -/
def ConicallyIndependent {κ ι : Type*} (q : κ → ι → ℝ) : Prop :=
  ∀ j, q j ∉ PointedCone.hull ℝ (q '' {k | k ≠ j})

namespace PartialData

variable {κ μ ν : Type*}

/-- The production dataset obtained by filling in the unobserved quantities `x`. -/
def complete (P : PartialData κ μ ν) (x : κ → ν → ℝ) : ProductionData κ (μ ⊕ ν) where
  y := fun k => Sum.elim (P.y k) (x k)
  p := fun k => Sum.elim (P.p k) (P.q k)
  price_pos := fun k i => by
    rcases i with i | i
    · exact P.p_pos k i
    · exact P.q_pos k i

variable [Fintype μ] [Fintype ν]

/-- A partial dataset is **rationalizable** if some unobserved quantities make it so, p. 91. -/
def Rationalizable (P : PartialData κ μ ν) : Prop := ∃ x, (P.complete x).Rationalizable

/-- By Theorem 6.4 the rationalizing production set can be taken closed, convex and comprehensive,
p. 91. -/
theorem claim_6_2_1_closed_convex (P : PartialData κ μ ν) :
    P.Rationalizable ↔
      ∃ x Y, IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧ (P.complete x).Rationalizes Y :=
  exists_congr fun x => (ProductionData.theorem_6_4 (P.complete x)).out 2 3

/-- Rationalizability is the solvability of the linear inequalities of p. 91. -/
theorem rationalizable_iff_solution (P : PartialData κ μ ν) :
    P.Rationalizable ↔
      ∃ x : κ → ν → ℝ, ∀ j k, P.p k ⬝ᵥ (P.y j - P.y k) ≤ P.q k ⬝ᵥ (x k - x j) := by
  refine exists_congr fun x => ProductionData.rationalizable_iff.trans ?_
  refine forall_congr' fun j => forall_congr' fun k => ?_
  have h : ∀ l, (P.complete x).p k ⬝ᵥ (P.complete x).y l =
      P.p k ⬝ᵥ P.y l + P.q k ⬝ᵥ x l := fun l => by
    simp [complete, dotProduct, Fintype.sum_sum_type]
  rw [h, h, dotProduct_sub, dotProduct_sub]
  constructor <;> intro h <;> linarith

omit [Fintype μ] in
/-- The computation behind the necessity of the condition in Theorem 6.10, for the observations in
a finite set `s` and any bounds `c`. -/
theorem balance_of_solution (P : PartialData κ μ ν) (s : Finset κ) {x : κ → ν → ℝ}
    {c : κ → κ → ℝ} (hx : ∀ j ∈ s, ∀ k ∈ s, c j k ≤ P.q k ⬝ᵥ (x k - x j)) {Λ : κ → κ → ℝ}
    (hΛ : ∀ j k, 0 ≤ Λ j k)
    (hb : ∀ k ∈ s, ∑ j ∈ s, Λ j k • P.q k = ∑ j ∈ s, Λ k j • P.q j) :
    ∑ j ∈ s, ∑ k ∈ s, Λ j k * c j k ≤ 0 := by
  calc ∑ j ∈ s, ∑ k ∈ s, Λ j k * c j k
      ≤ ∑ j ∈ s, ∑ k ∈ s, Λ j k * (P.q k ⬝ᵥ (x k - x j)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hx j hj k hk) (hΛ j k)
    _ = ∑ k ∈ s, (∑ j ∈ s, Λ j k • P.q k) ⬝ᵥ x k - ∑ j ∈ s, (∑ k ∈ s, Λ j k • P.q k) ⬝ᵥ x j := by
        simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, sum_dotProduct,
          smul_dotProduct, smul_eq_mul]
        congr 1
        exact Finset.sum_comm
    _ = 0 := by
        rw [Finset.sum_congr rfl fun k hk => by rw [hb k hk], sub_self]

/-- **Theorem 6.10** (Chambers-Echenique, p. 91). A partial production dataset is rationalizable iff
every nonnegative matrix `Λ` with zero diagonal that balances the prices of the unobserved goods,
`∑ j, Λ j k • q k = ∑ j, Λ k j • q j` for all `k`, satisfies
`∑ j k, Λ j k * p k · (y j - y k) ≤ 0`. By the third statement the condition on the diagonal may be
dropped, as remarked on p. 92. -/
theorem theorem_6_10 [Fintype κ] (P : PartialData κ μ ν) :
    [P.Rationalizable,
      ∀ Λ : κ → κ → ℝ, (∀ j k, 0 ≤ Λ j k) →
        (∀ k, ∑ j, Λ j k • P.q k = ∑ j, Λ k j • P.q j) → (∀ k, Λ k k = 0) →
        ∑ j, ∑ k, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) ≤ 0,
      ∀ Λ : κ → κ → ℝ, (∀ j k, 0 ≤ Λ j k) →
        (∀ k, ∑ j, Λ j k • P.q k = ∑ j, Λ k j • P.q j) →
        ∑ j, ∑ k, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) ≤ 0].TFAE := by
  classical
  tfae_have 1 → 2 := fun h Λ hΛ hb _ => by
    obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
    exact P.balance_of_solution Finset.univ (fun j _ k _ => hx j k) hΛ fun k _ => hb k
  tfae_have 2 → 3 := fun h Λ hΛ hb => by
    have h1 := h (fun j k => if j = k then 0 else Λ j k) (fun j k => by
      split_ifs
      · exact le_rfl
      · exact hΛ j k) (fun k => ?_) (fun k => by simp)
    · refine le_of_eq_of_le ?_ h1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hjk
      · subst hjk
        simp
      · rfl
    · have e1 : ∀ j, (if j = k then 0 else Λ j k) • P.q k =
          Λ j k • P.q k - if j = k then Λ k k • P.q k else 0 := fun j => by
        split_ifs with hjk
        · subst hjk
          simp
        · simp
      have e2 : ∀ j, (if k = j then 0 else Λ k j) • P.q j =
          Λ k j • P.q j - if k = j then Λ k k • P.q k else 0 := fun j => by
        split_ifs with hjk
        · subst hjk
          simp
        · simp
      simp only [e1, e2, Finset.sum_sub_distrib, hb k, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  tfae_have 3 → 1 := fun h => by
    rw [rationalizable_iff_solution]
    let B : κ × κ → κ × ν → ℝ := fun e t =>
      (if t.1 = e.2 then P.q e.2 t.2 else 0) - if t.1 = e.1 then P.q e.2 t.2 else 0
    have hB : ∀ (e : κ × κ) (θ : κ × ν → ℝ),
        B e ⬝ᵥ θ = P.q e.2 ⬝ᵥ ((fun i => θ (e.2, i)) - fun i => θ (e.1, i)) := fun e θ => by
      simp only [B, dotProduct, Fintype.sum_prod_type, sub_mul, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Pi.sub_apply, mul_sub]
      congr 1 <;>
      · rw [Finset.sum_comm]
        simp
    obtain ⟨θ, hθ⟩ := (lemma_1_14_field B fun e => P.p e.2 ⬝ᵥ (P.y e.1 - P.y e.2)).2 (by
      rintro ⟨η, h0, h1, h2⟩
      refine absurd (h (fun j k => η (j, k)) (fun j k => h1 _) fun k => ?_) (not_le.2 ?_)
      · funext i
        have := h0 (k, i)
        simp only [B, Fintype.sum_prod_type, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
        rw [Finset.sum_comm (f := fun a b => if k = a then _ else _)] at this
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_eq_zero.1 this
      · rwa [Fintype.sum_prod_type] at h2)
    exact ⟨fun k i => θ (k, i), fun j k => by simpa only [hB] using hθ (j, k)⟩
  tfae_finish

/-! ### Conically independent prices -/

omit [Fintype μ] [Fintype ν] in
/-- A nonnegative combination of the other vectors is in the cone they span. -/
theorem sum_mem_hull [Fintype κ] {ι : Type*} (q : κ → ι → ℝ) {c : κ → ℝ} {k : κ}
    (hc : ∀ j, 0 ≤ c j) (hk : c k = 0) :
    ∑ j, c j • q j ∈ PointedCone.hull ℝ (q '' {j | j ≠ k}) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h : j = k
  · subst h
    rw [hk, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (⟨c j, hc j⟩ : {r : ℝ // 0 ≤ r})
      (Submodule.subset_span ⟨j, h, rfl⟩)

/-- **Corollary 6.11** (Chambers-Echenique, p. 92). If the prices of the unobserved goods are
conically independent, every partial production dataset is rationalizable. -/
theorem corollary_6_11 [Finite κ] (P : PartialData κ μ ν) (h : ConicallyIndependent P.q) :
    P.Rationalizable := by
  cases nonempty_fintype κ
  refine ((theorem_6_10 P).out 1 2).2 fun Λ hΛ hb h0 => ?_
  have hz : ∀ k j, Λ j k = 0 := fun k => by
    have hs : 0 ≤ ∑ j, Λ j k := Finset.sum_nonneg fun j _ => hΛ j k
    rcases hs.eq_or_lt with hs | hs
    · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hΛ j k).1 hs.symm j
        (Finset.mem_univ j)
    · refine absurd ?_ (h k)
      have h1 := sum_mem_hull P.q (c := fun j => (∑ j, Λ j k)⁻¹ * Λ k j) (k := k)
        (fun j => mul_nonneg (inv_nonneg.2 hs.le) (hΛ k j)) (by simp [h0])
      have h2 := hb k
      rw [← Finset.sum_smul] at h2
      simp only [← smul_smul, ← Finset.smul_sum, ← h2] at h1
      rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h1
  simp [hz]

/-- Linearly independent vectors are conically independent, p. 92. -/
theorem claim_6_2_1_linearIndependent {κ ι : Type*} {q : κ → ι → ℝ}
    (h : LinearIndependent ℝ q) : ConicallyIndependent q := fun j hj =>
  h.notMem_span_image (s := {k | k ≠ j}) (fun hn => hn rfl) (PointedCone.hull_le_span ℝ _ hj)

/-- Different points `(1, h, h ^ 2)` of a parabola are conically independent: the functional
`v ↦ v 2 - 2 h v 1 + h ^ 2 v 0` vanishes at the point of parameter `h` and is positive at the
others. -/
theorem conicallyIndependent_parabola {κ : Type*} {h : κ → ℝ} (hh : Function.Injective h) :
    ConicallyIndependent fun k => ![1, h k, h k ^ 2] := by
  intro j hj
  have key : ∀ v ∈ PointedCone.hull ℝ ((fun k => ![1, h k, h k ^ 2]) '' {k | k ≠ j}),
      v = 0 ∨ 0 < v 2 - 2 * h j * v 1 + h j ^ 2 * v 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, hk, rfl⟩ := hv
      refine Or.inr ?_
      have : 0 < (h k - h j) ^ 2 := by
        have := sub_ne_zero.2 (hh.ne hk)
        positivity
      simp only [Matrix.cons_val]
      linarith
    | zero => exact Or.inl rfl
    | add v w _ _ hv hw =>
      rcases hv with rfl | hv
      · simpa using hw
      · rcases hw with rfl | hw
        · rw [add_zero]
          exact Or.inr hv
        · refine Or.inr ?_
          simp only [Pi.add_apply]
          linarith
    | smul c v _ hv =>
      rcases hv with rfl | hv
      · exact Or.inl (smul_zero c)
      · rcases c.2.eq_or_lt with hc | hc
        · left
          have : c = 0 := Subtype.ext hc.symm
          rw [this, zero_smul]
        · right
          have := mul_pos hc hv
          change 0 < c.1 * v 2 - 2 * h j * (c.1 * v 1) + h j ^ 2 * (c.1 * v 0)
          linarith
  rcases key _ hj with h0 | h0
  · have := congrFun h0 0
    simp at this
  · simp only [Matrix.cons_val] at h0
    linarith

/-- The converse fails (p. 92), even for strictly positive price vectors: four points of a parabola
in three dimensions. -/
theorem claim_6_2_1_conicallyIndependent_weaker : ∃ q : Fin 4 → Fin 3 → ℝ, (∀ k i, 0 < q k i) ∧
    ConicallyIndependent q ∧ ¬ LinearIndependent ℝ q := by
  refine ⟨fun k => ![1, (k : ℕ) + 1, ((k : ℕ) + 1) ^ 2], fun k i => ?_,
    conicallyIndependent_parabola (h := fun k : Fin 4 => ((k : ℕ) : ℝ) + 1) fun j k h => ?_,
    fun h => ?_⟩
  · fin_cases i
    · exact one_pos
    · change (0 : ℝ) < (k : ℕ) + 1
      positivity
    · change (0 : ℝ) < ((k : ℕ) + 1) ^ 2
      positivity
  · simp only [add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  · have := h.fintype_card_le_finrank
    simp at this

/-! ### Equal prices -/

/-- **Corollary 6.12** (Chambers-Echenique, p. 93), for any number of observations and at least one
unobserved good. If the prices of the unobserved goods never change, the data are rationalizable
iff `∑ p (i l) · (y (i (l + 1)) - y (i l)) ≤ 0` for every closed sequence of observations. -/
theorem corollary_6_12 [Nonempty ν] (P : PartialData κ μ ν) (hq : ∀ j k, P.q j = P.q k) :
    P.Rationalizable ↔ ∀ (n : ℕ) (i : ℕ → κ), i n = i 0 →
      ∑ l ∈ Finset.range n, P.p (i l) ⬝ᵥ (P.y (i (l + 1)) - P.y (i l)) ≤ 0 := by
  rw [rationalizable_iff_solution]
  constructor
  · rintro ⟨x, hx⟩ n i hi
    calc ∑ l ∈ Finset.range n, P.p (i l) ⬝ᵥ (P.y (i (l + 1)) - P.y (i l))
        ≤ ∑ l ∈ Finset.range n, (P.q (i 0) ⬝ᵥ x (i l) - P.q (i 0) ⬝ᵥ x (i (l + 1))) :=
          Finset.sum_le_sum fun l _ => by
            rw [← dotProduct_sub, hq (i 0) (i l)]
            exact hx _ _
      _ = 0 := by rw [Finset.sum_range_sub', hi, sub_self]
  · intro h
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · exact ⟨fun k => hκ.elim k, fun j => hκ.elim j⟩
    let ρ : (μ → ℝ) → Set (μ → ℝ) := fun v => {z | ∃ k, P.y k = v ∧ z = -P.p k}
    have hρ : CyclicallyMonotone (Set.range P.y) ρ := fun n v z _ hz hn => by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      have hz' : ∀ l, ∃ k, l < n → P.y k = v l ∧ z l = -P.p k := fun l => by
        by_cases hl : l < n
        · obtain ⟨k, hk⟩ := hz l hl
          exact ⟨k, fun _ => hk⟩
        · exact ⟨k₀, fun hl' => absurd hl' hl⟩
      choose i hi using hz'
      have h1 := h n (fun l => if l < n then i l else i 0) (by simp [hpos])
      have h2 : ∀ l ∈ Finset.range n, z l ⬝ᵥ (v (l + 1) - v l) =
          -(P.p (if l < n then i l else i 0) ⬝ᵥ (P.y (if l + 1 < n then i (l + 1) else i 0) -
            P.y (if l < n then i l else i 0))) := fun l hl => by
        have hl' := Finset.mem_range.1 hl
        have h3 : P.y (if l + 1 < n then i (l + 1) else i 0) = v (l + 1) := by
          split_ifs with h4
          · exact (hi _ h4).1
          · have : l + 1 = n := by lia
            rw [this, hn, (hi 0 hpos).1]
        rw [h3]
        simp only [hl', ↓reduceIte]
        rw [(hi l hl').2, (hi l hl').1, neg_dotProduct]
      rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
      exact neg_nonneg.2 h1
    obtain ⟨u, hu⟩ := hρ.exists_potential ⟨_, k₀, rfl⟩
      (Or.inl (by
        rintro _ ⟨k, rfl⟩
        exact ⟨_, k, rfl, rfl⟩))
    have hu := supergradient_of_isGLB hu
    obtain ⟨i₀⟩ := ‹Nonempty ν›
    classical
    refine ⟨fun k => Pi.single i₀ (u (P.y k) / P.q k₀ i₀), fun j k => ?_⟩
    have h1 := hu (P.y k) ⟨k, rfl⟩ (P.y j) ⟨j, rfl⟩ (-P.p k) ⟨k, rfl, rfl⟩
    have h2 := (P.q_pos k₀ i₀).ne'
    rw [neg_dotProduct, dotProduct_sub] at h1
    rw [hq k k₀]
    simp only [dotProduct_sub, dotProduct_single]
    rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
    linarith

/-- Without unobserved goods the cyclic condition of Corollary 6.12 is too weak: the weak axiom of
production is needed, observation by observation. -/
theorem corollary_6_12_needs_goods : ∃ P : PartialData (Fin 2) (Fin 1) (Fin 0),
    (∀ j k, P.q j = P.q k) ∧ ¬ P.Rationalizable ∧ ∀ (n : ℕ) (i : ℕ → Fin 2), i n = i 0 →
      ∑ l ∈ Finset.range n, P.p (i l) ⬝ᵥ (P.y (i (l + 1)) - P.y (i l)) ≤ 0 := by
  refine ⟨⟨fun k _ => (k : ℕ), fun _ _ => 1, fun _ _ => 1, fun _ _ => one_pos,
    fun _ _ => one_pos⟩, fun _ _ => rfl, fun h => ?_, fun n i hi => ?_⟩
  · obtain ⟨x, hx⟩ := (rationalizable_iff_solution _).1 h
    have := hx 1 0
    norm_num [dotProduct] at this
  · have : ∀ l, (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ ((fun _ => ((i (l + 1) : ℕ) : ℝ)) -
        fun _ => ((i l : ℕ) : ℝ)) = ((i (l + 1) : ℕ) : ℝ) - ((i l : ℕ) : ℝ) := fun l => by
      simp [dotProduct]
    simp only [this]
    rw [Finset.sum_range_sub (fun l => ((i l : ℕ) : ℝ)), hi, sub_self]

/-- **Profit maximization is testable with unobserved factors** (p. 91): the observed good becomes
cheaper, more of it is produced, and the prices of the unobserved good do not change. -/
theorem claim_6_2_1_restrictions :
    ∃ P : PartialData (Fin 2) (Fin 1) (Fin 1), ¬ P.Rationalizable := by
  refine ⟨⟨![fun _ => 0, fun _ => 1], ![fun _ => 2, fun _ => 1], fun _ _ => 1, fun k i => ?_,
    fun _ _ => one_pos⟩, fun h => ?_⟩
  · fin_cases k <;> simp
  · obtain ⟨x, hx⟩ := (rationalizable_iff_solution _).1 h
    have h1 := hx 0 1
    have h2 := hx 1 0
    norm_num [dotProduct] at h1 h2
    linarith

/-! ### Permutation matrices, p. 92 -/

omit [Fintype μ] [Fintype ν] in
/-- **The use of the Birkhoff-von Neumann theorem** (p. 92). A nonnegative matrix whose `k`-th row
and `k`-th column have the same sum, for every `k`, can be changed on the diagonal so that all
entries stay nonnegative and all rows and columns have the same sum, and the new matrix is a
nonnegative combination of permutation matrices. -/
theorem claim_6_2_1_birkhoff [Fintype κ] [DecidableEq κ] {Λ : κ → κ → ℝ}
    (hΛ : ∀ j k, 0 ≤ Λ j k) (hb : ∀ k, ∑ j, Λ j k = ∑ j, Λ k j) :
    ∃ (M : Matrix κ κ ℝ) (s : ℝ) (w : Equiv.Perm κ → ℝ), (∀ j k, j ≠ k → M j k = Λ j k) ∧
      (∀ j k, 0 ≤ M j k) ∧ (∀ j, ∑ k, M j k = s) ∧ (∀ k, ∑ j, M j k = s) ∧
      (∀ σ, 0 ≤ w σ) ∧ M = ∑ σ, w σ • σ.permMatrix ℝ := by
  set s := ∑ j, ∑ k, Λ j k with hs
  have hrow : ∀ j, 0 ≤ ∑ k, Λ j k := fun j => Finset.sum_nonneg fun k _ => hΛ j k
  have hle : ∀ j, ∑ k, Λ j k ≤ s := fun j =>
    Finset.single_le_sum (f := fun j => ∑ k, Λ j k) (fun j _ => hrow j) (Finset.mem_univ j)
  let M : Matrix κ κ ℝ := fun j k => Λ j k + if j = k then s - ∑ l, Λ j l else 0
  have h1 : ∀ j k, j ≠ k → M j k = Λ j k := fun j k h => by simp [M, h]
  have h2 : ∀ j k, 0 ≤ M j k := fun j k => by
    refine add_nonneg (hΛ j k) ?_
    split_ifs
    · exact sub_nonneg.2 (hle j)
    · exact le_rfl
  have h3 : ∀ j, ∑ k, M j k = s := fun j => by simp [M, Finset.sum_add_distrib]
  have h4 : ∀ k, ∑ j, M j k = s := fun k => by simp [M, Finset.sum_add_distrib, hb k]
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => hrow j
  rcases hs0.eq_or_lt with h0 | h0
  · refine ⟨M, s, fun _ => 0, h1, h2, h3, h4, fun _ => le_rfl, ?_⟩
    ext j k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h2 j k).1 ((h3 j).trans h0.symm) k
      (Finset.mem_univ k)
    simpa using this
  · obtain ⟨w, hw, -, hw2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
      (M := s⁻¹ • M) (mem_doublyStochastic_iff_sum.2 ⟨fun j k =>
        mul_nonneg (inv_nonneg.2 h0.le) (h2 j k),
        fun j => by simp [← Finset.mul_sum, h3, h0.ne'],
        fun k => by simp [← Finset.mul_sum, h4, h0.ne']⟩)
    refine ⟨M, s, fun σ => s * w σ, h1, h2, h3, h4, fun σ => mul_nonneg h0.le (hw σ), ?_⟩
    simp only [← smul_smul, ← Finset.smul_sum]
    rw [hw2, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

/-- **Corollary 6.12 through permutations**, by the route of p. 92: Theorem 6.10 and the
Birkhoff-von Neumann theorem. For finitely many observations and constant prices of at least one
unobserved good, the data are rationalizable iff no permutation of the observed production vectors
raises total profit. -/
theorem corollary_6_12_perm [Fintype κ] [Nonempty ν] (P : PartialData κ μ ν)
    (hq : ∀ j k, P.q j = P.q k) :
    P.Rationalizable ↔ ∀ σ : Equiv.Perm κ, ∑ k, P.p k ⬝ᵥ (P.y (σ k) - P.y k) ≤ 0 := by
  classical
  constructor
  · intro h σ
    obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · simp
    calc ∑ k, P.p k ⬝ᵥ (P.y (σ k) - P.y k)
        ≤ ∑ k, (P.q k₀ ⬝ᵥ x k - P.q k₀ ⬝ᵥ x (σ k)) := Finset.sum_le_sum fun k _ => by
          rw [← dotProduct_sub, hq k₀ k]
          exact hx _ _
      _ = 0 := by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ fun k => P.q k₀ ⬝ᵥ x k, sub_self]
  · intro h
    refine ((theorem_6_10 P).out 1 3).2 fun Λ hΛ hb => ?_
    obtain ⟨i₀⟩ := ‹Nonempty ν›
    have hb' : ∀ k, ∑ j, Λ j k = ∑ j, Λ k j := fun k => by
      have h1 := hb k
      simp only [fun j => hq j k, ← Finset.sum_smul] at h1
      have h2 := congrFun h1 i₀
      exact mul_right_cancel₀ (P.q_pos k i₀).ne' h2
    obtain ⟨M, s, w, h1, -, -, -, h5, h6⟩ := claim_6_2_1_birkhoff hΛ hb'
    have e1 : ∑ j, ∑ k, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) =
        ∑ j, ∑ k, M j k * (P.p k ⬝ᵥ (P.y j - P.y k)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        by_cases hjk : j = k
        · subst hjk
          simp
        · rw [h1 j k hjk]
    have e2 : ∑ j, ∑ k, M j k * (P.p k ⬝ᵥ (P.y j - P.y k)) =
        ∑ σ, w σ * ∑ j, P.p (σ j) ⬝ᵥ (P.y j - P.y (σ j)) := by
      simp only [h6, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, smul_eq_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    rw [e1, e2]
    refine Finset.sum_nonpos fun σ _ => mul_nonpos_of_nonneg_of_nonpos (h5 σ) ?_
    have := h σ⁻¹
    rw [← Equiv.sum_comp σ] at this
    simpa using this

end PartialData

end CE.DemandProduction
