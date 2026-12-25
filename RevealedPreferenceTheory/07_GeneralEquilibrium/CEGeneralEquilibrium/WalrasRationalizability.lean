/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem
import CERationalDemand.StrongRationalization

/-!
# Walras rationalizability

Chambers and Echenique, *Revealed Preference Theory*, §9.3, pp. 136-138: Walrasian equilibrium of
an exchange economy, economy-wide datasets, Walras rationalizability, the example of Figure 9.1,
and the theorem of Brown and Matzkin.

* `EconomyData`, `EconomyData.WalrasRationalizable`: observed prices and individual endowments.
* `IncomeData`, `IncomeData.WalrasRationalizable`: observed prices, incomes and aggregate
  endowments; `claim_9_3_incomes`, `claim_9_3_incomes_converse` compare the two.
* `theorem_9_6`: a dataset is rationalizable iff the polynomial system has a solution.
* `figure_9_1`: concrete numbers for the two Edgeworth boxes; the data are not rationalizable.

Consumption bundles lie in `ℝⁿ₊`, the type `Orthant ι`; `K` is the finite, nonempty type `κ` of
observations and `I` the finite type of consumers. The book numbers the observations from `0` in
the dataset and from `1` in the inequalities; one index set is used for both
(`theorem_9_6_index_printed_false`).
-/

namespace CE.GeneralEquilibrium

open CE.Foundations CE.RationalDemand

/-- The consumption space `ℝⁿ₊` of every consumer, p. 136. -/
abbrev Orthant (ι : Type*) : Set (ι → ℝ) := {x | 0 ≤ x}

variable {κ I ι : Type*} [Fintype I] [Fintype ι]

/-- A profile of consumption bundles is an **allocation** of the aggregate endowment `w`, p. 136. -/
def IsAllocation (w : ι → ℝ) (x : I → Orthant ι) : Prop :=
  ∑ i, (x i : ι → ℝ) = w

variable (R : I → Orthant ι → Orthant ι → Prop) (e : I → ι → ℝ) (x : I → Orthant ι) in
/-- A **Walrasian equilibrium** `(x, p)` of the exchange economy with preferences `R i` and
endowments `e i`, p. 136: the prices are strictly positive, the bundles form an allocation of the
aggregate endowment, and each bundle is maximal in the budget set. -/
structure IsWalrasianEquilibrium (p : ι → ℝ) : Prop where
  price_pos : ∀ j, 0 < p j
  allocation : IsAllocation (∑ i, e i) x
  optimal : ∀ i, x i ∈ demand (R i) p (p ⬝ᵥ e i)

/-- An **economy-wide dataset**, p. 136: strictly positive prices and nonnegative individual
endowments for each observation. -/
structure EconomyData (κ I ι : Type*) where
  /-- the observed prices -/
  p : κ → ι → ℝ
  /-- the observed endowments -/
  e : κ → I → ι → ℝ
  price_pos : ∀ k j, 0 < p k j
  endowment_nonneg : ∀ k i, 0 ≤ e k i

/-- The dataset is **Walras rationalizable**, p. 136. -/
def EconomyData.WalrasRationalizable (D : EconomyData κ I ι) : Prop :=
  ∃ R : I → Orthant ι → Orthant ι → Prop, (∀ i, IsPreference (R i) ∧ LocallyNonsatiated (R i)) ∧
    ∃ x : κ → I → Orthant ι, ∀ k, IsWalrasianEquilibrium (R ·) (D.e k) (x k) (D.p k)

/-- The version of p. 136 in which prices, individual incomes and the aggregate endowment are
observed. -/
structure IncomeData (κ I ι : Type*) where
  /-- the observed prices -/
  p : κ → ι → ℝ
  /-- the observed incomes -/
  m : κ → I → ℝ
  /-- the observed aggregate endowments -/
  w : κ → ι → ℝ
  price_pos : ∀ k j, 0 < p k j
  income_nonneg : ∀ k i, 0 ≤ m k i
  resources_nonneg : ∀ k, 0 ≤ w k

/-- Walras rationalizability for incomes and aggregate endowments: some allocation of the aggregate
endowment is demanded at the observed prices and incomes. -/
def IncomeData.WalrasRationalizable (D : IncomeData κ I ι) : Prop :=
  ∃ R : I → Orthant ι → Orthant ι → Prop, (∀ i, IsPreference (R i) ∧ LocallyNonsatiated (R i)) ∧
    ∃ x : κ → I → Orthant ι, ∀ k, IsAllocation (D.w k) (x k) ∧
      ∀ i, x k i ∈ demand (R i) (D.p k) (D.m k i)

/-- Incomes and aggregate endowment of an economy-wide dataset. -/
def EconomyData.toIncome (D : EconomyData κ I ι) : IncomeData κ I ι where
  p := D.p
  m k i := D.p k ⬝ᵥ D.e k i
  w k := ∑ i, D.e k i
  price_pos := D.price_pos
  income_nonneg k i := dotProduct_nonneg_of_nonneg (fun j => (D.price_pos k j).le)
    (D.endowment_nonneg k i)
  resources_nonneg k := Finset.sum_nonneg fun i _ => D.endowment_nonneg k i

/-- **"The results will be the same"**, p. 136: only incomes and the aggregate endowment matter for
the rationalizability of prices and endowments. -/
theorem claim_9_3_incomes (D : EconomyData κ I ι) :
    D.WalrasRationalizable ↔ D.toIncome.WalrasRationalizable :=
  ⟨fun ⟨R, hR, x, hx⟩ => ⟨R, hR, x, fun k => ⟨(hx k).allocation, (hx k).optimal⟩⟩,
    fun ⟨R, hR, x, hx⟩ => ⟨R, hR, x, fun k => ⟨D.price_pos k, (hx k).1, (hx k).2⟩⟩⟩

/-- Rationalizable incomes add up to the value of the aggregate endowment. -/
theorem claim_9_3_income_balance {D : IncomeData κ I ι} (h : D.WalrasRationalizable) (k : κ) :
    ∑ i, D.m k i = D.p k ⬝ᵥ D.w k := by
  obtain ⟨R, hR, x, hx⟩ := h
  rw [← (hx k).1, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => (claim_3_1_income_exhausted (hR i).2 ((hx k).2 i)).symm

/-- The converse comparison of the two versions, p. 136: every dataset of incomes that add up to the
value of the aggregate endowment comes from an economy-wide dataset, and all economy-wide datasets
it comes from are rationalizable or none is. -/
theorem claim_9_3_incomes_converse (D : IncomeData κ I ι)
    (hD : ∀ k, ∑ i, D.m k i = D.p k ⬝ᵥ D.w k) :
    (∃ D' : EconomyData κ I ι, D'.toIncome = D) ∧
      ∀ D' : EconomyData κ I ι, D'.toIncome = D →
        (D'.WalrasRationalizable ↔ D.WalrasRationalizable) := by
  refine ⟨?_, fun D' h => h ▸ claim_9_3_incomes D'⟩
  have hpos : ∀ k, D.p k ⬝ᵥ D.w k = 0 → D.w k = 0 := by
    intro k hk
    have h0 : ∀ j ∈ Finset.univ, 0 ≤ D.p k j * D.w k j := fun j _ =>
      mul_nonneg (D.price_pos k j).le (D.resources_nonneg k j)
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 hk j (Finset.mem_univ j)
    exact (mul_eq_zero.1 this).resolve_left (D.price_pos k j).ne'
  have hs : ∀ k, 0 ≤ D.p k ⬝ᵥ D.w k := fun k => hD k ▸ Finset.sum_nonneg fun i _ =>
    D.income_nonneg k i
  refine ⟨⟨D.p, fun k i => (D.m k i / D.p k ⬝ᵥ D.w k) • D.w k, D.price_pos, fun k i =>
    smul_nonneg (div_nonneg (D.income_nonneg k i) (hs k)) (D.resources_nonneg k)⟩, ?_⟩
  have h1 : (fun k i => D.p k ⬝ᵥ ((D.m k i / D.p k ⬝ᵥ D.w k) • D.w k)) = D.m := by
    funext k i
    rw [dotProduct_smul, smul_eq_mul]
    refine div_mul_cancel_of_imp fun h => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => D.income_nonneg k i).1 ((hD k).trans h)
    exact this i (Finset.mem_univ i)
  have h2 : (fun k => ∑ i, (D.m k i / D.p k ⬝ᵥ D.w k) • D.w k) = D.w := by
    funext k
    rw [← Finset.sum_smul, ← Finset.sum_div, hD k]
    by_cases h : D.p k ⬝ᵥ D.w k = 0
    · rw [hpos k h, smul_zero]
    · rw [div_self h, one_smul]
  cases D
  simp only [EconomyData.toIncome] at h1 h2 ⊢
  simp only [h1, h2]

/-- The consumption data of consumer `i` generated by a profile of allocations. -/
def EconomyData.consumer (D : EconomyData κ I ι) (x : κ → I → Orthant ι) (i : I) :
    Dataset κ (Orthant ι) where
  x k := x k i
  p := D.p
  mem k := (x k i).2
  price_pos := D.price_pos

/-- Rationalizability in terms of the consumers one at a time: there are allocations on the budget
hyperplanes such that the data of every consumer have a locally nonsatiated weak rationalization. -/
theorem walrasRationalizable_iff_consumers (D : EconomyData κ I ι) :
    D.WalrasRationalizable ↔ ∃ x : κ → I → Orthant ι,
      (∀ k, IsAllocation (∑ i, D.e k i) (x k)) ∧
      (∀ k i, D.p k ⬝ᵥ (x k i : ι → ℝ) = D.p k ⬝ᵥ D.e k i) ∧
      ∀ i, ∃ R : Orthant ι → Orthant ι → Prop, IsPreference R ∧ LocallyNonsatiated R ∧
        (D.consumer x i).WeaklyRationalizes R := by
  constructor
  · rintro ⟨R, hR, x, hx⟩
    have hb : ∀ k i, D.p k ⬝ᵥ (x k i : ι → ℝ) = D.p k ⬝ᵥ D.e k i := fun k i =>
      claim_3_1_income_exhausted (hR i).2 ((hx k).optimal i)
    refine ⟨x, fun k => (hx k).allocation, hb, fun i => ⟨R i, (hR i).1, (hR i).2, ?_⟩⟩
    intro k y hy
    refine (hR i).1.complete.not_strictPart_iff.1 fun hs => ?_
    exact (((hx k).optimal i).2 y hs).not_ge (hy.trans (hb k i).le)
  · rintro ⟨x, ha, hb, h⟩
    choose R h1 h2 h3 using h
    refine ⟨R, fun i => ⟨h1 i, h2 i⟩, x, fun k => ⟨D.price_pos k, ha k, fun i => ⟨(hb k i).le, ?_⟩⟩⟩
    intro y hy
    rw [← hb k i]
    exact not_le.1 fun hle => hy.2 (h3 i k y hle)

/-- Afriat's Theorem consumer by consumer: with at least one good and one observation the data are
Walras rationalizable iff there are allocations on the budget hyperplanes that satisfy GARP. -/
theorem claim_9_3_garp [Finite κ] [Nonempty κ] [Nonempty ι] (D : EconomyData κ I ι) :
    D.WalrasRationalizable ↔ ∃ x : κ → I → Orthant ι,
      (∀ k, IsAllocation (∑ i, D.e k i) (x k)) ∧
      (∀ k i, D.p k ⬝ᵥ (x k i : ι → ℝ) = D.p k ⬝ᵥ D.e k i) ∧ ∀ i, (D.consumer x i).GARP := by
  rw [walrasRationalizable_iff_consumers]
  exact exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => forall_congr'
    fun i => (afriat_theorem (isConsumptionSpace_nonneg ι) (convex_Ici 0) (D.consumer x i)).out 1 2

/-- **Theorem 9.6** (Chambers-Echenique, p. 137; Brown and Matzkin). With at least one good and
finitely many observations, an economy-wide dataset is Walras rationalizable iff there are numbers
`U k i`, `lam k i` and bundles `x k i ∈ ℝⁿ₊` that satisfy the Afriat inequalities, `lam k i > 0`,
the budget equations and the resource equations. Incomes may be zero. -/
theorem theorem_9_6 [Finite κ] [Nonempty κ] [Nonempty ι] (D : EconomyData κ I ι) :
    D.WalrasRationalizable ↔ ∃ (U lam : κ → I → ℝ) (x : κ → I → ι → ℝ), (∀ k i, 0 ≤ x k i) ∧
      (∀ i k l, U k i ≤ U l i + lam l i * (D.p l ⬝ᵥ (x k i - x l i))) ∧
      (∀ k i, 0 < lam k i) ∧
      (∀ k i, D.p k ⬝ᵥ x k i = D.p k ⬝ᵥ D.e k i) ∧
      ∀ k, ∑ i, x k i = ∑ i, D.e k i := by
  rw [claim_9_3_garp]
  constructor
  · rintro ⟨x, ha, hb, hG⟩
    choose U lam _ hlam h using fun i => ((afriat_theorem (isConsumptionSpace_nonneg ι)
      (convex_Ici 0) (D.consumer x i)).out 2 3).1 (hG i)
    exact ⟨fun k i => U i k, fun k i => lam i k, fun k i => x k i, fun k i => (x k i).2, h,
      fun k i => hlam i k, hb, ha⟩
  · rintro ⟨U, lam, x, h0, h, hlam, hb, ha⟩
    refine ⟨fun k i => ⟨x k i, h0 k i⟩, ha, hb, fun i => ?_⟩
    rw [Dataset.garp_iff_matrixGARP]
    exact matrixGARP_of_reduced (U := (U · i)) (lam := (lam · i)) (hlam · i) fun k l _ => h i l k

/-- The preferences in Theorem 9.6 can be taken to have continuous, concave and strictly monotonic
utilities, as in Afriat's Theorem. -/
theorem theorem_9_6_concave [Finite κ] [Nonempty κ] [Nonempty ι] (D : EconomyData κ I ι) :
    D.WalrasRationalizable ↔ ∃ u : I → (ι → ℝ) → ℝ, (∀ i, ContinuousOn (u i) (Orthant ι) ∧
      ConcaveOn ℝ (Orthant ι) (u i) ∧ StrictMonoOn (u i) (Orthant ι)) ∧
      ∃ x : κ → I → Orthant ι, ∀ k,
        IsWalrasianEquilibrium (fun i a b => u i b ≤ u i a) (D.e k) (x k) (D.p k) := by
  constructor
  · intro hD
    obtain ⟨x, ha, hb, hG⟩ := (claim_9_3_garp D).1 hD
    choose u h1 h2 h3 h4 using fun i => ((afriat_theorem (isConsumptionSpace_nonneg ι)
      (convex_Ici 0) (D.consumer x i)).out 2 4).1 (hG i)
    refine ⟨u, fun i => ⟨h1 i, h2 i, h3 i⟩, x, fun k =>
      ⟨D.price_pos k, ha k, fun i => ⟨(hb k i).le, fun y hy => ?_⟩⟩⟩
    rw [← hb k i]
    exact not_le.1 fun hle => hy.2 (h4 i k y y.2 hle)
  · rintro ⟨u, hu, x, hx⟩
    refine ⟨fun i a b => u i b ≤ u i a, fun i => ⟨?_, ?_⟩, x, hx⟩
    · exact (represents_self fun a : Orthant ι => u i a).isPreference
    · refine strong_locallyNonsatiated (isConsumptionSpace_nonneg ι) ?_
      exact (claim_1_2_utility_strictlyMonotonic (represents_self fun a : Orthant ι => u i a)).2
        fun a b hab => (hu i).2.2 a.2 b.2 hab

/-! ### Figure 9.1 -/

/-- Numbers for **Figure 9.1**, p. 137: at the prices `(1, 2)` the aggregate endowment is `(2, 6)`,
the taller box, and at the prices `(2, 1)` it is `(6, 2)`, the wider box. In both observations the
two consumers have equal endowments. -/
def figure_9_1 : EconomyData (Fin 2) (Fin 2) (Fin 2) where
  p := ![![1, 2], ![2, 1]]
  e := ![![![1, 3], ![1, 3]], ![![3, 1], ![3, 1]]]
  price_pos := by simp [Fin.forall_fin_succ]
  endowment_nonneg := by simp [Pi.le_def, Fin.forall_fin_succ]

/-- **The argument of p. 137**: any allocations of the two aggregate endowments on the budget lines
of consumer 1 make that consumer violate WARP. -/
theorem claim_9_3_figure_warp (x : Fin 2 → Fin 2 → Orthant (Fin 2))
    (ha : ∀ k, IsAllocation (∑ i, figure_9_1.e k i) (x k))
    (hb : ∀ k, figure_9_1.p k ⬝ᵥ (x k 0 : Fin 2 → ℝ) = figure_9_1.p k ⬝ᵥ figure_9_1.e k 0) :
    ¬ (figure_9_1.consumer x 0).WARP := by
  intro h
  have a0 := congrFun (ha 0) 0
  have a1 := congrFun (ha 1) 1
  have b0 := hb 0
  have b1 := hb 1
  have n0 : 0 ≤ (x 0 1 : Fin 2 → ℝ) 0 := (x 0 1).2 0
  have n1 : 0 ≤ (x 1 1 : Fin 2 → ℝ) 1 := (x 1 1).2 1
  have h01 := h 0 1
  simp only [EconomyData.consumer, figure_9_1, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.add_apply] at a0 a1 b0 b1 h01
  exact h01 (by linarith) (by linarith)

/-- **Figure 9.1**, pp. 136-137: there are economy-wide datasets that are not Walras
rationalizable. -/
theorem claim_9_3_figure : ¬ figure_9_1.WalrasRationalizable := by
  rw [claim_9_3_garp]
  rintro ⟨x, ha, hb, hG⟩
  exact claim_9_3_figure_warp x ha (fun k => hb k 0) (hG 0).warp

/-- **The theory of Walrasian equilibrium is testable**, pp. 136-137: with two consumers, two goods
and two observations some datasets are Walras rationalizable and others are not. The rationalizable
one has the endowments of `figure_9_1` and constant prices. -/
theorem claim_9_3_testable :
    (∃ D : EconomyData (Fin 2) (Fin 2) (Fin 2), D.e = figure_9_1.e ∧ D.WalrasRationalizable) ∧
      ∃ D : EconomyData (Fin 2) (Fin 2) (Fin 2), ¬ D.WalrasRationalizable := by
  refine ⟨⟨⟨fun _ _ => 1, figure_9_1.e, fun _ _ => one_pos, figure_9_1.endowment_nonneg⟩, rfl, ?_⟩,
    _, claim_9_3_figure⟩
  rw [theorem_9_6]
  refine ⟨fun k i => (fun _ => 1) ⬝ᵥ figure_9_1.e k i, fun _ _ => 1, figure_9_1.e,
    figure_9_1.endowment_nonneg, fun i k l => ?_, fun _ _ => one_pos, fun _ _ => rfl, fun _ => rfl⟩
  rw [dotProduct_sub]
  simp

/-- **Theorem 9.6 with the index sets printed on pp. 137-138** is false: the dataset has the
observations `0, …, K` but the inequalities are written for `1, …, K` only. For the data of
Figure 9.1 the observation `1` alone satisfies them. -/
theorem theorem_9_6_index_printed_false :
    ¬ ∀ (K : ℕ) (D : EconomyData (Fin (K + 1)) (Fin 2) (Fin 2)), D.WalrasRationalizable ↔
      ∃ (U lam : Fin K → Fin 2 → ℝ) (x : Fin K → Fin 2 → Fin 2 → ℝ), (∀ k i, 0 ≤ x k i) ∧
      (∀ i k l, U k i ≤ U l i + lam l i * (D.p l.succ ⬝ᵥ (x k i - x l i))) ∧
      (∀ k i, 0 < lam k i) ∧
      (∀ k i, D.p k.succ ⬝ᵥ x k i = D.p k.succ ⬝ᵥ D.e k.succ i) ∧
      ∀ k, ∑ i, x k i = ∑ i, D.e k.succ i := by
  intro h
  refine claim_9_3_figure ((h 1 figure_9_1).2 ⟨fun _ _ => 0, fun _ _ => 1,
    fun k => figure_9_1.e k.succ, fun k => figure_9_1.endowment_nonneg k.succ, fun i k l => ?_,
    fun _ _ => one_pos, fun _ _ => rfl, fun _ => rfl⟩)
  rw [Subsingleton.elim k l]
  simp

/-- Zero incomes are allowed in Theorem 9.6: one consumer without endowment. -/
theorem theorem_9_6_zero_income : ∃ D : EconomyData (Fin 1) (Fin 2) (Fin 2),
    D.p 0 ⬝ᵥ D.e 0 0 = 0 ∧ D.WalrasRationalizable := by
  refine ⟨⟨fun _ _ => 1, fun _ => ![0, 1], fun _ _ => one_pos, fun _ => ?_⟩, by simp, ?_⟩
  · simp [Fin.forall_fin_two]
  · rw [theorem_9_6]
    refine ⟨fun _ _ => 0, fun _ _ => 1, fun _ => ![0, 1], fun _ => ?_, fun i k l => ?_,
      fun _ _ => one_pos, fun _ _ => rfl, fun _ => rfl⟩
    · simp [Fin.forall_fin_two]
    · simp

end CE.GeneralEquilibrium
