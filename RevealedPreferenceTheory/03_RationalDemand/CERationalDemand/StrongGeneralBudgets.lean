/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.StrongBudgetFunction
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Strong rationalization with general budget sets

Chambers and Echenique, *Revealed Preference Theory*, §3.2.2, pp. 50-51: budget sets whose
complement is convex, and Theorem 3.14 (Matzkin), which the book states without proof.

As printed, for an arbitrary convex and bounded `X`, Theorem 3.14 is false
(`theorem_3_14_printed_false`): on a consumption space with a slanted lower edge the budget may cut
that edge between two observed bundles. It holds when `X` is a product of intervals, for example a
box, and then it is enough that the budgets are bounded (`theorem_3_14`, `theorem_3_14_bounded`).

The book says that budgets `{g ≤ 0}` with `g` convex are a special case. This is false; the
functions have to be (quasi)concave (`claim_3_2_2_convex_printed_false`,
`claim_3_2_2_budget_functions`).
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)

/-- A dataset with **general budget sets** (Chambers-Echenique, pp. 50-51): bundles `x k` chosen
from budgets `B k ⊆ X`, closed in `X`, whose complement in `X` is convex (I) and upward closed (II),
and such that every bundle larger than `x k` is outside `B k` (III). In (II) the book prints `y ∉ z`
for `y ∉ B k`. That `x k` belongs to `B k` is left implicit in the book. -/
structure StrongBudgetData (κ : Type*) {ι : Type*} (X : Set (ι → ℝ)) where
  /-- the chosen bundles -/
  x : κ → ι → ℝ
  /-- the budget sets -/
  B : κ → Set (ι → ℝ)
  mem : ∀ k, x k ∈ B k
  subset : ∀ k, B k ⊆ X
  closed : ∀ k, ∃ F : Set (ι → ℝ), IsClosed F ∧ B k = X ∩ F
  coconvex : ∀ k, Convex ℝ (X \ B k)
  upward : ∀ k, ∀ z ∈ X \ B k, ∀ y ∈ X, z < y → y ∉ B k
  exhaust : ∀ k, ∀ y ∈ X, x k < y → y ∉ B k

namespace StrongBudgetData

variable {κ ι : Type*} {X : Set (ι → ℝ)}

/-- `x ≽ˢ y` for general budgets, p. 51. -/
def Revealed (D : StrongBudgetData κ X) (x y : ι → ℝ) : Prop := ∃ k, x = D.x k ∧ y ∈ D.B k

/-- `x ≻ˢ y` for general budgets, p. 51. -/
def StrongStrict (D : StrongBudgetData κ X) (x y : ι → ℝ) : Prop := D.Revealed x y ∧ x ≠ y

/-- SARP for general budgets, p. 51. -/
def SARP (D : StrongBudgetData κ X) : Prop := AcyclicPair D.Revealed D.StrongStrict

/-- The utility `u` strongly rationalizes the data: the chosen bundle is strictly better than every
other bundle of the budget. -/
def UtilityStronglyRationalizes (u : (ι → ℝ) → ℝ) (D : StrongBudgetData κ X) : Prop :=
  ∀ k, ∀ y ∈ D.B k, y ≠ D.x k → u y < u (D.x k)

end StrongBudgetData

variable {κ ι : Type*} {X : Set (ι → ℝ)}

/-- Necessity in Theorem 3.14, for every `X` and every utility. -/
theorem StrongBudgetData.UtilityStronglyRationalizes.sarp {D : StrongBudgetData κ X}
    {u : (ι → ℝ) → ℝ} (h : D.UtilityStronglyRationalizes u) : D.SARP := by
  have hop : IsOrderPair D.Revealed D.StrongStrict := fun _ _ h => h.1
  refine AcyclicPair.of_extends (R' := fun x y => u y ≤ u x) (P' := fun x y => u y < u x) ?_
    ⟨?_, ?_⟩
  · intro x y hxy
    have hle : u y ≤ u x := by
      induction hxy with
      | refl => exact le_rfl
      | tail _ hbc ih => exact hbc.trans ih
    exact not_lt.2 hle
  · rintro x y ⟨k, rfl, hy⟩
    rcases eq_or_ne y (D.x k) with rfl | hne
    · exact le_rfl
    · exact (h k y hy hne).le
  · rintro x y ⟨⟨k, rfl, hy⟩, hne⟩
    exact h k y hy hne.symm

/-- Sufficiency in Theorem 3.14 for a product of intervals and bounded budgets. The utility is
continuous, strictly concave and strictly increasing on all of `ℝⁿ`. -/
theorem theorem_3_14_sufficiency [Finite ι] [Finite κ] [Nonempty κ] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (D : StrongBudgetData κ (Set.univ.pi I))
    (hB : ∀ k, Bornology.IsBounded (D.B k)) (h : D.SARP) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      D.UtilityStronglyRationalizes u := by
  cases nonempty_fintype ι
  have hbd : Bornology.IsBounded (Set.range D.x ∪ ⋃ k, D.B k) :=
    (Set.finite_range D.x).isBounded.union (Bornology.isBounded_iUnion.2 hB)
  obtain ⟨M, hM⟩ := hbd.exists_norm_le
  let J : ι → Set ℝ := fun i => I i ∩ Set.Icc (-M) M
  have hJ : ∀ i, (J i).OrdConnected := fun i => (hI i).inter Set.ordConnected_Icc
  have hJI : Set.univ.pi J ⊆ Set.univ.pi I := fun y hy i _ => (hy i trivial).1
  have hin : ∀ y ∈ Set.univ.pi I, ‖y‖ ≤ M → y ∈ Set.univ.pi J := fun y hy hn i _ =>
    ⟨hy i trivial, abs_le.1 ((norm_le_pi_norm y i).trans hn)⟩
  have hBJ : ∀ k, D.B k ⊆ Set.univ.pi J := fun k y hy =>
    hin y (D.subset k hy) (hM y (Or.inr (Set.mem_iUnion.2 ⟨k, hy⟩)))
  have hxJ : ∀ k, D.x k ∈ Set.univ.pi J := fun k => hBJ k (D.mem k)
  have key : ∀ l, ∃ g : (ι → ℝ) → ℝ, ConcaveOn ℝ Set.univ g ∧ Continuous g ∧
      (∃ m > (0 : ℝ), ∀ y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ g y' - g y) ∧ g (D.x l) = 0 ∧
      (∀ y ∈ D.B l, g y ≤ 0) ∧ ∀ k, D.x k ∉ D.B l → 0 < g (D.x k) := by
    intro l
    have hdiff : Set.univ.pi J \ (Set.univ.pi J \ D.B l) = D.B l :=
      Set.sdiff_sdiff_cancel_left (hBJ l)
    have hsub : ∀ y, y ∈ Set.univ.pi J \ D.B l ↔ y ∈ Set.univ.pi J ∧
        y ∈ Set.univ.pi I \ D.B l :=
      fun y => ⟨fun hy => ⟨hy.1, hJI hy.1, hy.2⟩, fun hy => ⟨hy.1, hy.2.2⟩⟩
    obtain ⟨F, hF, hBF⟩ := D.closed l
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := strong_budget_function hJ
      (fun i => (Metric.isBounded_Icc (-M) M).subset Set.inter_subset_right)
      (C := Set.univ.pi J \ D.B l) Set.sdiff_subset
      (by
        have : Set.univ.pi J \ D.B l = Set.univ.pi J ∩ (Set.univ.pi I \ D.B l) :=
          Set.ext hsub
        rw [this]
        exact (convex_pi fun i _ => (hJ i).convex).inter (D.coconvex l))
      ⟨F, hF, by
        rw [hdiff, hBF]
        refine Set.Subset.antisymm (fun y hy => ⟨hBJ l (hBF ▸ hy), hy.2⟩) fun y hy =>
          ⟨hJI hy.1, hy.2⟩⟩
      (fun z hz y hy hle => ⟨hy, by
        rcases hle.eq_or_lt with rfl | hlt
        · exact hz.2
        · exact D.upward l z ⟨hJI hz.1, hz.2⟩ y (hJI hy) hlt⟩)
      (hxJ l) (fun hx => hx.2 (D.mem l)) (fun y hy hlt => ⟨hy, D.exhaust l y (hJI hy) hlt⟩)
      (J := {k // D.x k ∉ D.B l}) (z := fun k => D.x k) fun k => ⟨hxJ k, k.2⟩
    rw [hdiff] at h5
    exact ⟨g, h1, h2, h3, h4, h5, fun k hk => h6 ⟨k, hk⟩⟩
  choose g h1 h2 h3 h4 h5 h6 using key
  choose m hm h3 using h3
  obtain ⟨m₀, hm₀, hle⟩ := strong_pos_lower (Set.finite_univ (α := κ)) (f := m) fun k _ => hm k
  have hac : AcyclicPair (fun l k => g l (D.x k) ≤ 0)
      (fun l k => g l (D.x k) ≤ 0 ∧ ¬ D.x k = D.x l) := by
    have hR : ∀ l k, g l (D.x k) ≤ 0 → D.Revealed (D.x l) (D.x k) := by
      intro l k hlk
      refine ⟨l, rfl, ?_⟩
      by_contra hn
      exact absurd hlk (not_le.2 (h6 l k hn))
    exact fun l k hlk ⟨h1, h2⟩ => h (D.x l) (D.x k) (ReflTransGen.lift D.x hR _ _ hlk)
      ⟨hR _ _ h1, fun he => h2 he.symm⟩
  obtain ⟨U, lam, -, hlam, hn⟩ := (strong_matrix_iff (fun l k => g l (D.x k))
    (fun l k => D.x k = D.x l) (fun _ _ h => h.symm) fun l k h => by
      simp only [h, h4]).1 hac
  obtain ⟨u, g1, g2, g3, -, g5⟩ := strong_min_utility D.x g U lam hlam h1 h2 hm₀
    (fun k y y' hy => le_trans (mul_le_mul_of_nonneg_right (hle k trivial)
      (Finset.sum_nonneg fun i _ => sub_nonneg.2 (hy i))) (h3 k y y' hy)) h4
    (fun l k => (hn l k).1) fun l k => (hn l k).2
  exact ⟨u, g1, g2, g3, fun k y hy => g5 k y (h5 k y hy)⟩

/-- **Theorem 3.14** (Matzkin; Chambers-Echenique, p. 51), corrected: let `X` be a product of
intervals and let the budgets be bounded. A finite dataset is strongly rationalizable by a strictly
monotonic and strictly concave utility iff it satisfies SARP. -/
theorem theorem_3_14 [Finite ι] [Finite κ] [Nonempty κ] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (D : StrongBudgetData κ (Set.univ.pi I))
    (hB : ∀ k, Bornology.IsBounded (D.B k)) :
    (∃ u : (ι → ℝ) → ℝ, StrictMonoOn u (Set.univ.pi I) ∧ StrictConcaveOn ℝ (Set.univ.pi I) u ∧
      D.UtilityStronglyRationalizes u) ↔ D.SARP := by
  refine ⟨fun ⟨u, _, _, h⟩ => h.sarp, fun h => ?_⟩
  obtain ⟨u, -, h2, h3, h4⟩ := theorem_3_14_sufficiency hI D hB h
  exact ⟨u, h3.strictMonoOn _, h2.subset (Set.subset_univ _)
    (convex_pi fun i _ => (hI i).convex), h4⟩

/-- **Theorem 3.14** with the printed assumption that `X` is bounded, for a product of intervals. -/
theorem theorem_3_14_bounded [Finite ι] [Finite κ] [Nonempty κ] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hX : Bornology.IsBounded (Set.univ.pi I))
    (D : StrongBudgetData κ (Set.univ.pi I)) :
    (∃ u : (ι → ℝ) → ℝ, StrictMonoOn u (Set.univ.pi I) ∧ StrictConcaveOn ℝ (Set.univ.pi I) u ∧
      D.UtilityStronglyRationalizes u) ↔ D.SARP :=
  theorem_3_14 hI D fun k => hX.subset (D.subset k)

/-! ### The printed statement -/

/-- A consumption space with a slanted lower edge: `|y₀ - y₁| ≤ 1` and `1 ≤ y₀ + y₁ < 3`. -/
def strongSlantedSpace : Set (Fin 2 → ℝ) :=
  {y | y 0 - y 1 ≤ 1 ∧ y 1 - y 0 ≤ 1 ∧ 1 ≤ y 0 + y 1 ∧ y 0 + y 1 < 3}

theorem strongHalf_isClosed (k : Fin 2) :
    IsClosed {y : Fin 2 → ℝ | k = 0 → 1 ≤ 2 * y 0} := by
  by_cases hk : k = 0
  · simp only [hk, forall_const]
    exact isClosed_le (by fun_prop) (by fun_prop)
  · convert isClosed_univ
    ext y
    simp [hk]

/-- Two observations on the lower edge: `(1, 0)` from the half of the edge with `y₀ ≥ 1/2`, and
`(0, 1)` from the whole edge. -/
def strongSlantedData : StrongBudgetData (Fin 2) strongSlantedSpace where
  x k := if k = 0 then ![1, 0] else ![0, 1]
  B k := {y ∈ strongSlantedSpace | y 0 + y 1 = 1 ∧ (k = 0 → 1 ≤ 2 * y 0)}
  mem k := by fin_cases k <;> norm_num [strongSlantedSpace]
  subset _ _ hy := hy.1
  closed k := by
    refine ⟨{y | y 0 + y 1 = 1 ∧ (k = 0 → 1 ≤ 2 * y 0)}, ?_, rfl⟩
    exact IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (strongHalf_isClosed k)
  coconvex k := by
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hyB : 1 < y 0 + y 1 ∨ (k = 0 ∧ 2 * y 0 < 1) := by
      by_contra hn
      rw [not_or, not_and, not_lt] at hn
      exact hy' ⟨hy, le_antisymm hn.1 hy.2.2.1, fun h => not_lt.1 (hn.2 h)⟩
    have hzB : 1 < z 0 + z 1 ∨ (k = 0 ∧ 2 * z 0 < 1) := by
      by_contra hn
      rw [not_or, not_and, not_lt] at hn
      exact hz' ⟨hz, le_antisymm hn.1 hz.2.2.1, fun h => not_lt.1 (hn.2 h)⟩
    obtain ⟨y1, y2, y3, y4⟩ := hy
    obtain ⟨z1, z2, z3, z4⟩ := hz
    rcases ha.eq_or_lt with rfl | ha
    · refine ⟨⟨by simpa using z1, by simpa using z2, by simpa using z3, by simpa using z4⟩, ?_⟩
      simpa using hz'
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      refine ⟨⟨by simpa using y1, by simpa using y2, by simpa using y3, by simpa using y4⟩, ?_⟩
      simpa using hy'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · rintro ⟨-, h1, h2⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rcases hyB with hyB | ⟨hk, hyB⟩
      · nlinarith
      · rcases hzB with hzB | ⟨-, hzB⟩
        · nlinarith
        · have := h2 hk
          nlinarith
  upward k z hz y _ hzy hyB := by
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hzy
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hz.1.2.2.1
    have h3 := hyB.2.1
    have : z 0 + z 1 < y 0 + y 1 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> linarith
    linarith
  exhaust k y _ hky hyB := by
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hky
    have h0 := hle 0
    have h1 := hle 1
    have h3 := hyB.2.1
    have : (if k = 0 then ![1, 0] else ![0, 1] : Fin 2 → ℝ) 0 +
        (if k = 0 then ![1, 0] else ![0, 1] : Fin 2 → ℝ) 1 < y 0 + y 1 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;> linarith
    fin_cases k <;> norm_num at this <;> linarith

/-- **Theorem 3.14 is false as printed**: there is a convex and bounded consumption space in `ℝ²₊`
and a dataset with compact budgets that satisfies SARP but is not strongly rationalizable by any
strictly concave utility. The midpoint of the two chosen bundles would have to be better than one
of them, and worse. -/
theorem theorem_3_14_printed_false :
    IsConsumptionSpace strongSlantedSpace ∧ Convex ℝ strongSlantedSpace ∧
      Bornology.IsBounded strongSlantedSpace ∧ (∀ k, IsCompact (strongSlantedData.B k)) ∧
      strongSlantedData.SARP ∧
      ¬ ∃ u : (Fin 2 → ℝ) → ℝ, StrictConcaveOn ℝ strongSlantedSpace u ∧
        strongSlantedData.UtilityStronglyRationalizes u := by
  have hsub : strongSlantedSpace ⊆ Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) := by
    rintro y ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · change (0 : ℝ) ≤ y 0
        linarith
      · change (0 : ℝ) ≤ y 1
        linarith
    · fin_cases i
      · change y 0 ≤ 2
        linarith
      · change y 1 ≤ 2
        linarith
  have hbd : Bornology.IsBounded strongSlantedSpace := (Metric.isBounded_Icc _ _).subset hsub
  refine ⟨⟨fun x hx => (hsub hx).1, ?_⟩, ?_, hbd, fun k => ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2, h3, h4⟩ ε hε
    have h5 : 0 < min (ε / 2) ((3 - (x 0 + x 1)) / 4) := lt_min (by linarith) (by linarith)
    have h6 := min_le_left (ε / 2) ((3 - (x 0 + x 1)) / 4)
    have h7 := min_le_right (ε / 2) ((3 - (x 0 + x 1)) / 4)
    refine ⟨_, h5, by linarith, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply] <;> linarith
  · rintro y ⟨y1, y2, y3, y4⟩ z ⟨z1, z2, z3, z4⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hmax : a * (y 0 + y 1) + (1 - a) * (z 0 + z 1) < 3 := by
      rcases ha.eq_or_lt with rfl | ha
      · linarith
      · nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  · have hB : strongSlantedData.B k = {y | y 0 - y 1 ≤ 1 ∧ y 1 - y 0 ≤ 1 ∧ y 0 + y 1 = 1 ∧
        (k = 0 → 1 ≤ 2 * y 0)} := by
      ext y
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
        exact ⟨h1, h2, h5, h6⟩
      · rintro ⟨h1, h2, h5, h6⟩
        exact ⟨⟨h1, h2, h5.ge, by linarith⟩, h5, h6⟩
    refine Metric.isCompact_of_isClosed_isBounded ?_ (hbd.subset (strongSlantedData.subset k))
    rw [hB]
    have c1 : IsClosed {y : Fin 2 → ℝ | y 0 - y 1 ≤ 1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {y : Fin 2 → ℝ | y 1 - y 0 ≤ 1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {y : Fin 2 → ℝ | y 0 + y 1 = 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter (c3.inter (strongHalf_isClosed k)))
  · have hu : strongSlantedData.UtilityStronglyRationalizes fun y =>
        if y = ![0, 1] then 2 else if y = ![1, 0] then 1 else 0 := by
      intro k y hy hne
      fin_cases k
      · have h01 : y ≠ ![0, 1] := by
          rintro rfl
          have := hy.2.2 rfl
          norm_num at this
        have h10 : y ≠ ![1, 0] := hne
        have h3 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
          have := congrFun h 0
          norm_num at this
        change _ < (if (![1, 0] : Fin 2 → ℝ) = ![0, 1] then (2 : ℝ) else
          if (![1, 0] : Fin 2 → ℝ) = ![1, 0] then 1 else 0)
        simp [h01, h10, h3]
      · have h01 : y ≠ ![0, 1] := hne
        change _ < (if (![0, 1] : Fin 2 → ℝ) = ![0, 1] then (2 : ℝ) else
          if (![0, 1] : Fin 2 → ℝ) = ![1, 0] then 1 else 0)
        simp only [h01, ↓reduceIte]
        split_ifs <;> norm_num
    exact hu.sarp
  · rintro ⟨u, hconc, hu⟩
    have h0 : strongSlantedData.x 0 = ![1, 0] := rfl
    have h1 : strongSlantedData.x 1 = ![0, 1] := rfl
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
      have := congrFun h 0
      norm_num at this
    have hmid : (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![0, 1] =
        ![1 / 2, 1 / 2] := by
      ext i
      fin_cases i <;> norm_num
    have e1 : u ![1, 0] < u ![0, 1] := by
      have := hu 1 ![1, 0] (by constructor <;> norm_num [strongSlantedSpace]) (by rwa [h1])
      rwa [h1] at this
    have e2 : u ![1 / 2, 1 / 2] < u ![1, 0] := by
      have := hu 0 ![1 / 2, 1 / 2] (by constructor <;> norm_num [strongSlantedSpace]) (by
        rw [h0]
        intro h
        have := congrFun h 0
        norm_num at this)
      rwa [h0] at this
    have m1 : (![1, 0] : Fin 2 → ℝ) ∈ strongSlantedSpace := by norm_num [strongSlantedSpace]
    have m2 : (![0, 1] : Fin 2 → ℝ) ∈ strongSlantedSpace := by norm_num [strongSlantedSpace]
    have e3 := hconc.2 m1 m2 hne (one_half_pos (α := ℝ)) one_half_pos (add_halves 1)
    rw [hmid, smul_eq_mul, smul_eq_mul] at e3
    linarith

/-! ### Budgets given by functions -/

/-- Budgets `{y ∈ X | g k y ≤ 0}` with `g k` continuous, strictly increasing and quasiconcave on
`X`, and `g k (x k) = 0`, are general budget sets. The book (p. 51) asks for convex functions, which
is a misprint for (quasi)concave ones. -/
def strongFunctionData (X : Set (ι → ℝ)) (x : κ → ι → ℝ) (g : κ → (ι → ℝ) → ℝ)
    (hx : ∀ k, x k ∈ X) (hc : ∀ k, Continuous (g k)) (hm : ∀ k, StrictMonoOn (g k) X)
    (hq : ∀ k, QuasiconcaveOn ℝ X (g k)) (h0 : ∀ k, g k (x k) = 0) : StrongBudgetData κ X where
  x := x
  B k := {y ∈ X | g k y ≤ 0}
  mem k := ⟨hx k, (h0 k).le⟩
  subset _ _ hy := hy.1
  closed k := ⟨{y | g k y ≤ 0}, isClosed_le (hc k) continuous_const, rfl⟩
  coconvex k := by
    have h : X \ {y ∈ X | g k y ≤ 0} = {y ∈ X | 0 < g k y} := by
      ext y
      exact ⟨fun hy => ⟨hy.1, not_le.1 fun h => hy.2 ⟨hy.1, h⟩⟩,
        fun hy => ⟨hy.1, fun h => absurd h.2 (not_le.2 hy.2)⟩⟩
    rw [h]
    exact (hq k).convex_gt 0
  upward k z hz y hy hzy hyB := hz.2 ⟨hz.1, ((hm k hz.1 hy hzy).trans_le hyB.2).le⟩
  exhaust k y hy hky hyB := absurd hyB.2 (not_le.2 ((h0 k).symm.trans_lt (hm k (hx k) hy hky)))

/-- The special case of p. 51 in its correct form: concave budget functions. -/
theorem claim_3_2_2_budget_functions (hX : Convex ℝ X) (x : κ → ι → ℝ) (g : κ → (ι → ℝ) → ℝ)
    (hx : ∀ k, x k ∈ X) (hc : ∀ k, Continuous (g k)) (hm : ∀ k, StrictMonoOn (g k) X)
    (hg : ∀ k, ConcaveOn ℝ Set.univ (g k)) (h0 : ∀ k, g k (x k) = 0) :
    ∃ D : StrongBudgetData κ X, D.x = x ∧ ∀ k, D.B k = {y ∈ X | g k y ≤ 0} :=
  ⟨strongFunctionData X x g hx hc hm
    (fun k => ((hg k).subset (Set.subset_univ X) hX).quasiconcaveOn) h0, rfl, fun _ => rfl⟩

/-- **The special case on p. 51 is false as printed.** The function `y₀² + y₁² - 1` is continuous,
strictly increasing and convex on the box `[0, 2]²`, and zero at `(1, 0)`, but the complement of
the budget `{g ≤ 0}` is not convex. -/
theorem claim_3_2_2_convex_printed_false :
    ∃ g : (Fin 2 → ℝ) → ℝ, Continuous g ∧ ConvexOn ℝ (Set.Icc 0 fun _ => 2) g ∧
      StrictMonoOn g (Set.Icc 0 fun _ => 2) ∧ g ![1, 0] = 0 ∧
      ¬ Convex ℝ (Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) \
        {y ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ => 2) | g y ≤ 0}) := by
  refine ⟨fun y => y 0 ^ 2 + y 1 ^ 2 - 1, by fun_prop, ⟨convex_Icc _ _, ?_⟩, ?_, by norm_num, ?_⟩
  · intro y _ z _ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 0 - z 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 1 - z 1))]
  · intro y hy z _ hyz
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
    have h0 := hle 0
    have h1 := hle 1
    have g0 : 0 ≤ y 0 := hy.1 0
    have g1 : 0 ≤ y 1 := hy.1 1
    simp only
    have : y 0 < z 0 ∨ y 1 < z 1 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    rcases this with h | h <;> nlinarith
  · intro h
    have hbox : ∀ a b : ℝ, 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 →
        (![a, b] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) fun _ => 2 := by
      intro a b h1 h2 h3 h4
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simpa
    have h1 := h (x := ![6 / 5, 0]) ⟨hbox _ _ (by norm_num) (by norm_num) le_rfl (by norm_num),
      fun hn => by norm_num at hn⟩ (y := ![0, 6 / 5])
      ⟨hbox _ _ le_rfl (by norm_num) (by norm_num) (by norm_num), fun hn => by norm_num at hn⟩
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact h1.2 ⟨h1.1, by norm_num⟩

/-! ### Quantity discounts -/

/-- The expenditure in Figure 3.4(b): good 0 costs `p` per unit up to the quantity `q` and `p'` per
unit above; good 1 costs `r` per unit. -/
noncomputable def strongDiscountCost (p p' q r : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (if y 0 ≤ q then p * y 0 else p * q + p' * (y 0 - q)) + r * y 1

/-- With a quantity discount the expenditure is the smaller of two affine functions. -/
theorem strongDiscountCost_eq {p p' : ℝ} (h : p' < p) (q r : ℝ) (y : Fin 2 → ℝ) :
    strongDiscountCost p p' q r y = min (p * y 0) (p * q + p' * (y 0 - q)) + r * y 1 := by
  rw [strongDiscountCost]
  congr 1
  split_ifs with hy
  · rw [min_eq_left]
    nlinarith
  · rw [min_eq_right]
    nlinarith

theorem strongDiscountCost_continuous {p p' : ℝ} (h : p' < p) (q r : ℝ) :
    Continuous (strongDiscountCost p p' q r) := by
  rw [funext (strongDiscountCost_eq h q r)]
  fun_prop

theorem strongDiscountCost_strictMono {p p' r : ℝ} (hp' : 0 < p') (h : p' < p) (hr : 0 < r)
    (q : ℝ) : StrictMono (strongDiscountCost p p' q r) := by
  intro y z hyz
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
  have h0 := hle 0
  have h1 := hle 1
  have hp := hp'.trans h
  rw [strongDiscountCost_eq h, strongDiscountCost_eq h]
  have e1 : p * y 0 ≤ p * z 0 := mul_le_mul_of_nonneg_left h0 hp.le
  have e2 : p' * y 0 ≤ p' * z 0 := mul_le_mul_of_nonneg_left h0 hp'.le
  have e3 : r * y 1 ≤ r * z 1 := mul_le_mul_of_nonneg_left h1 hr.le
  have : y 0 < z 0 ∨ y 1 < z 1 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  rcases this with hlt | hlt
  · have e4 := mul_lt_mul_of_pos_left hlt hp
    have e5 := mul_lt_mul_of_pos_left hlt hp'
    exact add_lt_add_of_lt_of_le (min_lt_min e4 (by linarith)) e3
  · exact add_lt_add_of_le_of_lt (min_le_min e1 (by linarith)) (mul_lt_mul_of_pos_left hlt hr)

theorem strongDiscountCost_concave {p p' : ℝ} (h : p' < p) (q r : ℝ) :
    ConcaveOn ℝ Set.univ (strongDiscountCost p p' q r) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  rw [strongDiscountCost_eq h, strongDiscountCost_eq h, strongDiscountCost_eq h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left (min_le_left (p * y 0) (p * q + p' * (y 0 - q))) ha
  have e2 := mul_le_mul_of_nonneg_left (min_le_right (p * y 0) (p * q + p' * (y 0 - q))) ha
  have e3 := mul_le_mul_of_nonneg_left (min_le_left (p * z 0) (p * q + p' * (z 0 - q))) hb
  have e4 := mul_le_mul_of_nonneg_left (min_le_right (p * z 0) (p * q + p' * (z 0 - q))) hb
  have e5 : a * min (p * y 0) (p * q + p' * (y 0 - q)) +
      (1 - a) * min (p * z 0) (p * q + p' * (z 0 - q)) ≤
      min (p * (a * y 0 + (1 - a) * z 0)) (p * q + p' * (a * y 0 + (1 - a) * z 0 - q)) := by
    refine le_min ?_ ?_ <;> nlinarith
  nlinarith

/-- Quantity discounts, Figure 3.4(b) and pp. 50-51: budgets with a quantity discount for one good
satisfy the requirements (I)-(III), on every convex `X`. -/
theorem claim_3_2_2_quantity_discount {X : Set (Fin 2 → ℝ)} (hX : Convex ℝ X)
    (x : κ → Fin 2 → ℝ) (hx : ∀ k, x k ∈ X) (p p' q r : κ → ℝ) (hp' : ∀ k, 0 < p' k)
    (h : ∀ k, p' k < p k) (hr : ∀ k, 0 < r k) :
    ∃ D : StrongBudgetData κ X, D.x = x ∧ ∀ k, D.B k = {y ∈ X |
      strongDiscountCost (p k) (p' k) (q k) (r k) y ≤
        strongDiscountCost (p k) (p' k) (q k) (r k) (x k)} := by
  obtain ⟨D, h1, h2⟩ := claim_3_2_2_budget_functions hX x
    (fun k y => strongDiscountCost (p k) (p' k) (q k) (r k) y -
      strongDiscountCost (p k) (p' k) (q k) (r k) (x k)) hx
    (fun k => (strongDiscountCost_continuous (h k) _ _).sub continuous_const)
    (fun k y _ z _ hyz => sub_lt_sub_right
      (strongDiscountCost_strictMono (hp' k) (h k) (hr k) _ hyz) _)
    (fun k => (strongDiscountCost_concave (h k) _ _).sub (convexOn_const _ convex_univ))
    fun k => sub_self _
  refine ⟨D, h1, fun k => ?_⟩
  rw [h2 k]
  simp only [sub_nonpos]

/-- An instance of Theorem 3.14 on the box `[0, 5]²`: `(0, 3)` is bought with a quantity discount
(good 0 costs 2 up to one unit and 1 above) and `(1, 1)` with one from 3 to 2. The second bundle is
affordable in the first budget. The data satisfy SARP. -/
theorem strong_budget_instance :
    ∃ D : StrongBudgetData (Fin 2) (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5),
      D.x 0 ≠ D.x 1 ∧ D.x 1 ∈ D.B 0 ∧ (∀ k, Bornology.IsBounded (D.B k)) ∧ D.SARP := by
  have hX : Convex ℝ (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5) :=
    convex_pi fun _ _ => convex_Icc _ _
  have hxX : ∀ k : Fin 2, (if k = 0 then ![0, 3] else ![1, 1] : Fin 2 → ℝ) ∈
      Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5 := by
    intro k i _
    fin_cases k <;> fin_cases i <;> norm_num
  obtain ⟨D, h1, h2⟩ := claim_3_2_2_quantity_discount hX
    (fun k : Fin 2 => if k = 0 then ![0, 3] else ![1, 1]) hxX
    (fun k => if k = 0 then 2 else 3) (fun k => if k = 0 then 1 else 2) (fun _ => 1)
    (fun k => if k = 0 then 1 else 4) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) fun k => by fin_cases k <;> norm_num
  have h10 : D.x 1 ∈ D.B 0 := by
    rw [h2, h1]
    exact ⟨hxX 1, by norm_num [strongDiscountCost]⟩
  have h01 : D.x 0 ∉ D.B 1 := by
    rw [h2, h1]
    rintro ⟨-, h⟩
    norm_num [strongDiscountCost] at h
  have hbox : Bornology.IsBounded (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 5) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc _ _
  refine ⟨D, fun h => h01 (h ▸ D.mem 1), h10, fun k => hbox.subset (D.subset k), ?_⟩
  have hlast : ∀ y, ReflTransGen D.Revealed (D.x 1) y → (∃ k, y = D.x k) → y = D.x 1 := by
    intro y hy
    induction hy with
    | refl => exact fun _ => rfl
    | tail _ hbc ih =>
      rintro ⟨k, rfl⟩
      obtain ⟨j, hj, hk⟩ := hbc
      have hb := ih ⟨j, hj⟩
      fin_cases k
      · obtain ⟨j', hj'⟩ : ∃ j', j' = j := ⟨j, rfl⟩
        fin_cases j
        · exact absurd (hj.symm.trans hb ▸ D.mem 1 : D.x 0 ∈ D.B 1) h01
        · exact absurd hk h01
      · rfl
  rintro x y hxy ⟨⟨k, rfl, hk⟩, hne⟩
  rcases ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
  · exact hne rfl
  · fin_cases j
    · fin_cases k
      · exact hne rfl
      · exact h01 hk
    · exact hne (hlast _ hxy ⟨k, rfl⟩)

end CE.RationalDemand
