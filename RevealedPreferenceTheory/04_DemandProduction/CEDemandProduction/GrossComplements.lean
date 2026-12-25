/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.GrossRational
import CERationalDemand.StrongConcave
import Mathlib.Order.Zorn

/-!
# Gross complements

Chambers and Echenique, *Revealed Preference Theory*, Section 4.2.4 (pp. 66-68): gross complements
for two goods, the two necessary conditions of Figure 4.3, and Theorem 4.8 (Chambers, Echenique and
Shmaya, 2010), which the book states without proof.

The proof of sufficiency is our own. Write `s = p₁ x₁` for the expenditure on good 1. For two
observations `(p, x)`, `(q, y)` the two conditions of the theorem together say
(`gross_compat_of_conditions`)

  if `x₁ > y₁` and `x₂ < y₂` then `p₁ x₁ ≤ q₁ y₁`,

the relation `GrossCompat`. Given observations with this property and a new price `p`, an
observation `(q, y)` allows exactly the expenditures between the smallest and the largest of
`p₁ y₁`, `q₁ y₁` and `1 - p₂ y₂`. Two such intervals always meet, so all of them have a common
point: the data can be extended to the price `p`. Zorn's lemma extends them to all prices, and
`GrossCompat` for all prices gives gross complements and the weak axiom, hence a rational demand
function by `gross_rational_iff_weakAxiom`. Finiteness of the data is not needed.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- **Gross complements** (p. 66): demand at income one is weakly decreasing in the price vector. -/
def GrossComplements {ι : Type*} (d : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ p q : ι → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → p ≤ q → d q ≤ d p

/-- Gross complements at one income and at all incomes are the same (pp. 66-67). -/
theorem claim_4_2_4_complements_income {ι : Type*} (d : (ι → ℝ) → ι → ℝ) :
    GrossComplements d ↔ ∀ m : ℝ, 0 ≤ m →
      GrossComplements fun p => if m = 0 then 0 else d (m⁻¹ • p) := by
  constructor
  · intro h m hm p q hp hq hpq
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · simp only [hm.ne', ↓reduceIte]
      exact h _ _ (fun i => mul_pos (inv_pos.2 hm) (hp i)) (fun i => mul_pos (inv_pos.2 hm) (hq i))
        (smul_le_smul_of_nonneg_left hpq (inv_pos.2 hm).le)
  · intro h
    simpa using h 1 zero_le_one

/-- The value of a bundle of two goods, with the goods in either order. -/
theorem gross_dot {i j : Fin 2} (h : i ≠ j) (p x : Fin 2 → ℝ) :
    p ⬝ᵥ x = p i * x i + p j * x j := by
  rw [dotProduct, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl | exact add_comm _ _

/-! ### Necessity: the arguments of Figure 4.3 -/

/-- **The first necessary condition** (Chambers-Echenique, p. 67, Figure 4.3(a)-(b)): the
coordinatewise maximum of two demands is affordable in the larger budget of the prices `p ⊓ q`, and
in every budget larger than both. -/
theorem claim_4_2_4_larger_budget {ι : Type*} [Fintype ι] {d : (ι → ℝ) → ι → ℝ}
    (he : ExhaustsIncome d) (hc : GrossComplements d) {p q r : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i) (hrp : r ≤ p) (hrq : r ≤ q) :
    r ⬝ᵥ (d p ⊔ d q) ≤ 1 :=
  (strong_dot_le hr (sup_le (hc r p hr hp hrp) (hc r q hr hq hrq))).trans (he r hr).2.le

/-- **The second necessary condition** (Chambers-Echenique, p. 67, Figure 4.3(c)-(d)): if the bundle
at `q` is affordable at `p` and good `i` is dearer at `p`, then no less of the other good is bought
at `p`. Otherwise demand at the dotted prices `r` (the price `q i` of good `i`, and the bundle
`d p` on the budget line) would be larger than `d q` and violate the weak axiom with `d p`. -/
theorem claim_4_2_4_no_opposite_changes {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (he : ExhaustsIncome d)
    (hW : DemandWeakAxiom d) (hc : GrossComplements d) {p q : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {i j : Fin 2} (hij : i ≠ j) (h1 : p ⬝ᵥ d q ≤ 1) (h2 : q i < p i) :
    d q j ≤ d p j := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hx0, hx⟩ := he p hp
  obtain ⟨hy0, hy⟩ := he q hq
  rw [gross_dot hij] at h1 hx hy
  have hxi : 0 ≤ d p i := hx0 i
  have hxj : 0 ≤ d p j := hx0 j
  rcases le_or_gt (q j) (p j) with h3 | h3
  · have hle : q ≤ p := by
      intro n
      have : n = i ∨ n = j := by lia
      rcases this with rfl | rfl
      exacts [h2.le, h3]
    have h4 : d p i ≤ d q i := hc q p hq hp hle i
    have h5 := mul_lt_mul_of_pos_left hlt (hp j)
    have h6 := mul_le_mul_of_nonneg_left h4 (hp i).le
    linarith
  · have h4 : 1 < q ⬝ᵥ d p := by
      by_contra h
      have := hW p q hp hq (by rw [gross_dot hij]; exact h1) (not_lt.1 h)
      exact hlt.ne (congrFun this j)
    rw [gross_dot hij] at h4
    have hqx : q i * d p i ≤ p i * d p i := mul_le_mul_of_nonneg_right h2.le hxi
    have hxj' : 0 < d p j := by
      refine lt_of_le_of_ne hxj fun h => ?_
      rw [← h] at hx h4
      linarith
    have hsmall : q i * d p i < 1 := by
      have := mul_pos (hp j) hxj'
      linarith
    let r : Fin 2 → ℝ := fun n => if n = i then q i else (1 - q i * d p i) / d p j
    have hri : r i = q i := by simp [r]
    have hrj : r j = (1 - q i * d p i) / d p j := by simp [r, hij.symm]
    have hrj' : r j * d p j = 1 - q i * d p i := by rw [hrj]; field_simp
    have hr : ∀ n, 0 < r n := by
      intro n
      have : n = i ∨ n = j := by lia
      rcases this with rfl | rfl
      · rw [hri]; exact hq _
      · rw [hrj]; exact div_pos (by linarith) hxj'
    have hrq : r ≤ q := by
      intro n
      have : n = i ∨ n = j := by lia
      rcases this with rfl | rfl
      · exact hri.le
      · refine le_of_mul_le_mul_right ?_ hxj'
        linarith
    have h5 : d q j ≤ d r j := hc r q hr hq hrq j
    have h6 : r ⬝ᵥ d p ≤ 1 := by rw [gross_dot hij, hri]; linarith
    have hz := (he r hr).2
    rw [gross_dot hij, hri] at hz
    have hpr : p j ≤ r j := le_of_mul_le_mul_right (by linarith) hxj'
    have h7 : r j * (d r j - d p j) = q i * (d p i - d r i) := by linarith
    have h8 : 0 < d r j - d p j := by linarith
    have h9 : 0 < d p i - d r i := by
      by_contra h
      have e1 := mul_nonpos_of_nonneg_of_nonpos (hq i).le (not_lt.1 h)
      have e2 := mul_pos (hr j) h8
      linarith
    have h10 := mul_le_mul_of_nonneg_right hpr h8.le
    have h11 := mul_le_mul_of_nonneg_right h2.le h9.le
    have h12 : p ⬝ᵥ d r ≤ 1 := by
      rw [gross_dot hij]
      linarith
    have h13 := hW p r hp hr h12 h6
    rw [h13] at hlt
    exact hlt.not_ge h5

/-! ### The two conditions on data -/

variable {κ : Type*}

/-- The first condition of Theorem 4.8 (p. 68). -/
def GrossConditionOne (D : Dataset κ (Orthant (Fin 2))) : Prop :=
  ∀ k l, (D.p k ⊓ D.p l) ⬝ᵥ (D.x k ⊔ D.x l) ≤ 1

/-- The second condition of Theorem 4.8 (p. 68). -/
def GrossConditionTwo (D : Dataset κ (Orthant (Fin 2))) : Prop :=
  ∀ k l, ∀ i j : Fin 2, i ≠ j → D.p k ⬝ᵥ D.x l ≤ 1 → D.p l i < D.p k i → D.x l j ≤ D.x k j

/-- **The second condition strengthens WARP** (Chambers-Echenique, p. 67), for data with incomes
equal to one. -/
theorem claim_4_2_4_strengthens_warp (D : Dataset κ (Orthant (Fin 2)))
    (h1 : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h : GrossConditionTwo D) : D.WARP := by
  intro k l hkl hlk
  rw [h1] at hkl hlk
  have hx := h1 k
  have hy := h1 l
  have hx0 : ∀ i, 0 ≤ D.x k i := D.mem k
  have hy0 : ∀ i, 0 ≤ D.x l i := D.mem l
  obtain ⟨i, hi⟩ : ∃ i, D.p l i < D.p k i := by
    by_contra hc
    push Not at hc
    have : D.p k ⬝ᵥ D.x k ≤ D.p l ⬝ᵥ D.x k :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (hx0 i)
    linarith
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
    fin_cases i
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  have h2 := h k l i j hij hkl hi
  rw [gross_dot hij] at hkl hlk hx hy
  rcases le_or_gt (D.p l j) (D.p k j) with h3 | h3
  · have e1 := mul_le_mul_of_nonneg_right h3 (hy0 j)
    have e2 := mul_le_mul_of_nonneg_right hi.le (hy0 i)
    have e3 : (D.p k i - D.p l i) * D.x l i = 0 := by nlinarith
    have e4 : D.x l i = 0 := (mul_eq_zero.1 e3).resolve_left (sub_pos.2 hi).ne'
    rw [e4] at hy
    have e5 := mul_le_mul_of_nonneg_left h2 (D.price_pos l j).le
    have e6 := mul_nonneg (D.price_pos l i).le (hx0 i)
    linarith
  · have h4 := h l k j i hij.symm (by rw [gross_dot hij]; exact hlk.le) h3
    have e1 := mul_le_mul_of_nonneg_right h3.le (sub_nonneg.2 h2)
    have e2 := mul_le_mul_of_nonneg_right hi.le (sub_nonneg.2 h4)
    linarith

/-- Compatibility of the observation `(a.1, a.2)` of prices and bundle with `(b.1, b.2)`: whenever
`a` has more of good 1 and less of good 2, it spends no more on good 1. -/
def GrossCompat (a b : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  b.2 0 < a.2 0 → a.2 1 < b.2 1 → a.1 0 * a.2 0 ≤ b.1 0 * b.2 0

/-- An observation with strictly positive prices, a nonnegative bundle and income one. -/
def GrossObservation (a : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  (∀ i, 0 < a.1 i) ∧ 0 ≤ a.2 ∧ a.1 0 * a.2 0 + a.1 1 * a.2 1 = 1

/-- The two conditions of Theorem 4.8 give compatibility. -/
theorem gross_compat_of_conditions {D : Dataset κ (Orthant (Fin 2))}
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h1 : GrossConditionOne D) (h2 : GrossConditionTwo D) (k l : κ) :
    GrossCompat (D.p k, D.x k) (D.p l, D.x l) := by
  intro hx0 hx1
  simp only at hx0 hx1 ⊢
  by_contra hs
  rw [not_le] at hs
  have hk := h k
  have hl := h l
  have c1 := h1 k l
  have c2 := h2 k l 0 1 (by decide)
  have c3 := h2 l k 1 0 (by decide)
  have p0 := D.price_pos k 0
  have p1 := D.price_pos k 1
  have q0 := D.price_pos l 0
  have q1 := D.price_pos l 1
  simp only [dotProduct, Fin.sum_univ_two, Pi.inf_apply, Pi.sup_apply] at hk hl c1 c2 c3
  rw [sup_eq_left.2 hx0.le, sup_eq_right.2 hx1.le] at c1
  have e1 := mul_lt_mul_of_pos_left hx1 p1
  have e0 := mul_lt_mul_of_pos_left hx0 q0
  rcases le_or_gt (D.p k 0) (D.p l 0) with a | a <;>
    rcases le_or_gt (D.p k 1) (D.p l 1) with b | b
  · rw [inf_eq_left.2 a, inf_eq_left.2 b] at c1
    linarith
  · rw [inf_eq_left.2 a, inf_eq_right.2 b.le] at c1
    linarith
  · rcases b.eq_or_lt with b | b
    · rw [inf_eq_right.2 a.le, ← b, inf_idem] at c1
      rw [← b] at hl
      linarith
    · have f1 := not_le.1 fun hc => (c2 hc a).not_gt hx1
      have f2 := not_le.1 fun hc => (c3 hc b).not_gt hx0
      have g1 := mul_lt_mul_of_pos_right b (sub_pos.2 hx1)
      have g2 := mul_lt_mul_of_pos_right a (sub_pos.2 hx0)
      linarith
  · rw [inf_eq_right.2 a.le, inf_eq_right.2 b.le] at c1
    linarith

/-! ### Extension to all prices -/

/-- **One more price.** A set of pairwise compatible observations can be extended to any price. -/
theorem gross_extend {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (hS : ∀ a ∈ S, GrossObservation a)
    (hc : ∀ a ∈ S, ∀ b ∈ S, GrossCompat a b) {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ x : Fin 2 → ℝ, GrossObservation (p, x) ∧
      ∀ a ∈ S, GrossCompat (p, x) a ∧ GrossCompat a (p, x) := by
  let lo : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun a => min (min (p 0 * a.2 0) (a.1 0 * a.2 0)) (1 - p 1 * a.2 1)
  let hi : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun a => max (max (p 0 * a.2 0) (a.1 0 * a.2 0)) (1 - p 1 * a.2 1)
  have hlohi : ∀ a ∈ S, ∀ b ∈ S, lo a ≤ hi b := by
    intro a ha b hb
    by_contra hlt
    simp only [lo, hi, not_le, max_lt_iff, lt_min_iff] at hlt
    obtain ⟨⟨⟨⟨a1, -⟩, -⟩, ⟨-, a2⟩, -⟩, ⟨-, -⟩, a3⟩ := hlt
    exact (hc a ha b hb (lt_of_mul_lt_mul_left a1 (hp 0).le)
      (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)).not_gt a2
  have hsh : ∀ a ∈ S, 0 ≤ a.1 0 * a.2 0 ∧ a.1 0 * a.2 0 ≤ 1 := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hS a ha
    have : 0 ≤ a.1 1 * a.2 1 := mul_nonneg (h1 1).le (h2 1)
    exact ⟨mul_nonneg (h1 0).le (h2 0), by linarith⟩
  let T : Set ℝ := insert 0 (lo '' S)
  have hT1 : ∀ t ∈ T, t ≤ 1 := by
    rintro t (rfl | ⟨a, ha, rfl⟩)
    · exact zero_le_one
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hsh a ha).2
  have hT0 : T.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hbdd : BddAbove T := ⟨1, hT1⟩
  have hs0 : 0 ≤ sSup T := le_csSup hbdd (Set.mem_insert _ _)
  have hs1 : sSup T ≤ 1 := csSup_le hT0 hT1
  have hslo : ∀ a ∈ S, lo a ≤ sSup T := fun a ha =>
    le_csSup hbdd (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
  have hshi : ∀ b ∈ S, sSup T ≤ hi b := by
    intro b hb
    refine csSup_le hT0 ?_
    rintro t (rfl | ⟨a, ha, rfl⟩)
    · exact (hsh b hb).1.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact hlohi a ha b hb
  generalize sSup T = s at hs0 hs1 hslo hshi
  have hx0 : p 0 * (s / p 0) = s := by field_simp [(hp 0).ne']
  have hx1 : p 1 * ((1 - s) / p 1) = 1 - s := by field_simp [(hp 1).ne']
  refine ⟨![s / p 0, (1 - s) / p 1], ⟨hp, ?_, ?_⟩, fun a ha => ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact div_nonneg hs0 (hp 0).le
    · exact div_nonneg (sub_nonneg.2 hs1) (hp 1).le
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1]
    ring
  · intro h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0] at h0 h1 ⊢
    have h0 := mul_lt_mul_of_pos_left h0 (hp 0)
    have h1 := mul_lt_mul_of_pos_left h1 (hp 1)
    rw [hx0] at h0
    rw [hx1] at h1
    have := hshi a ha
    simp only [hi, le_max_iff] at this
    rcases this with (h | h) | h
    · exact absurd h h0.not_ge
    · exact h
    · linarith
  · intro h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0] at h0 h1 ⊢
    have h0 := mul_lt_mul_of_pos_left h0 (hp 0)
    have h1 := mul_lt_mul_of_pos_left h1 (hp 1)
    rw [hx0] at h0
    rw [hx1] at h1
    have := hslo a ha
    simp only [lo, min_le_iff] at this
    rcases this with (h | h) | h
    · exact absurd h h0.not_ge
    · exact h
    · linarith

/-- Compatible observations at the same prices have the same bundle. -/
theorem gross_compat_unique {p x y : Fin 2 → ℝ} (hx : GrossObservation (p, x))
    (hy : GrossObservation (p, y)) (h1 : GrossCompat (p, x) (p, y))
    (h2 : GrossCompat (p, y) (p, x)) : x = y := by
  obtain ⟨hp, -, hx⟩ := hx
  obtain ⟨-, -, hy⟩ := hy
  simp only [GrossCompat] at *
  have h0 : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with h | h | h
    · have e := mul_lt_mul_of_pos_left h (hp 0)
      exact absurd (h2 h (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)) e.not_ge
    · exact h
    · have e := mul_lt_mul_of_pos_left h (hp 0)
      exact absurd (h1 h (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)) e.not_ge
  rw [h0] at hx
  have h3 : x 1 = y 1 := mul_left_cancel₀ (hp 1).ne' (by linarith)
  funext i
  fin_cases i
  exacts [h0, h3]

/-- Compatible observations extend to a demand function with pairwise compatible values. -/
theorem gross_exists_demand {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hS : ∀ a ∈ S, GrossObservation a) (hc : ∀ a ∈ S, ∀ b ∈ S, GrossCompat a b) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, (∀ p, (∀ i, 0 < p i) → GrossObservation (p, d p)) ∧
      (∀ p q, (∀ i, 0 < p i) → (∀ i, 0 < q i) → GrossCompat (p, d p) (q, d q)) ∧
      ∀ a ∈ S, d a.1 = a.2 := by
  classical
  obtain ⟨M, hSM, hM⟩ := zorn_subset_nonempty
    {T : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) |
      (∀ a ∈ T, GrossObservation a) ∧ ∀ a ∈ T, ∀ b ∈ T, GrossCompat a b}
    (by
      intro C hC hchain _
      refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun T hT => Set.subset_sUnion_of_mem hT⟩
      · rintro a ⟨T, hT, ha⟩
        exact (hC hT).1 a ha
      · rintro a ⟨T, hT, ha⟩ b ⟨U, hU, hb⟩
        rcases hchain.total hT hU with h | h
        · exact (hC hU).2 a (h ha) b hb
        · exact (hC hT).2 a ha b (h hb))
    S ⟨hS, hc⟩
  obtain ⟨hM1, hM2⟩ := hM.prop
  have hall : ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) → ∃ x, (p, x) ∈ M := by
    intro p hp
    obtain ⟨x, hx, hxc⟩ := gross_extend hM1 hM2 hp
    refine ⟨x, ?_⟩
    have h1 : insert (p, x) M ⊆ M := by
      refine hM.le_of_ge ⟨?_, ?_⟩ (Set.subset_insert _ _)
      · rintro a (rfl | ha)
        exacts [hx, hM1 a ha]
      · rintro a (rfl | ha) b (rfl | hb)
        · exact fun h => absurd h (lt_irrefl _)
        · exact (hxc b hb).1
        · exact (hxc a ha).2
        · exact hM2 a ha b hb
    exact h1 (Set.mem_insert _ _)
  choose! d hd using hall
  refine ⟨d, fun p hp => hM1 _ (hd p hp), fun p q hp hq => hM2 _ (hd p hp) _ (hd q hq), ?_⟩
  rintro ⟨p, x⟩ ha
  have h1 := hS _ ha
  exact gross_compat_unique (hM1 _ (hd p h1.1)) h1 (hM2 _ (hd p h1.1) _ (hSM ha))
    (hM2 _ (hSM ha) _ (hd p h1.1))

/-- Compatibility gives monotonicity in prices. -/
theorem gross_compat_mono {p q x y : Fin 2 → ℝ} (hx : GrossObservation (p, x))
    (hy : GrossObservation (q, y)) (h1 : GrossCompat (p, x) (q, y))
    (h2 : GrossCompat (q, y) (p, x)) (hpq : p ≤ q) : y ≤ x := by
  obtain ⟨hp, hx0, hx⟩ := hx
  obtain ⟨hq, hy0, hy⟩ := hy
  simp only [GrossCompat] at *
  have e0 := mul_le_mul_of_nonneg_right (hpq 0) (hy0 0)
  have e1 := mul_le_mul_of_nonneg_right (hpq 1) (hy0 1)
  simp only at e0 e1
  have a0 : y 0 ≤ x 0 := by
    by_contra h
    rw [not_le] at h
    have e := mul_lt_mul_of_pos_left h (hp 0)
    have := h2 h (lt_of_mul_lt_mul_left (by linarith) (hp 1).le)
    linarith
  have a1 : y 1 ≤ x 1 := by
    by_contra h
    rw [not_le] at h
    have e := mul_lt_mul_of_pos_left h (hp 1)
    have := h1 (lt_of_mul_lt_mul_left (by linarith) (hp 0).le) h
    linarith
  intro i
  fin_cases i
  exacts [a0, a1]

/-- Compatibility gives one half of the weak axiom: if both bundles are affordable at both prices,
the first does not have more of good 1. -/
theorem gross_compat_weak {p q x y : Fin 2 → ℝ} (hx : GrossObservation (p, x))
    (hy : GrossObservation (q, y)) (h1 : GrossCompat (p, x) (q, y))
    (a1 : p 0 * y 0 + p 1 * y 1 ≤ 1) (a2 : q 0 * x 0 + q 1 * x 1 ≤ 1) : x 0 ≤ y 0 := by
  obtain ⟨hp, hx0, hx⟩ := hx
  obtain ⟨hq, hy0, hy⟩ := hy
  simp only [GrossCompat] at *
  have b1 : 0 ≤ x 1 := hx0 1
  by_contra h
  rw [not_le] at h
  have e0 := mul_lt_mul_of_pos_left h (hq 0)
  have h3 : x 1 < y 1 := lt_of_mul_lt_mul_left (by linarith) (hq 1).le
  have h4 := h1 h h3
  have c0 : p 0 < q 0 := by
    by_contra hc
    have hpos : 0 ≤ x 0 := hx0 0
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hpos
    linarith
  have c1 : q 1 < p 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) b1
    have := mul_lt_mul_of_pos_left h3 (hq 1)
    linarith
  have f0 := mul_lt_mul_of_pos_right c0 (sub_pos.2 h)
  have f1 := mul_lt_mul_of_pos_right c1 (sub_pos.2 h3)
  linarith

/-- Compatibility at all prices gives a rational demand function with gross complements. -/
theorem gross_rational_of_compat {d : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (h1 : ∀ p, (∀ i, 0 < p i) → GrossObservation (p, d p))
    (h2 : ∀ p q, (∀ i, 0 < p i) → (∀ i, 0 < q i) → GrossCompat (p, d p) (q, d q)) :
    RationalDemand d ∧ GrossComplements d := by
  refine ⟨(gross_rational_iff_weakAxiom d).2 ⟨fun p hp => ⟨(h1 p hp).2.1, ?_⟩, ?_⟩, ?_⟩
  · rw [dotProduct, Fin.sum_univ_two]
    exact (h1 p hp).2.2
  · intro p q hp hq a1 a2
    rw [dotProduct, Fin.sum_univ_two] at a1 a2
    have hx := h1 p hp
    have hy := h1 q hq
    have h0 : d p 0 = d q 0 := le_antisymm (gross_compat_weak hx hy (h2 p q hp hq) a1 a2)
      (gross_compat_weak hy hx (h2 q p hq hp) a2 a1)
    have ex := hx.2.2
    have ey := hy.2.2
    simp only at ex ey
    have h3 : d p 1 = d q 1 := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ (hq 1)) (le_of_mul_le_mul_left ?_ (hp 1))
      · rw [h0] at a2
        linarith
      · rw [← h0] at a1
        linarith
    funext i
    fin_cases i
    exacts [h0, h3]
  · exact fun p q hp hq hpq =>
      gross_compat_mono (h1 p hp) (h1 q hq) (h2 p q hp hq) (h2 q p hq hp) hpq

/-- Sufficiency in Theorem 4.8, for any set of observations. -/
theorem theorem_4_8_sufficiency (D : Dataset κ (Orthant (Fin 2)))
    (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (h1 : GrossConditionOne D) (h2 : GrossConditionTwo D) :
    ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (D.p k) = D.x k := by
  obtain ⟨d, hd1, hd2, hd3⟩ := gross_exists_demand (S := Set.range fun k => (D.p k, D.x k))
    (by
      rintro _ ⟨k, rfl⟩
      refine ⟨D.price_pos k, D.mem k, ?_⟩
      have := h k
      rwa [dotProduct, Fin.sum_univ_two] at this)
    (by
      rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
      exact gross_compat_of_conditions h h1 h2 k l)
  obtain ⟨a, b⟩ := gross_rational_of_compat hd1 hd2
  exact ⟨d, a, b, fun k => hd3 _ ⟨k, rfl⟩⟩

/-- Necessity in Theorem 4.8. -/
theorem theorem_4_8_necessity (D : Dataset κ (Orthant (Fin 2)))
    {d : (Fin 2 → ℝ) → Fin 2 → ℝ} (hr : RationalDemand d) (hc : GrossComplements d)
    (hd : ∀ k, d (D.p k) = D.x k) : GrossConditionOne D ∧ GrossConditionTwo D := by
  constructor
  · intro k l
    rw [← hd k, ← hd l]
    exact claim_4_2_4_larger_budget hr.exhausts hc (D.price_pos k) (D.price_pos l)
      (fun i => lt_min (D.price_pos k i) (D.price_pos l i)) inf_le_left inf_le_right
  · intro k l i j hij h1 h2
    rw [← hd l] at h1 ⊢
    rw [← hd k]
    exact claim_4_2_4_no_opposite_changes hr.exhausts hr.weakAxiom hc (D.price_pos k)
      (D.price_pos l) hij h1 h2

/-- **Theorem 4.8** (Chambers-Echenique, p. 68; Chambers, Echenique and Shmaya). For two goods and
observations with incomes equal to one there is a rational demand function with gross complements
that contains the data iff for all `k`, `l`: `(p^k ⊓ p^l) · (x^k ⊔ x^l) ≤ 1`; and for `i ≠ j`, if
`p^k · x^l ≤ 1` and `p^k_i > p^l_i`, then `x^k_j ≥ x^l_j`. The number of observations is
arbitrary. -/
theorem theorem_4_8 (D : Dataset κ (Orthant (Fin 2))) (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    (∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (D.p k) = D.x k) ↔
    ∀ k l, (D.p k ⊓ D.p l) ⬝ᵥ (D.x k ⊔ D.x l) ≤ 1 ∧
      ∀ i j : Fin 2, i ≠ j → D.p k ⬝ᵥ D.x l ≤ 1 → D.p l i < D.p k i → D.x l j ≤ D.x k j := by
  constructor
  · rintro ⟨d, hr, hc, hd⟩ k l
    obtain ⟨h1, h2⟩ := theorem_4_8_necessity D hr hc hd
    exact ⟨h1 k l, h2 k l⟩
  · intro hh
    exact theorem_4_8_sufficiency D h (fun k l => (hh k l).1) fun k l => (hh k l).2

/-! ### The examples of Figure 4.3 -/

/-- Two observations of two goods with given strictly positive prices and nonnegative bundles. -/
def grossPair (p q x y : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Dataset Bool (Orthant (Fin 2)) where
  x b := if b then y else x
  p b := if b then q else p
  mem b := by cases b <;> simp [hx, hy]
  price_pos b i := by cases b <;> simp [hp i, hq i]

/-- Data that satisfy the strong axiom extend to a rational demand function (used on p. 68): finite
data with incomes equal to one, any number of goods. -/
theorem claim_4_2_4_extension {ι : Type*} [Fintype ι] [Finite κ] [Nonempty κ] [Nonempty ι]
    (D : Dataset κ (Orthant ι)) (h : ∀ k, D.p k ⬝ᵥ D.x k = 1) (hs : D.SARP) :
    ∃ d : (ι → ℝ) → ι → ℝ, RationalDemand d ∧ ∀ k, d (D.p k) = D.x k := by
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := theorem_3_12_whole_space D hs
  have hbest : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∃ x : ι → ℝ, 0 ≤ x ∧ p ⬝ᵥ x ≤ 1 ∧
      ∀ y : ι → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ 1 → u y ≤ u x := by
    intro p hp
    have hclosed : IsClosed {x : ι → ℝ | 0 ≤ x ∧ p ⬝ᵥ x ≤ 1} :=
      (isClosed_le continuous_const continuous_id).inter
        (isClosed_le (continuous_const.dotProduct continuous_id) continuous_const)
    have hsub : {x : ι → ℝ | 0 ≤ x ∧ p ⬝ᵥ x ≤ 1} ⊆ Set.Icc 0 fun i => 1 / p i := by
      rintro x ⟨hx, hx1⟩
      refine ⟨hx, fun i => (le_div_iff₀ (hp i)).2 ?_⟩
      have : p i * x i ≤ p ⬝ᵥ x := Finset.single_le_sum (f := fun i => p i * x i)
        (fun j _ => mul_nonneg (hp j).le (hx j)) (Finset.mem_univ i)
      linarith [mul_comm (p i) (x i)]
    obtain ⟨x, ⟨hx, hx1⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isMaxOn
      ⟨0, le_rfl, by simp⟩ hu1.continuousOn
    exact ⟨x, hx, hx1, fun y hy hy1 => hmax ⟨hy, hy1⟩⟩
  choose! d hd0 hd1 hd2 using hbest
  have huniq : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ y : ι → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ 1 → u (d p) ≤ u y →
      y = d p := by
    intro p hp y hy hy1 hle
    by_contra hne
    have h1 := hu2.2 (Set.mem_univ y) (Set.mem_univ (d p)) hne one_half_pos one_half_pos
      (add_halves 1)
    have h2 := hd2 p hp ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • d p)
      (add_nonneg (smul_nonneg one_half_pos.le hy) (smul_nonneg one_half_pos.le (hd0 p hp)))
      (by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        linarith [hd1 p hp])
    simp only [smul_eq_mul] at h1
    linarith
  refine ⟨d, ⟨fun x y => u y ≤ u x, represents_self (fun x : Orthant ι => u x) |>.isPreference,
    fun x y hxy => ?_, fun p hp => ⟨⟨d p, hd0 p hp⟩, rfl, ?_⟩⟩, fun k => ?_⟩
  · have := hu3 (lt_of_strongLT hxy)
    exact ⟨this.le, this.not_ge⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hd1 p hp, fun y hy => ?_⟩, fun y hy => ?_⟩
    · by_contra hle
      exact hy.2 (hd2 p hp y y.2 (not_lt.1 hle))
    · refine Subtype.ext (huniq p hp y y.2 hy.1 ?_)
      by_contra hlt
      exact (hy.2 ⟨d p, hd0 p hp⟩ ⟨(not_le.1 hlt).le, hlt⟩).not_ge (hd1 p hp)
  · symm
    refine huniq _ (D.price_pos k) _ (D.mem k) (h k).le ?_
    by_cases he : d (D.p k) = D.x k
    · rw [he]
    · exact (hu4 k _ (by rw [h k]; exact hd1 _ (D.price_pos k)) he).le

/-- The data of Figure 4.3(a), with numbers: prices `(1/4, 1)` and `(1, 1/4)`, bundles
`(12/5, 2/5)` and `(2/5, 12/5)`. -/
noncomputable def figure_4_3_a : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1 / 4, 1] ![1, 1 / 4] ![12 / 5, 2 / 5] ![2 / 5, 12 / 5]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **Figure 4.3(a)-(b)** (pp. 67-68): the two bundles are not comparable (WARP and even the second
condition hold), but the first condition fails, so no rational demand function with gross
complements contains the data. -/
theorem claim_4_2_4_figure_4_3_a : (∀ k, figure_4_3_a.p k ⬝ᵥ figure_4_3_a.x k = 1) ∧
    figure_4_3_a.WARP ∧ GrossConditionTwo figure_4_3_a ∧ ¬ GrossConditionOne figure_4_3_a ∧
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (figure_4_3_a.p k) = figure_4_3_a.x k := by
  have h0 : ∀ k, figure_4_3_a.p k ⬝ᵥ figure_4_3_a.x k = 1 := by
    intro k
    cases k <;> norm_num [figure_4_3_a, grossPair, dotProduct, Fin.sum_univ_two]
  have h2 : GrossConditionTwo figure_4_3_a := by
    intro k l i j _ h1 h2
    cases k <;> cases l <;>
      first
        | exact absurd h2 (lt_irrefl _)
        | norm_num [figure_4_3_a, grossPair, dotProduct, Fin.sum_univ_two] at h1
  have h1 : ¬ GrossConditionOne figure_4_3_a := by
    intro h
    have := h false true
    simp only [figure_4_3_a, grossPair, dotProduct, Fin.sum_univ_two, Pi.inf_apply,
      Pi.sup_apply] at this
    norm_num at this
  exact ⟨h0, claim_4_2_4_strengthens_warp _ h0 h2, h2, h1,
    fun ⟨d, hr, hc, hd⟩ => h1 (theorem_4_8_necessity _ hr hc hd).1⟩

/-- The data of Figure 4.3(c), with numbers: prices `(1/2, 1)` and `(1, 1/2)`, bundles
`(1/2, 3/4)` and `(13/20, 7/10)`. -/
noncomputable def figure_4_3_c : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1 / 2, 1] ![1, 1 / 2] ![1 / 2, 3 / 4] ![13 / 20, 7 / 10]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **Figure 4.3(c)-(d)** (pp. 67-68): from the first to the second observation good 1 becomes
dearer and more of it is bought, good 2 becomes cheaper and less of it is bought. WARP and the first
condition hold, the second condition fails, so no rational demand function with gross complements
contains the data. The two conditions of Theorem 4.8 are therefore independent. -/
theorem claim_4_2_4_figure_4_3_c : (∀ k, figure_4_3_c.p k ⬝ᵥ figure_4_3_c.x k = 1) ∧
    figure_4_3_c.WARP ∧ GrossConditionOne figure_4_3_c ∧ ¬ GrossConditionTwo figure_4_3_c ∧
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
      RationalDemand d ∧ GrossComplements d ∧ ∀ k, d (figure_4_3_c.p k) = figure_4_3_c.x k := by
  have h0 : ∀ k, figure_4_3_c.p k ⬝ᵥ figure_4_3_c.x k = 1 := by
    intro k
    cases k <;> norm_num [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two]
  have hw : figure_4_3_c.WARP := by
    intro k l
    cases k <;> cases l <;> norm_num [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two]
  have h1 : GrossConditionOne figure_4_3_c := by
    intro k l
    cases k <;> cases l <;> simp only [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two,
      Pi.inf_apply, Pi.sup_apply] <;> norm_num
  have h2 : ¬ GrossConditionTwo figure_4_3_c := by
    intro h
    have := h true false 0 1 (by decide)
    norm_num [figure_4_3_c, grossPair, dotProduct, Fin.sum_univ_two] at this
  exact ⟨h0, hw, h1, h2, fun ⟨d, hr, hc, hd⟩ => h2 (theorem_4_8_necessity _ hr hc hd).2⟩

/-- An instance of Theorem 4.8: prices `(1/2, 1/2)` and `(1, 1/2)`, bundles `(1, 1)` and
`(2/3, 2/3)`. -/
theorem theorem_4_8_instance : ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ,
    RationalDemand d ∧ GrossComplements d ∧
      d ![1 / 2, 1 / 2] = ![1, 1] ∧ d ![1, 1 / 2] = ![2 / 3, 2 / 3] := by
  let D : Dataset Bool (Orthant (Fin 2)) :=
    grossPair ![1 / 2, 1 / 2] ![1, 1 / 2] ![1, 1] ![2 / 3, 2 / 3]
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
  obtain ⟨d, h1, h2, h3⟩ := theorem_4_8_sufficiency D
    (by intro k; cases k <;> norm_num [D, grossPair, dotProduct, Fin.sum_univ_two])
    (by
      intro k l
      cases k <;> cases l <;> simp only [D, grossPair, dotProduct, Fin.sum_univ_two,
        Pi.inf_apply, Pi.sup_apply] <;> norm_num)
    (by
      intro k l i j _
      cases k <;> cases l <;> fin_cases i <;> fin_cases j <;>
        norm_num [D, grossPair, dotProduct, Fin.sum_univ_two])
  exact ⟨d, h1, h2, h3 false, h3 true⟩

end CE.DemandProduction
