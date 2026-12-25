/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Homothetic preferences and the homothetic axiom of revealed preference

Chambers and Echenique, *Revealed Preference Theory*, §4.2.1 (pp. 60-63): homothetic preferences,
the axiom HARP, the homothetic revealed preference pair, and the steps of the proof of Theorem 4.2.
The theorem itself is in `HomotheticRationalization`.

Everything is proved for datasets whose incomes `p k · x k` need not be one and whose bundles may
be zero, with the version `GeneralHARP` of the axiom from Remark 4.3. With incomes equal to one it
is `HARP`.

* `homotheticRevealed_acyclic`: a locally nonsatiated homothetic rationalization makes the
  homothetic revealed preference pair acyclic.
* `generalHARP_of_acyclic`: acyclicity gives the axiom; the chain of p. 62.
* `exists_potential_of_cycles`: numbers `U` with `U l ≤ U k + a k l` exist when no cycle has a
  negative sum; its logarithm gives the numbers in (III).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} {X : Set (ι → ℝ)}

/-- `X` is a **cone** (Chambers-Echenique, p. 60): closed under multiplication by `α ≥ 0`. -/
def IsCone (X : Set (ι → ℝ)) : Prop := ∀ x ∈ X, ∀ α : ℝ, 0 ≤ α → α • x ∈ X

/-- A preference on `X` is **homothetic** (p. 60): `x ≽ y` implies `α x ≽ α y` for `α > 0`. -/
def HomotheticPref (R : X → X → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ x y x' y' : X, (x' : ι → ℝ) = α • (x : ι → ℝ) →
    (y' : ι → ℝ) = α • (y : ι → ℝ) → R x y → R x' y'

/-- A utility is **homothetic** on `X` when the preference it represents is, p. 60. -/
def HomotheticUtility (X : Set (ι → ℝ)) (u : (ι → ℝ) → ℝ) : Prop :=
  HomotheticPref fun x y : X => u y ≤ u x

/-- Positively homogeneous functions are homothetic utilities. -/
theorem homotheticUtility_of_homogeneous {u : (ι → ℝ) → ℝ}
    (h : ∀ α : ℝ, 0 < α → ∀ x, u (α • x) = α * u x) (X : Set (ι → ℝ)) :
    HomotheticUtility X u := by
  intro α hα x y x' y' hx hy hxy
  simp only [hx, hy, h α hα] at hxy ⊢
  exact mul_le_mul_of_nonneg_left hxy hα.le

variable [Fintype ι]

/-- The **homothetic axiom of revealed preference** (p. 61) for data with incomes one. The
sequence is `k 0, …, k L`. -/
def HARP (D : Dataset κ X) : Prop :=
  ∀ (L : ℕ) (k : ℕ → κ),
    1 ≤ D.p (k L) ⬝ᵥ D.x (k 0) * ∏ i ∈ Finset.range L, D.p (k i) ⬝ᵥ D.x (k (i + 1))

/-- The non-normalized version of HARP in Remark 4.3, p. 63. -/
def GeneralHARP (D : Dataset κ X) : Prop :=
  ∀ (L : ℕ) (k : ℕ → κ), ∏ i ∈ Finset.range (L + 1), D.p (k i) ⬝ᵥ D.x (k i) ≤
    D.p (k L) ⬝ᵥ D.x (k 0) * ∏ i ∈ Finset.range L, D.p (k i) ⬝ᵥ D.x (k (i + 1))

/-- The homothetic revealed preference relation `≽ᴴ`, p. 61. -/
def HomotheticRevealed (D : Dataset κ X) (x y : X) : Prop :=
  ∃ k, ∃ α : ℝ, 0 < α ∧ α • (x : ι → ℝ) = D.x k ∧
    D.p k ⬝ᵥ (α • (y : ι → ℝ)) ≤ D.p k ⬝ᵥ D.x k

/-- The strict homothetic revealed preference relation `≻ᴴ`, p. 61. -/
def HomotheticStrictlyRevealed (D : Dataset κ X) (x y : X) : Prop :=
  ∃ k, ∃ α : ℝ, 0 < α ∧ α • (x : ι → ℝ) = D.x k ∧
    D.p k ⬝ᵥ (α • (y : ι → ℝ)) < D.p k ⬝ᵥ D.x k

theorem homotheticRevealed_isOrderPair (D : Dataset κ X) :
    IsOrderPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D) :=
  fun _ _ ⟨k, α, h1, h2, h3⟩ => ⟨k, α, h1, h2, h3.le⟩

theorem generalHARP_iff_harp {D : Dataset κ X} (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    GeneralHARP D ↔ HARP D := by
  simp only [GeneralHARP, HARP, hn, Finset.prod_const_one]

/-! ### Expenditures -/

theorem expenditure_nonneg (hX : ∀ x ∈ X, 0 ≤ x) (D : Dataset κ X) (k l : κ) :
    0 ≤ D.p k ⬝ᵥ D.x l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos k i).le (hX _ (D.mem l) i)

theorem expenditure_pos (hX : ∀ x ∈ X, 0 ≤ x) (D : Dataset κ X) (k : κ) {l : κ}
    (h : D.x l ≠ 0) : 0 < D.p k ⬝ᵥ D.x l := by
  have := D.p_strictMono k (lt_of_le_of_ne (hX _ (D.mem l)) h.symm)
  rwa [dotProduct_zero] at this

theorem ne_zero_of_normalized {D : Dataset κ X} (hn : ∀ k, D.p k ⬝ᵥ D.x k = 1) (k : κ) :
    D.x k ≠ 0 := by
  intro h
  have := hn k
  rw [h, dotProduct_zero] at this
  exact zero_ne_one this

/-! ### From a rationalization to acyclicity -/

/-- **The meaning of `≽ᴴ`** (Chambers-Echenique, p. 61): every homothetic weak rationalization
contains `≽ᴴ`, and a locally nonsatiated one ranks `≻ᴴ` strictly. -/
theorem claim_4_2_homotheticRevealed (hc : IsCone X) {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (hh : HomotheticPref R) (h : D.WeaklyRationalizes R) :
    (∀ x y, HomotheticRevealed D x y → R x y) ∧
      (LocallyNonsatiated R → ∀ x y, HomotheticStrictlyRevealed D x y → StrictPart R x y) := by
  have back : ∀ (α : ℝ), 0 < α → ∀ z : ι → ℝ, z = α⁻¹ • α • z := fun α hα z => by
    rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have key : ∀ x y, HomotheticRevealed D x y → R x y := by
    rintro x y ⟨k, α, hα, hx, hy⟩
    have h1 := h k ⟨α • y, hc _ y.2 α hα.le⟩ hy
    refine hh α⁻¹ (inv_pos.2 hα) _ _ _ _ ?_ ?_ h1
    · exact (back α hα _).trans (congrArg (α⁻¹ • ·) hx)
    · exact back α hα _
  refine ⟨key, fun hl x y hxy => ⟨key x y (homotheticRevealed_isOrderPair D _ _ hxy), ?_⟩⟩
  obtain ⟨k, α, hα, hx, hy⟩ := hxy
  intro hyx
  have h1 : StrictPart R ⟨D.x k, D.mem k⟩ ⟨α • y, hc _ y.2 α hα.le⟩ :=
    h.of_strictlyRevealed hR hl ⟨k, rfl, hy⟩
  exact h1.2 (hh α hα y x _ _ rfl hx.symm hyx)

/-- (I) implies (V) in Theorem 4.2, for arbitrary incomes. -/
theorem homotheticRevealed_acyclic (hc : IsCone X) {D : Dataset κ X} {R : X → X → Prop}
    (hR : IsPreference R) (hl : LocallyNonsatiated R) (hh : HomotheticPref R)
    (h : D.WeaklyRationalizes R) :
    AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D) :=
  have hs := claim_4_2_homotheticRevealed hc hR hh h
  hR.trans.acyclicPair.of_extends ⟨hs.1, hs.2 hl⟩

/-! ### From acyclicity to the axiom -/

/-- The chain of pp. 62-63: along a sequence of nonzero observed bundles, with
`s n = ∏_{i < n} (p · x next) / (p · x own)`, the bundle `x (k 0)` is homothetically revealed
preferred to `x (k n) / s n`, through a chain of comparisons. So acyclicity implies the axiom. -/
theorem generalHARP_of_acyclic (hX : ∀ x ∈ X, 0 ≤ x) (hc : IsCone X) {D : Dataset κ X}
    (h : AcyclicPair (HomotheticRevealed D) (HomotheticStrictlyRevealed D)) :
    GeneralHARP D := by
  intro L k
  have hnn := expenditure_nonneg hX D
  by_cases hz : ∃ i ∈ Finset.range (L + 1), D.x (k i) = 0
  · obtain ⟨i, hi, h0⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [h0, dotProduct_zero])]
    exact mul_nonneg (hnn _ _) (Finset.prod_nonneg fun _ _ => hnn _ _)
  have hne : ∀ i ≤ L, D.x (k i) ≠ 0 := fun i hi h0 =>
    hz ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), h0⟩
  set c : ℕ → ℝ := fun i => D.p (k i) ⬝ᵥ D.x (k (i + 1)) with hcdef
  set d : ℕ → ℝ := fun i => D.p (k i) ⬝ᵥ D.x (k i) with hddef
  have hcpos : ∀ i < L, 0 < c i := fun i hi => expenditure_pos hX D _ (hne _ hi)
  have hdpos : ∀ i ≤ L, 0 < d i := fun i hi => expenditure_pos hX D _ (hne _ hi)
  let s : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, c i / d i
  have hs : ∀ n ≤ L, 0 < s n := fun n hn => Finset.prod_pos fun i hi =>
    have hi' := (Finset.mem_range.1 hi).trans_le hn
    div_pos (hcpos i hi') (hdpos i hi'.le)
  let z : ℕ → X := fun n => ⟨|(s n)⁻¹| • D.x (k n), hc _ (D.mem _) _ (abs_nonneg _)⟩
  have hzn : ∀ n ≤ L, (z n : ι → ℝ) = (s n)⁻¹ • D.x (k n) := fun n hn => by
    simp only [z, abs_of_pos (inv_pos.2 (hs n hn))]
  have hself : ∀ n ≤ L, s n • (z n : ι → ℝ) = D.x (k n) := fun n hn => by
    rw [hzn n hn, smul_smul, mul_inv_cancel₀ (hs n hn).ne', one_smul]
  have hchain : ∀ n ≤ L, ReflTransGen (HomotheticRevealed D) (z 0) (z n) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      have hn' : n ≤ L := (Nat.le_succ n).trans hn
      refine (ih hn').tail ⟨k n, s n, hs n hn', hself n hn', le_of_eq ?_⟩
      have h1 : s (n + 1) = s n * (c n / d n) := Finset.prod_range_succ _ _
      have h2 := (hs n hn').ne'
      have h3 := (hcpos n hn).ne'
      have h4 := (hdpos n hn').ne'
      rw [hzn _ hn, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1]
      change s n * ((s n * (c n / d n))⁻¹ * c n) = d n
      field_simp
  have hend : ¬ D.p (k L) ⬝ᵥ (s L • (z 0 : ι → ℝ)) < D.p (k L) ⬝ᵥ D.x (k L) := fun hlt =>
    h _ _ (hchain L le_rfl) ⟨k L, s L, hs L le_rfl, hself L le_rfl, hlt⟩
  have h0 : (z 0 : ι → ℝ) = D.x (k 0) := by
    rw [hzn 0 (Nat.zero_le _)]
    simp [s]
  rw [h0, dotProduct_smul, smul_eq_mul, not_lt] at hend
  have hP : 0 < ∏ i ∈ Finset.range L, d i :=
    Finset.prod_pos fun i hi => hdpos i (Finset.mem_range.1 hi).le
  have hsL : s L * ∏ i ∈ Finset.range L, d i = ∏ i ∈ Finset.range L, c i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi =>
      div_mul_cancel₀ _ (hdpos i (Finset.mem_range.1 hi).le).ne'
  rw [Finset.prod_range_succ]
  calc (∏ i ∈ Finset.range L, d i) * (D.p (k L) ⬝ᵥ D.x (k L))
      ≤ (∏ i ∈ Finset.range L, d i) * (s L * (D.p (k L) ⬝ᵥ D.x (k 0))) :=
        mul_le_mul_of_nonneg_left hend hP.le
    _ = (D.p (k L) ⬝ᵥ D.x (k 0)) * (s L * ∏ i ∈ Finset.range L, d i) := by ring
    _ = _ := by rw [hsL]

/-! ### Potentials -/

/-- If no cycle has a negative sum, there are numbers `U` with `U l ≤ U k + a k l`: the infima of
the sums over paths, p. 62. The set of indices may be infinite. -/
theorem exists_potential_of_cycles {κ : Type*} (a : κ → κ → ℝ)
    (h : ∀ (L : ℕ) (k : ℕ → κ), k L = k 0 → 0 ≤ ∑ i ∈ Finset.range L, a (k i) (k (i + 1))) :
    ∃ U : κ → ℝ, ∀ k l, U l ≤ U k + a k l := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨o⟩⟩
  · exact ⟨fun _ => 0, fun k => hκ.elim k⟩
  let P : κ → Set ℝ := fun l => {r | ∃ (L : ℕ) (k : ℕ → κ), k 0 = o ∧ k L = l ∧
    r = ∑ i ∈ Finset.range L, a (k i) (k (i + 1))}
  have hsnoc : ∀ {m l r}, r ∈ P m → r + a m l ∈ P l := by
    rintro m l r ⟨L, k, h0, hL, rfl⟩
    refine ⟨L + 1, fun i => if i ≤ L then k i else l, by simp [h0], by simp, ?_⟩
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [hi'.le, Nat.succ_le_of_lt hi', ↓reduceIte]
    · simp [hL]
  have hclosed : ∀ r ∈ P o, 0 ≤ r := by
    rintro r ⟨L, k, h0, hL, rfl⟩
    exact h L k (hL.trans h0.symm)
  have hne : ∀ l, (P l).Nonempty := fun l =>
    ⟨0 + a o l, hsnoc ⟨0, fun _ => o, rfl, rfl, by simp⟩⟩
  have hbdd : ∀ l, BddBelow (P l) := fun l =>
    ⟨-a l o, fun r hr => by linarith [hclosed _ (hsnoc (l := o) hr)]⟩
  refine ⟨fun l => sInf (P l), fun k l => ?_⟩
  have : sInf (P l) - a k l ≤ sInf (P k) := le_csInf (hne k) fun r hr => by
    linarith [csInf_le (hbdd l) (hsnoc (l := l) hr)]
  linarith

/-- (II) implies (III) in Theorem 4.2 for arbitrary incomes and bundles: the axiom gives numbers
`U k ≥ 0`, positive exactly at the nonzero bundles, with `U k p l · x l ≤ U l p l · x k`. -/
theorem GeneralHARP.exists_numbers (hX : ∀ x ∈ X, 0 ≤ x) {D : Dataset κ X}
    (h : GeneralHARP D) : ∃ U : κ → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ k, 0 < U k ↔ D.x k ≠ 0) ∧
      ∀ k l, U k * (D.p l ⬝ᵥ D.x l) ≤ U l * (D.p l ⬝ᵥ D.x k) := by
  classical
  let S := {k // D.x k ≠ 0}
  have hpos : ∀ k l : S, 0 < D.p k ⬝ᵥ D.x l := fun k l => expenditure_pos hX D k l.2
  obtain ⟨V, hV⟩ := exists_potential_of_cycles
    (fun k l : S => Real.log (D.p k ⬝ᵥ D.x l / D.p k ⬝ᵥ D.x k)) (by
      intro L k hk
      rcases L with - | L
      · simp
      rw [← Real.log_prod fun i _ => (div_pos (hpos _ _) (hpos _ _)).ne']
      refine Real.log_nonneg ?_
      rw [Finset.prod_div_distrib, one_le_div (Finset.prod_pos fun i _ => hpos _ _)]
      have := h L fun i => (k i : κ)
      rw [Finset.prod_range_succ (fun i => D.p (k i) ⬝ᵥ D.x (k (i + 1))), hk, mul_comm]
      exact this)
  refine ⟨fun k => if hk : D.x k ≠ 0 then Real.exp (V ⟨k, hk⟩) else 0, fun k => ?_, fun k => ?_,
    fun k l => ?_⟩
  · dsimp only
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  · dsimp only
    split_ifs with hk
    · exact iff_of_true (Real.exp_pos _) hk
    · exact iff_of_false (lt_irrefl _) hk
  · by_cases hk : D.x k ≠ 0
    · by_cases hl : D.x l ≠ 0
      · simp only [hk, hl, ne_eq, not_false_eq_true, ↓reduceDIte]
        have h1 := Real.exp_le_exp.2 (hV ⟨l, hl⟩ ⟨k, hk⟩)
        rw [Real.exp_add, Real.exp_log (div_pos (hpos ⟨l, hl⟩ ⟨k, hk⟩) (hpos ⟨l, hl⟩ ⟨l, hl⟩)),
          ← mul_div_assoc, le_div_iff₀ (hpos ⟨l, hl⟩ ⟨l, hl⟩)] at h1
        exact h1
      · rw [not_not] at hl
        simp [hl]
    · rw [not_not] at hk
      simp [hk]

end CE.DemandProduction
