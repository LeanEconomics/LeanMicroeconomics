/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Theorems of the alternative over ordered fields

Chambers and Echenique, *Revealed Preference Theory*, §1.5, pp. 12-13: Lemma 1.12 and Lemma 1.14.

Everything is proved for an arbitrary linearly ordered field `K`, so for the real and for the
rational numbers at once, and by algebra alone. The core is Farkas' lemma for finitely many linear
functionals on a vector space of any dimension, by induction on the number of functionals. It gives
the alternative for finite systems with strict, weak and equality constraints, homogeneous
(`motzkin_functional`, `motzkin_alternative`) and with constants on the right-hand side
(`motzkin_functional_affine`, `motzkin_affine`). The printed lemmas and the classical forms of
Farkas, Gordan and Stiemke follow.
-/

namespace CE.Foundations

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-! ### Linear functionals -/

/-- Farkas' lemma for functionals indexed by `Fin n`. -/
theorem farkas_functional_fin (n : ℕ) : ∀ (a : Fin n → V →ₗ[K] K) (b : V →ₗ[K] K),
    (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) →
      ∃ η : Fin n → K, (∀ i, 0 ≤ η i) ∧ ∀ x, b x = ∑ i, η i * a i x := by
  induction n with
  | zero =>
    intro a b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x fun i => i.elim0
    have h2 := h (-x) fun i => i.elim0
    rw [map_neg] at h2
    simpa using le_antisymm (by linarith) h1
  | succ n ih =>
    intro a b h
    by_cases hc : ∀ x, (∀ i : Fin n, 0 ≤ a i.succ x) → 0 ≤ b x
    · obtain ⟨η, hη, hb⟩ := ih (fun i => a i.succ) b hc
      refine ⟨Fin.cons 0 η, fun i => ?_, fun x => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simpa using hη i
      · simp [Fin.sum_univ_succ, hb x]
    · push Not at hc
      obtain ⟨x₀, hx₀, hbx₀⟩ := hc
      have ha₀ : a 0 x₀ < 0 := by
        by_contra hn
        refine absurd (h x₀ fun i => ?_) (not_le.2 hbx₀)
        exact Fin.cases (not_lt.1 hn) hx₀ i
      obtain ⟨e, he0, hes, heb⟩ : ∃ e, a 0 e = 1 ∧ (∀ i : Fin n, a i.succ e ≤ 0) ∧ 0 < b e := by
        refine ⟨(a 0 x₀)⁻¹ • x₀, ?_, fun i => ?_, ?_⟩
        · simp [ha₀.ne]
        · rw [map_smul, smul_eq_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ha₀.le) (hx₀ i)
        · rw [map_smul, smul_eq_mul]
          exact mul_pos_of_neg_of_neg (inv_lt_zero.2 ha₀) hbx₀
      obtain ⟨η, hη, hb⟩ := ih (fun i => a i.succ - (a i.succ e) • a 0) (b - (b e) • a 0) (by
        intro x hx
        have := h (x - (a 0 x) • e) fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [he0]
          · have := hx i
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
            simp only [map_sub, map_smul, smul_eq_mul]
            linarith [mul_comm (a i.succ e) (a 0 x)]
        simp only [map_sub, map_smul, smul_eq_mul] at this
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith [mul_comm (b e) (a 0 x)])
      refine ⟨Fin.cons (b e - ∑ i, η i * a i.succ e) η, fun i => ?_, fun x => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · have : ∑ i, η i * a i.succ e ≤ 0 :=
            Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hη i) (hes i)
          simp only [Fin.cons_zero]
          linarith
        · simpa using hη i
      · have hx := hb x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib] at hx
        have hs : ∑ i, η i * (a i.succ e * a 0 x) = (∑ i, η i * a i.succ e) * a 0 x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hs] at hx
        linear_combination hx

/-- **Farkas' lemma** for finitely many linear functionals on a vector space of any dimension over
an ordered field: `b` is nonnegative wherever all `a i` are iff it is a nonnegative combination of
them. -/
theorem farkas_functional {ι : Type*} [Fintype ι] (a : ι → V →ₗ[K] K) (b : V →ₗ[K] K) :
    (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) ↔
      ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ ∀ x, b x = ∑ i, η i * a i x := by
  constructor
  · intro h
    let e := Fintype.equivFin ι
    obtain ⟨η, hη, hb⟩ := farkas_functional_fin _ (fun i => a (e.symm i)) b fun x hx =>
      h x fun i => by simpa using hx (e i)
    refine ⟨fun i => η (e i), fun i => hη _, fun x => ?_⟩
    rw [hb x, ← e.sum_comp]
    simp
  · rintro ⟨η, hη, hb⟩ x hx
    rw [hb x]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hη i) (hx i)

variable {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι'']

/-- Alternative for strict and weak homogeneous constraints on linear functionals. The certificate
is normalised: the multipliers of the strict constraints add up to one. -/
theorem motzkin_functional_strict_weak (a : ι → V →ₗ[K] K) (b : ι' → V →ₗ[K] K)
    (h : ¬ ∃ x, (∀ i, 0 < a i x) ∧ ∀ j, 0 ≤ b j x) :
    ∃ (η : ι → K) (μ : ι' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧ ∑ i, η i = 1 ∧
      ∀ x, ∑ i, η i * a i x + ∑ j, μ j * b j x = 0 := by
  obtain ⟨η, hη, hb⟩ := (farkas_functional (K := K) (V := V × K)
    (Sum.elim (fun i => a i ∘ₗ LinearMap.fst K V K - LinearMap.snd K V K)
      fun j => b j ∘ₗ LinearMap.fst K V K) (-LinearMap.snd K V K)).1 (by
    rintro ⟨x, t⟩ hx
    simp only [LinearMap.neg_apply, LinearMap.snd_apply, Left.nonneg_neg_iff]
    by_contra ht
    refine h ⟨x, fun i => ?_, fun j => by simpa using hx (Sum.inr j)⟩
    have := hx (Sum.inl i)
    simp only [Sum.elim_inl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply] at this
    linarith [not_le.1 ht])
  refine ⟨fun i => η (Sum.inl i), fun j => η (Sum.inr j), fun i => hη _, fun j => hη _, ?_,
    fun x => ?_⟩
  · have := hb (0, 1)
    simp only [LinearMap.neg_apply, LinearMap.snd_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_sub, mul_neg, mul_one,
      Finset.sum_neg_distrib, neg_inj] at this
    exact this.symm
  · have := hb (x, 0)
    simpa [Fintype.sum_sum_type] using this.symm

/-- The two alternatives exclude each other. -/
theorem motzkin_functional_exclusive {a : ι → V →ₗ[K] K} {b : ι' → V →ₗ[K] K}
    {c : ι'' → V →ₗ[K] K} {x : V} (ha : ∀ i, 0 < a i x) (hb : ∀ j, 0 ≤ b j x)
    (hc : ∀ l, c l x = 0) {η : ι → K} {μ : ι' → K} {ν : ι'' → K} (hη : ∀ i, 0 ≤ η i)
    (hμ : ∀ j, 0 ≤ μ j) (hne : ∃ i, 0 < η i) :
    ∑ i, η i * a i x + ∑ j, μ j * b j x + ∑ l, ν l * c l x ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hne
  have h1 : 0 < ∑ i, η i * a i x := Finset.sum_pos' (fun i _ => mul_nonneg (hη i) (ha i).le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (ha i₀)⟩
  have h2 : 0 ≤ ∑ j, μ j * b j x := Finset.sum_nonneg fun j _ => mul_nonneg (hμ j) (hb j)
  have h3 : ∑ l, ν l * c l x = 0 := Finset.sum_eq_zero fun l _ => by rw [hc l, mul_zero]
  rw [h3, add_zero]
  exact (add_pos_of_pos_of_nonneg h1 h2).ne'

/-- **Motzkin's alternative** for finitely many linear functionals on a vector space of any
dimension over an ordered field, with strict, weak and equality constraints. -/
theorem motzkin_functional (a : ι → V →ₗ[K] K) (b : ι' → V →ₗ[K] K) (c : ι'' → V →ₗ[K] K) :
    (∃ x, (∀ i, 0 < a i x) ∧ (∀ j, 0 ≤ b j x) ∧ ∀ l, c l x = 0) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∃ i, 0 < η i) ∧
        ∀ x, ∑ i, η i * a i x + ∑ j, μ j * b j x + ∑ l, ν l * c l x = 0 := by
  constructor
  · rintro ⟨x, ha, hb, hc⟩ ⟨η, μ, ν, hη, hμ, hne, h0⟩
    exact motzkin_functional_exclusive ha hb hc hη hμ hne (h0 x)
  · intro h
    by_contra hn
    obtain ⟨η, μ, hη, hμ, h1, h0⟩ := motzkin_functional_strict_weak a
      (Sum.elim b (Sum.elim c fun l => -c l)) (by
        rintro ⟨x, ha, hb⟩
        refine hn ⟨x, ha, fun j => by simpa using hb (Sum.inl j), fun l => le_antisymm ?_ ?_⟩
        · simpa using hb (Sum.inr (Sum.inr l))
        · simpa using hb (Sum.inr (Sum.inl l)))
    refine h ⟨η, fun j => μ (Sum.inl j), fun l => μ (Sum.inr (Sum.inl l)) - μ (Sum.inr (Sum.inr l)),
      hη, fun j => hμ _, ?_, fun x => ?_⟩
    · by_contra hz
      push Not at hz
      have : ∑ i, η i ≤ 0 := Finset.sum_nonpos fun i _ => hz i
      rw [h1] at this
      exact absurd this (not_le.2 one_pos)
    · have := h0 x
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, mul_neg,
        Finset.sum_neg_distrib] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination this

/-- The alternative for finitely many linear functionals with constants on the right-hand side. The
certificate combines the left-hand sides to zero and the right-hand sides to something positive, or
to something nonnegative while using a strict constraint. -/
theorem motzkin_functional_affine (a : ι → V →ₗ[K] K) (b : ι' → V →ₗ[K] K)
    (c : ι'' → V →ₗ[K] K) (a₀ : ι → K) (b₀ : ι' → K) (c₀ : ι'' → K) :
    (∃ x, (∀ i, a₀ i < a i x) ∧ (∀ j, b₀ j ≤ b j x) ∧ ∀ l, c l x = c₀ l) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∀ x, ∑ i, η i * a i x + ∑ j, μ j * b j x + ∑ l, ν l * c l x = 0) ∧
        (0 < ∑ i, η i * a₀ i + ∑ j, μ j * b₀ j + ∑ l, ν l * c₀ l ∨
          (∃ i, 0 < η i) ∧ 0 ≤ ∑ i, η i * a₀ i + ∑ j, μ j * b₀ j + ∑ l, ν l * c₀ l) := by
  constructor
  · rintro ⟨x, ha, hb, hc⟩ ⟨η, μ, ν, hη, hμ, h0, hs⟩
    have h1 : ∑ i, η i * a₀ i ≤ ∑ i, η i * a i x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i).le (hη i)
    have h2 : ∑ j, μ j * b₀ j ≤ ∑ j, μ j * b j x :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hμ j)
    have h3 : ∑ l, ν l * c l x = ∑ l, ν l * c₀ l :=
      Finset.sum_congr rfl fun l _ => by rw [hc l]
    have h0x := h0 x
    rcases hs with hs | ⟨⟨i₀, hi₀⟩, hs⟩
    · linarith
    · have : ∑ i, η i * a₀ i < ∑ i, η i * a i x :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i).le (hη i))
          ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (ha i₀) hi₀⟩
      linarith
  · intro h
    by_contra hn
    have key := (motzkin_functional (K := K) (V := V × K)
      (fun o : Option ι => o.elim (LinearMap.snd K V K)
        fun i => a i ∘ₗ LinearMap.fst K V K - a₀ i • LinearMap.snd K V K)
      (fun j => b j ∘ₗ LinearMap.fst K V K - b₀ j • LinearMap.snd K V K)
      (fun l => c l ∘ₗ LinearMap.fst K V K - c₀ l • LinearMap.snd K V K)).not.1 (by
        rintro ⟨⟨x, t⟩, ha, hb, hc⟩
        have ht : 0 < t := by simpa using ha none
        refine hn ⟨t⁻¹ • x, fun i => ?_, fun j => ?_, fun l => ?_⟩
        · have := ha (some i)
          simp only [Option.elim_some, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
            sub_pos] at this
          rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht]
          exact this
        · have := hb j
          simp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
            sub_nonneg] at this
          rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]
          exact this
        · have := hc l
          simp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
            sub_eq_zero] at this
          rw [map_smul, smul_eq_mul, inv_mul_eq_div, div_eq_iff ht.ne']
          exact this)
    rw [not_not] at key
    obtain ⟨η, μ, ν, hη, hμ, ⟨o, ho⟩, h0⟩ := key
    have hval : η none = ∑ i, η (some i) * a₀ i + ∑ j, μ j * b₀ j + ∑ l, ν l * c₀ l := by
      have := h0 (0, 1)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
        smul_eq_mul, map_zero, zero_sub, mul_one, mul_neg, Finset.sum_neg_distrib] at this
      linear_combination this
    refine h ⟨fun i => η (some i), μ, ν, fun i => hη _, hμ, fun x => ?_, ?_⟩
    · have := h0 (x, 0)
      simpa [Fintype.sum_option] using this
    · rw [← hval]
      rcases o with _ | i
      · exact Or.inl ho
      · exact Or.inr ⟨⟨i, ho⟩, hη none⟩

/-! ### Systems of linear inequalities in coordinates -/

variable {κ : Type*} [Fintype κ]

/-- The linear functional `θ ↦ v · θ`. -/
def rowFunctional (v : κ → K) : (κ → K) →ₗ[K] K where
  toFun θ := v ⬝ᵥ θ
  map_add' := dotProduct_add v
  map_smul' r θ := by simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem rowFunctional_apply (v θ : κ → K) : rowFunctional v θ = v ⬝ᵥ θ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A weighted sum of values `B i · θ` is the value of the weighted sum of the rows. -/
theorem sum_mul_dotProduct (η : ι → K) (B : ι → κ → K) (θ : κ → K) :
    ∑ i, η i * (B i ⬝ᵥ θ) = ∑ k, (∑ i, η i * B i k) * θ k := by
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A combination of rows vanishes as a functional iff it vanishes in each coordinate. -/
theorem combination_eq_zero_iff (A : ι → κ → K) (B : ι' → κ → K) (C : ι'' → κ → K)
    (η : ι → K) (μ : ι' → K) (ν : ι'' → K) :
    (∀ θ : κ → K, ∑ i, η i * (A i ⬝ᵥ θ) + ∑ j, μ j * (B j ⬝ᵥ θ) + ∑ l, ν l * (C l ⬝ᵥ θ) = 0) ↔
      ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k + ∑ l, ν l * C l k = 0 := by
  classical
  constructor
  · intro h k
    simpa using h (Pi.single k 1)
  · intro h θ
    rw [sum_mul_dotProduct, sum_mul_dotProduct, sum_mul_dotProduct, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← add_mul, ← add_mul, h k, zero_mul]

/-- **Motzkin's alternative**, homogeneous form, over any ordered field: `A θ ≫ 0`, `B θ ≥ 0`,
`C θ = 0` has a solution iff no `η ≥ 0`, `μ ≥ 0`, `ν` with `η ≠ 0` satisfy `η A + μ B + ν C = 0`. -/
theorem motzkin_alternative (A : ι → κ → K) (B : ι' → κ → K) (C : ι'' → κ → K) :
    (∃ θ : κ → K, (∀ i, 0 < A i ⬝ᵥ θ) ∧ (∀ j, 0 ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = 0) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k + ∑ l, ν l * C l k = 0 := by
  have h := motzkin_functional (fun i => rowFunctional (A i)) (fun j => rowFunctional (B j))
    fun l => rowFunctional (C l)
  simp only [rowFunctional_apply, combination_eq_zero_iff] at h
  exact h

/-- The alternative with constants on the right-hand side, over any ordered field: `A θ ≫ a`,
`B θ ≥ b`, `C θ = c`. -/
theorem motzkin_affine (A : ι → κ → K) (B : ι' → κ → K) (C : ι'' → κ → K) (a : ι → K)
    (b : ι' → K) (c : ι'' → K) :
    (∃ θ : κ → K, (∀ i, a i < A i ⬝ᵥ θ) ∧ (∀ j, b j ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = c l) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K) (ν : ι'' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k + ∑ l, ν l * C l k = 0) ∧
        (0 < ∑ i, η i * a i + ∑ j, μ j * b j + ∑ l, ν l * c l ∨
          (∃ i, 0 < η i) ∧ 0 ≤ ∑ i, η i * a i + ∑ j, μ j * b j + ∑ l, ν l * c l) := by
  have h := motzkin_functional_affine (fun i => rowFunctional (A i))
    (fun j => rowFunctional (B j)) (fun l => rowFunctional (C l)) a b c
  simp only [rowFunctional_apply, combination_eq_zero_iff] at h
  exact h

/-- The alternative without equality constraints: `A θ ≫ 0`, `B θ ≥ 0`. -/
theorem motzkin_strict_weak (A : ι → κ → K) (B : ι' → κ → K) :
    (∃ θ : κ → K, (∀ i, 0 < A i ⬝ᵥ θ) ∧ ∀ j, 0 ≤ B j ⬝ᵥ θ) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧ (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k = 0 := by
  have h := motzkin_alternative A B fun (l : Empty) => l.elim
  simp only [IsEmpty.forall_iff, and_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  rw [h]
  exact not_congr ⟨fun ⟨η, μ, _, h⟩ => ⟨η, μ, h⟩, fun ⟨η, μ, h⟩ => ⟨η, μ, fun l => l.elim, h⟩⟩

/-- The same alternative for one family of rows, the strict ones being marked by a predicate. -/
theorem motzkin_marked (B : ι → κ → K) (s : ι → Prop) :
    (∃ θ : κ → K, (∀ i, ¬ s i → 0 ≤ B i ⬝ᵥ θ) ∧ ∀ i, s i → 0 < B i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ (∀ k, ∑ i, η i * B i k = 0) ∧ ∃ i, s i ∧ 0 < η i := by
  classical
  constructor
  · rintro ⟨θ, hw, hs⟩ ⟨η, hη, h0, i₀, hsi, hi₀⟩
    have hnn : ∀ i, 0 ≤ B i ⬝ᵥ θ := fun i =>
      if h : s i then (hs i h).le else hw i h
    have hpos : 0 < ∑ i, η i * (B i ⬝ᵥ θ) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hη i) (hnn i))
        ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (hs i₀ hsi)⟩
    rw [sum_mul_dotProduct] at hpos
    simp [h0] at hpos
  · intro h
    by_contra hn
    have key := (motzkin_strict_weak (fun i : {i // s i} => B i) B).not.1 (by
      rintro ⟨θ, h1, h2⟩
      exact hn ⟨θ, fun i _ => h2 i, fun i hi => h1 ⟨i, hi⟩⟩)
    rw [not_not] at key
    obtain ⟨η, μ, hη, hμ, ⟨i₀, hi₀⟩, h0⟩ := key
    refine h ⟨fun i => (if hi : s i then η ⟨i, hi⟩ else 0) + μ i, fun i => ?_, fun k => ?_,
      i₀, i₀.2, ?_⟩
    · refine add_nonneg ?_ (hμ i)
      split_ifs with hi
      · exact hη _
      · exact le_rfl
    · refine Eq.trans ?_ (h0 k)
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [← Fintype.sum_subtype_add_sum_subtype s, Finset.sum_eq_zero (s := Finset.univ)
        (f := fun i : {i // ¬ s i} => (if hi : s i then η ⟨i, hi⟩ else 0) * B i k)
        fun i _ => by simp [i.2], add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    · simp only [i₀.2, ↓reduceDIte, Subtype.coe_eta]
      exact add_pos_of_pos_of_nonneg hi₀ (hμ _)

/-- The alternative for nonnegative unknowns: `A θ ≫ 0`, `B θ ≥ 0`, `θ ≥ 0` has a solution iff no
`η ≥ 0`, `μ ≥ 0` with `η ≠ 0` satisfy `η A + μ B ≤ 0`. -/
theorem motzkin_nonneg (A : ι → κ → K) (B : ι' → κ → K) :
    (∃ θ : κ → K, (∀ k, 0 ≤ θ k) ∧ (∀ i, 0 < A i ⬝ᵥ θ) ∧ ∀ j, 0 ≤ B j ⬝ᵥ θ) ↔
      ¬ ∃ (η : ι → K) (μ : ι' → K), (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ μ j) ∧ (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, η i * A i k + ∑ j, μ j * B j k ≤ 0 := by
  classical
  have h := motzkin_strict_weak A (Sum.elim B fun k : κ => Pi.single k (1 : K))
  constructor
  · rintro ⟨θ, h0, hA, hB⟩ ⟨η, μ, hη, hμ, hne, hle⟩
    refine h.1 ⟨θ, hA, fun j => ?_⟩ ⟨η, Sum.elim μ fun k =>
      -(∑ i, η i * A i k + ∑ j, μ j * B j k), hη, fun j => ?_, hne, fun k => ?_⟩
    · rcases j with j | k
      · exact hB j
      · simpa using h0 k
    · rcases j with j | k
      · exact hμ j
      · exact neg_nonneg.2 (hle k)
    · simp [Fintype.sum_sum_type, Pi.single_apply]
  · intro hn
    obtain ⟨θ, hA, hB⟩ := h.2 (by
      rintro ⟨η, μ, hη, hμ, hne, h0⟩
      refine hn ⟨η, fun j => μ (Sum.inl j), hη, fun j => hμ _, hne, fun k => ?_⟩
      have h1 := h0 k
      have h2 := hμ (Sum.inr k)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
      linarith)
    exact ⟨θ, fun k => by simpa using hB (Sum.inr k), hA, fun j => hB (Sum.inl j)⟩

/-! ### The printed lemmas -/

/-- **Lemma 1.12** (Chambers-Echenique, p. 12), over any ordered field `F`, in particular `ℝ` and
`ℚ`. The first `M₁` rows are weak constraints and the last `M₂` strict ones. System S1 has a
solution iff S2 has no solution with `η i > 0` for some strict row `i`. -/
theorem lemma_1_12 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {M₁ M₂ n : ℕ}
    (B : Fin (M₁ + M₂) → Fin n → F) :
    (∃ θ : Fin n → F, (∀ i, i.val < M₁ → 0 ≤ B i ⬝ᵥ θ) ∧ ∀ i, M₁ ≤ i.val → 0 < B i ⬝ᵥ θ) ↔
      ¬ ∃ η : Fin (M₁ + M₂) → F, (∀ k, ∑ i, η i * B i k = 0) ∧ (∀ i, 0 ≤ η i) ∧
        ∃ i, M₁ ≤ i.val ∧ 0 < η i := by
  have h := motzkin_marked B fun i => M₁ ≤ i.val
  simp only [not_le] at h
  rw [h]
  exact not_congr ⟨fun ⟨η, h1, h2, h3⟩ => ⟨η, h2, h1, h3⟩, fun ⟨η, h1, h2, h3⟩ => ⟨η, h2, h1, h3⟩⟩

/-- **Lemma 1.14** for any ordered field and finite index types: `B θ ≥ γ` has a solution iff no
`η ≥ 0` satisfies `η B = 0` and `η · γ > 0`. -/
theorem lemma_1_14_field (B : ι → κ → K) (γ : ι → K) :
    (∃ θ : κ → K, ∀ i, γ i ≤ B i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ k, ∑ i, η i * B i k = 0) ∧ (∀ i, 0 ≤ η i) ∧ 0 < ∑ i, η i * γ i := by
  have h := motzkin_affine (fun l : Empty => l.elim) B (fun l : Empty => l.elim)
    (fun l => l.elim) γ (fun l => l.elim)
  simp only [IsEmpty.forall_iff, and_true, true_and, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, zero_add, IsEmpty.exists_iff, false_and, or_false] at h
  rw [h]
  exact not_congr ⟨fun ⟨_, η, _, h1, h2, h3⟩ => ⟨η, h2, h1, h3⟩,
    fun ⟨η, h1, h2, h3⟩ => ⟨fun l => l.elim, η, fun l => l.elim, h2, h1, h3⟩⟩

/-- **Lemma 1.14** (Chambers-Echenique, p. 13), as printed, for real matrices. -/
theorem lemma_1_14 {M n : ℕ} (B : Fin M → Fin n → ℝ) (γ : Fin M → ℝ) :
    (∃ θ : Fin n → ℝ, ∀ i, γ i ≤ B i ⬝ᵥ θ) ↔
      ¬ ∃ η : Fin M → ℝ, (∀ k, ∑ i, η i * B i k = 0) ∧ (∀ i, 0 ≤ η i) ∧
        0 < ∑ i, η i * γ i := lemma_1_14_field B γ

/-! ### Classical forms -/

/-- **Farkas' lemma** over any ordered field: `B i · θ ≥ 0` for all `i` implies `b · θ ≥ 0` iff `b`
is a nonnegative combination of the rows. -/
theorem farkas_rows (B : ι → κ → K) (b : κ → K) :
    (∀ θ : κ → K, (∀ i, 0 ≤ B i ⬝ᵥ θ) → 0 ≤ b ⬝ᵥ θ) ↔
      ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ ∀ k, b k = ∑ i, η i * B i k := by
  classical
  have h := farkas_functional (fun i => rowFunctional (B i)) (rowFunctional b)
  simp only [rowFunctional_apply] at h
  rw [h]
  refine exists_congr fun η => and_congr_right fun _ => ⟨fun h k => ?_, fun h θ => ?_⟩
  · simpa using h (Pi.single k 1)
  · rw [sum_mul_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [h k]

/-- **Farkas' lemma** for nonnegative solutions of equations: `∑ k, B i k * x k = b i` with `x ≥ 0`
is solvable iff every `y` with `y B ≥ 0` has `y · b ≥ 0`. -/
theorem farkas_equations (B : ι → κ → K) (b : ι → K) :
    (∃ x : κ → K, (∀ k, 0 ≤ x k) ∧ ∀ i, B i ⬝ᵥ x = b i) ↔
      ∀ y : ι → K, (∀ k, 0 ≤ ∑ i, y i * B i k) → 0 ≤ ∑ i, y i * b i := by
  have h := farkas_rows (fun k i => B i k) b
  have e1 : ∀ (y : ι → K) k, (fun i => B i k) ⬝ᵥ y = ∑ i, y i * B i k := fun y k =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∀ y : ι → K, b ⬝ᵥ y = ∑ i, y i * b i := fun y =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e1, e2] at h
  rw [h]
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [eq_comm, dotProduct]
  exact Eq.congr_right (Finset.sum_congr rfl fun k _ => mul_comm _ _)

/-- **Gordan's alternative** over any ordered field: `A θ ≫ 0` is solvable iff the zero vector is no
convex combination of the rows. -/
theorem gordan_alternative (A : ι → κ → K) :
    (∃ θ : κ → K, ∀ i, 0 < A i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 ∧ ∀ k, ∑ i, η i * A i k = 0 := by
  constructor
  · rintro ⟨θ, hθ⟩ ⟨η, hη, h1, h0⟩
    refine (motzkin_strict_weak A fun l : Empty => l.elim).1 ⟨θ, hθ, fun l => l.elim⟩
      ⟨η, fun l => l.elim, hη, fun l => l.elim, ?_, fun k => by simpa using h0 k⟩
    by_contra hn
    push Not at hn
    have : ∑ i, η i ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    rw [h1] at this
    exact absurd this (not_le.2 one_pos)
  · intro h
    by_contra hn
    classical
    obtain ⟨η, _, hη, _, h1, h0⟩ := motzkin_functional_strict_weak
      (fun i => rowFunctional (A i)) (fun l : Empty => l.elim) (by
        rintro ⟨θ, hθ, -⟩
        exact hn ⟨θ, hθ⟩)
    refine h ⟨η, hη, h1, fun k => ?_⟩
    simpa using h0 (Pi.single k 1)

/-- **Stiemke's alternative** over any ordered field: `B θ > 0` (weakly positive, not zero) is
solvable iff no strictly positive `η` has `η B = 0`. -/
theorem stiemke_alternative (B : ι → κ → K) :
    (∃ θ : κ → K, (∀ i, 0 ≤ B i ⬝ᵥ θ) ∧ ∃ i, 0 < B i ⬝ᵥ θ) ↔
      ¬ ∃ η : ι → K, (∀ i, 0 < η i) ∧ ∀ k, ∑ i, η i * B i k = 0 := by
  constructor
  · rintro ⟨θ, h1, i₀, h2⟩ ⟨η, hη, h0⟩
    have hpos : 0 < ∑ i, η i * (B i ⬝ᵥ θ) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hη i).le (h1 i))
        ⟨i₀, Finset.mem_univ _, mul_pos (hη i₀) h2⟩
    rw [sum_mul_dotProduct] at hpos
    simp [h0] at hpos
  · intro h
    by_contra hn
    have key : ∀ i₀, ∃ η : ι → K, (∀ i, 0 ≤ η i) ∧ (∀ k, ∑ i, η i * B i k = 0) ∧ 0 < η i₀ := by
      intro i₀
      have := (motzkin_marked B fun i => i = i₀).not.1 (by
        rintro ⟨θ, h1, h2⟩
        refine hn ⟨θ, fun i => ?_, i₀, h2 i₀ rfl⟩
        by_cases hi : i = i₀
        · exact (h2 i hi).le
        · exact h1 i hi)
      rw [not_not] at this
      obtain ⟨η, h1, h2, i, rfl, h3⟩ := this
      exact ⟨η, h1, h2, h3⟩
    choose η h1 h2 h3 using key
    refine h ⟨fun i => ∑ j, η j i, fun i => Finset.sum_pos' (fun j _ => h1 j i)
      ⟨i, Finset.mem_univ _, h3 i⟩, fun k => ?_⟩
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => h2 j k

/-- Both sides of the alternative occur: over any ordered field the system `x > 0, y - x ≥ 0` is
solvable and the system `x > 0, -x ≥ 0` is not. -/
theorem motzkin_instance :
    (∃ θ : Fin 2 → K, (∀ i : Fin 1, 0 < ![![(1 : K), 0]] i ⬝ᵥ θ) ∧
      ∀ j : Fin 1, 0 ≤ ![![(-1 : K), 1]] j ⬝ᵥ θ) ∧
    ¬ ∃ θ : Fin 1 → K, (∀ i : Fin 1, 0 < ![![(1 : K)]] i ⬝ᵥ θ) ∧
      ∀ j : Fin 1, 0 ≤ ![![(-1 : K)]] j ⬝ᵥ θ := by
  constructor
  · exact ⟨![1, 1], by simp [dotProduct], by simp [dotProduct]⟩
  · rw [motzkin_strict_weak, not_not]
    exact ⟨fun _ => 1, fun _ => 1, by simp, by simp, ⟨0, by simp⟩, by simp⟩

end CE.Foundations
