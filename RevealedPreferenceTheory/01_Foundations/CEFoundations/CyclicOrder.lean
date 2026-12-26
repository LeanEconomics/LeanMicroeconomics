/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cyclic monotonicity of a given order

Chambers and Echenique, *Revealed Preference Theory*, §1.6, p. 13. In one dimension monotonicity
implies cyclic monotonicity. The book quotes from Asplund (1970) that in the plane cycles of a fixed
length do not suffice: the rotation of the plane by `π / n` is cyclically monotone of order `n`
but not of order `n + 1`. The module proves this.

Departure. With the sign convention of p. 9, where monotone means decreasing, the example is *minus*
the rotation (`claim_1_6_asplund`). The rotation itself fails for every `n ≥ 3`
(`claim_1_6_asplund_printed_false`).
-/

namespace CE.Foundations

variable {κ : Type*} [Fintype κ] {X : Set (κ → ℝ)} {ρ : (κ → ℝ) → Set (κ → ℝ)}

/-- `ρ` is cyclically monotone of order `n` on `X`: the condition of p. 9 for cycles of `n` steps.
Repetitions are allowed, so shorter cycles are covered. -/
def CyclicallyMonotoneOfOrder (n : ℕ) (X : Set (κ → ℝ)) (ρ : (κ → ℝ) → Set (κ → ℝ)) : Prop :=
  ∀ x z : ℕ → κ → ℝ, (∀ i < n, x i ∈ X) → (∀ i < n, z i ∈ ρ (x i)) → x n = x 0 →
    0 ≤ ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i)

/-- Cyclic monotonicity is cyclic monotonicity of every order. -/
theorem cyclicallyMonotone_iff_order :
    CyclicallyMonotone X ρ ↔ ∀ n, CyclicallyMonotoneOfOrder n X ρ := Iff.rfl

/-- Cyclic monotonicity of order `n` covers all shorter cycles. -/
theorem CyclicallyMonotoneOfOrder.mono {m n : ℕ} (h : CyclicallyMonotoneOfOrder n X ρ)
    (hm : 1 ≤ m) (hmn : m ≤ n) : CyclicallyMonotoneOfOrder m X ρ := by
  intro x z hx hz hc
  have key := h (fun i => if i < m then x i else x 0) (fun i => if i < m then z i else z 0)
    (fun i _ => by
      split_ifs with hi
      · exact hx i hi
      · exact hx 0 hm)
    (fun i _ => by
      split_ifs with hi
      · exact hz i hi
      · exact hz 0 hm) (by
      have h1 : ¬ n < m := not_lt.2 hmn
      simp [h1])
  refine key.trans_eq ?_
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hmn) (fun i hi => ?_) fun i hi => ?_
  · have h1 : ¬ i < m := by simpa using (Finset.mem_sdiff.1 hi).2
    have h2 : ¬ i + 1 < m := fun h => h1 (by lia)
    simp [h1, h2]
  · have h1 := Finset.mem_range.1 hi
    have h2 : x (i + 1) = if i + 1 < m then x (i + 1) else x 0 := by
      split_ifs with h
      · rfl
      · have : i + 1 = m := by lia
        rw [this, hc]
    simp only [h1, ↓reduceIte, ← h2]

/-- Rotation of the plane by the angle `t`. -/
noncomputable def planeRotation (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]

/-- One step of the minimisation over chains: the algebraic identity completing the square. -/
theorem chain_step {c s C S p q r : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1)
    (hS : 0 < S) (hS' : 0 < S * c + C * s) :
    c * p ^ 2 / 2 - c * r ^ 2 / 2
        + s / (2 * (S * c + C * s)) * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r) ≤
      c * p ^ 2 / 2 - c * q ^ 2 / 2 + s / (2 * S) * ((p ^ 2 + q ^ 2) * C - 2 * p * q)
        + (c * q ^ 2 - q * r) := by
  obtain ⟨T, hT⟩ : ∃ T, T = S * c + C * s := ⟨_, rfl⟩
  rw [← hT] at hS' ⊢
  have key : (c * p ^ 2 / 2 - c * q ^ 2 / 2 + s / (2 * S) * ((p ^ 2 + q ^ 2) * C - 2 * p * q)
        + (c * q ^ 2 - q * r)) - (c * p ^ 2 / 2 - c * r ^ 2 / 2
        + s / (2 * T) * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r))
      = (q * T - r * S - p * s) ^ 2 / (2 * S * T) := by
    have e1 : (c * p ^ 2 / 2 - c * q ^ 2 / 2 + s / (2 * S) * ((p ^ 2 + q ^ 2) * C - 2 * p * q)
        + (c * q ^ 2 - q * r)) - (c * p ^ 2 / 2 - c * r ^ 2 / 2
        + s / (2 * T) * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r))
      = (c * q ^ 2 * S * T + s * T * ((p ^ 2 + q ^ 2) * C - 2 * p * q) - 2 * q * r * S * T
        + c * r ^ 2 * S * T - s * S * ((p ^ 2 + r ^ 2) * (C * c - S * s) - 2 * p * r))
          / (2 * S * T) := by
      field_simp
      ring
    rw [e1]
    congr 1
    rw [hT]
    linear_combination r ^ 2 * S ^ 2 * h1 + p ^ 2 * s ^ 2 * h2
  have : 0 ≤ (q * T - r * S - p * s) ^ 2 / (2 * S * T) := by positivity
  linarith

/-- Lower bound for chains of real numbers with fixed ends, as long as the angles stay below `π`. -/
theorem chain_lower (t : ℝ) (y : ℕ → ℝ) (j : ℕ)
    (hs : ∀ i, 1 ≤ i → i ≤ j + 1 → 0 < Real.sin (i * t)) :
    Real.cos t * y 0 ^ 2 / 2 - Real.cos t * y (j + 1) ^ 2 / 2
        + Real.sin t / (2 * Real.sin ((j + 1 : ℕ) * t)) *
          ((y 0 ^ 2 + y (j + 1) ^ 2) * Real.cos ((j + 1 : ℕ) * t) - 2 * y 0 * y (j + 1)) ≤
      ∑ i ∈ Finset.range (j + 1), (Real.cos t * y i ^ 2 - y i * y (i + 1)) := by
  induction j with
  | zero =>
    have h1 : 0 < Real.sin t := by simpa using hs 1 le_rfl le_rfl
    refine le_of_eq ?_
    simp only [zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton]
    field_simp
    ring
  | succ j ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih fun i h1 h2 => hs i h1 (by lia)) le_rfl)
    have e : ((j + 1 + 1 : ℕ) : ℝ) * t = (j + 1 : ℕ) * t + t := by
      push_cast
      ring
    have h2 := hs (j + 1 + 1) (by lia) le_rfl
    rw [e, Real.sin_add] at h2
    rw [e, Real.sin_add, Real.cos_add]
    exact chain_step (Real.cos_sq_add_sin_sq t) (Real.cos_sq_add_sin_sq _)
      (hs (j + 1) (by lia) (by lia)) h2

/-- The antiperiodic inequality: `∑ y i * y (i + 1) ≤ cos (π / n) ∑ y i ^ 2` when `y n = -y 0`. -/
theorem antiperiodic_inequality {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (hy : y n = -y 0) :
    0 ≤ ∑ i ∈ Finset.range n, (Real.cos (Real.pi / n) * y i ^ 2 - y i * y (i + 1)) := by
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 1 + 1 := by
    rcases n with _ | _ | m
    · lia
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · refine le_of_eq ?_
    simp [hy]
    ring
  · set t := Real.pi / (m + 1 + 1 : ℕ) with ht
    have hpos : (0 : ℝ) < (m + 1 + 1 : ℕ) := by positivity
    have hnt : ((m + 1 + 1 : ℕ) : ℝ) * t = Real.pi := mul_div_cancel₀ _ hpos.ne'
    have ht0 : 0 < t := div_pos Real.pi_pos hpos
    have hs : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 < Real.sin (i * t) := by
      intro i h1 h2
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (Nat.cast_pos.2 h1) ht0) ?_
      rw [← hnt]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 (by lia)) ht0
    have hlow := chain_lower t y m hs
    have e : ((m + 1 : ℕ) : ℝ) * t = Real.pi - t := by
      rw [← hnt]
      push_cast
      ring
    have hs1 : 0 < Real.sin t := by simpa using hs 1 le_rfl (by lia)
    rw [e, Real.sin_pi_sub, Real.cos_pi_sub] at hlow
    rw [Finset.sum_range_succ, hy]
    refine le_trans (le_of_eq ?_) (add_le_add hlow le_rfl)
    field_simp
    ring

/-- **Asplund's example**, quoted on p. 13, with the sign convention of p. 9: for `n ≥ 1`, minus the
rotation of the plane by `π / n` is cyclically monotone of order `n` but not of order `n + 1`. -/
theorem claim_1_6_asplund {n : ℕ} (hn : 1 ≤ n) :
    CyclicallyMonotoneOfOrder n Set.univ (fun x => {-planeRotation (Real.pi / n) x}) ∧
      ¬ CyclicallyMonotoneOfOrder (n + 1) Set.univ
        (fun x => {-planeRotation (Real.pi / n) x}) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set t := Real.pi / n with ht
  have hnt : (n : ℝ) * t = Real.pi := mul_div_cancel₀ _ hn0.ne'
  constructor
  · intro x z _ hz hc
    have hz' : ∀ i < n, z i = -planeRotation t (x i) := fun i hi => hz i hi
    let a : ℕ → ℝ := fun i => Real.cos (i * t) * x i 0 + Real.sin (i * t) * x i 1
    let b : ℕ → ℝ := fun i => -Real.sin (i * t) * x i 0 + Real.cos (i * t) * x i 1
    have ha := antiperiodic_inequality hn a (by simp [a, hnt, hc])
    have hb := antiperiodic_inequality hn b (by simp [b, hnt, hc])
    refine (add_nonneg ha hb).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hz' i (Finset.mem_range.1 hi)]
    have e : ((i + 1 : ℕ) : ℝ) * t = i * t + t := by
      push_cast
      ring
    have h1 := Real.cos_sq_add_sin_sq (i * t)
    simp only [a, b, e, Real.cos_add, Real.sin_add, planeRotation, dotProduct, Fin.sum_univ_two,
      Pi.neg_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← ht]
    generalize Real.cos (i * t) = C at h1 ⊢
    generalize Real.sin (i * t) = S at h1 ⊢
    generalize Real.cos t = c
    generalize Real.sin t = s
    linear_combination (c * (x i 0 ^ 2 + x i 1 ^ 2) - c * (x i 0 * x (i + 1) 0
      + x i 1 * x (i + 1) 1) + s * (x i 1 * x (i + 1) 0 - x i 0 * x (i + 1) 1)) * h1
  · intro h
    have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    let f : ℝ := 2 * Real.pi / (n + 1 : ℕ)
    have hNf : ((n + 1 : ℕ) : ℝ) * f = 2 * Real.pi := mul_div_cancel₀ _ hN.ne'
    let x : ℕ → Fin 2 → ℝ := fun i => ![Real.cos (i * f), Real.sin (i * f)]
    have key := h x (fun i => -planeRotation t (x i)) (fun _ _ => Set.mem_univ _) (fun _ _ => rfl)
      (by simp only [x, hNf]; simp)
    have hterm : ∀ i ∈ Finset.range (n + 1), (-planeRotation t (x i)) ⬝ᵥ (x (i + 1) - x i)
        = Real.cos t - Real.cos (f - t) := by
      intro i _
      have e : ((i + 1 : ℕ) : ℝ) * f = i * f + f := by
        push_cast
        ring
      have h1 := Real.cos_sq_add_sin_sq (i * f)
      simp only [x, e, Real.cos_add, Real.sin_add, Real.cos_sub, planeRotation, dotProduct,
        Fin.sum_univ_two, Pi.neg_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (Real.cos t - Real.cos f * Real.cos t - Real.sin f * Real.sin t) * h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
    have hlt : Real.cos t < Real.cos (f - t) := by
      have h1 : t ≤ f := by
        rw [ht, div_le_div_iff₀ hn0 hN]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        nlinarith [Real.pi_pos]
      have h2 : f < 2 * t := by
        have : (2 * t : ℝ) = 2 * Real.pi / n := by rw [ht]; ring
        rw [this]
        exact div_lt_div_of_pos_left (by positivity) hn0 (by push_cast; linarith)
      have h3 : t ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hn)
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) h3 (by linarith)
    exact absurd key (not_le.2 (mul_neg_of_pos_of_neg hN (sub_neg.2 hlt)))

/-- With the definition of p. 9 the rotation itself, as printed on p. 13, is not cyclically monotone
of order `n` when `n ≥ 3`; it is not even monotone. -/
theorem claim_1_6_asplund_printed_false {n : ℕ} (hn : 3 ≤ n) :
    ¬ CyclicallyMonotoneOfOrder n Set.univ (fun x => {planeRotation (Real.pi / n) x}) := by
  intro h
  have key := (h.mono (m := 2) (by lia) (by lia)) (fun i => if i = 1 then 0 else ![1, 0])
    (fun i => planeRotation (Real.pi / n) (if i = 1 then 0 else ![1, 0]))
    (fun _ _ => Set.mem_univ _) (fun _ _ => rfl) (by simp)
  have hcos : 0 < Real.cos (Real.pi / n) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, planeRotation, dotProduct,
    Fin.sum_univ_two] at key
  simp at key
  linarith

/-- No fixed length of cycles is enough in the plane, p. 13: for every `n` there is a correspondence
on `ℝ²` that is cyclically monotone of order `n` but not cyclically monotone. For `n = 3` this
refutes the conjecture that cycles of length `n` are enough in `n - 1` dimensions. -/
theorem claim_1_6_no_fixed_order (n : ℕ) :
    ∃ ρ : (Fin 2 → ℝ) → Set (Fin 2 → ℝ), CyclicallyMonotoneOfOrder n Set.univ ρ ∧
      ¬ CyclicallyMonotone Set.univ ρ := by
  obtain ⟨h1, h2⟩ := claim_1_6_asplund (n := n + 1) (by lia)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, fun x z _ _ _ => by simp, fun h => h2 (cyclicallyMonotone_iff_order.1 h _)⟩
  · exact ⟨_, h1.mono hn n.le_succ, fun h => h2 (cyclicallyMonotone_iff_order.1 h _)⟩

end CE.Foundations
