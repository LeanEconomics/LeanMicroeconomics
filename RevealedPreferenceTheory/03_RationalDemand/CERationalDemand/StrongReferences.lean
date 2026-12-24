/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.PartialObservation

/-!
# Claims in the chapter references

Chambers and Echenique, *Revealed Preference Theory*, §3.4, pp. 54-56.

* Samuelson's version of the strong axiom, with quasi-acyclicity in place of acyclicity, is
  equivalent to SARP (`claim_3_4_samuelson`).
* For three goods the absence of short cycles is not enough for GARP: `claim_3_4_all_lengths` has a
  finite dataset for every length, and `claim_3_4_kamiya` is the case of cycles of length up to
  three, for which the book refers to Kamiya (1963).
* For infinite datasets GARP characterises quasiconcave rationalization (Reny, 2014):
  `claim_3_4_reny`. An infinite dataset that satisfies GARP need not have a concave
  rationalization: `claim_3_4_infinite_not_concave`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen TransGen)

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-! ### Samuelson's strong axiom -/

/-- Samuelson's condition, p. 55, that the strong revealed preference pair be quasi-acyclic, is
equivalent to SARP: in a cycle of `≽ˢ` closed by `≻ˢ`, repetitions of a bundle can be left out. -/
theorem claim_3_4_samuelson (D : Dataset κ X) :
    QuasiAcyclicPair D.Revealed D.StrongStrict ↔ D.SARP := by
  refine ⟨fun h => ?_, fun h => h.quasiAcyclicPair D.strong_isOrderPair⟩
  intro x y hxy hyx
  have key : x = y ∨ TransGen D.StrongStrict x y := by
    clear hyx
    induction hxy with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      by_cases he : b = c
      · exact he ▸ ih
      · rcases ih with rfl | ih
        · exact Or.inr (TransGen.single ⟨hbc, he⟩)
        · exact Or.inr (ih.tail ⟨hbc, he⟩)
  rcases key with rfl | hT
  · exact hyx.2 rfl
  · exact h x y hT hyx.1

/-! ### Cycles of any length for three goods -/

/-- Observations `0, …, n` of three goods. The bundles are `(s, s², M - s - s²)`, `s = 0, …, n`,
in a plane. At the prices of observation `s < n` only the bundles `s` and `s + 1` are affordable,
and at those of observation `n` only `n` and, for less, `0`. -/
noncomputable def strongCycleData (n : ℕ) : Dataset (Fin (n + 1)) (Set.Ici (0 : Fin 3 → ℝ)) where
  x s := ![(s : ℕ), ((s : ℕ) : ℝ) ^ 2, n + (n : ℝ) ^ 2 - (s : ℕ) - ((s : ℕ) : ℝ) ^ 2]
  p s := if (s : ℕ) < n then ![2 * n + 2 - (2 * (s : ℕ) + 1), 2 * n + 3, 2 * n + 2]
    else ![3 * n + 5 / 2, 2 * n + 1, 2 * n + 2]
  mem s := by
    have h1 : ((s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 s.2
    have h2 : (0 : ℝ) ≤ (s : ℕ) := Nat.cast_nonneg _
    refine Set.mem_Ici.2 fun i => ?_
    fin_cases i
    · exact h2
    · exact sq_nonneg (((s : ℕ) : ℝ))
    · change (0 : ℝ) ≤ n + (n : ℝ) ^ 2 - (s : ℕ) - ((s : ℕ) : ℝ) ^ 2
      nlinarith
  price_pos s i := by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    split_ifs with h
    · have h1 : ((s : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
      fin_cases i
      · change (0 : ℝ) < 2 * n + 2 - (2 * (s : ℕ) + 1)
        linarith
      · change (0 : ℝ) < 2 * n + 3
        linarith
      · change (0 : ℝ) < 2 * n + 2
        linarith
    · fin_cases i
      · change (0 : ℝ) < 3 * n + 5 / 2
        linarith
      · change (0 : ℝ) < 2 * n + 1
        linarith
      · change (0 : ℝ) < 2 * n + 2
        linarith

theorem strongCycleData_cost_lt {n : ℕ} {s : Fin (n + 1)} (h : (s : ℕ) < n) (t : Fin (n + 1)) :
    (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x t -
      (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x s =
        ((t : ℕ) - (s : ℕ) : ℝ) * ((t : ℕ) - (s : ℕ) - 1) := by
  simp only [strongCycleData, h, ↓reduceIte, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem strongCycleData_cost_last {n : ℕ} {s : Fin (n + 1)} (h : (s : ℕ) = n) (t : Fin (n + 1)) :
    (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x t -
      (strongCycleData n).p s ⬝ᵥ (strongCycleData n).x s =
        ((n : ℝ) - (t : ℕ)) * ((t : ℕ) - 1 / 2) := by
  simp only [strongCycleData, h, lt_irrefl, ↓reduceIte, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem strongCycleData_injective (n : ℕ) : Function.Injective (strongCycleData n).x := by
  intro s t h
  have h0 : ((s : ℕ) : ℝ) = (t : ℕ) := congrFun h 0
  exact Fin.ext (by exact_mod_cast h0)

/-- The comparisons in the data: a bundle is affordable only if its number is at most one higher. -/
theorem strongCycleData_revealed {n : ℕ} {s t : Fin (n + 1)}
    (h : (strongCycleData n).Revealed ((strongCycleData n).x s) ((strongCycleData n).x t)) :
    (t : ℕ) ≤ s + 1 := by
  obtain ⟨k, hk, hle⟩ := h
  obtain rfl := strongCycleData_injective n hk
  by_contra hn
  have h1 : ((s : ℕ) : ℝ) + 2 ≤ (t : ℕ) := by exact_mod_cast (by lia : (s : ℕ) + 2 ≤ t)
  have ht := t.2
  have h2 := strongCycleData_cost_lt (by lia : (s : ℕ) < n) t
  nlinarith

/-- Strict comparisons in the data: only the last bundle, with the first. -/
theorem strongCycleData_strict {n : ℕ} {s t : Fin (n + 1)}
    (h : (strongCycleData n).StrictlyRevealed ((strongCycleData n).x s)
      ((strongCycleData n).x t)) : (s : ℕ) = n ∧ (t : ℕ) = 0 := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain rfl := strongCycleData_injective n hk
  rcases (Nat.lt_succ_iff.1 s.2).lt_or_eq with hs | hs
  · exfalso
    have h2 := strongCycleData_cost_lt hs t
    rcases le_or_gt (t : ℕ) s with h3 | h3
    · have h4 : ((t : ℕ) : ℝ) ≤ (s : ℕ) := by exact_mod_cast h3
      nlinarith
    · have h4 : ((s : ℕ) : ℝ) + 1 ≤ (t : ℕ) := by exact_mod_cast h3
      nlinarith
  · refine ⟨hs, ?_⟩
    by_contra h0
    have h2 := strongCycleData_cost_last hs t
    have h3 : (1 : ℝ) ≤ (t : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have h4 : ((t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 t.2
    nlinarith

/-- For three goods, excluding cycles up to a given length is not enough, however large the length:
for every `n ≥ 1` some finite dataset in `ℝ³₊` has no cycle of length at most `n` but violates GARP.
The book (p. 55) mentions this for demand functions (Shafer, 1977). -/
theorem claim_3_4_all_lengths (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : Dataset (Fin (n + 1)) (Set.Ici (0 : Fin 3 → ℝ)), ¬ D.GARP ∧ ¬ D.LNSRationalizable ∧
      ∀ L ≤ n, ∀ x, ¬ IsCycle D.Revealed D.StrictlyRevealed L x := by
  have hng : ¬ (strongCycleData n).GARP := by
    intro h
    have hchain : ∀ s : ℕ, ∀ hs : s < n + 1, ReflTransGen (strongCycleData n).Revealed
        ((strongCycleData n).x 0) ((strongCycleData n).x ⟨s, hs⟩) := by
      intro s
      induction s with
      | zero => exact fun _ => ReflTransGen.refl
      | succ s ih =>
        intro hs
        refine (ih (by lia)).tail ⟨⟨s, by lia⟩, rfl, ?_⟩
        have h2 := strongCycleData_cost_lt (s := ⟨s, by lia⟩) (by simp only; lia) ⟨s + 1, hs⟩
        push_cast at h2
        rw [add_sub_cancel_left, sub_self, mul_zero] at h2
        linarith
    refine h _ _ (hchain n (by lia)) ⟨⟨n, by lia⟩, rfl, ?_⟩
    have h2 := strongCycleData_cost_last (s := ⟨n, by lia⟩) rfl (0 : Fin (n + 1))
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Fin.val_zero, Nat.cast_zero] at h2
    linarith
  refine ⟨strongCycleData n, hng, fun h => hng h.garp, ?_⟩
  rintro L hL x ⟨h1, hR, hP⟩
  have hobs : ∀ i, i < L → ∃ s, x i = (strongCycleData n).x s := by
    intro i hi
    by_cases h : i + 1 < L
    · obtain ⟨k, hk, -⟩ := hR i h
      exact ⟨k, hk⟩
    · obtain ⟨k, hk, -⟩ := hP
      exact ⟨k, (congrArg x (by lia : i = L - 1)).trans hk⟩
  obtain ⟨a, ha⟩ := hobs 0 (by lia)
  obtain ⟨b, hb⟩ := hobs (L - 1) (by lia)
  rw [ha, hb] at hP
  obtain ⟨hbn, ha0⟩ := strongCycleData_strict hP
  have key : ∀ i, i < L → ∀ s, x i = (strongCycleData n).x s → (s : ℕ) ≤ i := by
    intro i
    induction i with
    | zero =>
      intro _ s hs
      obtain rfl := strongCycleData_injective n (ha.symm.trans hs)
      exact ha0.le
    | succ i ih =>
      intro hi s hs
      obtain ⟨t, ht⟩ := hobs i (by lia)
      have h2 := hR i hi
      rw [ht, hs] at h2
      exact (strongCycleData_revealed h2).trans (Nat.succ_le_succ (ih (by lia) t ht))
  have := key (L - 1) (by lia) b hb
  lia

/-- Finite data on three goods without cycles of length two or three that have no locally
nonsatiated weak rationalization, p. 55 (Kamiya, 1963; the example here is a different one). -/
theorem claim_3_4_kamiya :
    ∃ D : Dataset (Fin 4) (Set.Ici (0 : Fin 3 → ℝ)), ¬ D.LNSRationalizable ∧
      ∀ L ≤ 3, ∀ x, ¬ IsCycle D.Revealed D.StrictlyRevealed L x :=
  let ⟨D, _, h1, h2⟩ := claim_3_4_all_lengths 3 (by norm_num)
  ⟨D, h1, h2⟩

end CE.RationalDemand
