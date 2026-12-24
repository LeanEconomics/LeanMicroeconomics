/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.WeakRationalization
import Mathlib.Algebra.Ring.Periodic

/-!
# WARP and GARP with two goods

Chambers and Echenique, *Revealed Preference Theory*, Theorem 3.4, pp. 38-39: with exactly two goods
a dataset satisfies GARP iff it satisfies WARP.

The proof takes, as the book does, a cycle of minimal length `L ≥ 3`. Minimality says that no
observation can afford a member of the cycle other than its successor, except in a degenerate case
(`MatrixCycle.chord`). It is then enough to look at a member `l` with the least amount of good 1,
its two predecessors `j`, `k` and its successor `m`: the inequalities force `k`, `l` and `m` to be
on one line (`two_goods_collinear`), and the degenerate case gives a contradiction.

Departure. The book's proof claims that if `x^{k+1}` is to the left of `x^k`, then so is
`x^{k+2}` of `x^{k+1}`, and it does not treat an `x^{k+2}` to the right of `x^k`; the argument here
covers all positions.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

variable {κ : Type*} {a : κ → κ → ℝ}

/-! ### Minimal cycles of a matrix -/

/-- A violation of GARP as a sequence with period `L`. -/
structure MatrixCycle (a : κ → κ → ℝ) (L : ℕ) (c : ℕ → κ) : Prop where
  length_pos : 1 ≤ L
  periodic : ∀ n, c (n + L) = c n
  weak : ∀ n, a (c n) (c (n + 1)) ≤ 0
  strict : ∃ n, a (c n) (c (n + 1)) < 0

/-- A closed path with a strict comparison gives a cycle. -/
theorem matrixCycle_of_path {M : ℕ} {d : ℕ → κ} (hM : 1 ≤ M) (hd : d M = d 0)
    (hw : ∀ n < M, a (d n) (d (n + 1)) ≤ 0) (hs : ∃ n < M, a (d n) (d (n + 1)) < 0) :
    MatrixCycle a M fun n => d (n % M) := by
  have hstep : ∀ n, d ((n + 1) % M) = d (n % M + 1) := by
    intro n
    have hlt := Nat.mod_lt n hM
    rw [← Nat.mod_add_mod]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h : n % M + 1 = M := h
      rw [h, Nat.mod_self, hd]
  refine ⟨hM, fun n => by simp, fun n => ?_, ?_⟩
  · simp only [hstep]
    exact hw _ (Nat.mod_lt n hM)
  · obtain ⟨n, hn, h⟩ := hs
    refine ⟨n, ?_⟩
    simp only [hstep]
    rwa [Nat.mod_eq_of_lt hn]

/-- An instance: two observations, each strictly revealed preferred to the other. -/
theorem matrixCycle_instance :
    MatrixCycle (fun k l : Fin 2 => if k = l then (0 : ℝ) else -1) 2
      fun n => (fun m : ℕ => if m = 1 then (1 : Fin 2) else 0) (n % 2) :=
  matrixCycle_of_path (d := fun m : ℕ => if m = 1 then (1 : Fin 2) else 0) (by lia) (by simp)
    (fun n hn => by split_ifs <;> norm_num) ⟨0, by lia, by simp⟩

/-- A matrix that violates GARP has a cycle. -/
theorem exists_matrixCycle (h : ¬ MatrixGARP a) : ∃ L c, MatrixCycle a L c := by
  rw [MatrixGARP, claim_1_3_acyclic_iff_no_cycle, not_not] at h
  obtain ⟨L, x, hL, hR, hP⟩ := h
  refine ⟨L, _, matrixCycle_of_path (d := fun n => if n < L then x n else x 0) hL (by simp)
    (fun n hn => ?_) ⟨L - 1, by lia, ?_⟩⟩
  · by_cases h1 : n + 1 < L
    · simpa [hn, h1] using hR n h1
    · have h2 : n = L - 1 := by lia
      simp only [hn, h1, ↓reduceIte]
      exact h2 ▸ hP.le
  · have h1 : L - 1 < L := by lia
    have h2 : ¬ L - 1 + 1 < L := by lia
    simpa [h1, h2] using hP

/-- Going directly from `c r` to `c (r + j)` shortens a cycle by `j - 1`, provided that a strict
comparison is left. -/
theorem MatrixCycle.shortcut {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c) {r j : ℕ} (hj : 1 ≤ j)
    (hjL : j < L) (hw : a (c r) (c (r + j)) ≤ 0)
    (hs : a (c r) (c (r + j)) < 0 ∨ ∃ n, j ≤ n ∧ n < L ∧ a (c (r + n)) (c (r + n + 1)) < 0) :
    ∃ c', MatrixCycle a (L - j + 1) c' := by
  let d : ℕ → κ := fun n => if n = 0 then c r else c (r + j + n - 1)
  have h0 : ∀ n, 1 ≤ n → d n = c (r + (j + n - 1)) := fun n hn => by
    have : n ≠ 0 := by lia
    simp only [d, this, ↓reduceIte]
    congr 1
    lia
  have h1 : ∀ n, 1 ≤ n → d (n + 1) = c (r + (j + n - 1) + 1) := fun n hn => by
    rw [h0 _ (by lia)]
    congr 1
    lia
  have h2 : d 1 = c (r + j) := by
    rw [h0 1 le_rfl]
    congr 1
  refine ⟨_, matrixCycle_of_path (d := d) (by lia) ?_ (fun n hn => ?_) ?_⟩
  · rw [h0 _ (by lia), show j + (L - j + 1) - 1 = L by lia, h.periodic]
    simp [d]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, h2]
      simpa [d] using hw
    · rw [h0 n hn, h1 n hn]
      exact h.weak _
  · rcases hs with hs | ⟨n, hn1, hn2, hs⟩
    · refine ⟨0, by lia, ?_⟩
      rw [zero_add, h2]
      simpa [d] using hs
    · refine ⟨n - j + 1, by lia, ?_⟩
      rw [h0 _ (by lia), h1 _ (by lia), show j + (n - j + 1) - 1 = n by lia]
      exact hs

/-- **Chords of a minimal cycle.** If no cycle is shorter, then `c r` does not strictly afford
`c (r + j)`, `2 ≤ j < L`; and if it affords it exactly, then all comparisons from `c (r + j)` around
to `c r` are equalities. -/
theorem MatrixCycle.chord {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c)
    (hmin : ∀ M < L, ¬ ∃ c', MatrixCycle a M c') {r j : ℕ} (hj : 2 ≤ j) (hjL : j < L) :
    0 ≤ a (c r) (c (r + j)) ∧ (a (c r) (c (r + j)) ≤ 0 →
      ∀ n, j ≤ n → n < L → a (c (r + n)) (c (r + n + 1)) = 0) := by
  constructor
  · by_contra hc
    exact hmin _ (by lia) (h.shortcut (by lia) hjL (not_le.1 hc).le (Or.inl (not_le.1 hc)))
  · intro h0 n hn hnL
    refine le_antisymm (h.weak _) (not_lt.1 fun hc => ?_)
    exact hmin _ (by lia) (h.shortcut (by lia) hjL h0 (Or.inr ⟨n, hn, hnL, hc⟩))

/-- A strict comparison is met within one round from any starting point. -/
theorem MatrixCycle.exists_strict {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c) (r : ℕ) :
    ∃ n < L, a (c (r + n)) (c (r + n + 1)) < 0 := by
  obtain ⟨n, hn⟩ := h.strict
  have hper : Function.Periodic (fun n => a (c n) (c (n + 1))) L := fun n => by
    simp only [h.periodic, show n + L + 1 = n + 1 + L by lia]
  refine ⟨(n + (L - 1) * r) % L, Nat.mod_lt _ h.length_pos, ?_⟩
  have h1 := hper.map_mod_nat (r + (n + (L - 1) * r) % L)
  have h2 := hper.map_mod_nat n
  have h3 : (r + (n + (L - 1) * r) % L) % L = n % L := by
    have h4 : r + (n + (L - 1) * r) = n + L * r := by
      obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := h.length_pos; lia⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [Nat.add_mod_mod, h4, Nat.add_mul_mod_self_left]
  rw [h3] at h1
  exact (h1.symm.trans h2).trans_lt hn

/-- A cycle has a member at which a given function of the members is minimal; its position can be
taken at least `2` in a cycle of length at least `2`. -/
theorem MatrixCycle.exists_min {L : ℕ} {c : ℕ → κ} (h : MatrixCycle a L c) (hL : 2 ≤ L)
    (f : κ → ℝ) : ∃ t, ∀ n, f (c (t + 2)) ≤ f (c n) := by
  obtain ⟨s, -, hs⟩ := (Finset.range L).exists_min_image (fun n => f (c n))
    ⟨0, Finset.mem_range.2 (by lia)⟩
  have hper : Function.Periodic c L := h.periodic
  refine ⟨s + L - 2, fun n => ?_⟩
  rw [show s + L - 2 + 2 = s + L by lia, h.periodic, ← hper.map_mod_nat n]
  exact hs _ (Finset.mem_range.2 (Nat.mod_lt _ (by lia)))

/-! ### Plane geometry -/

/-- The geometric step. Let `u` and `v` be the positions of `k` and `m` relative to `l`, both to the
right of `l`. The prices `(α, β)` of `j` give `j → k` and not `j → l`, `j → m`; the prices `(ε, ζ)`
of `k` give `k → l` and not `k → m`; the prices `(γ, δ)` of `l` give `l → m` and not `l → k`. Then
two of the points coincide, or all are on a budget line of `l`. -/
theorem two_goods_collinear {α β γ δ ε ζ u₁ u₂ v₁ v₂ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hζ : 0 < ζ)
    (hu : 0 ≤ u₁) (hv : 0 ≤ v₁) (h1 : α * u₁ + β * u₂ ≤ 0)
    (h2 : α * u₁ + β * u₂ ≤ α * v₁ + β * v₂) (h3 : 0 ≤ ε * u₁ + ζ * u₂)
    (h4 : ε * u₁ + ζ * u₂ ≤ ε * v₁ + ζ * v₂) (h5 : γ * v₁ + δ * v₂ ≤ 0)
    (h6 : 0 ≤ γ * u₁ + δ * u₂) :
    (u₁ = 0 ∧ u₂ = 0) ∨ (v₁ = 0 ∧ v₂ = 0) ∨
      (0 < u₁ ∧ u₁ * v₂ = v₁ * u₂ ∧ γ * u₁ + δ * u₂ = 0 ∧ γ * v₁ + δ * v₂ = 0) := by
  rcases hu.eq_or_lt with hu0 | hu0
  · refine Or.inl ⟨hu0.symm, ?_⟩
    rw [← hu0] at h1 h6
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hβ)
      (nonneg_of_mul_nonneg_right (by linarith) hδ)
  rcases hv.eq_or_lt with hv0 | hv0
  · refine Or.inr (Or.inl ⟨hv0.symm, ?_⟩)
    rw [← hv0] at h4 h5
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ)
      (nonneg_of_mul_nonneg_right (a := ζ) (by linarith) hζ)
  have hD1 : u₁ * v₂ - v₁ * u₂ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := δ) ?_ hδ
    linarith [mul_nonpos_of_nonneg_of_nonpos hu0.le h5, mul_nonneg hv0.le h6]
  have hD2 : 0 ≤ u₁ * v₂ - v₁ * u₂ := by
    rcases le_total u₁ v₁ with huv | huv
    · refine nonneg_of_mul_nonneg_right (a := β) ?_ hβ
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 huv) h1,
        mul_nonneg hu0.le (sub_nonneg.2 h2)]
    · refine nonneg_of_mul_nonneg_right (a := ζ) ?_ hζ
      linarith [mul_nonneg (sub_nonneg.2 huv) h3, mul_nonneg hu0.le (sub_nonneg.2 h4)]
  have hD : u₁ * v₂ = v₁ * u₂ := by linarith
  have h7 : u₁ * (γ * v₁ + δ * v₂) = v₁ * (γ * u₁ + δ * u₂) := by linear_combination δ * hD
  have h8 : γ * u₁ + δ * u₂ = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_right (a := v₁) ?_ hv0) h6
    rw [← h7]
    exact mul_nonpos_of_nonneg_of_nonpos hu0.le h5
  refine Or.inr (Or.inr ⟨hu0, hD, h8, ?_⟩)
  rw [h8, mul_zero] at h7
  exact (mul_eq_zero.1 h7).resolve_left hu0.ne'

/-! ### Theorem 3.4 -/

variable {X : Set (Fin 2 → ℝ)}

/-- The substantive half of Theorem 3.4: with two goods WARP implies GARP. -/
theorem garp_of_warp_two_goods {D : Dataset κ X} (hW : D.WARP) : D.GARP := by
  classical
  rw [Dataset.garp_iff_matrixGARP]
  rw [Dataset.warp_iff_matrixWARP] at hW
  by_contra hG
  have hex : ∃ L, ∃ c, MatrixCycle D.excess L c := exists_matrixCycle hG
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ M < Nat.find hex, ¬ ∃ c', MatrixCycle D.excess M c' := fun M => Nat.find_min hex
  generalize Nat.find hex = L at hc hmin
  have hL : 3 ≤ L := by
    by_contra hL
    obtain ⟨n, hn⟩ := hc.strict
    have h1 := hc.length_pos
    rcases (show L = 1 ∨ L = 2 by lia) with rfl | rfl
    · rw [hc.periodic, Dataset.excess_self] at hn
      exact hn.false
    · have := hc.weak (n + 1)
      rw [show n + 1 + 1 = n + 2 by lia, hc.periodic] at this
      exact hW _ _ this hn
  obtain ⟨t, ht⟩ := hc.exists_min (by lia) fun k => D.x k 0
  have hval : ∀ k l, D.excess k l =
      D.p k 0 * (D.x l 0 - D.x k 0) + D.p k 1 * (D.x l 1 - D.x k 1) := fun k l => by
    simp [Dataset.excess, dotProduct, Fin.sum_univ_two]
  have hsame : ∀ k l l', D.x l 0 = D.x l' 0 → D.x l 1 = D.x l' 1 →
      D.excess k l = D.excess k l' := fun k l l' h h' => by rw [hval, hval, h, h']
  -- all comparisons of one round cannot be equalities
  have hround : ∀ r, D.excess (c r) (c (r + 1)) = 0 → D.excess (c (r + 1)) (c (r + 2)) = 0 →
      D.excess (c r) (c (r + 2)) ≤ 0 → False := by
    intro r h0 h1 h2
    obtain ⟨n, hn, hs⟩ := hc.exists_strict r
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by lia) with rfl | rfl | h
    · exact hs.ne h0
    · exact hs.ne h1
    · exact hs.ne ((hc.chord hmin le_rfl (by lia)).2 h2 n h hn)
  have e1 := hc.weak t
  have e2 := hc.weak (t + 1)
  have e3 := hc.weak (t + 2)
  have d1 := (hc.chord hmin (r := t) le_rfl (by lia)).1
  have d2 := (hc.chord hmin (r := t + 1) le_rfl (by lia)).1
  have d3 := hc.chord hmin (r := t + 2) (j := L - 1) (by lia) (by lia)
  rw [show t + 2 + (L - 1) = t + 1 + L by lia, hc.periodic] at d3
  have d4 : 0 ≤ D.excess (c t) (c (t + 3)) := by
    rcases hL.eq_or_lt with rfl | h
    · rw [hc.periodic, Dataset.excess_self]
    · exact (hc.chord hmin (by lia) h).1
  simp only [show t + 1 + 1 = t + 2 by lia, show t + 2 + 1 = t + 3 by lia] at e1 e2 e3 d1 d2
  have m1 := ht (t + 1)
  have m2 := ht (t + 3)
  have g := two_goods_collinear (α := D.p (c t) 0) (β := D.p (c t) 1) (γ := D.p (c (t + 2)) 0)
    (δ := D.p (c (t + 2)) 1) (ε := D.p (c (t + 1)) 0) (ζ := D.p (c (t + 1)) 1)
    (u₁ := D.x (c (t + 1)) 0 - D.x (c (t + 2)) 0) (u₂ := D.x (c (t + 1)) 1 - D.x (c (t + 2)) 1)
    (v₁ := D.x (c (t + 3)) 0 - D.x (c (t + 2)) 0) (v₂ := D.x (c (t + 3)) 1 - D.x (c (t + 2)) 1)
    (D.price_pos _ _) (D.price_pos _ _) (D.price_pos _ _)
    (sub_nonneg.2 m1) (sub_nonneg.2 m2)
    (by rw [hval] at e1 d1; linarith) (by rw [hval] at e1 d4; linarith)
    (by rw [hval] at e2; linarith) (by rw [hval] at e2 d2; linarith)
    (by rw [hval] at e3; linarith) (by have := d3.1; rw [hval] at this; linarith)
  rcases g with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g0, g1, g2, g3⟩
  · have g1 := sub_eq_zero.1 g1
    have g2 := sub_eq_zero.1 g2
    have h1 := hsame (c t) _ _ g1 g2
    have h2 := hsame (c (t + 1)) _ _ g1 g2
    rw [Dataset.excess_self] at h2
    exact hround t (le_antisymm e1 (h1 ▸ d1)) h2.symm (h1 ▸ e1)
  · have g1 := sub_eq_zero.1 g1
    have g2 := sub_eq_zero.1 g2
    have h1 := hsame (c (t + 1)) _ _ g1 g2
    have h2 := hsame (c (t + 2)) _ _ g1 g2
    rw [Dataset.excess_self] at h2
    refine hround (t + 1) ?_ ?_ ?_
    · exact le_antisymm e2 (h1 ▸ d2)
    · exact h2
    · exact h1 ▸ e2
  · have h1 : D.excess (c (t + 2)) (c (t + 1)) = 0 := by rw [hval]; exact g2
    have h2 : D.excess (c (t + 2)) (c (t + 3)) = 0 := by rw [hval]; exact g3
    have h3 : D.excess (c (t + 1)) (c (t + 2)) = 0 := by
      have := d3.2 h1.le (L - 1) le_rfl (by lia)
      rwa [show t + 2 + (L - 1) + 1 = t + 2 + L by lia,
        show t + 2 + (L - 1) = t + 1 + L by lia, hc.periodic, hc.periodic] at this
    refine hround (t + 1) h3 h2 (le_of_eq ?_)
    rw [hval] at h3
    simp only [show t + 1 + 2 = t + 3 by lia]
    rw [hval]
    have h4 : D.p (c (t + 1)) 0 * (D.x (c (t + 1)) 0 - D.x (c (t + 2)) 0) +
        D.p (c (t + 1)) 1 * (D.x (c (t + 1)) 1 - D.x (c (t + 2)) 1) = 0 := by linarith
    have h5 : (D.x (c (t + 1)) 0 - D.x (c (t + 2)) 0) *
        (D.p (c (t + 1)) 0 * (D.x (c (t + 3)) 0 - D.x (c (t + 2)) 0) +
          D.p (c (t + 1)) 1 * (D.x (c (t + 3)) 1 - D.x (c (t + 2)) 1)) = 0 := by
      linear_combination D.p (c (t + 1)) 1 * g1 +
        (D.x (c (t + 3)) 0 - D.x (c (t + 2)) 0) * h4
    have := (mul_eq_zero.1 h5).resolve_left g0.ne'
    linarith

/-- **Theorem 3.4** (Chambers-Echenique, p. 38): with exactly two goods a dataset satisfies GARP iff
it satisfies WARP. The set of bundles and the number of observations are arbitrary. -/
theorem theorem_3_4 (D : Dataset κ X) : D.GARP ↔ D.WARP :=
  ⟨Dataset.GARP.warp, garp_of_warp_two_goods⟩

end CE.RationalDemand
