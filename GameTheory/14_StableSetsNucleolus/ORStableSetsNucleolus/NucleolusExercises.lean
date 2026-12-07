/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.NucleolusExistence

/-!
# Exercises on the nucleolus (O&R, §14.3.3, p. 289; Notes, pp. 297–298)

* **Exercise 289.1** (production economy of Exercise 259.3, ORCore's `prodGame c W f`): the
  imputation `prodNucPoint` giving each worker `½(f(w) - f(w - 1))` (and the capitalist the rest)
  is in the nucleolus, and every point of the nucleolus gives each worker that amount
  (`exercise_289_1`, `exercise_289_1_unique`). Hypotheses: `f : ℕ → ℝ` with nonincreasing
  increments (discrete concavity) and `f(w - 1) ≤ f(w)`; the book's `f(0) = 0` is not needed. The
  book's real form (`f` concave and nondecreasing on `ℝ₊`) is `exercise_289_1_concave`; a
  concrete instance is `exercise_289_1_example`. The proof verifies Definition 286.1 directly:
  all coalitions other than `N` have excess at most `-½(f(w) - f(w - 1))` (`prodNuc_excess_le`),
  with equality at `{i}` and `N \ {i}` for each worker `i`.
* **Exercise 289.2** (Peleg 1968; weighted majority games `wmGame N w q`; homogeneity, zerosum
  and null weights bundled in `PelegHyp`; O&R's form of zerosum `isZerosum_iff_of_isSimple`).
  As printed the claim fails in the degenerate case `w(N) = 0` (correction):
  `exercise_289_2_printed_false` (one player, `w = 0`, `q = 0`). The quota must be positive; it is
  automatically when `|N| ≥ 2` (`wm_q_pos`). With `q > 0` we prove that `x = w / w(N)` is an
  imputation (`wm_mem_imputations`) and that it is the nucleolus (`exercise_289_2`,
  `wm_mem_nucleolus`). The key step is the least core condition `WMLeastCoreUnique`: every
  imputation `y` giving each minimal winning coalition at least `q / w(N)` equals `x` on `N`
  (`wm_leastCoreUnique`). Proof: if some `yᵢ < xᵢ`, take such `i` of least weight; `i` lies in a
  minimal winning `M`; `N \ (M \ {i})` wins (zerosum), so contains a minimal winning `M'` with
  `M ∩ M' = {i}`; the rest `K = N \ (M ∪ M')` has weight `wᵢ - (2q - w(N)) < wᵢ` (as `N \ M`
  loses), so `y ≥ x` on `K` and adding up gives `yᵢ ≥ xᵢ`. Instance: weights `(2, 1, 1, 1)`,
  quota `3` (`auntWM_pelegHyp`, `exercise_289_2_aunt`), the aunt game of Examples 282.3 and
  285.3 (`wmAunt_eq`); its nucleolus is `{(2/5, 1/5, 1/5, 1/5)}` (`aunt_nucleolus`), which is
  also its kernel (`aunt_nucleolus_eq_kernel`, by Example 285.3).

Verbal or cited (source map): the Notes on pp. 297–298 (claims 14 notes a–e); the equivalence
behind claim 14 notes b is Lemma 286.2 (`lemma_286_2`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Exercise 289.1: the production economy -/

/-- **Exercise 289.1** (O&R, p. 289). The candidate imputation in the production economy of
Exercise 259.3: each worker gets `Δ/2`, `Δ = f(w) - f(w - 1)`, and the capitalist
`f(w) - wΔ/2`. -/
noncomputable def prodNucPoint [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) : U → ℝ :=
  fun i => if i = c then f W.card - W.card * ((f W.card - f (W.card - 1)) / 2)
    else (f W.card - f (W.card - 1)) / 2

/-- The candidate gives each worker `Δ/2`, so a set `T` of workers gets `|T| Δ/2`. -/
theorem prodNuc_sum_sub [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ)
    {T : Finset U} (hT : T ⊆ W) :
    ∑ i ∈ T, prodNucPoint c W f i = T.card * ((f W.card - f (W.card - 1)) / 2) := by
  have h : ∀ i ∈ T, prodNucPoint c W f i = (f W.card - f (W.card - 1)) / 2 := by
    intro i hi
    have hic : i ≠ c := fun h => hc (h ▸ hT hi)
    simp [prodNucPoint, hic]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

/-- The capitalist's payoff in the candidate. -/
theorem prodNuc_c [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) :
    prodNucPoint c W f c = f W.card - W.card * ((f W.card - f (W.card - 1)) / 2) := by
  simp [prodNucPoint]

/-- The worth of the grand coalition of the production economy is `f(w)`. -/
theorem prodGame_v_N [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) :
    (prodGame c W f).v (insert c W) = f W.card := by
  have hNW : insert c W ∩ W = W := Finset.inter_eq_right.2 (Finset.subset_insert c W)
  change (if c ∈ insert c W then f (insert c W ∩ W).card else 0) = f W.card
  rw [hNW]
  simp

/-- **Exercise 289.1** (O&R, p. 289), the key estimate. Every coalition other than `N` has
excess at most `-Δ/2` at the candidate (`Δ = f(w) - f(w - 1) ≥ 0`, `f` discretely concave). -/
theorem prodNuc_excess_le [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card)
    {S : Finset U} (hS : IsCoalition (insert c W) S) (hSN : S ≠ insert c W) :
    excess (prodGame c W f) S (prodNucPoint c W f) ≤ -((f W.card - f (W.card - 1)) / 2) := by
  have hv : (prodGame c W f).v S = if c ∈ S then f (S ∩ W).card else 0 := rfl
  unfold excess
  rw [hv]
  by_cases hcS : c ∈ S
  · simp only [hcS, ↓reduceIte]
    have hSe : S = insert c (S ∩ W) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hi
        by_cases hic : i = c
        · exact Or.inl hic
        · rcases Finset.mem_insert.1 (hS.2 hi) with h | h
          · exact absurd h hic
          · exact Or.inr ⟨hi, h⟩
      · rintro (rfl | ⟨hi, -⟩)
        · exact hcS
        · exact hi
    have hcSW : c ∉ S ∩ W := fun h => hc (Finset.mem_inter.1 h).2
    have hsum : ∑ i ∈ S, prodNucPoint c W f i = prodNucPoint c W f c +
        (S ∩ W).card * ((f W.card - f (W.card - 1)) / 2) := by
      conv_lhs => rw [hSe]
      rw [Finset.sum_insert hcSW, prodNuc_sum_sub hc f Finset.inter_subset_right]
    have hlt : (S ∩ W).card < W.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun h => hSN ?_⟩
      rw [hSe, h]
    obtain ⟨j, hj⟩ : ∃ j, W.card = (S ∩ W).card + j + 1 :=
      ⟨W.card - (S ∩ W).card - 1, by omega⟩
    have hb := increments_mul_le_of_concave f hconc (S ∩ W).card j
    have h1 : f W.card = f ((S ∩ W).card + j + 1) := by rw [hj]
    have h2 : f (W.card - 1) = f ((S ∩ W).card + j) := by
      congr 1
      omega
    have hw : (W.card : ℝ) = (S ∩ W).card + j + 1 := by
      rw [hj]
      push_cast
      ring
    rw [hsum, prodNuc_c, hw, h1, h2]
    rw [h1, h2] at hmono
    have hjΔ : 0 ≤ (j : ℝ) * (f ((S ∩ W).card + j + 1) - f ((S ∩ W).card + j)) :=
      mul_nonneg (Nat.cast_nonneg j) (by linarith)
    nlinarith [hb, hjΔ]
  · simp only [hcS, ↓reduceIte]
    have hSW : S ⊆ W := fun i hi => by
      rcases Finset.mem_insert.1 (hS.2 hi) with h | h
      · exact absurd (h ▸ hi) hcS
      · exact h
    rw [prodNuc_sum_sub hc f hSW]
    have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hS.1
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hmono)]

/-- **Exercise 289.1** (O&R, p. 289). The candidate is an imputation. -/
theorem prodNuc_mem_imputations [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    {f : ℕ → ℝ} (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k)
    (hmono : f (W.card - 1) ≤ f W.card) :
    prodNucPoint c W f ∈ imputations (prodGame c W f) := by
  refine ⟨?_, fun i hi => ?_⟩
  · change ∑ i ∈ insert c W, prodNucPoint c W f i = (prodGame c W f).v (insert c W)
    rw [prodGame_v_N, Finset.sum_insert hc, prodNuc_sum_sub hc f subset_rfl, prodNuc_c]
    ring
  · have hv : (prodGame c W f).v {i} = if c ∈ ({i} : Finset U) then f ({i} ∩ W).card else 0 :=
      rfl
    rcases Finset.mem_insert.1 hi with rfl | hiW
    · have hcW : ({i} ∩ W : Finset U) = ∅ := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact hc
      rw [hv, hcW, prodNuc_c]
      simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_empty]
      rcases Nat.eq_zero_or_eq_succ_pred W.card with h0 | hk
      · rw [h0]
        simp
      · set j := W.card.pred with hjdef
        have hb := increments_mul_le_of_concave f hconc 0 j
        have e1 : 0 + j + 1 = W.card := by omega
        have e2 : 0 + j = W.card - 1 := by omega
        rw [e1, e2] at hb
        have hw : (W.card : ℝ) = j + 1 := by
          rw [hk]
          push_cast
          ring
        rw [hw]
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith [mul_nonneg hj0 (sub_nonneg.2 hmono)]
    · have hci : c ∉ ({i} : Finset U) := by
        rw [Finset.mem_singleton]
        rintro rfl
        exact hc hiW
      have hic : i ≠ c := fun h => hci (Finset.mem_singleton.2 h.symm)
      rw [hv]
      simp only [hci, ↓reduceIte, prodNucPoint, hic]
      linarith

/-- **Exercise 289.1** (O&R, p. 289). The candidate is in the nucleolus (Definition 286.1): an
objection `(S, y)` has `S ≠ N`, so `e(S, x) ≤ -Δ/2`; if some worker `i` gets `yᵢ < Δ/2` then
`{i}` is a counterobjection, if `yᵢ > Δ/2` then `N \ {i}` is one, and otherwise `y = x` on `N`. -/
theorem prodNuc_mem_nucleolus [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card) :
    prodNucPoint c W f ∈ nucleolus (prodGame c W f) := by
  have hx := prodNuc_mem_imputations hc hconc hmono
  refine ⟨hx, fun S y ⟨hS, hy, hlt⟩ => ?_⟩
  have hS' : IsCoalition (insert c W) S := hS
  have hNx : excess (prodGame c W f) (insert c W) (prodNucPoint c W f) = 0 :=
    excess_N_eq_zero hx
  have hNy : excess (prodGame c W f) (insert c W) y = 0 := excess_N_eq_zero hy
  have hSN : S ≠ insert c W := by
    rintro rfl
    linarith
  have hle := prodNuc_excess_le hc hconc hmono hS' hSN
  have hyN : ∑ k ∈ insert c W, y k = f W.card := by
    rw [← prodGame_v_N c W f]
    exact hy.1
  have hxi : ∀ i ∈ W, prodNucPoint c W f i = (f W.card - f (W.card - 1)) / 2 := by
    intro i hi
    have hic : i ≠ c := fun h => hc (h ▸ hi)
    simp [prodNucPoint, hic]
  by_cases h1 : ∃ i ∈ W, y i < (f W.card - f (W.card - 1)) / 2
  · obtain ⟨i, hi, hyi⟩ := h1
    have hci : c ∉ ({i} : Finset U) := by
      rw [Finset.mem_singleton]
      rintro rfl
      exact hc hi
    have hv0 : (prodGame c W f).v {i} = 0 := by
      change (if c ∈ ({i} : Finset U) then f ({i} ∩ W).card else 0) = 0
      simp only [hci, ↓reduceIte]
    refine ⟨{i}, ⟨Finset.singleton_nonempty i,
      Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hi)⟩, ?_, ?_⟩
    · simp only [excess, hv0, Finset.sum_singleton, hxi i hi]
      linarith
    · simp only [excess, hv0, Finset.sum_singleton]
      unfold excess at hle
      linarith
  by_cases h2 : ∃ i ∈ W, (f W.card - f (W.card - 1)) / 2 < y i
  · obtain ⟨i, hi, hyi⟩ := h2
    have hiN : i ∈ insert c W := Finset.mem_insert_of_mem hi
    have hci : c ≠ i := fun h => hc (h ▸ hi)
    have hcE : c ∈ (insert c W).erase i :=
      Finset.mem_erase.2 ⟨hci, Finset.mem_insert_self c W⟩
    have hNW : insert c W ∩ W = W := Finset.inter_eq_right.2 (Finset.subset_insert c W)
    have hvT : (prodGame c W f).v ((insert c W).erase i) = f (W.card - 1) := by
      change (if c ∈ (insert c W).erase i then f ((insert c W).erase i ∩ W).card else 0) = _
      rw [Finset.erase_inter, hNW, Finset.card_erase_of_mem hi]
      simp only [hcE, ↓reduceIte]
    have hxN : ∑ k ∈ insert c W, prodNucPoint c W f k = f W.card := by
      rw [← prodGame_v_N c W f]
      exact hx.1
    refine ⟨(insert c W).erase i, ⟨⟨c, hcE⟩, Finset.erase_subset i _⟩, ?_, ?_⟩
    · simp only [excess, hvT, Finset.sum_erase_eq_sub hiN, hxN, hyN, hxi i hi]
      linarith
    · simp only [excess, hvT, Finset.sum_erase_eq_sub hiN, hyN]
      unfold excess at hle
      linarith
  · push Not at h1 h2
    have hyW : ∀ i ∈ W, y i = prodNucPoint c W f i := fun i hi => by
      rw [hxi i hi]
      exact le_antisymm (h2 i hi) (h1 i hi)
    have hsW : ∑ k ∈ W, y k = ∑ k ∈ W, prodNucPoint c W f k := Finset.sum_congr rfl hyW
    have hyc : y c = prodNucPoint c W f c := by
      rw [Finset.sum_insert hc, hsW, prodNuc_sum_sub hc f subset_rfl] at hyN
      rw [prodNuc_c]
      linarith
    have heq : ∀ i ∈ insert c W, y i = prodNucPoint c W f i := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | h
      · exact hyc
      · exact hyW i h
    have hSeq : ∑ k ∈ S, y k = ∑ k ∈ S, prodNucPoint c W f k :=
      Finset.sum_congr rfl fun k hk => heq k (hS'.2 hk)
    unfold excess at hlt
    rw [hSeq] at hlt
    exact absurd hlt (lt_irrefl _)

/-- **Exercise 289.1** (O&R, p. 289). In the production economy with `f` discretely concave and
`f(w - 1) ≤ f(w)`, the imputation `prodNucPoint` is in the nucleolus and every point of the
nucleolus gives each worker `½[f(w) - f(w - 1)]`. -/
theorem exercise_289_1 [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card) :
    prodNucPoint c W f ∈ nucleolus (prodGame c W f) ∧
      ∀ y ∈ nucleolus (prodGame c W f), ∀ i ∈ W, y i = (f W.card - f (W.card - 1)) / 2 := by
  have hmem := prodNuc_mem_nucleolus hc hconc hmono
  refine ⟨hmem, fun y hy i hi => ?_⟩
  rw [nucleolus_eq_on_N hy hmem i (Finset.mem_insert_of_mem hi)]
  have hic : i ≠ c := fun h => hc (h ▸ hi)
  simp [prodNucPoint, hic]

/-- **Exercise 289.1** (O&R, p. 289), "the single imputation in the nucleolus": every point of the
nucleolus agrees with `prodNucPoint` on `N = {c} ∪ W`. -/
theorem exercise_289_1_unique [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card) :
    ∀ y ∈ nucleolus (prodGame c W f), ∀ i ∈ insert c W, y i = prodNucPoint c W f i :=
  fun _ hy i hi => nucleolus_eq_on_N hy (prodNuc_mem_nucleolus hc hconc hmono) i hi

/-- **Exercise 289.1** (O&R, p. 289), the book's form: for `f : ℝ → ℝ` concave and nondecreasing
on `ℝ₊` (the book's `f(0) = 0` is not needed), the nucleolus of the production economy gives
each worker `½[f(w) - f(w - 1)]`. -/
theorem exercise_289_1_concave [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (hm : MonotoneOn f (Set.Ici 0)) :
    prodNucPoint c W (fun m => f m) ∈ nucleolus (prodGame c W fun m => f m) ∧
      ∀ y ∈ nucleolus (prodGame c W fun m => f m), ∀ i ∈ W,
        y i = (f W.card - f ((W.card - 1 : ℕ) : ℝ)) / 2 := by
  have hconc : ∀ k : ℕ, f ((k + 2 : ℕ) : ℝ) - f ((k + 1 : ℕ) : ℝ) ≤
      f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k
    have hk0 : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (Nat.cast_nonneg k)
    have hk2 : (k : ℝ) + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have h := hf.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmid : (1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k : ℝ) + 2) = (k : ℝ) + 1 := by
      simp only [smul_eq_mul]
      ring
    rw [hmid, smul_eq_mul, smul_eq_mul] at h
    push_cast
    linarith
  have hmono : f ((W.card - 1 : ℕ) : ℝ) ≤ f (W.card : ℝ) :=
    hm (Set.mem_Ici.2 (Nat.cast_nonneg _)) (Set.mem_Ici.2 (Nat.cast_nonneg _))
      (Nat.cast_le.2 (Nat.sub_le _ _))
  exact exercise_289_1 (f := fun m : ℕ => f m) hc hconc hmono

/-- **Exercise 289.1** (O&R, p. 289), a concrete instance: one capitalist (`0`), two workers
(`1`, `2`), `f(m) = m`. The nucleolus is `{(1, 1/2, 1/2)}`. -/
theorem exercise_289_1_example :
    ∀ y ∈ nucleolus (prodGame (0 : Fin 3) {1, 2} fun m => (m : ℝ)), y = ![1, 1 / 2, 1 / 2] := by
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hW : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hconc : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
    intro k
    push_cast
    linarith
  have hmono : (((({1, 2} : Finset (Fin 3)).card - 1 : ℕ)) : ℝ) ≤
      ((({1, 2} : Finset (Fin 3)).card : ℕ) : ℝ) := by
    rw [hW]
    norm_num
  intro y hy
  have h := exercise_289_1_unique (f := fun m : ℕ => (m : ℝ)) hc hconc hmono y hy
  funext i
  rw [h i (by fin_cases i <;> decide)]
  fin_cases i <;> simp [prodNucPoint, hW] <;> norm_num

/-! ### Exercise 289.2: weighted majority games -/

/-- **Exercise 289.2** (O&R, p. 289). The weighted majority game with weights `w` and quota `q`:
`v(S) = 1` if `w(S) ≥ q` and `0` otherwise, for coalitions `S` (and `v ∅ = 0`, ORCore's
normalisation). -/
noncomputable def wmGame (N : Finset U) (w : U → ℝ) (q : ℝ) : TUGame U where
  N := N
  v S := if S.Nonempty ∧ q ≤ ∑ i ∈ S, w i then 1 else 0
  v_empty := by simp

/-- The worths of a weighted majority game, unfolded. -/
theorem wm_v (N : Finset U) (w : U → ℝ) (q : ℝ) (S : Finset U) :
    (wmGame N w q).v S = if S.Nonempty ∧ q ≤ ∑ i ∈ S, w i then 1 else 0 := rfl

/-- `v(S) = 1` iff `S` is nonempty with `w(S) ≥ q`. -/
theorem wm_v_eq_one_iff {N : Finset U} {w : U → ℝ} {q : ℝ} {S : Finset U} :
    (wmGame N w q).v S = 1 ↔ S.Nonempty ∧ q ≤ ∑ i ∈ S, w i := by
  rw [wm_v]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 (by norm_num), fun h' => absurd h' h⟩

/-- Worths of a weighted majority game are `0` or `1`. -/
theorem wm_v_cases (N : Finset U) (w : U → ℝ) (q : ℝ) (S : Finset U) :
    (wmGame N w q).v S = 0 ∨ (wmGame N w q).v S = 1 := by
  rw [wm_v]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Winning coalitions of a weighted majority game: coalitions with `w(S) ≥ q`. -/
theorem wm_isWinning_iff {N : Finset U} {w : U → ℝ} {q : ℝ} {S : Finset U} :
    IsWinning (wmGame N w q) S ↔ IsCoalition N S ∧ q ≤ ∑ i ∈ S, w i := by
  unfold IsWinning
  rw [wm_v_eq_one_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

/-- **Exercise 289.2** (O&R, p. 289). A weighted majority game is a simple game iff `N` is
nonempty and `w(N) ≥ q`. -/
theorem wm_isSimple_iff {N : Finset U} {w : U → ℝ} {q : ℝ} :
    (wmGame N w q).IsSimple ↔ N.Nonempty ∧ q ≤ ∑ i ∈ N, w i :=
  ⟨fun h => wm_v_eq_one_iff.1 h.2, fun h => ⟨fun S _ => wm_v_cases N w q S, wm_v_eq_one_iff.2 h⟩⟩

/-- **Exercise 289.2** (O&R, p. 289). For a simple game, ORCore's zerosum condition
(`v(S) + v(N \ S) = v(N)`, Exercise 261.2) is O&R's wording here: for each coalition `S` either
`v(S) = 1` or `v(N \ S) = 1`, but not both. -/
theorem isZerosum_iff_of_isSimple [DecidableEq U] {G : TUGame U} (hG : G.IsSimple) :
    G.IsZerosum ↔ ∀ S, IsCoalition G.N S →
      (G.v S = 1 ∨ G.v (G.N \ S) = 1) ∧ ¬ (G.v S = 1 ∧ G.v (G.N \ S) = 1) := by
  have hc : ∀ S, IsCoalition G.N S → G.v (G.N \ S) = 0 ∨ G.v (G.N \ S) = 1 := by
    intro S _
    rcases (G.N \ S).eq_empty_or_nonempty with h | h
    · left
      rw [h, G.v_empty]
    · exact hG.1 _ ⟨h, Finset.sdiff_subset⟩
  constructor
  · intro hz S hS
    have h := hz S hS
    rw [hG.2] at h
    rcases hG.1 S hS with h1 | h1 <;> rcases hc S hS with h2 | h2 <;> rw [h1, h2] at h ⊢
    all_goals first | (norm_num at h; done) | norm_num
  · intro hz S hS
    have h := hz S hS
    rw [hG.2]
    rcases hG.1 S hS with h1 | h1 <;> rcases hc S hS with h2 | h2 <;> rw [h1, h2] at h ⊢
    all_goals first | (norm_num at h; done) | norm_num

/-- **Exercise 289.2** (O&R, p. 289). The hypotheses of the exercise on the weighted majority
game `⟨N, v⟩` with weights `w` and quota `q`: nonnegative weights, a simple game, homogeneous
(`w(S) = q` for every minimal winning `S`), zerosum, and `wᵢ = 0` for every player in no minimal
winning coalition. -/
structure PelegHyp [DecidableEq U] (N : Finset U) (w : U → ℝ) (q : ℝ) : Prop where
  /-- Nonnegative weights `w ∈ ℝ^N_+`. -/
  nonneg : ∀ i ∈ N, 0 ≤ w i
  /-- The game is simple (`v(N) = 1`). -/
  simple : (wmGame N w q).IsSimple
  /-- Homogeneous: `w(S) = q` for every minimal winning coalition `S`. -/
  homogeneous : ∀ S, IsMinimalWinning (wmGame N w q) S → ∑ i ∈ S, w i = q
  /-- Zerosum (ORCore's form; O&R's form is `isZerosum_iff_of_isSimple`). -/
  zerosum : (wmGame N w q).IsZerosum
  /-- Players in no minimal winning coalition have weight `0`. -/
  null_weight : ∀ i ∈ N, (∀ S, IsMinimalWinning (wmGame N w q) S → i ∉ S) → w i = 0

/-- **Exercise 289.2** (O&R, p. 289), the uniqueness condition behind Peleg's theorem: every
imputation giving each minimal winning coalition at least `q / w(N)` (the share it gets at
`w / w(N)`) equals `w / w(N)` on `N`. (It holds under `PelegHyp` with `q > 0`:
`wm_leastCoreUnique`.) -/
def WMLeastCoreUnique (N : Finset U) (w : U → ℝ) (q : ℝ) : Prop :=
  ∀ y ∈ imputations (wmGame N w q),
    (∀ M, IsMinimalWinning (wmGame N w q) M → q / ∑ i ∈ N, w i ≤ ∑ i ∈ M, y i) →
      ∀ i ∈ N, y i = w i / ∑ j ∈ N, w j

/-- **Exercise 289.2** (O&R, p. 289), correction (E7). With at least two players the
hypotheses force a positive quota: if `q ≤ 0` then `{i}` and `N \ {i}` would both win. -/
theorem wm_q_pos [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ} (h : PelegHyp N w q)
    (hN : 1 < N.card) : 0 < q := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hN
  by_contra hq
  have hq' : q ≤ 0 := not_lt.1 hq
  have hz := h.zerosum {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
  change (wmGame N w q).v {i} + (wmGame N w q).v (N \ {i}) = (wmGame N w q).v N at hz
  have h1 : (wmGame N w q).v {i} = 1 := by
    refine wm_v_eq_one_iff.2 ⟨Finset.singleton_nonempty i, ?_⟩
    rw [Finset.sum_singleton]
    linarith [h.nonneg i hi]
  have hjm : j ∈ N \ {i} :=
    Finset.mem_sdiff.2 ⟨hj, fun hji => hij (Finset.mem_singleton.1 hji).symm⟩
  have h2 : (wmGame N w q).v (N \ {i}) = 1 :=
    wm_v_eq_one_iff.2 ⟨⟨j, hjm⟩,
      hq'.trans (Finset.sum_nonneg fun k hk => h.nonneg k (Finset.mem_sdiff.1 hk).1)⟩
  have h3 : (wmGame N w q).v N = 1 := h.simple.2
  linarith

/-- **Exercise 289.2** (O&R, p. 289). With a positive quota, `x = w / w(N)` is an imputation.
(If some `{i}` wins, every other player is in no minimal winning coalition, so has weight `0`
and `xᵢ = 1`.) -/
theorem wm_mem_imputations [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) :
    (fun i => w i / ∑ j ∈ N, w j) ∈ imputations (wmGame N w q) := by
  set t := ∑ j ∈ N, w j with ht
  have hvN : (wmGame N w q).v N = 1 := h.simple.2
  have hqt : q ≤ t := (wm_v_eq_one_iff.1 hvN).2
  have htpos : 0 < t := lt_of_lt_of_le hq hqt
  refine ⟨?_, fun i hi => ?_⟩
  · change ∑ i ∈ N, w i / t = (wmGame N w q).v N
    rw [hvN, ← Finset.sum_div, ← ht, div_self htpos.ne']
  · change (wmGame N w q).v {i} ≤ w i / t
    rcases wm_v_cases N w q {i} with h0 | h1
    · rw [h0]
      exact div_nonneg (h.nonneg i hi) htpos.le
    · rw [h1]
      have hiwin : IsWinning (wmGame N w q) {i} :=
        ⟨⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩, h1⟩
      have hzero : ∀ j ∈ N, j ≠ i → w j = 0 := by
        intro j hj hji
        apply h.null_weight j hj
        intro M hM hjM
        by_cases hiM : i ∈ M
        · refine hM.2 {i} ?_ hiwin
          refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hiM, fun he => ?_⟩
          rw [← he] at hjM
          exact hji (Finset.mem_singleton.1 hjM)
        · have hz := h.zerosum {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
          change (wmGame N w q).v {i} + (wmGame N w q).v (N \ {i}) = (wmGame N w q).v N at hz
          rw [h1, hvN] at hz
          have hMsub : M ⊆ N \ {i} := by
            intro k hk
            refine Finset.mem_sdiff.2 ⟨hM.1.1.2 hk, fun hki => hiM ?_⟩
            rw [Finset.mem_singleton] at hki
            exact hki ▸ hk
          have hMq : q ≤ ∑ k ∈ M, w k := (wm_v_eq_one_iff.1 hM.1.2).2
          have hle : ∑ k ∈ M, w k ≤ ∑ k ∈ N \ {i}, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsub
              fun k hk _ => h.nonneg k (Finset.mem_sdiff.1 hk).1
          have hv1 : (wmGame N w q).v (N \ {i}) = 1 :=
            wm_v_eq_one_iff.2 ⟨⟨j, hMsub hjM⟩, hMq.trans hle⟩
          linarith
      have hti : t = w i := by
        rw [ht]
        exact Finset.sum_eq_single_of_mem i hi fun j hj hji => hzero j hj hji
      rw [← hti, div_self htpos.ne']

/-- Every winning coalition of a weighted majority game contains a minimal winning coalition. -/
theorem wm_exists_minimalWinning_subset {N : Finset U} {w : U → ℝ} {q : ℝ} {S : Finset U}
    (hS : IsWinning (wmGame N w q) S) :
    ∃ M, IsMinimalWinning (wmGame N w q) M ∧ M ⊆ S := by
  classical
  obtain ⟨M, hM, hmin⟩ := (S.powerset.filter fun T => IsWinning (wmGame N w q) T).exists_min_image
    Finset.card ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, hS⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  refine ⟨M, ⟨hM.2, fun T hT hTw => ?_⟩, hM.1⟩
  have hle := hmin T (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hT.subset.trans hM.1), hTw⟩)
  exact absurd (Finset.card_lt_card hT) (not_lt.2 hle)

/-- **Exercise 289.2** (O&R, p. 289), the least core condition: under the exercise's hypotheses
and `q > 0`, every imputation `y` with `y(M) ≥ q / w(N)` for all minimal winning `M` equals
`x = w / w(N)` on `N`. If `yᵢ < xᵢ` for some `i`, take such an `i` of least weight. Then `wᵢ > 0`,
so `i` is in a minimal winning `M`; `N \ (M \ {i})` wins (zerosum), so it contains a minimal
winning `M'`, and `M ∩ M' = {i}` since `N \ M` loses. With `K = N \ (M ∪ M')`, homogeneity gives
`w(K) = wᵢ - (2q - w(N)) < wᵢ`, so `y ≥ x` on `K`, and adding up `y(N) = x(N) = 1` over
`M`, `M'`, `K` yields `yᵢ ≥ xᵢ`. So `y ≥ x` on `N`, and equal sums force `y = x`. -/
theorem wm_leastCoreUnique [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) : WMLeastCoreUnique N w q := by
  intro y hy hM
  set t := ∑ j ∈ N, w j with ht
  have hvN : (wmGame N w q).v N = 1 := h.simple.2
  have hqt : q ≤ t := (wm_v_eq_one_iff.1 hvN).2
  have htpos : 0 < t := lt_of_lt_of_le hq hqt
  have hyN : ∑ i ∈ N, y i = 1 := hy.1.trans hvN
  have hy0 : ∀ i ∈ N, 0 ≤ y i := fun i hi => by
    have h1 : (wmGame N w q).v {i} ≤ y i := hy.2 i hi
    rcases wm_v_cases N w q {i} with h0 | h0 <;> rw [h0] at h1 <;> linarith
  have key : ∀ i ∈ N, w i / t ≤ y i := by
    by_contra hneg
    push Not at hneg
    obtain ⟨i0, hi0, hlt0⟩ := hneg
    obtain ⟨i, hiB, himin⟩ := (N.filter fun k => y k < w k / t).exists_min_image w
      ⟨i0, Finset.mem_filter.2 ⟨hi0, hlt0⟩⟩
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.1 hiB
    have hwi : w i ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hlt
      linarith [hy0 i hi]
    obtain ⟨M, hMmin, hiM⟩ : ∃ M, IsMinimalWinning (wmGame N w q) M ∧ i ∈ M := by
      by_contra hno
      push Not at hno
      exact hwi (h.null_weight i hi hno)
    have hMN : M ⊆ N := hMmin.1.1.2
    have hwM : ∑ k ∈ M, w k = q := h.homogeneous M hMmin
    have hlose : ∑ k ∈ N \ M, w k < q := by
      have hz := h.zerosum M hMmin.1.1
      change (wmGame N w q).v M + (wmGame N w q).v (N \ M) = (wmGame N w q).v N at hz
      rw [hMmin.1.2, hvN] at hz
      have h0 : (wmGame N w q).v (N \ M) = 0 := by linarith
      by_contra hge
      push Not at hge
      rcases (N \ M).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty] at hge
        linarith
      · have h1 : (wmGame N w q).v (N \ M) = 1 := wm_v_eq_one_iff.2 ⟨hne, hge⟩
        linarith
    have htM : ∑ k ∈ N \ M, w k + ∑ k ∈ M, w k = t := Finset.sum_sdiff hMN
    have hSwin : IsWinning (wmGame N w q) (N \ M.erase i) := by
      refine ⟨⟨⟨i, Finset.mem_sdiff.2 ⟨hi, Finset.notMem_erase i M⟩⟩, Finset.sdiff_subset⟩, ?_⟩
      rcases (M.erase i).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sdiff_empty]
        exact hvN
      · have hlos : ¬ IsWinning (wmGame N w q) (M.erase i) :=
          hMmin.2 _ (Finset.erase_ssubset hiM)
        have hcoal : IsCoalition N (M.erase i) := ⟨hne, (Finset.erase_subset i M).trans hMN⟩
        have hz := h.zerosum (M.erase i) hcoal
        change (wmGame N w q).v (M.erase i) + (wmGame N w q).v (N \ M.erase i) =
          (wmGame N w q).v N at hz
        have h0 : (wmGame N w q).v (M.erase i) = 0 := by
          rcases wm_v_cases N w q (M.erase i) with h0 | h1
          · exact h0
          · exact absurd ⟨hcoal, h1⟩ hlos
        rw [h0, hvN] at hz
        linarith
    obtain ⟨M', hM'min, hM'S⟩ := wm_exists_minimalWinning_subset hSwin
    have hM'N : M' ⊆ N := hM'min.1.1.2
    have hwM' : ∑ k ∈ M', w k = q := h.homogeneous M' hM'min
    have hiM' : i ∈ M' := by
      by_contra hni
      have hsub : M' ⊆ N \ M := by
        intro k hk
        have hkS := Finset.mem_sdiff.1 (hM'S hk)
        refine Finset.mem_sdiff.2 ⟨hkS.1, fun hkM => hkS.2 (Finset.mem_erase.2 ⟨?_, hkM⟩)⟩
        rintro rfl
        exact hni hk
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun k hk _ => h.nonneg k (Finset.mem_sdiff.1 hk).1
      linarith
    have hinter : M ∩ M' = {i} := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hkM, hkM'⟩
        by_contra hki
        exact (Finset.mem_sdiff.1 (hM'S hkM')).2 (Finset.mem_erase.2 ⟨hki, hkM⟩)
      · rintro rfl
        exact ⟨hiM, hiM'⟩
    have hUN : M ∪ M' ⊆ N := Finset.union_subset hMN hM'N
    have hsplit : ∀ f : U → ℝ, ∑ k ∈ N, f k =
        ∑ k ∈ M, f k + ∑ k ∈ M', f k - f i + ∑ k ∈ N \ (M ∪ M'), f k := by
      intro f
      have h1 := Finset.sum_union_inter (s₁ := M) (s₂ := M') (f := f)
      rw [hinter, Finset.sum_singleton] at h1
      have h2 : ∑ k ∈ N \ (M ∪ M'), f k + ∑ k ∈ M ∪ M', f k = ∑ k ∈ N, f k :=
        Finset.sum_sdiff hUN
      linarith
    have hwK := hsplit w
    have hyK := hsplit y
    rw [← ht, hwM, hwM'] at hwK
    rw [hyN] at hyK
    have hKge : ∀ k ∈ N \ (M ∪ M'), w k / t ≤ y k := by
      intro k hk
      have hkN : k ∈ N := (Finset.mem_sdiff.1 hk).1
      by_contra hlt'
      push Not at hlt'
      have hle := himin k (Finset.mem_filter.2 ⟨hkN, hlt'⟩)
      have hwk : w k ≤ ∑ j ∈ N \ (M ∪ M'), w j :=
        Finset.single_le_sum (fun j hj => h.nonneg j (Finset.mem_sdiff.1 hj).1) hk
      linarith
    have hsumK : (∑ k ∈ N \ (M ∪ M'), w k) / t ≤ ∑ k ∈ N \ (M ∪ M'), y k := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hKge
    have hMy := hM M hMmin
    have hM'y := hM M' hM'min
    have hwi_eq : w i = 2 * q - t + ∑ k ∈ N \ (M ∪ M'), w k := by linarith
    have hdiv : w i / t = 2 * (q / t) - 1 + (∑ k ∈ N \ (M ∪ M'), w k) / t := by
      rw [hwi_eq, add_div, sub_div, div_self htpos.ne', mul_div_assoc]
    linarith
  intro i hi
  have hsum : ∑ k ∈ N, w k / t = ∑ k ∈ N, y k := by
    rw [← Finset.sum_div, ← ht, div_self htpos.ne', hyN]
  exact ((Finset.sum_eq_sum_iff_of_le key).1 hsum i hi).symm

/-- **Exercise 289.2** (O&R, p. 289). Under the exercise's hypotheses and `q > 0`,
`x = w / w(N)` is in the nucleolus (Definition 286.1): an objection `(S, y)` with `S` losing is
countered by the winning `N \ S` (zerosum); with `S` winning it is countered by a minimal winning
`M` with `y(M) < q / w(N) = x(M)` (homogeneity), which exists by `wm_leastCoreUnique`. -/
theorem wm_mem_nucleolus [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) :
    (fun i => w i / ∑ j ∈ N, w j) ∈ nucleolus (wmGame N w q) := by
  have hL := wm_leastCoreUnique h hq
  have hx := wm_mem_imputations h hq
  set t := ∑ j ∈ N, w j with ht
  have hvN : (wmGame N w q).v N = 1 := h.simple.2
  have hqt : q ≤ t := (wm_v_eq_one_iff.1 hvN).2
  have htpos : 0 < t := lt_of_lt_of_le hq hqt
  have hex : ∀ T, excess (wmGame N w q) T (fun i => w i / t) =
      (wmGame N w q).v T - (∑ i ∈ T, w i) / t := fun T => by
    simp only [excess, Finset.sum_div]
  refine ⟨hx, fun S y ⟨hS, hy, hlt⟩ => ?_⟩
  have hS' : IsCoalition N S := hS
  have hyN : ∑ i ∈ N, y i = 1 := hy.1.trans hvN
  rw [hex] at hlt
  unfold excess at hlt
  rcases wm_v_cases N w q S with h0 | h1
  · have hz := h.zerosum S hS
    change (wmGame N w q).v S + (wmGame N w q).v (N \ S) = (wmGame N w q).v N at hz
    rw [h0, hvN] at hz
    have hT1 : (wmGame N w q).v (N \ S) = 1 := by linarith
    obtain ⟨hTne, -⟩ := wm_v_eq_one_iff.1 hT1
    have hsy : ∑ i ∈ N \ S, y i + ∑ i ∈ S, y i = ∑ i ∈ N, y i := Finset.sum_sdiff hS'.2
    have hsw : ∑ i ∈ N \ S, w i + ∑ i ∈ S, w i = t := Finset.sum_sdiff hS'.2
    have hab : (∑ i ∈ N \ S, w i) / t + (∑ i ∈ S, w i) / t = 1 := by
      rw [← add_div, hsw, div_self htpos.ne']
    have hb : 0 ≤ (∑ i ∈ S, w i) / t :=
      div_nonneg (Finset.sum_nonneg fun i hi => h.nonneg i (hS'.2 hi)) htpos.le
    refine ⟨N \ S, ⟨hTne, Finset.sdiff_subset⟩, ?_, ?_⟩
    · rw [hex]
      unfold excess
      rw [hT1]
      rw [h0] at hlt
      linarith
    · rw [hex]
      unfold excess
      rw [hT1, h0]
      rw [h0] at hlt
      linarith
  · have hqS : q ≤ ∑ i ∈ S, w i := (wm_v_eq_one_iff.1 h1).2
    obtain ⟨M, hM, hyM⟩ : ∃ M, IsMinimalWinning (wmGame N w q) M ∧ ∑ i ∈ M, y i < q / t := by
      by_contra hno
      have heq := hL y hy fun M hM => not_lt.1 fun hlt' => hno ⟨M, hM, hlt'⟩
      have hSeq : ∑ i ∈ S, y i = ∑ i ∈ S, w i / t :=
        Finset.sum_congr rfl fun i hi => heq i (hS'.2 hi)
      rw [hSeq, ← Finset.sum_div] at hlt
      linarith
    have hwM : ∑ i ∈ M, w i = q := h.homogeneous M hM
    have hvM : (wmGame N w q).v M = 1 := hM.1.2
    have hqdiv : q / t ≤ (∑ i ∈ S, w i) / t := (div_le_div_iff_of_pos_right htpos).2 hqS
    refine ⟨M, hM.1.1, ?_, ?_⟩
    · rw [hex]
      unfold excess
      rw [hvM, hwM]
      linarith
    · rw [hex]
      unfold excess
      rw [hvM, h1]
      linarith

/-- **Exercise 289.2** (O&R, p. 289; Peleg 1968), corrected (E7: `q > 0`, automatic when
`|N| ≥ 2` by `wm_q_pos`): the nucleolus of a zerosum homogeneous weighted majority game in which
players outside every minimal winning coalition have weight `0` consists of `x = w / w(N)` (it
is in the nucleolus, and every point of the nucleolus agrees with it on `N`). -/
theorem exercise_289_2 [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) :
    (fun i => w i / ∑ j ∈ N, w j) ∈ nucleolus (wmGame N w q) ∧
      ∀ y ∈ nucleolus (wmGame N w q), ∀ i ∈ N, y i = w i / ∑ j ∈ N, w j := by
  have hmem := wm_mem_nucleolus h hq
  exact ⟨hmem, fun y hy i hi => nucleolus_eq_on_N hy hmem i hi⟩

/-- **Exercise 289.2** (O&R, p. 289) as printed is false in the degenerate case `w(N) = 0` (E7):
one player with weight `0` and quota `0` satisfies all the hypotheses, the nucleolus gives the
player `1`, but `w / w(N) = 0 / 0` (`= 0` in Lean) is not even an imputation. -/
theorem exercise_289_2_printed_false :
    PelegHyp (Finset.univ : Finset (Fin 1)) (fun _ => 0) 0 ∧
      (fun i => (fun _ : Fin 1 => (0 : ℝ)) i / ∑ j : Fin 1, (fun _ : Fin 1 => (0 : ℝ)) j) ∉
        nucleolus (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0) ∧
      ∀ y ∈ nucleolus (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0), y 0 = 1 := by
  have hv1 : (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v {0} = 1 :=
    wm_v_eq_one_iff.2 ⟨Finset.singleton_nonempty 0, by simp⟩
  refine ⟨⟨fun _ _ => le_rfl, wm_isSimple_iff.2 ⟨Finset.univ_nonempty, by simp⟩,
    fun _ _ => by simp, fun S hS => ?_, fun _ _ _ => rfl⟩, fun hmem => ?_, fun y hy => ?_⟩
  · have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
      obtain ⟨k, hk⟩ := hS.1
      rwa [Subsingleton.elim i k]
    subst hSu
    change _ + (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v (Finset.univ \ Finset.univ) = _
    rw [Finset.sdiff_self, TUGame.v_empty, add_zero]
    rfl
  · have h := hmem.1.2 0 (Finset.mem_univ 0)
    change (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v {0} ≤ 0 / ∑ j : Fin 1, (0 : ℝ) at h
    rw [hv1] at h
    norm_num at h
  · have h := hy.1.1
    change ∑ i : Fin 1, y i = (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v Finset.univ at h
    have hvu : (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v Finset.univ = 1 :=
      wm_v_eq_one_iff.2 ⟨Finset.univ_nonempty, by simp⟩
    rw [hvu, Fin.sum_univ_one] at h
    exact h

/-! ### A concrete instance: weights `(2, 1, 1, 1)`, quota `3` (the aunt game) -/

/-- Weights `(2, 1, 1, 1)` as natural numbers. -/
def auntWeightNat (i : Fin 4) : ℕ := if i = 0 then 2 else 1

/-- Weights `(2, 1, 1, 1)`: the aunt (player `0`) has two votes. -/
def auntWeight (i : Fin 4) : ℝ := (auntWeightNat i : ℝ)

/-- The quota test `w(S) ≥ 3` in natural numbers. -/
theorem auntWeight_le_iff (S : Finset (Fin 4)) :
    (3 : ℝ) ≤ ∑ i ∈ S, auntWeight i ↔ 3 ≤ ∑ i ∈ S, auntWeightNat i := by
  rw [show ∑ i ∈ S, auntWeight i = ((∑ i ∈ S, auntWeightNat i : ℕ) : ℝ) from
    (Nat.cast_sum S auntWeightNat).symm]
  exact Nat.ofNat_le_cast

/-- `w(N) = 5`. -/
theorem auntWeight_sum : ∑ j ∈ Finset.univ, auntWeight j = 5 := by
  simp [auntWeight, auntWeightNat, Fin.sum_univ_four]
  norm_num

/-- The worths of the weighted majority game `(2, 1, 1, 1; 3)`. -/
theorem auntWM_v (S : Finset (Fin 4)) : (wmGame Finset.univ auntWeight 3).v S =
    if S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i then 1 else 0 := by
  rw [wm_v]
  simp only [auntWeight_le_iff]

/-- Winning coalitions of `(2, 1, 1, 1; 3)`, decidably. -/
theorem auntWM_win_iff (S : Finset (Fin 4)) :
    IsWinning (wmGame Finset.univ auntWeight 3) S ↔
      S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i := by
  simp only [wm_isWinning_iff, IsCoalition, Finset.subset_univ, and_true, auntWeight_le_iff]

/-- Minimal winning coalitions of `(2, 1, 1, 1; 3)`, decidably. -/
theorem auntWM_minWin_iff (M : Finset (Fin 4)) :
    IsMinimalWinning (wmGame Finset.univ auntWeight 3) M ↔
      (M.Nonempty ∧ 3 ≤ ∑ i ∈ M, auntWeightNat i) ∧
        ∀ S, S ⊂ M → ¬ (S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i) := by
  simp only [IsMinimalWinning, auntWM_win_iff]

/-- **Exercise 289.2** (O&R, p. 289), the hypotheses hold for `(2, 1, 1, 1; 3)`: simple,
homogeneous (every minimal winning coalition — `{0, j}` and `{1, 2, 3}` — has weight `3`),
zerosum, and every player is in a minimal winning coalition. -/
theorem auntWM_pelegHyp : PelegHyp Finset.univ auntWeight 3 := by
  have hhom : ∀ M : Finset (Fin 4), ((M.Nonempty ∧ 3 ≤ ∑ i ∈ M, auntWeightNat i) ∧
      ∀ S, S ⊂ M → ¬ (S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i)) →
        ∑ i ∈ M, auntWeightNat i = 3 := by decide
  have hzs : ∀ S : Finset (Fin 4), S.Nonempty →
      (if S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i then 1 else 0) +
        (if (Finset.univ \ S).Nonempty ∧ 3 ≤ ∑ i ∈ Finset.univ \ S, auntWeightNat i
          then 1 else 0) =
      (if (Finset.univ : Finset (Fin 4)).Nonempty ∧
          3 ≤ ∑ i ∈ (Finset.univ : Finset (Fin 4)), auntWeightNat i then 1 else (0 : ℕ)) := by
    decide
  have hmem : ∀ i : Fin 4, ∃ M : Finset (Fin 4), i ∈ M ∧
      (M.Nonempty ∧ 3 ≤ ∑ i ∈ M, auntWeightNat i) ∧
        ∀ S, S ⊂ M → ¬ (S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i) := by decide
  refine ⟨fun i _ => Nat.cast_nonneg _, wm_isSimple_iff.2 ⟨Finset.univ_nonempty, ?_⟩,
    fun M hM => ?_, fun S hS => ?_, fun i _ hi => ?_⟩
  · rw [auntWeight_sum]
    norm_num
  · have h := hhom M ((auntWM_minWin_iff M).1 hM)
    rw [show ∑ i ∈ M, auntWeight i = ((∑ i ∈ M, auntWeightNat i : ℕ) : ℝ) from
      (Nat.cast_sum M auntWeightNat).symm, h]
    norm_num
  · change (wmGame Finset.univ auntWeight 3).v S +
      (wmGame Finset.univ auntWeight 3).v (Finset.univ \ S) =
        (wmGame Finset.univ auntWeight 3).v Finset.univ
    rw [auntWM_v, auntWM_v, auntWM_v]
    exact_mod_cast hzs S hS.1
  · obtain ⟨M, hiM, hM⟩ := hmem i
    exact absurd hiM (hi M ((auntWM_minWin_iff M).2 hM))

/-- **Exercise 289.2** (O&R, p. 289) for `(2, 1, 1, 1; 3)`: the nucleolus consists of
`w / w(N)`. -/
theorem exercise_289_2_aunt :
    (fun i => auntWeight i / ∑ j ∈ Finset.univ, auntWeight j) ∈
        nucleolus (wmGame Finset.univ auntWeight 3) ∧
      ∀ y ∈ nucleolus (wmGame Finset.univ auntWeight 3), ∀ i ∈ Finset.univ,
        y i = auntWeight i / ∑ j ∈ Finset.univ, auntWeight j :=
  exercise_289_2 auntWM_pelegHyp (by norm_num)

/-- **Examples 282.3, 285.3** (O&R, pp. 282, 285) cross-check: the aunt game is the weighted
majority game with weights `(2, 1, 1, 1)` and quota `3`. -/
theorem wmAunt_eq : wmGame Finset.univ auntWeight 3 = auntGame := by
  have key : ∀ T : Finset (Fin 4), (T.Nonempty ∧ 3 ≤ ∑ i ∈ T, auntWeightNat i) ↔
      ((1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) ∨ (0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T ∨ 3 ∈ T))) := by decide
  unfold wmGame auntGame
  congr 1
  funext T
  simp only [auntWeight_le_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((key T).1 h1) h2
  · exact absurd ((key T).2 h2) h1
  · rfl

/-- **Exercise 289.2** (O&R, p. 289) applied to the aunt game (Examples 282.3, 285.3): its
nucleolus is `{(2/5, 1/5, 1/5, 1/5)}`. -/
theorem aunt_nucleolus : nucleolus auntGame = {![2 / 5, 1 / 5, 1 / 5, 1 / 5]} := by
  have hx : (fun i => auntWeight i / ∑ j ∈ Finset.univ, auntWeight j) =
      ![2 / 5, 1 / 5, 1 / 5, 1 / 5] := by
    funext i
    rw [auntWeight_sum]
    fin_cases i <;> simp [auntWeight, auntWeightNat]
  obtain ⟨hmem, huniq⟩ := exercise_289_2_aunt
  rw [hx, wmAunt_eq] at hmem
  rw [wmAunt_eq] at huniq
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => funext fun i => ?_⟩
  exact (huniq y hy i (Finset.mem_univ i)).trans (congrFun hx i)

/-- **Examples 285.3** (O&R, p. 285) and **Exercise 289.2** cross-check: in the aunt game the
nucleolus equals the kernel (both are `{(2/5, 1/5, 1/5, 1/5)}`; Lemma 287.1 gives `⊆`). -/
theorem aunt_nucleolus_eq_kernel : nucleolus auntGame = kernel auntGame := by
  rw [aunt_nucleolus, example_285_3]

end OR.StableSetsNucleolus
