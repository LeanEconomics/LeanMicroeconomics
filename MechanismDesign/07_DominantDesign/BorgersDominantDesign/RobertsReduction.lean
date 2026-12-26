/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.RobertsRepairs

/-!
# Roberts' theorem: reduction to surjective rules

The corrected statement of Roberts' theorem, `RobertsStatement`, allows arbitrary type sets, and
rules whose range is a proper subset of the alternatives. It follows from the special case in which
the types are the utility functions and every alternative is chosen for some types
(`robertsStatement_of_surjective`).

Given a rule `q` with range `B`, the reduced rule takes utilities on `B` and gives every alternative
outside `B` the mean utility of the alternatives in `B`. The utility difference between an
alternative in `B` and this mean increases if the differences to all other alternatives in `B`
increase, so that the reduced rule satisfies PAD. That the utilities outside `B` do not matter for
the maximisation follows again from PAD, by lowering them.
-/

namespace Borgers.DominantDesign

/-- Roberts' theorem for the unrestricted domain of utility functions on the finite set `B` and for
surjective rules. This is a definition; the statement is proved in `../10_RobertsHylland`. -/
def RobertsSurjectiveStatement (ι : Type*) [Fintype ι] (B : Type*) : Prop :=
  Finite B → 3 ≤ ENat.card B → ∀ q : (ι → B → ℝ) → B, Function.Surjective q →
    SatisfiesPAD (valueUtility ι B) q → ∃ (k : ι → ℝ) (F : B → ℝ), (∀ i, 0 ≤ k i) ∧
      (∃ i, 0 < k i) ∧ IsAffineMaximizerOn (valueUtility ι B) q Set.univ k F

/-- If the differences between `v a` and all other values of `v` increase, then so does the
difference between `v a` and the mean of `v`. -/
theorem sub_mean_lt {B : Type*} [Fintype B] {a b : B} (hab : b ≠ a) {v w : B → ℝ}
    (h : ∀ c, c ≠ a → v a - v c < w a - w c) :
    v a - (∑ c, v c) / Fintype.card B < w a - (∑ c, w c) / Fintype.card B := by
  have hn : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have h1 : ∑ c, (v a - v c) < ∑ c, (w a - w c) := by
    refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ _, h b hab⟩
    by_cases hc : c = a
    · subst hc; simp
    · exact (h c hc).le
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have e : ∀ x : B → ℝ, x a - (∑ c, x c) / Fintype.card B =
      (Fintype.card B * x a - ∑ c, x c) / Fintype.card B := fun x => by field_simp
  rw [e, e]
  exact div_lt_div_of_pos_right h1 hn

/-- **Reduction of Roberts' theorem.** If Roberts' theorem holds for surjective rules on the
unrestricted domains of utility functions over the subsets of `A`, then the corrected statement
`RobertsStatement` holds for all utilities `u` over the alternatives `A`. -/
theorem robertsStatement_of_surjective {ι A : Type*} {Θ : ι → Type*} [Fintype ι]
    (H : ∀ B : Set A, RobertsSurjectiveStatement ι B) (u : (i : ι) → A → Θ i → ℝ) :
    RobertsStatement u := by
  classical
  intro hfin hu q hflex hpad
  have := Fintype.ofFinite A
  set B : Set A := Set.range q with hB
  have hother : ∀ a : B, ∃ b : B, b ≠ a := fun a => by
    obtain ⟨b, hb, hne⟩ := hflex.exists_ne a.1
    exact ⟨⟨b, hb⟩, fun e => hne (congrArg Subtype.val e)⟩
  choose T hT using hu
  -- the types with utilities `w` on `B` and the mean of `w` outside `B`
  let ext : (B → ℝ) → A → ℝ := fun w c =>
    if h : c ∈ B then w ⟨c, h⟩ else (∑ b, w b) / Fintype.card B
  have ext_mem : ∀ (w : B → ℝ) (b : B), ext w b = w b := fun w b => by simp [ext]
  have ext_not : ∀ (w : B → ℝ) (c : A), c ∉ B → ext w c = (∑ b, w b) / Fintype.card B :=
    fun w c hc => by simp [ext, hc]
  let lift : (ι → B → ℝ) → (i : ι) → Θ i := fun w i => T i (ext (w i))
  let q' : (ι → B → ℝ) → B := fun w => ⟨q (lift w), lift w, rfl⟩
  -- the reduced rule is surjective
  have hsurj : Function.Surjective q' := by
    rintro ⟨_, θ, rfl⟩
    let D : ι → ℝ := fun i => ∑ c, |u i (q θ) (θ i) - u i c (θ i)| + 1
    have hDpos : ∀ i c, u i (q θ) (θ i) - u i c (θ i) < D i := fun i c => by
      have h1 := Finset.single_le_sum (f := fun c => |u i (q θ) (θ i) - u i c (θ i)|)
        (fun c _ => abs_nonneg _) (Finset.mem_univ c)
      have h2 := le_abs_self (u i (q θ) (θ i) - u i c (θ i))
      simp only [D]
      linarith
    let N : ℝ := Fintype.card B
    have hN2 : 1 < N := by
      obtain ⟨b, hb⟩ := hother ⟨q θ, θ, rfl⟩
      have : 1 < Fintype.card B := Fintype.one_lt_card_iff.2 ⟨b, _, hb⟩
      have h' : (1 : ℝ) < Fintype.card B := by exact_mod_cast this
      exact h'
    let E : ι → ℝ := fun i => |D i| * (N / (N - 1))
    let w : ι → B → ℝ := fun i b => if (b : A) = q θ then E i else 0
    refine ⟨w, Subtype.ext (hpad θ (lift w) (q θ) rfl fun i c hc => ?_)⟩
    have hN1 : 0 < N - 1 := by linarith
    have hE1 : |D i| ≤ E i := by
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [le_div_iff₀ hN1]
      linarith
    have hE2 : E i - E i / N = |D i| := by
      simp only [E]
      field_simp
    have hD := (hDpos i c).trans_le (le_abs_self (D i))
    have ha : ext (w i) (q θ) = E i := by
      rw [ext_mem (w i) ⟨q θ, θ, rfl⟩]
      simp [w]
    simp only [lift, hT, ha]
    by_cases hcB : c ∈ B
    · rw [ext_mem (w i) ⟨c, hcB⟩]
      simp only [w, hc, ↓reduceIte]
      linarith
    · rw [ext_not (w i) c hcB]
      have : ∑ b, w i b = E i := by
        rw [Finset.sum_eq_single (⟨q θ, θ, rfl⟩ : B)]
        · simp [w]
        · intro b _ hb
          simp only [w, ite_eq_right_iff]
          exact fun e => absurd (Subtype.ext e) hb
        · simp
      rw [this]
      change _ < E i - E i / N
      linarith
  -- the reduced rule satisfies PAD
  have hpad' : SatisfiesPAD (valueUtility ι B) q' := by
    rintro w w' _ rfl hd
    refine Subtype.ext (hpad (lift w) (lift w') _ rfl fun i c hc => ?_)
    obtain ⟨b, hb⟩ := hother (q' w)
    simp only [lift, hT]
    have e : ∀ v : B → ℝ, ext v (q fun i => T i (ext (w i))) = v (q' w) := fun v => ext_mem v (q' w)
    rw [e, e]
    by_cases hcB : c ∈ B
    · rw [ext_mem _ ⟨c, hcB⟩, ext_mem _ ⟨c, hcB⟩]
      exact hd i ⟨c, hcB⟩ fun e => hc (congrArg Subtype.val e)
    · rw [ext_not _ c hcB, ext_not _ c hcB]
      exact sub_mean_lt hb fun c hc => hd i c hc
  have hcard : 3 ≤ ENat.card B := hflex
  obtain ⟨k, F, hk, hpos, haff⟩ := H B inferInstance hcard q' hsurj hpad'
  refine ⟨k, fun c => if h : c ∈ B then F ⟨c, h⟩ else 0, hk, hpos, ?_⟩
  intro θ c hc
  by_contra hlt
  rw [not_le] at hlt
  let b : B := ⟨c, hc⟩
  let a : B := ⟨q θ, θ, rfl⟩
  let w : ι → B → ℝ := fun i x => u i x (θ i)
  have hW : ∀ x : B, weightedWelfare u k (fun c => if h : c ∈ B then F ⟨c, h⟩ else 0) θ x =
      weightedWelfare (valueUtility ι B) k F w x := fun x => by
    simp [weightedWelfare, valueUtility, w]
  have hlt' : weightedWelfare (valueUtility ι B) k F w a <
      weightedWelfare (valueUtility ι B) k F w b := by
    rw [← hW a, ← hW b]
    exact hlt
  have hba : b ≠ a := by
    intro e
    rw [e] at hlt'
    exact lt_irrefl _ hlt'
  -- raise the utilities of `a` by a small amount, so that `b` is still better than `a`
  set δ := weightedWelfare (valueUtility ι B) k F w b - weightedWelfare (valueUtility ι B) k F w a
    with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt'
  have hK : 0 ≤ ∑ i, k i := Finset.sum_nonneg fun i _ => hk i
  let ε : ℝ := δ / (2 * ∑ i, k i + 1)
  have hε : 0 < ε := div_pos hδ0 (by linarith)
  have hεK : 2 * ε * ∑ i, k i < δ := by
    have : ε * (2 * ∑ i, k i + 1) = δ := div_mul_cancel₀ _ (by linarith)
    nlinarith
  let w₁ : ι → B → ℝ := fun i x => w i x + if x = a then 2 * ε else 0
  have hd : q' w₁ ≠ a := by
    intro e
    have h1 := haff w₁ b (Set.mem_univ b)
    rw [e] at h1
    have h2 : weightedWelfare (valueUtility ι B) k F w₁ a =
        weightedWelfare (valueUtility ι B) k F w a + 2 * ε * ∑ i, k i := by
      simp only [weightedWelfare, valueUtility, w₁, ↓reduceIte, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      ring
    have h3 : weightedWelfare (valueUtility ι B) k F w₁ b =
        weightedWelfare (valueUtility ι B) k F w b := by
      simp [weightedWelfare, valueUtility, w₁, hba]
    rw [h2, h3] at h1
    linarith
  set d := q' w₁ with hdef
  -- raise `d` a little as well and make all alternatives outside `B` very bad
  have hL : ∀ i, ∃ L : ℝ, ∀ c, L < u i c (θ i) ∧ L < (∑ x, w₁ i x) / Fintype.card B := fun i => by
    obtain ⟨C, hC⟩ := (Set.finite_range fun c =>
      min (u i c (θ i)) ((∑ x, w₁ i x) / Fintype.card B)).bddBelow
    refine ⟨C - 1, fun c => ?_⟩
    have := le_min_iff.1 (hC ⟨c, rfl⟩)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  choose L hL using hL
  let v : ι → A → ℝ := fun i c =>
    if h : c ∈ B then w₁ i ⟨c, h⟩ + (if (⟨c, h⟩ : B) = d then ε else 0) else L i
  have v_mem : ∀ i (x : B), v i x = w₁ i x + if x = d then ε else 0 := fun i x => by simp [v]
  have v_not : ∀ i c, c ∉ B → v i c = L i := fun i c hc => by simp [v, hc]
  let θ' : (i : ι) → Θ i := fun i => T i (v i)
  have r1 : q θ' = a := by
    refine hpad θ θ' a rfl fun i c hc => ?_
    simp only [θ', hT]
    rw [v_mem i a]
    by_cases hcB : c ∈ B
    · have hca : (⟨c, hcB⟩ : B) ≠ a := fun e => hc (congrArg Subtype.val e)
      rw [v_mem i ⟨c, hcB⟩]
      simp only [w₁, w, ↓reduceIte, hd.symm, hca]
      split_ifs <;> linarith
    · rw [v_not i c hcB]
      simp only [w₁, w, ↓reduceIte, hd.symm]
      linarith [(hL i c).1]
  have r2 : q θ' = d := by
    refine hpad (lift w₁) θ' d rfl fun i c hc => ?_
    simp only [θ', lift, hT]
    rw [v_mem i d, ext_mem _ d]
    by_cases hcB : c ∈ B
    · have hcd : (⟨c, hcB⟩ : B) ≠ d := fun e => hc (congrArg Subtype.val e)
      rw [v_mem i ⟨c, hcB⟩, ext_mem _ ⟨c, hcB⟩]
      simp only [↓reduceIte, hcd]
      linarith
    · rw [v_not i c hcB, ext_not _ c hcB]
      simp only [↓reduceIte]
      linarith [(hL i c).2]
  exact hd (Subtype.ext (r2.symm.trans r1))

end Borgers.DominantDesign
