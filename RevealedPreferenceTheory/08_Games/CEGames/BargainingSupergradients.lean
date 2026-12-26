/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Maximizing the Nash product: first-order conditions without derivatives

Chambers and Echenique, *Revealed Preference Theory*, §12.2.1, pp. 182-183: the first step in the
proof of Proposition 12.2. For concave, strictly increasing utilities that need not be
differentiable, a division `x` that gives every agent more than the disagreement point maximizes the
Nash product iff there are supergradients `μ i` of `u i` at `x i` for which the ratio of `μ i` to
the gain `u i (x i) - u i (d i)` is the same for all agents. The proof compares the slopes of
chords. The maximizer is then unique.
-/

namespace CE.Games

variable {ι : Type*} [Fintype ι]

/-- `μ` is a supergradient at `p` of the function `f` on the nonnegative half-line. -/
def IsHalfLineSupergradient (f : ℝ → ℝ) (p μ : ℝ) : Prop := ∀ z, 0 ≤ z → f z ≤ f p + μ * (z - p)

/-- `x` maximizes the Nash product for the disagreement point `d` among the divisions of at most
`∑ i, x i` that give every agent at least the disagreement outcome. -/
def MaximizesNashProduct (u : ι → ℝ → ℝ) (d x : ι → ℝ) : Prop :=
  ∀ y : ι → ℝ, (∀ i, d i ≤ y i) → ∑ i, y i ≤ ∑ i, x i →
    ∏ i, (u i (y i) - u i (d i)) ≤ ∏ i, (u i (x i) - u i (d i))

/-- A number between two sets of numbers. -/
theorem exists_separating {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : ∃ c, (∀ a ∈ A, a ≤ c) ∧ ∀ b ∈ B, c ≤ b := by
  obtain ⟨b0, hb0⟩ := hB
  exact ⟨sSup A, fun a ha => le_csSup ⟨b0, fun a ha => h a ha b0 hb0⟩ ha,
    fun b hb => csSup_le hA fun a ha => h a ha b hb⟩

/-- A concave function on the half-line has a supergradient at every positive point. -/
theorem exists_halfLineSupergradient {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {p : ℝ}
    (hp : 0 < p) : ∃ μ, IsHalfLineSupergradient f p μ := by
  obtain ⟨c, h1, h2⟩ := exists_separating
    (A := {r | ∃ z, p < z ∧ r = (f z - f p) / (z - p)})
    (B := {r | ∃ z, 0 ≤ z ∧ z < p ∧ r = (f p - f z) / (p - z)})
    ⟨_, p + 1, by linarith, rfl⟩ ⟨_, 0, le_rfl, hp, rfl⟩ (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨t, ht, htp, rfl⟩
      exact hf.slope_anti_adjacent ht (Set.mem_Ici.2 (hp.trans hz).le) htp hz)
  refine ⟨c, fun z hz => ?_⟩
  rcases lt_trichotomy z p with h | rfl | h
  · have := h2 _ ⟨z, hz, h, rfl⟩
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := h1 _ ⟨z, h, rfl⟩
    rw [div_le_iff₀ (by linarith)] at this
    linarith

/-- A supergradient of a strictly increasing function is positive. -/
theorem IsHalfLineSupergradient.pos {f : ℝ → ℝ} {p μ : ℝ} (h : IsHalfLineSupergradient f p μ)
    (hf : StrictMonoOn f (Set.Ici 0)) (hp : 0 ≤ p) : 0 < μ := by
  have h1 := h (p + 1) (by linarith)
  have h2 := hf (Set.mem_Ici.2 hp) (Set.mem_Ici.2 (by linarith : 0 ≤ p + 1)) (by linarith)
  linarith

/-- On a chord a concave function lies above the chord. -/
theorem chord_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {p q e : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (he : 0 ≤ e) (he1 : e ≤ 1) :
    f p + e * (f q - f p) ≤ f (p + e * (q - p)) := by
  have := hf.2 (Set.mem_Ici.2 hp) (Set.mem_Ici.2 hq) (sub_nonneg.2 he1) he (by ring)
  simp only [smul_eq_mul] at this
  rw [show p + e * (q - p) = (1 - e) * p + e * q by ring]
  linarith

/-- **Sufficiency of the first-order conditions, with uniqueness.** If supergradients at `x` are
proportional to the utility gains, then every other feasible division has a smaller Nash product. -/
theorem nashProduct_lt {u : ι → ℝ → ℝ} {d x μ : ι → ℝ}
    (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0)) (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i)
    (hμ : ∀ i, IsHalfLineSupergradient (u i) (x i) (μ i))
    (heq : ∀ i j, μ i / (u i (x i) - u i (d i)) = μ j / (u j (x j) - u j (d j)))
    {y : ι → ℝ} (hy : ∀ i, d i ≤ y i) (hsum : ∑ i, y i ≤ ∑ i, x i) (hne : y ≠ x) :
    ∏ i, (u i (y i) - u i (d i)) < ∏ i, (u i (x i) - u i (d i)) := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hne
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i =>
    sub_pos.2 (hu i (hd i) ((hd i).trans (hx i).le) (hx i))
  set c := μ i0 / (u i0 (x i0) - u i0 (d i0)) with hc
  have hc0 : 0 < c := div_pos ((hμ i0).pos (hu i0) ((hd i0).trans (hx i0).le)) (hG i0)
  have hμc : ∀ i, μ i = c * (u i (x i) - u i (d i)) := fun i =>
    (div_eq_iff (hG i).ne').1 (heq i i0)
  have hle : ∀ i, u i (y i) - u i (d i) ≤
      (u i (x i) - u i (d i)) * (1 + c * (y i - x i)) := by
    intro i
    have h1 := hμ i (y i) ((hd i).trans (hy i))
    rw [hμc i] at h1
    linarith
  have h0 : ∀ i, 0 ≤ u i (y i) - u i (d i) := fun i =>
    sub_nonneg.2 ((hu i).monotoneOn (hd i) ((hd i).trans (hy i)) (hy i))
  have h1 : ∀ i, 0 ≤ 1 + c * (y i - x i) := fun i =>
    nonneg_of_mul_nonneg_right ((h0 i).trans (hle i)) (hG i)
  have hP : 0 < ∏ i, (u i (x i) - u i (d i)) := Finset.prod_pos fun i _ => hG i
  have h2 : ∏ i, (1 + c * (y i - x i)) < 1 := by
    have h3 : Real.exp (∑ i, c * (y i - x i)) ≤ 1 := by
      rw [Real.exp_le_one_iff, ← Finset.mul_sum, Finset.sum_sub_distrib]
      exact mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)
    refine lt_of_lt_of_le ?_ h3
    rw [Real.exp_sum]
    by_cases hz : ∃ i, 1 + c * (y i - x i) = 0
    · obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      exact Finset.prod_pos fun i _ => Real.exp_pos _
    · push Not at hz
      refine Finset.prod_lt_prod₀ (fun i _ => lt_of_le_of_ne (h1 i) (hz i).symm)
        (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
      · rw [add_comm]
        exact Real.add_one_le_exp _
      · rw [add_comm]
        exact Real.add_one_lt_exp (mul_ne_zero hc0.ne' (sub_ne_zero.2 hi0))
  calc ∏ i, (u i (y i) - u i (d i))
      ≤ ∏ i, ((u i (x i) - u i (d i)) * (1 + c * (y i - x i))) :=
        Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hle i
    _ = (∏ i, (u i (x i) - u i (d i))) * ∏ i, (1 + c * (y i - x i)) := Finset.prod_mul_distrib
    _ < (∏ i, (u i (x i) - u i (d i))) * 1 := mul_lt_mul_of_pos_left h2 hP
    _ = _ := mul_one _

/-- Moving a small amount from agent `j` to agent `i` cannot raise the Nash product: the slope of a
chord of `u i` above `x i`, relative to the gain of `i`, is at most the slope of a chord of `u j`
below `x j`, relative to the gain of `j`. -/
theorem MaximizesNashProduct.slope_le {u : ι → ℝ → ℝ} {d x : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) (hmax : MaximizesNashProduct u d x) {i j : ι}
    {z t : ℝ} (hz : x i < z) (ht : 0 ≤ t) (htx : t < x j) :
    (u i z - u i (x i)) / (z - x i) / (u i (x i) - u i (d i)) ≤
      (u j (x j) - u j t) / (x j - t) / (u j (x j) - u j (d j)) := by
  classical
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hd i).trans (hx i).le
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i => sub_pos.2 (hu i (hd i) (hx0 i) (hx i))
  by_cases hij : i = j
  · subst hij
    exact div_le_div_of_nonneg_right
      ((hcu i).slope_anti_adjacent ht (Set.mem_Ici.2 ((hx0 i).trans hz.le)) htx hz) (hG i).le
  set a := (u i z - u i (x i)) / (z - x i) with ha
  set b := (u j (x j) - u j t) / (x j - t) with hb
  have ha0 : 0 < a := div_pos (sub_pos.2 (hu i (hx0 i) ((hx0 i).trans hz.le) hz)) (by linarith)
  have hb0 : 0 < b := div_pos (sub_pos.2 (hu j ht (hx0 j) htx)) (by linarith)
  rw [div_le_div_iff₀ (hG i) (hG j)]
  by_contra hcon
  push Not at hcon
  set Gi := u i (x i) - u i (d i) with hGi
  set Gj := u j (x j) - u j (d j) with hGj
  have hgap : 0 < a * Gj - b * Gi := by linarith
  obtain ⟨e, he0, he⟩ : ∃ e, 0 < e ∧ e ≤ z - x i ∧ e ≤ x j - t ∧ e ≤ x j - d j ∧
      e < (a * Gj - b * Gi) / (a * b) := by
    refine ⟨min (min (z - x i) (x j - t)) (min (x j - d j) ((a * Gj - b * Gi) / (a * b) / 2)), ?_,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · have h1 : 0 < (a * Gj - b * Gi) / (a * b) := div_pos hgap (mul_pos ha0 hb0)
      have h2 := hx j
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith
    · have h1 : 0 < (a * Gj - b * Gi) / (a * b) := div_pos hgap (mul_pos ha0 hb0)
      refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) ?_
      linarith
  obtain ⟨he1, he2, he3, he4⟩ := he
  rw [lt_div_iff₀ (mul_pos ha0 hb0)] at he4
  have hzx : 0 < z - x i := by linarith
  have hxt : 0 < x j - t := by linarith
  have hi : u i (x i) + a * e ≤ u i (x i + e) := by
    have := chord_le (hcu i) (hx0 i) ((hx0 i).trans hz.le) (div_nonneg he0.le hzx.le)
      ((div_le_one hzx).2 he1)
    rw [div_mul_cancel₀ _ hzx.ne'] at this
    calc u i (x i) + a * e = u i (x i) + e / (z - x i) * (u i z - u i (x i)) := by rw [ha]; ring
      _ ≤ _ := this
  have hj : u j (x j) - b * e ≤ u j (x j - e) := by
    have := chord_le (hcu j) (hx0 j) ht (div_nonneg he0.le hxt.le) ((div_le_one hxt).2 he2)
    rw [show x j + e / (x j - t) * (t - x j) = x j - e by field_simp; ring] at this
    calc u j (x j) - b * e = u j (x j) + e / (x j - t) * (u j t - u j (x j)) := by rw [hb]; ring
      _ ≤ _ := this
  let y : ι → ℝ := Function.update (Function.update x i (x i + e)) j (x j - e)
  have hyj : y j = x j - e := Function.update_self _ _ _
  have hyi : y i = x i + e := by
    simp only [y]
    rw [Function.update_of_ne hij, Function.update_self]
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k h1 h2 => by
    simp only [y]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hsplit : ∀ {R : Type} [CommMonoid R] (f : ι → R),
      ∏ k, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro R _ f
    rw [Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  have hsplit' : ∀ f : ι → ℝ,
      ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, y k = x k := fun k hk => by
    have h1 := Finset.mem_erase.1 hk
    exact hyk k (Finset.mem_erase.1 h1.2).1 h1.1
  have hle := hmax y (fun k => by
    by_cases h1 : k = j
    · rw [h1, hyj]; linarith
    by_cases h2 : k = i
    · rw [h2, hyi]; linarith [hx i]
    rw [hyk k h2 h1]
    exact (hx k).le) (by
      rw [hsplit' y, hsplit' x, hyi, hyj, Finset.sum_congr rfl hrest]
      linarith)
  rw [hsplit fun k => u k (y k) - u k (d k), hsplit fun k => u k (x k) - u k (d k), hyi, hyj,
    Finset.prod_congr rfl fun k hk => by rw [hrest k hk], ← mul_assoc, ← mul_assoc] at hle
  have hle' := le_of_mul_le_mul_right hle (Finset.prod_pos fun k _ => hG k)
  have h1 : Gi + a * e ≤ u i (x i + e) - u i (d i) := by rw [hGi]; linarith
  have h2 : Gj - b * e ≤ u j (x j - e) - u j (d j) := by rw [hGj]; linarith
  have h3 : 0 ≤ u j (x j - e) - u j (d j) :=
    sub_nonneg.2 ((hu j).monotoneOn (hd j) (Set.mem_Ici.2 (by linarith [hd j])) (by linarith))
  have h4 : (Gi + a * e) * (Gj - b * e) ≤ Gi * Gj :=
    calc (Gi + a * e) * (Gj - b * e) ≤ (Gi + a * e) * (u j (x j - e) - u j (d j)) :=
          mul_le_mul_of_nonneg_left h2 (by have := hG i; positivity)
      _ ≤ (u i (x i + e) - u i (d i)) * (u j (x j - e) - u j (d j)) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := hle'
  have h5 : (Gi + a * e) * (Gj - b * e) = Gi * Gj + e * (a * Gj - b * Gi - e * (a * b)) := by ring
  have h6 : 0 < e * (a * Gj - b * Gi - e * (a * b)) := mul_pos he0 (by linarith)
  linarith

/-- **First step of the proof of Proposition 12.2** (pp. 182-183): for concave and strictly
increasing utilities, a division `x ≫ d ≥ 0` maximizes the Nash product iff there are supergradients
`μ i` of `u i` at `x i` whose ratios to the utility gains coincide. No differentiability is
assumed. -/
theorem claim_12_2_first_order {u : ι → ℝ → ℝ} {d x : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) :
    MaximizesNashProduct u d x ↔ ∃ μ : ι → ℝ, (∀ i, IsHalfLineSupergradient (u i) (x i) (μ i)) ∧
      ∀ i j, μ i / (u i (x i) - u i (d i)) = μ j / (u j (x j) - u j (d j)) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hd i).trans (hx i).le
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i => sub_pos.2 (hu i (hd i) (hx0 i) (hx i))
  constructor
  · intro hmax
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨fun _ => 0, fun i => (h.false i).elim, fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i0⟩ := h
      obtain ⟨c, h1, h2⟩ := exists_separating
        (A := {r | ∃ i z, x i < z ∧
          r = (u i z - u i (x i)) / (z - x i) / (u i (x i) - u i (d i))})
        (B := {r | ∃ j t, 0 ≤ t ∧ t < x j ∧
          r = (u j (x j) - u j t) / (x j - t) / (u j (x j) - u j (d j))})
        ⟨_, i0, x i0 + 1, by linarith, rfl⟩ ⟨_, i0, 0, le_rfl, (hd i0).trans_lt (hx i0), rfl⟩ (by
          rintro _ ⟨i, z, hz, rfl⟩ _ ⟨j, t, ht, htx, rfl⟩
          exact hmax.slope_le hcu hu hd hx hz ht htx)
      refine ⟨fun i => c * (u i (x i) - u i (d i)), fun i z hz => ?_, fun i j => ?_⟩
      · rcases lt_trichotomy z (x i) with h | rfl | h
        · have := h2 _ ⟨i, z, hz, h, rfl⟩
          rw [le_div_iff₀ (hG i), le_div_iff₀ (by linarith)] at this
          linarith
        · simp
        · have := h1 _ ⟨i, z, h, rfl⟩
          rw [div_le_iff₀ (hG i), div_le_iff₀ (by linarith)] at this
          linarith
      · rw [mul_div_cancel_right₀ _ (hG i).ne', mul_div_cancel_right₀ _ (hG j).ne']
  · rintro ⟨μ, hμ, heq⟩ y hy hsum
    by_cases hne : y = x
    · rw [hne]
    · exact (nashProduct_lt hu hd hx hμ heq hy hsum hne).le

/-- The maximizer of the Nash product is unique, p. 183. -/
theorem claim_12_2_unique_maximizer {u : ι → ℝ → ℝ} {d x y : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) (hmax : MaximizesNashProduct u d x)
    (hy : ∀ i, d i ≤ y i) (hsum : ∑ i, y i ≤ ∑ i, x i)
    (heq : ∏ i, (u i (x i) - u i (d i)) ≤ ∏ i, (u i (y i) - u i (d i))) : y = x := by
  obtain ⟨μ, hμ, h⟩ := (claim_12_2_first_order hcu hu hd hx).1 hmax
  by_contra hne
  exact absurd (nashProduct_lt hu hd hx hμ h hy hsum hne) (not_lt.2 heq)

/-- **The weighted sum in the proof** (p. 183): `x` maximizes the Nash product iff it maximizes the
sum of the utilities weighted by `λ j = ∏_{i ≠ j} (u i (x i) - u i (d i))`. -/
theorem claim_12_2_weighted_sum [DecidableEq ι] {u : ι → ℝ → ℝ} {d x : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) :
    MaximizesNashProduct u d x ↔ ∀ y : ι → ℝ, (∀ i, d i ≤ y i) → ∑ i, y i ≤ ∑ i, x i →
      ∑ j, (∏ i ∈ Finset.univ.erase j, (u i (x i) - u i (d i))) * u j (y j) ≤
        ∑ j, (∏ i ∈ Finset.univ.erase j, (u i (x i) - u i (d i))) * u j (x j) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hd i).trans (hx i).le
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i => sub_pos.2 (hu i (hd i) (hx0 i) (hx i))
  set P := ∏ i, (u i (x i) - u i (d i)) with hPdef
  have hP : 0 < P := Finset.prod_pos fun i _ => hG i
  have hlam : ∀ j, ∏ i ∈ Finset.univ.erase j, (u i (x i) - u i (d i)) =
      P / (u j (x j) - u j (d j)) := fun j => by
    rw [eq_div_iff (hG j).ne', mul_comm]
    exact Finset.mul_prod_erase _ (fun i => u i (x i) - u i (d i)) (Finset.mem_univ j)
  simp only [hlam]
  constructor
  · intro hmax y hy hsum
    obtain ⟨μ, hμ, heq⟩ := (claim_12_2_first_order hcu hu hd hx).1 hmax
    cases isEmpty_or_nonempty ι with
    | inl h => simp
    | inr h =>
      obtain ⟨i0⟩ := h
      set c := μ i0 / (u i0 (x i0) - u i0 (d i0)) with hc
      have hc0 : 0 < c := div_pos ((hμ i0).pos (hu i0) (hx0 i0)) (hG i0)
      have hterm : ∀ j, P / (u j (x j) - u j (d j)) * u j (y j) ≤
          P / (u j (x j) - u j (d j)) * u j (x j) + P * c * (y j - x j) := by
        intro j
        have h1 := hμ j (y j) ((hd j).trans (hy j))
        rw [(div_eq_iff (hG j).ne').1 (heq j i0)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hP (hG j)).le
        refine h2.trans (le_of_eq ?_)
        have := (hG j).ne'
        rw [mul_add]
        congr 1
        rw [← hc]
        field_simp
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have : P * c * (∑ i, y i - ∑ i, x i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hP hc0).le (by linarith)
      linarith
  · intro h y hy hsum
    have h1 := h y hy hsum
    have h0 : ∀ i, 0 ≤ u i (y i) - u i (d i) := fun i =>
      sub_nonneg.2 ((hu i).monotoneOn (hd i) ((hd i).trans (hy i)) (hy i))
    have h2 : ∑ i, ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1) ≤ 0 := by
      have h3 : P * ∑ i, ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1) =
          ∑ j, P / (u j (x j) - u j (d j)) * u j (y j) -
            ∑ j, P / (u j (x j) - u j (d j)) * u j (x j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hG i).ne'
        field_simp
        ring
      by_contra hcon
      have := mul_pos hP (not_le.1 hcon)
      rw [h3] at this
      linarith
    have h4 : ∏ i, ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i))) ≤ 1 := by
      calc _ ≤ ∏ i, Real.exp ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1) :=
            Finset.prod_le_prod₀ (fun i _ => div_nonneg (h0 i) (hG i).le) fun i _ => by
              have := Real.add_one_le_exp
                ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1)
              linarith
        _ ≤ 1 := by rw [← Real.exp_sum, Real.exp_le_one_iff]; exact h2
    rw [Finset.prod_div_distrib, div_le_one hP] at h4
    exact h4

end CE.Games
