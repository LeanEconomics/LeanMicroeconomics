/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.Valuations
import Mathlib.Algebra.BigOperators.Field

/-!
# Classes of valuations

Krishna, *Auction Theory*, Sections 9.3 and 9.4, pp. 134-136, and Problem 9.2, p. 144.

* `separable_averageCrossing`: `v_i(x) = u_i(x_i) + w(x)` with `u_i' > 0` satisfies the average
  crossing condition; private values are the case `w = 0`. Pure common values violate the single
  crossing condition (footnote 1), but are the limit of separable values (`common_limit`).
* `Valuations.linear`: linear valuations, and a criterion for the average crossing condition.
* `Valuations.compose` and `problem_9_2`: ordinality.
* `figure_9_3_single`, `figure_9_3_average`: the regions of Figure 9.3.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-! ### Separable, private and common values -/

/-- With separable values, the influence of `x_j` on `v_j` exceeds its influence on any other value
by `u_j'(x_j)`. -/
theorem separable_dv (V : Valuations ι) {u u' : ι → ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i) + w x)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), HasDerivWithinAt (u i) (u' i t) (Set.Icc 0 (V.ω i)) t)
    {i j : ι} (hij : i ≠ j) {x : ι → ℝ} (hx : x ∈ V.box) :
    V.dv j j x = V.dv i j x + u' j (x j) := by
  classical
  refine V.dv_unique hx ?_
  have h1 := (V.equation_9_2 i j hx).add (hu j (x j) ⟨hx.1 j, hx.2 j⟩)
  have h2 := h1.sub_const (u i (x i))
  refine h2.congr (fun t ht => ?_) ?_
  · have hm := Valuations.update_mem_Icc hx ht
    simp only [Pi.add_apply]
    rw [hv j _ hm, hv i _ hm]
    simp [hij]
    ring
  · simp only [Pi.add_apply]
    rw [Function.update_eq_self, hv j x hx, hv i x hx]
    ring

/-- **Separable values** (Krishna, p. 136): if `v_i(x) = u_i(x_i) + w(x)` with `u_i' > 0`, the
average crossing condition holds (at every `x`, whether or not the values are maximal). -/
theorem separable_averageCrossing (V : Valuations ι) {u u' : ι → ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i) + w x)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), HasDerivWithinAt (u i) (u' i t) (Set.Icc 0 (V.ω i)) t)
    (hpos : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 < u' i t) : V.AverageCrossing := by
  classical
  intro A x hx _ i hi j hj hij
  have h0 := hpos j (x j) ⟨hx.1 j, hx.2 j⟩
  rw [lt_average_iff ⟨i, hi⟩]
  have h1 : ∀ k ∈ A, V.dv k j x = V.dv i j x + if k = j then u' j (x j) else 0 := by
    intro k _
    have h2 := separable_dv V hv hu hij hx
    by_cases hk : k = j
    · simp only [hk, ↓reduceIte, h2]
    · have h3 := separable_dv V hv hu hk hx
      simp only [hk, ↓reduceIte, add_zero]
      linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq' A j]
  simp only [hj, ↓reduceIte]
  linarith [mul_comm (V.dv i j x) (A.card : ℝ)]

/-- **Private values** (Krishna, p. 135): `v_i(x) = u_i(x_i)` satisfies the average crossing
condition. The derivative of `u_i` is positive because `∂v_i/∂x_i > 0`. -/
theorem private_averageCrossing (V : Valuations ι) {u : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) : V.AverageCrossing := by
  classical
  -- the profile in which only `x_i = t` is nonzero
  have hmem : ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), Function.update (0 : ι → ℝ) i t ∈ V.box :=
    fun i t ht => Valuations.update_mem_Icc V.zero_mem ht
  refine separable_averageCrossing V (u := u)
    (u' := fun i t => V.dv i i (Function.update 0 i t)) (w := fun _ => 0)
    (fun i x hx => by rw [hv i x hx, add_zero]) (fun i t ht => ?_)
    fun i t ht => V.dv_own_pos i _ (hmem i t ht)
  have h := V.equation_9_2 i i (hmem i t ht)
  simp only [Function.update_self, Function.update_idem] at h
  refine h.congr (fun s hs => ?_) ?_
  · rw [hv i _ (hmem i s hs), Function.update_self]
  · rw [hv i _ (hmem i t ht), Function.update_self]

/-- **Pure common values are ruled out** (Krishna, footnote 1, p. 135): if all bidders have the same
value function and there are at least two of them, the single crossing condition fails. -/
theorem common_not_singleCrossing (V : Valuations ι) {w : (ι → ℝ) → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = w x) (h2 : 1 < Fintype.card ι) : ¬ V.SingleCrossing := by
  classical
  intro h
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 h2
  have hmax : ∀ l, IsMaximal V.v 0 l := fun l k => by rw [V.v_zero, V.v_zero]
  refine (h i j hij 0 V.zero_mem (hmax i) (hmax j)).ne ?_
  refine V.dv_unique V.zero_mem ((V.equation_9_2 j j V.zero_mem).congr (fun t ht => ?_) ?_)
  · have hm := Valuations.update_mem_Icc V.zero_mem ht
    rw [hv i _ hm, hv j _ hm]
  · rw [Function.update_eq_self, V.v_zero, V.v_zero]

/-! ### Linear valuations -/

/-- Linear valuations `v_i(x) = ∑_j a_ij x_j` with `a_ij ≥ 0` and `a_ii > 0`. -/
def Valuations.linear (a : ι → ι → ℝ) (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) (h0 : ∀ i j, 0 ≤ a i j)
    (h1 : ∀ i, 0 < a i i) : Valuations ι where
  ω := ω
  ω_pos := hω
  v i x := ∑ j, a i j * x j
  dv i j _ := a i j
  hasFDeriv i x _ := by
    have h : HasFDerivAt (fun x : ι → ℝ => ∑ j, a i j * x j)
        (∑ j, a i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul (a i j)
    exact h.hasFDerivWithinAt
  dv_cont _ _ := continuousOn_const
  v_zero i := by simp
  dv_nonneg i j _ _ := h0 i j
  dv_own_pos i _ _ := h1 i

/-- Linear valuations satisfy the average crossing condition if for every set `A` of bidders each
off-diagonal coefficient of the submatrix is below its column average. -/
theorem linear_averageCrossing {a : ι → ι → ℝ} {ω : ι → ℝ} {hω : ∀ i, 0 < ω i}
    {h0 : ∀ i j, 0 ≤ a i j} {h1 : ∀ i, 0 < a i i}
    (h : ∀ A : Finset ι, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → a i j * (A.card : ℝ) < ∑ k ∈ A, a k j) :
    (Valuations.linear a ω hω h0 h1).AverageCrossing := by
  intro A x _ _ i hi j hj hij
  exact (lt_average_iff ⟨i, hi⟩).2 (h A i hi j hj hij)

/-- **Pure common values as a limiting case** (Krishna, p. 135): with `w(x) = ∑_j a_j x_j` and any
`ε > 0`, the valuations `ε x_i + w(x)` satisfy the average crossing condition; as `ε → 0` they
tend to the common value `w`. -/
theorem common_limit [DecidableEq ι] (a ω : ι → ℝ) (hω : ∀ i, 0 < ω i) (ha : ∀ i, 0 ≤ a i) :
    (∀ ε : ℝ, ∀ hε : 0 < ε, (Valuations.linear (fun i j => (if i = j then ε else 0) + a j) ω hω
      (fun i j => add_nonneg (by split_ifs <;> linarith) (ha j))
      (fun i => by simpa using add_pos_of_pos_of_nonneg hε (ha i))).AverageCrossing) ∧
    ∀ (i : ι) (x : ι → ℝ), Filter.Tendsto
      (fun ε : ℝ => ∑ j, ((if i = j then ε else 0) + a j) * x j) (nhds 0)
      (nhds (∑ j, a j * x j)) := by
  constructor
  · intro ε hε
    refine linear_averageCrossing fun A i hi j hj hij => ?_
    simp only [hij, ↓reduceIte, zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_const, nsmul_eq_mul, hj]
    linarith [mul_comm (a j) (A.card : ℝ)]
  · intro i x
    have hc : Continuous fun ε : ℝ => ∑ j, ((if i = j then ε else 0) + a j) * x j := by
      refine continuous_finsetSum _ fun j _ => ?_
      by_cases h : i = j
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h, ↓reduceIte]; fun_prop
    have := hc.tendsto 0
    simpa using this

/-! ### Ordinality -/

/-- The valuations `w_i = Φ ∘ v_i` for a continuously differentiable `Φ` on `[0, ∞)` with
`Φ(0) = 0` and `Φ' > 0`. -/
noncomputable def Valuations.compose (V : Valuations ι) (Φ Φ' : ℝ → ℝ) (h0 : Φ 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Set.Ici 0) t) (hc : ContinuousOn Φ' (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < Φ' t) : Valuations ι where
  ω := V.ω
  ω_pos := V.ω_pos
  v i x := Φ (V.v i x)
  dv i j x := Φ' (V.v i x) * V.dv i j x
  hasFDeriv i x hx := by
    have h := (hd _ (V.v_nonneg i hx)).comp_hasFDerivWithinAt x (V.hasFDeriv i x hx)
      fun y hy => V.v_nonneg i hy
    rw [Finset.smul_sum] at h
    refine HasFDerivWithinAt.congr_fderiv h (Finset.sum_congr rfl fun j _ => ?_)
    exact (mul_smul _ _ _).symm
  dv_cont i j := (hc.comp (V.v_cont i) fun _ hx => V.v_nonneg i hx).mul (V.dv_cont i j)
  v_zero i := by rw [V.v_zero, h0]
  dv_nonneg i j x hx := mul_nonneg (hpos _ (V.v_nonneg i hx)).le (V.dv_nonneg i j x hx)
  dv_own_pos i x hx := mul_pos (hpos _ (V.v_nonneg i hx)) (V.dv_own_pos i x hx)

/-- **Problem 9.2** (Krishna, p. 144), for any `Φ` with a positive derivative, continuous or not:
if `v` satisfies the average crossing condition, so do the functions `w_i = Φ ∘ v_i`, whose
partial derivatives are `Φ'(v_i) ∂v_i/∂x_j`. -/
theorem problem_9_2_on (V : Valuations ι) (hV : V.AverageCrossing) {Φ Φ' : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Set.Ici 0) t) (hpos : ∀ t, 0 ≤ t → 0 < Φ' t) :
    AverageCrossingOn V.box (fun i x => Φ (V.v i x)) fun i j x => Φ' (V.v i x) * V.dv i j x := by
  have hmono : StrictMonoOn Φ (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt) (f' := Φ') (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact (hd t (le_of_lt ht)).mono Set.Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      exact hpos t (le_of_lt ht)
  intro A x hx hA i hi j hj hij
  have hmax : ∀ l ∈ A, IsMaximal V.v x l := fun l hl k =>
    (hmono.le_iff_le (V.v_nonneg k hx) (V.v_nonneg l hx)).1 (hA l hl k)
  have heq : ∀ k ∈ A, V.v k x = V.v i x := fun k hk =>
    le_antisymm (hmax i hi k) (hmax k hk i)
  have h := (lt_average_iff ⟨i, hi⟩).1 (hV A x hx hmax i hi j hj hij)
  refine (lt_average_iff ⟨i, hi⟩).2 ?_
  have hsum : ∑ k ∈ A, Φ' (V.v k x) * V.dv k j x = Φ' (V.v i x) * ∑ k ∈ A, V.dv k j x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [heq k hk]
  rw [hsum, mul_assoc]
  exact mul_lt_mul_of_pos_left h (hpos _ (V.v_nonneg i hx))

/-- **Problem 9.2** (Krishna, p. 144): the average crossing condition is ordinal. If `Φ(0) = 0` and
`Φ` is continuously differentiable with `Φ' > 0`, then `w_i = Φ ∘ v_i` are again valuations in the
sense of the chapter, and satisfy the average crossing condition if `v` does. -/
theorem problem_9_2 (V : Valuations ι) (hV : V.AverageCrossing) (Φ Φ' : ℝ → ℝ) (h0 : Φ 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Set.Ici 0) t) (hc : ContinuousOn Φ' (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < Φ' t) : (V.compose Φ Φ' h0 hd hc hpos).AverageCrossing :=
  problem_9_2_on V hV hd hpos

/-- Two bidders with private values `v_i = x_i` and signals in `[0, 1]`. -/
def twoPrivate : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 1 else 0) (fun _ => 1) (fun _ => one_pos)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp)

/-- The two private values satisfy the average crossing condition. -/
theorem twoPrivate_averageCrossing : twoPrivate.AverageCrossing :=
  private_averageCrossing twoPrivate (u := fun _ t => t) fun i x _ => by
    simp [twoPrivate, Valuations.linear]

/-- **Problem 9.2 is false as printed** (Krishna, p. 144): "increasing and differentiable" is not
enough. `Φ(t) = t ^ 3` is strictly increasing, differentiable and `Φ(0) = 0`; the private values
`v_i = x_i` satisfy the average crossing condition; but for `w_i = Φ ∘ v_i` it fails for every
choice of partial derivatives, because they all vanish at `x = 0`. -/
theorem problem_9_2_printed_false :
    ∃ (V : Valuations (Fin 2)) (Φ : ℝ → ℝ), V.AverageCrossing ∧ StrictMono Φ ∧
      Differentiable ℝ Φ ∧ Φ 0 = 0 ∧ ∀ dw : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ,
        (∀ i j, ∀ x ∈ V.box, HasDerivWithinAt (fun t => Φ (V.v i (Function.update x j t)))
          (dw i j x) (Set.Icc 0 (V.ω j)) (x j)) →
        ¬ AverageCrossingOn V.box (fun i x => Φ (V.v i x)) dw := by
  refine ⟨twoPrivate, fun t => t ^ 3, twoPrivate_averageCrossing,
    Odd.strictMono_pow (by decide), differentiable_pow 3, by norm_num, fun dw hdw h => ?_⟩
  have hz : ∀ i j, dw i j 0 = 0 := by
    intro i j
    have h1 := hdw i j 0 twoPrivate.zero_mem
    have h2 := (twoPrivate.equation_9_2 i j twoPrivate.zero_mem).pow 3
    refine (uniqueDiffOn_Icc (twoPrivate.ω_pos j) _
      ⟨le_rfl, (twoPrivate.ω_pos j).le⟩).eq_deriv _ h1 (h2.congr_deriv ?_)
    simp [twoPrivate.v_zero]
  have h1 := h Finset.univ 0 twoPrivate.zero_mem
    (fun l _ k => by simp [twoPrivate.v_zero]) 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    (by decide)
  simp [average, hz] at h1

/-! ### Figure 9.3 -/

/-- **Figure 9.3, left panel** (Krishna, pp. 135-136): rescaling the influences `g_i = v'_ij ≥ 0` of
bidder `j`'s signal to add up to one does not affect the single crossing inequalities, so they say
that the rescaled vector lies in `S_j = {t ∈ Δ : t_i < t_j for i ≠ j}`. -/
theorem figure_9_3_single {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) {j : Fin 3} (hj : 0 < g j) :
    ((∀ i, 0 ≤ g i / ∑ k, g k) ∧ ∑ i, g i / ∑ k, g k = 1) ∧
      ((∀ i, i ≠ j → g i < g j) ↔ ∀ i, i ≠ j → g i / ∑ k, g k < g j / ∑ k, g k) := by
  have hs : 0 < ∑ k, g k := Finset.sum_pos' (fun k _ => hg k) ⟨j, Finset.mem_univ j, hj⟩
  refine ⟨⟨fun i => div_nonneg (hg i) hs.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self hs.ne']
  · exact forall₂_congr fun i _ => (div_lt_div_iff_of_pos_right hs).symm

/-- **Figure 9.3, right panel** (Krishna, pp. 135-136): the average of the rescaled influences is
`1/3`, so the average crossing inequalities for all three bidders say that the rescaled vector lies
in `A_j = {t ∈ Δ : t_i < 1/3 for i ≠ j}`. This region is contained in `S_j`, and so implies the
inequalities for pairs of bidders. -/
theorem figure_9_3_average {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) {j : Fin 3} (hj : 0 < g j) :
    ((∀ i, i ≠ j → g i < average Finset.univ g) ↔ ∀ i, i ≠ j → g i / ∑ k, g k < 1 / 3) ∧
      ∀ t : Fin 3 → ℝ, ∑ i, t i = 1 → (∀ i, i ≠ j → t i < 1 / 3) → ∀ i, i ≠ j → t i < t j := by
  have hs : 0 < ∑ k, g k := Finset.sum_pos' (fun k _ => hg k) ⟨j, Finset.mem_univ j, hj⟩
  constructor
  · refine forall₂_congr fun i _ => ?_
    rw [div_lt_iff₀ hs]
    simp [average]
  · rintro t ht h i hi
    have h1 : average Finset.univ t = 1 / 3 := by simp [average, ht]
    have h2 := average_lt_of_others_lt (f := t) (Finset.mem_univ j) ⟨i, Finset.mem_univ i, hi⟩
      fun k _ hk => h1 ▸ h k hk
    rw [h1] at h2
    exact (h i hi).trans h2

end Krishna.EnglishEfficiency
