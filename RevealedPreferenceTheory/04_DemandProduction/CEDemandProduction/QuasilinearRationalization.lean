/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem

/-!
# Quasilinear utility

Chambers and Echenique, *Revealed Preference Theory*, §4.2.3 (pp. 65-66): data rationalized by a
quasilinear utility `u x + y`, where `y` is the consumption of a numeraire with price one.

* `theorem_4_6`: Theorem 4.6, equivalence with the inequalities `U k ≤ U l + p l · (x k - x l)` and
  with cyclic monotonicity.
* `theorem_4_6_potential`: the utility of the printed proof, as an infimum over sequences.
* `claim_4_2_quasilinear_budget`: maximization of `u x + y` on a budget set.
* `remark_4_7`: the version with positive consumption of the numeraire.

Corrections. In the proof of Theorem 4.6 the sequences must end, not start, at the fixed observation
(`theorem_4_6_potential_printed_false`). In Remark 4.7 consumption of the numeraire has to be
strictly positive at the observed choices for (IV) to imply (II)
(`remark_4_7_needs_positive`). Theorem 4.6 needs at least one good besides the numeraire, since
without goods no utility is locally nonsatiated.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The utility `u` quasilinearly rationalizes the data: every `x k` maximizes `u x - p k · x` on
`X` (Chambers-Echenique, p. 65). -/
def QuasilinearRationalizes (u : (ι → ℝ) → ℝ) (D : Dataset κ X) : Prop :=
  ∀ k, ∀ y ∈ X, u y - D.p k ⬝ᵥ y ≤ u (D.x k) - D.p k ⬝ᵥ D.x k

/-- The dataset is **quasilinear rationalizable** (p. 65): by a locally nonsatiated utility. -/
def QuasilinearRationalizable (D : Dataset κ X) : Prop :=
  ∃ u : (ι → ℝ) → ℝ, LocallyNonsatiated (fun x y : X => u y ≤ u x) ∧ QuasilinearRationalizes u D

/-- The correspondence `ρ(y) = ⋃_{k : y = x k} {p k}`, p. 65. -/
def observedPrices (x p : κ → ι → ℝ) (y : ι → ℝ) : Set (ι → ℝ) := {z | ∃ k, y = x k ∧ z = p k}

omit [Fintype ι] in
theorem observedPrices_eq (x p : κ → ι → ℝ) :
    observedPrices x p = multiplierCorr x p fun _ => 1 := by
  funext y
  simp only [observedPrices, multiplierCorr, one_smul]

/-- (II) iff (III) in Theorem 4.6. -/
theorem observedPrices_cyclicallyMonotone_iff [Finite κ] [Nonempty κ] (D : Dataset κ X) :
    CyclicallyMonotone X (observedPrices D.x D.p) ↔
      ∃ U : κ → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l) := by
  rw [observedPrices_eq, claim_3_1_cyclicallyMonotone_iff D fun _ => one_pos]
  simp only [one_mul]

/-- The utility `min_k (U k + p k · (x - x k))` built from the numbers in (II) of Theorem 4.6. -/
theorem exists_quasilinear_utility [Finite κ] [Nonempty κ] {D : Dataset κ X} {U : κ → ℝ}
    (h : ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictMono u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ k, u (D.x k) = U k) ∧ ∀ k y, u y ≤ U k + D.p k ⬝ᵥ (y - D.x k) := by
  have := Fintype.ofFinite κ
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := afriatUtility_spec D (U := U) (lam := fun _ => 1)
    (fun _ => one_pos) (by simpa only [one_mul] using h)
  refine ⟨_, h1, h3, h2, h4, fun k y => ?_⟩
  have := h6 k y (Set.mem_univ y)
  rwa [one_smul, h4] at this

/-- **Theorem 4.6** (Chambers-Echenique, p. 65). Let `X` be a convex consumption space and `D` a
finite dataset with at least one observation. The following are equivalent: (I) `D` is quasilinear
rationalizable; (II) there are numbers `U k` with `U k ≤ U l + p l · (x k - x l)` for all `k`, `l`;
(III) the correspondence `ρ(x) = ⋃_{k : x = x k} {p k}` is cyclically monotone; (IV) `D` is
quasilinear rationalizable by a continuous, strictly increasing, concave utility. -/
theorem theorem_4_6 [Finite κ] [Nonempty κ] [Nonempty ι] (hX : IsConsumptionSpace X)
    (hconv : Convex ℝ X) (D : Dataset κ X) :
    [QuasilinearRationalizable D,
      ∃ U : κ → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l),
      CyclicallyMonotone X (observedPrices D.x D.p),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ StrictMonoOn u X ∧ ConcaveOn ℝ X u ∧
        QuasilinearRationalizes u D].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨u, -, h⟩
    refine ⟨fun k => u (D.x k), fun k l => ?_⟩
    have := h l _ (D.mem k)
    rw [dotProduct_sub]
    linarith
  tfae_have 2 ↔ 3 := (observedPrices_cyclicallyMonotone_iff D).symm
  tfae_have 2 → 4 := by
    rintro ⟨U, h⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_quasilinear_utility h
    refine ⟨u, h1.continuousOn, h2.strictMonoOn X, h3.subset (Set.subset_univ X) hconv,
      fun k y _ => ?_⟩
    have := h5 k y
    rw [dotProduct_sub] at this
    rw [h4]
    linarith
  tfae_have 4 → 1 := by
    rintro ⟨u, -, hm, -, h⟩
    have hu := represents_self fun x : X => u x
    have hs : StrictlyMonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => hm x.2 y.2 hxy
    exact ⟨u, locallyNonsatiated_of_monotonicPref hX hs.monotonicPref, h⟩
  tfae_finish

/-- An instance of Theorem 4.6: one good, `1` unit bought at price `2` and `2` units at price `1`.
With the prices exchanged the data are not quasilinear rationalizable. -/
theorem theorem_4_6_instance :
    (∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x}, D.x 0 ≠ D.x 1 ∧
      QuasilinearRationalizable D) ∧
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x}, ¬ QuasilinearRationalizable D := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![2], ![1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  let D' : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![1], ![2]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  constructor
  · have h2 : ∃ U : Fin 2 → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l) := by
      refine ⟨![0, 1], ?_⟩
      simp only [Fin.forall_fin_two, D, dotProduct, Finset.univ_unique, Finset.sum_singleton,
        Pi.sub_apply]
      norm_num
    refine ⟨D, fun h => ?_, ((theorem_4_6 (isConsumptionSpace_nonneg _) (convex_Ici 0) D).out
      1 2).2 h2⟩
    have := congrFun h 0
    simp [D] at this
  · refine ⟨D', fun h => ?_⟩
    obtain ⟨U, hU⟩ := ((theorem_4_6 (isConsumptionSpace_nonneg _) (convex_Ici 0) D').out 1 2).1 h
    have h1 := hU 0 1
    have h2 := hU 1 0
    simp only [D', dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at h1 h2
    norm_num at h1 h2
    linarith

/-! ### The utility in the printed proof -/

/-- The sums in the proof of Theorem 4.6 (p. 66) at the point `y`, for the sequence `k 0, …, k M`:
`p (k 0) · (y - x (k 0)) + ∑ p (k (i + 1)) · (x (k i) - x (k (i + 1)))`. -/
def quasilinearSum (D : Dataset κ X) (M : ℕ) (k : ℕ → κ) (y : ι → ℝ) : ℝ :=
  D.p (k 0) ⬝ᵥ (y - D.x (k 0)) +
    ∑ i ∈ Finset.range M, D.p (k (i + 1)) ⬝ᵥ (D.x (k i) - D.x (k (i + 1)))

/-- **The utility of the proof of Theorem 4.6** (Chambers-Echenique, p. 66, corrected): if `ρ` is
cyclically monotone, then for a fixed observation `o` the infimum `u y` of the sums over all
sequences that end at `o` is finite, and the function `u` is concave on a convex `X`, strictly
increasing, and quasilinearly rationalizes the data. -/
theorem theorem_4_6_potential [Finite κ] (hconv : Convex ℝ X) (D : Dataset κ X)
    (h : CyclicallyMonotone X (observedPrices D.x D.p)) (o : κ) :
    ∃ u : (ι → ℝ) → ℝ,
      (∀ y, IsGLB {r | ∃ (M : ℕ) (k : ℕ → κ), k M = o ∧ r = quasilinearSum D M k y} (u y)) ∧
      ConcaveOn ℝ X u ∧ StrictMono u ∧ QuasilinearRationalizes u D := by
  have : Nonempty κ := ⟨o⟩
  obtain ⟨U, hU⟩ := (observedPrices_cyclicallyMonotone_iff D).1 h
  obtain ⟨w, -, -, -, hw, hw'⟩ := exists_quasilinear_utility hU
  let P : (ι → ℝ) → Set ℝ := fun y =>
    {r | ∃ (M : ℕ) (k : ℕ → κ), k M = o ∧ r = quasilinearSum D M k y}
  have hne : ∀ y, (P y).Nonempty := fun y => ⟨_, 0, fun _ => o, rfl, rfl⟩
  have hb : ∀ y, BddBelow (P y) := by
    refine fun y => ⟨w y - U o, ?_⟩
    rintro r ⟨M, k, hM, rfl⟩
    have h1 := hw' (k 0) y
    have h2 : U (k 0) - U (k M) ≤
        ∑ i ∈ Finset.range M, D.p (k (i + 1)) ⬝ᵥ (D.x (k i) - D.x (k (i + 1))) := by
      rw [← Finset.sum_range_sub' fun i => U (k i)]
      exact Finset.sum_le_sum fun i _ => by linarith [hU (k i) (k (i + 1))]
    rw [hM] at h2
    rw [quasilinearSum]
    linarith
  have hglb : ∀ y, IsGLB (P y) (sInf (P y)) := fun y => isGLB_csInf (hne y) (hb y)
  refine ⟨fun y => sInf (P y), hglb, ⟨hconv, fun x _ y _ a b ha hb' hab => ?_⟩, fun x y hxy => ?_,
    fun l y _ => ?_⟩
  · refine le_csInf (hne _) ?_
    rintro r ⟨M, k, hM, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left ((hglb x).1 ⟨M, k, hM, rfl⟩) ha
    have h2 := mul_le_mul_of_nonneg_left ((hglb y).1 ⟨M, k, hM, rfl⟩) hb'
    simp only [quasilinearSum, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at h1 h2 ⊢
    obtain rfl : b = 1 - a := by linarith
    linarith
  · obtain ⟨m, hm⟩ := Finite.exists_min fun k => D.p k ⬝ᵥ (y - x)
    have hpos : 0 < D.p m ⬝ᵥ (y - x) := by
      rw [dotProduct_sub]
      exact sub_pos.2 (D.p_strictMono m hxy)
    have : sInf (P x) + D.p m ⬝ᵥ (y - x) ≤ sInf (P y) := by
      refine le_csInf (hne y) ?_
      rintro r ⟨M, k, hM, rfl⟩
      have h1 := (hglb x).1 ⟨M, k, hM, rfl⟩
      have h2 := hm (k 0)
      simp only [quasilinearSum, dotProduct_sub] at h1 h2 ⊢
      linarith
    simp only
    linarith
  · have : sInf (P y) - D.p l ⬝ᵥ (y - D.x l) ≤ sInf (P (D.x l)) := by
      refine le_csInf (hne _) ?_
      rintro r ⟨M, k, hM, rfl⟩
      have h1 := (hglb y).1 ⟨M + 1, fun i => Nat.casesOn i l k, hM, rfl⟩
      simp only [quasilinearSum, Finset.sum_range_succ'] at h1 ⊢
      change sInf (P y) ≤ D.p l ⬝ᵥ (y - D.x l) +
        (_ + D.p (k 0) ⬝ᵥ (D.x l - D.x (k 0))) at h1
      linarith
    rw [dotProduct_sub] at this
    simp only
    linarith

/-- **The printed base point is wrong** (Chambers-Echenique, p. 66). If instead the first member of
the sequences is the fixed observation, the infimum need not rationalize the data: one good, `1`
unit bought at price `2` and `2` units at price `1`, base point the first observation. The infimum
is then affine with slope `2`. -/
theorem theorem_4_6_potential_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x},
      CyclicallyMonotone {x : Fin 1 → ℝ | 0 ≤ x} (observedPrices D.x D.p) ∧
      ¬ ∃ u : (Fin 1 → ℝ) → ℝ, (∀ y ∈ {x : Fin 1 → ℝ | 0 ≤ x},
        IsGLB {r | ∃ (M : ℕ) (k : ℕ → Fin 2), k 0 = 0 ∧ r = quasilinearSum D M k y} (u y)) ∧
        QuasilinearRationalizes u D := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![2], ![1]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, (observedPrices_cyclicallyMonotone_iff D).2 ⟨![0, 1], ?_⟩, ?_⟩
  · simp only [Fin.forall_fin_two, D, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Pi.sub_apply]
    norm_num
  · rintro ⟨u, hu, hr⟩
    have h2 : (![2] : Fin 1 → ℝ) ∈ {x : Fin 1 → ℝ | 0 ≤ x} := by simp [Pi.le_def]
    have h3 : (![3] : Fin 1 → ℝ) ∈ {x : Fin 1 → ℝ | 0 ≤ x} := by simp [Pi.le_def]
    have h4 : u ![2] + 2 ≤ u ![3] := by
      refine (hu _ h3).2 ?_
      rintro r ⟨M, k, hk, rfl⟩
      have := (hu _ h2).1 ⟨M, k, hk, rfl⟩
      simp only [quasilinearSum, hk] at this ⊢
      have e : D.p 0 ⬝ᵥ (![3] - D.x 0) = D.p 0 ⬝ᵥ (![2] - D.x 0) + 2 := by
        simp only [D, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
        norm_num
      rw [e]
      linarith
    have h5 := hr 1 _ h3
    simp only [D, dotProduct, Finset.univ_unique, Finset.sum_singleton] at h5
    norm_num at h5
    linarith

/-! ### The budget problem and first-order conditions -/

/-- **Quasilinear maximization** (Chambers-Echenique, p. 65): when the consumption `y` of the
numeraire may be negative, `(x, y)` maximizes `u x + y` subject to `p · x + y ≤ I` iff `x` maximizes
`u x - p · x` and the budget is spent. Local nonsatiation of `u`, which the book mentions, is not
needed, because the numeraire is always desired. -/
theorem claim_4_2_quasilinear_budget (X : Set (ι → ℝ)) (u : (ι → ℝ) → ℝ) (p x : ι → ℝ)
    (y I : ℝ) :
    (p ⬝ᵥ x + y ≤ I ∧ ∀ x' ∈ X, ∀ y', p ⬝ᵥ x' + y' ≤ I → u x' + y' ≤ u x + y) ∧ x ∈ X ↔
      (y = I - p ⬝ᵥ x ∧ ∀ x' ∈ X, u x' - p ⬝ᵥ x' ≤ u x - p ⬝ᵥ x) ∧ x ∈ X := by
  refine and_congr_left fun hx => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨by linarith, ?_⟩⟩
  · have hy : y = I - p ⬝ᵥ x :=
      le_antisymm (by linarith) (by linarith [h2 x hx (I - p ⬝ᵥ x) (by linarith)])
    exact ⟨hy, fun x' hx' => by linarith [h2 x' hx' (I - p ⬝ᵥ x') (by linarith)]⟩
  · intro x' hx' y' h
    linarith [h2 x' hx']

/-- **The first-order condition `∇u(x) = p`** (Chambers-Echenique, p. 66): a differentiable
quasilinear rationalization has the observed price as its gradient at an interior bundle; the
Lagrange multiplier of Afriat's theorem is one. -/
theorem claim_4_2_quasilinear_gradient [DecidableEq ι] {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (h : QuasilinearRationalizes u D) {k : κ} (hx : D.x k ∈ interior X)
    (hd : DifferentiableAt ℝ u (D.x k)) :
    (fun i => fderiv ℝ u (D.x k) (Pi.single i 1)) = D.p k := by
  refine (supergradient_eq_gradient hx hd fun y hy => ?_).symm
  have := h k y hy
  rw [dotProduct_sub]
  linarith

/-! ### Remark 4.7 -/

/-- (IV) implies (II) in Remark 4.7: if `u` is concave and `(x k, y k)` with `y k > 0` maximizes
`u x + y` under the budget constraint and `y ≥ 0`, then `u` rationalizes the data without the
constraint `y ≥ 0`. -/
theorem quasilinearRationalizes_of_constrained {D : Dataset κ X} {u : (ι → ℝ) → ℝ}
    (hu : ConcaveOn ℝ X u) {I : κ → ℝ} (hy : ∀ k, 0 < I k - D.p k ⬝ᵥ D.x k)
    (h : ∀ k, ∀ x' ∈ X, ∀ y' : ℝ, 0 ≤ y' → D.p k ⬝ᵥ x' + y' ≤ I k →
      u x' + y' ≤ u (D.x k) + (I k - D.p k ⬝ᵥ D.x k)) :
    QuasilinearRationalizes u D := by
  intro k z hz
  set m := I k - D.p k ⬝ᵥ D.x k with hm
  have hm0 : 0 < m := hy k
  set d := D.p k ⬝ᵥ z - D.p k ⬝ᵥ D.x k with hd
  have hq : 0 < m + |d| := by positivity
  obtain ⟨e, he0, he1, hed⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e * d ≤ m := by
    refine ⟨m / (m + |d|), div_pos hm0 hq, ?_, ?_⟩
    · rw [div_le_one hq]
      linarith [abs_nonneg d]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hq]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self d]) hm0.le
  have h1 := hu.2 (D.mem k) hz (sub_nonneg.2 he1) he0.le (sub_add_cancel 1 e)
  have h2 := h k _ (hu.1 (D.mem k) hz (sub_nonneg.2 he1) he0.le (sub_add_cancel 1 e))
    (m - e * d) (by linarith) (by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hd]
      linarith)
  simp only [smul_eq_mul] at h1
  have h3 : e * (u z - u (D.x k) - d) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right h3 he0
  linarith

/-- **Remark 4.7** (Chambers-Echenique, p. 66). When incomes and the consumption of the numeraire
have to be positive, (II) and (III) of Theorem 4.6 are still equivalent to rationalization by a
continuous, strictly increasing, concave `u`: there is an income `I > 0`, the same for all
observations, such that `(x k, y k)` with `y k = I - p k · x k > 0` maximizes `u x + y` subject to
`p k · x + y ≤ I` and `y ≥ 0`. It is also equivalent that this holds for some incomes that may
differ between observations. -/
theorem remark_4_7 [Finite κ] [Nonempty κ] (hconv : Convex ℝ X) (D : Dataset κ X) :
    [∃ U : κ → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l),
      CyclicallyMonotone X (observedPrices D.x D.p),
      ∃ (u : (ι → ℝ) → ℝ) (I : ℝ), ContinuousOn u X ∧ StrictMonoOn u X ∧ ConcaveOn ℝ X u ∧
        0 < I ∧ ∀ k, 0 < I - D.p k ⬝ᵥ D.x k ∧ ∀ x' ∈ X, ∀ y' : ℝ, 0 ≤ y' →
          D.p k ⬝ᵥ x' + y' ≤ I → u x' + y' ≤ u (D.x k) + (I - D.p k ⬝ᵥ D.x k),
      ∃ (u : (ι → ℝ) → ℝ) (I : κ → ℝ), ContinuousOn u X ∧ StrictMonoOn u X ∧
        ConcaveOn ℝ X u ∧ ∀ k, 0 < I k ∧ 0 < I k - D.p k ⬝ᵥ D.x k ∧ ∀ x' ∈ X, ∀ y' : ℝ,
          0 ≤ y' → D.p k ⬝ᵥ x' + y' ≤ I k →
            u x' + y' ≤ u (D.x k) + (I k - D.p k ⬝ᵥ D.x k)].TFAE := by
  tfae_have 1 ↔ 2 := (observedPrices_cyclicallyMonotone_iff D).symm
  tfae_have 1 → 3 := by
    rintro ⟨U, hU⟩
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_quasilinear_utility hU
    obtain ⟨m, hm⟩ := Finite.exists_max fun k => D.p k ⬝ᵥ D.x k
    refine ⟨u, |D.p m ⬝ᵥ D.x m| + 1, h1.continuousOn, h2.strictMonoOn X,
      h3.subset (Set.subset_univ X) hconv, by positivity, fun k => ⟨?_, fun x' _ y' _ hp => ?_⟩⟩
    · linarith [hm k, le_abs_self (D.p m ⬝ᵥ D.x m)]
    · have := h5 k x'
      rw [dotProduct_sub] at this
      rw [h4]
      linarith
  tfae_have 3 → 4 := fun ⟨u, I, h1, h2, h3, h4, h5⟩ =>
    ⟨u, fun _ => I, h1, h2, h3, fun k => ⟨h4, (h5 k).1, (h5 k).2⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, I, -, -, h3, h⟩
    have hq := quasilinearRationalizes_of_constrained h3 (fun k => (h k).2.1) fun k => (h k).2.2
    refine ⟨fun k => u (D.x k), fun k l => ?_⟩
    have := hq l _ (D.mem k)
    rw [dotProduct_sub]
    linarith
  tfae_finish

/-- In Remark 4.7 the observed consumption of the numeraire must be strictly positive. If it may be
zero, (IV) does not imply (II): the utility `10 x` leads to `1` unit at price `1` and income `1`,
and to `2` units at price `2` and income `4`, and the inequalities have no solution. -/
theorem remark_4_7_needs_positive :
    ∃ (D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x}) (u : (Fin 1 → ℝ) → ℝ) (I : Fin 2 → ℝ),
      Continuous u ∧ StrictMono u ∧ ConcaveOn ℝ {x : Fin 1 → ℝ | 0 ≤ x} u ∧
      (∀ k, 0 < I k ∧ 0 ≤ I k - D.p k ⬝ᵥ D.x k ∧ ∀ x' ∈ {x : Fin 1 → ℝ | 0 ≤ x}, ∀ y' : ℝ,
        0 ≤ y' → D.p k ⬝ᵥ x' + y' ≤ I k → u x' + y' ≤ u (D.x k) + (I k - D.p k ⬝ᵥ D.x k)) ∧
      ¬ ∃ U : Fin 2 → ℝ, ∀ k l, U k ≤ U l + D.p l ⬝ᵥ (D.x k - D.x l) := by
  let D : Dataset (Fin 2) {x : Fin 1 → ℝ | 0 ≤ x} :=
    { x := ![![1], ![2]]
      p := ![![1], ![2]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  refine ⟨D, fun x => 10 * x 0, ![1, 4], by fun_prop, fun x y hxy => ?_,
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩, ?_, ?_⟩
  · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 hxy
    rw [Subsingleton.elim i 0] at hi
    simp only
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.forall_fin_two, D, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.default_eq_zero, Matrix.cons_val_fin_one]
    refine ⟨⟨by norm_num, by norm_num, fun x' hx' y' hy' h => ?_⟩,
      by norm_num, by norm_num, fun x' hx' y' hy' h => ?_⟩
    · linarith
    · linarith
  · rintro ⟨U, hU⟩
    have h1 := hU 0 1
    have h2 := hU 1 0
    simp only [D, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at h1 h2
    norm_num at h1 h2
    linarith

end CE.DemandProduction
