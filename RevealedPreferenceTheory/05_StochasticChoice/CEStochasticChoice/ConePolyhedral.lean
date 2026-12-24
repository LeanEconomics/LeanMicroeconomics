/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import CEStochasticChoice.LotteryBasics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# The cones `N(A, x)`

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 110-112): the facts on
convex cones used in the discussion of Theorem 7.9, for finite sets of vectors in `ℝⁿ`.

* `N(A, x)` is a convex cone that contains `0`, and it is polyhedral.
* Every polyhedral cone is of the form `N(A, x)`. The book calls a convex cone "pointed" if it
  contains `0` and says that *any* pointed cone has this form; this needs "polyhedral"
  (`claim_7_3_pointed_cone_printed_false`), also for closed cones that contain no line
  (`claim_7_3_closed_cone_printed_false`).
* Duality: the cone spanned by `A` is `N(K, 0)` for `K = N(A, 0)`.
* `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` does not depend on the weights `βᵢ > 0`.
-/

namespace CE.StochasticChoice

variable {n : Type*} [Fintype n]

/-- The set `N(A, x)` for a set `A` of vectors (Chambers-Echenique, p. 110). -/
def normalCone (A : Set (n → ℝ)) (x : n → ℝ) : Set (n → ℝ) :=
  {u | ∀ y ∈ A, u ⬝ᵥ y ≤ u ⬝ᵥ x}

theorem optSet_eq_normalCone (A : Finset (Lottery n)) (x : Lottery n) :
    optSet A x = normalCone (Subtype.val '' (A : Set (Lottery n))) x.1 := by
  ext u
  simp [optSet, normalCone]

/-- A **polyhedral cone**: a finite intersection of half-spaces through the origin (p. 110). -/
def IsPolyhedralCone (K : Set (n → ℝ)) : Prop :=
  ∃ s : Finset (n → ℝ), K = {u | ∀ a ∈ s, u ⬝ᵥ a ≤ 0}

/-- `N(A, x)` is a convex cone containing the origin (p. 110). -/
theorem claim_7_3_convex_cone (A : Set (n → ℝ)) (x : n → ℝ) :
    (0 : n → ℝ) ∈ normalCone A x ∧ ∀ u ∈ normalCone A x, ∀ v ∈ normalCone A x, ∀ α β : ℝ,
      0 ≤ α → 0 ≤ β → α • u + β • v ∈ normalCone A x := by
  refine ⟨fun y _ => by simp, fun u hu v hv α β hα hβ y hy => ?_⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu y hy) hα)
    (mul_le_mul_of_nonneg_left (hv y hy) hβ)

/-- `N(A, x) = N(A - x, 0)` (p. 110). -/
theorem claim_7_3_translate (A : Set (n → ℝ)) (x : n → ℝ) :
    normalCone A x = normalCone ((fun a => a - x) '' A) 0 := by
  ext u
  simp [normalCone, dotProduct_sub]

/-- **Cones and decision problems** (p. 110, Figure 7.1): the polyhedral cones are exactly the sets
`N(A, x)` with `A` finite and `x ∈ A`. -/
theorem claim_7_3_cone_representation (K : Set (n → ℝ)) :
    IsPolyhedralCone K ↔ ∃ A : Finset (n → ℝ), ∃ x ∈ A, K = normalCone A x := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨insert 0 s, 0, Finset.mem_insert_self _ _, ?_⟩
    ext u
    simp [normalCone]
  · rintro ⟨A, x, -, rfl⟩
    refine ⟨A.image fun a => a - x, ?_⟩
    ext u
    simp [normalCone, dotProduct_sub]

/-- The sets `N(A, x)` are polyhedral cones (p. 110). -/
theorem claim_7_3_polyhedral {A : Finset (n → ℝ)} {x : n → ℝ} (hx : x ∈ A) :
    IsPolyhedralCone (normalCone (A : Set (n → ℝ)) x) :=
  (claim_7_3_cone_representation _).2 ⟨A, x, hx, rfl⟩

/-- **"Any pointed cone is of the form `N(A, x)`" is false as printed** (p. 110), with "pointed" in
the book's sense, a convex cone that contains the origin: the open half-plane together with the
origin is a counterexample. -/
theorem claim_7_3_pointed_cone_printed_false : ∃ K : Set (Fin 2 → ℝ), (0 : Fin 2 → ℝ) ∈ K ∧
    (∀ u ∈ K, ∀ v ∈ K, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • u + β • v ∈ K) ∧
    ¬ ∃ A : Finset (Fin 2 → ℝ), ∃ x ∈ A, K = normalCone A x := by
  refine ⟨{u | u = 0 ∨ 0 < u 0}, Or.inl rfl, ?_, ?_⟩
  · intro u hu v hv α β hα hβ
    have hle : ∀ w : Fin 2 → ℝ, (w = 0 ∨ 0 < w 0) → 0 ≤ w 0 := by
      rintro w (h | h)
      · rw [h]
        exact le_rfl
      · exact h.le
    change α • u + β • v = 0 ∨ 0 < α * u 0 + β * v 0
    rcases hα.eq_or_lt with rfl | hα'
    · rcases hβ.eq_or_lt with rfl | hβ'
      · exact Or.inl (by simp)
      · rcases hv with h | h
        · exact Or.inl (by simp [h])
        · right
          rw [zero_mul, zero_add]
          exact mul_pos hβ' h
    · rcases hu with h | h
      · rcases hβ.eq_or_lt with rfl | hβ'
        · exact Or.inl (by simp [h])
        · rcases hv with h' | h'
          · exact Or.inl (by simp [h, h'])
          · right
            exact add_pos_of_nonneg_of_pos (mul_nonneg hα (hle u (Or.inl h))) (mul_pos hβ' h')
      · right
        exact add_pos_of_pos_of_nonneg (mul_pos hα' h) (mul_nonneg hβ (hle v hv))
  · rintro ⟨A, x, -, h⟩
    -- the limit point `(0, 1)` would be in `K`
    have h1 : (![0, 1] : Fin 2 → ℝ) ∈ normalCone (A : Set (Fin 2 → ℝ)) x := by
      intro y hy
      by_contra hlt
      push Not at hlt
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        one_mul, zero_add] at hlt
      have hs : 0 < |x 0 - y 0| + 1 := by positivity
      have hmem : (![(y 1 - x 1) / (|x 0 - y 0| + 1), 1] : Fin 2 → ℝ) ∈
          normalCone (A : Set (Fin 2 → ℝ)) x := by
        rw [← h]
        exact Or.inr (div_pos (sub_pos.2 hlt) hs)
      have h2 := hmem y hy
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at h2
      have h3 : (y 1 - x 1) / (|x 0 - y 0| + 1) * (x 0 - y 0) < y 1 - x 1 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
        refine mul_lt_mul_of_pos_left ?_ (sub_pos.2 hlt)
        linarith [le_abs_self (x 0 - y 0)]
      linarith
    rw [← h] at h1
    rcases h1 with h1 | h1
    · have := congrFun h1 1
      simp at this
    · simp at h1

/-- The claim also fails for a closed convex cone that contains no line: the circular cone in `ℝ³`
is not of the form `N(A, x)` with `A` finite. -/
theorem claim_7_3_closed_cone_printed_false : ∃ K : Set (Fin 3 → ℝ), IsClosed K ∧
    (0 : Fin 3 → ℝ) ∈ K ∧
    (∀ u ∈ K, ∀ v ∈ K, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • u + β • v ∈ K) ∧
    (∀ u ∈ K, -u ∈ K → u = 0) ∧
    ¬ ∃ A : Finset (Fin 3 → ℝ), ∃ x ∈ A, K = normalCone A x := by
  refine ⟨{u | 0 ≤ u 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2}, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsClosed {u : Fin 3 → ℝ | 0 ≤ u 2} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {u : Fin 3 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  · simp
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ α β hα hβ
    have hcs : u 0 * v 0 + u 1 * v 1 ≤ u 2 * v 2 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hu hv)
      have h1 : (u 0 * v 0 + u 1 * v 1) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
      have h2 : (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ≤ u 2 ^ 2 * v 2 ^ 2 :=
        mul_le_mul hu' hv' (by positivity) (by positivity)
      rw [mul_pow]
      exact h1.trans h2
    refine ⟨add_nonneg (mul_nonneg hα hu) (mul_nonneg hβ hv), ?_⟩
    change (α * u 0 + β * v 0) ^ 2 + (α * u 1 + β * v 1) ^ 2 ≤ (α * u 2 + β * v 2) ^ 2
    have h1 := mul_le_mul_of_nonneg_left hu' (sq_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left hv' (sq_nonneg β)
    have h3 := mul_le_mul_of_nonneg_left hcs (mul_nonneg hα hβ)
    nlinarith
  · rintro u ⟨hu, hu'⟩ ⟨hv, -⟩
    have h2 : u 2 = 0 := le_antisymm (by simpa using hv) hu
    rw [h2] at hu'
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro hK
    obtain ⟨s, hs⟩ := (claim_7_3_cone_representation _).2 hK
    let p : ℝ → Fin 3 → ℝ := fun t => ![1 - t ^ 2, 2 * t, 1 + t ^ 2]
    have hdot : ∀ t (a : Fin 3 → ℝ),
        p t ⬝ᵥ a = (1 - t ^ 2) * a 0 + 2 * t * a 1 + (1 + t ^ 2) * a 2 := by
      intro t a
      rw [dotProduct, Fin.sum_univ_three]
      rfl
    have hp : ∀ t, ∀ a ∈ s, p t ⬝ᵥ a ≤ 0 := by
      intro t
      have : p t ∈ {u : Fin 3 → ℝ | 0 ≤ u 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2} := by
        change 0 ≤ 1 + t ^ 2 ∧ (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 ≤ (1 + t ^ 2) ^ 2
        exact ⟨by positivity, by nlinarith⟩
      rwa [hs] at this
    -- every boundary point lies on one of the finitely many hyperplanes
    have h1 : ∀ t : ℝ, ∃ a ∈ s, p t ⬝ᵥ a = 0 ∧ a 2 < 0 := by
      intro t
      by_contra hn
      push Not at hn
      have h2 : ∀ a ∈ s, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p t ⬝ᵥ a - ε * a 2 ≤ 0 := by
        intro a ha
        have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
        rcases (hp t a ha).lt_or_eq with h | h
        · have hc : Continuous fun ε : ℝ => p t ⬝ᵥ a - ε * a 2 := by fun_prop
          have h3 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          rw [zero_mul, sub_zero] at h3
          exact (h3.eventually_lt_const h).mono fun ε h => h.le
        · refine hpos.mono fun ε hε => ?_
          have := mul_nonneg hε.le (hn a ha h)
          linarith
      have h3 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
      have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
      obtain ⟨ε, ⟨h4, h5⟩, h6⟩ :=
        (((Filter.eventually_all_finset s).2 h2).and h3 |>.and hpos).exists
      have h7 : (![1 - t ^ 2, 2 * t, 1 + t ^ 2 - ε] : Fin 3 → ℝ) ∈
          {u : Fin 3 → ℝ | 0 ≤ u 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ u 2 ^ 2} := by
        rw [hs]
        intro a ha
        have h8 := h4 a ha
        rw [hdot] at h8
        rw [dotProduct, Fin.sum_univ_three]
        change (1 - t ^ 2) * a 0 + 2 * t * a 1 + (1 + t ^ 2 - ε) * a 2 ≤ 0
        linarith
      have h8 : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 ≤ (1 + t ^ 2 - ε) ^ 2 := h7.2
      nlinarith [sq_nonneg t]
    choose f hf hf0 hf2 using h1
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
      fun k : ℕ => (⟨f k, hf k⟩ : s)
    have he' : f i = f j := congrArg Subtype.val he
    have hij' : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij)
    have e1 := hf0 i
    have e2 := hf0 j
    have e3 := hp (((i : ℝ) + j) / 2) (f i) (hf i)
    have e4 := hp (2 * j - i) (f i) (hf i)
    rw [← he'] at e2
    rw [hdot] at e1 e2 e3 e4
    have hd := pow_pos (abs_pos.2 hij') 2
    rw [sq_abs] at hd
    have hA : f i 2 - f i 0 = 0 := by
      have g1 : 0 ≤ (f i 2 - f i 0) * ((i : ℝ) - j) ^ 2 := by nlinarith
      have g2 : (f i 2 - f i 0) * ((i : ℝ) - j) ^ 2 ≤ 0 := by nlinarith
      exact (mul_eq_zero.1 (le_antisymm g2 g1)).resolve_right hd.ne'
    have hB : f i 1 = 0 := by
      have : ((i : ℝ) - j) * f i 1 = 0 := by nlinarith
      exact (mul_eq_zero.1 this).resolve_left hij'
    have h2 := hf2 i
    rw [hB] at e1
    nlinarith

/-- The set of nonnegative linear combinations of `A`, the book's `pos(A)` (footnote 6, p. 111). -/
def posHull (A : Finset (n → ℝ)) : Set (n → ℝ) :=
  {d | ∃ c : (n → ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ d = ∑ a ∈ A, c a • a}

/-- **Duality** (p. 111): if `K = N(A, 0)` then `pos(A) = N(K, 0)`. -/
theorem claim_7_3_pos_eq (A : Finset (n → ℝ)) :
    posHull A = normalCone (normalCone (A : Set (n → ℝ)) 0) 0 := by
  classical
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩ u hu
    rw [dotProduct_zero, sum_dotProduct]
    refine Finset.sum_nonpos fun a ha => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have := hu a ha
    rw [dotProduct_zero] at this
    exact mul_nonpos_of_nonneg_of_nonpos (hc a) this
  · intro hd
    obtain ⟨η, hη, he⟩ := (CE.Foundations.farkas_rows (fun a : A => -a.1) (-d)).1 fun θ hθ => by
      have := hd θ fun a ha => by
        have := hθ ⟨a, ha⟩
        rw [neg_dotProduct, dotProduct_comm] at this
        rw [dotProduct_zero]
        linarith
      rw [dotProduct_zero] at this
      rw [neg_dotProduct]
      linarith
    refine ⟨fun a => if ha : a ∈ A then η ⟨a, ha⟩ else 0, fun a => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hη _
      · exact le_rfl
    · funext i
      have h1 := he i
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_inj] at h1
      rw [h1, Finset.sum_apply, ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [a.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]

omit [Fintype n] in
/-- If the finite set `A'` is contained in `pos(A)` and `0 ∈ A`, then `λ A' ⊆ conv(A)` for some
`λ > 0` (p. 111). -/
theorem claim_7_3_scale_into_hull {A A' : Finset (n → ℝ)} (h0 : (0 : n → ℝ) ∈ A)
    (h : ∀ d ∈ A', d ∈ posHull A) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ A', t • d ∈ convexHull ℝ (A : Set (n → ℝ)) := by
  classical
  choose! c hc hd using h
  set K : ℝ := ∑ d ∈ A', ∑ a ∈ A, c d a with hK
  have hK1 : ∀ d ∈ A', ∑ a ∈ A, c d a ≤ K := fun d hd =>
    Finset.single_le_sum (f := fun d => ∑ a ∈ A, c d a)
      (fun d hd => Finset.sum_nonneg fun a _ => hc d hd a) hd
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun a _ => hc d hd a
  refine ⟨1 / (1 + K), by positivity, fun d hdA => ?_⟩
  set κ : ℝ := ∑ a ∈ A, 1 / (1 + K) * c d a with hκ
  have hκ1 : κ ≤ 1 := by
    rw [hκ, ← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [hK1 d hdA]
  have key : (1 / (1 + K)) • d =
      ∑ a ∈ A, (1 / (1 + K) * c d a + if a = 0 then 1 - κ else 0) • a := by
    have h1 : ∑ a ∈ A, (if a = 0 then 1 - κ else 0) • a = 0 :=
      Finset.sum_eq_zero fun a _ => by split_ifs with ha <;> simp [ha]
    simp only [add_smul, Finset.sum_add_distrib]
    rw [h1, add_zero]
    conv_lhs => rw [hd d hdA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => ?_) ?_ fun a ha => subset_convexHull ℝ _ ha
  · refine add_nonneg (mul_nonneg (by positivity) (hc d hdA a)) ?_
    split_ifs
    · linarith
    · exact le_rfl
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' A 0, ← hκ]
    simp [h0]

/-- The weighted sum `∑ βᵢ Dᵢ` of sets of vectors. -/
def weightedSum {k : Type*} [Fintype k] (β : k → ℝ) (D : k → Set (n → ℝ)) : Set (n → ℝ) :=
  {z | ∃ d : k → n → ℝ, (∀ i, d i ∈ D i) ∧ z = ∑ i, β i • d i}

/-- `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` is the intersection of the cones `N(Dᵢ, yᵢ)` for positive weights. -/
theorem claim_7_3_weighted_eq_inter {k : Type*} [Fintype k] {β : k → ℝ} (hβ : ∀ i, 0 < β i)
    (D : k → Set (n → ℝ)) {y : k → n → ℝ} (hy : ∀ i, y i ∈ D i) :
    normalCone (weightedSum β D) (∑ i, β i • y i) = ⋂ i, normalCone (D i) (y i) := by
  classical
  ext u
  simp only [Set.mem_iInter]
  constructor
  · intro h i d hd
    have h1 := h _ ⟨Function.update y i d, fun j => ?_, rfl⟩
    · simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => β j * (u ⬝ᵥ y j)) (Finset.mem_univ i)] at h1
      have h2 : ∑ j ∈ Finset.univ.erase i, β j * (u ⬝ᵥ Function.update y i d j) =
          ∑ j ∈ Finset.univ.erase i, β j * (u ⬝ᵥ y j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h2, Function.update_self] at h1
      exact le_of_mul_le_mul_left (le_of_add_le_add_right h1) (hβ i)
    · by_cases hj : j = i
      · subst hj
        rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hy j
  · rintro h _ ⟨d, hd, rfl⟩
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i _ (hd i)) (hβ i).le

/-- **Invariance** (p. 112): `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` is independent of the weights `βᵢ`, as long as
they are positive. -/
theorem claim_7_3_weights_invariant {k : Type*} [Fintype k] {β β' : k → ℝ} (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (D : k → Set (n → ℝ)) {y : k → n → ℝ} (hy : ∀ i, y i ∈ D i) :
    normalCone (weightedSum β D) (∑ i, β i • y i) =
      normalCone (weightedSum β' D) (∑ i, β' i • y i) := by
  rw [claim_7_3_weighted_eq_inter hβ D hy, claim_7_3_weighted_eq_inter hβ' D hy]

end CE.StochasticChoice
