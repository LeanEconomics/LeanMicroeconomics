/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.BargainingSet

/-!
# The kernel (O&R, §14.3.2, pp. 283–285)

* **Definition 284.1** (p. 284): kernel objections (a coalition `S` containing `i` but not `j`,
  with `xⱼ > v({j})`, `IsKObjection`), counterobjections (a coalition `T` containing `j` but
  not `i` with `e(T, x) ≥ e(S, x)`, `IsKCounterobjection`) and the kernel (`kernel`,
  `definition_284_1`).
* **Claim 14.3 g** (p. 284): `s_ij(x)`, the maximal excess of a coalition containing `i` but not
  `j` (`maxExcess`; attained, `exists_maxExcess_eq`), and the alternative definition: `x` is in
  the kernel iff for all `i ≠ j`, `s_ji(x) ≥ s_ij(x)` or `xⱼ = v({j})` (`claim_14_3_g`;
  negated form `not_mem_kernel_iff`, used for Lemma 287.1).
* **Claim 14.3 h** (p. 284): the core of a general coalitional game is ORCore's
  `CoalitionalGame.core` (`claim_14_3_h_core`); the bargaining set extends to general
  coalitional games (`ntuBargainingSet`), and for a TU game it is the set of individually
  rational members of the bargaining set of the associated game (`claim_14_3_h`).
* **Lemma 285.1**: the kernel is a subset of the bargaining set (`lemma_285_1`).
* **Example 285.2**: in the three-player majority game `s_ij(x) = xⱼ` (`majority3_maxExcess`)
  and the kernel is `{(⅓, ⅓, ⅓)}` (`example_285_2`), also by the book's direct argument
  (`example_285_2_direct`).
* **Example 285.3**: in the aunt game, at `(1 - 3α, α, α, α)`, `s₁₂ = 2α` and `s₂₁ = 1 - 3α`
  (book numbering; `example_285_3_s`), and the kernel is `{(2/5, 1/5, 1/5, 1/5)}`
  (`example_285_3`). The book shows only `⊆` and gets membership from Corollary 288.3; here
  membership is proved directly (correction).
* **Remark** (not in the book): in the market of Exercise 283.1 the kernel equals the
  bargaining set (`market_kernel_eq`), so the kernel may contain many imputations.

Verbal (source map): the interpretation of the kernel's arguments, and that the kernel needs
interpersonal comparisons of excesses and does not extend to general coalitional games
(claim 14.3 i). Nonemptiness of the kernel (claim 14.3 j) is Corollary 288.3
(`corollary_288_3`, module `NucleolusExistence`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Definition 284.1 -/

/-- **Definition 284.1** (O&R, p. 284). The coalition `S` is an objection of `i` against `j` to
`x`: `S` contains `i` but not the player `j`, and `xⱼ > v({j})`. -/
def IsKObjection (G : TUGame U) (i j : U) (x : U → ℝ) (S : Finset U) : Prop :=
  IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ G.v {j} < x j

/-- **Definition 284.1** (O&R, p. 284). The coalition `T` is a counterobjection to the objection
`S` of `i` against `j`: `T` contains `j` but not `i` and `e(T, x) ≥ e(S, x)`. -/
def IsKCounterobjection (G : TUGame U) (i j : U) (x : U → ℝ) (S T : Finset U) : Prop :=
  IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ excess G S x ≤ excess G T x

/-- **Definition 284.1** (O&R, p. 284). The kernel: the imputations `x` such that every
objection of any player against any other player to `x` has a counterobjection. -/
def kernel (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ i j S, IsKObjection G i j x S → ∃ T, IsKCounterobjection G i j x S T}

/-- **Definition 284.1** (O&R, p. 284), name of the book item, unfolded. -/
theorem definition_284_1 (G : TUGame U) (x : U → ℝ) :
    x ∈ kernel G ↔ x ∈ imputations G ∧ ∀ i j : U, ∀ S : Finset U,
      (IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ G.v {j} < x j) →
      ∃ T : Finset U, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ excess G S x ≤ excess G T x :=
  Iff.rfl

/-- The kernel consists of imputations. -/
theorem kernel_subset_imputations (G : TUGame U) : kernel G ⊆ imputations G := fun _ hx => hx.1

/-! ### The maximal excesses `s_ij` (claim 14.3 g) -/

/-- **Definition** (O&R, §14.3.2, p. 284). `s_ij(x)`: the maximum excess of a coalition that
contains `i` but not `j` (a supremum over a finite set; attained when `i ∈ N`, `i ≠ j`,
`exists_maxExcess_eq`). -/
noncomputable def maxExcess (G : TUGame U) (i j : U) (x : U → ℝ) : ℝ :=
  sSup ((fun S => excess G S x) '' {S | IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S})

/-- The excesses entering `s_ij` form a finite set. -/
theorem maxExcess_finite (G : TUGame U) (i j : U) (x : U → ℝ) :
    ((fun S => excess G S x) '' {S | IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S}).Finite := by
  refine Set.Finite.image _ ((Finset.finite_toSet G.N.powerset).subset fun S hS => ?_)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 hS.1.2)

/-- Every coalition containing `i` but not `j` has excess at most `s_ij(x)`. -/
theorem le_maxExcess {G : TUGame U} {i j : U} {x : U → ℝ} {S : Finset U} (hS : IsCoalition G.N S)
    (hi : i ∈ S) (hj : j ∉ S) : excess G S x ≤ maxExcess G i j x :=
  le_csSup (maxExcess_finite G i j x).bddAbove ⟨S, ⟨hS, hi, hj⟩, rfl⟩

/-- **Claim** (O&R, §14.3.2, p. 284). For `i ∈ N` and `j ≠ i` the maximum defining `s_ij(x)` is
attained (`{i}` qualifies). -/
theorem exists_maxExcess_eq {G : TUGame U} {i j : U} (x : U → ℝ) (hi : i ∈ G.N) (hij : i ≠ j) :
    ∃ S, IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S ∧ excess G S x = maxExcess G i j x := by
  have hne : ((fun S => excess G S x) '' {S | IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S}).Nonempty :=
    ⟨_, {i}, ⟨⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩,
      Finset.mem_singleton_self i, fun h => hij (Finset.mem_singleton.1 h).symm⟩, rfl⟩
  obtain ⟨S, ⟨hS, hiS, hjS⟩, he⟩ := hne.csSup_mem (maxExcess_finite G i j x)
  exact ⟨S, hS, hiS, hjS, he⟩

/-- Computing `s_ij(x)`: a qualifying coalition whose excess bounds all qualifying excesses. -/
theorem maxExcess_eq_of {G : TUGame U} {i j : U} {x : U → ℝ} {S₀ : Finset U}
    (hS₀ : IsCoalition G.N S₀) (hi : i ∈ S₀) (hj : j ∉ S₀)
    (hmax : ∀ S, IsCoalition G.N S → i ∈ S → j ∉ S → excess G S x ≤ excess G S₀ x) :
    maxExcess G i j x = excess G S₀ x := by
  refine IsGreatest.csSup_eq ⟨⟨S₀, ⟨hS₀, hi, hj⟩, rfl⟩, ?_⟩
  rintro _ ⟨S, ⟨hS, hiS, hjS⟩, rfl⟩
  exact hmax S hS hiS hjS

/-- **Claim** (O&R, §14.3.2, p. 284). The alternative definition of the kernel: `x` is in the
kernel iff `x` is an imputation and for every pair of distinct players `i, j`, either
`s_ji(x) ≥ s_ij(x)` or `xⱼ = v({j})`. -/
theorem claim_14_3_g (G : TUGame U) (x : U → ℝ) :
    x ∈ kernel G ↔ x ∈ imputations G ∧ ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j →
      maxExcess G i j x ≤ maxExcess G j i x ∨ x j = G.v {j} := by
  constructor
  · rintro ⟨hx, hk⟩
    refine ⟨hx, fun i hi j hj hij => ?_⟩
    rcases (hx.2 j hj).lt_or_eq with hlt | heq
    · left
      obtain ⟨S, hS, hiS, hjS, he⟩ := exists_maxExcess_eq x hi hij
      obtain ⟨T, hT, hjT, hiT, hle⟩ := hk i j S ⟨hS, hiS, hj, hjS, hlt⟩
      rw [← he]
      exact hle.trans (le_maxExcess hT hjT hiT)
    · exact Or.inr heq.symm
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i j S ⟨hS, hiS, hj, hjS, hlt⟩ => ?_⟩
    have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    rcases h i (hS.2 hiS) j hj hij with hle | heq
    · obtain ⟨T, hT, hjT, hiT, he⟩ := exists_maxExcess_eq x hj hij.symm
      refine ⟨T, hT, hjT, hiT, ?_⟩
      rw [he]
      exact (le_maxExcess hS hiS hjS).trans hle
    · exact absurd heq hlt.ne'

/-- **Claim 14.3 g** (O&R, p. 284), negated form: an imputation is outside the kernel iff some
pair of distinct players has `s_ij(x) > s_ji(x)` and `xⱼ > v({j})`. -/
theorem not_mem_kernel_iff {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    x ∉ kernel G ↔ ∃ i ∈ G.N, ∃ j ∈ G.N, i ≠ j ∧ maxExcess G j i x < maxExcess G i j x ∧
      G.v {j} < x j := by
  rw [claim_14_3_g]
  constructor
  · intro h
    have h' : ¬ ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j →
        maxExcess G i j x ≤ maxExcess G j i x ∨ x j = G.v {j} := fun h' => h ⟨hx, h'⟩
    push Not at h'
    obtain ⟨i, hi, j, hj, hij, hlt, hne⟩ := h'
    exact ⟨i, hi, j, hj, hij, hlt, lt_of_le_of_ne (hx.2 j hj) (Ne.symm hne)⟩
  · rintro ⟨i, hi, j, hj, hij, hlt, hv⟩ ⟨-, h⟩
    rcases h i hi j hj hij with hle | heq
    · exact absurd hle (not_le.2 hlt)
    · exact absurd heq hv.ne'

/-- A sufficient condition for membership: `x` is an imputation and for every pair of distinct
players `i, j` some coalition containing `j` but not `i` has maximal excess. -/
theorem mem_kernel_of_forall_exists_max {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G)
    (h : ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j → ∃ T, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∀ S, IsCoalition G.N S → excess G S x ≤ excess G T x) :
    x ∈ kernel G := by
  refine ⟨hx, fun i j S ⟨hS, hiS, hj, hjS, _⟩ => ?_⟩
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  obtain ⟨T, hT, hjT, hiT, hmax⟩ := h i (hS.2 hiS) j hj hij
  exact ⟨T, hT, hjT, hiT, hmax S hS⟩

/-! ### Lemma 285.1 -/

/-- **Lemma 285.1** (O&R, p. 285). The kernel of a coalitional game with transferable payoff is
a subset of the bargaining set. If `xⱼ = v({j})` then `({j}, v({j}))` answers any objection
against `j`; otherwise the bargaining-set objection `(y, S)` gives the kernel objection `S`, and
a kernel counterobjection `T` (`e(T, x) ≥ e(S, x)`) supports a counterobjection `(z, T)`. -/
theorem lemma_285_1 (G : TUGame U) : kernel G ⊆ bargainingSet G := by
  rintro x ⟨hx, hk⟩
  refine ⟨hx, fun i j y S hobj => ?_⟩
  rcases (hx.2 j hobj.2.2.1).lt_or_eq with hlt | heq
  · obtain ⟨T, hT, hjT, hiT, hle⟩ :=
      hk i j S ⟨hobj.1, hobj.2.1, hobj.2.2.1, hobj.2.2.2.1, hlt⟩
    obtain ⟨z, hz⟩ := bsCounter_of_excess_le hobj hT hjT hiT hle
    exact ⟨z, T, hz⟩
  · obtain ⟨z, hz⟩ := bsCounter_singleton hobj heq.symm
    exact ⟨z, {j}, hz⟩

/-! ### Example 285.2: the three-player majority game -/

/-- In the three-player majority game, `s_ij(x) = xⱼ` for every imputation `x` and `i ≠ j`
(the coalition `{i, h}` has excess `1 - xᵢ - x_h = xⱼ`). -/
theorem majority3_maxExcess {x : Fin 3 → ℝ} (hx : x ∈ imputations (majority3Game 1))
    {i j : Fin 3} (hij : i ≠ j) : maxExcess (majority3Game 1) i j x = x j := by
  obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
  have hx' := majority3_mem_imputations.1 hx
  have hs := stable_fin3_sum hij hih hjh x
  have hpair : excess (majority3Game 1) {i, h} x = x j := by
    rw [excess, majority3_v_pair hih, Finset.sum_pair hih]
    linarith [hx'.2]
  rw [← hpair]
  refine maxExcess_eq_of ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩ (by simp)
    (by simp [hij.symm, hjh]) fun S _ hiS hjS => ?_
  rcases bs_fin3_subset hij.symm hjh hih hiS hjS with rfl | rfl
  · rw [hpair, excess, majority3_v_singleton, Finset.sum_singleton]
    linarith [hx'.1 i, hx'.1 j]
  · exact le_rfl

/-- **Example 285.2** (O&R, p. 285). The kernel of the three-player majority game is
`{(⅓, ⅓, ⅓)}`: `⊆` by Lemma 285.1 and Example 282.2; `⊇` since all `s_ij` are equal there. -/
theorem example_285_2 : kernel (majority3Game 1) = {fun _ => (1 / 3 : ℝ)} := by
  refine Set.Subset.antisymm ((lemma_285_1 _).trans example_282_2.subset) ?_
  rintro x rfl
  have hx : (fun _ => (1 / 3 : ℝ)) ∈ imputations (majority3Game 1) :=
    (example_282_2.symm.subset rfl : _ ∈ bargainingSet _).1
  refine (claim_14_3_g _ _).2 ⟨hx, fun i _ j _ hij => Or.inl ?_⟩
  rw [majority3_maxExcess hx hij, majority3_maxExcess hx hij.symm]

/-- **Example 285.2** (O&R, p. 285), the book's direct argument: if `x₁ ≥ x₂ ≥ x₃` (Lean
players `0, 1, 2`) are not all equal, then `x₁ > x₃` (the only hypothesis used here), so
`s₃₁(x) = 1 - x₂ - x₃ > 1 - x₂ - x₁ = s₁₃(x)` and `x₁ > 0 = v({1})`: `x` is not in the
kernel. -/
theorem example_285_2_direct {x : Fin 3 → ℝ} (hx : x ∈ imputations (majority3Game 1))
    (h02 : x 2 < x 0) :
    maxExcess (majority3Game 1) 2 0 x = 1 - x 1 - x 2 ∧
      maxExcess (majority3Game 1) 0 2 x = 1 - x 1 - x 0 ∧
      maxExcess (majority3Game 1) 0 2 x < maxExcess (majority3Game 1) 2 0 x ∧
      (majority3Game 1).v {0} < x 0 ∧ x ∉ kernel (majority3Game 1) := by
  have hx' := majority3_mem_imputations.1 hx
  have hs := stable_fin3_sum (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) x
  have h20 := majority3_maxExcess hx (i := 2) (j := 0) (by decide)
  have h02' := majority3_maxExcess hx (i := 0) (j := 2) (by decide)
  have hv : (majority3Game 1).v {0} < x 0 := by
    rw [majority3_v_singleton]
    linarith [hx'.1 2]
  refine ⟨by rw [h20]; linarith [hx'.2], by rw [h02']; linarith [hx'.2],
    by rw [h20, h02']; exact h02, hv, ?_⟩
  rw [not_mem_kernel_iff hx]
  exact ⟨2, Finset.mem_univ _, 0, Finset.mem_univ _, by decide, by rw [h20, h02']; exact h02,
    hv⟩

/-! ### Example 285.3: "My aunt and I" -/

/-- The worths of the aunt game, unfolded. -/
theorem aunt_v_eq (T : Finset (Fin 4)) : auntGame.v T =
    if (1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) ∨ (0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T ∨ 3 ∈ T)) then 1 else 0 := rfl

/-- **Example 285.3** (O&R, p. 285). At `x = (1 - 3α, α, α, α)` with `0 ≤ α ≤ 1/3`,
`s₁₂(x) = 2α` and `s₂₁(x) = 1 - 3α` (book numbering: the aunt is player 1, Lean player `0`). -/
theorem example_285_3_s {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 3) :
    maxExcess auntGame 0 1 ![1 - 3 * α, α, α, α] = 2 * α ∧
      maxExcess auntGame 1 0 ![1 - 3 * α, α, α, α] = 1 - 3 * α := by
  constructor
  · have he : excess auntGame {0, 2} ![1 - 3 * α, α, α, α] = 2 * α := by
      simp [excess, aunt_v_eq]
      ring
    rw [← he]
    refine maxExcess_eq_of ⟨by simp, Finset.subset_univ _⟩ (by simp) (by simp)
      fun S _ h0S h1S => ?_
    rw [he, excess, fin4_sum, aunt_v_eq]
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0S, h1S, h2, h3] <;> linarith
  · have he : excess auntGame {1, 2, 3} ![1 - 3 * α, α, α, α] = 1 - 3 * α := by
      simp [excess, aunt_v_eq]
      ring
    rw [← he]
    refine maxExcess_eq_of ⟨by simp, Finset.subset_univ _⟩ (by simp) (by simp)
      fun S _ h1S h0S => ?_
    rw [he, excess, fin4_sum, aunt_v_eq]
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0S, h1S, h2, h3] <;> linarith

/-- **Example 285.3** (O&R, p. 285). The kernel of the aunt game is `{(2/5, 1/5, 1/5, 1/5)}`.
`⊆`: by Lemma 285.1 and Example 282.3, `x = (1 - 3α, α, α, α)` with `1/7 ≤ α ≤ 1/5`; since
`x₁ = 1 - 3α > 0`, the kernel needs `s₁₂ = 2α ≥ s₂₁ = 1 - 3α`, so `α = 1/5`. `⊇` (which the
book takes from Corollary 288.3): every coalition has excess at most `2/5`, and for every pair
`i ≠ j` one of `{1, 2}, {1, 3}, {1, 4}, {2, 3, 4}` (excess `2/5`) contains `j` but not `i`. -/
theorem example_285_3 : kernel auntGame = {![2 / 5, 1 / 5, 1 / 5, 1 / 5]} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hbs := lemma_285_1 auntGame hx
    rw [example_282_3_a] at hbs
    obtain ⟨α, h1, h2, rfl⟩ := hbs
    obtain ⟨s01, s10⟩ := example_285_3_s (by linarith) (by linarith)
    rcases ((claim_14_3_g _ _).1 hx).2 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
      (by decide) with h | h
    · rw [s01, s10] at h
      have hα : α = 1 / 5 := by linarith
      subst hα
      funext p
      fin_cases p <;> norm_num
    · simp [aunt_v_eq] at h
      linarith
  · rintro rfl
    have himp : ![2 / 5, 1 / 5, 1 / 5, 1 / 5] ∈ imputations auntGame := by
      rw [aunt_mem_imputations]
      refine ⟨fun i => ?_, by norm_num⟩
      fin_cases i <;> norm_num
    refine mem_kernel_of_forall_exists_max himp fun i _ j _ hij => ?_
    have hpairs : ∀ i j : Fin 4, i ≠ j → ∃ T ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))), j ∈ T ∧ i ∉ T := by decide
    obtain ⟨T, hT, hjT, hiT⟩ := hpairs i j hij
    have hTe : excess auntGame T ![2 / 5, 1 / 5, 1 / 5, 1 / 5] = 2 / 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl <;> simp [excess, aunt_v_eq] <;> norm_num
    refine ⟨T, ⟨⟨j, hjT⟩, Finset.subset_univ _⟩, hjT, hiT, fun S _ => ?_⟩
    rw [hTe, excess, fin4_sum, aunt_v_eq]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3] <;> norm_num

/-! ### The kernel of the market of Exercise 283.1 -/

/-- **Remark** (not in the book; cf. claim 14.3 o, p. 288). In the market of Exercise 283.1
the kernel equals the bargaining set `{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}`: at each
of these imputations every `s_ij(x)` equals the maximal excess `α/3`. -/
theorem market_kernel_eq :
    kernel exercise265Market.game = bargainingSet exercise265Market.game := by
  refine Set.Subset.antisymm (lemma_285_1 _) ?_
  rw [exercise_283_1_a]
  rintro x ⟨α, β, h0, h1, hab, rfl⟩
  exact mem_kernel_of_forall_exists_max (market_sym_mem_bs h0 h1 hab).1 fun i _ j _ hij =>
    market_sym_max h0 h1 hab hij

/-! ### Claim 14.3 h: the core and the bargaining set of a general coalitional game -/

/-- **Claim** (O&R, §14.3.2, p. 284, recalling §13.5). The core of a general coalitional game
`⟨N, X, V, (≿ᵢ)⟩` is the set of `x ∈ V(N)` such that no coalition `S` has `y ∈ V(S)` with
`y ≻ᵢ x` for all `i ∈ S` (ORCore's `CoalitionalGame.core`, Definition 268.3); for the game
associated with a TU game it is the TU core (ORCore's `claim_13_5_c`). -/
theorem claim_14_3_h_core {X : Type*} (G : CoalitionalGame U X) (x : X) :
    x ∈ G.core ↔ x ∈ G.V G.N ∧ ¬ ∃ S, IsCoalition G.N S ∧
      ∃ y ∈ G.V S, ∀ i ∈ S, G.StrictPref i y x := by
  simp only [CoalitionalGame.core, CoalitionalGame.Blocks, Set.mem_ofPred_eq, not_exists]

/-- **Claim 14.3 h** (O&R, p. 284). Objections of the bargaining set in a general coalitional
game: `(y, S)`, `S` a coalition containing `i` but not the player `j`, `y ∈ V(S)`, `y ≻ₖ x` for
all `k ∈ S`. -/
def ntuBSObjection {X : Type*} (G : CoalitionalGame U X) (i j : U) (x y : X) (S : Finset U) :
    Prop :=
  IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ y ∈ G.V S ∧ ∀ k ∈ S, G.StrictPref k y x

/-- **Claim 14.3 h** (O&R, p. 284). Counterobjections in a general coalitional game: `(z, T)`,
`T` a coalition containing `j` but not `i`, `z ∈ V(T)`, `z ≿ₖ x` for `k ∈ T \ S` and `z ≿ₖ y`
for `k ∈ T ∩ S`. -/
def ntuBSCounterobjection {X : Type*} (G : CoalitionalGame U X) (i j : U) (x y : X)
    (S : Finset U) (z : X) (T : Finset U) : Prop :=
  IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ z ∈ G.V T ∧ (∀ k ∈ T, k ∉ S → G.pref k z x) ∧
    ∀ k ∈ T, k ∈ S → G.pref k z y

/-- **Claim 14.3 h** (O&R, p. 284). The bargaining set of a general coalitional game: the
`x ∈ V(N)` such that every objection has a counterobjection. -/
def ntuBargainingSet {X : Type*} (G : CoalitionalGame U X) : Set X :=
  {x | x ∈ G.V G.N ∧ ∀ i j y S, ntuBSObjection G i j x y S →
    ∃ z T, ntuBSCounterobjection G i j x y S z T}

/-- **Claim 14.3 h** (O&R, p. 284). "The definition of the bargaining set can easily be extended
to a general coalitional game": for a TU game, the bargaining set of Definition 282.1 is the
set of individually rational members of the bargaining set of the associated coalitional game
(Definition 268.2, ORCore's `TUGame.toNTU`). -/
theorem claim_14_3_h [DecidableEq U] (G : TUGame U) :
    bargainingSet G = {x | x ∈ ntuBargainingSet G.toNTU ∧ ∀ i ∈ G.N, G.v {i} ≤ x i} := by
  ext x
  constructor
  · rintro ⟨hx, hbs⟩
    refine ⟨⟨⟨hx.1, fun j hj => absurd (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2⟩,
      fun i j y S hobj => ?_⟩, hx.2⟩
    obtain ⟨hS, hiS, hj, hjS, ⟨hyS, -⟩, hlt⟩ := hobj
    obtain ⟨z, T, hT, hjT, hiT, hz, hzx, hzy⟩ :=
      hbs i j y S ⟨hS, hiS, hj, hjS, hyS, fun k hk => (G.toNTU_strictPref k x y).1 (hlt k hk)⟩
    refine ⟨fun k => if k ∈ T then z k else 0, T, hT, hjT, hiT, ⟨?_, fun k hk => ?_⟩,
      fun k hk hkS => ?_, fun k hk hkS => ?_⟩
    · rw [← hz]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
    · simp [(Finset.mem_sdiff.1 hk).2]
    · change x k ≤ (if k ∈ T then z k else 0)
      simpa [hk] using hzx k hk hkS
    · change y k ≤ (if k ∈ T then z k else 0)
      simpa [hk] using hzy k hk hkS
  · rintro ⟨⟨⟨hxN, -⟩, hbs⟩, hir⟩
    refine ⟨⟨hxN, hir⟩, fun i j y S ⟨hS, hiS, hj, hjS, hy, hlt⟩ => ?_⟩
    obtain ⟨z, T, hT, hjT, hiT, ⟨hz, -⟩, hzx, hzy⟩ := hbs i j (fun k => if k ∈ S then y k else 0)
      S ⟨hS, hiS, hj, hjS, ⟨by rw [← hy]; exact Finset.sum_congr rfl fun k hk => by simp [hk],
        fun k hk => by simp [(Finset.mem_sdiff.1 hk).2]⟩,
        fun k hk => (G.toNTU_strictPref k x _).2 (by simpa [hk] using hlt k hk)⟩
    refine ⟨z, T, hT, hjT, hiT, hz, fun k hk hkS => hzx k hk hkS, fun k hk hkS => ?_⟩
    have h := hzy k hk hkS
    change (if k ∈ S then y k else 0) ≤ z k at h
    simpa [hkS] using h

end OR.StableSetsNucleolus
