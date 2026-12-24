/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Luce
import CEStochasticChoice.RevealedStochastic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Luce's model is rationalizable

Chambers and Echenique, *Revealed Preference Theory*, §7.2 and §7.2.1, pp. 104-106: Theorem 7.6
with the explicit distribution over strict preferences, and Halmos' example of a rationalizable
system that does not conform to Luce's model.

The book obtains the distribution from an infinite sequence of independent draws. Here it is shown
that in a Luce system `K_{x,A} = (∑_{y ∉ A} K_{y,A}) u(x) / ∑_{y ∉ A} u(y)`, so the conditional
probabilities of Falmagne's construction are Luce's own, and the product formula of p. 106 is that
construction. The geometric series that the book sums is `claim_7_2_series`.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The conditional probability that `x` comes next after the set `A` in a Luce model. -/
noncomputable def luceStep (u : X → ℝ) (x : X) (A : Finset X) : ℝ := u x / ∑ y ∈ Aᶜ, u y

/-- **The distribution over strict preferences of a Luce model** (p. 106): the product over `x` of
`u(x)` divided by the sum of `u` over `x` and everything ranked below `x`. -/
noncomputable def luceDistribution (u : X → ℝ) : StrictUtility X → ℝ :=
  pathDistribution (luceStep u)

/-- The conditional probabilities of a Luce model sum to one. -/
theorem sum_luceStep {u : X → ℝ} (hu : ∀ x, 0 < u x) {A : Finset X} (hA : A ≠ Finset.univ) :
    ∑ x ∈ Aᶜ, luceStep u x A = 1 := by
  have hne : Aᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hA
  unfold luceStep
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun y _ => hu y) hne).ne']

/-- The factor of the Block-Marschak polynomials of a Luce model that does not depend on `x`. -/
noncomputable def luceFactor (u : X → ℝ) (A : Finset X) : ℝ :=
  ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * (∑ y ∈ Cᶜ, u y)⁻¹

/-- In a Luce model `K_{x,A} = u(x) g(A)` for `x ∉ A`. -/
theorem blockMarschak_luce {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    {A : Finset X} {x : X} (hx : x ∈ Aᶜ) : blockMarschak C.P x A = u x * luceFactor u A := by
  rw [blockMarschak_eq_sum_powerset, luceFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [h.2 Dᶜ x (Finset.mem_compl.2 fun hxD =>
    Finset.mem_compl.1 hx (Finset.mem_powerset.1 hD hxD)), div_eq_mul_inv]
  ring

/-- The common factor is positive for every `A ≠ X`. -/
theorem luceFactor_pos {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    (A : Finset X) (hA : A ≠ Finset.univ) : 0 < luceFactor u A := by
  have hu := luce_index_pos h
  have hsum : ∀ A : Finset X, A ≠ Finset.univ → 0 < ∑ y ∈ Aᶜ, u y := by
    intro A hA
    refine Finset.sum_pos (fun y _ => hu y) ?_
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hA
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simpa [luceFactor] using hsum ∅ hA
    · have h1 := lemma_7_4_II C hne hA
      rw [Finset.sum_congr rfl fun x hx => blockMarschak_luce h hx, ← Finset.sum_mul] at h1
      have h2 : 0 < ∑ x ∈ A, blockMarschak C.P x (A \ {x}) := by
        refine Finset.sum_pos (fun x hx => ?_) hne
        have hss : A \ {x} ⊂ A := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.erase_ssubset hx
        have hnu : A \ {x} ≠ Finset.univ := fun h => by
          have := h ▸ Finset.mem_univ x
          simp at this
        rw [blockMarschak_luce h (by simp)]
        exact mul_pos (hu x) (ih _ hss hnu)
      rw [← h1] at h2
      exact (pos_iff_pos_of_mul_pos h2).1 (hsum A hA)

/-- **Block-Marschak polynomials of a Luce model** are positive. -/
theorem blockMarschak_luce_pos {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    {A : Finset X} {x : X} (hx : x ∈ Aᶜ) : 0 < blockMarschak C.P x A := by
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  rw [blockMarschak_luce h hx]
  exact mul_pos (luce_index_pos h x) (luceFactor_pos h A hA)

/-- **Theorem 7.6, with the distribution** (Chambers-Echenique, pp. 104-106): a system that conforms
to Luce's model with index `u` is rationalized by `luceDistribution u`. -/
theorem theorem_7_6_distribution {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) :
    Rationalizes Set.univ C.P (luceDistribution u) := by
  have hu := luce_index_pos h
  have hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, luceStep u x A = 1 :=
    fun _ h => sum_luceStep hu h
  have hd : IsPreferenceDistribution (luceDistribution u) :=
    pathDistribution_isPreferenceDistribution
      (fun A x _ => div_nonneg (hu x).le (Finset.sum_nonneg fun y _ => (hu y).le)) hq
  refine (proposition_7_3 C hd).2 fun A x hx => ?_
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  have : Nonempty X := ⟨x⟩
  refine ((pathDistribution_flow (K := blockMarschak C.P) hq (fun A x hx => ?_)
    (by simpa using (lemma_7_4_II_empty C).1) (fun _ h h' => lemma_7_4_II C h h') A hA).2 x hx).symm
  have hs : 0 < ∑ y ∈ Aᶜ, u y := Finset.sum_pos (fun y _ => hu y) ⟨x, hx⟩
  rw [Finset.sum_congr rfl fun x hx => blockMarschak_luce h hx, ← Finset.sum_mul,
    blockMarschak_luce h hx, luceStep]
  field_simp

/-- **Theorem 7.6** (Block and Marschak; Chambers-Echenique, p. 104): if a system of choice
probabilities conforms to Luce's model, then it is rationalizable. -/
theorem theorem_7_6 {C : ChoiceProbabilities X} (h : LuceModel C) : C.Rationalizable :=
  let ⟨_, hu⟩ := h
  ⟨_, theorem_7_6_distribution hu⟩

/-! ### The product formula -/

/-- The alternative `x_j^π` with the `j`-th highest value of `π` (p. 105), counted from `j = 0`. -/
def rankedAt (ω : StrictUtility X) (j : Fin (Fintype.card X)) : X := ω.symm j.rev

omit [DecidableEq X] in
/-- `π(x_j^π) = |X| - 1 - j` in the present numbering of values and ranks (p. 105). -/
theorem rankedAt_value (ω : StrictUtility X) (j : Fin (Fintype.card X)) :
    (ω (rankedAt ω j) : ℕ) = Fintype.card X - 1 - j := by
  rw [rankedAt, Equiv.apply_symm_apply, Fin.val_rev]
  omega

/-- The product formula with all `|X|` factors. -/
theorem luceDistribution_eq_prod (u : X → ℝ) (ω : StrictUtility X) :
    luceDistribution u ω = ∏ k, u (rankedAt ω k) / ∑ l with k ≤ l, u (rankedAt ω l) := by
  let e : Fin (Fintype.card X) ≃ X := Fin.revPerm.trans ω.symm
  have he : ∀ j, e j = rankedAt ω j := fun j => rfl
  rw [luceDistribution, pathDistribution, ← e.prod_comp]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [luceStep, he]
  congr 1
  refine (Finset.sum_nbij e (fun l hl => ?_) e.injective.injOn (fun y hy => ?_)
    fun l _ => rfl).symm
  · rw [Finset.mem_compl, mem_strictlyAbove, he, rankedAt, rankedAt, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Fin.rev_lt_rev, not_lt]
    exact (Finset.mem_filter.1 hl).2
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Finset.mem_coe, Finset.mem_compl, mem_strictlyAbove, rankedAt, Equiv.apply_symm_apply,
      not_lt] at hy
    have h1 : ω y = (e.symm y).rev := by
      simp [e]
    rw [Finset.mem_coe, Finset.mem_filter]
    rw [h1, Fin.rev_le_rev] at hy
    exact ⟨Finset.mem_univ _, hy⟩

/-- **The product formula for `ν(π)`** (p. 106): `ν(π) = ∏_{k=1}^{|X|-1} u(x_k^π) / ∑_{l=k}^{|X|}
u(x_l^π)`, where `x_1^π, x_2^π, …` lists `X` from the best to the worst alternative; ranks are
counted from zero here. -/
theorem claim_7_2_product_formula {u : X → ℝ} (hu : ∀ x, 0 < u x) (ω : StrictUtility X) :
    luceDistribution u ω = ∏ k : Fin (Fintype.card X) with k.val + 1 < Fintype.card X,
      u (rankedAt ω k) / ∑ l with k ≤ l, u (rankedAt ω l) := by
  rw [luceDistribution_eq_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · have : (Finset.univ.filter fun l => k ≤ l) = {k} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, h.ge⟩⟩
      have h1 : k.val ≤ l.val := h.2
      exact Fin.ext (by omega)
    rw [this, Finset.sum_singleton, div_self (hu _).ne']

/-- **The multiple geometric series** (p. 106): `∑_{h₁, …, h_m ≥ 0} v₁^{h₁} ⋯ v_m^{h_m} =
∏ₖ 1 / (1 - vₖ)` for `0 ≤ vₖ < 1`. -/
theorem claim_7_2_series : ∀ (m : ℕ) (v : Fin m → ℝ), (∀ k, 0 ≤ v k) → (∀ k, v k < 1) →
    HasSum (fun h : Fin m → ℕ => ∏ k, v k ^ h k) (∏ k, (1 - v k)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro v _ _
    simp
  | succ m ih =>
    intro v h0 h1
    have ha := hasSum_geometric_of_lt_one (h0 0) (h1 0)
    have hb := ih (fun k => v k.succ) (fun k => h0 _) fun k => h1 _
    have hs := ha.summable.mul_of_nonneg hb.summable (fun n => pow_nonneg (h0 0) n) fun h =>
      Finset.prod_nonneg fun k _ => pow_nonneg (h0 _) _
    have hab := ha.mul hb hs
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (m + 1) => ℕ).hasSum_iff]
    convert! hab using 1
    funext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- **The derivation of the product formula** (pp. 105-106): for `∑ₓ u(x) = 1` and
`v_k = ∑_{l ≤ k} u(x_l^π)`, the product `∏_z u(z) ∏_{k < |X|} 1 / (1 - v_k)` equals `ν(π)`. -/
theorem claim_7_2_product_steps {u : X → ℝ} (hsum : ∑ x, u x = 1)
    (ω : StrictUtility X) :
    (∏ z, u z) * ∏ k : Fin (Fintype.card X) with k.val + 1 < Fintype.card X,
        (1 - ∑ l with l ≤ k, u (rankedAt ω l))⁻¹ = luceDistribution u ω := by
  let e : Fin (Fintype.card X) ≃ X := Fin.revPerm.trans ω.symm
  have he : ∀ j, e j = rankedAt ω j := fun j => rfl
  have hsum' : ∑ l, u (rankedAt ω l) = 1 := by
    rw [← hsum, ← e.sum_comp]
    rfl
  have h1 : ∀ k, 1 - ∑ l with l ≤ k, u (rankedAt ω l) = ∑ l with k < l, u (rankedAt ω l) := by
    intro k
    rw [← hsum', ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k), add_sub_cancel_left]
    simp only [not_le]
  rw [luceDistribution_eq_prod, ← e.prod_comp, Finset.prod_div_distrib, div_eq_mul_inv,
    ← Finset.prod_inv_distrib]
  congr 1
  simp only [h1]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card X = n + 1 := by
    refine ⟨Fintype.card X - 1, ?_⟩
    have : Fintype.card X ≠ 0 := fun h => by
      rw [Fintype.card_eq_zero_iff] at h
      simp at hsum
    omega
  generalize hw : (fun l => u (rankedAt ω l)) = w at hsum'
  clear hw h1 he e
  revert w
  rw [hn]
  intro w hw
  have h2 : (Finset.univ.filter fun k : Fin (n + 1) => k.val + 1 < n + 1) =
      Finset.univ.map Fin.castSuccEmb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun h => ⟨⟨k, by omega⟩, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    have := j.isLt
    simp
  rw [h2, Finset.prod_map, Fin.prod_univ_succ]
  have h3 : ∑ l with (0 : Fin (n + 1)) ≤ l, w l = 1 := by
    rw [← hw]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h3, inv_one, one_mul]
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1

/-! ### A finite random utility model -/

/-- **A finite random utility model** (pp. 104-105): `p` is a probability on the finite set `S` and
the utility function `U s` has no ties if `p s > 0`. The induced choice probabilities form a
rationalizable system. -/
theorem claim_7_2_finite_random_utility {S : Type*} [Fintype S] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (U : S → X → ℕ) (hU : ∀ s, p s ≠ 0 → Function.Injective (U s)) :
    ∃ C : ChoiceProbabilities X, C.Rationalizable ∧
      ∀ A : Finset X, ∀ x ∈ A, C.P A x = ∑ s with ∀ y ∈ A, U s y ≤ U s x, p s := by
  classical
  have hω : ∀ s, ∃ ω : StrictUtility X, p s ≠ 0 → ∀ x y, ω x ≤ ω y ↔ U s x ≤ U s y := by
    intro s
    by_cases hs : p s = 0
    · exact ⟨strictUtility_nonempty.some, fun h => absurd hs h⟩
    · obtain ⟨ω, h, -⟩ := strictUtility_existsUnique_of_injective (hU s hs)
      exact ⟨ω, fun _ x y => by rw [← not_lt, h, not_lt]⟩
  choose r hr using hω
  have hν : IsPreferenceDistribution fun ω => ∑ s with r s = ω, p s := by
    refine ⟨fun ω => Finset.sum_nonneg fun s _ => hp s, ?_⟩
    rw [Finset.sum_fiberwise, hp1]
  refine ⟨inducedSystem _ hν, ⟨_, inducedSystem_rationalizes _ hν⟩, fun A x hx => ?_⟩
  rw [(inducedSystem_rationalizes _ hν).2 A trivial x hx, Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_fiberwise Finset.univ r]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun s hs => ?_
    obtain rfl := (Finset.mem_filter.1 hs).2
    by_cases h0 : p s = 0
    · simp [h0]
    · rw [ite_eq_left fun y hy => (hr s h0 y x).1 (h y hy)]
  · refine (Finset.sum_eq_zero fun s hs => ?_).symm
    obtain rfl := (Finset.mem_filter.1 hs).2
    by_cases h0 : p s = 0
    · simp [h0]
    · exact ite_eq_right fun h' => h fun y hy => (hr s h0 y x).2 (h' y hy)

/-! ### Halmos' example -/

/-- The table of p. 104: the distributions of the utilities of `a`, `b`, `c` (the alternatives `0`,
`1`, `2`) on `{1, …, 6}`; the column `i` stands for the value `i + 1`. -/
noncomputable def halmosTable : Fin 3 → Fin 6 → ℝ :=
  ![![0, 0, 1 / 2, 1 / 2, 0, 0], ![0, 3 / 5, 0, 0, 0, 2 / 5], ![2 / 5, 0, 0, 0, 3 / 5, 0]]

/-- Independent draws of the three utilities: the probability of a triple of values. -/
noncomputable def halmosProb (s : Fin 6 × Fin 6 × Fin 6) : ℝ :=
  halmosTable 0 s.1 * halmosTable 1 s.2.1 * halmosTable 2 s.2.2

/-- The utility function that belongs to a triple of values. -/
def halmosUtility (s : Fin 6 × Fin 6 × Fin 6) : Fin 3 → ℕ :=
  ![s.1.val + 1, s.2.1.val + 1, s.2.2.val + 1]

/-- Sums of a function against the probabilities of the example: only eight triples matter. -/
theorem sum_halmosProb (f : Fin 6 × Fin 6 × Fin 6 → ℝ) :
    ∑ s, halmosProb s * f s =
      3 / 25 * f (2, 1, 0) + 9 / 50 * f (2, 1, 4) + 2 / 25 * f (2, 5, 0) + 3 / 25 * f (2, 5, 4) +
      3 / 25 * f (3, 1, 0) + 9 / 50 * f (3, 1, 4) + 2 / 25 * f (3, 5, 0) +
        3 / 25 * f (3, 5, 4) := by
  have h0 : ∀ g : Fin 6 → ℝ, ∑ i, halmosTable 0 i * g i = 1 / 2 * g 2 + 1 / 2 * g 3 := by
    intro g
    simp [Fin.sum_univ_six, halmosTable]
  have h1 : ∀ g : Fin 6 → ℝ, ∑ i, halmosTable 1 i * g i = 3 / 5 * g 1 + 2 / 5 * g 5 := by
    intro g
    simp [Fin.sum_univ_six, halmosTable]
  have h2 : ∀ g : Fin 6 → ℝ, ∑ i, halmosTable 2 i * g i = 2 / 5 * g 0 + 3 / 5 * g 4 := by
    intro g
    simp [Fin.sum_univ_six, halmosTable]
  simp only [Fintype.sum_prod_type, halmosProb, mul_assoc, ← Finset.mul_sum, h0, h1, h2]
  ring

/-- The probabilities of the example are nonnegative. -/
theorem halmosProb_nonneg (s : Fin 6 × Fin 6 × Fin 6) : 0 ≤ halmosProb s := by
  have h : ∀ i j, 0 ≤ halmosTable i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [halmosTable] <;> norm_num
  exact mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)

/-- Ties have probability zero in the example. -/
theorem halmosUtility_injective (s : Fin 6 × Fin 6 × Fin 6) (hs : halmosProb s ≠ 0) :
    Function.Injective (halmosUtility s) := by
  obtain ⟨i, j, k⟩ := s
  have h0 : i = 2 ∨ i = 3 := by
    by_contra h
    refine hs ?_
    have : halmosTable 0 i = 0 := by
      fin_cases i <;> simp_all [halmosTable]
    simp [halmosProb, this]
  have h1 : j = 1 ∨ j = 5 := by
    by_contra h
    refine hs ?_
    have : halmosTable 1 j = 0 := by
      fin_cases j <;> simp_all [halmosTable]
    simp [halmosProb, this]
  have h2 : k = 0 ∨ k = 4 := by
    by_contra h
    refine hs ?_
    have : halmosTable 2 k = 0 := by
      fin_cases k <;> simp_all [halmosTable]
    simp [halmosProb, this]
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-- **Halmos' example** (pp. 104-105). Three independent random utilities with the distributions of
the table generate a rationalizable system with `q_{a,b} = 0.6`, `q_{b,c} = 0.64`, `q_{c,a} = 0.6`.
So `a ≽* b`, `b ≽* c` and `c ≽* a`, all strictly; `≽*` has no utility representation and the system
does not conform to Luce's model. -/
theorem claim_7_2_halmos : ∃ C : ChoiceProbabilities (Fin 3), C.Rationalizable ∧
    (∀ A : Finset (Fin 3), ∀ x ∈ A,
      C.P A x = ∑ s with ∀ y ∈ A, halmosUtility s y ≤ halmosUtility s x, halmosProb s) ∧
    binaryProb C 0 1 = 3 / 5 ∧ binaryProb C 1 2 = 16 / 25 ∧ binaryProb C 2 0 = 3 / 5 ∧
    (¬ ∃ u, CE.Foundations.Represents u (StochasticallyPreferred C)) ∧ ¬ LuceModel C := by
  have h1 : ∑ s, halmosProb s = 1 := by
    have := sum_halmosProb fun _ => 1
    simp only [mul_one] at this
    rw [this]
    norm_num
  obtain ⟨C, hC, hP⟩ := claim_7_2_finite_random_utility halmosProb halmosProb_nonneg h1
    halmosUtility halmosUtility_injective
  have key : ∀ x y : Fin 3, binaryProb C x y = ∑ s, halmosProb s *
      if ∀ z ∈ ({x, y} : Finset (Fin 3)), halmosUtility s z ≤ halmosUtility s x then 1 else 0 := by
    intro x y
    rw [binaryProb, hP _ x (by simp), Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have q1 : binaryProb C 0 1 = 3 / 5 := by
    rw [key, sum_halmosProb]
    simp [halmosUtility]
    norm_num
  have q2 : binaryProb C 1 2 = 16 / 25 := by
    rw [key, sum_halmosProb]
    simp [halmosUtility]
    norm_num
  have q3 : binaryProb C 2 0 = 3 / 5 := by
    rw [key, sum_halmosProb]
    simp [halmosUtility]
    norm_num
  have hno : ¬ ∃ u, CE.Foundations.Represents u (StochasticallyPreferred C) := by
    rintro ⟨u, hu⟩
    have e1 : u 1 ≤ u 0 := (hu 0 1).1 (by rw [StochasticallyPreferred, q1]; norm_num)
    have e3 : u 0 ≤ u 2 := (hu 2 0).1 (by rw [StochasticallyPreferred, q3]; norm_num)
    have e2 : ¬ StochasticallyPreferred C 2 1 := by
      have hs := C.sum_eq_one {1, 2} (by simp)
      rw [Finset.sum_pair (by decide), binaryProb_swap] at hs
      change binaryProb C 1 2 + _ = 1 at hs
      rw [StochasticallyPreferred, not_le]
      linarith
    exact e2 ((hu 2 1).2 (e1.trans e3))
  exact ⟨C, hC, fun A x hx => (hP A x hx).trans (by congr!), q1, q2, q3, hno,
    fun ⟨u, hu⟩ => hno ⟨u, claim_7_2_index_represents hu⟩⟩

/-- **The choice that is expected in the example of the buses** (pp. 103-104): the car with
probability one half whether one or two buses are available, and the buses with one quarter each.
It is rationalizable but violates LIIA. -/
theorem claim_7_2_bus_rationalizable : ∃ C : ChoiceProbabilities (Fin 3), C.Rationalizable ∧
    C.P {0, 1} 0 = 1 / 2 ∧ C.P {0, 2} 0 = 1 / 2 ∧ C.P Finset.univ 0 = 1 / 2 ∧
    C.P Finset.univ 1 = 1 / 4 ∧ C.P Finset.univ 2 = 1 / 4 ∧ ¬ C.LIIA := by
  let U : Fin 4 → Fin 3 → ℕ := ![![3, 2, 1], ![3, 1, 2], ![1, 2, 3], ![1, 3, 2]]
  obtain ⟨C, hC, hP⟩ := claim_7_2_finite_random_utility (fun _ : Fin 4 => (1 / 4 : ℝ))
    (fun _ => by norm_num) (by simp) U fun s _ => by
      revert s
      decide
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A,
      C.P A x = ∑ s : Fin 4 with ∀ y ∈ A, U s y ≤ U s x, (1 / 4 : ℝ) := fun A x hx =>
    (hP A x hx).trans (by congr!)
  have h1 : C.P {0, 1} 0 = 1 / 2 := by
    rw [hP _ 0 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ ({0, 1} : Finset (Fin 3)),
      U s y ≤ U s 0) = {0, 1} by decide]
    norm_num
  have h2 : C.P {0, 2} 0 = 1 / 2 := by
    rw [hP _ 0 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ ({0, 2} : Finset (Fin 3)),
      U s y ≤ U s 0) = {0, 1} by decide]
    norm_num
  have h3 : C.P Finset.univ 0 = 1 / 2 := by
    rw [hP _ 0 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ (Finset.univ : Finset (Fin 3)),
      U s y ≤ U s 0) = {0, 1} by decide]
    norm_num
  refine ⟨C, hC, h1, h2, h3, ?_, ?_, fun h => ?_⟩
  · rw [hP _ 1 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ (Finset.univ : Finset (Fin 3)),
      U s y ≤ U s 1) = {3} by decide]
    norm_num
  · rw [hP _ 2 (by simp), show (Finset.univ.filter fun s => ∀ y ∈ (Finset.univ : Finset (Fin 3)),
      U s y ≤ U s 2) = {2} by decide]
    norm_num
  · have := claim_7_2_bus h h1 h2 0
    rw [h3] at this
    norm_num at this

end CE.StochasticChoice
