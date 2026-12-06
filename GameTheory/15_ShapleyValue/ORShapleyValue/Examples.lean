/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.Axioms
import ORStableSetsNucleolus.NucleolusExercises
import ORStableSetsNucleolus.BargainingSet
import ORCore.Examples
import ORCore.Exercises13_2
import MWGCoreFoundations.ShapleyExamples

/-!
# Examples and exercises on the Shapley value (O&R, §14.4.2, pp. 294–295)

Players `1, …, n` of the book are `0, …, n − 1` of `Fin n` in the concrete games.

* Tools: the subset formula with integer worths (`shapley_eq_intSum`,
  `shapley_eq_of_intSum_eq`), so that small games are evaluated by `decide` in `ℤ`; the Shapley
  value when a marginal contribution depends only on the number of predecessors
  (`shapley_eq_avg_card`); `|Sᵢ(R)|` is the position of `i` in `R` (`card_predecessors`); equal
  weights make players interchangeable in a weighted majority game (`wmGame_interchangeable`).
* **Example 294.1** (weighted majority game `w = (1, 1, 1, 2)`, `q = 3`, project 14's `wmGame`):
  (a) player 4's marginal contribution is `0` iff he is first or last, and
  `φ = (1/6, 1/6, 1/6, 1/2)`; (b) the unanimity decomposition with seven terms; (c) `φ₄` from
  (b) by ADD and claim 14.4 u: `3 · ½ + 0 − 3 · ⅓ = ½`.
* **Example 294.3** (one seller, two buyers): `φ = (2/3, 1/6, 1/6)`; the core is `{(1, 0, 0)}`.
* **Exercise 295.1** (Zamir's game): the core is `{(1, 1, 1, 0)}`, `φ = (11/12, 11/12, 11/12,
  1/4)`; for (c), player 4 contributes only as the last player (to `{1, 2, 3}`).
* **Exercise 295.2** (production economy, project 13's `prodGame`): for every `w` and `f`,
  `φ_c = (1/(w+1)) ∑_{k=0}^{w} f(k)` and every worker gets `(f(w) − φ_c)/w`; with concave `f`, `φ`
  is in the core iff the worker payoff is in `[0, f(w) − f(w − 1)]`, and for `w = 2`,
  `f = (0, 1, 1)` it is not; for `w = 1` the Shapley value and the nucleolus (Exercise 289.1)
  coincide, for `w = 2`, `f = (0, 1, 1)` they differ.
* **Example 295.3** (one party with `m − 1` seats, `m` with one seat, `q = m`): the large party
  contributes `1` except when first or last, there are `2 · m!` such orderings, and
  `φ₁ = [(m + 1)! − 2 m!]/(m + 1)! = (m − 1)/(m + 1)` for every `m ≥ 1`; each small party gets
  `2/(m(m + 1))`. For `m = 3` this is project 14's "My aunt and I" game:
  `φ = (1/2, 1/6, 1/6, 1/6)`.
* **Exercise 295.5**: in a convex game (Exercise 260.4) the Shapley value is in the core, through
  MWG's Proposition 18.AA.1 and the relabelling bridges.
-/

namespace OR.ShapleyValue

universe u

open OR.Core OR.StableSetsNucleolus

variable {U : Type u} [DecidableEq U]

/-! ### Tools -/

/-- The subset formula with integer worths: if `v(S) = g(S)` with `g` integer-valued, then
`φᵢ = (1/|N|!) ∑_{S ⊆ N∖{i}} |S|! (|N| − |S| − 1)! (g(S ∪ {i}) − g(S))`. -/
theorem shapley_eq_intSum (G : TUGame U) (g : Finset U → ℤ) (hg : ∀ S, G.v S = g S) {i : U}
    (hi : i ∈ G.N) :
    shapley G i = ((∑ S ∈ (G.N.erase i).powerset, (S.card.factorial : ℤ) *
      ((G.N.card - S.card - 1).factorial : ℤ) * (g (insert i S) - g S) : ℤ) : ℝ) /
        (G.N.card.factorial : ℝ) := by
  rw [shapley_eq_sum_subsets G hi, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [margContrib, hg]
  push_cast
  ring

/-- The Shapley value of a game on all of `Fin n` with integer worths, from the integer sums
`z j = n! φⱼ` (which `decide` evaluates for small games). -/
theorem shapley_eq_of_intSum_eq {n : ℕ} (G : TUGame (Fin n)) (hN : G.N = Finset.univ)
    (g : Finset (Fin n) → ℤ) (hg : ∀ S, G.v S = g S) (z : Fin n → ℤ)
    (hz : ∀ j, ∑ S ∈ (Finset.univ.erase j).powerset, (S.card.factorial : ℤ) *
      ((n - S.card - 1).factorial : ℤ) * (g (insert j S) - g S) = z j) :
    shapley G = fun j => (z j : ℝ) / (n.factorial : ℝ) := by
  funext j
  have hj : j ∈ G.N := hN ▸ Finset.mem_univ j
  rw [shapley_eq_intSum G g hg hj, hN, Finset.card_univ, Fintype.card_fin, hz j]

omit [DecidableEq U] in
/-- `|Sᵢ(R)|` is the position of `i` in the ordering `R` (`0` for the first player). -/
theorem card_predecessors {N : Finset U} (R : Ordering N) (i : N) :
    (predecessors R i).card = R i := by
  have h : (Finset.univ.filter fun j : N => R j < R i).map R.toEmbedding = Finset.Iio (R i) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_Iio]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hk
      exact ⟨R.symm k, by rwa [Equiv.apply_symm_apply], Equiv.apply_symm_apply R k⟩
  rw [predecessors, Finset.card_map, ← Finset.card_map R.toEmbedding, h, Fin.card_Iio]

/-- If the marginal contribution of `i` to `S ⊆ N∖{i}` depends only on `|S|`, say it is `h(|S|)`,
then `φᵢ = (1/|N|) ∑_{k=0}^{|N|−1} h(k)`: in a random ordering every number of predecessors is
equally likely. -/
theorem shapley_eq_avg_card (G : TUGame U) {i : U} (hi : i ∈ G.N) (h : ℕ → ℝ)
    (hΔ : ∀ S ⊆ G.N.erase i, margContrib G S i = h S.card) :
    shapley G i = (∑ k ∈ Finset.range G.N.card, h k) / G.N.card := by
  rw [shapley_eq_sum_subsets G hi,
    Finset.sum_congr rfl fun S hS => by rw [hΔ S (Finset.mem_powerset.1 hS)],
    Finset.sum_powerset_apply_card
      (f := fun k => (k.factorial : ℝ) * ((G.N.card - k - 1).factorial : ℝ) /
        (G.N.card.factorial : ℝ) * h k)]
  obtain ⟨n, hn⟩ : ∃ n, G.N.card = n + 1 :=
    ⟨G.N.card - 1, by have := Finset.card_pos.2 ⟨i, hi⟩; omega⟩
  rw [Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hc : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have he : n + 1 - k - 1 = n - k := by omega
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [he, nsmul_eq_mul, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination h k * hc

/-- A sum over `S ⊆ Fin n` as a sum over all of `Fin n`. -/
theorem sum_eq_sum_univ_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i ∈ S, x i = ∑ i, if i ∈ S then x i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- In a weighted majority game, two players with equal weights are interchangeable. -/
theorem wmGame_interchangeable (N : Finset U) (w : U → ℝ) (q : ℝ) {i j : U}
    (hw : w i = w j) : IsInterchangeable (wmGame N w q) i j := by
  intro S hS
  have hiS : i ∉ S := fun h => by simpa using hS h
  have hjS : j ∉ S := fun h => by simpa using hS h
  simp only [margContrib, wm_v, Finset.sum_insert hiS, Finset.sum_insert hjS, hw,
    Finset.insert_nonempty, true_and]

/-! ### Example 294.1: a weighted majority game -/

/-- The weights `(1, 1, 1, 2)` of Example 294.1 (O&R's player 4 is `3`). -/
def wm294Weight (i : Fin 4) : ℝ :=
  if i = 3 then 2 else 1

/-- **Example 294.1** (O&R, p. 294). The weighted majority game with weights `(1, 1, 1, 2)` and
quota `3` (project 14's `wmGame`). -/
noncomputable def wm294 : TUGame (Fin 4) :=
  wmGame Finset.univ wm294Weight 3

/-- The worths of `wm294` as integers. -/
def wm294Int (S : Finset (Fin 4)) : ℤ :=
  if S.Nonempty ∧ 3 ≤ ∑ i ∈ S, (if i = 3 then 2 else 1 : ℕ) then 1 else 0

/-- The worths of `wm294` are the integers `wm294Int`. -/
theorem wm294_v (S : Finset (Fin 4)) : wm294.v S = wm294Int S := by
  have hw : ∑ i ∈ S, wm294Weight i = ((∑ i ∈ S, (if i = 3 then 2 else 1 : ℕ) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wm294Weight
    split_ifs <;> norm_num
  simp only [wm294, wm_v, wm294Int, hw, Nat.ofNat_le_cast]
  split_ifs <;> simp

/-- **Example 294.1(a)** (O&R, p. 294), for sets: the marginal contribution of player 4 to a
set `S` of the other players is `0` if `S` is empty or all of them, and `1` otherwise. -/
theorem example_294_1_a_subsets :
    ∀ S ⊆ wm294.N.erase 3, margContrib wm294 S 3 = if S.card = 0 ∨ S.card = 3 then 0 else 1 := by
  have h : ∀ S : Finset (Fin 4), S ⊆ Finset.univ.erase 3 →
      wm294Int (insert 3 S) - wm294Int S = if S.card = 0 ∨ S.card = 3 then 0 else 1 := by
    decide
  intro S hS
  rw [margContrib, wm294_v, wm294_v, ← Int.cast_sub, h S hS]
  split_ifs <;> simp

/-- **Example 294.1(a)** (O&R, p. 294). In every ordering in which player 4 is first or last
his marginal contribution is `0`; in every other ordering it is `1`. -/
theorem example_294_1_a (R : Ordering wm294.N) :
    margContrib wm294 (predecessors R ⟨3, Finset.mem_univ 3⟩) 3 =
      if (R ⟨3, Finset.mem_univ 3⟩ : ℕ) = 0 ∨ (R ⟨3, Finset.mem_univ 3⟩ : ℕ) = 3 then 0
      else 1 := by
  rw [example_294_1_a_subsets _ (predecessors_subset_erase R _), card_predecessors]

/-- **Example 294.1(a)** (O&R, p. 294). The Shapley value is `(1/6, 1/6, 1/6, 1/2)`. -/
theorem example_294_1_shapley : shapley wm294 = ![1 / 6, 1 / 6, 1 / 6, 1 / 2] := by
  rw [shapley_eq_of_intSum_eq wm294 rfl wm294Int wm294_v ![4, 4, 4, 12] (by decide)]
  funext i
  fin_cases i <;> simp [Nat.factorial] <;> norm_num

/-- The coalitions `{1,4}, {2,4}, {3,4}, {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}` of the unanimity
decomposition in Example 294.1. -/
def ex294Coalition : Fin 7 → Finset (Fin 4) :=
  ![{0, 3}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]

/-- The coefficients `1, 1, 1, 1, −1, −1, −1` (as integers). -/
def ex294CoefInt : Fin 7 → ℤ :=
  ![1, 1, 1, 1, -1, -1, -1]

/-- The coefficients of the unanimity decomposition in Example 294.1. -/
def ex294Coef (k : Fin 7) : ℝ :=
  ex294CoefInt k

/-- **Example 294.1(b)** (O&R, p. 294). `v = v_{14} + v_{24} + v_{34} + v_{123} − v_{124} −
v_{134} − v_{234}`, as an identity of games on `N`. -/
theorem example_294_1_b :
    wm294 = gameSum Finset.univ Finset.univ fun k =>
      unanimityGame Finset.univ (ex294Coalition k) (ex294Coef k) := by
  have hint : ∀ S : Finset (Fin 4), wm294Int S = ∑ k : Fin 7,
      (if (ex294Coalition k).Nonempty ∧ ex294Coalition k ⊆ S then ex294CoefInt k else 0) := by
    decide
  refine tuGame_eq rfl fun S => ?_
  simp only [gameSum, unanimity_v, wm294_v, hint S, Int.cast_sum, ex294Coef]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **Example 294.1(c)** (O&R, p. 294). From the decomposition (b), ADD and claim 14.4 u,
`φ₄(v) = 3 · ½ + 0 − 3 · ⅓ = ½`. -/
theorem example_294_1_c :
    shapley wm294 3 = 3 * (1 / 2) + 0 - 3 * (1 / 3) ∧ shapley wm294 3 = 1 / 2 := by
  have hadd := (proposition_293_1_add (Finset.univ : Finset (Fin 4))).sum Finset.univ
    (fun k => unanimityGame Finset.univ (ex294Coalition k) (ex294Coef k)) (fun _ _ => rfl)
    (Finset.mem_univ 3)
  rw [← example_294_1_b] at hadd
  have hne : ∀ k, (ex294Coalition k).Nonempty := by decide
  have hu : ∀ k, shapley (unanimityGame Finset.univ (ex294Coalition k) (ex294Coef k)) 3 =
      if 3 ∈ ex294Coalition k then ex294Coef k / (ex294Coalition k).card else 0 := fun k =>
    claim_14_4_u (shapley_isValueOn _) (proposition_293_1_sym _) (proposition_293_1_dum _)
      (hne k) (Finset.subset_univ _) _ (Finset.mem_univ 3)
  have h : shapley wm294 3 = 3 * (1 / 2) + 0 - 3 * (1 / 3) := by
    rw [hadd, Finset.sum_congr rfl fun k _ => hu k, Fin.sum_univ_seven]
    simp [ex294Coalition, ex294Coef, ex294CoefInt]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-! ### Example 294.3: one seller and two buyers -/

/-- **Example 294.3** (O&R, p. 294). The seller `0` (O&R's player 1) and the buyers `1, 2`:
`v(S) = 1` if `S` contains the seller and a buyer, `0` otherwise. -/
def market294 : TUGame (Fin 3) where
  N := Finset.univ
  v S := if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
  v_empty := by simp

/-- The worths of `market294` as integers. -/
def market294Int (S : Finset (Fin 3)) : ℤ :=
  if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0

/-- The worths of `market294` are the integers `market294Int`. -/
theorem market294_v (S : Finset (Fin 3)) : market294.v S = market294Int S := by
  simp only [market294, market294Int]
  split_ifs <;> simp

/-- **Example 294.3** (O&R, p. 294), the book's description: `v(1,2,3) = v(1,2) = v(1,3) = 1`
and `v(S) = 0` otherwise. -/
theorem example_294_3_worths (S : Finset (Fin 3)) :
    market294.v S = if S = {0, 1, 2} ∨ S = {0, 1} ∨ S = {0, 2} then 1 else 0 := by
  have h : ∀ S : Finset (Fin 3), market294Int S =
      if S = {0, 1, 2} ∨ S = {0, 1} ∨ S = {0, 2} then 1 else 0 := by decide
  rw [market294_v, h S]
  split_ifs <;> simp

/-- **Example 294.3** (O&R, p. 294). The seller's marginal contribution is `1` exactly when a
buyer precedes her (she is second or third), and `0` when she is first. -/
theorem example_294_3_seller (R : Ordering market294.N) :
    margContrib market294 (predecessors R ⟨0, Finset.mem_univ 0⟩) 0 =
      if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 then 0 else 1 := by
  have h : ∀ S : Finset (Fin 3), S ⊆ Finset.univ.erase 0 →
      market294Int (insert 0 S) - market294Int S = if S.card = 0 then 0 else 1 := by
    decide
  rw [margContrib, market294_v, market294_v, ← Int.cast_sub,
    h _ (predecessors_subset_erase R _), card_predecessors]
  split_ifs <;> simp

/-- **Example 294.3(a)** (O&R, p. 294). The Shapley value is `(2/3, 1/6, 1/6)`. -/
theorem example_294_3_a : shapley market294 = ![2 / 3, 1 / 6, 1 / 6] := by
  rw [shapley_eq_of_intSum_eq market294 rfl market294Int market294_v ![4, 1, 1] (by decide)]
  funext i
  fin_cases i <;> norm_num [Nat.factorial]

/-- **Example 294.3(b)** (O&R, p. 294). The core is `{(1, 0, 0)}`. -/
theorem example_294_3_b : market294.core = {![1, 0, 0]} := by
  ext x
  rw [Set.mem_singleton_iff, TUGame.mem_core_iff]
  have hN : market294.N = Finset.univ := rfl
  constructor
  · rintro ⟨hsum, hS⟩
    rw [hN, Fin.sum_univ_three] at hsum
    have h01 := hS {0, 1} ⟨by simp, by simp [hN]⟩
    have h02 := hS {0, 2} ⟨by simp, by simp [hN]⟩
    have h1 := hS {1} ⟨by simp, by simp [hN]⟩
    have h2 := hS {2} ⟨by simp, by simp [hN]⟩
    simp only [market294, Finset.mem_insert, Finset.mem_singleton] at h01 h02 h1 h2 hsum
    norm_num at h01 h02 h1 h2 hsum
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨by simp [market294, Fin.sum_univ_three], fun S _ => ?_⟩
    rw [sum_eq_sum_univ_ite, Fin.sum_univ_three]
    simp only [market294]
    split_ifs <;> simp_all

/-! ### Exercise 295.1: Zamir's game -/

/-- **Exercise 295.1** (O&R, p. 295). Players `0, 1, 2` (O&R's `1, 2, 3`) and `3` (O&R's `4`):
`v(N) = 3`, `v(S) = 0` if `S` contains at most one of `0, 1, 2`, and `v(S) = 2` otherwise. -/
def zamir : TUGame (Fin 4) where
  N := Finset.univ
  v S := if S = Finset.univ then 3 else if 2 ≤ (S.erase 3).card then 2 else 0
  v_empty := by
    have h : (∅ : Finset (Fin 4)) ≠ Finset.univ := by decide
    simp [h]

/-- The worths of `zamir` as integers. -/
def zamirInt (S : Finset (Fin 4)) : ℤ :=
  if S = Finset.univ then 3 else if 2 ≤ (S.erase 3).card then 2 else 0

/-- The worths of `zamir` are the integers `zamirInt`. -/
theorem zamir_v (S : Finset (Fin 4)) : zamir.v S = zamirInt S := by
  simp only [zamir, zamirInt]
  split_ifs <;> simp

/-- **Exercise 295.1(a)** (O&R, p. 295). The core of Zamir's game is `{(1, 1, 1, 0)}`. -/
theorem exercise_295_1_a : zamir.core = {![1, 1, 1, 0]} := by
  ext x
  rw [Set.mem_singleton_iff, TUGame.mem_core_iff]
  have hN : zamir.N = Finset.univ := rfl
  constructor
  · rintro ⟨hsum, hS⟩
    rw [hN, Fin.sum_univ_four, zamir_v, show zamirInt Finset.univ = 3 from by decide] at hsum
    have h01 := hS {0, 1} ⟨by simp, by simp [hN]⟩
    have h02 := hS {0, 2} ⟨by simp, by simp [hN]⟩
    have h12 := hS {1, 2} ⟨by simp, by simp [hN]⟩
    have h3 := hS {3} ⟨by simp, by simp [hN]⟩
    rw [zamir_v, show zamirInt {0, 1} = 2 from by decide, Finset.sum_pair (by decide)] at h01
    rw [zamir_v, show zamirInt {0, 2} = 2 from by decide, Finset.sum_pair (by decide)] at h02
    rw [zamir_v, show zamirInt {1, 2} = 2 from by decide, Finset.sum_pair (by decide)] at h12
    rw [zamir_v, show zamirInt {3} = 0 from by decide, Finset.sum_singleton] at h3
    push_cast at hsum h01 h02 h12 h3
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    have hint : ∀ S : Finset (Fin 4), zamirInt S ≤ ∑ i ∈ S, (![1, 1, 1, 0] : Fin 4 → ℤ) i := by
      decide
    have hc : ∀ S : Finset (Fin 4), ((∑ i ∈ S, (![1, 1, 1, 0] : Fin 4 → ℤ) i : ℤ) : ℝ) =
        ∑ i ∈ S, (![1, 1, 1, 0] : Fin 4 → ℝ) i := fun S => by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> simp
    refine ⟨?_, fun S _ => ?_⟩
    · rw [hN, ← hc, zamir_v]
      exact_mod_cast (show zamirInt Finset.univ = ∑ i, (![1, 1, 1, 0] : Fin 4 → ℤ) i from
        by decide)
    · rw [zamir_v, ← hc]
      exact_mod_cast hint S

/-- **Exercise 295.1(b)** (O&R, p. 295). The Shapley value of Zamir's game is
`(11/12, 11/12, 11/12, 1/4)`. -/
theorem exercise_295_1_b : shapley zamir = ![11 / 12, 11 / 12, 11 / 12, 1 / 4] := by
  rw [shapley_eq_of_intSum_eq zamir rfl zamirInt zamir_v ![22, 22, 22, 6] (by decide)]
  funext i
  fin_cases i <;> norm_num [Nat.factorial]

/-- **Exercise 295.1(c)** (O&R, p. 295), the precise fact behind the verbal explanation: player
4 contributes only when he joins `{1, 2, 3}` (so `φ₄ = 1/4`, the probability that he is last),
while every core payoff gives him `0`: the core only asks whether a coalition can do better on
its own, and every coalition other than `N` gets as much without player 4. -/
theorem exercise_295_1_c :
    (∀ S ⊆ zamir.N.erase 3, margContrib zamir S 3 = if S = {0, 1, 2} then 1 else 0) ∧
      (∀ S, S ≠ Finset.univ → zamir.v (S.erase 3) = zamir.v S) ∧
      (∀ x ∈ zamir.core, x 3 = 0) ∧ shapley zamir 3 = 1 / 4 := by
  have h1 : ∀ S : Finset (Fin 4), S ⊆ Finset.univ.erase 3 →
      zamirInt (insert 3 S) - zamirInt S = if S = {0, 1, 2} then 1 else 0 := by decide
  have h2 : ∀ S : Finset (Fin 4), S ≠ Finset.univ → zamirInt (S.erase 3) = zamirInt S := by
    decide
  refine ⟨fun S hS => ?_, fun S hS => ?_, fun x hx => ?_, ?_⟩
  · rw [margContrib, zamir_v, zamir_v, ← Int.cast_sub, h1 S hS]
    split_ifs <;> simp
  · rw [zamir_v, zamir_v, h2 S hS]
  · rw [exercise_295_1_a, Set.mem_singleton_iff] at hx
    rw [hx]
    rfl
  · rw [exercise_295_1_b]
    rfl

/-! ### Exercise 295.2: the production economy -/

/-- The players of project 13's production economy: `N = {c} ∪ W`. -/
theorem prodGame_N (c : U) (W : Finset U) (f : ℕ → ℝ) : (prodGame c W f).N = insert c W := rfl

/-- The worths of the production economy: `v(S) = f(|S ∩ W|)` if `c ∈ S`, else `0`. -/
theorem prodGame_v (c : U) (W : Finset U) (f : ℕ → ℝ) (S : Finset U) :
    (prodGame c W f).v S = if c ∈ S then f (S ∩ W).card else 0 := rfl

/-- `v(N) = f(w)`. -/
theorem prodGame_v_N {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) :
    (prodGame c W f).v (insert c W) = f W.card := by
  rw [prodGame_v, Finset.insert_inter_of_notMem hc, Finset.inter_self]
  simp

/-- A worker `i ∉ S` joining `S` adds one worker. -/
theorem prodGame_v_insert_worker {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) {i : U}
    (hi : i ∈ W) {S : Finset U} (hiS : i ∉ S) :
    (prodGame c W f).v (insert i S) = if c ∈ S then f ((S ∩ W).card + 1) else 0 := by
  have hic : c ≠ i := fun h => hc (h ▸ hi)
  have hiSW : i ∉ S ∩ W := fun h => hiS (Finset.mem_inter.1 h).1
  rw [prodGame_v, Finset.insert_inter_of_mem hi, Finset.card_insert_of_notMem hiSW]
  simp only [Finset.mem_insert, hic, false_or]

/-- Any two workers are interchangeable in the production economy. -/
theorem prodGame_interchangeable {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) {i j : U}
    (hi : i ∈ W) (hj : j ∈ W) : IsInterchangeable (prodGame c W f) i j := by
  intro S hS
  have hiS : i ∉ S := fun h => by simpa using hS h
  have hjS : j ∉ S := fun h => by simpa using hS h
  rw [margContrib, margContrib, prodGame_v_insert_worker hc f hi hiS,
    prodGame_v_insert_worker hc f hj hjS]

/-- **Exercise 295.2(a)** (O&R, p. 295), the capitalist. Her marginal contribution to a set of
`k` workers is `f(k)`, and every `k = 0, …, w` is equally likely, so
`φ_c = (1/(w + 1)) ∑_{k=0}^{w} f(k)` (no assumption on `f`). -/
theorem exercise_295_2_a_capitalist {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) :
    shapley (prodGame c W f) c = (∑ k ∈ Finset.range (W.card + 1), f k) / (W.card + 1) := by
  have hcN : c ∈ (prodGame c W f).N := Finset.mem_insert_self c W
  have hcard : (prodGame c W f).N.card = W.card + 1 := Finset.card_insert_of_notMem hc
  rw [shapley_eq_avg_card _ hcN f fun S hS => ?_, hcard]
  · simp only [Nat.cast_add, Nat.cast_one]
  · have hSW : S ⊆ W := by rwa [prodGame_N, Finset.erase_insert hc] at hS
    have hcS : c ∉ S := fun h => hc (hSW h)
    rw [margContrib, prodGame_v, prodGame_v, Finset.insert_inter_of_notMem hc,
      Finset.inter_eq_left.2 hSW]
    simp [hcS]

/-- **Exercise 295.2(a)** (O&R, p. 295), the capitalist, with the book's `f(0) = 0`:
`φ_c = (1/(w + 1)) ∑_{k=1}^{w} f(k)`. -/
theorem exercise_295_2_a_capitalist_book {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) :
    shapley (prodGame c W f) c = (∑ k ∈ Finset.range W.card, f (k + 1)) / (W.card + 1) := by
  rw [exercise_295_2_a_capitalist hc f, Finset.sum_range_succ', hf0, add_zero]

/-- **Exercise 295.2(a)** (O&R, p. 295), the workers. Workers are interchangeable, so by SYM and
efficiency each gets `(f(w) − φ_c)/w`. -/
theorem exercise_295_2_a_worker {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) {i : U}
    (hi : i ∈ W) :
    shapley (prodGame c W f) i = (f W.card - shapley (prodGame c W f) c) / W.card := by
  have heq : ∀ j ∈ W, shapley (prodGame c W f) j = shapley (prodGame c W f) i := fun j hj =>
    proposition_293_1_sym _ (prodGame c W f) rfl j (Finset.mem_insert_of_mem hj) i
      (Finset.mem_insert_of_mem hi) (prodGame_interchangeable hc f hj hi)
  have heff := shapley_efficient (prodGame c W f)
  rw [prodGame_N, prodGame_v_N hc, Finset.sum_insert hc, Finset.sum_congr rfl heq,
    Finset.sum_const, nsmul_eq_mul] at heff
  have hw : (0 : ℝ) < W.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)
  field_simp
  linarith

/-- **Exercise 295.2(a)** (O&R, p. 295). The Shapley value of the production economy:
`φ_c = (1/(w + 1)) ∑_{k=0}^{w} f(k)` and `φᵢ = (f(w) − φ_c)/w` for every worker `i`. -/
theorem exercise_295_2_a {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) :
    shapley (prodGame c W f) c = (∑ k ∈ Finset.range (W.card + 1), f k) / (W.card + 1) ∧
      ∀ i ∈ W, shapley (prodGame c W f) i =
        (f W.card - (∑ k ∈ Finset.range (W.card + 1), f k) / (W.card + 1)) / W.card := by
  refine ⟨exercise_295_2_a_capitalist hc f, fun i hi => ?_⟩
  rw [exercise_295_2_a_worker hc f hi, exercise_295_2_a_capitalist hc f]

/-- **Exercise 295.2(b)** (O&R, p. 295), contrast with the core (Exercise 259.3): for concave `f`
and at least one worker, the Shapley value is in the core iff the common worker payoff
`(f(w) − φ_c)/w` lies in `[0, f(w) − f(w − 1)]`. -/
theorem exercise_295_2_b_iff {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ)
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hW : W.Nonempty) :
    shapley (prodGame c W f) ∈ (prodGame c W f).core ↔
      0 ≤ (f W.card - shapley (prodGame c W f) c) / W.card ∧
        (f W.card - shapley (prodGame c W f) c) / W.card ≤ f W.card - f (W.card - 1) := by
  have heff := shapley_efficient (prodGame c W f)
  rw [prodGame_N, prodGame_v_N hc] at heff
  rw [exercise_259_3 hc f hconc]
  obtain ⟨i, hi⟩ := hW
  constructor
  · rintro ⟨h, -⟩
    rw [← exercise_295_2_a_worker hc f hi]
    exact h i hi
  · intro h
    refine ⟨fun j hj => ?_, heff⟩
    rw [exercise_295_2_a_worker hc f hj]
    exact h

/-- The production function `f = (0, 1, 1, …)` of the examples below. -/
def prodF (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1

/-- `prodF` satisfies the book's assumptions: `f(0) = 0`, nondecreasing, concave increments. -/
theorem prodF_book : prodF 0 = 0 ∧ Monotone prodF ∧
    ∀ k, prodF (k + 2) - prodF (k + 1) ≤ prodF (k + 1) - prodF k := by
  refine ⟨rfl, fun a b hab => ?_, fun k => ?_⟩
  · unfold prodF
    split_ifs <;> first | omega | norm_num
  · simp only [prodF, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false,
      ↓reduceIte]
    split_ifs <;> norm_num

/-- The production economy with capitalist `0`, workers `{1, 2}` and `f = (0, 1, 1)`. -/
def prod295 : TUGame (Fin 3) :=
  prodGame 0 {1, 2} prodF

/-- The Shapley value of `prod295`: `φ_c = 2/3`, each worker `1/6`. -/
theorem prod295_shapley : shapley prod295 0 = 2 / 3 ∧ shapley prod295 1 = 1 / 6 ∧
    shapley prod295 2 = 1 / 6 := by
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := rfl
  have h0 : shapley prod295 0 = 2 / 3 := by
    rw [prod295, exercise_295_2_a_capitalist hc, hcard]
    simp [Finset.sum_range_succ, prodF]
    norm_num
  have hw : ∀ i ∈ ({1, 2} : Finset (Fin 3)), shapley prod295 i = 1 / 6 := by
    intro i hi
    rw [prod295, exercise_295_2_a_worker hc prodF hi, ← prod295, h0, hcard]
    norm_num [prodF]
  exact ⟨h0, hw 1 (by decide), hw 2 (by decide)⟩

/-- **Exercise 295.2(b)** (O&R, p. 295). The Shapley value need not be in the core: with two
workers and `f = (0, 1, 1)` (which meets all of the book's assumptions) each worker gets `1/6`,
while every core payoff gives the workers at most `f(2) − f(1) = 0`. -/
theorem exercise_295_2_b : shapley prod295 ∉ prod295.core := by
  intro h
  rw [prod295, exercise_259_3 (by decide) prodF prodF_book.2.2] at h
  have h1 := (h.1 1 (by decide)).2
  rw [← prod295, prod295_shapley.2.1] at h1
  norm_num [prodF] at h1

/-- With one worker the Shapley value is the nucleolus point of Exercise 289.1 on `N`:
both give the worker `(f(1) − f(0))/2` and the capitalist `(f(0) + f(1))/2`. -/
theorem shapley_eq_prodNucPoint_one {c i : U} (hci : c ≠ i) (f : ℕ → ℝ) :
    ∀ j ∈ (prodGame c {i} f).N, shapley (prodGame c {i} f) j = prodNucPoint c {i} f j := by
  have hc : c ∉ ({i} : Finset U) := by simpa using hci
  have h0 : shapley (prodGame c {i} f) c = (f 0 + f 1) / 2 := by
    rw [exercise_295_2_a_capitalist hc]
    simp [Finset.sum_range_succ]
    ring
  intro j hj
  rw [prodGame_N, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [h0]
    simp [prodNucPoint]
    ring
  · rw [exercise_295_2_a_worker hc f (Finset.mem_singleton_self j), h0]
    simp [prodNucPoint, Ne.symm hci]
    ring

/-- **Exercise 295.2(c)** (O&R, p. 295), contrast with the nucleolus (Exercise 289.1): with one
worker (and `f` concave, `f(0) ≤ f(1)`), every point of the nucleolus coincides with the Shapley
value on `N`. -/
theorem exercise_295_2_c_one {c i : U} (hci : c ≠ i) (f : ℕ → ℝ)
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f 0 ≤ f 1) :
    (nucleolus (prodGame c {i} f)).Nonempty ∧ ∀ y ∈ nucleolus (prodGame c {i} f),
      ∀ j ∈ (prodGame c {i} f).N, y j = shapley (prodGame c {i} f) j := by
  have hc : c ∉ ({i} : Finset U) := by simpa using hci
  have hm : f (({i} : Finset U).card - 1) ≤ f ({i} : Finset U).card := by
    simpa using hmono
  refine ⟨⟨_, (exercise_289_1 hc hconc hm).1⟩, fun y hy j hj => ?_⟩
  rw [exercise_289_1_unique hc hconc hm y hy j hj, shapley_eq_prodNucPoint_one hci f j hj]

/-- **Exercise 295.2(c)** (O&R, p. 295). With two workers and `f = (0, 1, 1)` the nucleolus gives
each worker `½[f(2) − f(1)] = 0`, while the Shapley value gives `1/6`. -/
theorem exercise_295_2_c_differ :
    (nucleolus prod295).Nonempty ∧
      ∀ y ∈ nucleolus prod295, y 1 = 0 ∧ y 1 ≠ shapley prod295 1 := by
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hm : prodF (({1, 2} : Finset (Fin 3)).card - 1) ≤ prodF ({1, 2} : Finset (Fin 3)).card :=
    prodF_book.2.1 (Nat.sub_le _ _)
  have h := exercise_289_1 hc prodF_book.2.2 hm
  refine ⟨⟨_, h.1⟩, fun y hy => ?_⟩
  have hy1 := h.2 y hy 1 (by decide)
  have hy0 : y 1 = 0 := by
    rw [hy1]
    norm_num [prodF]
  refine ⟨hy0, ?_⟩
  rw [hy0, prod295_shapley.2.1]
  norm_num

/-! ### Example 295.3: a majority game -/

/-- The seats in Example 295.3: party `0` (O&R's party 1) has `m − 1`, every other one. -/
def partyWeight (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i = 0 then (m : ℝ) - 1 else 1

/-- **Example 295.3** (O&R, p. 295). The weighted majority game on `m + 1` parties with weights
`(m − 1, 1, …, 1)` and quota `m`. -/
noncomputable def partyGame (m : ℕ) : TUGame (Fin (m + 1)) :=
  wmGame Finset.univ (partyWeight m) m

/-- The seats of a set of small parties are its size. -/
theorem partyWeight_sum {m : ℕ} {S : Finset (Fin (m + 1))} (hS : (0 : Fin (m + 1)) ∉ S) :
    ∑ i ∈ S, partyWeight m i = S.card := by
  rw [Finset.sum_congr rfl fun i hi => (show partyWeight m i = 1 by
    have : i ≠ 0 := fun h => hS (h ▸ hi)
    simp [partyWeight, this])]
  simp

/-- **Example 295.3** (O&R, p. 295), for sets: the large party's marginal contribution to a set
`S` of small parties is `0` if `S` is empty or contains all `m` of them, `1` otherwise. -/
theorem example_295_3_margContrib {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin (m + 1))}
    (hS : S ⊆ (partyGame m).N.erase 0) :
    margContrib (partyGame m) S 0 = if S.card = 0 ∨ S.card = m then 0 else 1 := by
  have hN : (partyGame m).N = Finset.univ := rfl
  rw [hN] at hS
  have h0S : (0 : Fin (m + 1)) ∉ S := fun h => by simpa using hS h
  have hk : S.card ≤ m := by
    have := Finset.card_le_card hS
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at this
  have hsum : ∑ i ∈ S, partyWeight m i = S.card := partyWeight_sum h0S
  have hsum' : ∑ i ∈ insert 0 S, partyWeight m i = (m : ℝ) - 1 + S.card := by
    rw [Finset.sum_insert h0S, hsum]
    simp [partyWeight]
  have e1 : ((insert 0 S).Nonempty ∧ (m : ℝ) ≤ (m : ℝ) - 1 + S.card) ↔ 1 ≤ S.card := by
    constructor
    · rintro ⟨-, h⟩
      have : (1 : ℝ) ≤ S.card := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast h
      exact ⟨Finset.insert_nonempty _ _, by linarith⟩
  have e2 : (S.Nonempty ∧ (m : ℝ) ≤ S.card) ↔ S.card = m := by
    constructor
    · rintro ⟨-, h⟩
      have : m ≤ S.card := by exact_mod_cast h
      omega
    · intro h
      exact ⟨Finset.card_pos.1 (by omega), by rw [h]⟩
  rw [margContrib, partyGame, wm_v, wm_v, hsum', hsum]
  simp only [e1, e2]
  split_ifs <;> first | omega | norm_num

/-- **Example 295.3** (O&R, p. 295). In every ordering the large party's marginal contribution is
`1`, except when it is first or last, where it is `0`. -/
theorem example_295_3_ordering {m : ℕ} (hm : 1 ≤ m) (R : Ordering (partyGame m).N) :
    margContrib (partyGame m) (predecessors R ⟨0, Finset.mem_univ 0⟩) 0 =
      if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m then 0
      else 1 := by
  rw [example_295_3_margContrib hm (predecessors_subset_erase R _), card_predecessors]

/-- **Example 295.3** (O&R, p. 295). The large party's Shapley value is `(m − 1)/(m + 1)`, for
every `m ≥ 1`. -/
theorem example_295_3 {m : ℕ} (hm : 1 ≤ m) :
    shapley (partyGame m) 0 = ((m : ℝ) - 1) / (m + 1) := by
  have hN : (partyGame m).N = Finset.univ := rfl
  rw [shapley_eq_avg_card _ (Finset.mem_univ 0) (fun k => if k = 0 ∨ k = m then 0 else 1)
    fun S hS => example_295_3_margContrib hm hS, hN, Finset.card_univ, Fintype.card_fin]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hs : ∑ k ∈ Finset.range (n + 1 + 1),
      (if k = 0 ∨ k = n + 1 then (0 : ℝ) else 1) = n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_congr rfl fun k hk => (show (if k + 1 = 0 ∨ k + 1 = n + 1 then (0 : ℝ) else 1)
        = 1 by
          have := Finset.mem_range.1 hk
          simp only [show ¬(k + 1 = 0 ∨ k + 1 = n + 1) by omega, ↓reduceIte])]
    simp
  rw [hs]
  push_cast
  ring

/-- **Example 295.3** (O&R, p. 295), the book's form `[(m + 1)! − 2 m!]/(m + 1)!`. -/
theorem example_295_3_book {m : ℕ} (hm : 1 ≤ m) :
    shapley (partyGame m) 0 =
      (((m + 1).factorial : ℝ) - 2 * m.factorial) / (m + 1).factorial := by
  rw [example_295_3 hm, Nat.factorial_succ]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Example 295.3** (O&R, p. 295). The large party is first or last in exactly `2 · m!` of the
`(m + 1)!` orderings. -/
theorem example_295_3_count {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun R : Ordering (partyGame m).N =>
      (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m).card =
        2 * m.factorial := by
  have hN : (partyGame m).N.card = m + 1 := by
    rw [show (partyGame m).N = Finset.univ from rfl, Finset.card_univ, Fintype.card_fin]
  have hfac : ((partyGame m).N.card.factorial : ℝ) = ((m + 1).factorial : ℝ) := by rw [hN]
  have h1 := definition_291_2 (partyGame m) (Finset.mem_univ 0)
  rw [example_295_3 hm, Finset.sum_congr rfl fun R _ => example_295_3_ordering hm R] at h1
  have h3 : ∀ R : Ordering (partyGame m).N,
      (if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m then (0 : ℝ)
        else 1) = 1 - if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨
          (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m then 1 else 0 := by
    intro R
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun R _ => h3 R, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_ordering, Finset.sum_boole, nsmul_eq_mul, mul_one, hfac] at h1
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.factorial_succ] at h1
  push_cast at h1
  field_simp at h1
  have key : ((Finset.univ.filter fun R : Ordering (partyGame m).N =>
      (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m).card : ℝ) =
        2 * m.factorial := by
    nlinarith
  exact_mod_cast key

/-- **Example 295.3** (O&R, p. 295). Each small party gets `(1 − φ₁)/m = 2/(m(m + 1))`: the small
parties are interchangeable and the value is efficient. -/
theorem example_295_3_small {m : ℕ} (hm : 1 ≤ m) {i : Fin (m + 1)} (hi : i ≠ 0) :
    shapley (partyGame m) i = 2 / (m * (m + 1)) := by
  have hN : (partyGame m).N = Finset.univ := rfl
  have h0e : (0 : Fin (m + 1)) ∉ Finset.univ.erase 0 := Finset.notMem_erase 0 _
  have hce : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have heq : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
      shapley (partyGame m) j = shapley (partyGame m) i := by
    intro j hj
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    exact proposition_293_1_sym _ (partyGame m) rfl j (Finset.mem_univ j) i (Finset.mem_univ i)
      (wmGame_interchangeable _ _ _ (by simp [partyWeight, hj0, hi]))
  have htot : ∑ j, partyWeight m j = (m : ℝ) - 1 + m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), partyWeight_sum h0e, hce]
    simp [partyWeight]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hvN : (partyGame m).v (partyGame m).N = 1 := by
    have hc : (Finset.univ : Finset (Fin (m + 1))).Nonempty ∧ (m : ℝ) ≤ ∑ j, partyWeight m j :=
      ⟨Finset.univ_nonempty, by rw [htot]; linarith⟩
    rw [hN, partyGame, wm_v]
    simp only [hc, and_self, ↓reduceIte]
  have heff := shapley_efficient (partyGame m)
  rw [hvN, hN, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_congr rfl heq,
    Finset.sum_const, hce, nsmul_eq_mul, example_295_3 hm] at heff
  field_simp at heff ⊢
  nlinarith

/-- For `m = 3` the game of Example 295.3 is project 14's "My aunt and I" game. -/
theorem partyGame_three : partyGame 3 = auntGame := by
  rw [← wmAunt_eq, partyGame]
  have hw : partyWeight 3 = auntWeight := by
    funext i
    fin_cases i <;> norm_num [partyWeight, auntWeight, auntWeightNat]
  rw [hw]
  norm_num

/-- **Example 295.3** (O&R, p. 295), `m = 3` ("My aunt and I"): `φ = (1/2, 1/6, 1/6, 1/6)`. -/
theorem example_295_3_aunt : shapley auntGame = ![1 / 2, 1 / 6, 1 / 6, 1 / 6] := by
  rw [← partyGame_three]
  funext i
  fin_cases i
  · change shapley (partyGame 3) 0 = 1 / 2
    rw [example_295_3 (by norm_num)]
    norm_num
  · change shapley (partyGame 3) 1 = 1 / 6
    rw [example_295_3_small (by norm_num) (by decide)]
    norm_num
  · change shapley (partyGame 3) 2 = 1 / 6
    rw [example_295_3_small (by norm_num) (by decide)]
    norm_num
  · change shapley (partyGame 3) 3 = 1 / 6
    rw [example_295_3_small (by norm_num) (by decide)]
    norm_num

/-! ### Exercise 295.5: convex games -/

/-- **Exercise 295.5** (O&R, p. 295). In a convex game (Exercise 260.4) the Shapley value is a
member of the core: through the relabelling bridges, O&R convexity gives MWG's
`IsConvexGame`, and MWG's Proposition 18.AA.1 applies. -/
theorem exercise_295_5 (G : TUGame U) (hG : G.IsConvex) : shapley G ∈ G.core := by
  rw [G.core_iff_mem_tuCore]
  have hpay : G.toMWGPayoff (shapley G) = MWG.WelfareBargaining.shapley G.toMWG :=
    funext fun k => shapley_labelEmb G k
  rw [hpay]
  let G' : TUGame (Fin G.N.card) := ⟨Finset.univ, G.toMWG, toMWG_empty G⟩
  have hG' : G'.IsConvex := by
    intro S T hS hT
    have h := hG _ _ ⟨hS.1.map, map_labelEmb_subset G.N S⟩ ⟨hT.1.map, map_labelEmb_subset G.N T⟩
    rw [← Finset.map_union, ← Finset.map_inter] at h
    exact h
  exact MWG.CoreFoundations.proposition_18_AA_1
    (TUGame.isConvexGame_of_isConvex (G := G') rfl hG') (toMWG_empty G)

end OR.ShapleyValue
