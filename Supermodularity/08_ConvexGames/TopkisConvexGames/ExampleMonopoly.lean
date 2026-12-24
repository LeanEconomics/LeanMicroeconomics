/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.CostFunctions
import TopkisConvexGames.CoreExtremePoints
import TopkisConvexGames.ShapleyValue

/-!
# Example: the cost game of a monopoly firm

Topkis, *Supermodularity and Complementarity*, Section 5.3.1 (pp. 238-239). A firm produces the
products `κ` for the consumers `ι` at the cost `c`; consumer `i` consumes the nonnegative vector
`x i`. The game is `f S = -c (∑ i ∈ S, x i)` (`monopolyGame`).

* `claim_5_3_revenues_core`: revenues `r` add up to the total cost, and no competing firm can serve
  a set of consumers at less than their revenue, exactly when `-r` is in the core.
* `theorem_5_3_1_a`: with weak cost complementarity and consumers of different products the game is
  convex. `theorem_5_3_1_a_disjoint_needed`: without different products it need not be.
* `theorem_5_3_1_b`: with cost complementarity the game is convex.
* `claim_5_3_greedy_prices`, `claim_5_3_supportable`: the construction behind Lemma 2.6.3. When
  consumer `j` buys the amount `x j` of product `j` only, every greedy payoff vector, divided by the
  amounts, is a vector of prices that supports the cost function at `x`.

The book leaves `c 0 = 0` implicit; without it `f ∅ = 0` fails and `f` is not a game. The
supermodularity of `f` does not need it (`monopolyGame_supermodular`).
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι κ : Type*}

/-! ### The game and the revenues -/

/-- The **game of the monopoly firm** (Topkis, p. 239): `f S = -c (∑ i ∈ S, x i)`. -/
def monopolyGame (c : (κ → ℝ) → ℝ) (x : ι → κ → ℝ) (S : Finset ι) : ℝ :=
  -c (∑ i ∈ S, x i)

/-- The revenues that the firm wants (Topkis, p. 239): they cover the cost of the total production,
and no set of consumers pays more than the cost of its own consumption. -/
structure IsStableRevenue [Fintype ι] (c : (κ → ℝ) → ℝ) (x : ι → κ → ℝ) (r : ι → ℝ) : Prop where
  total : ∑ i, r i = c (∑ i, x i)
  stable : ∀ S : Finset ι, ∑ i ∈ S, r i ≤ c (∑ i ∈ S, x i)

/-- **Topkis, p. 239**: the firm wants `-r` to be in the core of the game. -/
theorem claim_5_3_revenues_core [Fintype ι] (c : (κ → ℝ) → ℝ) (x : ι → κ → ℝ) (r : ι → ℝ) :
    IsStableRevenue c x r ↔ (fun i => -r i) ∈ core (monopolyGame c x) := by
  rw [mem_core]
  simp only [monopolyGame, Finset.sum_neg_distrib, neg_inj, neg_le_neg_iff]
  exact ⟨fun h => ⟨h.total, h.stable⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### Theorem 5.3.1 -/

/-- The consumption of the consumers in `S` in terms of `S ∩ T` and `S \ T`. -/
theorem consumption_split [DecidableEq ι] (x : ι → κ → ℝ) (S T : Finset ι) :
    ∑ i ∈ S, x i = ∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i :=
  (Finset.sum_inter_add_sum_sdiff S T x).symm

/-- The consumption of the consumers in `S ∪ T` in three parts. -/
theorem consumption_union [DecidableEq ι] (x : ι → κ → ℝ) (S T : Finset ι) :
    ∑ i ∈ S ∪ T, x i = ∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i + ∑ i ∈ T \ S, x i := by
  rw [← consumption_split, Finset.union_comm, ← Finset.sum_sdiff Finset.subset_union_right,
    Finset.union_sdiff_right, add_comm]

/-- Disjoint sets of consumers use different products when any two consumers do. -/
theorem consumption_disjoint {x : ι → κ → ℝ}
    (hd : ∀ i j, i ≠ j → x i ⊓ x j = 0) {S T : Finset ι} (hST : Disjoint S T) (k : κ)
    (h : 0 < (∑ i ∈ S, x i) k) : (∑ i ∈ T, x i) k = 0 := by
  rw [Finset.sum_apply] at h ⊢
  obtain ⟨i, hi, hik⟩ := Finset.exists_lt_of_sum_lt
    (show ∑ i ∈ S, (0 : ℝ) < ∑ i ∈ S, x i k by simpa using h)
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 : x i k ⊓ x j k = 0 :=
    congrFun (hd i j fun h2 => Finset.disjoint_left.1 hST hi (h2 ▸ hj)) k
  rcases le_total (x i k) (x j k) with h2 | h2
  · rw [inf_eq_left.2 h2] at h1; linarith
  · rwa [inf_eq_right.2 h2] at h1

/-- The identities in the proof of **Theorem 5.3.1** (Topkis, p. 239): when any two consumers use
different products, the consumptions of `S ∪ T` and `S ∩ T` are the componentwise maximum and
minimum of those of `S` and `T`. -/
theorem claim_5_3_consumption_lattice [DecidableEq ι] {x : ι → κ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i j, i ≠ j → x i ⊓ x j = 0) (S T : Finset ι) :
    (∑ i ∈ S, x i) ⊔ ∑ i ∈ T, x i = ∑ i ∈ S ∪ T, x i ∧
      (∑ i ∈ S, x i) ⊓ ∑ i ∈ T, x i = ∑ i ∈ S ∩ T, x i := by
  have h := claim_2_6_disjoint_support (y := ∑ i ∈ S \ T, x i) (z := ∑ i ∈ T \ S, x i)
    (Finset.sum_nonneg fun i _ => hx i) (Finset.sum_nonneg fun i _ => hx i)
    (consumption_disjoint hd disjoint_sdiff_sdiff)
  rw [consumption_union, consumption_split x S T, consumption_split x T S,
    Finset.inter_comm T S, ← add_sup, ← add_inf, h.1, h.2, add_zero, add_assoc]
  exact ⟨rfl, rfl⟩

/-- The function `f` of the monopoly firm is supermodular when inequality (2.6.1) holds for the
consumptions of disjoint sets of consumers. -/
theorem monopolyGame_supermodular [DecidableEq ι] {c : (κ → ℝ) → ℝ} {x : ι → κ → ℝ}
    (h : ∀ S T : Finset ι, c (∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i + ∑ i ∈ T \ S, x i) -
      c (∑ i ∈ S ∩ T, x i + ∑ i ∈ T \ S, x i) ≤
        c (∑ i ∈ S ∩ T, x i + ∑ i ∈ S \ T, x i) - c (∑ i ∈ S ∩ T, x i)) :
    SupermodularOn (monopolyGame c x) Set.univ := by
  intro S _ T _
  change -c (∑ i ∈ S, x i) + -c (∑ i ∈ T, x i) ≤
    -c (∑ i ∈ S ∪ T, x i) + -c (∑ i ∈ S ∩ T, x i)
  have h1 := h S T
  have h2 := consumption_split x T S
  rw [Finset.inter_comm T S] at h2
  rw [← consumption_union, ← consumption_split, ← h2] at h1
  linarith

/-- **Theorem 5.3.1(a)** (Topkis, p. 239, from Panzar and Willig): if any two consumers use
different products and the cost function exhibits weak cost complementarity, then the game is
convex. -/
theorem theorem_5_3_1_a [DecidableEq ι] {c : (κ → ℝ) → ℝ} {x : ι → κ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i j, i ≠ j → x i ⊓ x j = 0) (h : WeakCostComplementarity c) (h0 : c 0 = 0) :
    IsConvexGame (monopolyGame c x) where
  empty := by simp [monopolyGame, h0]
  supermodular := monopolyGame_supermodular fun _ _ =>
    h _ _ _ (Finset.sum_nonneg fun i _ => hx i) (Finset.sum_nonneg fun i _ => hx i)
      (Finset.sum_nonneg fun i _ => hx i) (consumption_disjoint hd disjoint_sdiff_sdiff)

/-- **Theorem 5.3.1(b)** (Topkis, p. 239): if the cost function exhibits cost complementarity, then
the game is convex. -/
theorem theorem_5_3_1_b [DecidableEq ι] {c : (κ → ℝ) → ℝ} {x : ι → κ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : CostComplementarity c) (h0 : c 0 = 0) : IsConvexGame (monopolyGame c x) where
  empty := by simp [monopolyGame, h0]
  supermodular := monopolyGame_supermodular fun _ _ =>
    h _ _ _ (Finset.sum_nonneg fun i _ => hx i) (Finset.sum_nonneg fun i _ => hx i)
      (Finset.sum_nonneg fun i _ => hx i)

/-- Consequence of Theorems 5.3.1 and 5.2.1: when the game is convex, charging each consumer the
additional cost of its consumption, in any order of the consumers, gives revenues that the firm
wants; so does the average of these charges over all orders. -/
theorem claim_5_3_stable_revenues [Fintype ι] [DecidableEq ι] {c : (κ → ℝ) → ℝ}
    {x : ι → κ → ℝ} (h : IsConvexGame (monopolyGame c x)) :
    (∀ π : Fin (Fintype.card ι) ≃ ι, IsStableRevenue c x fun i =>
      c (∑ k ∈ ahead π (π.symm i + 1), x k) - c (∑ k ∈ ahead π (π.symm i), x k)) ∧
      IsStableRevenue c x fun i => -shapley (monopolyGame c x) i := by
  refine ⟨fun π => (claim_5_3_revenues_core c x _).2 ?_,
    (claim_5_3_revenues_core c x _).2 (by simpa using theorem_5_2_1_c h)⟩
  convert theorem_5_2_1_a h π using 1
  funext i
  simp only [greedy, monopolyGame]
  ring

/-! ### Instances -/

/-- The cost function `x₀² + x₁²` exhibits weak cost complementarity, but not cost
complementarity. -/
theorem squareCost_weak : WeakCostComplementarity (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) ∧
    ¬ CostComplementarity fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2 := by
  constructor
  · intro x y z _ hy _ h
    have key : ∀ k, y k * z k = 0 := fun k => by
      rcases (Pi.le_def.1 hy k).eq_or_lt with h1 | h1
      · have h2 : y k = 0 := h1.symm
        rw [h2, zero_mul]
      · rw [h k h1, mul_zero]
    simp only [Pi.add_apply]
    nlinarith [key 0, key 1]
  · intro h
    have := h 0 1 1 le_rfl zero_le_one zero_le_one
    norm_num at this

/-- An instance of Theorem 5.3.1(a) for which part (b) does not apply: two consumers of one unit of
different products, and the cost `x₀² + x₁²`. -/
theorem theorem_5_3_1_a_instance : IsConvexGame (monopolyGame
    (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) fun i : Fin 2 => Pi.single i 1) := by
  refine theorem_5_3_1_a (fun i => Pi.single_nonneg.2 zero_le_one) (fun i j hij => ?_)
    squareCost_weak.1 (by simp)
  funext k
  by_cases h1 : k = i
  · subst h1; simp [hij]
  · simp [h1, Pi.single_apply]
    split_ifs <;> simp

/-- In Theorem 5.3.1(a) it is needed that the consumers use different products: with the cost
`x₀² + x₁²` and two consumers of the same product the game is not convex. -/
theorem theorem_5_3_1_a_disjoint_needed : ∃ (c : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ),
    WeakCostComplementarity c ∧ c 0 = 0 ∧ (∀ i, 0 ≤ x i) ∧ ¬ IsConvexGame (monopolyGame c x) := by
  refine ⟨_, fun _ => Pi.single 0 1, squareCost_weak.1, by simp,
    fun i => Pi.single_nonneg.2 zero_le_one, fun h => ?_⟩
  have h1 := (claim_5_1_convex_superadditive h).superadditive {0} {1} (by decide)
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}) = Finset.univ := by decide
  rw [h2] at h1
  simp [monopolyGame] at h1
  norm_num at h1

/-- An instance of Theorem 5.3.1(b) with consumers of the same products: the cost is
`min (x₀ + x₁) 1`, and each of three consumers uses half a unit of both products. -/
theorem theorem_5_3_1_b_instance : IsConvexGame (monopolyGame
    (fun x : Fin 2 → ℝ => min (x 0 + x 1) 1) fun _ : Fin 3 => fun _ => 1 / 2) :=
  theorem_5_3_1_b (fun _ _ => by norm_num) lemma_2_6_3_instance.1 (by simp)

/-! ### The greedy algorithm and supportable cost functions -/

/-- With cost complementarity and continuity, the additional cost per unit of a further product at
the vector `w` is at most the one at a smaller vector `v` and for a smaller amount. -/
theorem additional_cost_ratio_le [DecidableEq κ] {c : (κ → ℝ) → ℝ} (h : CostComplementarity c)
    (hc : ContinuousOn c {x | 0 ≤ x}) {v w : κ → ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) {k : κ}
    (hvk : v k = 0) (hwk : w k = 0) {t a : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    (c (Function.update w k a) - c w) / a * t ≤ c (Function.update v k t) - c v := by
  have ev : Function.update v k 0 = v := by rw [← hvk, Function.update_eq_self]
  rcases (ht.trans hta).eq_or_lt with ha | ha
  · have ht0 : t = 0 := le_antisymm (hta.trans ha.ge) ht
    rw [ht0, ev, mul_zero, sub_self]
  have h1 := h v (Pi.single k a) (w - v) hv (Pi.single_nonneg.2 ha.le) (sub_nonneg.2 hvw)
  have e1 : v + Pi.single k a + (w - v) = Function.update w k a := by
    funext l
    by_cases hl : l = k
    · subst hl; simp [hvk, hwk]
    · simp [hl]
  have e2 : v + Pi.single k a = Function.update v k a := by
    funext l
    by_cases hl : l = k
    · subst hl; simp [hvk]
    · simp [hl]
  rw [e1, e2, add_sub_cancel] at h1
  have h2 := (claim_2_6_costComplementarity_concave h hc hv k).2 (Set.mem_Ici.2 ha.le)
    (Set.mem_Ici.2 (le_refl (0 : ℝ))) (show 0 ≤ t / a from div_nonneg ht ha.le)
    (show 0 ≤ 1 - t / a from sub_nonneg.2 ((div_le_one ha).2 hta)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ ha.ne', ev] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / a from div_nonneg ht ha.le)
  have e : (c (Function.update w k a) - c w) / a * t =
      t / a * (c (Function.update w k a) - c w) := by ring
  rw [e]
  linarith

/-- The consumption of a set of consumers when consumer `k` buys `x k` of product `k` only. -/
theorem sum_single_eq_piecewise [DecidableEq κ] (x : κ → ℝ) (S : Finset κ) :
    ∑ k ∈ S, (Pi.single k (x k) : κ → ℝ) = S.piecewise x 0 := by
  funext l
  rw [Finset.sum_apply]
  by_cases hl : l ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hl, Finset.sum_eq_single_of_mem l hl
      fun k _ hk => Pi.single_eq_of_ne hk.symm _, Pi.single_eq_same]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hl]
    exact Finset.sum_eq_zero fun k hk => Pi.single_eq_of_ne (fun h => hl (by rwa [h])) _

/-- **Topkis, p. 239**: the construction of Sharkey and Telser with the greedy algorithm. Let
consumer `k` buy the amount `x k` of product `k` only. With cost complementarity, continuity and
`c 0 = 0`, every greedy payoff vector of the game gives, after a change of sign and division by the
amounts, prices at which the profit is zero at `x` and not positive at any smaller production
vector. -/
theorem claim_5_3_greedy_prices [Fintype κ] [DecidableEq κ] {c : (κ → ℝ) → ℝ}
    (h : CostComplementarity c) (hc : ContinuousOn c {x | 0 ≤ x}) (h0 : c 0 = 0) {x : κ → ℝ}
    (π : Fin (Fintype.card κ) ≃ κ) {p : κ → ℝ}
    (hp : ∀ k, p k = -greedy (monopolyGame c fun k => Pi.single k (x k)) π k / x k) :
    ∑ k, p k * x k = c x ∧ ∀ y : κ → ℝ, 0 ≤ y → y ≤ x → ∑ k, p k * y k ≤ c y := by
  set f := monopolyGame c fun k => Pi.single k (x k) with hf
  have hfS : ∀ S, f S = -c (S.piecewise x 0) := fun S => by
    rw [hf, monopolyGame, sum_single_eq_piecewise]
  have hg : ∀ k, -greedy f π k = c (Function.update ((ahead π (π.symm k)).piecewise x 0) k (x k)) -
      c ((ahead π (π.symm k)).piecewise x 0) := fun k => by
    rw [greedy_eq_marginal, hfS, hfS, Finset.piecewise_insert]
    ring
  constructor
  · have h1 : ∀ k, p k * x k = -greedy f π k := fun k => by
      rw [hp]
      by_cases hk : x k = 0
      · have h2 : ((ahead π (π.symm k)).piecewise x 0) k = 0 := by
          simp [Finset.piecewise, hk]
        rw [hg, hk, mul_zero]
        nth_rewrite 2 [← h2]
        rw [Function.update_eq_self, sub_self]
      · rw [div_mul_cancel₀ _ hk]
    simp only [h1, Finset.sum_neg_distrib, greedy_sum_univ, hfS]
    simp [h0]
  · intro y hy hyx
    have key : ∀ j ≤ Fintype.card κ,
        ∑ k ∈ ahead π j, p k * y k ≤ c ((ahead π j).piecewise y 0) := by
      intro j hj
      induction j with
      | zero =>
        rw [ahead_zero, Finset.piecewise_empty, h0, Finset.sum_empty]
      | succ j ih =>
        have h1 := ahead_succ π ⟨j, hj⟩
        have h2 := notMem_ahead π ⟨j, hj⟩
        simp only at h1 h2
        have h3 := ih (by omega)
        have h4 := additional_cost_ratio_le h hc (k := π ⟨j, hj⟩)
          (v := (ahead π j).piecewise y 0) (w := (ahead π j).piecewise x 0)
          (fun l => by
            by_cases hl : l ∈ ahead π j
            · simpa [hl] using hy l
            · simp [hl])
          (fun l => by
            by_cases hl : l ∈ ahead π j
            · simpa [hl] using hyx l
            · simp [hl])
          (by simp [h2]) (by simp [h2]) (hy (π ⟨j, hj⟩)) (hyx (π ⟨j, hj⟩))
        have h5 := hg (π ⟨j, hj⟩)
        rw [Equiv.symm_apply_apply] at h5
        simp only at h5
        rw [h1, Finset.sum_insert h2, Finset.piecewise_insert, hp, h5]
        linarith
    have := key _ le_rfl
    rw [ahead_card] at this
    simpa using this

/-- **Topkis, p. 239** (see Lemma 2.6.3): cost complementarity implies that the cost function is
supportable, by the greedy algorithm. Lemma 2.6.3 itself also covers `c 0 > 0`. -/
theorem claim_5_3_supportable [Fintype κ] {c : (κ → ℝ) → ℝ} (h : CostComplementarity c)
    (hc : ContinuousOn c {x | 0 ≤ x}) (h0 : c 0 = 0) : Supportable c := by
  classical
  exact fun x _ _ => ⟨_, claim_5_3_greedy_prices h hc h0 (Fintype.equivFin κ).symm
    fun _ => rfl⟩

end Topkis.ConvexGames
