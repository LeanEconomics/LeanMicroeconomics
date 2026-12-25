/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandTwoAgents
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Hylland's theorem for any number of agents

Börgers, Proposition 10.12 (p. 196), for a direct mechanism with finitely many agents and a finite
set of at least three candidates (`hylland_theorem`): a rule is dominant strategy
incentive-compatible and satisfies positive unanimity if and only if it is a random dictatorship.
Negative unanimity is a consequence (`hylland_negative_of_positive`).

The step from two agents to many does not use induction on the number of agents. If all members
of a group `S` report `u` and all other agents report `v`, the rule is one for two agents, so `S`
has a weight `A S` (`exists_groupWeight`). An agent who dislikes a candidate `x` much more than
all others makes `x` as unlikely as an agent can, so at every profile `x` has at least the
probability `A S` if `S` is the set of the agents who rank `x` first (`groupWeight_le`). The weights
are additive (`groupWeight_add`), so these lower bounds add up to one and are exact.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*} [DecidableEq I] [Fintype C] {φ : DecisionScheme I C}

/-- If all members of a group have the same utility function, a joint deviation of the group to
another common report does not raise their expected utility. -/
theorem group_dsic (hφ : HyllandDSIC φ) (S : Finset I) {w : I → StrictUtility C}
    {u : StrictUtility C} (hw : ∀ i ∈ S, w i = u) (u' : StrictUtility C) :
    lotteryUtility u.1 (φ fun i => if i ∈ S then u' else w i).1 ≤ lotteryUtility u.1 (φ w).1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    refine le_trans ?_ (ih fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have h1 := hφ i (fun j => if j ∈ S then u' else w j) u'
    simp only [hi, ↓reduceIte, hw i (Finset.mem_insert_self i S)] at h1
    convert h1 using 4
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]

/-- If the members of a group change to a report `v` that dislikes `x` much more than all other
candidates, the probability of `x` rises by at most a small amount. -/
theorem group_drop (hφ : HyllandDSIC φ) {v : StrictUtility C} {x : C} {ε : ℝ}
    (hv : ∀ p q : CandidateLottery C, lotteryUtility v.1 p.1 ≤ lotteryUtility v.1 q.1 →
      q.1 x ≤ p.1 x + 2 * ε) (S : Finset I) (w : I → StrictUtility C) :
    (φ fun i => if i ∈ S then v else w i).1 x ≤ (φ w).1 x + S.card * (2 * ε) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h1 := hφ i (fun j => if j ∈ insert i S then v else w j) (w i)
    have h2 : Function.update (fun j => if j ∈ insert i S then v else w j) i (w i) =
        fun j => if j ∈ S then v else w j := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · simp [hj]
    rw [h2] at h1
    simp only [Finset.mem_insert_self, ↓reduceIte] at h1
    have h3 := hv _ _ h1
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    linarith

/-- The number `A S` is the weight of the group `S` at profiles in which all members of `S` have
the same utility function, and so have all other agents. -/
def IsGroupWeight [DecidableEq C] (φ : DecisionScheme I C) (A : Finset I → ℝ) : Prop :=
  ∀ (S : Finset I) (u v : StrictUtility C) (a b : C), IsBestCandidate u.1 a →
    IsBestCandidate v.1 b → (φ fun i => if i ∈ S then u else v).1 = pairLottery a b (A S)

/-- Every group has a weight, by the theorem for two agents. -/
theorem exists_groupWeight [Finite I] [DecidableEq C] (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) (hC : 3 ≤ Fintype.card C) :
    ∃ A : Finset I → ℝ, (∀ S, 0 ≤ A S) ∧ IsGroupWeight φ A := by
  have h : ∀ S : Finset I, ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ (u v : StrictUtility C) (a b : C),
      IsBestCandidate u.1 a → IsBestCandidate v.1 b →
      (φ fun i => if i ∈ S then u else v).1 = pairLottery a b α := by
    intro S
    have := Fintype.ofFinite I
    refine hylland_two_agents (ψ := fun u v => φ fun i => if i ∈ S then u else v)
      ⟨fun u v u' => ?_, fun u v v' => ?_, fun u v x hu hv => ?_⟩ hC
    · have h1 := group_dsic hφ S (w := fun i => if i ∈ S then u else v) (u := u)
        (fun i hi => by simp [hi]) u'
      convert h1 using 4
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    · have h1 := group_dsic hφ Sᶜ (w := fun i => if i ∈ S then u else v) (u := v)
        (fun i hi => by simp [Finset.mem_compl.1 hi]) v'
      convert h1 using 4
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    · refine hU _ x fun i => ?_
      by_cases hi : i ∈ S
      · simpa only [hi, ↓reduceIte] using hu
      · simpa only [hi, ↓reduceIte] using hv
  choose A h0 _ h2 using h
  exact ⟨A, h0, h2⟩

/-- If the members of `S` all rank `x` first, with possibly different utility functions, and the
other agents all report `v`, the lottery is still the one given by the weight of `S`. -/
theorem group_tops [DecidableEq C] (hφ : HyllandDSIC φ) {A : Finset I → ℝ}
    (hA : IsGroupWeight φ A) {S : Finset I} {w : I → StrictUtility C} {v : StrictUtility C}
    {x b : C} (hxb : x ≠ b) (hw : ∀ i ∈ S, IsBestCandidate (w i).1 x) (hv : IsBestCandidate v.1 b) :
    (φ fun i => if i ∈ S then w i else v).1 = pairLottery x b (A S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · have h2 := hA ∅ (nearPair x b 1) v x b (nearPair_best hxb 1) hv
    simpa using h2
  have key : ∀ T : Finset I, T ⊆ S →
      (φ fun i => if i ∈ T then w i else if i ∈ S then w i₀ else v).1 =
        pairLottery x b (A S) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa using hA S (w i₀) v x b (hw i₀ hi₀) hv
    | insert i T hi ih =>
      intro hT
      have hiS : i ∈ S := hT (Finset.mem_insert_self i T)
      have h1 := ih fun j hj => hT (Finset.mem_insert_of_mem hj)
      set Q : I → StrictUtility C :=
        fun j => if j ∈ insert i T then w j else if j ∈ S then w i₀ else v with hQ
      have hQi : Q i = w i := by simp [hQ]
      have hup : Function.update Q i (w i₀) =
          fun j => if j ∈ T then w j else if j ∈ S then w i₀ else v := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [hi, hiS]
        · simp [hQ, hj]
      refine pairLottery_unique (w i).2 hxb (hw i hiS) ?_ ?_
      · refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧ (S.card : ℝ) * (2 * ε) ≤ δ := by
          have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
          refine ⟨min (1 / 2) (δ / (2 * (S.card + 1))), lt_min (by norm_num) (by positivity),
            (min_le_left _ _).trans_lt (by norm_num), ?_⟩
          have h2 : min (1 / 2) (δ / (2 * (S.card + 1))) * (2 * ((S.card : ℝ) + 1)) ≤ δ :=
            (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
          have h3 : 0 < min (1 / 2) (δ / (2 * ((S.card : ℝ) + 1))) :=
            lt_min (by norm_num) (by positivity)
          linarith
        obtain ⟨z, hz, hzb⟩ := exists_nearWorst hxb hε hε1
        have h2 := group_drop hφ hzb S Q
        have h3 : (fun j => if j ∈ S then z else Q j) = fun j => if j ∈ S then z else v := by
          funext j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
          · have : j ∉ insert i T := fun h => hj (hT h)
            simp only [hQ, hj, this, ↓reduceIte]
        rw [h3, hA S z v x b hz hv, pairLottery_right hxb] at h2
        linarith
      · have h2 := hφ i Q (w i₀)
        rw [hup, h1, hQi, pairLottery_utility] at h2
        exact h2
  have h1 := key S subset_rfl
  convert h1 using 3
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- At every profile a candidate has at least the probability given by the weight of a group
whose members all rank it first. -/
theorem groupWeight_le [Finite I] [Nontrivial C] [DecidableEq C] (hφ : HyllandDSIC φ)
    {A : Finset I → ℝ} (hA : IsGroupWeight φ A) {S : Finset I} {w : I → StrictUtility C} {x : C}
    (hw : ∀ i ∈ S, IsBestCandidate (w i).1 x) : A S ≤ (φ w).1 x := by
  have := Fintype.ofFinite I
  obtain ⟨b, hb⟩ := exists_ne x
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧ (Sᶜ.card : ℝ) * (2 * ε) ≤ δ := by
    have hc : (0 : ℝ) ≤ Sᶜ.card := Nat.cast_nonneg _
    refine ⟨min (1 / 2) (δ / (2 * (Sᶜ.card + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h2 : min (1 / 2) (δ / (2 * (Sᶜ.card + 1))) * (2 * ((Sᶜ.card : ℝ) + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : 0 < min (1 / 2) (δ / (2 * ((Sᶜ.card : ℝ) + 1))) :=
      lt_min (by norm_num) (by positivity)
    linarith
  obtain ⟨z, hz, hzb⟩ := exists_nearWorst hb hε hε1
  have h2 := group_drop hφ hzb Sᶜ w
  have h3 : (fun j => if j ∈ Sᶜ then z else w j) = fun j => if j ∈ S then w j else z := by
    funext j
    by_cases hj : j ∈ S <;> simp [hj]
  rw [h3, group_tops hφ hA hb.symm hw hz, pairLottery_left hb.symm] at h2
  linarith

omit [DecidableEq I] in
/-- The arithmetic of a deviation: the values `1 + ε` at `x`, `1` at `z`, the lottery
`pairLottery y z α` can be secured, and `y` has at least the probability `α`. Then all candidates
other than `x` and `z` together have at most the probability `α + ε`. -/
theorem imitation_bound [DecidableEq C] {x y z : C} (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z)
    {ε α : ℝ} (hε : 0 < ε) {P Q : CandidateLottery C} (hQ : Q.1 = pairLottery y z α)
    (hα : α ≤ P.1 y)
    (h : lotteryUtility (nearPair x z ε).1 Q.1 ≤ lotteryUtility (nearPair x z ε).1 P.1) :
    1 - P.1 x - P.1 z ≤ α + ε := by
  rw [nearPair_val x z hε, hQ, pairLottery_utility, nearPair_utility hxz, nearPairFun_right hxz,
    nearPairFun_other hyx hyz] at h
  have h1 := pairLoss_ge hxz hyx hyz P
  have h2 := baseUtility_neg y
  have h3 : ε * P.1 x ≤ ε := by nlinarith [lottery_le_one P x]
  nlinarith

/-- The weights are additive: for three groups that partition the agents they add up to one. -/
theorem groupWeight_add [Fintype I] [DecidableEq C] (hφ : HyllandDSIC φ) {A : Finset I → ℝ}
    (hA : IsGroupWeight φ A) {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {S T : Finset I} (hST : Disjoint S T) : A S + A T + A (S ∪ T)ᶜ = 1 := by
  have : Nontrivial C := ⟨x, y, hxy⟩
  have hTS : ∀ i ∈ T, i ∉ S := fun i hT hS => Finset.disjoint_left.1 hST hS hT
  have main : ∀ ε, 0 < ε → A S + A T + A (S ∪ T)ᶜ ≤ 1 ∧
      1 ≤ A S + A T + A (S ∪ T)ᶜ + 3 * ε := by
    intro ε hε
    set w : I → StrictUtility C := fun i =>
      if i ∈ S then nearPair x z ε else if i ∈ T then nearPair y x ε else nearPair z y ε with hw
    have hwS : ∀ i ∈ S, w i = nearPair x z ε := fun i hi => by simp only [hw, hi, ↓reduceIte]
    have hwT : ∀ i ∈ T, w i = nearPair y x ε := fun i hi => by
      simp only [hw, hTS i hi, hi, ↓reduceIte]
    have hwW : ∀ i ∈ (S ∪ T)ᶜ, w i = nearPair z y ε := fun i hi => by
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi
      simp only [hw, hi.1, hi.2, ↓reduceIte]
    have h1 : A S ≤ (φ w).1 x := groupWeight_le hφ hA fun i hi => by
      rw [hwS i hi]
      exact nearPair_best hxz ε
    have h2 : A T ≤ (φ w).1 y := groupWeight_le hφ hA fun i hi => by
      rw [hwT i hi]
      exact nearPair_best hxy.symm ε
    have h3 : A (S ∪ T)ᶜ ≤ (φ w).1 z := groupWeight_le hφ hA fun i hi => by
      rw [hwW i hi]
      exact nearPair_best hyz.symm ε
    have h4 : (φ w).1 x + (φ w).1 y + (φ w).1 z ≤ 1 := by
      have h5 := Finset.sum_le_univ_sum_of_nonneg (s := {x, y, z}) (lottery_nonneg (φ w))
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, lottery_sum] at h5
      linarith
    have g1 := group_dsic hφ S hwS (nearPair z y ε)
    have g2 := group_dsic hφ T hwT (nearPair x z ε)
    have g3 := group_dsic hφ (S ∪ T)ᶜ hwW (nearPair y x ε)
    have e1 : (fun i => if i ∈ S then nearPair z y ε else w i) =
        fun i => if i ∈ T then nearPair y x ε else nearPair z y ε := by
      funext i
      by_cases hi : i ∈ S
      · have : i ∉ T := fun h => hTS i h hi
        simp only [hi, this, ↓reduceIte]
      · simp only [hw, hi, ↓reduceIte]
    have e2 : (fun i => if i ∈ T then nearPair x z ε else w i) =
        fun i => if i ∈ (S ∪ T)ᶜ then nearPair z y ε else nearPair x z ε := by
      funext i
      by_cases hi : i ∈ S <;> by_cases hi' : i ∈ T <;> simp [hw, hi, hi']
    have e3 : (fun i => if i ∈ (S ∪ T)ᶜ then nearPair y x ε else w i) =
        fun i => if i ∈ S then nearPair x z ε else nearPair y x ε := by
      funext i
      by_cases hi : i ∈ S <;> by_cases hi' : i ∈ T <;> simp [hw, hi, hi']
    have k1 := imitation_bound hxz hxy.symm hyz hε
      (hA T _ _ y z (nearPair_best hxy.symm ε) (nearPair_best hyz.symm ε)) h2 (e1 ▸ g1)
    have k2 := imitation_bound hxy.symm hyz.symm hxz.symm hε
      (hA (S ∪ T)ᶜ _ _ z x (nearPair_best hyz.symm ε) (nearPair_best hxz ε)) h3 (e2 ▸ g2)
    have k3 := imitation_bound hyz.symm hxz hxy hε
      (hA S _ _ x y (nearPair_best hxz ε) (nearPair_best hxy.symm ε)) h1 (e3 ▸ g3)
    exact ⟨by linarith, by linarith⟩
  refine le_antisymm (main 1 one_pos).1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  have := (main (δ / 3) (by positivity)).2
  linarith

/-- **Hylland's theorem** (Hylland 1980; Börgers, Proposition 10.12, p. 196, and p. 151), direct
form. Finitely many agents report von Neumann-Morgenstern utility functions without ties on a
finite set of at least three candidates. A rule that is dominant strategy incentive-compatible and
satisfies positive unanimity is a random dictatorship. -/
theorem hylland_theorem [Fintype I] (hC : 3 ≤ Fintype.card C) (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) : IsRandomDictatorship φ := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_groupWeight hφ hU hC
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.1 hC
  have : Nontrivial C := ⟨x, y, hxy⟩
  have hempty : A ∅ = 0 := by
    have h1 := hA ∅ (nearPair x y 1) (nearPair y x 1) x y (nearPair_best hxy 1)
      (nearPair_best hxy.symm 1)
    have h2 := hU (fun i => if i ∈ (∅ : Finset I) then nearPair x y 1 else nearPair y x 1) y
      fun i => by simpa using nearPair_best hxy.symm 1
    rw [h1, pairLottery_right hxy] at h2
    linarith
  have hadd : ∀ S T : Finset I, Disjoint S T → A (S ∪ T) = A S + A T := by
    intro S T hST
    have h1 := groupWeight_add hφ hA hxy hxz hyz hST
    have h2 := groupWeight_add hφ hA hxy hxz hyz (Finset.disjoint_empty_right (S ∪ T))
    rw [Finset.union_empty, hempty] at h2
    linarith
  have hsum : ∀ S : Finset I, A S = ∑ i ∈ S, A {i} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hempty
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, ← ih, Finset.insert_eq,
        hadd _ _ (Finset.disjoint_singleton_left.2 hi)]
  have huniv : ∑ i, A {i} = 1 := by
    rw [← hsum]
    have h2 := groupWeight_add hφ hA hxy hxz hyz
      (Finset.disjoint_empty_right (Finset.univ : Finset I))
    rwa [Finset.union_empty, Finset.compl_univ, hempty, add_zero, add_zero] at h2
  refine ⟨fun i => A {i}, fun i => hA0 _, huniv, fun u => ?_⟩
  have hle : ∀ c ∈ Finset.univ, dictatorshipProb (fun i => A {i}) (fun i => (u i).1) c ≤
      (φ u).1 c := by
    intro c _
    have h1 := groupWeight_le hφ hA (S := {i | IsBestCandidate (u i).1 c}) (w := u) (x := c)
      fun i hi => (Finset.mem_filter.1 hi).2
    rwa [hsum, Finset.sum_filter] at h1
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by
    rw [lottery_sum, dictatorshipProb_sum huniv])
  exact fun c => (heq c (Finset.mem_univ c)).symm

end Borgers.RobertsHylland
