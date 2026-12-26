/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import TopkisConvexGames.CoreGreedy

/-!
# The Shapley value

Topkis, *Supermodularity and Complementarity*, Section 5.1 (p. 210) and Theorem 5.2.1(c) (p. 211).

* `IsShapleyRule 𝒢 φ`: the axioms of symmetry, efficiency (with the null player property) and
  aggregation for a payoff rule `φ` on a class `𝒢` of games.
* `shapley_isShapleyRule`, `averageGreedy_isShapleyRule`: the Shapley value and the average of the
  greedy payoff vectors satisfy the axioms on every class of functions with `f ∅ = 0`.
* `shapleyRule_unique`: uniqueness on a class that is closed under sums and contains the nonnegative
  multiples of the unanimity games. So the axioms determine the value on the class of all
  cooperative games (`claim_5_1_shapley_unique`), and also on the class of convex games
  (`claim_5_1_shapley_unique_convex`).
* `claim_5_1_shapley_average`: the Shapley value is the average of the `n!` greedy payoff vectors.
* `claim_5_1_shapley_weights`: it is a weighted average of the marginal values.
* `theorem_5_2_1_c`: for a convex game it is in the core.
* `claim_5_1_shapley_not_in_core`: a cooperative game with a nonempty core that does not contain the
  Shapley value.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The axioms -/

/-- The axioms of Shapley (Topkis, p. 210) for a rule `φ` that assigns a payoff vector to each game
of a class `𝒢`. Symmetry: renaming the players by `σ` renames the payoffs. Efficiency: the payoffs
add up to `f N`, and a player who never contributes receives `0`. Aggregation: the payoffs of a sum
of games are the sums of the payoffs. -/
structure IsShapleyRule (𝒢 : Set (Finset ι → ℝ)) (φ : (Finset ι → ℝ) → ι → ℝ) : Prop where
  symmetry : ∀ f ∈ 𝒢, ∀ (σ : Equiv.Perm ι) (i : ι),
    φ (fun S => f (S.map σ.toEmbedding)) i = φ f (σ i)
  efficiency : ∀ f ∈ 𝒢, ∑ i, φ f i = f Finset.univ
  null : ∀ f ∈ 𝒢, ∀ i : ι, (∀ S : Finset ι, i ∉ S → f (insert i S) = f S) → φ f i = 0
  aggregation : ∀ f ∈ 𝒢, ∀ g ∈ 𝒢, ∀ i : ι, φ (fun S => f S + g S) i = φ f i + φ g i

/-! ### The formula -/

/-- The weight of a coalition of size `s` in the Shapley value of a game with `n` players. -/
noncomputable def shapleyWeight (n s : ℕ) : ℝ :=
  ((s.factorial * (n - s - 1).factorial : ℕ) : ℝ) / n.factorial

/-- The Shapley value with the weights `shapleyWeight`. -/
theorem shapley_eq (f : Finset ι → ℝ) (i : ι) : shapley f i =
    ∑ S ∈ (Finset.univ.erase i).powerset,
      shapleyWeight (Fintype.card ι) S.card * (f (insert i S) - f S) := rfl

/-- The coalitions without player `i`. -/
theorem mem_powerset_erase {i : ι} {S : Finset ι} :
    S ∈ (Finset.univ.erase i).powerset ↔ i ∉ S := by
  rw [Finset.mem_powerset, Finset.subset_erase]
  simp

/-- The payoffs of the Shapley value add up to `f N - f ∅`. -/
theorem shapley_sum (f : Finset ι → ℝ) : ∑ i, shapley f i = f Finset.univ - f ∅ := by
  set n := Fintype.card ι with hn
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  let c : ℕ → ℝ := fun t => ((t.factorial * (n - t).factorial : ℕ) : ℝ) / n.factorial
  have hpow : ∀ i : ι, (Finset.univ.erase i).powerset =
      Finset.univ.filter fun S : Finset ι => i ∉ S := fun i => by
    ext S; rw [mem_powerset_erase]; simp
  have h1 : ∀ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset,
      shapleyWeight n S.card * f (insert i S) =
      ∑ T : Finset ι, if i ∈ T then shapleyWeight n (T.card - 1) * f T else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun S _ => insert i S) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro T _; rw [mem_powerset_erase]; simp
    · intro S hS; exact Finset.erase_insert (mem_powerset_erase.1 hS)
    · intro T hT; exact Finset.insert_erase (Finset.mem_filter.1 hT).2
    · intro S hS
      rw [Finset.card_insert_of_notMem (mem_powerset_erase.1 hS), Nat.add_sub_cancel]
  have h2 : ∀ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight n S.card * f S =
      ∑ T : Finset ι, if i ∉ T then shapleyWeight n T.card * f T else 0 := by
    intro i
    rw [← Finset.sum_filter, hpow]
  have h3 : ∀ T : Finset ι, (∑ i, if i ∈ T then shapleyWeight n (T.card - 1) * f T else 0) =
      if T = ∅ then 0 else c T.card * f T := by
    intro T
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hT
    · simp [hT]
    · obtain ⟨t, ht⟩ : ∃ t, T.card = t + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 (Finset.nonempty_of_ne_empty hT))).symm⟩
      have e : n - t - 1 = n - (t + 1) := by omega
      simp only [c, shapleyWeight, ht, Nat.add_sub_cancel, Nat.factorial_succ, e]
      push_cast
      ring
  have h4 : ∀ T : Finset ι, (∑ i, if i ∉ T then shapleyWeight n T.card * f T else 0) =
      if T = Finset.univ then 0 else c T.card * f T := by
    intro T
    have e : (Finset.univ.filter fun i => i ∉ T) = Tᶜ := by ext i; simp
    rw [← Finset.sum_filter, e, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, ← hn]
    split_ifs with hT
    · simp [hT, ← hn]
    · have hlt : T.card < n := by
        rw [hn, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hT)
      obtain ⟨t, ht⟩ : ∃ t, n - T.card = t + 1 := ⟨n - T.card - 1, by omega⟩
      simp only [c, shapleyWeight, ht, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      ring
  simp only [shapley_eq, ← hn, mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (i : ι) (T : Finset ι) =>
    if i ∉ T then shapleyWeight n T.card * f T else 0)]
  simp only [h3, h4]
  rw [← Finset.sum_sub_distrib]
  have h5 : ∀ T : Finset ι, ((if T = ∅ then 0 else c T.card * f T) -
      if T = Finset.univ then 0 else c T.card * f T) =
      (if T = Finset.univ then c T.card * f T else 0) -
        if T = ∅ then c T.card * f T else 0 := by
    intro T; split_ifs <;> ring
  simp only [h5, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have c1 : c (Finset.univ : Finset ι).card = 1 := by
    simp only [c, Finset.card_univ, ← hn, Nat.sub_self, Nat.factorial_zero, mul_one]
    exact div_self hf
  have c2 : c (∅ : Finset ι).card = 1 := by
    simp only [c, Finset.card_empty, Nat.sub_zero, Nat.factorial_zero, one_mul]
    exact div_self hf
  rw [c1, c2, one_mul, one_mul]

/-- **Topkis, p. 210**: the Shapley value satisfies the axioms, on every class of functions with
`f ∅ = 0`. -/
theorem shapley_isShapleyRule {𝒢 : Set (Finset ι → ℝ)} (h0 : ∀ f ∈ 𝒢, f ∅ = 0) :
    IsShapleyRule 𝒢 shapley where
  symmetry f _ σ i := by
    rw [shapley_eq, shapley_eq]
    refine Finset.sum_bij' (fun S _ => S.map σ.toEmbedding)
      (fun T _ => T.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powerset_erase] at hS ⊢
      simpa using hS
    · intro T hT
      rw [mem_powerset_erase] at hT ⊢
      simpa [Finset.mem_map_equiv] using hT
    · intro S _; ext x; simp [Finset.mem_map_equiv]
    · intro T _; ext x; simp [Finset.mem_map_equiv]
    · intro S _
      simp [Finset.map_insert]
  efficiency f hf := by rw [shapley_sum, h0 f hf, sub_zero]
  null f _ i hi := by
    rw [shapley_eq]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hi S (mem_powerset_erase.1 hS), sub_self, mul_zero]
  aggregation f _ g _ i := by
    simp only [shapley_eq]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring

/-! ### The average of the greedy payoff vectors -/

omit [DecidableEq ι] in
/-- The average of the greedy payoff vectors over all permutations of the players. -/
noncomputable def averageGreedy (f : Finset ι → ℝ) (i : ι) : ℝ := by
  classical
  exact 1 / ((Fintype.card ι).factorial : ℝ) *
    ∑ π : Fin (Fintype.card ι) ≃ ι, greedy f π i

/-- `averageGreedy` with the decidable equality at hand. -/
theorem averageGreedy_eq (f : Finset ι → ℝ) (i : ι) : averageGreedy f i =
    1 / ((Fintype.card ι).factorial : ℝ) *
      ∑ π : Fin (Fintype.card ι) ≃ ι, greedy f π i := by
  rw [averageGreedy]

/-- There are `n!` permutations of the players (Topkis, p. 210). -/
theorem claim_5_1_card_permutations :
    Fintype.card (Fin (Fintype.card ι) ≃ ι) = (Fintype.card ι).factorial := by
  rw [Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin]

omit [DecidableEq ι] in
/-- The first players after renaming. -/
theorem ahead_trans (π : Fin (Fintype.card ι) ≃ ι) (σ : Equiv.Perm ι) (j : ℕ) :
    ahead (π.trans σ) j = (ahead π j).map σ.toEmbedding := by
  ext i
  rw [mem_ahead, Finset.mem_map_equiv, mem_ahead]
  rfl

/-- The average of the greedy payoff vectors satisfies the axioms, on every class of functions with
`f ∅ = 0`. -/
theorem averageGreedy_isShapleyRule {𝒢 : Set (Finset ι → ℝ)} (h0 : ∀ f ∈ 𝒢, f ∅ = 0) :
    IsShapleyRule 𝒢 averageGreedy where
  symmetry f _ σ i := by
    rw [averageGreedy_eq, averageGreedy_eq]
    congr 1
    refine Fintype.sum_equiv ⟨fun π => π.trans σ, fun π => π.trans σ.symm, fun π => by
      ext; simp, fun π => by ext; simp⟩ _ _ fun π => ?_
    simp [greedy, ahead_trans]
  efficiency f hf := by
    simp only [averageGreedy_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [greedy_sum_univ, h0 f hf, sub_zero, Finset.sum_const, Finset.card_univ,
      claim_5_1_card_permutations, nsmul_eq_mul]
    rw [← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  null f _ i hi := by
    rw [averageGreedy_eq, Finset.sum_eq_zero, mul_zero]
    intro π _
    rw [greedy_eq_marginal, hi _ (by simp [mem_ahead]), sub_self]
  aggregation f _ g _ i := by
    simp only [averageGreedy_eq, greedy_add, Finset.sum_add_distrib, mul_add]

/-! ### Uniqueness -/

omit [Fintype ι] in
/-- A coalition of the size of `R` contains `R` only if it is `R`. -/
theorem unanimityGame_of_card_le {R S : Finset ι} (h : S.card ≤ R.card) :
    unanimityGame R S = if R = S then 1 else 0 := by
  rw [unanimityGame]
  exact if_congr ⟨fun h' => Finset.eq_of_subset_of_card_le h' h, fun h' => h' ▸ subset_rfl⟩ rfl rfl

/-- Every function with `f ∅ = 0` is a linear combination of unanimity games of nonempty
coalitions. -/
theorem exists_unanimity_combination {f : Finset ι → ℝ} (h0 : f ∅ = 0) :
    ∃ d : Finset ι → ℝ, ∀ S,
      f S = ∑ R ∈ Finset.univ.filter Finset.Nonempty, d R * unanimityGame R S := by
  have key : ∀ m k : ℕ, m + k = Fintype.card ι + 1 → 1 ≤ k → ∀ f : Finset ι → ℝ,
      (∀ S : Finset ι, S.card < k → f S = 0) → ∃ d : Finset ι → ℝ, ∀ S,
        f S = ∑ R ∈ Finset.univ.filter Finset.Nonempty, d R * unanimityGame R S := by
    intro m
    induction m with
    | zero =>
      intro k hk _ f hf
      refine ⟨fun _ => 0, fun S => ?_⟩
      rw [hf S (by have := Finset.card_le_univ S; omega)]
      simp
    | succ m ih =>
      intro k hk hk1 f hf
      obtain ⟨d, hd⟩ := ih (k + 1) (by omega) (by omega)
        (fun S => f S - ∑ R ∈ Finset.univ.filter Finset.Nonempty,
          (if R.card = k then f R else 0) * unanimityGame R S) (by
        intro S hS
        rcases Nat.lt_succ_iff_lt_or_eq.1 hS with hS | hS
        · rw [hf S hS, Finset.sum_eq_zero, sub_zero]
          intro R _
          split_ifs with hR
          · rw [unanimityGame_of_card_le (by omega)]
            have : R ≠ S := fun e => by rw [e] at hR; omega
            simp [this]
          · rw [zero_mul]
        · have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
          rw [Finset.sum_eq_single S]
          · simp [hS, unanimityGame]
          · intro R _ hRS
            split_ifs with hR
            · rw [unanimityGame_of_card_le (by omega)]
              simp [hRS]
            · rw [zero_mul]
          · intro h
            exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ S, hSne⟩) h)
      refine ⟨fun R => d R + if R.card = k then f R else 0, fun S => ?_⟩
      have := hd S
      simp only [add_mul, Finset.sum_add_distrib]
      linarith
  refine key (Fintype.card ι) 1 rfl le_rfl f fun S hS => ?_
  rw [Finset.card_eq_zero.1 (by omega : S.card = 0), h0]

/-- The axioms determine the payoffs in a multiple of a unanimity game: the members of the
coalition share equally. -/
theorem shapleyRule_unanimity {𝒢 : Set (Finset ι → ℝ)} {φ : (Finset ι → ℝ) → ι → ℝ}
    (h : IsShapleyRule 𝒢 φ) {R : Finset ι} {c : ℝ}
    (hg : (fun S => c * unanimityGame R S) ∈ 𝒢) (i : ι) :
    φ (fun S => c * unanimityGame R S) i = if i ∈ R then c / R.card else 0 := by
  have hnull : ∀ j ∉ R, φ (fun S => c * unanimityGame R S) j = 0 := fun j hj => by
    refine h.null _ hg j fun S _ => ?_
    simp only [unanimityGame, Finset.subset_insert_iff_of_notMem hj]
  have hsym : ∀ j ∈ R, ∀ k ∈ R, φ (fun S => c * unanimityGame R S) j =
      φ (fun S => c * unanimityGame R S) k := fun j hj k hk => by
    have h1 := h.symmetry _ hg (Equiv.swap j k) j
    rw [Equiv.swap_apply_left] at h1
    rw [← h1]
    congr 1
    funext S
    have hR : ∀ x ∈ R, Equiv.swap j k x ∈ R := fun x hx => by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    have : R ⊆ S.map (Equiv.swap j k).toEmbedding ↔ R ⊆ S := by
      constructor
      · intro hs x hx
        have := hs (hR x hx)
        rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      · intro hs x hx
        rw [Finset.mem_map_equiv, Equiv.symm_swap]
        exact hs (hR x hx)
    simp only [unanimityGame, this]
  split_ifs with hi
  · have h1 := h.efficiency _ hg
    rw [← Finset.sum_subset (Finset.subset_univ R) fun j _ hj => hnull j hj,
      Finset.sum_congr rfl fun j hj => hsym j hj i hi, Finset.sum_const, nsmul_eq_mul] at h1
    simp only [unanimityGame, Finset.subset_univ, ↓reduceIte, mul_one] at h1
    have : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    rw [eq_div_iff this, mul_comm]
    exact h1
  · exact hnull i hi

/-- **Topkis, p. 210** (from Shapley): two rules that satisfy the axioms agree, on every class of
games with `f ∅ = 0` that is closed under sums and contains the nonnegative multiples of the
unanimity games of nonempty coalitions. -/
theorem shapleyRule_unique {𝒢 : Set (Finset ι → ℝ)} (h0 : ∀ f ∈ 𝒢, f ∅ = 0)
    (hadd : ∀ f ∈ 𝒢, ∀ g ∈ 𝒢, (fun S => f S + g S) ∈ 𝒢)
    (hu : ∀ R : Finset ι, R.Nonempty → ∀ c : ℝ, 0 ≤ c → (fun S => c * unanimityGame R S) ∈ 𝒢)
    {φ ψ : (Finset ι → ℝ) → ι → ℝ} (hφ : IsShapleyRule 𝒢 φ) (hψ : IsShapleyRule 𝒢 ψ) :
    ∀ f ∈ 𝒢, φ f = ψ f := by
  intro f hf
  funext i
  have hsum : ∀ c : Finset ι → ℝ, (∀ R, 0 ≤ c R) → ∀ A : Finset (Finset ι),
      (∀ R ∈ A, R.Nonempty) → (fun S => ∑ R ∈ A, c R * unanimityGame R S) ∈ 𝒢 ∧
        φ (fun S => ∑ R ∈ A, c R * unanimityGame R S) i =
          ψ (fun S => ∑ R ∈ A, c R * unanimityGame R S) i := by
    intro c hc A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have h1 := hu {i} (Finset.singleton_nonempty i) 0 le_rfl
      have e1 := shapleyRule_unanimity hφ h1 i
      have e2 := shapleyRule_unanimity hψ h1 i
      simp only [zero_mul] at h1 e1 e2
      simp only [Finset.sum_empty]
      exact ⟨h1, e1.trans e2.symm⟩
    | insert R A hR ih =>
      intro hA
      obtain ⟨h1, h2⟩ := ih fun Q hQ => hA Q (Finset.mem_insert_of_mem hQ)
      have h3 := hu R (hA R (Finset.mem_insert_self R A)) (c R) (hc R)
      simp only [Finset.sum_insert hR]
      refine ⟨hadd _ h3 _ h1, ?_⟩
      rw [hφ.aggregation _ h3 _ h1, hψ.aggregation _ h3 _ h1, h2,
        shapleyRule_unanimity hφ h3, shapleyRule_unanimity hψ h3]
  obtain ⟨d, hd⟩ := exists_unanimity_combination (h0 f hf)
  have hA : ∀ R ∈ Finset.univ.filter (Finset.Nonempty : Finset ι → Prop), R.Nonempty :=
    fun R hR => (Finset.mem_filter.1 hR).2
  obtain ⟨p1, p2⟩ := hsum (fun R => max (d R) 0) (fun R => le_max_right _ _) _ hA
  obtain ⟨q1, q2⟩ := hsum (fun R => max (-d R) 0) (fun R => le_max_right _ _) _ hA
  have he : (fun S => f S + ∑ R ∈ Finset.univ.filter Finset.Nonempty,
      max (-d R) 0 * unanimityGame R S) = fun S => ∑ R ∈ Finset.univ.filter Finset.Nonempty,
        max (d R) 0 * unanimityGame R S := by
    funext S
    rw [hd S, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← add_mul]
    congr 1
    rcases le_total 0 (d R) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 := hφ.aggregation f hf _ q1 i
  have h2 := hψ.aggregation f hf _ q1 i
  rw [he] at h1 h2
  linarith

/-- **Topkis, p. 210**: on the class of all cooperative games (superadditive functions with
`f ∅ = 0`) the Shapley value satisfies the axioms, and it is the only rule that does. -/
theorem claim_5_1_shapley_unique :
    IsShapleyRule {f : Finset ι → ℝ | IsCooperativeGame f} shapley ∧
      ∀ φ, IsShapleyRule {f : Finset ι → ℝ | IsCooperativeGame f} φ →
        ∀ f, IsCooperativeGame f → φ f = shapley f := by
  have h0 : ∀ f ∈ {f : Finset ι → ℝ | IsCooperativeGame f}, f ∅ = 0 := fun f hf => hf.empty
  refine ⟨shapley_isShapleyRule h0, fun φ hφ f hf => shapleyRule_unique h0 ?_ ?_ hφ
    (shapley_isShapleyRule h0) f hf⟩
  · intro f hf g hg
    refine ⟨by simp [hf.empty, hg.empty], fun S T hST => ?_⟩
    have h1 := hf.superadditive S T hST
    have h2 := hg.superadditive S T hST
    linarith
  · exact fun R hR c hc => claim_5_1_convex_superadditive (unanimityGame_isConvexGame hR hc)

/-- The axioms determine the Shapley value also on the smaller class of the convex games. -/
theorem claim_5_1_shapley_unique_convex :
    IsShapleyRule {f : Finset ι → ℝ | IsConvexGame f} shapley ∧
      ∀ φ, IsShapleyRule {f : Finset ι → ℝ | IsConvexGame f} φ →
        ∀ f, IsConvexGame f → φ f = shapley f := by
  have h0 : ∀ f ∈ {f : Finset ι → ℝ | IsConvexGame f}, f ∅ = 0 := fun f hf => hf.empty
  refine ⟨shapley_isShapleyRule h0, fun φ hφ f hf => shapleyRule_unique h0 ?_ ?_ hφ
    (shapley_isShapleyRule h0) f hf⟩
  · exact fun f hf g hg => ⟨by simp [hf.empty, hg.empty],
      lemma_2_6_1_b hf.supermodular hg.supermodular⟩
  · exact fun R hR c hc => unanimityGame_isConvexGame hR hc

/-! ### Consequences -/

/-- **Topkis, p. 210**: the Shapley value is the average of the greedy payoff vectors over all `n!`
permutations of the players. This holds for every function `f`. -/
theorem claim_5_1_shapley_average (f : Finset ι → ℝ) (i : ι) : shapley f i =
    1 / ((Fintype.card ι).factorial : ℝ) *
      ∑ π : Fin (Fintype.card ι) ≃ ι, greedy f π i := by
  rw [← averageGreedy_eq]
  have h0 : ∀ g ∈ {g : Finset ι → ℝ | g ∅ = 0}, g ∅ = 0 := fun g hg => hg
  have h1 := congrFun (shapleyRule_unique h0 (fun f hf g hg => by
      change f ∅ + g ∅ = 0
      rw [h0 f hf, h0 g hg, add_zero])
    (fun R hR c hc => (unanimityGame_isConvexGame hR hc).empty) (shapley_isShapleyRule h0)
    (averageGreedy_isShapleyRule h0) (fun S => f S - f ∅) (sub_self _)) i
  simpa only [shapley_eq, averageGreedy_eq, greedy, sub_sub_sub_cancel_right] using h1

/-- **Topkis, p. 210**: the Shapley value of a player is a weighted average of the marginal values
of the player: the weights are positive and add up to `1`. -/
theorem claim_5_1_shapley_weights (i : ι) :
    (∀ s, 0 < shapleyWeight (Fintype.card ι) s) ∧
      ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card = 1 := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold shapleyWeight
    have h1 := Nat.factorial_pos (Fintype.card ι)
    have h2 := Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos (Fintype.card ι - s - 1))
    exact div_pos (Nat.cast_pos.2 h2) (Nat.cast_pos.2 h1)
  · have h := claim_5_1_shapley_average (fun S : Finset ι => (S.card : ℝ)) i
    rw [shapley_eq] at h
    have h1 : ∀ π : Fin (Fintype.card ι) ≃ ι,
        greedy (fun S : Finset ι => (S.card : ℝ)) π i = 1 := fun π => by
      rw [greedy_eq_marginal, Finset.card_insert_of_notMem (by simp [mem_ahead])]
      push_cast
      ring
    simp only [h1, Finset.sum_const, Finset.card_univ, claim_5_1_card_permutations,
      nsmul_eq_mul, mul_one] at h
    rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.card_insert_of_notMem (mem_powerset_erase.1 hS)]
    push_cast
    ring

/-- **Topkis, p. 210**: for every game the Shapley value is feasible. -/
theorem claim_5_1_shapley_feasible {f : Finset ι → ℝ} (h0 : f ∅ = 0) :
    ∑ i, shapley f i = f Finset.univ := by
  rw [shapley_sum, h0, sub_zero]

/-- **Theorem 5.2.1(c)** (Topkis, p. 211): the Shapley value of a convex game is in the core. -/
theorem theorem_5_2_1_c {f : Finset ι → ℝ} (h : IsConvexGame f) : shapley f ∈ core f := by
  have he : shapley f = ∑ π : Fin (Fintype.card ι) ≃ ι,
      (1 / ((Fintype.card ι).factorial : ℝ)) • greedy f π := by
    funext i
    rw [claim_5_1_shapley_average, Finset.sum_apply, Finset.mul_sum]
    rfl
  rw [he]
  refine (core_convex f).sum_mem (fun π _ => by positivity) ?_ fun π _ => theorem_5_2_1_a h π
  rw [Finset.sum_const, Finset.card_univ, claim_5_1_card_permutations, nsmul_eq_mul, one_div,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- A market game with one seller, player `0`, and two buyers: a coalition earns `1` when it
contains the seller and a buyer. -/
def marketGame (S : Finset (Fin 3)) : ℝ :=
  ((if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0 : ℕ) : ℝ)

/-- **Topkis, p. 210**: the Shapley value of a cooperative game need not be acceptable, so it need
not be in the core. In the game `marketGame` the core is not empty, but the Shapley value gives
`1 / 6` to player `1`, and then the two others receive less than they earn on their own. -/
theorem claim_5_1_shapley_not_in_core : IsCooperativeGame marketGame ∧
    (core marketGame).Nonempty ∧ ¬ AcceptableOn marketGame Finset.univ (shapley marketGame) ∧
      shapley marketGame ∉ core marketGame := by
  have h0 : IsCooperativeGame marketGame := by
    refine ⟨by simp [marketGame], fun S T hST => ?_⟩
    have h : ∀ S T : Finset (Fin 3), Disjoint S T →
        (if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0 : ℕ) +
          (if 0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T) then 1 else 0 : ℕ) ≤
          (if 0 ∈ S ∪ T ∧ (1 ∈ S ∪ T ∨ 2 ∈ S ∪ T) then 1 else 0 : ℕ) := by decide
    simp only [marketGame]
    exact_mod_cast h S T hST
  have h1 : shapley marketGame 1 = 1 / 6 := by
    have e : (Finset.univ.erase (1 : Fin 3)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
    have e1 : (∅ : Finset (Fin 3)) ∉ ({{0}, {2}, {0, 2}} : Finset (Finset (Fin 3))) := by decide
    have e2 : ({0} : Finset (Fin 3)) ∉ ({{2}, {0, 2}} : Finset (Finset (Fin 3))) := by decide
    have e3 : ({2} : Finset (Fin 3)) ∉ ({{0, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [shapley_eq, e, Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_insert e3,
      Finset.sum_singleton]
    simp [shapleyWeight, marketGame, Nat.factorial]
  have h2 : ¬ AcceptableOn marketGame Finset.univ (shapley marketGame) := fun h => by
    have h3 := h {0, 2} (Finset.subset_univ _)
    have h4 := claim_5_1_shapley_feasible h0.empty
    rw [Fin.sum_univ_three, h1] at h4
    simp [marketGame] at h3 h4
    linarith
  refine ⟨h0, ⟨fun i => if i = 0 then 1 else 0, ?_⟩, h2, fun h => h2 h.2⟩
  rw [mem_core]
  refine ⟨by simp [marketGame], fun S => ?_⟩
  simp only [Finset.sum_ite_eq', marketGame]
  split_ifs with h3 h4 h4
  · simp
  · exact absurd h3.1 h4
  · simp
  · simp

end Topkis.ConvexGames
