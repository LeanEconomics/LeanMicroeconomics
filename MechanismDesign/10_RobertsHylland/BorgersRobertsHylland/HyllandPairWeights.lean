/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandLotteries

/-!
# Hylland's theorem for two agents: the weights

Towards Börgers, Proposition 10.12 (p. 196). A rule for two agents is written as a function
`ψ u v` of the two reports. `IsHyllandPair ψ` says that it is dominant strategy
incentive-compatible and satisfies positive unanimity.

Fix two candidates `a ≠ b`. If agent 2 reports `nearPair b a η` and `η` tends to zero, then agent 2
is nearly indifferent between `a` and `b`, and since agent 2 can have `a` for certain when agent 1
ranks `a` first, the lottery converges to one on `{a, b}` (`exists_near_limit`). The decisive
point is that the probability of the other candidates is of smaller order than `η`. This allows
one to compare the limits for the two agents at the reports `nearPair a b ε`, `nearPair b a ε`
with the same `ε`, and gives one weight `α` for the pair `a, b` (`exists_pairCorner`): an agent can
always secure the expected utility of the lottery `pairLottery a b α`. With a third candidate the
weights of all pairs are equal (`exists_common_corner`).
-/

namespace Borgers.RobertsHylland

variable {C : Type*}

/-- A rule for two agents that is dominant strategy incentive-compatible and satisfies positive
unanimity. -/
def IsHyllandPair [Fintype C] (ψ : StrictUtility C → StrictUtility C → CandidateLottery C) :
    Prop :=
  (∀ u v u', lotteryUtility u.1 (ψ u' v).1 ≤ lotteryUtility u.1 (ψ u v).1) ∧
  (∀ u v v', lotteryUtility v.1 (ψ u v').1 ≤ lotteryUtility v.1 (ψ u v).1) ∧
  ∀ u v x, IsBestCandidate u.1 x → IsBestCandidate v.1 x → (ψ u v).1 x = 1

variable [Fintype C] {ψ : StrictUtility C → StrictUtility C → CandidateLottery C}

theorem IsHyllandPair.swap (h : IsHyllandPair ψ) : IsHyllandPair fun v u => ψ u v :=
  ⟨fun u v u' => h.2.1 v u u', fun u v v' => h.1 v u v', fun u v x hu hv => h.2.2 v u x hv hu⟩

/-- Monotone limits for the comparison of the reports `nearPair b a η` for different `η`: if
`η * B η - D η` cannot be improved by another `η'`, then `B` has a limit from the right at zero,
and `D` is of smaller order than `η`. -/
theorem near_limit_aux {B D : ℝ → ℝ} (hB : ∀ η, 0 < η → 0 ≤ B η) (hB1 : ∀ η, 0 < η → B η ≤ 1)
    (hD : ∀ η, 0 < η → 0 ≤ D η) (h1 : ∀ η, 0 < η → D η ≤ η)
    (h2 : ∀ η η', 0 < η → 0 < η' → η * B η' - D η' ≤ η * B η - D η) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (∀ η, 0 < η → β ≤ B η) ∧
      Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds β) ∧
      Filter.Tendsto (fun η => D η / η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmono : ∀ η η', 0 < η → η < η' → B η ≤ B η' := by
    intro η η' hη hlt
    have h3 := h2 η η' hη (hη.trans hlt)
    have h4 := h2 η' η (hη.trans hlt) hη
    nlinarith
  have hbdd : BddBelow (B '' Set.Ioi 0) := ⟨0, by
    rintro _ ⟨η, hη, rfl⟩
    exact hB η hη⟩
  have hne : (B '' Set.Ioi 0).Nonempty := ⟨B 1, 1, Set.mem_Ioi.2 one_pos, rfl⟩
  have hle : ∀ η, 0 < η → sInf (B '' Set.Ioi 0) ≤ B η := fun η hη =>
    csInf_le hbdd ⟨η, hη, rfl⟩
  have hT : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds (sInf (B '' Set.Ioi 0))) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact hc.trans_le (hle η hη)
    · obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
      filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
      exact (hmono η η₀ hη.1 hη.2).trans_lt hlt
  refine ⟨_, le_csInf hne ?_, (hle 1 one_pos).trans (hB1 1 one_pos), hle, hT, ?_⟩
  · rintro _ ⟨η, hη, rfl⟩
    exact hB η hη
  · have h3 : Filter.Tendsto (fun η => B η - sInf (B '' Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      simpa only [sub_self] using
        hT.sub (tendsto_const_nhds (x := sInf (B '' Set.Ioi 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact div_nonneg (hD η hη) (le_of_lt hη)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      rw [div_le_iff₀ hη]
      refine le_of_forall_pos_le_add fun η' hη' => ?_
      have h4 := h2 η η' hη hη'
      have h5 := h1 η' hη'
      have h6 : η * sInf (B '' Set.Ioi 0) ≤ η * B η' :=
        mul_le_mul_of_nonneg_left (hle η' hη') (le_of_lt hη)
      linarith

theorem pairLoss_nonneg [DecidableEq C] (a b : C) (p : CandidateLottery C) :
    0 ≤ pairLoss a b p.1 := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (lottery_nonneg p x)
  split_ifs
  · exact le_rfl
  · linarith [baseUtility_neg x]

/-- Agent 1 ranks `a` first and agent 2 reports `nearPair b a η`. As `η` tends to zero, the lottery
converges to one on `{a, b}`, and the loss at the other candidates is of smaller order than `η`. -/
theorem exists_near_limit [DecidableEq C] (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b)
    {u : StrictUtility C} (hu : IsBestCandidate u.1 a) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (∀ η, 0 < η → β ≤ (ψ u (nearPair b a η)).1 b) ∧
      Filter.Tendsto (fun η => (ψ u (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (pairLottery a b (1 - β))) ∧
      Filter.Tendsto (fun η => pairLoss a b (ψ u (nearPair b a η)).1 / η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hval : ∀ η, 0 < η → ∀ p : CandidateLottery C,
      lotteryUtility (nearPair b a η).1 p.1 = 1 + η * p.1 b - pairLoss a b p.1 := by
    intro η hη p
    rw [nearPair_val b a hη, nearPair_utility hab.symm, pairLoss_comm]
  have h2 : ∀ η η', 0 < η → 0 < η' →
      η * (ψ u (nearPair b a η')).1 b - pairLoss a b (ψ u (nearPair b a η')).1 ≤
        η * (ψ u (nearPair b a η)).1 b - pairLoss a b (ψ u (nearPair b a η)).1 := by
    intro η η' hη hη'
    have h := hψ.2.1 u (nearPair b a η) (nearPair b a η')
    rw [hval η hη, hval η hη] at h
    linarith
  have h1 : ∀ η, 0 < η → pairLoss a b (ψ u (nearPair b a η)).1 ≤ η := by
    intro η hη
    have h := hψ.2.1 u (nearPair b a η) u
    rw [lotteryUtility_of_eq_one (hψ.2.2 u u a hu hu), hval η hη, nearPair_val b a hη,
      nearPairFun_right hab.symm] at h
    nlinarith [lottery_le_one (ψ u (nearPair b a η)) b]
  obtain ⟨β, h0, h3, h4, h5, h6⟩ := near_limit_aux
    (B := fun η => (ψ u (nearPair b a η)).1 b)
    (D := fun η => pairLoss a b (ψ u (nearPair b a η)).1)
    (fun η _ => lottery_nonneg _ b) (fun η _ => lottery_le_one _ b)
    (fun η _ => pairLoss_nonneg a b _) h1 h2
  refine ⟨β, h0, h3, h4, tendsto_pairLottery hab h5 ?_, h6⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
  · exact Filter.Eventually.of_forall fun η => pairLoss_nonneg a b _
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact h1 η hη

/-- The limit probabilities of `exists_near_limit` for two reports of agent 1. -/
theorem near_limit_le [DecidableEq C] (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b)
    {u u₀ : StrictUtility C} (hu : IsBestCandidate u.1 a) {β β₀ : ℝ}
    (h : Filter.Tendsto (fun η => (ψ u (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery a b (1 - β))))
    (h₀ : Filter.Tendsto (fun η => (ψ u₀ (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery a b (1 - β₀)))) : β ≤ β₀ := by
  have h1 := le_of_tendsto_of_tendsto' (tendsto_lotteryUtility h₀ u.1)
    (tendsto_lotteryUtility h u.1) fun η => hψ.1 u (nearPair b a η) u₀
  rw [pairLottery_utility, pairLottery_utility] at h1
  have h2 : u.1 b < u.1 a := lt_of_le_of_ne (hu b) fun e => hab (u.2 e).symm
  nlinarith

/-- For two reports of agent 1 and agent 2 with best candidates `a` and `b`, the limit
probabilities of `b` and of `a` add up to at least one. -/
theorem near_limit_add [DecidableEq C] (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b)
    {u v : StrictUtility C} {β γ : ℝ}
    (h : Filter.Tendsto (fun η => (ψ u (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery a b (1 - β))))
    (h' : Filter.Tendsto (fun η => pairLoss a b (ψ u (nearPair b a η)).1 / η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (k : Filter.Tendsto (fun ε => (ψ (nearPair a b ε) v).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery b a (1 - γ))))
    (k' : Filter.Tendsto (fun ε => pairLoss b a (ψ (nearPair a b ε) v).1 / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : 1 ≤ β + γ := by
  have h1 := ((tendsto_pi_nhds.1 h a).sub h').add ((tendsto_pi_nhds.1 k b).sub k')
  rw [pairLottery_left hab, pairLottery_left hab.symm] at h1
  have h2 := le_of_tendsto h1 (b := 1) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have h3 := hψ.1 (nearPair a b ε) (nearPair b a ε) u
    have h4 := hψ.2.1 (nearPair a b ε) (nearPair b a ε) v
    rw [nearPair_val a b hε0, nearPair_utility hab, nearPair_utility hab] at h3
    rw [nearPair_val b a hε0, nearPair_utility hab.symm, nearPair_utility hab.symm] at h4
    have h5 := pairLoss_nonneg a b (ψ (nearPair a b ε) (nearPair b a ε))
    have h6 := pairLoss_nonneg b a (ψ (nearPair a b ε) (nearPair b a ε))
    have h7 : (ψ u (nearPair b a ε)).1 a - pairLoss a b (ψ u (nearPair b a ε)).1 / ε ≤
        (ψ (nearPair a b ε) (nearPair b a ε)).1 a := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hε0]
      linarith
    have h8 : (ψ (nearPair a b ε) v).1 b - pairLoss b a (ψ (nearPair a b ε) v).1 / ε ≤
        (ψ (nearPair a b ε) (nearPair b a ε)).1 b := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hε0]
      linarith
    have h9 := Finset.sum_le_univ_sum_of_nonneg (s := {a, b})
      (lottery_nonneg (ψ (nearPair a b ε) (nearPair b a ε)))
    rw [Finset.sum_pair hab, lottery_sum] at h9
    linarith)
  linarith

/-- The number `α` is a weight for the pair `a, b`: when agent 2 ranks `b` first, agent 1 can
secure the expected utility of `pairLottery a b α`, and so can agent 2 when agent 1 ranks `a`
first. -/
def IsPairCorner (ψ : StrictUtility C → StrictUtility C → CandidateLottery C)
    (a b : C) (α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧
  (∀ u v : StrictUtility C, IsBestCandidate v.1 b →
    α * u.1 a + (1 - α) * u.1 b ≤ lotteryUtility u.1 (ψ u v).1) ∧
  ∀ u v : StrictUtility C, IsBestCandidate u.1 a →
    α * v.1 a + (1 - α) * v.1 b ≤ lotteryUtility v.1 (ψ u v).1

theorem IsPairCorner.swap {a b : C} {α : ℝ} (h : IsPairCorner ψ a b α) :
    IsPairCorner (fun v u => ψ u v) b a (1 - α) := by
  refine ⟨by linarith [h.2.1], by linarith [h.1], fun u v hv => ?_, fun u v hu => ?_⟩
  · have := h.2.2.2 v u hv
    linarith
  · have := h.2.2.1 v u hu
    linarith

/-- Every pair of candidates has a weight. -/
theorem exists_pairCorner (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b) :
    ∃ α, IsPairCorner ψ a b α := by
  classical
  obtain ⟨β, hβ0, hβ1, hβ, hβT, hβD⟩ :=
    exists_near_limit hψ hab (nearPair_best hab 1)
  obtain ⟨γ, -, -, hγ, hγT, hγD⟩ :=
    exists_near_limit hψ.swap hab.symm (nearPair_best hab.symm 1)
  have hsum : β + γ = 1 := by
    refine le_antisymm ?_ (near_limit_add hψ hab hβT hβD hγT hγD)
    have h9 := Finset.sum_le_univ_sum_of_nonneg (s := {a, b})
      (lottery_nonneg (ψ (nearPair a b 1) (nearPair b a 1)))
    rw [Finset.sum_pair hab, lottery_sum] at h9
    have h1 := hβ 1 one_pos
    have h2 := hγ 1 one_pos
    linarith
  refine ⟨1 - β, by linarith, by linarith, fun u v hv => ?_, fun u v hu => ?_⟩
  · obtain ⟨γ', -, -, -, hT, hD⟩ := exists_near_limit hψ.swap hab.symm hv
    have h1 := near_limit_add hψ hab hβT hβD hT hD
    have h2 := near_limit_le hψ.swap hab.symm hv hT hγT
    have h3 : γ' = 1 - β := by linarith
    have h4 := le_of_tendsto (tendsto_lotteryUtility hT u.1)
      (Filter.Eventually.of_forall fun ε => hψ.1 u v (nearPair a b ε))
    rw [pairLottery_utility, h3] at h4
    linarith
  · obtain ⟨β', -, -, -, hT, hD⟩ := exists_near_limit hψ hab hu
    have h1 := near_limit_add hψ hab hT hD hγT hγD
    have h2 := near_limit_le hψ hab hu hT hβT
    have h3 : β' = β := by linarith
    have h4 := le_of_tendsto (tendsto_lotteryUtility hT v.1)
      (Filter.Eventually.of_forall fun ε => hψ.2.1 u v (nearPair b a ε))
    rwa [pairLottery_utility, h3] at h4

/-- The weights of the pairs `a, b` and `c, b` are ordered; by symmetry they are equal. -/
theorem pairCorner_le {a b c : C} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) {α α' : ℝ}
    (h : IsPairCorner ψ a b α) (h' : IsPairCorner ψ c b α') : α ≤ α' := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ ε = δ + δ := ⟨ε / 2, half_pos hε, (add_halves ε).symm⟩
  have hN : 0 < 1 / δ := one_div_pos.2 hδ
  have hvi : Function.Injective (Function.update (baseUtility (C := C)) b (1 / δ)) :=
    update_injective_of_ne baseUtility_injective fun y _ => ((baseUtility_neg y).trans hN).ne
  have hvb : IsBestCandidate (Function.update (baseUtility (C := C)) b (1 / δ)) b := by
    intro y
    rw [Function.update_self]
    rcases eq_or_ne y b with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      exact ((baseUtility_neg y).trans hN).le
  set P := ψ (nearPair c a δ) ⟨_, hvi⟩ with hP
  have h1 := h.2.2.1 (nearPair c a δ) ⟨_, hvi⟩ hvb
  have h2 := h'.2.2.2 (nearPair c a δ) ⟨_, hvi⟩ (nearPair_best hac.symm δ)
  rw [← hP] at h1 h2
  have h3 : lotteryUtility (Function.update (baseUtility (C := C)) b (1 / δ)) P.1 ≤
      0 * (1 - P.1 b) + 1 / δ * P.1 b := by
    have := lotteryUtility_le (u := Function.update (baseUtility (C := C)) b (1 / δ)) P (b := b)
      (M := 0) fun x hx => by
        rw [Function.update_of_ne hx]
        exact (baseUtility_neg x).le
    rwa [Function.update_self] at this
  dsimp only at h2
  rw [Function.update_self, Function.update_of_ne hcb] at h2
  have h4 : 1 - α' - δ ≤ P.1 b := by
    have h5 : (1 - α') * (1 / δ) ≤ 1 / δ * P.1 b + 1 := by
      nlinarith [neg_one_le_baseUtility c, h'.1, h'.2.1]
    have h6 : (1 - α') * (1 / δ) = (1 - α') / δ := by ring
    have h7 : 1 / δ * P.1 b + 1 = (P.1 b + δ) / δ := by field_simp
    rw [h6, h7, div_le_div_iff_of_pos_right hδ] at h5
    linarith
  have h8 := lotteryUtility_le P (b := b) fun x _ => nearPairFun_le hac.symm hδ x
  rw [nearPair_val c a hδ] at h1
  rw [nearPairFun_right hac.symm] at h1
  rw [nearPairFun_other hcb.symm hab.symm] at h1 h8
  have hw := baseUtility_neg b
  have hB := lottery_nonneg P b
  have h9 : (1 - baseUtility b) * (P.1 b - (1 - α) - δ) ≤ 0 := by nlinarith
  have h10 : P.1 b - (1 - α) - δ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  linarith

/-- With at least three candidates one weight serves all pairs. -/
theorem exists_common_corner (hψ : IsHyllandPair ψ) (hC : 3 ≤ Fintype.card C) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ a b, a ≠ b → IsPairCorner ψ a b α := by
  classical
  choose f hf using fun (a b : C) (h : a ≠ b) => exists_pairCorner hψ h
  have hthird : ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a, b}) (t := Finset.univ) (by
        rw [Finset.card_univ]
        exact (Finset.card_le_two).trans_lt (by omega))
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc⟩
  have H1 : ∀ a c b (h : a ≠ b) (h' : c ≠ b), f a b h = f c b h' := by
    intro a c b h h'
    rcases eq_or_ne a c with rfl | hac
    · rfl
    · exact le_antisymm (pairCorner_le h h' hac (hf a b h) (hf c b h'))
        (pairCorner_le h' h hac.symm (hf c b h') (hf a b h))
  have H2 : ∀ b a c (h : b ≠ a) (h' : b ≠ c), f b a h = f b c h' := by
    intro b a c h h'
    rcases eq_or_ne a c with rfl | hac
    · rfl
    · have h1 := pairCorner_le h.symm h'.symm hac (hf b a h).swap (hf b c h').swap
      have h2 := pairCorner_le h'.symm h.symm hac.symm (hf b c h').swap (hf b a h).swap
      linarith
  have hflip : ∀ a b (h : a ≠ b), f a b h = f b a h.symm := by
    intro a b h
    obtain ⟨c, hca, hcb⟩ := hthird a b
    rw [H1 a c b h hcb, H2 c b a hcb hca, H1 c b a hca h.symm]
  obtain ⟨a₀, b₀, h₀⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
  refine ⟨f a₀ b₀ h₀, (hf a₀ b₀ h₀).1, (hf a₀ b₀ h₀).2.1, fun a b h => ?_⟩
  have h1 : f a b h = f a₀ b₀ h₀ := by
    rcases eq_or_ne a₀ b with rfl | hne
    · rw [hflip, H2 a₀ a b₀]
    · rw [H1 a a₀ b h hne, H2 a₀ b b₀]
  exact h1 ▸ hf a b h

end Borgers.RobertsHylland
