/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.TwoAgents
import KrishnaMechanismDesign.VCGSecondPrice
import KrishnaPrivateValues.ResaleProblem

/-!
# Problem 5.3: dissolving a partnership

Krishna, *Auction Theory*, Problem 5.3 (p. 81). Two agents own a firm in equal shares. The values of
the whole firm to them are independent and uniform on `[0, 1]`. Both bid; the higher bidder gets the
whole firm and pays his bid to the other.

* `problem_5_3_a`: bidding a third of the value is a symmetric equilibrium.
* `problem_5_3_b_efficient`: the procedure is efficient. `problem_5_3_b_ir`: it is individually
  rational: every type's expected payoff exceeds the value `x/2` of his share.
  `problem_5_3_b_exPost`: after the bids are known an agent can regret having taken part.
* `problem_5_3_c`: in the VCG mechanism (5.22) the agent who gets the firm pays the other's value,
  and the expected payment is `x²/2`. `problem_5_3_c_not_ir`: relative to the shares this mechanism
  is not individually rational. `problem_5_3_c_shares`: the VCG mechanism that takes the initial
  shares into account, with the type `1/2` as the base type.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **Problem 5.3** (Krishna, p. 81): the higher bidder gets the firm and pays his bid to the other
agent. In a tie each agent gets the firm with probability `1/2`. -/
noncomputable def partnershipAuction : Mechanism fun _ : Fin 2 => ℝ where
  alloc b i := pick b i
  pay b i := pick b i * b i - (1 - pick b i) * b i.rev

/-- The budget is balanced: the payments are transfers between the agents. -/
theorem partnershipAuction_balanced (b : Fin 2 → ℝ) : ∑ i, partnershipAuction.pay b i = 0 := by
  rw [sum_two 0]
  simp only [partnershipAuction, pick_rev, Fin.rev_rev]
  ring

/-- The strategy to bid a third of the value. -/
noncomputable def thirdBid : Fin 2 → ℝ → ℝ := fun _ x => 1 / 3 * x

/-- The expected payoff from the bid `b` at the value `x`; `w` is `3 b` moved to `[0, 1]`. -/
theorem partnership_interim (i : Fin 2) (x b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < b / (1 / 3) ↔ t < w) :
    partnershipAuction.interimPayoff uniformPair thirdBid i x b =
      (x - b) * w + (1 - w ^ 2) / 6 := by
  have h := (integral_pick i hw hzw (x - b) 0 0 (1 / 3)).2
  rw [Mechanism.interimPayoff]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  have h2 := pick_bid (by norm_num : (0 : ℝ) < 1 / 3) y i b
  simp only [partnershipAuction, thirdBid, h2, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 5.3.a** (Krishna, p. 81): bidding `β(x) = x/3` is a symmetric equilibrium. The
equilibrium payoff of an agent with the value `x` is `x²/2 + 1/6`. All real bids are allowed. -/
theorem problem_5_3_a : partnershipAuction.IsEquilibrium uniformPair thirdBid ∧
    ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) =
        x ^ 2 / 2 + 1 / 6 := by
  have heq : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) =
        x ^ 2 / 2 + 1 / 6 := fun i x hx => by
    rw [partnership_interim i x _ hx fun t _ => by rw [thirdBid]; field_simp, thirdBid]
    ring
  refine ⟨fun i x hx b => ?_, heq⟩
  have hx := uniformPair_mem.1 hx
  obtain ⟨w, hw, hzw, h1, h2⟩ := exists_clamp (b / (1 / 3))
  rw [heq i x hx, partnership_interim i x b hw hzw]
  have h3 : w / 3 * w ≤ b * w := by
    rcases lt_or_ge (b / (1 / 3)) 0 with h | h
    · rw [h2 h]; simp
    · refine mul_le_mul_of_nonneg_right ?_ hw.1
      have := h1 h
      linarith
  nlinarith [sq_nonneg (x - w)]

theorem pick_eq_winProb {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 2) :
    pick x i = winProb 0 x i := by
  have key : ∀ i : Fin 2, x i.rev < x i → pick x i = winProb 0 x i := fun i h => by
    rw [((winProb_two x i).1 (hx i) h).1]
    simp only [pick, h, ↓reduceIte]
  rcases lt_trichotomy (x i.rev) (x i) with h | h | h
  · exact key i h
  · have hw := sum_winProb (r := 0) (b := x) ⟨i, hx i⟩
    have hs : winProb 0 x i.rev = winProb 0 x i := by
      have h1 : i ∈ winners 0 x := mem_winners.2 ⟨hx i, fun j => by
        by_cases hj : j = i
        · rw [hj]
        · rw [(fin_two_rev i).2 j hj, h]⟩
      have h2 : i.rev ∈ winners 0 x := mem_winners.2 ⟨hx _, fun j => by
        rw [h]; exact (mem_winners.1 h1).2 j⟩
      rw [winProb_of_mem h1, winProb_of_mem h2]
    rw [sum_two i, hs] at hw
    have h3 : pick x i = 1 / 2 := by simp only [pick, h, lt_irrefl, ↓reduceIte]
    rw [h3]; linarith
  · rw [((winProb_two x i).2 (hx _) h).1]
    simp only [pick, h, not_lt.2 h.le, ↓reduceIte]

theorem pick_isEfficientRule :
    IsEfficientRule uniformPair (saleAlloc (Fin 2)) fun x i => pick x i := by
  have h := winProb_isEfficientRule uniformPair
  have hx : ∀ x, uniformPair.IsProfile x → (fun i => pick x i) = fun i => winProb 0 x i :=
    fun x hx => funext fun i => pick_eq_winProb (fun j => (uniformPair_mem.1 (hx j)).1) i
  refine ⟨measurable_pick, fun x hp => ?_, fun x hp a ha => ?_⟩
  · rw [hx x hp]; exact h.mem x hp
  · refine (h.opt x hp a ha).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· * x i) (congrFun (hx x hp) i).symm

/-- **Problem 5.3.b** (Krishna, p. 81): the procedure is efficient. In the equilibrium the firm goes
to the agent who values it the most. -/
theorem problem_5_3_b_efficient :
    IsEfficientRule uniformPair (saleAlloc (Fin 2)) (partnershipAuction.direct thirdBid).Q ∧
      ∀ x : Fin 2 → ℝ, ∀ i, x i.rev < x i → (partnershipAuction.direct thirdBid).Q x i = 1 := by
  have h : (partnershipAuction.direct thirdBid).Q = fun x i => pick x i := by
    funext x i
    exact pick_scale (by norm_num) x i
  rw [h]
  exact ⟨pick_isEfficientRule, fun x i hx => by simp only [pick, hx, ↓reduceIte]⟩

/-- **Problem 5.3.b** (Krishna, p. 81): the procedure is individually rational. Every type's
expected payoff is higher than `x/2`, the value of his share. The gain is at least `1/24`, and it is
smallest for the value `1/2`. -/
theorem problem_5_3_b_ir : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    x / 2 + 1 / 24 ≤ partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) ∧
      (x / 2 + 1 / 24 = partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) →
        x = 1 / 2) := by
  intro i x hx
  rw [problem_5_3_a.2 i x hx]
  refine ⟨by nlinarith [sq_nonneg (x - 1 / 2)], fun h => ?_⟩
  have : (x - 1 / 2) ^ 2 = 0 := by nlinarith
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

/-- Individual rationality holds for the expected payoffs only. At the values `9/10` and `1` the
first agent sells his share for `1/3`, although it is worth `9/20` to him. -/
theorem problem_5_3_b_exPost :
    (partnershipAuction.direct thirdBid).Q ![9 / 10, 1] 0 * (9 / 10) -
        (partnershipAuction.direct thirdBid).M ![9 / 10, 1] 0 = 1 / 3 ∧
      (1 / 3 : ℝ) < 1 / 2 * (9 / 10) := by
  constructor
  · norm_num [Mechanism.direct, partnershipAuction, thirdBid, pick, Fin.rev]
  · norm_num

theorem highestRival_two (x : Fin 2 → ℝ) (i : Fin 2) : highestRival x i = x i.rev :=
  le_antisymm ((highestRival_le_iff x i _).2 fun j hj => by rw [(fin_two_rev i).2 j hj])
    (le_highestRival x (fin_two_rev i).1)

/-- The interim probability `q_i(z) = z` for the efficient rule. -/
theorem pick_q {i : Fin 2} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, pick (Function.update y i z) i ∂uniformPair.prior = z := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) 1 0 0 0).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  ring

/-- **Problem 5.3.c** (Krishna, p. 81): in the VCG mechanism the agent who gets the firm pays the
other agent's value and the other agent pays nothing, for every efficient rule; in a tie the payment
is `Q_i(x) x_j`. The expected payment of an agent with the value `x` is `x²/2`. -/
theorem problem_5_3_c :
    (∀ Q, IsEfficientRule uniformPair (saleAlloc (Fin 2)) Q → ∀ x, uniformPair.IsProfile x →
      ∀ i, (vcg uniformPair Q).M x i = Q x i * x i.rev ∧
        (x i.rev < x i → (vcg uniformPair Q).M x i = x i.rev) ∧
        (x i < x i.rev → (vcg uniformPair Q).M x i = 0)) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (vcg uniformPair fun x i => pick x i).m uniformPair i x = x ^ 2 / 2 := by
  constructor
  · intro Q hQ x hx i
    have h := claim_5_vcg_secondPrice hQ uniformPair_lo hx i
    rw [highestRival_two] at h
    have h0 : ∀ j, 0 ≤ x j := fun j => (uniformPair_mem.1 (hx j)).1
    refine ⟨h, fun hlt => ?_, fun hlt => ?_⟩
    · rw [h, (claim_5_efficient_unique hQ hx ((h0 _).trans_lt hlt) fun j hj => by
        rwa [(fin_two_rev i).2 j hj]).1, one_mul]
    · have hz := (claim_5_efficient_unique hQ hx (i := i.rev) ((h0 _).trans_lt hlt) fun j hj => by
        have := (fin_two_rev i.rev).2 j hj
        rw [Fin.rev_rev] at this
        rwa [this]).2 i (fin_two_rev i).1.symm
      rw [h, hz, zero_mul]
  · intro i x hx
    have h := (integral_pick i hx (fun _ _ => Iff.rfl) 0 1 0 0).2
    refine Eq.trans (integral_congr_ae ?_) (h.trans (by ring))
    filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
    have h1 := claim_5_vcg_secondPrice pick_isEfficientRule uniformPair_lo hy i
    rw [highestRival_two, Function.update_of_ne (fin_two_rev_ne i)] at h1
    rw [h1]; ring

/-- The VCG mechanism of part c compares with an outside option of `0`. Its expected payoff `x²/2`
is less than `x/2`, the value of the share, for all `0 < x < 1`. -/
theorem problem_5_3_c_not_ir : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (vcg uniformPair fun x i => pick x i).payoff uniformPair i x = x ^ 2 / 2 ∧
      (0 < x → x < 1 → (vcg uniformPair fun x i => pick x i).payoff uniformPair i x < x / 2) := by
  intro i x hx
  have hreg := (claim_5_vcg uniformPair_finiteMeans saleAlloc_bounded saleAlloc_nonneg
    pick_isEfficientRule).1
  have h : (vcg uniformPair fun x i => pick x i).payoff uniformPair i x = x ^ 2 / 2 := by
    rw [DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx), problem_5_3_c.2 i x hx]
    change (∫ y, pick (Function.update y i x) i ∂uniformPair.prior) * x - _ = _
    rw [pick_q hx]; ring
  exact ⟨h, fun h0 h1 => by rw [h]; nlinarith⟩

/-! ### The VCG mechanism with shares -/

/-- The feasible changes of the shares: agent `i` starts with `1/2` and ends with `a i + 1/2`. -/
def shareAlloc : Set (Fin 2 → ℝ) := {a | a 1 = -a 0 ∧ |a 0| ≤ 1 / 2}

theorem shareAlloc_bounded : BoundedAlloc shareAlloc := fun a ha i => by
  have h : |a i| = |a 0| := by
    fin_cases i
    · rfl
    · change |a 1| = _
      rw [ha.1, abs_neg]
  rw [h]
  linarith [ha.2]

/-- The change of the shares when the agent with the higher value gets the firm. -/
noncomputable def shareRule (x : Fin 2 → ℝ) (i : Fin 2) : ℝ := pick x i - 1 / 2

theorem shareRule_rev (x : Fin 2 → ℝ) (i : Fin 2) : shareRule x i.rev = -shareRule x i := by
  rw [shareRule, shareRule, pick_rev]; ring

theorem welfare_shareRule (x : Fin 2 → ℝ) (i : Fin 2) :
    welfare shareRule x = |x i - x i.rev| / 2 := by
  rw [welfare, sum_two i, shareRule_rev, shareRule]
  have h := pick_mul_sub x i
  rcases le_total 0 (x i - x i.rev) with h1 | h1
  · rw [abs_of_nonneg h1]; rw [max_eq_left h1] at h; linarith
  · rw [abs_of_nonpos h1]; rw [max_eq_right h1] at h; linarith

theorem shareRule_efficient : IsEfficientRule uniformPair shareAlloc shareRule := by
  refine ⟨fun i => (measurable_pick i).sub_const _, fun x _ => ⟨shareRule_rev x 0, ?_⟩,
    fun x _ a ha => ?_⟩
  · have h := pick_mem x 0
    rw [shareRule, abs_le]
    constructor <;> linarith [h.1, h.2]
  · rw [welfare_shareRule x 0, sum_two 0]
    have h1 : a (Fin.rev 0) = -a 0 := ha.1
    have h2 : a 0 * x 0 + a (Fin.rev 0) * x (Fin.rev 0) = a 0 * (x 0 - x (Fin.rev 0)) := by
      rw [h1]; ring
    rw [h2]
    calc a 0 * (x 0 - x (Fin.rev 0)) ≤ |a 0| * |x 0 - x (Fin.rev 0)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 / 2 * |x 0 - x (Fin.rev 0)| := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)
      _ = _ := by ring

/-- `E[|z - X| / 2] = z²/2 - z/2 + 1/4`, which is lowest at `z = 1/2`. -/
theorem expWelfare_shareRule (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    expWelfare uniformPair shareRule i z = z ^ 2 / 2 - z / 2 + 1 / 4 := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) (z / 2) (-1 / 2) (-z / 2) (1 / 2)).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  change welfare shareRule (Function.update y i z) = _
  rw [welfare, sum_two i, shareRule_rev, shareRule, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 5.3.c** (Krishna, p. 81), with the initial shares as the outside option. The type with
the lowest gain is `1/2`, not the lowest type `0`. The VCG mechanism based on it is efficient,
incentive compatible and individually rational relative to the shares. The agent who gets the firm
pays `max {x_j, 1/2} - 1/4`; the other agent pays `1/4 - min {x_j, 1/2}`, which may be negative. -/
theorem problem_5_3_c_shares :
    (vcgAt (fun _ => 1 / 2) shareRule).IsIC uniformPair ∧
      (vcgAt (fun _ => 1 / 2) shareRule).IsIR uniformPair ∧
      ∀ x : Fin 2 → ℝ, ∀ i,
        (x i.rev < x i → (vcgAt (fun _ => 1 / 2) shareRule).M x i = max (x i.rev) (1 / 2) - 1 / 4) ∧
        (x i < x i.rev →
          (vcgAt (fun _ => 1 / 2) shareRule).M x i = 1 / 4 - min (x i.rev) (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hs : uniformPair.IsProfile fun _ => 1 / 2 := fun i => uniformPair_mem.2 hhalf
  refine ⟨vcgAt_isIC uniformPair_finiteMeans shareAlloc_bounded shareRule_efficient hs,
    fun i x hx => ?_, fun x i => ?_⟩
  · rw [vcgAt_payoff uniformPair_finiteMeans shareAlloc_bounded shareRule_efficient hs hx,
      expWelfare_shareRule i (uniformPair_mem.1 hx), expWelfare_shareRule i hhalf]
    nlinarith [sq_nonneg (x - 1 / 2)]
  · have hM : (vcgAt (fun _ => 1 / 2) shareRule).M x i =
        |1 / 2 - x i.rev| / 2 - (1 / 2 - pick x i) * x i.rev := by
      change welfare shareRule (Function.update x i (1 / 2)) - welfareOthers shareRule i x = _
      rw [welfare_shareRule _ i, Function.update_self, Function.update_of_ne (fin_two_rev_ne i),
        welfareOthers, erase_two, Finset.sum_singleton, shareRule_rev, shareRule]
      ring
    rw [hM]
    constructor <;> intro h
    · have hp : pick x i = 1 := by simp only [pick, h, ↓reduceIte]
      rw [hp]
      rcases le_total (x i.rev) (1 / 2) with h1 | h1
      · rw [abs_of_nonneg (by linarith), max_eq_right h1]; ring
      · rw [abs_of_nonpos (by linarith), max_eq_left h1]; ring
    · have hp : pick x i = 0 := by simp only [pick, h, not_lt.2 h.le, ↓reduceIte]
      rw [hp]
      rcases le_total (x i.rev) (1 / 2) with h1 | h1
      · rw [abs_of_nonneg (by linarith), min_eq_left h1]; ring
      · rw [abs_of_nonpos (by linarith), min_eq_right h1]; ring

end Krishna.MechanismDesign
