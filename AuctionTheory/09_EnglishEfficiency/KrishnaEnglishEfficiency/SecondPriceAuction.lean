/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.ClockAuction

/-!
# The second-price auction with interdependent values

Krishna, *Auction Theory*, pp. 133, 136 and 143.

Each bidder submits a bid that depends on his own signal only. The highest bidder wins, with ties
broken uniformly at random, and pays the highest bid of the others. With two bidders the English
auction and the second-price auction are strategically equivalent (`twoBidder_payoff`,
`twoBidder_equilibrium`, `twoBidder_efficient`): the plan of a bidder is used only while both are
active, so it reduces to one number.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The highest bidders. -/
noncomputable def highBidders (b : ι → ℝ) : Finset ι := Finset.univ.filter fun i => ∀ k, b k ≤ b i

/-- The highest bid of the others (`0` if there are none). -/
noncomputable def rivalBid (b : ι → ℝ) (i : ι) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).sup' h b else 0

/-- The payoff of bidder `i` in the second-price auction at the signals `x` with bids `b`. -/
noncomputable def secondPricePayoff (V : Valuations ι) (x : ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ highBidders b then (V.v i x - rivalBid b i) / ((highBidders b).card : ℝ) else 0

/-- **Ex post equilibrium of the second-price auction**: at every signal profile no bidder gains by
another nonnegative bid. The bidding strategy `B i` maps signals to bids. -/
def IsSecondPriceEquilibrium (V : Valuations ι) (B : ι → ℝ → ℝ) : Prop :=
  ∀ x ∈ V.box, ∀ i, ∀ d : ℝ, 0 ≤ d →
    secondPricePayoff V x (Function.update (fun k => B k (x k)) i d) i ≤
      secondPricePayoff V x (fun k => B k (x k)) i

/-- **Efficiency of the second-price auction**: the object always goes to a bidder with a maximal
value. -/
def IsSecondPriceEfficient (V : Valuations ι) (B : ι → ℝ → ℝ) : Prop :=
  ∀ x ∈ V.box, ∀ i ∈ highBidders (fun k => B k (x k)), IsMaximal V.v x i

omit [DecidableEq ι] in
/-- Membership in the set of highest bidders. -/
theorem mem_highBidders {b : ι → ℝ} {i : ι} : i ∈ highBidders b ↔ ∀ k, b k ≤ b i := by
  simp [highBidders]

/-- With two bidders, each has one rival. -/
theorem rivalBid_two (h2 : Fintype.card ι = 2) (b : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    rivalBid b i = b j := by
  have h : Finset.univ.erase i = {j} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2
      (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩)) ?_).symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, h2, Finset.card_singleton]
  have hne : (Finset.univ.erase i).Nonempty := by rw [h]; exact Finset.singleton_nonempty j
  simp only [rivalBid, hne, ↓reduceDIte]
  simp [h]

/-- The bid that corresponds to a plan when there are two bidders: the exit price while both are
active. -/
def planBid (s : ι → ExitPlan ι) (i : ι) : ℝ := max (s i Finset.univ 0) 0

/-- **Outcomes coincide with two bidders** (Krishna, pp. 133, 136): the winners of the English
auction are the highest bidders, and a winner pays the bid of the other. -/
theorem twoBidder_outcome (h2 : Fintype.card ι = 2) (s : ι → ExitPlan ι) :
    winners s = highBidders (planBid s) ∧
      ∀ i ∈ winners s, salePrice s = rivalBid (planBid s) i := by
  have hpl : ∀ i, plannedExit s (clockStage s 0) i = planBid s i := fun i => rfl
  have hact : (clockStage s 0).active = Finset.univ := rfl
  have hcard : (clockStage s 0).active.card = 2 := by rw [hact, Finset.card_univ, h2]
  have hle : ∀ i, nextExit s (clockStage s 0) ≤ planBid s i := fun i =>
    nextExit_le s (Finset.mem_univ i)
  have hlv : ∀ i, i ∈ leavers s (clockStage s 0) ↔ planBid s i = nextExit s (clockStage s 0) := by
    intro i
    rw [leavers, Finset.mem_filter, hpl]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hother : ∀ i : ι, ∃ j, j ≠ i := fun i =>
    Fintype.exists_ne_of_one_lt_card (by omega) i
  by_cases ho : IsOver s (clockStage s 0)
  · have hall : ∀ i, planBid s i = nextExit s (clockStage s 0) := fun i =>
      (hlv i).1 (by rw [ho.resolve_left (by omega)]; exact Finset.mem_univ i)
    have hfin : clockFinal s = clockStage s 0 := clockStage_eq_of_over (Nat.zero_le _) ho
    constructor
    · rw [winners, hfin, hact]
      ext i
      simp only [Finset.mem_univ, mem_highBidders, true_iff]
      exact fun k => by rw [hall k, hall i]
    · intro i _
      obtain ⟨j, hj⟩ := hother i
      rw [rivalBid_two h2 _ hj, hall j]
      simp only [salePrice, hfin, hcard]
      norm_num
  · -- one bidder leaves first, and the other wins
    obtain ⟨k, hk⟩ := leavers_nonempty s (σ := clockStage s 0) (Finset.card_pos.1 (by omega))
    obtain ⟨l, hl⟩ : ∃ l, l ∉ leavers s (clockStage s 0) := by
      by_contra h
      push Not at h
      exact ho (Or.inr (Finset.Subset.antisymm (leavers_subset s _) fun i _ => h i))
    have hkl : k ≠ l := fun h => hl (h ▸ hk)
    have huniv : ∀ i, i = k ∨ i = l := by
      intro i
      by_contra h
      rw [not_or] at h
      have h3 : ({i, k, l} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hkl]
      have := Finset.card_le_univ ({i, k, l} : Finset ι)
      omega
    have hs1 : clockStage s 1 = ⟨(clockStage s 0).active \ leavers s (clockStage s 0),
        fun i => if i ∈ leavers s (clockStage s 0) then nextExit s (clockStage s 0) else
          (clockStage s 0).exits i, nextExit s (clockStage s 0)⟩ := by
      rw [clockStage_succ, clockStep_not_over ho]
    have hact1 : (clockStage s 1).active = {l} := by
      rw [hs1]
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        exact (huniv i).resolve_left fun h' => h (h' ▸ hk)
      · rintro rfl
        exact ⟨Finset.mem_univ _, hl⟩
    have ho1 : IsOver s (clockStage s 1) := Or.inl (by rw [hact1, Finset.card_singleton])
    have hfin : clockFinal s = clockStage s 1 := clockStage_eq_of_over (by omega) ho1
    have hw : winners s = {l} := by rw [winners, hfin, hact1]
    have hbk := (hlv k).1 hk
    have hlt : planBid s k < planBid s l := by
      rw [hbk]
      exact lt_of_le_of_ne (hle l) fun h => hl ((hlv l).2 h.symm)
    constructor
    · rw [hw]
      ext i
      rw [Finset.mem_singleton, mem_highBidders]
      constructor
      · rintro rfl m
        rcases huniv m with rfl | rfl
        · exact hlt.le
        · exact le_rfl
      · intro h
        exact (huniv i).resolve_left fun h' => absurd (h l) (not_le.2 (h' ▸ hlt))
    · intro i hi
      rw [hw, Finset.mem_singleton] at hi
      rw [hi, rivalBid_two h2 _ hkl, hbk]
      simp only [salePrice, hfin, hact1, Finset.card_singleton, le_refl, ↓reduceIte]
      rw [hs1]

/-- **Strategic equivalence with two bidders: payoffs** (Krishna, pp. 133, 136). -/
theorem twoBidder_payoff (h2 : Fintype.card ι = 2) (V : Valuations ι) (x : ι → ℝ)
    (s : ι → ExitPlan ι) (i : ι) :
    englishPayoff V x s i = secondPricePayoff V x (planBid s) i := by
  obtain ⟨h, h'⟩ := twoBidder_outcome h2 s
  rw [englishPayoff, secondPricePayoff, ← h]
  by_cases hi : i ∈ winners s
  · simp only [hi, ↓reduceIte, h' i hi]
  · simp only [hi, ↓reduceIte]

/-- **Strategic equivalence with two bidders: equilibria** (Krishna, pp. 133, 136). A strategy
profile is an ex post equilibrium of the English auction if and only if the corresponding bids are
one in the second-price auction. -/
theorem twoBidder_equilibrium (h2 : Fintype.card ι = 2) (V : Valuations ι)
    (β : ι → ℝ → ExitPlan ι) : IsExPostEquilibrium V β ↔
      IsSecondPriceEquilibrium V fun i t => max (β i t Finset.univ 0) 0 := by
  have hupd : ∀ (s : ι → ExitPlan ι) (i : ι) (d : ExitPlan ι),
      planBid (Function.update s i d) =
        Function.update (planBid s) i (max (d Finset.univ 0) 0) := by
    intro s i d
    funext k
    by_cases hk : k = i
    · subst hk; simp [planBid]
    · simp [planBid, hk]
  constructor
  · intro h x hx i d hd
    have := h x hx i fun _ _ => d
    rw [twoBidder_payoff h2, twoBidder_payoff h2, hupd, max_eq_left hd] at this
    exact this
  · intro h x hx i d
    rw [twoBidder_payoff h2, twoBidder_payoff h2, hupd]
    exact h x hx i _ (le_max_right _ _)

/-- **Strategic equivalence with two bidders: efficiency** (Krishna, pp. 133, 136). -/
theorem twoBidder_efficient (h2 : Fintype.card ι = 2) (V : Valuations ι)
    (β : ι → ℝ → ExitPlan ι) : IsEfficient V β ↔
      IsSecondPriceEfficient V fun i t => max (β i t Finset.univ 0) 0 := by
  refine forall₂_congr fun x _ => ?_
  rw [(twoBidder_outcome h2 (plansAt β x)).1]
  rfl

end Krishna.EnglishEfficiency
