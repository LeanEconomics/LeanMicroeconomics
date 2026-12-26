/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.ValueFunction

/-!
# Sealed-bid auctions with interdependent values

Krishna, *Auction Theory*, §6.1-§6.2 (pp. 85-89).

* `sealedBidGame A S v`: the auction `A` as a game of incomplete information in which bidder `i`'s
  value is `v_i(x)`. The private values game of Chapter 2 is the case `v_i(x) = x_i`.
* `SymmetricModel.IsSymmetricEq M A β`: all bidders following `β` is a Bayesian-Nash equilibrium.
  At every signal with positive marginal density the bid `β(x)` is optimal against *all* real bids,
  where a bid below the reserve price means staying out.
* `interim_eq_setIntegral`: the expected profit from a bid `b` against rivals who follow an
  increasing strategy `β` is `∫_{β(y) < b} (v(x, y) - p) dG(y | x)`, where `p` is the price at the
  bids `b` and `β(y)`. This is the formula `Π(b, x)` on pp. 89 and 94.
* `SymmetricModel.expRevenue`: the expected revenue.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **A sealed-bid auction with interdependent values** (Krishna, pp. 85-86) as a game of incomplete
information: bidder `i` knows the signal `x_i`, and the object is worth `v_i(x)` to him. -/
noncomputable def sealedBidGame {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Format ι)
    (S : SignalStructure fun _ : ι => ℝ) (v : ι → (ι → ℝ) → ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ) where
  signals := S
  payoff i b x := A.payoff b i (v i x)

/-- **Private values** (Krishna, p. 86) are the special case `v_i(x) = x_i`. -/
theorem sealedBidGame_private {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Format ι)
    (S : SignalStructure fun _ : ι => ℝ) : sealedBidGame A S (fun i x => x i) = A.game S := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] in
/-- A format in which losers pay nothing and the winner pays an amount that depends on his bid and
the highest competing bid. -/
structure PaysByHighest (A : Format ι) (p : ℝ → ℝ → ℝ) : Prop where
  lose : ∀ b i, A.payLose b i = 0
  win : ∀ b i, A.payWin b i = p (b i) (highestRival b i)

theorem firstPrice_paysByHighest {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    PaysByHighest (firstPrice ι r) fun b _ => b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem secondPrice_paysByHighest {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    PaysByHighest (secondPrice ι r) fun _ y => max r y := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The highest of the others' signals. -/
theorem highestRival_eq_orderStat {k : ℕ} (x : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    highestRival x i = orderStat 1 (i.removeNth x) :=
  (orderStat_comp_equiv (finSuccAboveEquiv i) 1 fun j : {j // j ≠ i} => x j).symm

/-- The highest bid of the others is the bid of the other with the highest signal. -/
theorem highestRival_comp {k : ℕ} {ω : EReal} {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport ω))
    {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω) (i : Fin (k + 2)) :
    highestRival (fun j => β (x j)) i = β (highestRival x i) := by
  obtain ⟨j, hj, he⟩ := exists_highestRival_eq x i
  refine le_antisymm ((highestRival_le_iff _ i _).2 fun l hl => ?_) ?_
  · rw [he]
    exact hβ (mem_cube.1 hx l) (mem_cube.1 hx j) (he ▸ le_highestRival x hl)
  · rw [he]; exact le_highestRival (fun j => β (x j)) hj

theorem highestRival_mem {k : ℕ} {ω : EReal} {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω)
    (i : Fin (k + 2)) : highestRival x i ∈ closedSupport ω := by
  obtain ⟨j, -, he⟩ := exists_highestRival_eq x i
  rw [he]; exact mem_cube.1 hx j

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- The auction `A` in the symmetric model. -/
noncomputable def auction (A : Format (Fin (k + 2))) :
    IncompleteGame (fun _ : Fin (k + 2) => ℝ) (fun _ : Fin (k + 2) => ℝ) :=
  sealedBidGame A M.signals M.val

/-- **Symmetric equilibrium** (Krishna, pp. 88-89): all bidders following `β` is a Bayesian-Nash
equilibrium of the auction `A`. The bid `β(x)` is optimal against all other bids at every signal `x`
with positive marginal density. -/
def IsSymmetricEq (A : Format (Fin (k + 2))) (β : ℝ → ℝ) : Prop :=
  (M.auction A).IsBNEOn (fun _ => M.types) fun _ => β

/-- The expected revenue of the auction `A` when all bidders follow `β`. -/
noncomputable def expRevenue (A : Format (Fin (k + 2))) (β : ℝ → ℝ) : ℝ :=
  ∫ x, A.revenueAt (fun j => β (x j)) ∂M.law

/-- The signals at which the strategy `β` bids less than `b`. -/
def below (β : ℝ → ℝ) (b : ℝ) : Set ℝ := {s | s ∈ closedSupport M.ω ∧ β s < b}

variable {M}

theorem measurableSet_below {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω)) (b : ℝ) :
    MeasurableSet (M.below β b) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
  have h := (ordConnected_closedSupport M.ω).out hx.1 hy.1 hz
  exact ⟨h, (hβ h hy.1 hz.2).trans_lt hy.2⟩

theorem below_eq {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) {z : ℝ}
    (hz : z ∈ closedSupport M.ω) : M.below β (β z) = {s | s ∈ closedSupport M.ω ∧ s < z} := by
  ext s
  exact and_congr_right fun h => hβ.lt_iff_lt h hz

/-- A nondecreasing strategy is measurable with respect to the law of the highest signal. -/
theorem aestronglyMeasurable_highestLaw {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω))
    {t : ℝ} (ht : t ∈ M.types) : AEStronglyMeasurable β (M.highestLaw t) := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := M.highestLaw t)
    (measurableSet_closedSupport M.ω) hβ
  rw [Measure.restrict_eq_self_of_ae_mem ((M.ae_highestLaw ht).mono fun _ h => h.1)] at h
  exact h.aestronglyMeasurable

/-- The payoff of a bid that ties with no other bid. -/
theorem payoff_of_no_tie {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω)) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ cube (k + 2) M.ω) (i : Fin (k + 2)) {b : ℝ} (hb : A.reserve ≤ b)
    (hne : ∀ j, j ≠ i → β (x j) ≠ b) (V : ℝ) :
    A.payoff (Function.update (fun j => β (x j)) i b) i V =
      (M.below β b).indicator (fun s => V - p b (β s)) (highestRival x i) := by
  unfold Format.payoff
  rw [hA.lose, hA.win, highestRival_update, highestRival_comp hβ hx, Function.update_self]
  by_cases h : β (highestRival x i) < b
  · rw [Set.indicator_of_mem (show highestRival x i ∈ M.below β b from
      ⟨highestRival_mem hx i, h⟩), winProb_of_forall_lt (by rwa [Function.update_self])]
    · ring
    · intro j hj
      rw [Function.update_self, Function.update_of_ne hj]
      rw [← highestRival_comp hβ hx] at h
      exact (highestRival_lt_iff _ i b).1 h j hj
  · rw [Set.indicator_of_notMem fun h' => h h'.2]
    obtain ⟨j, hj, he⟩ := exists_highestRival_eq x i
    rw [he] at h
    rw [winProb_of_lt (j := j)]
    · ring
    · rw [Function.update_self, Function.update_of_ne hj]
      exact lt_of_le_of_ne (not_lt.1 h) (hne j hj).symm

/-- A bid below the reserve price yields nothing. -/
theorem payoff_of_lt_reserve {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    (a : Fin (k + 2) → ℝ) (i : Fin (k + 2)) (h : a i < A.reserve) (V : ℝ) :
    A.payoff a i V = 0 := by
  unfold Format.payoff
  rw [hA.lose, winProb_of_lt_reserve h]
  ring

theorem interim_of_lt_reserve {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    (β : Fin (k + 2) → ℝ → ℝ) (i : Fin (k + 2)) (t : ℝ) {b : ℝ} (hb : b < A.reserve) :
    (M.auction A).interim β i t b = 0 := by
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  exact payoff_of_lt_reserve hA _ i (by rwa [Function.update_self]) _

/-- Given a type, no rival makes the bid `b`, if the strategy is strictly increasing. -/
theorem ae_no_tie {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) {t : ℝ} (ht : t ∈ M.types)
    (i : Fin (k + 2)) (b : ℝ) : ∀ᵐ x ∂(M.signals.post i t),
      x ∈ cube (k + 2) M.ω ∧ ∀ j, j ≠ i → β (x j) ≠ b := by
  set N : Set ℝ := {s | s ∈ closedSupport M.ω ∧ β s = b}
  have hN : N.Subsingleton := fun a ha c hc => hβ.injOn ha.1 hc.1 (ha.2.trans hc.2.symm)
  have hP : MeasurableSet {x : Fin (k + 2) → ℝ | ∀ l : Fin (k + 1), x l.succ ∉ N} := by
    have : {x : Fin (k + 2) → ℝ | ∀ l : Fin (k + 1), x l.succ ∉ N} =
        ⋂ l : Fin (k + 1), (fun x : Fin (k + 2) → ℝ => x l.succ) ⁻¹' Nᶜ := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun l => measurable_pi_apply _ hN.measurableSet.compl
  have h1 : ∀ᵐ w ∂(M.belief t), ∀ l : Fin (k + 1),
      (Fin.cons t w : Fin (k + 2) → ℝ) l.succ ∉ N := by
    refine (M.belief_absolutelyContinuous t).ae_le (ae_all_iff.2 fun l => ?_)
    simp only [Fin.cons_succ]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (k + 1) => (volume : Measure ℝ))
      l).ae (measure_eq_zero_iff_ae_notMem.1 (hN.measure_zero volume))
  filter_upwards [M.ae_post ht i hP h1, M.ae_post_mem_cube ht i] with x h hx
  refine ⟨hx, fun j hj he => ?_⟩
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  exact h l ⟨mem_cube.1 hx _, he⟩

/-- **Expected profit** (Krishna, pp. 89 and 94): against rivals who follow the increasing strategy
`β`, a bidder with signal `t` who bids `b` gets
`Π(b, t) = ∫_{β(s) < b} (v(t, s) - p(b, β(s))) dG(s | t)`,
where `p` is the price as a function of his bid and the highest competing bid. The left side is the
interim payoff in the game, an expectation of the ex post payoffs over the others' signals. -/
theorem interim_eq_setIntegral {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2)) {b : ℝ}
    (hb : A.reserve ≤ b)
    (hp : IntegrableOn (fun s => p b (β s)) (M.below β b) (M.highestLaw t)) :
    IntegrableOn (fun s => v t s) (M.below β b) (M.highestLaw t) ∧
    (M.auction A).interim (fun _ => β) i t b =
      ∫ s in M.below β b, (v t s - p b (β s)) ∂(M.highestLaw t) := by
  have hS := measurableSet_below hβ.monotoneOn b
  set φ : ℝ → ℝ := (M.below β b).indicator fun _ => 1
  have hφ : AEStronglyMeasurable φ (M.highestLaw t) :=
    (measurable_const.indicator hS).aestronglyMeasurable
  have hint := M.integrable_u_belief ht
  have hvc : ∀ᵐ s ∂(M.highestLaw t), v t s = M.condVal M.u t s :=
    (M.ae_highestLaw ht).mono fun s hs => hv.eq_condVal t s hs.2
  obtain ⟨e1, e2⟩ := M.integral_mul_highest ht M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    hint hφ
  have i1 : Integrable (fun w => φ (orderStat 1 w) * M.u (Fin.cons t w)) (M.belief t) := by
    refine hint.bdd_mul (c := 1)
      ((measurable_const.indicator hS).comp (measurable_orderStat 1)).aestronglyMeasurable
      (.of_forall fun w => ?_)
    simp only [φ, Set.indicator]
    split_ifs <;> simp
  have i1' := e2.1 i1
  have iv : IntegrableOn (fun s => v t s) (M.below β b) (M.highestLaw t) := by
    rw [← integrable_indicator_iff hS]
    refine i1'.congr ?_
    filter_upwards [hvc] with s hs
    by_cases h : s ∈ M.below β b <;> simp [φ, h, hs]
  refine ⟨iv, ?_⟩
  set ψ : ℝ → ℝ := (M.below β b).indicator fun s => p b (β s)
  have iψ : Integrable ψ (M.highestLaw t) := (integrable_indicator_iff hS).2 hp
  have i2 : Integrable (fun w => ψ (orderStat 1 w)) (M.belief t) :=
    (integrable_map_measure iψ.aestronglyMeasurable (measurable_orderStat 1).aemeasurable).1 iψ
  have e3 : ∫ w, ψ (orderStat 1 w) ∂(M.belief t) = ∫ s, ψ s ∂(M.highestLaw t) :=
    (integral_map (measurable_orderStat 1).aemeasurable iψ.aestronglyMeasurable).symm
  have e4 : (M.auction A).interim (fun _ => β) i t b =
      ∫ x, (φ (orderStat 1 (Fin.tail (ownFirst i x))) * M.u (ownFirst i x) -
        ψ (orderStat 1 (Fin.tail (ownFirst i x)))) ∂(M.signals.post i t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_no_tie hβ ht i b] with x hx
    refine (payoff_of_no_tie hA hβ.monotoneOn hx.1 i hb hx.2 (M.val i x)).trans ?_
    rw [highestRival_eq_orderStat, ownFirst, Fin.tail_cons]
    by_cases h : orderStat 1 (i.removeNth x) ∈ M.below β b
    · simp only [φ, ψ, Set.indicator_of_mem h, one_mul]; rfl
    · simp only [φ, ψ, Set.indicator_of_notMem h, zero_mul, sub_zero]
  rw [e4, M.integral_post ht i fun y => φ (orderStat 1 (Fin.tail y)) * M.u y -
    ψ (orderStat 1 (Fin.tail y))]
  simp only [Fin.tail_cons]
  rw [integral_sub i1 i2, e1, e3, ← integral_sub i1' iψ, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [hvc] with s hs
  by_cases h : s ∈ M.below β b
  · simp only [φ, ψ, Set.indicator_of_mem h, one_mul, hs]
  · simp only [φ, ψ, Set.indicator_of_notMem h, zero_mul, sub_zero]

end SymmetricModel

end Krishna.InterdependentValues
