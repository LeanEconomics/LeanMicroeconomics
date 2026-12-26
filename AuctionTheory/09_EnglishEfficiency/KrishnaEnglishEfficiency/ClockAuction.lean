/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.Valuations
import KrishnaFoundations.IncompleteInformation

/-!
# The English auction as a game

Krishna, *Auction Theory*, Section 9.5, pp. 136-137, and Section 9.6, p. 141.

The price rises from zero. A *plan* of a bidder names the price at which he drops out, given the
set `A` of active bidders and the prices `p_{N∖A}` at which the others dropped out (`ExitPlan`). A
strategy maps his signal to a plan; this is the book's collection of functions
`β_i^A(x_i, p_{N∖A})`.
One round of the auction goes as follows. The active bidders with the lowest planned price leave at
that price (at the current price if they planned a lower one). The others see who left and at what
price, and continue with the plans for the smaller set of active bidders.

*Simultaneous exits*, which the book sets aside (p. 137 and footnote 3), are part of the rules. If
some but not all active bidders leave at the same time, they are all out. If all remaining bidders
leave at the same time, the object goes to one of them, with equal probabilities, at that price.
If one bidder remains he wins, at the price at which the last of the others left.

* `englishPayoff`, `IsExPostEquilibrium` (no bidder can gain by *any* other plan, at any profile of
  signals), `IsEfficient`.
* `isExPostEquilibrium_iff_noRegret`: the link with the games of incomplete information of
  Appendix F.
* `RegularPlans.winners`, `RegularPlans.price`, `RegularPlans.wins`: the outcome when bidders,
  possibly all but one, behave as if each had a fixed exit price.
* `claim_9_6_efficient_iff`: the bidder with the highest value wins if and only if he never leaves.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*}

/-- A contingent plan in the English auction: the price at which the bidder drops out, given the set
of active bidders and the exit prices of the others. (Exit prices of active bidders are reported
as `0`.) -/
abbrev ExitPlan (ι : Type*) := Finset ι → (ι → ℝ) → ℝ

/-- The public state of an English auction: the active bidders, the exit prices of the others, and
the current price. -/
structure ClockState (ι : Type*) where
  active : Finset ι
  exits : ι → ℝ
  clock : ℝ

/-- The price at which bidder `i` intends to leave. It cannot be below the current price. -/
def plannedExit (s : ι → ExitPlan ι) (σ : ClockState ι) (i : ι) : ℝ :=
  max (s i σ.active σ.exits) σ.clock

/-- The next price at which some active bidder leaves. -/
noncomputable def nextExit (s : ι → ExitPlan ι) (σ : ClockState ι) : ℝ :=
  if h : σ.active.Nonempty then σ.active.inf' h (plannedExit s σ) else σ.clock

/-- The bidders who leave at the next exit price. -/
noncomputable def leavers (s : ι → ExitPlan ι) (σ : ClockState ι) : Finset ι :=
  σ.active.filter fun i => plannedExit s σ i = nextExit s σ

/-- The auction is over if at most one bidder is active, or if all active bidders leave at once. -/
def IsOver (s : ι → ExitPlan ι) (σ : ClockState ι) : Prop :=
  σ.active.card ≤ 1 ∨ leavers s σ = σ.active

/-- Leavers are active bidders. -/
theorem leavers_subset (s : ι → ExitPlan ι) (σ : ClockState ι) : leavers s σ ⊆ σ.active :=
  Finset.filter_subset _ _

/-- No active bidder plans to leave before the next exit price. -/
theorem nextExit_le (s : ι → ExitPlan ι) {σ : ClockState ι} {i : ι} (hi : i ∈ σ.active) :
    nextExit s σ ≤ plannedExit s σ i := by
  have h : σ.active.Nonempty := ⟨i, hi⟩
  simp only [nextExit, h, ↓reduceDIte]
  exact Finset.inf'_le _ hi

/-- Somebody leaves at the next exit price. -/
theorem leavers_nonempty (s : ι → ExitPlan ι) {σ : ClockState ι} (h : σ.active.Nonempty) :
    (leavers s σ).Nonempty := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' h (plannedExit s σ)
  exact ⟨i, Finset.mem_filter.2 ⟨hi, by simp only [nextExit, h, ↓reduceDIte, heq]⟩⟩

/-- The next exit price is not below the current price. -/
theorem clock_le_nextExit (s : ι → ExitPlan ι) (σ : ClockState ι) : σ.clock ≤ nextExit s σ := by
  by_cases h : σ.active.Nonempty
  · obtain ⟨i, hi⟩ := leavers_nonempty s h
    rw [← (Finset.mem_filter.1 hi).2]
    exact le_max_right _ _
  · simp only [nextExit, h, ↓reduceDIte, le_refl]

variable [DecidableEq ι]

open Classical in
/-- One round of the English auction. -/
noncomputable def clockStep (s : ι → ExitPlan ι) (σ : ClockState ι) : ClockState ι :=
  if IsOver s σ then σ else
    ⟨σ.active \ leavers s σ, fun i => if i ∈ leavers s σ then nextExit s σ else σ.exits i,
      nextExit s σ⟩

/-- A finished auction does not change. -/
theorem clockStep_over {s : ι → ExitPlan ι} {σ : ClockState ι} (h : IsOver s σ) :
    clockStep s σ = σ := by simp only [clockStep, h, ↓reduceIte]

/-- A round of an unfinished auction. -/
theorem clockStep_not_over {s : ι → ExitPlan ι} {σ : ClockState ι} (h : ¬ IsOver s σ) :
    clockStep s σ = ⟨σ.active \ leavers s σ,
      fun i => if i ∈ leavers s σ then nextExit s σ else σ.exits i, nextExit s σ⟩ := by
  simp only [clockStep, h, ↓reduceIte]

/-- Nobody returns to the auction. -/
theorem clockStep_active_subset (s : ι → ExitPlan ι) (σ : ClockState ι) :
    (clockStep s σ).active ⊆ σ.active := by
  by_cases h : IsOver s σ
  · rw [clockStep_over h]
  · rw [clockStep_not_over h]; exact Finset.sdiff_subset

variable [Fintype ι]

variable (ι) in
/-- The start of the auction: everybody is active and the price is zero. -/
def clockInit : ClockState ι := ⟨Finset.univ, 0, 0⟩

/-- The state after `n` rounds. -/
noncomputable def clockStage (s : ι → ExitPlan ι) (n : ℕ) : ClockState ι :=
  (clockStep s)^[n] (clockInit ι)

/-- The state at the end. Every round removes a bidder, so there are at most as many rounds as
bidders. -/
noncomputable def clockFinal (s : ι → ExitPlan ι) : ClockState ι := clockStage s (Fintype.card ι)

/-- The bidders among whom the object is allotted at random; a single one unless the last bidders
left simultaneously. -/
noncomputable def winners (s : ι → ExitPlan ι) : Finset ι := (clockFinal s).active

/-- The price: the current price if one bidder remains, and the common exit price if the last
bidders left simultaneously. -/
noncomputable def salePrice (s : ι → ExitPlan ι) : ℝ :=
  if (clockFinal s).active.card ≤ 1 then (clockFinal s).clock else nextExit s (clockFinal s)

/-- The next stage. -/
theorem clockStage_succ (s : ι → ExitPlan ι) (n : ℕ) :
    clockStage s (n + 1) = clockStep s (clockStage s n) :=
  Function.iterate_succ_apply' _ _ _

/-- The first stage. -/
theorem clockStage_zero (s : ι → ExitPlan ι) : clockStage s 0 = clockInit ι := rfl

/-- The set of active bidders shrinks. -/
theorem clockStage_antitone (s : ι → ExitPlan ι) {m n : ℕ} (h : m ≤ n) :
    (clockStage s n).active ⊆ (clockStage s m).active := by
  induction n, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih =>
    rw [clockStage_succ]
    exact (clockStep_active_subset s _).trans ih

/-- Once the auction is over, the state is final. -/
theorem clockStage_eq_of_over {s : ι → ExitPlan ι} {m n : ℕ} (h : m ≤ n)
    (ho : IsOver s (clockStage s m)) : clockStage s n = clockStage s m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [clockStage_succ, ih, clockStep_over ho]

/-- While the auction lasts, at least one bidder leaves in each round. -/
theorem clockStage_card (s : ι → ExitPlan ι) (n : ℕ) :
    IsOver s (clockStage s n) ∨ (clockStage s n).active.card + n ≤ Fintype.card ι := by
  induction n with
  | zero => exact Or.inr (by simp [clockStage_zero, clockInit])
  | succ n ih =>
    by_cases ho : IsOver s (clockStage s n)
    · rw [clockStage_succ, clockStep_over ho]; exact Or.inl ho
    · right
      have h1 := ih.resolve_left ho
      have hne : (clockStage s n).active.Nonempty := by
        rw [← Finset.card_pos]
        have : ¬ (clockStage s n).active.card ≤ 1 := fun h => ho (Or.inl h)
        omega
      rw [clockStage_succ, clockStep_not_over ho]
      have h2 := Finset.card_sdiff_of_subset (leavers_subset s (clockStage s n))
      have h3 := (leavers_nonempty s hne).card_pos
      have h4 := Finset.card_le_card (leavers_subset s (clockStage s n))
      simp only at h2 ⊢
      omega

/-- The final state is indeed final. -/
theorem clockFinal_over (s : ι → ExitPlan ι) : IsOver s (clockFinal s) := by
  rcases clockStage_card s (Fintype.card ι) with h | h
  · exact h
  · exact Or.inl (by rw [clockFinal]; omega)

/-- Somebody is always active. -/
theorem clockStage_nonempty [Nonempty ι] (s : ι → ExitPlan ι) (n : ℕ) :
    (clockStage s n).active.Nonempty := by
  induction n with
  | zero => exact Finset.univ_nonempty
  | succ n ih =>
    rw [clockStage_succ]
    by_cases ho : IsOver s (clockStage s n)
    · rw [clockStep_over ho]; exact ih
    · rw [clockStep_not_over ho]
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact ho (Or.inr (Finset.Subset.antisymm (leavers_subset s _) h))

/-- The object is always sold. -/
theorem winners_nonempty [Nonempty ι] (s : ι → ExitPlan ι) : (winners s).Nonempty :=
  clockStage_nonempty s _

/-- A bidder who leaves while others stay does not win. -/
theorem notMem_winners {s : ι → ExitPlan ι} {n : ℕ} {i : ι}
    (hi : i ∈ leavers s (clockStage s n)) (ho : ¬ IsOver s (clockStage s n)) :
    i ∉ winners s := by
  intro hw
  have h1 : i ∉ (clockStage s (n + 1)).active := by
    rw [clockStage_succ, clockStep_not_over ho]
    exact fun h => (Finset.mem_sdiff.1 h).2 hi
  rcases le_total (n + 1) (Fintype.card ι) with h | h
  · exact h1 (clockStage_antitone s h hw)
  · rw [clockStage_eq_of_over h (clockFinal_over s)] at h1
    exact h1 hw

/-- If all remaining bidders leave simultaneously, all of them have the same chance to win. -/
theorem winners_eq_of_over {s : ι → ExitPlan ι} {n : ℕ} (ho : IsOver s (clockStage s n)) :
    winners s = (clockStage s n).active := by
  rcases le_total n (Fintype.card ι) with h | h
  · rw [winners, clockFinal, clockStage_eq_of_over h ho]
  · rw [winners, clockFinal, clockStage_eq_of_over h (clockFinal_over s)]

/-- **An equilibrium is efficient if and only if the bidder with the highest value never drops out**
(Krishna, p. 141). At a given profile let `w` be the bidder with the highest value. He wins for
sure if and only if, at every stage with at least two active bidders, he is not among those who
leave. -/
theorem claim_9_6_efficient_iff (s : ι → ExitPlan ι) (w : ι) :
    winners s = {w} ↔
      ∀ n, 2 ≤ (clockStage s n).active.card → w ∉ leavers s (clockStage s n) := by
  constructor
  · intro hw n hn hmem
    by_cases ho : IsOver s (clockStage s n)
    · rw [winners_eq_of_over ho] at hw
      rw [hw, Finset.card_singleton] at hn
      omega
    · exact notMem_winners hmem ho (by rw [hw]; exact Finset.mem_singleton_self w)
  · intro h
    have : Nonempty ι := ⟨w⟩
    have hact : ∀ n, w ∈ (clockStage s n).active := by
      intro n
      induction n with
      | zero => exact Finset.mem_univ w
      | succ n ih =>
        rw [clockStage_succ]
        by_cases ho : IsOver s (clockStage s n)
        · rw [clockStep_over ho]; exact ih
        · rw [clockStep_not_over ho]
          refine Finset.mem_sdiff.2 ⟨ih, h n ?_⟩
          by_contra hc
          exact ho (Or.inl (by omega))
    have hf := hact (Fintype.card ι)
    have hcard : (clockFinal s).active.card ≤ 1 := by
      by_contra hc
      rcases clockFinal_over s with ho | ho
      · exact hc ho
      · refine h (Fintype.card ι) (by rw [← clockFinal]; omega) ?_
        rw [← clockFinal, ho]; exact hf
    exact (Finset.card_le_one_iff_subset_singleton.1 hcard).elim fun a ha => by
      have h1 : w = a := Finset.mem_singleton.1 (ha hf)
      rw [h1] at hf ⊢
      exact Finset.Subset.antisymm ha (Finset.singleton_subset_iff.2 hf)

/-! ### Payoffs, equilibrium and efficiency -/

/-- The payoff of bidder `i` at the signals `x` if the plans `s` are carried out: his chance of
getting the object, times his value less the price. -/
noncomputable def englishPayoff (V : Valuations ι) (x : ι → ℝ) (s : ι → ExitPlan ι) (i : ι) : ℝ :=
  if i ∈ winners s then (V.v i x - salePrice s) / ((winners s).card : ℝ) else 0

/-- The plans carried out at the signals `x` under the strategies `β`. The strategy `β i` maps the
signal of bidder `i` to his plan. -/
def plansAt (β : ι → ℝ → ExitPlan ι) (x : ι → ℝ) : ι → ExitPlan ι := fun i => β i (x i)

/-- **Ex post equilibrium** of the English auction (Krishna, pp. 131, 137): at every signal profile,
even if all signals were known, no bidder gains by following any other plan while the others follow
their strategies. -/
def IsExPostEquilibrium (V : Valuations ι) (β : ι → ℝ → ExitPlan ι) : Prop :=
  ∀ x ∈ V.box, ∀ i, ∀ d : ExitPlan ι,
    englishPayoff V x (Function.update (plansAt β x) i d) i ≤ englishPayoff V x (plansAt β x) i

/-- **Efficiency**: at every signal profile the object goes to a bidder with a maximal value,
whatever the outcome of a random draw. -/
def IsEfficient (V : Valuations ι) (β : ι → ℝ → ExitPlan ι) : Prop :=
  ∀ x ∈ V.box, ∀ i ∈ winners (plansAt β x), IsMaximal V.v x i

open Krishna.Foundations in
/-- The English auction as a game of incomplete information in the sense of Appendix F: actions are
plans, and signals lie in `[0, ω_i]`, with any distribution `S`. -/
noncomputable def englishGame (V : Valuations ι)
    (S : SignalStructure fun i => Set.Icc (0 : ℝ) (V.ω i)) :
    IncompleteGame (fun _ : ι => ExitPlan ι) fun i => Set.Icc (0 : ℝ) (V.ω i) where
  signals := S
  payoff i a x := englishPayoff V (fun j => (x j : ℝ)) a i

open Krishna.Foundations in
/-- **Equilibrium does not depend on the distribution of signals** (Krishna, pp. 130, 143). For
every distribution of the signals, `β` is an ex post equilibrium in the sense above if and only if
it has the no-regret property of Appendix F. -/
theorem isExPostEquilibrium_iff_noRegret (V : Valuations ι) (β : ι → ℝ → ExitPlan ι)
    (S : SignalStructure fun i => Set.Icc (0 : ℝ) (V.ω i)) :
    IsExPostEquilibrium V β ↔ (englishGame V S).NoRegret fun i t => β i t := by
  constructor
  · intro h i x d
    exact h (fun j => (x j : ℝ)) ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩ i d
  · intro h x hx i d
    exact h i (fun j => ⟨x j, hx.1 j, hx.2 j⟩) d

open Krishna.Foundations in
/-- An ex post equilibrium is a Bayesian-Nash equilibrium without regret for every distribution of
signals, provided the interim payoffs of all plans exist. -/
theorem IsExPostEquilibrium.isExPost {V : Valuations ι} {β : ι → ℝ → ExitPlan ι}
    (h : IsExPostEquilibrium V β) (S : SignalStructure fun i => Set.Icc (0 : ℝ) (V.ω i))
    (hint : (englishGame V S).InterimIntegrable fun i t => β i t) :
    (englishGame V S).IsExPost fun i t => β i t :=
  ((isExPostEquilibrium_iff_noRegret V β S).1 h).isExPost hint

/-! ### Bidders with fixed exit prices -/

/-- The plans `s` of all bidders outside `J` are *regular* with exit prices `τ`. While the bidders
in `J` are active and the others have left at the prices `τ` in increasing order, the bidders with
the lowest `τ_i` plan to leave at `τ_i`, and those with a higher `τ_i` plan to stay longer. What
they plan exactly may depend on the history. -/
def RegularPlans (J : Finset ι) (τ : ι → ℝ) (s : ι → ExitPlan ι) : Prop :=
  ∀ (A : Finset ι) (q : ι → ℝ), 2 ≤ A.card → J ⊆ A → (∀ k, k ∉ A → q k = τ k) →
    (∀ k ∈ A, q k = 0) → (∀ k, k ∉ A → ∀ i ∈ A \ J, τ k < τ i) →
    ∀ t, (∀ i ∈ A \ J, t ≤ τ i) → (∃ i ∈ A \ J, t = τ i) →
      ∀ i ∈ A \ J, (τ i = t → s i A q = t) ∧ (t < τ i → t < s i A q)

/-- The states that can be reached with regular plans while the bidders in `J` are active. -/
structure RegularState (J : Finset ι) (τ : ι → ℝ) (σ : ClockState ι) : Prop where
  subset : J ⊆ σ.active
  exits_out : ∀ k, k ∉ σ.active → σ.exits k = τ k
  exits_in : ∀ k ∈ σ.active, σ.exits k = 0
  order : ∀ k, k ∉ σ.active → ∀ i ∈ σ.active \ J, τ k < τ i
  clock_le : ∀ i ∈ σ.active \ J, σ.clock ≤ τ i
  le_clock : ∀ k, k ∉ σ.active → τ k ≤ σ.clock
  clock_eq : (σ.active = Finset.univ ∧ σ.clock = 0) ∨ ∃ k, k ∉ σ.active ∧ σ.clock = τ k

variable {J : Finset ι} {τ : ι → ℝ} {s : ι → ExitPlan ι}

/-- One round with regular plans: the bidders outside `J` with the lowest exit price `t` plan to
leave at `t`, the others later. -/
theorem RegularPlans.round (hs : RegularPlans J τ s) {σ : ClockState ι} (hσ : RegularState J τ σ)
    (hc : 2 ≤ σ.active.card) (hJ : J.card ≤ 1) :
    ∃ t, (∃ i ∈ σ.active \ J, t = τ i) ∧ (∀ i ∈ σ.active \ J, t ≤ τ i) ∧ nextExit s σ ≤ t ∧
      ∀ i ∈ σ.active \ J, (τ i = t → plannedExit s σ i = t) ∧
        (t < τ i → t < plannedExit s σ i) := by
  have hne : (σ.active \ J).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hσ.subset]
    omega
  obtain ⟨i₀, hi₀, hmin⟩ := (σ.active \ J).exists_min_image τ hne
  have hreg := hs σ.active σ.exits hc hσ.subset hσ.exits_out hσ.exits_in hσ.order (τ i₀) hmin
    ⟨i₀, hi₀, rfl⟩
  have hplan : ∀ i ∈ σ.active \ J, (τ i = τ i₀ → plannedExit s σ i = τ i₀) ∧
      (τ i₀ < τ i → τ i₀ < plannedExit s σ i) := by
    intro i hi
    refine ⟨fun h => ?_, fun h => ((hreg i hi).2 h).trans_le (le_max_left _ _)⟩
    rw [plannedExit, (hreg i hi).1 h]
    exact max_eq_left (hσ.clock_le i₀ hi₀)
  refine ⟨τ i₀, ⟨i₀, hi₀, rfl⟩, hmin, ?_, hplan⟩
  rw [← (hplan i₀ hi₀).1 rfl]
  exact nextExit_le s (Finset.mem_sdiff.1 hi₀).1

/-- If no bidder in `J` leaves, those outside `J` with the lowest exit price `t` leave at `t`. -/
theorem RegularPlans.leavers (hs : RegularPlans J τ s) {σ : ClockState ι}
    (hσ : RegularState J τ σ) (hc : 2 ≤ σ.active.card) (hJ : J.card ≤ 1)
    (hstay : ∀ i ∈ leavers s σ, i ∉ J) :
    (∀ i ∈ σ.active \ J, nextExit s σ ≤ τ i) ∧
      ∀ i, i ∈ leavers s σ ↔ i ∈ σ.active \ J ∧ τ i = nextExit s σ := by
  obtain ⟨t, -, hmin, hle, hplan⟩ := hs.round hσ hc hJ
  have hlv : ∀ i ∈ EnglishEfficiency.leavers s σ, i ∈ σ.active \ J ∧
      plannedExit s σ i = nextExit s σ := fun i hi =>
    ⟨Finset.mem_sdiff.2 ⟨leavers_subset s σ hi, hstay i hi⟩, (Finset.mem_filter.1 hi).2⟩
  have hkey : ∀ i ∈ EnglishEfficiency.leavers s σ, τ i = t ∧ nextExit s σ = t := by
    intro i hi
    obtain ⟨h1, h2⟩ := hlv i hi
    rcases (hmin i h1).eq_or_lt with h | h
    · exact ⟨h.symm, by rw [← h2, (hplan i h1).1 h.symm]⟩
    · have := (hplan i h1).2 h
      linarith
  obtain ⟨i₁, hi₁⟩ := leavers_nonempty s (σ := σ) (Finset.card_pos.1 (by omega))
  have ht := (hkey i₁ hi₁).2
  refine ⟨fun i hi => ht ▸ hmin i hi, fun i => ⟨fun hi => ⟨(hlv i hi).1, ?_⟩, fun hi => ?_⟩⟩
  · rw [(hkey i hi).1, ht]
  · refine Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi.1).1, ?_⟩
    rw [(hplan i hi.1).1 (hi.2.trans ht), ht]

/-- With regular plans every stage is regular until a bidder in `J` leaves. -/
theorem RegularPlans.stage (hs : RegularPlans J τ s) (hτ : ∀ i, 0 ≤ τ i) (hJ : J.card ≤ 1)
    (n : ℕ) : RegularState J τ (clockStage s n) ∨ ¬ J ⊆ (clockStage s n).active := by
  induction n with
  | zero =>
    refine Or.inl ⟨Finset.subset_univ J, fun k hk => absurd (Finset.mem_univ k) hk,
      fun _ _ => rfl, fun k hk => absurd (Finset.mem_univ k) hk, fun i _ => hτ i,
      fun k hk => absurd (Finset.mem_univ k) hk, Or.inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    rcases ih with hσ | hn
    · rw [clockStage_succ]
      set σ := clockStage s n with hσdef
      by_cases ho : IsOver s σ
      · rw [clockStep_over ho]; exact Or.inl hσ
      · have hc : 2 ≤ σ.active.card := by
          by_contra h
          exact ho (Or.inl (by omega))
        rw [clockStep_not_over ho]
        by_cases hstay : ∀ i ∈ EnglishEfficiency.leavers s σ, i ∉ J
        · left
          obtain ⟨hmin, hiff⟩ := hs.leavers hσ hc hJ hstay
          have hout : ∀ k, k ∉ σ.active \ EnglishEfficiency.leavers s σ →
              k ∉ σ.active ∨ k ∈ EnglishEfficiency.leavers s σ := by
            intro k hk
            by_contra h
            rw [not_or, not_not] at h
            exact hk (Finset.mem_sdiff.2 h)
          have hτle : ∀ k, k ∉ σ.active \ EnglishEfficiency.leavers s σ → τ k ≤ nextExit s σ := by
            intro k hk
            rcases hout k hk with h | h
            · exact (hσ.le_clock k h).trans (clock_le_nextExit s σ)
            · exact ((hiff k).1 h).2.le
          have hin : ∀ i ∈ (σ.active \ EnglishEfficiency.leavers s σ) \ J, nextExit s σ < τ i := by
            intro i hi
            obtain ⟨hi1, hiJ⟩ := Finset.mem_sdiff.1 hi
            obtain ⟨hiA, hil⟩ := Finset.mem_sdiff.1 hi1
            have hiAJ := Finset.mem_sdiff.2 ⟨hiA, hiJ⟩
            exact lt_of_le_of_ne (hmin i hiAJ) fun h => hil ((hiff i).2 ⟨hiAJ, h.symm⟩)
          refine ⟨fun i hi => Finset.mem_sdiff.2 ⟨hσ.subset hi, fun h => hstay i h hi⟩, ?_, ?_, ?_,
            fun i hi => (hin i hi).le, hτle, ?_⟩
          · intro k hk
            by_cases hkl : k ∈ EnglishEfficiency.leavers s σ
            · simp only [hkl, ↓reduceIte]; exact ((hiff k).1 hkl).2.symm
            · simp only [hkl, ↓reduceIte]
              exact hσ.exits_out k ((hout k hk).resolve_right hkl)
          · intro k hk
            obtain ⟨hkA, hkl⟩ := Finset.mem_sdiff.1 hk
            simp only [hkl, ↓reduceIte]
            exact hσ.exits_in k hkA
          · exact fun k hk i hi => (hτle k hk).trans_lt (hin i hi)
          · right
            obtain ⟨k, hk⟩ := leavers_nonempty s (σ := σ) (Finset.card_pos.1 (by omega))
            exact ⟨k, fun h => (Finset.mem_sdiff.1 h).2 hk, ((hiff k).1 hk).2.symm⟩
        · right
          push Not at hstay
          obtain ⟨i, hi, hiJ⟩ := hstay
          exact fun h => (Finset.mem_sdiff.1 (h hiJ)).2 hi
    · exact Or.inr fun h => hn (h.trans (clockStage_antitone s n.le_succ))

/-- **Outcome with regular plans for all bidders**: the bidders with the highest exit price win, and
the price does not exceed it. -/
theorem RegularPlans.winners (hs : RegularPlans ∅ τ s) (hτ : ∀ i, 0 ≤ τ i) {i : ι}
    (hi : i ∈ EnglishEfficiency.winners s) : (∀ k, τ k ≤ τ i) ∧ salePrice s ≤ τ i := by
  have hσ : RegularState ∅ τ (clockFinal s) :=
    (hs.stage hτ (by simp) (Fintype.card ι)).resolve_right fun h => h (Finset.empty_subset _)
  have hi' : i ∈ (clockFinal s).active \ ∅ :=
    Finset.mem_sdiff.2 ⟨hi, Finset.notMem_empty i⟩
  by_cases hc : (clockFinal s).active.card ≤ 1
  · refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k ∈ (clockFinal s).active
      · rw [Finset.card_le_one.1 hc k hk i hi]
      · exact (hσ.order k hk i hi').le
    · simp only [salePrice, hc, ↓reduceIte]
      exact hσ.clock_le i hi'
  · have ho := (clockFinal_over s).resolve_left hc
    obtain ⟨-, hiff⟩ := hs.leavers hσ (by omega) (by simp) fun i _ => Finset.notMem_empty i
    have hall : ∀ k ∈ (clockFinal s).active, τ k = nextExit s (clockFinal s) := fun k hk =>
      ((hiff k).1 (ho.symm ▸ hk)).2
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k ∈ (clockFinal s).active
      · rw [hall k hk, hall i hi]
      · exact (hσ.order k hk i hi').le
    · simp only [salePrice, hc, ↓reduceIte]
      exact (hall i hi).ge

/-- With regular plans for all bidders, all those with the highest exit price win. -/
theorem RegularPlans.mem_winners (hs : RegularPlans ∅ τ s) (hτ : ∀ i, 0 ≤ τ i) {i : ι}
    (hi : ∀ k, τ k ≤ τ i) : i ∈ EnglishEfficiency.winners s := by
  have : Nonempty ι := ⟨i⟩
  have hσ : RegularState ∅ τ (clockFinal s) :=
    (hs.stage hτ (by simp) (Fintype.card ι)).resolve_right fun h => h (Finset.empty_subset _)
  by_contra hne
  obtain ⟨k, hk⟩ := winners_nonempty s
  exact absurd (hσ.order i hne k (Finset.mem_sdiff.2 ⟨hk, Finset.notMem_empty k⟩)) (not_lt.2 (hi k))

/-- **The price paid by a deviating bidder**: if the plans of all others are regular and `j` wins,
whatever his plan, the price is the highest of the others' exit prices. -/
theorem RegularPlans.price {j : ι} (hs : RegularPlans {j} τ s) (hτ : ∀ i, 0 ≤ τ i)
    (h2 : 1 < Fintype.card ι) (hj : j ∈ EnglishEfficiency.winners s) :
    (∀ k, k ≠ j → τ k ≤ salePrice s) ∧ ∃ k, k ≠ j ∧ salePrice s = τ k := by
  have hσ : RegularState {j} τ (clockFinal s) :=
    (hs.stage hτ (by simp) (Fintype.card ι)).resolve_right fun h =>
      h (Finset.singleton_subset_iff.2 hj)
  by_cases hc : (clockFinal s).active.card ≤ 1
  · have hout : ∀ k, k ≠ j → k ∉ (clockFinal s).active := fun k hk h =>
      hk (Finset.card_le_one.1 hc k h j hj)
    simp only [salePrice, hc, ↓reduceIte]
    refine ⟨fun k hk => hσ.le_clock k (hout k hk), ?_⟩
    rcases hσ.clock_eq with h | ⟨k, hk, h⟩
    · rw [h.1, Finset.card_univ] at hc; omega
    · exact ⟨k, fun h' => hk (h' ▸ hj), h⟩
  · have ho := (clockFinal_over s).resolve_left hc
    obtain ⟨t, ⟨i₀, hi₀, ht⟩, hmin, hle, hplan⟩ := hs.round hσ (by omega) (by simp)
    have hall : ∀ i ∈ (clockFinal s).active, plannedExit s (clockFinal s) i =
        nextExit s (clockFinal s) := fun i hi =>
      (Finset.mem_filter.1 (show i ∈ EnglishEfficiency.leavers s (clockFinal s) from
        ho.symm ▸ hi)).2
    have hnt : nextExit s (clockFinal s) = t := by
      rw [← hall i₀ (Finset.mem_sdiff.1 hi₀).1, (hplan i₀ hi₀).1 ht.symm]
    simp only [salePrice, hc, ↓reduceIte]
    rw [hnt]
    refine ⟨fun k hk => ?_, i₀, fun h => (Finset.mem_sdiff.1 hi₀).2 (by simp [h]), ht⟩
    by_cases hkA : k ∈ (clockFinal s).active
    · by_contra hlt
      have := (hplan k (Finset.mem_sdiff.2 ⟨hkA, by simpa using hk⟩)).2 (not_le.1 hlt)
      rw [hall k hkA, hnt] at this
      exact lt_irrefl _ this
    · exact ht ▸ (hσ.order k hkA i₀ hi₀).le

/-- **A bidder who always stays longer than the next exit wins alone.** -/
theorem RegularPlans.wins {j : ι} (hs : RegularPlans {j} τ s) (hτ : ∀ i, 0 ≤ τ i)
    (hj : ∀ (A : Finset ι) (q : ι → ℝ), 2 ≤ A.card → j ∈ A → (∀ k, k ∉ A → q k = τ k) →
      (∀ k ∈ A, q k = 0) → (∀ k, k ∉ A → ∀ i ∈ A \ {j}, τ k < τ i) →
      ∀ t, (∀ i ∈ A \ {j}, t ≤ τ i) → (∃ i ∈ A \ {j}, t = τ i) → t < s j A q) :
    EnglishEfficiency.winners s = {j} := by
  rw [claim_9_6_efficient_iff]
  have key : ∀ n, RegularState {j} τ (clockStage s n) →
      2 ≤ (clockStage s n).active.card → j ∉ EnglishEfficiency.leavers s (clockStage s n) := by
    intro n hσ hc hmem
    obtain ⟨t, ht, hmin, hle, -⟩ := hs.round hσ hc (by simp)
    have h1 := hj _ _ hc (Finset.singleton_subset_iff.1 hσ.subset) hσ.exits_out hσ.exits_in
      hσ.order t hmin ht
    have h2 := (Finset.mem_filter.1 hmem).2
    have h3 : t < plannedExit s (clockStage s n) j := h1.trans_le (le_max_left _ _)
    linarith
  have hreg : ∀ n, RegularState {j} τ (clockStage s n) := by
    intro n
    induction n with
    | zero => exact (hs.stage hτ (by simp) 0).resolve_right fun h => h (Finset.subset_univ _)
    | succ n ih =>
      refine (hs.stage hτ (by simp) (n + 1)).resolve_right fun h => h ?_
      rw [Finset.singleton_subset_iff, clockStage_succ]
      have hjA := Finset.singleton_subset_iff.1 ih.subset
      by_cases ho : IsOver s (clockStage s n)
      · rw [clockStep_over ho]; exact hjA
      · rw [clockStep_not_over ho]
        refine Finset.mem_sdiff.2 ⟨hjA, key n ih ?_⟩
        by_contra h
        exact ho (Or.inl (by omega))
  exact fun n => key n (hreg n)

end Krishna.EnglishEfficiency
