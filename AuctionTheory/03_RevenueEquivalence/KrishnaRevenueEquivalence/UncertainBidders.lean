/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.RevenueEquivalence

/-!
# Revenue equivalence with an uncertain number of bidders

Krishna, *Auction Theory*, §3.2.2 (pp. 32-33). The potential bidders are the elements of `ι`. A
random set `A` of them takes part. It is independent of the values. A participant knows his value
and that he takes part, not who else does.

* `Participation`: the distribution of the set of participants; `Participation.condE`: expectations
  given that bidder `i` takes part; `Participation.belief`: the probability that he then faces `n`
  others.
* `HasBeliefs`: every participant has the same beliefs `p₀, p₁, …`. `hasBeliefs_of_symmetric`: this
  follows if the distribution of `A` is symmetric. `independentEntry`: each bidder takes part with
  probability `q`; the beliefs are binomial.
* The rules of an auction with a variable set of bidders are a family of formats, one for each set.
  `entryPayoff` is the expected payoff of a participant, `entryRevenue` the expected revenue.
  `entryPayoff_eq` writes the payoff on the space of the values of all potential bidders, and
  `entryPayoff_of_certain` compares with a fixed set of bidders.
* `claim_3_h`: revenue equivalence, for the payments of a participant; `claim_3_h_revenue`: for the
  seller's revenue.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### The set of participants -/

/-- The distribution of the random set of actual bidders (Krishna, pp. 32-33). Every potential
bidder takes part with positive probability; a bidder who never does can be left out. -/
structure Participation (ι : Type*) [Fintype ι] [DecidableEq ι] where
  prob : Finset ι → ℝ
  nonneg : ∀ A, 0 ≤ prob A
  sum_one : ∑ A, prob A = 1
  pos : ∀ i, 0 < ∑ A with i ∈ A, prob A

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Participation

variable (P : Participation ι)

/-- The probability that bidder `i` takes part. -/
noncomputable def inProb (i : ι) : ℝ := ∑ A with i ∈ A, P.prob A

/-- The expectation of `φ` over the set of participants, given that bidder `i` takes part. -/
noncomputable def condE (i : ι) (φ : ∀ A : Finset ι, i ∈ A → ℝ) : ℝ :=
  (∑ A, if h : i ∈ A then P.prob A * φ A h else 0) / P.inProb i

/-- Krishna, p. 33: the probability `p_n` that a participant `i` assigns to facing `n` others. -/
noncomputable def belief (i : ι) (n : ℕ) : ℝ :=
  (∑ A with i ∈ A ∧ A.card = n + 1, P.prob A) / P.inProb i

variable {P}

variable (P) in
theorem inProb_pos (i : ι) : 0 < P.inProb i := P.pos i

theorem condE_mono {i : ι} {φ ψ : ∀ A : Finset ι, i ∈ A → ℝ} (h : ∀ A hA, φ A hA ≤ ψ A hA) :
    P.condE i φ ≤ P.condE i ψ := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ => ?_) (P.inProb_pos i).le
  split_ifs with hA
  · exact mul_le_mul_of_nonneg_left (h A hA) (P.nonneg A)
  · exact le_rfl

theorem condE_nonneg {i : ι} {φ : ∀ A : Finset ι, i ∈ A → ℝ} (h : ∀ A hA, 0 ≤ φ A hA) :
    0 ≤ P.condE i φ := by
  refine div_nonneg (Finset.sum_nonneg fun A _ => ?_) (P.inProb_pos i).le
  split_ifs with hA
  · exact mul_nonneg (P.nonneg A) (h A hA)
  · exact le_rfl

theorem condE_congr {i : ι} {φ ψ : ∀ A : Finset ι, i ∈ A → ℝ} (h : ∀ A hA, φ A hA = ψ A hA) :
    P.condE i φ = P.condE i ψ :=
  le_antisymm (condE_mono fun A hA => (h A hA).le) (condE_mono fun A hA => (h A hA).ge)

theorem condE_mul_sub {i : ι} (φ ψ : ∀ A : Finset ι, i ∈ A → ℝ) (x : ℝ) :
    P.condE i (fun A h => φ A h * x - ψ A h) = P.condE i φ * x - P.condE i ψ := by
  unfold condE
  rw [div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

theorem condE_mul_const {i : ι} (φ : ∀ A : Finset ι, i ∈ A → ℝ) (x : ℝ) :
    P.condE i (fun A h => φ A h * x) = P.condE i φ * x := by
  have h := condE_mul_sub (P := P) φ (fun _ _ => 0) x
  simpa [condE] using h

/-- The expectation of a function of the number of rivals. -/
theorem condE_card (i : ι) (g : ℕ → ℝ) : P.condE i (fun A _ => g (A.card - 1)) =
    ∑ n ∈ Finset.range (Fintype.card ι), P.belief i n * g n := by
  have h1 : ∀ n, P.belief i n * g n =
      (∑ A with i ∈ A ∧ A.card = n + 1, P.prob A * g (A.card - 1)) / P.inProb i := fun n => by
    rw [belief, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_filter.1 hA).2.2, Nat.add_sub_cancel]
  simp only [h1, condE, dite_eq_ite]
  rw [← Finset.sum_div, ← Finset.sum_filter]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun A : Finset ι => i ∈ A)
    (t := Finset.range (Fintype.card ι)) (g := fun A => A.card - 1) fun A hA => ?_]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun A _ => and_congr_right fun hA => ?_)
      fun _ _ => rfl
    have := Finset.card_pos.2 ⟨i, hA⟩
    omega
  · have h2 := Finset.card_pos.2 ⟨i, (Finset.mem_filter.1 hA).2⟩
    have h3 := Finset.card_le_univ A
    exact Finset.mem_range.2 (by omega)

theorem condE_one (i : ι) : P.condE i (fun _ _ => 1) = 1 := by
  simp only [condE, mul_one, dite_eq_ite]
  rw [← Finset.sum_filter]
  exact div_self (P.pos i).ne'

theorem belief_nonneg (i : ι) (n : ℕ) : 0 ≤ P.belief i n :=
  div_nonneg (Finset.sum_nonneg fun A _ => P.nonneg A) (P.inProb_pos i).le

/-- The beliefs are a probability distribution over `0, …, N - 1` rivals. -/
theorem sum_belief (i : ι) : ∑ n ∈ Finset.range (Fintype.card ι), P.belief i n = 1 := by
  have h := condE_card (P := P) i fun _ => 1
  simp only [mul_one] at h
  rw [← h, condE_one]

variable (P) in
/-- Krishna, p. 33: "every actual bidder holds the same beliefs about how many other bidders he
faces". The beliefs are `p`. -/
def HasBeliefs (p : ℕ → ℝ) : Prop := ∀ i n, P.belief i n = p n

/-- Krishna, p. 33: the condition holds if the process is symmetric, that is, the distribution of
the set of participants does not change when the bidders are permuted. -/
theorem hasBeliefs_of_symmetric (hP : ∀ (σ : Equiv.Perm ι) A, P.prob (A.map σ.toEmbedding) =
    P.prob A) (i₀ : ι) : P.HasBeliefs (P.belief i₀) := by
  have key : ∀ (q : ℕ → Prop) [DecidablePred q] (i j : ι),
      ∑ A with i ∈ A ∧ q A.card, P.prob A = ∑ A with j ∈ A ∧ q A.card, P.prob A := by
    intro q _ i j
    have hs : ∀ A : Finset ι, (A.map (Equiv.swap i j).toEmbedding).map
        (Equiv.swap i j).toEmbedding = A := fun A => by
      ext k
      simp [Finset.mem_map_equiv]
    refine Finset.sum_nbij' (fun A => A.map (Equiv.swap i j).toEmbedding)
      (fun A => A.map (Equiv.swap i j).toEmbedding) (fun A hA => ?_) (fun A hA => ?_)
      (fun A _ => hs A) (fun A _ => hs A) fun A _ => (hP _ A).symm
    · simpa [Finset.mem_map_equiv] using hA
    · simpa [Finset.mem_map_equiv] using hA
  intro i n
  have h1 : P.inProb i = P.inProb i₀ := by simpa [inProb] using key (fun _ => True) i i₀
  rw [belief, belief, h1, key (fun k => k = n + 1) i i₀]

end Participation

/-! ### Independent entry -/

/-- The bidders who take part when each does so with probability `q`, independently: an instance. -/
noncomputable def independentEntry (ι : Type*) [Fintype ι] [DecidableEq ι] {q : ℝ} (h0 : 0 < q)
    (h1 : q ≤ 1) : Participation ι where
  prob A := q ^ A.card * (1 - q) ^ (Fintype.card ι - A.card)
  nonneg A := mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (sub_nonneg.2 h1) _)
  sum_one := by
    have h := Finset.sum_pow_mul_eq_add_pow q (1 - q) (Finset.univ : Finset ι)
    rwa [add_sub_cancel, one_pow, Finset.powerset_univ, Finset.card_univ] at h
  pos i := by
    refine Finset.sum_pos' (fun A _ => mul_nonneg (pow_nonneg h0.le _)
      (pow_nonneg (sub_nonneg.2 h1) _)) ⟨Finset.univ, by simp, ?_⟩
    rw [Finset.card_univ, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos h0 _

/-- The binomial probabilities `C(N-1, n) qⁿ (1-q)^{N-1-n}`. -/
noncomputable def binomialBelief (N : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  (N - 1).choose n * q ^ n * (1 - q) ^ (N - 1 - n)

/-- With independent entry a participant faces `n` others with the binomial probability
`C(N-1, n) qⁿ (1-q)^{N-1-n}`. -/
theorem independentEntry_beliefs {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    (independentEntry ι h0 h1).HasBeliefs (binomialBelief (Fintype.card ι) q) := by
  have hcount : ∀ (i : ι) n, (Finset.univ.filter fun A : Finset ι => i ∈ A ∧ A.card = n + 1).card =
      (Fintype.card ι - 1).choose n := fun i n => by
    have hc : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    rw [← hc, ← Finset.card_powersetCard]
    refine Finset.card_nbij' (fun A => A.erase i) (fun A => insert i A) (fun A hA => ?_)
      (fun A hA => ?_) (fun A hA => ?_) fun A hA => ?_
    · have hA' := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2
      refine Finset.mem_coe.2 (Finset.mem_powersetCard.2
        ⟨Finset.erase_subset_erase i (Finset.subset_univ A), ?_⟩)
      rw [Finset.card_erase_of_mem hA'.1, hA'.2, Nat.add_sub_cancel]
    · obtain ⟨h2, h3⟩ := Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)
      have hi : i ∉ A := fun h => (Finset.mem_erase.1 (h2 h)).1 rfl
      refine Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, Finset.mem_insert_self i A, ?_⟩)
      rw [Finset.card_insert_of_notMem hi, h3]
    · exact Finset.insert_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2.1
    · obtain ⟨h2, -⟩ := Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)
      exact Finset.erase_insert fun h => (Finset.mem_erase.1 (h2 h)).1 rfl
  have hsum : ∀ (i : ι) n, (∑ A with i ∈ A ∧ A.card = n + 1, (independentEntry ι h0 h1).prob A) =
      q * ((Fintype.card ι - 1).choose n * q ^ n * (1 - q) ^ (Fintype.card ι - 1 - n)) := by
    intro i n
    rw [Finset.sum_congr rfl (g := fun _ => q ^ (n + 1) * (1 - q) ^ (Fintype.card ι - (n + 1)))
      fun A hA => by
        simp only [independentEntry, (Finset.mem_filter.1 hA).2.2], Finset.sum_const, hcount,
      nsmul_eq_mul, show Fintype.card ι - (n + 1) = Fintype.card ι - 1 - n by omega]
    ring
  intro i n
  have hin : (independentEntry ι h0 h1).inProb i = q := by
    have h2 := Participation.sum_belief (P := independentEntry ι h0 h1) i
    have hpos := (independentEntry ι h0 h1).inProb_pos i
    simp only [Participation.belief, hsum] at h2
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', ← Finset.mul_sum] at h2
    have hN : Fintype.card ι - 1 + 1 = Fintype.card ι := by
      have := Fintype.card_pos_iff.2 ⟨i⟩
      omega
    have h3 := add_pow q (1 - q) (Fintype.card ι - 1)
    rw [hN, add_sub_cancel, one_pow] at h3
    have h4 : ∑ n ∈ Finset.range (Fintype.card ι), ((Fintype.card ι - 1).choose n : ℝ) * q ^ n *
        (1 - q) ^ (Fintype.card ι - 1 - n) = 1 := by
      refine Eq.trans ?_ h3.symm
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4, mul_one] at h2
    exact h2.symm
  rw [Participation.belief, hsum, hin, mul_div_cancel_left₀ _ h0.ne', binomialBelief]

/-! ### Auctions with a variable set of bidders -/

variable (P : Participation ι) (M : ∀ A : Finset ι, Format {j // j ∈ A})

/-- The probability that a participant `i` who bids `b` wins, if the others follow `β`. -/
noncomputable def entryWin (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  P.condE i fun A h => winChance (ι := {j // j ∈ A}) (M A).reserve (fun _ => D.law)
    (fun _ => β) ⟨i, h⟩ b

/-- The expected payment of a participant `i` who bids `b`, if the others follow `β`. -/
noncomputable def entryPayment (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  P.condE i fun A h => (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ b

/-- The expected payoff of a participant `i` with value `x` who bids `b`, if the others follow
`β`. The bid cannot depend on the set of participants, which he does not know. -/
noncomputable def entryPayoff (D : ValueDist) (β : ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  P.condE i fun A h => (M A).interimPayoff (fun _ => D.law) (fun _ => β) ⟨i, h⟩ x b

/-- The expected revenue of the seller if all participants follow `β`. -/
noncomputable def entryRevenue (D : ValueDist) (β : ℝ → ℝ) : ℝ :=
  ∑ A, P.prob A * (M A).expRevenue (fun _ => D.law) fun _ => β

variable {P M}

omit [DecidableEq ι] in
/-- Independent draws for all potential bidders give independent draws for the participants. -/
theorem measurePreserving_participants (D : ValueDist) (A : Finset ι) :
    MeasurePreserving (fun y : ι → ℝ => fun j : {j // j ∈ A} => y j)
      (Measure.pi fun _ => D.law) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  classical
  have h := measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => D.law) fun j => j ∈ A)
  convert h
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem payoff_measurable [Fintype ι] {A : Format ι} (hA : A.IsMeasurable) (i : ι) (x : ℝ) :
    Measurable fun b => A.payoff b i x := by
  simp only [Format.payoff_eq]
  exact ((measurable_winProb _ i).mul_const x).sub (hA.payment i)

/-- The payoff of a participant as an expectation over the set `A` and over the values of *all*
potential bidders. The two are independent, and the expectation is conditional on `i ∈ A`:

`E[payoff | i ∈ A] = ∑_{A ∋ i} Prob[A] E[payoff in the auction with bidders A] / Prob[i ∈ A]`. -/
theorem entryPayoff_eq (hM : ∀ A, (M A).IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (i : ι) (x b : ℝ) :
    entryPayoff P M D β i x b = (∑ A, if h : i ∈ A then P.prob A *
      ∫ y : ι → ℝ, (M A).payoff (Function.update (fun j : {j // j ∈ A} => β (y j)) ⟨i, h⟩ b)
        ⟨i, h⟩ x ∂(Measure.pi fun _ => D.law) else 0) / P.inProb i := by
  have := D.isProbabilityMeasure_law
  refine Participation.condE_congr (P := P) (φ := fun A h =>
    (M A).interimPayoff (fun _ => D.law) (fun _ => β) ⟨i, h⟩ x b) (ψ := fun A h =>
    ∫ y : ι → ℝ, (M A).payoff (Function.update (fun j : {j // j ∈ A} => β (y j)) ⟨i, h⟩ b)
        ⟨i, h⟩ x ∂(Measure.pi fun _ => D.law)) fun A h => ?_
  have hp := measurePreserving_participants D A
  have hm : AEStronglyMeasurable (fun y : {j // j ∈ A} → ℝ =>
      (M A).payoff (Function.update (fun j => β (y j)) ⟨i, h⟩ b) ⟨i, h⟩ x)
      ((Measure.pi fun _ : ι => D.law).map fun y => fun j : {j // j ∈ A} => y j) := by
    rw [hp.map_eq]
    have h1 := aemeasurable_bids (ι := {j // j ∈ A}) (μ := fun _ => D.law) (β := fun _ => β)
      (fun _ => hβ) ⟨i, h⟩ b
    have h2 := payoff_measurable (hM A) ⟨i, h⟩ x
    exact (h2.comp_aemeasurable h1).aestronglyMeasurable
  rw [Format.interimPayoff, ← hp.map_eq, integral_map hp.measurable.aemeasurable hm]

/-- If the set of participants is `A₀` for sure, a participant's payoff is that in the auction with
the set of bidders `A₀`, as in Chapter 2. -/
theorem entryPayoff_of_certain {A₀ : Finset ι} (h1 : P.prob A₀ = 1) (D : ValueDist) (β : ℝ → ℝ)
    {i : ι} (hi : i ∈ A₀) (x b : ℝ) : entryPayoff P M D β i x b =
      (M A₀).interimPayoff (fun _ => D.law) (fun _ => β) ⟨i, hi⟩ x b := by
  have h0 : ∀ A, A ≠ A₀ → P.prob A = 0 := by
    have h2 := P.sum_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A₀), h1, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun A _ => P.nonneg A] at h2
    exact fun A hA => h2 A (Finset.mem_erase.2 ⟨hA, Finset.mem_univ A⟩)
  have h3 : P.inProb i = 1 := by
    rw [Participation.inProb, Finset.sum_eq_single_of_mem A₀ (by simpa using hi) fun A _ hA =>
      h0 A hA, h1]
  rw [entryPayoff, Participation.condE, h3, div_one, Finset.sum_eq_single_of_mem A₀
    (Finset.mem_univ _) fun A _ hA => by simp [h0 A hA], dite_eq_left hi, h1, one_mul]

/-! ### Increasing equilibria -/

variable (P M) in
/-- Symmetric equilibrium with a random set of bidders: for every participant and every value
`x ∈ [0, ω)`, the bid `β(x)` is optimal against all bids if the other participants follow `β`. -/
def IsEntryEq (D : ValueDist) (β : ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ halfSupport D.ω, ∀ b, entryPayoff P M D β i x b ≤ entryPayoff P M D β i x (β x)

variable (P M) in
/-- A strictly increasing symmetric equilibrium in which the object is always sold and expected
payments exist, whatever the set of participants. -/
structure IsIncreasingEntryEq (D : ValueDist) (β : ℝ → ℝ) : Prop where
  isEq : IsEntryEq P M D β
  strictMono : StrictMonoOn β (halfSupport D.ω)
  sold : ∀ A, ∀ x ∈ halfSupport D.ω, (M A).reserve ≤ β x
  integrable : ∀ A, ∀ i : {j // j ∈ A}, ∀ x ∈ halfSupport D.ω,
    Integrable (fun y : {j // j ∈ A} → ℝ =>
      (M A).payment (Function.update (fun j => β (y j)) i (β x)) i) (Measure.pi fun _ => D.law)

/-- **p. 33** (Krishna): `G(z) = ∑_{n=0}^{N-1} p_n F(z)ⁿ`, the probability that the bid `β(z)` wins.
-/
noncomputable def mixG (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, p n * D.F z ^ n

theorem entryWin_eq {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) {z : ℝ} (hz : z ∈ halfSupport D.ω)
    (hs : ∀ A, (M A).reserve ≤ β z) (i : ι) :
    entryWin P M D β i (β z) = mixG D (Fintype.card ι) p z := by
  rw [entryWin, Participation.condE_congr (ψ := fun A _ => D.F z ^ (A.card - 1)) fun A h => by
    rw [half_winChance hβ _ hz (hs A), Fintype.card_coe],
    Participation.condE_card i fun n => D.F z ^ n]
  exact Finset.sum_congr rfl fun n _ => by rw [hp i n]

/-- Expected payoff is value times winning probability less expected payment. -/
theorem entryPayoff_eq_sub {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (i : ι)
    {b : ℝ} (hint : ∀ A, ∀ h : i ∈ A, Integrable (fun y : {j // j ∈ A} → ℝ =>
      (M A).payment (Function.update (fun j => β (y j)) ⟨i, h⟩ b) ⟨i, h⟩)
        (Measure.pi fun _ => D.law)) (x : ℝ) :
    entryPayoff P M D β i x b = entryWin P M D β i b * x - entryPayment P M D β i b := by
  have := D.isProbabilityMeasure_law
  rw [entryPayoff, entryWin, entryPayment, ← Participation.condE_mul_sub]
  exact Participation.condE_congr fun A h =>
    Format.interimPayoff_eq (fun _ => hβ) (hint A h) x

/-- **p. 33** (Krishna): the expected payoff `G(z) x - m(z)` from the bid `β(z)`. -/
theorem claim_3_h_payoff {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEntryEq P M D β) (i : ι) (x : ℝ) {z : ℝ} (hz : z ∈ halfSupport D.ω) :
    entryPayoff P M D β i x (β z) =
      mixG D (Fintype.card ι) p z * x - entryPayment P M D β i (β z) := by
  rw [entryPayoff_eq_sub (half_aemeasurable h.strictMono.monotoneOn) i
    (fun A hA => h.integrable A ⟨i, hA⟩ z hz),
    entryWin_eq hp h.strictMono hz fun A => h.sold A z hz]

theorem mixG_continuous (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) : Continuous (mixG D N p) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (D.F_continuous.pow _)

/-- `x G(x) - ∫₀ˣ G = ∑ p_n (x F(x)ⁿ - ∫₀ˣ Fⁿ)`. -/
theorem envPay_mixG (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) (x : ℝ) : envPay (mixG D N p) x =
    ∑ n ∈ Finset.range N, p n * envPay (fun y => D.F y ^ n) x := by
  have h1 : ∫ y in (0 : ℝ)..x, mixG D N p y =
      ∑ n ∈ Finset.range N, p n * ∫ y in (0 : ℝ)..x, D.F y ^ n := by
    unfold mixG
    have hc : ∀ n ∈ Finset.range N, IntervalIntegrable (fun y => p n * D.F y ^ n) volume 0 x :=
      fun n _ => (continuous_const.mul (D.F_continuous.pow n)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hc]
    exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  rw [envPay, h1, mixG, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [envPay]; ring

/-- `E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]` for `n = 0` rivals is `0` by definition: the highest of no values is `0`.
-/
theorem firstPriceBid_one (D : ValueDist) (x : ℝ) : firstPriceBid D 1 x = 0 := by
  have := D.isProbabilityMeasure_law
  have h1 : orderStatLaw D.law (1 - 1) 1 = Measure.dirac 0 := by
    have h2 : (orderStat 1 : (Fin (1 - 1) → ℝ) → ℝ) = fun _ => 0 := by
      funext y
      simp [orderStat]
    rw [orderStatLaw, h2, Measure.map_const, measure_univ, one_smul]
  rw [firstPriceBid, h1]
  have h3 : ∀ᵐ y ∂(ProbabilityTheory.cond (Measure.dirac (0 : ℝ)) (Set.Iio x)), y = 0 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      ((ae_dirac_iff (measurableSet_singleton 0)).2 rfl)
  rw [integral_congr_ae h3, integral_zero]

/-- `x F(x)ⁿ - ∫₀ˣ Fⁿ = F(x)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]` for every number `n` of rivals. -/
theorem envPay_eq_bid' (D : ValueDist) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ n) x = D.F x ^ n * firstPriceBid D (n + 1) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [envPay, firstPriceBid_one]
  · exact envPay_eq_bid D (N := n + 1) (by omega) hx

/-- **p. 33** (Krishna), the revenue equivalence principle with an uncertain number of bidders. In
every strictly increasing symmetric equilibrium in which a participant with value `0` expects to pay
`0`, a participant with value `x ∈ [0, ω)` expects to pay

`m(x) = x G(x) - ∫₀ˣ G(y) dy = ∑ p_n F(x)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]`,

whatever the rules of the auction. The term `n = 0`, where there is no rival, is `0`. -/
theorem claim_3_h {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEntryEq P M D β) (i : ι) (h0 : entryPayment P M D β i (β 0) = 0) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    entryPayment P M D β i (β x) = envPay (mixG D (Fintype.card ι) p) x ∧
      entryPayment P M D β i (β x) = ∑ n ∈ Finset.range (Fintype.card ι),
        p n * (D.F x ^ n * firstPriceBid D (n + 1) x) := by
  have h1 := envelope_payment (P := mixG D (Fintype.card ι) p)
    (m := fun z => entryPayment P M D β i (β z)) (ω := D.ω) (fun x hx z hz => by
      have h2 := h.isEq i x hx (β z)
      rwa [claim_3_h_payoff hp h i x hz, claim_3_h_payoff hp h i x hx] at h2) hx
  rw [h0, zero_add] at h1
  refine ⟨h1, h1.trans ?_⟩
  rw [envPay_mixG]
  exact Finset.sum_congr rfl fun n _ => by rw [envPay_eq_bid' D n hx.1]

/-! ### The seller's revenue -/

/-- The expected revenue is the sum over the potential bidders of the probability of taking part
times the ex ante expected payment. -/
theorem entryRevenue_eq (hM : ∀ A, (M A).IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (hint : ∀ A, ∀ i : {j // j ∈ A}, Integrable
      (fun y : {j // j ∈ A} → ℝ => (M A).payment (fun j => β (y j)) i)
        (Measure.pi fun _ => D.law)) :
    entryRevenue P M D β =
      ∑ i, P.inProb i * ∫ x, entryPayment P M D β i (β x) ∂D.law := by
  have := D.isProbabilityMeasure_law
  have hi : ∀ (i : ι) A (h : i ∈ A), Integrable (fun x =>
      (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ (β x)) D.law := fun i A h =>
    (Format.integral_payment_eq (hM A) (β := fun _ => β) (fun _ => hβ) ⟨i, h⟩
      (hint A ⟨i, h⟩)).1
  have h1 : ∀ i, P.inProb i * ∫ x, entryPayment P M D β i (β x) ∂D.law =
      ∑ A, if h : i ∈ A then P.prob A *
        ∫ x, (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ (β x) ∂D.law else 0 := by
    intro i
    simp only [entryPayment, Participation.condE]
    rw [integral_div, mul_div_cancel₀ _ (P.inProb_pos i).ne', integral_finsetSum]
    · refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with h
      · exact integral_const_mul _ _
      · exact integral_zero _ _
    · intro A _
      split_ifs with h
      · exact (hi i A h).const_mul _
      · exact integrable_zero _ _ _
  simp only [h1]
  rw [Finset.sum_comm, entryRevenue]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Format.expRevenue_eq_sum (hM A) (β := fun _ => β) (fun _ => hβ) (hint A), Finset.mul_sum]
  set φ : ι → ℝ := fun i => if h : i ∈ A then P.prob A *
    ∫ x, (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ (β x) ∂D.law else 0 with hφ
  have h2 : ∑ i ∈ A, φ i = ∑ i, φ i :=
    Finset.sum_subset (Finset.subset_univ A) fun i _ hi' => dite_eq_right hi'
  have h3 : ∀ i : {j // j ∈ A}, P.prob A * ∫ x, (M A).interimPayment (fun _ => D.law)
      (fun _ => β) i (β x) ∂D.law = φ i := fun i => by
    simp only [hφ, i.2, ↓reduceDIte]
  simp only [h3]
  exact (Finset.sum_coe_sort A φ).trans h2

/-- **p. 33** (Krishna), the revenue equivalence principle for the seller: with an uncertain number
of bidders, two auctions with strictly increasing symmetric equilibria, in which a participant with
value `0` expects to pay `0`, yield the same expected revenue. -/
theorem claim_3_h_revenue {M' : ∀ A : Finset ι, Format {j // j ∈ A}} {p : ℕ → ℝ}
    (hp : P.HasBeliefs p) {D : ValueDist} {β β' : ℝ → ℝ} (hM : ∀ A, (M A).IsMeasurable)
    (hM' : ∀ A, (M' A).IsMeasurable) (h : IsIncreasingEntryEq P M D β)
    (h' : IsIncreasingEntryEq P M' D β') (h0 : ∀ i, entryPayment P M D β i (β 0) = 0)
    (h0' : ∀ i, entryPayment P M' D β' i (β' 0) = 0)
    (hint : ∀ A, ∀ i : {j // j ∈ A}, Integrable
      (fun y : {j // j ∈ A} → ℝ => (M A).payment (fun j => β (y j)) i)
        (Measure.pi fun _ => D.law))
    (hint' : ∀ A, ∀ i : {j // j ∈ A}, Integrable
      (fun y : {j // j ∈ A} → ℝ => (M' A).payment (fun j => β' (y j)) i)
        (Measure.pi fun _ => D.law)) : entryRevenue P M D β = entryRevenue P M' D β' := by
  rw [entryRevenue_eq hM (half_aemeasurable h.strictMono.monotoneOn) hint,
    entryRevenue_eq hM' (half_aemeasurable h'.strictMono.monotoneOn) hint']
  refine Finset.sum_congr rfl fun i _ => congrArg _ (integral_congr_ae ?_)
  filter_upwards [D.ae_mem_openSupport] with x hx
  have hx' := openSupport_subset_half _ hx
  rw [(claim_3_h hp h i (h0 i) hx').1, (claim_3_h hp h' i (h0' i) hx').1]

end Krishna.RevenueEquivalence
