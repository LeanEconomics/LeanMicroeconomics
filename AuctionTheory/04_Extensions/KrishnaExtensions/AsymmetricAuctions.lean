/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.SecondPrice
import KrishnaPrivateValues.FirstPrice

/-!
# Auctions with asymmetric bidders

Krishna, *Auction Theory*, §4.3 (p. 46): the values are independent, but bidder `i`'s value has his
own law `μ_i`, which can be any probability measure on the real line.

* `IsAsymmetricEq A μ T β`: the strategies `β_i` are a Bayesian-Nash equilibrium of the
  auction `A` with these values, at all values in `T_i` and against all alternative bids.
* `rival i`, `pairWin r b c`: with two bidders, the other bidder, and the probability that a bid `b`
  wins against the bid `c` (ties are broken by a fair coin).
* `winChance_two`, `firstPrice_interimPayoff_two`: the probability of winning and the expected
  profit in a first-price auction with two bidders, for any laws, atoms included.
* `claim_4_3_a`: asymmetries do not affect bidding in second-price auctions.
* `measurePreserving_pair`, `integral_pair`: the joint law of a bidder's value and his rival's
  value.
-/

namespace Krishna.Extensions

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Equilibrium -/

/-- **Asymmetric equilibrium** (Krishna, §4.3, p. 46): the values are independent with laws `μ_i`,
and at every value `x ∈ T_i` the bid `β_i(x)` of bidder `i` is optimal against *all* alternative
bids, given that the others follow `β_j`. -/
def IsAsymmetricEq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Format ι) (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (T : ι → Set ℝ) (β : ι → ℝ → ℝ) : Prop :=
  (A.game (SignalStructure.indep μ)).IsBNEOn T β

/-- Equilibrium in terms of the expected profits, as integrals over the others' values. -/
theorem isAsymmetricEq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Format ι}
    (hA : A.IsMeasurable) {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {T : ι → Set ℝ}
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) :
    IsAsymmetricEq A μ T β ↔ ∀ i, ∀ x ∈ T i, ∀ b,
      A.interimPayoff μ β i x b ≤ A.interimPayoff μ β i x (β i x) := by
  have h : ∀ i x b, (A.game (SignalStructure.indep μ)).interim β i x b =
      A.interimPayoff μ β i x b := fun i x b => Format.interim_eq_interimPayoff hA hβ i x b
  simp only [IsAsymmetricEq, IncompleteGame.IsBNEOn, h]

/-- With a common law of the values this is the symmetric equilibrium of §2.1. -/
theorem isSymmetricEq_iff_isAsymmetricEq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Format ι}
    {D : ValueDist} [IsProbabilityMeasure D.law] {β : ℝ → ℝ} :
    A.IsSymmetricEq D β ↔
      IsAsymmetricEq A (fun _ => D.law) (fun _ => closedSupport D.ω) fun _ => β := Iff.rfl

/-- **p. 46** (Krishna): asymmetries among the bidders do not affect bidding in a second-price
auction. Whatever the laws of the values, bidding one's value is optimal at all values and against
all competing bids, hence an equilibrium. For the strict part of dominance see `proposition_2_1`,
which holds for every joint distribution of the values. -/
theorem claim_4_3_a {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (r : ℝ)
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (∀ i, ((secondPrice ι r).game (SignalStructure.indep μ)).IsAlwaysOptimal i fun x => x) ∧
      IsAsymmetricEq (secondPrice ι r) μ (fun _ => Set.univ) fun _ x => x :=
  ⟨fun i => proposition_2_1_reserve r _ i,
    fun i t _ b => (proposition_2_1_exPost r (SignalStructure.indep μ)).1 i t b⟩

/-! ### Two bidders -/

/-- The other one of two bidders. -/
def rival (i : Fin 2) : Fin 2 := 1 - i

theorem rival_ne (i : Fin 2) : rival i ≠ i := by
  fin_cases i <;> simp [rival]

@[simp] theorem rival_rival (i : Fin 2) : rival (rival i) = i := by
  fin_cases i <;> simp [rival]

@[simp] theorem rival_zero : rival 0 = 1 := rfl

@[simp] theorem rival_one : rival 1 = 0 := rfl

theorem eq_or_eq_rival (i j : Fin 2) : j = i ∨ j = rival i := by
  fin_cases i <;> fin_cases j <;> simp

/-- The probability that the bid `b` wins against the single competing bid `c` if the reserve price
is `r`: a tie is broken by a fair coin. -/
noncomputable def pairWin (r b c : ℝ) : ℝ :=
  if b < r then 0 else if c < b then 1 else if c = b then 1 / 2 else 0

theorem pairWin_of_lt_reserve {r b : ℝ} (h : b < r) (c : ℝ) : pairWin r b c = 0 := by
  simp [pairWin, h]

theorem pairWin_of_gt {r b c : ℝ} (hr : r ≤ b) (h : c < b) : pairWin r b c = 1 := by
  simp [pairWin, h, not_lt.2 hr]

theorem pairWin_self {r b : ℝ} (hr : r ≤ b) : pairWin r b b = 1 / 2 := by
  simp [pairWin, not_lt.2 hr]

theorem pairWin_of_lt {r b c : ℝ} (h : b < c) : pairWin r b c = 0 := by
  simp [pairWin, not_lt.2 h.le, h.ne']

theorem pairWin_nonneg (r b c : ℝ) : 0 ≤ pairWin r b c := by
  unfold pairWin; split_ifs <;> norm_num

theorem pairWin_le_one (r b c : ℝ) : pairWin r b c ≤ 1 := by
  unfold pairWin; split_ifs <;> norm_num

theorem measurable_pairWin (r : ℝ) : Measurable fun p : ℝ × ℝ => pairWin r p.1 p.2 := by
  unfold pairWin
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
        measurable_const))

/-- If both bids reach the reserve price, the object is sold. -/
theorem pairWin_add {r b c : ℝ} (hb : r ≤ b) (hc : r ≤ c) : pairWin r b c + pairWin r c b = 1 := by
  rcases lt_trichotomy b c with h | h | h
  · rw [pairWin_of_lt h, pairWin_of_gt hc h, zero_add]
  · subst h; rw [pairWin_self hb]; norm_num
  · rw [pairWin_of_gt hb h, pairWin_of_lt h, add_zero]

/-- `pairWin` is the winning probability of the sealed-bid auctions of Chapter 2. -/
theorem winProb_eq_pairWin (r : ℝ) (a : Fin 2 → ℝ) (i : Fin 2) :
    winProb r a i = pairWin r (a i) (a (rival i)) := by
  rcases lt_or_ge (a i) r with h | h
  · rw [winProb_of_lt_reserve h, pairWin_of_lt_reserve h]
  rcases lt_trichotomy (a i) (a (rival i)) with h1 | h1 | h1
  · rw [winProb_of_lt h1, pairWin_of_lt h1]
  · have hw : winners r a = Finset.univ := by
      have hall : ∀ j, a j = a i := fun j => by
        rcases eq_or_eq_rival i j with h2 | h2
        · rw [h2]
        · rw [h2, h1]
      ext j
      rw [mem_winners]
      refine ⟨fun _ => Finset.mem_univ j, fun _ => ⟨?_, fun k => ?_⟩⟩
      · rwa [hall j]
      · rw [hall j, hall k]
    rw [winProb_of_mem (by rw [hw]; exact Finset.mem_univ i), hw, ← h1, pairWin_self h]
    norm_num
  · rw [pairWin_of_gt h h1, winProb_of_forall_lt h]
    intro j hj
    rcases eq_or_eq_rival i j with rfl | rfl
    · exact absurd rfl hj
    · exact h1

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

/-- A function of one bidder's value has the same expectation under the joint law. -/
theorem integral_pi_eval (i : Fin 2) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (μ i)) :
    ∫ y, g (y i) ∂(Measure.pi μ) = ∫ t, g t ∂(μ i) := by
  have h := (measurePreserving_eval μ i).map_eq
  conv_rhs => rw [← h]
  rw [integral_map (measurable_pi_apply i).aemeasurable (by rwa [h])]

/-- With two bidders the probability of winning is the expectation of `pairWin` over the rival's
value. -/
theorem winChance_eq_integral (r : ℝ) {β : Fin 2 → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : Fin 2) (b : ℝ) :
    winChance r μ β i b = ∫ t, pairWin r b (β (rival i) t) ∂(μ (rival i)) := by
  unfold winChance
  have hm : AEStronglyMeasurable (fun t => pairWin r b (β (rival i) t)) (μ (rival i)) :=
    ((measurable_pairWin r).comp_aemeasurable
      (aemeasurable_const.prodMk (hβ (rival i)))).aestronglyMeasurable
  rw [← integral_pi_eval (rival i) hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [winProb_eq_pairWin, Function.update_self, Function.update_of_ne (rival_ne i)]

/-- **The probability of winning against one rival**, for any law of his value: the probability that
he bids less, plus half the probability of a tie. -/
theorem winChance_two {r : ℝ} {β : Fin 2 → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : Fin 2) {b : ℝ} (hb : r ≤ b) :
    winChance r μ β i b = (μ (rival i)).real {t | β (rival i) t < b} +
      1 / 2 * (μ (rival i)).real {t | β (rival i) t = b} := by
  rw [winChance_eq_integral r hβ]
  have h1 : NullMeasurableSet {t | β (rival i) t < b} (μ (rival i)) :=
    (hβ _).nullMeasurableSet_preimage measurableSet_Iio
  have h2 : NullMeasurableSet {t | β (rival i) t = b} (μ (rival i)) :=
    (hβ _).nullMeasurableSet_preimage (measurableSet_singleton b)
  have h3 : (fun t => pairWin r b (β (rival i) t)) =
      fun t => {t | β (rival i) t < b}.indicator (fun _ => (1 : ℝ)) t +
        {t | β (rival i) t = b}.indicator (fun _ => (1 / 2 : ℝ)) t := by
    funext t
    rcases lt_trichotomy (β (rival i) t) b with h | h | h
    · simp [pairWin_of_gt hb h, h, h.ne]
    · simp [h, pairWin_self hb]
    · simp [pairWin_of_lt h, not_lt.2 h.le, h.ne']
  rw [h3, integral_add ((integrable_const _).indicator₀ h1) ((integrable_const _).indicator₀ h2),
    integral_indicator₀ h1, integral_indicator₀ h2, setIntegral_const, setIntegral_const]
  simp [mul_comm]

/-- **The expected profit in a first-price auction with two bidders** (Krishna, p. 46), for any laws
of the values: `(Prob[β_j(X_j) < b] + ½ Prob[β_j(X_j) = b]) (x - b)`. -/
theorem firstPrice_interimPayoff_two {r : ℝ} {β : Fin 2 → ℝ → ℝ}
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : Fin 2) (x : ℝ) {b : ℝ} (hb : r ≤ b) :
    (firstPrice (Fin 2) r).interimPayoff μ β i x b =
      ((μ (rival i)).real {t | β (rival i) t < b} +
        1 / 2 * (μ (rival i)).real {t | β (rival i) t = b}) * (x - b) := by
  rw [firstPrice_interimPayoff, winChance_two hβ i hb]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- A bid below the reserve price yields nothing. -/
theorem firstPrice_interimPayoff_out {r : ℝ} (β : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : ℝ) {b : ℝ}
    (hb : b < r) : (firstPrice (Fin 2) r).interimPayoff μ β i x b = 0 := by
  rw [firstPrice_interimPayoff, winChance_of_lt_reserve _ _ _ hb, zero_mul]

/-! ### The joint law of the two values -/

/-- A bidder's value and his rival's value are independent. -/
theorem measurePreserving_pair (i : Fin 2) :
    MeasurePreserving (fun y : Fin 2 → ℝ => (y i, y (rival i))) (Measure.pi μ)
      ((μ i).prod (μ (rival i))) := by
  have h0 : MeasurePreserving (fun y : Fin 2 → ℝ => (y 0, y 1)) (Measure.pi μ)
      ((μ 0).prod (μ 1)) := measurePreserving_piFinTwo μ
  fin_cases i
  · exact h0
  · exact (Measure.measurePreserving_swap (μ := μ 0) (ν := μ 1)).comp h0

/-- A property that holds with probability one holds for almost every value of the one bidder and
almost every value of the other. -/
theorem ae_ae_of_ae_pi {p : (Fin 2 → ℝ) → Prop} (h : ∀ᵐ y ∂(Measure.pi μ), p y) (i : Fin 2)
    {q : ℝ → ℝ → Prop} (hq : ∀ y : Fin 2 → ℝ, p y → q (y i) (y (rival i))) :
    ∀ᵐ x ∂(μ i), ∀ᵐ t ∂(μ (rival i)), q x t := by
  have h1 : ∀ᵐ z ∂((μ i).prod (μ (rival i))), q z.1 z.2 := by
    rw [← (measurePreserving_pair i).map_eq]
    have he : MeasurableEmbedding fun y : Fin 2 → ℝ => (y i, y (rival i)) := by
      fin_cases i
      · exact (MeasurableEquiv.piFinTwo fun _ => ℝ).measurableEmbedding
      · exact MeasurableEquiv.prodComm.measurableEmbedding.comp
          (MeasurableEquiv.piFinTwo fun _ => ℝ).measurableEmbedding
    rw [he.ae_map_iff]
    exact h.mono hq
  exact Measure.ae_ae_of_ae_prod h1

/-- Expectations over both values as iterated integrals. -/
theorem integral_pair (i : Fin 2) {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((μ i).prod (μ (rival i)))) :
    ∫ y : Fin 2 → ℝ, g (y i, y (rival i)) ∂(Measure.pi μ) =
      ∫ z, g z ∂((μ i).prod (μ (rival i))) := by
  have h := (measurePreserving_pair (μ := μ) i)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rwa [h.map_eq])]

end Krishna.Extensions
