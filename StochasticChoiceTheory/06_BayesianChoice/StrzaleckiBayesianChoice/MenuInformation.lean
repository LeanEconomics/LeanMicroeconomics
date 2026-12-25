/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import StrzaleckiBayesianChoice.BayesEquivalence
import StrzaleckiBayesianChoice.Obedience
import StrzaleckiRandomUtility.Regularity

/-!
# Menu-dependent information

Strzalecki, *Stochastic Choice Theory*, Section 5.4 (pp. 79-80), and the remark on menus on p. 69:
Example 5.25 (the restaurant), Definition 5.26 and the necessity part of Theorem 5.27 (Safonov).

* The formula in Definition 5.26 omits the prior: the choice probabilities `β^A_s(...)` have to be
  averaged with the weights `p(s)`. As printed the numbers `ρ(x, A)` have sum at least `|S|`, so
  that there can be only one state (`definition_5_26_printed_false`).
* The set of states is an arbitrary measurable space here, and `v(x, ·)` is integrable. As in the
  book there is no tie-breaker, so that ties have probability zero on every menu.
* `theorem_5_27_necessity` needs no assumption on `X`.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-! ### Representation and sure choice -/

variable {S : Type*} [MeasurableSpace S] (p : Measure S) (v : X → S → ℝ)
    (ρ : SCF X) in
/-- **Definition 5.26**, corrected (Strzalecki, p. 80): `ρ` has a **menu-dependent Bayes
representation** with prior `p` and utility `v` if for every menu `A` there are messages, an
experiment `β^A` and its posterior `q^A` such that `ρ(x, A)` is the probability, on average over the
states with the weights `p`, that `x` maximizes `E_{q^A_m} v` on `A`. -/
structure MenuBayesRep : Prop where
  prior : IsProbabilityMeasure p
  measurable : ∀ x, Measurable (v x)
  integrable : ∀ x, Integrable (v x) p
  choice : ∀ A : Finset X, A.Nonempty → ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M)
    (q : Kernel M S), IsMarkovKernel β ∧ IsMarkovKernel q ∧ IsPosterior p β q ∧
      ∀ x ∈ A, ρ.P A x =
        ∫ s, (β s).real {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} ∂p

/-- `ρ` has a menu-dependent Bayes representation for some space of states. -/
def HasMenuBayesRep (ρ : SCF X) : Prop :=
  ∃ (S : Type u) (_ : MeasurableSpace S) (p : Measure S) (v : X → S → ℝ), MenuBayesRep p v ρ

/-- The relation `x ≿* y` of Theorem 5.27 (Strzalecki, p. 80) for `x ≠ y`: `x` is chosen for sure
from some menu that contains `y`. -/
def SureOver (ρ : SCF X) (x y : X) : Prop := x ≠ y ∧ ∃ A : Finset X, y ∈ A ∧ ρ.P A x = 1

/-- The average over the states of the probability of an event is its probability under the law of
the message. -/
theorem integral_kernel_real {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] (p : Measure S)
    (β : Kernel S M) [IsMarkovKernel β] {E : Set M} (hE : MeasurableSet E) :
    ∫ s, (β s).real E ∂p = (β ∘ₘ p).real E := by
  rw [measureReal_def, Measure.bind_apply hE β.aemeasurable]
  exact integral_toReal (β.measurable_coe hE).aemeasurable
    (Filter.Eventually.of_forall fun s => measure_lt_top _ _)

/-- The event that `x` maximizes the posterior expected utility on `A` is measurable. -/
theorem measurableSet_optimal {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {v : X → S → ℝ} (hv : ∀ x, Measurable (v x)) (q : Kernel M S) [IsMarkovKernel q]
    (A : Finset X) (x : X) :
    MeasurableSet {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} := by
  have hm : ∀ z, Measurable fun m => ∫ s, v z s ∂q m := fun z =>
    ((hv z).stronglyMeasurable.integral_kernel (κ := q)).measurable
  have h : {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} =
      ⋂ y ∈ A, {m | ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} := by
    ext m
    simp
  rw [h]
  exact Finset.measurableSet_biInter A fun y _ => measurableSet_le (hm y) (hm x)

/-- **The formula of Definition 5.26 for a finite set of states**, with the weights `p(s)` that are
missing in the book. -/
theorem definition_5_26_finite {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : p ∈ beliefSet S) {v : X → S → ℝ} {ρ : SCF X} :
    MenuBayesRep (finiteLaw p) v ρ ↔ ∀ A : Finset X, A.Nonempty →
      ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M) (q : Kernel M S),
        IsMarkovKernel β ∧ IsMarkovKernel q ∧ IsPosterior (finiteLaw p) β q ∧ ∀ x ∈ A, ρ.P A x =
          ∑ s, p s * (β s).real {m | ∀ y ∈ A, ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m} := by
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  constructor
  · intro h
    simpa only [integral_finiteLaw hp] using h.choice
  · intro h
    refine ⟨hpr, fun _ => measurable_of_finite _, fun _ => Integrable.of_finite, ?_⟩
    simpa only [integral_finiteLaw hp] using h

/-- **Definition 5.26 is wrong as printed** (Strzalecki, p. 80): if `ρ(x, A)` is the sum of
`β^A_s({m : x is optimal at q^A_m})` over the states, without the weights `p(s)`, then there is only
one state. This holds for all posterior expected utilities `U`. -/
theorem definition_5_26_printed_false {S M : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace M] (β : Kernel S M) [IsMarkovKernel β] {U : M → X → ℝ}
    {ρ : SCF X} {A : Finset X} (hA : A.Nonempty)
    (h : ∀ x ∈ A, ρ.P A x = ∑ s, (β s).real {m | ∀ y ∈ A, U m y ≤ U m x}) :
    Fintype.card S ≤ 1 := by
  have h1 : ∀ s, 1 ≤ ∑ x ∈ A, (β s).real {m | ∀ y ∈ A, U m y ≤ U m x} := by
    intro s
    have h2 : (⋃ x ∈ A, {m | ∀ y ∈ A, U m y ≤ U m x}) = Set.univ := by
      refine Set.eq_univ_of_forall fun m => ?_
      obtain ⟨x, hx, h3⟩ := A.exists_max_image (U m) hA
      exact Set.mem_biUnion hx h3
    rw [← probReal_univ (μ := β s), ← h2]
    exact measureReal_biUnion_finset_le A _
  have h2 : ((Fintype.card S : ℕ) : ℝ) ≤ 1 := by
    rw [← ρ.sum_eq_one A hA, Finset.sum_congr rfl h, Finset.sum_comm]
    calc ((Fintype.card S : ℕ) : ℝ) = ∑ _s : S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun s _ => h1 s
  exact_mod_cast h2

/-! ### Necessity -/

/-- **Sure choice reveals the ex ante ranking**: if `x` is chosen for sure from a menu that contains
`y`, then `x` has the higher expected utility under the prior. -/
theorem MenuBayesRep.integral_lt {S : Type*} [MeasurableSpace S] {p : Measure S} {v : X → S → ℝ}
    {ρ : SCF X} (h : MenuBayesRep p v ρ) {x y : X} (hxy : SureOver ρ x y) :
    ∫ s, v y s ∂p < ∫ s, v x s ∂p := by
  classical
  have := h.prior
  obtain ⟨hne, A, hy, hx1⟩ := hxy
  have hx : x ∈ A := by
    by_contra hn
    rw [ρ.eq_zero A x hn] at hx1
    exact zero_ne_one hx1
  obtain ⟨M, mM, β, q, hβ, hq, hpost, hc⟩ := h.choice A ⟨x, hx⟩
  have hy0 : ρ.P A y = 0 := by
    have h1 : ρ.P A x + ρ.P A y ≤ ∑ z ∈ A, ρ.P A z := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) fun z _ _ => ρ.nonneg A z
    rw [ρ.sum_eq_one A ⟨x, hx⟩, hx1] at h1
    exact le_antisymm (by linarith) (ρ.nonneg A y)
  have mx := measurableSet_optimal h.measurable q A x
  have my := measurableSet_optimal h.measurable q A y
  rw [hc x hx, integral_kernel_real p β mx] at hx1
  rw [hc y hy, integral_kernel_real p β my] at hy0
  have ax : ∀ᵐ m ∂(β ∘ₘ p), ∀ z ∈ A, ∫ s', v z s' ∂q m ≤ ∫ s', v x s' ∂q m := by
    have h1 := probReal_compl_eq_one_sub (μ := β ∘ₘ p) mx
    rw [hx1, sub_self] at h1
    exact (measureReal_eq_zero_iff).1 h1
  have ay : ∀ᵐ m ∂(β ∘ₘ p), ¬ ∀ z ∈ A, ∫ s', v z s' ∂q m ≤ ∫ s', v y s' ∂q m := by
    refine measure_mono_null (fun m hm => not_not.1 hm) ((measureReal_eq_zero_iff).1 hy0)
  have hlt : ∀ᵐ m ∂(β ∘ₘ p), ∫ s', v y s' ∂q m < ∫ s', v x s' ∂q m := by
    filter_upwards [ax, ay] with m h1 h2
    refine lt_of_le_of_ne (h1 y hy) fun he => h2 fun z hz => ?_
    rw [he]
    exact h1 z hz
  have ix := hpost.integrable_expectation (h.measurable x) (h.integrable x)
  have iy := hpost.integrable_expectation (h.measurable y) (h.integrable y)
  rw [← claim_5_1_martingale_integral hpost (h.integrable x),
    ← claim_5_1_martingale_integral hpost (h.integrable y)]
  refine lt_of_le_of_ne (integral_mono_ae iy ix (hlt.mono fun m hm => hm.le)) fun he => ?_
  have h1 : ∫ m, (∫ s', v x s' ∂q m) - ∫ s', v y s' ∂q m ∂(β ∘ₘ p) = 0 := by
    rw [integral_sub ix iy, he, sub_self]
  have h2 := (integral_eq_zero_iff_of_nonneg_ae
    (hlt.mono fun m hm => (sub_pos.2 hm).le) (ix.sub iy)).1 h1
  obtain ⟨m, h3, h4⟩ := (h2.and hlt).exists
  exact (sub_pos.2 h4).ne' h3

/-- **Theorem 5.27, necessity** (Safonov; Strzalecki, p. 80): if `ρ` has a menu-dependent Bayes
representation, then `≿*` is acyclic. This holds for every set `X` of alternatives. -/
theorem theorem_5_27_necessity {S : Type*} [MeasurableSpace S] {p : Measure S} {v : X → S → ℝ}
    {ρ : SCF X} (h : MenuBayesRep p v ρ) : CE.Foundations.AcyclicRel (SureOver ρ) := by
  have h1 : ∀ x y, Relation.ReflTransGen (SureOver ρ) x y → ∫ s, v y s ∂p ≤ ∫ s, v x s ∂p := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ h2 ih => exact (h.integral_lt h2).le.trans ih
  exact fun x y hxy hyx => absurd (h.integral_lt hyx) (not_lt.2 (h1 x y hxy))

/-! ### Example 5.25 -/

/-- The payoffs in Table 5.2 (Strzalecki, p. 80). The alternatives are `0` steak tartare, `1`
chicken and `2` fish; the state is `0` for a good and `1` for a bad chef. -/
def chefUtility (x : Fin 3) (s : Fin 2) : ℝ :=
  if s = 0 then ![10, 7, 3] x else ![0, 5, 0] x

/-- What the guest orders in Example 5.25: fish on the menu reveals the quality of the chef. Without
fish, or without one of the other dishes, the guest has no information. -/
def chefOrder (s : Fin 2) (A : Finset (Fin 3)) : Fin 3 :=
  if A = Finset.univ then (if s = 0 then 0 else 1) else if 1 ∈ A then 1 else if 0 ∈ A then 0 else 2

theorem chefOrder_mem (s : Fin 2) {A : Finset (Fin 3)} (hA : A.Nonempty) : chefOrder s A ∈ A := by
  revert s A
  decide

/-- The state-dependent choices of the guest in Example 5.25. -/
noncomputable def chefSCF (s : Fin 2) : SCF (Fin 3) :=
  SCF.mk' (fun A x => if x = chefOrder s A then 1 else 0)
    (fun A x _ => by split_ifs <;> norm_num) fun A hA => by
      rw [Finset.sum_ite_eq' A, ite_eq_left (chefOrder_mem s hA)]

/-- The choices of the guest as recorded by an analyst who does not observe the state, for the
uniform prior. -/
noncomputable def chefAverage : SCF (Fin 3) :=
  SCF.mk' (fun A x => 1 / 2 * (chefSCF 0).P A x + 1 / 2 * (chefSCF 1).P A x)
    (fun A x _ => add_nonneg (mul_nonneg (by norm_num) ((chefSCF 0).nonneg A x))
      (mul_nonneg (by norm_num) ((chefSCF 1).nonneg A x))) fun A hA => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (chefSCF 0).sum_eq_one A hA,
        (chefSCF 1).sum_eq_one A hA]
      norm_num

theorem chefSCF_apply (s : Fin 2) {A : Finset (Fin 3)} {x : Fin 3} (hx : x ∈ A) :
    (chefSCF s).P A x = if x = chefOrder s A then 1 else 0 := SCF.mk'_apply hx

theorem chefAverage_apply {A : Finset (Fin 3)} {x : Fin 3} (hx : x ∈ A) : chefAverage.P A x =
    1 / 2 * (if x = chefOrder 0 A then 1 else 0) + 1 / 2 * if x = chefOrder 1 A then 1 else 0 := by
  rw [chefAverage, SCF.mk'_apply hx, chefSCF_apply 0 hx, chefSCF_apply 1 hx]

/-- The uniform prior in Example 5.25. -/
noncomputable def chefPrior (_ : Fin 2) : ℝ := 1 / 2

theorem chefPrior_mem : chefPrior ∈ beliefSet (Fin 2) :=
  ⟨fun _ => by norm_num [chefPrior], by norm_num [chefPrior]⟩

/-- **Example 5.25** (Strzalecki, pp. 79-80): with fish on the menu the guest learns the quality of
the chef and orders steak tartare or chicken with probability `1/2` each, without fish the guest
orders chicken. These choices have a menu-dependent Bayes representation with the uniform prior and
the payoffs of Table 5.2, but violate Regularity, so that they have no random utility
representation. -/
theorem example_5_25 : MenuBayesRep (finiteLaw chefPrior) chefUtility chefAverage ∧
    chefAverage.P {0, 1, 2} 0 = 1 / 2 ∧ chefAverage.P {0, 1, 2} 1 = 1 / 2 ∧
      chefAverage.P {0, 1, 2} 2 = 0 ∧ chefAverage.P {0, 1} 0 = 0 ∧ chefAverage.P {0, 1} 1 = 1 ∧
        ¬ Regularity chefAverage ∧ ¬ HasRU chefAverage := by
  have hu : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have h01 : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have e1 : chefAverage.P {0, 1, 2} 0 = 1 / 2 := by
    rw [chefAverage_apply (by simp), hu]
    norm_num [chefOrder]
  have e2 : chefAverage.P {0, 1} 0 = 0 := by
    rw [chefAverage_apply (by simp)]
    norm_num [chefOrder, h01]
  have hreg : ¬ Regularity chefAverage := by
    intro h
    have h1 := (regularity_iff _).1 h
    have h2 : chefAverage.P {0, 1, 2} 0 ≤ chefAverage.P {0, 1} 0 := by
      apply h1 <;> decide
    rw [e1, e2] at h2
    norm_num at h2
  refine ⟨(definition_5_26_finite chefPrior_mem).2 fun A hA => ?_, e1, ?_, ?_, e2, ?_, hreg,
    fun h => hreg (proposition_2_2 h)⟩
  · have hpr := isProbabilityMeasure_finiteLaw chefPrior_mem.1 chefPrior_mem.2
    by_cases hAu : A = Finset.univ
    · refine ⟨Fin 2, inferInstance, Kernel.id, Kernel.id, inferInstance, inferInstance,
        isPosterior_id, fun x hx => ?_⟩
      rw [chefAverage_apply hx, Fin.sum_univ_two, hAu]
      have h1 : ∀ s : Fin 2, (Kernel.id s : Measure (Fin 2)).real {m : Fin 2 |
          ∀ y ∈ (Finset.univ : Finset (Fin 3)),
            ∫ s', chefUtility y s' ∂(Kernel.id : Kernel (Fin 2) (Fin 2)) m ≤
            ∫ s', chefUtility x s' ∂(Kernel.id : Kernel (Fin 2) (Fin 2)) m} =
              if x = chefOrder s Finset.univ then 1 else 0 := by
        intro s
        have h2 : (∀ y ∈ (Finset.univ : Finset (Fin 3)), chefUtility y s ≤ chefUtility x s) ↔
            x = chefOrder s Finset.univ := by
          fin_cases s <;> fin_cases x <;>
            simp [Fin.forall_fin_succ, chefUtility, chefOrder] <;> norm_num
        simp only [Kernel.id_apply, integral_dirac, measureReal_def]
        rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
        rw [Set.indicator_apply]
        simp only [Set.mem_ofPred_eq, h2]
        split_ifs <;> simp
      rw [h1, h1]
      rfl
    · refine ⟨Unit, inferInstance, Kernel.const _ (Measure.dirac ()),
        Kernel.const _ (finiteLaw chefPrior), inferInstance, inferInstance, isPosterior_const _,
          fun x hx => ?_⟩
      have h1 : ∀ y, ∫ s', chefUtility y s' ∂finiteLaw chefPrior = ![5, 6, 3 / 2] y := by
        intro y
        rw [integral_finiteLaw chefPrior_mem, Fin.sum_univ_two]
        fin_cases y <;> norm_num [chefPrior, chefUtility]
      have h2 : (∀ y ∈ A, (![5, 6, 3 / 2] : Fin 3 → ℝ) y ≤ ![5, 6, 3 / 2] x) ↔
          x = chefOrder 0 A := by
        constructor
        · intro h3
          have h4 := h3 _ (chefOrder_mem 0 hA)
          rw [chefOrder, ite_eq_right hAu] at h4 ⊢
          split_ifs at h4 ⊢ with h5 h6
          · fin_cases x
            · exact absurd h4 (by norm_num)
            · rfl
            · exact absurd h4 (by norm_num)
          · fin_cases x
            · rfl
            · exact absurd hx h5
            · exact absurd h4 (by norm_num)
          · fin_cases x
            · exact absurd hx h6
            · exact absurd hx h5
            · rfl
        · intro h3 y hy
          rw [h3, chefOrder, ite_eq_right hAu]
          split_ifs with h5 h6
          · fin_cases y <;> norm_num
          · fin_cases y
            · exact le_rfl
            · exact absurd hy h5
            · norm_num
          · fin_cases y
            · exact absurd hy h6
            · exact absurd hy h5
            · exact le_rfl
      have h3 : chefOrder 1 A = chefOrder 0 A := by
        rw [chefOrder, chefOrder, ite_eq_right hAu, ite_eq_right hAu]
      rw [chefAverage_apply hx, h3, Fin.sum_univ_two]
      simp only [Kernel.const_apply, h1, h2]
      by_cases h4 : x = chefOrder 0 A
      · simp [h4, chefPrior]
      · simp [h4]
  · rw [chefAverage_apply (by simp), hu]
    norm_num [chefOrder]
  · rw [chefAverage_apply (by simp), hu]
    norm_num [chefOrder]
  · rw [chefAverage_apply (by simp)]
    norm_num [chefOrder, h01]

/-- **Obedience on every menu does not give a Bayes representation** (Strzalecki, p. 69): the
state-dependent choices of Example 5.25 satisfy Obedience on every menu, for one prior with full
support and one utility function, but there is no Bayes representation with an experiment that is
the same for all menus, for any prior, utility and space of messages. -/
theorem claim_5_1_menus : (∀ A : Finset (Fin 3), A.Nonempty →
      Obedience chefPrior chefUtility A fun s x => (chefSCF s).P A x) ∧
    ∀ (M : Type) (_ : MeasurableSpace M) (p : Measure (Fin 2)) (β : Kernel (Fin 2) M)
      (q : Kernel M (Fin 2)) (v : Fin 3 → Fin 2 → ℝ), ¬ BayesRep p β q v chefSCF := by
  constructor
  · intro A hA
    refine (obedience_iff_joint chefPrior_mem.1 _ fun s x _ => (chefSCF s).nonneg A x).2 ?_
    intro x hx y hy
    simp only [chefSCF_apply _ hx, Fin.sum_univ_two, chefPrior]
    by_cases hAu : A = Finset.univ
    · rw [hAu]
      fin_cases x <;> fin_cases y <;> norm_num [chefOrder, chefUtility]
    · have h3 : ∀ s, chefOrder s A = if 1 ∈ A then 1 else if 0 ∈ A then 0 else 2 := fun s =>
        ite_eq_right hAu
      simp only [h3]
      split_ifs with h5 h6 h7 h8 h9
      · rw [h6]
        fin_cases y <;> norm_num [chefUtility]
      · norm_num
      · rw [h8]
        fin_cases y
        · norm_num
        · exact absurd hy h5
        · norm_num [chefUtility]
      · norm_num
      · rw [h9]
        fin_cases y
        · exact absurd hy h7
        · exact absurd hy h5
        · norm_num
      · norm_num
  · intro M mM p β q v h
    have h1 := (regularity_iff _).1 (proposition_2_2 (h.hasRU 0))
    have h2 : (chefSCF 0).P Finset.univ 0 ≤ (chefSCF 0).P {0, 1} 0 := by
      apply h1 <;> decide
    have h01 : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rw [chefSCF_apply 0 (by simp), chefSCF_apply 0 (by simp)] at h2
    norm_num [chefOrder, h01] at h2

end Strzalecki.BayesianChoice
