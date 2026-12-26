/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.Lotteries
import GilboaSavage.SavageTheorem

/-!
# Distributions of acts

Gilboa, Section 11.7, pp. 160-161, on the last steps of Savage's proof, and Section 11.6, p. 157, on
probabilistic sophistication.

* `claim_11_7_same_distribution`: acts with finitely many values and the same distribution are
  equivalent.
* `claim_11_7_lottery_relation`: so the relation induces one on lotteries with finite support, and
  this relation satisfies the axioms of von Neumann and Morgenstern.
* `claim_11_6_sophisticated`: an expected utility maximiser is probabilistically sophisticated.
* `claim_11_6_median`: the ranking by the median is probabilistically sophisticated too, but it is
  not expected utility for any probability and utility.

The statements about lotteries are proved here from the representation, not on the way to it.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability Gilboa.LotteriesBets CE.Foundations
open Kreps.ChoiceUnderUncertainty

variable {S X : Type*} {μ ν : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-! ### Lotteries -/

/-- The act `f` has finitely many values and the lottery `P` is its distribution. -/
def HasLaw (μ : Set S → ℝ) (f : S → X) (P : SimpleLottery X) : Prop :=
  (Set.range f).Finite ∧ ∀ x, P.weights x = μ (f ⁻¹' {x})

/-- Expected utility of an act is the expected utility of its distribution. -/
theorem HasLaw.expectedUtility (h : IsFiniteProb Set.univ μ) {f : S → X} {P : SimpleLottery X}
    (hf : HasLaw μ f P) (u : X → ℝ) :
    faIntegral μ (fun s => u (f s)) = ExpectedUtility u P := by
  classical
  obtain ⟨hr, hw⟩ := hf
  have hfin : (Set.range fun s => u (f s)).Finite := (hr.image u).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨f s, ⟨s, rfl⟩, rfl⟩)
  rw [faIntegral_eq_simpleInt h hfin,
    simpleInt_comp h f u (hr.toFinset ∪ P.weights.support) fun s => by simp,
    expectedUtility_eq_finsum, finsum_eq_sum_of_support_subset (s := hr.toFinset ∪
      P.weights.support)]
  · exact Finset.sum_congr rfl fun x _ => by rw [hw, mul_comm]
  · intro x hx
    have : P.weights x ≠ 0 := left_ne_zero_of_mul hx
    simp [this]

/-- Every act with finitely many values has a distribution. -/
theorem exists_law (h : IsFiniteProb Set.univ μ) {f : S → X} (hf : (Set.range f).Finite) :
    ∃ P : SimpleLottery X, HasLaw μ f P := by
  classical
  have h0 : ∀ x, x ∉ Set.range f → μ (f ⁻¹' {x}) = 0 := by
    intro x hx
    have : f ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hx ⟨s, hs⟩
    rw [this, prob_empty h]
  have hsupp : (Function.support fun x => μ (f ⁻¹' {x})) ⊆ Set.range f := fun x hx => by
    by_contra hn
    exact hx (h0 x hn)
  let w : X →₀ ℝ := Finsupp.ofSupportFinite (fun x => μ (f ⁻¹' {x})) (hf.subset hsupp)
  have hw : ∀ x, w x = μ (f ⁻¹' {x}) := fun x => rfl
  refine ⟨⟨w, fun x => by rw [Finsupp.coe_zero, Pi.zero_apply, hw]; exact prob_nonneg h _, ?_⟩,
    hf, hw⟩
  have h1 : w.sum (fun _ p => p) = ∑ x ∈ hf.toFinset, w x :=
    Finsupp.sum_of_support_subset _ (fun x hx => by
      have : w x ≠ 0 := Finsupp.mem_support_iff.1 hx
      exact (Set.Finite.mem_toFinset hf).2 (hsupp this)) _ fun _ _ => rfl
  rw [h1]
  have h2 := simpleInt_comp h f (fun _ => (1 : ℝ)) hf.toFinset fun s => by simp
  rw [simpleInt_const h] at h2
  simpa [hw] using h2.symm

/-- Every lottery is the distribution of an act, because the probability is non-atomic. -/
theorem exists_act_of_lottery (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (P : SimpleLottery X) : ∃ f : S → X, HasLaw μ f P := by
  classical
  have hne := P.support_weights_nonempty
  obtain ⟨n, hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hne)
  let e : Fin (n + 1) ≃ P.weights.support := (Finset.equivFinOfCardEq hcard).symm
  have hsum : ∑ i, P.weights (e i) = 1 := by
    rw [e.sum_comp fun x : P.weights.support => P.weights x,
      Finset.sum_coe_sort P.weights.support fun x => P.weights x]
    exact P.total
  obtain ⟨Q, -, hd, hU, hm⟩ := hn.exists_partition h isSetAlgebra_univ n (A := Set.univ) trivial
    (fun i => P.weights (e i)) (fun i => P.nonneg _) (by rw [hsum, h.univ_eq])
  have hex : ∀ s, ∃ i, s ∈ Q i := fun s => Set.mem_iUnion.1 (by rw [hU]; trivial)
  choose i hi using hex
  have huniq : ∀ s k, s ∈ Q k → i s = k := by
    intro s k hk
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) (hi s) hk
  refine ⟨fun s => e (i s), (P.weights.support.finite_toSet).subset (by
    rintro _ ⟨s, rfl⟩
    exact (e (i s)).2), fun x => ?_⟩
  by_cases hx : x ∈ P.weights.support
  · have h1 : (fun s => ((e (i s) : P.weights.support) : X)) ⁻¹' {x} = Q (e.symm ⟨x, hx⟩) := by
      ext s
      constructor
      · intro hs
        have h2 : e (i s) = ⟨x, hx⟩ := Subtype.ext hs
        rw [← h2, Equiv.symm_apply_apply]
        exact hi s
      · intro hs
        have h2 := huniq s _ hs
        change ((e (i s) : P.weights.support) : X) = x
        rw [h2, Equiv.apply_symm_apply]
    rw [h1, hm, Equiv.apply_symm_apply]
  · have h1 : (fun s => ((e (i s) : P.weights.support) : X)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hx (by
        have h2 : ((e (i s) : P.weights.support) : X) = x := hs
        exact h2 ▸ (e (i s)).2)
    rw [h1, prob_empty h]
    exact Finsupp.notMem_support_iff.1 hx

/-- **Only the distribution matters** (Gilboa, p. 160): let `μ` represent the ranking of events by
bets on some outcomes `x ≻ y`. Under P1-P4 and P6, two acts with finitely many values that have the
same distribution are equivalent. -/
theorem claim_11_7_same_distribution (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h4 : AxiomP4 r) (h6 : AxiomP6 r) {x y : X} (hxy : StrictPart r (constAct S x) (constAct S y))
    (hν : IsFiniteProb Set.univ ν) (hr : RepresentsEvents Set.univ (betRel r x y) ν) {f g : S → X}
    (hf : (Set.range f).Finite) (hg : (Set.range g).Finite)
    (hfg : ∀ z, ν (f ⁻¹' {z}) = ν (g ⁻¹' {z})) : IndiffPart r f g := by
  classical
  obtain ⟨μ, u, h, hn, hx, hy, hrep⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
  have hb : RepresentsEvents Set.univ (betRel r x y) μ := by
    intro A _ B _
    unfold betRel
    rw [hrep _ _ (finite_range_bet x y A) (finite_range_bet x y B), faIntegral_bet h,
      faIntegral_bet h, hx, hy]
    norm_num
  have hμν : ν = μ := funext fun A => representsEvents_unique isSetAlgebra_univ h hn hb hν
    (fun A hA B hB hAB => (hr A hA B hB).1 hAB) A trivial
  subst hμν
  obtain ⟨P, hP⟩ := exists_law h hf
  have hP' : HasLaw ν g P := ⟨hg, fun z => (hP.2 z).trans (hfg z)⟩
  have e := (hP.expectedUtility h u).trans (hP'.expectedUtility h u).symm
  exact ⟨(hrep f g hf hg).2 e.ge, (hrep g f hg hf).2 e.le⟩

/-- **The relation on lotteries** (Gilboa, pp. 160-161): under P1-P4 and P6 with outcomes `x ≻ y`
there is a non-atomic probability for which acts with finitely many values are ranked by their
distributions, exactly one relation on lotteries describes this ranking, and it satisfies the axioms
V1-V3 of von Neumann and Morgenstern. -/
theorem claim_11_7_lottery_relation (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h4 : AxiomP4 r) (h6 : AxiomP6 r) {x y : X}
    (hxy : StrictPart r (constAct S x) (constAct S y)) :
    ∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      ∃ R : SimpleLottery X → SimpleLottery X → Prop, VNMAxioms R ∧
        (∀ f g P Q, HasLaw μ f P → HasLaw μ g Q → (r f g ↔ R P Q)) ∧
        ∀ R' : SimpleLottery X → SimpleLottery X → Prop,
          (∀ f g P Q, HasLaw μ f P → HasLaw μ g Q → (r f g ↔ R' P Q)) → R' = R := by
  obtain ⟨μ, u, h, hn, -, -, hrep⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
  have key : ∀ f g P Q, HasLaw μ f P → HasLaw μ g Q →
      (r f g ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) := by
    intro f g P Q hP hQ
    rw [hrep f g hP.1 hQ.1, hP.expectedUtility h u, hQ.expectedUtility h u]
  refine ⟨μ, h, hn, _, theorem_3_necessity u, key, fun R' hR' => ?_⟩
  funext P Q
  obtain ⟨f, hf⟩ := exists_act_of_lottery h hn P
  obtain ⟨g, hg⟩ := exists_act_of_lottery h hn Q
  exact propext ((hR' f g P Q hf hg).symm.trans (key f g P Q hf hg))

/-! ### Probabilistic sophistication -/

/-- **Probabilistic sophistication** with respect to `μ` (Machina and Schmeidler; Gilboa, p. 157):
the comparison of two acts depends only on the distributions of outcomes that they induce. -/
def IsSophisticated (μ : Set S → ℝ) (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f f' g g' : S → X, (∀ B : Set X, μ (f ⁻¹' B) = μ (f' ⁻¹' B)) →
    (∀ B : Set X, μ (g ⁻¹' B) = μ (g' ⁻¹' B)) → (r f g ↔ r f' g')

/-- An expected utility maximiser is probabilistically sophisticated (Gilboa, p. 157). -/
theorem claim_11_6_sophisticated (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hr : RepresentsEU μ u r) : IsSophisticated μ r := by
  have key : ∀ f f' : S → X, (∀ B : Set X, μ (f ⁻¹' B) = μ (f' ⁻¹' B)) →
      faIntegral μ (fun s => u (f s)) = faIntegral μ (fun s => u (f' s)) := by
    intro f f' hf
    rw [faIntegral_comp h f hb, faIntegral_comp h f' hb, funext hf]
  intro f f' g g' hf hg
  rw [hr, hr, key f f' hf, key g g' hg]

/-- The ranking of acts with outcomes `1` and `0` by the (upper) median: the median of `f` is `1`
iff `f = 1` has probability at least one half. -/
def medianPref (μ : Set S → ℝ) (f g : S → Bool) : Prop :=
  1 / 2 ≤ μ {s | g s = true} → 1 / 2 ≤ μ {s | f s = true}

/-- **A subjective probability without expected utility** (Gilboa, p. 157, on Rostek): for a
non-atomic probability the maximisation of the median is a weak order with `1 ≻ 0` that is
probabilistically sophisticated, but no probability and utility represent it by expected utility. -/
theorem claim_11_6_median (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) :
    AxiomP1 (medianPref μ) ∧ StrictPart (medianPref μ) (constAct S true) (constAct S false) ∧
      IsSophisticated μ (medianPref μ) ∧
      ¬ ∃ (ν : Set S → ℝ) (v : Bool → ℝ), IsFiniteProb Set.univ ν ∧
        RepresentsEU ν v (medianPref μ) := by
  have ht : {s | constAct S true s = true} = Set.univ := by simp [constAct]
  have hf : {s | constAct S false s = true} = ∅ := by simp [constAct]
  have hs : StrictPart (medianPref μ) (constAct S true) (constAct S false) := by
    unfold StrictPart medianPref
    rw [ht, hf, h.univ_eq, prob_empty h]
    norm_num
  refine ⟨⟨fun f g => ?_, fun f g k h1 h2 h3 => h1 (h2 h3)⟩, hs, ?_, ?_⟩
  · by_cases hg : 1 / 2 ≤ μ {s | g s = true}
    · exact Or.inr fun _ => hg
    · exact Or.inl fun h => (hg h).elim
  · intro f f' g g' h1 h2
    have e1 : μ {s | f s = true} = μ {s | f' s = true} := h1 {true}
    have e2 : μ {s | g s = true} = μ {s | g' s = true} := h2 {true}
    unfold medianPref
    rw [e1, e2]
  · rintro ⟨ν, v, hν, hr⟩
    have hv := (hr.const_strict hν true false).1 hs
    obtain ⟨P, -, hP, hm⟩ := hn.exists_uniform_partition h isSetAlgebra_univ (n := 4) (by norm_num)
    -- bets on events of probability one quarter are worth nothing
    have hz : ∀ i, ν (P i) = 0 := by
      intro i
      have e : {s | bet true false (P i) s = true} = P i := by
        ext s
        by_cases hs : s ∈ P i
        · simp [bet_mem hs, hs]
        · simp [bet_notMem hs, hs]
      have h1 : medianPref μ (constAct S false) (bet true false (P i)) := by
        unfold medianPref
        rw [e, hm]
        norm_num
      have h2 := (hr _ _).1 h1
      have h3 : faIntegral ν (fun s => v (constAct S false s)) = v false :=
        faIntegral_const hν (v false)
      rw [faIntegral_bet hν, h3] at h2
      refine le_antisymm ?_ (prob_nonneg hν _)
      by_contra hpos
      nlinarith [mul_pos (sub_pos.2 hv) (not_le.1 hpos)]
    have h1 := prob_partition hν hP Set.univ
    simp only [Set.univ_inter, hz, Finset.sum_const_zero, hν.univ_eq] at h1
    norm_num at h1

end Gilboa.Savage
