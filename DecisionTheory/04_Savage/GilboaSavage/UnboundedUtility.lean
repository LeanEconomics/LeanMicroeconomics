/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.EvenPartitions

/-!
# Is the utility bounded because of P3?

Gilboa, Section 11.5, p. 156: "The boundedness of `u` follows from P3", because acts as in the
St. Petersburg paradox would have infinite expected utility and could not be improved.

* The argument is right if the relation is given by expected utility also when this is infinite:
  `claim_11_5_petersburg` and `claim_11_5_extended_not_P3`.
* The statement about the axioms is not: `claim_11_5_bounded_printed_false` gives, on every infinite
  set of states and every infinite set of outcomes, a relation with P1-P6 that is expected utility
  with an unbounded utility on the acts with finitely many values. The other acts are ranked by a
  linear functional that extends the limit of the truncated expected utilities.
* With P7 the utility is bounded: `claim_11_5_utility_bounded` in `SavageTheorem`.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations Filter Topology

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ}

/-! ### P1-P6 do not bound the utility -/

/-- The evaluation of an act by a linear functional `T` on the sequence of expected utilities
truncated at the outcomes numbered below `N`; the outcome with number `a` has utility `a`. -/
noncomputable def limitEval (T : (ℕ → ℝ) →ₗ[ℝ] ℝ) (μ : Set S → ℝ) (j : ℕ → X) (f : S → X)
    (A : Set S) : ℝ :=
  T fun N => ∑ a ∈ Finset.range N, (a : ℝ) * μ (f ⁻¹' {j a} ∩ A)

theorem limitEval_eventEval {T : (ℕ → ℝ) →ₗ[ℝ] ℝ}
    (hT : ∀ (s : ℕ → ℝ) (L : ℝ), Tendsto s atTop (𝓝 L) → T s = L) (h : IsFiniteProb Set.univ μ)
    {j : ℕ → X} (hj : Function.Injective j) (hu : ∀ a, u (j a) = a)
    (hu0 : ∀ x, (∀ a, j a ≠ x) → u x = 0)
    (hsplit : ∀ (f g k : S → X) (m : ℕ), 0 < m → ∃ P : Fin m → Set S, IsEventPartition P ∧
      ∀ i a, μ (f ⁻¹' {j a} ∩ P i) = μ (f ⁻¹' {j a}) / m ∧
        μ (g ⁻¹' {j a} ∩ P i) = μ (g ⁻¹' {j a}) / m ∧
        μ (k ⁻¹' {j a} ∩ P i) = μ (k ⁻¹' {j a}) / m) :
    EventEval μ u (limitEval T μ j) := by
  classical
  refine ⟨fun f g A hfg => ?_, fun f A B hd => ?_, fun x A => ?_, fun f A hA => ?_,
    fun f g k ε hε => ?_⟩
  · unfold limitEval
    congr 1
    funext N
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : f ⁻¹' {j a} ∩ A = g ⁻¹' {j a} ∩ A := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).symm.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).trans h1, h2⟩
    rw [e]
  · unfold limitEval
    rw [← map_add]
    congr 1
    funext N
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Set.inter_union_distrib_left, prob_add h (hd.mono Set.inter_subset_right
      Set.inter_subset_right), mul_add]
  · refine hT _ _ ?_
    by_cases hx : ∃ a, j a = x
    · obtain ⟨b, rfl⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop b] with N hN
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.2 hN), hu]
      · congr 2
        ext s
        simp [constAct]
      · intro a _ ha
        have e : constAct S (j b) ⁻¹' {j a} ∩ A = ∅ := by
          ext s
          simp [constAct, hj.eq_iff, ha.symm]
        rw [e, prob_empty h, mul_zero]
    · simp only [not_exists] at hx
      rw [hu0 x hx, zero_mul]
      refine tendsto_const_nhds.congr fun N => (Finset.sum_eq_zero fun a _ => ?_).symm
      have e : constAct S x ⁻¹' {j a} ∩ A = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => hx a (show x = j a from hs.1).symm
      rw [e, prob_empty h, mul_zero]
  · refine hT _ _ (tendsto_const_nhds.congr fun N => (Finset.sum_eq_zero fun a _ => ?_).symm)
    have : μ (f ⁻¹' {j a} ∩ A) = 0 :=
      le_antisymm ((prob_mono h Set.inter_subset_right).trans hA.le) (prob_nonneg h _)
    rw [this, mul_zero]
  · obtain ⟨n, hn⟩ := exists_nat_gt ((|limitEval T μ j f Set.univ| +
      |limitEval T μ j g Set.univ| + |limitEval T μ j k Set.univ|) / ε)
    have hq := (div_lt_iff₀ hε).1 hn
    have n1 := abs_nonneg (limitEval T μ j f Set.univ)
    have n2 := abs_nonneg (limitEval T μ j g Set.univ)
    have n3 := abs_nonneg (limitEval T μ j k Set.univ)
    have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) ≤ _).trans_lt hn
    obtain ⟨P, hP, hs⟩ := hsplit f g k n (by exact_mod_cast hn0)
    have key : ∀ (f : S → X) i, (∀ a, μ (f ⁻¹' {j a} ∩ P i) = μ (f ⁻¹' {j a}) / n) →
        |limitEval T μ j f Set.univ| < n * ε → |limitEval T μ j f (P i)| < ε := by
      intro f i h1 h2
      have e : limitEval T μ j f (P i) = (1 / n : ℝ) * limitEval T μ j f Set.univ := by
        unfold limitEval
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        funext N
        rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h1, Set.inter_univ]
        ring
      rw [e, abs_mul, abs_of_pos (one_div_pos.2 hn0), one_div, inv_mul_lt_iff₀ hn0]
      exact h2
    exact ⟨n, P, hP, fun i => ⟨key f i (fun a => (hs i a).1) (by linarith),
      key g i (fun a => (hs i a).2.1) (by linarith),
      key k i (fun a => (hs i a).2.2) (by linarith)⟩⟩

/-- **"The boundedness of `u` follows from P3" is false for the axioms** (Gilboa, p. 156): on every
infinite set of states and every infinite set of outcomes there is a relation that satisfies P1-P6,
hence P3, and that is expected utility with an unbounded utility on acts with finitely many values.
Every utility that represents it on these acts is unbounded, so no bounded utility represents it. P7
fails. -/
theorem claim_11_5_bounded_printed_false [Infinite S] [Infinite X] :
    ∃ r : (S → X) → (S → X) → Prop,
      (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r) ∧ ¬ AxiomP7 r ∧
      (∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
        SimpleRep μ u r) ∧
      ∀ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν → SimpleRep ν v r →
        ¬ IsBoundedFn v := by
  classical
  let i := Infinite.natEmbedding S
  let j := Infinite.natEmbedding X
  obtain ⟨h, hn⟩ := exists_nonAtomic_of_injective density_isFiniteProb density_isNonAtomic
    i.injective
  set μ : Set S → ℝ := fun A => density (i ⁻¹' A) with hμ
  obtain ⟨T, hT⟩ := exists_limit_functional
  -- number the outcomes
  let φ : X → ℕ := fun x => if hx : ∃ a, j a = x then hx.choose + 1 else 0
  have hφ : ∀ x a, φ x = a + 1 ↔ x = j a := by
    intro x a
    by_cases hx : ∃ a, j a = x
    · have h1 : φ x = hx.choose + 1 := by simp only [φ, hx, ↓reduceDIte]
      rw [h1, Nat.add_right_cancel_iff]
      constructor
      · intro h2
        rw [← h2]
        exact hx.choose_spec.symm
      · intro h2
        exact j.injective (hx.choose_spec.trans h2)
    · have h1 : φ x = 0 := by simp only [φ, hx, ↓reduceDIte]
      rw [h1]
      exact ⟨fun h2 => by omega, fun h2 => (hx ⟨a, h2.symm⟩).elim⟩
  let u : X → ℝ := fun x => ((φ x - 1 : ℕ) : ℝ)
  have hu : ∀ a, u (j a) = a := by
    intro a
    have : φ (j a) = a + 1 := (hφ _ _).2 rfl
    simp [u, this]
  have hu0 : ∀ x, (∀ a, j a ≠ x) → u x = 0 := by
    intro x hx
    have : φ x = 0 := by
      by_contra h0
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact hx a ((hφ x a).1 ha).symm
    simp [u, this]
  have E : EventEval μ u (limitEval T μ j) := by
    refine limitEval_eventEval hT h j.injective hu hu0 fun f g k m hm => ?_
    obtain ⟨P, hP, hs⟩ := density_split (fun n => φ (f (i n))) (fun n => φ (g (i n)))
      (fun n => φ (k (i n))) hm
    refine ⟨fun q => {s | Function.invFun i s ∈ P q}, ⟨fun p q hpq =>
      (hP.disjoint hpq).preimage (Function.invFun i), Set.eq_univ_of_forall fun s => ?_⟩,
      fun q a => ?_⟩
    · have : Function.invFun i s ∈ ⋃ q, P q := by rw [hP.iUnion_eq]; trivial
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 this
      exact Set.mem_iUnion.2 ⟨q, hq⟩
    · have e1 : ∀ f : S → X, i ⁻¹' (f ⁻¹' {j a} ∩ {s | Function.invFun i s ∈ P q}) =
          (fun n => φ (f (i n))) ⁻¹' {a + 1} ∩ P q := by
        intro f
        ext n
        have h1 : Function.invFun i (i n) = n := Function.leftInverse_invFun i.injective n
        have h2 := hφ (f (i n)) a
        constructor
        · rintro ⟨h3, h4⟩
          have h4' : Function.invFun i (i n) ∈ P q := h4
          rw [h1] at h4'
          exact ⟨h2.2 h3, h4'⟩
        · rintro ⟨h3, h4⟩
          refine ⟨h2.1 h3, ?_⟩
          change Function.invFun i (i n) ∈ P q
          rwa [h1]
      have e2 : ∀ f : S → X, i ⁻¹' (f ⁻¹' {j a}) = (fun n => φ (f (i n))) ⁻¹' {a + 1} := by
        intro f
        ext n
        exact (hφ (f (i n)) a).symm
      simp only [hμ, e1, e2]
      exact hs q (a + 1)
  have hc : ∃ x y, u x ≠ u y := ⟨j 1, j 0, by rw [hu, hu]; norm_num⟩
  have hax := E.axioms h hc
  have hrep := E.simpleRep h
  have hunb : ¬ IsBoundedFn u := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := (abs_le.1 (hC (j n))).2
    rw [hu] at this
    linarith
  have hall : ∀ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν →
      SimpleRep ν v (evalPref (limitEval T μ j)) → ¬ IsBoundedFn v := by
    intro ν v hν hv hvb
    obtain ⟨-, a, ha, b, he⟩ := simpleRep_unique hrep h hn hc hv hν
    refine hunb ?_
    have e : u = fun x => 1 / a * v x + -(b / a) := by
      funext x
      rw [he]
      field_simp
      ring
    rw [e]
    exact bounded_affine hvb _ _
  refine ⟨_, hax, fun h7 => ?_, ⟨μ, u, h, hn, hrep⟩, hall⟩
  exact hunb (claim_11_5_utility_bounded
    ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1, hax.2.2.2.2.1, hax.2.2.2.2.2, h7⟩ h hrep)

/-! ### The argument of the text: infinite expected utility -/

/-- Expected utility in `[0, ∞]` for a nonnegative utility: the limit of the truncated ones. -/
noncomputable def extEU (μ : Set S → ℝ) (u : X → ℝ) (f : S → X) : ENNReal :=
  ⨆ n : ℕ, ENNReal.ofReal (faIntegral μ fun s => min (u (f s)) n)

/-- The relation given by expected utility in `[0, ∞]`. -/
def extPref (μ : Set S → ℝ) (u : X → ℝ) (f g : S → X) : Prop := extEU μ u g ≤ extEU μ u f

theorem bounded_min (hu : ∀ x, 0 ≤ u x) (f : S → X) (n : ℕ) :
    IsBoundedFn fun s => min (u (f s)) n :=
  ⟨n, fun s => abs_le.2 ⟨by
    have h1 : (0 : ℝ) ≤ min (u (f s)) n := le_min (hu _) (Nat.cast_nonneg n)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith, min_le_right _ _⟩⟩

/-- For acts with a bounded utility this is the usual expected utility. -/
theorem extEU_of_bounded (h : IsFiniteProb Set.univ μ) (hu : ∀ x, 0 ≤ u x) {f : S → X}
    (hf : IsBoundedFn fun s => u (f s)) :
    extEU μ u f = ENNReal.ofReal (faIntegral μ fun s => u (f s)) := by
  refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal
    (faIntegral_mono h (bounded_min hu f n) hf fun s => min_le_left _ _)) ?_
  obtain ⟨C, hC⟩ := hf
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine le_iSup_of_le n (le_of_eq ?_)
  congr 2
  funext s
  exact (min_eq_left (((abs_le.1 (hC s)).2).trans hn)).symm

/-- **The St. Petersburg act** (Gilboa, p. 156): if the utility is unbounded there are an act `f`,
an event `A` of probability one half and outcomes `x ≻ y` such that `f_A^x` and `f_A^y` both have
infinite expected utility. -/
theorem claim_11_5_petersburg (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hu : ∀ x, 0 ≤ u x) (hub : ¬ IsBoundedFn u) : ∃ (f : S → X) (A : Set S) (x y : X),
      μ A = 1 / 2 ∧ u y < u x ∧ extEU μ u (splice f (constAct S x) A) = ⊤ ∧
      extEU μ u (splice f (constAct S y) A) = ⊤ := by
  have hub' : ∀ C, ∃ x, C < u x := by
    intro C
    by_contra hC
    simp only [not_exists, not_lt] at hC
    exact hub ⟨C, fun x => abs_le.2 ⟨by linarith [hu x, hC x], hC x⟩⟩
  choose z hz using fun n : ℕ => hub' (n * 2 ^ (n + 1))
  obtain ⟨f, D, hD, hd, hfD, -⟩ := exists_petersburg_act hn h z
  obtain ⟨x, hx⟩ := hub' (u (z 0))
  have key : ∀ w, extEU μ u (splice f (constAct S w) (D 0)) = ⊤ := by
    intro w
    by_contra htop
    obtain ⟨n, hlt⟩ := ENNReal.exists_nat_gt htop
    obtain ⟨m, hm⟩ := exists_nat_ge (u (z (n + 1)))
    refine absurd hlt (not_lt.2 (le_iSup_of_le m ?_))
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := bounded_min hu (splice f (constAct S w) (D 0)) m
    rw [← evInt_compl h hb (D (n + 1))]
    have h1 := le_evInt h hb (A := (D (n + 1))ᶜ) (c := 0) fun s _ =>
      le_min (hu _) (Nat.cast_nonneg m)
    have h2 := le_evInt h hb (A := D (n + 1)) (c := u (z (n + 1))) fun s hs => by
      have h3 : s ∉ D 0 := fun h0 => Set.disjoint_left.1 (hd 0 (n + 1) n.succ_pos) h0 hs
      rw [splice_notMem _ _ h3, hfD _ s hs]
      exact le_min le_rfl hm
    rw [hD] at h2
    have h4 : ((n + 1 : ℕ) : ℝ) ≤ u (z (n + 1)) * (1 / 2) ^ (n + 1 + 1) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (hz (n + 1)).le
    push_cast at h4
    linarith
  exact ⟨f, D 0, x, z 0, by rw [hD]; norm_num, hx, key x, key (z 0)⟩

/-- **Expected utility with infinite values violates P3** (Gilboa, p. 156): this is the argument of
the text, for a relation that ranks all acts by expected utility in `[0, ∞]`. -/
theorem claim_11_5_extended_not_P3 (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hu : ∀ x, 0 ≤ u x) (hub : ¬ IsBoundedFn u) : ¬ AxiomP3 (extPref μ u : (S → X) → _ → Prop) := by
  intro h3
  obtain ⟨f, A, x, y, hA, hxy, h1, h2⟩ := claim_11_5_petersburg h hn hu hub
  have hc : ∀ x, extEU μ u (constAct S x) = ENNReal.ofReal (u x) := fun x =>
    (extEU_of_bounded (f := constAct S x) h hu (bounded_const (u x))).trans
      (congrArg ENNReal.ofReal (faIntegral_const h (u x)))
  have hx0 : 0 < u x := (hu y).trans_lt hxy
  have hnull : ¬ IsNullEvent (extPref μ u) A := by
    intro hN
    have h4 := (hN (constAct S y) (constAct S x)).1 (constAct S y)
    unfold extPref at h4
    rw [splice_self, hc] at h4
    change extEU μ u (bet x y A) ≤ _ at h4
    rw [extEU_of_bounded h hu (bounded_of_finite_range u (finite_range_bet x y A)),
      faIntegral_bet h, hA, ENNReal.ofReal_le_ofReal_iff (hu y)] at h4
    linarith
  have h5 := (h3 f A hnull y x).2 (by
    unfold extPref
    rw [h1, h2])
  unfold extPref at h5
  rw [hc, hc, ENNReal.ofReal_le_ofReal_iff (hu y)] at h5
  linarith

/-- An instance of the last two results: an unbounded nonnegative utility on the natural
numbers. -/
theorem petersburg_instance : ∃ (μ : Set ℕ → ℝ) (u : ℕ → ℝ), IsFiniteProb Set.univ μ ∧
    IsNonAtomic Set.univ μ ∧ (∀ x, 0 ≤ u x) ∧ ¬ IsBoundedFn u := by
  refine ⟨density, fun n => n, density_isFiniteProb, density_isNonAtomic,
    fun n => n.cast_nonneg, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  linarith [(abs_le.1 (hC n)).2]

end Gilboa.Savage
