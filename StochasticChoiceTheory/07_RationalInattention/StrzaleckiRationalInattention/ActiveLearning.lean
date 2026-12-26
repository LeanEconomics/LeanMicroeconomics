/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.Examples
import StrzaleckiRationalInattention.PriorIndependentCosts

/-!
# Theorem 6.14: active learning, Obedience and NIAC

Strzalecki, *Stochastic Choice Theory*, Section 6.5 (pp. 93-95). The analyst knows the utility `v`
and the prior `p`, which has full support, and observes the state-dependent stochastic choice
function `ρ` on a collection `D` of menus.

* `revealedLaw` is the revealed distribution over posteriors, and `NIAC` is Condition 6.13.
* `IsActiveRep` is Definition 6.4: one normalized, Blackwell-monotone cost function for all menus.
* `theorem_6_14`: Obedience and NIAC hold iff there is an active learning representation.
  `theorem_6_14_convex`: the cost can be chosen to be convex and lower semicontinuous for every
  prior. `D` is arbitrary: finite, as in Caplin and Dean, or the set of all menus.
* `claim_6_5_prior_independent`: NIAC across priors gives a prior-independent cost.
* `theorem_6_14_printed_false_ties`, `theorem_6_14_printed_false_support` and
  `theorem_6_14_convex_printed_false`: what the printed statement needs.

The cost function is made from a potential (`exists_potential`), as in Rockafellar's theorem on
cyclic monotonicity: the potential of a menu is the supremum of the sums over paths.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory ProbabilityTheory BayesianChoice RandomUtility
open scoped ENNReal

universe u

/-! ### Potentials -/

/-- **A potential from cyclic monotonicity**. If the sum of `w` over every cycle is at most zero and
`a i ≤ w i j + b j`, then there is a function `M` between `a` and `b` such that
`w i j + M j ≤ M i`. -/
theorem exists_potential {I : Type*} (w : I → I → ℝ) (a b : I → ℝ)
    (h : ∀ i j, a i ≤ w i j + b j)
    (hc : ∀ (n : ℕ) (f : ℕ → I), f n = f 0 → ∑ i ∈ Finset.range n, w (f i) (f (i + 1)) ≤ 0) :
    ∃ M : I → ℝ, (∀ i j, w i j + M j ≤ M i) ∧ ∀ i, a i ≤ M i ∧ M i ≤ b i := by
  classical
  let T : I → Set ℝ := fun i => {t | ∃ (n : ℕ) (f : ℕ → I), f 0 = i ∧
    t = ∑ k ∈ Finset.range n, w (f k) (f (k + 1)) + a (f n)}
  have hT : ∀ i, a i ∈ T i := fun i => ⟨0, fun _ => i, rfl, by simp⟩
  have hb : ∀ i, ∀ t ∈ T i, t ≤ b i := by
    rintro i t ⟨n, f, hf, rfl⟩
    let g : ℕ → I := fun k => if k ≤ n then f k else i
    have hg0 : g 0 = i := (ite_eq_left (Nat.zero_le n)).trans hf
    have hg1 : g (n + 1) = i := ite_eq_right (Nat.not_succ_le_self n)
    have hgn : g n = f n := ite_eq_left le_rfl
    have h1 := hc (n + 1) g (hg1.trans hg0.symm)
    rw [Finset.sum_range_succ, hg1, hgn] at h1
    have h2 : ∑ k ∈ Finset.range n, w (g k) (g (k + 1)) =
        ∑ k ∈ Finset.range n, w (f k) (f (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h3 := Finset.mem_range.1 hk
      have h4 : g k = f k := ite_eq_left h3.le
      have h5 : g (k + 1) = f (k + 1) := ite_eq_left h3
      rw [h4, h5]
    rw [h2] at h1
    have h3 := h (f n) i
    linarith
  have hbdd : ∀ i, BddAbove (T i) := fun i => ⟨b i, fun t ht => hb i t ht⟩
  refine ⟨fun i => sSup (T i), fun i j => ?_, fun i =>
    ⟨le_csSup (hbdd i) (hT i), csSup_le ⟨_, hT i⟩ (hb i)⟩⟩
  rw [← le_sub_iff_add_le']
  refine csSup_le ⟨_, hT j⟩ ?_
  rintro t ⟨n, f, hf, rfl⟩
  rw [le_sub_iff_add_le']
  refine le_csSup (hbdd i) ⟨n + 1, fun k => Nat.casesOn k i f, rfl, ?_⟩
  rw [Finset.sum_range_succ']
  change _ = (∑ k ∈ Finset.range n, w (f k) (f (k + 1)) + w i (f 0)) + a (f n)
  rw [hf]
  ring

/-- The converse: a system of inequalities with numbers `k` implies cyclic monotonicity. -/
theorem cyclic_of_potential {I : Type*} {V : I → I → ℝ} {k : I → ℝ}
    (h : ∀ i j, V i j - k j ≤ V i i - k i) (n : ℕ) (f : ℕ → I) (hf : f n = f 0) :
    ∑ i ∈ Finset.range n, V (f i) (f (i + 1)) ≤ ∑ i ∈ Finset.range n, V (f i) (f i) := by
  have h1 := Finset.sum_range_sub (fun i => k (f i)) n
  rw [hf, sub_self] at h1
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    (by linarith [h (f i) (f (i + 1))] :
      V (f i) (f (i + 1)) - V (f i) (f i) ≤ k (f (i + 1)) - k (f i))
  rw [h1, Finset.sum_sub_distrib] at h2
  linarith

/-! ### The revealed distribution over posteriors -/

variable {X : Type u} {S : Type*} [Fintype S]

/-- The nonempty menus. -/
abbrev Menu (X : Type u) := {A : Finset X // A.Nonempty}

omit [Fintype S] in
theorem isExperiment_scf (ρ : S → SCF X) (A : Menu X) :
    IsExperiment (recommendation A.1 fun s x => (ρ s).P A.1 x) := fun s =>
  ⟨fun x => (ρ s).nonneg A.1 x, by
    rw [← (ρ s).sum_eq_one A.1 A.2]
    exact Finset.sum_coe_sort A.1 fun x => (ρ s).P A.1 x⟩

/-- **The revealed distribution over posteriors** `μ̂_A` (Strzalecki, p. 94): the law of the
revealed posterior `q̂(·|x)` for the action `x` chosen from `A`. -/
noncomputable def revealedLaw (p : beliefSet S) (ρ : S → SCF X) (A : Menu X) : Law S :=
  experimentLaw p (recommendation A.1 fun s x => (ρ s).P A.1 x) (isExperiment_scf ρ A)

/-- The revealed distribution satisfies Bayes consistency: its mean is the prior (Strzalecki,
p. 94). -/
theorem barycenter_revealedLaw (p : beliefSet S) (ρ : S → SCF X) (A : Menu X) :
    barycenter (revealedLaw p ρ A) = p := barycenter_experimentLaw p _

open Classical in
/-- **The printed formula for the revealed distribution** (Strzalecki, p. 94): the probability of
the posterior `q` is the sum of `ρ_s(x, A) p(s)` over all states and all `x` with `q̂(·|x) = q`. -/
theorem claim_6_5_revealed_law (p : beliefSet S) (ρ : S → SCF X) (A : Menu X) (q : beliefSet S) :
    ((revealedLaw p ρ A : Measure (beliefSet S))).real {q} =
      ∑ s, ∑ x ∈ A.1 with posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q,
        (ρ s).P A.1 x * (p : S → ℝ) s := by
  have hE := isExperiment_scf ρ A
  have h1 : ((revealedLaw p ρ A : Measure (beliefSet S))) {q} = ∑ x : A.1,
      ENNReal.ofReal (messageProb (p : S → ℝ) (recommendation A.1 fun s x => (ρ s).P A.1 x) x) *
        (Measure.dirac (posteriorPoint p hE x)) {q} := by
    change (∑ x : A.1, ENNReal.ofReal (messageProb (p : S → ℝ) _ x) •
      Measure.dirac (posteriorPoint p hE x)) {q} = _
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [measureReal_def, h1, ENNReal.toReal_sum fun x _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  have h2 : ∀ x : A.1, (ENNReal.ofReal (messageProb (p : S → ℝ)
      (recommendation A.1 fun s x => (ρ s).P A.1 x) x) *
        (Measure.dirac (posteriorPoint p hE x)) {q}).toReal =
      if posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q then
        ∑ s, (ρ s).P A.1 x * (p : S → ℝ) s else 0 := by
    intro x
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((messageProb_mem p hE).1 x),
      Measure.dirac_apply' _ (measurableSet_singleton q)]
    have h3 : posteriorPoint p hE x = q ↔
        posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q := Subtype.ext_iff
    have h4 : messageProb (p : S → ℝ) (recommendation A.1 fun s x => (ρ s).P A.1 x) x =
        ∑ s, (ρ s).P A.1 x * (p : S → ℝ) s := Finset.sum_congr rfl fun s _ => mul_comm _ _
    by_cases h : posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q
    · have h5 : posteriorPoint p hE x ∈ ({q} : Set (beliefSet S)) := h3.2 h
      rw [ite_eq_left h, Set.indicator_of_mem h5, h4]
      simp
    · have h5 : posteriorPoint p hE x ∉ ({q} : Set (beliefSet S)) := fun h5 => h (h3.1 h5)
      rw [ite_eq_right h, Set.indicator_of_notMem h5]
      simp
  simp only [h2]
  rw [Finset.sum_coe_sort A.1 fun x =>
    if posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q then
      ∑ s, (ρ s).P A.1 x * (p : S → ℝ) s else 0, ← Finset.sum_filter, Finset.sum_comm]

/-- **Condition 6.13, no improving action cycles** (Strzalecki, p. 94), for menus in the collection
`D`: `∑ V^{A_i}(μ̂_{A_i}) ≥ ∑ V^{A_i}(μ̂_{A_{i+1}})` for every cycle `A_0, …, A_n = A_0` of
menus. -/
def NIAC (p : beliefSet S) (v : X → S → ℝ) (D : Set (Menu X)) (ρ : S → SCF X) : Prop :=
  ∀ (n : ℕ) (A : ℕ → Menu X), (∀ i, A i ∈ D) → A n = A 0 →
    ∑ i ∈ Finset.range n, informedValue v (A i).1 (A i).2 (revealedLaw p ρ (A (i + 1))) ≤
      ∑ i ∈ Finset.range n, informedValue v (A i).1 (A i).2 (revealedLaw p ρ (A i))

/-- NIAC for two menus is the sum of (6.7) and (6.8) (Strzalecki, p. 94). -/
theorem claim_6_5_two_menus {p : beliefSet S} {v : X → S → ℝ} {D : Set (Menu X)} {ρ : S → SCF X}
    (h : NIAC p v D ρ) {A B : Menu X} (hA : A ∈ D) (hB : B ∈ D) :
    informedValue v A.1 A.2 (revealedLaw p ρ B) + informedValue v B.1 B.2 (revealedLaw p ρ A) ≤
      informedValue v A.1 A.2 (revealedLaw p ρ A) +
        informedValue v B.1 B.2 (revealedLaw p ρ B) := by
  have h1 := h 2 (fun i => if i = 1 then B else A) (fun i => by
    split_ifs
    · exact hB
    · exact hA) (by simp)
  simpa [Finset.sum_range_succ] using h1

/-! ### The cost function made from a potential -/

/-- The payoffs `(p s / m s) v x s`: with them the prior `m` gives the same values to experiments as
the prior `p` with the payoffs `v`. -/
noncomputable def scaledPayoff (v : X → S → ℝ) (p m : S → ℝ) (x : X) (s : S) : ℝ :=
  p s / m s * v x s

theorem informedValue_scaledPayoff (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    {p m : beliefSet S} (hm : FullSupport m) {M : Type*} [Fintype M] {β : S → M → ℝ}
    (hβ : IsExperiment β) : informedValue (scaledPayoff v p m) A hA (experimentLaw m β hβ) =
      informedValue v A hA (experimentLaw p β hβ) := by
  rw [claim_6_2_value_forms, claim_6_2_value_forms]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [messageProb_mul_menuValue m.2.1 fun s => (hβ s).1 k,
    messageProb_mul_menuValue p.2.1 fun s => (hβ s).1 k]
  refine Finset.sup'_congr hA rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  have h1 := (hm s).ne'
  rw [scaledPayoff]
  field_simp

theorem scaledPayoff_self (v : X → S → ℝ) {p : beliefSet S} (hp : FullSupport p) :
    scaledPayoff v (p : S → ℝ) p = v :=
  funext fun x => funext fun s => by rw [scaledPayoff, div_self (hp s).ne', one_mul]

theorem menuValue_scaledPayoff (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    {p m : beliefSet S} (hm : FullSupport m) :
    menuValue (scaledPayoff v p m) A hA (m : S → ℝ) = menuValue v A hA (p : S → ℝ) := by
  refine Finset.sup'_congr hA rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  have h1 := (hm s).ne'
  rw [scaledPayoff]
  field_simp

/-- A decision problem for the analyst: a prior and a menu. -/
abbrev Problem (S : Type*) [Fintype S] (X : Type u) := beliefSet S × Menu X

open Classical in
/-- The cost function made from the potential `M` on a set of decision problems. If the mean `m` of
`μ` has full support, it is the smallest cost for which no problem `(p, A)` has a net value above
`M (p, A)`. -/
noncomputable def potentialCost (v : X → S → ℝ) (D : Set (Problem S X)) (M : D → ℝ) :
    CostFunction S := fun μ =>
  if ∀ s, 0 < barycenter μ s then
    ⨆ i : D, ENNReal.ofReal
      (informedValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2 μ - M i)
  else 0

/-- A cost function is **convex for every prior**: it is convex on every set of laws with a given
mean. -/
def ConvexOnPriors (c : CostFunction S) : Prop :=
  ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S), barycenter μ = barycenter ν →
    c (mixLaw a h0 h1 μ ν) ≤ ENNReal.ofReal a * c μ + ENNReal.ofReal (1 - a) * c ν

/-- The properties of `potentialCost`. -/
theorem potentialCost_properties (v : X → S → ℝ) (D : Set (Problem S X)) (M : D → ℝ)
    (hM : ∀ i : D, menuValue v i.1.2.1 i.1.2.2 (i.1.1 : S → ℝ) ≤ M i) :
    Normalized (potentialCost v D M) ∧ BlackwellMonotone (potentialCost v D M) ∧
      ConvexOnPriors (potentialCost v D M) ∧ LscOnPriors (potentialCost v D M) ∧
        PriorIndependent (potentialCost v D M) := by
  classical
  refine ⟨fun p => ?_, fun μ ν h => ?_, fun a h0 h1 μ ν h => ?_, fun p => ?_,
    fun K _ β hβ p p' hp hp' => ?_⟩
  · rw [potentialCost, barycenter_pointLaw]
    split_ifs with h
    · refine le_antisymm (iSup_le fun i => ?_) bot_le
      rw [informedValue_pointLaw, menuValue_scaledPayoff v _ _ h,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (hM i))]
    · rfl
  · have h2 := h.barycenter_eq
    rw [potentialCost, potentialCost, h2]
    split_ifs
    · exact iSup_mono fun i => ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (h.informedValue_le _ _ _) _)
    · exact le_rfl
  · have h2 := barycenter_mixLaw h0 h1 (μ := μ) (ν := ν) rfl h.symm
    rw [potentialCost, potentialCost, potentialCost, h2, ← h]
    split_ifs
    · refine iSup_le fun i => ?_
      rw [informedValue, expect_mixLaw h0 h1 μ ν (continuous_menuValue _ _ _).continuousOn]
      set x := expect μ (menuValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2)
      set y := expect ν (menuValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2)
      have h3 : a * x + (1 - a) * y - M i = a * (x - M i) + (1 - a) * (y - M i) := by ring
      rw [h3]
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
      · rw [ENNReal.ofReal_mul h0]
        exact mul_le_mul' le_rfl (le_iSup (fun i : D => ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2 μ - M i)) i)
      · rw [ENNReal.ofReal_mul (sub_nonneg.2 h1)]
        exact mul_le_mul' le_rfl (le_iSup (fun i : D => ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2 ν - M i)) i)
    · simp
  · by_cases h : FullSupport p
    · have h2 : LowerSemicontinuous fun μ : Law S => ⨆ i : D, ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 p) i.1.2.1 i.1.2.2 μ - M i) :=
        lowerSemicontinuous_iSup fun i => (ENNReal.continuous_ofReal.comp
          ((continuous_informedValue _ _ _).sub continuous_const)).lowerSemicontinuous
      have h3 : ∀ μ : Law S, barycenter μ = p → potentialCost v D M μ = ⨆ i : D, ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 p) i.1.2.1 i.1.2.2 μ - M i) := fun μ hμ => by
        rw [potentialCost, hμ]
        exact ite_eq_left h
      intro μ hμ y hy
      rw [h3 μ hμ] at hy
      filter_upwards [h2.lowerSemicontinuousOn {μ | barycenter μ = p} μ hμ y hy,
        self_mem_nhdsWithin] with ν h4 hν
      rw [h3 ν hν]
      exact h4
    · intro μ hμ y hy
      have h3 : potentialCost v D M μ = 0 := by
        rw [potentialCost, (hμ : barycenter μ = p)]
        exact ite_eq_right h
      rw [h3] at hy
      exact absurd hy not_lt_bot
  · have hp1 : ∀ s, 0 < (p : S → ℝ) s := hp
    have hp2 : ∀ s, 0 < (p' : S → ℝ) s := hp'
    rw [potentialCost, potentialCost, barycenter_experimentLaw, barycenter_experimentLaw,
      ite_eq_left hp1, ite_eq_left hp2]
    exact iSup_congr fun i => by
      rw [informedValue_scaledPayoff v _ _ hp hβ, informedValue_scaledPayoff v _ _ hp' hβ]

/-! ### The general theorem, for several priors -/

/-- **NIAC across priors** (Strzalecki, p. 95): the condition NIAC for a set `D` of decision
problems with different priors. `ρ p` is the state-dependent stochastic choice function for the
prior `p`. In the problem `(p, A)` the agent could use the experiment that is revealed in the
problem `(p', B)`, starting from the own prior `p`. -/
def NIACAcross (v : X → S → ℝ) (D : Set (Problem S X)) (ρ : beliefSet S → S → SCF X) : Prop :=
  ∀ (n : ℕ) (i : ℕ → Problem S X), (∀ k, i k ∈ D) → i n = i 0 →
    ∑ k ∈ Finset.range n, informedValue v (i k).2.1 (i k).2.2
        (revealedLaw (i k).1 (ρ (i (k + 1)).1) (i (k + 1)).2) ≤
      ∑ k ∈ Finset.range n, informedValue v (i k).2.1 (i k).2.2
        (revealedLaw (i k).1 (ρ (i k).1) (i k).2)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Sufficiency**, for one or several priors with full support: Obedience and NIAC give one cost
function for all problems, with all the properties at the same time. -/
theorem exists_cost_of_niacAcross {v : X → S → ℝ} {D : Set (Problem S X)}
    {ρ : beliefSet S → S → SCF X} (hD : ∀ i ∈ D, FullSupport i.1)
    (ho : ∀ i ∈ D, Obedience (i.1 : S → ℝ) v i.2.1 fun s x => (ρ i.1 s).P i.2.1 x)
    (hn : NIACAcross v D ρ) : ∃ c : CostFunction S, Normalized c ∧ BlackwellMonotone c ∧
      ConvexOnPriors c ∧ LscOnPriors c ∧ PriorIndependent c ∧
        ∀ i ∈ D, ActiveMenuRep c i.1 v i.2.1 i.2.2 fun s x => (ρ i.1 s).P i.2.1 x := by
  let V : D → D → ℝ := fun i j => informedValue v i.1.2.1 i.1.2.2
    (revealedLaw i.1.1 (ρ j.1.1) j.1.2)
  obtain ⟨M, h1, h2⟩ := exists_potential (fun i j => V i j - V j j)
    (fun i : D => menuValue v i.1.2.1 i.1.2.2 (i.1.1 : S → ℝ)) (fun i => V i i)
    (fun i j => by
      rw [sub_add_cancel]
      have h := claim_6_2_benefit_nonneg v i.1.2.1 i.1.2.2 (revealedLaw i.1.1 (ρ j.1.1) j.1.2)
      rwa [barycenter_revealedLaw] at h)
    (fun n f hf => by
      have h := hn n (fun k => (f k).1) (fun k => (f k).2) (congrArg Subtype.val hf)
      have h3 := Finset.sum_range_succ (fun k => V (f k) (f k)) n
      rw [Finset.sum_range_succ', hf, add_left_inj] at h3
      rw [Finset.sum_sub_distrib, h3]
      exact sub_nonpos.2 h)
  obtain ⟨p1, p2, p3, p4, p5⟩ := potentialCost_properties v D M fun i => (h2 i).1
  refine ⟨potentialCost v D M, p1, p2, p3, p4, p5, fun i hi => ?_⟩
  have hp := hD i hi
  have hval : ∀ (μ : Law S), barycenter μ = i.1 → potentialCost v D M μ =
      ⨆ j : D, ENNReal.ofReal
        (informedValue (scaledPayoff v j.1.1 i.1) j.1.2.1 j.1.2.2 μ - M j) := by
    intro μ hμ
    rw [potentialCost, hμ]
    exact ite_eq_left hp
  -- the cost of the revealed law
  have hrev : potentialCost v D M (revealedLaw i.1 (ρ i.1) i.2) =
      ENNReal.ofReal (V ⟨i, hi⟩ ⟨i, hi⟩ - M ⟨i, hi⟩) := by
    rw [hval _ (barycenter_revealedLaw _ _ _)]
    have h4 : ∀ j : D, informedValue (scaledPayoff v j.1.1 i.1) j.1.2.1 j.1.2.2
        (revealedLaw i.1 (ρ i.1) i.2) = V j ⟨i, hi⟩ := fun j =>
      informedValue_scaledPayoff v _ _ hp _
    simp only [h4]
    refine le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal ?_)
      (le_iSup (fun j : D => ENNReal.ofReal (V j ⟨i, hi⟩ - M j)) ⟨i, hi⟩)
    linarith [h1 j ⟨i, hi⟩]
  refine activeMenuRep_of_recommendation hp (isExperiment_scf (ρ i.1) i.2) (ho i hi)
    ⟨barycenter_experimentLaw _ _, fun ν hν => ?_⟩
  have h5 : netValue (informedValue v i.2.1 i.2.2 (revealedLaw i.1 (ρ i.1) i.2))
      (potentialCost v D M (revealedLaw i.1 (ρ i.1) i.2)) = ((M ⟨i, hi⟩ : ℝ) : EReal) := by
    rw [hrev, netValue_of_ne_top _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 (h2 ⟨i, hi⟩).2)]
    congr 1
    exact sub_sub_cancel _ _
  refine le_trans ?_ h5.ge
  rw [netValue_le_coe_iff, hval ν hν]
  have h6 := le_iSup (fun j : D => ENNReal.ofReal
    (informedValue (scaledPayoff v j.1.1 i.1) j.1.2.1 j.1.2.2 ν - M j)) ⟨i, hi⟩
  dsimp only at h6
  rwa [scaledPayoff_self v hp] at h6

/-! ### Theorem 6.14 -/

/-- **Definition 6.4** (Strzalecki, p. 87) for a given prior and utility: one cost function `c`,
normalized and Blackwell-monotone as assumed on p. 86, represents the choices from all menus in
`D`. -/
def IsActiveRep (c : CostFunction S) (p : beliefSet S) (v : X → S → ℝ) (D : Set (Menu X))
    (ρ : S → SCF X) : Prop :=
  Normalized c ∧ BlackwellMonotone c ∧
    ∀ A ∈ D, ActiveMenuRep c p v A.1 A.2 fun s x => (ρ s).P A.1 x

/-- **Necessity in Theorem 6.14** (Strzalecki, p. 94). The cost function need not be normalized or
Blackwell-monotone; it is enough that some information is affordable. -/
theorem theorem_6_14_necessity {c : CostFunction S} {p : beliefSet S} {v : X → S → ℝ}
    {D : Set (Menu X)} {ρ : S → SCF X} (hc : ∃ ν, barycenter ν = p ∧ c ν ≠ ⊤)
    (h : ∀ A ∈ D, ActiveMenuRep c p v A.1 A.2 fun s x => (ρ s).P A.1 x) :
    (∀ A ∈ D, Obedience (p : S → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧ NIAC p v D ρ := by
  have key : ∀ A ∈ D, ∃ μ : Law S, barycenter μ = p ∧ c μ ≠ ⊤ ∧
      MoreInformative μ (revealedLaw p ρ A) ∧
        informedValue v A.1 A.2 (revealedLaw p ρ A) = informedValue v A.1 A.2 μ ∧
          ∀ ν, barycenter ν = p → c ν ≠ ⊤ → informedValue v A.1 A.2 ν - (c ν).toReal ≤
            informedValue v A.1 A.2 μ - (c μ).toReal := by
    intro A hA
    obtain ⟨M, _, β, q, _, _, σ, h1, h2, h3⟩ := h A hA
    obtain ⟨ν₀, h4, h5⟩ := hc
    have h6 : c (messageLaw p β q) ≠ ⊤ := by
      intro h7
      have h8 := h3 ν₀ h4
      rw [h7, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h8
      exact h5 h8
    refine ⟨_, h2, h6, claim_6_2_glued_less_informative h1, claim_6_2_glued_value h1 A.2,
      fun ν hν hν' => ?_⟩
    have h7 := h3 ν hν
    rwa [netValue_of_ne_top _ hν', netValue_of_ne_top _ h6, EReal.coe_le_coe_iff] at h7
  refine ⟨fun A hA => ?_, fun n A hA hn => ?_⟩
  · obtain ⟨M, _, β, q, _, _, σ, h1, -⟩ := h A hA
    exact h1.obedience p.2
  · choose μ k1 k2 k3 k4 k5 using key
    let f : ℕ → D := fun i => ⟨A i, hA i⟩
    exact cyclic_of_potential
      (V := fun i j : D => informedValue v i.1.1 i.1.2 (revealedLaw p ρ j.1))
      (k := fun i => (c (μ i.1 i.2)).toReal) (fun i j => by
        have h1 := k5 i.1 i.2 _ (k1 j.1 j.2) (k2 j.1 j.2)
        have h2 := (k3 j.1 j.2).informedValue_le v i.1.1 i.1.2
        rw [k4 i.1 i.2]
        linarith) n f (Subtype.ext hn)

/-- **Inequality (6.7)** (Strzalecki, p. 94), and (6.8) with `A` and `B` exchanged: the information
revealed on `B` is not worth its cost on `A`. -/
theorem equation_6_7 {c : CostFunction S} {p : beliefSet S} {v : X → S → ℝ} {D : Set (Menu X)}
    {ρ : S → SCF X} (h : IsActiveRep c p v D ρ) {A B : Menu X} (hA : A ∈ D) (hB : B ∈ D) :
    c (revealedLaw p ρ A) ≠ ⊤ ∧ c (revealedLaw p ρ B) ≠ ⊤ ∧
      informedValue v A.1 A.2 (revealedLaw p ρ B) - (c (revealedLaw p ρ B)).toReal ≤
        informedValue v A.1 A.2 (revealedLaw p ρ A) - (c (revealedLaw p ρ A)).toReal := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨_, _, h4⟩ := claim_6_2_optimal_experiment_is_choice h2 (h3 A hA)
  obtain ⟨_, _, h5⟩ := claim_6_2_optimal_experiment_is_choice h2 (h3 B hB)
  have h6 : c (revealedLaw p ρ A) ≠ ⊤ := h4.cost_ne_top h1
  have h7 : c (revealedLaw p ρ B) ≠ ⊤ := h5.cost_ne_top h1
  refine ⟨h6, h7, ?_⟩
  have h8 := h4.2 (revealedLaw p ρ B) (barycenter_revealedLaw p ρ B)
  rw [netValue_of_ne_top _ h7] at h8
  change _ ≤ netValue _ (c (revealedLaw p ρ A)) at h8
  rwa [netValue_of_ne_top _ h6, EReal.coe_le_coe_iff] at h8

/-- **The cost in Theorem 6.14 can be chosen to be convex** (Strzalecki, p. 94), on the laws with a
given mean, and also lower semicontinuous there. -/
theorem theorem_6_14_convex {p : beliefSet S} (hp : FullSupport p) {v : X → S → ℝ}
    {D : Set (Menu X)} {ρ : S → SCF X}
    (ho : ∀ A ∈ D, Obedience (p : S → ℝ) v A.1 fun s x => (ρ s).P A.1 x) (hn : NIAC p v D ρ) :
    ∃ c, IsActiveRep c p v D ρ ∧ ConvexOnPriors c ∧ LscOnPriors c := by
  obtain ⟨c, h1, h2, h3, h4, -, h5⟩ := exists_cost_of_niacAcross (v := v)
    (D := {i : Problem S X | i.1 = p ∧ i.2 ∈ D}) (ρ := fun _ => ρ)
    (fun i hi => hi.1 ▸ hp) (fun i hi => hi.1 ▸ ho i.2 hi.2) (fun n i hi hin => by
      have h := hn n (fun k => (i k).2) (fun k => (hi k).2) (congrArg Prod.snd hin)
      simpa only [(hi _).1] using h)
  exact ⟨c, ⟨h1, h2, fun A hA => h5 (p, A) ⟨rfl, hA⟩⟩, h3, h4⟩

/-- **Theorem 6.14 (Caplin and Dean)** (Strzalecki, p. 94): suppose that `S` is finite and that the
prior `p`, with full support, and the utility `v` are given. The state-dependent stochastic choice
function `ρ`, observed on a collection `D` of menus, satisfies Obedience and NIAC iff it has an
active learning representation. -/
theorem theorem_6_14 {p : beliefSet S} (hp : FullSupport p) (v : X → S → ℝ) (D : Set (Menu X))
    (ρ : S → SCF X) :
    ((∀ A ∈ D, Obedience (p : S → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧ NIAC p v D ρ) ↔
      ∃ c, IsActiveRep c p v D ρ := by
  constructor
  · rintro ⟨ho, hn⟩
    obtain ⟨c, h, -⟩ := theorem_6_14_convex hp ho hn
    exact ⟨c, h⟩
  · rintro ⟨c, h1, -, h3⟩
    exact theorem_6_14_necessity
      ⟨pointLaw p, barycenter_pointLaw p, by rw [h1 p]; exact ENNReal.zero_ne_top⟩ h3

/-- **NIAC across priors characterizes prior-independent costs** (Strzalecki, p. 95): the choices in
the decision problems `(p, A) ∈ D`, whose priors have full support, satisfy Obedience and NIAC
across priors iff one normalized, Blackwell-monotone and prior-independent cost function represents
all of them. -/
theorem claim_6_5_prior_independent {v : X → S → ℝ} {D : Set (Problem S X)}
    {ρ : beliefSet S → S → SCF X} (hD : ∀ i ∈ D, FullSupport i.1) :
    ((∀ i ∈ D, Obedience (i.1 : S → ℝ) v i.2.1 fun s x => (ρ i.1 s).P i.2.1 x) ∧
      NIACAcross v D ρ) ↔ ∃ c : CostFunction S, Normalized c ∧ BlackwellMonotone c ∧
        PriorIndependent c ∧
          ∀ i ∈ D, ActiveMenuRep c i.1 v i.2.1 i.2.2 fun s x => (ρ i.1 s).P i.2.1 x := by
  constructor
  · rintro ⟨ho, hn⟩
    obtain ⟨c, h1, h2, -, -, h3, h4⟩ := exists_cost_of_niacAcross hD ho hn
    exact ⟨c, h1, h2, h3, h4⟩
  · rintro ⟨c, h1, h2, h3, h4⟩
    have key : ∀ i ∈ D, Obedience (i.1 : S → ℝ) v i.2.1 (fun s x => (ρ i.1 s).P i.2.1 x) ∧
        IsOptimalLaw c v i.2.1 i.2.2 i.1 (revealedLaw i.1 (ρ i.1) i.2) := fun i hi => by
      obtain ⟨_, h5, h6⟩ := claim_6_2_optimal_experiment_is_choice h2 (h4 i hi)
      exact ⟨h5, h6⟩
    refine ⟨fun i hi => (key i hi).1, fun n i hi hin => ?_⟩
    -- the cost of an experiment does not depend on the prior
    have hpi : ∀ p p' : beliefSet S, FullSupport p → FullSupport p' → ∀ (τ : S → SCF X)
        (B : Menu X), c (revealedLaw p τ B) = c (revealedLaw p' τ B) := by
      intro p p' hp hp' τ B
      have h5 := isExperiment_scf τ B
      have h6 := isExperiment_relabel (Fintype.equivFin B.1) h5
      have h7 := h3 _ inferInstance _ h6 p p' hp hp'
      rwa [experimentLaw_relabel (Fintype.equivFin B.1) p h5 h6,
        experimentLaw_relabel (Fintype.equivFin B.1) p' h5 h6] at h7
    let f : ℕ → D := fun k => ⟨i k, hi k⟩
    refine cyclic_of_potential (V := fun i j : D => informedValue v i.1.2.1 i.1.2.2
      (revealedLaw i.1.1 (ρ j.1.1) j.1.2))
      (k := fun i => (c (revealedLaw i.1.1 (ρ i.1.1) i.1.2)).toReal) (fun i j => ?_) n f
      (Subtype.ext hin)
    have h5 := (key i.1 i.2).2.2 (revealedLaw i.1.1 (ρ j.1.1) j.1.2)
      (barycenter_revealedLaw _ _ _)
    have h6 := (key i.1 i.2).2.cost_ne_top h1
    have h7 := (key j.1 j.2).2.cost_ne_top h1
    rw [hpi i.1.1 j.1.1 (hD i.1 i.2) (hD j.1 j.2), netValue_of_ne_top _ h7,
      netValue_of_ne_top _ h6, EReal.coe_le_coe_iff] at h5
    exact h5

/-! ### What Theorem 6.14 needs -/

open Classical in
/-- A stochastic choice function that is `r` on the set of all alternatives and uniform on the other
menus. -/
noncomputable def scfOfFull [Fintype X] (r : X → ℝ) (h0 : ∀ x, 0 ≤ r x) (h1 : ∑ x, r x = 1) :
    SCF X :=
  SCF.mk' (fun A x => if A = Finset.univ then r x else (A.card : ℝ)⁻¹)
    (fun A x _ => by
      split_ifs
      · exact h0 x
      · exact inv_nonneg.2 (Nat.cast_nonneg _))
    fun A hA => by
      split_ifs with h
      · rw [h, h1]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
        exact Nat.cast_ne_zero.2 hA.card_ne_zero

theorem scfOfFull_univ [Fintype X] (r : X → ℝ) (h0 : ∀ x, 0 ≤ r x) (h1 : ∑ x, r x = 1) (x : X) :
    (scfOfFull r h0 h1).P Finset.univ x = r x := by
  classical
  simp [scfOfFull, SCF.mk']

/-- The menu of all alternatives. -/
def fullMenu (X : Type u) [Fintype X] [Nonempty X] : Menu X := ⟨Finset.univ, Finset.univ_nonempty⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- NIAC is empty for one menu. -/
theorem niac_singleton (p : beliefSet S) (v : X → S → ℝ) (A : Menu X) (ρ : S → SCF X) :
    NIAC p v {A} ρ := by
  intro n B hB _
  have h : ∀ i, B i = A := fun i => hB i
  simp only [h]
  exact le_rfl

/-- **The formula in Definition 6.4 needs tie-breaking** (Strzalecki, pp. 87, 94): two alternatives
always have the same payoff and each is chosen with probability one half. Obedience and NIAC hold,
and there is a representation with tie-breaking, but there is no experiment for which the
probability of `x` is the probability of the messages after which `x` is optimal: both alternatives
are always optimal, so these probabilities are one. -/
theorem theorem_6_14_printed_false_ties : ∃ (v : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → SCF (Fin 2)),
    (∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (halfBelief : Fin 2 → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧
    NIAC halfBelief v {fullMenu (Fin 2)} ρ ∧
    (∃ c, IsActiveRep c halfBelief v {fullMenu (Fin 2)} ρ) ∧
    ∀ (M : Type) (_ : MeasurableSpace M) (β : Kernel (Fin 2) M) (q : Kernel M (Fin 2)),
      IsMarkovKernel β → ¬ ∀ s x, (ρ s).P Finset.univ x =
        (β s).real {m | ∀ y ∈ (Finset.univ : Finset (Fin 2)), ∫ s', v y s' ∂q m ≤
          ∫ s', v x s' ∂q m} := by
  let ρ : Fin 2 → SCF (Fin 2) := fun _ =>
    scfOfFull (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)
  have ho : ∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (halfBelief : Fin 2 → ℝ) (fun _ _ => 0) A.1 fun s x => (ρ s).P A.1 x := by
    intro A _
    refine (obedience_iff_joint halfBelief.2.1 _ fun s x _ => (ρ s).nonneg _ _).2 ?_
    intro x _ y _
    simp
  have hn := niac_singleton halfBelief (fun _ _ => 0) (fullMenu (Fin 2)) ρ
  refine ⟨fun _ _ => 0, ρ, ho, hn, (theorem_6_14 fullSupport_halfBelief _ _ _).1 ⟨ho, hn⟩,
    fun M _ β q _ h => ?_⟩
  have h1 := h 0 0
  rw [scfOfFull_univ] at h1
  simp at h1

/-- **Theorem 6.14 needs a prior with full support** (Strzalecki, p. 94), as Proposition 5.6 does:
in a state of prior probability zero, Obedience and NIAC do not restrict the choices, but the agent
never takes a strictly dominated action. -/
theorem theorem_6_14_printed_false_support : ∃ (p : beliefSet (Fin 2)) (v : Fin 2 → Fin 2 → ℝ)
    (ρ : Fin 2 → SCF (Fin 2)),
    (∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (p : Fin 2 → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧
    NIAC p v {fullMenu (Fin 2)} ρ ∧ ¬ ∃ c, IsActiveRep c p v {fullMenu (Fin 2)} ρ := by
  obtain ⟨p, v, r, hp, hr, ho, hn⟩ := proposition_5_6_printed_false
  let ρ : Fin 2 → SCF (Fin 2) := fun s => scfOfFull (r s) (hr s).1 (hr s).2
  have h1 : (fun s x => (ρ s).P (fullMenu (Fin 2)).1 x) = r :=
    funext fun s => funext fun x => scfOfFull_univ (r s) (hr s).1 (hr s).2 x
  refine ⟨⟨p, hp⟩, v, ρ, fun A hA => ?_, niac_singleton _ _ _ _, ?_⟩
  · rw [Set.mem_singleton_iff.1 hA, h1]
    exact ho
  · rintro ⟨c, -, -, h⟩
    obtain ⟨M, _, β, q, _, _, σ, h2, -⟩ := h _ rfl
    rw [h1] at h2
    exact hn ⟨M, _, β, q, σ, h2⟩

/-- **The cost in Theorem 6.14 cannot be chosen to be convex across different means** (Strzalecki,
p. 94, "convex in `μ`"), if no information is free for all beliefs, as assumed on p. 86. Full
information is a mixture of the certainties of the states, so it would be free; but there are
choices with a representation for which the agent does not learn although it would be useful. -/
theorem theorem_6_14_convex_printed_false : ∃ (v : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → SCF (Fin 2)),
    (∃ c, IsActiveRep c halfBelief v {fullMenu (Fin 2)} ρ) ∧
    ¬ ∃ c, IsActiveRep c halfBelief v {fullMenu (Fin 2)} ρ ∧
      ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law (Fin 2)),
        c (mixLaw a h0 h1 μ ν) ≤ ENNReal.ofReal a * c μ + ENNReal.ofReal (1 - a) * c ν := by
  let r : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    simp only [r]
    split_ifs <;> norm_num
  let ρ : Fin 2 → SCF (Fin 2) := fun _ => scfOfFull r hr0 (by simp [r])
  have h1 : (fun (s : Fin 2) x => (ρ s).P (fullMenu (Fin 2)).1 x) = fun _ => r :=
    funext fun s => funext fun x => scfOfFull_univ r hr0 (by simp [r]) x
  have hhalf : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have ho : ∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (halfBelief : Fin 2 → ℝ) match2 A.1 fun s x => (ρ s).P A.1 x := by
    intro A hA
    rw [Set.mem_singleton_iff.1 hA, h1]
    refine (obedience_iff_joint halfBelief.2.1 _ fun s x _ => hr0 x).2 fun x _ y _ => ?_
    simp [match2, hhalf]
  refine ⟨match2, ρ, (theorem_6_14 fullSupport_halfBelief _ _ _).1
    ⟨ho, niac_singleton _ _ _ _⟩, ?_⟩
  rintro ⟨c, ⟨h2, h3, h4⟩, h5⟩
  obtain ⟨he, hob, hopt⟩ := claim_6_2_optimal_experiment_is_choice h3 (h4 _ rfl)
  -- full information is a mixture of certainties
  let μ : Law (Fin 2) := mixLaw (1 / 2) (by norm_num) (by norm_num)
    (pointLaw ⟨certainty 0, certainty_mem 0⟩) (pointLaw ⟨certainty 1, certainty_mem 1⟩)
  have hμ : ∀ φ : (Fin 2 → ℝ) → ℝ, ContinuousOn φ (beliefSet (Fin 2)) →
      expect μ φ = 1 / 2 * φ (certainty 0) + (1 - 1 / 2) * φ (certainty 1) := fun φ hφ => by
    rw [expect_mixLaw _ _ _ _ hφ, expect_pointLaw _ hφ, expect_pointLaw _ hφ]
  have hb : barycenter μ = halfBelief := by
    funext s
    rw [barycenter, hμ _ (continuousOn_coord s), hhalf]
    fin_cases s <;> simp [certainty]
    norm_num
  have hc : c μ = 0 := by
    refine le_antisymm ((h5 _ _ _ _ _).trans ?_) bot_le
    rw [h2, h2, mul_zero, mul_zero, add_zero]
  have h6 := hopt.2 μ hb
  rw [hc, netValue_zero] at h6
  have h7 := h6.trans (netValue_anti bot_le)
  change _ ≤ netValue _ 0 at h7
  rw [netValue_zero, EReal.coe_le_coe_iff,
    ← (recommendedValue_eq_iff match2 (fullMenu (Fin 2)).2 he).2 hob, recommendedValue_eq,
    informedValue, hμ _ (continuous_menuValue _ _ _).continuousOn] at h7
  have h8 : ∀ s x, (ρ s).P (fullMenu (Fin 2)).1 x = r x := fun s x =>
    congrFun (congrFun h1 s) x
  have h9 : ∑ x : (fullMenu (Fin 2)).1, ∑ s, (halfBelief : Fin 2 → ℝ) s *
      (ρ s).P (fullMenu (Fin 2)).1 x * match2 x s = 1 / 2 := by
    simp only [h8]
    refine (Finset.sum_coe_sort Finset.univ fun x : Fin 2 =>
      ∑ s, (halfBelief : Fin 2 → ℝ) s * r x * match2 x s).trans ?_
    simp [hhalf, r, match2]
  have h10 : ∀ s : Fin 2, menuValue match2 (fullMenu (Fin 2)).1 (fullMenu (Fin 2)).2
      (certainty s) = 1 := fun s => by
    refine (example_6_2_interim_utility (certainty_mem s)).trans ?_
    fin_cases s <;> simp [certainty]
  rw [h9, h10, h10] at h7
  norm_num at h7

end Strzalecki.RationalInattention
