/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import MWGClassicalDemand.UMPBasic
import Mathlib.Topology.Ultrafilter

/-!
# Exchange economies and excess demand

Chambers and Echenique, *Revealed Preference Theory*, the introduction of Chapter 9 and the
beginning of Section 9.1 (pp. 129-130).

* An exchange economy (`Economy`) has a preference relation on `ℝⁿ₊` and an endowment in `ℝⁿ₊`
  for every consumer. `demandSet` is the set of best affordable bundles, `demandFn` its element
  when it is a singleton, `indivExcess` the excess demand function of a consumer and
  `Economy.excess` the aggregate excess demand function.
* For continuous, strictly convex, locally nonsatiated preferences the demand function is well
  defined at `p ≫ 0` (`claim_9_0_demand_well_defined`); aggregate excess demand is continuous
  (`claim_9_0_excess_continuous`), homogeneous of degree zero (`claim_9_0_excess_homogeneous`)
  and satisfies Walras' law (`claim_9_0_walras`).
* The weak and strong axioms for an excess demand function (`WARPOn`, `SARPOn`), and their
  derivation for a consumer (`claim_9_0_sarp`, `claim_9_0_warp`), for every selection from the
  demand correspondence.
* The price sphere `S` and the simplex `Δ` with their relative interiors.

The norm of the book is Euclidean: `‖p‖ = 1` is written `p ⬝ᵥ p = 1`.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice MWG.ClassicalDemand Filter Topology

variable {n : ℕ}

/-- Relations on the consumption set `ℝⁿ₊`. -/
abbrev Pref (n : ℕ) := nonnegOrthant n → nonnegOrthant n → Prop

/-- An **exchange economy** (Chambers-Echenique, p. 129): a preference on `ℝⁿ₊` and an endowment in
`ℝⁿ₊` for every consumer. -/
structure Economy (I : Type*) (n : ℕ) where
  /-- the preferences -/
  pref : I → Pref n
  /-- the endowments -/
  endow : I → Fin n → ℝ
  endow_nonneg : ∀ i, endow i ∈ nonnegOrthant n

/-- The best affordable bundles `arg max {x ∈ ℝⁿ₊ : p · x ≤ M}` (p. 130). -/
def demandSet (R : Pref n) (p : Fin n → ℝ) (M : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ hx : x ∈ nonnegOrthant n, p ⬝ᵥ x ≤ M ∧
    ∀ y : nonnegOrthant n, p ⬝ᵥ (y : Fin n → ℝ) ≤ M → R ⟨x, hx⟩ y}

open Classical in
/-- The **demand function** `d(p, M)` (p. 130): the element of the demand set when it has exactly
one, and `0` otherwise. -/
noncomputable def demandFn (R : Pref n) (p : Fin n → ℝ) (M : ℝ) : Fin n → ℝ :=
  if h : ∃ x, demandSet R p M = {x} then h.choose else 0

/-- The **excess demand function** `Z(p) = d(p, p · ω) - ω` of a consumer (p. 130). -/
noncomputable def indivExcess (R : Pref n) (ω p : Fin n → ℝ) : Fin n → ℝ :=
  demandFn R p (p ⬝ᵥ ω) - ω

/-- The **aggregate excess demand function** `Z = ∑ᵢ Zⁱ` (p. 130). -/
noncomputable def Economy.excess {I : Type*} [Fintype I] (E : Economy I n) (p : Fin n → ℝ) :
    Fin n → ℝ := ∑ i, indivExcess (E.pref i) (E.endow i) p

/-- Every consumer has exactly one best affordable bundle at `p`. -/
def Economy.SingleValuedAt {I : Type*} (E : Economy I n) (p : Fin n → ℝ) : Prop :=
  ∀ i, ∃ x, demandSet (E.pref i) p (p ⬝ᵥ E.endow i) = {x}

/-- `p ≫ 0` is a **Walrasian equilibrium price** if `Z(p) = 0` (p. 130). -/
def Economy.IsEquilibriumPrice {I : Type*} [Fintype I] (E : Economy I n) (p : Fin n → ℝ) : Prop :=
  StrictlyPositive p ∧ E.excess p = 0

/-- The properties asked of preferences in the Sonnenschein-Mantel-Debreu theorem: continuous,
strictly convex and monotonic. We record strict monotonicity as well. -/
structure RegularPref (R : Pref n) : Prop where
  isPreference : IsPreference R
  continuous : ContinuousPref R
  strictlyConvex : StrictlyConvexPref R
  monotonic : MonotonicPref R
  strictlyMonotonic : StrictlyMonotonicPref R

theorem isUpperSet_nonnegOrthant : IsUpperSet (nonnegOrthant n) :=
  fun _ _ hxy hx l => (hx l).trans (hxy l)

theorem RegularPref.locallyNonsatiated {R : Pref n} (h : RegularPref R) : LocallyNonsatiated R :=
  h.monotonic.locallyNonsatiated isUpperSet_nonnegOrthant

/-- Preferences with a continuous, strictly quasiconcave, strictly increasing utility on `ℝⁿ₊`
are regular, when there is at least one good. -/
theorem regularPref_of_utility (hn : 0 < n) {u : (Fin n → ℝ) → ℝ}
    (hc : ContinuousOn u (nonnegOrthant n)) (hq : StrictQuasiconcaveOn (nonnegOrthant n) u)
    (hm : StrictMonoOn u (nonnegOrthant n)) :
    RegularPref (fun x y : nonnegOrthant n => u y ≤ u x) := by
  have hu : Represents (fun x : nonnegOrthant n => u x)
    (fun x y : nonnegOrthant n => u y ≤ u x) := fun _ _ => Iff.rfl
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsm := (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => hm x.2 y.2 hxy
  exact ⟨hu.isPreference,
    claim_1_2_utility_continuous hu (continuousOn_iff_continuous_domRestrict.1 hc),
    (claim_1_2_utility_strictQuasiconcave hq.1 hu).2 hq, hsm.monotonicPref, hsm⟩

/-! ### Demand -/

theorem demandFn_of_eq {R : Pref n} {p x : Fin n → ℝ} {M : ℝ} (h : demandSet R p M = {x}) :
    demandFn R p M = x := by
  have hex : ∃ x, demandSet R p M = {x} := ⟨x, h⟩
  have h1 : demandFn R p M = hex.choose := by
    unfold demandFn
    exact dite_eq_left hex
  rw [h1]
  exact (Set.singleton_eq_singleton_iff.1 (h.symm.trans hex.choose_spec)).symm

theorem demandFn_congr {R : Pref n} {p p' : Fin n → ℝ} {M M' : ℝ}
    (h : demandSet R p M = demandSet R p' M') : demandFn R p M = demandFn R p' M' := by
  classical
  exact congrArg (fun s : Set (Fin n → ℝ) => if h : ∃ x, s = {x} then h.choose else 0) h

theorem demandFn_mem {R : Pref n} {p : Fin n → ℝ} {M : ℝ} (h : ∃ x, demandSet R p M = {x}) :
    demandSet R p M = {demandFn R p M} := by
  obtain ⟨x, hx⟩ := h
  rw [demandFn_of_eq hx, hx]

theorem indivExcess_of_eq {R : Pref n} {ω p z : Fin n → ℝ}
    (h : demandSet R p (p ⬝ᵥ ω) = {ω + z}) : indivExcess R ω p = z := by
  rw [indivExcess, demandFn_of_eq h, add_sub_cancel_left]

/-- Every finite set of bundles has a best element. -/
theorem exists_best_finset {X : Type*} {R : X → X → Prop} (hR : IsPreference R) {B : Set X}
    (hB : B.Nonempty) (s : Finset B) : ∃ m ∈ B, ∀ y ∈ s, R m y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hB.some, hB.some_mem, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert a s _ ih =>
    obtain ⟨m, hm, hmax⟩ := ih
    rcases hR.complete m a with h | h
    · refine ⟨m, hm, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h
      · exact hmax y hy
    · refine ⟨a, a.2, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (hR.complete y y).elim id id
      · exact hR.trans _ _ _ h (hmax y hy)

/-- **The demand function is well defined** (Chambers-Echenique, p. 130): a continuous strictly
convex preference relation has exactly one best bundle in `{x ∈ ℝⁿ₊ : p · x ≤ M}`, for `p ≫ 0` and
`M ≥ 0`. (Local nonsatiation, which the book assumes as well, is not needed here.) -/
theorem claim_9_0_demand_well_defined {R : Pref n} (hR : IsPreference R) (hc : ContinuousPref R)
    (hs : StrictlyConvexPref R) {p : Fin n → ℝ} (hp : StrictlyPositive p) {M : ℝ} (hM : 0 ≤ M) :
    ∃ x, demandSet R p M = {x} := by
  set B : Set (nonnegOrthant n) := {x | p ⬝ᵥ (x : Fin n → ℝ) ≤ M} with hB
  have hBc : IsCompact B := by
    rw [Subtype.isCompact_iff]
    convert isCompact_budgetSet hp M using 1
    ext x
    simp [hB, budgetSet, and_comm]
  have hBn : B.Nonempty := ⟨⟨0, fun _ => le_rfl⟩, by simpa [hB] using hM⟩
  obtain ⟨x, hx, hbest⟩ := hBc.inter_iInter_nonempty (fun y : B => UpperContour R y)
    (fun y => (hc y).1) (by
      intro s
      obtain ⟨m, hm, hmax⟩ := exists_best_finset hR hBn s
      exact ⟨m, hm, Set.mem_iInter₂.2 fun y hy => hmax y hy⟩)
  have hbest' : ∀ y : nonnegOrthant n, p ⬝ᵥ (y : Fin n → ℝ) ≤ M → R x y := fun y hy =>
    Set.mem_iInter.1 hbest ⟨y, hy⟩
  refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨⟨x.2, hx, hbest'⟩, ?_⟩⟩
  rintro z ⟨hz, hzM, hzb⟩
  by_contra hne
  have hx' : p ⬝ᵥ (x : Fin n → ℝ) ≤ M := hx
  have hw : (1 / 2 : ℝ) • (x : Fin n → ℝ) + (1 - 1 / 2 : ℝ) • z ∈ nonnegOrthant n := by
    intro l
    have h1 := x.2 l
    have h2 := hz l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hst := hs x x ⟨z, hz⟩ ⟨_, hw⟩ (1 / 2) (by norm_num) (by norm_num) (hbest' x hx')
    (hzb x hx') (fun h => hne (congrArg Subtype.val h).symm) rfl
  refine hst.2 (hbest' _ ?_)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

/-- Walras' law for demanded bundles: a best affordable bundle of a locally nonsatiated preference
costs all of the income. -/
theorem demandSet_exhausts {R : Pref n} (hl : LocallyNonsatiated R) {p x : Fin n → ℝ} {M : ℝ}
    (hx : x ∈ demandSet R p M) : p ⬝ᵥ x = M := by
  obtain ⟨hx0, hxM, hb⟩ := hx
  refine le_antisymm hxM (not_lt.1 fun hlt => ?_)
  have hcont : Continuous fun y : Fin n → ℝ => p ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  have hev : ∀ᶠ y in 𝓝 x, p ⬝ᵥ y < M := hcont.continuousAt.eventually_lt continuousAt_const hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨y, hy, hst⟩ := hl ⟨x, hx0⟩ ε hε
  rw [dist_comm] at hy
  exact hst.2 (hb y (hball hy).le)

theorem demandSet_smul (R : Pref n) (p : Fin n → ℝ) (M : ℝ) {t : ℝ} (ht : 0 < t) :
    demandSet R (t • p) (t * M) = demandSet R p M := by
  have h : ∀ y : Fin n → ℝ, (t • p) ⬝ᵥ y ≤ t * M ↔ p ⬝ᵥ y ≤ M := fun y => by
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_iff_right₀ ht
  simp only [demandSet, h]

/-- Excess demand is **homogeneous of degree zero** (Chambers-Echenique, p. 130), for arbitrary
preferences. -/
theorem claim_9_0_excess_homogeneous {I : Type*} [Fintype I] (E : Economy I n) (p : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) : E.excess (t • p) = E.excess p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indivExcess, indivExcess, smul_dotProduct, smul_eq_mul,
    demandFn_congr (demandSet_smul _ _ _ ht)]

/-- **Walras' law** (Chambers-Echenique, p. 130): `p · Z(p) = 0` wherever demand is single
valued. -/
theorem claim_9_0_walras {I : Type*} [Fintype I] {E : Economy I n}
    (hl : ∀ i, LocallyNonsatiated (E.pref i)) {p : Fin n → ℝ} (hp : E.SingleValuedAt p) :
    p ⬝ᵥ E.excess p = 0 := by
  rw [Economy.excess, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : demandFn (E.pref i) p (p ⬝ᵥ E.endow i) ∈
      demandSet (E.pref i) p (p ⬝ᵥ E.endow i) := by
    rw [demandFn_mem (hp i)]
    exact Set.mem_singleton _
  rw [indivExcess, dotProduct_sub, demandSet_exhausts (hl i) h, sub_self]

theorem dot_nonneg_of_nonneg {p x : Fin n → ℝ} (hp : ∀ l, 0 ≤ p l) (hx : ∀ l, 0 ≤ x l) :
    0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (hx l)

theorem eq_zero_of_dot_nonpos {p x : Fin n → ℝ} (hp : StrictlyPositive p)
    (hx : ∀ l, 0 ≤ x l) (h : p ⬝ᵥ x ≤ 0) : x = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hp l).le (hx l)).1
    (le_antisymm h (dot_nonneg_of_nonneg (fun l => (hp l).le) hx))
  funext l
  exact (mul_eq_zero.1 (h0 l (Finset.mem_univ l))).resolve_left (hp l).ne'

/-- The excess demand function of a consumer is continuous on `ℝⁿ₊₊`. -/
theorem indivExcess_continuousOn {R : Pref n} (hR : IsPreference R) (hc : ContinuousPref R)
    (hs : StrictlyConvexPref R) {ω : Fin n → ℝ} (hω : ω ∈ nonnegOrthant n) :
    ContinuousOn (indivExcess R ω) {p | StrictlyPositive p} := by
  have hdot : ∀ a : Fin n → ℝ, Continuous fun p : Fin n → ℝ => p ⬝ᵥ a := fun a => by
    unfold dotProduct
    fun_prop
  have hdem : ∀ p, StrictlyPositive p → demandFn R p (p ⬝ᵥ ω) ∈ demandSet R p (p ⬝ᵥ ω) := by
    intro p hp
    rw [demandFn_mem (claim_9_0_demand_well_defined hR hc hs hp
      (dot_nonneg_of_nonneg (fun l => (hp l).le) hω))]
    exact Set.mem_singleton _
  have horth : IsClosed (nonnegOrthant n) := by
    have : nonnegOrthant n = Set.Ici 0 := rfl
    rw [this]
    exact isClosed_Ici
  have hopen : ∀ p₀ : Fin n → ℝ, StrictlyPositive p₀ →
      ∀ᶠ p in 𝓝 p₀, ∀ l, p₀ l / 2 < p l ∧ p l < 2 * p₀ l := fun p₀ hp₀ =>
    eventually_all.2 fun l =>
      (continuousAt_const.eventually_lt (continuous_apply l).continuousAt
        (by linarith [hp₀ l])).and ((continuous_apply l).continuousAt.eventually_lt
        continuousAt_const (by linarith [hp₀ l]))
  refine ContinuousOn.sub (fun p₀ hp₀ => ContinuousAt.continuousWithinAt ?_) continuousOn_const
  have hp₀' : StrictlyPositive p₀ := hp₀
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hM0 : 0 ≤ p₀ ⬝ᵥ ω := dot_nonneg_of_nonneg (fun l => (hp₀' l).le) hω
  -- the demands stay in a compact set
  have hC : ∀ᶠ p in (U : Filter (Fin n → ℝ)), StrictlyPositive p ∧
      demandFn R p (p ⬝ᵥ ω) ∈ budgetSet (fun l => p₀ l / 2) (2 * p₀ ⬝ᵥ ω) := by
    filter_upwards [hU (hopen p₀ hp₀')] with p hp
    have hpp : StrictlyPositive p := fun l => (half_pos (hp₀' l)).trans (hp l).1
    obtain ⟨h0, h1, -⟩ := hdem p hpp
    refine ⟨hpp, h0, ?_⟩
    calc (fun l => p₀ l / 2) ⬝ᵥ demandFn R p (p ⬝ᵥ ω) ≤ p ⬝ᵥ demandFn R p (p ⬝ᵥ ω) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hp l).1.le (h0 l)
      _ ≤ p ⬝ᵥ ω := h1
      _ ≤ ∑ l, 2 * (p₀ l * ω l) := Finset.sum_le_sum fun l _ => by
          have := mul_le_mul_of_nonneg_right (hp l).2.le (hω l)
          linarith
      _ = 2 * p₀ ⬝ᵥ ω := by rw [← Finset.mul_sum]; rfl
  obtain ⟨x, hxC, hx⟩ := (isCompact_budgetSet (fun l => half_pos (hp₀' l)) _).ultrafilter_le_nhds
    (U.map fun p => demandFn R p (p ⬝ᵥ ω)) (le_principal_iff.2 (hC.mono fun _ h => h.2))
  have hx' : Tendsto (fun p => demandFn R p (p ⬝ᵥ ω)) U (𝓝 x) := hx
  have hUid : Tendsto (fun p => p) (U : Filter (Fin n → ℝ)) (𝓝 p₀) := hU
  -- the limit is affordable
  have hxM : p₀ ⬝ᵥ x ≤ p₀ ⬝ᵥ ω := by
    have h1 : Tendsto (fun p => p ⬝ᵥ demandFn R p (p ⬝ᵥ ω)) U (𝓝 (p₀ ⬝ᵥ x)) := by
      unfold dotProduct
      refine tendsto_finsetSum _ fun l _ => ?_
      exact (((continuous_apply l).tendsto _).comp hUid).mul
        (((continuous_apply l).tendsto _).comp hx')
    have h2 : Tendsto (fun p => p ⬝ᵥ ω) U (𝓝 (p₀ ⬝ᵥ ω)) := ((hdot ω).tendsto _).comp hUid
    exact le_of_tendsto_of_tendsto h1 h2 (hC.mono fun p hp => (hdem p hp.1).2.1)
  -- it is at least as good as every strictly affordable bundle
  have hlt : ∀ y : nonnegOrthant n, p₀ ⬝ᵥ (y : Fin n → ℝ) < p₀ ⬝ᵥ ω → R ⟨x, hxC.1⟩ y := by
    intro y hy
    have hcl : IsClosed (Subtype.val '' UpperContour R y) :=
      horth.isClosedEmbedding_subtypeVal.isClosedMap _ (hc y).1
    have hev : ∀ᶠ p in (U : Filter (Fin n → ℝ)),
        demandFn R p (p ⬝ᵥ ω) ∈ Subtype.val '' UpperContour R y := by
      filter_upwards [hC, hU ((hdot y).continuousAt.eventually_lt (hdot ω).continuousAt hy)]
        with p hp hpy
      obtain ⟨h0, -, h2⟩ := hdem p hp.1
      exact ⟨⟨_, h0⟩, h2 y (le_of_lt hpy), rfl⟩
    obtain ⟨z, hz, hzx⟩ := hcl.mem_of_tendsto hx' hev
    have : z = ⟨x, hxC.1⟩ := Subtype.ext hzx
    exact this ▸ hz
  have hle : ∀ y : nonnegOrthant n, p₀ ⬝ᵥ (y : Fin n → ℝ) ≤ p₀ ⬝ᵥ ω → R ⟨x, hxC.1⟩ y := by
    intro y hy
    rcases hM0.eq_or_lt with h0 | h0
    · rw [← h0] at hy hxM
      have h1 := eq_zero_of_dot_nonpos hp₀' y.2 hy
      have h2 := eq_zero_of_dot_nonpos hp₀' hxC.1 hxM
      have : y = ⟨x, hxC.1⟩ := Subtype.ext (h1.trans h2.symm)
      rw [this]
      exact (hR.complete _ _).elim id id
    · have hty : ∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) • (y : Fin n → ℝ) ∈ nonnegOrthant n :=
        fun t l => mul_nonneg t.2.1 (y.2 l)
      have hcont : Continuous fun t : Set.Icc (0 : ℝ) 1 =>
          (⟨(t : ℝ) • (y : Fin n → ℝ), hty t⟩ : nonnegOrthant n) := by fun_prop
      have hcl : IsClosed {t : Set.Icc (0 : ℝ) 1 |
          R ⟨x, hxC.1⟩ ⟨(t : ℝ) • (y : Fin n → ℝ), hty t⟩} := (hc ⟨x, hxC.1⟩).2.preimage hcont
      have h1 : Tendsto (fun k : ℕ => (⟨1 - 1 / ((k : ℝ) + 1),
          by rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k],
          by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := k)]⟩ : Set.Icc (0 : ℝ) 1)) atTop
          (𝓝 ⟨1, zero_le_one, le_rfl⟩) := by
        rw [tendsto_subtype_rng]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := hcl.mem_of_tendsto h1 (Eventually.of_forall fun k => hlt _ (by
        simp only [dotProduct_smul, smul_eq_mul]
        have h3 := Nat.one_div_pos_of_nat (α := ℝ) (n := k)
        have h4 : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have h5 := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 h4)
        have h6 := mul_pos h3 h0
        linarith))
      have h3 : (⟨(1 : ℝ) • (y : Fin n → ℝ), hty ⟨1, zero_le_one, le_rfl⟩⟩ : nonnegOrthant n) = y :=
        Subtype.ext (one_smul ℝ _)
      have h4 : R ⟨x, hxC.1⟩ ⟨(1 : ℝ) • (y : Fin n → ℝ), hty ⟨1, zero_le_one, le_rfl⟩⟩ := h2
      rwa [h3] at h4
  have hmem : x ∈ demandSet R p₀ (p₀ ⬝ᵥ ω) := ⟨hxC.1, hxM, hle⟩
  rw [demandFn_mem (claim_9_0_demand_well_defined hR hc hs hp₀' hM0), Set.mem_singleton_iff]
    at hmem
  change Tendsto _ _ (𝓝 (demandFn R p₀ (p₀ ⬝ᵥ ω)))
  rw [← hmem]
  exact hx'

/-- **Aggregate excess demand is continuous** on `ℝⁿ₊₊` (Chambers-Echenique, p. 130). -/
theorem claim_9_0_excess_continuous {I : Type*} [Fintype I] {E : Economy I n}
    (hR : ∀ i, IsPreference (E.pref i)) (hc : ∀ i, ContinuousPref (E.pref i))
    (hs : ∀ i, StrictlyConvexPref (E.pref i)) :
    ContinuousOn E.excess {p | StrictlyPositive p} :=
  continuousOn_finsetSum _ fun i _ =>
    indivExcess_continuousOn (hR i) (hc i) (hs i) (E.endow_nonneg i)

/-- Demand is single valued at every `p ≫ 0` when preferences are continuous and strictly
convex. -/
theorem Economy.singleValuedAt {I : Type*} {E : Economy I n} (hE : ∀ i, RegularPref (E.pref i))
    {p : Fin n → ℝ} (hp : StrictlyPositive p) : E.SingleValuedAt p := fun i =>
  claim_9_0_demand_well_defined (hE i).isPreference (hE i).continuous (hE i).strictlyConvex hp
    (dot_nonneg_of_nonneg (fun l => (hp l).le) (E.endow_nonneg i))

/-! ### Revealed preference axioms for excess demand -/

/-- The **weak axiom of revealed preference** for an excess demand function on a set of prices
(Chambers-Echenique, p. 130): there are no `p` and `q` with `q · Z(p) < 0` and `p · Z(q) ≤ 0`. -/
def WARPOn (S : Set (Fin n → ℝ)) (Z : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ (q ⬝ᵥ Z p < 0 ∧ p ⬝ᵥ Z q ≤ 0)

/-- The **strong axiom of revealed preference** for an excess demand function on a set of prices
(Chambers-Echenique, p. 130): there is no sequence `p₀, …, p_K` with `pₖ · Z(pₖ₊₁) ≤ 0` for `k < K`
and `p_K · Z(p₀) < 0`. -/
def SARPOn (S : Set (Fin n → ℝ)) (Z : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (K : ℕ) (p : ℕ → Fin n → ℝ), (∀ k ≤ K, p k ∈ S) → (∀ k < K, p k ⬝ᵥ Z (p (k + 1)) ≤ 0) →
    ¬ p K ⬝ᵥ Z (p 0) < 0

theorem SARPOn.warpOn {S : Set (Fin n → ℝ)} {Z : (Fin n → ℝ) → Fin n → ℝ} (h : SARPOn S Z) :
    WARPOn S Z := by
  rintro p hp q hq ⟨h1, h2⟩
  refine h 1 (fun k => if k = 0 then p else q) (fun k _ => ?_) (fun k hk => ?_) ?_
  · by_cases hk : k = 0 <;> simp [hk, hp, hq]
  · obtain rfl : k = 0 := by omega
    simpa using h2
  · simpa using h1

/-- A level function is enough for the strong axiom: `p · Z(q) ≤ 0` must imply that the level of
`p` is not above that of `q`, and `p · Z(q) < 0` that it is below. -/
theorem sarpOn_of_level {S : Set (Fin n → ℝ)} {Z : (Fin n → ℝ) → Fin n → ℝ}
    (v : (Fin n → ℝ) → ℝ) (h1 : ∀ p ∈ S, ∀ q ∈ S, p ⬝ᵥ Z q ≤ 0 → v p ≤ v q)
    (h2 : ∀ p ∈ S, ∀ q ∈ S, p ⬝ᵥ Z q < 0 → v p < v q) : SARPOn S Z := by
  intro K p hp hch hlt
  have h : ∀ k ≤ K, v (p 0) ≤ v (p k) := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (h1 _ (hp k (by omega)) _ (hp _ hk) (hch k (by omega)))
  exact absurd (h2 _ (hp K le_rfl) _ (hp 0 (Nat.zero_le K)) hlt) (not_lt.2 (h K le_rfl))

/-- Restatement of the weak axiom for the demand function (Chambers-Echenique, p. 130): the
inequalities on `Z = d - ω` say `q · d(p) < q · ω` and `p · d(q) ≤ p · ω`. -/
theorem claim_9_0_warp_iff (S : Set (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin n → ℝ)
    (ω : Fin n → ℝ) : WARPOn S (fun p => d p - ω) ↔
      ∀ p ∈ S, ∀ q ∈ S, ¬ (q ⬝ᵥ d p < q ⬝ᵥ ω ∧ p ⬝ᵥ d q ≤ p ⬝ᵥ ω) := by
  simp only [WARPOn, dotProduct_sub, sub_neg, sub_nonpos]

/-- **The strong axiom holds for a consumer** (Chambers-Echenique, p. 130): every selection
`p ↦ ω + Z(p)` from the demand correspondence of a locally nonsatiated preference gives an excess
demand function with the strong axiom. No restriction on the prices is needed. -/
theorem claim_9_0_sarp {R : Pref n} (hR : IsPreference R) (hl : LocallyNonsatiated R)
    {ω : Fin n → ℝ} {S : Set (Fin n → ℝ)} {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ∀ p ∈ S, ω + Z p ∈ demandSet R p (p ⬝ᵥ ω)) : SARPOn S Z := by
  intro K p hp hch hlt
  have hafford : ∀ q r : Fin n → ℝ, q ⬝ᵥ (ω + Z r) = q ⬝ᵥ ω + q ⬝ᵥ Z r := fun q r =>
    dotProduct_add _ _ _
  have hX : ∀ k ≤ K, ω + Z (p k) ∈ nonnegOrthant n := fun k hk => (hZ _ (hp k hk)).1
  have h : ∀ k, ∀ hk : k ≤ K,
      R ⟨_, hX 0 (Nat.zero_le K)⟩ ⟨_, hX k hk⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => (hR.complete _ _).elim id id
    | succ k ih =>
      intro hk
      refine hR.trans _ _ _ (ih (by omega)) ((hZ _ (hp k (by omega))).2.2 ⟨_, hX _ hk⟩ ?_)
      have := hch k (by omega)
      simp only [hafford]
      linarith
  have hback := (hZ _ (hp K le_rfl)).2.2 ⟨_, hX 0 (Nat.zero_le K)⟩ (by
    simp only [hafford]
    linarith)
  have h0 : ω + Z (p 0) ∈ demandSet R (p K) (p K ⬝ᵥ ω) :=
    ⟨hX 0 (Nat.zero_le K), by rw [hafford]; linarith, fun y hy =>
      hR.trans _ _ _ (h K le_rfl) ((hZ _ (hp K le_rfl)).2.2 y hy)⟩
  have h1 := demandSet_exhausts hl h0
  rw [hafford] at h1
  linarith

/-- **The weak axiom holds for a consumer** (Chambers-Echenique, p. 130). -/
theorem claim_9_0_warp {R : Pref n} (hR : IsPreference R) (hl : LocallyNonsatiated R)
    {ω : Fin n → ℝ} {S : Set (Fin n → ℝ)} {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ∀ p ∈ S, ω + Z p ∈ demandSet R p (p ⬝ᵥ ω)) : WARPOn S Z :=
  (claim_9_0_sarp hR hl hZ).warpOn

/-- The excess demand function of a consumer satisfies the strong axiom wherever demand is single
valued. -/
theorem indivExcess_sarpOn {R : Pref n} (hR : IsPreference R) (hl : LocallyNonsatiated R)
    {ω : Fin n → ℝ} {S : Set (Fin n → ℝ)}
    (hS : ∀ p ∈ S, ∃ x, demandSet R p (p ⬝ᵥ ω) = {x}) : SARPOn S (indivExcess R ω) :=
  claim_9_0_sarp hR hl fun p hp => by
    rw [indivExcess, add_sub_cancel, demandFn_mem (hS p hp)]
    exact Set.mem_singleton _

/-! ### The price sphere and the simplex -/

/-- The price sphere `S = {p ∈ ℝⁿ₊ : ‖p‖ = 1}` (p. 130), with the Euclidean norm. -/
def priceSphere (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ l, 0 ≤ p l) ∧ p ⬝ᵥ p = 1}

/-- The relative interior `int S`: strictly positive prices of norm one. -/
def priceSphereInt (n : ℕ) : Set (Fin n → ℝ) := {p | StrictlyPositive p ∧ p ⬝ᵥ p = 1}

/-- The price simplex `Δ = {p ∈ ℝⁿ₊ : ∑ pᵢ = 1}` (p. 130). -/
def priceSimplex (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1}

/-- The relative interior `int Δ`: strictly positive prices with sum one. -/
def priceSimplexInt (n : ℕ) : Set (Fin n → ℝ) := {p | StrictlyPositive p ∧ ∑ l, p l = 1}

theorem priceSphereInt_subset : priceSphereInt n ⊆ priceSphere n :=
  fun _ hp => ⟨fun l => (hp.1 l).le, hp.2⟩

theorem priceSimplexInt_subset : priceSimplexInt n ⊆ priceSimplex n :=
  fun _ hp => ⟨fun l => (hp.1 l).le, hp.2⟩

theorem priceSphere_le_one {p : Fin n → ℝ} (hp : p ∈ priceSphere n) (l : Fin n) : p l ≤ 1 := by
  have h := Finset.single_le_sum (f := fun l => p l * p l) (fun l _ => mul_self_nonneg (p l))
    (Finset.mem_univ l)
  have h1 : ∑ l, p l * p l = 1 := hp.2
  rw [h1] at h
  nlinarith [hp.1 l]

/-- `int S` is the interior of `S` relative to the unit sphere of `ℝⁿ`. -/
theorem claim_9_1_sphere_interior (p : Fin n → ℝ) : p ∈ priceSphereInt n ↔
    p ⬝ᵥ p = 1 ∧ ∀ᶠ q in 𝓝 p, q ⬝ᵥ q = 1 → q ∈ priceSphere n := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have : ∀ᶠ q in 𝓝 p, ∀ l, 0 < q l := eventually_all.2 fun l =>
      continuousAt_const.eventually_lt (continuous_apply l).continuousAt (h1 l)
    filter_upwards [this] with q hq hq1
    exact ⟨fun l => (hq l).le, hq1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h1⟩
    have hp := h2.self_of_nhds h1
    refine lt_of_le_of_ne (hp.1 i) fun h0 => ?_
    let c : ℝ → Fin n → ℝ := fun t => (√(1 + t ^ 2))⁻¹ • (p - t • Pi.single i 1)
    have hs : ∀ t : ℝ, 0 < √(1 + t ^ 2) := fun t => Real.sqrt_pos.2 (by positivity)
    have hc : Continuous c := by
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun t => (hs t).ne') ?_
      fun_prop
    have hc0 : c 0 = p := by simp [c]
    have hct : ∀ t, c t ⬝ᵥ c t = 1 := by
      intro t
      have hsq : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
      have hne := (hs t).ne'
      simp only [c, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, h1,
        single_dotProduct, dotProduct_single, ← h0, smul_eq_mul, Pi.single_eq_same, Pi.smul_apply,
        Pi.sub_apply]
      field_simp
      nlinarith
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ priceSphere n := by
      have : Tendsto c (𝓝 0) (𝓝 p) := by
        have := hc.tendsto 0
        rwa [hc0] at this
      exact (this.eventually h2).mono fun t ht => ht (hct t)
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h3 := ht.1 i
    have ht0' : 0 < t := ht0
    simp only [c, Pi.smul_apply, Pi.sub_apply, ← h0, Pi.single_eq_same, smul_eq_mul, mul_one,
      zero_sub, mul_neg] at h3
    have := mul_pos (inv_pos.2 (hs t)) ht0'
    linarith

/-- `int Δ` is the interior of `Δ` relative to the hyperplane `∑ pᵢ = 1`. -/
theorem claim_9_1_simplex_interior (p : Fin n → ℝ) : p ∈ priceSimplexInt n ↔
    ∑ l, p l = 1 ∧ ∀ᶠ q in 𝓝 p, ∑ l, q l = 1 → q ∈ priceSimplex n := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have : ∀ᶠ q in 𝓝 p, ∀ l, 0 < q l := eventually_all.2 fun l =>
      continuousAt_const.eventually_lt (continuous_apply l).continuousAt (h1 l)
    filter_upwards [this] with q hq hq1
    exact ⟨fun l => (hq l).le, hq1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h1⟩
    have hp := h2.self_of_nhds h1
    refine lt_of_le_of_ne (hp.1 i) fun h0 => ?_
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra hcon
      push Not at hcon
      have : ∑ l, p l = 0 := Finset.sum_eq_zero fun l _ => by rw [hcon l, ← h0]
      linarith
    let c : ℝ → Fin n → ℝ := fun t => p + t • (Pi.single j 1 - Pi.single i 1)
    have hc : Continuous c := by fun_prop
    have hc0 : c 0 = p := by simp [c]
    have hct : ∀ t, ∑ l, c t l = 1 := by
      intro t
      simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, h1]
      simp
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ priceSimplex n := by
      have : Tendsto c (𝓝 0) (𝓝 p) := by
        have := hc.tendsto 0
        rwa [hc0] at this
      exact (this.eventually h2).mono fun t ht => ht (hct t)
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h3 := ht.1 i
    have ht0' : 0 < t := ht0
    simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ← h0, Pi.single_eq_same, smul_eq_mul,
      Pi.single_eq_of_ne hj.symm] at h3
    linarith

theorem normalize_sphere (hn : 0 < n) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    0 < (√(p ⬝ᵥ p))⁻¹ ∧ (√(p ⬝ᵥ p))⁻¹ • p ∈ priceSphereInt n := by
  have h0 : 0 < p ⬝ᵥ p :=
    Finset.sum_pos (fun l _ => mul_pos (hp l) (hp l)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hs : 0 < √(p ⬝ᵥ p) := Real.sqrt_pos.2 h0
  have hsq : √(p ⬝ᵥ p) * √(p ⬝ᵥ p) = p ⬝ᵥ p := Real.mul_self_sqrt h0.le
  refine ⟨inv_pos.2 hs, fun l => mul_pos (inv_pos.2 hs) (hp l), ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  nth_rewrite 3 [← hsq]
  field_simp

theorem normalize_simplex (hn : 0 < n) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    0 < (∑ l, p l)⁻¹ ∧ (∑ l, p l)⁻¹ • p ∈ priceSimplexInt n := by
  have h0 : 0 < ∑ l, p l := Finset.sum_pos (fun l _ => hp l) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨inv_pos.2 h0, fun l => mul_pos (inv_pos.2 h0) (hp l), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ h0.ne'

/-- **No loss of generality in normalizing prices** (Chambers-Echenique, p. 130): two functions
homogeneous of degree zero on `ℝⁿ₊₊` that agree on `int S`, or on `int Δ`, agree. -/
theorem claim_9_1_normalize {Z Z' : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ∀ p, StrictlyPositive p → ∀ t : ℝ, 0 < t → Z (t • p) = Z p)
    (hZ' : ∀ p, StrictlyPositive p → ∀ t : ℝ, 0 < t → Z' (t • p) = Z' p)
    (h : Set.EqOn Z Z' (priceSphereInt n) ∨ Set.EqOn Z Z' (priceSimplexInt n)) :
    Set.EqOn Z Z' {p | StrictlyPositive p} := by
  intro p hp
  have hp' : StrictlyPositive p := hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · funext l
    exact l.elim0
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := normalize_sphere hn hp'
    rw [← hZ p hp' _ h1, ← hZ' p hp' _ h1, h h2]
  · obtain ⟨h1, h2⟩ := normalize_simplex hn hp'
    rw [← hZ p hp' _ h1, ← hZ' p hp' _ h1, h h2]

/-! ### A concrete regular preference -/

/-- The preference with utility `∑ₗ √xₗ` is regular, for any positive number of goods: the
hypotheses of this chapter are satisfiable. -/
theorem sqrtPref_regular (hn : 0 < n) :
    RegularPref (fun x y : nonnegOrthant n =>
      ∑ l, √((y : Fin n → ℝ) l) ≤ ∑ l, √((x : Fin n → ℝ) l)) := by
  refine regularPref_of_utility (u := fun x : Fin n → ℝ => ∑ l, √(x l)) hn
    (Continuous.continuousOn (by fun_prop)) ⟨convex_Ici 0, fun y hy z hz hyz t h0 h1 => ?_⟩ ?_
  · have hs : 0 < 1 - t := by linarith
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hyz
    have h2 : t * ∑ l, √(y l) + (1 - t) * ∑ l, √(z l) < ∑ l, √((t • y + (1 - t) • z) l) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · exact Real.strictConcaveOn_sqrt.concaveOn.2 (hy l) (hz l) h0.le hs.le (by ring)
      · exact Real.strictConcaveOn_sqrt.2 (hy k) (hz k) hk h0 hs (by ring)
    refine lt_of_le_of_lt ?_ h2
    have h3 := min_le_left (∑ l, √(y l)) (∑ l, √(z l))
    have h4 := min_le_right (∑ l, √(y l)) (∑ l, √(z l))
    nlinarith
  · intro x hx y _ hxy
    obtain ⟨hle, k, hk⟩ := Pi.lt_def.1 hxy
    exact Finset.sum_lt_sum (fun l _ => Real.sqrt_le_sqrt (hle l))
      ⟨k, Finset.mem_univ k, Real.sqrt_lt_sqrt (hx k) hk⟩

/-- A concrete economy for the results of the chapter introduction: `I` consumers with the
preferences of `sqrtPref_regular` and one unit of every good each. -/
theorem claim_9_0_instance (I : Type*) (hn : 0 < n) : ∃ E : Economy I n,
    (∀ i, RegularPref (E.pref i)) ∧ ∀ p, StrictlyPositive p → E.SingleValuedAt p :=
  ⟨⟨fun _ x y => ∑ l, √((y : Fin n → ℝ) l) ≤ ∑ l, √((x : Fin n → ℝ) l), fun _ _ => 1,
    fun _ _ => zero_le_one⟩, fun _ => sqrtPref_regular hn, fun _ hp =>
      Economy.singleValuedAt (fun _ => sqrtPref_regular hn) hp⟩

end CE.GeneralEquilibrium
