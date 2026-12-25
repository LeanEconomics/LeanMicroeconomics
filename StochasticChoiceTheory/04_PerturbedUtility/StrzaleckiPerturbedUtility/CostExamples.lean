/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import StrzaleckiPerturbedUtility.AdditiveCost

/-!
# Examples of costs

Strzalecki, *Stochastic Choice Theory*, p. 42.

* `claim_3_8_exists`: for a lower semicontinuous cost `φ` every utility `v` defines a stochastic
  choice function (the maximum is attained, by compactness).
* The entropy cost `φ(t) = t log t` gives logit, so logit is an APU with steep cost as well as an
  additive random utility.
* Harsanyi's logarithmic cost `φ(t) = -log t`, with `φ(0) = ∞`, is steep.
* The quadratic cost `φ(t) = t²` is not steep and Positivity can fail; the solution is the
  projection of `v/2` on the simplex (sparsemax).
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Existence -/

theorem ereal_sub_le_sub {a b : ℝ} {c d : EReal} (hc : c ≠ ⊥) (hd : d ≠ ⊥)
    (h : c + ((-a : ℝ) : EReal) ≤ d + ((-b : ℝ) : EReal)) : (b : EReal) - d ≤ (a : EReal) - c := by
  induction d with
  | bot => exact absurd rfl hd
  | top =>
    rw [EReal.sub_top]
    exact bot_le
  | coe d =>
    induction c with
    | bot => exact absurd rfl hc
    | top =>
      rw [EReal.top_add_coe, ← EReal.coe_add, top_le_iff] at h
      exact absurd h (EReal.coe_ne_top _)
    | coe c =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

theorem lowerSemicontinuousOn_ereal_sum {E ι : Type*} [TopologicalSpace E] {S : Set E}
    (s : Finset ι) {f : ι → E → EReal} (h : ∀ i ∈ s, LowerSemicontinuousOn (f i) S)
    (hb : ∀ i ∈ s, ∀ e ∈ S, f i e ≠ ⊥) : LowerSemicontinuousOn (fun e => ∑ i ∈ s, f i e) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact lowerSemicontinuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (h a (Finset.mem_insert_self a s)).add'
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
        fun i hi => hb i (Finset.mem_insert_of_mem hi)) fun e he => ?_
    exact EReal.continuousAt_add
      (.inr (ereal_sum_ne_bot fun i hi => hb i (Finset.mem_insert_of_mem hi) e he))
      (.inl (hb a (Finset.mem_insert_self a s) e he))

/-- The probability vectors on a finite set `ι`. -/
def probVectors (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {e | (∀ x, 0 ≤ e x) ∧ ∑ x, e x = 1}

theorem probVectors_mem_Icc {ι : Type*} [Fintype ι] {e : ι → ℝ} (he : e ∈ probVectors ι) (x : ι) :
    e x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨he.1 x, ?_⟩
  rw [← he.2]
  exact Finset.single_le_sum (fun y _ => he.1 y) (Finset.mem_univ x)

theorem isCompact_probVectors (ι : Type*) [Fintype ι] : IsCompact (probVectors ι) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun e he x _ => probVectors_mem_Icc he x
  have h2 : IsClosed {e : ι → ℝ | ∀ x, 0 ≤ e x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  exact h2.inter (isClosed_eq (by fun_prop) continuous_const)

/-- On every menu there is a solution if the cost is lower semicontinuous. -/
theorem exists_isBest {φ : ℝ → EReal} (hφ : IsCost φ)
    (hc : LowerSemicontinuousOn φ (Set.Icc 0 1)) (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    ∃ p, IsBest v φ A p := by
  classical
  have hmem : ∀ e ∈ probVectors A, ∀ x : A, e x ∈ Set.Icc (0 : ℝ) 1 := fun e he x =>
    probVectors_mem_Icc he x
  have h1 : LowerSemicontinuousOn (fun e : A → ℝ => (∑ x : A, φ (e x)) +
      ((-∑ x : A, v x * e x : ℝ) : EReal)) (probVectors A) := by
    refine LowerSemicontinuousOn.add' (lowerSemicontinuousOn_ereal_sum _ (fun x _ => ?_)
      fun x _ e he => hφ.ne_bot _ (hmem e he x)) ?_ fun e _ => ?_
    · intro e he y hy
      have h2 : Tendsto (fun e : A → ℝ => e x) (𝓝[probVectors A] e) (𝓝[Set.Icc 0 1] (e x)) :=
        ((continuous_apply x).continuousWithinAt).tendsto_nhdsWithin fun e' he' => hmem e' he' x
      exact h2.eventually (hc (e x) (hmem e he x) y hy)
    · exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousOn.lowerSemicontinuousOn
    · exact EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hne : (probVectors A).Nonempty := by
    obtain ⟨x, hx⟩ := hA
    refine ⟨fun y => if y = ⟨x, hx⟩ then 1 else 0, fun y => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  obtain ⟨e, he, hmin⟩ := h1.exists_isMinOn hne (isCompact_probVectors A)
  let p : X → ℝ := fun x => if h : x ∈ A then e ⟨x, h⟩ else 0
  have hpe : ∀ x : A, p x = e x := fun x => dite_eq_left x.2
  have hp0 : ∀ x ∉ A, p x = 0 := fun x hx => dite_eq_right hx
  have hp : IsProbOn A p := by
    refine ⟨fun x => ?_, hp0, ?_⟩
    · by_cases hx : x ∈ A
      · rw [hpe ⟨x, hx⟩]; exact he.1 _
      · exact (hp0 x hx).ge
    · rw [← Finset.sum_coe_sort A p, ← he.2]
      exact Finset.sum_congr rfl fun x _ => hpe x
  refine ⟨p, hp, fun q hq => ?_⟩
  have hq' : (fun x : A => q x) ∈ probVectors A :=
    ⟨fun x => hq.nonneg x, (Finset.sum_coe_sort A q).trans hq.sum_eq_one⟩
  have h2 := isMinOn_iff.1 hmin _ hq'
  refine ereal_sub_le_sub (cost_sum_ne_bot hφ hp) (cost_sum_ne_bot hφ hq) ?_
  have s1 : ∀ r : X → ℝ, ∑ x : A, φ (r x) = ∑ x ∈ A, φ (r x) := fun r =>
    Finset.sum_coe_sort A fun x => φ (r x)
  have s2 : ∀ r : X → ℝ, ∑ x : A, v x * r x = ∑ x ∈ A, v x * r x := fun r =>
    Finset.sum_coe_sort A fun x => v x * r x
  rw [← s1, ← s1, ← s2, ← s2]
  simp only [hpe]
  exact h2

/-- **Additive perturbed utility models exist**: for a cost that is lower semicontinuous on `[0, 1]`
every utility `v` defines exactly one stochastic choice function; `X` is arbitrary. -/
theorem claim_3_8_exists {φ : ℝ → EReal} (hφ : IsCost φ)
    (hc : LowerSemicontinuousOn φ (Set.Icc 0 1)) (v : X → ℝ) : ∃! ρ : SCF X, APURep v φ ρ := by
  classical
  have h : ∀ A : Finset X, ∃ p, A.Nonempty → IsBest v φ A p := fun A => by
    by_cases hA : A.Nonempty
    · exact (exists_isBest hφ hc v hA).imp fun p hp _ => hp
    · exact ⟨0, fun h => absurd h hA⟩
  choose p hp using h
  let ρ : SCF X := SCF.mk' p (fun A x hx => (hp A ⟨x, hx⟩).prob.nonneg x)
    fun A hA => (hp A hA).prob.sum_eq_one
  have h1 : ∀ A : Finset X, A.Nonempty → ρ.P A = p A := fun A hA => by
    funext x
    by_cases hx : x ∈ A
    · exact SCF.mk'_apply hx
    · rw [ρ.eq_zero A x hx, (hp A hA).prob.eq_zero x hx]
  have h2 : APURep v φ ρ := apuRep_iff.2 ⟨hφ, fun A hA => by rw [h1 A hA]; exact hp A hA⟩
  exact ⟨ρ, h2, fun τ hτ => claim_3_8_solution_unique hτ h2⟩

/-! ### Real-valued costs -/

/-- A real-valued function that is strictly convex on `[0, 1]` and `C¹` on `(0, 1)` is a cost. -/
theorem isCost_of_real {f : ℝ → ℝ} (h1 : StrictConvexOn ℝ (Set.Icc 0 1) f)
    (h2 : ContDiffOn ℝ 1 f (Set.Ioo 0 1)) : IsCost fun q => (f q : EReal) where
  ne_bot q _ := EReal.coe_ne_bot _
  ne_top q _ := EReal.coe_ne_top _
  strictConvex q hq r hr hne a b ha hb hab := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact h1.2 hq hr hne ha hb hab
  contDiff := by simpa only [EReal.toReal_coe] using h2

theorem marginal_of_real (f : ℝ → ℝ) : marginal (fun q => (f q : EReal)) = deriv f := by
  simp only [marginal, EReal.toReal_coe]

/-- Real-valued continuous costs are lower semicontinuous. -/
theorem lowerSemicontinuousOn_of_real {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1)) :
    LowerSemicontinuousOn (fun q => (f q : EReal)) (Set.Icc 0 1) :=
  (continuous_coe_real_ereal.comp_continuousOn h).lowerSemicontinuousOn

/-! ### The entropy cost -/

/-- The entropy cost `φ(t) = t log t`. -/
noncomputable def entropyCost : ℝ → EReal := fun q => ((q * Real.log q : ℝ) : EReal)

/-- The entropy cost is a cost function in the sense of Definition 3.37 and it is steep. -/
theorem claim_3_8_entropy_steep : IsCost entropyCost ∧ IsSteep entropyCost := by
  constructor
  · refine isCost_of_real (Real.strictConvexOn_mul_log.subset Set.Icc_subset_Ici_self
      (convex_Icc 0 1)) fun q hq => ?_
    exact (contDiffAt_id.mul (Real.contDiffAt_log.2 hq.1.ne')).contDiffWithinAt
  · rw [IsSteep, show marginal entropyCost = deriv fun q => q * Real.log q from
      marginal_of_real _]
    have h1 : Tendsto (fun q => Real.log q + 1) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_right _ _ Real.tendsto_log_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (Real.deriv_mul_log (ne_of_gt hq)).symm

/-- **Logit is additive perturbed utility with the entropy cost** (Strzalecki, p. 42): the cost
`-H` of Proposition 3.36 is `∑_{x ∈ A} p(x) log p(x)`. -/
theorem claim_3_8_logit (v : X → ℝ) (ρ : SCF X) :
    HasLogit 1 v ρ ↔ APURep v entropyCost ρ := by
  have hsum : ∀ {A : Finset X} {p : X → ℝ}, IsProbOn A p →
      ∑ x ∈ A, entropyCost (p x) = ((-entropy p : ℝ) : EReal) := by
    intro A p hp
    rw [hp.entropy_eq, ← Finset.sum_neg_distrib, ereal_coe_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [entropyCost, Real.negMulLog, neg_mul, neg_neg]
  rw [proposition_3_36, puRep_iff_menu]
  constructor
  · rintro ⟨-, -, h⟩
    refine apuRep_iff.2 ⟨claim_3_8_entropy_steep.1, fun A hA => ⟨isProbOn_scf ρ hA, fun q hq => ?_⟩⟩
    rw [hsum hq, hsum (isProbOn_scf ρ hA)]
    exact h A hA q hq
  · intro h
    refine ⟨fun p => EReal.coe_ne_bot _, fun _ p _ => EReal.coe_ne_bot _, fun A hA q hq => ?_⟩
    have h1 := h.rep.isMax A hA q hq
    rwa [hsum hq, hsum (isProbOn_scf ρ hA)] at h1

/-- **Logit is in the intersection of APU and ARU** (Strzalecki, p. 42), and the entropy cost is
steep. -/
theorem claim_3_8_logit_intersection {v : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) :
    HasSteepAPU ρ ∧ HasARU ρ := by
  refine ⟨⟨v, entropyCost, (claim_3_8_logit v ρ).1 h, claim_3_8_entropy_steep.2⟩, ?_⟩
  obtain ⟨Ω, m, P, ε, h, -⟩ := h
  exact ⟨Ω, m, P, v, _, h⟩

/-! ### The logarithmic cost -/

open Classical in
/-- The logarithmic cost `φ(t) = -log t`, with `φ(0) = ∞` (Strzalecki, p. 42; Harsanyi). -/
noncomputable def logCost : ℝ → EReal := fun q => if q ≤ 0 then ⊤ else ((-Real.log q : ℝ) : EReal)

theorem logCost_zero : logCost 0 = ⊤ := ite_eq_left le_rfl

theorem logCost_of_pos {q : ℝ} (hq : 0 < q) : logCost q = ((-Real.log q : ℝ) : EReal) :=
  ite_eq_right (not_le.2 hq)

theorem logCost_toReal {q : ℝ} (hq : 0 < q) :
    (fun q => (logCost q).toReal) =ᶠ[𝓝 q] fun q => -Real.log q := by
  filter_upwards [lt_mem_nhds hq] with r hr
  rw [logCost_of_pos hr, EReal.toReal_coe]

theorem isCost_logCost : IsCost logCost where
  ne_bot q _ := by
    by_cases h : q ≤ 0
    · rw [logCost, ite_eq_left h]
      exact bot_ne_top.symm
    · rw [logCost_of_pos (not_le.1 h)]
      exact EReal.coe_ne_bot _
  ne_top q hq := by
    rw [logCost_of_pos hq.1]
    exact EReal.coe_ne_top _
  strictConvex q hq r hr hne a b ha hb hab := by
    have hpos : 0 < a * q + b * r := by
      rcases hq.1.eq_or_lt with h | h
      · have : 0 < r := lt_of_le_of_ne hr.1 (h ▸ hne)
        rw [← h]
        nlinarith [mul_pos hb this]
      · nlinarith [mul_pos ha h, mul_nonneg hb.le hr.1]
    rw [logCost_of_pos hpos]
    rcases hq.1.eq_or_lt with h | h
    · have h1 : 0 < r := lt_of_le_of_ne hr.1 (h ▸ hne)
      rw [← h, logCost_zero, logCost_of_pos h1, EReal.mul_top_of_pos (EReal.coe_pos.2 ha),
        ← EReal.coe_mul, EReal.top_add_coe]
      exact EReal.coe_lt_top _
    rcases hr.1.eq_or_lt with h' | h'
    · rw [← h', logCost_zero, logCost_of_pos h, EReal.mul_top_of_pos (EReal.coe_pos.2 hb),
        ← EReal.coe_mul, EReal.coe_add_top]
      exact EReal.coe_lt_top _
    rw [logCost_of_pos h, logCost_of_pos h', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    have h1 := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 h) (Set.mem_Ioi.2 h') hne ha hb hab
    simp only [smul_eq_mul] at h1
    linarith
  contDiff := fun q hq => (((Real.contDiffAt_log.2 hq.1.ne').neg).congr_of_eventuallyEq
    (logCost_toReal hq.1)).contDiffWithinAt

theorem lowerSemicontinuousOn_logCost : LowerSemicontinuousOn logCost (Set.Icc 0 1) := by
  intro q hq y hy
  rcases hq.1.eq_or_lt with h | h
  · rw [← h, logCost_zero] at hy
    obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    refine mem_nhdsWithin_of_mem_nhds ?_
    rw [← h]
    filter_upwards [gt_mem_nhds (Real.exp_pos (-r))] with s hs
    by_cases h0 : s ≤ 0
    · rw [logCost, ite_eq_left h0]
      exact hy
    · rw [logCost_of_pos (not_le.1 h0)]
      refine hr.trans (EReal.coe_lt_coe_iff.2 ?_)
      have := (Real.log_lt_iff_lt_exp (not_le.1 h0)).2 hs
      linarith
  · have h1 : ContinuousAt logCost q := by
      have h2 : ContinuousAt (fun q => ((-Real.log q : ℝ) : EReal)) q :=
        continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log h.ne').neg
      refine h2.congr ?_
      filter_upwards [lt_mem_nhds h] with r hr
      exact (logCost_of_pos hr).symm
    exact h1.continuousWithinAt.lowerSemicontinuousWithinAt y hy

/-- **Logarithmic costs are steep** (Strzalecki, p. 42; Harsanyi). -/
theorem claim_3_8_log_steep : IsCost logCost ∧ IsSteep logCost := by
  refine ⟨isCost_logCost, ?_⟩
  have h1 : Tendsto (fun q : ℝ => -q⁻¹) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [marginal, (logCost_toReal hq).deriv_eq, deriv.fun_neg, Real.deriv_log]

/-- The logarithmic cost gives a stochastic choice function for every utility `v`, and it satisfies
Positivity. -/
theorem claim_3_8_log_instance (v : X → ℝ) : ∃ ρ : SCF X, APURep v logCost ρ ∧ Positivity ρ := by
  obtain ⟨ρ, hρ, -⟩ := claim_3_8_exists isCost_logCost lowerSemicontinuousOn_logCost v
  exact ⟨ρ, hρ, claim_3_8_steep_positivity ⟨v, _, hρ, claim_3_8_log_steep.2⟩⟩

/-! ### The quadratic cost -/

/-- The quadratic cost `φ(t) = t²` (Strzalecki, p. 42). -/
noncomputable def quadCost : ℝ → EReal := fun q => ((q ^ 2 : ℝ) : EReal)

theorem isCost_quadCost : IsCost quadCost :=
  isCost_of_real ((even_two.strictConvexOn_pow two_ne_zero).subset (Set.subset_univ _)
    (convex_Icc 0 1)) (contDiff_id.pow 2).contDiffOn

theorem marginal_quadCost (q : ℝ) : marginal quadCost q = 2 * q := by
  rw [show marginal quadCost = deriv fun q => q ^ 2 from marginal_of_real _]
  simp

/-- **The quadratic cost is not steep** (Strzalecki, p. 42). -/
theorem claim_3_8_quadratic_not_steep : IsCost quadCost ∧ ¬ IsSteep quadCost := by
  refine ⟨isCost_quadCost, fun h => ?_⟩
  obtain ⟨q, h1, h2⟩ := ((h.eventually (eventually_lt_atBot 0)).and self_mem_nhdsWithin).exists
  rw [marginal_quadCost] at h1
  have : (0 : ℝ) < q := h2
  linarith

/-- With the quadratic cost, an alternative whose utility is smaller by at least `2` is never
chosen. -/
theorem claim_3_8_quadratic_zero {v : X → ℝ} {ρ : SCF X} (h : APURep v quadCost ρ) {A : Finset X}
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hv : v y + 2 ≤ v x) : ρ.P A y = 0 := by
  by_contra hne
  have h0 : 0 < ρ.P A y := lt_of_le_of_ne (ρ.nonneg A y) (Ne.symm hne)
  have hxy : x ≠ y := fun he => by rw [he] at hv; linarith
  have h1 := (h.isBest hx).exchange h.cost hx hy hxy (δ := ρ.P A y / 4) (by linarith) (by linarith)
  have h2 := prob_pair_le (h.isBest hx).prob hx hy hxy
  rw [marginal_quadCost, marginal_quadCost] at h1
  linarith

/-- The quadratic cost defines a stochastic choice function for every utility `v`. -/
theorem claim_3_8_quadratic_exists (v : X → ℝ) : ∃! ρ : SCF X, APURep v quadCost ρ :=
  claim_3_8_exists isCost_quadCost
    (lowerSemicontinuousOn_of_real (by fun_prop)) v

/-- **With the quadratic cost choices can violate Positivity** (Strzalecki, p. 42). -/
theorem claim_3_8_quadratic_positivity : ∃ (v : Fin 2 → ℝ) (ρ : SCF (Fin 2)),
    APURep v quadCost ρ ∧ ¬ Positivity ρ ∧ ¬ HasSteepAPU ρ := by
  obtain ⟨ρ, hρ, -⟩ := claim_3_8_quadratic_exists (![2, 0] : Fin 2 → ℝ)
  have h1 : ρ.P {0, 1} 1 = 0 :=
    claim_3_8_quadratic_zero hρ (x := 0) (by simp) (by simp) (by simp)
  have h2 : ¬ Positivity ρ := fun h => (h {0, 1} 1 (by simp)).ne' h1
  exact ⟨_, ρ, hρ, h2, fun h => h2 (claim_3_8_steep_positivity h)⟩

/-- **Sparsemax** (Strzalecki, p. 42; Martins and Astudillo): the quadratic cost means that
`ρ(·, A)` is the point of `Δ(A)` that is closest to the vector `v/2` in the Euclidean norm. -/
theorem claim_3_8_sparsemax (v : X → ℝ) (ρ : SCF X) :
    APURep v quadCost ρ ↔ ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p →
      ∑ x ∈ A, (ρ.P A x - v x / 2) ^ 2 ≤ ∑ x ∈ A, (p x - v x / 2) ^ 2 := by
  have key : ∀ (A : Finset X) (p : X → ℝ), ((∑ x ∈ A, v x * p x : ℝ) : EReal) -
      ∑ x ∈ A, quadCost (p x) =
        ((∑ x ∈ A, (v x / 2) ^ 2 - ∑ x ∈ A, (p x - v x / 2) ^ 2 : ℝ) : EReal) := by
    intro A p
    simp only [quadCost]
    rw [← ereal_coe_sum, ← EReal.coe_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  rw [apuRep_iff]
  constructor
  · intro h A hA p hp
    have h1 := (h.2 A hA).isMax p hp
    rw [key, key, EReal.coe_le_coe_iff] at h1
    linarith
  · refine fun h => ⟨isCost_quadCost, fun A hA => ⟨isProbOn_scf ρ hA, fun p hp => ?_⟩⟩
    rw [key, key, EReal.coe_le_coe_iff]
    have := h A hA p hp
    linarith

end Strzalecki.PerturbedUtility
