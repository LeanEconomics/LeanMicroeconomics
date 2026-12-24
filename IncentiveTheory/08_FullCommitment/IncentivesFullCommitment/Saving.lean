/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.Memory

/-!
# Hidden saving

Laffont and Martimort, Section 8.4.5 (pp. 310-313). The agent can save or borrow at the interest
rate `1 + R = 1/δ` without being observed, after he sees the first output and before he chooses
effort in period 2.

* `equation_8_51`: at the optimal contract of Proposition 8.3 a small positive saving is profitable.
* `equation_8_52`, `equation_8_53_8_54`: the agent's saving decision, and the replacement of any
  contract by a saving-proof one, for all joint deviations in effort and saving.
* `savingProof_iff`: the constraint (8.56) and the first-period constraint are equivalent to all
  joint deviations being unprofitable.
* `claim_8_double_deviation`, `claim_8_slack`: the agent who shirks saves, `s₀ > 0`, and the
  second-period incentive constraint is slack.
* `claim_8_slack_printed_false`: the printed bound `ψ / (δ Δπ)` on the spread is too large.
* `claim_8_saving_not_sequential`, `claim_8_saving_cost`: the optimal contract with saving is not
  sequentially optimal, and saving-proofness costs the principal strictly.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (U : Utility) (δ : ℝ)

/-- Saving `s` out of `t1` keeps all consumption levels admissible. -/
def CanSave (t1 : ℝ) (t2 : Pair) (s : ℝ) : Prop :=
  t1 - s ∈ U.transfers ∧ t2.hi + s / δ ∈ U.transfers ∧ t2.lo + s / δ ∈ U.transfers

/-- The agent's utility from the first output on, when he saves `s` (borrows if `s < 0`) and chooses
effort `e` in period 2: `u(t₁ - s) + δ E[u(t₂ + s/δ)] - δ ψ(e)` (pp. 310-312). -/
noncomputable def saveValue (t1 : ℝ) (t2 : Pair) (s : ℝ) (e : Bool) : ℝ :=
  U.u (t1 - s) + δ * ((t2.map fun t => U.u (t + s / δ)).mean (B.prob e) - B.disutility e)

/-- A strategy of effort and saving: effort in period 1, then saving and effort after each output.
-/
structure SavingPlan where
  /-- Effort in period 1. -/
  one : Bool
  /-- Saving after a high first output. -/
  sHi : ℝ
  /-- Effort in period 2 after a high first output. -/
  hi : Bool
  /-- Saving after a low first output. -/
  sLo : ℝ
  /-- Effort in period 2 after a low first output. -/
  lo : Bool

/-- The savings of a strategy are possible under the contract `c`. -/
def SavingPlan.Possible (c : Long) (P : SavingPlan) : Prop :=
  CanSave U δ c.one.hi c.hi P.sHi ∧ CanSave U δ c.one.lo c.lo P.sLo

/-- The agent's expected utility from a contract and a strategy of effort and saving. -/
noncomputable def savingValue (c : Long) (P : SavingPlan) : ℝ :=
  B.prob P.one * saveValue B U δ c.one.hi c.hi P.sHi P.hi +
    (1 - B.prob P.one) * saveValue B U δ c.one.lo c.lo P.sLo P.lo - B.disutility P.one

/-- `P` is a best strategy under `c` among all strategies of effort and saving. -/
def BestReply (c : Long) (P : SavingPlan) : Prop :=
  P.Possible U δ c ∧ ∀ P', P'.Possible U δ c → savingValue B U δ c P' ≤ savingValue B U δ c P

/-- High effort in both periods and no saving. -/
def SavingPlan.high : SavingPlan := ⟨true, 0, true, 0, true⟩

/-- **Saving-proof contracts** that induce high effort (p. 311): high effort without saving is a
best strategy among all strategies of effort and saving, and the agent accepts. -/
def SavingProof (U0 : ℝ) (c : Long) : Prop :=
  c.InSet U.transfers ∧ BestReply B U δ c .high ∧ U0 ≤ savingValue B U δ c .high

/-- The contract that pays what the agent consumes under `c` when he saves `sH` and `sL`. -/
noncomputable def absorb (c : Long) (sH sL : ℝ) : Long :=
  ⟨⟨c.one.hi - sH, c.one.lo - sL⟩, ⟨c.hi.hi + sH / δ, c.hi.lo + sH / δ⟩,
    ⟨c.lo.hi + sL / δ, c.lo.lo + sL / δ⟩⟩

variable {B U δ} {du : ℝ → ℝ} {U0 : ℝ}

theorem saveValue_zero (t1 : ℝ) (t2 : Pair) (e : Bool) : saveValue B U δ t1 t2 0 e =
    U.u t1 + δ * ((t2.map U.u).mean (B.prob e) - B.disutility e) := by
  simp [saveValue, Pair.map]

theorem canSave_zero {t1 : ℝ} {t2 : Pair} : CanSave U δ t1 t2 0 ↔
    t1 ∈ U.transfers ∧ t2.InSet U.transfers := by simp [CanSave, Pair.InSet]

theorem savingValue_noSaving (c : Long) (e : Plan) :
    savingValue B U δ c ⟨e.one, 0, e.hi, 0, e.lo⟩ = agentValue B δ (c.map U.u) e := by
  simp only [savingValue, saveValue_zero, agentValue, pdv, effortCost, Long.map, Pair.mean,
    Pair.map]
  ring

/-- Marginal utility decreases strictly on the interior of the transfers. -/
theorem du_anti (hU : U.RiskAverse) (hdu : U.HasMarginal du) {a b : ℝ}
    (ha : a ∈ interior U.transfers) (hb : b ∈ interior U.transfers) (hab : a < b) :
    du b < du a := by
  have := Utility.deriv_lt_of_strictConvex hU.u_strictConcave.neg (interior_subset ha)
    (interior_subset hb) hab (hdu a ha).1.neg (hdu b hb).1.neg
  linarith

theorem saveValue_hasDerivAt (hdu : U.HasMarginal du) (hδ : 0 < δ) {t1 s : ℝ} {t2 : Pair}
    (e : Bool) (h1 : t1 - s ∈ interior U.transfers) (h2 : t2.hi + s / δ ∈ interior U.transfers)
    (h3 : t2.lo + s / δ ∈ interior U.transfers) :
    HasDerivAt (fun s => saveValue B U δ t1 t2 s e)
      (-du (t1 - s) + (t2.map fun t => du (t + s / δ)).mean (B.prob e)) s := by
  have a1 : HasDerivAt (fun s => t1 - s) (-1) s := (hasDerivAt_id' s).const_sub t1
  have a2 : ∀ x : ℝ, HasDerivAt (fun s => x + s / δ) (1 / δ) s := fun x =>
    ((hasDerivAt_id' s).div_const δ).const_add x
  have b1 := (hdu _ h1).1.comp s a1
  have b2 := (hdu _ h2).1.comp s (a2 t2.hi)
  have b3 := (hdu _ h3).1.comp s (a2 t2.lo)
  refine (b1.add ((((b2.const_mul (B.prob e)).add (b3.const_mul (1 - B.prob e))).sub_const
    (B.disutility e)).const_mul δ)).congr_deriv ?_
  simp only [Pair.mean, Pair.map]
  field_simp

/-- A value that increases at zero saving can be raised by a small positive saving. -/
theorem exists_saving {t1 : ℝ} {t2 : Pair} {e : Bool} {D : ℝ}
    (h1 : t1 ∈ interior U.transfers) (h2 : t2.InSet (interior U.transfers))
    (hd : HasDerivAt (fun s => saveValue B U δ t1 t2 s e) D 0) (hD : 0 < D) :
    ∃ s, 0 < s ∧ CanSave U δ t1 t2 s ∧ saveValue B U δ t1 t2 0 e < saveValue B U δ t1 t2 s e := by
  have key : ∀ᶠ s in nhds (0 : ℝ), CanSave U δ t1 t2 s := by
    have c1 : ContinuousAt (fun s : ℝ => t1 - s) 0 := by fun_prop
    have c2 : ∀ x : ℝ, ContinuousAt (fun s : ℝ => x + s / δ) 0 := fun x => by fun_prop
    filter_upwards [c1.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h1),
      (c2 t2.hi).eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h2.1),
      (c2 t2.lo).eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h2.2)] with s a b c
    exact ⟨a, b, c⟩
  by_contra hcon
  have := deriv_nonneg_of_right hd.neg (by
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s a b
    by_contra h
    exact hcon ⟨s, b, a, by simpa using h⟩)
  linarith

theorem inv_jensen {p a b : ℝ} (h0 : 0 < p) (h1 : p < 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 / (p * a + (1 - p) * b) < p * (1 / a) + (1 - p) * (1 / b) := by
  have hq := sub_pos.2 h1
  have hm : 0 < p * a + (1 - p) * b := add_pos (mul_pos h0 ha) (mul_pos hq hb)
  have h2 : 0 < p * (1 - p) * (a - b) ^ 2 :=
    mul_pos (mul_pos h0 hq) (pow_two_pos_of_ne_zero (sub_ne_zero.2 hab))
  have e : p * (1 / a) + (1 - p) * (1 / b) - 1 / (p * a + (1 - p) * b) =
      p * (1 - p) * (a - b) ^ 2 / (a * b * (p * a + (1 - p) * b)) := by
    field_simp; ring
  have := div_pos h2 (mul_pos (mul_pos ha hb) hm)
  linarith

/-- **(8.51)** (Laffont-Martimort, p. 310). Under the optimal contract of Proposition 8.3 the
marginal utility of income is higher in period 2 than in period 1 after each first output, by the
martingale property and Jensen's inequality. So a small positive saving raises the agent's
intertemporal utility. -/
theorem equation_8_51 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {S : Pair}
    {c : Long} (hc : IsOptimal B U δ U0 S c) (hi : (c.map U.u).InSet (interior U.levels)) :
    (0 < -du c.one.hi + (c.hi.map du).mean B.p1 ∧ 0 < -du c.one.lo + (c.lo.map du).mean B.p1) ∧
      (∃ s, 0 < s ∧ CanSave U δ c.one.hi c.hi s ∧
        saveValue B U δ c.one.hi c.hi 0 true < saveValue B U δ c.one.hi c.hi s true) ∧
      ∃ s, 0 < s ∧ CanSave U δ c.one.lo c.lo s ∧
        saveValue B U δ c.one.lo c.lo 0 true < saveValue B U δ c.one.lo c.lo s true := by
  obtain ⟨-, ⟨m1, m2⟩, ⟨b1, b2, -⟩⟩ := proposition_8_3 hU hdu hδ hc hi
  have hT := hc.1.1
  have hu : ∀ {t}, t ∈ U.transfers → marginalCost U du (U.u t) = 1 / du t := fun ht => by
    unfold marginalCost; rw [U.h_u _ ht]
  have hint : ∀ {t}, t ∈ U.transfers → U.u t ∈ interior U.levels → t ∈ interior U.transfers :=
    fun ht h => by have := U.h_mem_interior h; rwa [U.h_u _ ht] at this
  have key : ∀ (t1 : ℝ) (t2 : Pair), t1 ∈ U.transfers → t2.InSet U.transfers →
      U.u t1 ∈ interior U.levels → (t2.map U.u).InSet (interior U.levels) →
      (t2.map U.u).hi - (t2.map U.u).lo = B.psi / B.dp →
      marginalCost U du (U.u t1) = ((t2.map U.u).map (marginalCost U du)).mean B.p1 →
      0 < -du t1 + (t2.map du).mean B.p1 ∧ ∃ s, 0 < s ∧ CanSave U δ t1 t2 s ∧
        saveValue B U δ t1 t2 0 true < saveValue B U δ t1 t2 s true := by
    intro t1 t2 h1 h2 i1 i2 hsp hm
    have j1 := hint h1 i1
    have j2 : t2.InSet (interior U.transfers) := ⟨hint h2.1 i2.1, hint h2.2 i2.2⟩
    have p2 := (hdu _ j2.1).2
    have p3 := (hdu _ j2.2).2
    have hlt : t2.lo < t2.hi := by
      by_contra hcon
      have := U.u_strictMono.monotoneOn h2.1 h2.2 (not_lt.1 hcon)
      have hs := B.spread_pos
      rw [← hsp] at hs
      simp only [Pair.map] at hs; linarith
    have hne : 1 / du t2.hi ≠ 1 / du t2.lo :=
      (one_div_lt_one_div_of_lt p2 (du_anti hU hdu j2.2 j2.1 hlt)).ne'
    have hj := inv_jensen B.p1_pos B.p1_lt_one (one_div_pos.2 p2) (one_div_pos.2 p3) hne
    rw [hu h1] at hm
    have hm' : 1 / du t1 = B.p1 * (1 / du t2.hi) + (1 - B.p1) * (1 / du t2.lo) := by
      rw [hm, ← hu h2.1, ← hu h2.2]; rfl
    rw [← hm', one_div_one_div, one_div_one_div, one_div_one_div] at hj
    have hD : 0 < -du t1 + (t2.map du).mean B.p1 := by
      simp only [Pair.mean, Pair.map]; linarith
    refine ⟨hD, exists_saving j1 j2 (e := true) (saveValue_hasDerivAt hdu hδ true ?_ ?_ ?_) ?_⟩
    · simpa using j1
    · simpa using j2.1
    · simpa using j2.2
    · simpa [Binary.prob] using hD
  obtain ⟨r1, r2⟩ := key _ _ hT.1.1 hT.2.1 hi.1.1 hi.2.1 b1 m1
  obtain ⟨r3, r4⟩ := key _ _ hT.1.2 hT.2.2 hi.1.2 hi.2.2 b2 m2
  exact ⟨⟨r1, r3⟩, r2, r4⟩

/-! ### The saving decision -/

theorem canSave_convex {t1 : ℝ} {t2 : Pair} {x y a b : ℝ} (hx : CanSave U δ t1 t2 x)
    (hy : CanSave U δ t1 t2 y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    CanSave U δ t1 t2 (a * x + b * y) := by
  have hb' : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := U.transfers_convex hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at this
    rwa [show t1 - (a * x + b * y) = a * (t1 - x) + b * (t1 - y) by rw [hb']; ring]
  · have := U.transfers_convex hx.2.1 hy.2.1 ha hb hab
    simp only [smul_eq_mul] at this
    rwa [show t2.hi + (a * x + b * y) / δ = a * (t2.hi + x / δ) + b * (t2.hi + y / δ) by
      rw [hb']; ring]
  · have := U.transfers_convex hx.2.2 hy.2.2 ha hb hab
    simp only [smul_eq_mul] at this
    rwa [show t2.lo + (a * x + b * y) / δ = a * (t2.lo + x / δ) + b * (t2.lo + y / δ) by
      rw [hb']; ring]

/-- The agent's objective is concave in his saving, strictly so under strict risk aversion (p.
311). -/
theorem saveValue_concave (hδ : 0 < δ) {t1 : ℝ} {t2 : Pair} (e : Bool) {x y a b : ℝ}
    (hx : CanSave U δ t1 t2 x) (hy : CanSave U δ t1 t2 y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * saveValue B U δ t1 t2 x e + b * saveValue B U δ t1 t2 y e ≤
        saveValue B U δ t1 t2 (a * x + b * y) e ∧
      (U.RiskAverse → x ≠ y → a * saveValue B U δ t1 t2 x e + b * saveValue B U δ t1 t2 y e <
        saveValue B U δ t1 t2 (a * x + b * y) e) := by
  have hb' : b = 1 - a := by linarith
  have hpr := B.prob_mem e
  have e1 : t1 - (a * x + b * y) = a * (t1 - x) + b * (t1 - y) := by rw [hb']; ring
  have e2 : ∀ z, z + (a * x + b * y) / δ = a * (z + x / δ) + b * (z + y / δ) := fun z => by
    rw [hb']; ring
  have c1 := U.u_concave.2 hx.1 hy.1 ha.le hb.le hab
  have c2 := U.u_concave.2 hx.2.1 hy.2.1 ha.le hb.le hab
  have c3 := U.u_concave.2 hx.2.2 hy.2.2 ha.le hb.le hab
  simp only [smul_eq_mul, ← e1, ← e2] at c1 c2 c3
  have k2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hδ.le hpr.1)
  have k3 := mul_le_mul_of_nonneg_left c3 (mul_nonneg hδ.le (sub_nonneg.2 hpr.2.le))
  have ed : δ * B.disutility e = a * (δ * B.disutility e) + b * (δ * B.disutility e) := by
    rw [hb']; ring
  constructor
  · simp only [saveValue, Pair.mean, Pair.map]
    linarith
  · intro hU hne
    have c1' := hU.u_strictConcave.2 hx.1 hy.1 (fun h => hne (by linarith)) ha hb hab
    simp only [smul_eq_mul, ← e1] at c1'
    simp only [saveValue, Pair.mean, Pair.map]
    linarith

/-- **(8.52)** (Laffont-Martimort, p. 311): a saving `s*` that is optimal given the effort `e` of
period 2 equalises the marginal utilities of income of the two periods; it is the only optimal
saving, so that saving is deterministic. The book writes the condition for high effort, `e = true`.
-/
theorem equation_8_52 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {t1 s : ℝ}
    {t2 : Pair} {e : Bool} (h1 : t1 - s ∈ interior U.transfers)
    (h2 : t2.hi + s / δ ∈ interior U.transfers) (h3 : t2.lo + s / δ ∈ interior U.transfers)
    (hmax : ∀ s', CanSave U δ t1 t2 s' →
      saveValue B U δ t1 t2 s' e ≤ saveValue B U δ t1 t2 s e) :
    du (t1 - s) = (t2.map fun t => du (t + s / δ)).mean (B.prob e) ∧
      ∀ s', CanSave U δ t1 t2 s' →
        saveValue B U δ t1 t2 s e ≤ saveValue B U δ t1 t2 s' e → s' = s := by
  have hs : CanSave U δ t1 t2 s := ⟨interior_subset h1, interior_subset h2, interior_subset h3⟩
  constructor
  · have hd := saveValue_hasDerivAt (B := B) hdu hδ e h1 h2 h3
    have hloc : IsLocalMax (fun s => saveValue B U δ t1 t2 s e) s := by
      have c1 : ContinuousAt (fun s : ℝ => t1 - s) s := by fun_prop
      have c2 : ∀ x : ℝ, ContinuousAt (fun s : ℝ => x + s / δ) s := fun x => by fun_prop
      filter_upwards [c1.eventually_mem (mem_interior_iff_mem_nhds.1 h1),
        (c2 t2.hi).eventually_mem (mem_interior_iff_mem_nhds.1 h2),
        (c2 t2.lo).eventually_mem (mem_interior_iff_mem_nhds.1 h3)] with s' a b c
      exact hmax s' ⟨a, b, c⟩
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  · intro s' hs' hle
    by_contra hne
    have := (saveValue_concave (B := B) hδ e hs' hs (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)).2 hU hne
    have := hmax _ (canSave_convex hs' hs (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num))
    linarith

/-! ### Saving-proof contracts -/

theorem absorb_canSave {c : Long} {sH sL x : ℝ} :
    (CanSave U δ (absorb δ c sH sL).one.hi (absorb δ c sH sL).hi x ↔
        CanSave U δ c.one.hi c.hi (sH + x)) ∧
      (CanSave U δ (absorb δ c sH sL).one.lo (absorb δ c sH sL).lo x ↔
        CanSave U δ c.one.lo c.lo (sL + x)) := by
  simp only [CanSave, absorb, sub_sub, add_assoc, add_div, and_self]

theorem absorb_value {c : Long} {sH sL x : ℝ} {e : Bool} :
    saveValue B U δ (absorb δ c sH sL).one.hi (absorb δ c sH sL).hi x e =
        saveValue B U δ c.one.hi c.hi (sH + x) e ∧
      saveValue B U δ (absorb δ c sH sL).one.lo (absorb δ c sH sL).lo x e =
        saveValue B U δ c.one.lo c.lo (sL + x) e := by
  simp only [saveValue, absorb, Pair.map, sub_sub, add_assoc, add_div, and_self]

/-- **Saving-proof contracts are without loss of generality, (8.53)-(8.54)** (Laffont-Martimort,
p. 311). Let `P` be the agent's best strategy of effort and saving under any contract `c`. The
contract that pays him directly what he consumes makes the same efforts with zero saving a best
strategy among **all** joint deviations, gives the same consumption and utility, and has the same
expected discounted cost after each first output for every effort of period 2. -/
theorem equation_8_53_8_54 (hδ : 0 < δ) {c : Long} {P : SavingPlan} (hP : BestReply B U δ c P) :
    let c' := absorb δ c P.sHi P.sLo
    c'.InSet U.transfers ∧ BestReply B U δ c' ⟨P.one, 0, P.hi, 0, P.lo⟩ ∧
      savingValue B U δ c' ⟨P.one, 0, P.hi, 0, P.lo⟩ = savingValue B U δ c P ∧
      (∀ p, c'.one.hi + δ * c'.hi.mean p = c.one.hi + δ * c.hi.mean p ∧
        c'.one.lo + δ * c'.lo.mean p = c.one.lo + δ * c.lo.mean p) ∧
      ∀ (S : Pair) (e : Plan), profit B δ S c' e = profit B δ S c e := by
  intro c'
  have hcost : ∀ p, c'.one.hi + δ * c'.hi.mean p = c.one.hi + δ * c.hi.mean p ∧
      c'.one.lo + δ * c'.lo.mean p = c.one.lo + δ * c.lo.mean p := fun p => by
    simp only [c', absorb, Pair.mean]
    constructor <;> field_simp <;> ring
  have hval : ∀ Q : SavingPlan, savingValue B U δ c' Q =
      savingValue B U δ c ⟨Q.one, P.sHi + Q.sHi, Q.hi, P.sLo + Q.sLo, Q.lo⟩ := fun Q => by
    simp only [savingValue, c', absorb_value.1, absorb_value.2]
  refine ⟨?_, ⟨?_, fun Q hQ => ?_⟩, ?_, hcost, fun S e => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hP.1
    exact ⟨⟨a1, b1⟩, ⟨a2, a3⟩, ⟨b2, b3⟩⟩
  · exact ⟨absorb_canSave.1.2 (by rw [add_zero]; exact hP.1.1),
      absorb_canSave.2.2 (by rw [add_zero]; exact hP.1.2)⟩
  · rw [hval, hval]
    simp only [add_zero]
    exact hP.2 _ ⟨absorb_canSave.1.1 hQ.1, absorb_canSave.2.1 hQ.2⟩
  · rw [hval]; simp only [add_zero]
  · have hpdv : ∀ x : Long, pdv B δ e x = B.prob e.one * (x.one.hi + δ * x.hi.mean (B.prob e.hi)) +
        (1 - B.prob e.one) * (x.one.lo + δ * x.lo.mean (B.prob e.lo)) := fun x => by
      simp only [pdv, Pair.mean]; ring
    unfold profit
    rw [hpdv, hpdv, (hcost _).1, (hcost _).2]

/-- **(8.56)** (Laffont-Martimort, p. 312) and the first-period constraint. A contract is
saving-proof iff after each first output high effort without saving is at least as good as
**every** saving with either effort, and the first-period incentive and participation constraints
hold for the resulting utilities. -/
theorem savingProof_iff {c : Long} (hc : c.InSet U.transfers) :
    SavingProof B U δ U0 c ↔
      ((∀ s e, CanSave U δ c.one.hi c.hi s →
          saveValue B U δ c.one.hi c.hi s e ≤ saveValue B U δ c.one.hi c.hi 0 true) ∧
        ∀ s e, CanSave U δ c.one.lo c.lo s →
          saveValue B U δ c.one.lo c.lo s e ≤ saveValue B U δ c.one.lo c.lo 0 true) ∧
      B.psi / B.dp ≤ saveValue B U δ c.one.hi c.hi 0 true - saveValue B U δ c.one.lo c.lo 0 true ∧
      U0 + B.psi ≤ B.p1 * saveValue B U δ c.one.hi c.hi 0 true +
        (1 - B.p1) * saveValue B U δ c.one.lo c.lo 0 true := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have hdp : B.dp = B.p1 - B.p0 := rfl
  have z1 : CanSave U δ c.one.hi c.hi 0 := canSave_zero.2 ⟨hc.1.1, hc.2.1⟩
  have z2 : CanSave U δ c.one.lo c.lo 0 := canSave_zero.2 ⟨hc.1.2, hc.2.2⟩
  set WH := saveValue B U δ c.one.hi c.hi 0 true with hWH
  set WL := saveValue B U δ c.one.lo c.lo 0 true with hWL
  have hh : savingValue B U δ c .high = B.p1 * WH + (1 - B.p1) * WL - B.psi := by
    simp [savingValue, SavingPlan.high, Binary.prob, Binary.disutility, hWH, hWL]
  unfold SavingProof BestReply
  rw [hh, div_le_iff₀ hd, hdp]
  constructor
  · rintro ⟨-, ⟨-, h1⟩, h2⟩
    refine ⟨⟨fun s e hs => ?_, fun s e hs => ?_⟩, ?_, by linarith⟩
    · have := h1 ⟨true, s, e, 0, true⟩ ⟨hs, z2⟩
      simp only [savingValue, Binary.prob, Binary.disutility, ↓reduceIte] at this
      exact le_of_mul_le_mul_left (by linarith) hp
    · have := h1 ⟨true, 0, true, s, e⟩ ⟨z1, hs⟩
      simp only [savingValue, Binary.prob, Binary.disutility, ↓reduceIte] at this
      exact le_of_mul_le_mul_left (by linarith) hq
    · have := h1 ⟨false, 0, true, 0, true⟩ ⟨z1, z2⟩
      simp only [savingValue, Binary.prob, Binary.disutility, Bool.false_eq_true,
        ↓reduceIte] at this
      linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨hc, ⟨⟨z1, z2⟩, fun P hP => ?_⟩, by linarith⟩
    have hpr := B.prob_mem P.one
    have k1 := mul_le_mul_of_nonneg_left (h1 _ P.hi hP.1) hpr.1
    have k2 := mul_le_mul_of_nonneg_left (h2 _ P.lo hP.2) (sub_nonneg.2 hpr.2.le)
    have : savingValue B U δ c P ≤
        B.prob P.one * WH + (1 - B.prob P.one) * WL - B.disutility P.one := by
      unfold savingValue; linarith
    refine this.trans ?_
    cases P.one <;> simp only [Binary.prob, Binary.disutility, ↓reduceIte, Bool.false_eq_true,
      le_refl]
    linarith

/-- A saving-proof contract satisfies the constraints of the problem without saving. -/
theorem SavingProof.incentiveFeasible {c : Long} (hc : SavingProof B U δ U0 c) :
    IncentiveFeasible B U δ U0 c := by
  have e : savingValue B U δ c .high = agentValue B δ (c.map U.u) .high :=
    savingValue_noSaving c .high
  refine ⟨hc.1, fun e' => ?_, by rw [← e]; exact hc.2.2⟩
  rw [← savingValue_noSaving, ← e]
  exact hc.2.1.2 _ ⟨canSave_zero.2 ⟨hc.1.1.1, hc.1.2.1⟩, canSave_zero.2 ⟨hc.1.1.2, hc.1.2.2⟩⟩

/-- **(8.53) and (8.55)** (Laffont-Martimort, p. 311): a saving-proof contract with interior
transfers equalises expected marginal utilities, `u'(t₁(q₁)) = E[u'(t₂(q₁, q̃₂))]`, that is
`1/h'(u₁) = E[1/h'(ũ₂)]`. -/
theorem equation_8_55 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {c : Long}
    (hc : SavingProof B U δ U0 c) (hi : c.InSet (interior U.transfers)) :
    (du c.one.hi = (c.hi.map du).mean B.p1 ∧ du c.one.lo = (c.lo.map du).mean B.p1) ∧
      1 / marginalCost U du (U.u c.one.hi) =
        (c.hi.map fun t => 1 / marginalCost U du (U.u t)).mean B.p1 ∧
      1 / marginalCost U du (U.u c.one.lo) =
        (c.lo.map fun t => 1 / marginalCost U du (U.u t)).mean B.p1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := (savingProof_iff hc.1).1 hc
  have a := (equation_8_52 hU hdu hδ (e := true) (s := 0) (by simpa using hi.1.1)
    (by simpa using hi.2.1.1) (by simpa using hi.2.1.2) fun s hs => h1 s true hs).1
  have b := (equation_8_52 hU hdu hδ (e := true) (s := 0) (by simpa using hi.1.2)
    (by simpa using hi.2.2.1) (by simpa using hi.2.2.2) fun s hs => h2 s true hs).1
  have a' : du c.one.hi = (c.hi.map du).mean B.p1 := by
    simpa [Pair.map, Binary.prob] using a
  have b' : du c.one.lo = (c.lo.map du).mean B.p1 := by
    simpa [Pair.map, Binary.prob] using b
  have hT := hc.1
  have hu : ∀ {t}, t ∈ U.transfers → 1 / marginalCost U du (U.u t) = du t := fun ht => by
    unfold marginalCost; rw [U.h_u _ ht, one_div_one_div]
  refine ⟨⟨a', b'⟩, ?_, ?_⟩
  · rw [hu hT.1.1, a']; simp only [Pair.mean, Pair.map]; rw [hu hT.2.1.1, hu hT.2.1.2]
  · rw [hu hT.1.2, b']; simp only [Pair.mean, Pair.map]; rw [hu hT.2.2.1, hu hT.2.2.2]

/-- **`s₀* > 0`** (Laffont-Martimort, p. 312). Let the second-period contract reward success and
satisfy the saving-proofness condition (8.53). If the agent plans to shirk in period 2, saving pays:
some positive saving beats zero, and every optimal saving `s₀*` is positive. -/
theorem claim_8_double_deviation (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    {t1 : ℝ} {t2 : Pair} (h1 : t1 ∈ interior U.transfers) (h2 : t2.InSet (interior U.transfers))
    (hlt : t2.lo < t2.hi) (hsp : du t1 = (t2.map du).mean B.p1) :
    (∃ s, 0 < s ∧ CanSave U δ t1 t2 s ∧
        saveValue B U δ t1 t2 0 false < saveValue B U δ t1 t2 s false) ∧
      ∀ s0, CanSave U δ t1 t2 s0 → (∀ s, CanSave U δ t1 t2 s →
        saveValue B U δ t1 t2 s false ≤ saveValue B U δ t1 t2 s0 false) → 0 < s0 := by
  have hdlt := du_anti hU hdu h2.2 h2.1 hlt
  have hD : 0 < -du (t1 - 0) + (t2.map fun t => du (t + 0 / δ)).mean (B.prob false) := by
    have := mul_pos (sub_pos.2 B.p0_lt_p1) (sub_pos.2 hdlt)
    simp only [sub_zero, zero_div, add_zero, hsp, Pair.mean, Pair.map, Binary.prob,
      Bool.false_eq_true, ↓reduceIte]
    linarith
  obtain ⟨s, k1, k2, k3⟩ := exists_saving (B := B) (e := false) h1 h2
    (saveValue_hasDerivAt hdu hδ false (by simpa using h1) (by simpa using h2.1)
      (by simpa using h2.2)) hD
  refine ⟨⟨s, k1, k2, k3⟩, fun s0 hs0 hmax => ?_⟩
  by_contra hcon
  have hle := not_lt.1 hcon
  have h5 := hmax s k2
  rcases hle.eq_or_lt with h | h
  · rw [h] at h5; linarith
  · have hpos : 0 < s - s0 := by linarith
    have e : s / (s - s0) * s0 + -s0 / (s - s0) * s = 0 := by field_simp; ring
    have := (saveValue_concave (B := B) hδ false hs0 k2 (a := s / (s - s0)) (b := -s0 / (s - s0))
      (div_pos k1 hpos) (div_pos (by linarith) hpos) (by field_simp; ring)).1
    rw [e] at this
    have hw : s / (s - s0) + -s0 / (s - s0) = 1 := by field_simp; ring
    have hm := mul_le_mul_of_nonneg_left h5 (div_pos k1 hpos).le
    have hb : -s0 / (s - s0) = 1 - s / (s - s0) := by linarith
    rw [hb] at this
    linarith

/-- **The slack second-period incentive constraint** (Laffont-Martimort, p. 312): in a saving-proof
contract the second-period spread is strictly larger than `ψ / Δπ` after both first outputs. The
book prints `ψ / (δ Δπ)`; see `claim_8_slack_printed_false`. -/
theorem claim_8_slack (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {c : Long}
    (hc : SavingProof B U δ U0 c) (hi : c.InSet (interior U.transfers)) :
    B.psi / B.dp < U.u c.hi.hi - U.u c.hi.lo ∧ B.psi / B.dp < U.u c.lo.hi - U.u c.lo.lo := by
  obtain ⟨⟨a, b⟩, -⟩ := equation_8_55 hU hdu hδ hc hi
  obtain ⟨⟨h1, h2⟩, -⟩ := (savingProof_iff hc.1).1 hc
  obtain ⟨-, ⟨f1, f2⟩, -⟩ := (levelFeasible_iff hδ).1 hc.incentiveFeasible.levels
  have hd := B.dp_pos
  have hdp : B.dp = B.p1 - B.p0 := rfl
  have key : ∀ (t1 : ℝ) (t2 : Pair), t1 ∈ interior U.transfers → t2.InSet (interior U.transfers) →
      du t1 = (t2.map du).mean B.p1 → B.psi / B.dp ≤ U.u t2.hi - U.u t2.lo →
      (∀ s e, CanSave U δ t1 t2 s → saveValue B U δ t1 t2 s e ≤ saveValue B U δ t1 t2 0 true) →
      B.psi / B.dp < U.u t2.hi - U.u t2.lo := by
    intro t1 t2 i1 i2 hs hf hall
    have hlt : t2.lo < t2.hi := by
      by_contra hcon
      have := U.u_strictMono.monotoneOn (interior_subset i2.1) (interior_subset i2.2)
        (not_lt.1 hcon)
      linarith [B.spread_pos]
    obtain ⟨⟨s, -, k2, k3⟩, -⟩ := claim_8_double_deviation (B := B) hU hdu hδ i1 i2 hlt hs
    have h := k3.trans_le (hall s false k2)
    rw [saveValue_zero, saveValue_zero] at h
    simp only [Pair.mean, Pair.map, Binary.prob, Binary.disutility, Bool.false_eq_true,
      ↓reduceIte] at h
    rw [div_lt_iff₀ hd, hdp]
    refine lt_of_mul_lt_mul_left ?_ hδ.le
    linarith
  exact ⟨key _ _ hi.1.1 hi.2.1 a f1 h1, key _ _ hi.1.2 hi.2.2 b f2 h2⟩

/-- **A contract with saving is not sequentially optimal** (Laffont-Martimort, pp. 312-313). Once
the first output is realised and zero saving has been made, another second-period contract keeps the
promise to the agent, still induces effort, and costs the principal strictly less. -/
theorem claim_8_saving_not_sequential (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    {c : Long} (hc : SavingProof B U δ U0 c) (hi : c.InSet (interior U.transfers)) :
    (∃ t, B.IncentiveFeasible U (promise B (c.hi.map U.u)) t ∧ t.mean B.p1 < c.hi.mean B.p1) ∧
      ∃ t, B.IncentiveFeasible U (promise B (c.lo.map U.u)) t ∧ t.mean B.p1 < c.lo.mean B.p1 := by
  obtain ⟨s1, s2⟩ := claim_8_slack hU hdu hδ hc hi
  have key : ∀ t2 : Pair, t2.InSet U.transfers → B.psi / B.dp < U.u t2.hi - U.u t2.lo →
      ∃ t, B.IncentiveFeasible U (promise B (t2.map U.u)) t ∧ t.mean B.p1 < t2.mean B.p1 := by
    intro t2 ht hs
    have hL : (t2.map U.u).InSet U.levels := ⟨U.u_mem _ ht.1, U.u_mem _ ht.2⟩
    obtain ⟨f, m⟩ := binding_available (B := B) hL hs.le
    have hb := Binary.binding_cheapest m f
    refine ⟨_, (Binary.binding_isCostMin m).1, ?_⟩
    by_contra hcon
    have := hb.2 hU (by rw [Binary.map_h_map_u ht]; exact not_lt.1 hcon)
    have e : (t2.map U.u).hi - (t2.map U.u).lo = B.psi / B.dp := by
      rw [this]; exact B.binding_spread _
    simp only [Pair.map] at e
    linarith
  exact ⟨key _ hc.1.2.1 s1, key _ hc.1.2.2 s2⟩

/-- **p. 312** (Laffont-Martimort): saving "raises the agency cost of implementing a high effort".
Every saving-proof contract that induces high effort gives the principal strictly less than the
optimal contract without saving. -/
theorem claim_8_saving_cost (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hdu : U.HasMarginal du)
    (hδ : 0 < δ) {S : Pair} {c c' : Long} (hc : IsOptimal B U δ U0 S c)
    (hi : (c.map U.u).InSet (interior U.levels)) (hc' : SavingProof B U δ U0 c') :
    profit B δ S c' .high < profit B δ S c .high := by
  refine lt_of_le_of_ne (hc.2 _ hc'.incentiveFeasible) fun h => ?_
  have hopt : IsOptimal B U δ U0 S c' :=
    ⟨hc'.incentiveFeasible, fun d hd => (hc.2 d hd).trans h.ge⟩
  have e : c' = c := (existsUnique_optimal hU hcl hδ ⟨c, hc.1⟩ S).unique hopt hc
  subst e
  obtain ⟨-, ⟨s, -, k1, k2⟩, -⟩ := equation_8_51 hU hdu hδ hc hi
  exact absurd (((savingProof_iff hc'.1).1 hc').1.1 s true k1) (not_le.2 k2)

/-- The continuation contract of the counterexample, for constant absolute risk aversion `1`: it
pays `-log y` in period 1 and `-log (5y/24)` or `-log (27y/8)` in period 2. -/
noncomputable def slackPair (y : ℝ) : Pair := ⟨-Real.log (5 * y / 24), -Real.log (27 * y / 8)⟩

/-- **The printed bound on the spread is false** (Laffont-Martimort, p. 312: "Simplifying, we get
finally `u(t₂(q₁, q̄)) - u(t₂(q₁, q̲)) > ψ / (δ Δπ)`"). With `u(t) = 1 - exp(-t)`, `δ = 1/2`, `π₀ =
0`, `π₁ = 3/4` and `ψ = 3/200` there is a saving-proof contract, accepted with zero reservation
utility, whose spread after a high first output is below `ψ / (δ Δπ)`. The correct bound is `ψ /
Δπ`. -/
theorem claim_8_slack_printed_false : ∃ B : Binary, ∃ c : Long,
    SavingProof B (caraUtility 1 one_pos) (1 / 2) 0 c ∧
      (caraUtility 1 one_pos).u c.hi.hi - (caraUtility 1 one_pos).u c.hi.lo <
        B.psi / (1 / 2 * B.dp) := by
  let B : Binary := ⟨0, 3 / 4, 3 / 200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  set U := caraUtility 1 one_pos with hUdef
  have hT : ∀ t, t ∈ U.transfers := fun t => Set.mem_univ t
  have hu : ∀ t, U.u t = 1 - Real.exp (-t) := fun t => by
    change (1 - Real.exp (-(1 * t))) / 1 = _
    rw [one_mul, div_one]
  -- values in terms of z = exp s
  have hval : ∀ y : ℝ, 0 < y → ∀ s e, saveValue B U (1 / 2) (-Real.log y) (slackPair y) s e =
      1 - y * Real.exp s + 1 / 2 * (1 - (B.prob e * (5 * y / 24) + (1 - B.prob e) * (27 * y / 8)) /
        Real.exp s ^ 2 - B.disutility e) := by
    intro y hy s e
    have hz := Real.exp_pos s
    have e1 : Real.exp (-(-Real.log y - s)) = y * Real.exp s := by
      rw [show -(-Real.log y - s) = Real.log y + s by ring, Real.exp_add, Real.exp_log hy]
    have e2 : ∀ x : ℝ, 0 < x → Real.exp (-(-Real.log x + s / (1 / 2))) = x / Real.exp s ^ 2 := by
      intro x hx
      rw [show -(-Real.log x + s / (1 / 2)) = Real.log x - (s + s) by ring, Real.exp_sub,
        Real.exp_log hx, Real.exp_add, sq]
    simp only [saveValue, hu, slackPair, Pair.mean, Pair.map, e1]
    rw [e2 _ (by positivity), e2 _ (by positivity)]
    ring
  have hzero : ∀ y : ℝ, 0 < y → saveValue B U (1 / 2) (-Real.log y) (slackPair y) 0 true =
      3 / 2 - 3 / 2 * y - 3 / 400 := by
    intro y hy
    rw [hval y hy]
    simp only [B, Binary.prob, Binary.disutility, ↓reduceIte, Real.exp_zero]
    ring
  have hall : ∀ y : ℝ, 1 / 100 ≤ y → ∀ s e, saveValue B U (1 / 2) (-Real.log y) (slackPair y) s e ≤
      saveValue B U (1 / 2) (-Real.log y) (slackPair y) 0 true := by
    intro y hy s e
    have hy0 : 0 < y := by linarith
    have hz := Real.exp_pos s
    rw [hzero y hy0, hval y hy0]
    set z := Real.exp s
    cases e <;> simp only [B, Binary.prob, Binary.disutility, ↓reduceIte, Bool.false_eq_true]
    · have k : 9 / 4 ≤ z + 27 / (16 * z ^ 2) := by
        have : z + 27 / (16 * z ^ 2) - 9 / 4 = (z - 3 / 2) ^ 2 * (z + 3 / 4) / z ^ 2 := by
          field_simp; ring
        have h0 : 0 ≤ (z - 3 / 2) ^ 2 * (z + 3 / 4) / z ^ 2 := by positivity
        linarith
      have k2 := mul_le_mul_of_nonneg_left k hy0.le
      have e3 : y * (z + 27 / (16 * z ^ 2)) = y * z + 1 / 2 * (27 * y / 8 / z ^ 2) := by
        field_simp; ring
      have e4 : (0 * (5 * y / 24) + (1 - 0) * (27 * y / 8)) / z ^ 2 = 27 * y / 8 / z ^ 2 := by ring
      rw [e4]; linarith
    · have k : 3 / 2 ≤ z + 1 / (2 * z ^ 2) := by
        have : z + 1 / (2 * z ^ 2) - 3 / 2 = (z - 1) ^ 2 * (2 * z + 1) / (2 * z ^ 2) := by
          field_simp; ring
        have h0 : 0 ≤ (z - 1) ^ 2 * (2 * z + 1) / (2 * z ^ 2) := by positivity
        linarith
      have k2 := mul_le_mul_of_nonneg_left k hy0.le
      have e3 : y * (z + 1 / (2 * z ^ 2)) = y * z + 1 / 2 * (y / z ^ 2) := by field_simp
      have e4 : (3 / 4 * (5 * y / 24) + (1 - 3 / 4) * (27 * y / 8)) / z ^ 2 = y / z ^ 2 := by ring
      rw [e4]; linarith
  let c : Long := ⟨⟨-Real.log (1 / 100), -Real.log (3 / 100)⟩, slackPair (1 / 100),
    slackPair (3 / 100)⟩
  have hc : c.InSet U.transfers := ⟨⟨hT _, hT _⟩, ⟨hT _, hT _⟩, ⟨hT _, hT _⟩⟩
  refine ⟨B, c, (savingProof_iff hc).2 ⟨⟨fun s e _ => hall _ (by norm_num) s e,
    fun s e _ => hall _ (by norm_num) s e⟩, ?_, ?_⟩, ?_⟩
  · simp only [c]
    rw [hzero _ (by norm_num), hzero _ (by norm_num)]
    simp only [B, Binary.dp]; norm_num
  · simp only [c]
    rw [hzero _ (by norm_num), hzero _ (by norm_num)]
    simp only [B]; norm_num
  · simp only [c, slackPair, hu, neg_neg]
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    simp only [B, Binary.dp]; norm_num

end Incentives.FullCommitment
