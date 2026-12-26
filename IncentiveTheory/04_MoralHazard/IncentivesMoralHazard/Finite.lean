/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.RiskAversion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finitely many outcomes: information structures, constraints and costs

Laffont and Martimort, Section 4.6 (p. 163) and Section 4.7.2 (p. 169). The verifiable outcome lies
in a finite set `ι`; its probabilities are `p1 i` with effort and `p0 i` without
(`InfoStructure`, the book's `π(e)`). Zero probabilities are allowed, as in Section 4.7.2;
Section 4.6 assumes `0 < p1 i`, which is stated where it is used.

* `InfoStructure.IncentiveFeasible` (4.44)-(4.45), `InfoStructure.LevelFeasible`,
  `InfoStructure.IsCostMin` (optimal among all incentive-feasible contracts), and
  `InfoStructure.implementationCost`, the book's `C^SB(π)`, an infimum that needs no existence.
* `Binary.toInfo`, `Binary.isCostMin_iff_info`: the two-outcome model of Section 4.2 as a case.
* `InfoStructure.effort_choice_iff`: inducing effort is worthwhile when `∑ Δπᵢ Sᵢ` covers the cost.
* `footnote_4_8`: with a shifting support the first-best cost is attained (Mirrlees).
-/

namespace Incentives.MoralHazard

/-- **An information structure** `π(e)` (p. 169; Section 4.6, p. 163): the probabilities of each
verifiable outcome without effort (`p0`) and with effort (`p1`). -/
@[ext]
structure InfoStructure (ι : Type*) [Fintype ι] where
  /-- The probabilities without effort (the book's `πᵢ₀`). -/
  p0 : ι → ℝ
  /-- The probabilities with effort (the book's `πᵢ₁`). -/
  p1 : ι → ℝ
  p0_nonneg : ∀ i, 0 ≤ p0 i
  p1_nonneg : ∀ i, 0 ≤ p1 i
  p0_sum : ∑ i, p0 i = 1
  p1_sum : ∑ i, p1 i = 1

namespace InfoStructure

variable {ι : Type*} [Fintype ι] (P : InfoStructure ι) (U : Utility) (U0 psi : ℝ)

/-- `Δπᵢ = πᵢ₁ - πᵢ₀` (p. 163). -/
def dp (i : ι) : ℝ := P.p1 i - P.p0 i

/-- The likelihood ratio `(πᵢ₁ - πᵢ₀) / πᵢ₁` (pp. 164-165). -/
noncomputable def lr (i : ι) : ℝ := (P.p1 i - P.p0 i) / P.p1 i

theorem dp_sum : ∑ i, P.dp i = 0 := by
  simp only [dp, Finset.sum_sub_distrib, P.p0_sum, P.p1_sum, sub_self]

theorem p1_mul_lr {i : ι} (h : 0 < P.p1 i) : P.p1 i * P.lr i = P.dp i :=
  mul_div_cancel₀ _ h.ne'

theorem sum_dp_mul (v : ι → ℝ) :
    ∑ i, P.dp i * v i = ∑ i, P.p1 i * v i - ∑ i, P.p0 i * v i := by
  simp only [dp, sub_mul, Finset.sum_sub_distrib]

theorem sum_p1_const (a : ℝ) : ∑ i, P.p1 i * a = a := by
  rw [← Finset.sum_mul, P.p1_sum, one_mul]

theorem sum_p0_const (a : ℝ) : ∑ i, P.p0 i * a = a := by
  rw [← Finset.sum_mul, P.p0_sum, one_mul]

theorem p1_le_one (i : ι) : P.p1 i ≤ 1 := by
  rw [← P.p1_sum]
  exact Finset.single_le_sum (fun j _ => P.p1_nonneg j) (Finset.mem_univ i)

/-- **The incentive and participation constraints (4.44)-(4.45)** (p. 166; (4.40)-(4.42) for a
risk-neutral agent with limited liability), with reservation utility `U0`. -/
def IncentiveFeasible (t : ι → ℝ) : Prop :=
  (∀ i, t i ∈ U.transfers) ∧ ∑ i, P.p0 i * U.u (t i) ≤ ∑ i, P.p1 i * U.u (t i) - psi ∧
    U0 ≤ ∑ i, P.p1 i * U.u (t i) - psi

/-- The same constraints on utility levels `uᵢ = u(tᵢ)` (p. 166). -/
def LevelFeasible (v : ι → ℝ) : Prop :=
  (∀ i, v i ∈ U.levels) ∧ ∑ i, P.p0 i * v i ≤ ∑ i, P.p1 i * v i - psi ∧
    U0 ≤ ∑ i, P.p1 i * v i - psi

/-- A contract inducing effort at least cost among **all** incentive-feasible contracts: the
solution of the program (P) of pp. 163 and 166. -/
def IsCostMin (t : ι → ℝ) : Prop :=
  P.IncentiveFeasible U U0 psi t ∧
    ∀ t', P.IncentiveFeasible U U0 psi t' → ∑ i, P.p1 i * t i ≤ ∑ i, P.p1 i * t' i

/-- The expected cost, with effort, of the utility levels `v`. -/
def levelCost (v : ι → ℝ) : ℝ := ∑ i, P.p1 i * U.h (v i)

/-- **The second-best cost `C^SB(π)`** (p. 170): the infimum of the expected payments of the
contracts that induce effort. -/
noncomputable def implementationCost : ℝ :=
  sInf {K | ∃ v, P.LevelFeasible U U0 psi v ∧ P.levelCost U v = K}

variable {P U U0 psi}

theorem IncentiveFeasible.levels {t : ι → ℝ} (h : P.IncentiveFeasible U U0 psi t) :
    P.LevelFeasible U U0 psi fun i => U.u (t i) := ⟨fun i => U.u_mem _ (h.1 i), h.2⟩

theorem levelCost_u {t : ι → ℝ} (h : ∀ i, t i ∈ U.transfers) :
    P.levelCost U (fun i => U.u (t i)) = ∑ i, P.p1 i * t i :=
  Finset.sum_congr rfl fun i _ => by rw [U.h_u _ (h i)]

theorem LevelFeasible.contract {v : ι → ℝ} (h : P.LevelFeasible U U0 psi v) :
    P.IncentiveFeasible U U0 psi fun i => U.h (v i) := by
  have e : ∀ i, U.u (U.h (v i)) = v i := fun i => U.u_h _ (h.1 i)
  refine ⟨fun i => U.h_mem _ (h.1 i), ?_, ?_⟩
  · simpa only [e] using h.2.1
  · simpa only [e] using h.2.2

/-- The change of variables of p. 166: a contract solves (P) exactly when its utility levels solve
the program with linear constraints and objective `∑ πᵢ₁ h(uᵢ)`. -/
theorem isCostMin_iff {t : ι → ℝ} (ht : ∀ i, t i ∈ U.transfers) :
    P.IsCostMin U U0 psi t ↔ P.LevelFeasible U U0 psi (fun i => U.u (t i)) ∧
      ∀ v, P.LevelFeasible U U0 psi v →
        P.levelCost U (fun i => U.u (t i)) ≤ P.levelCost U v := by
  rw [levelCost_u ht]
  constructor
  · exact fun h => ⟨h.1.levels, fun v hv => h.2 _ hv.contract⟩
  · refine fun h => ⟨⟨ht, h.1.2⟩, fun t' ht' => ?_⟩
    have := h.2 _ ht'.levels
    rwa [levelCost_u ht'.1] at this

/-- The utility levels `v` solve the program exactly when the transfers `h(vᵢ)` do. -/
theorem isCostMin_h_iff {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    P.IsCostMin U U0 psi (fun i => U.h (v i)) ↔ P.LevelFeasible U U0 psi v ∧
      ∀ w, P.LevelFeasible U U0 psi w → P.levelCost U v ≤ P.levelCost U w := by
  rw [isCostMin_iff fun i => U.h_mem _ (hv i)]
  have e : (fun i => U.u (U.h (v i))) = v := funext fun i => U.u_h _ (hv i)
  rw [e]

/-- **Jensen's inequality** for the outcome distribution with effort. -/
theorem jensen {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    ∑ i, P.p1 i * v i ∈ U.levels ∧ U.h (∑ i, P.p1 i * v i) ≤ P.levelCost U v := by
  have h1 := U.levels_convex.sum_mem (fun i _ => P.p1_nonneg i) P.p1_sum fun i _ => hv i
  have h2 := U.h_convex.map_sum_le (fun i _ => P.p1_nonneg i) P.p1_sum fun i _ => hv i
  simp only [smul_eq_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Strict Jensen**: with every outcome possible, a cost equal to that of the certainty
equivalent forces a constant utility. -/
theorem jensen_eq (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) {v : ι → ℝ}
    (hv : ∀ i, v i ∈ U.levels) (h : P.levelCost U v ≤ U.h (∑ i, P.p1 i * v i)) :
    ∀ i, v i = ∑ j, P.p1 j * v j := by
  have h1 := hU.map_sum_eq_iff (t := Finset.univ) (w := P.p1) (p := v)
    (fun i _ => hp i) P.p1_sum fun i _ => hv i
  simp only [smul_eq_mul] at h1
  have h2 := h1.1 (le_antisymm (jensen hv).2 h)
  exact fun i => h2 i (Finset.mem_univ i)

/-- The first-best cost `h(U₀ + ψ)` is a lower bound for every incentive-feasible contract. -/
theorem firstBest_le {v : ι → ℝ} (hv : P.LevelFeasible U U0 psi v)
    (hl : U0 + psi ∈ U.levels) : U.h (U0 + psi) ≤ P.levelCost U v := by
  obtain ⟨h1, h2⟩ := jensen (P := P) hv.1
  exact ((U.h_le_iff hl h1).2 (by linarith [hv.2.2])).trans h2

/-- The set of costs is bounded below, so `C^SB(π)` is a genuine infimum. -/
theorem costs_bddBelow (hl : U0 + psi ∈ U.levels) :
    BddBelow {K | ∃ v, P.LevelFeasible U U0 psi v ∧ P.levelCost U v = K} :=
  ⟨U.h (U0 + psi), by rintro K ⟨v, hv, rfl⟩; exact firstBest_le hv hl⟩

/-- When an optimal contract exists its expected payment is `C^SB(π)`. -/
theorem IsCostMin.cost_eq {t : ι → ℝ} (h : P.IsCostMin U U0 psi t) :
    P.implementationCost U U0 psi = ∑ i, P.p1 i * t i := by
  obtain ⟨h1, h2⟩ := (isCostMin_iff h.1.1).1 h
  have hle : IsLeast {K | ∃ v, P.LevelFeasible U U0 psi v ∧ P.levelCost U v = K}
      (∑ i, P.p1 i * t i) := by
    refine ⟨⟨_, h1, levelCost_u h.1.1⟩, ?_⟩
    rintro K ⟨v, hv, rfl⟩
    rw [← levelCost_u h.1.1]; exact h2 v hv
  exact hle.csInf_eq

/-- **When is effort worth inducing?** (pp. 161 and 165) With the constant payment `h(U₀)` when no
effort is wanted, the principal's payoff with effort is at least as high as without exactly when
the expected gain `∑ Δπᵢ Sᵢ` covers the extra cost. -/
theorem effort_choice_iff (S : ι → ℝ) (t : ι → ℝ) (t0 : ℝ) :
    ∑ i, P.p0 i * (S i - t0) ≤ ∑ i, P.p1 i * (S i - t i) ↔
      ∑ i, P.p1 i * t i - t0 ≤ ∑ i, P.dp i * S i := by
  rw [P.sum_dp_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, P.sum_p0_const]
  constructor <;> intro h <;> linarith

/-- Without effort to induce, the constant payment `h(U₀)` is the cheapest that the agent accepts,
whatever the information system (footnote 14, p. 170), and it leads him to choose zero effort. -/
theorem footnote_4_14 (hpsi : 0 < psi) (hl : U0 ∈ U.levels) :
    (∑ i, P.p1 i * U.u (U.h U0) - psi < ∑ i, P.p0 i * U.u (U.h U0)) ∧
      ∑ i, P.p0 i * U.u (U.h U0) = U0 ∧
      ∀ t : ι → ℝ, (∀ i, t i ∈ U.transfers) → U0 ≤ ∑ i, P.p0 i * U.u (t i) →
        U.h U0 ≤ ∑ i, P.p0 i * t i := by
  rw [P.sum_p1_const, P.sum_p0_const, U.u_h _ hl]
  refine ⟨by linarith, rfl, fun t ht h => ?_⟩
  let Q : InfoStructure ι := ⟨P.p0, P.p0, P.p0_nonneg, P.p0_nonneg, P.p0_sum, P.p0_sum⟩
  obtain ⟨h1, h2⟩ := jensen (P := Q) (U := U) fun i => U.u_mem _ (ht i)
  rw [levelCost_u ht] at h2
  exact ((U.h_le_iff hl h1).2 h).trans h2

/-- **Footnote 8** (p. 163; Mirrlees). If some outcome is impossible with effort but possible
without, and utility is unbounded below, effort is induced at the first-best cost `h(U₀ + ψ)`:
full insurance, except for a severe punishment after that outcome. -/
theorem footnote_4_8 (hd : U.DeepPunishment) (hl : U0 + psi ∈ U.levels) {k : ι}
    (hk1 : P.p1 k = 0) (hk0 : 0 < P.p0 k) :
    ∃ t, P.IsCostMin U U0 psi t ∧ ∑ i, P.p1 i * t i = U.h (U0 + psi) ∧
      ∀ i, i ≠ k → t i = U.h (U0 + psi) := by
  classical
  obtain ⟨x, hx, hxle⟩ := hd (U0 + psi - psi / P.p0 k)
  let v : ι → ℝ := fun i => if i = k then x else U0 + psi
  have hv : ∀ i, v i ∈ U.levels := fun i => by
    by_cases h : i = k <;> simp [v, h, hx, hl]
  have hsum : ∀ (p f : ι → ℝ) (a : ℝ), (∀ i, i ≠ k → f i = a) →
      ∑ i, p i * f i = (∑ i, p i) * a + p k * (f k - a) := by
    intro p f a hf
    rw [Finset.sum_mul, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k]
    · ring
    · intro i _ hi; rw [hf i hi, sub_self]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hvne : ∀ i, i ≠ k → v i = U0 + psi := fun i hi => by simp [v, hi]
  have e1 : ∑ i, P.p1 i * v i = U0 + psi := by
    rw [hsum _ _ _ hvne, P.p1_sum, hk1]; ring
  have e0 : ∑ i, P.p0 i * v i ≤ U0 := by
    rw [hsum _ _ _ hvne, P.p0_sum]
    have hvk : v k = x := by simp [v]
    have h2 : P.p0 k * (x - (U0 + psi)) ≤ P.p0 k * -(psi / P.p0 k) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    rw [mul_neg, mul_div_cancel₀ _ hk0.ne'] at h2
    rw [hvk]; linarith
  have hf : P.LevelFeasible U U0 psi v := ⟨hv, by rw [e1]; linarith, by rw [e1]; linarith⟩
  have hcost : P.levelCost U v = U.h (U0 + psi) := by
    unfold levelCost
    rw [hsum P.p1 (fun i => U.h (v i)) (U.h (U0 + psi)) fun i hi => by rw [hvne i hi],
      P.p1_sum, hk1]; ring
  refine ⟨fun i => U.h (v i), (isCostMin_h_iff hv).2 ⟨hf, fun w hw => ?_⟩, hcost,
    fun i hi => congrArg U.h (hvne i hi)⟩
  rw [hcost]; exact firstBest_le hw hl

end InfoStructure

/-- The value of a `Pair` as a function of the outcome (`true` for the high output). -/
def Pair.toFun (x : Pair) (b : Bool) : ℝ := if b then x.hi else x.lo

namespace Binary

/-- The two-outcome technology of Section 4.2 as an information structure on two outcomes. -/
def toInfo (B : Binary) : InfoStructure Bool where
  p0 := fun b => if b then B.p0 else 1 - B.p0
  p1 := fun b => if b then B.p1 else 1 - B.p1
  p0_nonneg := by
    intro b; cases b
    · simpa using B.p0_lt_one.le
    · simpa using B.p0_nonneg
  p1_nonneg := by
    intro b; cases b
    · simpa using B.p1_lt_one.le
    · simpa using B.p1_pos.le
  p0_sum := by simp
  p1_sum := by simp

theorem toInfo_p1_pos (B : Binary) (b : Bool) : 0 < B.toInfo.p1 b := by
  cases b
  · simpa [toInfo] using B.p1_lt_one
  · simpa [toInfo] using B.p1_pos

theorem toInfo_sum1 (B : Binary) (x : Pair) : ∑ b, B.toInfo.p1 b * x.toFun b = x.mean B.p1 := by
  simp [toInfo, Pair.toFun, Pair.mean]

theorem toInfo_sum0 (B : Binary) (x : Pair) : ∑ b, B.toInfo.p0 b * x.toFun b = x.mean B.p0 := by
  simp [toInfo, Pair.toFun, Pair.mean]

/-- The constraints of the two models coincide. -/
theorem levelFeasible_iff_info {B : Binary} {U : Utility} {U0 : ℝ} {v : Pair} :
    B.LevelFeasible U U0 v ↔ B.toInfo.LevelFeasible U U0 B.psi v.toFun := by
  unfold LevelFeasible InfoStructure.LevelFeasible
  rw [B.toInfo_sum0, B.toInfo_sum1, Bool.forall_bool]
  exact and_congr_left fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem incentiveFeasible_iff_info {B : Binary} {U : Utility} {U0 : ℝ} {c : Pair} :
    B.IncentiveFeasible U U0 c ↔ B.toInfo.IncentiveFeasible U U0 B.psi c.toFun := by
  have e : (fun b => U.u (c.toFun b)) = (c.map U.u).toFun := by
    funext b; cases b <;> rfl
  have e1 := B.toInfo_sum1 (c.map U.u)
  have e0 := B.toInfo_sum0 (c.map U.u)
  rw [← e] at e0 e1
  unfold IncentiveFeasible InfoStructure.IncentiveFeasible IC PC
  rw [e0, e1, Bool.forall_bool]
  exact and_congr_left fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The optimal contracts of the two models coincide. -/
theorem isCostMin_iff_info {B : Binary} {U : Utility} {U0 : ℝ} {c : Pair} :
    B.IsCostMin U U0 c ↔ B.toInfo.IsCostMin U U0 B.psi c.toFun := by
  unfold IsCostMin InfoStructure.IsCostMin
  rw [← incentiveFeasible_iff_info, B.toInfo_sum1]
  refine and_congr_right fun _ => ⟨fun h t' ht' => ?_, fun h c' hc' => ?_⟩
  · have e : t' = Pair.toFun ⟨t' true, t' false⟩ := by funext b; cases b <;> rfl
    rw [e] at ht' ⊢
    rw [B.toInfo_sum1]
    exact h _ (incentiveFeasible_iff_info.2 ht')
  · rw [← B.toInfo_sum1 c']
    exact h _ (incentiveFeasible_iff_info.1 hc')

/-- The likelihood ratios in the two-outcome model: `Δπ / π₁` and `-Δπ / (1 - π₁)`, as in
(4.28)-(4.29). -/
theorem toInfo_lr (B : Binary) :
    B.toInfo.lr true = B.dp / B.p1 ∧ B.toInfo.lr false = -(B.dp / (1 - B.p1)) := by
  constructor
  · simp [InfoStructure.lr, toInfo, dp]
  · simp only [InfoStructure.lr, toInfo, dp, Bool.false_eq_true, ite_false]; ring

end Binary

end Incentives.MoralHazard
