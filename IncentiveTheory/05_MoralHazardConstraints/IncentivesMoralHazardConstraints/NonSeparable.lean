/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.ManyEfforts
import IncentivesMoralHazard.RiskAversion

/-!
# Nonseparable utility and a slack participation constraint

Laffont and Martimort, Section 5.4.1 (pp. 219-222). The agent's utility is `u₀(t)` without and
`u₁(t) < u₀(t)` with effort. With `h₀ = u₀⁻¹` and `g = u₁ ∘ h₀` the constraints are (5.80)-(5.81).

* `NonSep.levelFeasible_iff`: the change of variables; `NonSep.risk`: every feasible contract pays
  more after a success; `NonSep.LevelFeasible.mix`: the feasible set is convex.
* `NonSep.claim_5_optimum`: there is exactly one optimal contract and its incentive constraint
  binds, for all concave `g`.
* `NonSep.claim_5_slope`: the slope of the incentive constraint; the chain of inequalities on p. 221
  has the two derivatives of `g` in the wrong order.
* `logNonSep`, `claim_5_rent`: with `u₀(t) = log(1 + t)` and `u₁(t) = log(1 + t) - k/(1 + t)` and
  `k` large the participation constraint is slack at the optimum: the agent keeps a rent.
* `claim_5_separable`: for `u₁ = u₀ - ψ` it binds, as in Figure 5.8.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The agent of Section 5.4.1: `U` is his utility `u₀` of transfers without effort, with inverse
`h₀`, and `u1` is his utility with effort. Effort is costly, `u₁` increases, and `u₁` is a concave
transformation of `u₀`. -/
structure NonSep where
  /-- The probability of a success without effort. -/
  p0 : ℝ
  /-- The probability of a success with effort. -/
  p1 : ℝ
  /-- The utility of transfers without effort. -/
  U : Utility
  /-- The utility of transfers with effort. -/
  u1 : ℝ → ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt : p0 < p1
  p1_lt : p1 < 1
  costly : ∀ t ∈ U.transfers, u1 t < U.u t
  mono : StrictMonoOn u1 U.transfers
  concave : ConcaveOn ℝ U.levels fun v => u1 (U.h v)

namespace NonSep

variable (N : NonSep)

/-- The transformation `g = u₁ ∘ h₀`. -/
def g (v : ℝ) : ℝ := N.u1 (N.U.h v)

/-- Incentive-feasible transfers, (5.78)-(5.79). -/
def Feasible (t : Pair) : Prop :=
  t.InSet N.U.transfers ∧ (t.map N.U.u).mean N.p0 ≤ (t.map N.u1).mean N.p1 ∧
    0 ≤ (t.map N.u1).mean N.p1

/-- Incentive-feasible utility levels, (5.80)-(5.81). -/
def LevelFeasible (v : Pair) : Prop :=
  v.InSet N.U.levels ∧ v.mean N.p0 ≤ (v.map N.g).mean N.p1 ∧ 0 ≤ (v.map N.g).mean N.p1

/-- The principal's expected payment for utility levels `v`. -/
def cost (v : Pair) : ℝ := (v.map N.U.h).mean N.p1

/-- `v` solves the program `(P)` of p. 220. -/
def IsOptimal (v : Pair) : Prop := N.LevelFeasible v ∧ ∀ w, N.LevelFeasible w → N.cost v ≤ N.cost w

variable {N}

theorem g_lt {v : ℝ} (hv : v ∈ N.U.levels) : N.g v < v := by
  have := N.costly _ (N.U.h_mem _ hv)
  rwa [N.U.u_h _ hv] at this

theorem g_strictMono : StrictMonoOn N.g N.U.levels := fun _ hv _ hw h =>
  N.mono (N.U.h_mem _ hv) (N.U.h_mem _ hw) (N.U.h_strictMono hv hw h)

theorem p1_pos : 0 < N.p1 := N.p0_nonneg.trans_lt N.p0_lt

/-- **Equations (5.78)-(5.81)** (Laffont-Martimort, p. 219): the change of variables. -/
theorem levelFeasible_iff {t : Pair} (ht : t.InSet N.U.transfers) :
    (N.Feasible t ↔ N.LevelFeasible (t.map N.U.u)) ∧ N.cost (t.map N.U.u) = t.mean N.p1 := by
  have e1 : (t.map N.U.u).map N.g = t.map N.u1 := by
    ext
    · exact congrArg N.u1 (N.U.h_u _ ht.1)
    · exact congrArg N.u1 (N.U.h_u _ ht.2)
  have e2 : (t.map N.U.u).map N.U.h = t := by
    ext
    · exact N.U.h_u _ ht.1
    · exact N.U.h_u _ ht.2
  have e3 : (t.map N.U.u).InSet N.U.levels := ⟨N.U.u_mem _ ht.1, N.U.u_mem _ ht.2⟩
  unfold Feasible LevelFeasible cost
  rw [e1, e2]
  exact ⟨and_congr_left fun _ => iff_of_true ht e3, rfl⟩

/-- Every feasible contract makes the agent bear risk: the incentive constraint lies above the
diagonal in Figure 5.9. -/
theorem risk {v : Pair} (hv : N.LevelFeasible v) : v.lo < v.hi := by
  obtain ⟨hL, h1, -⟩ := hv
  have a1 := g_lt hL.1
  have a2 := g_lt hL.2
  have h0 := N.p0_nonneg
  have h3 : 0 < 1 - N.p0 := by linarith [N.p0_lt, N.p1_lt]
  have k1 := mul_le_mul_of_nonneg_left a1.le h0
  have k2 := mul_lt_mul_of_pos_left a2 h3
  simp only [Pair.map, Pair.mean] at h1
  have k3 : 0 < (N.p1 - N.p0) * (N.g v.hi - N.g v.lo) := by linarith
  have k4 := (mul_pos_iff_of_pos_left (sub_pos.2 N.p0_lt)).1 k3
  exact (g_strictMono.lt_iff_lt hL.2 hL.1).1 (by linarith)

/-- The combination of two contracts. -/
def mix (a b : ℝ) (v w : Pair) : Pair := ⟨a * v.hi + b * w.hi, a * v.lo + b * w.lo⟩

/-- **The feasible set is convex** (p. 220), because `g` is concave. -/
theorem LevelFeasible.mix {v w : Pair} (hv : N.LevelFeasible v) (hw : N.LevelFeasible w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : N.LevelFeasible (mix a b v w) := by
  have c1 : a * N.g v.hi + b * N.g w.hi ≤ N.g (a * v.hi + b * w.hi) :=
    N.concave.2 hv.1.1 hw.1.1 ha hb hab
  have c2 : a * N.g v.lo + b * N.g w.lo ≤ N.g (a * v.lo + b * w.lo) :=
    N.concave.2 hv.1.2 hw.1.2 ha hb hab
  have k1 := mul_le_mul_of_nonneg_left c1 N.p1_pos.le
  have k2 := mul_le_mul_of_nonneg_left c2 (sub_pos.2 N.p1_lt).le
  have a1 := mul_le_mul_of_nonneg_left hv.2.1 ha
  have a2 := mul_le_mul_of_nonneg_left hw.2.1 hb
  have a3 := mul_nonneg ha hv.2.2
  have a4 := mul_nonneg hb hw.2.2
  simp only [Pair.map, Pair.mean] at a1 a2 a3 a4
  refine ⟨⟨N.U.levels_convex hv.1.1 hw.1.1 ha hb hab, N.U.levels_convex hv.1.2 hw.1.2 ha hb hab⟩,
    ?_, ?_⟩ <;> simp only [NonSep.mix, Pair.map, Pair.mean] <;> linarith

/-- For a strictly concave `g` the feasible set is strictly convex (p. 221): halfway between two
different feasible contracts both constraints hold strictly. -/
theorem claim_5_strictly_convex (hg : StrictConcaveOn ℝ N.U.levels N.g) {v w : Pair}
    (hv : N.LevelFeasible v) (hw : N.LevelFeasible w) (hne : v ≠ w) :
    let m := mix (1 / 2) (1 / 2) v w
    m.mean N.p0 < (m.map N.g).mean N.p1 ∧ 0 < (m.map N.g).mean N.p1 := by
  intro m
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have hq := sub_pos.2 N.p1_lt
  have c1 : 1 / 2 * N.g v.hi + 1 / 2 * N.g w.hi ≤ N.g (1 / 2 * v.hi + 1 / 2 * w.hi) :=
    hg.concaveOn.2 hv.1.1 hw.1.1 h2.le h2.le h3
  have c2 : 1 / 2 * N.g v.lo + 1 / 2 * N.g w.lo ≤ N.g (1 / 2 * v.lo + 1 / 2 * w.lo) :=
    hg.concaveOn.2 hv.1.2 hw.1.2 h2.le h2.le h3
  have key : N.p1 * (1 / 2 * N.g v.hi + 1 / 2 * N.g w.hi) +
      (1 - N.p1) * (1 / 2 * N.g v.lo + 1 / 2 * N.g w.lo) < (m.map N.g).mean N.p1 := by
    change _ < N.p1 * N.g (1 / 2 * v.hi + 1 / 2 * w.hi) +
      (1 - N.p1) * N.g (1 / 2 * v.lo + 1 / 2 * w.lo)
    by_cases h : v.hi = w.hi
    · have h' : v.lo ≠ w.lo := fun h' => hne (Pair.ext h h')
      have c3 : 1 / 2 * N.g v.lo + 1 / 2 * N.g w.lo < N.g (1 / 2 * v.lo + 1 / 2 * w.lo) :=
        hg.2 hv.1.2 hw.1.2 h' h2 h2 h3
      linarith [mul_le_mul_of_nonneg_left c1 N.p1_pos.le, mul_lt_mul_of_pos_left c3 hq]
    · have c3 : 1 / 2 * N.g v.hi + 1 / 2 * N.g w.hi < N.g (1 / 2 * v.hi + 1 / 2 * w.hi) :=
        hg.2 hv.1.1 hw.1.1 h h2 h2 h3
      linarith [mul_lt_mul_of_pos_left c3 N.p1_pos, mul_le_mul_of_nonneg_left c2 hq.le]
  obtain ⟨-, a1, a2⟩ := hv
  obtain ⟨-, a3, a4⟩ := hw
  simp only [Pair.map, Pair.mean] at a1 a2 a3 a4
  have e : m.mean N.p0 = N.p0 * (1 / 2 * v.hi + 1 / 2 * w.hi) +
    (1 - N.p0) * (1 / 2 * v.lo + 1 / 2 * w.lo) := rfl
  constructor
  · rw [e]; linarith
  · linarith

/-- At an optimum the incentive constraint binds: a slack one would let the principal insure the
agent a little more, which raises the expected utility with effort and lowers the cost. -/
theorem IsOptimal.ic_binds (hU : N.U.RiskAverse) {v : Pair} (hv : N.IsOptimal v) :
    v.mean N.p0 = (v.map N.g).mean N.p1 := by
  obtain ⟨hf, hopt⟩ := hv
  refine le_antisymm hf.2.1 (not_lt.1 fun hlt => ?_)
  have hr := risk hf
  have hq := sub_pos.2 N.p1_lt
  set m := v.mean N.p1 with hm
  have hmL : m ∈ N.U.levels := N.U.levels_convex hf.1.1 hf.1.2 N.p1_pos.le hq.le (by ring)
  have hgm : (v.map N.g).mean N.p1 ≤ N.g m :=
    N.concave.2 hf.1.1 hf.1.2 N.p1_pos.le hq.le (by ring)
  have hm0 : 0 < m - v.mean N.p0 := by
    rw [hm, Pair.mean_sub_mean]; exact mul_pos (sub_pos.2 N.p0_lt) (sub_pos.2 hr)
  set s := (v.map N.g).mean N.p1 - v.mean N.p0 with hs
  have hs0 : 0 < s := sub_pos.2 hlt
  -- a step towards full insurance
  set l := s / (s + (m - v.mean N.p0)) with hl
  have hden : 0 < s + (m - v.mean N.p0) := by linarith
  have hl0 : 0 < l := div_pos hs0 hden
  have hl1 : l < 1 := by rw [hl, div_lt_one hden]; linarith
  have hls : l * (m - v.mean N.p0) ≤ s := by
    have : l * (s + (m - v.mean N.p0)) = s := div_mul_cancel₀ _ hden.ne'
    linarith [mul_pos hl0 hs0]
  have hab : 1 - l + l = 1 := by ring
  have c1 : (1 - l) * N.g v.hi + l * N.g m ≤ N.g ((1 - l) * v.hi + l * m) :=
    N.concave.2 hf.1.1 hmL (by linarith) hl0.le hab
  have c2 : (1 - l) * N.g v.lo + l * N.g m ≤ N.g ((1 - l) * v.lo + l * m) :=
    N.concave.2 hf.1.2 hmL (by linarith) hl0.le hab
  have k1 := mul_le_mul_of_nonneg_left c1 N.p1_pos.le
  have k2 := mul_le_mul_of_nonneg_left c2 hq.le
  have k3 := mul_le_mul_of_nonneg_left hgm hl0.le
  have hEg : (v.map N.g).mean N.p1 ≤ ((mix (1 - l) l v (Pair.const m)).map N.g).mean N.p1 := by
    simp only [Pair.map, Pair.mean, mix, Pair.const] at k1 k2 k3 ⊢
    linarith
  have hnew : N.LevelFeasible (mix (1 - l) l v (Pair.const m)) := by
    refine ⟨⟨N.U.levels_convex hf.1.1 hmL (by linarith) hl0.le hab,
      N.U.levels_convex hf.1.2 hmL (by linarith) hl0.le hab⟩, ?_, hf.2.2.trans hEg⟩
    have e : (mix (1 - l) l v (Pair.const m)).mean N.p0 =
        v.mean N.p0 + l * (m - v.mean N.p0) := by
      simp only [Pair.mean, mix, Pair.const]; ring
    rw [e]; linarith
  have hc1 : N.U.h ((1 - l) * v.hi + l * m) < (1 - l) * N.U.h v.hi + l * N.U.h m := by
    refine hU.2 hf.1.1 hmL (fun h => ?_) (by linarith) hl0 hab
    rw [hm, Pair.mean] at h
    have := mul_pos hq (sub_pos.2 hr)
    linarith
  have hc2 : N.U.h ((1 - l) * v.lo + l * m) ≤ (1 - l) * N.U.h v.lo + l * N.U.h m :=
    N.U.h_convex.2 hf.1.2 hmL (by linarith) hl0.le hab
  have hj : N.U.h m ≤ N.cost v := (N.U.jensen_pair N.p1_pos.le N.p1_lt.le hf.1).2
  have h5 := hopt _ hnew
  have k4 := mul_lt_mul_of_pos_left hc1 N.p1_pos
  have k5 := mul_le_mul_of_nonneg_left hc2 hq.le
  have k6 := mul_le_mul_of_nonneg_left hj hl0.le
  simp only [cost, Pair.map, Pair.mean, mix, Pair.const] at h5 k6
  linarith

/-- **The optimal contract** (pp. 220-222), for every concave `g`: if some contract is feasible,
exactly one is optimal, the agent bears risk and the incentive constraint binds. The participation
constraint may be slack. -/
theorem claim_5_optimum (hU : N.U.RiskAverse) (hcl : N.U.ClosedSublevels)
    (hg : ContinuousOn N.g N.U.levels) (hf : ∃ v, N.LevelFeasible v) :
    ∃ v, N.IsOptimal v ∧ (∀ w, N.IsOptimal w → w = v) ∧ v.lo < v.hi ∧
      v.mean N.p0 = (v.map N.g).mean N.p1 := by
  have hq := sub_pos.2 N.p1_lt
  have huniq : ∀ v w, N.IsOptimal v → N.IsOptimal w → v = w := by
    intro v w hv hw
    by_contra hne
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    have h3 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    have h4 := hv.2 _ (hv.1.mix hw.1 h2.le h2.le h3)
    have h5 := hw.2 _ hv.1
    have c1 : N.U.h (1 / 2 * v.hi + 1 / 2 * w.hi) ≤ 1 / 2 * N.U.h v.hi + 1 / 2 * N.U.h w.hi :=
      N.U.h_convex.2 hv.1.1.1 hw.1.1.1 h2.le h2.le h3
    have c2 : N.U.h (1 / 2 * v.lo + 1 / 2 * w.lo) ≤ 1 / 2 * N.U.h v.lo + 1 / 2 * N.U.h w.lo :=
      N.U.h_convex.2 hv.1.1.2 hw.1.1.2 h2.le h2.le h3
    simp only [cost, Pair.map, Pair.mean, NonSep.mix] at h4 h5
    by_cases h : v.hi = w.hi
    · have h' : v.lo ≠ w.lo := fun h' => hne (Pair.ext h h')
      have c3 : N.U.h (1 / 2 * v.lo + 1 / 2 * w.lo) < 1 / 2 * N.U.h v.lo + 1 / 2 * N.U.h w.lo :=
        hU.2 hv.1.1.2 hw.1.1.2 h' h2 h2 h3
      linarith [mul_le_mul_of_nonneg_left c1 N.p1_pos.le, mul_lt_mul_of_pos_left c3 hq]
    · have c3 : N.U.h (1 / 2 * v.hi + 1 / 2 * w.hi) < 1 / 2 * N.U.h v.hi + 1 / 2 * N.U.h w.hi :=
        hU.2 hv.1.1.1 hw.1.1.1 h h2 h2 h3
      linarith [mul_lt_mul_of_pos_left c3 N.p1_pos, mul_le_mul_of_nonneg_left c2 hq.le]
  suffices h : ∃ v, N.IsOptimal v by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv, fun w hw => huniq w v hw hv, risk hv.1, hv.ic_binds hU⟩
  obtain ⟨v0, hv0⟩ := hf
  let E : EffortTable Unit Bool :=
    { p := fun _ b => if b then N.p1 else 1 - N.p1
      psi := fun _ => 0
      p_nonneg := fun _ b => by cases b <;> simp [hq.le, N.p1_pos.le]
      p_sum := fun _ => by simp }
  have hp : ∀ b, 0 < E.p () b := fun b => by cases b <;> simp [E, N.p1_pos, N.p1_lt]
  have hE : ∀ x : Bool → ℝ, E.mean () x = N.p1 * x true + (1 - N.p1) * x false := fun x => by
    simp [EffortTable.mean, E]
  have hK := EffortTable.isCompact_costSublevel (E := E) hU hcl hp hv0.1.2 hv0.1.1 (risk hv0) 0
    (N.cost v0)
  set K := {v : Bool → ℝ | (∀ i, v i ∈ N.U.levels) ∧ 0 ≤ E.mean () v ∧
    E.mean () (fun i => N.U.h (v i)) ≤ N.cost v0} with hKdef
  have hev : ∀ b : Bool, ContinuousOn (fun v : Bool → ℝ => v b) K := fun b =>
    (continuous_apply b).continuousOn
  have hgK : ∀ b : Bool, ContinuousOn (fun v : Bool → ℝ => N.g (v b)) K := fun b =>
    hg.comp (hev b) fun v hv => hv.1 b
  have hhK : ∀ b : Bool, ContinuousOn (fun v : Bool → ℝ => N.U.h (v b)) K := fun b =>
    N.U.h_continuousOn.comp (hev b) fun v hv => hv.1 b
  have hG : ContinuousOn (fun v : Bool → ℝ => N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false)) K :=
    (continuousOn_const.mul (hgK true)).add (continuousOn_const.mul (hgK false))
  have hI : ContinuousOn (fun v : Bool → ℝ => N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false) -
      (N.p0 * v true + (1 - N.p0) * v false)) K :=
    hG.sub ((continuousOn_const.mul (hev true)).add (continuousOn_const.mul (hev false)))
  have hc1 := hG.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Ici (a := (0 : ℝ)))
  have hcpt := hK.of_isClosed_subset
    (hI.mono (Set.inter_subset_left (t := _))|>.preimage_isClosed_of_isClosed hc1
      (isClosed_Ici (a := (0 : ℝ)))) (Set.inter_subset_left.trans Set.inter_subset_left)
  have hmem : ∀ w, N.LevelFeasible w → N.cost w ≤ N.cost v0 →
      (fun b : Bool => if b then w.hi else w.lo) ∈ (K ∩ (fun v : Bool → ℝ =>
        N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false)) ⁻¹' Set.Ici 0) ∩ (fun v : Bool → ℝ =>
        N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false) -
          (N.p0 * v true + (1 - N.p0) * v false)) ⁻¹' Set.Ici 0 := by
    intro w hw hc
    have g1 := mul_le_mul_of_nonneg_left (g_lt hw.1.1).le N.p1_pos.le
    have g2 := mul_le_mul_of_nonneg_left (g_lt hw.1.2).le hq.le
    have a1 := hw.2.1
    have a2 := hw.2.2
    simp only [Pair.map, Pair.mean] at a1 a2
    refine ⟨⟨⟨fun b => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · cases b
      · simpa using hw.1.2
      · simpa using hw.1.1
    · rw [hE]; simp only [ite_true, Bool.false_eq_true, ite_false]; linarith
    · rw [hE]; simpa [cost, Pair.map, Pair.mean] using hc
    · simpa using a2
    · simpa using a1
  obtain ⟨v, hv, hmin⟩ := hcpt.exists_isMinOn ⟨_, hmem v0 hv0 le_rfl⟩
    (((continuousOn_const.mul (hhK true)).add (continuousOn_const.mul (hhK false))).mono
      (Set.inter_subset_left.trans Set.inter_subset_left) :
      ContinuousOn (fun v : Bool → ℝ => N.p1 * N.U.h (v true) + (1 - N.p1) * N.U.h (v false)) _)
  obtain ⟨⟨⟨l, -, hc⟩, pc⟩, ic⟩ := hv
  refine ⟨⟨v true, v false⟩, ⟨⟨l _, l _⟩, sub_nonneg.1 ic, pc⟩, fun w hw => ?_⟩
  rcases le_total (N.cost w) (N.cost v0) with h | h
  · have := hmin (hmem w hw h)
    simpa [cost, Pair.map, Pair.mean] using this
  · rw [hE] at hc
    exact le_trans hc h

/-- **The slope of the incentive constraint** (p. 221). For `v̲ < v̄` concavity gives
`g'(v̄) ≤ g'(v̲)`. Where the curve `v̄ = c(v̲)` of binding incentive constraints is differentiable,
it increases if `(1 - π₀)/(1 - π₁) > g'(v̲)` and `g'(v̄) > π₀/π₁`. The book prints
`(1 - π₀)/(1 - π₁) > g'(v̄) > g'(v̲) > π₀/π₁`, which a concave `g` never satisfies. -/
theorem claim_5_slope {c : ℝ → ℝ} {c' x d1 d2 : ℝ} (hx : x ∈ N.U.levels) (hcx : c x ∈ N.U.levels)
    (hlt : x < c x) (hc : HasDerivAt c c' x) (h1 : HasDerivAt N.g d1 (c x))
    (h2 : HasDerivAt N.g d2 x)
    (hbind : ∀ᶠ y in nhds x, N.p1 * N.g (c y) + (1 - N.p1) * N.g y =
      N.p0 * c y + (1 - N.p0) * y) :
    d1 ≤ d2 ∧ c' * (N.p1 * d1 - N.p0) = 1 - N.p0 - (1 - N.p1) * d2 ∧
      (d2 < (1 - N.p0) / (1 - N.p1) → N.p0 / N.p1 < d1 → 0 < c') := by
  have hq := sub_pos.2 N.p1_lt
  have hL := ((h1.comp x hc).const_mul N.p1).add (h2.const_mul (1 - N.p1))
  have hR := (hc.const_mul N.p0).add ((hasDerivAt_id x).const_mul (1 - N.p0))
  have e : N.p1 * (d1 * c') + (1 - N.p1) * d2 = N.p0 * c' + (1 - N.p0) * 1 :=
    (hL.congr_of_eventuallyEq (Filter.EventuallyEq.symm hbind)).unique hR
  have e2 : c' * (N.p1 * d1 - N.p0) = 1 - N.p0 - (1 - N.p1) * d2 := by linarith
  refine ⟨?_, e2, fun a b => ?_⟩
  · have k1 := N.concave.le_slope_of_hasDerivAt hx hcx hlt h1
    have k2 := N.concave.slope_le_of_hasDerivAt hx hcx hlt h2
    exact k1.trans k2
  · rw [lt_div_iff₀ hq] at a
    rw [div_lt_iff₀ N.p1_pos] at b
    exact (pos_iff_pos_of_mul_pos (by rw [e2]; linarith)).2 (by linarith)

end NonSep

/-- The example `u₀(t) = log(1 + t)`, `u₁(t) = log(1 + t) - k/(1 + t)`: effort hurts a poor agent
more. Here `g(v) = v - k exp(-v)`. -/
noncomputable def logNonSep (p0 p1 k : ℝ) (h0 : 0 ≤ p0) (h01 : p0 < p1) (h1 : p1 < 1)
    (hk : 0 < k) : NonSep where
  p0 := p0
  p1 := p1
  U := logUtility
  u1 := fun t => Real.log (1 + t) - k / (1 + t)
  p0_nonneg := h0
  p0_lt := h01
  p1_lt := h1
  costly := fun t ht => by
    have : 0 < 1 + t := by have := Set.mem_Ioi.1 ht; linarith
    exact sub_lt_self _ (div_pos hk this)
  mono := fun s hs t ht hst => by
    have a : 0 < 1 + s := by have := Set.mem_Ioi.1 hs; linarith
    have h1 := Real.log_lt_log a (by linarith : 1 + s < 1 + t)
    have h2 := div_lt_div_of_pos_left hk a (by linarith : 1 + s < 1 + t)
    simp only; linarith
  concave := by
    have h : ConvexOn ℝ Set.univ fun v : ℝ => k * Real.exp (-v) := by
      refine ConvexOn.smul hk.le ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      rwa [show a • (-x) + b • (-y) = -(a • x + b • y) by simp only [smul_eq_mul]; ring] at this
    refine ((concaveOn_id convex_univ).sub h).congr fun v _ => ?_
    change v - k * Real.exp (-v) =
      Real.log (1 + (Real.exp v - 1)) - k / (1 + (Real.exp v - 1))
    rw [show 1 + (Real.exp v - 1) = Real.exp v by ring, Real.log_exp, Real.exp_neg]; rfl

theorem logNonSep_g {p0 p1 k : ℝ} (h0 : 0 ≤ p0) (h01 : p0 < p1) (h1 : p1 < 1) (hk : 0 < k)
    (v : ℝ) : (logNonSep p0 p1 k h0 h01 h1 hk).g v = v - k * Real.exp (-v) := by
  change Real.log (1 + (Real.exp v - 1)) - k / (1 + (Real.exp v - 1)) = _
  rw [show 1 + (Real.exp v - 1) = Real.exp v by ring, Real.log_exp, Real.exp_neg]; rfl

/-- **The participation constraint can be slack** (Laffont-Martimort, pp. 221-222; point `B` of
Figure 5.9), proved for `u₁(t) = log(1 + t) - k/(1 + t)`. For every `k` there is exactly one optimal
contract. If `π₀ > 0` and `k ≥ Δπ/(π₀ (1 - π₁))` the agent's expected utility there is strictly
positive: he keeps an ex ante rent although no limited liability protects him. -/
theorem claim_5_rent {p0 p1 k : ℝ} (h0 : 0 ≤ p0) (h01 : p0 < p1) (h1 : p1 < 1) (hk : 0 < k) :
    let N := logNonSep p0 p1 k h0 h01 h1 hk
    ∃ v, N.IsOptimal v ∧ (∀ w, N.IsOptimal w → w = v) ∧
      (0 < p0 → (p1 - p0) / (p0 * (1 - p1)) ≤ k → 0 < (v.map N.g).mean N.p1) := by
  intro N
  have hg : N.g = fun v => v - k * Real.exp (-v) := funext (logNonSep_g h0 h01 h1 hk)
  have hd := sub_pos.2 h01
  have hq := sub_pos.2 h1
  have hp1 : 0 < p1 := h0.trans_lt h01
  have hex : ∃ v, N.LevelFeasible v := by
    -- a bonus of one unit of utility on a high enough base
    set L := max 0 (Real.log (k / (p1 - p0))) with hL
    have hL0 : 0 ≤ L := le_max_left _ _
    have h3 : k * Real.exp (-L) ≤ p1 - p0 := by
      have h4 : k / (p1 - p0) ≤ Real.exp L :=
        (Real.log_le_iff_le_exp (div_pos hk hd)).1 (le_max_right _ _)
      rw [div_le_iff₀ hd] at h4
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]; linarith
    have h5 : k * Real.exp (-(L + 1)) ≤ k * Real.exp (-L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hk.le
    have h6 := mul_le_mul_of_nonneg_left h5 hp1.le
    have h7 : p0 * (L + 1) + (1 - p0) * L ≤ p1 * ((L + 1) - k * Real.exp (-(L + 1))) +
        (1 - p1) * (L - k * Real.exp (-L)) := by linarith
    refine ⟨⟨L + 1, L⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_, ?_⟩
    · rw [hg]; exact h7
    · rw [hg]
      change 0 ≤ p1 * ((L + 1) - k * Real.exp (-(L + 1))) + (1 - p1) * (L - k * Real.exp (-L))
      linarith
  have hgc : ContinuousOn N.g N.U.levels := by
    rw [hg]
    exact (continuous_id.sub (continuous_const.mul
      (Real.continuous_exp.comp continuous_neg))).continuousOn
  obtain ⟨v, hv, huniq, hlt, hic⟩ :=
    NonSep.claim_5_optimum (N := N) logUtility_riskAverse logUtility_closed hgc hex
  refine ⟨v, hv, huniq, fun hp hkl => lt_of_le_of_ne hv.1.2.2 fun hzero => ?_⟩
  rw [← hzero] at hic
  rw [hg] at hzero
  have e1 : p0 * v.hi + (1 - p0) * v.lo = 0 := hic
  have e2 : 0 = p1 * (v.hi - k * Real.exp (-v.hi)) + (1 - p1) * (v.lo - k * Real.exp (-v.lo)) :=
    hzero
  set x := v.hi - v.lo with hx
  have hx0 : 0 < x := sub_pos.2 hlt
  have e3 : v.lo = -(p0 * x) := by rw [hx]; linarith
  have e4 : v.hi = (1 - p0) * x := by rw [hx]; linarith
  have h2 : 0 < p1 * (k * Real.exp (-v.hi)) := by positivity
  have h3 : (1 - p1) * k * Real.exp (p0 * x) < (p1 - p0) * x := by
    have e5 : Real.exp (-v.lo) = Real.exp (p0 * x) := by rw [e3, neg_neg]
    rw [e5] at e2
    have e6 : p1 * v.hi + (1 - p1) * v.lo = (p1 - p0) * x := by rw [e3, e4]; ring
    linarith
  have h4 := Real.add_one_le_exp (p0 * x)
  rw [div_le_iff₀ (mul_pos hp hq)] at hkl
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hq hk).le
  have h6 := mul_le_mul_of_nonneg_right hkl hx0.le
  have h7 := mul_pos hq hk
  linarith

/-- **The separable benchmark** (Figure 5.8): for `u₁ = u₀ - ψ` the problem is that of Chapter 4,
and at the optimum the participation constraint binds. -/
theorem claim_5_separable {N : NonSep} (B : Binary) (h0 : N.p0 = B.p0) (h1 : N.p1 = B.p1)
    (hu : ∀ t ∈ N.U.transfers, N.u1 t = N.U.u t - B.psi) (hU : N.U.RiskAverse)
    (hb : (B.binding 0).InSet N.U.levels) :
    (∀ v, N.LevelFeasible v ↔ B.LevelFeasible N.U 0 v) ∧ N.IsOptimal (B.binding 0) ∧
      (∀ v, N.IsOptimal v → v = B.binding 0) ∧
      ((B.binding 0).map N.g).mean N.p1 = 0 := by
  have hg : ∀ v ∈ N.U.levels, N.g v = v - B.psi := fun v hv => by
    unfold NonSep.g; rw [hu _ (N.U.h_mem _ hv), N.U.u_h _ hv]
  have hm : ∀ v : Pair, v.InSet N.U.levels → (v.map N.g).mean N.p1 = v.mean B.p1 - B.psi :=
    fun v hv => by
      simp only [Pair.map, Pair.mean, hg _ hv.1, hg _ hv.2, h1]; ring
  have hiff : ∀ v, N.LevelFeasible v ↔ B.LevelFeasible N.U 0 v := fun v => by
    refine and_congr_right fun hv => ?_
    rw [hm v hv, h0]
  have hc : ∀ v, N.cost v = (v.map N.U.h).mean B.p1 := fun v => by unfold NonSep.cost; rw [h1]
  have hopt : N.IsOptimal (B.binding 0) := ⟨(hiff _).2 (Binary.binding_levelFeasible hb),
    fun w hw => by rw [hc, hc]; exact (Binary.binding_cheapest hb ((hiff w).1 hw)).1⟩
  refine ⟨hiff, hopt, fun v hv => ?_, ?_⟩
  · have := hv.2 _ hopt.1
    rw [hc, hc] at this
    exact (Binary.binding_cheapest hb ((hiff v).1 hv.1)).2 hU this
  · rw [hm _ hb]; exact (B.binding_constraints 0).2

/-- An instance of the separable benchmark: `u₀(t) = log(1 + t)` and `u₁ = u₀ - ψ`. -/
noncomputable def sepNonSep (B : Binary) : NonSep where
  p0 := B.p0
  p1 := B.p1
  U := logUtility
  u1 := fun t => logUtility.u t - B.psi
  p0_nonneg := B.p0_nonneg
  p0_lt := B.p0_lt_p1
  p1_lt := B.p1_lt_one
  costly := fun _ _ => sub_lt_self _ B.psi_pos
  mono := fun _ hs _ ht h => sub_lt_sub_right (logUtility.u_strictMono hs ht h) _
  concave := by
    refine ((concaveOn_id convex_univ).sub (convexOn_const B.psi convex_univ)).congr fun v _ => ?_
    change v - B.psi = logUtility.u (logUtility.h v) - B.psi
    rw [logUtility.u_h v (Set.mem_univ _)]

theorem claim_5_separable_instance (B : Binary) :
    ((B.binding 0).map (sepNonSep B).g).mean (sepNonSep B).p1 = 0 :=
  (claim_5_separable (N := sepNonSep B) B rfl rfl (fun _ _ => rfl) logUtility_riskAverse
    ⟨Set.mem_univ _, Set.mem_univ _⟩).2.2.2

end Incentives.MoralHazardConstraints
