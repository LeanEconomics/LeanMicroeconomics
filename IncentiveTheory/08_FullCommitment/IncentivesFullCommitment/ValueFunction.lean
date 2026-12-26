/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.Bellman
import IncentivesFullCommitment.EffortChoice
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The value function of the infinitely repeated relationship

Laffont and Martimort, pp. 313-315 and footnote 12: the sequence problem has a recursive structure
with the promised utility as the only state variable. The available utility levels form a compact
interval, the boundedness that footnote 12 requires, and `h` is any continuous convex cost.

* `Delivers`, `promises`, `minCost`: the contracts that induce high effort and give exactly `U`, the
  possible promises, and the least cost of a promise.
* `exists_least`: an optimal contract exists (compactness of the set of contracts).
* `minCost_bellman`, `minCost_attains`: the dynamic program (8.57)-(8.58), proved.
* `claim_8_markov_general`: after every history the optimal contract is the optimal contract for the
  promise made; it is unique, so the promise summarises the history.
* `equation_8_59_8_66_general`: the conditions of the book for the true value function.
* `claim_8_participation_binds`: a binding participation constraint.
* `equation_8_59_8_66_instance`: a compact quadratic example in which all hypotheses hold.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-! ### Discounted sums -/

theorem disc_continuousOn {X : Type} [TopologicalSpace X] {K : Set X} {F : X → List Bool → ℝ}
    {δ A : ℝ} {p : List Bool → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p)
    (hF : ∀ k, ContinuousOn (fun x => F x k) K) (hA : ∀ x ∈ K, ∀ k, |F x k| ≤ A) :
    ContinuousOn (fun x => disc δ p (F x)) K := by
  have hc : ∀ n p (G : X → List Bool → ℝ), (∀ k, ContinuousOn (fun x => G x k) K) →
      ContinuousOn (fun x => expect n p (G x)) K := by
    intro n
    induction n with
    | zero => intro p G hG; exact hG []
    | succ n ih =>
      intro p G hG
      exact (continuousOn_const.mul (ih (after true p) (fun x => after true (G x))
        fun k => hG (true :: k))).add (continuousOn_const.mul (ih (after false p)
          (fun x => after false (G x)) fun k => hG (false :: k)))
  refine continuousOn_tsum (u := fun n => δ ^ n * A)
    (fun n => continuousOn_const.mul (hc n p F hF))
    ((summable_geometric_of_lt_one h0 h1).mul_right A) fun n x hx => ?_
  refine (abs_term_le h0 hp n _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 n))
  have := expect_mono hp n (f := fun k => |F x k|) (g := fun _ => A) (hA x hx)
  rwa [expect_const] at this

/-- A nonnegative function that is positive after one history has a positive discounted sum. -/
theorem disc_pos {δ : ℝ} (h0 : 0 < δ) (k : List Bool) : ∀ {p f : List Bool → ℝ},
    (∀ j, 0 < p j ∧ p j < 1) → Abs δ p f → (∀ j, 0 ≤ f j) → 0 < f k → 0 < disc δ p f := by
  induction k with
  | nil =>
    intro p f hp hf hn hk
    have hp' : IsProb p := fun j => ⟨(hp j).1.le, (hp j).2.le⟩
    rw [disc_succ h0 hp' hf]
    have k1 := disc_nonneg h0.le (hp'.after true) (f := after true f) fun j => hn _
    have k2 := disc_nonneg h0.le (hp'.after false) (f := after false f) fun j => hn _
    exact add_pos_of_pos_of_nonneg hk (mul_nonneg h0.le (add_nonneg (mul_nonneg (hp []).1.le k1)
      (mul_nonneg (sub_pos.2 (hp []).2).le k2)))
  | cons b k ih =>
    intro p f hp hf hn hk
    have hp' : IsProb p := fun j => ⟨(hp j).1.le, (hp j).2.le⟩
    rw [disc_succ h0 hp' hf]
    have k1 := disc_nonneg h0.le (hp'.after true) (f := after true f) fun j => hn _
    have k2 := disc_nonneg h0.le (hp'.after false) (f := after false f) fun j => hn _
    refine add_pos_of_nonneg_of_pos (hn []) (mul_pos h0 ?_)
    cases b
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hp []).1.le k1) (mul_pos (sub_pos.2 (hp []).2)
        (ih (fun j => hp _) (hf.after_false h0 hp' (hp []).2) (fun j => hn _) hk))
    · exact add_pos_of_pos_of_nonneg (mul_pos (hp []).1
        (ih (fun j => hp _) (hf.after_true h0 hp' (hp []).1) (fun j => hn _) hk))
          (mul_nonneg (sub_pos.2 (hp []).2).le k2)

namespace LongRun

/-- The contract `v` uses available levels, induces high effort in every period against all
strategies, has a well-defined cost and gives the agent exactly `U`. -/
def Delivers (M : LongRun) (U : ℝ) (v : Contract) : Prop :=
  (∀ k, (v k).InSet M.levels) ∧ M.Implements v always ∧ Abs M.δ (M.pr always) (M.pay v always) ∧
    M.value v always = U

/-- The utilities that some contract delivers. -/
def promises (M : LongRun) : Set ℝ := {U | ∃ v, M.Delivers U v}

/-- The least cost of delivering `U`; the book's value function is the expected discounted returns
minus this cost. -/
noncomputable def minCost (M : LongRun) (U : ℝ) : ℝ :=
  sInf ((fun v => M.cost v always) '' {v | M.Delivers U v})

/-- `v` delivers `U` at the least cost. -/
def IsLeastCost (M : LongRun) (U : ℝ) (v : Contract) : Prop :=
  M.Delivers U v ∧ ∀ w, M.Delivers U w → M.cost v always ≤ M.cost w always

variable {M : LongRun} {a b U : ℝ} {v w : Contract}

theorem IsLeastCost.cost_eq (h : M.IsLeastCost U v) : M.minCost U = M.cost v always :=
  IsLeast.csInf_eq ⟨⟨v, h.1, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact h.2 w hw⟩

/-- With bounded levels all utilities and costs are well defined, with uniform bounds. -/
theorem flow_pay_bounded (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) :
    ∃ A, ∀ v : Contract, (∀ k, (v k).InSet M.levels) → ∀ e k,
      |M.flow v e k| ≤ A ∧ |M.pay v e k| ≤ A := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL ▸ hh)
  have hmix : ∀ {q x y D : ℝ}, 0 ≤ q ∧ q ≤ 1 → |x| ≤ D → |y| ≤ D → |q * x + (1 - q) * y| ≤ D := by
    intro q x y D hq hx hy
    have a1 := abs_le.1 hx
    have a2 := abs_le.1 hy
    have := mul_le_mul_of_nonneg_left a1.1 hq.1
    have := mul_le_mul_of_nonneg_left a1.2 hq.1
    have := mul_le_mul_of_nonneg_left a2.1 (sub_nonneg.2 hq.2)
    have := mul_le_mul_of_nonneg_left a2.2 (sub_nonneg.2 hq.2)
    rw [abs_le]; constructor <;> linarith
  refine ⟨max (max |a| |b| + M.B.psi) C, fun v hv e k => ⟨?_, ?_⟩⟩
  · have hv' := hv k
    rw [hL] at hv'
    have k1 := hmix (M.pr_isProb e k) (abs_le_max_abs_abs hv'.1.1 hv'.1.2)
      (abs_le_max_abs_abs hv'.2.1 hv'.2.2)
    refine le_trans ?_ (le_max_left _ _)
    refine (abs_sub _ _).trans (add_le_add k1 ?_)
    have := M.B.psi_pos
    cases e k <;> simp [Binary.disutility, abs_of_pos this, this.le]
  · have hv' := hv k
    rw [hL] at hv'
    exact (hmix (M.pr_isProb e k) (hC _ hv'.1) (hC _ hv'.2)).trans (le_max_right _ _)

theorem abs_flow (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (hv : ∀ k, (v k).InSet M.levels) (e : Effort) :
    Abs M.δ (M.pr e) (M.flow v e) ∧ Abs M.δ (M.pr e) (M.pay v e) := by
  obtain ⟨A, hA⟩ := flow_pay_bounded hL hh
  exact ⟨abs_of_linear (b := 0) M.δ_pos.le M.δ_lt_one (pr_isProb e) fun k => by
      rw [zero_mul, add_zero]; exact (hA v hv e k).1,
    abs_of_linear (b := 0) M.δ_pos.le M.δ_lt_one (pr_isProb e) fun k => by
      rw [zero_mul, add_zero]; exact (hA v hv e k).2⟩

/-- **Existence of an optimal contract** (Laffont-Martimort, footnote 12): with a compact interval
of levels, every possible promise is delivered at a least cost. -/
theorem exists_least (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (hU : U ∈ M.promises) : ∃ v, M.IsLeastCost U v := by
  let toC : (List Bool → ℝ × ℝ) → Contract := fun f k => ⟨(f k).1, (f k).2⟩
  let K : Set (List Bool → ℝ × ℝ) := Set.pi Set.univ fun _ => M.levels ×ˢ M.levels
  have hKc : IsCompact K := by
    refine isCompact_univ_pi fun _ => ?_
    rw [hL]; exact isCompact_Icc.prod isCompact_Icc
  have hKi : ∀ f, f ∈ K ↔ ∀ k, (toC f k).InSet M.levels := fun f =>
    ⟨fun h k => h k (Set.mem_univ k), fun h k _ => h k⟩
  obtain ⟨A, hA⟩ := flow_pay_bounded hL hh
  have c1 : ∀ k : List Bool, Continuous fun f : List Bool → ℝ × ℝ => (f k).1 := fun k =>
    continuous_fst.comp (continuous_apply k)
  have c2 : ∀ k : List Bool, Continuous fun f : List Bool → ℝ × ℝ => (f k).2 := fun k =>
    continuous_snd.comp (continuous_apply k)
  have hval : ∀ e, ContinuousOn (fun f => M.value (toC f) e) K := fun e =>
    disc_continuousOn (F := fun f => M.flow (toC f) e) M.δ_pos.le M.δ_lt_one (pr_isProb e)
      (fun k => (((continuous_const.mul (c1 k)).add (continuous_const.mul (c2 k))).sub
        continuous_const).continuousOn) fun f hf k => (hA _ ((hKi f).1 hf) e k).1
  have hcost : ContinuousOn (fun f => M.cost (toC f) always) K :=
    disc_continuousOn (F := fun f => M.pay (toC f) always) M.δ_pos.le M.δ_lt_one (pr_isProb _)
      (fun k => (continuousOn_const.mul (hh.comp (c1 k).continuousOn fun f hf =>
        ((hKi f).1 hf k).1)).add (continuousOn_const.mul (hh.comp (c2 k).continuousOn fun f hf =>
          ((hKi f).1 hf k).2))) fun f hf k => (hA _ ((hKi f).1 hf) always k).2
  let T : Set (List Bool → ℝ × ℝ) := (⋂ e, {f ∈ K | M.value (toC f) e ≤ M.value (toC f) always}) ∩
    {f ∈ K | M.value (toC f) always = U}
  have hTcl : IsClosed T := by
    refine (isClosed_iInter fun e => hKc.isClosed.isClosed_le (hval e) (hval always)).inter ?_
    exact (hval always).preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton
  have hT : IsCompact T := hKc.of_isClosed_subset hTcl fun f hf => hf.2.1
  have hTi : ∀ f, f ∈ T ↔ M.Delivers U (toC f) := by
    intro f
    constructor
    · intro hf
      have hl := (hKi f).1 hf.2.1
      exact ⟨hl, ⟨(abs_flow hL hh hl _).1, fun e _ => (Set.mem_iInter.1 hf.1 e).2⟩,
        (abs_flow hL hh hl _).2, hf.2.2⟩
    · intro hf
      have hK := (hKi f).2 hf.1
      exact ⟨Set.mem_iInter.2 fun e => ⟨hK, hf.2.1.2 e (abs_flow hL hh hf.1 e).1⟩, hK, hf.2.2.2⟩
  obtain ⟨v0, hv0⟩ := hU
  have hne : T.Nonempty := ⟨fun k => ((v0 k).hi, (v0 k).lo), (hTi _).2 hv0⟩
  obtain ⟨f, hf, hmin⟩ := hT.exists_isMinOn hne (hcost.mono fun f hf => hf.2.1)
  exact ⟨toC f, (hTi f).1 hf, fun w hw =>
    hmin (a := fun k => ((w k).hi, (w k).lo)) ((hTi _).2 hw)⟩

/-- Joining first levels and two contracts that respect the incentive constraint (8.57). -/
theorem delivers_glue {x : Pair} {YH YL : ℝ} (hx : x.InSet M.levels)
    (hic : M.B.psi / M.B.dp ≤ (x.hi + M.δ * YH) - (x.lo + M.δ * YL)) (h1 : M.Delivers YH v)
    (h2 : M.Delivers YL w) : M.Delivers (M.choiceValue x YH YL) (glue x v w) ∧
      M.cost (glue x v w) always = (x.map M.h).mean M.B.p1 +
        M.δ * (M.B.p1 * M.cost v always + (1 - M.B.p1) * M.cost w always) := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  have hg : glue true always always = always := by
    funext k; rcases k with _ | ⟨_ | _, k⟩ <;> rfl
  have hd := M.B.dp_pos
  rw [div_le_iff₀ hd] at hic
  obtain ⟨c1, c2⟩ := implements_glue (M := M) (x := x) (b := true) a2 b2 (fun b' => by
    rw [a4, b4]
    cases b' <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte,
      Pair.mean, le_refl]
    simp only [Binary.dp] at hic
    linarith)
  obtain ⟨d1, -⟩ := profit_glue (M := M) (x := x) (b := true) a3 b3 ⟨0, 0⟩
  rw [hg] at c1 c2 d1
  refine ⟨⟨fun k => ?_, c1, d1, ?_⟩, (cost_always d1).2.2⟩
  · rcases k with _ | ⟨_ | _, k⟩
    · exact hx
    · exact b1 k
    · exact a1 k
  · rw [c2, a4, b4]
    simp only [Binary.prob, Binary.disutility, ↓reduceIte, Pair.mean, choiceValue]; ring

/-- The continuation of a contract that delivers `U` delivers the utility that it promises. -/
theorem Delivers.next (h : M.Delivers U v) (c : Bool) :
    M.Delivers (M.promised v [c]) (after c v) := by
  refine ⟨fun k => h.1 _, h.2.1.next c, ?_, rfl⟩
  have := cost_always h.2.2.1
  cases c
  · exact this.2.1
  · exact this.1

theorem Delivers.choice (h : M.Delivers U v) :
    M.Choice M.promises (v []) (M.promised v [true]) (M.promised v [false]) ∧
      M.choiceValue (v []) (M.promised v [true]) (M.promised v [false]) = U := by
  refine ⟨⟨h.1 [], ⟨⟨_, h.next true⟩, ⟨_, h.next false⟩⟩, equation_8_57 h.2.1 []⟩, ?_⟩
  rw [← h.2.2.2]
  exact (promised_eq h.2.1.1 []).symm

/-- **The dynamic program** (8.57)-(8.58) (Laffont-Martimort, p. 314), first half: the least cost of
a promise is at most the cost of every choice of current levels and promises that satisfies (8.57).
-/
theorem minCost_bellman (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) :
    M.BellmanBound M.promises M.minCost := by
  rintro x YH YL ⟨hx, ⟨h1, h2⟩, hic⟩
  obtain ⟨v, hv⟩ := exists_least hL hh h1
  obtain ⟨w, hw⟩ := exists_least hL hh h2
  obtain ⟨hd, hc⟩ := delivers_glue hx hic hv.1 hw.1
  obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, hd⟩
  refine ⟨⟨_, hd⟩, ?_⟩
  rw [hz.cost_eq]
  refine (hz.2 _ hd).trans (le_of_eq ?_)
  rw [hc, choiceCost, hv.cost_eq, hw.cost_eq]

/-- **The dynamic program**, second half: an optimal contract attains the least cost with its first
levels and promises, and its continuations deliver their promises at the least cost. -/
theorem minCost_attains (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (h : M.IsLeastCost U v) :
    M.Attains M.promises M.minCost U (v []) (M.promised v [true]) (M.promised v [false]) ∧
      ∀ c, M.IsLeastCost (M.promised v [c]) (after c v) := by
  obtain ⟨k1, k2⟩ := h.1.choice
  have hb := (minCost_bellman hL hh _ _ _ k1).2
  rw [k2] at hb
  obtain ⟨z1, hz1⟩ := exists_least hL hh k1.2.1.1
  obtain ⟨z2, hz2⟩ := exists_least hL hh k1.2.1.2
  have c1 := hz1.2 _ (h.1.next true)
  have c2 := hz2.2 _ (h.1.next false)
  have hc := (cost_always h.1.2.2.1).2.2
  have hp := mul_pos M.δ_pos M.B.p1_pos
  have hq := mul_pos M.δ_pos (sub_pos.2 M.B.p1_lt_one)
  have m1 := mul_le_mul_of_nonneg_left c1 hp.le
  have m2 := mul_le_mul_of_nonneg_left c2 hq.le
  rw [h.cost_eq, choiceCost, hz1.cost_eq, hz2.cost_eq] at hb
  refine ⟨⟨k1, k2, ?_⟩, fun c => ?_⟩
  · rw [h.cost_eq, choiceCost, hz1.cost_eq, hz2.cost_eq]
    linarith
  · refine ⟨h.1.next c, fun w hw => ?_⟩
    cases c
    · refine le_trans (le_of_mul_le_mul_left ?_ hq) (hz2.2 w hw)
      linarith
    · refine le_trans (le_of_mul_le_mul_left ?_ hp) (hz1.2 w hw)
      linarith

/-- The mixture of two contracts, level by level. -/
def mix (s t : ℝ) (v w : Contract) : Contract := fun k =>
  ⟨s * (v k).hi + t * (w k).hi, s * (v k).lo + t * (w k).lo⟩

/-- A mixture of contracts delivers the mixture of the promises, at a cost not above the mixture of
the costs, and strictly below it if `h` is strictly convex and the contracts differ. -/
theorem delivers_mix (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) {U1 U2 s t : ℝ}
    (h1 : M.Delivers U1 v) (h2 : M.Delivers U2 w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    M.Delivers (s * U1 + t * U2) (mix s t v w) ∧
      M.cost (mix s t v w) always ≤ s * M.cost v always + t * M.cost w always ∧
      (StrictConvexOn ℝ M.levels M.h → 0 < s → 0 < t → v ≠ w →
        M.cost (mix s t v w) always < s * M.cost v always + t * M.cost w always) := by
  have hl : ∀ k, (mix s t v w k).InSet M.levels := fun k =>
    ⟨M.h_convex.1 (h1.1 k).1 (h2.1 k).1 hs ht hst, M.h_convex.1 (h1.1 k).2 (h2.1 k).2 hs ht hst⟩
  have hδ := M.δ_pos.le
  have hval : ∀ e, M.value (mix s t v w) e = s * M.value v e + t * M.value w e := by
    intro e
    have f1 := (abs_flow hL hh h1.1 e).1
    have f2 := (abs_flow hL hh h2.1 e).1
    unfold value
    rw [← disc_const_mul, ← disc_const_mul,
      ← disc_add hδ (pr_isProb e) (f1.const_mul s) (f2.const_mul t)]
    congr 1
    funext k
    have ht' : t = 1 - s := by linarith
    simp only [flow, mix, Pair.mean, ht']; ring
  have hd : M.Delivers (s * U1 + t * U2) (mix s t v w) := by
    refine ⟨hl, ⟨(abs_flow hL hh hl _).1, fun e _ => ?_⟩, (abs_flow hL hh hl _).2, ?_⟩
    · rw [hval, hval]
      exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.1.2 e (abs_flow hL hh h1.1 e).1) hs)
        (mul_le_mul_of_nonneg_left (h2.2.1.2 e (abs_flow hL hh h2.1 e).1) ht)
    · rw [hval, h1.2.2.2, h2.2.2.2]
  have hp := M.B.p1_pos
  have hq := sub_pos.2 M.B.p1_lt_one
  -- the difference of the payments, period by period
  let g : List Bool → ℝ := fun k => (s * M.pay v always k + t * M.pay w always k) -
    M.pay (mix s t v w) always k
  have hsum := (h1.2.2.1.const_mul s).add hδ (pr_isProb _) (h2.2.2.1.const_mul t)
  have hgA : Abs M.δ (M.pr always) g := hsum.sub hδ (pr_isProb _) hd.2.2.1
  have hgv : disc M.δ (M.pr always) g = s * M.cost v always + t * M.cost w always -
      M.cost (mix s t v w) always := by
    have := disc_sub hδ (pr_isProb _) hsum hd.2.2.1
    rw [disc_add hδ (pr_isProb _) (h1.2.2.1.const_mul s) (h2.2.2.1.const_mul t), disc_const_mul,
      disc_const_mul] at this
    exact this
  have hge : ∀ k, g k = M.B.p1 * (s * M.h (v k).hi + t * M.h (w k).hi -
        M.h (s * (v k).hi + t * (w k).hi)) +
      (1 - M.B.p1) * (s * M.h (v k).lo + t * M.h (w k).lo - M.h (s * (v k).lo + t * (w k).lo)) := by
    intro k
    simp only [g, pay_always, mix, Pair.mean, Pair.map]; ring
  have hcv : ∀ {y z}, y ∈ M.levels → z ∈ M.levels →
      0 ≤ s * M.h y + t * M.h z - M.h (s * y + t * z) := fun hy hz =>
    sub_nonneg.2 (M.h_convex.2 hy hz hs ht hst)
  have hgn : ∀ k, 0 ≤ g k := fun k => by
    rw [hge]
    exact add_nonneg (mul_nonneg hp.le (hcv (h1.1 k).1 (h2.1 k).1))
      (mul_nonneg hq.le (hcv (h1.1 k).2 (h2.1 k).2))
  refine ⟨hd, ?_, fun hsc hs' ht' hne => ?_⟩
  · have := disc_nonneg hδ (pr_isProb (M := M) always) hgn
    linarith
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hcs : ∀ {y z}, y ∈ M.levels → z ∈ M.levels → y ≠ z →
        0 < s * M.h y + t * M.h z - M.h (s * y + t * z) := fun hy hz hyz =>
      sub_pos.2 (hsc.2 hy hz hyz hs' ht' hst)
    have hpos : 0 < g k := by
      rw [hge]
      by_cases h3 : (v k).hi = (w k).hi
      · have h4 : (v k).lo ≠ (w k).lo := fun h4 => hk (Pair.ext h3 h4)
        exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (hcv (h1.1 k).1 (h2.1 k).1))
          (mul_pos hq (hcs (h1.1 k).2 (h2.1 k).2 h4))
      · exact add_pos_of_pos_of_nonneg (mul_pos hp (hcs (h1.1 k).1 (h2.1 k).1 h3))
          (mul_nonneg hq.le (hcv (h1.1 k).2 (h2.1 k).2))
    have := disc_pos M.δ_pos k pr_always_mem hgA hgn hpos
    linarith

/-- **The value function is concave** (Laffont-Martimort, p. 315: "using that `V` is concave"): the
set of possible promises is convex, the least cost is convex, and strictly convex when `h` is. -/
theorem claim_8_value_concave (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) :
    ConvexOn ℝ M.promises M.minCost ∧
      (StrictConvexOn ℝ M.levels M.h → StrictConvexOn ℝ M.promises M.minCost) := by
  have hconv : Convex ℝ M.promises := by
    rintro x ⟨v, hv⟩ y ⟨w, hw⟩ s t hs ht hst
    exact ⟨_, (delivers_mix hL hh hv hw hs ht hst).1⟩
  refine ⟨⟨hconv, fun x hx y hy s t hs ht hst => ?_⟩,
    fun hsc => ⟨hconv, fun x hx y hy hxy s t hs ht hst => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_least hL hh hx
    obtain ⟨w, hw⟩ := exists_least hL hh hy
    obtain ⟨m1, m2, -⟩ := delivers_mix hL hh hv.1 hw.1 hs ht hst
    obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, m1⟩
    simp only [smul_eq_mul]
    rw [hz.cost_eq, hv.cost_eq, hw.cost_eq]
    exact (hz.2 _ m1).trans m2
  · obtain ⟨v, hv⟩ := exists_least hL hh hx
    obtain ⟨w, hw⟩ := exists_least hL hh hy
    obtain ⟨m1, -, m3⟩ := delivers_mix hL hh hv.1 hw.1 hs.le ht.le hst
    obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, m1⟩
    simp only [smul_eq_mul]
    rw [hz.cost_eq, hv.cost_eq, hw.cost_eq]
    refine (hz.2 _ m1).trans_lt (m3 hsc hs ht fun e => hxy ?_)
    rw [← hv.1.2.2.2, ← hw.1.2.2.2, e]

/-- **The Markov property** (Laffont-Martimort, p. 314 and p. 317: the promise "summarizes the whole
history"). The least-cost contract is unique, and after every history its continuation is the
least-cost contract for the utility promised there; so two histories with the same promise have the
same continuation. -/
theorem claim_8_markov_general (hL : M.levels = Set.Icc a b) (hh : StrictConvexOn ℝ M.levels M.h)
    (hc : ContinuousOn M.h M.levels) (h : M.IsLeastCost U v) :
    (∀ w, M.IsLeastCost U w → w = v) ∧ (∀ k, M.IsLeastCost (M.promised v k) (from' k v)) ∧
      ∀ j k, M.promised v j = M.promised v k → from' j v = from' k v := by
  have huniq : ∀ {U v w}, M.IsLeastCost U v → M.IsLeastCost U w → w = v := by
    intro U v w h1 h2
    by_contra hne
    obtain ⟨m1, -, m3⟩ := delivers_mix hL hc h2.1 h1.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have m4 := m3 hh (by norm_num) (by norm_num) hne
    rw [show 1 / 2 * U + 1 / 2 * U = U by ring] at m1
    have := h1.2 _ m1
    have := h2.2 _ m1
    linarith
  have hlater : ∀ (k : List Bool) {U v}, M.IsLeastCost U v →
      M.IsLeastCost (M.promised v k) (from' k v) := by
    intro k
    induction k with
    | nil =>
      intro U v hv
      have e : M.promised v [] = U := hv.1.2.2.2
      rw [e]; exact hv
    | cons c k ih => intro U v hv; exact ih ((minCost_attains hL hc hv).2 c)
  refine ⟨fun w hw => huniq h hw, fun k => hlater k h, fun j k hjk => ?_⟩
  have h1 := hlater j h
  rw [hjk] at h1
  exact huniq (hlater k h) h1

/-- **(8.59)-(8.66) for the true value function** (Laffont-Martimort, pp. 314-315). The levels form
a compact interval and `h` is continuous, strictly convex and differentiable. If the least-cost
contract `v` for `U` has interior levels in the first period and after each first output, then the
least cost is differentiable at the three promises and all the conditions of `equation_8_59_8_66`
hold; in particular the marginal value is a martingale, the incentive constraint binds, and success
is rewarded both now and in the future. -/
theorem equation_8_59_8_66_general (hL : M.levels = Set.Icc a b)
    (hh : StrictConvexOn ℝ M.levels M.h) (hc : ContinuousOn M.h M.levels) {dh : ℝ → ℝ}
    (hd : ∀ y ∈ interior M.levels, HasDerivAt M.h (dh y) y) (h : M.IsLeastCost U v)
    (i0 : (v []).InSet (interior M.levels)) (i1 : (v [true]).InSet (interior M.levels))
    (i2 : (v [false]).InSet (interior M.levels)) :
    let p := M.B.p1
    let lam := p * (1 - p) * (dh (v []).hi - dh (v []).lo)
    let mu := ((v []).map dh).mean p
    ∃ dH dL, (HasDerivAt M.minCost mu U ∧ HasDerivAt M.minCost dH (M.promised v [true]) ∧
        HasDerivAt M.minCost dL (M.promised v [false])) ∧
      (0 < lam ∧ ((∀ y ∈ interior M.levels, 0 < dh y) → 0 < mu)) ∧
      (p * dH = lam + p * mu ∧ (1 - p) * dL = -lam + (1 - p) * mu) ∧
      (p * dh (v []).hi = lam + p * mu ∧ (1 - p) * dh (v []).lo = -lam + (1 - p) * mu) ∧
      mu = p * dH + (1 - p) * dL ∧ lam = p * (1 - p) * (dH - dL) ∧
      ((v []).hi + M.δ * M.promised v [true]) - ((v []).lo + M.δ * M.promised v [false]) =
        M.B.psi / M.B.dp ∧ (v []).lo < (v []).hi ∧ M.promised v [false] < M.promised v [true] := by
  obtain ⟨h1, h2⟩ := minCost_attains hL hc h
  exact equation_8_59_8_66 hh hd ((claim_8_value_concave hL hc).2 hh) (minCost_bellman hL hc) h1 i0
    (minCost_attains hL hc (h2 true)).1 i1 (minCost_attains hL hc (h2 false)).1 i2

/-- **The participation constraint binds** (Laffont-Martimort, p. 314). If the least cost increases
at `U`, which is `μ > 0` in the conditions above, the principal's problem with the promise "at least
`U`" has as solutions exactly the least-cost contracts that give `U`. -/
theorem claim_8_participation_binds (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (hU : U ∈ M.promises) {d : ℝ} (hd : HasDerivAt M.minCost d U) (hd0 : 0 < d) (S : Pair) :
    M.IsOptimal S U v ↔ M.IsLeastCost U v := by
  have hline := line_le (claim_8_value_concave hL hh).1 hU hd
  have hdel : ∀ {w}, M.Feasible U w always → M.Delivers (M.value w always) w := fun hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, rfl⟩
  have hlow : ∀ {w}, M.Feasible U w always →
      M.minCost U + d * (M.value w always - U) ≤ M.cost w always := by
    intro w hw
    obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, hdel hw⟩
    have := hline _ ⟨_, hdel hw⟩
    rw [hz.cost_eq] at this
    exact this.trans (hz.2 _ (hdel hw))
  rw [isOptimal_iff_cost]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz⟩ := exists_least hL hh hU
    have k1 := h2 z ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2.ge⟩
    have k2 := hlow h1
    rw [hz.cost_eq] at k2
    have k3 : M.value v always = U := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) h1.2.2.2
      have := mul_pos hd0 (sub_pos.2 hlt)
      linarith
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, k3⟩, fun w hw => k1.trans (hz.2 w hw)⟩
  · intro h
    refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.ge⟩, fun w hw => ?_⟩
    have k1 := hlow hw
    rw [h.cost_eq] at k1
    have := mul_nonneg hd0.le (sub_nonneg.2 hw.2.2.2)
    linarith

/-- **An instance with compact levels.** For the quadratic cost on the levels `[-R, R]` with `R`
large, the promise zero is possible, and its least-cost contract has interior levels in the first
two periods: all hypotheses of `equation_8_59_8_66_general` hold. -/
theorem equation_8_59_8_66_instance (B : Binary) {r δ : ℝ} (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ R, 0 < R ∧ ∃ hc : ConvexOn ℝ (Set.Icc (-R) R) (fun u : ℝ => u + r * u ^ 2 / 2),
      ∃ v, (longRun B (fun u : ℝ => u + r * u ^ 2 / 2) (Set.Icc (-R) R) hc δ h0
          h1).IsLeastCost 0 v ∧
        ∀ k ∈ [[], [true], [false]], (v k).InSet (interior (Set.Icc (-R) R)) := by
  set h : ℝ → ℝ := fun u => u + r * u ^ 2 / 2 with hh
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have h1' := sub_pos.2 h1
  have hψ := B.psi_pos
  set x := B.binding 0 with hx
  have hm := lt_min hp hq
  set q := δ * min B.p1 (1 - B.p1) * min B.p1 (1 - B.p1) with hqdef
  have hq0 : 0 < q := mul_pos (mul_pos h0 hm) hm
  -- `h + 1/(2r) ≥ 0`, and a bound on `h` bounds the level
  have hlow : ∀ u, 0 ≤ h u + 1 / (2 * r) := by
    intro u
    have e : h u + 1 / (2 * r) = r / 2 * (u + 1 / r) ^ 2 := by rw [hh]; field_simp; ring
    rw [e]; positivity
  set c0 := (x.map h).mean B.p1 / (1 - δ) + 1 / (2 * r) / (1 - δ) with hc0
  have hc0' : 0 ≤ c0 := by
    rw [hc0, ← add_div]
    refine div_nonneg ?_ h1'.le
    have k1 := mul_nonneg hp.le (hlow x.hi)
    have k2 := mul_nonneg hq.le (hlow x.lo)
    simp only [Pair.mean, Pair.map]; linarith
  set R := 1 + |x.hi| + |x.lo| + 1 / r + 1 + 2 / r * (c0 / q) with hR
  have hcq : 0 ≤ 2 / r * (c0 / q) := by positivity
  have hr' : 0 < 1 / r := by positivity
  have hR0 : 0 < R := by have := abs_nonneg x.hi; have := abs_nonneg x.lo; linarith
  have hc : ConvexOn ℝ (Set.Icc (-R) R) h := (quad_convex hr).subset (Set.subset_univ _)
    (convex_Icc _ _)
  set M := longRun B h (Set.Icc (-R) R) hc δ h0 h1 with hM
  have hcont : ContinuousOn M.h M.levels := by
    have : Continuous h := by rw [hh]; fun_prop
    exact this.continuousOn
  have hlx : ∀ k : List Bool, ((fun _ => x : Contract) k).InSet M.levels := fun _ => by
    have a1 := abs_le.1 (le_refl |x.hi|)
    have a2 := abs_le.1 (le_refl |x.lo|)
    have := abs_nonneg x.hi
    have := abs_nonneg x.lo
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsp : x.hi - x.lo = B.psi / B.dp := by rw [hx]; simp only [Binary.binding]; ring
  have hmean : B.p1 * x.hi + (1 - B.p1) * x.lo = B.psi := by
    rw [hx]; simp only [Binary.binding]; ring
  -- the static contract repeated delivers zero
  obtain ⟨i1, i2⟩ := implements_of_oneShot (M := M) (v := fun _ => x) (W := fun _ => 0)
    (abs_flow (a := -R) (b := R) rfl hcont hlx _).1
    (fun _ => by
      change (0 : ℝ) = B.p1 * (x.hi + δ * 0) + (1 - B.p1) * (x.lo + δ * 0) - B.psi
      linarith)
    (fun _ => by
      change B.psi / B.dp ≤ (x.hi + δ * 0) - (x.lo + δ * 0)
      linarith)
    (tendsto_of_linear (a := 0) (b := 0) fun _ => by simp)
  have hdx : M.Delivers 0 fun _ => x :=
    ⟨hlx, i1, (abs_flow (a := -R) (b := R) rfl hcont hlx _).2, i2⟩
  have hcx : M.cost (fun _ => x) always = (x.map h).mean B.p1 / (1 - δ) := by
    have e : M.pay (fun _ => x) always = fun _ => (x.map h).mean B.p1 := by
      funext k; exact pay_always _ k
    unfold cost
    rw [e]; exact disc_const h0.le h1 _ _
  obtain ⟨v, hv⟩ := exists_least (a := -R) (b := R) rfl hcont ⟨_, hdx⟩
  refine ⟨R, hR0, hc, v, hv, ?_⟩
  -- the nonnegative payments `pay + 1/(2r)`
  let g : List Bool → ℝ := fun k => M.pay v always k + 1 / (2 * r)
  have hpr := pr_isProb (M := M) always
  have hgA : Abs δ (M.pr always) g := hv.1.2.2.1.add h0.le hpr (abs_const h0.le h1 _ _)
  have hg : ∀ k, g k = B.p1 * (h (v k).hi + 1 / (2 * r)) +
      (1 - B.p1) * (h (v k).lo + 1 / (2 * r)) := by
    intro k
    have e : M.pay v always k = ((v k).map h).mean B.p1 := pay_always _ k
    simp only [g, e, Pair.mean, Pair.map]; ring
  have hgn : ∀ k, 0 ≤ g k := fun k => by
    rw [hg]; exact add_nonneg (mul_nonneg hp.le (hlow _)) (mul_nonneg hq.le (hlow _))
  have htot : disc δ (M.pr always) g ≤ c0 := by
    have e : disc δ (M.pr always) g = M.cost v always + 1 / (2 * r) / (1 - δ) :=
      (disc_add h0.le hpr hv.1.2.2.1 (abs_const h0.le h1 _ _)).trans
        (congrArg (M.cost v always + ·) (disc_const h0.le h1 _ _))
    have := hv.2 _ hdx
    rw [e, hc0, ← hcx]; linarith
  have hpv : M.pr always [] = B.p1 := congrFun pr_always []
  -- each of the first three payments is bounded
  have hprm := pr_always_mem (M := M) []
  have hA1 := hgA.after_true h0 hpr hprm.1
  have hA2 := hgA.after_false h0 hpr hprm.2
  have e0 := disc_succ h0 hpr hgA
  have e1 := disc_succ h0 (hpr.after true) hA1
  have e2 := disc_succ h0 (hpr.after false) hA2
  have t1 : g [true] ≤ disc δ (after true (M.pr always)) (after true g) := by
    rw [e1]
    have k1 := disc_nonneg h0.le ((hpr.after true).after true)
      (f := after true (after true g)) fun j => hgn _
    have k2 := disc_nonneg h0.le ((hpr.after true).after false)
      (f := after false (after true g)) fun j => hgn _
    exact le_add_of_nonneg_right (mul_nonneg h0.le (add_nonneg (mul_nonneg (hpr [true]).1 k1)
      (mul_nonneg (sub_nonneg.2 (hpr [true]).2) k2)))
  have t2 : g [false] ≤ disc δ (after false (M.pr always)) (after false g) := by
    rw [e2]
    have k1 := disc_nonneg h0.le ((hpr.after false).after true)
      (f := after true (after false g)) fun j => hgn _
    have k2 := disc_nonneg h0.le ((hpr.after false).after false)
      (f := after false (after false g)) fun j => hgn _
    exact le_add_of_nonneg_right (mul_nonneg h0.le (add_nonneg (mul_nonneg (hpr [false]).1 k1)
      (mul_nonneg (sub_nonneg.2 (hpr [false]).2) k2)))
  rw [hpv] at e0
  have hδp := mul_pos h0 hp
  have hδq := mul_pos h0 hq
  have s1 := mul_le_mul_of_nonneg_left t1 hδp.le
  have s2 := mul_le_mul_of_nonneg_left t2 hδq.le
  have n0 := hgn []
  have n1 := mul_nonneg hδp.le (hgn [true])
  have n2 := mul_nonneg hδq.le (hgn [false])
  have bound : ∀ k ∈ [[], [true], [false]], δ * min B.p1 (1 - B.p1) * g k ≤ c0 := by
    have m1 := min_le_left B.p1 (1 - B.p1)
    have m2 := min_le_right B.p1 (1 - B.p1)
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · have k1 : δ * min B.p1 (1 - B.p1) ≤ 1 :=
        (mul_le_mul h1.le (m1.trans B.p1_lt_one.le) hm.le zero_le_one).trans_eq (one_mul 1)
      have := mul_le_mul_of_nonneg_right k1 n0
      linarith
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1 h0.le) (hgn [true])
      linarith
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 h0.le) (hgn [false])
      linarith
  have hlevel : ∀ {u}, q * (h u + 1 / (2 * r)) ≤ c0 → u ∈ interior (Set.Icc (-R) R) := by
    intro u hu
    have e : h u + 1 / (2 * r) = r / 2 * (u + 1 / r) ^ 2 := by rw [hh]; field_simp; ring
    rw [e, mul_comm, ← le_div_iff₀ hq0] at hu
    have k1 : (u + 1 / r) ^ 2 ≤ 2 / r * (c0 / q) := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / r)
      have e2 : 2 / r * (r / 2 * (u + 1 / r) ^ 2) = (u + 1 / r) ^ 2 := by field_simp
      rwa [e2] at this
    have k2 : |u + 1 / r| ≤ 1 + 2 / r * (c0 / q) := by
      have := sq_nonneg (|u + 1 / r| - 1)
      rw [← sq_abs] at k1
      have := abs_nonneg (u + 1 / r)
      nlinarith
    have k3 := abs_le.1 k2
    have := abs_nonneg x.hi
    have := abs_nonneg x.lo
    rw [interior_Icc]
    constructor <;> linarith
  intro k hk
  have hb := bound k hk
  have k1 := mul_nonneg hp.le (hlow (v k).hi)
  have k2 := mul_nonneg hq.le (hlow (v k).lo)
  have hm0 : 0 ≤ δ * min B.p1 (1 - B.p1) := mul_nonneg h0.le hm.le
  rw [hg] at hb
  constructor <;> refine hlevel (le_trans ?_ hb) <;> rw [hqdef, mul_assoc] <;>
    refine mul_le_mul_of_nonneg_left ?_ hm0
  · have := mul_le_mul_of_nonneg_right (min_le_left B.p1 (1 - B.p1)) (hlow (v k).hi)
    linarith
  · have := mul_le_mul_of_nonneg_right (min_le_right B.p1 (1 - B.p1)) (hlow (v k).lo)
    linarith

end LongRun

end Incentives.FullCommitment
