/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.RiskAversion

/-!
# The interlinking of agrarian contracts

Laffont and Martimort, Section 5.3.5 (pp. 213-216). A tenant chooses an effort in `{0, 1}` and an
investment in `{0, I}`; the investment costs `K = (1 + R) I` in money, so that it enters inside the
utility of consumption.

* `Tenancy`: the technology with the complementarity (5.68).
* `Tenancy.equation_5_64_5_65`: with a verifiable investment the optimal contract is that of
  Chapter 4 shifted up by the cost of the investment.
* `Tenancy.equation_5_69`: at this contract the agent exerts no effort if he does not invest, so
  that (5.66) is more stringent than (5.67).
* `Tenancy.claim_5_interlinking`: with an unverifiable investment the same contract is optimal if
  it satisfies (5.66), and otherwise inducing both choices costs strictly more.
* `claim_5_interlinking_instance`: both cases occur, for a small and for a large cost.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The technology of p. 214: `q11`, `q01`, `q10`, `q00` are the probabilities of the high output
`π(1, I)`, `π(0, I)`, `π(1, 0)`, `π(0, 0)`. Effort and investment both raise the probability, and
the investment raises the effect of effort, (5.68). -/
structure Tenancy where
  /-- `π(1, I)`. -/
  q11 : ℝ
  /-- `π(0, I)`. -/
  q01 : ℝ
  /-- `π(1, 0)`. -/
  q10 : ℝ
  /-- `π(0, 0)`. -/
  q00 : ℝ
  /-- The disutility of effort. -/
  psi : ℝ
  q00_nonneg : 0 ≤ q00
  effort0 : q00 < q10
  invest0 : q00 < q01
  invest1 : q10 < q11
  q11_lt : q11 < 1
  complements : q10 - q00 < q11 - q01
  psi_pos : 0 < psi

/-- A strictly concave function increases less over an interval that lies further to the right. -/
theorem increment_lt_of_strictConcave {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ s f)
    {x y K : ℝ} (hxy : x < y) (hK : 0 < K) (hx : x ∈ s) (hy : y + K ∈ s) :
    f (y + K) - f (x + K) < f y - f x := by
  have hd : 0 < y - x + K := by linarith
  have ha : 0 < (y - x) / (y - x + K) := div_pos (sub_pos.2 hxy) hd
  have hb : 0 < K / (y - x + K) := div_pos hK hd
  have hab : (y - x) / (y - x + K) + K / (y - x + K) = 1 := by field_simp
  have hne : x ≠ y + K := by linarith
  have h1 := hf.2 hx hy hne ha hb hab
  have h2 := hf.2 hx hy hne hb ha (by linarith)
  have e1 : (y - x) / (y - x + K) * x + K / (y - x + K) * (y + K) = x + K := by field_simp; ring
  have e2 : K / (y - x + K) * x + (y - x) / (y - x + K) * (y + K) = y := by field_simp; ring
  simp only [smul_eq_mul, e1, e2] at h1 h2
  have h3 : (y - x) / (y - x + K) * f x + K / (y - x + K) * f x = f x := by
    rw [← add_mul, hab, one_mul]
  have h4 : (y - x) / (y - x + K) * f (y + K) + K / (y - x + K) * f (y + K) = f (y + K) := by
    rw [← add_mul, hab, one_mul]
  linarith

namespace Tenancy

variable (T : Tenancy)

/-- The effort problem given the investment, a model of Chapter 4. -/
def invested : Binary where
  p0 := T.q01
  p1 := T.q11
  psi := T.psi
  p0_nonneg := T.q00_nonneg.trans T.invest0.le
  p0_lt_p1 := by linarith [T.complements, T.effort0]
  p1_lt_one := T.q11_lt
  psi_pos := T.psi_pos

/-- What the tenant keeps after paying the cost `K` of the investment. -/
def net (K : ℝ) (t : Pair) : Pair := t.map fun x => x - K

/-- The contracts with a verifiable investment: (5.64) and (5.65). -/
def Verifiable (U : Utility) (K : ℝ) (t : Pair) : Prop :=
  (net K t).InSet U.transfers ∧
    ((net K t).map U.u).mean T.q01 ≤ ((net K t).map U.u).mean T.q11 - T.psi ∧
    0 ≤ ((net K t).map U.u).mean T.q11 - T.psi

/-- The contracts with an unverifiable investment: also (5.66) and (5.67), the deviations to no
investment, without and with effort. The payments must be admissible without the cost too. -/
def Unverifiable (U : Utility) (K : ℝ) (t : Pair) : Prop :=
  T.Verifiable U K t ∧ t.InSet U.transfers ∧
    (t.map U.u).mean T.q00 ≤ ((net K t).map U.u).mean T.q11 - T.psi ∧
    (t.map U.u).mean T.q10 - T.psi ≤ ((net K t).map U.u).mean T.q11 - T.psi

variable {T} {U : Utility} {K : ℝ}

theorem verifiable_iff {t : Pair} :
    T.Verifiable U K t ↔ T.invested.IncentiveFeasible U 0 (net K t) := Iff.rfl

theorem net_mean (K p : ℝ) (t : Pair) : (net K t).mean p = t.mean p - K := by
  simp only [net, Pair.map, Pair.mean]; ring

/-- The optimal contract with a verifiable investment: that of Chapter 4 plus the cost. -/
noncomputable def verContract (T : Tenancy) (U : Utility) (K : ℝ) : Pair :=
  (T.invested.bindingContract U 0).map fun x => x + K

theorem net_verContract : net K (T.verContract U K) = T.invested.bindingContract U 0 := by
  ext <;> simp [net, verContract, Pair.map]

/-- **The benchmark (5.64)-(5.65)** (Laffont-Martimort, p. 214): with a verifiable investment one
contract, and no other, induces effort at the least cost, which is the cost of Chapter 4 plus the
cost `K` of the investment. -/
theorem equation_5_64_5_65 (hU : U.RiskAverse)
    (hb : (T.invested.binding 0).InSet U.levels) :
    T.Verifiable U K (T.verContract U K) ∧
      (∀ t, T.Verifiable U K t → (T.verContract U K).mean T.q11 ≤ t.mean T.q11) ∧
      (∀ t, T.Verifiable U K t → t.mean T.q11 ≤ (T.verContract U K).mean T.q11 →
        t = T.verContract U K) ∧
      (T.verContract U K).mean T.q11 = T.invested.secondBestCost U 0 + K := by
  obtain ⟨h1, h2, -⟩ := Binary.proposition_4_4 hU hb
  have e : ∀ t : Pair, t.mean T.q11 = (net K t).mean T.invested.p1 + K := fun t => by
    rw [net_mean]; simp [invested]
  have hle : ∀ t, T.Verifiable U K t → (T.verContract U K).mean T.q11 ≤ t.mean T.q11 := by
    intro t ht
    have := h1.2 _ (verifiable_iff.1 ht)
    rw [e, e t, net_verContract]; linarith
  refine ⟨?_, hle, fun t ht hc => ?_, ?_⟩
  · rw [verifiable_iff, net_verContract]; exact h1.1
  · have h3 := h2 (net K t) ⟨verifiable_iff.1 ht, fun c hc' => by
      have := h1.2 c hc'
      rw [e, e (T.verContract U K), net_verContract] at hc
      linarith⟩
    ext
    · have := congrArg Pair.hi h3
      simp only [net, Pair.map] at this
      simp only [verContract, Pair.map]; linarith
    · have := congrArg Pair.lo h3
      simp only [net, Pair.map] at this
      simp only [verContract, Pair.map]; linarith
  · rw [e, net_verContract]; rfl

/-- **Equation (5.69)** (Laffont-Martimort, p. 215). At the contract that is optimal with a
verifiable investment, `u(t̄) - u(t̲) < ψ/Δπ(I) < ψ/Δπ(0)`: the agent who does not invest exerts no
effort, so that the deviation in (5.66) is more attractive than the one in (5.67). The first
inequality uses `t̄ > t̲`, printed as `t̲ > t̲`. -/
theorem equation_5_69 (hU : U.RiskAverse) (hb : (T.invested.binding 0).InSet U.levels)
    (hK : 0 < K) (ht : (T.verContract U K).InSet U.transfers) :
    let t := T.verContract U K
    t.lo < t.hi ∧ U.u t.hi - U.u t.lo < U.u (t.hi - K) - U.u (t.lo - K) ∧
      U.u (t.hi - K) - U.u (t.lo - K) = T.psi / (T.q11 - T.q01) ∧
      T.psi / (T.q11 - T.q01) < T.psi / (T.q10 - T.q00) ∧
      (t.map U.u).mean T.q10 - T.psi < (t.map U.u).mean T.q00 := by
  intro t
  have hlt := (U.h_lt_iff hb.2 hb.1).2 (T.invested.binding_lt 0)
  have h1 : t.lo < t.hi := by
    change U.h (T.invested.binding 0).lo + K < U.h (T.invested.binding 0).hi + K
    linarith
  have e1 : t.hi - K = U.h (T.invested.binding 0).hi := by
    change U.h (T.invested.binding 0).hi + K - K = _; ring
  have e2 : t.lo - K = U.h (T.invested.binding 0).lo := by
    change U.h (T.invested.binding 0).lo + K - K = _; ring
  have h2 := increment_lt_of_strictConcave hU.u_strictConcave (x := t.lo - K) (y := t.hi - K)
    (K := K) (by linarith) hK (by rw [e2]; exact U.h_mem _ hb.2)
    (by rw [sub_add_cancel]; exact ht.1)
  rw [sub_add_cancel, sub_add_cancel] at h2
  have h3 : U.u (t.hi - K) - U.u (t.lo - K) = T.psi / (T.q11 - T.q01) := by
    rw [e1, e2, U.u_h _ hb.1, U.u_h _ hb.2]
    simp only [Binary.binding, invested, Binary.dp]; ring
  have hd := sub_pos.2 T.effort0
  have h4 : T.psi / (T.q11 - T.q01) < T.psi / (T.q10 - T.q00) :=
    div_lt_div_of_pos_left T.psi_pos hd T.complements
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h5 : (T.q10 - T.q00) * (U.u t.hi - U.u t.lo) < T.psi := by
    rw [mul_comm, ← lt_div_iff₀ hd]; linarith
  simp only [Pair.map, Pair.mean]; linarith

/-- **The benefit of interlinking** (Laffont-Martimort, p. 215). If the contract that is optimal
with a verifiable investment satisfies (5.66), it satisfies (5.67) and it stays the only optimal one
when the investment is not verifiable. If it violates (5.66), that is if the double deviation gives
the agent a positive utility, then every contract that induces effort and an unverifiable investment
costs strictly more. -/
theorem claim_5_interlinking (hU : U.RiskAverse) (hb : (T.invested.binding 0).InSet U.levels)
    (hK : 0 < K) (ht : (T.verContract U K).InSet U.transfers) :
    let t := T.verContract U K
    (T.Unverifiable U K t ↔ (t.map U.u).mean T.q00 ≤ 0) ∧
      ((t.map U.u).mean T.q00 ≤ 0 → ∀ s, T.Unverifiable U K s →
        t.mean T.q11 ≤ s.mean T.q11 ∧ (s.mean T.q11 ≤ t.mean T.q11 → s = t)) ∧
      (0 < (t.map U.u).mean T.q00 → ∀ s, T.Unverifiable U K s → t.mean T.q11 < s.mean T.q11) := by
  intro t
  obtain ⟨h1, h2, h3, -⟩ := equation_5_64_5_65 (K := K) hU hb
  have h4 := (equation_5_69 hU hb hK ht).2.2.2.2
  have h5 : ((net K t).map U.u).mean T.q11 - T.psi = 0 := by
    rw [show net K t = T.invested.bindingContract U 0 from net_verContract]
    exact (Binary.proposition_4_4 hU hb).2.2.2.1
  have h6 : T.Unverifiable U K t ↔ (t.map U.u).mean T.q00 ≤ 0 := by
    refine ⟨fun h => h5 ▸ h.2.2.1, fun h => ⟨h1, ht, by rw [h5]; exact h, ?_⟩⟩
    rw [h5]; exact h4.le.trans h
  refine ⟨h6, fun _ s hs => ⟨h2 s hs.1, h3 s hs.1⟩, fun h s hs => ?_⟩
  refine lt_of_le_of_ne (h2 s hs.1) fun heq => ?_
  have h7 := h3 s hs.1 heq.ge
  rw [h7] at hs
  exact absurd (h6.1 hs) (not_le.2 h)

/-- The technology of `claim_5_interlinking_instance`. -/
noncomputable def example1 : Tenancy where
  q11 := 3 / 4
  q01 := 1 / 4
  q10 := 1 / 2
  q00 := 1 / 8
  psi := 1
  q00_nonneg := by norm_num
  effort0 := by norm_num
  invest0 := by norm_num
  invest1 := by norm_num
  q11_lt := by norm_num
  complements := by norm_num
  psi_pos := by norm_num

/-- **Both cases occur** with `u(t) = log(1 + t)`: for every technology, if the cost of the
investment is at least 1 the double deviation is profitable at the contract with a verifiable
investment, and for all small costs it is not. -/
theorem claim_5_interlinking_instance (T : Tenancy) :
    (∀ K, 0 < K → (T.verContract logUtility K).InSet logUtility.transfers) ∧
      (∀ K, 1 ≤ K → 0 < ((T.verContract logUtility K).map logUtility.u).mean T.q00) ∧
      ∃ K0 : ℝ, 0 < K0 ∧ ∀ K, 0 < K → K < K0 →
        ((T.verContract logUtility K).map logUtility.u).mean T.q00 < 0 := by
  have hv : ∀ K, T.verContract logUtility K =
      ⟨Real.exp (T.invested.binding 0).hi - 1 + K, Real.exp (T.invested.binding 0).lo - 1 + K⟩ :=
    fun K => rfl
  have p1 := Real.exp_pos (T.invested.binding 0).hi
  have p2 := Real.exp_pos (T.invested.binding 0).lo
  have h00 := T.q00_nonneg
  have h01 : T.q00 < 1 := by linarith [T.invest1, T.effort0, T.q11_lt]
  refine ⟨fun K hK => ?_, fun K hK => ?_, ?_⟩
  · rw [hv]
    constructor
    · change -1 < Real.exp (T.invested.binding 0).hi - 1 + K; linarith
    · change -1 < Real.exp (T.invested.binding 0).lo - 1 + K; linarith
  · rw [hv]
    have a1 : 0 < Real.log (1 + (Real.exp (T.invested.binding 0).hi - 1 + K)) :=
      Real.log_pos (by linarith)
    have a2 : 0 < Real.log (1 + (Real.exp (T.invested.binding 0).lo - 1 + K)) :=
      Real.log_pos (by linarith)
    change 0 < T.q00 * Real.log _ + (1 - T.q00) * Real.log _
    have := mul_nonneg h00 a1.le
    have := mul_pos (sub_pos.2 h01) a2
    linarith
  · let F : ℝ → ℝ := fun K => T.q00 * Real.log (Real.exp (T.invested.binding 0).hi + K) +
      (1 - T.q00) * Real.log (Real.exp (T.invested.binding 0).lo + K)
    have hF : ContinuousAt F 0 := by
      refine (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log ?_)).add
        (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log ?_))
      · change Real.exp _ + 0 ≠ 0; rw [add_zero]; exact p1.ne'
      · change Real.exp _ + 0 ≠ 0; rw [add_zero]; exact p2.ne'
    have hF0 : F 0 < 0 := by
      simp only [F, add_zero, Real.log_exp]
      obtain ⟨b1, b2⟩ := T.invested.binding_constraints 0
      have b3 := T.invested.binding_lt 0
      have b4 : (T.invested.binding 0).mean T.q01 = 0 := by
        have : (T.invested.binding 0).mean T.q01 =
          (T.invested.binding 0).mean T.invested.p1 - T.invested.psi := b1
        rw [this]; exact b2
      simp only [Pair.mean] at b4
      have := mul_pos (sub_pos.2 T.invest0) (sub_pos.2 b3)
      linarith
    obtain ⟨d, hd, hd2⟩ := Metric.eventually_nhds_iff.1 (hF.eventually_lt_const hF0)
    refine ⟨d, hd, fun K hK hKd => ?_⟩
    have h5 := hd2 (y := K) (by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; exact hKd)
    rw [hv]
    have e1 : 1 + (Real.exp (T.invested.binding 0).hi - 1 + K) =
      Real.exp (T.invested.binding 0).hi + K := by ring
    have e2 : 1 + (Real.exp (T.invested.binding 0).lo - 1 + K) =
      Real.exp (T.invested.binding 0).lo + K := by ring
    change T.q00 * Real.log (1 + _) + (1 - T.q00) * Real.log (1 + _) < 0
    rw [e1, e2]; exact h5

end Tenancy

end Incentives.MoralHazardConstraints
