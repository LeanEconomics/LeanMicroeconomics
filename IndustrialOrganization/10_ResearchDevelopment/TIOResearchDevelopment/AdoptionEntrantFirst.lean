/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOResearchDevelopment.TechnologyAdoption

/-!
# Exercise 10.8 (v): when does the entrant adopt first?

Tirole, Exercise 10.8 (v), p. 404 (Answer p. 418), open-ended part: other payoff configurations
in which the (nonproprietary) new technology is adopted by the entrant first. Made precise in the
timing game of Exercise 10.8 (iv) (`TechnologyAdoption.lean`): flow profits `Π₀ᵐ`, `Π₁ᵐ`, `Π₁ᵈ`,
`Π₂ᵈ`, `Πᵈ`, an adoption-cost path `C` satisfying `TaCost`, and the optimal following dates
`T₁ᶠ`, `T₂ᶠ` of Exercise 10.8 (ii).

* **Gains from leading.** `ta8G₁ = L₁ − F₁` and `ta8G₂ = L₂ − F₂` on `[0, T₂ᶠ]`; the gap
  `G₁ − G₂ = (Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ` with the faster-second handicap `Δ`
  (`ta8Delta`, `exercise_10_8_v_gap`), `Δ = 0` iff the innovation is drastic for the entrant
  (`Π₁ᵈ = 0`), `Δ > 0` otherwise (`exercise_10_8_v_delta`).
* **Who adopts first.** `Ta8First lead other`: the leader's first date of willingness to lead
  (`Gₗ ≥ 0`) comes while the other firm has never been willing to lead (Fudenberg-Tirole
  preemption: the firm whose gain from leading turns nonnegative first adopts first). At most one
  firm is first (`ta8_first_exclusive`).
* **Drastic innovation (`Π₁ᵈ = 0`): an exact flow-profit characterisation.** If no firm wants to
  adopt at date `0`, the entrant adopts first iff the efficiency effect fails,
  `Π₁ᵐ < Π₁ᵈ + Π₂ᵈ`; the incumbent adopts first iff it holds strictly; with equality the two
  gains from leading coincide (`exercise_10_8_v_entrant_first_iff`).
* **Nondrastic innovation (`Π₁ᵈ > 0`).** The entrant's gain from leading exceeds the incumbent's
  at every date up to `T₂ᶠ` iff `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r < Δ`
  (`exercise_10_8_v_dominance_iff`), and then the entrant adopts first
  (`exercise_10_8_v_nondrastic`); in particular whenever the efficiency effect fails or binds
  (`exercise_10_8_v_no_efficiency`, generalising `exercise_10_8_iv_entrant_first`). Under a strict
  efficiency effect either firm can be first (`exercise_10_8_v_handicap_instance`,
  `exercise_10_8_v_nondrastic_incumbent_instance`): the outcome is not a function of the sign of
  the efficiency effect alone.
* **The Answer's case.** A new technology that only lets the incumbent produce at its old cost
  `c̄` (`exercise_10_8_v`): instance `exercise_10_8_v_cbar_instance`.
-/

namespace TIO.ResearchDevelopment

open TIO.EntryAccommodationExit

/-- The incumbent's gain from leading at date `t ≤ T₂ᶠ` in Exercise 10.8 (Tirole, p. 404):
`G₁(t) = L₁(t) − F₁(t)` (`ta8L₁`, `ta8F₁`). -/
noncomputable def ta8G₁ (r P0m P1m Pd1 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) : ℝ :=
  ta8L₁ r P0m P1m Pd C T2 t - ta8F₁ r P0m Pd1 Pd C T1 t

/-- The entrant's gain from leading at date `t ≤ T₂ᶠ` in Exercise 10.8 (Tirole, p. 404):
`G₂(t) = L₂(t) − F₂` (`ta8L₂`, `ta8F₂`). -/
noncomputable def ta8G₂ (r Pd2 Pd : ℝ) (C : ℝ → ℝ) (T1 T2 t : ℝ) : ℝ :=
  ta8L₂ r Pd2 Pd C T1 t - ta8F₂ r Pd C T2

/-- The entrant's faster-second handicap `Δ = [G(T₁ᶠ) − G(T₂ᶠ)] + (Π₂ᵈ − Πᵈ)(e^{−rT₂ᶠ} −
e^{−rT₁ᶠ})/r` of `exercise_10_8_iv_gap`, where `G` is the incumbent's follower gain
(`ta_follower_pay`): what the incumbent loses relative to the entrant because it follows later. -/
noncomputable def ta8Delta (r Pd Pd1 Pd2 : ℝ) (C : ℝ → ℝ) (T1 T2 : ℝ) : ℝ :=
  (taLeader r ((Pd - Pd1) / r) C T1 - taLeader r ((Pd - Pd1) / r) C T2) +
    (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r

/-- "`lead` adopts first" in a preemption game with gains from leading `lead` and `other`
(modelling choice for Exercise 10.8 (iv)-(v), after Fudenberg-Tirole 1986): there is a date
`t ≥ 0` at which `lead` first becomes willing to lead (`lead t ≥ 0`, `lead < 0` before `t`) and
at which the other firm has never been willing to lead (`other < 0` on `[0, t]`). -/
def Ta8First (lead other : ℝ → ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ 0 ≤ lead t ∧ (∀ u, 0 ≤ u → u < t → lead u < 0) ∧
    ∀ u, 0 ≤ u → u ≤ t → other u < 0

/-- The first date of willingness. If `f` is continuous on `t ≥ 0` and `f s ≥ 0` at some
`s ≥ 0`, there is a first date `t ≤ s` with `f t ≥ 0`; `f < 0` before it, and `f t = 0` unless
`t = 0`. -/
theorem ta8_first_date {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s)
    (hfs : 0 ≤ f s) :
    ∃ t, 0 ≤ t ∧ t ≤ s ∧ 0 ≤ f t ∧ (∀ u, 0 ≤ u → u < t → f u < 0) ∧ (0 < t → f t = 0) := by
  set S := Set.Icc 0 s ∩ f ⁻¹' Set.Ici 0 with hS
  have hfI : ContinuousOn f (Set.Icc 0 s) := hf.mono Set.Icc_subset_Ici_self
  have hcl : IsClosed S := hfI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨s, ⟨⟨hs, le_rfl⟩, hfs⟩⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hmem : sInf S ∈ S := hcl.csInf_mem hne hbdd
  have hlow : ∀ u, 0 ≤ u → u < sInf S → f u < 0 := by
    intro u hu hlt
    by_contra hcon
    push Not at hcon
    have huS : u ∈ S := ⟨⟨hu, by linarith [hmem.1.2]⟩, hcon⟩
    linarith [csInf_le hbdd huS]
  refine ⟨sInf S, hmem.1.1, hmem.1.2, hmem.2, hlow, fun ht => ?_⟩
  have h0 := hlow 0 le_rfl ht
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hmem.1.1 (hf.mono Set.Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f (sInf S)) from ⟨h0.le, hmem.2⟩)
  have hcS : c ∈ S := ⟨⟨hc.1, by linarith [hc.2, hmem.1.2]⟩, by
    change (0 : ℝ) ≤ f c
    rw [hfc]⟩
  have := csInf_le hbdd hcS
  have hce : c = sInf S := le_antisymm hc.2 this
  rw [← hce, hfc]

/-- A sufficient condition for adopting first. If `lead` is continuous, strictly exceeds `other`
on `[0, s]`, is nonnegative at `s`, and `other` is negative at date `0`, then `lead` adopts first
(`Ta8First`). -/
theorem ta8_first_of_dom {lead other : ℝ → ℝ} (hl : ContinuousOn lead (Set.Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) (hdom : ∀ u, 0 ≤ u → u ≤ s → other u < lead u) (hls : 0 ≤ lead s)
    (h0 : other 0 < 0) : Ta8First lead other := by
  obtain ⟨t, ht0, hts, hlt, hbefore, hzero⟩ := ta8_first_date hl hs hls
  refine ⟨t, ht0, hlt, hbefore, fun u hu hut => ?_⟩
  rcases hut.lt_or_eq with hut | hut
  · linarith [hdom u hu (by linarith), hbefore u hu hut]
  · rcases ht0.lt_or_eq with htp | htz
    · rw [hut] at hu ⊢
      linarith [hdom t hu hts, hzero htp]
    · rw [hut, ← htz]
      exact h0

/-- At most one firm adopts first: `Ta8First f g` and `Ta8First g f` are incompatible. -/
theorem ta8_first_exclusive {f g : ℝ → ℝ} (h1 : Ta8First f g) (h2 : Ta8First g f) : False := by
  obtain ⟨t, ht, hft, -, hg⟩ := h1
  obtain ⟨t', ht', hgt', -, hf⟩ := h2
  rcases le_total t t' with h | h
  · linarith [hf t ht h]
  · linarith [hg t' ht' h]

/-- **Exercise 10.8 (v), the gap** (Tirole, p. 404). The incumbent's gain from leading minus the
entrant's is `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ`: the efficiency effect, weighted by
the length of the incumbency before the entrant follows, minus the faster-second handicap `Δ`
(`exercise_10_8_iv_gap`). -/
theorem exercise_10_8_v_gap {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) (t : ℝ) :
    ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t - ta8G₂ r Pd2 Pd C T1 T2 t =
      (P1m - Pd1 - Pd2) * (Real.exp (-r * t) - Real.exp (-r * T2)) / r -
        ta8Delta r Pd Pd1 Pd2 C T1 T2 :=
  (exercise_10_8_iv_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2).1 t

/-- **Exercise 10.8 (v), the handicap** (Tirole, p. 404). `Δ ≥ 0` when `Π₁ᵈ ≥ 0`; `Δ > 0` when the
innovation is nondrastic for the entrant (`Π₁ᵈ > 0`, so `T₂ᶠ < T₁ᶠ`); `Δ = 0` when it is drastic
(`Π₁ᵈ = 0`, so `T₁ᶠ = T₂ᶠ`). -/
theorem exercise_10_8_v_delta {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) :
    (0 ≤ Pd1 → 0 ≤ ta8Delta r Pd Pd1 Pd2 C T1 T2) ∧
      (0 < Pd1 → 0 < ta8Delta r Pd Pd1 Pd2 C T1 T2) ∧
      (Pd1 = 0 → ta8Delta r Pd Pd1 Pd2 C T1 T2 = 0) := by
  obtain ⟨-, hnn, hpos⟩ := exercise_10_8_iv_gap (P0m := 0) (P1m := 0) h hr hd2 hT1 hT2 h1 h2
  refine ⟨hnn, hpos, fun hz => ?_⟩
  subst hz
  have hTT : T1 = T2 := exercise_10_8_ii_weak h hr hT1 hT2 h1 h2
  unfold ta8Delta
  rw [hTT]
  ring

/-- **Exercise 10.8 (v), uniform dominance** (Tirole, p. 404). With `Π₁ᵈ ≥ 0`, the entrant's
gain from leading strictly exceeds the incumbent's at every date `t ∈ [0, T₂ᶠ]` iff the
innovation is nondrastic (`Π₁ᵈ > 0`) and the efficiency effect over the longest incumbency,
`(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r`, falls short of the handicap `Δ`. -/
theorem exercise_10_8_v_dominance_iff {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd) (hd1 : 0 ≤ Pd1) :
    (∀ t, 0 ≤ t → t ≤ T2 → ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t < ta8G₂ r Pd2 Pd C T1 T2 t) ↔
      0 < Pd1 ∧ (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) / r <
        ta8Delta r Pd Pd1 Pd2 C T1 T2 := by
  have hgap := exercise_10_8_v_gap (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
  obtain ⟨-, hpos, hzero⟩ := exercise_10_8_v_delta h hr hd2 hT1 hT2 h1 h2
  constructor
  · intro hdom
    have hT := hdom T2 hT2 le_rfl
    have e := hgap T2
    rw [sub_self, mul_zero, zero_div, zero_sub] at e
    have hΔ : 0 < ta8Delta r Pd Pd1 Pd2 C T1 T2 := by linarith
    refine ⟨?_, ?_⟩
    · rcases hd1.lt_or_eq with hp | hp
      · exact hp
      · rw [hzero hp.symm] at hΔ
        exact absurd hΔ (lt_irrefl 0)
    · have h0 := hdom 0 le_rfl hT2
      have e0 := hgap 0
      rw [mul_zero, Real.exp_zero] at e0
      linarith
  · rintro ⟨hp, hlt⟩ t ht0 htT
    have e := hgap t
    have hΔ := hpos hp
    have hexp : Real.exp (-r * T2) ≤ Real.exp (-r * t) := Real.exp_le_exp.2 (by nlinarith)
    have hone : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hk0 : 0 ≤ (Real.exp (-r * t) - Real.exp (-r * T2)) / r :=
      div_nonneg (by linarith) hr.le
    have hkK : (Real.exp (-r * t) - Real.exp (-r * T2)) / r ≤ (1 - Real.exp (-r * T2)) / r :=
      div_le_div_of_nonneg_right (by linarith) hr.le
    rw [mul_div_assoc] at e hlt
    rcases le_or_gt 0 (P1m - Pd1 - Pd2) with hE | hE
    · have := mul_le_mul_of_nonneg_left hkK hE
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg hE.le hk0
      linarith

/-- The entrant becomes willing to lead strictly before its following date. If `T₂ᶠ > 0` and
`T₂ᶠ ≤ T₁ᶠ`, then `G₂(s) > 0` at some `s ∈ [0, T₂ᶠ)`: `G₂(T₂ᶠ) ≥ 0` and
`G₂'(T₂ᶠ) = (Πᵈ − Π₂ᵈ)e^{−rT₂ᶠ} < 0` by the following condition of Exercise 10.8 (ii). -/
theorem ta8_entrant_gain_pos_before {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {Pd Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT2 : 0 < T2) (hTT : T2 ≤ T1)
    (h2 : r * C T2 + |C' T2| = Pd) :
    ∃ s, 0 ≤ s ∧ s < T2 ∧ 0 < ta8G₂ r Pd2 Pd C T1 T2 s := by
  set E1 := Real.exp (-r * T1) with hE1
  set K := Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2) with hK
  have hfun : (fun t => ta8G₂ r Pd2 Pd C T1 T2 t) =
      fun t => Pd2 * (Real.exp (-r * t) - E1) / r + Pd * E1 / r -
        C t * Real.exp (-r * t) - K := by
    funext t
    exact ta8_phi2_eq hr Pd2 Pd C T1 T2 t
  have hE : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * T2) * (-r)) T2 := by
    have h1 : HasDerivAt (fun s => -r * s) (-r) T2 := by
      simpa using (hasDerivAt_id T2).const_mul (-r)
    exact h1.exp
  have hC := h.hasDeriv T2 hT2.le
  have hC' : C' T2 = r * C T2 - Pd := by
    rw [abs_of_neg (h.neg T2 hT2.le)] at h2
    linarith
  have hd : HasDerivAt (fun t => ta8G₂ r Pd2 Pd C T1 T2 t)
      ((Pd - Pd2) * Real.exp (-r * T2)) T2 := by
    rw [hfun]
    have := ((((hE.sub_const E1).const_mul Pd2).div_const r).add_const (Pd * E1 / r)).sub
      (hC.mul hE) |>.sub_const K
    convert this using 1
    rw [hC']
    field_simp
    ring
  have hneg : (Pd - Pd2) * Real.exp (-r * T2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have htend := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE T2)
  have hev := (htend.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT hT2)
  obtain ⟨s, hsl, hs⟩ := hev.exists
  rw [slope_def_field] at hsl
  have hG2T : 0 ≤ ta8G₂ r Pd2 Pd C T1 T2 T2 := by
    unfold ta8G₂
    rw [ta8_phi2_eq hr]
    have : Real.exp (-r * T1) ≤ Real.exp (-r * T2) := Real.exp_le_exp.2 (by nlinarith)
    have e : Pd2 * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C T2 * Real.exp (-r * T2) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) =
        (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r := by ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hr.le
  have hden : s - T2 < 0 := by linarith [hs.2]
  have hdiff : 0 < ta8G₂ r Pd2 Pd C T1 T2 s - ta8G₂ r Pd2 Pd C T1 T2 T2 := by
    by_contra hc
    push Not at hc
    have := div_nonneg_of_nonpos hc hden.le
    linarith
  exact ⟨s, hs.1.le, hs.2, by linarith⟩

/-- **Exercise 10.8 (v), drastic innovation: exactly when the entrant adopts first** (Tirole,
p. 404; Answer p. 418). Suppose the innovation is drastic for the entrant (`Π₁ᵈ = 0`: a
preempted incumbent earns nothing, so `T₁ᶠ = T₂ᶠ`), `Πᵈ < Π₂ᵈ`, `T₂ᶠ > 0`, and no firm wants to
adopt at date `0` (`G₁(0) < 0`, `G₂(0) < 0`). Then:
* the entrant adopts first iff the efficiency effect fails, `Π₁ᵐ < Π₁ᵈ + Π₂ᵈ`;
* the incumbent adopts first iff it holds strictly, `Π₁ᵈ + Π₂ᵈ < Π₁ᵐ`;
* if it binds, the two gains from leading coincide at every date (a tie: neither is first). -/
theorem exercise_10_8_v_entrant_first_iff {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd2 T1 T2 : ℝ} (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1) (hT2 : 0 < T2)
    (h1 : r * C T1 + |C' T1| = Pd - 0) (h2 : r * C T2 + |C' T2| = Pd)
    (h01 : ta8G₁ r P0m P1m 0 Pd C T1 T2 0 < 0) (h02 : ta8G₂ r Pd2 Pd C T1 T2 0 < 0) :
    (Ta8First (ta8G₂ r Pd2 Pd C T1 T2) (ta8G₁ r P0m P1m 0 Pd C T1 T2) ↔
        ¬ EfficiencyEffect P1m 0 Pd2) ∧
      (Ta8First (ta8G₁ r P0m P1m 0 Pd C T1 T2) (ta8G₂ r Pd2 Pd C T1 T2) ↔ 0 + Pd2 < P1m) ∧
      (P1m = 0 + Pd2 → ∀ t, ta8G₁ r P0m P1m 0 Pd C T1 T2 t = ta8G₂ r Pd2 Pd C T1 T2 t) := by
  have hTT : T1 = T2 := exercise_10_8_ii_weak h hr hT1 hT2.le h1 h2
  have hgap : ∀ t, ta8G₁ r P0m P1m 0 Pd C T1 T2 t - ta8G₂ r Pd2 Pd C T1 T2 t =
      (P1m - Pd2) * ((Real.exp (-r * t) - Real.exp (-r * T2)) / r) := by
    intro t
    rw [exercise_10_8_v_gap h hr hd2 hT1 hT2.le h1 h2 t,
      (exercise_10_8_v_delta h hr hd2 hT1 hT2.le h1 h2).2.2 rfl]
    ring
  have hk : ∀ t, t < T2 → 0 < (Real.exp (-r * t) - Real.exp (-r * T2)) / r :=
    fun t ht => div_pos (by linarith [pp_exp_lt hr ht]) hr
  have hk' : ∀ t, t ≤ T2 → 0 ≤ (Real.exp (-r * t) - Real.exp (-r * T2)) / r := by
    intro t ht
    have : Real.exp (-r * T2) ≤ Real.exp (-r * t) := Real.exp_le_exp.2 (by nlinarith)
    exact div_nonneg (by linarith) hr.le
  have hG2T : ta8G₂ r Pd2 Pd C T1 T2 T2 = 0 := by
    unfold ta8G₂
    rw [ta8_phi2_eq hr, hTT]
    ring
  have hG1T : ta8G₁ r P0m P1m 0 Pd C T1 T2 T2 = 0 := by
    have := hgap T2
    rw [sub_self, zero_div, mul_zero] at this
    linarith
  obtain ⟨s, hs0, hsT, hGs⟩ := ta8_entrant_gain_pos_before h hr hd2 hT2 hTT.ge h2
  have hc1 : ContinuousOn (ta8G₁ r P0m P1m 0 Pd C T1 T2) (Set.Ici 0) :=
    ta8_phi1_cont hr h P0m P1m 0 Pd T1 T2
  have hc2 : ContinuousOn (ta8G₂ r Pd2 Pd C T1 T2) (Set.Ici 0) :=
    ta8_phi2_cont hr h Pd2 Pd T1 T2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht0, hG2t, hbef, hG1⟩ heff
    unfold EfficiencyEffect at heff
    have htT : t ≤ T2 := by
      by_contra hc
      push Not at hc
      linarith [hbef T2 hT2.le hc]
    have e := hgap t
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ P1m - Pd2) (hk' t htT)
    linarith [hG1 t ht0 le_rfl]
  · intro hne
    unfold EfficiencyEffect at hne
    push Not at hne
    refine ta8_first_of_dom hc2 hs0 (fun u hu hus => ?_) hGs.le h01
    have e := hgap u
    have := mul_neg_of_neg_of_pos (by linarith : P1m - Pd2 < 0) (hk u (by linarith))
    linarith
  · rintro ⟨t, ht0, hG1t, hbef, hG2⟩
    have htT : t ≤ T2 := by
      by_contra hc
      push Not at hc
      linarith [hbef T2 hT2.le hc]
    by_contra hc
    push Not at hc
    have e := hgap t
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith : P1m - Pd2 ≤ 0) (hk' t htT)
    linarith [hG2 t ht0 le_rfl]
  · intro hlt
    have hdom : ∀ u, 0 ≤ u → u ≤ s →
        ta8G₂ r Pd2 Pd C T1 T2 u < ta8G₁ r P0m P1m 0 Pd C T1 T2 u := by
      intro u _ hus
      have e := hgap u
      have := mul_pos (by linarith : 0 < P1m - Pd2) (hk u (by linarith))
      linarith
    exact ta8_first_of_dom hc1 hs0 hdom (by linarith [hdom s hs0 le_rfl]) h02
  · intro heq t
    have e := hgap t
    rw [show P1m - Pd2 = 0 by linarith, zero_mul] at e
    linarith

/-- **Exercise 10.8 (v), nondrastic innovation** (Tirole, p. 404). If `Π₁ᵈ > 0`, the efficiency
effect over the longest incumbency falls short of the handicap,
`(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r < Δ`, and the incumbent does not want to adopt at date `0`,
then the entrant's gain from leading exceeds the incumbent's on `[0, T₂ᶠ]` and the entrant adopts
first. -/
theorem exercise_10_8_v_nondrastic {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd1 : 0 < Pd1) (hd2 : Pd < Pd2) (hT1 : 0 ≤ T1)
    (hT2 : 0 ≤ T2) (h1 : r * C T1 + |C' T1| = Pd - Pd1) (h2 : r * C T2 + |C' T2| = Pd)
    (hth : (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) / r < ta8Delta r Pd Pd1 Pd2 C T1 T2)
    (h01 : ta8G₁ r P0m P1m Pd1 Pd C T1 T2 0 < 0) :
    (∀ t, 0 ≤ t → t ≤ T2 → ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t < ta8G₂ r Pd2 Pd C T1 T2 t) ∧
      Ta8First (ta8G₂ r Pd2 Pd C T1 T2) (ta8G₁ r P0m P1m Pd1 Pd C T1 T2) := by
  have hdom := (exercise_10_8_v_dominance_iff (P0m := P0m) (P1m := P1m) h hr hd2 hT1 hT2 h1 h2
    hd1.le).2 ⟨hd1, hth⟩
  have hT : T2 < T1 := (exercise_10_8_ii h hr hT1 hT2 h1 h2).2.2.1 hd1
  have hG2 : 0 < ta8G₂ r Pd2 Pd C T1 T2 T2 := by
    unfold ta8G₂
    rw [ta8_phi2_eq hr]
    have : Real.exp (-r * T1) < Real.exp (-r * T2) := pp_exp_lt hr hT
    have e : Pd2 * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r + Pd * Real.exp (-r * T1) / r -
        C T2 * Real.exp (-r * T2) - (Pd * Real.exp (-r * T2) / r - C T2 * Real.exp (-r * T2)) =
        (Pd2 - Pd) * (Real.exp (-r * T2) - Real.exp (-r * T1)) / r := by ring
    rw [e]
    exact div_pos (mul_pos (by linarith) (by linarith)) hr
  exact ⟨hdom, ta8_first_of_dom (ta8_phi2_cont hr h Pd2 Pd T1 T2) hT2 hdom hG2.le h01⟩

/-- **Exercise 10.8 (v), no efficiency effect** (Tirole, p. 404). If the innovation is
nondrastic (`Π₁ᵈ > 0`) and the efficiency effect fails or binds (`Π₁ᵐ ≤ Π₁ᵈ + Π₂ᵈ`), then
whatever the adoption-cost path, the entrant's gain from leading exceeds the incumbent's on
`[0, T₂ᶠ]` and (if the incumbent does not want to adopt at date `0`) the entrant adopts first.
This generalises `exercise_10_8_iv_entrant_first` (binding case). -/
theorem exercise_10_8_v_no_efficiency {r : ℝ} {C C' : ℝ → ℝ} (h : TaCost C C') (hr : 0 < r)
    {P0m P1m Pd Pd1 Pd2 T1 T2 : ℝ} (hd1 : 0 < Pd1) (hd2 : Pd < Pd2) (heff : P1m ≤ Pd1 + Pd2)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (h1 : r * C T1 + |C' T1| = Pd - Pd1)
    (h2 : r * C T2 + |C' T2| = Pd) (h01 : ta8G₁ r P0m P1m Pd1 Pd C T1 T2 0 < 0) :
    (∀ t, 0 ≤ t → t ≤ T2 → ta8G₁ r P0m P1m Pd1 Pd C T1 T2 t < ta8G₂ r Pd2 Pd C T1 T2 t) ∧
      Ta8First (ta8G₂ r Pd2 Pd C T1 T2) (ta8G₁ r P0m P1m Pd1 Pd C T1 T2) := by
  have hΔ := (exercise_10_8_v_delta h hr hd2 hT1 hT2 h1 h2).2.1 hd1
  have hone : Real.exp (-r * T2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hm : (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hd : (P1m - Pd1 - Pd2) * (1 - Real.exp (-r * T2)) / r ≤ 0 := by
    have := div_le_div_of_nonneg_right hm hr.le
    rwa [zero_div] at this
  exact exercise_10_8_v_nondrastic h hr hd1 hd2 hT1 hT2 h1 h2 (by linarith) h01

/-- The gains from leading with `r = 1` and the cost path `C(t) = C₀e^{−t}`, in closed form in
`x = e^{−t}`, `u₁ = e^{−T₁ᶠ}`, `u₂ = e^{−T₂ᶠ}` (used for the instances of Exercise 10.8 (v)). -/
theorem ta8_exp_gains (C0 P0m P1m Pd1 Pd Pd2 T1 T2 t : ℝ) :
    ta8G₁ 1 P0m P1m Pd1 Pd (fun s => C0 * Real.exp (-1 * s)) T1 T2 t =
      P1m * (Real.exp (-1 * t) - Real.exp (-1 * T2)) + Pd * Real.exp (-1 * T2) -
        C0 * Real.exp (-1 * t) ^ 2 - (Pd1 * (Real.exp (-1 * t) - Real.exp (-1 * T1)) +
          Pd * Real.exp (-1 * T1) - C0 * Real.exp (-1 * T1) ^ 2) ∧
    ta8G₂ 1 Pd2 Pd (fun s => C0 * Real.exp (-1 * s)) T1 T2 t =
      Pd2 * (Real.exp (-1 * t) - Real.exp (-1 * T1)) + Pd * Real.exp (-1 * T1) -
        C0 * Real.exp (-1 * t) ^ 2 - (Pd * Real.exp (-1 * T2) - C0 * Real.exp (-1 * T2) ^ 2) := by
  constructor
  · unfold ta8G₁
    rw [ta8_phi1_eq one_pos]
    ring
  · unfold ta8G₂
    rw [ta8_phi2_eq one_pos]
    ring

/-- **Exercise 10.8 (v), the Answer's case: an instance** (Tirole, p. 418). Bertrand flows with
the new technology letting only the entrant undercut: the incumbent earns `1` until the entrant
adopts and `0` afterwards, whether or not it adopts itself; with `C(t) = e^{−t}`, adopting at any
date strictly lowers the incumbent's payoff, whatever the entrant does: only the entrant ever
adopts. -/
theorem exercise_10_8_v_cbar_instance :
    (∀ y, (fun (_ y : Bool) => if y then (0 : ℝ) else 1) true y =
      (fun (_ y : Bool) => if y then (0 : ℝ) else 1) false y) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ e : Option ℝ,
        taIncPay 1 (fun _ y => if y then 0 else 1) (fun t => Real.exp (-1 * t)) (some x) e <
          taIncPay 1 (fun _ y => if y then 0 else 1) (fun t => Real.exp (-1 * t)) none e :=
  ⟨fun _ => rfl, fun _ hx e => exercise_10_8_v (fun _ => rfl) (fun _ _ => Real.exp_pos _) hx e⟩

/-- **Exercise 10.8 (v), drastic innovation without an efficiency effect: an instance.** `r = 1`,
`C(t) = 4e^{−t}`, `Π₀ᵐ = 1`, `Π₁ᵐ = 5/2`, `Π₁ᵈ = 0`, `Πᵈ = 2`, `Π₂ᵈ = 3`: `T₁ᶠ = T₂ᶠ = ln 4`,
no firm wants to adopt at date `0`, the efficiency effect fails (`5/2 < 0 + 3`), and the entrant
adopts first (`exercise_10_8_v_entrant_first_iff`). -/
theorem exercise_10_8_v_drastic_instance :
    ¬ EfficiencyEffect (5 / 2) 0 3 ∧
      ta8G₁ 1 1 (5 / 2) 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 ∧
      ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 ∧
      Ta8First (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4))
        (ta8G₁ 1 1 (5 / 2) 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have h4 : 1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| =
      2 - 0 := by rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h01 : ta8G₁ 1 1 (5 / 2) 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4)
      (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 (5 / 2) 0 2 3 _ _ 0).1, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have h02 : ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 (5 / 2) 0 2 3 _ _ 0).2, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have hne : ¬ EfficiencyEffect (5 / 2) 0 3 := by unfold EfficiencyEffect; norm_num
  exact ⟨hne, h01, h02, ((exercise_10_8_v_entrant_first_iff hC one_pos
    (by norm_num : (2 : ℝ) < 3) hl.le hl h4 (by rw [sub_zero] at h4; exact h4) h01 h02).1).2 hne⟩

/-- **Exercise 10.8 (v), drastic innovation with a strict efficiency effect: an instance.** The
data of `exercise_10_8_iv_instance` (`Π₁ᵐ = 4 > 0 + 3`): the incumbent adopts first
(`exercise_10_8_v_entrant_first_iff`), so the entrant does not (`ta8_first_exclusive`). -/
theorem exercise_10_8_v_drastic_incumbent_instance :
    0 + (3 : ℝ) < 4 ∧
      Ta8First (ta8G₁ 1 1 4 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4))
        (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4)) ∧
      ¬ Ta8First (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4))
        (ta8G₁ 1 1 4 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have h4 : 1 * (4 * Real.exp (-1 * Real.log 4)) + |-1 * 4 * Real.exp (-1 * Real.log 4)| =
      2 - 0 := by rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h01 : ta8G₁ 1 1 4 0 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 4 0 2 3 _ _ 0).1, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have h02 : ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 4) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 4 0 2 3 _ _ 0).2, mul_zero, Real.exp_zero, e 4 (by norm_num)]
    norm_num
  have hm := exercise_10_8_v_entrant_first_iff hC one_pos (by norm_num : (2 : ℝ) < 3) hl.le hl h4
    (by rw [sub_zero] at h4; exact h4) h01 h02
  have hi := hm.2.1.2 (by norm_num)
  exact ⟨by norm_num, hi, fun he => ta8_first_exclusive he hi⟩

/-- **Exercise 10.8 (v), nondrastic innovation with a strict efficiency effect, entrant first:
an instance (the faster-second handicap wins).** `r = 1`, `C(t) = 2e^{−t}`, `Π₀ᵐ = 1`,
`Π₁ᵐ = 15/4`, `Π₁ᵈ = 1`, `Πᵈ = 2`, `Π₂ᵈ = 5/2`: `T₁ᶠ = ln 4`, `T₂ᶠ = ln 2`; the efficiency effect
holds strictly (`1 + 5/2 < 15/4`), yet `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−T₂ᶠ}) = 1/8 < Δ = 1/4`, the
incumbent does not want to adopt at date `0`, and the entrant adopts first
(`exercise_10_8_v_nondrastic`). -/
theorem exercise_10_8_v_handicap_instance :
    (1 : ℝ) + 5 / 2 < 15 / 4 ∧ (0 : ℝ) < 1 ∧
      (15 / 4 - 1 - 5 / 2) * (1 - Real.exp (-1 * Real.log 2)) / 1 <
        ta8Delta 1 2 1 (5 / 2) (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2) ∧
      ta8G₁ 1 1 (15 / 4) 1 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2) 0 < 0 ∧
      Ta8First (ta8G₂ 1 (5 / 2) 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2))
        (ta8G₁ 1 1 (15 / 4) 1 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 2) (a := 1) (by norm_num) one_pos
  have h1 : 1 * (2 * Real.exp (-1 * Real.log 4)) + |-1 * 2 * Real.exp (-1 * Real.log 4)| =
      2 - 1 := by rw [e 4 (by norm_num)]; norm_num [abs_of_neg]
  have h2 : 1 * (2 * Real.exp (-1 * Real.log 2)) + |-1 * 2 * Real.exp (-1 * Real.log 2)| = 2 := by
    rw [e 2 (by norm_num)]; norm_num [abs_of_neg]
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hth : (15 / 4 - 1 - 5 / 2) * (1 - Real.exp (-1 * Real.log 2)) / 1 <
      ta8Delta 1 2 1 (5 / 2) (fun s => 2 * Real.exp (-1 * s)) (Real.log 4) (Real.log 2) := by
    unfold ta8Delta taLeader
    beta_reduce
    rw [e 4 (by norm_num), e 2 (by norm_num)]
    norm_num
  have h01 : ta8G₁ 1 1 (15 / 4) 1 2 (fun s => 2 * Real.exp (-1 * s)) (Real.log 4)
      (Real.log 2) 0 < 0 := by
    rw [(ta8_exp_gains 2 1 (15 / 4) 1 2 (5 / 2) _ _ 0).1, mul_zero, Real.exp_zero,
      e 4 (by norm_num), e 2 (by norm_num)]
    norm_num
  exact ⟨by norm_num, one_pos, hth, h01,
    (exercise_10_8_v_nondrastic hC one_pos one_pos (by norm_num : (2 : ℝ) < 5 / 2) hl4 hl2
      h1 h2 hth h01).2⟩

/-- **Exercise 10.8 (v), nondrastic innovation with a strict efficiency effect, incumbent first:
an instance.** `r = 1`, `C(t) = 4e^{−t}`, `Π₀ᵐ = 1`, `Π₁ᵐ = 5`, `Π₁ᵈ = 1`, `Πᵈ = 2`, `Π₂ᵈ = 3`:
`T₁ᶠ = ln 8`, `T₂ᶠ = ln 4`; `G₁ − G₂ = e^{−t} − 7/16 > 0` on `[0, ln 2]`, `G₁(ln 2) = 3/16`, the
entrant does not want to adopt at date `0`, and the incumbent adopts first. Together with
`exercise_10_8_v_handicap_instance`: under a strict efficiency effect with `Π₁ᵈ > 0` either firm
can adopt first. -/
theorem exercise_10_8_v_nondrastic_incumbent_instance :
    (1 : ℝ) + 3 < 5 ∧ (0 : ℝ) < 1 ∧
      Ta8First (ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4))
        (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4)) ∧
      ¬ Ta8First (ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4))
        (ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4)) := by
  have e : ∀ x : ℝ, 0 < x → Real.exp (-1 * Real.log x) = x⁻¹ := fun x hx => by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hx]
  have hC := ta_exp_cost (C0 := 4) (a := 1) (by norm_num) one_pos
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdom : ∀ u, 0 ≤ u → u ≤ Real.log 2 →
      ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4) u <
        ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4) u := by
    intro u _ hu
    rw [(ta8_exp_gains 4 1 5 1 2 3 _ _ u).1, (ta8_exp_gains 4 1 5 1 2 3 _ _ u).2,
      e 4 (by norm_num), e 8 (by norm_num)]
    have hx : Real.exp (-1 * Real.log 2) ≤ Real.exp (-1 * u) := Real.exp_le_exp.2 (by linarith)
    rw [e 2 (by norm_num), neg_one_mul] at hx
    norm_num
    linarith
  have hG1 : 0 ≤ ta8G₁ 1 1 5 1 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4)
      (Real.log 2) := by
    rw [(ta8_exp_gains 4 1 5 1 2 3 _ _ _).1, e 4 (by norm_num), e 8 (by norm_num),
      e 2 (by norm_num)]
    norm_num
  have h02 : ta8G₂ 1 3 2 (fun s => 4 * Real.exp (-1 * s)) (Real.log 8) (Real.log 4) 0 < 0 := by
    rw [(ta8_exp_gains 4 1 5 1 2 3 _ _ 0).2, mul_zero, Real.exp_zero, e 4 (by norm_num),
      e 8 (by norm_num)]
    norm_num
  have hi := ta8_first_of_dom (ta8_phi1_cont one_pos hC 1 5 1 2 (Real.log 8) (Real.log 4)) hl2
    hdom hG1 h02
  exact ⟨by norm_num, one_pos, hi, fun he => ta8_first_exclusive he hi⟩

end TIO.ResearchDevelopment
