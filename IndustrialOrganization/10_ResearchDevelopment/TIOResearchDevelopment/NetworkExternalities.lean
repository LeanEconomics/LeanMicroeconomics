/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Network externalities, standardization and compatibility

Tirole, §10.6 (pp. 404-409): §10.6.1 The Demand Side: Users' Coordination of Expectations,
§10.6.2 The Supply Side: Sponsorship and Strategic Behavior, equations (10.2) and (10.3),
Figure 10.2, footnotes 38-50; §10.7 Concluding Remarks (verbal).

* **The coordination game (p. 406).** Two users choose simultaneously between the old and the
  new technology (`neCoordPay`; `true` = adopt the new one), with network utilities `u(q)`,
  `v(q)` and `u(2) > u(1)`, `v(2) > v(1)`, `u(2) > v(1)`, `v(2) > u(1)` (`NeCoordHyp`). The
  pure Nash equilibria (Ch 5's `IsNashPair`) are exactly the two coordinated profiles
  (`claim_10_6_a`). Footnote 43: the mixed equilibrium `σ* = (u(2) − v(1))/((u(2) − v(1)) +
  (v(2) − u(1)))` gives both users strictly less than either pure equilibrium, and the mixed
  equilibria are exactly the two pure ones and `(σ*, σ*)` (`footnote_10_43`,
  `footnote_10_43_all`; mixed strategies bridged to `IsNashPair` on `[0, 1]`). Excess inertia and
  excess momentum as Pareto-dominated equilibria (`claim_10_6_b_inertia`,
  `claim_10_6_b_momentum`, with instances). Footnote 44 in a game with immediate response:
  "do not initiate, follow" is weakly dominant when `u(2) ≥ v(2)` (`footnote_10_44`), and not
  when `v(2) > u(2)` (`footnote_10_44_inertia`).
* **The bandwagon model (pp. 406-407).** Types `θ ∈ [0, 1]` uniform, two dates, irreversible
  switching. Pure strategies are `Option (Bool × Bool)`: `none` switches at date 1, `some (x, y)`
  waits and at date 2 switches iff `x` (the other switched at date 1) or `y` (he did not). The
  realised payoff `neBWReal`, the interim payoff against the cutoff profile `(θ*, θ**)`
  (`neBWPay`, probabilities `θ*`, `θ** − θ*`, `1 − θ**`: `ne_bw_probs`). The solution concept
  (`NeBWPBE`): every type's prescribed strategy is optimal among ALL pure strategies at the
  interim stage, and its date-2 choices are optimal at both date-2 information sets for any
  beliefs. Indifference equations (10.2), (10.3) (`eq_10_2`, `eq_10_3`) and their necessity in
  any interior cutoff equilibrium (`eq_10_2_eqm`, `eq_10_3_eqm`); dominance of the fourth
  strategy (`claim_10_6_c`, plus the unlisted fifth one); the incentive-compatibility
  monotonicity (`claim_10_6_d`); the consequences of (10.3) (`claim_10_6_e`); existence of an
  equilibrium with `0 < θ* < θ** < 1` (`claim_10_6_f`, `figure_10_2`) under `NeBWHyp`, with the
  linear instance `ne_bw_instance`; excess inertia in that equilibrium (`claim_10_6_g`).
* **Katz-Shapiro (pp. 408-409).** Generalised prices and the Cournot profit (`claim_10_6_h`,
  `ne_ks_network_as_cost`); global best responses (`ne_ks_br_iff`), Nash equilibrium given
  expectations (`KsNash`, bridged to `IsNashPair`; `claim_10_6_i_given`, `claim_10_6_i_interior`),
  fulfilled-expectations equilibria for `v(q) = v₀ + βq`: unique when incompatible for
  `0 ≤ β < 1` (`claim_10_6_i_incompat`), unique when compatible for `0 ≤ β < 3/2`
  (`claim_10_6_i_compat`), compatible total output strictly higher for `0 < β < 1`
  (`claim_10_6_i_total`), and multiplicity for `1 ≤ β < 2` (`footnote_10_50`).

Departures (see the corrections file): the bandwagon existence uses two monotonicity hypotheses
not in the text (`v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` nondecreasing) plus continuity;
"dominated" (fourth strategy) and the incentive-compatibility claim are proved against cutoff
profiles; footnote 44 is read in the excess-momentum case; Katz-Shapiro is proved for linear
`v` only (the general case is OPEN).
-/

namespace TIO.ResearchDevelopment

/-! ### §10.6.1: the simultaneous coordination game (p. 406) -/

/-- **Model** (Tirole, §10.6.1, p. 406). A user's utility when he chooses `own` (`true` = adopt
the new technology) and the other user chooses `other`: `v(2)` or `v(1)` with the new
technology, `u(1)` or `u(2)` with the old one (`q` is the size of the user's network). -/
def neCoordPay (u v : ℕ → ℝ) (own other : Bool) : ℝ :=
  if own then (if other then v 2 else v 1) else (if other then u 1 else u 2)

/-- **Model hypotheses** (Tirole, §10.6.1, p. 406): positive network externalities
`u(2) > u(1)`, `v(2) > v(1)`, and both users prefer to coordinate, `u(2) > v(1)`, `v(2) > u(1)`.
-/
structure NeCoordHyp (u v : ℕ → ℝ) : Prop where
  u_mono : u 1 < u 2
  v_mono : v 1 < v 2
  old_coord : v 1 < u 2
  new_coord : u 1 < v 2

/-- An instance of `NeCoordHyp`: `u(q) = q`, `v(q) = q + 1/2`. -/
theorem ne_coordHyp_instance : NeCoordHyp (fun q => (q : ℝ)) (fun q => (q : ℝ) + 1 / 2) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Claim** (Tirole, §10.6.1, p. 406). With simultaneous choices there are exactly two
pure-strategy Nash equilibria: both stick with the old technology, or both adopt the new one. -/
theorem claim_10_6_a {u v : ℕ → ℝ} (h : NeCoordHyp u v) (a b : Bool) :
    TIO.ShortRunPriceCompetition.IsNashPair (neCoordPay u v) (neCoordPay u v) a b ↔ a = b := by
  have h3 := h.old_coord
  have h4 := h.new_coord
  have pff : neCoordPay u v false false = u 2 := rfl
  have ptf : neCoordPay u v true false = v 1 := rfl
  have pft : neCoordPay u v false true = u 1 := rfl
  have ptt : neCoordPay u v true true = v 2 := rfl
  unfold TIO.ShortRunPriceCompetition.IsNashPair
  rw [Bool.forall_bool, Bool.forall_bool]
  cases a <;> cases b
  · exact iff_of_true ⟨⟨le_rfl, by rw [pff, ptf]; exact h3.le⟩,
      ⟨le_rfl, by rw [pff, ptf]; exact h3.le⟩⟩ rfl
  · refine iff_of_false (fun hN => ?_) (by decide)
    have := hN.1.2
    rw [pft, ptt] at this
    linarith
  · refine iff_of_false (fun hN => ?_) (by decide)
    have := hN.1.1
    rw [pff, ptf] at this
    linarith
  · exact iff_of_true ⟨⟨by rw [pft, ptt]; exact h4.le, le_rfl⟩,
      ⟨by rw [pft, ptt]; exact h4.le, le_rfl⟩⟩ rfl

/-- Expected utility of a user adopting with probability `s` when the other adopts with
probability `t` (mixed strategies of the coordination game). -/
def neMixPay (u v : ℕ → ℝ) (s t : ℝ) : ℝ :=
  s * (t * v 2 + (1 - t) * v 1) + (1 - s) * (t * u 1 + (1 - t) * u 2)

/-- Gain from adopting rather than sticking when the other adopts with probability `t`. -/
def neMixGain (u v : ℕ → ℝ) (t : ℝ) : ℝ :=
  t * (v 2 - u 1) + (1 - t) * (v 1 - u 2)

/-- The mixed-strategy equilibrium probability of adoption (footnote 43). -/
noncomputable def neMixStar (u v : ℕ → ℝ) : ℝ :=
  (u 2 - v 1) / ((u 2 - v 1) + (v 2 - u 1))

/-- A mixed-strategy Nash equilibrium of the coordination game: adoption probabilities in
`[0, 1]` that are mutual best responses among all mixed strategies. -/
def NeMixEqm (u v : ℕ → ℝ) (s t : ℝ) : Prop :=
  s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ s' ∈ Set.Icc (0 : ℝ) 1, neMixPay u v s' t ≤ neMixPay u v s t) ∧
    ∀ t' ∈ Set.Icc (0 : ℝ) 1, neMixPay u v t' s ≤ neMixPay u v t s

/-- Bridge: a mixed equilibrium is Ch 5's `IsNashPair` on the strategy set `[0, 1]`. -/
theorem ne_mixEqm_iff_isNashPair (u v : ℕ → ℝ) (s t : Set.Icc (0 : ℝ) 1) :
    NeMixEqm u v s t ↔ TIO.ShortRunPriceCompetition.IsNashPair
      (fun x y : Set.Icc (0 : ℝ) 1 => neMixPay u v x y)
      (fun x y : Set.Icc (0 : ℝ) 1 => neMixPay u v x y) s t := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun b => h1 b b.2, fun b => h2 b b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s.2, t.2, fun s' hs' => h1 ⟨s', hs'⟩, fun t' ht' => h2 ⟨t', ht'⟩⟩

/-- Bridge: pure strategies are the degenerate mixed strategies. -/
theorem ne_mixPay_pure (u v : ℕ → ℝ) (a b : Bool) :
    neMixPay u v (if a then 1 else 0) (if b then 1 else 0) = neCoordPay u v a b := by
  cases a <;> cases b <;> simp [neMixPay, neCoordPay]

/-- The expected utility is affine in the own adoption probability, with slope `neMixGain`. -/
theorem ne_mixPay_eq (u v : ℕ → ℝ) (s t : ℝ) :
    neMixPay u v s t = s * neMixGain u v t + (t * u 1 + (1 - t) * u 2) := by
  unfold neMixPay neMixGain; ring

/-- Global best responses in mixed strategies: `s` is optimal against `t` iff it adopts surely
when the gain is positive and sticks surely when the gain is negative. -/
theorem ne_mix_br_iff (u v : ℕ → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (∀ s' ∈ Set.Icc (0 : ℝ) 1, neMixPay u v s' t ≤ neMixPay u v s t) ↔
      (0 < neMixGain u v t → s = 1) ∧ (neMixGain u v t < 0 → s = 0) := by
  simp only [ne_mixPay_eq]
  obtain ⟨hs0, hs1⟩ := hs
  constructor
  · intro h
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have := h 1 ⟨zero_le_one, le_rfl⟩
      nlinarith
    · have := h 0 ⟨le_rfl, zero_le_one⟩
      nlinarith
  · rintro ⟨hp, hn⟩ s' ⟨hs'0, hs'1⟩
    rcases lt_trichotomy (neMixGain u v t) 0 with hg | hg | hg
    · rw [hn hg]; nlinarith
    · rw [hg]; simp
    · rw [hp hg]; nlinarith

/-- The gain from adopting, as an affine function of `t` with root `σ*`. -/
theorem ne_mixGain_eq {u v : ℕ → ℝ} (h : NeCoordHyp u v) (t : ℝ) :
    neMixGain u v t = ((u 2 - v 1) + (v 2 - u 1)) * (t - neMixStar u v) := by
  have hK : (u 2 - v 1) + (v 2 - u 1) ≠ 0 := by linarith [h.old_coord, h.new_coord]
  unfold neMixGain neMixStar
  field_simp
  ring

/-- `σ* ∈ (0, 1)`. -/
theorem ne_mixStar_mem {u v : ℕ → ℝ} (h : NeCoordHyp u v) :
    0 < neMixStar u v ∧ neMixStar u v < 1 := by
  have h1 : 0 < u 2 - v 1 := by linarith [h.old_coord]
  have h2 : 0 < v 2 - u 1 := by linarith [h.new_coord]
  unfold neMixStar
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

/-- **Footnote 43** (Tirole, §10.6.1, p. 406). There is also a mixed-strategy equilibrium
`(σ*, σ*)`, `σ* ∈ (0, 1)`, and it gives both users a strictly lower expected utility than either
pure-strategy equilibrium (`u(2)` and `v(2)`). -/
theorem footnote_10_43 {u v : ℕ → ℝ} (h : NeCoordHyp u v) :
    neMixStar u v ∈ Set.Ioo (0 : ℝ) 1 ∧ NeMixEqm u v (neMixStar u v) (neMixStar u v) ∧
      neMixPay u v (neMixStar u v) (neMixStar u v) < u 2 ∧
      neMixPay u v (neMixStar u v) (neMixStar u v) < v 2 := by
  obtain ⟨h0, h1⟩ := ne_mixStar_mem h
  have hmem : neMixStar u v ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hg : neMixGain u v (neMixStar u v) = 0 := by rw [ne_mixGain_eq h]; ring
  have hbr := (ne_mix_br_iff u v hmem (neMixStar u v)).2
    ⟨fun hp => absurd hp (by rw [hg]; exact lt_irrefl 0),
     fun hn => absurd hn (by rw [hg]; exact lt_irrefl 0)⟩
  refine ⟨⟨h0, h1⟩, ⟨hmem, hmem, hbr, hbr⟩, ?_, ?_⟩
  · rw [ne_mixPay_eq, hg]
    nlinarith [h.u_mono]
  · have hg' : neMixPay u v (neMixStar u v) (neMixStar u v) =
        neMixStar u v * v 2 + (1 - neMixStar u v) * v 1 := by
      unfold neMixPay
      have : neMixStar u v * (neMixStar u v * v 2 + (1 - neMixStar u v) * v 1) +
          (1 - neMixStar u v) * (neMixStar u v * u 1 + (1 - neMixStar u v) * u 2) =
          neMixStar u v * (neMixStar u v * v 2 + (1 - neMixStar u v) * v 1) +
          (1 - neMixStar u v) * (neMixStar u v * v 2 + (1 - neMixStar u v) * v 1) := by
        have := hg; unfold neMixGain at this
        linear_combination (-(1 - neMixStar u v)) * this
      rw [this]; ring
    rw [hg']
    nlinarith [h.v_mono]

/-- **Footnote 43**, complete list (Tirole, §10.6.1, p. 406): the mixed-strategy equilibria are
exactly the two pure ones and `(σ*, σ*)`. -/
theorem footnote_10_43_all {u v : ℕ → ℝ} (h : NeCoordHyp u v) (s t : ℝ) :
    NeMixEqm u v s t ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) ∨
      (s = neMixStar u v ∧ t = neMixStar u v) := by
  obtain ⟨h0, h1⟩ := ne_mixStar_mem h
  have hK : 0 < (u 2 - v 1) + (v 2 - u 1) := by linarith [h.old_coord, h.new_coord]
  have hgs : ∀ x, 0 < neMixGain u v x ↔ neMixStar u v < x := fun x => by
    rw [ne_mixGain_eq h]
    constructor
    · intro hx; by_contra hc; have := not_lt.1 hc; nlinarith
    · intro hx; nlinarith
  have hgn : ∀ x, neMixGain u v x < 0 ↔ x < neMixStar u v := fun x => by
    rw [ne_mixGain_eq h]
    constructor
    · intro hx; by_contra hc; have := not_lt.1 hc; nlinarith
    · intro hx; nlinarith
  constructor
  · rintro ⟨hs, ht, h1', h2'⟩
    obtain ⟨hp1, hn1⟩ := (ne_mix_br_iff u v hs t).1 h1'
    obtain ⟨hp2, hn2⟩ := (ne_mix_br_iff u v ht s).1 h2'
    rcases lt_trichotomy t (neMixStar u v) with ht' | ht' | ht'
    · have hs0 := hn1 ((hgn t).2 ht')
      have := hn2 ((hgn s).2 (by rw [hs0]; exact h0))
      exact Or.inl ⟨hs0, this⟩
    · rcases lt_trichotomy s (neMixStar u v) with hs' | hs' | hs'
      · have := hn2 ((hgn s).2 hs'); linarith
      · exact Or.inr (Or.inr ⟨hs', ht'⟩)
      · have := hp2 ((hgs s).2 hs'); linarith
    · have hs1 := hp1 ((hgs t).2 ht')
      have := hp2 ((hgs s).2 (by rw [hs1]; exact h1))
      exact Or.inr (Or.inl ⟨hs1, this⟩)
  · have hm : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ((0 < neMixGain u v y → x = 1) ∧ (neMixGain u v y < 0 → x = 0)) →
        ((0 < neMixGain u v x → y = 1) ∧ (neMixGain u v x < 0 → y = 0)) → NeMixEqm u v x y :=
      fun x hx y hy hxy hyx =>
        ⟨hx, hy, (ne_mix_br_iff u v hx y).2 hxy, (ne_mix_br_iff u v hy x).2 hyx⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine hm 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ ⟨fun hp => ?_, fun _ => rfl⟩
        ⟨fun hp => ?_, fun _ => rfl⟩ <;> (have := (hgs 0).1 hp; linarith)
    · refine hm 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ ⟨fun _ => rfl, fun hn => ?_⟩
        ⟨fun _ => rfl, fun hn => ?_⟩ <;> (have := (hgn 1).1 hn; linarith)
    · have hmem : neMixStar u v ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
      refine hm _ hmem _ hmem ⟨fun hp => ?_, fun hn => ?_⟩ ⟨fun hp => ?_, fun hn => ?_⟩ <;>
        first | (have := (hgs _).1 hp; linarith) | (have := (hgn _).1 hn; linarith)

/-- **Excess inertia** (Tirole, §10.6.1, p. 406): `v(2) > u(2)` but both users stick with the
old technology in equilibrium. -/
def NeExcessInertia (u v : ℕ → ℝ) : Prop :=
  u 2 < v 2 ∧
    TIO.ShortRunPriceCompetition.IsNashPair (neCoordPay u v) (neCoordPay u v) false false

/-- **Excess momentum** (Tirole, §10.6.1, p. 406): `u(2) > v(2)` but both users switch to the
new technology in equilibrium. -/
def NeExcessMomentum (u v : ℕ → ℝ) : Prop :=
  v 2 < u 2 ∧
    TIO.ShortRunPriceCompetition.IsNashPair (neCoordPay u v) (neCoordPay u v) true true

/-- **Claim** (Tirole, §10.6.1, p. 406): excess inertia. If `v(2) > u(2)`, the profile in which
both stick with the old technology is an equilibrium, and coordinating on the new technology is
Pareto superior (each user strictly gains). -/
theorem claim_10_6_b_inertia {u v : ℕ → ℝ} (h : NeCoordHyp u v) (hv : u 2 < v 2) :
    NeExcessInertia u v ∧ neCoordPay u v false false < neCoordPay u v true true :=
  ⟨⟨hv, (claim_10_6_a h false false).2 rfl⟩, by simpa [neCoordPay] using hv⟩

/-- **Claim** (Tirole, §10.6.1, p. 406): excess momentum. If `u(2) > v(2)`, the profile in which
both switch is an equilibrium, and staying with the old technology is Pareto superior. -/
theorem claim_10_6_b_momentum {u v : ℕ → ℝ} (h : NeCoordHyp u v) (hu : v 2 < u 2) :
    NeExcessMomentum u v ∧ neCoordPay u v true true < neCoordPay u v false false :=
  ⟨⟨hu, (claim_10_6_a h true true).2 rfl⟩, by simpa [neCoordPay] using hu⟩

/-- Instances: excess inertia with `u(q) = q + 1/2`, `v(q) = q + 1`, and excess momentum with
`u(q) = q + 1`, `v(q) = q + 1/2`. -/
theorem ne_excess_instances :
    NeExcessInertia (fun q => (q : ℝ) + 1 / 2) (fun q => (q : ℝ) + 1) ∧
      NeExcessMomentum (fun q => (q : ℝ) + 1) (fun q => (q : ℝ) + 1 / 2) := by
  refine ⟨(claim_10_6_b_inertia ⟨?_, ?_, ?_, ?_⟩ ?_).1,
    (claim_10_6_b_momentum ⟨?_, ?_, ?_, ?_⟩ ?_).1⟩ <;> norm_num

/-- Whether a user ends up switching in the game with immediate response (footnote 44). A
strategy is `(initiate, follow)`: switch at once, or wait and follow immediately iff `follow`
when the other initiates. -/
def neImmSwitch (s s' : Bool × Bool) : Bool :=
  s.1 || (s'.1 && s.2)

/-- Realised utility in the game with immediate response (footnote 44). -/
def neImmPay (u v : ℕ → ℝ) (s s' : Bool × Bool) : ℝ :=
  if neImmSwitch s s' then (if neImmSwitch s' s then v 2 else v 1)
  else (if neImmSwitch s' s then u 1 else u 2)

/-- **Footnote 44** (Tirole, §10.6.1, p. 406). With immediate response to the other user's
switch, and in the excess-momentum case `u(2) > v(2)`, it is a weakly dominant strategy not to
initiate the switching process (and to follow if the other initiates): this strategy does at
least as well as every strategy against every strategy, and strictly better than initiating
against a user who does not initiate. -/
theorem footnote_10_44 {u v : ℕ → ℝ} (h : NeCoordHyp u v) (hm : v 2 < u 2) :
    (∀ s s', neImmPay u v s s' ≤ neImmPay u v (false, true) s') ∧
      ∀ r r', neImmPay u v (true, r) (false, r') < neImmPay u v (false, true) (false, r') := by
  have h1 := h.v_mono
  have h2 := h.new_coord
  refine ⟨fun s s' => ?_, fun r r' => ?_⟩
  · obtain ⟨a, b⟩ := s
    obtain ⟨c, d⟩ := s'
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [neImmPay, neImmSwitch] <;> linarith
  · cases r <;> cases r' <;> simp [neImmPay, neImmSwitch] <;> linarith

/-- **Footnote 44**, scope (Tirole, §10.6.1, p. 406): in the excess-inertia case `v(2) > u(2)`,
not initiating is NOT weakly dominant: against a follower, initiating does strictly better. -/
theorem footnote_10_44_inertia (u v : ℕ → ℝ) (hv : u 2 < v 2) (r : Bool) :
    neImmPay u v (false, r) (false, true) < neImmPay u v (true, r) (false, true) := by
  cases r <;> simpa [neImmPay, neImmSwitch] using hv

/-! ### §10.6.1: the Farrell-Saloner bandwagon model (pp. 406-407) -/

/-- **Strategy 1** (Tirole, p. 407): never switch. -/
def neS1 : Option (Bool × Bool) := some (false, false)

/-- **Strategy 2** (Tirole, p. 407): switch at date 2 iff the other switched at date 1. -/
def neS2 : Option (Bool × Bool) := some (true, false)

/-- **Strategy 3** (Tirole, p. 407): switch at date 1. -/
def neS3 : Option (Bool × Bool) := none

/-- Whether a user playing `s` against `s'` has switched by the end of date 2. A pure strategy
is `none` (switch at date 1) or `some (x, y)`: do not switch at date 1; at date 2 switch iff `x`
when the other switched at date 1 and iff `y` when he did not. -/
def neSwitches (s s' : Option (Bool × Bool)) : Bool :=
  match s with
  | none => true
  | some (x, y) => if s'.isNone then x else y

/-- **Model** (Tirole, §10.6.1, pp. 406-407). Realised payoff (accruing at the end of date 2)
of a user with utilities `u(1), u(2), v(1), v(2)` playing `s` against `s'`. -/
def neBWReal (u1 u2 v1 v2 : ℝ) (s s' : Option (Bool × Bool)) : ℝ :=
  if neSwitches s s' then (if neSwitches s' s then v2 else v1)
  else (if neSwitches s' s then u1 else u2)

/-- The symmetric cutoff profile of Figure 10.2: types below `θ*` never switch, types in
`[θ*, θ**)` jump on the bandwagon at date 2, types from `θ**` on switch at date 1. -/
noncomputable def neBWCut (a b θ : ℝ) : Option (Bool × Bool) :=
  if θ < a then neS1 else if θ < b then neS2 else neS3

/-- **Model** (Tirole, §10.6.1, p. 407). Interim expected payoff of type `θ` playing `s` when
the other user's type is uniform on `[0, 1]` and he plays the cutoff profile `(a, b) = (θ*, θ**)`:
he plays strategies 1, 2, 3 with probabilities `a`, `b − a`, `1 − b` (`ne_bw_probs`). -/
def neBWPay (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) (s : Option (Bool × Bool)) : ℝ :=
  a * neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) s neS1 +
    (b - a) * neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) s neS2 +
    (1 - b) * neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) s neS3

/-- Bridge: the probabilities in `neBWPay` are the uniform (Lebesgue) measures of the three type
intervals of the cutoff profile. -/
theorem ne_bw_probs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    MeasureTheory.volume (Set.Ico (0 : ℝ) a) = ENNReal.ofReal a ∧
      MeasureTheory.volume (Set.Ico a b) = ENNReal.ofReal (b - a) ∧
      MeasureTheory.volume (Set.Icc b 1) = ENNReal.ofReal (1 - b) ∧
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
  have := ha; have := hab; have := hb
  simp [Real.volume_Ico, Real.volume_Icc]

/-- Closed form of the interim payoff of a waiting strategy `some (x, y)`. -/
theorem ne_bw_pay_some (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) (x y : Bool) :
    neBWPay U1 U2 V1 V2 a b θ (some (x, y)) =
      b * (if y then V1 θ else U2 θ) + (1 - b) * (if x then V2 θ else U1 θ) := by
  cases x <;> cases y <;>
    simp [neBWPay, neBWReal, neSwitches, neS1, neS2, neS3] <;> ring

/-- Closed form of the interim payoff of switching at date 1. -/
theorem ne_bw_pay_none (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ none = a * V1 θ + (1 - a) * V2 θ := by
  simp [neBWPay, neBWReal, neSwitches, neS1, neS2, neS3]; ring

/-- **Equilibrium (interim optimality)** (Tirole, §10.6.1, p. 407): with cutoffs
`0 ≤ θ* ≤ θ** ≤ 1`, every type's prescribed strategy maximises its interim expected payoff among
ALL pure strategies (switch at date 1, or any date-2 contingent plan). -/
def NeBWEqm (U1 U2 V1 V2 : ℝ → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s,
    neBWPay U1 U2 V1 V2 a b θ s ≤ neBWPay U1 U2 V1 V2 a b θ (neBWCut a b θ)

/-- **Date-2 sequential rationality** (Tirole, p. 407). For a type that waits, its date-2 choice
is optimal at both date-2 information sets: after the other switched at date 1, joining gives
`v(2)` and staying `u(1)`; after the other did not switch, the other (who waits too) does not
switch at date 2 since this user did not switch at date 1, so switching gives `v(1)` and staying
`u(2)`, whatever the belief about the other's type. -/
def NeBWDate2 (U1 U2 V1 V2 : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Bool, neBWCut a b θ = some (x, y) →
    (max (V2 θ) (U1 θ) ≤ if x then V2 θ else U1 θ) ∧
      (max (V1 θ) (U2 θ) ≤ if y then V1 θ else U2 θ)

/-- **Symmetric perfect Bayesian equilibrium** in cutoff strategies (Tirole, p. 407): interim
optimality of every type plus date-2 sequential rationality (beliefs are Bayes: the other's type
is uniform on `[θ**, 1]` after a date-1 switch and on `[0, θ**)` otherwise; date-2 payoffs do
not depend on them). -/
def NeBWPBE (U1 U2 V1 V2 : ℝ → ℝ) (a b : ℝ) : Prop :=
  NeBWEqm U1 U2 V1 V2 a b ∧ NeBWDate2 U1 U2 V1 V2 a b

/-- **Equation (10.2)** (Tirole, §10.6.1, p. 407): against the cutoff profile with `θ** < 1`, a
type is indifferent between strategies 1 and 2 iff `u_θ(1) = v_θ(2)`. -/
theorem eq_10_2 (U1 U2 V1 V2 : ℝ → ℝ) {a b : ℝ} (hb : b < 1) (θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ neS1 = neBWPay U1 U2 V1 V2 a b θ neS2 ↔ U1 θ = V2 θ := by
  simp only [neS1, neS2, ne_bw_pay_some]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    have : (1 - b) * (U1 θ - V2 θ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  · intro h; rw [h]

/-- **Equation (10.3)** (Tirole, §10.6.1, p. 407): a type is indifferent between strategies 2
and 3 iff `v_θ(2)(1 − θ*) + v_θ(1)θ* = v_θ(2)(1 − θ**) + u_θ(2)θ**`. -/
theorem eq_10_3 (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ neS2 = neBWPay U1 U2 V1 V2 a b θ neS3 ↔
      V2 θ * (1 - a) + V1 θ * a = V2 θ * (1 - b) + U2 θ * b := by
  simp only [neS2, neS3, ne_bw_pay_some, ne_bw_pay_none]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- A continuous function that is `≤ 0` on `[l, c)` is `≤ 0` at `c` (for `l < c`). -/
theorem ne_le_of_left {f : ℝ → ℝ} {l c : ℝ} (hlc : l < c) (hf : ContinuousOn f (Set.Icc l c))
    (h : ∀ θ ∈ Set.Ico l c, f θ ≤ 0) : f c ≤ 0 := by
  have hcl : c ∈ closure (Set.Ico l c) := by
    rw [closure_Ico hlc.ne]; exact ⟨hlc.le, le_rfl⟩
  have hw : ContinuousWithinAt f (Set.Ico l c) c :=
    (hf c ⟨hlc.le, le_rfl⟩).mono Set.Ico_subset_Icc_self
  exact ContinuousWithinAt.closure_le hcl hw continuousWithinAt_const h

/-- **Equation (10.2)** in equilibrium (Tirole, p. 407): in any cutoff equilibrium with
`0 < θ* < θ** < 1` and `u_θ(1)`, `v_θ(2)` continuous, `u_{θ*}(1) = v_{θ*}(2)`. -/
theorem eq_10_2_eqm {U1 U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (hU1 : ContinuousOn U1 (Set.Icc 0 1))
    (hV2 : ContinuousOn V2 (Set.Icc 0 1)) (he : NeBWEqm U1 U2 V1 V2 a b) (ha : 0 < a)
    (hab : a < b) (hb : b < 1) : U1 a = V2 a := by
  obtain ⟨-, -, -, hopt⟩ := he
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, neBWPay U1 U2 V1 V2 a b θ neS2 -
      neBWPay U1 U2 V1 V2 a b θ neS1 = (1 - b) * (V2 θ - U1 θ) := fun θ _ => by
    simp only [neS1, neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]; ring
  have hle : V2 a - U1 a ≤ 0 := by
    refine ne_le_of_left (f := fun θ => V2 θ - U1 θ) ha
      ((hV2.sub hU1).mono (Set.Icc_subset_Icc le_rfl (by linarith))) fun θ hθ => ?_
    have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
    have h1 := hopt θ hθ1 neS2
    have hc : neBWCut a b θ = neS1 := by simp [neBWCut, hθ.2]
    rw [hc] at h1
    have := key θ hθ1
    nlinarith
  have hge : 0 ≤ V2 a - U1 a := by
    have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
    have h1 := hopt a ha1 neS1
    have hc : neBWCut a b a = neS2 := by simp [neBWCut, hab]
    rw [hc] at h1
    have := key a ha1
    nlinarith
  linarith

/-- The `θ**`-indifference expression `(θ** − θ*)(v_θ(2) − u_θ(2)) + θ*(v_θ(1) − u_θ(2))`, the
gain of strategy 3 over strategy 2. -/
def neBWG (U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) : ℝ :=
  (b - a) * (V2 θ - U2 θ) + a * (V1 θ - U2 θ)

/-- Strategy 3 minus strategy 2 is `neBWG`. -/
theorem ne_bw_three_two (U1 U2 V1 V2 : ℝ → ℝ) (a b θ : ℝ) :
    neBWPay U1 U2 V1 V2 a b θ neS3 - neBWPay U1 U2 V1 V2 a b θ neS2 = neBWG U2 V1 V2 a b θ := by
  simp only [neS2, neS3, ne_bw_pay_some, ne_bw_pay_none, Bool.false_eq_true, ↓reduceIte, neBWG]
  ring

/-- **Equation (10.3)** in equilibrium (Tirole, p. 407): in any cutoff equilibrium with
`0 < θ* < θ** < 1` and `u_θ(2)`, `v_θ(1)`, `v_θ(2)` continuous, (10.3) holds at `θ**`. -/
theorem eq_10_3_eqm {U1 U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (hU2 : ContinuousOn U2 (Set.Icc 0 1))
    (hV1 : ContinuousOn V1 (Set.Icc 0 1)) (hV2 : ContinuousOn V2 (Set.Icc 0 1))
    (he : NeBWEqm U1 U2 V1 V2 a b) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b := by
  obtain ⟨-, -, -, hopt⟩ := he
  have hG : ContinuousOn (neBWG U2 V1 V2 a b) (Set.Icc a b) := by
    have hs : Set.Icc a b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha.le hb.le
    unfold neBWG
    exact ((continuousOn_const.mul ((hV2.sub hU2).mono hs)).add
      (continuousOn_const.mul ((hV1.sub hU2).mono hs)))
  have hle : neBWG U2 V1 V2 a b b ≤ 0 := by
    refine ne_le_of_left hab hG fun θ hθ => ?_
    have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h1 := hopt θ hθ1 neS3
    have hc : neBWCut a b θ = neS2 := by
      simp [neBWCut, hθ.2, not_lt.2 hθ.1]
    rw [hc] at h1
    have := ne_bw_three_two U1 U2 V1 V2 a b θ
    linarith
  have hge : 0 ≤ neBWG U2 V1 V2 a b b := by
    have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
    have h1 := hopt b hb1 neS2
    have hc : neBWCut a b b = neS3 := by simp [neBWCut, not_lt.2 hab.le]
    rw [hc] at h1
    have := ne_bw_three_two U1 U2 V1 V2 a b b
    linarith
  have h0 : neBWG U2 V1 V2 a b b = 0 := le_antisymm hle hge
  unfold neBWG at h0
  linarith

/-- **Claim** (Tirole, §10.6.1, p. 407): the fourth strategy (switching at date 2 even if the
other user has not switched) is dominated by switching at date 1: against every cutoff profile
`θ* ≤ θ**` it does no better, and strictly worse when `θ* < θ**` and `v_θ(1) < v_θ(2)` (switching
at date 1 raises the probability that the other switches). -/
theorem claim_10_6_c (U1 U2 V1 V2 : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (θ : ℝ)
    (hv : V1 θ ≤ V2 θ) :
    neBWPay U1 U2 V1 V2 a b θ (some (true, true)) ≤ neBWPay U1 U2 V1 V2 a b θ neS3 ∧
      (a < b → V1 θ < V2 θ →
        neBWPay U1 U2 V1 V2 a b θ (some (true, true)) < neBWPay U1 U2 V1 V2 a b θ neS3) := by
  simp only [neS3, ne_bw_pay_some, ne_bw_pay_none, ↓reduceIte]
  refine ⟨by nlinarith, fun h1 h2 => by nlinarith⟩

/-- **Claim** (Tirole, p. 407), the unlisted fifth strategy (wait; at date 2 switch iff the other
did NOT switch at date 1): against every cutoff profile it is never better than both strategy 1
and strategy 3, given positive network externalities. -/
theorem claim_10_6_c_fifth (U1 U2 V1 V2 : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (θ : ℝ)
    (hu : U1 θ < U2 θ) (hv : V1 θ < V2 θ) :
    neBWPay U1 U2 V1 V2 a b θ (some (false, true)) ≤
      max (neBWPay U1 U2 V1 V2 a b θ neS1) (neBWPay U1 U2 V1 V2 a b θ neS3) := by
  simp only [neS1, neS3, ne_bw_pay_some, ne_bw_pay_none, ↓reduceIte, Bool.false_eq_true]
  rcases le_total (V1 θ) (U2 θ) with h | h
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

/-- **Claim** (Tirole, §10.6.1, p. 407): incentive compatibility. Against any cutoff profile
`θ* ≤ θ** ≤ 1`, if `v_θ(2) − u_θ(1)`, `v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` are nondecreasing,
then the gains of strategy 2 over 1 and of strategy 3 over 2 are nondecreasing in `θ`; hence if
a type weakly prefers the later-numbered strategy, so does every higher type. -/
theorem claim_10_6_d {U1 U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h12 : MonotoneOn (fun θ => V2 θ - U1 θ) (Set.Icc 0 1))
    (h22 : MonotoneOn (fun θ => V2 θ - U2 θ) (Set.Icc 0 1))
    (h21 : MonotoneOn (fun θ => V1 θ - U2 θ) (Set.Icc 0 1))
    {θ θ' : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hθ' : θ' ∈ Set.Icc (0 : ℝ) 1) (hle : θ ≤ θ') :
    (neBWPay U1 U2 V1 V2 a b θ neS1 ≤ neBWPay U1 U2 V1 V2 a b θ neS2 →
        neBWPay U1 U2 V1 V2 a b θ' neS1 ≤ neBWPay U1 U2 V1 V2 a b θ' neS2) ∧
      (neBWPay U1 U2 V1 V2 a b θ neS2 ≤ neBWPay U1 U2 V1 V2 a b θ neS3 →
        neBWPay U1 U2 V1 V2 a b θ' neS2 ≤ neBWPay U1 U2 V1 V2 a b θ' neS3) := by
  have m1 := h12 hθ hθ' hle
  have m2 := h22 hθ hθ' hle
  have m3 := h21 hθ hθ' hle
  simp only at m1 m2 m3
  simp only [neS1, neS2, neS3, ne_bw_pay_some, ne_bw_pay_none, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 hb)]
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hab), mul_le_mul_of_nonneg_left m3 ha]

/-- **Claim** (Tirole, §10.6.1, p. 407): (10.3) together with `θ** > θ* > 0` and
`v_{θ**}(2) > v_{θ**}(1)` implies `u_{θ**}(2) > v_{θ**}(1)` (the `θ**` user prefers not to
switch alone) and `v_{θ**}(2) > u_{θ**}(2)`. -/
theorem claim_10_6_e {U2 V1 V2 : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : V1 b < V2 b) (h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b) :
    V1 b < U2 b ∧ U2 b < V2 b := by
  have hb : 0 < b := ha.trans hab
  have e1 : b * (U2 b - V1 b) = (b - a) * (V2 b - V1 b) := by linear_combination -h3
  have e2 : b * (V2 b - U2 b) = a * (V2 b - V1 b) := by linear_combination h3
  constructor
  · have : 0 < b * (U2 b - V1 b) := by rw [e1]; exact mul_pos (by linarith) (by linarith)
    have := (pos_iff_pos_of_mul_pos this).1 hb
    linarith
  · have : 0 < b * (V2 b - U2 b) := by rw [e2]; exact mul_pos ha (by linarith)
    have := (pos_iff_pos_of_mul_pos this).1 hb
    linarith

/-- **Model hypotheses** of the bandwagon model (Tirole, §10.6.1, pp. 406-407): `u_θ(q)`,
`v_θ(q)` continuous in `θ` on `[0, 1]`; positive network externalities; `v_θ(2) − u_θ(1)`
strictly increasing (Tirole); `v_1(1) > u_1(2)` and `v_0(2) < u_0(1)` (Tirole). Added for
existence (a departure): `v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` nondecreasing. -/
structure NeBWHyp (U1 U2 V1 V2 : ℝ → ℝ) : Prop where
  cont_U1 : ContinuousOn U1 (Set.Icc 0 1)
  cont_U2 : ContinuousOn U2 (Set.Icc 0 1)
  cont_V1 : ContinuousOn V1 (Set.Icc 0 1)
  cont_V2 : ContinuousOn V2 (Set.Icc 0 1)
  u_mono : ∀ θ ∈ Set.Icc (0 : ℝ) 1, U1 θ < U2 θ
  v_mono : ∀ θ ∈ Set.Icc (0 : ℝ) 1, V1 θ < V2 θ
  join_mono : StrictMonoOn (fun θ => V2 θ - U1 θ) (Set.Icc 0 1)
  top : U2 1 < V1 1
  bottom : V2 0 < U1 0
  gain2_mono : MonotoneOn (fun θ => V2 θ - U2 θ) (Set.Icc 0 1)
  gain1_mono : MonotoneOn (fun θ => V1 θ - U2 θ) (Set.Icc 0 1)

/-- Sufficiency: under `NeBWHyp`, interior cutoffs `0 < θ* < θ** < 1` satisfying (10.2) and
(10.3) form a symmetric perfect Bayesian equilibrium. -/
theorem ne_bw_pbe_of {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h2 : U1 a = V2 a)
    (h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b) :
    NeBWPBE U1 U2 V1 V2 a b := by
  have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, by linarith⟩
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
  have hE := (claim_10_6_e ha hab (h.v_mono b hb1) h3).1
  -- sign facts
  have hD : ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < a → V2 θ - U1 θ < 0 := fun θ hθ hl => by
    have := h.join_mono hθ ha1 hl; simp only at this; linarith
  have hD' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, a ≤ θ → 0 ≤ V2 θ - U1 θ := fun θ hθ hl => by
    have := h.join_mono.monotoneOn ha1 hθ hl; linarith
  have hEθ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ ≤ b → V1 θ - U2 θ < 0 := fun θ hθ hl => by
    have := h.gain1_mono hθ hb1 hl; simp only at this; linarith
  have hG0 : neBWG U2 V1 V2 a b b = 0 := by unfold neBWG; linear_combination h3
  have hGm : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ θ' ∈ Set.Icc (0 : ℝ) 1, θ ≤ θ' →
      neBWG U2 V1 V2 a b θ ≤ neBWG U2 V1 V2 a b θ' := fun θ hθ θ' hθ' hl => by
    have m2 := h.gain2_mono hθ hθ' hl
    have m3 := h.gain1_mono hθ hθ' hl
    simp only at m2 m3
    unfold neBWG
    nlinarith [mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hab.le),
      mul_le_mul_of_nonneg_left m3 ha.le]
  refine ⟨⟨ha.le, hab.le, hb.le, fun θ hθ s => ?_⟩, fun θ hθ x y hc => ?_⟩
  · have hv := h.v_mono θ hθ
    have h32 := ne_bw_three_two U1 U2 V1 V2 a b θ
    rcases lt_or_ge θ a with hl | hl
    · have hc : neBWCut a b θ = neS1 := by simp [neBWCut, hl]
      rw [hc]
      have hDθ := hD θ hθ hl
      have hEθ' := hEθ θ hθ (by linarith)
      have hGθ := hGm θ hθ b hb1 (by linarith)
      rw [hG0] at hGθ
      have h21 : neBWPay U1 U2 V1 V2 a b θ neS2 - neBWPay U1 U2 V1 V2 a b θ neS1 =
          (1 - b) * (V2 θ - U1 θ) := by
        simp only [neS1, neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]; ring
      rcases s with _ | ⟨x, y⟩
      · have : (1 - b) * (V2 θ - U1 θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (by linarith)
        change neBWPay U1 U2 V1 V2 a b θ neS3 ≤ _
        linarith
      · simp only [neS1, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          nlinarith
    · rcases lt_or_ge θ b with hl' | hl'
      · have hc : neBWCut a b θ = neS2 := by simp [neBWCut, hl', not_lt.2 hl]
        rw [hc]
        have hDθ := hD' θ hθ hl
        have hEθ' := hEθ θ hθ hl'.le
        have hGθ := hGm θ hθ b hb1 hl'.le
        rw [hG0] at hGθ
        rcases s with _ | ⟨x, y⟩
        · change neBWPay U1 U2 V1 V2 a b θ neS3 ≤ _
          linarith
        · simp only [neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]
          cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            nlinarith
      · have hc : neBWCut a b θ = neS3 := by
          simp [neBWCut, not_lt.2 hl', not_lt.2 hl]
        rw [hc]
        have hDθ := hD' θ hθ hl
        have hGθ := hGm b hb1 θ hθ hl'
        rw [hG0] at hGθ
        rcases s with _ | ⟨x, y⟩
        · exact le_rfl
        · have h2' : neBWPay U1 U2 V1 V2 a b θ neS2 = b * U2 θ + (1 - b) * V2 θ := by
            simp only [neS2, ne_bw_pay_some, Bool.false_eq_true, ↓reduceIte]
          have h3' : neBWPay U1 U2 V1 V2 a b θ neS3 = a * V1 θ + (1 - a) * V2 θ :=
            ne_bw_pay_none U1 U2 V1 V2 a b θ
          rw [h3']
          rw [h3', h2'] at h32
          simp only [ne_bw_pay_some]
          cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            nlinarith
  · rcases lt_or_ge θ a with hl | hl
    · have hc' : neBWCut a b θ = neS1 := by simp [neBWCut, hl]
      rw [hc'] at hc
      simp only [neS1, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hDθ := hD θ hθ hl
      have hEθ' := hEθ θ hθ (by linarith)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨max_le (by linarith) le_rfl, max_le (by linarith) le_rfl⟩
    · rcases lt_or_ge θ b with hl' | hl'
      · have hc' : neBWCut a b θ = neS2 := by simp [neBWCut, hl', not_lt.2 hl]
        rw [hc'] at hc
        simp only [neS2, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hDθ := hD' θ hθ hl
        have hEθ' := hEθ θ hθ hl'.le
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨max_le le_rfl (by linarith), max_le (by linarith) le_rfl⟩
      · have hc' : neBWCut a b θ = neS3 := by
          simp [neBWCut, not_lt.2 hl', not_lt.2 hl]
        rw [hc'] at hc
        simp [neS3] at hc

/-- **Claim** (Tirole, §10.6.1, p. 407): existence of the symmetric perfect Bayesian equilibrium
of Figure 10.2. Under `NeBWHyp` there are cutoffs `0 < θ* < θ** < 1` satisfying (10.2) and
(10.3), and the cutoff profile is an equilibrium (the text asserts this without proof). -/
theorem claim_10_6_f {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) :
    ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ U1 a = V2 a ∧
      V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b ∧ NeBWPBE U1 U2 V1 V2 a b := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- θ* by the intermediate value theorem
  have hDc : ContinuousOn (fun θ => V2 θ - U1 θ) (Set.Icc 0 1) := h.cont_V2.sub h.cont_U1
  have hD0 : V2 0 - U1 0 < 0 := by linarith [h.bottom]
  have hD1 : 0 < V2 1 - U1 1 := by
    linarith [h.top, h.u_mono 1 h11, h.v_mono 1 h11]
  obtain ⟨a, ⟨ha0, ha1⟩, hDa⟩ :=
    intermediate_value_Ioo zero_le_one hDc ⟨hD0, hD1⟩
  simp only at hDa
  have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  -- θ** by the intermediate value theorem on [θ*, 1]
  set H : ℝ → ℝ := fun θ => (θ - a) * V2 θ + a * V1 θ - θ * U2 θ with hH
  have hsub : Set.Icc a 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha0.le le_rfl
  have hHc : ContinuousOn H (Set.Icc a 1) := by
    have c1 : ContinuousOn (fun θ : ℝ => θ - a) (Set.Icc a 1) :=
      (continuous_id.sub continuous_const).continuousOn
    exact ((c1.mul (h.cont_V2.mono hsub)).add (continuousOn_const.mul (h.cont_V1.mono hsub))).sub
      (continuousOn_id.mul (h.cont_U2.mono hsub))
  have hHa : H a < 0 := by
    have := h.u_mono a haI
    have := h.v_mono a haI
    simp only [hH, sub_self, zero_mul, zero_add]
    nlinarith
  have hH1 : 0 < H 1 := by
    have := h.top
    have := h.v_mono 1 h11
    simp only [hH, one_mul]
    nlinarith
  obtain ⟨b, ⟨hab, hb1⟩, hHb⟩ := intermediate_value_Ioo ha1.le hHc ⟨hHa, hH1⟩
  have h2 : U1 a = V2 a := by linarith
  have h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b := by
    simp only [hH] at hHb; linarith
  exact ⟨a, b, ha0, hab, hb1, h2, h3, ne_bw_pbe_of h ha0 hab hb1 h2 h3⟩

/-- **Figure 10.2** (Tirole, p. 407): a bandwagon situation. Under `NeBWHyp` there is a
symmetric perfect Bayesian equilibrium with `0 < θ* < θ** < 1` in which types in `[0, θ*)` do
not switch, types in `[θ*, θ**)` jump on the bandwagon at date 2 and types in `[θ**, 1]` switch
at date 1. -/
theorem figure_10_2 {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) :
    ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ NeBWPBE U1 U2 V1 V2 a b ∧
      (∀ θ, θ < a → neBWCut a b θ = neS1) ∧ (∀ θ, a ≤ θ → θ < b → neBWCut a b θ = neS2) ∧
      ∀ θ, b ≤ θ → neBWCut a b θ = neS3 := by
  obtain ⟨a, b, ha, hab, hb, -, -, he⟩ := claim_10_6_f h
  refine ⟨a, b, ha, hab, hb, he, fun θ hθ => by simp [neBWCut, hθ],
    fun θ h1 h2 => by simp [neBWCut, h2, not_lt.2 h1], fun θ h1 => ?_⟩
  simp [neBWCut, not_lt.2 h1, not_lt.2 (hab.le.trans h1)]

/-- An instance of `NeBWHyp`: `u_θ(1) = 1 − θ`, `u_θ(2) = 2 − θ`, `v_θ(1) = 2θ − 1/2`,
`v_θ(2) = 2θ + 1/2` (then `θ* = 1/6`). -/
theorem ne_bw_instance :
    NeBWHyp (fun θ => 1 - θ) (fun θ => 2 - θ) (fun θ => 2 * θ - 1 / 2)
      (fun θ => 2 * θ + 1 / 2) where
  cont_U1 := by fun_prop
  cont_U2 := by fun_prop
  cont_V1 := by fun_prop
  cont_V2 := by fun_prop
  u_mono := fun _ _ => by linarith
  v_mono := fun _ _ => by linarith
  join_mono := fun x _ y _ hxy => by simp only; linarith
  top := by norm_num
  bottom := by norm_num
  gain2_mono := fun x _ y _ hxy => by simp only; linarith
  gain1_mono := fun x _ y _ hxy => by simp only; linarith

/-- **Claim** (Tirole, §10.6.1, p. 407): the bandwagon equilibrium exhibits excess inertia. In
any equilibrium of `claim_10_6_f`, there is `ε > 0` such that two users with types just below
`θ**` (in `(θ** − ε, θ**)`) both play strategy 2, so neither switches and each gets `u_θ(2)`,
although each would strictly prefer that both switch (`v_θ(2) > u_θ(2)`). -/
theorem claim_10_6_g {U1 U2 V1 V2 : ℝ → ℝ} (h : NeBWHyp U1 U2 V1 V2) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h3 : V2 b * (1 - a) + V1 b * a = V2 b * (1 - b) + U2 b * b) :
    ∃ ε > 0, ∀ θ₁ θ₂, θ₁ ∈ Set.Ioo (b - ε) b → θ₂ ∈ Set.Ioo (b - ε) b →
      neBWCut a b θ₁ = neS2 ∧ neBWCut a b θ₂ = neS2 ∧
      neBWReal (U1 θ₁) (U2 θ₁) (V1 θ₁) (V2 θ₁) neS2 neS2 = U2 θ₁ ∧
      neBWReal (U1 θ₂) (U2 θ₂) (V1 θ₂) (V2 θ₂) neS2 neS2 = U2 θ₂ ∧
      U2 θ₁ < V2 θ₁ ∧ U2 θ₂ < V2 θ₂ := by
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb.le⟩
  have hgap := (claim_10_6_e ha hab (h.v_mono b hb1) h3).2
  have hc : ContinuousOn (fun θ => V2 θ - U2 θ) (Set.Icc 0 1) := h.cont_V2.sub h.cont_U2
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hc b hb1 (V2 b - U2 b) (by linarith)
  refine ⟨min δ (b - a), lt_min hδ (by linarith), ?_⟩
  have key : ∀ θ, θ ∈ Set.Ioo (b - min δ (b - a)) b →
      neBWCut a b θ = neS2 ∧ neBWReal (U1 θ) (U2 θ) (V1 θ) (V2 θ) neS2 neS2 = U2 θ ∧
        U2 θ < V2 θ := by
    intro θ ⟨h1, h2⟩
    have hm1 := min_le_left δ (b - a)
    have hm2 := min_le_right δ (b - a)
    have haθ : a < θ := by linarith
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨by simp [neBWCut, h2, not_lt.2 haθ.le], by simp [neBWReal, neSwitches, neS2], ?_⟩
    have hd : dist θ b < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hδ' θ hθ hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  intro θ₁ θ₂ h1 h2
  obtain ⟨a1, b1, c1⟩ := key θ₁ h1
  obtain ⟨a2, b2, c2⟩ := key θ₂ h2
  exact ⟨a1, a2, b1, b2, c1, c2⟩

/-! ### §10.6.2: Katz-Shapiro (pp. 408-409) -/

/-- **Model** (Tirole, §10.6.2, p. 408). Firm `i`'s profit `Πⁱ(qᵢ, qⱼ) = qᵢ(1 + v(qᵢᵉ) − c −
q₁ − q₂)` when consumers expect firm `i`'s network to have size `e = qᵢᵉ`. -/
def ksProfit (v : ℝ → ℝ) (c e qi qj : ℝ) : ℝ :=
  qi * (1 + v e - c - qi - qj)

/-- **Claim** (Tirole, §10.6.2, p. 408): when the market clears at the generalised price
`p̃ = pᵢ − v(qᵢᵉ) = 1 − (q₁ + q₂)`, firm `i` charges `pᵢ = v(qᵢᵉ) + 1 − q₁ − q₂`, and with constant
marginal cost `c` its profit `(pᵢ − c)qᵢ` is `Πⁱ(qᵢ, qⱼ)`. -/
theorem claim_10_6_h (v : ℝ → ℝ) {c e qi qj p : ℝ} (hp : p - v e = 1 - (qi + qj)) :
    p = v e + 1 - qi - qj ∧ (p - c) * qi = ksProfit v c e qi qj := by
  constructor
  · linarith
  · unfold ksProfit
    have : p = v e + 1 - qi - qj := by linarith
    rw [this]; ring

/-- **Verbal claim made precise** (Tirole, §10.6.2, p. 409): the network valuation `v(qᵢᵉ)` is
equivalent to an increase in the demand intercept (from `1 − c` to `1 + v(qᵢᵉ) − c`) or to a
reduction of the marginal cost (from `c` to `c − v(qᵢᵉ)`). -/
theorem ne_ks_network_as_cost (v : ℝ → ℝ) (c e qi qj : ℝ) :
    ksProfit v c e qi qj = qi * ((1 + v e - c) - qi - qj) ∧
      ksProfit v c e qi qj = (1 - qi - qj) * qi - (c - v e) * qi := by
  unfold ksProfit; constructor <;> ring

/-- Global best response of a Cournot firm with linear inverse demand: `q ≥ 0` maximises
`x(K − x)` over `x ≥ 0` iff `q = max 0 (K/2)`. -/
theorem ne_ks_br_iff (K q : ℝ) :
    (0 ≤ q ∧ ∀ x, 0 ≤ x → x * (K - x) ≤ q * (K - q)) ↔ q = max 0 (K / 2) := by
  constructor
  · rintro ⟨hq, h⟩
    rcases le_or_gt K 0 with hK | hK
    · rw [max_eq_left (by linarith)]
      have := h 0 le_rfl
      nlinarith
    · rw [max_eq_right (by linarith)]
      have := h (K / 2) (by linarith)
      nlinarith [sq_nonneg (q - K / 2)]
  · intro hq
    rcases le_or_gt K 0 with hK | hK
    · rw [max_eq_left (by linarith)] at hq
      subst hq
      exact ⟨le_rfl, fun x hx => by nlinarith⟩
    · rw [max_eq_right (by linarith)] at hq
      subst hq
      exact ⟨by linarith, fun x _ => by nlinarith [sq_nonneg (x - K / 2)]⟩

/-- **Nash equilibrium in outputs given expectations** (Tirole, §10.6.2, pp. 408-409, fn 49):
the expectations `e₁`, `e₂` are fixed (consumers do not observe outputs, so firms cannot
influence them), and each output `qᵢ ≥ 0` maximises `Πⁱ` over all outputs `x ≥ 0`. -/
def KsNash (v : ℝ → ℝ) (c e₁ e₂ q₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ (∀ x, 0 ≤ x → ksProfit v c e₁ x q₂ ≤ ksProfit v c e₁ q₁ q₂) ∧
    ∀ x, 0 ≤ x → ksProfit v c e₂ x q₁ ≤ ksProfit v c e₂ q₂ q₁

/-- Bridge: `KsNash` is Ch 5's `IsNashPair` on the output set `[0, ∞)`. -/
theorem ne_ksNash_iff_isNashPair (v : ℝ → ℝ) (c e₁ e₂ : ℝ) (q₁ q₂ : Set.Ici (0 : ℝ)) :
    KsNash v c e₁ e₂ q₁ q₂ ↔ TIO.ShortRunPriceCompetition.IsNashPair
      (fun x y : Set.Ici (0 : ℝ) => ksProfit v c e₁ x y)
      (fun x y : Set.Ici (0 : ℝ) => ksProfit v c e₂ x y) q₁ q₂ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun b => h1 b b.2, fun b => h2 b b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q₁.2, q₂.2, fun x hx => h1 ⟨x, hx⟩, fun x hx => h2 ⟨x, hx⟩⟩

/-- **Claim** (Tirole, §10.6.2, p. 409): the Nash equilibrium in outputs given expectations is
characterised by the global best responses `qᵢ = max 0 ((1 + v(eᵢ) − c − qⱼ)/2)`. -/
theorem claim_10_6_i_given (v : ℝ → ℝ) (c e₁ e₂ q₁ q₂ : ℝ) :
    KsNash v c e₁ e₂ q₁ q₂ ↔ q₁ = max 0 ((1 + v e₁ - c - q₂) / 2) ∧
      q₂ = max 0 ((1 + v e₂ - c - q₁) / 2) := by
  have e1 : ∀ x, ksProfit v c e₁ x q₂ = x * ((1 + v e₁ - c - q₂) - x) := fun x => by
    unfold ksProfit; ring
  have e2 : ∀ x, ksProfit v c e₂ x q₁ = x * ((1 + v e₂ - c - q₁) - x) := fun x => by
    unfold ksProfit; ring
  rw [← ne_ks_br_iff, ← ne_ks_br_iff]
  simp only [KsNash, e1, e2]
  tauto

/-- **Claim** (Tirole, §10.6.2, p. 409): with intercepts `Aᵢ = 1 + v(eᵢ) − c` satisfying
`2Aᵢ > Aⱼ`, the Nash equilibrium given expectations is unique and interior,
`qᵢ = (2Aᵢ − Aⱼ)/3`. -/
theorem claim_10_6_i_interior (v : ℝ → ℝ) (c e₁ e₂ q₁ q₂ : ℝ)
    (h1 : 1 + v e₂ - c < 2 * (1 + v e₁ - c)) (h2 : 1 + v e₁ - c < 2 * (1 + v e₂ - c)) :
    KsNash v c e₁ e₂ q₁ q₂ ↔ q₁ = (2 * (1 + v e₁ - c) - (1 + v e₂ - c)) / 3 ∧
      q₂ = (2 * (1 + v e₂ - c) - (1 + v e₁ - c)) / 3 := by
  rw [claim_10_6_i_given]
  set A₁ := 1 + v e₁ - c
  set A₂ := 1 + v e₂ - c
  constructor
  · rintro ⟨hq1, hq2⟩
    rcases le_total 0 ((A₁ - q₂) / 2) with r1 | r1 <;>
      rcases le_total 0 ((A₂ - q₁) / 2) with r2 | r2
    · rw [max_eq_right r1] at hq1; rw [max_eq_right r2] at hq2
      constructor <;> linarith
    · rw [max_eq_right r1] at hq1; rw [max_eq_left r2] at hq2
      exfalso; linarith
    · rw [max_eq_left r1] at hq1; rw [max_eq_right r2] at hq2
      exfalso; linarith
    · rw [max_eq_left r1] at hq1; rw [max_eq_left r2] at hq2
      exfalso; linarith
  · rintro ⟨rfl, rfl⟩
    constructor
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring

/-- **Fulfilled-expectations equilibrium, incompatible products** (Tirole, §10.6.2, p. 409):
a Nash equilibrium in outputs given expectations with `qᵢᵉ = qᵢ`. -/
def KsFEE (v : ℝ → ℝ) (c q₁ q₂ : ℝ) : Prop :=
  KsNash v c q₁ q₂ q₁ q₂

/-- **Fulfilled-expectations equilibrium, compatible products** (Tirole, §10.6.2, p. 409): each
consumer values the network `v(q₁ᵉ + q₂ᵉ)`, with `qᵢᵉ = qᵢ`. -/
def KsFEECompat (v : ℝ → ℝ) (c q₁ q₂ : ℝ) : Prop :=
  KsNash v c (q₁ + q₂) (q₁ + q₂) q₁ q₂

/-- **Claim** (Tirole, §10.6.2, p. 409, Katz-Shapiro), incompatible case with linear
`v(q) = v₀ + βq`, `0 ≤ β < 1` and `m = 1 + v₀ − c > 0`: the fulfilled-expectations equilibrium
exists and is unique, `q₁ = q₂ = m/(3 − β)`. -/
theorem claim_10_6_i_incompat {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (q₁ q₂ : ℝ) :
    KsFEE (fun q => v₀ + β * q) c q₁ q₂ ↔
      q₁ = (1 + v₀ - c) / (3 - β) ∧ q₂ = (1 + v₀ - c) / (3 - β) := by
  have := hβ0
  set m := 1 + v₀ - c with hmdef
  set q := m / (3 - β) with hqdef
  have hq : q * (3 - β) = m := div_mul_cancel₀ m (by linarith : (0 : ℝ) < 3 - β).ne'
  have hqpos : 0 < q := by rw [hqdef]; exact div_pos hm (by linarith)
  unfold KsFEE
  rw [claim_10_6_i_given]
  have r1 : 1 + (v₀ + β * q₁) - c - q₂ = m + β * q₁ - q₂ := by rw [hmdef]; ring
  have r2 : 1 + (v₀ + β * q₂) - c - q₁ = m + β * q₂ - q₁ := by rw [hmdef]; ring
  rw [r1, r2]
  constructor
  · rintro ⟨hq1, hq2⟩
    rcases le_total 0 ((m + β * q₁ - q₂) / 2) with s1 | s1 <;>
      rcases le_total 0 ((m + β * q₂ - q₁) / 2) with s2 | s2
    · rw [max_eq_right s1] at hq1; rw [max_eq_right s2] at hq2
      have e : (q₁ - q₂) * (1 - β) = 0 := by linear_combination 2 * hq1 - 2 * hq2
      have hq12 : q₁ = q₂ := by
        rcases mul_eq_zero.1 e with e | e <;> [linarith; (exfalso; linarith)]
      subst hq12
      have e2 : (q₁ - q) * (3 - β) = 0 := by linear_combination 2 * hq1 - hq
      rcases mul_eq_zero.1 e2 with e2 | e2
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · rw [max_eq_right s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq2
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_right s2] at hq2
      exfalso
      subst hq1
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq1; subst hq2
      linarith
  · rintro ⟨rfl, rfl⟩
    have e : (m + β * q - q) / 2 = q := by linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
    exact ⟨rfl, rfl⟩

/-- **Claim** (Tirole, §10.6.2, p. 409, Katz-Shapiro), compatible case with linear
`v(q) = v₀ + βq`, `0 ≤ β < 3/2` and `m = 1 + v₀ − c > 0`: the fulfilled-expectations equilibrium
exists and is unique, `q₁ = q₂ = m/(3 − 2β)`. -/
theorem claim_10_6_i_compat {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ0 : 0 ≤ β) (hβ : β < 3 / 2)
    (q₁ q₂ : ℝ) :
    KsFEECompat (fun q => v₀ + β * q) c q₁ q₂ ↔
      q₁ = (1 + v₀ - c) / (3 - 2 * β) ∧ q₂ = (1 + v₀ - c) / (3 - 2 * β) := by
  have := hβ0
  set m := 1 + v₀ - c with hmdef
  set q := m / (3 - 2 * β) with hqdef
  have hq : q * (3 - 2 * β) = m :=
    div_mul_cancel₀ m (by linarith : (0 : ℝ) < 3 - 2 * β).ne'
  have hqpos : 0 < q := by rw [hqdef]; exact div_pos hm (by linarith)
  unfold KsFEECompat
  rw [claim_10_6_i_given]
  have r1 : 1 + (v₀ + β * (q₁ + q₂)) - c - q₂ = m + β * (q₁ + q₂) - q₂ := by rw [hmdef]; ring
  have r2 : 1 + (v₀ + β * (q₁ + q₂)) - c - q₁ = m + β * (q₁ + q₂) - q₁ := by rw [hmdef]; ring
  rw [r1, r2]
  constructor
  · rintro ⟨hq1, hq2⟩
    rcases le_total 0 ((m + β * (q₁ + q₂) - q₂) / 2) with s1 | s1 <;>
      rcases le_total 0 ((m + β * (q₁ + q₂) - q₁) / 2) with s2 | s2
    · rw [max_eq_right s1] at hq1; rw [max_eq_right s2] at hq2
      have hq12 : q₁ = q₂ := by linarith
      subst hq12
      have e2 : (q₁ - q) * (3 - 2 * β) = 0 := by linear_combination 2 * hq1 - hq
      rcases mul_eq_zero.1 e2 with e2 | e2
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · rw [max_eq_right s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq2
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_right s2] at hq2
      exfalso
      subst hq1
      nlinarith
    · rw [max_eq_left s1] at hq1; rw [max_eq_left s2] at hq2
      exfalso
      subst hq1; subst hq2
      linarith
  · rintro ⟨rfl, rfl⟩
    have e : (m + β * (q + q) - q) / 2 = q := by linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
    exact ⟨rfl, rfl⟩

/-- **Claim** (Tirole, §10.6.2, p. 409, Katz-Shapiro): total output is higher in the compatible
case. For linear `v(q) = v₀ + βq` with `0 < β < 1` and `1 + v₀ − c > 0`, the total output of the
(unique) compatible fulfilled-expectations equilibrium strictly exceeds that of the (unique)
incompatible one. -/
theorem claim_10_6_i_total {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ0 : 0 < β) (hβ : β < 1)
    {q₁ q₂ r₁ r₂ : ℝ} (hi : KsFEE (fun q => v₀ + β * q) c q₁ q₂)
    (hc : KsFEECompat (fun q => v₀ + β * q) c r₁ r₂) : q₁ + q₂ < r₁ + r₂ := by
  obtain ⟨h1, h2⟩ := (claim_10_6_i_incompat hm hβ0.le hβ q₁ q₂).1 hi
  obtain ⟨h3, h4⟩ := (claim_10_6_i_compat hm hβ0.le (by linarith) r₁ r₂).1 hc
  rw [h1, h2, h3, h4]
  have : (1 + v₀ - c) / (3 - β) < (1 + v₀ - c) / (3 - 2 * β) :=
    div_lt_div_of_pos_left hm (by linarith) (by linarith)
  linarith

/-- **Footnote 50** (Tirole, §10.6.2, p. 409): multiplicity of expectational equilibria can
arise in Cournot competition. With incompatible products and linear `v(q) = v₀ + βq`,
`1 ≤ β < 2`, `m = 1 + v₀ − c > 0`, both the symmetric profile `(m/(3 − β), m/(3 − β))` and the
monopoly corner `(m/(2 − β), 0)` are fulfilled-expectations equilibria (and they differ). -/
theorem footnote_10_50 {v₀ β c : ℝ} (hm : 0 < 1 + v₀ - c) (hβ1 : 1 ≤ β) (hβ2 : β < 2) :
    KsFEE (fun q => v₀ + β * q) c ((1 + v₀ - c) / (3 - β)) ((1 + v₀ - c) / (3 - β)) ∧
      KsFEE (fun q => v₀ + β * q) c ((1 + v₀ - c) / (2 - β)) 0 ∧
      (1 + v₀ - c) / (3 - β) ≠ (1 + v₀ - c) / (2 - β) := by
  set m := 1 + v₀ - c with hmdef
  have hq : m / (3 - β) * (3 - β) = m := div_mul_cancel₀ m (by linarith : (0 : ℝ) < 3 - β).ne'
  have hp : m / (2 - β) * (2 - β) = m := div_mul_cancel₀ m (by linarith : (0 : ℝ) < 2 - β).ne'
  have hqpos : 0 < m / (3 - β) := div_pos hm (by linarith)
  have hppos : 0 < m / (2 - β) := div_pos hm (by linarith)
  unfold KsFEE
  rw [claim_10_6_i_given, claim_10_6_i_given]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have e : (1 + (v₀ + β * (m / (3 - β))) - c - m / (3 - β)) / 2 = m / (3 - β) := by
      rw [hmdef] at hq ⊢; linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
  · have e : (1 + (v₀ + β * (m / (3 - β))) - c - m / (3 - β)) / 2 = m / (3 - β) := by
      rw [hmdef] at hq ⊢; linear_combination (-1 / 2 : ℝ) * hq
    rw [e, max_eq_right hqpos.le]
  · have e : (1 + (v₀ + β * (m / (2 - β))) - c - 0) / 2 = m / (2 - β) := by
      rw [hmdef] at hp ⊢; linear_combination (-1 / 2 : ℝ) * hp
    rw [e, max_eq_right hppos.le]
  · rw [max_eq_left]
    have : m ≤ m / (2 - β) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [hmdef] at this ⊢
    linarith
  · intro he
    have h' : m / (3 - β) < m / (2 - β) := div_lt_div_of_pos_left hm (by linarith) (by linarith)
    linarith

end TIO.ResearchDevelopment
