/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.BidimensionalExample
import IncentivesNonVerifiability.ChallengeGame

/-!
# Subgame perfect implementation of the first best

Laffont and Martimort, Section 6.5 (pp. 248-250): (6.21)-(6.26), Figures 6.8 and 6.9.

* `ChallengeConditions`: the list (6.21)-(6.26). `ChallengeConditions.spe`: under it the extensive
  form of Figure 6.8 has a unique subgame perfect equilibrium in each of the states `(L, H)`, `(H,
  L)`, with the desired allocation.
* `equations_6_21_to_6_26`: such allocations exist in the example, with an explicit choice.
* `claim_6_figure_6_8`: hence the "reduced" extensive form implements the first best on the two
  middle states, where Nash implementation is impossible.
* `claim_6_spe_general`: the book leaves out the other two states ("the reader should be convinced
  that there is not too much problem"). Here a mechanism with three stages implements the first best
  uniquely for any finite set of states in which the types' costs are ordered in the same way at the
  first-best outputs and at some small output. `claim_6_spe_four_states` applies this to all four
  states of the example and `claim_6_spe_basic` to the standard model of Chapter 2. The parties may
  be risk-averse.

Only cited in the book: the general theory of Moore and Repullo, and virtual implementation (Abreu
and Matsushima). `ORImplementation` proves a theorem on virtual implementation in subgame perfect
equilibrium for three or more players (its Proposition 193.1).
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- **(6.21)-(6.26)** (Laffont-Martimort, p. 249), for arbitrary utilities. State `true` is `(L, H)`
and state `false` is `(H, L)`; `a1`, `a2` are the allocations wanted in these states, and `x1`, `x2`
are the allocations `(t̂1, q̂1)`, `(t̂2, q̂2)` between which the agent chooses after a challenge. -/
structure ChallengeConditions {A : Type*} (E : Env Bool A) (a1 a2 x1 x2 : A) : Prop where
  eq21 : E.U false x2 < E.U false x1
  eq22 : E.U true x1 < E.U true x2
  eq23 : E.V false x1 < E.V false a2
  eq24 : E.U false a1 < E.U false a2
  eq25 : E.V true a2 < E.V true x2
  eq26 : E.U true x2 < E.U true a1

/-- **Figure 6.8** (Laffont-Martimort, p. 248). The agent announces a state. If he announces `(L,
H)` the game ends with `a1`. If he announces `(H, L)`, the principal agrees, with allocation `a2`,
or challenges, and then the agent chooses `x1` or `x2`. -/
def figure_6_8 {A : Type*} [Inhabited A] (a1 a2 x1 x2 : A) :
    OR.Implementation.ExtGameForm Bool (Bool ⊕ Bool) A :=
  challengeGame id (twoStateRule a1 a2) (fun _ => x1) fun _ => x2

theorem ChallengeConditions.transform {A : Type*} {E : Env Bool A} {a1 a2 x1 x2 : A}
    (h : ChallengeConditions E a1 a2 x1 x2) {v u : ℝ → ℝ} (hv : StrictMono v) (hu : StrictMono u) :
    ChallengeConditions (E.transform v u) a1 a2 x1 x2 :=
  ⟨hu h.eq21, hu h.eq22, hv h.eq23, hu h.eq24, hv h.eq25, hu h.eq26⟩

/-- **pp. 248-249** (Laffont-Martimort). Under (6.21)-(6.26) the game of Figure 6.8 has a unique
subgame perfect equilibrium in each of the two states, with allocation `a1` in `(L, H)` and `a2` in
`(H, L)`. -/
theorem ChallengeConditions.spe {A : Type*} [Inhabited A] {E : Env Bool A} {a1 a2 x1 x2 : A}
    (h : ChallengeConditions E a1 a2 x1 x2) :
    SPEUniquelyImplements E (figure_6_8 a1 a2 x1 x2) (twoStateRule a1 a2) := by
  intro θ
  have hf : ∀ φ : Bool, id φ = false → φ = false := fun _ h => h
  cases θ
  · refine Challenge.challenge_unique (m := false) (p := fun _ => false) (c := fun _ => true)
      (fun φ _ => h.eq21) (fun φ hφ => ?_) fun φ hφ => ?_
    · rw [hf φ hφ]; exact h.eq23
    · cases φ
      · exact absurd rfl hφ
      · exact h.eq24
  · refine Challenge.challenge_unique (m := true) (p := fun _ => true) (c := fun _ => false)
      (fun φ _ => h.eq22) (fun φ hφ => ?_) fun φ hφ => ?_
    · rw [hf φ hφ]; exact h.eq25
    · cases φ
      · exact h.eq26
      · exact absurd rfl hφ

namespace BidimModel

variable {M : BidimModel}

/-- The example restricted to the two states `(L, H)` (`true`) and `(H, L)` (`false`). -/
noncomputable def midEnv (M : BidimModel) : Env Bool (ℝ × ℝ) where
  V b := M.env.V (b, !b)
  U b := M.env.U (b, !b)

/-- **p. 249 and Figure 6.9** (Laffont-Martimort). Allocations satisfying (6.21)-(6.26) exist. With
`m = min (H - L) (λ + L)`, take `x2 = (1, t̂*₁ - m/4)`, which gives the type `(L, H)` the utility
`-m/4`, and `x1 = (2, 2L + 2H - 3m/8)`, which gives both types `-3m/8`. Outputs and transfers are
positive. -/
theorem equations_6_21_to_6_26 (h : M.Balanced) :
    ∃ x1 x2 : ℝ × ℝ, (0 < x1.1 ∧ 0 < x1.2) ∧ (0 < x2.1 ∧ 0 < x2.2) ∧
      ChallengeConditions M.midEnv (M.rule (true, false)) (M.rule (false, true)) x1 x2 := by
  obtain ⟨m1, m2⟩ := qStar_mid h
  have b := h
  unfold Balanced at b
  have hL := M.L_pos
  have hd := M.L_lt
  have hl := M.lam_pos
  obtain ⟨m, hm⟩ : ∃ m, m = min (M.H - M.L) (M.lam + M.L) := ⟨_, rfl⟩
  have k0 : 0 < m := hm ▸ lt_min (by linarith) (by linarith)
  have k1 : m ≤ M.H - M.L := hm ▸ min_le_left _ _
  have k2 : m ≤ M.lam + M.L := hm ▸ min_le_right _ _
  refine ⟨(2, 2 * M.L + 2 * M.H - 3 * m / 8), (1, M.L + M.H / 2 - m / 4),
    ⟨two_pos, by simp only; linarith⟩, ⟨one_pos, by simp only; linarith⟩, ?_⟩
  constructor <;>
    simp only [midEnv, env, quasi, rule, m1, m2, S, cost, par, Bool.cond_true, Bool.cond_false,
      Bool.not_true, Bool.not_false] <;> linarith

/-- **Section 6.5** (Laffont-Martimort, pp. 246-249). In the example with `μ - λ = L + H`, on the
two middle states, no mechanism implements the first best uniquely, or even fully, in Nash
equilibrium, but the extensive form of Figure 6.8 implements it uniquely in subgame perfect
equilibrium. -/
theorem claim_6_figure_6_8 (h : M.Balanced) :
    (∀ {Ma Mp : Type} (g : TwoPartyMechanism Ma Mp (ℝ × ℝ)),
      ¬ FullyImplements M.midEnv g fun b => M.rule (b, !b)) ∧
    ∃ x1 x2 : ℝ × ℝ, SPEUniquelyImplements M.midEnv
      (figure_6_8 (M.rule (true, false)) (M.rule (false, true)) x1 x2) fun b => M.rule (b, !b) := by
  constructor
  · intro Ma Mp g hf
    obtain ⟨⟨ma, mp, h1⟩, h2⟩ := hf false
    have h3 := h2 ma mp h1
    have h4 := (hf true).2 ma mp (claim_6_persistence h (g := g) h1 h3)
    exact rule_mid_ne h (h3.symm.trans h4)
  · obtain ⟨x1, x2, -, -, hC⟩ := equations_6_21_to_6_26 h
    refine ⟨x1, x2, ?_⟩
    have := hC.spe
    have e : twoStateRule (M.rule (true, false)) (M.rule (false, true)) =
        fun b => M.rule (b, !b) := by
      funext b; cases b <;> rfl
    rwa [e] at this

end BidimModel

/-! ### All states -/

/-- **Unique subgame perfect implementation with any finite number of states.** Utilities are
`v(S(q) - t)` and `u(t - C(q, θ))` with `v`, `u` strictly increasing, `S(0) = 0 = C(0, θ)`. The rule
gives output `q θ` at cost. Suppose there is a small output `δ` such that `0 ≤ C(δ, θ) < S(δ)`, the
surplus `S(δ)` is less than the total surplus of the rule in each state, and the types' costs at `δ`
are distinct and ordered as at the outputs `q φ`. Then off-path allocations with outputs `0` and `δ`
exist such that the following game has in each state a unique subgame perfect equilibrium, with the
right allocation: the agent announces a state `φ`; the principal accepts `a φ` or challenges; after
a challenge the agent chooses between `x φ` and `y φ`. -/
theorem claim_6_spe_general {Θ : Type*} [Finite Θ] {S : ℝ → ℝ} {C : ℝ → Θ → ℝ} {q : Θ → ℝ} {δ : ℝ}
    (hS : S 0 = 0) (hC : ∀ θ, C 0 θ = 0) (hn : ∀ θ, 0 ≤ C δ θ) (h1 : ∀ θ, C δ θ < S δ)
    (h2 : ∀ θ, S δ < S (q θ) - C (q θ) θ) (hinj : Function.Injective (C δ))
    (hord : ∀ θ φ, C δ φ < C δ θ → C (q φ) φ < C (q φ) θ) :
    ∃ x y : Θ → ℝ × ℝ, (∀ φ, (x φ).1 = 0) ∧ (∀ φ, (y φ).1 = δ) ∧
      ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
        SPEUniquelyImplements ((quasi (fun q _ => S q) C).transform v u)
          (challengeGame (fun _ => false) (fun θ => (q θ, C (q θ) θ)) x y)
          fun θ => (q θ, C (q θ) θ) := by
  have hs : ∀ φ, ∃ s, s < C δ φ ∧ ∀ θ, C δ θ < C δ φ → C δ θ < s := by
    intro φ
    have e1 : ∀ᶠ s in nhdsWithin (C δ φ) (Set.Iio (C δ φ)), ∀ θ, C δ θ < C δ φ → C δ θ < s := by
      refine Filter.eventually_all.2 fun θ => ?_
      by_cases h : C δ θ < C δ φ
      · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with s hs _ using hs
      · exact Filter.Eventually.of_forall fun s h' => absurd h' h
    obtain ⟨s, hs1, hs2⟩ := (e1.and self_mem_nhdsWithin).exists
    exact ⟨s, hs2, hs1⟩
  choose s hs1 hs2 using hs
  set W : Θ → ℝ := fun φ => S (q φ) - C (q φ) φ with hW
  set ε : Θ → ℝ := fun φ => W φ - (S δ - C δ φ) / 2 with hε
  refine ⟨fun φ => (0, -ε φ), fun φ => (δ, s φ - ε φ), fun _ => rfl, fun _ => rfl,
    fun v u hv hu θ => ?_⟩
  classical
  have key := Challenge.challenge_unique (final := fun _ : Θ => false)
    (E := (quasi (fun q _ => S q) C).transform v u) (θ := θ)
    (a := fun θ => (q θ, C (q θ) θ)) (x := fun φ => (0, -ε φ)) (y := fun φ => (δ, s φ - ε φ))
    (m := θ) (p := fun φ => decide (C δ θ < C δ φ)) (c := fun φ => !decide (C δ θ < C δ φ))
    (fun φ _ => ?_) (fun φ _ => ?_) fun φ hφ => ?_
  · obtain ⟨t, k1, k2, k3⟩ := key
    refine ⟨t, k1, k2.trans ?_, k3⟩
    simp [Challenge.result, Challenge.branch]
  · refine hu ?_
    by_cases h : C δ θ < C δ φ
    · have := hs2 φ θ h
      simp only [h, decide_true, Bool.not_true, Bool.not_false, Challenge.pick, Bool.cond_true,
        Bool.cond_false, quasi, hC]
      linarith
    · have := hs1 φ
      simp only [h, decide_false, Bool.not_true, Bool.not_false, Challenge.pick, Bool.cond_true,
        Bool.cond_false, quasi, hC]
      linarith [not_lt.1 h]
  · refine hv ?_
    have a1 := h1 φ
    by_cases h : C δ θ < C δ φ
    · have := hs1 φ
      simp only [h, decide_true, Bool.not_true, Challenge.pick, Challenge.branch, Bool.cond_true,
        Bool.cond_false, quasi, hε, hW]
      linarith
    · simp only [h, decide_false, Bool.not_false, Challenge.pick, Challenge.branch, Bool.cond_true,
        Bool.cond_false, quasi, hε, hW, hS]
      linarith
  · refine hu ?_
    by_cases h : C δ θ < C δ φ
    · have a1 := h1 φ
      have a2 := h2 φ
      have a3 := hs1 φ
      have a4 := hn θ
      simp only [h, lt_irrefl, decide_true, decide_false, Bool.not_true, Challenge.pick,
        Challenge.branch, Challenge.result, Bool.cond_true, Bool.cond_false, quasi, hε, hW]
      linarith
    · have a1 := hord θ φ ((not_lt.1 h).lt_of_ne fun e => hφ (hinj e))
      simp only [h, lt_irrefl, decide_false, Challenge.branch, Challenge.result, Bool.cond_false,
        quasi]
      linarith

/-- **p. 248** (Laffont-Martimort), "there is not too much problem in eliciting the preferences of
the agent in states `(θ_, θ_)` and `(θ̄, θ̄)`". In the example with `μ - λ = L + H`, a three-stage
mechanism implements the first best uniquely in subgame perfect equilibrium in all four states, for
all strictly increasing utility functions; no mechanism does so in Nash equilibrium. -/
theorem BidimModel.claim_6_spe_four_states {M : BidimModel} (h : M.Balanced) :
    (∀ {Ma Mp : Type} (g : TwoPartyMechanism Ma Mp (ℝ × ℝ)),
      ¬ UniquelyImplements M.env g M.rule) ∧
    ∃ x y : Bool × Bool → ℝ × ℝ, (∀ φ, 0 ≤ (x φ).1 ∧ 0 ≤ (y φ).1) ∧
      ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
        SPEUniquelyImplements (M.env.transform v u) (challengeGame (fun _ => false) M.rule x y)
          M.rule := by
  refine ⟨fun g => (BidimModel.claim_6_no_nash h g).2, ?_⟩
  obtain ⟨⟨-, e2⟩, ⟨q1, q2, q3, q4⟩, -, w1, w2, w3⟩ := BidimModel.claim_6_figure_6_7 h
  have hL := M.L_pos
  have hd := sub_pos.2 M.L_lt
  have hl := M.lam_pos
  have p0 := BidimModel.qStar_pos (M := M) (false, false)
  have hμ : 0 < M.μ := BidimModel.H_pos.trans M.H_lt
  have hW : 0 < M.env.V (false, false) (M.rule (false, false)) := by
    have a1 := BidimModel.surplus_loss (M := M) (false, false) 0
    have a2 := mul_pos (BidimModel.denom_pos (M := M) false) (pow_pos p0 2)
    simp only [BidimModel.S, BidimModel.cost] at a1
    simp only [BidimModel.env, quasi, BidimModel.rule, BidimModel.S, BidimModel.cost]
    linarith
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (M.qStar (false, false))
    (M.env.V (false, false) (M.rule (false, false)) / M.μ) from lt_min p0 (div_pos hW hμ))
  obtain ⟨d2, d3⟩ := lt_min_iff.1 d1
  have d4 : M.μ * δ < M.env.V (false, false) (M.rule (false, false)) := by
    rw [lt_div_iff₀ hμ] at d3; linarith
  have d5 : δ < 1 := d2.trans q1
  have d6 : 0 < δ ^ 2 := pow_pos d0 2
  have d7 : 0 < M.lam * δ ^ 2 := mul_pos hl d6
  have d8 : (M.lam + M.H) * δ < M.lam + M.L := by
    rw [e2, lt_div_iff₀ (by linarith [M.L_lt])] at d2; linarith
  have d9 : (M.lam + M.H) * δ ^ 2 < (M.lam + M.L) * δ := by
    have := mul_lt_mul_of_pos_right d8 d0
    linarith
  have d10 := mul_pos (add_pos hl hL) d0
  have c1 : M.cost δ (true, true) < M.cost δ (true, false) := by
    have := mul_pos hd d6
    simp only [BidimModel.cost, BidimModel.par, Bool.cond_true, Bool.cond_false]; linarith
  have c2 : M.cost δ (true, false) < M.cost δ (false, true) := by
    have := mul_pos hd (mul_pos d0 (by linarith : 0 < 2 - δ))
    simp only [BidimModel.cost, BidimModel.par, Bool.cond_true, Bool.cond_false]; linarith
  have c3 := BidimModel.cost_lt (M := M) (false, true) (by simp) d0
  have c0 : 0 ≤ M.cost δ (true, true) := by
    have := mul_pos hL d0
    have := mul_pos hL d6
    simp only [BidimModel.cost, BidimModel.par, Bool.cond_true]; linarith
  have c4 : M.cost δ (false, false) < M.S δ := by
    have b := h
    unfold BidimModel.Balanced at b
    have : M.μ = M.lam + M.L + M.H := by linarith
    simp only [BidimModel.cost, BidimModel.S, BidimModel.par, Bool.cond_false, this]; linarith
  have c5 : M.S δ < M.env.V (false, false) (M.rule (false, false)) := by
    simp only [BidimModel.S] at d4 ⊢
    linarith
  have key := claim_6_spe_general (S := M.S) (C := M.cost) (q := M.qStar) (δ := δ)
    (by simp [BidimModel.S]) (fun θ => by simp [BidimModel.cost])
    (fun θ => ?_) (fun θ => ?_) (fun θ => ?_) (fun θ φ e => ?_) (fun θ φ e => ?_)
  · obtain ⟨x, y, hx, hy, hI⟩ := key
    exact ⟨x, y, fun φ => ⟨(hx φ).ge, (hy φ).symm ▸ d0.le⟩, hI⟩
  · obtain ⟨a, b⟩ := θ
    cases a <;> cases b <;> linarith
  · obtain ⟨a, b⟩ := θ
    cases a <;> cases b <;> linarith
  · obtain ⟨a, b⟩ := θ
    cases a <;> cases b
    · exact c5
    · exact c5.trans w1
    · exact c5.trans (w1.trans w2)
    · exact c5.trans (w1.trans (w2.trans w3))
  · obtain ⟨a, b⟩ := θ
    obtain ⟨a', b'⟩ := φ
    cases a <;> cases b <;> cases a' <;> cases b' <;> first | rfl | (exfalso; linarith)
  · have r0 := BidimModel.qStar_pos (M := M) φ
    obtain ⟨a, b⟩ := θ
    obtain ⟨a', b'⟩ := φ
    have r1 := mul_pos hd r0
    have r2 := mul_pos hd (pow_pos r0 2)
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      first
        | (exfalso; linarith)
        | (simp only [q2, q3, BidimModel.cost, BidimModel.par, Bool.cond_true, Bool.cond_false]
            at r1 r2 ⊢
           linarith)

/-- **Sections 6.5 and 6.6.1** (Laffont-Martimort). In the standard model with valuable trade in
both states, the first best can also be implemented uniquely in subgame perfect equilibrium by a
three-stage mechanism, whatever the strictly increasing utility functions of the two parties. -/
theorem claim_6_spe_basic {M : BasicModel} (hH : 0 < M.qH) :
    ∃ x y : Bool → ℝ × ℝ, (∀ φ, 0 ≤ (x φ).1 ∧ 0 ≤ (y φ).1) ∧
      ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
        SPEUniquelyImplements ((basicEnv M).transform v u)
          (challengeGame (fun _ => false) (firstBestRule M) x y) (firstBestRule M) := by
  have hc : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), M.S q < M.S M.qH - M.θH * M.qH := by
    have h1 := (M.surplus.cont 0 (Set.mem_Ici.2 le_rfl)).mono_left
      (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rw [M.surplus.zero] at h1
    exact h1.eventually (gt_mem_nhds (bestSurplus_high_pos hH))
  have hb : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), q < M.qH :=
    nhdsWithin_le_nhds (gt_mem_nhds hH)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((hc.and hb).and self_mem_nhdsWithin).exists
  have h3 : 0 < δ := h3
  have h4 := mul_lt_mul_of_pos_right M.θ_lt h3
  have h5 : M.θH * δ < M.S δ := by
    have a1 := M.surplus.sub_deriv_mul_pos h3
    have a2 := M.surplus.anti h3 (h3.trans h2) h2
    rw [(BasicModel.equation_2_5 (h3.trans h2)).1 rfl] at a2
    have := mul_lt_mul_of_pos_right a2 h3
    linarith
  have h6 := bestSurplus_lt hH
  have key := claim_6_spe_general (S := M.S) (C := fun q b => costOf M b * q)
    (q := fun b => bif b then M.qL else M.qH) (δ := δ) M.surplus.zero (fun θ => by simp)
    (fun θ => ?_) (fun θ => ?_) (fun θ => ?_) (fun θ φ e => ?_) (fun θ φ e => ?_)
  · obtain ⟨x, y, hx, hy, hI⟩ := key
    refine ⟨x, y, fun φ => ⟨(hx φ).ge, (hy φ).symm ▸ h3.le⟩, ?_⟩
    have e : (fun θ => ((bif θ then M.qL else M.qH : ℝ), costOf M θ * bif θ then M.qL else M.qH)) =
        firstBestRule M := by
      funext θ; cases θ <;> rfl
    rw [e] at hI
    exact hI
  · cases θ
    · exact (mul_pos M.θH_pos h3).le
    · exact (mul_pos M.θL_pos h3).le
  · cases θ
    · exact h5
    · exact h4.trans h5
  · cases θ
    · exact h1
    · exact h1.trans h6
  · exact by
      cases θ <;> cases φ <;> first
        | rfl
        | (simp only [costOf] at e; exfalso; linarith)
  · have hq : 0 < (bif φ then M.qL else M.qH : ℝ) := by
      cases φ
      · exact hH
      · exact hH.trans (BasicModel.qH_lt_qL hH)
    exact mul_lt_mul_of_pos_right (lt_of_mul_lt_mul_right e h3.le) hq

end Incentives.NonVerifiability
