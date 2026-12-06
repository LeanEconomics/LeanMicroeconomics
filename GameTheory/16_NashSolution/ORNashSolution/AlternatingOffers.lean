/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.Axioms
import ORBargainingGames.Breakdown

/-!
# The Nash solution and the bargaining game of alternating offers (O&R, §15.4, pp. 310–311)

The game is project 06's bargaining game of alternating offers with a risk of breakdown
(O&R §7.4.4, `OR.BargainingGames.BkIsSPE`), played on the agreements `X` of a bargaining problem
`P` with breakdown outcome `D`. Project 06 values breakdown at `0`, so the players' vNM utilities
in that game are the gains `P.gain i = uᵢ − uᵢ(D)` (a representation of `≿ᵢ` with `uᵢ(D) = 0`,
as in O&R's proof).

* **The hypotheses of Exercise 130.2 hold for every bargaining problem** (book gap E8, which
  O&R leave unchecked): `BargainingProblem.bkHyp` (project 06's `BkHyp`; weak and strong
  efficiency coincide, `bkEfficient_gain_iff`), `X` is preconnected (`preconnectedSpace`: the
  utility map `uvec` is a closed embedding, `isClosedEmbedding_uvec`, onto the convex `U`) and
  nontrivial (`nontrivial`).
* **`claim_15_4_b`**: there is exactly one pair of Pareto efficient agreements with
  `(1 − α) · x* ∼₁ y*` and `(1 − α) · y* ∼₂ x*` (O&R take it for granted, "the pair"), in the
  book's preference form and in project 06's form (`bkHyp_unique_pair`, its hypothesis `hA4`).
  Existence by the intermediate value theorem on the efficient frontier, uniqueness by its
  concavity (`frontier_root_unique`). The pair: `BargainingProblem.bkPair`.
* **`claim_15_4_a`** (via project 06's `exercise_130_2`): the game has a subgame perfect
  equilibrium, and in every one player 1 proposes `x*(α)` at the start and player 2 accepts
  (`claim_15_4_a_start`).
* **`claim_15_4_c`** (the proof of Proposition 310.3, Figure 311.1): equal Nash products,
  `x*(α) ≻₁ y*(α)` and `x*(α) ≿₁ z* ≿₁ y*(α)`. Book error E4: the strict preference is claimed
  for `α ∈ [0, 1)`; at `α = 0` the two agreements coincide (`claim_15_4_c_printed_false`).
  The ordering step, which the book reads off the figure, is proved from convexity.
* **Proposition 310.3** (`proposition_310_3`): `x*(α) → z*` and `y*(α) → z*` as `α → 0`. Book
  gap E9: the passage from convergence of utilities to convergence of agreements uses that the
  utility map is a homeomorphism onto `U` (continuous injective from a compact space to a
  Hausdorff one); the utilities are squeezed between `1 − α` and `1/(1 − α)` (normalised).
* **`claim_15_5_a`**: the breakdown game approximately SPE-implements the Nash solution: for
  every neighbourhood `N` of `z*` there is `α₀ > 0` such that for `α < α₀` the agreement reached
  in every subgame perfect equilibrium lies in `N`.
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-! ### The hypotheses of Exercise 130.2 for a bargaining problem -/

theorem gain_lt_gain_iff (i : Fin 2) (x y : X) :
    P.gain i x < P.gain i y ↔ P.u i x < P.u i y := by
  simp only [gain, sub_lt_sub_iff_right]

theorem gain_eq_gain_iff (i : Fin 2) (x y : X) :
    P.gain i x = P.gain i y ↔ P.u i x = P.u i y := by
  simp only [gain, sub_left_inj]

/-- In a bargaining problem weak Pareto efficiency (no agreement better for both players, the
efficiency of project 06, `BkEfficient`) is strong Pareto efficiency. -/
theorem bkEfficient_gain_iff (x : X) :
    BargainingGames.BkEfficient P.gain x ↔ P.IsStronglyEfficient x := by
  constructor
  · rintro hw ⟨y, hle, k, hk⟩
    have hlk : k.rev ≠ k := fin2_rev_ne k
    by_cases hB : P.u k.rev (P.B k.rev) ≤ P.u k.rev x
    · have hx : x = P.B k.rev := P.eq_B_of_best fun z => (P.u_le_B k.rev z).trans hB
      exact P.claim_15_1_d k.rev (hx ▸ ⟨y, hle, k, hk⟩)
    · push Not at hB
      have hBk : P.u k (P.B k.rev) = P.u k P.D := P.u_B_other (Ne.symm hlk)
      obtain ⟨a, ha⟩ : ∃ a, a = P.u k y - P.u k x := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = P.u k x - P.u k P.D := ⟨_, rfl⟩
      have ha0 : 0 < a := by rw [ha]; linarith
      have hb0 : 0 ≤ b := by rw [hb]; linarith [P.disagree_le k x]
      have hab : 0 < a + b := by linarith
      have hq : 0 < a / (2 * (a + b)) := div_pos ha0 (by linarith)
      have hq1 : a / (2 * (a + b)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have ht0 : 0 ≤ 1 - a / (2 * (a + b)) := by linarith
      have ht1 : 1 - a / (2 * (a + b)) ≤ 1 := by linarith
      have hkey : (1 - a / (2 * (a + b))) * (a + b) = a / 2 + b := by
        field_simp
        ring
      obtain ⟨z, hz⟩ := P.convex y (P.B k.rev) ⟨_, ht0, ht1⟩
      refine hw ⟨z, fun i => ?_⟩
      rw [P.gain_lt_gain_iff, hz i]
      simp only
      rcases fin2_cases hlk i with rfl | rfl
      · rw [hBk]
        have e : P.u i y = P.u i P.D + (a + b) := by rw [ha, hb]; ring
        rw [e]
        nlinarith
      · have h1 := hle k.rev
        nlinarith
  · rintro hs ⟨y, hy⟩
    exact hs ⟨y, fun k => ((P.gain_lt_gain_iff k x y).1 (hy k)).le, 0,
      (P.gain_lt_gain_iff 0 x y).1 (hy 0)⟩

/-- The utility map is continuous. -/
theorem continuous_uvec : Continuous P.uvec :=
  continuous_pi fun i => P.continuous i

/-- The utility map is injective (non-redundancy). -/
theorem uvec_injective : Function.Injective P.uvec :=
  fun a b h => P.nonredundant b a fun i => (congrFun h i).symm

/-- Book gap E9: the utility map `x ↦ (u₁(x), u₂(x))` is a closed embedding (a continuous
injection of the compact `X` into the Hausdorff `ℝ²`), so `X` is homeomorphic to `U`. -/
theorem isClosedEmbedding_uvec : Topology.IsClosedEmbedding P.uvec := by
  have := P.compact
  exact P.continuous_uvec.isClosedEmbedding P.uvec_injective

/-- The set of agreements of a bargaining problem is preconnected (homeomorphic to the convex
set `U`). -/
theorem preconnectedSpace (P : BargainingProblem X) : PreconnectedSpace X := by
  refine ⟨?_⟩
  have h := P.isClosedEmbedding_uvec.isInducing.isPreconnected_image (s := Set.univ)
  rw [Set.image_univ] at h
  exact h.1 P.convex_U.isPreconnected

/-- A bargaining problem has two distinct agreements (`D` and an agreement better than `D`). -/
theorem nontrivial (P : BargainingProblem X) : Nontrivial X := by
  obtain ⟨x, hx⟩ := P.exists_gt
  exact ⟨⟨P.D, x, fun h => lt_irrefl _ (h ▸ hx 0)⟩⟩

theorem continuous_gain (i : Fin 2) : Continuous (P.gain i) :=
  (P.continuous i).sub continuous_const

/-- Book gap E8: the standing hypotheses `BkHyp` of project 06's Exercise 130.2 hold for the
gains `uᵢ − uᵢ(D)` of every bargaining problem, with the best agreements `Bᵢ`. -/
theorem bkHyp : BargainingGames.BkHyp P.gain P.B where
  nonneg := P.gain_nonneg
  cont := P.continuous_gain
  best i x := by
    simp only [gain]
    linarith [P.u_le_B i x]
  best0 := by
    simp [gain, P.u_B_other (show (1 : Fin 2) ≠ 0 by decide)]
  best1 := by
    simp [gain, P.u_B_other (show (0 : Fin 2) ≠ 1 by decide)]
  a3 x hx y hyx h := by
    have hs := (P.bkEfficient_gain_iff x).1 hx
    have hle : ∀ i, P.u i x ≤ P.u i y := fun i => by
      have := h i
      simp only [gain] at this
      linarith
    refine hs ⟨y, hle, ?_⟩
    by_contra hno
    push Not at hno
    exact hyx (P.nonredundant x y fun i => le_antisymm (hle i) (hno i))
  frontier i z := by
    obtain ⟨x', hx', hind⟩ := P.exists_efficient_indiff i z
    refine ⟨x', (P.bkEfficient_gain_iff x').2 hx', ?_⟩
    rw [indiff_iff, eu_sure, eu_sure] at hind
    exact (P.gain_eq_gain_iff i x' z).2 hind.symm

/-! ### The pair `(x*(α), y*(α))` (claim 15.4 b) -/

/-- Gains in terms of the normalised utilities of p. 307 (`vᵢ(z*) = 1`). -/
theorem gain_eq_normU_mul (i : Fin 2) (x : X) :
    P.gain i x = P.normU i x * P.gain i P.nashSolution := by
  rw [normU, div_mul_cancel₀ _ (P.gain_nash_pos i).ne']

/-- Equations (130.1) for the gains, in normalised utilities. -/
theorem bkEq130_iff_normU (α : BargainingGames.BkProb) (x y : X) :
    BargainingGames.BkEq130 α P.gain x y ↔
      P.normU 0 y = (1 - (α : ℝ)) * P.normU 0 x ∧
        P.normU 1 x = (1 - (α : ℝ)) * P.normU 1 y := by
  unfold BargainingGames.BkEq130
  rw [P.gain_eq_normU_mul 0 y, P.gain_eq_normU_mul 0 x, P.gain_eq_normU_mul 1 x,
    P.gain_eq_normU_mul 1 y]
  have h0 := (P.gain_nash_pos 0).ne'
  have h1 := (P.gain_nash_pos 1).ne'
  constructor
  · rintro ⟨e0, e1⟩
    exact ⟨mul_right_cancel₀ h0 (by rw [e0]; ring), mul_right_cancel₀ h1 (by rw [e1]; ring)⟩
  · rintro ⟨e0, e1⟩
    exact ⟨by rw [e0]; ring, by rw [e1]; ring⟩

/-- The probability `1 − α` of continuing, as a member of `[0, 1]`. -/
def contProb (α : BargainingGames.BkProb) : unitInterval :=
  ⟨1 - (α : ℝ), by linarith [α.lt_one], by linarith [α.pos]⟩

/-- Equations (130.1) in O&R's preference form (p. 310): `(1 − α) · x ∼₁ y` and
`(1 − α) · y ∼₂ x`. -/
theorem bkEq130_iff_indiff (α : BargainingGames.BkProb) (x y : X) :
    BargainingGames.BkEq130 α P.gain x y ↔
      P.Indiff 0 (P.pD (contProb α) x) (sure y) ∧ P.Indiff 1 (P.pD (contProb α) y) (sure x) := by
  unfold BargainingGames.BkEq130
  simp only [indiff_iff, eu_pD, eu_sure, contProb, gain]
  constructor
  · rintro ⟨e0, e1⟩
    constructor <;> linarith
  · rintro ⟨e0, e1⟩
    constructor <;> linarith

/-- The efficient frontier is positive at `0`. -/
theorem frontier_zero_pos : 0 < P.paretoFrontier 0 1 0 := by
  have h := (P.paretoFrontier_spec 0 1 (zero_le_one.trans (P.one_le_normB 0))).2
    P.nashSolution (P.normU_nonneg 0 _)
  rw [P.normU_nash] at h
  linarith

/-- Concavity of the efficient frontier at three points. -/
theorem frontier_three {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hz : z ≤ P.normB 0) :
    (z - y) * P.paretoFrontier 0 1 x + (y - x) * P.paretoFrontier 0 1 z ≤
      (z - x) * P.paretoFrontier 0 1 y := by
  have hzx : 0 < z - x := by linarith
  have ht0 : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) hzx.le
  have ht1 : (z - y) / (z - x) ≤ 1 := (div_le_one hzx).2 (by linarith)
  have h := P.paretoFrontier_concave 0 1 (hxy.le.trans (hyz.le.trans hz)) hz ⟨_, ht0, ht1⟩
  have hy : (z - y) / (z - x) * x + (1 - (z - y) / (z - x)) * z = y := by
    field_simp
    ring
  change (z - y) / (z - x) * P.paretoFrontier 0 1 x +
      (1 - (z - y) / (z - x)) * P.paretoFrontier 0 1 z ≤
    P.paretoFrontier 0 1 ((z - y) / (z - x) * x + (1 - (z - y) / (z - x)) * z) at h
  rw [hy] at h
  have h2 := mul_le_mul_of_nonneg_left h hzx.le
  have e : (z - x) * ((z - y) / (z - x) * P.paretoFrontier 0 1 x +
      (1 - (z - y) / (z - x)) * P.paretoFrontier 0 1 z) =
      (z - y) * P.paretoFrontier 0 1 x + (y - x) * P.paretoFrontier 0 1 z := by
    field_simp
    ring
  linarith

/-- An efficient agreement lies on the frontier `v₂ = f(v₁)`. -/
theorem normU_one_eq_frontier {x : X} (hx : P.IsStronglyEfficient x) :
    P.normU 1 x = P.paretoFrontier 0 1 (P.normU 0 x) :=
  (P.paretoFrontier_of_efficient (show (1 : Fin 2) ≠ 0 by decide) hx).symm

/-- Two roots `a < a'` of `f(a) = (1 − α) f((1 − α) a)` are impossible (concavity of the
frontier `f`). -/
theorem frontier_root_lt_false {lam a a' : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha0 : 0 ≤ a)
    (haa : a < a') (ha' : a' ≤ P.normB 0)
    (hr : P.paretoFrontier 0 1 a = lam * P.paretoFrontier 0 1 (lam * a))
    (hr' : P.paretoFrontier 0 1 a' = lam * P.paretoFrontier 0 1 (lam * a')) : False := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hapos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · subst h
      simp only [mul_zero] at hr
      have := P.frontier_zero_pos
      nlinarith
  have hla : lam * a < a := by nlinarith
  have hlaa : lam * a < lam * a' := by nlinarith
  have hla' : lam * a' < a' := by nlinarith
  have hFF : P.paretoFrontier 0 1 (lam * a') < P.paretoFrontier 0 1 (lam * a) :=
    P.paretoFrontier_strictAnti h10 (by positivity) hlaa (hla'.le.trans ha')
  have hF0 : 0 ≤ P.paretoFrontier 0 1 (lam * a') := P.paretoFrontier_nonneg 0 1 (hla'.le.trans ha')
  have h1 := P.frontier_three hla haa ha'
  have h2 := P.frontier_three hlaa hla' ha'
  rw [hr, hr'] at h1
  rw [hr'] at h2
  set F := P.paretoFrontier 0 1 (lam * a)
  set F' := P.paretoFrontier 0 1 (lam * a')
  have h1' : (a' - a) * F - a * lam * (F - F') ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hl1) hc]
  have h2' : a' * (F - F') - lam * (a' - a) * F' ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hl1) hc]
  have e3 := mul_le_mul_of_nonneg_left (sub_nonpos.1 h1') (by linarith : (0 : ℝ) ≤ a')
  have e4 := mul_le_mul_of_nonneg_left (sub_nonpos.1 h2') (by positivity : (0 : ℝ) ≤ a * lam)
  have hl2 : lam * lam ≤ 1 := by nlinarith
  nlinarith [mul_pos hapos (sub_pos.2 hFF), mul_nonneg hapos.le hF0,
    mul_pos (sub_pos.2 haa) (sub_pos.2 hFF)]

/-- `f(a) = (1 − α) f((1 − α) a)` has at most one root in `[0, v₁(B₁)]`. -/
theorem frontier_root_unique {lam a a' : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha0 : 0 ≤ a)
    (ha : a ≤ P.normB 0) (ha0' : 0 ≤ a') (ha' : a' ≤ P.normB 0)
    (hr : P.paretoFrontier 0 1 a = lam * P.paretoFrontier 0 1 (lam * a))
    (hr' : P.paretoFrontier 0 1 a' = lam * P.paretoFrontier 0 1 (lam * a')) : a = a' := by
  rcases lt_trichotomy a a' with h | h | h
  · exact (P.frontier_root_lt_false hl0 hl1 ha0 h ha' hr hr').elim
  · exact h
  · exact (P.frontier_root_lt_false hl0 hl1 ha0' h ha hr' hr).elim

/-- Existence of the pair: a pair of strongly efficient agreements satisfying (130.1). -/
theorem exists_bkPair (α : BargainingGames.BkProb) :
    ∃ p : X × X, BargainingGames.BkEq130 α P.gain p.1 p.2 ∧ P.IsStronglyEfficient p.1 ∧
      P.IsStronglyEfficient p.2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set lam : ℝ := 1 - α with hlam
  have hl0 : 0 < lam := by linarith [α.lt_one]
  have hl1 : lam < 1 := by linarith [α.pos]
  set f := P.paretoFrontier 0 1 with hf
  set β := P.normB 0 with hβ
  have hβ1 : 1 ≤ β := P.one_le_normB 0
  have hmaps : Set.MapsTo (fun s => lam * s) (Set.Icc 0 β) (Set.Icc 0 β) := fun s hs =>
    ⟨by have := hs.1; positivity, by nlinarith [hs.1, hs.2]⟩
  have hfc : ContinuousOn f (Set.Icc 0 β) := P.continuousOn_paretoFrontier h10
  have hgc : ContinuousOn (fun s => f s - lam * f (lam * s)) (Set.Icc 0 β) :=
    hfc.sub (continuousOn_const.mul (hfc.comp (continuousOn_const.mul continuousOn_id) hmaps))
  have hg0 : 0 ≤ f 0 - lam * f (lam * 0) := by
    rw [mul_zero]
    nlinarith [P.frontier_zero_pos]
  have hgβ : f β - lam * f (lam * β) ≤ 0 := by
    have h1 : f β = 0 := P.paretoFrontier_normB h10
    have h2 : 0 ≤ f (lam * β) := P.paretoFrontier_nonneg 0 1 (by nlinarith)
    rw [h1]
    nlinarith
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ β) hgc ⟨hgβ, hg0⟩
  simp only at hgs
  have hls0 : 0 ≤ lam * s := by have := hs.1; positivity
  have hls : lam * s ≤ β := hmaps hs |>.2
  obtain ⟨x, hx0, hx1⟩ := P.paretoFrontier_attained h10 hs.1 hs.2
  obtain ⟨y, hy0, hy1⟩ := P.paretoFrontier_attained h10 hls0 hls
  refine ⟨(x, y), (P.bkEq130_iff_normU α x y).2 ⟨?_, ?_⟩,
    P.efficient_of_paretoFrontier h10 hs.1 hs.2 hx0 hx1,
    P.efficient_of_paretoFrontier h10 hls0 hls hy0 hy1⟩
  · rw [hy0, hx0]
  · rw [hx1, hy1]
    linarith

/-- Uniqueness of the pair. -/
theorem bkPair_unique (α : BargainingGames.BkProb) {x y x' y' : X}
    (h : BargainingGames.BkEq130 α P.gain x y) (hx : P.IsStronglyEfficient x)
    (hy : P.IsStronglyEfficient y) (h' : BargainingGames.BkEq130 α P.gain x' y')
    (hx' : P.IsStronglyEfficient x') (hy' : P.IsStronglyEfficient y') : x' = x ∧ y' = y := by
  have hl0 : 0 < 1 - (α : ℝ) := by linarith [α.lt_one]
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  rw [P.bkEq130_iff_normU] at h h'
  have rx := P.normU_one_eq_frontier hx
  have ry := P.normU_one_eq_frontier hy
  have rx' := P.normU_one_eq_frontier hx'
  have ry' := P.normU_one_eq_frontier hy'
  rw [h.1] at ry
  rw [h'.1] at ry'
  have hr : P.paretoFrontier 0 1 (P.normU 0 x) =
      (1 - (α : ℝ)) * P.paretoFrontier 0 1 ((1 - (α : ℝ)) * P.normU 0 x) := by
    rw [← rx, ← ry, h.2]
  have hr' : P.paretoFrontier 0 1 (P.normU 0 x') =
      (1 - (α : ℝ)) * P.paretoFrontier 0 1 ((1 - (α : ℝ)) * P.normU 0 x') := by
    rw [← rx', ← ry', h'.2]
  have ha := P.frontier_root_unique hl0 hl1 (P.normU_nonneg 0 x) (P.normU_le_normB 0 x)
    (P.normU_nonneg 0 x') (P.normU_le_normB 0 x') hr hr'
  have e0x : P.normU 0 x = P.normU 0 x' := ha
  have e1x : P.normU 1 x = P.normU 1 x' := by rw [rx, rx', ha]
  have e0y : P.normU 0 y = P.normU 0 y' := by rw [h.1, h'.1, ha]
  have e1y : P.normU 1 y = P.normU 1 y' := by rw [ry, ry', ha]
  refine ⟨P.nonredundant x x' fun i => ?_, P.nonredundant y y' fun i => ?_⟩
  · fin_cases i
    · exact (P.normU_eq_iff 0 x x').1 e0x
    · exact (P.normU_eq_iff 1 x x').1 e1x
  · fin_cases i
    · exact (P.normU_eq_iff 0 y y').1 e0y
    · exact (P.normU_eq_iff 1 y y').1 e1y

/-- The pair `(x*(α), y*(α))` (O&R, p. 310). -/
noncomputable def bkPair (α : BargainingGames.BkProb) : X × X :=
  (P.exists_bkPair α).choose

theorem bkPair_spec (α : BargainingGames.BkProb) :
    BargainingGames.BkEq130 α P.gain (P.bkPair α).1 (P.bkPair α).2 ∧
      P.IsStronglyEfficient (P.bkPair α).1 ∧ P.IsStronglyEfficient (P.bkPair α).2 :=
  (P.exists_bkPair α).choose_spec

/-- Project 06's hypothesis `hA4` of Exercise 130.2 holds: exactly one pair of (weakly)
efficient agreements satisfies (130.1). -/
theorem bkHyp_unique_pair (α : BargainingGames.BkProb) :
    ∃! p : X × X, BargainingGames.BkEq130 α P.gain p.1 p.2 ∧
      BargainingGames.BkEfficient P.gain p.1 ∧ BargainingGames.BkEfficient P.gain p.2 := by
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  refine ⟨P.bkPair α, ⟨h, (P.bkEfficient_gain_iff _).2 hx, (P.bkEfficient_gain_iff _).2 hy⟩,
    fun p ⟨hp, hpx, hpy⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := P.bkPair_unique α h hx hy hp ((P.bkEfficient_gain_iff _).1 hpx)
    ((P.bkEfficient_gain_iff _).1 hpy)
  exact Prod.ext e1 e2

end BargainingProblem

/-- **Claim** (O&R, §15.4, p. 310). For a bargaining problem and `α ∈ (0, 1)` there is exactly
one pair `(x*(α), y*(α))` of Pareto efficient agreements with `(1 − α) · x*(α) ∼₁ y*(α)` and
`(1 − α) · y*(α) ∼₂ x*(α)` (the book's "the pair"; not checked in the book, gap E8). -/
theorem claim_15_4_b [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) :
    ∃! p : X × X, P.Indiff 0 (P.pD (BargainingProblem.contProb α) p.1) (sure p.2) ∧
      P.Indiff 1 (P.pD (BargainingProblem.contProb α) p.2) (sure p.1) ∧
      P.IsStronglyEfficient p.1 ∧ P.IsStronglyEfficient p.2 := by
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  refine ⟨P.bkPair α, ⟨(P.bkEq130_iff_indiff α _ _).1 h |>.1,
    (P.bkEq130_iff_indiff α _ _).1 h |>.2, hx, hy⟩, fun p ⟨h0, h1, hpx, hpy⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := P.bkPair_unique α h hx hy ((P.bkEq130_iff_indiff α _ _).2 ⟨h0, h1⟩) hpx hpy
  exact Prod.ext e1 e2


/-! ### The ordering of the pair and the Nash solution (claim 15.4 c) -/

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The ordering step of the proof of Proposition 310.3 (Figure 311.1), in normalised
utilities: if `x` is efficient, `vᵢ(y) = λ vᵢ(x)` and `vⱼ(x) = λ vⱼ(y)` with `λ ∈ (0, 1)`, then
`vᵢ(x) ≥ 1 = vᵢ(z*)`. -/
theorem one_le_normU_of_pair {i j : Fin 2} (hji : j ≠ i) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) {x y : X} (hy : P.normU i y = lam * P.normU i x)
    (hx1 : P.normU j x = lam * P.normU j y) (hx : P.IsStronglyEfficient x) :
    1 ≤ P.normU i x := by
  by_contra hlt
  push Not at hlt
  rw [P.isStronglyEfficient_iff_normU hji] at hx
  have hsum := P.normU_sum_le hji x
  have ha0 := P.normU_nonneg i x
  have hb0 := P.normU_nonneg j y
  by_cases hb : P.normU j y < 1
  · apply hx
    refine ⟨P.nashSolution, ?_, ?_, Or.inl ?_⟩ <;> rw [P.normU_nash]
    · exact hlt.le
    · rw [hx1]
      nlinarith
    · exact hlt
  · push Not at hb
    have hla : lam * P.normU i x < 1 := by nlinarith
    have hθ0 : 0 ≤ (1 - P.normU i x) / (1 - lam * P.normU i x) :=
      div_nonneg (by linarith) (by linarith)
    have hθ1 : (1 - P.normU i x) / (1 - lam * P.normU i x) ≤ 1 :=
      (div_le_one (by linarith)).2 (by nlinarith)
    obtain ⟨w, hw⟩ := P.normU_convex y P.nashSolution ⟨_, hθ0, hθ1⟩
    have hwi := hw i
    have hwj := hw j
    rw [P.normU_nash] at hwi hwj
    change P.normU i w = (1 - P.normU i x) / (1 - lam * P.normU i x) * P.normU i y +
      (1 - (1 - P.normU i x) / (1 - lam * P.normU i x)) * 1 at hwi
    change P.normU j w = (1 - P.normU i x) / (1 - lam * P.normU i x) * P.normU j y +
      (1 - (1 - P.normU i x) / (1 - lam * P.normU i x)) * 1 at hwj
    rw [hy] at hwi
    rw [hx1] at hx hsum
    set a := P.normU i x
    set b' := P.normU j y
    set θ := (1 - a) / (1 - lam * a)
    have hθ : θ * (1 - lam * a) = 1 - a := div_mul_cancel₀ _ (by linarith)
    have hwi' : P.normU i w = a := by
      rw [hwi]
      linear_combination -hθ
    have key : 0 < b' * (1 - a - lam * a) + a := by
      nlinarith [mul_le_mul_of_nonneg_left (show lam * b' ≤ 2 - a by linarith) ha0,
        mul_nonneg (sub_nonneg.2 hlt.le) (sub_nonneg.2 hb),
        mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]
    have e : (1 - lam * a) * (P.normU j w - lam * b') =
        (1 - lam) * (b' * (1 - a - lam * a) + a) := by
      rw [hwj]
      linear_combination (b' - 1) * hθ
    have hpos : 0 < (1 - lam * a) * (P.normU j w - lam * b') := by
      rw [e]
      exact mul_pos (sub_pos.2 hl1) key
    have hwj' : lam * b' < P.normU j w := by
      have := (pos_iff_pos_of_mul_pos hpos).1 (by linarith)
      linarith
    exact hx ⟨w, hwi'.ge, hwj'.le, Or.inr hwj'⟩

/-- The utilities of the pair are squeezed around those of `z*`: `1 ≤ v₁(x*(α))`,
`(1 − α) v₁(x*(α)) ≤ 1`, `1 ≤ v₂(y*(α))`, `(1 − α) v₂(y*(α)) ≤ 1` (normalised utilities,
`vᵢ(z*) = 1`). -/
theorem bkPair_bounds (α : BargainingGames.BkProb) {x y : X}
    (h : BargainingGames.BkEq130 α P.gain x y) (hx : P.IsStronglyEfficient x)
    (hy : P.IsStronglyEfficient y) :
    1 ≤ P.normU 0 x ∧ (1 - (α : ℝ)) * P.normU 0 x ≤ 1 ∧ 1 ≤ P.normU 1 y ∧
      (1 - (α : ℝ)) * P.normU 1 y ≤ 1 := by
  have hl0 : 0 < 1 - (α : ℝ) := by linarith [α.lt_one]
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  rw [P.bkEq130_iff_normU] at h
  have h1 := P.one_le_normU_of_pair (show (1 : Fin 2) ≠ 0 by decide) hl0 hl1 h.1 h.2 hx
  have h2 := P.one_le_normU_of_pair (show (0 : Fin 2) ≠ 1 by decide) hl0 hl1 h.2 h.1 hy
  have hz := P.nashSolution_isStronglyEfficient
  rw [P.isStronglyEfficient_iff_normU (show (1 : Fin 2) ≠ 0 by decide), P.normU_nash,
    P.normU_nash] at hz
  refine ⟨h1, ?_, h2, ?_⟩
  · by_contra hc
    push Not at hc
    exact hz ⟨y, by rw [h.1]; exact hc.le, h2, Or.inl (by rw [h.1]; exact hc)⟩
  · by_contra hc
    push Not at hc
    exact hz ⟨x, h1, by rw [h.2]; exact hc.le, Or.inr (by rw [h.2]; exact hc)⟩

/-- The normalised utilities of the pair lie between `1 − α` and `1 / (1 − α)`. -/
theorem bkPair_normU_mem (α : BargainingGames.BkProb) (i : Fin 2) :
    (1 - (α : ℝ) ≤ P.normU i (P.bkPair α).1 ∧ P.normU i (P.bkPair α).1 ≤ (1 - (α : ℝ))⁻¹) ∧
      (1 - (α : ℝ) ≤ P.normU i (P.bkPair α).2 ∧ P.normU i (P.bkPair α).2 ≤ (1 - (α : ℝ))⁻¹) := by
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  obtain ⟨b1, b2, b3, b4⟩ := P.bkPair_bounds α h hx hy
  have hn := (P.bkEq130_iff_normU α _ _).1 h
  have hl0 : 0 < 1 - (α : ℝ) := by linarith [α.lt_one]
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  have hle : ∀ v : ℝ, (1 - (α : ℝ)) * v ≤ 1 → v ≤ (1 - (α : ℝ))⁻¹ := fun v hv => by
    rw [inv_eq_one_div, le_div_iff₀ hl0]
    linarith
  have hinv : 1 ≤ (1 - (α : ℝ))⁻¹ := hle 1 (by linarith)
  fin_cases i
  · refine ⟨⟨by change 1 - (α : ℝ) ≤ P.normU 0 (P.bkPair α).1; linarith, hle _ b2⟩, ⟨?_, ?_⟩⟩
    · change 1 - (α : ℝ) ≤ P.normU 0 (P.bkPair α).2
      rw [hn.1]
      nlinarith
    · change P.normU 0 (P.bkPair α).2 ≤ (1 - (α : ℝ))⁻¹
      rw [hn.1]
      linarith
  · refine ⟨⟨?_, ?_⟩, ⟨by change 1 - (α : ℝ) ≤ P.normU 1 (P.bkPair α).2; linarith,
      hle _ b4⟩⟩
    · change 1 - (α : ℝ) ≤ P.normU 1 (P.bkPair α).1
      rw [hn.2]
      nlinarith
    · change P.normU 1 (P.bkPair α).1 ≤ (1 - (α : ℝ))⁻¹
      rw [hn.2]
      linarith

end BargainingProblem

/-- **Claim** (O&R, §15.4, pp. 310–311, proof of Proposition 310.3 and Figure 311.1). For
`α ∈ (0, 1)` a pair `(x*(α), y*(α))` of efficient agreements satisfying (130.1) has
`u₁(x*(α)) u₂(x*(α)) = u₁(y*(α)) u₂(y*(α))` (gains over `D`, i.e. `uᵢ(D) = 0`),
`x*(α) ≻₁ y*(α)`, and `x*(α) ≿₁ z* ≿₁ y*(α)` with `z*` the Nash solution. The ordering, which the
book reads off Figure 311.1, is proved from convexity (`one_le_normU_of_pair`). (Book error E4:
the book claims `x*(α) ≻₁ y*(α)` for `α ∈ [0, 1)`; see `claim_15_4_c_printed_false`.) -/
theorem claim_15_4_c [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) {x y : X} (h : BargainingGames.BkEq130 α P.gain x y)
    (hx : P.IsStronglyEfficient x) (hy : P.IsStronglyEfficient y) :
    P.nashProduct x = P.nashProduct y ∧ P.Strict 0 (sure x) (sure y) ∧
      P.Pref 0 (sure x) (sure P.nashSolution) ∧ P.Pref 0 (sure P.nashSolution) (sure y) := by
  obtain ⟨b1, b2, -, -⟩ := P.bkPair_bounds α h hx hy
  have hn := (P.bkEq130_iff_normU α x y).1 h
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BargainingProblem.nashProduct
    rw [h.1, h.2]
    ring
  · rw [BargainingProblem.strict_iff, eu_sure, eu_sure]
    have hlt : P.normU 0 y < P.normU 0 x := by
      rw [hn.1]
      nlinarith
    exact lt_of_not_ge fun hc => absurd ((P.normU_le_iff 0 x y).2 hc) (not_le.2 hlt)
  · rw [BargainingProblem.pref_iff, eu_sure, eu_sure, ← P.normU_le_iff, P.normU_nash]
    exact b1
  · rw [BargainingProblem.pref_iff, eu_sure, eu_sure, ← P.normU_le_iff, P.normU_nash, hn.1]
    exact b2

/-- **Claim 15.4 c as printed is false at `α = 0`** (book error E4, O&R p. 310: "for all
`α ∈ [0, 1)`"). With `α = 0` the conditions `(1 − α) · x ∼₁ y`, `(1 − α) · y ∼₂ x` on efficient
agreements hold for `x = y = z*`, and `x ≻₁ y` fails. -/
theorem claim_15_4_c_printed_false [TopologicalSpace X] (P : BargainingProblem X) :
    ¬ ∀ α ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, P.IsStronglyEfficient x → P.IsStronglyEfficient y →
      P.gain 0 y = (1 - α) * P.gain 0 x → P.gain 1 x = (1 - α) * P.gain 1 y →
      P.Strict 0 (sure x) (sure y) := by
  intro h
  have hs := h 0 ⟨le_rfl, zero_lt_one⟩ P.nashSolution P.nashSolution
    P.nashSolution_isStronglyEfficient P.nashSolution_isStronglyEfficient (by ring) (by ring)
  exact hs.2 hs.1

/-! ### Claim 15.4 a: the subgame perfect equilibria (via Exercise 130.2) -/

/-- **Claim** (O&R, §15.4, p. 310). For a bargaining problem and `α ∈ (0, 1)` the bargaining
game of alternating offers with breakdown probability `α` (project 06, utilities `uᵢ − uᵢ(D)`)
has a subgame perfect equilibrium, and in every subgame perfect equilibrium, after any rounds
`xs` of rejected proposals, the proposer proposes `x*(α)` or `y*(α)` (the pair of
`claim_15_4_b`, by the parity of the period) and the responder accepts it, accepts every
proposal he strictly prefers and rejects every proposal he finds strictly worse. This is
project 06's Exercise 130.2, whose hypotheses ("assumptions analogous to A1–A4", unchecked in
the book, gap E8) hold by `bkHyp`, `bkHyp_unique_pair`, `preconnectedSpace`, `nontrivial`. -/
theorem claim_15_4_a [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) :
    BargainingGames.BkIsSPE α P.gain (BargainingGames.bkRubProfile α P.gain P.bkHyp.cont
        P.bkHyp.nonneg (P.bkPair α).1 (P.bkPair α).2) ∧
    ∀ s : BargainingGames.BkProfile X, BargainingGames.BkIsSPE α P.gain s → ∀ xs : List X,
      (s (BargainingGames.proposerAt xs.length) ⟨BargainingGames.brounds xs,
          BargainingGames.isNonterminal_brounds xs (P.bkPair α).1,
          BargainingGames.bkPlayer_brounds xs⟩).1 =
        Sum.inl (Sum.inl (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2
          xs.length)) ∧
      (s (BargainingGames.responderAt xs.length) ⟨BargainingGames.brounds xs ++
          [Sum.inl (Sum.inl (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2
            xs.length))],
          BargainingGames.isNonterminal_bpropose xs _, BargainingGames.bkPlayer_propose xs _⟩).1 =
        Sum.inl (Sum.inr true) ∧
      (∀ y, P.gain (BargainingGames.responderAt xs.length)
            (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2 xs.length) <
          P.gain (BargainingGames.responderAt xs.length) y →
        (s (BargainingGames.responderAt xs.length) ⟨BargainingGames.brounds xs ++
          [Sum.inl (Sum.inl y)], BargainingGames.isNonterminal_bpropose xs y,
          BargainingGames.bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr true)) ∧
      (∀ y, P.gain (BargainingGames.responderAt xs.length) y <
          P.gain (BargainingGames.responderAt xs.length)
            (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2 xs.length) →
        (s (BargainingGames.responderAt xs.length) ⟨BargainingGames.brounds xs ++
          [Sum.inl (Sum.inl y)], BargainingGames.isNonterminal_bpropose xs y,
          BargainingGames.bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr false)) := by
  have := P.nontrivial
  have := P.preconnectedSpace
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  exact BargainingGames.exercise_130_2 α P.bkHyp (P.bkHyp_unique_pair α)
    ⟨h, (P.bkEfficient_gain_iff _).2 hx, (P.bkEfficient_gain_iff _).2 hy⟩

/-- **Claim 15.4 a at the start of the game** (O&R, p. 310): the game has a subgame perfect
equilibrium, and in every one player 1 proposes `x*(α)` at the start and player 2 accepts, so
the outcome is the agreement `x*(α)` reached immediately. -/
theorem claim_15_4_a_start [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) :
    (∃ s, BargainingGames.BkIsSPE α P.gain s) ∧
    ∀ s : BargainingGames.BkProfile X, BargainingGames.BkIsSPE α P.gain s →
      (s (BargainingGames.proposerAt 0) ⟨BargainingGames.brounds [],
          BargainingGames.isNonterminal_brounds [] (P.bkPair α).1,
          BargainingGames.bkPlayer_brounds []⟩).1 = Sum.inl (Sum.inl (P.bkPair α).1) ∧
      (s (BargainingGames.responderAt 0) ⟨BargainingGames.brounds [] ++
          [Sum.inl (Sum.inl (P.bkPair α).1)],
          BargainingGames.isNonterminal_bpropose [] _, BargainingGames.bkPlayer_propose [] _⟩).1 =
        Sum.inl (Sum.inr true) := by
  obtain ⟨hex, hall⟩ := claim_15_4_a P α
  refine ⟨⟨_, hex⟩, fun s hs => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hall s hs []
  have e : BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2 ([] : List X).length =
      (P.bkPair α).1 := by
    simp [BargainingGames.eqProposal]
  rw [e] at h1
  exact ⟨h1, h2⟩

/-! ### Proposition 310.3: the limit `α → 0` -/

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- A family of agreements whose normalised utilities are squeezed between `1 − α` and
`1 / (1 − α)` converges to the Nash solution as `α → 0`. Book gap E9: the passage from the
utilities to the agreements uses that the utility map is a homeomorphism onto `U`
(`isClosedEmbedding_uvec`). -/
theorem tendsto_nash_of_normU (f : BargainingGames.BkProb → X)
    (hf : ∀ (α : BargainingGames.BkProb) i,
      1 - (α : ℝ) ≤ P.normU i (f α) ∧ P.normU i (f α) ≤ (1 - (α : ℝ))⁻¹) :
    Filter.Tendsto f (Filter.comap Subtype.val (nhds 0)) (nhds P.nashSolution) := by
  have hv : Filter.Tendsto (fun α : BargainingGames.BkProb => (α : ℝ))
      (Filter.comap Subtype.val (nhds 0)) (nhds 0) := Filter.tendsto_comap
  have hl : Filter.Tendsto (fun α : BargainingGames.BkProb => 1 - (α : ℝ))
      (Filter.comap Subtype.val (nhds 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  have hinv : Filter.Tendsto (fun α : BargainingGames.BkProb => (1 - (α : ℝ))⁻¹)
      (Filter.comap Subtype.val (nhds 0)) (nhds 1) := by
    simpa using hl.inv₀ one_ne_zero
  rw [P.isClosedEmbedding_uvec.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  have hn : Filter.Tendsto (fun α => P.normU i (f α)) (Filter.comap Subtype.val (nhds 0))
      (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hinv (fun α => (hf α i).1) fun α => (hf α i).2
  have e : ∀ x, P.uvec x i = P.normU i x * P.gain i P.nashSolution + P.u i P.D := fun x => by
    rw [← P.gain_eq_normU_mul, gain]
    simp [uvec]
  have h := (hn.mul_const (P.gain i P.nashSolution)).add_const (P.u i P.D)
  rw [one_mul] at h
  simp only [Function.comp_apply, e, P.normU_nash, one_mul]
  exact h

end BargainingProblem

/-- The limit `α → 0` within `(0, 1)` is a proper filter, so Proposition 310.3 is not vacuous. -/
theorem bkProb_comap_neBot :
    (Filter.comap (Subtype.val : BargainingGames.BkProb → ℝ) (nhds 0)).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have h0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have h1 : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨⟨min (ε / 2) (1 / 2), h0, h1⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- **Proposition 310.3** (O&R, p. 310). For a bargaining problem, the agreements `x*(α)` and
`y*(α)` proposed in the subgame perfect equilibria of the game with breakdown probability
`α ∈ (0, 1)` (`claim_15_4_a`) both converge to the Nash solution `z*` as `α → 0`. Book error
E4 ("`α ∈ [0, 1)`") is corrected to `α ∈ (0, 1)` (`claim_15_4_c_printed_false`); book gap E9
(convergence of agreements from convergence of utilities) is supplied by the homeomorphism of
`X` onto `U` (`BargainingProblem.tendsto_nash_of_normU`). -/
theorem proposition_310_3 [TopologicalSpace X] (P : BargainingProblem X) :
    Filter.Tendsto (fun α => (P.bkPair α).1) (Filter.comap Subtype.val (nhds 0))
        (nhds P.nashSolution) ∧
      Filter.Tendsto (fun α => (P.bkPair α).2) (Filter.comap Subtype.val (nhds 0))
        (nhds P.nashSolution) :=
  ⟨P.tendsto_nash_of_normU _ fun (α : BargainingGames.BkProb) i => (P.bkPair_normU_mem α i).1,
    P.tendsto_nash_of_normU _ fun (α : BargainingGames.BkProb) i => (P.bkPair_normU_mem α i).2⟩

/-- **Claim** (O&R, §15.5, p. 311). The bargaining game with breakdown probability `α`
approximately SPE-implements the Nash solution: for every neighbourhood `N` of the Nash solution
`z*` there is `α₀ > 0` such that for every `α ∈ (0, α₀)`, in every subgame perfect equilibrium
player 1 proposes at the start an agreement in `N` and player 2 accepts it. -/
theorem claim_15_5_a [TopologicalSpace X] (P : BargainingProblem X) {N : Set X}
    (hN : N ∈ nhds P.nashSolution) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : BargainingGames.BkProb, (α : ℝ) < α₀ →
      (∃ s, BargainingGames.BkIsSPE α P.gain s) ∧
      ∀ s : BargainingGames.BkProfile X, BargainingGames.BkIsSPE α P.gain s →
        ∃ x ∈ N, (s (BargainingGames.proposerAt 0) ⟨BargainingGames.brounds [],
            BargainingGames.isNonterminal_brounds [] x,
            BargainingGames.bkPlayer_brounds []⟩).1 = Sum.inl (Sum.inl x) ∧
          (s (BargainingGames.responderAt 0) ⟨BargainingGames.brounds [] ++
            [Sum.inl (Sum.inl x)], BargainingGames.isNonterminal_bpropose [] _,
            BargainingGames.bkPlayer_propose [] _⟩).1 = Sum.inl (Sum.inr true) := by
  have h := (proposition_310_3 P).1 hN
  rw [Filter.mem_map, Filter.mem_comap] at h
  obtain ⟨t, ht, hsub⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ε, hε, fun α hα => ⟨(claim_15_4_a_start P α).1, fun s hs => ?_⟩⟩
  have hmem : (P.bkPair α).1 ∈ N := by
    apply hsub
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos α.2.1]
    exact hα
  exact ⟨_, hmem, (claim_15_4_a_start P α).2 s hs⟩

end OR.NashSolution
