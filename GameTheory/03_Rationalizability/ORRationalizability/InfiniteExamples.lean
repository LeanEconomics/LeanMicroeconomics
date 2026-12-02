/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.FiniteExamples

/-!
# Rationalizability in games with infinite action sets

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 56-57): Exercises 56.4
and 57.1, both two-player games in which each player chooses a point of the unit interval
(`UnitActions = [0, 1]`). Beliefs are this project's `Belief A i`, probability mass functions
on the other player's actions (countable support); the payoffs are bounded, so expected payoffs
are absolutely summable series.

* **Exercise 56.4** (Cournot duopoly, `cournot56`, `uᵢ(a₁, a₂) = aᵢ(1 − a₁ − a₂)`). Against a
  belief with mean `E` of the opponent's quantity the expected payoff is `x(1 − x) − xE`
  (`tsum_pmf_cournot`), whose unique maximiser on `[0, 1]` is `(1 − E)/2` (`cournot56_argmax`,
  `cournot56_br`). For a family `(Zⱼ)` satisfying Definition 55.1, let `M` and `m` be the
  supremum and infimum of `Z₁ ∪ Z₂`; then `M ≤ (1 − m)/2` and `m ≥ (1 − M)/2`, so `M = m = 1/3`.
  Hence each player's only rationalizable action is `1/3` (`exercise_56_4`), his unique Nash
  equilibrium action (`exercise_56_4_nash`).
* **Exercise 57.1** (location game `location57`, payoff `−|a₁ − a₂|`). (a) Every action is
  rationalizable (`exercise_57_1_a`); (b) the Nash equilibria are the profiles with `a₁ = a₂`
  (`exercise_57_1_b`). With the distance revealed, the modified Definition 55.1 is
  `IsDistRationalizingFamily`/`IsDistRationalizable`: sets `Zⱼ` of action–distance pairs, each
  `(aⱼ, d) ∈ Zⱼ` a best response to a belief whose support consists of actions `b ∈ {aⱼ − d,
  aⱼ + d}` with `(b, d)` in the opponent's set. (c) For `d > 0` no pair `(aᵢ, d)` is
  rationalizable (`exercise_57_1_c`): a best response to a belief on `{aⱼ − d, aⱼ + d}` must put
  positive probability on `aⱼ − d` (`location57_descent`), and iterating gives actions
  `aᵢ − nd ≥ 0` for every `n`; no compactness is used. (d) Every `(aᵢ, 0)` is rationalizable
  (`exercise_57_1_d`). The modified notion refines Definition 55.1
  (`isRationalizable_of_isDistRationalizable`).

Departures. The book's beliefs on `[0, 1]` are probability measures; we use probability mass
functions (the project's notion of belief). The support condition of Exercise 57.1 is printed
as `{aⱼ − d, aⱼ + d}` for a belief rationalizing `(aᵢ, d)`; it is read with the rationalized
action (`aⱼ` in the indexing of Definition 55.1), the opponent's pairs carrying the same `d`.
Read literally with `aⱼ` the opponent's action in the support, the condition is unsatisfiable
for `d > 0` (`exercise_57_1_literal_vacuous`).
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

/-! ### Tools: expectations under a probability mass function -/

/-- The probabilities of a probability mass function, as reals, sum to `1`. -/
theorem pmf_tsum_toReal {β : Type*} (ν : PMF β) : ∑' b, (ν b).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun b => ν.apply_ne_top b, ν.tsum_coe, ENNReal.toReal_one]

/-- The expectation of a bounded function under a probability mass function is summable. -/
theorem summable_pmf_toReal_mul {β : Type*} (ν : PMF β) (f : β → ℝ) (C : ℝ)
    (hf : ∀ b, |f b| ≤ C) : Summable fun b => (ν b).toReal * f b := by
  refine Summable.of_norm_bounded ((ENNReal.summable_toReal ν.tsum_coe_ne_top).mul_right C)
    fun b => ?_
  rw [Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
  exact mul_le_mul_of_nonneg_left (hf b) ENNReal.toReal_nonneg

/-- The expectation of a function bounded below by `m` on the support is at least `m`. -/
theorem le_tsum_pmf {β : Type*} (ν : PMF β) (f : β → ℝ) (C : ℝ) (hf : ∀ b, |f b| ≤ C)
    (m : ℝ) (hm : ∀ b ∈ ν.support, m ≤ f b) : m ≤ ∑' b, (ν b).toReal * f b := by
  have hpt : ∀ b, (ν b).toReal * m ≤ (ν b).toReal * f b := by
    intro b
    by_cases hb : b ∈ ν.support
    · exact mul_le_mul_of_nonneg_left (hm b hb) ENNReal.toReal_nonneg
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  calc m = ∑' b, (ν b).toReal * m := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]
    _ ≤ _ := Summable.tsum_le_tsum hpt
        ((ENNReal.summable_toReal ν.tsum_coe_ne_top).mul_right m)
        (summable_pmf_toReal_mul ν f C hf)

/-- The expectation of a function bounded above by `M` on the support is at most `M`. -/
theorem tsum_pmf_le {β : Type*} (ν : PMF β) (f : β → ℝ) (C : ℝ) (hf : ∀ b, |f b| ≤ C)
    (M : ℝ) (hM : ∀ b ∈ ν.support, f b ≤ M) : ∑' b, (ν b).toReal * f b ≤ M := by
  have h := le_tsum_pmf ν (fun b => -f b) C (fun b => by rw [abs_neg]; exact hf b) (-M)
    fun b hb => neg_le_neg (hM b hb)
  simp_rw [mul_neg, tsum_neg] at h
  linarith

/-- The expectation of a function that is constant (`= r`) on the support is `r`. -/
theorem tsum_pmf_eq_of_support {β : Type*} (ν : PMF β) (f : β → ℝ) (r : ℝ)
    (hf : ∀ b ∈ ν.support, f b = r) : ∑' b, (ν b).toReal * f b = r := by
  have h : (fun b => (ν b).toReal * f b) = fun b => (ν b).toReal * r := by
    funext b
    by_cases hb : b ∈ ν.support
    · rw [hf b hb]
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  rw [h, tsum_mul_right, pmf_tsum_toReal, one_mul]

/-- The unit interval `[0, 1]`: the action set of each player in Exercises 56.4 and 57.1. -/
abbrev UnitActions : Type := Set.Icc (0 : ℝ) 1

/-- With two players, every player has an opponent. -/
theorem exists_ne_fin_two (j : Fin 2) : ∃ k : Fin 2, k ≠ j :=
  ⟨j + 1, by fin_cases j <;> decide⟩

/-! ### Exercise 56.4: Cournot duopoly (p. 56) -/

/-- The Cournot duopoly of **Exercise 56.4** (O&R, p. 56): `N = {1, 2}`, `Aᵢ = [0, 1]` and
`uᵢ(a₁, a₂) = aᵢ(1 − a₁ − a₂)`. -/
def cournot56 : NormalForm (Fin 2) fun _ => UnitActions :=
  payoffTable (fun x y => (x : ℝ) * (1 - x - y)) (fun x y => (y : ℝ) * (1 - x - y))

/-- The quantity `1/3`. -/
noncomputable def cournot56Third : UnitActions := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The payoff of player `j` in the Cournot duopoly, in the `(a₋ⱼ, aⱼ)` notation, with `k` the
opponent: `y(1 − y − a_k)`. -/
theorem cournot56_payoff_combine (j : Fin 2)
    (b : OthersProfile (fun _ : Fin 2 => UnitActions) j) (y : UnitActions)
    (k : {k // k ≠ j}) : cournot56.payoff j (combine b y) = (y : ℝ) * (1 - y - b k) := by
  obtain ⟨k, hk⟩ := k
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · obtain rfl : k = 1 := by fin_cases k <;> simp_all
    rw [cournot56, payoffTable_payoff_combine_zero]
  · obtain rfl : k = 0 := by fin_cases k <;> simp_all
    rw [cournot56, payoffTable_payoff_combine_one]
    ring

/-- The expected Cournot payoff of the quantity `x` against a distribution of the opponent's
quantity `f` with mean `E`: `x(1 − x) − xE`. -/
theorem tsum_pmf_cournot {β : Type*} (ν : PMF β) (f : β → ℝ) (hf : ∀ b, |f b| ≤ 1) (x : ℝ) :
    ∑' b, (ν b).toReal * (x * (1 - x - f b)) =
      x * (1 - x) - x * ∑' b, (ν b).toReal * f b := by
  have h1 := ENNReal.summable_toReal ν.tsum_coe_ne_top
  have h2 := summable_pmf_toReal_mul ν f 1 hf
  have h : (fun b => (ν b).toReal * (x * (1 - x - f b))) =
      fun b => (ν b).toReal * (x * (1 - x)) - x * ((ν b).toReal * f b) := by
    funext b
    ring
  rw [h, (h1.mul_right _).tsum_sub (h2.mul_left _), tsum_mul_right, tsum_mul_left,
    pmf_tsum_toReal]
  ring

/-- Against a mean opponent quantity `E ∈ [0, 1]` the unique best quantity in `[0, 1]` is
`(1 − E)/2`. -/
theorem cournot56_argmax {x E : ℝ} (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, y * (1 - y) - y * E ≤ x * (1 - x) - x * E) :
    x = (1 - E) / 2 := by
  have h' := h ((1 - E) / 2) ⟨by linarith [hE.2], by linarith [hE.1]⟩
  have hsq : (x - (1 - E) / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have := (pow_eq_zero_iff two_ne_zero).mp hsq
  linarith

/-- In the Cournot duopoly, an action `x` of player `j` that is a best response to a belief `μ`
is `(1 − E)/2`, where `E` is the mean of the opponent's quantity under `μ`. -/
theorem cournot56_br {j : Fin 2} {μ : Belief (fun _ : Fin 2 => UnitActions) j} {x : UnitActions}
    (k : {k // k ≠ j}) (h : IsBRToBelief cournot56 j μ x) :
    (x : ℝ) = (1 - ∑' b, (μ b).toReal * (b k : ℝ)) / 2 := by
  have hb : ∀ b : OthersProfile (fun _ : Fin 2 => UnitActions) j, |((b k : UnitActions) : ℝ)| ≤ 1 :=
    fun b => abs_le.mpr ⟨by linarith [(b k).2.1], (b k).2.2⟩
  have hval : ∀ y : UnitActions, beliefValue cournot56 j μ y =
      (y : ℝ) * (1 - y) - y * ∑' b, (μ b).toReal * (b k : ℝ) := by
    intro y
    unfold beliefValue
    simp_rw [cournot56_payoff_combine j _ y k]
    exact tsum_pmf_cournot μ _ hb y
  refine cournot56_argmax ⟨le_tsum_pmf μ _ 1 hb 0 fun b _ => (b k).2.1,
    tsum_pmf_le μ _ 1 hb 1 fun b _ => (b k).2.2⟩ fun y hy => ?_
  have := h ⟨y, hy⟩
  rwa [hval, hval] at this

/-- **Exercise 56.4** (O&R, p. 56), Nash equilibrium: the unique Nash equilibrium of the
Cournot duopoly is `(1/3, 1/3)`. -/
theorem exercise_56_4_nash (x y : UnitActions) :
    (StrategicGame.ofPayoff cournot56).IsNashEquilibrium (prof2 x y) ↔
      x = cournot56Third ∧ y = cournot56Third := by
  rw [cournot56, isNashEquilibrium_payoffTable_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hx := cournot56_argmax y.2 fun z hz => by
      have := h1 ⟨z, hz⟩
      simp only at this
      linarith
    have hy := cournot56_argmax x.2 fun z hz => by
      have := h2 ⟨z, hz⟩
      simp only at this
      linarith
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change (x : ℝ) = 1 / 3
      linarith
    · change (y : ℝ) = 1 / 3
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · change (x' : ℝ) * (1 - x' - 1 / 3) ≤ 1 / 3 * (1 - 1 / 3 - 1 / 3)
      nlinarith [sq_nonneg ((x' : ℝ) - 1 / 3)]
    · change (y' : ℝ) * (1 - 1 / 3 - y') ≤ 1 / 3 * (1 - 1 / 3 - 1 / 3)
      nlinarith [sq_nonneg ((y' : ℝ) - 1 / 3)]

/-- **Exercise 56.4** (O&R, p. 56), the hard half: in the Cournot duopoly no quantity other than
`1/3` is rationalizable. For a family `(Zⱼ)` satisfying Definition 55.1, every `z ∈ Zⱼ` is
`(1 − E)/2` with `E` the mean of a belief supported in the opponent's set, so with `M` and `m`
the supremum and infimum of `Z₁ ∪ Z₂`: `(1 − M)/2 ≤ z ≤ (1 − m)/2`; hence `M ≤ (1 − m)/2`,
`m ≥ (1 − M)/2`, which force `m = M = 1/3`. -/
theorem exercise_56_4_subset (i : Fin 2) : rationalizableSet cournot56 i ⊆ {cournot56Third} := by
  rintro x ⟨Z, hZ, hx⟩
  let S : Set ℝ := {v | ∃ j, ∃ z ∈ Z j, (z : ℝ) = v}
  have hxS : (x : ℝ) ∈ S := ⟨i, x, hx, rfl⟩
  have hSne : S.Nonempty := ⟨x, hxS⟩
  have hbdd : BddAbove S := ⟨1, by rintro v ⟨j, z, -, rfl⟩; exact z.2.2⟩
  have hbdd' : BddBelow S := ⟨0, by rintro v ⟨j, z, -, rfl⟩; exact z.2.1⟩
  have key : ∀ v ∈ S, (1 - sSup S) / 2 ≤ v ∧ v ≤ (1 - sInf S) / 2 := by
    rintro v ⟨j, z, hz, rfl⟩
    obtain ⟨μ, hμ, hbr⟩ := hZ j z hz
    obtain ⟨k, hk⟩ := exists_ne_fin_two j
    have hb : ∀ b : OthersProfile (fun _ : Fin 2 => UnitActions) j,
        |((b ⟨k, hk⟩ : UnitActions) : ℝ)| ≤ 1 :=
      fun b => abs_le.mpr ⟨by linarith [(b ⟨k, hk⟩).2.1], (b ⟨k, hk⟩).2.2⟩
    have hin : ∀ b ∈ μ.support, ((b ⟨k, hk⟩ : UnitActions) : ℝ) ∈ S :=
      fun b hbs => ⟨k, b ⟨k, hk⟩, hμ hbs ⟨k, hk⟩, rfl⟩
    have hE1 := tsum_pmf_le μ _ 1 hb (sSup S) fun b hbs => le_csSup hbdd (hin b hbs)
    have hE2 := le_tsum_pmf μ _ 1 hb (sInf S) fun b hbs => csInf_le hbdd' (hin b hbs)
    have hz' := cournot56_br ⟨k, hk⟩ hbr
    constructor <;> linarith
  have hM : sSup S ≤ (1 - sInf S) / 2 := csSup_le hSne fun v hv => (key v hv).2
  have hm : (1 - sSup S) / 2 ≤ sInf S := le_csInf hSne fun v hv => (key v hv).1
  have h1 := csInf_le hbdd' hxS
  have h2 := le_csSup hbdd hxS
  refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
  change (x : ℝ) = 1 / 3
  linarith

/-- **Exercise 56.4** (O&R, p. 56). In the Cournot duopoly with `Aᵢ = [0, 1]` and
`uᵢ(a₁, a₂) = aᵢ(1 − a₁ − a₂)`, each player's only rationalizable action is his unique Nash
equilibrium action `1/3` (`exercise_56_4_nash`): `1/3` is rationalizable as a Nash equilibrium
action (claim 4.1 (a)), and nothing else is (`exercise_56_4_subset`). -/
theorem exercise_56_4 (i : Fin 2) : rationalizableSet cournot56 i = {cournot56Third} := by
  refine Set.Subset.antisymm (exercise_56_4_subset i) (Set.singleton_subset_iff.mpr ?_)
  have hNE := (exercise_56_4_nash cournot56Third cournot56Third).mpr ⟨rfl, rfl⟩
  have h := claim_4_1_a cournot56 _ hNE i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact h
  · exact h

/-! ### Exercise 57.1: the location game (p. 57) -/

/-- The location game of **Exercise 57.1** (O&R, p. 57): two players choose locations
`a₁, a₂ ∈ [0, 1]` and each wishes to be as close as possible to the other, the payoff of each
being `−|a₁ − a₂|`. -/
def location57 : NormalForm (Fin 2) fun _ => UnitActions :=
  payoffTable (fun x y => -|(x : ℝ) - y|) (fun x y => -|(x : ℝ) - y|)

/-- The payoff of player `j` in the location game, in the `(a₋ⱼ, aⱼ)` notation, with `k` the
opponent: `−|y − a_k|`. -/
theorem location57_payoff_combine (j : Fin 2)
    (b : OthersProfile (fun _ : Fin 2 => UnitActions) j) (y : UnitActions)
    (k : {k // k ≠ j}) : location57.payoff j (combine b y) = -|(y : ℝ) - b k| := by
  obtain ⟨k, hk⟩ := k
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · obtain rfl : k = 1 := by fin_cases k <;> simp_all
    rw [location57, payoffTable_payoff_combine_zero]
  · obtain rfl : k = 0 := by fin_cases k <;> simp_all
    rw [location57, payoffTable_payoff_combine_one, abs_sub_comm]

/-- **Exercise 57.1 (a)** (O&R, p. 57). In the location game every action of each player is
rationalizable: each location is a best response to the belief that the opponent chooses the
same location (`Zⱼ = [0, 1]`). -/
theorem exercise_57_1_a (j : Fin 2) : rationalizableSet location57 j = Set.univ :=
  rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => by simp⟩)
    (fun y => ⟨y, fun y' => by simp⟩) j

/-- **Exercise 57.1 (b)** (O&R, p. 57). The set of Nash equilibria of the location game is
`{(a₁, a₂) : a₁ = a₂}`. -/
theorem exercise_57_1_b :
    {a | (StrategicGame.ofPayoff location57).IsNashEquilibrium a} = {a | a 0 = a 1} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : UnitActions, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  change (StrategicGame.ofPayoff location57).IsNashEquilibrium (prof2 x y) ↔ x = y
  rw [location57, isNashEquilibrium_payoffTable_iff]
  constructor
  · rintro ⟨h1, -⟩
    have h := h1 y
    simp only [sub_self, abs_zero, neg_zero, neg_nonneg] at h
    exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h))
  · rintro rfl
    exact ⟨fun x' => by simp, fun y' => by simp⟩

/-- The modified Definition 55.1 of **Exercise 57.1 (c)** (O&R, p. 57), each player being
informed of the distance to his opponent: a family `(Zⱼ)` of sets of action–distance pairs
such that every `(aⱼ, d) ∈ Zⱼ` is a best response (in the location game) to a belief `μ` of
player `j` whose support consists of opponent's actions `b ∈ {aⱼ − d, aⱼ + d}` with `(b, d)` in
the opponent's set (the opponent observes the same distance). (The book prints the support
condition with the index of the opponent; see the module docstring.) -/
def IsDistRationalizingFamily (Z : Fin 2 → Set (UnitActions × ℝ)) : Prop :=
  ∀ j, ∀ p ∈ Z j, ∃ μ : Belief (fun _ : Fin 2 => UnitActions) j,
    IsBRToBelief location57 j μ p.1 ∧ ∀ b ∈ μ.support, ∀ k : {k // k ≠ j},
      ((b k : ℝ) = p.1 - p.2 ∨ (b k : ℝ) = p.1 + p.2) ∧ (b k, p.2) ∈ Z k

/-- **Exercise 57.1 (c)** (O&R, p. 57): the pair `(x, d)` of player `i` is rationalizable in the
modified sense of Definition 55.1 (distance revealed). -/
def IsDistRationalizable (i : Fin 2) (x : UnitActions) (d : ℝ) : Prop :=
  ∃ Z, IsDistRationalizingFamily Z ∧ (x, d) ∈ Z i

/-- The modified notion refines Definition 55.1: if `(x, d)` is rationalizable with the distance
revealed, then `x` is rationalizable in the location game. -/
theorem isRationalizable_of_isDistRationalizable {i : Fin 2} {x : UnitActions} {d : ℝ}
    (h : IsDistRationalizable i x d) : IsRationalizable location57 i x := by
  obtain ⟨Z, hZ, hx⟩ := h
  refine ⟨fun j => Prod.fst '' Z j, fun j a ha => ?_, ⟨(x, d), hx, rfl⟩⟩
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨μ, hbr, hsupp⟩ := hZ j p hp
  exact ⟨μ, fun b hb k => ⟨(b k, p.2), (hsupp b hb k).2, rfl⟩, hbr⟩

/-- The descent step of Exercise 57.1 (c): if `(x, d) ∈ Zⱼ` with `d > 0`, then `(x − d, d)` lies
in some `Zₖ`. Otherwise the rationalizing belief is concentrated on `x + d`, to which `x` (at
distance `d > 0`) is not a best response. -/
theorem location57_descent {Z : Fin 2 → Set (UnitActions × ℝ)} (hZ : IsDistRationalizingFamily Z)
    {j : Fin 2} {x : UnitActions} {d : ℝ} (hd : 0 < d) (hx : (x, d) ∈ Z j) :
    ∃ k : Fin 2, ∃ y : UnitActions, (y, d) ∈ Z k ∧ (y : ℝ) = x - d := by
  obtain ⟨μ, hbr, hsupp⟩ := hZ j (x, d) hx
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  by_cases hex : ∃ b ∈ μ.support, ((b ⟨k, hk⟩ : UnitActions) : ℝ) = x - d
  · obtain ⟨b, hb, hbv⟩ := hex
    exact ⟨k, b ⟨k, hk⟩, (hsupp b hb ⟨k, hk⟩).2, hbv⟩
  · have hall : ∀ b ∈ μ.support, ((b ⟨k, hk⟩ : UnitActions) : ℝ) = x + d := fun b hb =>
      (hsupp b hb ⟨k, hk⟩).1.resolve_left fun h => hex ⟨b, hb, h⟩
    have hval : ∀ y : UnitActions, beliefValue location57 j μ y = -|(y : ℝ) - (x + d)| := by
      intro y
      unfold beliefValue
      simp_rw [location57_payoff_combine j _ y ⟨k, hk⟩]
      exact tsum_pmf_eq_of_support μ _ _ fun b hb => by rw [hall b hb]
    obtain ⟨b₀, hb₀⟩ := μ.support_nonempty
    have h := hbr (b₀ ⟨k, hk⟩)
    rw [hval, hval, hall b₀ hb₀] at h
    simp only [sub_self, abs_zero, neg_zero, sub_add_cancel_left, abs_neg, abs_of_pos hd] at h
    linarith

/-- **Exercise 57.1 (c)** (O&R, p. 57). With the distance revealed, for no `d > 0` is there an
action `aᵢ` for which `(aᵢ, d)` is rationalizable in the modified sense. By the descent step
(`location57_descent`), `(aᵢ − n d, d)` belongs to some `Zₖ` for every `n`, so `aᵢ − n d ≥ 0`
for every `n`, which fails for `n > 1/d`. -/
theorem exercise_57_1_c (i : Fin 2) (x : UnitActions) {d : ℝ} (hd : 0 < d) :
    ¬IsDistRationalizable i x d := by
  rintro ⟨Z, hZ, hx⟩
  have hiter : ∀ n : ℕ, ∃ k : Fin 2, ∃ y : UnitActions, (y, d) ∈ Z k ∧ (y : ℝ) = x - n * d := by
    intro n
    induction n with
    | zero => exact ⟨i, x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨k, y, hy, hyv⟩ := ih
      obtain ⟨k', y', hy', hy'v⟩ := location57_descent hZ hd hy
      exact ⟨k', y', hy', by rw [hy'v, hyv]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  obtain ⟨k, y, -, hyv⟩ := hiter n
  have hnd : 1 < n * d := by
    rw [div_lt_iff₀ hd] at hn
    exact hn
  linarith [y.2.1, x.2.2]

/-- **Exercise 57.1 (d)** (O&R, p. 57). With the distance revealed, `(aᵢ, 0)` is rationalizable
for every `aᵢ` (`Zⱼ = {(aᵢ, 0)}` for both players, with the belief that the opponent chooses
`aᵢ`). -/
theorem exercise_57_1_d (i : Fin 2) (x : UnitActions) : IsDistRationalizable i x 0 := by
  refine ⟨fun _ => {(x, 0)}, fun j p hp => ?_, rfl⟩
  obtain rfl : p = (x, 0) := hp
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  refine ⟨PMF.pure fun _ => x, fun y => ?_, fun b hb k' => ?_⟩
  · rw [beliefValue_pure, beliefValue_pure, location57_payoff_combine j _ _ ⟨k, hk⟩,
      location57_payoff_combine j _ _ ⟨k, hk⟩]
    simp
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨Or.inl (sub_zero _).symm, rfl⟩

/-- The support condition of Exercise 57.1 as printed, `supp μ ⊆ {aⱼ − d, aⱼ + d}`, read
literally with `aⱼ` the opponent's action at the point of the support, cannot hold for any
belief when `d > 0`; so the printed index must refer to the rationalized action (the reading of
`IsDistRationalizingFamily`). -/
theorem exercise_57_1_literal_vacuous {j : Fin 2} (μ : Belief (fun _ : Fin 2 => UnitActions) j)
    {d : ℝ} (hd : 0 < d) :
    ¬∀ b ∈ μ.support, ∀ k : {k // k ≠ j}, (b k : ℝ) = b k - d ∨ (b k : ℝ) = b k + d := by
  intro h
  obtain ⟨b, hb⟩ := μ.support_nonempty
  obtain ⟨k, hk⟩ := exists_ne_fin_two j
  rcases h b hb ⟨k, hk⟩ with h' | h' <;> linarith

end OR.Rationalizability
