/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandDefinitions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hylland's theorem: lotteries and special utility functions

Tools for the proof of Hylland's theorem (Börgers, Proposition 10.12, p. 196).

* `pairLottery a b α`: candidate `a` with probability `α` and `b` with probability `1 - α`.
* `pairLottery_unique`: a lottery that gives `b` at least the probability `1 - α` and is at least
  as good as `pairLottery a b α` for a utility function with best candidate `a` equals it.
* `nearPair a b ε`: best candidate `a` with value `1 + ε`, then `b` with value `1`, all other
  candidates below `0`.
* `nearWorst t x ε`: best candidate `t`, worst candidate `x`, and all values except the one at
  `x` within `ε` of each other.
-/

namespace Borgers.RobertsHylland

variable {C : Type*}

/-- Candidate `a` with probability `α`, candidate `b` with probability `1 - α`. -/
def pairLottery [DecidableEq C] (a b : C) (α : ℝ) (x : C) : ℝ :=
  α * (if x = a then 1 else 0) + (1 - α) * (if x = b then 1 else 0)

theorem pairLottery_left [DecidableEq C] {a b : C} (h : a ≠ b) (α : ℝ) :
    pairLottery a b α a = α := by simp [pairLottery, h]

theorem pairLottery_right [DecidableEq C] {a b : C} (h : a ≠ b) (α : ℝ) :
    pairLottery a b α b = 1 - α := by simp [pairLottery, h.symm]

theorem pairLottery_other [DecidableEq C] {a b x : C} (ha : x ≠ a) (hb : x ≠ b) (α : ℝ) :
    pairLottery a b α x = 0 := by simp [pairLottery, ha, hb]

theorem pairLottery_utility [Fintype C] [DecidableEq C] (u : C → ℝ) (a b : C) (α : ℝ) :
    lotteryUtility u (pairLottery a b α) = α * u a + (1 - α) * u b := by
  simp only [lotteryUtility, pairLottery, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem lotteryUtility_sub [Fintype C] (u : C → ℝ) (p : CandidateLottery C) (M : ℝ) :
    M - lotteryUtility u p.1 = ∑ x, (M - u x) * p.1 x := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, lottery_sum, mul_one,
    lotteryUtility]

/-- If all candidates other than `b` have value at most `M`, expected utility is at most the one
of the lottery that replaces them by the value `M`. -/
theorem lotteryUtility_le [Fintype C] {u : C → ℝ} (p : CandidateLottery C) {b : C} {M : ℝ}
    (h : ∀ x, x ≠ b → u x ≤ M) :
    lotteryUtility u p.1 ≤ M * (1 - p.1 b) + u b * p.1 b := by
  classical
  have h1 := lotteryUtility_sub u p M
  have h2 : (M - u b) * p.1 b ≤ ∑ x, (M - u x) * p.1 x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => ?_)
    exact mul_nonneg (sub_nonneg.2 (h x (Finset.ne_of_mem_erase hx))) (lottery_nonneg p x)
  nlinarith

/-- If all candidates other than `b` have value at least `m`, expected utility is at least that
of the lottery that replaces them by the value `m`. -/
theorem lotteryUtility_ge [Fintype C] {u : C → ℝ} (p : CandidateLottery C) {b : C} {m : ℝ}
    (h : ∀ x, x ≠ b → m ≤ u x) :
    m * (1 - p.1 b) + u b * p.1 b ≤ lotteryUtility u p.1 := by
  have h1 := lotteryUtility_le (u := fun x => - u x) p (b := b) (M := -m)
    fun x hx => neg_le_neg (h x hx)
  have h2 : lotteryUtility (fun x => - u x) p.1 = - lotteryUtility u p.1 := by
    simp only [lotteryUtility, neg_mul, Finset.sum_neg_distrib]
  rw [h2] at h1
  linarith

theorem lotteryUtility_mono [Fintype C] {u v : C → ℝ} (p : CandidateLottery C)
    (h : ∀ x, u x ≤ v x) :
    lotteryUtility u p.1 ≤ lotteryUtility v p.1 :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (lottery_nonneg p x)

theorem lotteryUtility_of_eq_one [Fintype C] {p : CandidateLottery C} {a : C} (h : p.1 a = 1)
    (u : C → ℝ) : lotteryUtility u p.1 = u a := by
  unfold lotteryUtility
  rw [Finset.sum_eq_single a, h, mul_one]
  · exact fun x _ hx => by rw [lottery_eq_zero_of_eq_one h hx, mul_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- If `a` is best, `b` has at least the probability `1 - α` and the lottery is at least as good
as `pairLottery a b α`, then it is this lottery. -/
theorem pairLottery_unique [Fintype C] [DecidableEq C] {u : C → ℝ} (hu : Function.Injective u)
    {p : CandidateLottery C} {a b : C} (hab : a ≠ b) (ha : IsBestCandidate u a) {α : ℝ}
    (hb : 1 - α ≤ p.1 b) (h : α * u a + (1 - α) * u b ≤ lotteryUtility u p.1) :
    p.1 = pairLottery a b α := by
  have hlt : ∀ x, x ≠ a → 0 < u a - u x := fun x hx =>
    sub_pos.2 (lt_of_le_of_ne (ha x) fun e => hx (hu e))
  have h1 := lotteryUtility_sub u p (u a)
  have hnn : ∀ x, 0 ≤ (u a - u x) * p.1 x := fun x =>
    mul_nonneg (sub_nonneg.2 (ha x)) (lottery_nonneg p x)
  have hab' := hlt b hab.symm
  have hbb : (u a - u b) * p.1 b ≤ ∑ x, (u a - u x) * p.1 x :=
    Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ b)
  have hb' : p.1 b = 1 - α := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hab') hb
    linarith
  have hx0 : ∀ x, x ≠ a → x ≠ b → p.1 x = 0 := by
    intro x hxa hxb
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := {b, x}) hnn
    rw [Finset.sum_pair hxb.symm, ← h1, hb'] at h2
    refine le_antisymm (le_of_mul_le_mul_left ?_ (hlt x hxa)) (lottery_nonneg p x)
    linarith
  have ha' : p.1 a = α := by
    have h2 := lottery_sum p
    rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab, hb'] at h2
    · linarith
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hx0 x hx.1 hx.2
  funext x
  rcases eq_or_ne x a with rfl | hxa
  · rw [ha', pairLottery_left hab]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [hb', pairLottery_right hab]
    · rw [hx0 x hxa hxb, pairLottery_other hxa hxb]

theorem update_injective_of_ne [DecidableEq C] {u : C → ℝ} (hu : Function.Injective u) {c : C}
    {t : ℝ} (h : ∀ y, y ≠ c → u y ≠ t) : Function.Injective (Function.update u c t) := by
  intro x y hxy
  rcases eq_or_ne x c with rfl | hx <;> rcases eq_or_ne y x with rfl | hy
  · rfl
  · rw [Function.update_self, Function.update_of_ne hy] at hxy
    exact absurd hxy.symm (h y hy)
  · rfl
  · rcases eq_or_ne y c with rfl | hy'
    · rw [Function.update_self, Function.update_of_ne hx] at hxy
      exact absurd hxy (h x hx)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy'] at hxy
      exact hu hxy

/-- A fixed utility function without ties and with values in `[-1, 0)`. -/
noncomputable def baseUtility [Fintype C] (x : C) : ℝ :=
  -((((Fintype.equivFin C x : ℕ) : ℝ) + 1) / (Fintype.card C : ℝ))

theorem baseUtility_neg [Fintype C] (x : C) : baseUtility x < 0 := by
  have : Nonempty C := ⟨x⟩
  have : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  unfold baseUtility
  rw [neg_lt_zero]
  positivity

theorem neg_one_le_baseUtility [Fintype C] (x : C) : -1 ≤ baseUtility x := by
  have : Nonempty C := ⟨x⟩
  have h : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  unfold baseUtility
  rw [neg_le_neg_iff, div_le_one h]
  exact_mod_cast (Fintype.equivFin C x).2

theorem baseUtility_injective [Fintype C] : Function.Injective (baseUtility (C := C)) := by
  intro x y h
  have : Nonempty C := ⟨x⟩
  have h0 : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold baseUtility at h
  rw [neg_inj, div_left_inj' h0, add_left_inj, Nat.cast_inj] at h
  exact (Fintype.equivFin C).injective (Fin.ext h)

/-- The values of `nearPair`. -/
noncomputable def nearPairFun [Fintype C] [DecidableEq C] (a b : C) (ε : ℝ) : C → ℝ :=
  Function.update (Function.update baseUtility b 1) a (1 + ε)

theorem nearPairFun_injective [Fintype C] [DecidableEq C] (a b : C) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (nearPairFun a b ε) := by
  have h1 : ∀ y, Function.update (baseUtility (C := C)) b 1 y ≤ 1 := by
    intro y
    rcases eq_or_ne y b with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      linarith [baseUtility_neg y]
  refine update_injective_of_ne (update_injective_of_ne baseUtility_injective fun y _ => ?_)
    fun y _ => ?_
  · have h : baseUtility y < 1 := by linarith [baseUtility_neg y]
    exact h.ne
  · exact ((h1 y).trans_lt (by linarith)).ne

/-- Best candidate `a` with value `1 + ε`, second `b` with value `1`, the others negative. For
`ε ≤ 0`, where this has a tie or the wrong order, the value is that for `ε = 1`. -/
noncomputable def nearPair [Fintype C] [DecidableEq C] (a b : C) (ε : ℝ) : StrictUtility C :=
  if h : 0 < ε then ⟨nearPairFun a b ε, nearPairFun_injective a b h⟩
  else ⟨nearPairFun a b 1, nearPairFun_injective a b one_pos⟩

theorem nearPair_val [Fintype C] [DecidableEq C] (a b : C) {ε : ℝ} (hε : 0 < ε) :
    (nearPair a b ε).1 = nearPairFun a b ε := by
  unfold nearPair
  split_ifs
  rfl

theorem nearPairFun_left [Fintype C] [DecidableEq C] (a b : C) (ε : ℝ) :
    nearPairFun a b ε a = 1 + ε := Function.update_self ..

theorem nearPairFun_right [Fintype C] [DecidableEq C] {a b : C} (h : a ≠ b) (ε : ℝ) :
    nearPairFun a b ε b = 1 := by
  rw [nearPairFun, Function.update_of_ne h.symm, Function.update_self]

theorem nearPairFun_other [Fintype C] [DecidableEq C] {a b x : C} (ha : x ≠ a) (hb : x ≠ b)
    (ε : ℝ) : nearPairFun a b ε x = baseUtility x := by
  rw [nearPairFun, Function.update_of_ne ha, Function.update_of_ne hb]

theorem nearPairFun_le [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b) {ε : ℝ} (hε : 0 < ε)
    (x : C) : nearPairFun a b ε x ≤ 1 + ε := by
  rcases eq_or_ne x a with rfl | hxa
  · rw [nearPairFun_left]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [nearPairFun_right hab]
      linarith
    · rw [nearPairFun_other hxa hxb]
      linarith [baseUtility_neg x]

theorem nearPair_best [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b) (ε : ℝ) :
    IsBestCandidate (nearPair a b ε).1 a := by
  intro x
  by_cases hε : 0 < ε
  · rw [nearPair_val a b hε, nearPairFun_left]
    exact nearPairFun_le hab hε x
  · unfold nearPair
    simp only [hε, ↓reduceDIte]
    rw [nearPairFun_left]
    exact nearPairFun_le hab one_pos x

/-- The loss of `nearPair a b ε` at candidates other than `a` and `b`, relative to the value 1. -/
noncomputable def pairLoss [Fintype C] [DecidableEq C] (a b : C) (p : C → ℝ) : ℝ :=
  ∑ x, (if x = a ∨ x = b then 0 else 1 - baseUtility x) * p x

theorem pairLoss_comm [Fintype C] [DecidableEq C] (a b : C) (p : C → ℝ) :
    pairLoss a b p = pairLoss b a p := by
  unfold pairLoss
  simp only [or_comm]

theorem nearPair_utility [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b) (ε : ℝ)
    (p : CandidateLottery C) :
    lotteryUtility (nearPairFun a b ε) p.1 = 1 + ε * p.1 a - pairLoss a b p.1 := by
  have h1 : ∀ x, nearPairFun a b ε x = 1 + ε * (if x = a then 1 else 0) -
      (if x = a ∨ x = b then 0 else 1 - baseUtility x) := by
    intro x
    rcases eq_or_ne x a with rfl | hxa
    · simp [nearPairFun_left]
    · rcases eq_or_ne x b with rfl | hxb
      · simp [nearPairFun_right hab, hxa]
      · simp [nearPairFun_other hxa hxb, hxa, hxb]
  unfold lotteryUtility pairLoss
  simp only [h1, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, one_mul,
    lottery_sum, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The loss is at least the probability of the candidates other than `a`, `b`, and counts one
of them, `y`, with its own weight. -/
theorem pairLoss_ge [Fintype C] [DecidableEq C] {a b y : C} (hab : a ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (p : CandidateLottery C) :
    (1 - baseUtility y) * p.1 y + (1 - p.1 a - p.1 b - p.1 y) ≤ pairLoss a b p.1 := by
  have h1 : (1 - baseUtility y) * p.1 y + (1 - p.1 a - p.1 b - p.1 y) =
      ∑ x, ((1 - (if x = a then 1 else 0) - (if x = b then 1 else 0) -
        baseUtility y * (if x = y then 1 else 0)) * p.1 x) := by
    simp only [sub_mul, Finset.sum_sub_distrib, one_mul, mul_assoc, ← Finset.mul_sum, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, lottery_sum]
    ring
  rw [h1]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (lottery_nonneg p x)
  rcases eq_or_ne x a with rfl | hxa
  · simp [hab, hya.symm]
  · rcases eq_or_ne x b with rfl | hxb
    · simp [hxa, hyb.symm]
    · rcases eq_or_ne x y with rfl | hxy
      · simp [hxa, hxb]
      · simp only [hxa, hxb, hxy, ↓reduceIte, or_self]
        linarith [baseUtility_neg x]

theorem le_pairLoss [Fintype C] [DecidableEq C] {a b x : C} (hxa : x ≠ a)
    (hxb : x ≠ b) (p : CandidateLottery C) : p.1 x ≤ pairLoss a b p.1 := by
  have h1 : (if x = a ∨ x = b then 0 else 1 - baseUtility x) * p.1 x ≤ pairLoss a b p.1 := by
    refine Finset.single_le_sum (f := fun x => (if x = a ∨ x = b then 0 else
      1 - baseUtility x) * p.1 x) (fun y _ => mul_nonneg ?_ (lottery_nonneg p y))
      (Finset.mem_univ x)
    split_ifs
    · exact le_rfl
    · linarith [baseUtility_neg y]
  simp only [hxa, hxb, or_self, ↓reduceIte] at h1
  nlinarith [baseUtility_neg x, lottery_nonneg p x]

/-- A net of lotteries whose probability of `b` tends to `β` and whose loss outside `{a, b}` tends
to zero converges to the lottery on `a` and `b`. -/
theorem tendsto_pairLottery [Fintype C] [DecidableEq C] {J : Type*} {l : Filter J}
    {P : J → CandidateLottery C} {a b : C} (hab : a ≠ b) {β : ℝ}
    (hB : Filter.Tendsto (fun j => (P j).1 b) l (nhds β))
    (hD : Filter.Tendsto (fun j => pairLoss a b (P j).1) l (nhds 0)) :
    Filter.Tendsto (fun j => (P j).1) l (nhds (pairLottery a b (1 - β))) := by
  have hx : ∀ x, x ≠ a → x ≠ b → Filter.Tendsto (fun j => (P j).1 x) l (nhds 0) :=
    fun x hxa hxb => squeeze_zero (fun j => lottery_nonneg _ x)
      (fun j => le_pairLoss hxa hxb (P j)) hD
  have hne : ∀ x, x ≠ a → Filter.Tendsto (fun j => (P j).1 x) l
      (nhds (pairLottery a b (1 - β) x)) := by
    intro x hxa
    rcases eq_or_ne x b with rfl | hxb
    · rw [pairLottery_right hab, sub_sub_cancel]
      exact hB
    · rw [pairLottery_other hxa hxb]
      exact hx x hxa hxb
  rw [tendsto_pi_nhds]
  intro x
  rcases eq_or_ne x a with rfl | hxa
  · have h1 : (fun j => (P j).1 x) =
        fun j => 1 - ∑ y ∈ Finset.univ.erase x, (P j).1 y := by
      funext j
      have := Finset.add_sum_erase Finset.univ (P j).1 (Finset.mem_univ x)
      rw [lottery_sum] at this
      linarith
    have h2 : pairLottery x b (1 - β) x =
        1 - ∑ y ∈ Finset.univ.erase x, pairLottery x b (1 - β) y := by
      have h3 := pairLottery_utility (fun _ => 1) x b (1 - β)
      simp only [lotteryUtility, one_mul] at h3
      have := Finset.add_sum_erase Finset.univ (pairLottery x b (1 - β)) (Finset.mem_univ x)
      linarith
    rw [h1, h2]
    exact tendsto_const_nhds.sub
      (tendsto_finsetSum _ fun y hy => hne y (Finset.ne_of_mem_erase hy))
  · exact hne x hxa

theorem tendsto_lotteryUtility [Fintype C] {J : Type*} {l : Filter J} {P : J → C → ℝ} {q : C → ℝ}
    (h : Filter.Tendsto P l (nhds q)) (u : C → ℝ) :
    Filter.Tendsto (fun j => lotteryUtility u (P j)) l (nhds (lotteryUtility u q)) :=
  tendsto_finsetSum _ fun x _ => ((tendsto_pi_nhds.1 h) x).const_mul (u x)

/-- Best candidate `t`, worst candidate `x`; all other values within `ε` of zero. -/
theorem exists_nearWorst [Fintype C] {t x : C} (htx : t ≠ x) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ v : StrictUtility C, IsBestCandidate v.1 t ∧
      ∀ p q : CandidateLottery C, lotteryUtility v.1 p.1 ≤ lotteryUtility v.1 q.1 →
        q.1 x ≤ p.1 x + 2 * ε := by
  classical
  have hbase : Function.Injective fun y : C => ε * baseUtility y := fun y z h =>
    baseUtility_injective (mul_left_cancel₀ hε.ne' h)
  have hlo : ∀ y : C, -ε ≤ ε * baseUtility y := fun y => by
    nlinarith [neg_one_le_baseUtility y]
  have hhi : ∀ y : C, ε * baseUtility y < 0 := fun y =>
    mul_neg_of_pos_of_neg hε (baseUtility_neg y)
  have h1 : Function.Injective (Function.update (fun y : C => ε * baseUtility y) x (-1)) :=
    update_injective_of_ne hbase fun y _ => by
      have h : -1 < ε * baseUtility y := by linarith [hlo y]
      exact h.ne'
  have h1le : ∀ y, Function.update (fun y : C => ε * baseUtility y) x (-1) y < 0 := by
    intro y
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self]
      norm_num
    · rw [Function.update_of_ne hy]
      exact hhi y
  refine ⟨⟨Function.update (Function.update (fun y : C => ε * baseUtility y) x (-1)) t ε,
    update_injective_of_ne h1 fun y _ => ((h1le y).trans hε).ne⟩, ?_, ?_⟩
  · intro y
    dsimp only
    rw [Function.update_self]
    rcases eq_or_ne y t with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      exact ((h1le y).trans hε).le
  · intro p q hpq
    have hx : Function.update (Function.update (fun y : C => ε * baseUtility y) x (-1)) t ε x
        = -1 := by rw [Function.update_of_ne htx.symm, Function.update_self]
    have hbd : ∀ y, y ≠ x → -ε ≤ Function.update (Function.update
        (fun y : C => ε * baseUtility y) x (-1)) t ε y ∧ Function.update (Function.update
        (fun y : C => ε * baseUtility y) x (-1)) t ε y ≤ ε := by
      intro y hy
      rcases eq_or_ne y t with rfl | hyt
      · rw [Function.update_self]
        exact ⟨by linarith, le_rfl⟩
      · rw [Function.update_of_ne hyt, Function.update_of_ne hy]
        exact ⟨hlo y, (hhi y).le.trans hε.le⟩
    have h2 := lotteryUtility_ge p fun y hy => (hbd y hy).1
    have h3 := lotteryUtility_le q fun y hy => (hbd y hy).2
    dsimp only at hpq
    rw [hx] at h2 h3
    nlinarith [lottery_nonneg p x, lottery_nonneg q x, lottery_le_one p x, lottery_le_one q x]

end Borgers.RobertsHylland
