/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Expected discounted sums over histories of outputs

The probability tools of Section 8.4.6. A history is the list of past outputs, the oldest first
(`true` for the high output). `p h` is the probability of a high output after the history `h`; it
may depend on `h`, because the agent's effort does.

* `expect p n f`: the expectation of `f` over the histories of length `n`.
* `disc δ p f`: the expected discounted sum `E ∑ δⁿ f(hₙ)`; `Abs δ p f`: it converges absolutely.
* `disc_succ`: the recursion that separates the first period.
* `discN_add_le`: the iteration of a Bellman inequality; `disc_tail`: the tail of the sum.
* `disc_sq_le`: Jensen's inequality for discounted sums.
-/

namespace Incentives.FullCommitment

/-- The part of a function of histories that follows the first output `b`. -/
def after {α : Type} (b : Bool) (f : List Bool → α) : List Bool → α := fun h => f (b :: h)

/-- The part of a function of histories that follows the history `h`. -/
def from' {α : Type} (h : List Bool) (f : List Bool → α) : List Bool → α := fun k => f (h ++ k)

/-- Join a first value and two functions of the later history. -/
def glue {α : Type} (a : α) (f g : List Bool → α) : List Bool → α
  | [] => a
  | true :: h => f h
  | false :: h => g h

/-- The expectation of `f` over the outputs of the first `n` periods. -/
def expect : ℕ → (List Bool → ℝ) → (List Bool → ℝ) → ℝ
  | 0, _, f => f []
  | n + 1, p, f => p [] * expect n (after true p) (after true f) +
      (1 - p []) * expect n (after false p) (after false f)

/-- All values of `p` are probabilities. -/
def IsProb (p : List Bool → ℝ) : Prop := ∀ h, 0 ≤ p h ∧ p h ≤ 1

/-- The expected discounted sum over all periods. -/
noncomputable def disc (δ : ℝ) (p f : List Bool → ℝ) : ℝ := ∑' n, δ ^ n * expect n p f

/-- The expected discounted sum converges absolutely. -/
def Abs (δ : ℝ) (p f : List Bool → ℝ) : Prop :=
  Summable fun n => δ ^ n * expect n p fun h => |f h|

/-- The expected discounted sum over the first `N` periods. -/
def discN (δ : ℝ) (N : ℕ) (p f : List Bool → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * expect n p f

variable {δ : ℝ} {p f g : List Bool → ℝ}

theorem IsProb.after (hp : IsProb p) (b : Bool) : IsProb (after b p) := fun h => hp (b :: h)

theorem IsProb.from' (hp : IsProb p) (h : List Bool) : IsProb (from' h p) := fun k => hp (h ++ k)

theorem expect_add (n : ℕ) (p f g : List Bool → ℝ) :
    expect n p (fun h => f h + g h) = expect n p f + expect n p g := by
  induction n generalizing p f g with
  | zero => rfl
  | succ n ih =>
    have e : ∀ b, after b (fun h => f h + g h) = fun h => after b f h + after b g h := fun _ => rfl
    simp only [expect, e, ih]; ring

theorem expect_const_mul (n : ℕ) (p f : List Bool → ℝ) (c : ℝ) :
    expect n p (fun h => c * f h) = c * expect n p f := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    have e : ∀ b, after b (fun h => c * f h) = fun h => c * after b f h := fun _ => rfl
    simp only [expect, e, ih]; ring

theorem expect_const (n : ℕ) (p : List Bool → ℝ) (c : ℝ) : expect n p (fun _ => c) = c := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have e : ∀ b, after b (fun _ : List Bool => c) = fun _ => c := fun _ => rfl
    simp only [expect, e, ih]; ring

theorem expect_sub (n : ℕ) (p f g : List Bool → ℝ) :
    expect n p (fun h => f h - g h) = expect n p f - expect n p g := by
  have h1 := expect_add n p f fun h => -1 * g h
  rw [expect_const_mul] at h1
  have e : (fun h => f h - g h) = fun h => f h + -1 * g h := by funext h; ring
  rw [e, h1]; ring

/-- Expectations depend only on the values at histories of the given length. -/
theorem expect_mono_length (hp : IsProb p) {n : ℕ} (h : ∀ k, k.length = n → f k ≤ g k) :
    expect n p f ≤ expect n p g := by
  induction n generalizing p f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have h1 := ih (hp.after true) (f := after true f) (g := after true g) fun k hk =>
      h _ (by simp [hk])
    have h2 := ih (hp.after false) (f := after false f) (g := after false g) fun k hk =>
      h _ (by simp [hk])
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (hp []).1)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hp []).2))

theorem expect_mono (hp : IsProb p) (n : ℕ) (h : ∀ k, f k ≤ g k) : expect n p f ≤ expect n p g :=
  expect_mono_length hp fun k _ => h k

theorem expect_congr_length {q : List Bool → ℝ} {n : ℕ} (h : ∀ k, k.length = n → f k = g k)
    (hq : ∀ k, k.length < n → p k = q k) : expect n p f = expect n q g := by
  induction n generalizing p q f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have h1 := ih (p := after true p) (q := after true q) (f := after true f) (g := after true g)
      (fun k hk => h _ (by simp [hk])) fun k hk => hq _ (by simpa using hk)
    have h2 := ih (p := after false p) (q := after false q) (f := after false f)
      (g := after false g) (fun k hk => h _ (by simp [hk])) fun k hk => hq _ (by simpa using hk)
    simp only [expect, hq [] (by simp), h1, h2]

theorem expect_nonneg (hp : IsProb p) (n : ℕ) (h : ∀ k, 0 ≤ f k) : 0 ≤ expect n p f := by
  have := expect_mono hp n h
  rwa [expect_const] at this

theorem abs_expect_le (hp : IsProb p) (n : ℕ) (f : List Bool → ℝ) :
    |expect n p f| ≤ expect n p fun h => |f h| := by
  rw [abs_le]
  constructor
  · have := expect_mono hp n (f := fun h => -1 * |f h|) (g := f) fun h => by
      linarith [neg_abs_le (f h)]
    rw [expect_const_mul] at this; linarith
  · exact expect_mono hp n fun h => le_abs_self _

/-- The last output separated: the tower property. -/
theorem expect_succ_last (n : ℕ) (p f : List Bool → ℝ) : expect (n + 1) p f =
    expect n p fun h => p h * f (h ++ [true]) + (1 - p h) * f (h ++ [false]) := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    rw [expect, ih, ih]; rfl

theorem abs_term_le (h0 : 0 ≤ δ) (hp : IsProb p) (n : ℕ) (f : List Bool → ℝ) :
    ‖δ ^ n * expect n p f‖ ≤ δ ^ n * expect n p fun h => |f h| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
  exact mul_le_mul_of_nonneg_left (abs_expect_le hp n f) (pow_nonneg h0 n)

theorem Abs.summable (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) :
    Summable fun n => δ ^ n * expect n p f :=
  Summable.of_norm_bounded hf fun n => abs_term_le h0 hp n f

theorem Abs.mono (h0 : 0 ≤ δ) (hp : IsProb p) (hg : Abs δ p g) (h : ∀ k, |f k| ≤ |g k|) :
    Abs δ p f :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => mul_le_mul_of_nonneg_left (expect_mono hp n h) (pow_nonneg h0 n)) hg

theorem Abs.add (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    Abs δ p fun h => f h + g h := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => ?_) (Summable.add hf hg)
  rw [← mul_add, ← expect_add]
  exact mul_le_mul_of_nonneg_left (expect_mono hp n fun h => abs_add_le _ _) (pow_nonneg h0 n)

theorem Abs.const_mul (hf : Abs δ p f) (c : ℝ) : Abs δ p fun h => c * f h := by
  have : (fun n => δ ^ n * expect n p fun h => |c * f h|) =
      fun n => |c| * (δ ^ n * expect n p fun h => |f h|) := by
    funext n; simp only [abs_mul, expect_const_mul]; ring
  unfold Abs; rw [this]; exact Summable.mul_left _ hf

theorem Abs.sub (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    Abs δ p fun h => f h - g h := by
  have := hf.add h0 hp (hg.const_mul (-1))
  have e : (fun h => f h - g h) = fun h => f h + -1 * g h := by funext h; ring
  rwa [e]

theorem abs_const (h0 : 0 ≤ δ) (h1 : δ < 1) (p : List Bool → ℝ) (c : ℝ) :
    Abs δ p fun _ => c := by
  unfold Abs
  simp only [expect_const]
  exact (summable_geometric_of_lt_one h0 h1).mul_right _

/-- A function that grows at most linearly in the number of periods is absolutely summable, whatever
the probabilities. -/
theorem abs_of_linear (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p) {a b : ℝ}
    (hf : ∀ h, |f h| ≤ a + b * h.length) : Abs δ p f := by
  have s1 := (summable_geometric_of_lt_one h0 h1).mul_right a
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (by
    rwa [Real.norm_eq_abs, abs_of_nonneg h0] : ‖δ‖ < 1)).mul_right b
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => ?_) (s1.add s2)
  have := expect_mono_length hp (n := n) (f := fun h => |f h|) (g := fun _ => a + b * n)
    fun k hk => by rw [← hk]; exact hf k
  rw [expect_const] at this
  refine (mul_le_mul_of_nonneg_left this (pow_nonneg h0 n)).trans_eq ?_
  ring

/-- The same for quadratic growth. -/
theorem abs_of_quadratic (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p) {a b : ℝ}
    (hf : ∀ h, |f h| ≤ a + b * (h.length : ℝ) ^ 2) : Abs δ p f := by
  have s1 := (summable_geometric_of_lt_one h0 h1).mul_right a
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 2 (by
    rwa [Real.norm_eq_abs, abs_of_nonneg h0] : ‖δ‖ < 1)).mul_right b
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => ?_) (s1.add s2)
  have := expect_mono_length hp (n := n) (f := fun h => |f h|) (g := fun _ => a + b * (n : ℝ) ^ 2)
    fun k hk => by rw [← hk]; exact hf k
  rw [expect_const] at this
  refine (mul_le_mul_of_nonneg_left this (pow_nonneg h0 n)).trans_eq ?_
  ring

theorem disc_add (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    disc δ p (fun h => f h + g h) = disc δ p f + disc δ p g := by
  unfold disc
  rw [← (hf.summable h0 hp).tsum_add (hg.summable h0 hp)]
  exact tsum_congr fun n => by rw [expect_add]; ring

theorem disc_const_mul (p f : List Bool → ℝ) (c : ℝ) :
    disc δ p (fun h => c * f h) = c * disc δ p f := by
  unfold disc
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [expect_const_mul]; ring

theorem disc_sub (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    disc δ p (fun h => f h - g h) = disc δ p f - disc δ p g := by
  have h1 := disc_add h0 hp hf (hg.const_mul (-1))
  rw [disc_const_mul] at h1
  have e : (fun h => f h - g h) = fun h => f h + -1 * g h := by funext h; ring
  rw [e, h1]; ring

theorem disc_const (h0 : 0 ≤ δ) (h1 : δ < 1) (p : List Bool → ℝ) (c : ℝ) :
    disc δ p (fun _ => c) = c / (1 - δ) := by
  unfold disc
  simp only [expect_const]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]; ring

theorem disc_mono (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g)
    (h : ∀ k, f k ≤ g k) : disc δ p f ≤ disc δ p g :=
  (hf.summable h0 hp).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (expect_mono hp n h) (pow_nonneg h0 n))
    (hg.summable h0 hp)

theorem disc_nonneg (h0 : 0 ≤ δ) (hp : IsProb p) (h : ∀ k, 0 ≤ f k) : 0 ≤ disc δ p f :=
  tsum_nonneg fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n h)

/-- Absolute convergence passes to the continuations that have positive probability. -/
theorem Abs.after_true (h0 : 0 < δ) (hp : IsProb p) (hf : Abs δ p f) (h : 0 < p []) :
    Abs δ (after true p) (after true f) := by
  have h1 := (summable_nat_add_iff 1).2 hf
  have h2 : Summable fun n => (δ * p []) * (δ ^ n * expect n (after true p) fun h =>
      |after true f h|) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_pos h0 h).le (mul_nonneg
      (pow_nonneg h0.le n) (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))) (fun n => ?_) h1
    have k : 0 ≤ δ ^ (n + 1) * ((1 - p []) * expect n (after false p)
        (after false fun h => |f h|)) :=
      mul_nonneg (pow_nonneg h0.le _) (mul_nonneg (sub_nonneg.2 (hp []).2)
        (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))
    change _ ≤ δ ^ (n + 1) * (p [] * expect n (after true p) (fun h => |after true f h|) +
      (1 - p []) * expect n (after false p) (after false fun h => |f h|))
    rw [pow_succ] at k ⊢
    linarith
  exact (summable_mul_left_iff (mul_pos h0 h).ne').1 h2

theorem Abs.after_false (h0 : 0 < δ) (hp : IsProb p) (hf : Abs δ p f) (h : p [] < 1) :
    Abs δ (after false p) (after false f) := by
  have h' := sub_pos.2 h
  have h1 := (summable_nat_add_iff 1).2 hf
  have h2 : Summable fun n => (δ * (1 - p [])) * (δ ^ n * expect n (after false p) fun h =>
      |after false f h|) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_pos h0 h').le (mul_nonneg
      (pow_nonneg h0.le n) (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))) (fun n => ?_) h1
    have k : 0 ≤ δ ^ (n + 1) * (p [] * expect n (after true p) (after true fun h => |f h|)) :=
      mul_nonneg (pow_nonneg h0.le _) (mul_nonneg (hp []).1
        (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))
    change _ ≤ δ ^ (n + 1) * (p [] * expect n (after true p) (after true fun h => |f h|) +
      (1 - p []) * expect n (after false p) fun h => |after false f h|)
    rw [pow_succ] at k ⊢
    linarith
  exact (summable_mul_left_iff (mul_pos h0 h').ne').1 h2

/-- Absolute convergence of both continuations gives that of the whole sum. -/
theorem Abs.of_after (ht : Abs δ (after true p) (after true f))
    (hf : Abs δ (after false p) (after false f)) : Abs δ p f := by
  refine (summable_nat_add_iff 1).1 ?_
  refine ((Summable.mul_left (δ * p []) ht).add
    (Summable.mul_left (δ * (1 - p [])) hf)).congr fun n => ?_
  simp only [expect]
  have e : ∀ b, after b (fun h => |f h|) = fun h => |after b f h| := fun _ => rfl
  rw [e, e, pow_succ]; ring

/-- **The first period separated.** -/
theorem disc_succ (h0 : 0 < δ) (hp : IsProb p) (hf : Abs δ p f) :
    disc δ p f = f [] + δ * (p [] * disc δ (after true p) (after true f) +
      (1 - p []) * disc δ (after false p) (after false f)) := by
  have hs := hf.summable h0.le hp
  unfold disc
  rw [hs.tsum_eq_zero_add]
  have e0 : δ ^ 0 * expect 0 p f = f [] := by simp [expect]
  rw [e0]
  congr 1
  -- each branch is summable once weighted with its probability
  have key : ∀ (w : ℝ) (b : Bool), 0 ≤ w → (0 < w → Abs δ (after b p) (after b f)) →
      Summable fun n => w * (δ ^ n * expect n (after b p) (after b f)) := by
    intro w b hw h
    rcases hw.eq_or_lt with h' | h'
    · rw [← h']; simp only [zero_mul]; exact summable_zero
    · exact ((h h').summable h0.le (hp.after b)).mul_left w
  have k1 := key (p []) true (hp []).1 fun h => hf.after_true h0 hp h
  have k2 := key (1 - p []) false (sub_nonneg.2 (hp []).2) fun h =>
    hf.after_false h0 hp (sub_pos.1 h)
  rw [← tsum_mul_left (a := p []), ← tsum_mul_left (a := 1 - p []), ← k1.tsum_add k2,
    ← tsum_mul_left]
  exact tsum_congr fun n => by simp only [expect]; rw [pow_succ]; ring

theorem discN_succ (N : ℕ) (p f : List Bool → ℝ) : discN δ (N + 1) p f =
    f [] + δ * (p [] * discN δ N (after true p) (after true f) +
      (1 - p []) * discN δ N (after false p) (after false f)) := by
  unfold discN
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, add_comm]
  congr 1
  · simp [expect]
  · exact Finset.sum_congr rfl fun n _ => by simp only [expect]; rw [pow_succ]; ring

theorem Abs.tendsto_discN (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) :
    Filter.Tendsto (fun N => discN δ N p f) Filter.atTop (nhds (disc δ p f)) :=
  (hf.summable h0 hp).hasSum.tendsto_sum_nat

/-- **Iteration of a Bellman inequality**: if the payoff `g` of a period plus the discounted
expected value of `X` one period later is at most `X`, then the payoffs of `N` periods plus the
discounted expected value of `X` after them are at most `X` at the start. -/
theorem discN_add_le (h0 : 0 ≤ δ) {X : List Bool → ℝ} (hp : IsProb p)
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) ≤ X k) (N : ℕ) :
    discN δ N p f + δ ^ N * expect N p X ≤ X [] := by
  induction N generalizing p f X with
  | zero => simp [discN, expect]
  | succ N ih =>
    have h1 := ih (hp.after true) (f := after true f) (X := after true X) fun k => h (true :: k)
    have h2 := ih (hp.after false) (f := after false f) (X := after false X) fun k => h (false :: k)
    have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 (hp []).1)
    have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (sub_nonneg.2 (hp []).2))
    have h3 := h []
    rw [discN_succ, expect, pow_succ]
    simp only [after, List.nil_append] at *
    linarith

/-- The same with equality. -/
theorem discN_add_eq {X : List Bool → ℝ}
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) = X k) (N : ℕ) :
    discN δ N p f + δ ^ N * expect N p X = X [] := by
  induction N generalizing p f X with
  | zero => simp [discN, expect]
  | succ N ih =>
    have h1 := ih (p := after true p) (f := after true f) (X := after true X) fun k => h (true :: k)
    have h2 := ih (p := after false p) (f := after false f) (X := after false X) fun k =>
      h (false :: k)
    have h3 := h []
    rw [discN_succ, expect, pow_succ]
    simp only [after, List.nil_append] at *
    linear_combination h3 + δ * p [] * h1 + δ * (1 - p []) * h2

/-- A Bellman inequality with vanishing discounted expected values bounds the infinite sum. -/
theorem disc_le_of_bellman (h0 : 0 ≤ δ) {X : List Bool → ℝ} (hp : IsProb p) (hf : Abs δ p f)
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) ≤ X k)
    (hX : Filter.Tendsto (fun N => δ ^ N * expect N p X) Filter.atTop (nhds 0)) :
    disc δ p f ≤ X [] := by
  have := (hf.tendsto_discN h0 hp).add hX
  rw [add_zero] at this
  exact le_of_tendsto' this fun N => discN_add_le h0 hp h N

theorem disc_eq_of_bellman (h0 : 0 ≤ δ) {X : List Bool → ℝ} (hp : IsProb p) (hf : Abs δ p f)
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) = X k)
    (hX : Filter.Tendsto (fun N => δ ^ N * expect N p X) Filter.atTop (nhds 0)) :
    disc δ p f = X [] := by
  have := (hf.tendsto_discN h0 hp).add hX
  rw [add_zero] at this
  refine tendsto_nhds_unique this ?_
  simp only [discN_add_eq h]
  exact tendsto_const_nhds

theorem Abs.tendsto_zero (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) :
    Filter.Tendsto (fun N => δ ^ N * expect N p f) Filter.atTop (nhds 0) :=
  (hf.summable h0 hp).tendsto_atTop_zero

/-- Absolute convergence passes to every later history when all outputs have positive probability.
-/
theorem Abs.from' (h0 : 0 < δ) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f) (k : List Bool) :
    Abs δ (from' k p) (from' k f) := by
  induction k generalizing p f with
  | nil => exact hf
  | cons b k ih =>
    have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
    cases b
    · exact ih (p := after false p) (f := after false f) (fun h => hp _)
        (hf.after_false h0 hq (hp []).2)
    · exact ih (p := after true p) (f := after true f) (fun h => hp _)
        (hf.after_true h0 hq (hp []).1)

/-- The value from the history `k` on satisfies the one-period recursion. -/
theorem disc_from' (h0 : 0 < δ) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f) (k : List Bool) :
    disc δ (from' k p) (from' k f) = f k +
      δ * (p k * disc δ (from' (k ++ [true]) p) (from' (k ++ [true]) f) +
        (1 - p k) * disc δ (from' (k ++ [false]) p) (from' (k ++ [false]) f)) := by
  have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
  have e : ∀ (b : Bool) (x : List Bool → ℝ), after b (from' k x) = from' (k ++ [b]) x :=
    fun b x => by funext j; simp [after, Incentives.FullCommitment.from']
  rw [disc_succ h0 (hq.from' k) (hf.from' h0 hp k), e, e, e, e]
  simp [Incentives.FullCommitment.from']

/-- **The tail**: the discounted expected value from period `N` on vanishes as `N` grows. -/
theorem disc_tail (h0 : 0 < δ) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f) :
    Filter.Tendsto (fun N => δ ^ N * expect N p fun k => disc δ (from' k p) (from' k f))
      Filter.atTop (nhds 0) := by
  have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
  have e := fun N => discN_add_eq (δ := δ) (p := p) (f := f)
    (X := fun k => disc δ (from' k p) (from' k f)) (fun k => (disc_from' h0 hp hf k).symm) N
  have h1 := (hf.tendsto_discN h0.le hq).const_sub (disc δ p f)
  rw [sub_self] at h1
  refine h1.congr fun N => ?_
  have := e N
  have e2 : disc δ (from' [] p) (from' [] f) = disc δ p f := rfl
  rw [e2] at this
  linarith

/-- **Jensen's inequality** for discounted sums: `(E ∑ δⁿ f)² ≤ E ∑ δⁿ f² / (1 - δ)`. -/
theorem disc_sq_le (h0 : 0 < δ) (h1 : δ < 1) (hp : IsProb p) (hf : Abs δ p f)
    (hf2 : Abs δ p fun h => f h ^ 2) :
    disc δ p f ^ 2 ≤ disc δ p (fun h => f h ^ 2) / (1 - δ) := by
  have h1' := sub_pos.2 h1
  have key : ∀ N (p f : List Bool → ℝ), IsProb p →
      discN δ N p f ^ 2 ≤ discN δ N p (fun h => f h ^ 2) / (1 - δ) := by
    intro N
    induction N with
    | zero => intro p f _; simp [discN]
    | succ N ih =>
      intro p f hp
      rw [discN_succ, discN_succ]
      set a := discN δ N (after true p) (after true f)
      set b := discN δ N (after false p) (after false f)
      have k1 := ih (after true p) (after true f) (hp.after true)
      have k2 := ih (after false p) (after false f) (hp.after false)
      have e : ∀ c, after c (fun h => f h ^ 2) = fun h => after c f h ^ 2 := fun _ => rfl
      rw [e, e]
      set A := discN δ N (after true p) fun h => after true f h ^ 2
      set C := discN δ N (after false p) fun h => after false f h ^ 2
      have hw := hp []
      set w := p []
      set x := f []
      rw [le_div_iff₀ h1'] at k1 k2 ⊢
      have m1 := mul_le_mul_of_nonneg_left k1 (mul_nonneg h0.le hw.1)
      have m2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg h0.le (sub_nonneg.2 hw.2))
      -- convexity of the square, first over the output and then over time
      have j1 : 0 ≤ δ * (1 - δ) * (w * (1 - w) * (a - b) ^ 2) :=
        mul_nonneg (mul_pos h0 h1').le
          (mul_nonneg (mul_nonneg hw.1 (sub_nonneg.2 hw.2)) (sq_nonneg _))
      have j2 : 0 ≤ δ * (x - (1 - δ) * (w * a + (1 - w) * b)) ^ 2 :=
        mul_nonneg h0.le (sq_nonneg _)
      nlinarith
  have t1 := (hf.tendsto_discN h0.le hp).pow 2
  have t2 := (hf2.tendsto_discN h0.le hp).div_const (1 - δ)
  exact le_of_tendsto_of_tendsto' t1 t2 fun N => key N p f hp

/-- The square of the value from period `N` on vanishes in discounted expected value. -/
theorem disc_tail_sq (h0 : 0 < δ) (h1 : δ < 1) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f)
    (hf2 : Abs δ p fun h => f h ^ 2) :
    Filter.Tendsto (fun N => δ ^ N * expect N p fun k => disc δ (from' k p) (from' k f) ^ 2)
      Filter.atTop (nhds 0) := by
  have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
  have t := (disc_tail h0 hp hf2).mul_const (1 / (1 - δ))
  rw [zero_mul] at t
  refine squeeze_zero (fun N => mul_nonneg (pow_nonneg h0.le N)
    (expect_nonneg hq N fun _ => sq_nonneg _)) (fun N => ?_) t
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le N)
  rw [mul_comm, ← expect_const_mul]
  refine expect_mono hq N fun k => ?_
  have := disc_sq_le h0 h1 (hq.from' k) (hf.from' h0 hp k) (hf2.from' h0 hp k)
  rw [div_eq_mul_one_div, mul_comm] at this
  exact this

/-- A quadratic function of promises vanishes in discounted expected value when the promises and
their squares do. -/
theorem quad_tendsto (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p) {W : List Bool → ℝ}
    (t1 : Filter.Tendsto (fun N => δ ^ N * expect N p W) Filter.atTop (nhds 0))
    (t2 : Filter.Tendsto (fun N => δ ^ N * expect N p fun k => W k ^ 2) Filter.atTop (nhds 0))
    (a b c : ℝ) :
    Filter.Tendsto (fun N => δ ^ N * expect N p fun k => a + b * W k + c * W k ^ 2)
      Filter.atTop (nhds 0) := by
  have t0 := (abs_const h0 h1 p a).tendsto_zero h0 hp
  have := (t0.add (t1.const_mul b)).add (t2.const_mul c)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun N => ?_
  rw [expect_add, expect_add, expect_const_mul, expect_const_mul]
  ring

end Incentives.FullCommitment
