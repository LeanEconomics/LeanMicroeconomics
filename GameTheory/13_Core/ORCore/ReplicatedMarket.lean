/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Market
import ORCore.Examples
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# A production economy with indivisible inputs (O&R, Exercise 268.1, p. 268)

A market with transferable payoff with a capitalist `c` endowed with `(1, 0)`, `k` workers `W`
endowed with `(0, 1)` each, and a common production function `f` on `ℝ²_+` (continuous,
nondecreasing, concave, `≥ 0`) with `f(0, m) = 0` for all `m`, `f(1, 0) = 0` and
`lim_{m → ∞} f(1, m) < ∞` (`Exercise268Hyp`, satisfied by `f(a, b) = min {a, b, 1}`,
`exercise268Hyp_min`). The inputs are indivisible: the worth (264.1) of a coalition is the
maximal output over INTEGER allocations (`intWorth268`), a departure from the market
definition, where inputs are in `ℝ^ℓ_+` (inventory E12).

* **Exercise 268.1**, the associated game: `v(S) = f(1, |S ∩ W|)` if `c ∈ S` and `0`
  otherwise (`intWorth268_eq`), i.e. the game of Exercise 259.3 with
  `f̂(m) = f(1, m)` (`exercise_268_1_a`), where `f̂(0) = 0`, `f̂` is nondecreasing, has
  nonincreasing increments and converges (`exercise_268_1_a_fhat`).
* The limit lemma: for nondecreasing, discretely concave, convergent `g : ℕ → ℝ`,
  `k (g(k) - g(k-1)) → 0` (`market268_mul_increment_small`).
* **Exercise 268.1**: for every `ε > 0` there is `k*(ε)` such that for `k > k*(ε)` every core
  member gives the capitalist at least `f(1, k) - ε` (`exercise_268_1`), via the core of
  Exercise 259.3 (`exercise_259_3`).
* The economic interpretation (as the number of workers grows, the core gives almost all of
  the output to the scarce input, as competitive equilibrium does) is verbal.
-/

namespace OR.Core

/-- **Exercise 268.1** (O&R, p. 268): the assumptions on the common production function
`f : ℝ²_+ → ℝ_+` — those of a market (continuous, nondecreasing, concave, nonnegative) and
`f(0, m) = 0` for all `m`, `f(1, 0) = 0`, `lim_{m → ∞} f(1, m) < ∞` (inputs indivisible, so
`m` ranges over `ℕ`). -/
structure Exercise268Hyp (f : (Fin 2 → ℝ) → ℝ) : Prop where
  /-- Output is nonnegative. -/
  nonneg : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant 2, 0 ≤ f z
  /-- `f` is continuous on `ℝ²_+`. -/
  cont : ContinuousOn f (MWG.ConsumerChoice.nonnegOrthant 2)
  /-- `f` is nondecreasing. -/
  mono : ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant 2, ∀ z', z ≤ z' → f z ≤ f z'
  /-- `f` is concave on `ℝ²_+`. -/
  concave : ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant 2) f
  /-- No output without the first input: `f(0, m) = 0`. -/
  zero_left : ∀ m : ℕ, f ![0, (m : ℝ)] = 0
  /-- No output without workers: `f(1, 0) = 0`. -/
  one_zero : f ![1, 0] = 0
  /-- `lim_{m → ∞} f(1, m)` exists and is finite. -/
  lim : ∃ L, Filter.Tendsto (fun m : ℕ => f ![1, (m : ℝ)]) Filter.atTop (nhds L)

/-- The hypotheses of Exercise 268.1 are satisfiable: `f(a, b) = min {a, b, 1}`. -/
theorem exercise268Hyp_min : Exercise268Hyp fun z => min (min (z 0) (z 1)) 1 where
  nonneg z hz := le_min (le_min (hz 0) (hz 1)) zero_le_one
  cont := (((continuous_apply 0).min (continuous_apply 1)).min continuous_const).continuousOn
  mono _ _ _ h := min_le_min (min_le_min (h 0) (h 1)) le_rfl
  concave := ⟨MWG.ConsumerChoice.convex_nonnegOrthant 2, fun x _ y _ a b ha hb hab => by
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    refine le_min (le_min ?_ ?_) ?_
    · exact add_le_add
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) ha)
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hb)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) ha)
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hb)
    · calc a * min (min (x 0) (x 1)) 1 + b * min (min (y 0) (y 1)) 1 ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = 1 := by rw [mul_one, mul_one, hab]⟩
  zero_left m := by simp
  one_zero := by simp
  lim := ⟨1, tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp [min_eq_left this]⟩)⟩

/-! ### The market with indivisible inputs -/

/-- **Exercise 268.1** (O&R, p. 268). The endowments (as integer vectors): `(1, 0)` for the
capitalist `c`, `(0, 1)` for each worker in `W` (and `0` for anybody else). -/
def endow268 {U : Type*} [DecidableEq U] (c : U) (W : Finset U) (i : U) : Fin 2 → ℕ :=
  if i = c then ![1, 0] else if i ∈ W then ![0, 1] else 0

/-- **Exercise 268.1** (O&R, p. 268). Integer `S`-allocations: profiles of integer input
vectors, `0` off `S`, with `∑_{i ∈ S} zᵢ = ∑_{i ∈ S} ωᵢ`. -/
def intAllocSet268 {U : Type*} [DecidableEq U] (c : U) (W S : Finset U) :
    Set (U → Fin 2 → ℕ) :=
  {z | (∀ i, i ∉ S → z i = 0) ∧ ∑ i ∈ S, z i = ∑ i ∈ S, endow268 c W i}

/-- An integer input vector as a real one. -/
def market268ToReal (v : Fin 2 → ℕ) : Fin 2 → ℝ := fun k => (v k : ℝ)

/-- **Exercise 268.1** (O&R, p. 268). The worth (264.1) with indivisible inputs: the maximal
output of `S` over integer `S`-allocations (a supremum, attained by `intWorth268_eq`). -/
noncomputable def intWorth268 {U : Type*} [DecidableEq U] (f : (Fin 2 → ℝ) → ℝ) (c : U)
    (W S : Finset U) : ℝ :=
  sSup ((fun z => ∑ i ∈ S, f (market268ToReal (z i))) '' intAllocSet268 c W S)

/-- `market268ToReal v = (v₀, v₁)`. -/
theorem market268ToReal_eq (v : Fin 2 → ℕ) : market268ToReal v = ![(v 0 : ℝ), (v 1 : ℝ)] := by
  ext k
  fin_cases k <;> rfl

/-- The capitalist's input: `ωᵢ₀ = 1` if `i = c`, else `0`. -/
theorem endow268_zero {U : Type*} [DecidableEq U] (c : U) (W : Finset U) (i : U) :
    endow268 c W i 0 = if i = c then 1 else 0 := by
  unfold endow268
  split_ifs <;> simp

/-- The workers' input: `ωᵢ₁ = 1` if `i ∈ W`, else `0` (`c ∉ W`). -/
theorem endow268_one {U : Type*} [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (i : U) : endow268 c W i 1 = if i ∈ W then 1 else 0 := by
  unfold endow268
  split_ifs <;> simp_all

/-- The total endowment of `S`: `(1, |S ∩ W|)` if `c ∈ S`, `(0, |S ∩ W|)` otherwise. -/
theorem sum_endow268 {U : Type*} [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (S : Finset U) :
    (∑ i ∈ S, endow268 c W i) 0 = (if c ∈ S then 1 else 0) ∧
      (∑ i ∈ S, endow268 c W i) 1 = (S ∩ W).card := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ => endow268_zero c W i,
      Finset.sum_ite_eq' S c]
  · rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ => endow268_one hc i, Finset.sum_boole,
      Finset.filter_mem_eq_inter]
    simp

/-- The input vectors `(a, b)` with `a, b ≥ 0` are in `ℝ²_+`. -/
theorem market268_mem_orthant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ![a, b] ∈ MWG.ConsumerChoice.nonnegOrthant 2 := by
  intro k
  fin_cases k
  · exact ha
  · exact hb

/-- `f(1, a) ≤ f(1, b)` for `a ≤ b` (monotonicity in the second input). -/
theorem Exercise268Hyp.mono_one {f : (Fin 2 → ℝ) → ℝ} (hf : Exercise268Hyp f) {a b : ℕ}
    (hab : a ≤ b) : f ![1, (a : ℝ)] ≤ f ![1, (b : ℝ)] := by
  refine hf.mono _ (market268_mem_orthant zero_le_one (Nat.cast_nonneg a)) _ fun k => ?_
  fin_cases k
  · exact le_rfl
  · simpa using hab

/-- **Exercise 268.1** (O&R, p. 268). With indivisible inputs the worth of a coalition is
`v(S) = f(1, |S ∩ W|)` if `c ∈ S` and `0` otherwise: the whole capital unit goes to one agent
(the only one who can produce), who works it with all the workers of `S`. -/
theorem intWorth268_eq {U : Type*} [DecidableEq U] {f : (Fin 2 → ℝ) → ℝ}
    (hf : Exercise268Hyp f) {c : U} {W : Finset U} (hc : c ∉ W) (S : Finset U) :
    intWorth268 f c W S = if c ∈ S then f ![1, ((S ∩ W).card : ℝ)] else 0 := by
  obtain ⟨h0, h1⟩ := sum_endow268 hc S
  set m := (S ∩ W).card with hm
  set F : ℝ := f ![1, (m : ℝ)] with hF
  -- every integer allocation produces at most `(total capital) · F`
  have hbound : ∀ z ∈ intAllocSet268 c W S, ∑ i ∈ S, f (market268ToReal (z i)) ≤
      ((if c ∈ S then 1 else 0 : ℕ) : ℝ) * F := by
    intro z hz
    have hz0 : ∑ i ∈ S, z i 0 = if c ∈ S then 1 else 0 := by
      rw [← Finset.sum_apply, hz.2, h0]
    have hz1 : ∑ i ∈ S, z i 1 = m := by
      rw [← Finset.sum_apply, hz.2, h1]
    have hterm : ∀ i ∈ S, f (market268ToReal (z i)) ≤ (z i 0 : ℝ) * F := by
      intro i hi
      have hle0 : z i 0 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => z j 0) (fun _ _ => Nat.zero_le _) hi
        split_ifs at hz0 <;> omega
      have hle1 : z i 1 ≤ m := by
        have := Finset.single_le_sum (f := fun j => z j 1) (fun _ _ => Nat.zero_le _) hi
        omega
      rw [market268ToReal_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle0 with h | h
      · rw [h, Nat.cast_zero, zero_mul, hf.zero_left]
      · rw [h, Nat.cast_one, one_mul]
        exact hf.mono_one hle1
    calc ∑ i ∈ S, f (market268ToReal (z i)) ≤ ∑ i ∈ S, (z i 0 : ℝ) * F := Finset.sum_le_sum hterm
      _ = ((∑ i ∈ S, z i 0 : ℕ) : ℝ) * F := by rw [Nat.cast_sum, Finset.sum_mul]
      _ = _ := by rw [hz0]
  by_cases hcS : c ∈ S
  · -- give the capital and all the workers' labour to the capitalist
    set z : U → Fin 2 → ℕ := fun i => if i = c then ![1, m] else 0 with hzdef
    have hzmem : z ∈ intAllocSet268 c W S := by
      refine ⟨fun i hi => ?_, ?_⟩
      · have : i ≠ c := fun h => hi (h ▸ hcS)
        simp [hzdef, this]
      · rw [Finset.sum_ite_eq' S c]
        simp only [hcS, ↓reduceIte]
        ext k
        fin_cases k
        · simp [h0, hcS]
        · simp [h1]
    have hzout : ∑ i ∈ S, f (market268ToReal (z i)) = F := by
      rw [Finset.sum_congr rfl fun i _ => (show f (market268ToReal (z i)) =
        if i = c then F else 0 by
          by_cases h : i = c
          · simp only [hzdef, h, ↓reduceIte, hF, market268ToReal_eq]
            simp
          · simp only [hzdef, h, ↓reduceIte, market268ToReal_eq]
            simpa using hf.zero_left 0), Finset.sum_ite_eq' S c]
      simp only [hcS, ↓reduceIte]
    simp only [hcS, ↓reduceIte]
    refine IsGreatest.csSup_eq ⟨⟨z, hzmem, hzout⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    simpa [hcS] using hbound z' hz'
  · -- nobody can produce
    set z : U → Fin 2 → ℕ := fun i => if i ∈ S then endow268 c W i else 0 with hzdef
    have hzmem : z ∈ intAllocSet268 c W S :=
      ⟨fun i hi => by simp [hzdef, hi], Finset.sum_congr rfl fun i hi => by simp [hzdef, hi]⟩
    have hzout : ∑ i ∈ S, f (market268ToReal (z i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hic : i ≠ c := fun h => hcS (h ▸ hi)
      rw [market268ToReal_eq]
      have : z i 0 = 0 := by simp [hzdef, hi, endow268_zero, hic]
      rw [this, Nat.cast_zero]
      exact hf.zero_left _
    simp only [hcS, ↓reduceIte]
    refine IsGreatest.csSup_eq ⟨⟨z, hzmem, hzout⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    simpa [hcS] using hbound z' hz'

/-- **Exercise 268.1** (O&R, p. 268). The coalitional game of the market with indivisible
inputs: players `{c} ∪ W`, worths `intWorth268`. -/
noncomputable def indivGame268 {U : Type*} [DecidableEq U] (f : (Fin 2 → ℝ) → ℝ)
    (hf : Exercise268Hyp f) (c : U) (W : Finset U) (hc : c ∉ W) : TUGame U where
  N := insert c W
  v := intWorth268 f c W
  v_empty := by rw [intWorth268_eq hf hc]; simp

/-- **Exercise 268.1** (O&R, p. 268), the production function of Exercise 259.3 obtained from
`f`: `f̂(m) = f(1, m)`. It satisfies the assumptions of Exercise 259.3: `f̂(0) = 0`, `f̂` is
nondecreasing with nonincreasing increments (concavity of `f`), and it converges. -/
theorem exercise_268_1_a_fhat {f : (Fin 2 → ℝ) → ℝ} (hf : Exercise268Hyp f) :
    f ![1, ((0 : ℕ) : ℝ)] = 0 ∧ Monotone (fun m : ℕ => f ![1, (m : ℝ)]) ∧
      (∀ k : ℕ, f ![1, ((k + 2 : ℕ) : ℝ)] - f ![1, ((k + 1 : ℕ) : ℝ)] ≤
        f ![1, ((k + 1 : ℕ) : ℝ)] - f ![1, (k : ℝ)]) ∧
      ∃ L, Filter.Tendsto (fun m : ℕ => f ![1, (m : ℝ)]) Filter.atTop (nhds L) := by
  refine ⟨by simpa using hf.one_zero, fun a b hab => hf.mono_one hab, fun k => ?_, hf.lim⟩
  have hk0 := market268_mem_orthant zero_le_one (Nat.cast_nonneg (α := ℝ) k)
  have hk2 := market268_mem_orthant zero_le_one (Nat.cast_nonneg (α := ℝ) (k + 2))
  have h := hf.concave.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ![1, (k : ℝ)] + (1 / 2 : ℝ) • ![1, ((k + 2 : ℕ) : ℝ)] =
      ![1, ((k + 1 : ℕ) : ℝ)] := by
    ext j
    fin_cases j
    · simp
      norm_num
    · simp
      ring
  rw [hmid, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **Exercise 268.1** (O&R, p. 268), first part: the coalitional game of the market with
indivisible inputs is the game of Exercise 259.3 with capitalist `c`, workers `W` and
`f̂(m) = f(1, m)`. -/
theorem exercise_268_1_a {U : Type*} [DecidableEq U] {f : (Fin 2 → ℝ) → ℝ}
    (hf : Exercise268Hyp f) {c : U} {W : Finset U} (hc : c ∉ W) :
    indivGame268 f hf c W hc = prodGame c W fun m => f ![1, (m : ℝ)] := by
  have hv : intWorth268 f c W = fun S => if c ∈ S then f ![1, ((S ∩ W).card : ℝ)] else 0 :=
    funext fun S => intWorth268_eq hf hc S
  simp only [indivGame268, prodGame, hv]

/-- **Exercise 268.1** (O&R, p. 268), the limit step: if `g : ℕ → ℝ` is nondecreasing, has
nonincreasing increments and converges, then `k (g(k) - g(k - 1)) → 0`: for every `ε > 0`,
`k (g(k) - g(k - 1)) ≤ ε` for all large `k`. (With `n = ⌊k/2⌋`,
`k (g(k) - g(k-1)) ≤ 2 (k - n)(g(k) - g(k-1)) ≤ 2 (g(k) - g(n)) ≤ 2 (L - g(n))`.) -/
theorem market268_mul_increment_small {g : ℕ → ℝ} (hmono : Monotone g)
    (hconc : ∀ k, g (k + 2) - g (k + 1) ≤ g (k + 1) - g k) {L : ℝ}
    (hL : Filter.Tendsto g Filter.atTop (nhds L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k, K < k → (k : ℝ) * (g k - g (k - 1)) ≤ ε := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (half_pos hε)
  refine ⟨2 * N0 + 1, fun k hk => ?_⟩
  have hgL : ∀ n, g n ≤ L := hmono.ge_of_tendsto hL
  set n := k / 2 with hn
  have hnN : N0 ≤ n := by omega
  have h2n : 2 * n ≤ k := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = n + j + 1 := ⟨k - n - 1, by omega⟩
  have hd : 0 ≤ g k - g (k - 1) := sub_nonneg.2 (hmono (Nat.sub_le k 1))
  have hinc := increments_mul_le_of_concave g hconc n j
  have hk1 : n + j = k - 1 := by omega
  rw [← hj, hk1] at hinc
  have hdist := hN0 n hnN
  rw [Real.dist_eq, abs_lt] at hdist
  have hcast : (k : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
    have : k ≤ 2 * (j + 1) := by omega
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right hcast hd
  have := hgL k
  nlinarith

/-- **Exercise 268.1** (O&R, p. 268). For every `ε > 0` there is an integer `k*(ε)` such that
when there are `k > k*(ε)` workers, no member of the core gives the capitalist a payoff less
than `f(1, k) - ε`. (By Exercise 259.3 the core consists of the profiles with
`0 ≤ xᵢ ≤ f̂(k) - f̂(k-1)` for the workers, so the capitalist gets at least
`f̂(k) - k (f̂(k) - f̂(k-1))`, and `k (f̂(k) - f̂(k-1)) → 0`.) -/
theorem exercise_268_1 {U : Type*} [DecidableEq U] {f : (Fin 2 → ℝ) → ℝ}
    (hf : Exercise268Hyp f) (c : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ kstar : ℕ, ∀ (W : Finset U) (hc : c ∉ W), kstar < W.card →
      ∀ x ∈ (indivGame268 f hf c W hc).core, f ![1, (W.card : ℝ)] - ε ≤ x c := by
  obtain ⟨-, hmono, hconc, L, hL⟩ := exercise_268_1_a_fhat hf
  obtain ⟨K, hK⟩ := market268_mul_increment_small hmono hconc hL hε
  refine ⟨K, fun W hc hW x hx => ?_⟩
  rw [exercise_268_1_a hf hc, exercise_259_3 hc _ hconc] at hx
  obtain ⟨hxW, hsum⟩ := hx
  rw [Finset.sum_insert hc] at hsum
  have hle : ∑ i ∈ W, x i ≤ ∑ _i ∈ W, (f ![1, ((W.card : ℕ) : ℝ)] -
      f ![1, ((W.card - 1 : ℕ) : ℝ)]) := Finset.sum_le_sum fun i hi => (hxW i hi).2
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have := hK W.card hW
  linarith

end OR.Core
