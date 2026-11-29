/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercise 2.9: reputation in the `T`-period model

Tirole, Exercise 2.9, p. 126 (Answers, pp. 128-129), and the discussion on pp. 125-126.

The two-period model of §2.6.2.2 repeated `T` periods, with equilibria in which prices do not act
as signals. With `m` periods still to come after the current one and belief `x` that the monopolist
is honest, a dishonest monopolist choosing the high quality with probability `α` faces the price
`θρ`, `ρ = x + (1 − x)α`, and the posterior `x/ρ` after a high quality. The low quality reveals
dishonesty and yields `θρ − c₀` and nothing afterwards; the high quality yields
`θρ − c₁ + δV_{m−1}(x/ρ)` (`kmrwLow`, `kmrwHigh`). `KMRWEq` collects the equilibrium conditions
(mixing only when indifferent, `V` the value).

* `exercise_2_9_K`: `K = θδ/(c₁ − c₀ + δc₀) ≤ 1` iff `δ(θ − c₀) ≤ c₁ − c₀`.
* `exercise_2_9_reveal`: if `K ≤ 1`, every equilibrium has the dishonest monopolist supply the low
  quality in every period whatever the belief (the type is revealed in the first period), with value
  `θx − c₀`; `exercise_2_9_reveal_exists`: this equilibrium exists.
* `exercise_2_9_pool`: if `K > 1`, the profile built by backward induction in the Answers is an
  equilibrium: with `m` periods to come the dishonest monopolist pools (supplies the high quality
  with probability one) iff `x ≥ x̄ = 1/K^m`, and is otherwise semi-revealing, with value
  `θK^m x − c₀`. With `m = T − t` this is the book's cutoff `x̄_t = 1/K^{T−t}`.
* `exercise_2_9_long`: `x̄ → 0` as the horizon grows; for any initial belief `x₁ > 0` and any `t`,
if
  `T` is large enough, beliefs stay in the pooling region up to `t`, so the dishonest monopolist
  supplies the high quality with probability one at least until `t`.
-/

namespace TIO.ProductSelection

/-- The payoff from the low quality: `θρ − c₀` and `0` afterwards. -/
def kmrwLow (θ c₀ x a : ℝ) : ℝ := θ * (x + (1 - x) * a) - c₀

/-- The payoff from the high quality: `θρ − c₁ + δW`, with `W` the continuation value at the
posterior. -/
def kmrwHigh (θ c₁ δ x a W : ℝ) : ℝ := θ * (x + (1 - x) * a) - c₁ + δ * W

/-- The continuation value after a high quality: `0` in the last period, `V_{m−1}(x/ρ)` before. -/
noncomputable def kmrwCont (V : ℕ → ℝ → ℝ) (m : ℕ) (x a : ℝ) : ℝ :=
  if m = 0 then 0 else V (m - 1) (x / (x + (1 - x) * a))

/-- A (Markov) equilibrium of the `T`-period reputation game: for every number `m` of periods to
come and belief `x ∈ (0, 1]`, the dishonest monopolist's probability of high quality `α m x` is in
`[0, 1]`, it mixes only between best replies, and `V m x` is its value. -/
def KMRWEq (θ c₀ c₁ δ : ℝ) (α V : ℕ → ℝ → ℝ) : Prop :=
  ∀ m x, x ∈ Set.Ioc (0 : ℝ) 1 →
    α m x ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < α m x → kmrwLow θ c₀ x (α m x) ≤ kmrwHigh θ c₁ δ x (α m x) (kmrwCont V m x (α m x))) ∧
      (α m x < 1 → kmrwHigh θ c₁ δ x (α m x) (kmrwCont V m x (α m x)) ≤ kmrwLow θ c₀ x (α m x)) ∧
      V m x = max (kmrwLow θ c₀ x (α m x)) (kmrwHigh θ c₁ δ x (α m x) (kmrwCont V m x (α m x)))

/-- `K = θδ/(c₁ − c₀ + δc₀)` (Tirole, Exercise 2.9, p. 126). -/
noncomputable def kmrwK (θ c₀ c₁ δ : ℝ) : ℝ := θ * δ / (c₁ - c₀ + δ * c₀)

/-- **Exercise 2.9** (Tirole, p. 126): `K ≤ 1` iff `δ(θ − c₀) ≤ c₁ − c₀` (the condition under which
the two-period model has no investment in reputation). -/
theorem exercise_2_9_K {θ c₀ c₁ δ : ℝ} (hD : 0 < c₁ - c₀ + δ * c₀) :
    kmrwK θ c₀ c₁ δ ≤ 1 ↔ δ * (θ - c₀) ≤ c₁ - c₀ := by
  unfold kmrwK
  rw [div_le_one hD]
  constructor <;> intro h <;> linarith

/-- **Exercise 2.9** (Tirole, p. 126; Answers, p. 128): if `K ≤ 1` the equilibrium behaviour reveals
the monopolist's type in the first period. In every equilibrium the dishonest monopolist supplies
the low quality with probability one in every period and for every belief `x ∈ (0, 1)`, and its
value is `θx − c₀`. -/
theorem exercise_2_9_reveal {θ c₀ c₁ δ : ℝ} (hθ : 0 < θ) (hc : c₀ < c₁) (hδ : 0 < δ)
    (hK : δ * (θ - c₀) ≤ c₁ - c₀) {α V : ℕ → ℝ → ℝ} (he : KMRWEq θ c₀ c₁ δ α V) :
    ∀ m, (∀ x ∈ Set.Ioo (0 : ℝ) 1, α m x = 0) ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, V m x = θ * x - c₀ := by
  intro m
  induction m with
  | zero =>
    have hα : ∀ x ∈ Set.Ioc (0 : ℝ) 1, α 0 x = 0 := by
      intro x hx
      obtain ⟨hmem, hhigh, -, -⟩ := he 0 x hx
      by_contra hne
      have := hhigh (lt_of_le_of_ne hmem.1 (Ne.symm hne))
      simp only [kmrwLow, kmrwHigh, kmrwCont, ↓reduceIte, mul_zero, add_zero] at this
      linarith
    refine ⟨fun x hx => hα x ⟨hx.1, hx.2.le⟩, fun x hx => ?_⟩
    obtain ⟨-, -, -, hV⟩ := he 0 x hx
    rw [hV, hα x hx]
    simp only [kmrwLow, kmrwHigh, kmrwCont, ↓reduceIte, mul_zero, add_zero]
    exact max_eq_left (by linarith)
  | succ n ih =>
    obtain ⟨-, ihV⟩ := ih
    -- the continuation value at any posterior is at most `θ − c₀`, strictly below it if `x' < 1`
    have hcont : ∀ x a, x ∈ Set.Ioc (0 : ℝ) 1 → a ∈ Set.Icc (0 : ℝ) 1 →
        kmrwCont V (n + 1) x a = θ * (x / (x + (1 - x) * a)) - c₀ ∧
          x / (x + (1 - x) * a) ≤ 1 := by
      intro x a hx ha
      have hρ : 0 < x + (1 - x) * a := by nlinarith [hx.1, hx.2, ha.1]
      have hle : x / (x + (1 - x) * a) ≤ 1 := by
        rw [div_le_one hρ]; nlinarith [hx.2, ha.1]
      refine ⟨?_, hle⟩
      simp only [kmrwCont, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ihV _ ⟨div_pos hx.1 hρ, hle⟩
    have hα : ∀ x ∈ Set.Ioo (0 : ℝ) 1, α (n + 1) x = 0 := by
      intro x hx
      obtain ⟨hmem, hhigh, -, -⟩ := he (n + 1) x ⟨hx.1, hx.2.le⟩
      by_contra hne
      have hpos : 0 < α (n + 1) x := lt_of_le_of_ne hmem.1 (Ne.symm hne)
      have h := hhigh hpos
      obtain ⟨hc', -⟩ := hcont x (α (n + 1) x) ⟨hx.1, hx.2.le⟩ hmem
      have hρ : x < x + (1 - x) * α (n + 1) x := by nlinarith [hx.2]
      have hlt : x / (x + (1 - x) * α (n + 1) x) < 1 := by
        rw [div_lt_one (by linarith [hx.1])]; exact hρ
      rw [hc'] at h
      simp only [kmrwLow, kmrwHigh] at h
      nlinarith [mul_lt_mul_of_pos_left hlt hθ]
    refine ⟨hα, fun x hx => ?_⟩
    obtain ⟨hmem, -, hlow, hV⟩ := he (n + 1) x hx
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · -- `x = 1`: the price is `θ` whatever `α`
      subst h1
      rw [hV]
      obtain ⟨hc', -⟩ := hcont 1 (α (n + 1) 1) hx hmem
      rw [hc']
      simp only [kmrwLow, kmrwHigh, sub_self, zero_mul, add_zero, div_one, mul_one]
      exact max_eq_left (by linarith)
    · rw [hV, hα x ⟨hx.1, h1⟩]
      obtain ⟨hc', -⟩ := hcont x 0 hx ⟨le_rfl, zero_le_one⟩
      rw [hc']
      simp only [kmrwLow, kmrwHigh, mul_zero, add_zero, div_self hx.1.ne', mul_one]
      exact max_eq_left (by linarith)

/-- **Exercise 2.9** (Tirole, p. 126): when `K ≤ 1` the revealing profile (low quality always, value
`θx − c₀`) is an equilibrium. -/
theorem exercise_2_9_reveal_exists {θ c₀ c₁ δ : ℝ} (hc : c₀ < c₁)
    (hK : δ * (θ - c₀) ≤ c₁ - c₀) :
    KMRWEq θ c₀ c₁ δ (fun _ _ => 0) (fun _ x => θ * x - c₀) := by
  intro m x hx
  have hHL : kmrwHigh θ c₁ δ x 0 (kmrwCont (fun _ x => θ * x - c₀) m x 0) ≤ kmrwLow θ c₀ x 0 := by
    simp only [kmrwLow, kmrwHigh, kmrwCont, mul_zero, add_zero]
    split_ifs
    · linarith
    · rw [div_self hx.1.ne', mul_one]; linarith
  refine ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0), fun _ => hHL, ?_⟩
  rw [max_eq_left hHL]
  simp [kmrwLow]

/-- The value in the equilibrium of the Answers (`K > 1`): `θK^m x − c₀` in the semi-revealing
region
`x ≤ 1/K^m`, `θ − c₁ + δV_{m−1}(x)` in the pooling region (`m` periods to come). -/
noncomputable def kmrwV (θ c₀ c₁ δ K : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => θ * x - c₀
  | m + 1 => fun x => if x ≤ 1 / K ^ (m + 1) then θ * K ^ (m + 1) * x - c₀
      else θ - c₁ + δ * kmrwV θ c₀ c₁ δ K m x

/-- The equilibrium probability of high quality: `0` in the last period; with `m ≥ 1` periods to
come, `(xKᵐ − x)/(1 − x)` (posterior `1/Kᵐ`) below the cutoff `1/Kᵐ`, and `1` (pooling) above. -/
noncomputable def kmrwα (K : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun x => if x < 1 / K ^ (m + 1) then (x * K ^ (m + 1) - x) / (1 - x) else 1

theorem kmrwV_cut {θ c₀ c₁ δ K : ℝ} (hK : 1 < K) (m : ℕ) :
    kmrwV θ c₀ c₁ δ K m (1 / K ^ (m + 1)) = θ / K - c₀ := by
  have hK0 : 0 < K := by linarith
  cases m with
  | zero => simp [kmrwV]; ring
  | succ n =>
    have hle : 1 / K ^ (n + 2) ≤ 1 / K ^ (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hK.le (by omega))
    simp only [kmrwV, hle, ↓reduceIte]
    field_simp
    ring

theorem kmrwV_mono {θ c₀ c₁ δ K : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hK : 1 < K)
    (hKdef : δ * (θ / K - c₀) = c₁ - c₀) (m : ℕ) :
    MonotoneOn (kmrwV θ c₀ c₁ δ K m) (Set.Ioc 0 1) := by
  have hK0 : 0 < K := by linarith
  induction m with
  | zero => intro a _ b _ hab; simp only [kmrwV]; nlinarith
  | succ n ih =>
    intro a ha b hb hab
    have hKp : 0 < K ^ (n + 1) := by positivity
    have hcut : kmrwV θ c₀ c₁ δ K n (1 / K ^ (n + 1)) = θ / K - c₀ := kmrwV_cut hK n
    have hcut1 : 1 / K ^ (n + 1) ≤ 1 := by
      rw [div_le_one hKp]; exact one_le_pow₀ hK.le
    have hcutpos : 0 < 1 / K ^ (n + 1) := by positivity
    simp only [kmrwV]
    split_ifs with h1 h2 h2
    · exact sub_le_sub_right (mul_le_mul_of_nonneg_left hab (by positivity)) _
    · push Not at h2
      have hm := ih ⟨hcutpos, hcut1⟩ hb h2.le
      rw [hcut] at hm
      have : θ * K ^ (n + 1) * a ≤ θ := by
        have h3 : a * K ^ (n + 1) ≤ 1 := by rwa [le_div_iff₀ hKp] at h1
        nlinarith [mul_le_mul_of_nonneg_left h3 hθ.le]
      nlinarith [mul_le_mul_of_nonneg_left hm hδ.le]
    · push Not at h1; linarith
    · linarith [mul_le_mul_of_nonneg_left (ih ha hb hab) hδ.le]

/-- **Exercise 2.9** (Tirole, p. 126; Answers, pp. 128-129): if `K > 1`, the profile of the Answers
is
an equilibrium. With `m ≥ 1` periods to come, the dishonest monopolist pools (supplies the high
quality with probability one) iff the current belief satisfies `x ≥ 1/Kᵐ`; below the cutoff it is
semi-revealing, the posterior after a high quality is exactly `1/Kᵐ`, and its value is `θKᵐx − c₀`.
In
the last period it supplies the low quality. -/
theorem exercise_2_9_pool {θ c₀ c₁ δ : ℝ} (hθ : 0 < θ) (hc₀ : 0 ≤ c₀) (hc : c₀ < c₁) (hδ : 0 < δ)
    (hK : 1 < kmrwK θ c₀ c₁ δ) :
    KMRWEq θ c₀ c₁ δ (kmrwα (kmrwK θ c₀ c₁ δ)) (kmrwV θ c₀ c₁ δ (kmrwK θ c₀ c₁ δ)) ∧
      ∀ m x, x ∈ Set.Ioc (0 : ℝ) 1 →
        (kmrwα (kmrwK θ c₀ c₁ δ) (m + 1) x = 1 ↔ 1 / kmrwK θ c₀ c₁ δ ^ (m + 1) ≤ x) := by
  set K := kmrwK θ c₀ c₁ δ with hKdef
  have hD : 0 < c₁ - c₀ + δ * c₀ := by nlinarith
  have hK0 : 0 < K := by linarith
  have hKrel : δ * (θ / K - c₀) = c₁ - c₀ := by
    rw [hKdef, kmrwK]
    field_simp
    ring
  refine ⟨fun m x hx => ?_, fun m x hx => ?_⟩
  · cases m with
    | zero =>
      simp only [kmrwα, kmrwV, kmrwLow, kmrwHigh, kmrwCont, ↓reduceIte, mul_zero, add_zero]
      refine ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0), fun _ => by linarith,
        (max_eq_left (by linarith)).symm⟩
    | succ n =>
      have hKp : 1 ≤ K ^ (n + 1) := one_le_pow₀ hK.le
      have hKp0 : 0 < K ^ (n + 1) := by positivity
      have hcut1 : 1 / K ^ (n + 1) ≤ 1 := by rw [div_le_one hKp0]; exact hKp
      have hcutpos : 0 < 1 / K ^ (n + 1) := by positivity
      have hcutV : kmrwV θ c₀ c₁ δ K n (1 / K ^ (n + 1)) = θ / K - c₀ := kmrwV_cut hK n
      by_cases hx1 : x < 1 / K ^ (n + 1)
      · -- semi-revealing region
        have hxlt1 : x < 1 := lt_of_lt_of_le hx1 hcut1
        have h1x : 0 < 1 - x := by linarith
        have hαeq : kmrwα K (n + 1) x = (x * K ^ (n + 1) - x) / (1 - x) := by
          simp only [kmrwα, hx1, ↓reduceIte]
        have hρ : x + (1 - x) * ((x * K ^ (n + 1) - x) / (1 - x)) = x * K ^ (n + 1) := by
          field_simp; ring
        have hxK : x * K ^ (n + 1) < 1 := by
          rw [lt_div_iff₀ hKp0] at hx1; linarith
        have hpost : x / (x * K ^ (n + 1)) = 1 / K ^ (n + 1) := by
          field_simp [hx.1.ne']
        have hW : kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x) = θ / K - c₀ := by
          simp only [kmrwCont, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hαeq, hρ,
            hpost, hcutV]
        have hHL : kmrwHigh θ c₁ δ x (kmrwα K (n + 1) x)
            (kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x)) =
            kmrwLow θ c₀ x (kmrwα K (n + 1) x) := by
          simp only [kmrwHigh, kmrwLow, hW]; linarith [hKrel]
        refine ⟨⟨?_, ?_⟩, fun _ => hHL.ge, fun _ => hHL.le, ?_⟩
        · rw [hαeq]; apply div_nonneg _ h1x.le
          nlinarith [mul_le_mul_of_nonneg_left hKp hx.1.le]
        · rw [hαeq, div_le_one h1x]; linarith
        · rw [hHL, max_self, kmrwLow, hαeq, hρ]
          simp only [kmrwV, hx1.le, ↓reduceIte]
          ring
      · -- pooling region
        push Not at hx1
        have hαeq : kmrwα K (n + 1) x = 1 := by simp only [kmrwα, not_lt.2 hx1, ↓reduceIte]
        have hW : kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x) =
            kmrwV θ c₀ c₁ δ K n x := by
          simp only [kmrwCont, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hαeq]
          rw [show x + (1 - x) * 1 = 1 by ring, div_one]
        have hmono := kmrwV_mono hθ hδ hK hKrel n ⟨hcutpos, hcut1⟩ hx hx1
        rw [hcutV] at hmono
        have hLH : kmrwLow θ c₀ x (kmrwα K (n + 1) x) ≤ kmrwHigh θ c₁ δ x (kmrwα K (n + 1) x)
            (kmrwCont (kmrwV θ c₀ c₁ δ K) (n + 1) x (kmrwα K (n + 1) x)) := by
          rw [hW, kmrwHigh, kmrwLow, hαeq]
          nlinarith [mul_le_mul_of_nonneg_left hmono hδ.le]
        refine ⟨by rw [hαeq]; exact ⟨zero_le_one, le_rfl⟩, fun _ => hLH,
          fun h => absurd h (by rw [hαeq]; exact lt_irrefl 1), ?_⟩
        rw [max_eq_right hLH, hW, kmrwHigh, hαeq]
        simp only [kmrwV]
        split_ifs with hle
        · -- `x = 1/K^{n+1}`: both formulas give `θ − c₀`
          have hxeq : x = 1 / K ^ (n + 1) := le_antisymm hle hx1
          have e1 : θ * K ^ (n + 1) * (1 / K ^ (n + 1)) = θ := by field_simp
          have e2 : θ * (1 / K ^ (n + 1) + (1 - 1 / K ^ (n + 1)) * 1) = θ := by ring
          rw [hxeq, hcutV, e1, e2]
          linarith [hKrel]
        · ring
  · have hKp0 : 0 < K ^ (m + 1) := by positivity
    have hcut1 : 1 / K ^ (m + 1) ≤ 1 := by rw [div_le_one hKp0]; exact one_le_pow₀ hK.le
    simp only [kmrwα]
    split_ifs with h
    · constructor
      · intro h'
        have h1x : 1 - x ≠ 0 := by intro h0; linarith
        rw [div_eq_one_iff_eq h1x] at h'
        have : x * K ^ (m + 1) = 1 := by linarith
        rw [lt_div_iff₀ hKp0] at h
        linarith
      · intro h'; linarith
    · exact ⟨fun _ => not_lt.1 h, fun _ => rfl⟩

/-- **Exercise 2.9** (Tirole, p. 126; Answers, p. 129): "for any fixed `t`, `x̄_t` tends to zero
when `T`
goes to infinity." For any initial belief `x₁ > 0` and any date `t`, if the horizon `T` is large
enough
then `x₁ ≥ x̄_s = 1/K^{T−s}` for every `s ≤ t`: the belief stays at `x₁` in the pooling region, and
the
dishonest monopolist supplies the high quality with probability one at least until `t`. -/
theorem exercise_2_9_long {K x₁ : ℝ} (hK : 1 < K) (hx : 0 < x₁) (t : ℕ) :
    Filter.Tendsto (fun m : ℕ => 1 / K ^ m) Filter.atTop (nhds 0) ∧
      ∃ T₀, ∀ T, T₀ ≤ T → ∀ s, s ≤ t → 1 / K ^ (T - s) ≤ x₁ := by
  have hlim : Filter.Tendsto (fun m : ℕ => 1 / K ^ m) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / K)
      ((div_lt_one (by linarith)).2 hK)
    simpa [one_div, inv_pow] using h
  refine ⟨hlim, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hx))
  refine ⟨N + t, fun T hT s hs => ?_⟩
  have h1 := (hN (T - s) (by omega)).le
  exact h1

end TIO.ProductSelection
