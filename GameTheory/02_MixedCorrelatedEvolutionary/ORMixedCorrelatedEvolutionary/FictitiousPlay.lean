/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.Purification
import MWGSimultaneousMoveGames.Bimatrix

/-!
# Robinson's theorem on fictitious play

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, Notes (p. 52): in a finite
two-player zero-sum game every cluster point of the empirical frequencies of a fictitious play is
a mixed strategy Nash equilibrium (Robinson 1951). This proves the statement `RobinsonTheorem`
of `Purification.lean` (`robinson_theorem`, `claim_3_notes_c`).

* **Vector systems** (Robinson 1951). `FpSys M S T L U V i j`: up to the horizon `L`, the row
  `i k ∈ S` maximises `U k` over `S`, the column `j k ∈ T` minimises `V k` over `T`,
  `U (k + 1) = U k + M (·, j k)`, `V (k + 1) = V k + M (i k, ·)`, and `U 0 ≤ V 0` on `S × T`.
* **Robinson's main lemma** (`fp_main`): for every `ε > 0` there is `C` with
  `max U L - min V L ≤ C + ε L` for every vector system, by induction on `|S| + |T|`. In a block
  of periods in which every row and column is somewhere maximal (minimal) the gap is at most
  `4ct` (`FpSys.exists_le`, `FpSys.row_elig`, `FpSys.col_elig`); otherwise the system
  restricted to the other rows (columns) is a smaller vector system (`FpSys.restrict`).
* **Fictitious play** is a vector system with `U k x = Σ_{s<k} u₁(x, b_s)` and
  `V k y = Σ_{s<k} u₁(a_s, y)` (`fp_isFpSys`), so `max_x U k x / k - min_y V k y / k` has
  `limsup ≤ 0`; at a cluster point `β` of the empirical frequencies
  `max_x U₁(x, β₂) ≤ min_y U₁(β₁, y)` (`fp_clusterPt_le`), hence `β` is an equilibrium.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function
open Filter Topology

/-! ### Vector systems (Robinson 1951) -/

variable {X Y : Type*}

variable (M : X → Y → ℝ) (S : Finset X) (T : Finset Y) (L : ℕ) (U : ℕ → X → ℝ)
  (V : ℕ → Y → ℝ) (i : ℕ → X) (j : ℕ → Y) in
/-- A *vector system* of horizon `L` (Robinson 1951) for the matrix `M` on the rows `S` and the
columns `T`: in each period `k ≤ L` the row `i k ∈ S` maximises `U k` over `S` and the column
`j k ∈ T` minimises `V k` over `T`; the vectors are updated by `U (k + 1) = U k + M (·, j k)`
and `V (k + 1) = V k + M (i k, ·)`; and initially `U 0 x ≤ V 0 y` on `S × T`. -/
structure FpSys : Prop where
  /-- The chosen rows lie in `S`. -/
  mem_rows : ∀ k ≤ L, i k ∈ S
  /-- The chosen columns lie in `T`. -/
  mem_cols : ∀ k ≤ L, j k ∈ T
  /-- The row `i k` maximises `U k` over `S`. -/
  max_rows : ∀ k ≤ L, ∀ x ∈ S, U k x ≤ U k (i k)
  /-- The column `j k` minimises `V k` over `T`. -/
  min_cols : ∀ k ≤ L, ∀ y ∈ T, V k (j k) ≤ V k y
  /-- The row update `U (k + 1) = U k + M (·, j k)`. -/
  step_rows : ∀ k < L, ∀ x, U (k + 1) x = U k x + M x (j k)
  /-- The column update `V (k + 1) = V k + M (i k, ·)`. -/
  step_cols : ∀ k < L, ∀ y, V (k + 1) y = V k y + M (i k) y
  /-- The initial condition `U 0 ≤ V 0` on `S × T`. -/
  init : ∀ x ∈ S, ∀ y ∈ T, U 0 x ≤ V 0 y

variable {M : X → Y → ℝ} {S : Finset X} {T : Finset Y} {L : ℕ} {U : ℕ → X → ℝ}
  {V : ℕ → Y → ℝ} {i : ℕ → X} {j : ℕ → Y}

/-- A vector system of horizon `L` is one of every shorter horizon. -/
theorem FpSys.mono (h : FpSys M S T L U V i j) {K : ℕ} (hK : K ≤ L) : FpSys M S T K U V i j where
  mem_rows k hk := h.mem_rows k (hk.trans hK)
  mem_cols k hk := h.mem_cols k (hk.trans hK)
  max_rows k hk := h.max_rows k (hk.trans hK)
  min_cols k hk := h.min_cols k (hk.trans hK)
  step_rows k hk := h.step_rows k (lt_of_lt_of_le hk hK)
  step_cols k hk := h.step_cols k (lt_of_lt_of_le hk hK)
  init := h.init

/-- The transposed system: rows and columns exchange roles, with the matrix `-Mᵀ` and the
vectors `-V`, `-U`. -/
theorem FpSys.transpose (h : FpSys M S T L U V i j) :
    FpSys (fun y x => -M x y) T S L (fun k y => -V k y) (fun k x => -U k x) j i where
  mem_rows := h.mem_cols
  mem_cols := h.mem_rows
  max_rows k hk y hy := neg_le_neg (h.min_cols k hk y hy)
  min_cols k hk x hx := neg_le_neg (h.max_rows k hk x hx)
  step_rows k hk y := by rw [h.step_cols k hk y]; ring
  step_cols k hk x := by rw [h.step_rows k hk x]; ring
  init y hy x hx := neg_le_neg (h.init x hx y hy)

/-- The rows after `m` more periods: `U (k + m) x = U k x + Σ_{t<m} M x (j (k + t))`. -/
theorem FpSys.formula (h : FpSys M S T L U V i j) {k m : ℕ} (hkm : k + m ≤ L) (x : X) :
    U (k + m) x = U k x + ∑ t ∈ Finset.range m, M x (j (k + t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, h.step_rows (k + m) (by omega) x, ih (by omega), Finset.sum_range_succ,
      add_assoc]

/-- Each row value moves by at most `c` per period: `|U (k + m) x - U k x| ≤ c m`. -/
theorem FpSys.abs_sub_le (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {k m : ℕ} (hkm : k + m ≤ L) (x : X) : |U (k + m) x - U k x| ≤ c * m := by
  rw [h.formula hkm x, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => hc x (j (k + t))).trans ?_
  simp [mul_comm]

/-- The maximum `U k (i k)` moves by at most `c` per period. -/
theorem FpSys.max_sub_le (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {k m : ℕ} (hkm : k + m ≤ L) :
    U k (i k) - c * m ≤ U (k + m) (i (k + m)) ∧ U (k + m) (i (k + m)) ≤ U k (i k) + c * m := by
  have h1 := abs_le.mp (h.abs_sub_le hc hkm (i k))
  have h2 := abs_le.mp (h.abs_sub_le hc hkm (i (k + m)))
  have h3 := h.max_rows (k + m) hkm (i k) (h.mem_rows k (by omega))
  have h4 := h.max_rows k (by omega) (i (k + m)) (h.mem_rows (k + m) hkm)
  constructor <;> linarith [h1.1, h2.2]

/-- **Robinson's Lemma 1** (analogue): in every period some value `U L x` (`x ∈ S`) is at most
some value `V L y` (`y ∈ T`): `min_S U L ≤ max_T V L`. Both `Σ_{s<L} (U L (i s) - U 0 (i s))`
and `Σ_{s<L} (V L (j s) - V 0 (j s))` equal `Σ_{s,t<L} M (i s) (j t)`. -/
theorem FpSys.exists_le (h : FpSys M S T L U V i j) : ∃ x ∈ S, ∃ y ∈ T, U L x ≤ V L y := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    exact ⟨i 0, h.mem_rows 0 le_rfl, j 0, h.mem_cols 0 le_rfl,
      h.init _ (h.mem_rows 0 le_rfl) _ (h.mem_cols 0 le_rfl)⟩
  have hU : ∀ x, U L x = U 0 x + ∑ t ∈ Finset.range L, M x (j t) := by
    intro x
    simpa using h.formula (k := 0) (m := L) (by omega) x
  have hV : ∀ y, V L y = V 0 y + ∑ t ∈ Finset.range L, M (i t) y := by
    intro y
    have := h.transpose.formula (k := 0) (m := L) (by omega) y
    simp only [zero_add, Finset.sum_neg_distrib] at this
    linarith
  have hsum : ∑ s ∈ Finset.range L, U L (i s) ≤ ∑ s ∈ Finset.range L, V L (j s) := by
    simp only [hU, hV, Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun s hs => ?_) (le_of_eq (Finset.sum_comm))
    have hs' : s ≤ L := (Finset.mem_range.mp hs).le
    exact h.init _ (h.mem_rows s hs') _ (h.mem_cols s hs')
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hL.ne') hsum
  have hs' : s ≤ L := (Finset.mem_range.mp hs).le
  exact ⟨i s, h.mem_rows s hs', j s, h.mem_cols s hs', hle⟩

/-- A row that is maximal somewhere in the block `[s, s + t]` is within `2ct` of the maximum at
its end. -/
theorem FpSys.row_elig (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {s t : ℕ} (hst : s + t ≤ L) (x : X)
    (hx : ∃ k, s ≤ k ∧ k ≤ s + t ∧ U k (i k) ≤ U k x) :
    U (s + t) (i (s + t)) - 2 * c * t ≤ U (s + t) x := by
  obtain ⟨k, hk1, hk2, hk⟩ := hx
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x (j 0))
  have hkm : k + (s + t - k) = s + t := by omega
  have h1 := abs_le.mp (h.abs_sub_le hc (k := k) (m := s + t - k) (by omega) x)
  have h2 := (h.max_sub_le hc (k := k) (m := s + t - k) (by omega)).2
  rw [hkm] at h1 h2
  have hm : ((s + t - k : ℕ) : ℝ) ≤ t := by exact_mod_cast (by omega : s + t - k ≤ t)
  nlinarith [mul_le_mul_of_nonneg_left hm hc0]

/-- A column that is minimal somewhere in the block `[s, s + t]` is within `2ct` of the
minimum at its end. -/
theorem FpSys.col_elig (h : FpSys M S T L U V i j) {c : ℝ} (hc : ∀ x y, |M x y| ≤ c)
    {s t : ℕ} (hst : s + t ≤ L) (y : Y)
    (hy : ∃ k, s ≤ k ∧ k ≤ s + t ∧ V k y ≤ V k (j k)) :
    V (s + t) y ≤ V (s + t) (j (s + t)) + 2 * c * t := by
  have hc' : ∀ y x, |(fun y x => -M x y) y x| ≤ c := fun y x => by
    simpa only [abs_neg] using hc x y
  obtain ⟨k, hk1, hk2, hk⟩ := hy
  have := h.transpose.row_elig hc' hst y ⟨k, hk1, hk2, neg_le_neg hk⟩
  linarith

/-- **Restriction**: the system shifted to start at period `s`, with `V` raised by the gap
`U s (i s) - V s (j s)`, is a vector system of horizon `t` on any rows `S' ⊆ S` and columns
`T' ⊆ T` that contain the choices of the periods `[s, s + t]`. -/
theorem FpSys.restrict (h : FpSys M S T L U V i j) {s t : ℕ} (hst : s + t ≤ L)
    {S' : Finset X} {T' : Finset Y} (hS : S' ⊆ S) (hT : T' ⊆ T)
    (hi : ∀ k ≤ t, i (s + k) ∈ S') (hj : ∀ k ≤ t, j (s + k) ∈ T') :
    FpSys M S' T' t (fun k => U (s + k)) (fun k y => V (s + k) y + (U s (i s) - V s (j s)))
      (fun k => i (s + k)) (fun k => j (s + k)) where
  mem_rows := hi
  mem_cols := hj
  max_rows k hk x hx := h.max_rows (s + k) (by omega) x (hS hx)
  min_cols k hk y hy := by
    have := h.min_cols (s + k) (by omega) y (hT hy)
    linarith
  step_rows k hk x := by
    rw [← add_assoc, h.step_rows (s + k) (by omega) x]
  step_cols k hk y := by
    rw [← add_assoc, h.step_cols (s + k) (by omega) y]
    ring
  init x hx y hy := by
    have h1 := h.max_rows s (by omega) x (hS hx)
    have h2 := h.min_cols s (by omega) y (hT hy)
    simp only [add_zero]
    linarith

/-- **Robinson's main lemma** (Robinson 1951): for every `ε > 0` there is a constant `C` such
that every vector system on at most `n` rows and columns (in total) satisfies
`max U L - min V L ≤ C + ε L`. By induction on `n`: with blocks of length `t`, if every row and
column is maximal (minimal) somewhere in the last block the gap is at most `4ct`; otherwise the
system restricted to the remaining rows (columns) is smaller and the block adds at most
`C₁ + (ε / 2) t ≤ ε t` to the gap. -/
theorem fp_main (M : X → Y → ℝ) {c : ℝ}
    (hc : ∀ x y, |M x y| ≤ c) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (S : Finset X) (T : Finset Y) (L : ℕ) (U : ℕ → X → ℝ) (V : ℕ → Y → ℝ)
      (i : ℕ → X) (j : ℕ → Y), S.card + T.card ≤ n → FpSys M S T L U V i j →
        U L (i L) - V L (j L) ≤ C + ε * L := by
  classical
  induction n generalizing ε with
  | zero =>
    refine ⟨0, fun S T L U V i j hcard h => ?_⟩
    have := Finset.card_pos.mpr ⟨_, h.mem_rows 0 (Nat.zero_le _)⟩
    omega
  | succ n ih =>
    obtain ⟨C₁, hC₁⟩ := ih (ε := ε / 2) (by positivity)
    set t : ℕ := ⌈2 * |C₁| / ε⌉₊ + 1 with ht_def
    have ht : C₁ ≤ ε / 2 * t := by
      have h1 := Nat.le_ceil (2 * |C₁| / ε)
      have h2 : (⌈2 * |C₁| / ε⌉₊ : ℝ) ≤ t := by rw [ht_def]; push_cast; linarith
      have h3 : ε / 2 * (2 * |C₁| / ε) = |C₁| := by field_simp
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ ε / 2)
      linarith [le_abs_self C₁]
    refine ⟨4 * c * t, fun S T L U V i j hcard h => ?_⟩
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (i 0) (j 0))
    suffices key : ∀ m ≤ L, U m (i m) - V m (j m) ≤ 4 * c * t + ε * m from key L le_rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro hm
    by_cases hmt : m ≤ t
    · have h1 := (h.max_sub_le hc (k := 0) (m := m) (by omega)).2
      have hc' : ∀ y x, |(fun y x => -M x y) y x| ≤ c := fun y x => by
        simpa only [abs_neg] using hc x y
      have h2 := (h.transpose.max_sub_le hc' (k := 0) (m := m) (by omega)).2
      have h3 := h.init _ (h.mem_rows 0 (Nat.zero_le _)) _ (h.mem_cols 0 (Nat.zero_le _))
      simp only [zero_add] at h1 h2
      have hmt' : (m : ℝ) ≤ t := by exact_mod_cast hmt
      nlinarith [mul_le_mul_of_nonneg_left hmt' hc0, mul_nonneg hε.le (Nat.cast_nonneg m),
        mul_nonneg hc0 (Nat.cast_nonneg t)]
    obtain ⟨s, rfl⟩ : ∃ s, m = s + t := ⟨m - t, by omega⟩
    have ihs := ihm s (by omega) (by omega)
    push_cast
    by_cases hall : (∀ x ∈ S, ∃ k, s ≤ k ∧ k ≤ s + t ∧ U k (i k) ≤ U k x) ∧
        (∀ y ∈ T, ∃ k, s ≤ k ∧ k ≤ s + t ∧ V k y ≤ V k (j k))
    · obtain ⟨x, hx, y, hy, hxy⟩ := (h.mono hm).exists_le
      have h1 := h.row_elig hc hm x (hall.1 x hx)
      have h2 := h.col_elig hc hm y (hall.2 y hy)
      nlinarith [mul_nonneg hε.le (Nat.cast_nonneg s), mul_nonneg hε.le (Nat.cast_nonneg t)]
    rw [not_and_or] at hall
    rcases hall with hr | hcol
    · push Not at hr
      obtain ⟨x, hx, hxk⟩ := hr
      have hsys := h.restrict (s := s) (t := t) (S' := S.erase x) (T' := T) hm
        (Finset.erase_subset _ _) subset_rfl
        (fun k hk => Finset.mem_erase.mpr ⟨fun he => by
          have := hxk (s + k) (by omega) (by omega)
          rw [he] at this
          exact lt_irrefl _ this, h.mem_rows _ (by omega)⟩)
        (fun k hk => h.mem_cols _ (by omega))
      have hcard' : (S.erase x).card + T.card ≤ n := by
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have := hC₁ _ _ _ _ _ _ _ hcard' hsys
      linarith
    · push Not at hcol
      obtain ⟨y, hy, hyk⟩ := hcol
      have hsys := h.restrict (s := s) (t := t) (S' := S) (T' := T.erase y) hm
        subset_rfl (Finset.erase_subset _ _)
        (fun k hk => h.mem_rows _ (by omega))
        (fun k hk => Finset.mem_erase.mpr ⟨fun he => by
          have := hyk (s + k) (by omega) (by omega)
          rw [he] at this
          exact lt_irrefl _ this, h.mem_cols _ (by omega)⟩)
      have hcard' : S.card + (T.erase y).card ≤ n := by
        rw [Finset.card_erase_of_mem hy]
        have := Finset.card_pos.mpr ⟨y, hy⟩
        omega
      have := hC₁ _ _ _ _ _ _ _ hcard' hsys
      linarith

/-! ### Fictitious play in a two-player zero-sum game -/

/-- Mixing two payoff comparisons: if `R x ≤ K y` for all `x`, `y`, then the `p`-average of `R`
is at most the `q`-average of `K` for all probability vectors `p`, `q`. -/
theorem fp_weighted {P Q : Type*} [Fintype P] [Fintype Q] {p : P → ℝ} {q : Q → ℝ}
    (hp : IsMixedStrategy p) (hq : IsMixedStrategy q) {R : P → ℝ} {K : Q → ℝ}
    (h : ∀ x y, R x ≤ K y) : ∑ x, p x * R x ≤ ∑ y, q y * K y := by
  calc ∑ x, p x * R x = ∑ x, ∑ y, p x * q y * R x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hq.2, mul_one]
    _ ≤ ∑ x, ∑ y, p x * q y * K y := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hp.1 x) (hq.1 y))
    _ = ∑ y, q y * K y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show ∑ x, p x * q y * K y = (∑ x, p x) * (q y * K y) by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring, hp.2, one_mul]

variable {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- Player 1's payoffs `u₁(x, y)` as a matrix (rows: player 1's actions, columns: player 2's). -/
def fpM (N : NormalForm (Fin 2) B) (x : B 0) (y : B 1) : ℝ :=
  N.payoff 0 (Fin.cons x (Fin.cons y finZeroElim))

omit [∀ i, DecidableEq (B i)] in
/-- Player 1's expected payoff `U₁(γ) = Σ_x Σ_y γ₁(x) γ₂(y) u₁(x, y)`. -/
theorem fp_expectedPayoff_zero (N : NormalForm (Fin 2) B) (γ : MixedProfile B) :
    expectedPayoff N γ 0 = ∑ x, ∑ y, (γ 0).1 x * (γ 1).1 y * fpM N x y := by
  rw [expectedPayoff, mixedPayoff_fin_two]
  rfl

omit [∀ i, DecidableEq (B i)] in
/-- Player 2's expected payoff in a zero-sum game: `U₂(γ) = -U₁(γ)`. -/
theorem fp_expectedPayoff_one (N : NormalForm (Fin 2) B)
    (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b) (γ : MixedProfile B) :
    expectedPayoff N γ 1 = -∑ x, ∑ y, (γ 0).1 x * (γ 1).1 y * fpM N x y := by
  rw [expectedPayoff, mixedPayoff_fin_two]
  simp only [hzs, fpM, mixedVals, mul_neg, Finset.sum_neg_distrib]

/-- Player 1's payoff from the pure deviation `x`: `Σ_y γ₂(y) u₁(x, y)`. -/
theorem fp_dev_zero (N : NormalForm (Fin 2) B) (γ : MixedProfile B) (x : B 0) :
    expectedPayoff N (update γ 0 (degenerate x)) 0 = ∑ y, (γ 1).1 y * fpM N x y := by
  rw [fp_expectedPayoff_zero, Finset.sum_comm]
  simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide), degenerate_val,
    pureMixed, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Player 2's payoff from the pure deviation `y` in a zero-sum game: `-Σ_x γ₁(x) u₁(x, y)`. -/
theorem fp_dev_one (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (γ : MixedProfile B) (y : B 1) :
    expectedPayoff N (update γ 1 (degenerate y)) 1 = -∑ x, (γ 0).1 x * fpM N x y := by
  rw [fp_expectedPayoff_one N hzs]
  simp only [update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide), degenerate_val,
    pureMixed, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Player 1's cumulative payoffs `U k x = Σ_{s<k} u₁(x, a^s_2)` against player 2's past play. -/
noncomputable def fpRow (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (k : ℕ) (x : B 0) : ℝ :=
  ∑ s ∈ Finset.range k, fpM N x (a s 1)

/-- Player 1's cumulative payoffs `V k y = Σ_{s<k} u₁(a^s_1, y)` when player 2 plays `y`
against player 1's past play. -/
noncomputable def fpCol (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (k : ℕ) (y : B 1) : ℝ :=
  ∑ s ∈ Finset.range k, fpM N (a s 0) y

/-- Against player 2's empirical frequencies, row `x` earns `U (n + 1) x / (n + 1)`. -/
theorem fp_emp_row (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (n : ℕ) (x : B 0) :
    ∑ y, (empiricalProfile a n 1).1 y * fpM N x y = fpRow N a (n + 1) x / ((n : ℝ) + 1) := by
  rw [fpRow, ← Finset.sum_fiberwise (Finset.range (n + 1)) (fun s => a s 1)
    (fun s => fpM N x (a s 1)), Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => fpM N x y)
    (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, nsmul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

/-- Against player 1's empirical frequencies, column `y` gives `V (n + 1) y / (n + 1)`. -/
theorem fp_emp_col (N : NormalForm (Fin 2) B) (a : ℕ → Profile B) (n : ℕ) (y : B 1) :
    ∑ x, (empiricalProfile a n 0).1 x * fpM N x y = fpCol N a (n + 1) y / ((n : ℝ) + 1) := by
  rw [fpCol, ← Finset.sum_fiberwise (Finset.range (n + 1)) (fun s => a s 0)
    (fun s => fpM N (a s 0) y), Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => fpM N x y)
    (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, nsmul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

/-- A fictitious play of a zero-sum game is a vector system (of every horizon) on all rows and
columns, with `U = fpRow` and `V = fpCol`. -/
theorem fp_isFpSys (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (a : ℕ → Profile B) (hfp : IsFictitiousPlay N a) (L : ℕ) :
    FpSys (fpM N) Finset.univ Finset.univ L (fpRow N a) (fpCol N a) (fun k => a k 0)
      (fun k => a k 1) where
  mem_rows _ _ := Finset.mem_univ _
  mem_cols _ _ := Finset.mem_univ _
  max_rows k _ x _ := by
    cases k with
    | zero => simp [fpRow]
    | succ n =>
      have h := hfp n 0 x
      rw [fp_dev_zero, fp_dev_zero, fp_emp_row, fp_emp_row] at h
      exact (div_le_div_iff_of_pos_right (by positivity)).mp h
  min_cols k _ y _ := by
    cases k with
    | zero => simp [fpCol]
    | succ n =>
      have h := hfp n 1 y
      rw [fp_dev_one N hzs, fp_dev_one N hzs, fp_emp_col, fp_emp_col, neg_le_neg_iff] at h
      exact (div_le_div_iff_of_pos_right (by positivity)).mp h
  step_rows _ _ _ := Finset.sum_range_succ _ _
  step_cols _ _ _ := Finset.sum_range_succ _ _
  init _ _ _ _ := by simp [fpRow, fpCol]

/-- The gap of fictitious play: for every `ε > 0` there is `C` with
`max_x U L x - min_y V L y ≤ C + ε L` for all `L` (from Robinson's main lemma `fp_main`). -/
theorem fp_gap (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (a : ℕ → Profile B) (hfp : IsFictitiousPlay N a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ L : ℕ, fpRow N a L (a L 0) - fpCol N a L (a L 1) ≤ C + ε * L := by
  have hc : ∀ x y, |fpM N x y| ≤ ∑ x', ∑ y', |fpM N x' y'| := fun x y =>
    (Finset.single_le_sum (f := fun y' => |fpM N x y'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun x' => ∑ y', |fpM N x' y'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  obtain ⟨C, hC⟩ := fp_main (fpM N) hc (Fintype.card (B 0) + Fintype.card (B 1)) hε
  exact ⟨C, fun L => hC _ _ L _ _ _ _ (by simp) (fp_isFpSys N hzs a hfp L)⟩

/-- At a cluster point `β` of the empirical frequencies of a fictitious play of a zero-sum game,
every pure action of player 1 earns at most what every pure action of player 2 concedes:
`U₁(x, β₂) ≤ U₁(β₁, y)`. -/
theorem fp_clusterPt_le (N : NormalForm (Fin 2) B) (hzs : ∀ b, N.payoff 1 b = -N.payoff 0 b)
    (a : ℕ → Profile B) (hfp : IsFictitiousPlay N a) (β : MixedProfile B)
    (hβ : MapClusterPt β atTop (empiricalProfile a)) (x : B 0) (y : B 1) :
    ∑ y', (β 1).1 y' * fpM N x y' ≤ ∑ x', (β 0).1 x' * fpM N x' y := by
  set f : MixedProfile B → ℝ :=
    fun γ => ∑ y', (γ 1).1 y' * fpM N x y' - ∑ x', (γ 0).1 x' * fpM N x' y with hf
  have hc1 : ∀ i (z : B i), Continuous fun γ : MixedProfile B => (γ i).1 z := fun i z =>
    (continuous_apply z).comp (continuous_subtype_val.comp (continuous_apply i))
  have hcont : Continuous f :=
    (continuous_finsetSum _ fun y' _ => (hc1 1 y').mul continuous_const).sub
      (continuous_finsetSum _ fun x' _ => (hc1 0 x').mul continuous_const)
  suffices hβ0 : f β ≤ 0 by
    simp only [hf] at hβ0
    linarith
  by_contra hpos
  push Not at hpos
  obtain ⟨C, hC⟩ := fp_gap N hzs a hfp (ε := f β / 4) (by positivity)
  have hev : ∀ᶠ n in atTop, f (empiricalProfile a n) ≤ f β / 2 := by
    filter_upwards [eventually_ge_atTop ⌈C / (f β / 4)⌉₊] with n hn
    have h1 := hC (n + 1)
    have hsys := fp_isFpSys N hzs a hfp (n + 1)
    have hrow := hsys.max_rows (n + 1) le_rfl x (Finset.mem_univ x)
    have hcol := hsys.min_cols (n + 1) le_rfl y (Finset.mem_univ y)
    have hfe : f (empiricalProfile a n) =
        (fpRow N a (n + 1) x - fpCol N a (n + 1) y) / ((n : ℝ) + 1) := by
      simp only [hf, fp_emp_row, fp_emp_col]
      ring
    have hn' : C / (f β / 4) ≤ (n : ℝ) + 1 := by
      have h2 := Nat.le_ceil (C / (f β / 4))
      have h3 : (⌈C / (f β / 4)⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ (by positivity)] at hn'
    rw [hfe, div_le_iff₀ (by positivity)]
    push_cast at h1
    nlinarith
  have hfreq := hβ.frequently (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)))
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith

/-- **Robinson's theorem** (O&R, Notes, p. 52; Robinson 1951): in a finite two-player zero-sum
game every cluster point of the empirical frequencies of a fictitious play is a mixed strategy
Nash equilibrium. -/
theorem robinson_theorem {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (N : NormalForm (Fin 2) B) : RobinsonTheorem N := by
  intro hzs a hfp β hβ
  have key := fp_clusterPt_le N hzs a hfp β hβ
  rw [isMixedNE_iff_update]
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> intro β'
  · rw [fp_expectedPayoff_zero, fp_expectedPayoff_zero]
    simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    have h := fp_weighted β'.2 (β 1).2 (R := fun x => ∑ y, (β 1).1 y * fpM N x y)
      (K := fun y => ∑ x, (β 0).1 x * fpM N x y) key
    convert h using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  · rw [fp_expectedPayoff_one N hzs, fp_expectedPayoff_one N hzs, neg_le_neg_iff]
    simp only [update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    have h := fp_weighted (β 0).2 β'.2 (R := fun x => ∑ y, (β 1).1 y * fpM N x y)
      (K := fun y => ∑ x, (β 0).1 x * fpM N x y) key
    convert h using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Claim** (O&R, Notes, p. 52; Robinson 1951). In a finite two-player zero-sum game every
cluster point of the empirical frequencies of a fictitious play is a mixed strategy Nash
equilibrium (`robinson_theorem`). -/
theorem claim_3_notes_c {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (N : NormalForm (Fin 2) B) : RobinsonTheorem N :=
  robinson_theorem N

end OR.MixedCorrelatedEvolutionary
