/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.FishburnRubinstein
import PreferenceProperties.GeneralContinuousRepresentation

/-!
# The Fishburn-Rubinstein representation theorem (O&R §7.2, claim 7.2.f, p. 119)

Osborne and Rubinstein, *A Course in Game Theory*, §7.2 (p. 119), cite Fishburn and Rubinstein
(1982): under C1-C4 (with full stationarity, see `IsFullyStationary` in
`ORBargainingGames.FishburnRubinstein`) for every `δ ∈ (0, 1)` there is a continuous `u ≥ 0`
such that `δᵗ u(x)` (with `D ↦ 0`) represents `≿` on `(X × T) ∪ {D}`.

## Main result

* `exists_isDiscountedRepD_of_isFullyStationary`: `X` compact, connected, separable and first
  countable, `≿` satisfying C1-C4 and full stationarity, `0 < δ < 1`: there is a continuous
  `u : X → ℝ`, `u ≥ 0`, with `IsDiscountedRepD δ u ≿`.

## Proof

* A continuous `w` represents the period-`0` preference (Debreu's theorem, Kreps
  `continuous_represents_of_continuous_connected`; `IsBargainingPref.exists_time_zero_utility`).
* *Fundamental domain* (`IsBargainingPref.exists_isDiscountedRepD_of_fundamental`): given `p`, `q`
  with `(q, 0) ∼ (p, 1)` and `(q, k) ≻ D` for all `k`, and such that every agreement `(y, 0) ≻ D`
  is indifferent, after delays, to some `(z, k)` with `w q ≤ w z ≤ w p`, the value
  `δᵏ ℓ(w z) / δʲ` (`ℓ = frLevel`, affine from `[w q, w p]` onto `[δ, 1]`) is well defined and
  represents `≿` (`IsBargainingPref.pref_iff_frLevel` on the fundamental domain).
* Continuity (`IsBargainingPref.continuous_of_isDiscountedRepD`): a representation whose
  values fill `(0, ∞)` up to powers of `δ` has an interval as image (by connectedness and C4), so
  its strict upper and lower sets are the open strict contour sets of the period-`0` preference.
* Two cases: `D ∼ (x_min, 0)` (`p` the best point, `q` its delayed equivalent; agreements are
  pushed back into the domain), and `D` strictly worst (`q` the worst point, `p` with
  `(p, 1) ∼ (q, 0)`; agreements are delayed into the domain; if no such `p` exists,
  `u = w + c`). Delays eventually push agreements below any agreement `≻ D`
  (`IsBargainingPref.not_strict_of_forall_pref`, sequential compactness and C4).

## Departures

* Topological hypotheses: `[CompactSpace X] [ConnectedSpace X] [SeparableSpace X]
  [FirstCountableTopology X]` (every compact connected subset of a Euclidean space qualifies);
  first countability turns C4 into closedness on `X` and `X × X`.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames Filter Topology

variable {X : Type*} {r : Option (X × ℕ) → Option (X × ℕ) → Prop}

/-- Full stationarity shifts indifference: `(x, t) ∼ (y, s)` gives `(x, t + k) ∼ (y, s + k)`. -/
theorem IsFullyStationary.indifferent_shift (h : IsFullyStationary r) {x y : X} {t s : ℕ}
    (hi : Indifferent r (some (x, t)) (some (y, s))) (k : ℕ) :
    Indifferent r (some (x, t + k)) (some (y, s + k)) :=
  ⟨(h.shift x y t s k).mp hi.1, (h.shift y x s t k).mp hi.2⟩

/-- The affine level map `ℓ(a) = δ + (1 - δ) (a - lo) / (hi - lo)`, sending `[lo, hi]` onto
`[δ, 1]` (the fundamental domain of the Fishburn-Rubinstein construction, O&R §7.2, p. 119). -/
noncomputable def frLevel (δ lo hi a : ℝ) : ℝ := δ + (1 - δ) * ((a - lo) / (hi - lo))

/-- `ℓ(lo) = δ`. -/
theorem frLevel_lo (δ lo hi : ℝ) : frLevel δ lo hi lo = δ := by
  simp [frLevel]

/-- `ℓ(hi) = 1`. -/
theorem frLevel_hi (δ : ℝ) {lo hi : ℝ} (h : lo < hi) : frLevel δ lo hi hi = 1 := by
  rw [frLevel, div_self (sub_pos.2 h).ne']
  ring

/-- `ℓ` is strictly increasing when `δ < 1` and `lo < hi`. -/
theorem frLevel_le_frLevel_iff {δ lo hi : ℝ} (hδ1 : δ < 1) (h : lo < hi) (a b : ℝ) :
    frLevel δ lo hi a ≤ frLevel δ lo hi b ↔ a ≤ b := by
  have hd : 0 < hi - lo := sub_pos.2 h
  have hc : 0 < (1 - δ) / (hi - lo) := div_pos (sub_pos.2 hδ1) hd
  have he : frLevel δ lo hi b - frLevel δ lo hi a = (1 - δ) / (hi - lo) * (b - a) := by
    unfold frLevel
    field_simp
    ring
  constructor
  · intro hab
    by_contra hne
    have : (1 - δ) / (hi - lo) * (b - a) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
    linarith
  · intro hab
    have : 0 ≤ (1 - δ) / (hi - lo) * (b - a) := mul_nonneg hc.le (by linarith)
    linarith

/-- `ℓ` inverts the affine map `s ↦ lo + (s - δ) / (1 - δ) (hi - lo)`. -/
theorem frLevel_inv {δ lo hi : ℝ} (hδ1 : δ < 1) (h : lo < hi) (s : ℝ) :
    frLevel δ lo hi (lo + (s - δ) / (1 - δ) * (hi - lo)) = s := by
  have hd : hi - lo ≠ 0 := (sub_pos.2 h).ne'
  have h1 : 1 - δ ≠ 0 := (sub_pos.2 hδ1).ne'
  unfold frLevel
  field_simp
  ring

/-- Every `c > 0` is, up to powers of `δ ∈ (0, 1)`, a value in `[δ, 1]`:
`δʲ c = δᵏ s` with `δ ≤ s ≤ 1`. -/
theorem exists_pow_mul_eq_pow_mul {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ (j k : ℕ) (s : ℝ), δ ≤ s ∧ s ≤ 1 ∧ δ ^ j * c = δ ^ k * s := by
  classical
  by_cases hc1 : c ≤ 1
  · have hex : ∃ n : ℕ, δ ^ n < c := exists_pow_lt_of_lt_one hc hδ1
    have hn : δ ^ Nat.find hex < c := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, pow_zero] at hn
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm' : c ≤ δ ^ m := not_lt.1 (Nat.find_min hex (by omega))
    rw [hm, pow_succ] at hn
    have hpm : 0 < δ ^ m := pow_pos hδ0 m
    refine ⟨0, m, c / δ ^ m, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hpm]
      linarith
    · rw [div_le_one hpm]
      exact hm'
    · field_simp
  · replace hc1 := not_le.1 hc1
    have hex : ∃ n : ℕ, δ ^ n * c ≤ 1 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hc) hδ1
      have := mul_lt_mul_of_pos_right hn hc
      rw [inv_mul_cancel₀ hc.ne'] at this
      exact ⟨n, this.le⟩
    have hn : δ ^ Nat.find hex * c ≤ 1 := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, pow_zero, one_mul] at hn
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm' : 1 < δ ^ m * c := not_le.1 (Nat.find_min hex (by omega))
    rw [hm] at hn
    refine ⟨m + 1, 0, δ ^ (m + 1) * c, ?_, hn, by ring⟩
    rw [pow_succ]
    nlinarith

variable [TopologicalSpace X]

/-- Delays eventually push an agreement below any agreement `(p, 0) ≻ D`: if `(y, n) ≿ (p, 0)`
for every `n` (and the delays of `y` stay above some `(b, 0)`), then `(p, 0) ⊁ D`. Sequential
compactness and C4 (O&R §7.2, p. 119). -/
theorem IsBargainingPref.not_strict_of_forall_pref [CompactSpace X] [FirstCountableTopology X]
    [PreconnectedSpace X] (hb : IsBargainingPref r) (hfs : IsFullyStationary r) {y p b : X}
    (h : ∀ n, r (some (y, n)) (some (p, 0))) (hlow : ∀ n, r (some (y, n)) (some (b, 0))) :
    ¬Strict r (some (p, 0)) none := by
  intro hp
  have hex : ∀ n : ℕ, ∃ z, Indifferent r (some (z, 0)) (some (y, n)) := fun n =>
    hb.exists_indifferent_of_between (by simpa using hb.pref_add y 0 n) (hlow n)
  choose s hs using hex
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq s
  have hstep : ∀ n, r (some ((s ∘ φ) n, 1)) (some ((s ∘ φ) (n + 1), 0)) := by
    intro n
    have h1 := hfs.indifferent_shift (hs (φ n)) 1
    rw [zero_add] at h1
    have h2 : r (some (y, φ n + 1)) (some (y, φ (n + 1))) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hφ (Nat.lt_succ_self n))
      rw [hd]
      exact hb.pref_add y _ d
    exact hb.isPreference.trans _ _ _ h1.1 (hb.isPreference.trans _ _ _ h2 (hs (φ (n + 1))).2)
  have hx1 : r (some (x, 1)) (some (x, 0)) :=
    hb.continuous (s ∘ φ) (fun n => (s ∘ φ) (n + 1)) x x 1 0 hlim
      (hlim.comp (tendsto_add_atTop_nat 1)) hstep
  have hx0 : r (some (x, 0)) (some (p, 0)) :=
    hb.isSeqClosed_pref_left p 0 0
      (fun n => hb.isPreference.trans _ _ _ (hs (φ n)).1 (h (φ n))) hlim
  have hxD : Strict r (some (x, 0)) none := hb.isPreference.strict_of_pref_of_strict hx0 hp
  exact (hb.time_valuable_strict x 0 hxD).2 hx1

/-- The ends of a fundamental domain are strictly ranked: if `w` represents the period-`0`
preference, `(q, 0) ∼ (p, 1)` and `(q, 0) ≻ D`, then `w q < w p` (C2). -/
theorem IsBargainingPref.lt_of_fundamental (hb : IsBargainingPref r) {w : X → ℝ}
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {p q : X}
    (hpq : Indifferent r (some (q, 0)) (some (p, 1))) (hq0 : Strict r (some (q, 0)) none) :
    w q < w p := by
  have hpD : Strict r (some (p, 0)) none := hb.isPreference.strict_of_pref_of_strict
    (hb.isPreference.trans _ _ _ (hb.time_valuable p 0) hpq.2) hq0
  have h1 : Strict r (some (p, 0)) (some (q, 0)) :=
    hb.isPreference.strict_of_strict_of_pref (hb.time_valuable_strict p 0 hpD) hpq.2
  exact not_le.1 (fun h => h1.2 ((hw _ _).2 h))

/-- On a fundamental domain `w q ≤ w z ≤ w p` (with `(q, 0) ∼ (p, 1)` and `(q, 0) ≻ D`), full
stationarity makes `δᵏ ℓ(w z)` represent the agreements: `(z, k) ≿ (z', k')` iff
`δᵏ' ℓ(w z') ≤ δᵏ ℓ(w z)` (`ℓ = frLevel`; O&R §7.2, p. 119). -/
theorem IsBargainingPref.pref_iff_frLevel (hb : IsBargainingPref r) (hfs : IsFullyStationary r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ}
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {p q : X}
    (hpq : Indifferent r (some (q, 0)) (some (p, 1))) (hq0 : Strict r (some (q, 0)) none)
    {z z' : X} (hz1 : w q ≤ w z) (hz2 : w z ≤ w p) (hz1' : w q ≤ w z') (hz2' : w z' ≤ w p)
    (k k' : ℕ) :
    r (some (z, k)) (some (z', k')) ↔
      δ ^ k' * frLevel δ (w q) (w p) (w z') ≤ δ ^ k * frLevel δ (w q) (w p) (w z) := by
  have tr := hb.isPreference.trans
  have hlt := hb.lt_of_fundamental hw hpq hq0
  have hLle := frLevel_le_frLevel_iff hδ1 hlt
  have hlo := frLevel_lo δ (w q) (w p)
  have hhi := frLevel_hi δ hlt
  have hLlo : ∀ {a : X}, w q ≤ w a → δ ≤ frLevel δ (w q) (w p) (w a) := fun ha =>
    hlo.symm.le.trans ((hLle _ _).2 ha)
  have hLhi : ∀ {a : X}, w a ≤ w p → frLevel δ (w q) (w p) (w a) ≤ 1 := fun ha =>
    ((hLle _ _).2 ha).trans hhi.le
  -- (b) `(a, 0) ≿ (b, d + 1)` on the domain
  have hB : ∀ {a b : X}, w q ≤ w a → w b ≤ w p → ∀ d : ℕ, r (some (a, 0)) (some (b, d + 1)) := by
    intro a b ha hb' d
    have h2 : r (some (p, 1)) (some (b, 1)) := (hb.stationary_same p b 1).2 ((hw _ _).2 hb')
    have h3 : r (some (b, 1)) (some (b, d + 1)) := by
      have := hb.pref_add b 1 d
      rwa [add_comm 1 d] at this
    exact tr _ _ _ ((hw _ _).2 ha) (tr _ _ _ hpq.1 (tr _ _ _ h2 h3))
  -- (c) `(a, e + 2) ≺ (b, 0)` on the domain
  have hC2 : ∀ {a b : X}, w a ≤ w p → w q ≤ w b → ∀ e : ℕ,
      ¬r (some (a, e + 1 + 1)) (some (b, 0)) := by
    intro a b ha hb' e h
    have h1 : r (some (p, e + 1 + 1)) (some (a, e + 1 + 1)) :=
      (hb.stationary_same p a _).2 ((hw _ _).2 ha)
    have h2 : r (some (q, e + 1)) (some (p, e + 1 + 1)) := by
      have := (hfs.indifferent_shift hpq (e + 1)).1
      rwa [zero_add, add_comm 1 (e + 1)] at this
    have h4 : Strict r (some (q, 0)) (some (q, e + 1)) := by
      have h0 := hb.time_valuable_strict q 0 hq0
      rw [zero_add] at h0
      have h5 := hb.pref_add q 1 e
      rw [add_comm 1 e] at h5
      exact hb.isPreference.strict_of_strict_of_pref h0 h5
    exact h4.2 (tr _ _ _ h2 (tr _ _ _ h1 (tr _ _ _ h ((hw _ _).2 hb'))))
  -- (c) `(a, 1) ≿ (b, 0)` iff `ℓ(w b) ≤ δ ℓ(w a)` on the domain
  have hC1 : ∀ {a b : X}, w q ≤ w a → w a ≤ w p → w q ≤ w b → w b ≤ w p →
      (r (some (a, 1)) (some (b, 0)) ↔
        frLevel δ (w q) (w p) (w b) ≤ δ * frLevel δ (w q) (w p) (w a)) := by
    intro a b ha1 ha2 hb1 hb2
    constructor
    · intro h
      have h1 : r (some (q, 0)) (some (b, 0)) :=
        tr _ _ _ hpq.1 (tr _ _ _ ((hb.stationary_same p a 1).2 ((hw _ _).2 ha2)) h)
      have h2 : r (some (a, 1)) (some (p, 1)) := tr _ _ _ h (tr _ _ _ ((hw _ _).2 hb1) hpq.1)
      have e1 : w b ≤ w q := (hw _ _).1 h1
      have e2 : w p ≤ w a := (hw _ _).1 ((hb.stationary_same a p 1).1 h2)
      rw [le_antisymm e1 hb1, le_antisymm ha2 e2, hlo, hhi, mul_one]
    · intro h
      have hLb := hLlo hb1
      have hLa := hLhi ha2
      have e1 : frLevel δ (w q) (w p) (w b) ≤ frLevel δ (w q) (w p) (w q) := by
        rw [hlo]
        nlinarith
      have e2 : frLevel δ (w q) (w p) (w p) ≤ frLevel δ (w q) (w p) (w a) := by
        rw [hhi]
        nlinarith
      rw [hLle] at e1 e2
      exact tr _ _ _ ((hb.stationary_same a p 1).2 ((hw _ _).2 e2)) (tr _ _ _ hpq.2 ((hw _ _).2 e1))
  have hLz := hLlo hz1
  have hLz' := hLlo hz1'
  have hLz2 := hLhi hz2
  have hLz2' := hLhi hz2'
  rcases le_total k k' with hkk | hkk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
    have hs := hfs.shift z z' 0 d k
    rw [zero_add, add_comm d k] at hs
    rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 k)]
    cases d with
    | zero => rw [pow_zero, one_mul, hw, hLle]
    | succ d =>
      refine iff_of_true (hB hz1 hz2' d) ?_
      have hd : δ ^ (d + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (Nat.succ_ne_zero d)
      have hd0 : 0 < δ ^ (d + 1) := pow_pos hδ0 _
      nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
    have hs := hfs.shift z z' d 0 k'
    rw [zero_add, add_comm d k'] at hs
    rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 k')]
    cases d with
    | zero => rw [pow_zero, one_mul, hw, hLle]
    | succ d =>
      cases d with
      | zero => rw [zero_add, pow_one]; exact hC1 hz1 hz2 hz1' hz2'
      | succ e =>
        refine iff_of_false (hC2 hz2 hz1' e) ?_
        have hd : δ ^ (e + 1 + 1) ≤ δ ^ 2 :=
          pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
        have hd0 : 0 < δ ^ (e + 1 + 1) := pow_pos hδ0 _
        have h2 : δ ^ 2 < δ := by nlinarith
        nlinarith

/-- A representation `δᵗ u(x)` (with `D ↦ 0`, `u ≥ 0`) whose values fill `(0, ∞)` up to powers
of `δ` (`δʲ c = δᵏ u z`) is continuous when `X` is preconnected and sequential: its image is an
interval (connectedness and C4), so `{u > c}` and `{u < c}` are open strict contour sets of the
period-`0` preference (O&R §7.2, p. 119). -/
theorem IsBargainingPref.continuous_of_isDiscountedRepD [PreconnectedSpace X]
    [SequentialSpace X] (hb : IsBargainingPref r) {δ : ℝ} (hδ0 : 0 < δ) {u : X → ℝ}
    (hu : IsDiscountedRepD δ u r) (hu0 : ∀ x, 0 ≤ u x)
    (hfill : ∀ c, 0 < c → ∃ (z : X) (j k : ℕ), δ ^ j * c = δ ^ k * u z) : Continuous u := by
  have hval : ∀ c a b, u a ≤ c → c ≤ u b → ∃ y, u y = c := by
    intro c a b hac hcb
    rcases ((hu0 a).trans hac).eq_or_lt with h0 | hpos
    · exact ⟨a, le_antisymm hac (h0 ▸ hu0 a)⟩
    · obtain ⟨z, j, k, hz⟩ := hfill c hpos
      have hpj : 0 < δ ^ j := pow_pos hδ0 j
      have h1 : r (some (b, j)) (some (z, k)) := by
        rw [hu, discVal_some, discVal_some, ← hz]
        exact mul_le_mul_of_nonneg_left hcb hpj.le
      have h2 : r (some (z, k)) (some (a, j)) := by
        rw [hu, discVal_some, discVal_some, ← hz]
        exact mul_le_mul_of_nonneg_left hac hpj.le
      obtain ⟨y, hy⟩ := hb.exists_indifferent_of_between h1 h2
      have e1 := (hu _ _).1 hy.1
      have e2 := (hu _ _).1 hy.2
      rw [discVal_some, discVal_some] at e1 e2
      exact ⟨y, mul_left_cancel₀ hpj.ne' (by linarith)⟩
  rw [OrderTopology.continuous_iff]
  intro c
  constructor
  · by_cases h1 : ∃ a, u a ≤ c
    · by_cases h2 : ∃ b, c ≤ u b
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb'⟩ := h2
        obtain ⟨y, rfl⟩ := hval c a b ha hb'
        have he : u ⁻¹' Set.Ioi (u y) = {x | r (some (y, 0)) (some (x, 0))}ᶜ := by
          ext x
          change u y < u x ↔ ¬r (some (y, 0)) (some (x, 0))
          rw [hu, discVal_some, discVal_some, pow_zero, one_mul, one_mul, not_le]
        rw [he]
        exact (hb.isClosed_pref_right y 0 0).isOpen_compl
      · have he : u ⁻¹' Set.Ioi c = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
          exact le_of_not_ge (fun h => h2 ⟨x, h⟩)
        rw [he]
        exact isOpen_empty
    · have he : u ⁻¹' Set.Ioi c = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact lt_of_not_ge (fun h => h1 ⟨x, h⟩)
      rw [he]
      exact isOpen_univ
  · by_cases h1 : ∃ a, c ≤ u a
    · by_cases h2 : ∃ b, u b ≤ c
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb'⟩ := h2
        obtain ⟨y, rfl⟩ := hval c b a hb' ha
        have he : u ⁻¹' Set.Iio (u y) = {x | r (some (x, 0)) (some (y, 0))}ᶜ := by
          ext x
          change u x < u y ↔ ¬r (some (x, 0)) (some (y, 0))
          rw [hu, discVal_some, discVal_some, pow_zero, one_mul, one_mul, not_le]
        rw [he]
        exact (hb.isClosed_pref_left y 0 0).isOpen_compl
      · have he : u ⁻¹' Set.Iio c = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
          exact le_of_not_ge (fun h => h2 ⟨x, h⟩)
        rw [he]
        exact isOpen_empty
    · have he : u ⁻¹' Set.Iio c = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
        exact lt_of_not_ge (fun h => h1 ⟨x, h⟩)
      rw [he]
      exact isOpen_univ


/-- **Fundamental-domain construction** (O&R §7.2, p. 119). Let `w` (continuous) represent the
period-`0` preference, `(q, 0) ∼ (p, 1)`, `(q, k) ≻ D` for all `k`, and suppose every agreement
`(y, 0) ≻ D` is indifferent, after delays, to an agreement `(z, k)` of the fundamental domain
`w q ≤ w z ≤ w p`: `(y, j) ∼ (z, k)`. Then `u(y) = δᵏ ℓ(w z) / δʲ` (`0` if `(y, 0) ∼ D`) is
continuous, nonnegative, and `δᵗ u(x)` (`D ↦ 0`) represents `≿`. -/
theorem IsBargainingPref.exists_isDiscountedRepD_of_fundamental [PreconnectedSpace X]
    [SequentialSpace X] (hb : IsBargainingPref r) (hfs : IsFullyStationary r) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ} (hwc : Continuous w)
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {p q : X}
    (hpq : Indifferent r (some (q, 0)) (some (p, 1))) (hq : ∀ k, Strict r (some (q, k)) none)
    (hdec : ∀ y, Strict r (some (y, 0)) none → ∃ (z : X) (j k : ℕ), w q ≤ w z ∧ w z ≤ w p ∧
      Indifferent r (some (y, j)) (some (z, k))) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  have tr := hb.isPreference.trans
  have hq0 := hq 0
  have hlt := hb.lt_of_fundamental hw hpq hq0
  have hkey := @IsBargainingPref.pref_iff_frLevel X r _ hb hfs δ hδ0 hδ1 w hw p q hpq hq0
  have hLlo : ∀ {a : X}, w q ≤ w a → δ ≤ frLevel δ (w q) (w p) (w a) := fun ha =>
    (frLevel_lo δ (w q) (w p)).symm.le.trans ((frLevel_le_frLevel_iff hδ1 hlt _ _).2 ha)
  -- decomposed agreements are strictly better than `D` at every date
  have hstrict : ∀ (y z : X) (j k : ℕ), w q ≤ w z → Indifferent r (some (y, j)) (some (z, k)) →
      ∀ t, Strict r (some (y, t)) none := by
    intro y z j k hz hi t
    have h1 : r (some (y, t)) (some (y, j + t)) := by
      have := hb.pref_add y t j
      rwa [add_comm t j] at this
    have h3 : r (some (z, k + t)) (some (q, k + t)) := (hb.stationary_same z q _).2 ((hw _ _).2 hz)
    exact hb.isPreference.strict_of_pref_of_strict
      (tr _ _ _ h1 (tr _ _ _ (hfs.indifferent_shift hi t).1 h3)) (hq (k + t))
  -- the construction
  have hex : ∀ y, ∃ c : ℝ, (∃ (z : X) (j k : ℕ), w q ≤ w z ∧ w z ≤ w p ∧
      Indifferent r (some (y, j)) (some (z, k)) ∧
        c * δ ^ j = δ ^ k * frLevel δ (w q) (w p) (w z)) ∨
      (¬Strict r (some (y, 0)) none ∧ c = 0) := by
    intro y
    by_cases hy : Strict r (some (y, 0)) none
    · obtain ⟨z, j, k, h1, h2, h3⟩ := hdec y hy
      exact ⟨δ ^ k * frLevel δ (w q) (w p) (w z) / δ ^ j,
        Or.inl ⟨z, j, k, h1, h2, h3, div_mul_cancel₀ _ (pow_ne_zero _ hδ0.ne')⟩⟩
    · exact ⟨0, Or.inr ⟨hy, rfl⟩⟩
  choose u hu using hex
  -- the value does not depend on the decomposition
  have hval : ∀ (y z : X) (j k : ℕ), w q ≤ w z → w z ≤ w p →
      Indifferent r (some (y, j)) (some (z, k)) →
        u y * δ ^ j = δ ^ k * frLevel δ (w q) (w p) (w z) := by
    intro y z j k hz1 hz2 hi
    rcases hu y with ⟨z', j', k', hz1', hz2', hi', he⟩ | ⟨hns, -⟩
    · have hA : Indifferent r (some (z, k + j')) (some (z', k' + j)) := by
        have a1 := hfs.indifferent_shift (IsPreference.indifferent_symm hi) j'
        have a2 := hfs.indifferent_shift hi' j
        rw [add_comm j' j] at a2
        exact hb.isPreference.indifferent_trans a1 a2
      have e1 := (hkey hz1 hz2 hz1' hz2' _ _).1 hA.1
      have e2 := (hkey hz1' hz2' hz1 hz2 _ _).1 hA.2
      have heq := le_antisymm e1 e2
      apply mul_right_cancel₀ (pow_ne_zero j' hδ0.ne')
      calc u y * δ ^ j * δ ^ j' = (u y * δ ^ j') * δ ^ j := by ring
        _ = δ ^ k' * frLevel δ (w q) (w p) (w z') * δ ^ j := by rw [he]
        _ = δ ^ (k' + j) * frLevel δ (w q) (w p) (w z') := by ring
        _ = δ ^ (k + j') * frLevel δ (w q) (w p) (w z) := heq
        _ = δ ^ k * frLevel δ (w q) (w p) (w z) * δ ^ j' := by ring
    · exact absurd (hstrict y z j k hz1 hi 0) hns
  have hpos : ∀ y, Strict r (some (y, 0)) none → 0 < u y := by
    intro y hy
    rcases hu y with ⟨z, j, k, hz1, -, -, he⟩ | ⟨hns, -⟩
    · have hL := hLlo hz1
      have hj := pow_pos hδ0 j
      have hk := pow_pos hδ0 k
      by_contra hn
      have : u y * δ ^ j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hj.le
      nlinarith
    · exact absurd hy hns
  have hzero : ∀ y, ¬Strict r (some (y, 0)) none → u y = 0 := by
    intro y hy
    rcases hu y with ⟨z, j, k, hz1, -, hi, -⟩ | ⟨-, h0⟩
    · exact absurd (hstrict y z j k hz1 hi 0) hy
    · exact h0
  have hu0 : ∀ y, 0 ≤ u y := fun y => by
    by_cases hy : Strict r (some (y, 0)) none
    · exact (hpos y hy).le
    · exact (hzero y hy).ge
  have hsD : ∀ y t, Strict r (some (y, 0)) none → Strict r (some (y, t)) none := by
    intro y t hy
    rcases hu y with ⟨z, j, k, hz1, -, hi, -⟩ | ⟨hns, -⟩
    · exact hstrict y z j k hz1 hi t
    · exact absurd hy hns
  have hnsD : ∀ y t, ¬Strict r (some (y, 0)) none → r none (some (y, t)) := by
    intro y t hy
    have h0 : r none (some (y, 0)) := by
      by_contra hn
      exact hy ⟨hb.agree_pref_disagree y 0, hn⟩
    exact tr _ _ _ h0 (by simpa using hb.pref_add y 0 t)
  -- the representation
  have hrep : IsDiscountedRepD δ u r := by
    intro a b
    rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩
    · exact iff_of_true (hb.isPreference.refl _) le_rfl
    · rw [discVal_none, discVal_some]
      by_cases hy : Strict r (some (y, 0)) none
      · exact iff_of_false (hsD y s hy).2 (not_le.2 (mul_pos (pow_pos hδ0 s) (hpos y hy)))
      · exact iff_of_true (hnsD y s hy) (by rw [hzero y hy, mul_zero])
    · rw [discVal_none, discVal_some]
      exact iff_of_true (hb.agree_pref_disagree x t)
        (mul_nonneg (pow_nonneg hδ0.le t) (hu0 x))
    · rw [discVal_some, discVal_some]
      by_cases hx : Strict r (some (x, 0)) none <;> by_cases hy : Strict r (some (y, 0)) none
      · rcases hu x with ⟨zx, jx, kx, hx1, hx2, hix, hex⟩ | ⟨hns, -⟩
        swap
        · exact absurd hx hns
        rcases hu y with ⟨zy, jy, ky, hy1, hy2, hiy, hey⟩ | ⟨hns, -⟩
        swap
        · exact absurd hy hns
        have ix := hfs.indifferent_shift hix (t + jy)
        have iy := hfs.indifferent_shift hiy (s + jx)
        rw [hfs.shift x y t s (jx + jy), show t + (jx + jy) = jx + (t + jy) by ring,
          show s + (jx + jy) = jy + (s + jx) by ring, hb.pref_congr ix iy,
          hkey hx1 hx2 hy1 hy2]
        have e1 : δ ^ (kx + (t + jy)) * frLevel δ (w q) (w p) (w zx) =
            δ ^ t * u x * (δ ^ jx * δ ^ jy) := by
          linear_combination (-(δ ^ t * δ ^ jy)) * hex
        have e2 : δ ^ (ky + (s + jx)) * frLevel δ (w q) (w p) (w zy) =
            δ ^ s * u y * (δ ^ jx * δ ^ jy) := by
          linear_combination (-(δ ^ s * δ ^ jx)) * hey
        rw [e1, e2, mul_le_mul_iff_left₀ (mul_pos (pow_pos hδ0 jx) (pow_pos hδ0 jy))]
      · exact iff_of_true (tr _ _ _ (hb.agree_pref_disagree x t) (hnsD y s hy))
          (by rw [hzero y hy, mul_zero]; exact mul_nonneg (pow_nonneg hδ0.le t) (hu0 x))
      · refine iff_of_false (fun h => (hsD y s hy).2 (tr _ _ _ (hnsD x t hx) h)) ?_
        rw [hzero x hx, mul_zero, not_le]
        exact mul_pos (pow_pos hδ0 s) (hpos y hy)
      · exact iff_of_true (tr _ _ _ (hb.agree_pref_disagree x t) (hnsD y s hy))
          (by rw [hzero y hy, mul_zero]; exact mul_nonneg (pow_nonneg hδ0.le t) (hu0 x))
  -- values fill `(0, ∞)` up to powers of `δ`
  have hfill : ∀ c, 0 < c → ∃ (z : X) (j k : ℕ), δ ^ j * c = δ ^ k * u z := by
    intro c hc
    obtain ⟨j, k, s, hs1, hs2, hjs⟩ := exists_pow_mul_eq_pow_mul hδ0 hδ1 hc
    have hd : 0 < w p - w q := sub_pos.2 hlt
    have h1d : 0 < 1 - δ := sub_pos.2 hδ1
    have hfr0 : 0 ≤ (s - δ) / (1 - δ) := div_nonneg (by linarith) h1d.le
    have hfr1 : (s - δ) / (1 - δ) ≤ 1 := by
      rw [div_le_one h1d]
      linarith
    obtain ⟨z, hz⟩ := intermediate_value_univ q p hwc
      (show w q + (s - δ) / (1 - δ) * (w p - w q) ∈ Set.Icc (w q) (w p) from
        ⟨by nlinarith, by nlinarith⟩)
    have hz1 : w q ≤ w z := by rw [hz]; nlinarith
    have hz2 : w z ≤ w p := by rw [hz]; nlinarith
    have huz := hval z z 0 0 hz1 hz2 (hb.isPreference.indifferent_refl _)
    rw [pow_zero, mul_one, one_mul, hz, frLevel_inv hδ1 hlt] at huz
    exact ⟨z, j, k, by rw [huz]; exact hjs⟩
  exact ⟨u, hb.continuous_of_isDiscountedRepD hδ0 hrep hu0 hfill, hu0, hrep⟩


/-- The period-`0` preference of a relation satisfying C1-C4 on a preconnected, separable and
first countable `X` has a continuous utility `w` (Debreu's theorem, Kreps
`continuous_represents_of_continuous_connected`; O&R §7.2, p. 119). -/
theorem IsBargainingPref.exists_time_zero_utility [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] (hb : IsBargainingPref r) :
    ∃ w : X → ℝ, Continuous w ∧ ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x := by
  have hrat : Kreps.PreferenceProperties.Rational
      (fun x y : X => r (some (x, 0)) (some (y, 0))) :=
    ⟨fun _ _ => hb.isPreference.complete _ _, fun _ _ _ => hb.isPreference.trans _ _ _⟩
  have hcl : IsClosed {p : X × X | r (some (p.2, 0)) (some (p.1, 0))} := by
    refine IsSeqClosed.isClosed ?_
    intro pn p hpn hlim
    exact hb.continuous (fun n => (pn n).2) (fun n => (pn n).1) p.2 p.1 0 0
      ((continuous_snd.tendsto p).comp hlim) ((continuous_fst.tendsto p).comp hlim) hpn
  have hcont : Kreps.PreferenceProperties.ContinuousPreference
      (fun x y : X => r (some (x, 0)) (some (y, 0))) := by
    have he : {p : X × X | Kreps.PreferenceProperties.Strict
        (fun x y : X => r (some (x, 0)) (some (y, 0))) p.1 p.2} =
        {p : X × X | r (some (p.2, 0)) (some (p.1, 0))}ᶜ := by
      ext p
      change Kreps.PreferenceProperties.Strict (fun x y : X => r (some (x, 0)) (some (y, 0)))
        p.1 p.2 ↔ ¬r (some (p.2, 0)) (some (p.1, 0))
      exact ⟨fun h => h.2, fun h => ⟨(hb.isPreference.complete _ _).resolve_right h, h⟩⟩
    unfold Kreps.PreferenceProperties.ContinuousPreference
    rw [he]
    exact hcl.isOpen_compl
  obtain ⟨w, hw, hwc, -⟩ :=
    Kreps.PreferenceProperties.continuous_represents_of_continuous_connected hrat hcont
  exact ⟨w, hwc, hw⟩

/-- **Zero case** of the representation theorem (O&R §7.2, p. 119): if `D ∼ (x₀, 0)`, `w`
(continuous) represents the period-`0` preference and `x_M` maximises `w`, then a continuous
`u ≥ 0` with `IsDiscountedRepD δ u ≿` exists (`p = x_M`, `q` its delayed equivalent; agreements
are moved back into the fundamental domain). -/
theorem IsBargainingPref.exists_isDiscountedRepD_of_zero [CompactSpace X] [PreconnectedSpace X]
    [FirstCountableTopology X] (hb : IsBargainingPref r) (hfs : IsFullyStationary r) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ} (hwc : Continuous w)
    (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {xM : X} (hxM : ∀ x, w x ≤ w xM)
    {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  classical
  have tr := hb.isPreference.trans
  by_cases hM : Strict r (some (xM, 0)) none
  · obtain ⟨q, hq⟩ := hb.exists_delayed_equiv hx₀ xM
    have hMx : Strict r (some (xM, 0)) (some (x₀, 0)) :=
      hb.isPreference.strict_of_strict_of_pref hM hx₀.1
    have hqk : ∀ k, Strict r (some (q, k)) none := by
      intro k
      have h1 := hfs.indifferent_shift hq k
      rw [zero_add] at h1
      have h2 : Strict r (some (xM, 1 + k)) (some (x₀, 1 + k)) :=
        ⟨(hb.stationary_same _ _ _).2 hMx.1, fun h => hMx.2 ((hb.stationary_same _ _ _).1 h)⟩
      exact hb.isPreference.strict_of_pref_of_strict h1.1
        (hb.isPreference.strict_of_strict_of_pref h2
          (hb.indifferent_disagreement_of_zero hx₀ _).2)
    refine hb.exists_isDiscountedRepD_of_fundamental hfs hδ0 hδ1 hwc hw hq hqk ?_
    intro y hy
    have hex : ∃ n, Strict r (some (y, 0)) (some (xM, n)) := by
      by_contra hcon
      have h : ∀ n, r (some (xM, n)) (some (y, 0)) := fun n => by
        by_contra h'
        exact hcon ⟨n, (hb.isPreference.complete _ _).resolve_right h', h'⟩
      exact hb.not_strict_of_forall_pref hfs h
        (fun n => tr _ _ _ (hb.agree_pref_disagree xM n) hx₀.1) hy
    have hn := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hn
      exact hn.2 ((hw _ _).2 (hxM y))
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hj] at hn
    have hjle : r (some (xM, j)) (some (y, 0)) := by
      by_contra h'
      exact Nat.find_min hex (by omega : j < Nat.find hex)
        ⟨(hb.isPreference.complete _ _).resolve_right h', h'⟩
    have hq' := hfs.indifferent_shift hq j
    rw [zero_add, add_comm 1 j] at hq'
    obtain ⟨z, hz⟩ := hb.exists_indifferent_of_between hjle (tr _ _ _ hn.1 hq'.2)
    refine ⟨z, 0, j, ?_, hxM z, IsPreference.indifferent_symm hz⟩
    exact (hw _ _).1 ((hb.stationary_same z q j).1 (tr _ _ _ hz.1 (tr _ _ _ hn.1 hq'.2)))
  · have hall : ∀ a, r none a := by
      intro a
      rcases a with _ | ⟨x, t⟩
      · exact hb.isPreference.refl _
      · have h0 : r none (some (xM, 0)) := by
          by_contra hn
          exact hM ⟨hb.agree_pref_disagree xM 0, hn⟩
        exact tr _ _ _ h0 (tr _ _ _ ((hw _ _).2 (hxM x)) (by simpa using hb.pref_add x 0 t))
    refine ⟨fun _ => 0, continuous_const, fun _ => le_rfl, ?_⟩
    intro a b
    refine iff_of_true (tr _ _ _ ?_ (hall b)) ?_
    · rcases a with _ | ⟨x, t⟩
      · exact hb.isPreference.refl _
      · exact hb.agree_pref_disagree x t
    · rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩ <;> simp

/-- **Strict case** of the representation theorem (O&R §7.2, p. 119): if `(x_m, 0) ≻ D` for the
minimiser `x_m` of `w` (so `D` is strictly worst), a continuous `u ≥ 0` with
`IsDiscountedRepD δ u ≿` exists: with `q = x_m` and `(p, 1) ∼ (q, 0)` agreements are delayed
into the fundamental domain; if no agreement `(y, 1)` is as good as `(x_m, 0)`, `u = w + c` for a
large constant `c`. -/
theorem IsBargainingPref.exists_isDiscountedRepD_of_strict [CompactSpace X]
    [PreconnectedSpace X] [FirstCountableTopology X] (hb : IsBargainingPref r)
    (hfs : IsFullyStationary r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : X → ℝ}
    (hwc : Continuous w) (hw : ∀ x y, r (some (x, 0)) (some (y, 0)) ↔ w y ≤ w x) {xm xM : X}
    (hxm : ∀ x, w xm ≤ w x) (hxM : ∀ x, w x ≤ w xM) (hNZ : Strict r (some (xm, 0)) none) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  classical
  have tr := hb.isPreference.trans
  have hall : ∀ x t, Strict r (some (x, t)) none := by
    intro x t
    have hx0 : Strict r (some (x, 0)) none :=
      hb.isPreference.strict_of_pref_of_strict ((hw _ _).2 (hxm x)) hNZ
    exact hb.isPreference.strict_of_strict_of_pref (hb.time_valuable_strict x t hx0)
      (hb.agree_pref_disagree x (t + 1))
  by_cases hA : ∃ y, r (some (y, 1)) (some (xm, 0))
  · obtain ⟨y₁, hy₁⟩ := hA
    obtain ⟨p, hp⟩ := hb.exists_indifferent_of_between hy₁ (hb.time_valuable xm 0)
    refine hb.exists_isDiscountedRepD_of_fundamental hfs hδ0 hδ1 hwc hw
      (IsPreference.indifferent_symm hp) (hall xm) ?_
    intro y _
    by_cases hyp : w y ≤ w p
    · exact ⟨y, 0, 0, hxm y, hyp, hb.isPreference.indifferent_refl _⟩
    · have hyp' : r (some (y, 0)) (some (p, 0)) := (hw _ _).2 (not_le.1 hyp).le
      have hpx : r (some (p, 0)) (some (xm, 0)) := (hw _ _).2 (hxm p)
      have hex : ∃ n, Strict r (some (p, 0)) (some (y, n)) := by
        by_contra hcon
        have h : ∀ n, r (some (y, n)) (some (p, 0)) := fun n => by
          by_contra h'
          exact hcon ⟨n, (hb.isPreference.complete _ _).resolve_right h', h'⟩
        exact hb.not_strict_of_forall_pref hfs h (fun n => tr _ _ _ (h n) hpx) (hall p 0)
      have hn := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h0
        rw [h0] at hn
        exact hn.2 hyp'
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [hj] at hn
      have hjle : r (some (y, j)) (some (p, 0)) := by
        by_contra h'
        exact Nat.find_min hex (by omega : j < Nat.find hex)
          ⟨(hb.isPreference.complete _ _).resolve_right h', h'⟩
      have h1 : r (some (y, j + 1)) (some (xm, 0)) := by
        have := (hfs.shift y p j 0 1).1 hjle
        rw [zero_add] at this
        exact tr _ _ _ this hp.1
      obtain ⟨z, hz⟩ := hb.exists_indifferent_of_between hn.1 h1
      exact ⟨z, j + 1, 0, hxm z, (hw _ _).1 (tr _ _ _ hn.1 hz.2),
        IsPreference.indifferent_symm hz⟩
  · have hA' : ∀ x y, Strict r (some (x, 0)) (some (y, 1)) := by
      intro x y
      have h : ¬r (some (y, 1)) (some (xm, 0)) := fun h => hA ⟨y, h⟩
      exact hb.isPreference.strict_of_pref_of_strict ((hw _ _).2 (hxm x))
        ⟨(hb.isPreference.complete _ _).resolve_left h, h⟩
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, 0 < w xm + c ∧ δ * (w xM + c) < w xm + c := by
      have h1d : 0 < 1 - δ := sub_pos.2 hδ1
      have hA0 : 0 < |w xM| + |w xm| + 1 := by positivity
      refine ⟨(|w xM| + |w xm| + 1) / (1 - δ), ?_⟩
      have hc := div_mul_cancel₀ (|w xM| + |w xm| + 1) h1d.ne'
      have hcpos : 0 < (|w xM| + |w xm| + 1) / (1 - δ) := div_pos hA0 h1d
      generalize (|w xM| + |w xm| + 1) / (1 - δ) = C at hc hcpos ⊢
      have e1 := mul_pos hcpos hδ0
      have e2 := mul_nonneg hδ0.le (sub_nonneg.2 (le_abs_self (w xM)))
      have e3 := mul_nonneg h1d.le (abs_nonneg (w xM))
      have e4 := neg_abs_le (w xm)
      constructor <;> nlinarith
    have hpos : ∀ x, 0 < w x + c := fun x => by linarith [hxm x]
    have hkey : ∀ a b, δ * (w a + c) < w b + c := fun a b => by
      have := mul_le_mul_of_nonneg_left (add_le_add_right (hxM a) c) hδ0.le
      linarith [hxm b]
    refine ⟨fun x => w x + c, hwc.add continuous_const, fun x => (hpos x).le, ?_⟩
    intro a b
    rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, s⟩
    · exact iff_of_true (hb.isPreference.refl _) le_rfl
    · simp only [discVal_none, discVal_some]
      exact iff_of_false (hall y s).2 (not_le.2 (mul_pos (pow_pos hδ0 s) (hpos y)))
    · simp only [discVal_none, discVal_some]
      exact iff_of_true (hb.agree_pref_disagree x t) (mul_pos (pow_pos hδ0 t) (hpos x)).le
    · simp only [discVal_some]
      rcases le_total t s with hts | hts
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        have hs := hfs.shift x y 0 d t
        rw [zero_add, add_comm d t] at hs
        rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 t)]
        cases d with
        | zero => rw [pow_zero, one_mul, hw, add_le_add_iff_right]
        | succ d =>
          have h1 : r (some (y, 1)) (some (y, d + 1)) := by
            have := hb.pref_add y 1 d
            rwa [add_comm 1 d] at this
          refine iff_of_true (tr _ _ _ (hA' x y).1 h1) ?_
          have hd : δ ^ (d + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (Nat.succ_ne_zero d)
          have := mul_le_mul_of_nonneg_right hd (hpos y).le
          linarith [hkey y x]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        have hs := hfs.shift x y d 0 s
        rw [zero_add, add_comm d s] at hs
        rw [← hs, pow_add, mul_assoc, mul_le_mul_iff_right₀ (pow_pos hδ0 s)]
        cases d with
        | zero => rw [pow_zero, one_mul, hw, add_le_add_iff_right]
        | succ d =>
          have h1 : r (some (x, 1)) (some (x, d + 1)) := by
            have := hb.pref_add x 1 d
            rwa [add_comm 1 d] at this
          refine iff_of_false (fun h => (hA' y x).2 (tr _ _ _ h1 h)) ?_
          have hd : δ ^ (d + 1) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (Nat.succ_ne_zero d)
          have := mul_le_mul_of_nonneg_right hd (hpos x).le
          rw [not_le]
          linarith [hkey x y]

/-- **Fishburn-Rubinstein representation theorem** (O&R §7.2, claim 7.2.f, p. 119, with full
stationarity): if `X` is compact, connected, separable and first countable (e.g. a compact
connected subset of a Euclidean space) and `≿` satisfies C1-C4 and full stationarity, then for
every `δ ∈ (0, 1)` there is a continuous `u : X → ℝ`, `u ≥ 0`, such that `δᵗ u(x)` (with
`D ↦ 0`) represents `≿` on `(X × T) ∪ {D}`. -/
theorem exists_isDiscountedRepD_of_isFullyStationary [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X] [FirstCountableTopology X] (hb : IsBargainingPref r)
    (hfs : IsFullyStationary r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ IsDiscountedRepD δ u r := by
  obtain ⟨w, hwc, hw⟩ := hb.exists_time_zero_utility
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hwc.continuousOn
  obtain ⟨xM, -, hxM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hwc.continuousOn
  have hxm' : ∀ x, w xm ≤ w x := fun x => isMinOn_iff.1 hxm x (Set.mem_univ x)
  have hxM' : ∀ x, w x ≤ w xM := fun x => isMaxOn_iff.1 hxM x (Set.mem_univ x)
  by_cases hNZ : Strict r (some (xm, 0)) none
  · exact hb.exists_isDiscountedRepD_of_strict hfs hδ0 hδ1 hwc hw hxm' hxM' hNZ
  · have h0 : r none (some (xm, 0)) := by
      by_contra hn
      exact hNZ ⟨hb.agree_pref_disagree xm 0, hn⟩
    exact hb.exists_isDiscountedRepD_of_zero hfs hδ0 hδ1 hwc hw hxM'
      ⟨h0, hb.agree_pref_disagree xm 0⟩

end OR.BargainingGames
