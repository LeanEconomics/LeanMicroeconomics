/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.IndependentUtility

/-!
# The experiment behind Theorem 7.6

Chambers and Echenique, *Revealed Preference Theory*, §7.2.1, pp. 105-106: elements of `X` are drawn
independently and with replacement, each `z` with probability `u(z)`. The event `C(π)` is that the
alternatives are drawn for the first time in the order of the strict preference `π`. Its probability
is the product `ν(π)` of p. 106 (`claim_7_2_drawEvent`), and the events `C(π)` form a partition up
to an event of probability zero (`claim_7_2_drawEvent_partition`).

The events are built one new alternative at a time. Lists are written from the last to the first
alternative, as in the module on cylinders.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory

/-- The event `C(π)` (p. 105): every alternative is drawn, `j x` being the number of the first draw
of `x`, and the alternatives appear for the first time in the order of `π`, the best one first. -/
def drawEvent {X : Type*} [Fintype X] (ω : StrictUtility X) : Set (ℕ → X) :=
  {s | ∃ j : X → ℕ, (∀ x, s (j x) = x ∧ ∀ i < j x, s i ≠ x) ∧ ∀ x y, ω y < ω x → j x < j y}

/-- The event that after `n` draws the alternatives drawn are those of the list `l`, first drawn in
the order of the reversed list, and that the `n`-th draw is the first one of the head of `l`. -/
def drawPrefix {X : Type*} : List X → ℕ → Set (ℕ → X)
  | [], n => {_s | n = 0}
  | x :: l, n => {s | ∃ m i, n = m + i + 1 ∧ s ∈ drawPrefix l m ∧ (∀ k < i, s (m + k) ∈ l) ∧
      s (m + i) = x}

/-- What the event `drawPrefix` means for the first draws. -/
theorem mem_drawPrefix_iff {X : Type*} {l : List X} (hl : l.Nodup) :
    ∀ {n : ℕ} {s : ℕ → X}, s ∈ drawPrefix l n ↔ ∃ j : X → ℕ,
      (∀ x ∈ l, (s (j x) = x ∧ ∀ i < j x, s i ≠ x) ∧ j x < n) ∧ l.Pairwise (fun a b => j b < j a) ∧
        (∀ k < n, s k ∈ l) ∧ (∀ x ∈ l.head?, n = j x + 1) := by
  classical
  induction l with
  | nil =>
    intro n s
    simp only [drawPrefix, Set.mem_ofPred_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, true_and, List.head?_nil, Option.mem_def, reduceCtorEq, and_true]
    refine ⟨fun h => ⟨fun _ => 0, fun k hk => by omega⟩, fun ⟨_, h⟩ => ?_⟩
    by_contra hn
    exact h 0 (Nat.pos_of_ne_zero hn)
  | cons x l ih =>
    intro n s
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    constructor
    · rintro ⟨m, i, rfl, hs, hk, hx⟩
      obtain ⟨j, h1, h2, h3, -⟩ := (ih hl').1 hs
      have hbefore : ∀ k < m + i, s k ∈ l := by
        intro k hkm
        rcases lt_or_ge k m with h | h
        · exact h3 k h
        · have := hk (k - m) (by omega)
          rwa [Nat.add_sub_cancel' h] at this
      have hne : ∀ y ∈ l, y ≠ x := fun y hy he => hxl (he ▸ hy)
      refine ⟨Function.update j x (m + i), fun y hy => ?_, ?_, fun k hkn => ?_, ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · rw [Function.update_self]
          exact ⟨⟨hx, fun k hk he => hxl (he ▸ hbefore k hk)⟩, by omega⟩
        · rw [Function.update_of_ne (hne y hy)]
          exact ⟨(h1 y hy).1, by have := (h1 y hy).2; omega⟩
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, h2.imp_of_mem fun ha hb hab => ?_⟩
        · rw [Function.update_self, Function.update_of_ne (hne y hy)]
          have := (h1 y hy).2
          omega
        · rw [Function.update_of_ne (hne _ ha), Function.update_of_ne (hne _ hb)]
          exact hab
      · rcases (Nat.lt_succ_iff.1 hkn).lt_or_eq with h | rfl
        · exact List.mem_cons_of_mem x (hbefore k h)
        · exact hx ▸ List.mem_cons_self
      · intro y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy, Function.update_self]
    · rintro ⟨j, h1, h2, h3, h4⟩
      rw [List.pairwise_cons] at h2
      have hn : n = j x + 1 := h4 x (by simp)
      have hx := (h1 x List.mem_cons_self).1
      have hbefore : ∀ k < j x, s k ∈ l := by
        intro k hk
        rcases List.mem_cons.1 (h3 k (by omega)) with h | h
        · exact absurd h (hx.2 k hk)
        · exact h
      obtain ⟨m, hm, hmj, hmh⟩ : ∃ m, m ≤ j x ∧ (∀ y ∈ l, j y < m) ∧
          ∀ y ∈ l.head?, m = j y + 1 := by
        cases l with
        | nil => exact ⟨0, Nat.zero_le _, by simp, by simp⟩
        | cons y l =>
          refine ⟨j y + 1, h2.1 y List.mem_cons_self, fun z hz => ?_, by simp⟩
          rcases List.mem_cons.1 hz with rfl | hz
          · omega
          · have := (List.pairwise_cons.1 h2.2).1 z hz
            omega
      refine ⟨m, j x - m, by omega, (ih hl').2 ⟨j, fun y hy =>
        ⟨(h1 y (List.mem_cons_of_mem x hy)).1, hmj y hy⟩, h2.2, fun k hk => hbefore k (by omega),
        hmh⟩, fun k hk => hbefore _ (by omega), ?_⟩
      rw [Nat.add_sub_cancel' hm]
      exact hx.1

/-- The event `drawPrefix l n` depends on the first `n` draws only. -/
theorem drawPrefix_congr {X : Type*} (l : List X) : ∀ {n : ℕ} {s t : ℕ → X},
    (∀ k < n, s k = t k) → s ∈ drawPrefix l n → t ∈ drawPrefix l n := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    rintro n s t h ⟨m, i, rfl, hs, hk, hx⟩
    refine ⟨m, i, rfl, ih (fun k hk => h k (by omega)) hs, fun k hki => ?_, ?_⟩
    · rw [← h _ (by omega)]
      exact hk k hki
    · rw [← h _ (by omega)]
      exact hx

/-- The number of draws in `drawPrefix l n` is determined by the sequence. -/
theorem drawPrefix_unique {X : Type*} {l : List X} (hl : l.Nodup) : ∀ {m n : ℕ} {s : ℕ → X},
    s ∈ drawPrefix l m → s ∈ drawPrefix l n → m = n := by
  induction l with
  | nil => exact fun h1 h2 => Eq.trans h1 (Eq.symm h2)
  | cons x l ih =>
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    rintro _ _ s ⟨m, i, rfl, hs, hk, hx⟩ ⟨m', i', rfl, hs', hk', hx'⟩
    obtain rfl := ih hl' hs hs'
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd (hx ▸ hk' i h) hxl
    · rw [h]
    · exact absurd (hx' ▸ hk i' h) hxl

/-- **One more alternative** (pp. 105-106): the probability of `drawPrefix l m`, followed by `i`
draws of alternatives in `l` and a draw of `x`. -/
theorem drawPrefix_step {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [DecidableEq X] (μ : Measure X) [IsProbabilityMeasure μ] (l : List X) (x : X) (m i : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).real
        {s | s ∈ drawPrefix l m ∧ (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} =
      (Measure.infinitePi fun _ : ℕ => μ).real (drawPrefix l m) *
        (μ.real (l.toFinset : Set X) ^ i * μ.real {x}) := by
  let Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ => μ
  have hind : iIndepFun (fun (n : ℕ) (s : ℕ → X) => s n) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) fun _ => measurable_id
  let I : Finset ℕ := Finset.range m
  let J : Finset ℕ := (Finset.range (i + 1)).map (addLeftEmbedding m)
  have hIJ : Disjoint I J := by
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    simp only [I, J, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at h1 h2
    obtain ⟨r, -, rfl⟩ := h2
    omega
  have hIJi := hind.indepFun_finset I J hIJ fun n => measurable_pi_apply n
  have hmI : m ∈ Finset.range (m + 1) := by simp
  let A : Set (I → X) := {f | ∃ s ∈ drawPrefix l m, ∀ k : I, f k = s k}
  have hA : drawPrefix l m = (fun (s : ℕ → X) (k : I) => s k) ⁻¹' A := by
    ext s
    refine ⟨fun h => ⟨s, h, fun _ => rfl⟩, fun ⟨t, ht, h⟩ => drawPrefix_congr l (fun k hk => ?_) ht⟩
    exact (h ⟨k, Finset.mem_range.2 hk⟩).symm
  let t : ℕ → Set X := fun k => if k = m + i then {x} else (l.toFinset : Set X)
  have ht : ∀ k, MeasurableSet (t k) := fun k => (Set.toFinite _).measurableSet
  let B : Set (J → X) := {f | ∀ k : J, f k ∈ t k}
  have hB : {s : ℕ → X | (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} =
      (fun (s : ℕ → X) (k : J) => s k) ⁻¹' B := by
    ext s
    simp only [B, J, t, Set.mem_ofPred_eq, Set.mem_preimage, Subtype.forall, Finset.mem_map,
      Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩ _ ⟨r, hr, rfl⟩
      split_ifs with h
      · obtain rfl : r = i := by omega
        exact h2
      · simpa using h1 r (by omega)
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := h (m + k) ⟨k, by omega, rfl⟩
        rw [ite_eq_right (by omega)] at this
        simpa using this
      · have := h (m + i) ⟨i, by omega, rfl⟩
        rw [ite_eq_left rfl] at this
        exact this
  have hBQ : Q ((fun (s : ℕ → X) (k : J) => s k) ⁻¹' B) =
      μ (l.toFinset : Set X) ^ i * μ {x} := by
    have h1 : (fun (s : ℕ → X) (k : J) => s k) ⁻¹' B = Set.pi (J : Set ℕ) t := by
      ext s
      simp [B, Set.mem_pi]
    rw [h1, Measure.infinitePi_pi _ fun k _ => ht k, Finset.prod_map, Finset.prod_range_succ]
    congr 1
    · rw [Finset.prod_congr rfl fun k hk => by
        rw [show t (addLeftEmbedding m k) = (l.toFinset : Set X) from ite_eq_right (by
          have := Finset.mem_range.1 hk
          simp only [addLeftEmbedding_apply]
          omega)], Finset.prod_const, Finset.card_range]
    · rw [show t (addLeftEmbedding m i) = {x} from ite_eq_left rfl]
  have hset : {s | s ∈ drawPrefix l m ∧ (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} =
      drawPrefix l m ∩ {s : ℕ → X | (∀ k < i, s (m + k) ∈ l) ∧ s (m + i) = x} := rfl
  change Q.real _ = Q.real _ * _
  rw [hset, hB, measureReal_def]
  conv_lhs => rw [hA]
  rw [hIJi.measure_inter_preimage_eq_mul _ _ (Set.toFinite A).measurableSet
    (Set.toFinite B).measurableSet, ← hA, hBQ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  rfl

/-- The events `drawPrefix` are measurable. -/
theorem measurableSet_drawPrefix {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (l : List X) (n : ℕ) : MeasurableSet (drawPrefix l n) := by
  have : drawPrefix l n = (fun (s : ℕ → X) (k : Fin n) => s k) ⁻¹'
      {f | ∃ s ∈ drawPrefix l n, ∀ k : Fin n, f k = s k} := by
    ext s
    refine ⟨fun h => ⟨s, h, fun _ => rfl⟩, fun ⟨t, ht, h⟩ => drawPrefix_congr l (fun k hk => ?_) ht⟩
    exact (h ⟨k, hk⟩).symm
  rw [this]
  exact (Set.toFinite _).measurableSet.preimage
    (Measurable.of_eval fun k => measurable_pi_apply _)

/-- **The probability that the first draws follow a d-sequence** (pp. 105-106): summing over the
numbers of the draws gives the product of Luce's conditional probabilities. -/
theorem hasSum_drawPrefix {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 < μ.real {x}) {l : List X} (hl : l.Nodup) :
    HasSum (fun n => (Measure.infinitePi fun _ : ℕ => μ).real (drawPrefix l n))
      (pathWeight (luceStep fun x => μ.real {x}) l) := by
  let Q : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ => μ
  induction l with
  | nil =>
    have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    refine h.congr_fun fun n => ?_
    by_cases hn : n = 0
    · simp [drawPrefix, hn]
    · simp [drawPrefix, hn]
  | cons x l ih =>
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    have hsum : ∑ y ∈ l.toFinsetᶜ, μ.real {y} = 1 - μ.real (l.toFinset : Set X) := by
      rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, ← Finset.coe_compl,
        sum_measureReal_singleton]
    have hlt : μ.real (l.toFinset : Set X) < 1 := by
      have : 0 < ∑ y ∈ l.toFinsetᶜ, μ.real {y} :=
        Finset.sum_pos (fun y _ => hpos y) ⟨x, by simpa using hxl⟩
      linarith
    have hgeo := (hasSum_geometric_of_lt_one measureReal_nonneg hlt).mul_right (μ.real {x})
    have hprod := (ih hl').mul hgeo ((ih hl').summable.mul_of_nonneg hgeo.summable
      (fun _ => measureReal_nonneg) fun _ =>
        mul_nonneg (pow_nonneg measureReal_nonneg _) measureReal_nonneg)
    have hval : pathWeight (luceStep fun x => μ.real {x}) l *
        ((1 - μ.real (l.toFinset : Set X))⁻¹ * μ.real {x}) =
          pathWeight (luceStep fun x => μ.real {x}) (x :: l) := by
      rw [pathWeight, luceStep, hsum]
      ring
    rw [hval] at hprod
    let e : ℕ × ℕ → ℕ := fun p => p.1 + p.2 + 1
    let D : ℕ × ℕ → Set (ℕ → X) := fun p =>
      {s | s ∈ drawPrefix l p.1 ∧ (∀ k < p.2, s (p.1 + k) ∈ l) ∧ s (p.1 + p.2) = x}
    have hDval : ∀ p : ℕ × ℕ, Q.real (D p) = Q.real (drawPrefix l p.1) *
        (μ.real (l.toFinset : Set X) ^ p.2 * μ.real {x}) := fun p => drawPrefix_step μ l x p.1 p.2
    have hDm : ∀ p, MeasurableSet (D p) := by
      intro p
      refine (measurableSet_drawPrefix l p.1).inter (MeasurableSet.inter ?_ ?_)
      · have : {s : ℕ → X | ∀ k < p.2, s (p.1 + k) ∈ l} =
            ⋂ k ∈ Finset.range p.2, (fun s : ℕ → X => s (p.1 + k)) ⁻¹' {y | y ∈ l} := by
          ext s
          simp
        change MeasurableSet {s : ℕ → X | ∀ k < p.2, s (p.1 + k) ∈ l}
        rw [this]
        exact Finset.measurableSet_biInter _ fun k _ =>
          (Set.toFinite _).measurableSet.preimage (measurable_pi_apply _)
      · exact (measurableSet_singleton x).preimage (measurable_pi_apply (p.1 + p.2))
    have hDd : ∀ p q, p ≠ q → Disjoint (D p) (D q) := by
      rintro ⟨m, i⟩ ⟨m', i'⟩ hne
      refine Set.disjoint_left.2 ?_
      rintro s ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
      obtain rfl : m = m' := drawPrefix_unique hl' h1 h1'
      refine hne ?_
      rcases lt_trichotomy i i' with h | h | h
      · exact absurd (h3 ▸ h2' i h) hxl
      · rw [h]
      · exact absurd (h3' ▸ h2 i' h) hxl
    have hunion : ∀ n, drawPrefix (x :: l) n =
        ⋃ p ∈ Finset.antidiagonal (n - 1), if n = 0 then ∅ else D p := by
      intro n
      ext s
      simp only [drawPrefix, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
        Finset.mem_antidiagonal, Prod.exists]
      constructor
      · rintro ⟨m, i, rfl, h⟩
        exact ⟨m, i, by omega, h⟩
      · rintro ⟨m, i, h1, h2⟩
        split_ifs at h2 with h0
        · exact absurd h2 (Set.notMem_empty s)
        · exact ⟨m, i, by omega, h2⟩
    have hterm : ∀ n, Q.real (drawPrefix (x :: l) (n + 1)) =
        ∑ p ∈ Finset.antidiagonal n, Q.real (D p) := by
      intro n
      rw [hunion]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      exact measureReal_biUnion_finset (fun p _ q _ hne => hDd p q hne) fun p _ => hDm p
    have hzero : Q.real (drawPrefix (x :: l) 0) = 0 := by
      rw [hunion]
      simp
    change HasSum (fun n => Q.real (drawPrefix (x :: l) n)) _
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hzero, sub_zero]
    simp only [hterm]
    have hprod' : HasSum (fun p : ℕ × ℕ => Q.real (D p))
        (pathWeight (luceStep fun x => μ.real {x}) (x :: l)) := hprod.congr_fun hDval
    have hs := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hprod'
    refine (hs.sigma fun n => hasSum_fintype _).congr_fun fun n => ?_
    exact (Finset.sum_coe_sort (Finset.antidiagonal n) fun p => Q.real (D p)).symm

/-- The event `C(π)` in terms of the events `drawPrefix` for the list of all alternatives. -/
theorem drawEvent_eq_iUnion {X : Type*} [Fintype X] [DecidableEq X] {ω : StrictUtility X}
    {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) (hω : ω ∈ cylinder l) :
    drawEvent ω = ⋃ n, drawPrefix l n := by
  have hpw : l.Pairwise fun a b => ω a < ω b := by
    simp only [cylinder, Finset.mem_filter] at hω
    exact hω.2.1
  ext s
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hpwj : l.Pairwise fun a b => j b < j a := hpw.imp fun h => h2 _ _ h
    cases l with
    | nil => exact ⟨0, rfl⟩
    | cons x l =>
      refine ⟨j x + 1, (mem_drawPrefix_iff hl).2 ⟨j, fun y hy => ⟨h1 y, ?_⟩, hpwj,
        fun k _ => hall _, by simp⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := (List.pairwise_cons.1 hpwj).1 y hy
        omega
  · rintro ⟨n, hn⟩
    obtain ⟨j, h1, h2, -, -⟩ := (mem_drawPrefix_iff hl).1 hn
    refine ⟨j, fun x => (h1 x (hall x)).1, fun x y hxy => ?_⟩
    have h3 : l.Pairwise fun a b => ω a < ω b ∧ j b < j a := hpw.and h2
    let R : X → X → Prop := fun a b => (ω a < ω b → j b < j a) ∧ (ω b < ω a → j a < j b)
    have h4 : l.Pairwise R :=
      h3.imp fun h => ⟨fun _ => h.2, fun h' => absurd h' (lt_asymm h.1)⟩
    have : Std.Symm R := ⟨fun a b h => ⟨h.2, h.1⟩⟩
    exact (h4.forall_of_forall (fun a _ => ⟨fun h => absurd h (lt_irrefl _),
      fun h => absurd h (lt_irrefl _)⟩) (hall y) (hall x)).1 hxy

/-- **The probability of `C(π)`** (pp. 105-106): if elements of `X` are drawn independently, each
`x` with probability `u(x) > 0`, then the alternatives are first drawn in the order of `π` with
probability `ν(π) = ∏_k u(x_k^π) / ∑_{l ≥ k} u(x_l^π)`. -/
theorem claim_7_2_drawEvent {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 < μ.real {x}) (ω : StrictUtility X) :
    (Measure.infinitePi fun _ : ℕ => μ).real (drawEvent ω) =
      luceDistribution (fun x => μ.real {x}) ω := by
  obtain ⟨s, hs1, hs2⟩ := exists_sorting (Finset.univ : Finset X)
  obtain ⟨hl, hu⟩ := mem_dSequences.1 (hs1 ω)
  have hall : ∀ x, x ∈ s ω := fun x => List.mem_toFinset.1 (hu ▸ Finset.mem_univ x)
  have hω : ω ∈ cylinder (s ω) := (hs2 _ (hs1 ω) ω).2 ⟨by simp [upperEvent], rfl⟩
  rw [drawEvent_eq_iUnion hl hall hω, measureReal_def, measure_iUnion
    (fun m n hne => Set.disjoint_left.2 fun t h1 h2 => hne (drawPrefix_unique hl h1 h2))
    fun n => measurableSet_drawPrefix _ n, ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
  refine (hasSum_drawPrefix μ hpos hl).tsum_eq.trans ?_
  rw [pathWeight_eq_prod _ hl hω, hu]
  rfl

/-- **The events `C(π)` form a partition** (p. 105), up to an event of probability zero: they are
pairwise disjoint and their probabilities sum to one. -/
theorem claim_7_2_drawEvent_partition {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hpos : ∀ x, 0 < μ.real {x}) :
    (∀ ω ρ : StrictUtility X, ω ≠ ρ → Disjoint (drawEvent ω) (drawEvent ρ)) ∧
      ∑ ω : StrictUtility X, (Measure.infinitePi fun _ : ℕ => μ).real (drawEvent ω) = 1 := by
  constructor
  · intro ω ρ hne
    refine Set.disjoint_left.2 ?_
    rintro s ⟨j, h1, h2⟩ ⟨j', h1', h2'⟩
    have hj : j = j' := by
      funext x
      rcases lt_trichotomy (j x) (j' x) with h | h | h
      · exact absurd (h1 x).1 ((h1' x).2 _ h)
      · exact h
      · exact absurd (h1' x).1 ((h1 x).2 _ h)
    subst hj
    refine hne (strictUtility_ext_of_lt fun x y => ?_)
    have key : ∀ {σ τ : StrictUtility X}, (∀ x y, σ y < σ x → j x < j y) →
        (∀ x y, τ y < τ x → j x < j y) → ∀ x y, σ x < σ y → τ x < τ y := by
      intro σ τ hσ hτ x y h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h3 | h3
      · exact lt_asymm (hσ y x h) (hτ x y h3)
      · exact lt_irrefl _ (τ.injective h3 ▸ h)
    exact ⟨key h2 h2' x y, key h2' h2 x y⟩
  · simp only [claim_7_2_drawEvent μ hpos]
    exact (theorem_7_6_distribution (luceSystem_index _ hpos)).1.2

/-- For every positive `u` with `∑ₓ u(x) = 1` there is a distribution of a single draw that gives
each `x` the probability `u(x)`, so the results on draws apply to every normalised index. -/
theorem exists_draw_distribution {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (hsum : ∑ x, u x = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ x, μ.real {x} = u x := by
  classical
  let μ : Measure X := ∑ x, ENNReal.ofReal (u x) • Measure.dirac x
  have hμ : ∀ T : Set X, MeasurableSet T → μ T = ENNReal.ofReal (∑ x, T.indicator u x) := by
    intro T hT
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Set.indicator_nonneg (fun x _ => hu x) x]
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.dirac_apply' _ hT]
    by_cases h : x ∈ T <;> simp [h]
  refine ⟨μ, ⟨?_⟩, fun x => ?_⟩
  · rw [hμ _ MeasurableSet.univ]
    simp [hsum]
  · rw [measureReal_def, hμ _ (measurableSet_singleton x), ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun x _ => hu x) x)]
    simp [Set.indicator_apply]

/-- **Theorem 7.6 with the book's distribution** (pp. 105-106): let the system conform to Luce's
model with index `u`, `∑ₓ u(x) = 1`, and let `μ` give each `x` the probability `u(x)`. Then
`π ↦ Pr(C(π))` is a distribution over strict preferences that rationalizes the system. -/
theorem theorem_7_6_draws {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : ∀ x, μ.real {x} = u x) :
    Rationalizes Set.univ C.P
      fun ω => (Measure.infinitePi fun _ : ℕ => μ).real (drawEvent ω) := by
  have h1 : (fun x => μ.real {x}) = u := funext hμ
  have hpos : ∀ x, 0 < μ.real {x} := fun x => hμ x ▸ luce_index_pos h x
  have h2 := theorem_7_6_distribution h
  rw [← h1] at h2
  exact (funext (claim_7_2_drawEvent μ hpos) : _ = _) ▸ h2

/-- The events are not a partition of the set of all sequences: with two alternatives or more, a
constant sequence is in no `C(π)`. -/
theorem claim_7_2_drawEvent_not_cover {X : Type*} [Fintype X] {x y : X} (hxy : x ≠ y)
    (ω : StrictUtility X) : (fun _ : ℕ => x) ∉ drawEvent ω := by
  rintro ⟨j, h1, -⟩
  exact hxy (h1 y).1

end CE.StochasticChoice
