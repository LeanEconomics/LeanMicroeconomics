/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.ThresholdPrices

/-!
# The generalized VCG mechanism with discrete signals

Krishna, *Auction Theory*, p. 151. Buyer `i` has one of the signals `0, Δ, ..., (t_i - 1) Δ`; they
are numbered by `Fin (t i)`.

* `DiscreteValuations`: the assumptions on the values; `SingleCrossing` is (10.4).
* The book says that truth-telling is an ex post equilibrium of the generalized VCG mechanism also
  with discrete signals. Under (10.4) this fails (`claim_10_discrete_printed_false`): two buyers can
  have the same highest value at consecutive signals of one of them, who then gains by reporting a
  higher signal, because this breaks the tie in his favour and leaves the price unchanged.
* `claim_10_discrete_strict`: it is true if a buyer with a maximal value has the only maximal value
  one step higher (`StrictCrossing`), as is implied by the condition for continuous signals.
* `claim_10_discrete`: under (10.4) as printed it is true if ties are broken by a fixed priority
  order (`priorityVCG`). The allocation is still efficient. This is the version used for
  Proposition 10.2.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [DecidableEq ι]

/-- **Discrete signals and values** (Krishna, p. 151). `t i` is the number of signals of buyer `i`.
Values are nonnegative, `v_i(0) = 0`, `v_i` is nondecreasing in every signal and increasing in the
buyer's own signal; `z` is the signal after `x_j`. -/
structure DiscreteValuations (ι : Type*) [DecidableEq ι] where
  t : ι → ℕ
  v : ι → (∀ j, Fin (t j)) → ℝ
  nonneg : ∀ i x, 0 ≤ v i x
  v_zero : ∀ i x, (∀ j, (x j : ℕ) = 0) → v i x = 0
  mono : ∀ i j x (z : Fin (t j)), (z : ℕ) = x j + 1 → v i x ≤ v i (Function.update x j z)
  strict : ∀ i x (z : Fin (t i)), (z : ℕ) = x i + 1 → v i x < v i (Function.update x i z)

namespace DiscreteValuations

variable (W : DiscreteValuations ι)

/-- The signals of buyer `i`. -/
abbrev Signal (i : ι) : Type := Fin (W.t i)

/-- **The discrete single crossing condition (10.4)** (Krishna, p. 151). If the value of `i` is at
least that of `j`, this remains true after a one-step increase of the signal of `i`; and if it is
higher, it remains higher. -/
def SingleCrossing : Prop :=
  ∀ i j, j ≠ i → ∀ x (z : Fin (W.t i)), (z : ℕ) = x i + 1 →
    (W.v j x ≤ W.v i x → W.v j (Function.update x i z) ≤ W.v i (Function.update x i z)) ∧
      (W.v j x < W.v i x → W.v j (Function.update x i z) < W.v i (Function.update x i z))

/-- A stronger condition: if the value of `i` is at least that of `j`, it is higher than that of `j`
after a one-step increase of the signal of `i`. -/
def StrictCrossing : Prop :=
  ∀ i j, j ≠ i → ∀ x (z : Fin (W.t i)), (z : ℕ) = x i + 1 →
    W.v j x ≤ W.v i x → W.v j (Function.update x i z) < W.v i (Function.update x i z)

variable {W}

theorem StrictCrossing.singleCrossing (h : W.StrictCrossing) : W.SingleCrossing :=
  fun i j hij x z hz => ⟨fun h1 => (h i j hij x z hz h1).le, fun h1 => h i j hij x z hz h1.le⟩

end DiscreteValuations

omit [DecidableEq ι] in
/-- A property that passes from each signal to the next holds at all higher signals. -/
theorem signal_induction {n : ℕ} {P : Fin n → Prop} {s : Fin n} (hs : P s)
    (hstep : ∀ z z' : Fin n, (z' : ℕ) = z + 1 → P z → P z') {z : Fin n} (hz : s ≤ z) : P z := by
  obtain ⟨m, hm⟩ := z
  induction m, (show (s : ℕ) ≤ m from hz) using Nat.le_induction with
  | base => exact hs
  | succ k hk ih => exact hstep ⟨k, by omega⟩ _ rfl (ih (by omega) hk)

/-- A property that passes from each signal of buyer `i` to the next, and the profile one step
higher. -/
theorem signal_raise {t : ι → ℕ} {P : (∀ j, Fin (t j)) → Prop} {i : ι}
    (hstep : ∀ x (z : Fin (t i)), (z : ℕ) = x i + 1 → P x → P (Function.update x i z))
    {x : ∀ j, Fin (t j)} (hx : P x) {z : Fin (t i)} (hz : x i ≤ z) : P (Function.update x i z) := by
  refine signal_induction (P := fun z => P (Function.update x i z)) (s := x i)
    (by simpa using hx) (fun z z' h hP => ?_) hz
  have := hstep (Function.update x i z) z' (by simpa using h) hP
  rwa [Function.update_idem] at this

/-- Values are increasing in the own signal, whatever the distance. -/
theorem discrete_monotone (W : DiscreteValuations ι) (x : ∀ j, W.Signal j) (i : ι) :
    StrictMono fun z => W.v i (Function.update x i z) := by
  intro s z hz
  have h1 : (s : ℕ) + 1 ≤ z := hz
  have hs : (s : ℕ) + 1 < W.t i := lt_of_le_of_lt h1 z.2
  refine signal_induction
    (P := fun z => W.v i (Function.update x i s) < W.v i (Function.update x i z))
    (s := ⟨s + 1, hs⟩) ?_ (fun z z' h hP => hP.trans ?_) h1
  · simpa using W.strict i (Function.update x i s) ⟨s + 1, hs⟩ (by simp)
  · simpa using W.strict i (Function.update x i z) z' (by simpa using h)

/-- Winning signals have a smallest element, because there are finitely many signals. -/
theorem discrete_least {n : ℕ} {S : Set (Fin n)} (h : S.Nonempty) : ∃ y, IsLeast S y :=
  IsCompact.exists_isLeast (Set.toFinite S).isCompact h

variable [Fintype ι]

/-- **The generalized VCG mechanism with discrete signals** (Krishna, p. 151), with ties broken as
in (10.2): each buyer with the highest value has the same chance. -/
noncomputable def discreteVCG (W : DiscreteValuations ι) : Mechanism W.Signal :=
  thresholdMechanism W.v (equalShare W.v)

/-- **Discrete signals with strict crossing**: truth-telling is an efficient ex post equilibrium of
the generalized VCG mechanism with equal division of ties, and payoffs are nonnegative. -/
theorem claim_10_discrete_strict [Nonempty ι] {W : DiscreteValuations ι} (hW : W.StrictCrossing) :
    (IsExPostEq (discreteVCG W) W.v (truthful W.Signal) ∧
      ∀ x i, 0 ≤ outcomePayoff (discreteVCG W) W.v i x x) ∧
      EfficientRule W.v (discreteVCG W).alloc := by
  refine ⟨threshold_exPost (fun x i => (discrete_monotone W x i).monotone)
    (sharpThresholds_equalShare (fun x i z h hz k hk => ?_) fun x i h =>
      discrete_least ⟨x i, by simpa using h⟩), efficientRule_equalShare _⟩
  -- one step makes the inequality strict, and further steps keep it strict
  have h1 : (x i : ℕ) + 1 ≤ z := hz
  have hs : (x i : ℕ) + 1 < W.t i := lt_of_le_of_lt h1 z.2
  refine signal_induction
    (P := fun z => W.v k (Function.update x i z) < W.v i (Function.update x i z))
    (s := ⟨x i + 1, hs⟩) (hW i k hk x _ rfl (h k)) (fun z z' hz' hP => ?_) h1
  simpa using hW i k hk (Function.update x i z) z' (by simpa using hz') hP.le

/-! ### Priority among tied buyers -/

open Classical in
/-- The efficient rule that gives the object to the buyer with the lowest rank `r` among those with
the highest value. -/
noncomputable def priorityShare {ι : Type*} {X : ι → Type*} (r : ι → ℕ) (v : ι → (∀ j, X j) → ℝ)
    (x : ∀ j, X j) (i : ι) : ℝ :=
  if ∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k) then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
/-- A buyer gets the object under the priority rule if and only if his value is maximal and nobody
with the same value has a lower rank. -/
theorem priorityShare_eq_one {X : ι → Type*} {r : ι → ℕ} {v : ι → (∀ j, X j) → ℝ}
    {x : ∀ j, X j} {i : ι} (h : ∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k)) :
    priorityShare r v x i = 1 := by
  unfold priorityShare
  split_ifs
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem priorityShare_pos_iff {X : ι → Type*} {r : ι → ℕ} {v : ι → (∀ j, X j) → ℝ}
    {x : ∀ j, X j} {i : ι} :
    0 < priorityShare r v x i ↔ ∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k) := by
  unfold priorityShare
  split_ifs with h
  · exact iff_of_true one_pos h
  · exact iff_of_false (lt_irrefl _) h

omit [DecidableEq ι] in
/-- The priority rule is efficient if no two buyers have the same rank. -/
theorem efficientRule_priorityShare [Nonempty ι] {X : ι → Type*} {r : ι → ℕ}
    (hr : Function.Injective r) (v : ι → (∀ j, X j) → ℝ) : EfficientRule v (priorityShare r v) := by
  classical
  intro x
  obtain ⟨m, hm⟩ := Finite.exists_max fun k => v k x
  obtain ⟨w, hw, hwm⟩ := (Finset.univ.filter fun k => v k x = v m x).exists_min_image r
    ⟨m, by simp⟩
  have hwx : v w x = v m x := (Finset.mem_filter.1 hw).2
  have hwin : ∀ k, v k x ≤ v w x ∧ (v k x = v w x → r w ≤ r k) := fun k =>
    ⟨hwx ▸ hm k, fun h => hwm k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h.trans hwx⟩)⟩
  have huniq : ∀ i, (∀ k, v k x ≤ v i x ∧ (v k x = v i x → r i ≤ r k)) → i = w := by
    intro i hi
    have he := le_antisymm (hi w).1 (hwin i).1
    exact hr (le_antisymm ((hi w).2 he) ((hwin i).2 he.symm))
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi k => (priorityShare_pos_iff.1 hi k).1⟩
  · unfold priorityShare; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single w (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ w) h]
    · exact priorityShare_eq_one hwin
    · exact le_antisymm (not_lt.1 fun h => hk (huniq k (priorityShare_pos_iff.1 h)))
        (by unfold priorityShare; split_ifs <;> norm_num)

/-- **The generalized VCG mechanism with priorities**: the object goes to a buyer with the highest
value, the one with the lowest rank if there are several, and he pays his value at the smallest
signal with which he would get it. -/
noncomputable def priorityVCG (r : ι → ℕ) (W : DiscreteValuations ι) : Mechanism W.Signal :=
  thresholdMechanism W.v (priorityShare r W.v)

/-- **Discrete signals** (Krishna, p. 151). Under the discrete single crossing condition (10.4)
truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism with priorities,
and payoffs are nonnegative. -/
theorem claim_10_discrete [Nonempty ι] {W : DiscreteValuations ι} (hW : W.SingleCrossing)
    {r : ι → ℕ} (hr : Function.Injective r) :
    (IsExPostEq (priorityVCG r W) W.v (truthful W.Signal) ∧
      ∀ x i, 0 ≤ outcomePayoff (priorityVCG r W) W.v i x x) ∧
      EfficientRule W.v (priorityVCG r W).alloc := by
  have he := efficientRule_priorityShare hr W.v
  refine ⟨threshold_exPost (fun x i => (discrete_monotone W x i).monotone)
    ⟨fun x i => (he x).1.1 i, he.le_one, fun x i h => discrete_least ⟨x i, by simpa using h⟩,
      fun x i z h hz => ?_⟩, he⟩
  have hstep := signal_raise
    (P := fun x => ∀ k, W.v k x ≤ W.v i x ∧ (W.v k x = W.v i x → r i ≤ r k)) (i := i)
    (fun x z hz hP k => ?_) (priorityShare_pos_iff.1 h) hz.le
  · exact priorityShare_eq_one hstep
  · by_cases hk : k = i
    · rw [hk]; exact ⟨le_rfl, fun _ => le_rfl⟩
    · obtain ⟨h1, h2⟩ := hW i k hk x z hz
      refine ⟨h1 (hP k).1, fun heq => ?_⟩
      rcases (hP k).1.lt_or_eq with hlt | h3
      · exact absurd heq (h2 hlt).ne
      · exact (hP k).2 h3

/-! ### Equal division of ties under (10.4) -/

/-- Two buyers with three signals each and the values `v_1 = x_1` and `v_2 = min(x_1, 1) + x_2`. -/
def tiedValues : DiscreteValuations (Fin 2) where
  t _ := 3
  v i x := if i = 0 then ((x 0 : ℕ) : ℝ) else ((min (x 0 : ℕ) 1 + (x 1 : ℕ) : ℕ) : ℝ)
  nonneg i x := by split_ifs <;> positivity
  v_zero i x h := by simp [h]
  mono i j x z hz := by
    have h2 : (z : ℕ) < 3 := z.2
    fin_cases i <;> fin_cases j <;> simp [hz]
  strict i x z hz := by
    fin_cases i <;> simp [hz]

theorem tiedValues_v (x : ∀ j, tiedValues.Signal j) : tiedValues.v 0 x = ((x 0 : ℕ) : ℝ) ∧
    tiedValues.v 1 x = ((min (x 0 : ℕ) 1 + (x 1 : ℕ) : ℕ) : ℝ) := ⟨rfl, rfl⟩

theorem tiedValues_singleCrossing : tiedValues.SingleCrossing := by
  have key : ∀ i j x (z : tiedValues.Signal i), j ≠ i → (z : ℕ) = x i + 1 → i = 0 →
      (tiedValues.v j x ≤ tiedValues.v i x →
        tiedValues.v j (Function.update x i z) ≤ tiedValues.v i (Function.update x i z)) ∧
      (tiedValues.v j x < tiedValues.v i x →
        tiedValues.v j (Function.update x i z) < tiedValues.v i (Function.update x i z)) := by
    rintro i j x z hij hz rfl
    have hj : j = 1 := by omega
    subst hj
    simp only [(tiedValues_v _).1, (tiedValues_v _).2, Function.update_self, ne_eq, hij,
      not_false_eq_true, Function.update_of_ne, hz]
    norm_cast
    omega
  have key' : ∀ i j x (z : tiedValues.Signal i), j ≠ i → (z : ℕ) = x i + 1 → i = 1 →
      (tiedValues.v j x ≤ tiedValues.v i x →
        tiedValues.v j (Function.update x i z) ≤ tiedValues.v i (Function.update x i z)) ∧
      (tiedValues.v j x < tiedValues.v i x →
        tiedValues.v j (Function.update x i z) < tiedValues.v i (Function.update x i z)) := by
    rintro i j x z hij hz rfl
    have hj : j = 0 := by omega
    subst hj
    simp only [(tiedValues_v _).1, (tiedValues_v _).2, Function.update_self, ne_eq, hij,
      not_false_eq_true, Function.update_of_ne, hz]
    norm_cast
    omega
  intro i j hij x z hz
  rcases (by omega : i = 0 ∨ i = 1) with hi | hi
  · exact key i j x z hij hz hi
  · exact key' i j x z hij hz hi

/-- **The claim for discrete signals is false as printed** (Krishna, p. 151, "the same is true when
they are discrete variables"). The values `tiedValues` satisfy the discrete single crossing
condition (10.4). At the signals `(1, 0)` both values are `1`. If buyer 1 tells the truth, he gets
the object with probability `1/2` at the price `v_1(0, 0) = 0`. If he reports the signal `2`, he
gets it for sure at the same price. -/
theorem claim_10_discrete_printed_false : tiedValues.SingleCrossing ∧
    ¬ IsExPostEq (discreteVCG tiedValues) tiedValues.v (truthful tiedValues.Signal) := by
  refine ⟨tiedValues_singleCrossing, fun h => ?_⟩
  let s : ∀ j n, n < 3 → tiedValues.Signal j := fun j n hn => ⟨n, hn⟩
  let b : ∀ j, tiedValues.Signal j := fun j => s j 0 (by norm_num)
  have e0 : ∀ z : tiedValues.Signal 0,
      tiedValues.v 0 (Function.update b 0 z) = ((z : ℕ) : ℝ) := fun z => rfl
  have e1 : ∀ z : tiedValues.Signal 0,
      tiedValues.v 1 (Function.update b 0 z) = ((min (z : ℕ) 1 : ℕ) : ℝ) := fun z => rfl
  have hle : ∀ z : tiedValues.Signal 0, (z : ℕ) ≤ 1 → ∀ k, tiedValues.v k (Function.update b 0 z) =
      tiedValues.v 0 (Function.update b 0 z) := by
    intro z hz k
    rcases (by omega : k = 0 ∨ k = 1) with hk | hk
    · rw [hk]
    · rw [hk, e0, e1, min_eq_left hz]
  set x := Function.update b 0 (s 0 1 (by norm_num)) with hx
  have hu : ∀ z, Function.update x 0 z = Function.update b 0 z :=
    fun z => Function.update_idem _ _ _
  have hl : IsLeast {z | 0 < equalShare tiedValues.v (Function.update x 0 z) 0}
      (s 0 0 (by norm_num)) := by
    refine ⟨equalShare_pos_iff.2 fun k => ?_, fun z _ => Nat.zero_le _⟩
    rw [hu, hle _ (Nat.zero_le 1)]
  have t1 := threshold_payoff (v := tiedValues.v) hl (s 0 1 (by norm_num))
  have t2 := threshold_payoff (v := tiedValues.v) hl (s 0 2 (by norm_num))
  have s1 : equalShare tiedValues.v x 0 = 1 / 2 := by
    refine ((equation_10_2 _ _ 0).2.2 fun k => (hle _ le_rfl k).le).trans ?_
    rw [Finset.filter_true_of_mem fun k _ => hle _ le_rfl k]
    simp
  have s2 : equalShare tiedValues.v (Function.update x 0 (s 0 2 (by norm_num))) 0 = 1 := by
    refine (equation_10_2 _ _ 0).1 fun k hk => ?_
    have : k = 1 := by omega
    rw [this, hu, e0, e1]
    change ((min 2 1 : ℕ) : ℝ) < ((2 : ℕ) : ℝ)
    norm_num
  have h1 := h x 0 (s 0 2 (by norm_num))
  rw [playAt_truthful, discreteVCG, t2, s2] at h1
  rw [show Function.update x 0 (s 0 1 (by norm_num)) = x from hu _, s1] at t1
  have v1 : tiedValues.v 0 x = 1 := (e0 _).trans (by simp [s])
  have v0 : tiedValues.v 0 (Function.update x 0 (s 0 0 (by norm_num))) = 0 := by
    rw [hu, e0]; simp [s]
  rw [t1, v1, v0] at h1
  norm_num at h1

end Krishna.InterdependentMechanisms
