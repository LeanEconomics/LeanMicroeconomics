/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.Charges

/-!
# Non-atomic probabilities

Gilboa, Section 11.4.2, p. 154. The book gives three definitions of "non-atomic": there is no atom
(`HasNoAtoms`); every event of positive probability has a part with between one third and two thirds
of its probability (`HasMiddleThirds`); every event has parts of every proportion `r ∈ [0, 1]`
(`IsNonAtomic`, the book's own definition).

* Each definition implies the previous one.
* The last two agree on every σ-algebra, in particular when all subsets are events, although the
  probability is only finitely additive (`claim_11_4_thirds_iff_nonAtomic`).
* All three agree for σ-additive probabilities (`claim_11_4_sigma_additive_coincide`).
* Where they differ is shown in `NonAtomicExamples`.

A fourth form, partitions of `S` into events of arbitrarily small probability
(`HasSmallPartitions`), is the one closest to Savage's P6. `IsNonAtomic.exists_partition` cuts an
event into parts of prescribed probabilities.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ}

/-! ### Definitions -/

/-- `P` is a partition of `S` into finitely many (possibly empty) events (Gilboa, footnote 79). -/
structure IsEventPartition {n : ℕ} (P : Fin n → Set S) : Prop where
  disjoint : Pairwise (Function.onFun Disjoint P)
  iUnion_eq : ⋃ i, P i = Set.univ

/-- `A` is an atom: positive probability, and every part has probability `0` or `μ A`
(Gilboa, p. 154, (i) and (ii)). -/
def IsAtomEvent (𝒜 : Set (Set S)) (μ : Set S → ℝ) (A : Set S) : Prop :=
  A ∈ 𝒜 ∧ 0 < μ A ∧ ∀ B ∈ 𝒜, B ⊆ A → μ B = 0 ∨ μ B = μ A

/-- First definition of non-atomicity (Gilboa, p. 154): there are no atoms. -/
def HasNoAtoms (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop := ∀ A, ¬ IsAtomEvent 𝒜 μ A

/-- Second definition (Gilboa, p. 154): every event of positive probability has a part with between
one third and two thirds of its probability. -/
def HasMiddleThirds (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, 0 < μ A → ∃ B ∈ 𝒜, B ⊆ A ∧ 1 / 3 * μ A ≤ μ B ∧ μ B ≤ 2 / 3 * μ A

/-- Third definition, the one the book adopts (Gilboa, p. 154): every event of positive probability
has parts of every proportion `r ∈ [0, 1]`. -/
def IsNonAtomic (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ A ∈ 𝒜, 0 < μ A → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ B ∈ 𝒜, B ⊆ A ∧ μ B = r * μ A

/-- For every `ε > 0` there is a finite partition of `S` into events of probability below `ε`. -/
def HasSmallPartitions (𝒜 : Set (Set S)) (μ : Set S → ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set S), (∀ i, P i ∈ 𝒜) ∧ IsEventPartition P ∧ ∀ i, μ (P i) < ε

/-! ### The simple implications -/

/-- The third definition implies the second. -/
theorem claim_11_4_nonAtomic_thirds (h : IsNonAtomic 𝒜 μ) : HasMiddleThirds 𝒜 μ := by
  intro A hA hp
  obtain ⟨B, hB, hs, he⟩ := h A hA hp (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨B, hB, hs, by linarith, by linarith⟩

/-- The second definition implies the first. -/
theorem claim_11_4_thirds_noAtoms (h : HasMiddleThirds 𝒜 μ) : HasNoAtoms 𝒜 μ := by
  rintro A ⟨hA, hp, hat⟩
  obtain ⟨B, hB, hs, h1, h2⟩ := h A hA hp
  rcases hat B hB hs with h0 | h0 <;> linarith

/-- For a finitely additive probability the third definition also covers events of probability
zero. -/
theorem IsNonAtomic.exists_part (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {A : Set S} (hA : A ∈ 𝒜) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ μ A) :
    ∃ B ∈ 𝒜, B ⊆ A ∧ μ B = t := by
  rcases (h.nonneg A hA).eq_or_lt with hz | hp
  · exact ⟨∅, ha.empty_mem, Set.empty_subset _, by rw [h.empty ha]; linarith⟩
  · obtain ⟨B, hB, hs, he⟩ := hn A hA hp (t / μ A)
      ⟨div_nonneg h0 hp.le, (div_le_one hp).2 h1⟩
    exact ⟨B, hB, hs, by rw [he, div_mul_cancel₀ _ hp.ne']⟩

/-- **Prescribed probabilities.** A non-atomic probability cuts every event `A` into parts with any
given nonnegative probabilities that add up to `μ A`. -/
theorem IsNonAtomic.exists_partition (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) (n : ℕ) : ∀ {A : Set S}, A ∈ 𝒜 → ∀ w : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ w i) → ∑ i, w i = μ A →
      ∃ P : Fin (n + 1) → Set S, (∀ i, P i ∈ 𝒜) ∧ Pairwise (Function.onFun Disjoint P) ∧
        ⋃ i, P i = A ∧ ∀ i, μ (P i) = w i := by
  induction n with
  | zero =>
    intro A hA w _ hs
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun _ => A, fun _ => hA, fun i j hij => (hij (Subsingleton.elim i j)).elim,
      Set.iUnion_const A, fun i => ?_⟩
    rw [← hs, Subsingleton.elim i 0]
    simp
  | succ n ih =>
    intro A hA w hw hs
    rw [Fin.sum_univ_succ] at hs
    have hr : 0 ≤ ∑ i : Fin (n + 1), w i.succ := Finset.sum_nonneg fun i _ => hw _
    obtain ⟨B, hB, hBA, hBw⟩ := hn.exists_part h ha hA (hw 0) (by linarith)
    obtain ⟨P, hP, hd, hU, hPw⟩ := ih (ha.sdiff_mem hA hB) (fun i => w i.succ)
      (fun i => hw _) (by rw [h.sdiff ha hA hB hBA]; linarith)
    have hsub : ∀ i, P i ⊆ A \ B := fun i => hU ▸ Set.subset_iUnion P i
    refine ⟨Fin.cons B P, fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hB
      · exact hP j
    · revert hij
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun hij => (hij rfl).elim
      · exact fun _ => Set.disjoint_left.2 fun x hx hy => (hsub j' hy).2 hx
      · exact fun _ => Set.disjoint_left.2 fun x hx hy => (hsub i' hx).2 hy
      · exact fun hij => hd fun h0 => hij (congrArg Fin.succ h0)
    · have : ⋃ i, (Fin.cons B P : Fin (n + 2) → Set S) i = B ∪ ⋃ i, P i := by
        ext x
        simp [Fin.exists_fin_succ]
      rw [this, hU, Set.union_sdiff_cancel hBA]
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hBw
      · exact hPw j

/-- A non-atomic probability has, for every `n ≥ 1`, a partition of `S` into `n` events of
probability `1 / n`. -/
theorem IsNonAtomic.exists_uniform_partition (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {n : ℕ} (hpos : 0 < n) :
    ∃ P : Fin n → Set S, (∀ i, P i ∈ 𝒜) ∧ IsEventPartition P ∧ ∀ i, μ (P i) = 1 / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨P, hP, hd, hU, hw⟩ := hn.exists_partition h ha m ha.univ_mem
    (fun _ => 1 / ((m + 1 : ℕ) : ℝ)) (fun _ => by positivity) (by
      rw [h.univ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp)
  exact ⟨P, hP, ⟨hd, hU⟩, hw⟩

/-- A non-atomic probability has partitions into events of arbitrarily small probability. -/
theorem IsNonAtomic.smallPartitions (hn : IsNonAtomic 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) : HasSmallPartitions 𝒜 μ := by
  intro ε hε
  obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hε
  obtain ⟨P, hP, hpart, hw⟩ := hn.exists_uniform_partition h ha n.succ_pos
  exact ⟨n + 1, P, hP, hpart, fun i => by rw [hw]; push_cast; exact hlt⟩

/-! ### Recursion and crossing -/

/-- Dependent choice: a step that preserves `p` and relates neighbours can be iterated. -/
theorem exists_seq_of_step {α : Type*} {p : α → Prop} {q : α → α → Prop} (a : α) (ha : p a)
    (h : ∀ x, p x → ∃ y, p y ∧ q x y) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ n, p (f n) ∧ q (f n) (f (n + 1)) := by
  choose! g hg using h
  have hp : ∀ n, p (g^[n] a) := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hg _ ih).1
  refine ⟨fun n => g^[n] a, rfl, fun n => ⟨hp n, ?_⟩⟩
  change q _ (g^[n + 1] a)
  rw [Function.iterate_succ_apply']
  exact (hg _ (hp n)).2

/-- Partitions into small events give middle thirds: add the pieces inside `A` one by one until one
third of the probability of `A` is reached. -/
theorem HasSmallPartitions.middleThirds (hp : HasSmallPartitions 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) : HasMiddleThirds 𝒜 μ := by
  classical
  intro A hA hpos
  obtain ⟨n, P, hP, hpart, hlt⟩ := hp (1 / 3 * μ A) (by linarith)
  let U : ℕ → Set S := fun k => A ∩ ⋃ i ∈ (Finset.univ : Finset (Fin n)).filter (·.val < k), P i
  have hU : ∀ k, U k ∈ 𝒜 := fun k => ha.inter_mem hA (ha.biUnion_mem _ fun i _ => hP i)
  have hex : ∃ k, 1 / 3 * μ A ≤ μ (U k) := by
    refine ⟨n, ?_⟩
    have : U n = A := by
      refine Set.inter_eq_self_of_subset_left fun x _ => ?_
      have hx : x ∈ ⋃ i, P i := hpart.iUnion_eq ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion₂.2 ⟨i, by simp, hi⟩
    rw [this]
    linarith
  have hk := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (m := m) hex
  generalize Nat.find hex = k at hk hmin
  rcases k with _ | k
  · have : U 0 = ∅ := by simp [U]
    rw [this, h.empty ha] at hk
    linarith
  · refine ⟨U (k + 1), hU _, Set.inter_subset_left, hk, ?_⟩
    have h1 := not_le.1 (hmin k k.lt_succ_self)
    by_cases hkn : k < n
    · have hs : U (k + 1) ⊆ U k ∪ P ⟨k, hkn⟩ := by
        rintro x ⟨hxA, hx⟩
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi) with hlt | heq
        · exact Or.inl ⟨hxA, Set.mem_iUnion₂.2 ⟨i, by simpa using hlt, hx⟩⟩
        · right
          have : i = ⟨k, hkn⟩ := Fin.ext heq
          exact this ▸ hx
      have h2 := h.mono ha (hU _) (ha.union_mem (hU k) (hP ⟨k, hkn⟩)) hs
      have h3 := h.union_le ha (hU k) (hP ⟨k, hkn⟩)
      linarith [hlt ⟨k, hkn⟩]
    · have hs : U (k + 1) ⊆ U k := by
        rintro x ⟨hxA, hx⟩
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨hxA, Set.mem_iUnion₂.2 ⟨i, by simpa using by omega, hx⟩⟩
      linarith [h.mono ha (hU _) (hU _) hs]

/-! ### Where the definitions agree -/

/-- One step of the approximation of `t` from both sides. -/
theorem HasMiddleThirds.squeeze_step (hm : HasMiddleThirds 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {L U : Set S} {t : ℝ} (hL : L ∈ 𝒜) (hU : U ∈ 𝒜) (hLU : L ⊆ U)
    (h1 : μ L ≤ t) (h2 : t ≤ μ U) :
    ∃ L' U' : Set S, L' ∈ 𝒜 ∧ U' ∈ 𝒜 ∧ L' ⊆ U' ∧ μ L' ≤ t ∧ t ≤ μ U' ∧ L ⊆ L' ∧ U' ⊆ U ∧
      μ U' - μ L' ≤ 2 / 3 * (μ U - μ L) := by
  have hD := ha.sdiff_mem hU hL
  have hd := h.sdiff ha hU hL hLU
  rcases (h.nonneg _ hD).eq_or_lt with hz | hp
  · exact ⟨L, U, hL, hU, hLU, h1, h2, subset_rfl, subset_rfl, by linarith⟩
  · obtain ⟨B, hB, hBD, hB1, hB2⟩ := hm _ hD hp
    have hLB := h.add L hL B hB (Set.disjoint_left.2 fun x hx hy => (hBD hy).2 hx)
    have hBU : L ∪ B ⊆ U := Set.union_subset hLU fun x hx => (hBD hx).1
    rcases le_total (μ (L ∪ B)) t with hle | hle
    · exact ⟨L ∪ B, U, ha.union_mem hL hB, hU, hBU, hle, h2, Set.subset_union_left, subset_rfl,
        by linarith⟩
    · exact ⟨L, L ∪ B, hL, ha.union_mem hL hB, Set.subset_union_left, h1, hle, subset_rfl, hBU,
        by linarith⟩

/-- On a σ-algebra the second definition implies the third, for finitely additive probabilities. -/
theorem HasMiddleThirds.nonAtomic (hm : HasMiddleThirds 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (hσ : IsSigmaAlgebra 𝒜) : IsNonAtomic 𝒜 μ := by
  have ha := hσ.alg
  intro A hA hpos r hr
  have ht0 : 0 ≤ r * μ A := mul_nonneg hr.1 hpos.le
  have ht1 : r * μ A ≤ μ A := mul_le_of_le_one_left hpos.le hr.2
  obtain ⟨f, hf0, hf⟩ := exists_seq_of_step
    (p := fun x : Set S × Set S => x.1 ∈ 𝒜 ∧ x.2 ∈ 𝒜 ∧ x.1 ⊆ x.2 ∧ μ x.1 ≤ r * μ A ∧
      r * μ A ≤ μ x.2)
    (q := fun x y => x.1 ⊆ y.1 ∧ y.2 ⊆ x.2 ∧ μ y.2 - μ y.1 ≤ 2 / 3 * (μ x.2 - μ x.1))
    (∅, A) ⟨ha.empty_mem, hA, Set.empty_subset _, by rw [h.empty ha]; exact ht0, ht1⟩
    (by
      rintro ⟨L, U⟩ ⟨hL, hU, hs, h1, h2⟩
      obtain ⟨L', U', h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.squeeze_step h ha hL hU hs h1 h2
      exact ⟨(L', U'), ⟨h3, h4, h5, h6, h7⟩, h8, h9, h10⟩)
  have hgap : ∀ n, μ (f n).2 - μ (f n).1 ≤ (2 / 3) ^ n * μ A := by
    intro n
    induction n with
    | zero => simp [hf0, h.empty ha]
    | succ n ih =>
      have := (hf n).2.2.2
      rw [pow_succ]
      linarith
  have hLm : Monotone fun n => (f n).1 := monotone_nat_of_le_succ fun n => (hf n).2.1
  have hUm : Antitone fun n => (f n).2 := antitone_nat_of_succ_le fun n => (hf n).2.2.1
  have hB : ⋃ n, (f n).1 ∈ 𝒜 := hσ.iUnion_mem _ fun n => (hf n).1.1
  have hBU : ∀ n, ⋃ k, (f k).1 ⊆ (f n).2 := by
    intro n x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    exact hUm (le_max_right k n) ((hf (max k n)).1.2.2.1 (hLm (le_max_left k n) hk))
  refine ⟨⋃ n, (f n).1, hB, ?_, ?_⟩
  · have := hBU 0
    rwa [hf0] at this
  · have hlim : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * μ A) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (μ A)
    have hbd : ∀ n, |μ (⋃ n, (f n).1) - r * μ A| ≤ (2 / 3 : ℝ) ^ n * μ A := by
      intro n
      have h1 := h.mono ha (hf n).1.1 hB (Set.subset_iUnion (fun n => (f n).1) n)
      have h2 := h.mono ha hB (hf n).1.2.1 (hBU n)
      have h3 := (hf n).1.2.2.2
      rw [abs_le]
      constructor <;> linarith [hgap n]
    have := ge_of_tendsto' hlim hbd
    linarith [abs_nonpos_iff.1 this]

/-- **The second and the third definition agree** for finitely additive probabilities on a
σ-algebra (Gilboa, p. 154). -/
theorem claim_11_4_thirds_iff_nonAtomic (h : IsFiniteProb 𝒜 μ) (hσ : IsSigmaAlgebra 𝒜) :
    HasMiddleThirds 𝒜 μ ↔ IsNonAtomic 𝒜 μ :=
  ⟨fun hm => hm.nonAtomic h hσ, claim_11_4_nonAtomic_thirds⟩

/-- In particular they agree when all subsets of `S` are events, Savage's case. -/
theorem claim_11_4_thirds_iff_nonAtomic_all_subsets (h : IsFiniteProb Set.univ μ) :
    HasMiddleThirds Set.univ μ ↔ IsNonAtomic Set.univ μ :=
  claim_11_4_thirds_iff_nonAtomic h isSigmaAlgebra_univ

/-- On a σ-algebra, a finitely additive probability is non-atomic iff `S` has finite partitions
into events of arbitrarily small probability. -/
theorem nonAtomic_iff_smallPartitions (h : IsFiniteProb 𝒜 μ) (hσ : IsSigmaAlgebra 𝒜) :
    IsNonAtomic 𝒜 μ ↔ HasSmallPartitions 𝒜 μ :=
  ⟨fun hn => hn.smallPartitions h hσ.alg, fun hp => (hp.middleThirds h hσ.alg).nonAtomic h hσ⟩

/-- Without atoms every event of positive probability has parts of small positive probability. -/
theorem HasNoAtoms.exists_small (hn : HasNoAtoms 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (ha : IsSetAlgebra 𝒜) {A : Set S} (hA : A ∈ 𝒜) (hpos : 0 < μ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ 𝒜, B ⊆ A ∧ 0 < μ B ∧ μ B < ε := by
  have key : ∀ n : ℕ, ∃ B ∈ 𝒜, B ⊆ A ∧ 0 < μ B ∧ μ B ≤ (1 / 2) ^ n * μ A := by
    intro n
    induction n with
    | zero => exact ⟨A, hA, subset_rfl, hpos, by simp⟩
    | succ n ih =>
      obtain ⟨B, hB, hBA, hB0, hBn⟩ := ih
      have hnot := hn B
      unfold IsAtomEvent at hnot
      push Not at hnot
      obtain ⟨C, hC, hCB, hC0, hC1⟩ := hnot hB hB0
      have h1 := h.sdiff ha hB hC hCB
      have h2 := h.mono ha hC hB hCB
      have h3 : 0 < μ C := lt_of_le_of_ne (h.nonneg C hC) (Ne.symm hC0)
      have h4 : μ C < μ B := lt_of_le_of_ne h2 hC1
      rw [pow_succ]
      rcases le_total (μ C) (1 / 2 * μ B) with hle | hle
      · exact ⟨C, hC, hCB.trans hBA, h3, by linarith⟩
      · exact ⟨B \ C, ha.sdiff_mem hB hC, Set.sdiff_subset.trans hBA, by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * μ A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (μ A)
  obtain ⟨n, hlt⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨B, hB, hBA, hB0, hBn⟩ := key n
  exact ⟨B, hB, hBA, hB0, hBn.trans_lt hlt⟩

/-- **Sierpinski's theorem**: for a σ-additive probability on a σ-algebra the first definition
implies the third. -/
theorem HasNoAtoms.nonAtomic (hn : HasNoAtoms 𝒜 μ) (h : IsFiniteProb 𝒜 μ)
    (hσ : IsSigmaAlgebra 𝒜) (hs : SigmaAdditive 𝒜 μ) : IsNonAtomic 𝒜 μ := by
  have ha := hσ.alg
  intro A hA hpos r hr
  have ht0 : 0 ≤ r * μ A := mul_nonneg hr.1 hpos.le
  have ht1 : r * μ A ≤ μ A := mul_le_of_le_one_left hpos.le hr.2
  generalize r * μ A = t at ht0 ht1
  have step : ∀ X : Set S, (X ∈ 𝒜 ∧ X ⊆ A ∧ μ X ≤ t) → ∃ Y : Set S, (Y ∈ 𝒜 ∧ Y ⊆ A ∧ μ Y ≤ t) ∧
      (X ⊆ Y ∧ ∀ C ∈ 𝒜, C ⊆ A \ X → μ (X ∪ C) ≤ t → μ C ≤ 2 * (μ Y - μ X)) := by
    rintro X ⟨hX, hXA, hXt⟩
    let T : Set ℝ := {c | ∃ C ∈ 𝒜, C ⊆ A \ X ∧ μ (X ∪ C) ≤ t ∧ μ C = c}
    have hT0 : (0 : ℝ) ∈ T :=
      ⟨∅, ha.empty_mem, Set.empty_subset _, by rwa [Set.union_empty], h.empty ha⟩
    have hTb : BddAbove T := ⟨1, by
      rintro c ⟨C, hC, -, -, rfl⟩
      exact h.le_one ha hC⟩
    have h0 : 0 ≤ sSup T := le_csSup hTb hT0
    rcases h0.eq_or_lt with hz | hp
    · refine ⟨X, ⟨hX, hXA, hXt⟩, subset_rfl, fun C hC hCA hCt => ?_⟩
      rw [sub_self, mul_zero, hz]
      exact le_csSup hTb ⟨C, hC, hCA, hCt, rfl⟩
    · obtain ⟨c, ⟨D, hD, hDA, hDt, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup ⟨0, hT0⟩ (half_lt_self hp)
      refine ⟨X ∪ D, ⟨ha.union_mem hX hD, Set.union_subset hXA fun x hx => (hDA hx).1, hDt⟩,
        Set.subset_union_left, fun C hC hCA hCt => ?_⟩
      have h1 := le_csSup hTb ⟨C, hC, hCA, hCt, rfl⟩
      rw [h.add X hX D hD (Set.disjoint_left.2 fun x hx hy => (hDA hy).2 hx)]
      linarith
  obtain ⟨f, hf0, hf⟩ := exists_seq_of_step
    (p := fun X : Set S => X ∈ 𝒜 ∧ X ⊆ A ∧ μ X ≤ t)
    (q := fun X Y => X ⊆ Y ∧ ∀ C ∈ 𝒜, C ⊆ A \ X → μ (X ∪ C) ≤ t → μ C ≤ 2 * (μ Y - μ X))
    ∅ ⟨ha.empty_mem, Set.empty_subset _, by rwa [h.empty ha]⟩ step
  have hm : Monotone f := monotone_nat_of_le_succ fun n => (hf n).2.1
  have hB : ⋃ n, f n ∈ 𝒜 := hσ.iUnion_mem _ fun n => (hf n).1.1
  have hBA : ⋃ n, f n ⊆ A := Set.iUnion_subset fun n => (hf n).1.2.1
  have hlim := (claim_11_4_sigma_additivity_iff_continuity hσ h).1 hs f (fun n => (hf n).1.1) hm
  have hle : μ (⋃ n, f n) ≤ t := le_of_tendsto' hlim fun n => (hf n).1.2.2
  refine ⟨⋃ n, f n, hB, hBA, le_antisymm hle ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  have hR := h.sdiff ha hA hB hBA
  obtain ⟨C, hC, hCR, hC0, hCε⟩ := hn.exists_small h ha (ha.sdiff_mem hA hB) (by linarith)
    (sub_pos.2 hlt)
  have h1 : ∀ n, μ C ≤ 2 * (μ (f (n + 1)) - μ (f n)) := by
    intro n
    refine (hf n).2.2 C hC (fun x hx => ⟨(hCR hx).1, fun hy =>
      (hCR hx).2 (Set.mem_iUnion.2 ⟨n, hy⟩)⟩) ?_
    have h2 := h.union_le ha (hf n).1.1 hC
    have h3 := h.mono ha (hf n).1.1 hB (Set.subset_iUnion f n)
    linarith
  have h2 : Tendsto (fun n => 2 * (μ (f (n + 1)) - μ (f n))) atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 hlim).sub hlim
    simpa using this.const_mul 2
  linarith [ge_of_tendsto' h2 h1]

/-- **For σ-additive probabilities the three definitions coincide** (Gilboa, p. 154). -/
theorem claim_11_4_sigma_additive_coincide (h : IsFiniteProb 𝒜 μ) (hσ : IsSigmaAlgebra 𝒜)
    (hs : SigmaAdditive 𝒜 μ) :
    (HasNoAtoms 𝒜 μ ↔ HasMiddleThirds 𝒜 μ) ∧ (HasMiddleThirds 𝒜 μ ↔ IsNonAtomic 𝒜 μ) :=
  ⟨⟨fun hn => claim_11_4_nonAtomic_thirds (hn.nonAtomic h hσ hs), claim_11_4_thirds_noAtoms⟩,
    claim_11_4_thirds_iff_nonAtomic h hσ⟩

end Gilboa.QualitativeProbability
