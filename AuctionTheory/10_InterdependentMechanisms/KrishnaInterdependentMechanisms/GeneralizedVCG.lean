/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.ThresholdPrices
import KrishnaEnglishEfficiency.ValuationExamples

/-!
# The generalized VCG mechanism

Krishna, *Auction Theory*, Section 10.1, pp. 148-150. Values are the interdependent valuations of
Chapter 9 (`Valuations`), with signals in `[0, ω_i]`.

* `generalizedVCG V`: the mechanism `(Q*, M*)` of (10.2) and (10.3); `equation_10_3` identifies the
  payment with the printed formula, in which `y_i(x_{-i})` is an infimum.
* `proposition_10_1`: under the single crossing condition, truth-telling is an efficient ex post
  equilibrium. The condition is about ties of the highest values only, and the maximum may change
  hands along the way; `singleCrossing_raise` of Chapter 9 deals with that.
* `claim_10_price` and `claim_10_price_printed_false`: the winner pays `v_j(y_i(x_{-i}), x_{-i})`
  for some other buyer `j` if `y_i(x_{-i}) > 0`, but not always if `y_i(x_{-i}) = 0`.
* `claim_10_second_highest`: paying the second-highest value at the reports is not incentive
  compatible. `claim_10_report_threshold`: a step in the proof of Proposition 10.1 that is not
  literally true. `claim_10_not_anonymous`: the mechanism is neither anonymous nor detail free.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- The signals `[0, ω_i]` of buyer `i`. -/
abbrev SignalOf (V : Valuations ι) (i : ι) : Type := Set.Icc (0 : ℝ) (V.ω i)

/-- The values as functions of the profiles of signals. -/
def valueOf (V : Valuations ι) (i : ι) (x : ∀ j, SignalOf V j) : ℝ := V.v i fun j => (x j : ℝ)

/-- A profile of signals lies in the box `∏ [0, ω_i]`. -/
theorem signal_mem_box (V : Valuations ι) (x : ∀ j, SignalOf V j) :
    (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩

variable [DecidableEq ι]

omit [Fintype ι] in
theorem coe_update {ω : ι → ℝ} (x : ∀ j, Set.Icc (0 : ℝ) (ω j)) (i : ι)
    (z : Set.Icc (0 : ℝ) (ω i)) :
    (fun j => ((Function.update x i z j : Set.Icc (0 : ℝ) (ω j)) : ℝ)) =
      Function.update (fun j => (x j : ℝ)) i z := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem valueOf_update (V : Valuations ι) (k : ι) (x : ∀ j, SignalOf V j) (i : ι)
    (z : SignalOf V i) : valueOf V k (Function.update x i z) =
      V.v k (Function.update (fun j => (x j : ℝ)) i z) := by
  rw [valueOf, coe_update]

/-- **The generalized VCG mechanism** `(Q*, M*)` (Krishna, (10.2) and (10.3), p. 148). The object
goes to a buyer with the highest value at the reported signals, with equal probability if there are
several. The winner pays his value at the smallest signal with which his value would still be the
highest, given the reports of the others. Nobody else pays. -/
noncomputable def generalizedVCG (V : Valuations ι) : Mechanism (SignalOf V) :=
  thresholdMechanism (valueOf V) (equalShare (valueOf V))

/-- A buyer's value is increasing in his own signal. -/
theorem valueOf_strictMono (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι) :
    StrictMono fun z => valueOf V i (Function.update x i z) := by
  intro z z' h
  have hx := signal_mem_box V x
  have hz : (z : ℝ) < z' := h
  simp only [valueOf_update]
  refine V.v_strict i (Valuations.update_mem_Icc hx z.2) (Valuations.update_mem_Icc hx z'.2)
    (fun k => ?_) (by simpa using hz)
  by_cases hk : k = i
  · subst hk; simpa using hz.le
  · simp [hk]

/-- Values depend continuously on one signal. -/
theorem valueOf_continuous (V : Valuations ι) (x : ∀ j, SignalOf V j) (i k : ι) :
    Continuous fun z : SignalOf V i => valueOf V k (Function.update x i z) := by
  simp only [valueOf_update]
  have h1 : Continuous fun z : SignalOf V i => Function.update (fun j => (x j : ℝ)) i (z : ℝ) :=
    continuous_const.update i continuous_subtype_val
  exact continuousOn_univ.1 ((V.v_cont k).comp h1.continuousOn fun z _ =>
    Valuations.update_mem_Icc (signal_mem_box V x) z.2)

/-- If buyer `i` can have the highest value, there is a smallest signal with which he does. -/
theorem exists_least_top (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι)
    (h : ∃ z : SignalOf V i, ∀ k,
      valueOf V k (Function.update x i z) ≤ valueOf V i (Function.update x i z)) :
    ∃ y, IsLeast {z : SignalOf V i | ∀ k,
      valueOf V k (Function.update x i z) ≤ valueOf V i (Function.update x i z)} y := by
  refine IsCompact.exists_isLeast ?_ h
  refine IsClosed.isCompact ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k =>
    isClosed_le (valueOf_continuous V x i k) (valueOf_continuous V x i i)

/-- **A buyer with a maximal value has the only maximal value when his signal alone is higher.**
This global form of the crossing condition is what the mechanism needs; the single crossing
condition implies it (`crossesOnce_of_singleCrossing`). -/
def CrossesOnce (V : Valuations ι) : Prop :=
  ∀ x ∈ V.box, ∀ j, IsMaximal V.v x j → ∀ t, x j < t → t ≤ V.ω j → ∀ i, i ≠ j →
    V.v i (Function.update x j t) < V.v j (Function.update x j t)

/-- The single crossing condition of derivatives gives the global condition, also when the identity
of the others with the highest value changes along the way. -/
theorem crossesOnce_of_singleCrossing {V : Valuations ι} (hV : V.SingleCrossing) :
    CrossesOnce V := fun _ hx _ hj _ ht ht' _ hij =>
  Valuations.singleCrossing_raise hV hx hj ht ht' hij

/-- Under the global crossing condition the rule (10.2) has sharp thresholds. -/
theorem sharpThresholds_of_crossesOnce [Nonempty ι] {V : Valuations ι}
    (hV : CrossesOnce V) : SharpThresholds (equalShare (valueOf V)) := by
  refine sharpThresholds_equalShare (fun x i z h hz k hk => ?_) fun x i h => ?_
  · rw [valueOf_update, valueOf_update]
    exact hV _ (signal_mem_box V x) i (fun l => h l) z hz z.2.2 k hk
  · exact exists_least_top V x i ⟨x i, by simpa only [Function.update_eq_self] using h⟩

/-- Truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism under the
global crossing condition. -/
theorem proposition_10_1_crossesOnce [Nonempty ι] {V : Valuations ι} (hV : CrossesOnce V) :
    IsExPostEq (generalizedVCG V) (valueOf V) (truthful (SignalOf V)) ∧
      EfficientRule (valueOf V) (generalizedVCG V).alloc :=
  ⟨(threshold_exPost (fun x i => (valueOf_strictMono V x i).monotone)
    (sharpThresholds_of_crossesOnce hV)).1, efficientRule_equalShare _⟩

/-- **Proposition 10.1** (Krishna, p. 149). If the valuations satisfy the single crossing condition,
truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism. -/
theorem proposition_10_1 [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing) :
    IsExPostEq (generalizedVCG V) (valueOf V) (truthful (SignalOf V)) ∧
      EfficientRule (valueOf V) (generalizedVCG V).alloc :=
  proposition_10_1_crossesOnce (crossesOnce_of_singleCrossing hV)

/-- In the truth-telling equilibrium no buyer ever has a negative payoff (Krishna, p. 149). -/
theorem proposition_10_1_nonneg [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing)
    (x : ∀ j, SignalOf V j) (i : ι) :
    0 ≤ outcomePayoff (generalizedVCG V) (valueOf V) i x x :=
  (threshold_exPost (fun x i => (valueOf_strictMono V x i).monotone)
    (sharpThresholds_of_crossesOnce (crossesOnce_of_singleCrossing hV))).2 x i

/-- **Proposition 10.1 as a statement about games of incomplete information**: truth-telling is an
ex post equilibrium in the sense of Appendix F for every joint distribution of the signals for which
interim payoffs exist. -/
theorem proposition_10_1_game [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing)
    (S : SignalStructure (SignalOf V))
    (hint : (mechanismGame (generalizedVCG V) (valueOf V) S).InterimIntegrable
      (truthful (SignalOf V))) :
    (mechanismGame (generalizedVCG V) (valueOf V) S).IsExPost (truthful (SignalOf V)) :=
  (proposition_10_1 hV).1.isExPost S hint

/-! ### The price -/

/-- The printed set in the definition of `y_i(x_{-i})`: the signals `z_i` in `[0, ω_i]` at which
the value of buyer `i` is at least as high as all others. -/
def topSignals (V : Valuations ι) (i : ι) (x : ι → ℝ) : Set ℝ :=
  {z | z ∈ Set.Icc 0 (V.ω i) ∧
    ∀ j, j ≠ i → V.v j (Function.update x i z) ≤ V.v i (Function.update x i z)}

/-- The smallest winning signal of the mechanism is the infimum in the definition of
`y_i(x_{-i})`, if buyer `i` can have the highest value at all; the infimum is attained. -/
theorem pivotalSignal_isLeast (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι)
    (h : (topSignals V i fun j => (x j : ℝ)).Nonempty) :
    IsLeast (topSignals V i fun j => (x j : ℝ))
      (pivotalSignal (equalShare (valueOf V)) i x : ℝ) := by
  have hiff : ∀ z : SignalOf V i, (∀ k,
      valueOf V k (Function.update x i z) ≤ valueOf V i (Function.update x i z)) ↔
        (z : ℝ) ∈ topSignals V i fun j => (x j : ℝ) := by
    intro z
    simp only [valueOf_update]
    refine ⟨fun h => ⟨z.2, fun j _ => h j⟩, fun h k => ?_⟩
    by_cases hk : k = i
    · rw [hk]
    · exact h.2 k hk
  obtain ⟨z, hz⟩ := h
  obtain ⟨y, hy⟩ := exists_least_top V x i ⟨⟨z, hz.1⟩, (hiff _).2 hz⟩
  rw [pivotalSignal_eq (by simpa only [equalShare_pos_iff] using hy)]
  exact ⟨(hiff y).1 hy.1, fun z hz => hy.2 ((hiff ⟨z, hz.1⟩).2 hz)⟩

/-- **(10.3)** (Krishna, p. 148): the winner pays `v_i(y_i(x_{-i}), x_{-i})`, where `y_i(x_{-i})` is
the infimum of the signals `z_i` with `v_i(z_i, x_{-i}) ≥ max_{j ≠ i} v_j(z_i, x_{-i})`. The
expected payment at the reports `x` is this price times the probability of getting the object. -/
theorem equation_10_3 (V : Valuations ι) (x : ∀ j, SignalOf V j) (i : ι) :
    (generalizedVCG V).pay x i = (generalizedVCG V).alloc x i *
      V.v i (Function.update (fun j => (x j : ℝ)) i
        (sInf (topSignals V i fun j => (x j : ℝ)))) := by
  change equalShare (valueOf V) x i * _ = equalShare (valueOf V) x i * _
  by_cases h : ∀ k, valueOf V k x ≤ valueOf V i x
  · have hne : (topSignals V i fun j => (x j : ℝ)).Nonempty :=
      ⟨x i, (x i).2, fun j _ => by rw [Function.update_eq_self]; exact h j⟩
    rw [valueOf_update, (pivotalSignal_isLeast V x i hne).csInf_eq]
  · have h0 : equalShare (valueOf V) x i = 0 :=
      le_antisymm (not_lt.1 fun hp => h (equalShare_pos_iff.1 hp))
        (have : Nonempty ι := ⟨i⟩; (efficientRule_equalShare (valueOf V) x).1.1 i)
    rw [h0, zero_mul, zero_mul]

/-- **The price is another buyer's value** (Krishna, p. 149): if `y_i(x_{-i}) > 0`, then
`v_i(y_i(x_{-i}), x_{-i}) = v_j(y_i(x_{-i}), x_{-i})` for a buyer `j ≠ i`, and this is
the highest of the others' values. -/
theorem claim_10_price (V : Valuations ι) (x : ι → ℝ) (hx : x ∈ V.box) (i : ι) {y : ℝ}
    (hy : IsLeast (topSignals V i x) y) (h0 : 0 < y) :
    ∃ j, j ≠ i ∧ V.v j (Function.update x i y) = V.v i (Function.update x i y) := by
  have hyI := hy.1.1
  let S : Set ℝ := ⋃ j ∈ {j | j ≠ i}, {z ∈ Set.Icc 0 (V.ω i) |
    V.v i (Function.update x i z) ≤ V.v j (Function.update x i z)}
  have hc : ∀ k, ContinuousOn (fun z => V.v k (Function.update x i z)) (Set.Icc 0 (V.ω i)) :=
    fun k => (V.v_cont k).comp (Continuous.continuousOn (f := Function.update x i)
      (continuous_const.update i continuous_id)) fun z hz => Valuations.update_mem_Icc hx hz
  have hS : IsClosed S := (Set.toFinite _).isClosed_biUnion fun j _ =>
    isClosed_Icc.isClosed_le (hc i) (hc j)
  have hsub : Set.Ico 0 y ⊆ S := by
    intro z hz
    have hzI : z ∈ Set.Icc 0 (V.ω i) := ⟨hz.1, hz.2.le.trans hyI.2⟩
    by_contra hn
    refine absurd (hy.2 (show z ∈ topSignals V i x from ⟨hzI, fun j hj => ?_⟩)) (not_le.2 hz.2)
    by_contra hlt
    exact hn (Set.mem_biUnion (show j ∈ {j | j ≠ i} from hj) ⟨hzI, (not_le.1 hlt).le⟩)
  have hmem : y ∈ S := by
    have := closure_mono hsub
    rw [closure_Ico h0.ne, hS.closure_eq] at this
    exact this ⟨h0.le, le_rfl⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 hmem
  exact ⟨j, hj, le_antisymm (hy.1.2 j hj) h.2⟩

omit [DecidableEq ι] in
/-- Linear valuations satisfy the single crossing condition if every signal has the largest
coefficient in the value of its owner. -/
theorem linear_singleCrossing {a : ι → ι → ℝ} {ω : ι → ℝ} {hω : ∀ i, 0 < ω i}
    {h0 : ∀ i j, 0 ≤ a i j} {h1 : ∀ i, 0 < a i i} (h : ∀ i j, i ≠ j → a i j < a j j) :
    (Valuations.linear a ω hω h0 h1).SingleCrossing := fun i j hij _ _ _ _ => h i j hij

/-- Three buyers, `v_1 = x_1 + 0.9 x_2 + 0.9 x_3`, `v_2 = x_2`, `v_3 = x_3`, with signals in
`[0, 1]`. -/
noncomputable def zeroThresholdValues : Valuations (Fin 3) :=
  Valuations.linear (fun i j => if i = j then 1 else if i = 0 then 9 / 10 else 0) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> norm_num) fun i => by norm_num

/-- **The price need not be another buyer's value** if `y_i(x_{-i}) = 0` (Krishna, p. 149, where the
winner is said to pay `v_j(y_i(x_{-i}), x_{-i})`). The single crossing condition holds in the
example. At the signals `(0, 1, 1)` buyer 1 has the only highest value, `9/5`, with his lowest
signal. The mechanism asks him to pay all of it, while the others' values are `1`. -/
theorem claim_10_price_printed_false : zeroThresholdValues.SingleCrossing ∧
    ∃ x : ∀ j, SignalOf zeroThresholdValues j,
      (generalizedVCG zeroThresholdValues).alloc x 0 = 1 ∧
      (generalizedVCG zeroThresholdValues).pay x 0 = 9 / 5 ∧
      IsLeast (topSignals zeroThresholdValues 0 fun j => (x j : ℝ)) 0 ∧
      ∀ j, j ≠ 0 → zeroThresholdValues.v j (Function.update (fun j => (x j : ℝ)) 0 0) = 1 := by
  refine ⟨linear_singleCrossing fun i j hij => by
    simp only [hij, ↓reduceIte]; split_ifs <;> norm_num,
    fun j => if j = 0 then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩, ?_⟩
  set x : ∀ j, SignalOf zeroThresholdValues j :=
    fun j => if j = 0 then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩ with hx
  have hv : ∀ (i : Fin 3) (z : Fin 3 → ℝ), zeroThresholdValues.v i z =
      if i = 0 then z 0 + 9 / 10 * z 1 + 9 / 10 * z 2 else z i := by
    intro i z
    change ∑ j, (if i = j then (1 : ℝ) else if i = 0 then 9 / 10 else 0) * z j = _
    fin_cases i <;> simp [Fin.sum_univ_three]
  have hx0 : (fun j => (x j : ℝ)) = fun j => if j = 0 then 0 else 1 := by
    funext j
    by_cases h : j = 0 <;> simp [hx, h]
  have hu : Function.update (fun j => (x j : ℝ)) 0 0 = fun j => if j = 0 then 0 else 1 := by
    rw [hx0]
    exact Function.update_eq_self_iff.2 (by simp)
  have hl : IsLeast (topSignals zeroThresholdValues 0 fun j => (x j : ℝ)) 0 := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, fun j hj => ?_⟩, fun z hz => hz.1.1⟩
    rw [hu, hv, hv]
    simp [hj]
    norm_num
  have ha : (generalizedVCG zeroThresholdValues).alloc x 0 = 1 := by
    refine (equation_10_2 _ x 0).1 fun k hk => ?_
    rw [valueOf, valueOf, hx0, hv, hv]
    simp [hk]
    norm_num
  refine ⟨ha, ?_, hl, fun j hj => ?_⟩
  · rw [equation_10_3, ha, hl.csInf_eq, hu, hv]
    simp
    norm_num
  · rw [hu, hv]
    simp [hj]

/-! ### Remarks -/

/-- Two buyers with the values `v_1 = x_1 + b x_2`, `v_2 = b x_1 + x_2` and signals in `[0, 1]`. -/
def symmetricLinear (b : ℝ) (hb : 0 ≤ b) : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 1 else b) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> linarith) fun i => by norm_num

theorem symmetricLinear_v (b : ℝ) (hb : 0 ≤ b) (x : Fin 2 → ℝ) :
    (symmetricLinear b hb).v 0 x = x 0 + b * x 1 ∧
      (symmetricLinear b hb).v 1 x = b * x 0 + x 1 := by
  constructor
  · change ∑ j, (if (0 : Fin 2) = j then (1 : ℝ) else b) * x j = _
    simp [Fin.sum_univ_two]
  · change ∑ j, (if (1 : Fin 2) = j then (1 : ℝ) else b) * x j = _
    simp [Fin.sum_univ_two]

theorem symmetricLinear_singleCrossing (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    (symmetricLinear b hb).SingleCrossing :=
  linear_singleCrossing fun i j hij => by simpa only [hij, ↓reduceIte] using hb1

/-- The efficient rule with the *second-highest value at the reported signals* as the price. -/
noncomputable def secondHighestValue (V : Valuations ι) : Mechanism (SignalOf V) where
  alloc := equalShare (valueOf V)
  pay x i := equalShare (valueOf V) x i * rivalBid (fun k => valueOf V k x) i

/-- A profile of two signals. -/
def pairOf (V : Valuations (Fin 2)) (s : SignalOf V 0) (t : SignalOf V 1) : ∀ j, SignalOf V j :=
  Fin.cons (α := SignalOf V) s
    (Fin.cons (α := fun j : Fin 1 => SignalOf V j.succ) t fun k => k.elim0)

theorem pairOf_update (V : Valuations (Fin 2)) (s s' : SignalOf V 0) (t : SignalOf V 1) :
    Function.update (pairOf V s t) 0 s' = pairOf V s' t := by
  funext j
  fin_cases j <;> rfl

/-- **Why the winner does not pay the second-highest value** (Krishna, pp. 148-149): he would gain
by reporting a lower signal, which lowers the price. With `v_1 = x_1 + x_2 / 2` and
`v_2 = x_1 / 2 + x_2` truth-telling is not an ex post equilibrium of that mechanism, although the
single crossing condition holds. -/
theorem claim_10_second_highest :
    (symmetricLinear (1 / 2) (by norm_num)).SingleCrossing ∧
      ¬ IsExPostEq (secondHighestValue (symmetricLinear (1 / 2) (by norm_num)))
        (valueOf (symmetricLinear (1 / 2) (by norm_num))) (truthful _) := by
  refine ⟨symmetricLinear_singleCrossing _ _ (by norm_num), fun h => ?_⟩
  set V := symmetricLinear (1 / 2) (by norm_num) with hV
  have hv := symmetricLinear_v (1 / 2) (by norm_num)
  rw [← hV] at hv
  let s : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → SignalOf V 0 := fun r hr => ⟨r, hr⟩
  let t : SignalOf V 1 := ⟨1 / 2, by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  -- buyer 1 wins with any report `r > 1/2`, at the price `r / 2 + 1 / 2`
  have key : ∀ (r r' : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr' : r' ∈ Set.Icc (0 : ℝ) 1),
      1 / 2 < r' → outcomePayoff (secondHighestValue V) (valueOf V) 0 (pairOf V (s r' hr') t)
        (pairOf V (s r hr) t) = r + 1 / 4 - (r' / 2 + 1 / 2) := by
    intro r r' hr hr' h1
    have v0 : ∀ (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1),
        valueOf V 0 (pairOf V (s r hr) t) = r + 1 / 4 := fun r hr =>
      ((hv _).1).trans (by change r + 1 / 2 * (1 / 2) = _; ring)
    have v1 : valueOf V 1 (pairOf V (s r' hr') t) = r' / 2 + 1 / 2 :=
      ((hv _).2).trans (by change 1 / 2 * r' + 1 / 2 = _; ring)
    have ha : equalShare (valueOf V) (pairOf V (s r' hr') t) 0 = 1 := by
      refine (equation_10_2 _ _ 0).1 fun k hk => ?_
      have : k = 1 := by omega
      rw [this, v0, v1]
      linarith
    simp only [outcomePayoff, secondHighestValue, ha]
    rw [rivalBid_two (by simp) _ (show (1 : Fin 2) ≠ 0 by decide), v0, v1]
    ring
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := h (pairOf V (s 1 m1) t) 0 (s (3 / 4) m2)
  rw [playAt_truthful, pairOf_update, key _ _ m1 m2 (by norm_num),
    key _ _ m1 m1 (by norm_num)] at h1
  norm_num at h1

/-- **A step in the proof of Proposition 10.1** (Krishna, p. 149). For a buyer `i` who should win
it is said that a report `z_i ≤ y_i(x_{-i})` gives him no surplus. At `z_i = y_i(x_{-i})` there is a
tie, and he gets the object with positive probability at a price below his value. With private
values `v_i = x_i`, the signals `(1, 1/2)` and the report `1/2 = y_1(x_2)` buyer 1's payoff is
`1/4`. (It is not above his payoff from the truth, `1/2`, so the proposition is not affected.) -/
theorem claim_10_report_threshold :
    ∃ x : ∀ j, SignalOf (symmetricLinear 0 le_rfl) j, ∃ z : SignalOf (symmetricLinear 0 le_rfl) 0,
      IsLeast (topSignals (symmetricLinear 0 le_rfl) 0 fun j => (x j : ℝ)) z ∧
      outcomePayoff (generalizedVCG (symmetricLinear 0 le_rfl)) (valueOf _) 0
        (Function.update x 0 z) x = 1 / 4 ∧
      outcomePayoff (generalizedVCG (symmetricLinear 0 le_rfl)) (valueOf _) 0 x x = 1 / 2 := by
  set V := symmetricLinear 0 le_rfl with hV
  have hv := symmetricLinear_v 0 le_rfl
  rw [← hV] at hv
  simp only [zero_mul, add_zero, zero_add] at hv
  let s : SignalOf V 0 := ⟨1, zero_le_one, le_rfl⟩
  let z : SignalOf V 0 := ⟨1 / 2, by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  let t : SignalOf V 1 := ⟨1 / 2, by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  have hu : ∀ r : ℝ, Function.update (fun j => (pairOf V s t j : ℝ)) 0 r = ![r, 1 / 2] := by
    intro r
    funext j
    fin_cases j <;> rfl
  have hl : IsLeast (topSignals V 0 fun j => (pairOf V s t j : ℝ)) z := by
    refine ⟨⟨z.2, fun j hj => ?_⟩, fun r hr => ?_⟩
    · have : j = 1 := by omega
      rw [this, hu, (hv _).1, (hv _).2]
      change (1 / 2 : ℝ) ≤ 1 / 2
      exact le_rfl
    · have := hr.2 1 (by decide)
      rw [hu, (hv _).1, (hv _).2] at this
      exact this
  have hl' : IsLeast {r | 0 < equalShare (valueOf V) (Function.update (pairOf V s t) 0 r) 0} z := by
    simp only [equalShare_pos_iff, valueOf_update, hu, Fin.forall_fin_two, (hv _).1, (hv _).2]
    refine ⟨⟨le_rfl, le_rfl⟩, fun r hr => hr.2⟩
  refine ⟨pairOf V s t, z, hl, ?_, ?_⟩
  · have e := threshold_payoff (v := valueOf V) hl' z
    rw [generalizedVCG, e, (equation_10_2 _ _ 0).2.2]
    · have hf : (Finset.univ.filter fun k => valueOf V k (Function.update (pairOf V s t) 0 z) =
          valueOf V 0 (Function.update (pairOf V s t) 0 z)) = Finset.univ := by
        refine Finset.filter_true_of_mem fun k _ => ?_
        rw [valueOf_update, valueOf_update, hu]
        fin_cases k
        · rfl
        · exact ((hv ![(z : ℝ), 1 / 2]).2).trans (hv ![(z : ℝ), 1 / 2]).1.symm
      rw [hf, valueOf_update, hu, (hv _).1]
      have : valueOf V 0 (pairOf V s t) = 1 := (hv _).1
      rw [this]
      simp
      norm_num
    · simp only [valueOf_update, hu, Fin.forall_fin_two, (hv _).1, (hv _).2]
      exact ⟨le_rfl, le_rfl⟩
  · have e := threshold_payoff (v := valueOf V) hl' s
    rw [pairOf_update] at e
    rw [generalizedVCG, e, (equation_10_2 _ _ 0).1 fun k hk => ?_]
    · rw [valueOf_update, hu, (hv _).1]
      have : valueOf V 0 (pairOf V s t) = 1 := (hv _).1
      rw [this]
      simp
      norm_num
    · have : k = 1 := by omega
      rw [this]
      refine ((hv _).2).trans_lt (lt_of_lt_of_eq ?_ (hv _).1.symm)
      change (1 / 2 : ℝ) < 1
      norm_num

/-- Two buyers with the values `v_1 = 2 x_1`, `v_2 = x_2` and signals in `[0, 1]`. -/
def doubledFirst : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then (if i = 0 then 2 else 1) else 0) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> norm_num) fun i => by
      simp only [↓reduceIte]; split_ifs <;> norm_num

/-- **The mechanism is neither anonymous nor detail free** (Krishna, p. 150). When both buyers
report the signal `1`, the object goes to buyer 1 for sure if `v_1 = 2 x_1` and `v_2 = x_2`: the
same report is treated differently. With `v_1 = x_1` and `v_2 = x_2` each buyer gets it with
probability `1/2` at the same reports: the rules depend on the valuation functions. -/
theorem claim_10_not_anonymous :
    (generalizedVCG doubledFirst).alloc (fun _ => ⟨1, zero_le_one, le_rfl⟩) 0 = 1 ∧
      (generalizedVCG doubledFirst).alloc (fun _ => ⟨1, zero_le_one, le_rfl⟩) 1 = 0 ∧
      ∀ i, (generalizedVCG (symmetricLinear 0 le_rfl)).alloc
        (fun _ => ⟨1, zero_le_one, le_rfl⟩) i = 1 / 2 := by
  have hv : ∀ x : Fin 2 → ℝ, doubledFirst.v 0 x = 2 * x 0 ∧ doubledFirst.v 1 x = x 1 := by
    intro x
    constructor
    · change ∑ j, (if (0 : Fin 2) = j then (if (0 : Fin 2) = 0 then (2 : ℝ) else 1) else 0) *
        x j = _
      simp
    · change ∑ j, (if (1 : Fin 2) = j then (if (1 : Fin 2) = 0 then (2 : ℝ) else 1) else 0) *
        x j = _
      simp
  have hlt : valueOf doubledFirst 1 (fun _ => ⟨1, zero_le_one, le_rfl⟩) <
      valueOf doubledFirst 0 (fun _ => ⟨1, zero_le_one, le_rfl⟩) := by
    rw [valueOf, valueOf, (hv _).1, (hv _).2]
    norm_num
  refine ⟨(equation_10_2 _ _ 0).1 fun k hk => ?_, (equation_10_2 _ _ 1).2.1 ⟨0, hlt⟩, fun i => ?_⟩
  · have : k = 1 := by omega
    rw [this]; exact hlt
  · have h1 : ∀ i, valueOf (symmetricLinear 0 le_rfl) i
        (fun _ => ⟨1, zero_le_one, le_rfl⟩) = 1 := by
      intro i
      have := symmetricLinear_v 0 le_rfl fun _ => 1
      fin_cases i
      · exact this.1.trans (by simp)
      · exact this.2.trans (by simp)
    refine ((equation_10_2 _ _ i).2.2 fun k => by rw [h1, h1]).trans ?_
    simp [h1]

end Krishna.InterdependentMechanisms
