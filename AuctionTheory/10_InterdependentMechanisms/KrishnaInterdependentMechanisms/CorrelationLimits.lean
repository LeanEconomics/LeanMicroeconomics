/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.FullExtraction

/-!
# How much correlation full extraction needs

Krishna, *Auction Theory*, p. 153.

* `information_rent`: if two signals of a buyer lead to the same beliefs about the others, the
  higher type has an expected payoff at least that of the lower type plus the expected difference
  of the values when the lower one wins.
* `no_extraction_of_equal_beliefs`: therefore no mechanism extracts all surplus.
* `independent_beliefs`, `independent_rank`, `independent_no_extraction`: independent signals. All
  rows of `Π_i` are equal, its rank is one, and extraction fails.
* `rank_two_signals`, `claim_10_two_signals`: if every buyer has two signals, the slightest
  dependence is enough: with two buyers, both matrices have full rank if and only if the signals are
  not independent.
* `claim_10_slightest_correlation_printed_false`: with three signals it is not. Signals are
  correlated and values satisfy (10.4), but every mechanism earns less than the expected highest
  value.
* `full_rank_columns_false`: "full rank" in Proposition 10.2 must mean `t_i`, the number of
  rows, not the largest rank that the size of the matrix allows.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X B : ι → Type*} [∀ i, Fintype (X i)]
  {P : SignalLaw X}

/-- **Information rents.** Let the signals `s` and `z` of buyer `i` give the same beliefs. In a
Bayesian-Nash equilibrium the expected payoff at `z` is at least the expected payoff at `s` plus the
expected value of the difference `v_i(z, x_{-i}) - v_i(s, x_{-i})` times the probability that `s`
gets the object. -/
theorem information_rent {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (h : IsBayesEq P Γ v β) {i : ι} {s z : X i} (hb : P.beliefs i s = P.beliefs i z) :
    interimPayoff P Γ v β i s (β i s) + ∑ y, P.beliefs i s y *
        (Γ.alloc (playAt β (glue i s y)) i * (v i (glue i z y) - v i (glue i s y))) ≤
      interimPayoff P Γ v β i z (β i z) := by
  refine le_trans (le_of_eq ?_) (h i z (β i s))
  rw [interimPayoff_self, interimPayoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : Function.update (playAt β (glue i z y)) i (β i s) = playAt β (glue i s y) := by
    rw [← playAt_update_signal, glue_update]
  rw [this, hb, outcomePayoff, outcomePayoff]
  ring

/-- **Extraction fails when two signals give the same beliefs.** Suppose that buyer `i` has the same
beliefs with `s` and `z`, that `z` is never worse than `s`, and that at some `(s, y)` of positive
probability buyer `i` has the only highest value and `z` is better than `s`. Then every mechanism
with feasible allocations and with a Bayesian-Nash equilibrium in which no expected payoff is
negative earns less than the expected highest value. -/
theorem no_extraction_of_equal_beliefs {v : ι → (∀ j, X j) → ℝ} (hv : ∀ i x, 0 ≤ v i x) {i : ι}
    {s z : X i} (hb : P.beliefs i s = P.beliefs i z) (hz : 0 < P.marginal i z)
    (hle : ∀ y, v i (glue i s y) ≤ v i (glue i z y)) {y : OthersSignals X i}
    (hy : 0 < P.p (glue i s y)) (hlt : v i (glue i s y) < v i (glue i z y))
    (hmax : ∀ j, j ≠ i → v j (glue i s y) < v i (glue i s y)) (hpos : 0 < v i (glue i s y))
    {Γ : Mechanism B} {β : ∀ i, X i → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (h : IsBayesEq P Γ v β) (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) :
    revenue P Γ β < surplus P v := by
  refine lt_of_le_of_ne (revenue_le_surplus hv hf hir) fun he => ?_
  obtain ⟨h0, h1⟩ := extraction_consequences hv hf hir he
  have hr := information_rent h hb
  rw [h0 i z hz] at hr
  set a := Γ.alloc (playAt β (glue i s y))
  have ha : a ∈ saleAlloc ι := hf _
  have hs := h1 _ hy
  have hsup : ⨆ j, v j (glue i s y) = v i (glue i s y) := by
    have : Nonempty ι := ⟨i⟩
    refine le_antisymm (ciSup_le fun j => ?_)
      (le_ciSup (Finite.bddAbove_range fun j => v j (glue i s y)) i)
    by_cases hj : j = i
    · rw [hj]
    · exact (hmax j hj).le
  have hai : 0 < a i := by
    refine lt_of_le_of_ne (ha.1 i) fun h2 => ?_
    rw [hsup] at hs
    -- if `i` gets nothing, the object goes to buyers with lower values, or to nobody
    have h3 : ∀ j ∈ Finset.univ, a j * v j (glue i s y) ≤ a j * v i (glue i s y) := by
      intro j _
      by_cases hj : j = i
      · rw [hj]
      · exact mul_le_mul_of_nonneg_left (hmax j hj).le (ha.1 j)
    have h4 := Finset.sum_le_sum h3
    rw [hs, ← Finset.sum_mul] at h4
    have h5 : ∑ j, a j = 1 := le_antisymm ha.2 (by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) hpos
      linarith)
    have h6 : ∀ j ∈ Finset.univ, a j * v j (glue i s y) = a j * v i (glue i s y) :=
      (Finset.sum_eq_sum_iff_of_le h3).1 (by rw [hs, ← Finset.sum_mul, h5, one_mul])
    have h7 : ∀ j, a j = 0 := by
      intro j
      by_cases hj : j = i
      · rw [hj, ← h2]
      · by_contra hc
        exact (hmax j hj).ne (mul_left_cancel₀ hc (h6 j (Finset.mem_univ j)))
    simp [h7] at h5
  have hbel : 0 < P.beliefs i s y :=
    div_pos hy (hy.trans_le (by simpa using P.p_le_marginal i (glue i s y)))
  have h8 : 0 < ∑ y, P.beliefs i s y * (Γ.alloc (playAt β (glue i s y)) i *
      (v i (glue i z y) - v i (glue i s y))) :=
    Finset.sum_pos' (fun y _ => mul_nonneg (P.beliefs_nonneg i s y)
      (mul_nonneg ((hf _).1 i) (sub_nonneg.2 (hle y))))
      ⟨y, Finset.mem_univ y, mul_pos hbel (mul_pos hai (sub_pos.2 hlt))⟩
  linarith [hir i s]

/-- With beliefs that are the same at two signals, `Π_i` does not have full row rank. -/
theorem rank_ne_of_equal_beliefs {i : ι} {s z : X i} (hsz : s ≠ z)
    (hb : P.beliefs i s = P.beliefs i z) : (P.beliefs i).rank ≠ Fintype.card (X i) := by
  classical
  intro h
  obtain ⟨c, hc⟩ := exists_lottery h fun t => if t = s then 1 else 0
  have h1 := hc s
  have h2 := hc z
  rw [← hb, h1] at h2
  simp [hsz.symm] at h2

/-! ### Independent signals -/

variable (P) in
/-- The signals are independent: the joint probabilities are the products of the marginal ones. -/
def SignalLaw.Independent : Prop := ∀ x, P.p x = ∏ i, P.marginal i (x i)

/-- **Independent signals give the same beliefs at every signal**, the product of the marginal
probabilities of the others' signals. -/
theorem independent_beliefs (h : P.Independent) {i : ι} {s : X i} (hs : 0 < P.marginal i s)
    (y : OthersSignals X i) : P.beliefs i s y = ∏ j : {j // j ≠ i}, P.marginal j (y j) := by
  refine mul_left_cancel₀ hs.ne' ?_
  rw [P.marginal_mul_beliefs, h, Fintype.prod_eq_mul_prod_subtype_ne _ i, glue_self]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [glue_ne]

/-- The rank of `Π_i` is at least one. -/
theorem one_le_rank {i : ι} {s : X i} (hs : 0 < P.marginal i s) : 1 ≤ (P.beliefs i).rank := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 : (P.beliefs i).mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 : (P.beliefs i).mulVecLin (fun _ => 1) = 0 := by
    rw [LinearMap.range_eq_bot.1 h1, LinearMap.zero_apply]
  have h3 : ∑ y, P.beliefs i s y * 1 = 0 := congrFun h2 s
  simp only [mul_one, P.sum_beliefs hs.ne'] at h3
  exact one_ne_zero h3

/-- **With independent signals the rank of `Π_i` is one** (Krishna, p. 153: "all rows of the matrix
are identical and hence it is of rank one"). -/
theorem independent_rank (h : P.Independent) (i : ι) [Nonempty (X i)]
    (hpos : ∀ s, 0 < P.marginal i s) : (P.beliefs i).rank = 1 := by
  have he : P.beliefs i = Matrix.vecMulVec (fun _ => 1)
      fun y : OthersSignals X i => ∏ j : {j // j ≠ i}, P.marginal j (y j) := by
    ext s y
    rw [independent_beliefs h (hpos s), Matrix.vecMulVec_apply, one_mul]
  exact le_antisymm (he ▸ Matrix.rank_vecMulVec_le _ _)
    (one_le_rank (hpos (Classical.arbitrary (X i))))

/-- **With independent signals extraction fails** (Krishna, p. 153: "the seller would be unable to
extract all the surplus"). Every mechanism with a Bayesian-Nash equilibrium in which no expected
payoff is negative earns less than the expected highest value, if some buyer `i` has signals `s` and
`z` such that `z` is never worse than `s`, and at some `(s, y)` of positive probability `i` has the
only highest value and `z` is better. -/
theorem independent_no_extraction (hP : P.Independent) {v : ι → (∀ j, X j) → ℝ}
    (hv : ∀ i x, 0 ≤ v i x) {i : ι} {s z : X i} (hz : 0 < P.marginal i z)
    (hle : ∀ y, v i (glue i s y) ≤ v i (glue i z y)) {y : OthersSignals X i}
    (hy : 0 < P.p (glue i s y)) (hlt : v i (glue i s y) < v i (glue i z y))
    (hmax : ∀ j, j ≠ i → v j (glue i s y) < v i (glue i s y)) (hpos : 0 < v i (glue i s y))
    {Γ : Mechanism B} {β : ∀ i, X i → B i} (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (h : IsBayesEq P Γ v β) (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) :
    revenue P Γ β < surplus P v := by
  have hs : 0 < P.marginal i s := hy.trans_le (by simpa using P.p_le_marginal i (glue i s y))
  exact no_extraction_of_equal_beliefs hv
    (funext fun y => by rw [independent_beliefs hP hs, independent_beliefs hP hz])
    hz hle hy hlt hmax hpos hf h hir

/-! ### Two signals -/

/-- **A buyer with two signals**: `Π_i` has full row rank if and only if the two signals give
different beliefs. -/
theorem rank_two_signals {i : ι} (h2 : Fintype.card (X i) = 2) {s z : X i} (hsz : s ≠ z)
    (hs : 0 < P.marginal i s) (hz : 0 < P.marginal i z) :
    (P.beliefs i).rank = Fintype.card (X i) ↔ P.beliefs i s ≠ P.beliefs i z := by
  classical
  refine ⟨fun h hb => rank_ne_of_equal_beliefs hsz hb h, fun hb => ?_⟩
  have huniv : (Finset.univ : Finset (X i)) = {s, z} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, h2, Finset.card_pair hsz])).symm
  refine LinearIndependent.rank_matrix (Fintype.linearIndependent_iff.2 fun g hg => ?_)
  rw [huniv, Finset.sum_pair hsz] at hg
  have hg' : ∀ y, g s * P.beliefs i s y + g z * P.beliefs i z y = 0 := fun y => congrFun hg y
  have h1 : g s + g z = 0 := by
    have := Finset.sum_eq_zero fun y (_ : y ∈ Finset.univ) => hg' y
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_beliefs hs.ne',
      P.sum_beliefs hz.ne', mul_one, mul_one] at this
  have h3 : g s = 0 := by
    by_contra h0
    refine hb (funext fun y => ?_)
    have h4 := hg' y
    rw [show g z = -g s by linarith] at h4
    exact mul_left_cancel₀ h0 (by linarith)
  intro t
  have ht : t ∈ ({s, z} : Finset (X i)) := huniv ▸ Finset.mem_univ t
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact h3
  · rw [Finset.mem_singleton.1 ht]; linarith

/-- The marginal probability as a sum over all profiles. -/
theorem marginal_eq_sum [∀ i, DecidableEq (X i)] (i : ι) (s : X i) :
    P.marginal i s = ∑ x, if x i = s then P.p x else 0 := by
  rw [sum_glue i]
  simp only [glue_self]
  rw [Finset.sum_eq_single s]
  · simp [SignalLaw.marginal]
  · intro t _ ht
    simp [ht]
  · simp

/-- **Two buyers with two signals each** (compare Krishna, p. 153, "even the slightest degree of
correlation"). If all signals have positive probability, both matrices of beliefs have full row rank
if and only if the signals are not independent. -/
theorem claim_10_two_signals {X : Fin 2 → Type*} [∀ i, Fintype (X i)] {P : SignalLaw X}
    (h2 : ∀ i, Fintype.card (X i) = 2) (hpos : ∀ i s, 0 < P.marginal i s) :
    (∀ i, (P.beliefs i).rank = Fintype.card (X i)) ↔ ¬ P.Independent := by
  classical
  constructor
  · intro h hP
    have : Nonempty (X 0) := Fintype.card_pos_iff.1 (by rw [h2]; norm_num)
    have h1 := independent_rank hP 0 (hpos 0)
    rw [h 0, h2] at h1
    norm_num at h1
  · intro hP i
    obtain ⟨s, z, hsz⟩ := Fintype.exists_pair_of_one_lt_card (α := X i) (by rw [h2]; norm_num)
    refine (rank_two_signals (h2 i) hsz (hpos i s) (hpos i z)).2 fun hb => hP fun x => ?_
    -- equal rows make the joint probabilities products
    have hall : ∀ t t', P.beliefs i t = P.beliefs i t' := by
      have huniv : (Finset.univ : Finset (X i)) = {s, z} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, h2, Finset.card_pair hsz])).symm
      have hm : ∀ t, P.beliefs i t = P.beliefs i s := by
        intro t
        have ht : t ∈ ({s, z} : Finset (X i)) := huniv ▸ Finset.mem_univ t
        rcases Finset.mem_insert.1 ht with rfl | ht
        · rfl
        · rw [Finset.mem_singleton.1 ht, hb]
      exact fun t t' => (hm t).trans (hm t').symm
    obtain ⟨j, hij, hj⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ k, k = i ∨ k = j := by
      refine ⟨1 - i, ?_, fun k => ?_⟩ <;> omega
    set y : OthersSignals X i := fun k => x k with hy
    have hx : glue i (x i) y = x := glue_eta i x
    have hmj : P.marginal j (x j) = P.beliefs i (x i) y := by
      rw [marginal_eq_sum, sum_glue i]
      have h3 : ∀ t, (∑ y', if glue i t y' j = x j then P.p (glue i t y') else 0) =
          P.marginal i t * P.beliefs i (x i) y := by
        intro t
        rw [Finset.sum_eq_single y]
        · rw [show glue i t y j = x j from glue_ne i t y ⟨j, hij⟩, ite_eq_left rfl, hall (x i) t,
            P.marginal_mul_beliefs]
        · intro y' _ hne
          refine ite_eq_right fun he => hne (funext fun k => ?_)
          obtain ⟨k, hk⟩ := k
          obtain rfl := (hj k).resolve_left hk
          exact (glue_ne i t y' ⟨k, hk⟩).symm.trans he
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun t _ => h3 t, ← Finset.sum_mul]
      have h4 : ∑ t, P.marginal i t = 1 := by
        rw [← P.total, sum_glue i]
        rfl
      rw [h4, one_mul]
    have huniv : (Finset.univ : Finset (Fin 2)) = {i, j} := by
      ext k
      simpa using hj k
    rw [huniv, Finset.prod_pair hij.symm, hmj, P.marginal_mul_beliefs, hx]

/-! ### Two counterexamples -/

/-- Private values equal to the signals `0, 1, ..., t i - 1`. -/
def gridValues (t : ι → ℕ) : DiscreteValuations ι where
  t := t
  v i x := ((x i : ℕ) : ℝ)
  nonneg i x := Nat.cast_nonneg _
  v_zero i x h := by rw [h i, Nat.cast_zero]
  mono i j x z hz := by
    by_cases h : i = j
    · subst h
      rw [Function.update_self, hz]
      push_cast
      linarith
    · rw [Function.update_of_ne h]
  strict i x z hz := by
    rw [Function.update_self, hz]
    push_cast
    linarith

omit [Fintype ι] in
theorem gridValues_strictCrossing (t : ι → ℕ) : (gridValues t).StrictCrossing := by
  intro i j hij x z hz h
  change ((x j : ℕ) : ℝ) ≤ ((x i : ℕ) : ℝ) at h
  change ((Function.update x i z j : ℕ) : ℝ) < ((Function.update x i z i : ℕ) : ℝ)
  rw [Function.update_self, Function.update_of_ne hij, hz]
  push_cast
  linarith

omit [Fintype ι] in
theorem gridValues_glue_self (t : ι → ℕ) (i : ι) (s : (gridValues t).Signal i) (y) :
    (gridValues t).v i (glue i s y) = ((s : ℕ) : ℝ) := by
  change ((glue i s y i : ℕ) : ℝ) = _
  rw [glue_self]

omit [Fintype ι] in
theorem gridValues_glue_ne (t : ι → ℕ) (i : ι) (s : (gridValues t).Signal i) (y)
    (j : {j // j ≠ i}) : (gridValues t).v j (glue i s y) = ((y j : ℕ) : ℝ) := by
  change ((glue i s y j : ℕ) : ℝ) = _
  rw [glue_ne]

/-- Two buyers with three signals each. The pair `(0, 0)` has probability `1/5`, every other pair
`1/10`. -/
noncomputable def lumpLaw : SignalLaw (gridValues fun _ : Fin 2 => 3).Signal where
  p x := if (x 0 : ℕ) = 0 ∧ (x 1 : ℕ) = 0 then 1 / 5 else 1 / 10
  nonneg x := by split_ifs <;> norm_num
  total := by
    rw [sum_pairUp]
    simp only [pairUp_zero, pairUp_one]
    change ∑ a : Fin 3, ∑ b : Fin 3,
      (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then (1 / 5 : ℝ) else 1 / 10) = 1
    simp only [Fin.sum_univ_three]
    norm_num

theorem lumpLaw_pos (x) : 0 < lumpLaw.p x := by
  unfold lumpLaw
  dsimp only
  split_ifs <;> norm_num

/-- **"Even the slightest degree of correlation" is not enough in general** (Krishna, p. 153). In
`lumpLaw` all signals have positive probability and the signals of the two buyers are correlated.
Values are private, equal to the signals, and satisfy the single crossing condition (10.4), also in
its strict form. But the signals `1` and `2` give buyer 1 the same beliefs, and no mechanism with an
equilibrium in which no expected payoff is negative earns the expected highest value. -/
theorem claim_10_slightest_correlation_printed_false :
    ¬ lumpLaw.Independent ∧ (gridValues fun _ : Fin 2 => 3).StrictCrossing ∧
      ∀ (B : Fin 2 → Type*) (Γ : Mechanism B) (β : ∀ i, Fin 3 → B i),
        (∀ b, Γ.alloc b ∈ saleAlloc (Fin 2)) →
        IsBayesEq lumpLaw Γ (gridValues fun _ : Fin 2 => 3).v β →
        (∀ i s, 0 ≤ interimPayoff lumpLaw Γ (gridValues fun _ : Fin 2 => 3).v β i s (β i s)) →
        revenue lumpLaw Γ β < surplus lumpLaw (gridValues fun _ : Fin 2 => 3).v := by
  refine ⟨fun h => ?_, gridValues_strictCrossing _, fun B Γ β hf h hir => ?_⟩
  · -- for independent signals `p(0,0) p(1,1) = p(0,1) p(1,0)`
    let x : Fin 3 → Fin 3 → ∀ j, (gridValues fun _ : Fin 2 => 3).Signal j :=
      fun a b => (![a, b] : Fin 2 → Fin 3)
    have hx : ∀ a b, lumpLaw.p (x a b) = lumpLaw.marginal 0 a * lumpLaw.marginal 1 b := by
      intro a b
      rw [h, Fin.prod_univ_two]
      rfl
    have h1 : lumpLaw.p (x 0 0) * lumpLaw.p (x 1 1) = lumpLaw.p (x 0 1) * lumpLaw.p (x 1 0) := by
      rw [hx, hx, hx, hx]; ring
    norm_num [lumpLaw, x] at h1
  · let W := gridValues fun _ : Fin 2 => 3
    let s1 : W.Signal 0 := (1 : Fin 3)
    let s2 : W.Signal 0 := (2 : Fin 3)
    let y0 : OthersSignals W.Signal 0 := fun _ => (0 : Fin 3)
    have hp : ∀ (s : W.Signal 0) y, (s : ℕ) ≠ 0 → lumpLaw.p (glue 0 s y) = 1 / 10 := by
      intro s y hs
      refine ite_eq_right fun h => hs ?_
      rw [← h.1, glue_self]
    have hm : ∀ s : W.Signal 0, 0 < lumpLaw.marginal 0 s := fun s =>
      Finset.sum_pos (fun y _ => lumpLaw_pos _) ⟨y0, Finset.mem_univ _⟩
    refine no_extraction_of_equal_beliefs (i := 0) (s := s1) (z := s2) (y := y0) W.nonneg ?_
      (hm _) (fun y => ?_) (lumpLaw_pos _) ?_ (fun j hj => ?_) ?_ hf h hir
    · funext y
      change lumpLaw.p _ / ∑ y, lumpLaw.p _ = lumpLaw.p _ / ∑ y, lumpLaw.p _
      rw [hp s1 y one_ne_zero, hp s2 y two_ne_zero,
        Finset.sum_congr rfl fun y _ => hp s1 y one_ne_zero,
        Finset.sum_congr rfl fun y _ => hp s2 y two_ne_zero]
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_ne _ 0 _ _ ⟨j, hj⟩]
      norm_num [s1, y0]
    · rw [gridValues_glue_self]
      norm_num [s1]

/-- The numbers of signals in `loneLaw`: three for buyer 1 and one for buyer 2. -/
def loneCount (i : Fin 2) : ℕ := if i = 0 then 3 else 1

/-- Buyer 1 has three equally likely signals and buyer 2 always has the same signal. -/
noncomputable def loneLaw : SignalLaw (gridValues loneCount).Signal where
  p _ := 1 / 3
  nonneg _ := by norm_num
  total := by
    rw [sum_pairUp]
    change ∑ _a : Fin 3, ∑ _b : Fin 1, (1 / 3 : ℝ) = 1
    norm_num

/-- The signals in `loneLaw` are independent, so that `independent_no_extraction` also applies to
it. -/
theorem loneLaw_independent : loneLaw.Independent := by
  intro x
  have c0 : Fintype.card (OthersSignals (gridValues loneCount).Signal 0) = 1 := by
    rw [Fintype.card_pi]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.card_fin]
    exact ite_eq_right j.2
  have c1 : Fintype.card (OthersSignals (gridValues loneCount).Signal 1) = 3 := by
    rw [Fintype.card_pi, Finset.prod_eq_single (⟨0, by norm_num⟩ : {j : Fin 2 // j ≠ 1})]
    · rw [Fintype.card_fin]; rfl
    · exact fun j _ hj => absurd (Subtype.ext (show (j : Fin 2) = 0 by have := j.2; omega)) hj
    · exact fun h => absurd (Finset.mem_univ _) h
  have m : ∀ i s, loneLaw.marginal i s =
      Fintype.card (OthersSignals (gridValues loneCount).Signal i) * (1 / 3) := by
    intro i s
    change ∑ _y : OthersSignals (gridValues loneCount).Signal i, (1 / 3 : ℝ) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fin.prod_univ_two, m, m, c0, c1]
  change (1 / 3 : ℝ) = _
  norm_num

/-- **"Full rank" must mean full row rank** (Krishna, p. 152). In `loneLaw` both matrices of beliefs
have the largest rank that their sizes allow, the smaller of the numbers of rows and columns. The
single crossing condition holds. But the rank of `Π_1` is one and not `t_1 = 3`, and no mechanism
with an equilibrium in which no expected payoff is negative earns the expected highest value. -/
theorem full_rank_columns_false :
    (∀ i, (loneLaw.beliefs i).rank = min (loneCount i)
      (Fintype.card (OthersSignals (gridValues loneCount).Signal i))) ∧
    (gridValues loneCount).StrictCrossing ∧
      ∀ (B : Fin 2 → Type*) (Γ : Mechanism B) (β : ∀ i, (gridValues loneCount).Signal i → B i),
        (∀ b, Γ.alloc b ∈ saleAlloc (Fin 2)) →
        IsBayesEq loneLaw Γ (gridValues loneCount).v β →
        (∀ i s, 0 ≤ interimPayoff loneLaw Γ (gridValues loneCount).v β i s (β i s)) →
        revenue loneLaw Γ β < surplus loneLaw (gridValues loneCount).v := by
  let W := gridValues loneCount
  let s0 : ∀ i, W.Signal i := fun i => (⟨0, by
    unfold loneCount
    split_ifs <;> norm_num⟩ : Fin (loneCount i))
  have hm : ∀ i (s : W.Signal i), 0 < loneLaw.marginal i s := fun i s =>
    Finset.sum_pos (fun _ _ => by change (0 : ℝ) < 1 / 3; norm_num)
      ⟨fun j => s0 j, Finset.mem_univ _⟩
  refine ⟨fun i => ?_, gridValues_strictCrossing _, fun B Γ β hf h hir => ?_⟩
  · have h1 := one_le_rank (hm i (s0 i))
    have h2 : min (loneCount i) (Fintype.card (OthersSignals W.Signal i)) ≤ 1 := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine (min_le_right _ _).trans (le_of_eq ?_)
        rw [Fintype.card_pi]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [Fintype.card_fin]
        exact ite_eq_right j.2
      · exact min_le_left _ _
    have h3 : (loneLaw.beliefs i).rank ≤
        min (loneCount i) (Fintype.card (OthersSignals W.Signal i)) :=
      le_min ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _))
        (Matrix.rank_le_card_width _)
    exact le_antisymm h3 (h2.trans h1)
  · let s1 : W.Signal 0 := (1 : Fin 3)
    let s2 : W.Signal 0 := (2 : Fin 3)
    let y0 : OthersSignals W.Signal 0 := fun j => s0 j
    refine no_extraction_of_equal_beliefs (i := 0) (s := s1) (z := s2) (y := y0) W.nonneg rfl
      (hm _ _) (fun y => ?_) (by change (0 : ℝ) < 1 / 3; norm_num) ?_ (fun j hj => ?_) ?_ hf h hir
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_self]
      norm_num [s1, s2]
    · rw [gridValues_glue_self, gridValues_glue_ne _ 0 _ _ ⟨j, hj⟩]
      norm_num [s1, y0, s0]
    · rw [gridValues_glue_self]
      norm_num [s1]

end Krishna.InterdependentMechanisms
