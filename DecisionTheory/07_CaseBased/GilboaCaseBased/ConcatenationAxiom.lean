/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.TheoremEleven

/-!
# The Concatenation axiom, and why Theorem 11 asks for three states

Gilboa, pp. 253-255. The Concatenation axiom is equivalent to a condition on choices by expected
payoff: for every two acts, a weak preference given each of two databases is kept given their
concatenation, and is strict if one of the two is. Beliefs that are not collinear need at least
three states. With two states Invariance and Concatenation do not give formula (∗). Every function
of ordered databases becomes invariant when the position in time is recorded in the cases.
-/

namespace Gilboa.CaseBased

variable {C W : Type*} [Fintype W] {N : ℕ}

/-- Expected payoff of an act. -/
def expectedPayoff (x : ProbVector W) (a : W → ℝ) : ℝ := ∑ w, x.1 w * a w

/-- Expected payoff of a difference of acts. -/
theorem expectedPayoff_sub (x : ProbVector W) (a b : W → ℝ) :
    expectedPayoff x (fun w => a w - b w) = expectedPayoff x a - expectedPayoff x b := by
  simp [expectedPayoff, mul_sub]

/-- Expected payoff of an affine function of an indicator. -/
theorem expectedPayoff_indicator [DecidableEq W] (x : ProbVector W) (v : W) (k c : ℝ) :
    expectedPayoff x (fun w => k * (if w = v then 1 else 0) + c) = k * x.1 v + c := by
  simp only [expectedPayoff, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, x.2.2, one_mul]
  congr 1
  rw [Finset.sum_eq_single v (by intro w _ hw; simp [hw]) (by simp)]
  simp only [↓reduceIte]
  ring

/-- Preferences by expected payoff are preserved from two beliefs to a third one, with strictness
if one of the two is strict. -/
def PreservesPreference (x y z : ProbVector W) : Prop :=
  ∀ a b : W → ℝ, expectedPayoff x b ≤ expectedPayoff x a →
    expectedPayoff y b ≤ expectedPayoff y a →
      expectedPayoff z b ≤ expectedPayoff z a ∧
        ((expectedPayoff x b < expectedPayoff x a ∨ expectedPayoff y b < expectedPayoff y a) →
          expectedPayoff z b < expectedPayoff z a)

/-- **The separation argument** (Gilboa, p. 255). A belief lies strictly between two others if and
only if it preserves their common preferences for every payoff matrix. -/
theorem claim_20_3_separation (x y z : ProbVector W) :
    PreservesPreference x y z ↔
      ∃ l : ℝ, 0 < l ∧ l < 1 ∧ z.1 = l • x.1 + (1 - l) • y.1 := by
  classical
  constructor
  · intro h
    have h1 : ∀ a : W → ℝ, 0 ≤ expectedPayoff x a → 0 ≤ expectedPayoff y a →
        0 ≤ expectedPayoff z a ∧ ((0 < expectedPayoff x a ∨ 0 < expectedPayoff y a) →
          0 < expectedPayoff z a) := by
      intro a hx hy
      have h0 : ∀ u : ProbVector W, expectedPayoff u (fun _ => 0) = 0 := fun u => by
        simp [expectedPayoff]
      have h2 := h a (fun _ => 0) (by rwa [h0]) (by rwa [h0])
      simpa only [h0] using h2
    by_cases hxy : x = y
    · subst hxy
      refine ⟨1 / 2, by norm_num, by norm_num, funext fun v => ?_⟩
      have h2 := (h1 (fun w => 1 * (if w = v then 1 else 0) + -x.1 v)
        (by rw [expectedPayoff_indicator]; linarith)
        (by rw [expectedPayoff_indicator]; linarith)).1
      have h3 := (h1 (fun w => (-1) * (if w = v then 1 else 0) + x.1 v)
        (by rw [expectedPayoff_indicator]; linarith)
        (by rw [expectedPayoff_indicator]; linarith)).1
      rw [expectedPayoff_indicator] at h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · obtain ⟨v, hv⟩ : ∃ v, x.1 v ≠ y.1 v := by
        by_contra hc
        push Not at hc
        exact hxy (Subtype.ext (funext hc))
      have hd : x.1 v - y.1 v ≠ 0 := sub_ne_zero.mpr hv
      let l := (z.1 v - y.1 v) / (x.1 v - y.1 v)
      have hl : l * (x.1 v - y.1 v) = z.1 v - y.1 v := div_mul_cancel₀ _ hd
      have hl0 : 0 < l := by
        have h2 := (h1 (fun w => (x.1 v - y.1 v)⁻¹ * (if w = v then 1 else 0) +
          -(x.1 v - y.1 v)⁻¹ * y.1 v)
          (by rw [expectedPayoff_indicator]
              have : (x.1 v - y.1 v)⁻¹ * x.1 v + -(x.1 v - y.1 v)⁻¹ * y.1 v = 1 := by
                field_simp
                ring
              linarith)
          (by rw [expectedPayoff_indicator]; linarith)).2 (Or.inl (by
            rw [expectedPayoff_indicator]
            have : (x.1 v - y.1 v)⁻¹ * x.1 v + -(x.1 v - y.1 v)⁻¹ * y.1 v = 1 := by
              field_simp
              ring
            linarith))
        rw [expectedPayoff_indicator] at h2
        have h3 : l = (x.1 v - y.1 v)⁻¹ * z.1 v + -(x.1 v - y.1 v)⁻¹ * y.1 v := by
          simp only [l]
          field_simp
          ring
        rwa [h3]
      have hl1 : l < 1 := by
        have hone : (x.1 v - y.1 v)⁻¹ * (x.1 v - y.1 v) = 1 := inv_mul_cancel₀ hd
        have h2 := (h1 (fun w => -(x.1 v - y.1 v)⁻¹ * (if w = v then 1 else 0) +
          (x.1 v - y.1 v)⁻¹ * x.1 v)
          (by rw [expectedPayoff_indicator]; linarith)
          (by rw [expectedPayoff_indicator]; linarith)).2 (Or.inr (by
            rw [expectedPayoff_indicator]; linarith))
        rw [expectedPayoff_indicator] at h2
        have h3 : l = (x.1 v - y.1 v)⁻¹ * (z.1 v - y.1 v) := div_eq_inv_mul _ _
        rw [h3]
        linarith
      refine ⟨l, hl0, hl1, funext fun u => ?_⟩
      -- an act with zero expected payoff under both beliefs
      let k := (x.1 u - y.1 u) / (x.1 v - y.1 v)
      have hk : k * (x.1 v - y.1 v) = x.1 u - y.1 u := div_mul_cancel₀ _ hd
      let g : W → ℝ := fun w => (1 * (if w = u then 1 else 0) + (-y.1 u + k * y.1 v)) -
        (k * (if w = v then 1 else 0) + 0)
      have hg : ∀ t : ProbVector W, expectedPayoff t g =
          t.1 u - y.1 u - k * (t.1 v - y.1 v) := by
        intro t
        simp only [g]
        rw [expectedPayoff_sub, expectedPayoff_indicator, expectedPayoff_indicator]
        ring
      have hneg : ∀ t : ProbVector W, expectedPayoff t (fun w => -g w) = -expectedPayoff t g := by
        intro t
        simp [expectedPayoff]
      have h2 := (h1 g (by rw [hg]; linarith) (by rw [hg]; linarith)).1
      have h3 := (h1 (fun w => -g w) (by rw [hneg, hg]; linarith) (by rw [hneg, hg]; linarith)).1
      rw [hneg] at h3
      rw [hg] at h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h4 : k * (z.1 v - y.1 v) = l * (x.1 u - y.1 u) := by
        rw [← hl, ← hk]
        ring
      linarith
  · rintro ⟨l, hl0, hl1, hz⟩ a b hx hy
    have h1 : ∀ c, expectedPayoff z c = l * expectedPayoff x c + (1 - l) * expectedPayoff y c := by
      intro c
      simp only [expectedPayoff, hz, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : 0 < 1 - l := by linarith
    rw [h1, h1]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left hx hl0.le) (mul_le_mul_of_nonneg_left hy h2.le),
      fun h => ?_⟩
    rcases h with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hl0)
        (mul_le_mul_of_nonneg_left hy h2.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx hl0.le)
        (mul_lt_mul_of_pos_left h h2)

/-- **The behavioural form of Concatenation** (Gilboa, p. 255). The axiom holds if and only if, for
every payoff matrix, a preference given each of two databases is kept given their
concatenation. -/
theorem claim_20_3_concatenation_behavioural (p : CaseSeq N C → ProbVector W) :
    Concatenation (fun D => (p D : W → ℝ)) ↔
      ∀ D D', PreservesPreference (p D) (p D') (p (concatSeq D D')) := by
  simp only [claim_20_3_separation]
  rfl

/-- Beliefs that are not collinear need at least three states of nature, so the assumption `n ≥ 3`
of Gilboa, p. 253, is implied. -/
theorem claim_20_3_three_states {V : Type*} {q : V → ProbVector W}
    (h : ¬ Collinear ℝ (Set.range fun c => (q c : W → ℝ))) : 3 ≤ Fintype.card W := by
  classical
  by_contra hc
  refine h ?_
  rcases isEmpty_or_nonempty W with he | ⟨⟨a⟩⟩
  · exact (collinear_singleton ℝ (0 : W → ℝ)).subset fun x _ => Subsingleton.elim _ _
  by_cases hb : ∃ b, b ≠ a
  · obtain ⟨b, hb⟩ := hb
    have hall : ∀ w, w = a ∨ w = b := by
      intro w
      by_contra hw
      push Not at hw
      have h1 : ({a, b, w} : Finset W).card = 3 :=
        Finset.card_eq_three.mpr ⟨a, b, w, hb.symm, hw.1.symm, hw.2.symm, rfl⟩
      exact hc (h1 ▸ Finset.card_le_univ _)
    have huniv : (Finset.univ : Finset W) = {a, b} := by
      ext w
      simpa using hall w
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨fun w => if w = a then 0 else 1, fun w => if w = a then 1 else -1, ?_⟩
    rintro _ ⟨c, rfl⟩
    refine ⟨(q c).1 a, funext fun w => ?_⟩
    have h1 := (q c).2.2
    have h2 : ∀ f : W → ℝ, ∑ w, f w = f a + f b := fun f => by
      rw [huniv, Finset.sum_pair hb.symm]
    rw [h2] at h1
    rcases hall w with rfl | rfl
    · simp
    · simp only [hb, ↓reduceIte, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  · push Not at hb
    refine (collinear_singleton ℝ (fun _ : W => (1 : ℝ))).subset ?_
    rintro _ ⟨c, rfl⟩
    refine funext fun w => ?_
    have h1 := (q c).2.2
    rw [Fintype.sum_eq_single w fun u hu => absurd ((hb u).trans (hb w).symm) hu] at h1
    exact h1

/-- The share of `true` in a sequence. -/
noncomputable def trueShare (l : List Bool) : ℝ := (l.count true : ℝ) / l.length

/-- The share lies between zero and one. -/
theorem trueShare_mem (l : List Bool) : 0 ≤ trueShare l ∧ trueShare l ≤ 1 :=
  ⟨by unfold trueShare; positivity,
    div_le_one_of_le₀ (Nat.cast_le.mpr List.count_le_length) (Nat.cast_nonneg _)⟩

/-- Beliefs about two states: the square of the share of `true`. -/
noncomputable def squareBelief (D : CaseSeq 1 Bool) : ProbVector (Fin 2) :=
  ⟨![trueShare D.1 ^ 2, 1 - trueShare D.1 ^ 2], by
    have h1 := trueShare_mem D.1
    have h2 : trueShare D.1 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
    refine ⟨fun w => ?_, by simp⟩
    fin_cases w
    · exact sq_nonneg _
    · simpa using h2⟩

/-- **Two states are not enough** (Gilboa, p. 253, where `n ≥ 3`). With two states Invariance and
Concatenation can hold for beliefs that are not of the form (∗). -/
theorem claim_20_3_two_states_fail :
    Invariance squareBelief ∧ Concatenation (fun D => (squareBelief D : Fin 2 → ℝ)) ∧
      ¬ ∃ (q : Bool → ProbVector (Fin 2)) (s : Bool → ℝ), (∀ c, 0 < s c) ∧
        ∀ (D : CaseSeq 1 Bool) (v : Fin 2), (squareBelief D : Fin 2 → ℝ) v =
          (D.1.map fun c => s c * (q c : Fin 2 → ℝ) v).sum / (D.1.map s).sum := by
  refine ⟨?_, ?_, ?_⟩
  · rw [invariance_iff_perm]
    intro D D' h
    refine Subtype.ext ?_
    simp only [squareBelief, trueShare, h.count_eq, h.length_eq]
  · intro D D'
    set x := trueShare D.1 with hx
    set y := trueShare D'.1 with hy
    have hx0 := trueShare_mem D.1
    have hy0 := trueShare_mem D'.1
    rw [← hx] at hx0
    rw [← hy] at hy0
    have hn : (0 : ℝ) < D.1.length := Nat.cast_pos.mpr D.2
    have hm : (0 : ℝ) < D'.1.length := Nat.cast_pos.mpr D'.2
    set t : ℝ := D.1.length / (D.1.length + D'.1.length) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hz : trueShare (concatSeq D D').1 = t * x + (1 - t) * y := by
      simp only [hx, hy, ht, trueShare, concatSeq, List.count_append, List.length_append]
      push_cast
      field_simp
      ring
    -- the square of a point strictly between two numbers lies strictly between the squares
    obtain ⟨l, hl0, hl1, hl⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧
        (t * x + (1 - t) * y) ^ 2 = l * x ^ 2 + (1 - l) * y ^ 2 := by
      by_cases hxy : x = y
      · exact ⟨1 / 2, by norm_num, by norm_num, by rw [hxy]; ring⟩
      · have hs : 0 < x + y := by
          rcases lt_or_gt_of_ne hxy with h | h <;> linarith [hx0.1, hy0.1]
        have h3 : 0 < t * x + (1 - t) * y + y := by
          rcases lt_or_gt_of_ne hxy with h | h
          · nlinarith [mul_nonneg ht0.le hx0.1, mul_nonneg (sub_nonneg.mpr ht1.le) hy0.1]
          · nlinarith [mul_pos ht0 (lt_of_le_of_lt hy0.1 h),
              mul_nonneg (sub_nonneg.mpr ht1.le) hy0.1]
        have h4 : 0 < t * x + (1 - t) * y + x := by
          rcases lt_or_gt_of_ne hxy with h | h
          · nlinarith [mul_nonneg ht0.le hx0.1,
              mul_pos (sub_pos.mpr ht1) (lt_of_le_of_lt hx0.1 h)]
          · nlinarith [mul_nonneg ht0.le hx0.1, mul_nonneg (sub_nonneg.mpr ht1.le) hy0.1]
        refine ⟨t * (t * x + (1 - t) * y + y) / (x + y), by positivity, ?_, ?_⟩
        · rw [div_lt_one hs]
          nlinarith [mul_pos (sub_pos.mpr ht1) h4]
        · field_simp
          ring
    refine ⟨l, hl0, hl1, funext fun v => ?_⟩
    simp only [squareBelief, hz, ← hx, ← hy]
    fin_cases v
    · simpa using hl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hl]
      ring
  · rintro ⟨q, s, hs, h⟩
    have h1 := h ⟨[true], by simp⟩ 0
    have h2 := h ⟨[false], by simp⟩ 0
    have h3 := h ⟨[true, false], by simp⟩ 0
    have h4 := h ⟨[true, true, false], by simp⟩ 0
    have ht := hs true
    have hf := hs false
    norm_num [squareBelief, trueShare] at h1 h2 h3 h4
    rw [mul_div_cancel_left₀ _ ht.ne'] at h1
    rw [mul_div_cancel_left₀ _ hf.ne'] at h2
    rw [← h1] at h3 h4
    generalize (q false).1 0 = y at h2 h3 h4
    subst h2
    field_simp at h3 h4
    linarith

/-- Attach to every case its position in the sequence. -/
def timeStamp (D : CaseSeq N C) : CaseSeq N (C × ℕ) := ⟨D.1.zipIdx, by simpa using D.2⟩

/-- **Invariance can always be obtained** by making time one of the variables of a case (Gilboa,
p. 254): every function of ordered databases is an invariant function of the databases in which
the position of each case is recorded. -/
theorem claim_20_3_time_stamp {T : Type*} (p : CaseSeq N C → T) :
    ∃ p' : CaseSeq N (C × ℕ) → T, Invariance p' ∧ ∀ D, p' (timeStamp D) = p D := by
  classical
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · have hD : ∀ D : CaseSeq N (C × ℕ), False := fun D =>
      hT.elim (p ⟨D.1.map Prod.fst, by simpa using D.2⟩)
    exact ⟨fun D => (hD D).elim, fun r hr D => (hD (seqOf hr D)).elim,
      fun D => (hT.elim (p D))⟩
  have hinj : ∀ D D' : CaseSeq N C, ((timeStamp D).1 : Multiset (C × ℕ)) = (timeStamp D').1 →
      D = D' := by
    intro D D' h
    refine Subtype.ext (List.ext_getElem? fun i => Option.ext fun c => ?_)
    have h1 : ((c, i) ∈ D.1.zipIdx) ↔ ((c, i) ∈ D'.1.zipIdx) := (Multiset.coe_eq_coe.mp h).mem_iff
    rwa [List.mem_zipIdx_iff_getElem?, List.mem_zipIdx_iff_getElem?] at h1
  let F : Multiset (C × ℕ) → T := fun m =>
    if h : ∃ D : CaseSeq N C, ((timeStamp D).1 : Multiset (C × ℕ)) = m then p h.choose else t₀
  refine ⟨fun D => F D.1, ?_, fun D => ?_⟩
  · rw [invariance_iff_perm]
    intro D D' h
    exact congrArg F (Multiset.coe_eq_coe.mpr h)
  · have h : ∃ D' : CaseSeq N C, ((timeStamp D').1 : Multiset (C × ℕ)) = (timeStamp D).1 :=
      ⟨D, rfl⟩
    change F _ = _
    simp only [F, h, ↓reduceDIte]
    exact congrArg p (hinj _ _ h.choose_spec)

/-- Every choice of positive similarities and of probability vectors for the cases gives beliefs of
the form (∗). -/
theorem similarity_beliefs_exist {s : C → ℝ} (hs : ∀ c, 0 < s c) (q : C → ProbVector W) :
    ∃ p : CaseSeq 1 C → ProbVector W, ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s c * (q c : W → ℝ) v).sum / (D.1.map s).sum := by
  have hterm : ∀ (l : List C) (v : W), 0 ≤ (l.map fun c => s c * (q c).1 v).sum := by
    intro l v
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hs c).le ((q c).2.1 v)
  have hsum : ∀ l : List C, ∑ v, (l.map fun c => s c * (q c).1 v).sum = (l.map s).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum,
        (q c).2.2, mul_one]
  refine ⟨fun D => ⟨fun v => (D.1.map fun c => s c * (q c).1 v).sum / (D.1.map s).sum, fun v =>
    div_nonneg (hterm _ _) (similarity_sum_pos hs (caseSeq_ne_nil le_rfl D)).le, ?_⟩,
      fun D v => rfl⟩
  rw [← Finset.sum_div, hsum]
  exact div_self (similarity_sum_pos hs (caseSeq_ne_nil le_rfl D)).ne'

/-- The conditions of Theorem 11 can be met: three cases that each point to one of three states,
with similarities one, two and three. -/
theorem theorem_11_instance :
    ∃ p : CaseSeq 1 (Fin 3) → ProbVector (Fin 3), Invariance p ∧
      Concatenation (fun D => (p D : Fin 3 → ℝ)) ∧
        ¬ Collinear ℝ (Set.range fun D => (p D : Fin 3 → ℝ)) := by
  let q : Fin 3 → ProbVector (Fin 3) := fun c =>
    ⟨fun v => if v = c then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, by simp⟩
  let s : Fin 3 → ℝ := fun c => (c : ℝ) + 1
  have hs : ∀ c, 0 < s c := fun c => by positivity
  obtain ⟨p, hp⟩ := similarity_beliefs_exist hs q
  refine ⟨p, (theorem_11 p).mpr ⟨q, s, fun h => ?_, hs, hp⟩⟩
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at h
  obtain ⟨d, hd⟩ := h
  obtain ⟨a, ha⟩ := hd _ (Set.mem_range_self 1)
  obtain ⟨b, hb⟩ := hd _ (Set.mem_range_self 2)
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  have h3 := congrFun hb 1
  have h4 := congrFun hb 2
  have e1 : a * d 1 = 1 := by simpa [q] using h1.symm
  have e2 : a * d 2 = 0 := by simpa [q] using h2.symm
  have e3 : b * d 1 = 0 := by simpa [q] using h3.symm
  have e4 : b * d 2 = 1 := by simpa [q] using h4.symm
  have e5 : (a * d 1) * (b * d 2) = (a * d 2) * (b * d 1) := by ring
  rw [e1, e2, e3, e4] at e5
  norm_num at e5

end Gilboa.CaseBased
