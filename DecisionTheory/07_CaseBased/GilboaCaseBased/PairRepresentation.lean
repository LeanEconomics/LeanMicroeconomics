/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.RealWeights
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# One pair of alternatives: a linear functional on databases

First step of the proof of Theorem 10 (Gilboa, p. 243). For two alternatives that are ranked
strictly in one direction by some database and strictly in the other direction by another, the
axioms A1 to A3 give a function on the set of observations whose sum over a database is nonnegative
exactly when the first alternative is ranked weakly above the second. The function is unique up to
multiplication by a positive number. The set of observations may be infinite.
-/

namespace Gilboa.CaseBased

variable {A X : Type*} {r : RankingFamily A X}

/-- A function on observations represents the ranking of one pair of alternatives. -/
def RepresentsPair (t : X → ℝ) (r : RankingFamily A X) (a b : A) : Prop :=
  ∀ I, (r I a b ↔ 0 ≤ total t I) ∧ (r I b a ↔ total t I ≤ 0)

/-- What is not weakly ranked is strictly ranked the other way. -/
theorem strictAt_of_not (h1 : OrderAxiom r) {I : Database X} {a b : A} (h : ¬ r I a b) :
    StrictAt r I b a :=
  ⟨((h1 I).1 a b).resolve_left h, h⟩

/-- The empty database ranks a pair as indifferent if some database ranks it strictly. -/
theorem pair_zero (h1 : OrderAxiom r) (h3 : ArchimedeanAxiom r) {a b : A} {E : Database X}
    (hE : StrictAt r E a b) : r 0 a b := by
  by_contra h
  obtain ⟨l, _, hl⟩ := h3 0 E b a (strictAt_of_not h1 h)
  rw [smul_zero, zero_add] at hl
  exact hl.2 hE.1

/-- Replication preserves a weak ranking. -/
theorem pair_nsmul (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b) {I : Database X}
    (hI : r I a b) (k : ℕ) : r (k • I) a b := by
  induction k with
  | zero => simpa using h0
  | succ n ih => rw [succ_nsmul]; exact (h2 _ _ a b).1 ih hI

/-- Replication preserves a strict ranking. -/
theorem pair_nsmul_strict (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b) {I : Database X}
    (hI : StrictAt r I a b) {k : ℕ} (hk : 0 < k) : StrictAt r (k • I) a b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, succ_nsmul, add_comm]
  exact (h2 _ _ a b).2 hI (pair_nsmul h2 h0 hI.1 n)

/-- Finite unions preserve a weak ranking. -/
theorem pair_sum (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b) {ι : Type*} (s : Finset ι)
    (I : ι → Database X) (hI : ∀ i ∈ s, r (I i) a b) : r (∑ i ∈ s, I i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h2 _ _ a b).1 (hI i (Finset.mem_insert_self _ _))
      (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))

/-- No nonnegative real combination can balance the databases that favour `a` weakly, among them
one that favours `a` strictly, against databases that favour `b` weakly. -/
theorem pair_no_relation (h2 : CombinationAxiom r) {a b : A} (h0 : r 0 a b)
    (h0' : r 0 b a) {E : Database X} (hE : StrictAt r E a b) {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (I : Fin n → Database X) (e : Fin n → Bool)
    (hI : ∀ i, if e i then r (I i) a b else r (I i) b a) {t : ℝ} (ht : 0 < t) :
    ¬ ∀ x, ∑ i, c i * ((if e i then 1 else -1) * (I i x : ℝ)) + t * (E x : ℝ) = 0 := by
  classical
  intro hrel
  let S : Finset X := E.support ∪ Finset.univ.biUnion fun i => (I i).support
  let B : Option (Fin n) → ↥S → ℚ := fun o k =>
    o.elim (E k : ℚ) fun i => (if e i then 1 else -1) * (I i k : ℚ)
  have h1 : ¬ ∃ θ : ↥S → ℝ, (∀ o, ¬ (o = none) → 0 ≤ (fun k => (B o k : ℝ)) ⬝ᵥ θ) ∧
      ∀ o, o = none → 0 < (fun k => (B o k : ℝ)) ⬝ᵥ θ := by
    rintro ⟨θ, hθ1, hθ2⟩
    have h3 : ∑ i, c i * ((fun k => (B (some i) k : ℝ)) ⬝ᵥ θ) +
        t * ((fun k => (B none k : ℝ)) ⬝ᵥ θ) = 0 := by
      have h4 : ∑ k : ↥S, (∑ i, c i * ((if e i then 1 else -1) * (I i k : ℝ)) +
          t * (E k : ℝ)) * θ k = 0 := Finset.sum_eq_zero fun k _ => by rw [hrel k, zero_mul]
      rw [← h4]
      simp only [dotProduct, Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [B, Option.elim]
        split_ifs <;> push_cast <;> ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [B, Option.elim]
        push_cast
        ring
    have h5 : 0 ≤ ∑ i, c i * ((fun k => (B (some i) k : ℝ)) ⬝ᵥ θ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hθ1 _ (by simp))
    have h6 := mul_pos ht (hθ2 none rfl)
    linarith
  rw [CE.Foundations.integer_marked ℝ B, not_not] at h1
  obtain ⟨z, hz, o, rfl, ho⟩ := h1
  let P : Database X := ∑ i, z (some i) • if e i then I i else 0
  let N : Database X := ∑ i, z (some i) • if e i then 0 else I i
  have hP : r P a b := pair_sum h2 h0 _ _ fun i _ => pair_nsmul h2 h0 (by
    have := hI i
    split_ifs with h
    · simpa only [h, ↓reduceIte] using this
    · exact h0) _
  have hN : r N b a := pair_sum h2 h0' _ _ fun i _ => pair_nsmul h2 h0' (by
    have := hI i
    split_ifs with h
    · exact h0'
    · simpa [h] using this) _
  have hs := (h2 _ _ a b).2 (pair_nsmul_strict h2 h0 hE ho) hP
  have heq : z none • E + P = N := by
    ext x
    by_cases hx : x ∈ S
    · have h3 := hz ⟨x, hx⟩
      rw [Fintype.sum_option] at h3
      have h4 : ((z none • E + P : Database X) x : ℚ) - (N x : ℚ) = 0 := by
        rw [← h3]
        simp only [P, N, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
          smul_eq_mul, B, Option.elim]
        push_cast
        rw [add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      exact_mod_cast sub_eq_zero.mp h4
    · simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
        not_exists, Finsupp.notMem_support_iff] at hx
      simp only [P, N, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, hx.1,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [hx.2 i]
  rw [heq] at hs
  exact hs.2 hN

/-- **One pair of alternatives.** Under A1, A2 and A3 a pair that is ranked strictly in each
direction by some database is represented by a sum over the observations. -/
theorem pair_exists (h1 : OrderAxiom r) (h2 : CombinationAxiom r) (h3 : ArchimedeanAxiom r)
    {a b : A} {E F : Database X} (hE : StrictAt r E a b) (hF : StrictAt r F b a) :
    ∃ t : X → ℝ, RepresentsPair t r a b := by
  classical
  have h0 := pair_zero h1 h3 hE
  have h0' := pair_zero h1 h3 hF
  let G : Set (X →₀ ℝ) :=
    {w | ∃ (I : Database X) (e : Bool), (if e then r I a b else r I b a) ∧
      w = (if e then (1 : ℝ) else -1) • realVec I}
  let C : PointedCone ℝ (X →₀ ℝ) := Submodule.span _ G
  have hG1 : ∀ I, r I a b → realVec I ∈ C := fun I hI =>
    Submodule.subset_span ⟨I, true, by simpa using hI, by simp⟩
  have hG2 : ∀ I, r I b a → -realVec I ∈ C := fun I hI =>
    Submodule.subset_span ⟨I, false, by simpa using hI, by simp⟩
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ w ∈ C, c • w ∈ C := fun c hc w hw =>
    C.smul_mem hc hw
  have hadd : ∀ I J : Database X, realVec (I + J) = realVec I + realVec J := by
    intro I J; ext x; simp
  have hnsmul : ∀ (k : ℕ) (I : Database X), realVec (k • I) = (k : ℝ) • realVec I := by
    intro k I; ext x; simp
  have hEne : realVec E ≠ 0 := by
    intro h
    have hE0 : E = 0 := by
      ext x
      have h4 := DFunLike.congr_fun h x
      rw [realVec_apply] at h4
      simpa using h4
    exact hE.2 (hE0 ▸ h0')
  -- no negative multiple of `E` lies in the cone
  have hkey : ∀ t : ℝ, t • realVec E ∈ C → 0 ≤ t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp ht
    choose I e hI hw using fun i => (g i).2
    refine pair_no_relation h2 h0 h0' hE (fun i => (c i : ℝ)) (fun i => (c i).2) I e hI
      (t := -t) (by linarith) fun x => ?_
    have h4 := DFunLike.congr_fun hg x
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, hw, realVec_apply, smul_eq_mul] at h4
    have h5 : ∑ i, (c i : ℝ) * ((if e i then 1 else -1) * (I i x : ℝ)) = t * (E x : ℝ) := by
      rw [← h4]
      rfl
    rw [h5]
    ring
  -- adding a multiple of `E` moves every vector into the cone
  have hdense : ∀ y : X →₀ ℝ, ∃ t : ℝ, t • realVec E + y ∈ C := by
    obtain ⟨m, _, hm⟩ := id (h3 E F a b hE)
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz =>
      obtain ⟨s, hs⟩ := hy
      obtain ⟨t, ht⟩ := hz
      refine ⟨s + t, ?_⟩
      convert C.add_mem hs ht using 1
      module
    | single x c =>
      have hsing : Finsupp.single x c = c • realVec (Finsupp.single x 1) := by
        ext z
        by_cases hz : x = z
        · subst hz; simp
        · simp [hz]
      rcases le_total 0 c with hc | hc
      · obtain ⟨l, _, hl⟩ := h3 E (Finsupp.single x 1) a b hE
        refine ⟨c * l, ?_⟩
        convert hsm c hc _ (hG1 _ hl.1) using 1
        rw [hadd, hnsmul, hsing]
        module
      · obtain ⟨l, _, hl⟩ := h3 F (Finsupp.single x 1) b a hF
        refine ⟨(-c) * (l * m), ?_⟩
        convert hsm (-c) (by linarith) _ (C.add_mem (hG2 _ hl.1)
          (hsm (l : ℝ) (Nat.cast_nonneg _) _ (hG1 _ hm.1))) using 1
        rw [hadd, hnsmul, hadd, hnsmul, hsing]
        module
  let f : (X →₀ ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (realVec E) 1 hEne
  obtain ⟨g, hg1, hg2⟩ := riesz_extension C f (by
      rintro ⟨x, hx⟩ hxC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h4 := hkey t hxC
      rw [LinearPMap.mkSpanSingleton'_apply]
      simpa using h4) (by
      intro y
      obtain ⟨t, ht⟩ := hdense y
      exact ⟨⟨t • realVec E, Submodule.mem_span_singleton.2 ⟨t, rfl⟩⟩, ht⟩)
  have hgE : g (realVec E) = 1 :=
    (hg1 ⟨realVec E, Submodule.mem_span_singleton_self _⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  let t : X → ℝ := fun x => g (Finsupp.single x 1)
  have htot : ∀ I, total t I = g (realVec I) := fun I => by
    rw [← realTotal_realVec, ← realTotal_of_linear g]
  have hE1 : total t E = 1 := by rw [htot, hgE]
  have hw1 : ∀ I, r I a b → 0 ≤ total t I := fun I hI => by
    rw [htot]; exact hg2 _ (hG1 I hI)
  have hw2 : ∀ I, r I b a → total t I ≤ 0 := fun I hI => by
    have h4 := hg2 _ (hG2 I hI)
    rw [map_neg] at h4
    rw [htot]
    linarith
  have hF1 : total t F < 0 := by
    obtain ⟨l, hl0, hl⟩ := h3 F E b a hF
    have h4 := hw2 _ hl.1
    rw [total_add, total_nsmul, hE1] at h4
    have h5 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
    nlinarith
  have hs1 : ∀ I, StrictAt r I a b → 0 < total t I := fun I hI => by
    obtain ⟨l, hl0, hl⟩ := h3 I F a b hI
    have h4 := hw1 _ hl.1
    rw [total_add, total_nsmul] at h4
    have h5 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
    nlinarith
  have hs2 : ∀ I, StrictAt r I b a → total t I < 0 := fun I hI => by
    obtain ⟨l, hl0, hl⟩ := h3 I E b a hI
    have h4 := hw2 _ hl.1
    rw [total_add, total_nsmul, hE1] at h4
    have h5 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
    nlinarith
  refine ⟨t, fun I => ⟨⟨hw1 I, fun h => ?_⟩, ⟨hw2 I, fun h => ?_⟩⟩⟩
  · by_contra hn
    linarith [hs2 I (strictAt_of_not h1 hn)]
  · by_contra hn
    linarith [hs1 I (strictAt_of_not h1 hn)]

/-- A strict ranking under a function that represents the pair. -/
theorem pair_strict {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) (I : Database X) :
    StrictAt r I a b ↔ 0 < total t I := by
  change r I a b ∧ ¬ r I b a ↔ _
  rw [(ht I).1, (ht I).2, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Reversing the pair changes the sign. -/
theorem pair_neg {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) :
    RepresentsPair (fun x => -t x) r b a := by
  intro I
  have h : total (fun x => -t x) I = -total t I := by
    simpa using total_const_mul (-1) t I
  rw [h, neg_nonneg, neg_nonpos]
  exact ⟨(ht I).2, (ht I).1⟩

/-- Positive multiples represent the same pair. -/
theorem pair_smul {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) {l : ℝ} (hl : 0 < l) :
    RepresentsPair (fun x => l * t x) r a b := by
  intro I
  have h := ht I
  rw [total_const_mul, mul_nonneg_iff_of_pos_left hl]
  refine ⟨h.1, h.2.trans ⟨fun h1 => by nlinarith, fun h1 => ?_⟩⟩
  by_contra hc
  push Not at hc
  linarith [mul_pos hl hc]

/-- Two functions with the same sign on every database, and with a positive and a negative sum
somewhere, are positive multiples of each other. -/
theorem total_sign_unique {s t : X → ℝ}
    (h : ∀ I : Database X, 0 ≤ total s I ↔ 0 ≤ total t I) {E F : Database X}
    (hE : 0 < total s E) (hE' : 0 < total t E) (hF : total s F < 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ x, t x = l * s x := by
  -- databases with a negative sum have equal normalised sums
  have key : ∀ I, total s I < 0 → total s I * total t E = total t I * total s E := by
    have hone : ∀ (p q : X → ℝ), (∀ I : Database X, 0 ≤ total p I ↔ 0 ≤ total q I) →
        0 < total p E → 0 < total q E → ∀ I, total p I < 0 →
          ¬ total p I * total q E < total q I * total p E := by
      intro p q hpq hpE hqE I hpI hlt
      have hqI : total q I < 0 := by
        by_contra hc
        push Not at hc
        linarith [(hpq I).mpr hc]
      have h1 : (-total q I) / total q E < (-total p I) / total p E := by
        rw [div_lt_div_iff₀ hqE hpE]
        linarith
      obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn h1
      have hq0 : (0 : ℝ) < q' := lt_trans (div_pos (by linarith) hqE) hq1
      have hq0' : 0 < q' := by exact_mod_cast hq0
      have hden : (0 : ℝ) < q'.den := Nat.cast_pos.mpr q'.den_pos
      have hnum : (q' : ℝ) = (q'.num.toNat : ℝ) / q'.den := by
        have h2 : ((q'.num.toNat : ℤ) : ℝ) = (q'.num : ℝ) := by
          rw [Int.toNat_of_nonneg (Rat.num_pos.mpr hq0').le]
        have h3 : (q'.num.toNat : ℝ) = (q'.num : ℝ) := by exact_mod_cast h2
        rw [h3]
        exact_mod_cast (Rat.num_div_den q').symm
      rw [hnum] at hq1 hq2
      rw [div_lt_div_iff₀ hqE hden] at hq1
      rw [div_lt_div_iff₀ hden hpE] at hq2
      have h4 := hpq (q'.num.toNat • E + q'.den • I)
      simp only [total_add, total_nsmul] at h4
      have h5 := h4.mpr (by linarith)
      linarith
    intro I hI
    refine le_antisymm (not_lt.mp ?_) (not_lt.mp (hone s t h hE hE' I hI))
    intro hlt
    have hI' : total t I < 0 := by
      by_contra hc
      push Not at hc
      linarith [(h I).mpr hc]
    exact hone t s (fun I => (h I).symm) hE' hE I hI' hlt
  have hall : ∀ I, total s I * total t E = total t I * total s E := by
    intro I
    obtain ⟨n, hn⟩ := exists_nat_gt (total s I / (-total s F))
    rw [div_lt_iff₀ (by linarith)] at hn
    have h1 := key (I + n • F) (by simp only [total_add, total_nsmul]; linarith)
    have h2 := key F hF
    simp only [total_add, total_nsmul] at h1
    linear_combination h1 - (n : ℝ) * h2
  refine ⟨total t E / total s E, div_pos hE' hE, fun x => ?_⟩
  have h1 := hall (Finsupp.single x 1)
  simp only [total_single, Nat.cast_one, one_mul] at h1
  field_simp
  linarith

/-- **One pair of alternatives: uniqueness.** Two functions that represent the same pair, ranked
strictly in each direction by some database, are positive multiples of each other. -/
theorem pair_unique {s t : X → ℝ} {a b : A} (hs : RepresentsPair s r a b)
    (ht : RepresentsPair t r a b) {E F : Database X} (hE : StrictAt r E a b)
    (hF : StrictAt r F b a) : ∃ l : ℝ, 0 < l ∧ ∀ x, t x = l * s x := by
  refine total_sign_unique (fun I => (hs I).1.symm.trans (ht I).1) ((pair_strict hs E).mp hE)
    ((pair_strict ht E).mp hE) (F := F) ?_
  by_contra hc
  push Not at hc
  exact hF.2 ((hs F).1.mpr hc)

end Gilboa.CaseBased
