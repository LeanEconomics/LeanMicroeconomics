/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.WeightedAverages
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Theorem 11: similarity-weighted probabilities

Gilboa, pp. 253-256 (Billot, Gilboa, Samet and Schmeidler, 2005). A function that assigns a
probability vector to every nonempty finite sequence of cases satisfies Invariance and
Concatenation, and its values are not collinear, if and only if it is a similarity-weighted average
of probability vectors attached to the single cases, and these are not collinear. The vectors are
unique, and the similarity weights are unique up to a positive factor. The set of cases is
arbitrary.

The proof works in any real vector space. This also gives the extension to a general measurable
state space (p. 255), and the version in which beliefs are only given for databases with at least a
fixed number of cases (p. 256).
-/

namespace Gilboa.CaseBased

variable {C T E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}

/-- Finite sequences of at least `N` cases. For `N = 1` these are the databases of Gilboa,
p. 253. -/
abbrev CaseSeq (N : ℕ) (C : Type*) := {l : List C // N ≤ l.length}

/-- The sequence with given entries. -/
def seqOf {r : ℕ} (hr : N ≤ r) (D : Fin r → C) : CaseSeq N C := ⟨List.ofFn D, by simpa using hr⟩

/-- **Concatenation** of two databases (Gilboa, p. 253). -/
def concatSeq (D D' : CaseSeq N C) : CaseSeq N C :=
  ⟨D.1 ++ D'.1, by rw [List.length_append]; exact D.2.trans (Nat.le_add_right _ _)⟩

/-- **Invariance** (Gilboa, p. 254): beliefs do not change when the database is permuted. -/
def Invariance (p : CaseSeq N C → T) : Prop :=
  ∀ (r : ℕ) (hr : N ≤ r) (D : Fin r → C) (e : Equiv.Perm (Fin r)),
    p (seqOf hr D) = p (seqOf hr (D ∘ e))

/-- **Concatenation axiom** (Gilboa, p. 254): the belief given the concatenation of two databases
lies strictly between the beliefs given each of them. -/
def Concatenation (p : CaseSeq N C → E) : Prop :=
  ∀ D D', ∃ l : ℝ, 0 < l ∧ l < 1 ∧ p (concatSeq D D') = l • p D + (1 - l) • p D'

/-- The similarity-weighted average of vectors attached to the cases, the right-hand side of (∗)
in Theorem 11. -/
noncomputable def similarityAverage (s : C → ℝ) (q : C → E) (l : List C) : E :=
  (l.map s).sum⁻¹ • (l.map fun c => s c • q c).sum

/-- Invariance in terms of the permutation relation on lists. -/
theorem invariance_iff_perm (p : CaseSeq N C → T) :
    Invariance p ↔ ∀ D D' : CaseSeq N C, D.1.Perm D'.1 → p D = p D' := by
  classical
  constructor
  · rintro h ⟨l, hl⟩ ⟨l', hl'⟩ hperm
    have hperm : l.Perm l' := hperm
    have hlen : l.length = l'.length := hperm.length_eq
    let e : Fin l.length → Fin l.length := fun i => hperm.symm.idxBij (Fin.cast hlen i)
    have hinj : Function.Injective e := fun i j hij =>
      Fin.cast_injective hlen (hperm.symm.idxBij_injective hij)
    let e' : Equiv.Perm (Fin l.length) :=
      Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj)
    have h1 := h l.length hl l.get e'
    have h2 : seqOf hl l.get = ⟨l, hl⟩ := Subtype.ext (List.ofFn_get l)
    have h3 : seqOf hl (l.get ∘ e') = ⟨l', hl'⟩ := by
      refine Subtype.ext (List.ext_getElem (by simp [seqOf, hlen]) fun i h4 h5 => ?_)
      simp only [seqOf, List.getElem_ofFn, Function.comp_apply, List.get_eq_getElem]
      exact hperm.symm.getElem_idxBij_eq_getElem ⟨i, h5⟩
    rwa [h2, h3] at h1
  · intro h r hr D e
    exact (h _ _ (Equiv.Perm.ofFn_comp_perm e D)).symm

/-- Finite multisets of at least `N` cases, a semigroup under union. -/
def longMultisets (N : ℕ) (C : Type*) : AddSubsemigroup (Multiset C) where
  carrier := {m | N ≤ m.card}
  add_mem' := fun {a b} ha _ => by
    change N ≤ (a + b).card
    rw [Multiset.card_add]
    exact le_trans ha (Nat.le_add_right _ _)

/-- A function of databases as a function of multisets of cases. -/
noncomputable def seqMap (p : CaseSeq N C → T) (m : longMultisets N C) : T :=
  p ⟨m.1.toList, by rw [Multiset.length_toList]; exact m.2⟩

/-- The multiset of the cases of a database. -/
def seqMultiset (D : CaseSeq N C) : longMultisets N C := ⟨(D.1 : Multiset C), D.2⟩

/-- Under Invariance the belief depends on the multiset of cases only. -/
theorem seqMap_seqMultiset {p : CaseSeq N C → T} (h : Invariance p) (D : CaseSeq N C) :
    seqMap p (seqMultiset D) = p D :=
  (invariance_iff_perm p).mp h _ _ (Multiset.coe_eq_coe.mp (Multiset.coe_toList _))

/-- Invariance and Concatenation give a map with betweenness on multisets. -/
theorem seqMap_between {p : CaseSeq N C → E} (h : Invariance p) (hc : Concatenation p) :
    BetweenMap (seqMap p) := by
  intro x y
  obtain ⟨l, h0, h1, h2⟩ := hc
    ⟨x.1.toList, by rw [Multiset.length_toList]; exact x.2⟩
    ⟨y.1.toList, by rw [Multiset.length_toList]; exact y.2⟩
  refine ⟨l, h0, h1, ?_⟩
  rw [seqMap, seqMap, seqMap, ← h2]
  refine (invariance_iff_perm p).mp h _ _ (Multiset.coe_eq_coe.mp ?_)
  change ((x + y).1.toList : Multiset C) = ((x.1.toList ++ y.1.toList : List C) : Multiset C)
  rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, Multiset.coe_toList]
  rfl

/-- The constant database with `N` copies of one case. -/
def repeatSeq (N : ℕ) (c : C) : CaseSeq N C := ⟨List.replicate N c, by simp⟩

/-- **Existence part of Theorem 11**, in a vector space and for databases of at least `N` cases. The
vector attached to a case is the belief given `N` copies of it. -/
theorem similarity_exists (hN : 1 ≤ N) {p : CaseSeq N C → E} (h : Invariance p)
    (hc : Concatenation p) (hn : ¬ Collinear ℝ (Set.range p)) :
    ∃ s : C → ℝ, (∀ c, 0 < s c) ∧
      ∀ D, p D = similarityAverage s (fun c => p (repeatSeq N c)) D.1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn' : ¬ Collinear ℝ (Set.range (seqMap p)) := fun h1 => hn (h1.subset (by
    rintro _ ⟨D, rfl⟩
    exact ⟨seqMultiset D, seqMap_seqMultiset h D⟩))
  obtain ⟨w, hw⟩ := isWeight_exists (seqMap_between h hc) hn'
  let one : C → longMultisets N C := fun c => seqMultiset (repeatSeq N c)
  have hone : ∀ c, seqMap p (one c) = p (repeatSeq N c) := fun c => seqMap_seqMultiset h _
  let s : C → ℝ := fun c => w (one c) / N
  have hs : ∀ c, w (one c) = N * s c := fun c => by simp only [s]; field_simp
  have key : ∀ l : List C, l ≠ [] → ∀ x : longMultisets N C, x.1 = N • (l : Multiset C) →
      w x = N * (l.map s).sum ∧
        w x • seqMap p x = (N : ℝ) • (l.map fun c => s c • p (repeatSeq N c)).sum := by
    intro l
    induction l with
    | nil => exact fun h1 => absurd rfl h1
    | cons c l ih =>
      intro _ x hx
      have hc1 : (one c).1 = N • ({c} : Multiset C) := by
        rw [Multiset.nsmul_singleton]
        rfl
      by_cases hl : l = []
      · subst hl
        have h1 : x = one c := Subtype.ext (by rw [hx, hc1]; rfl)
        rw [h1, hone, hs]
        simp [mul_smul]
      · let y : longMultisets N C := ⟨N • (l : Multiset C), by
          change N ≤ Multiset.card _
          rw [Multiset.card_nsmul, Multiset.coe_card]
          exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hl)⟩
        have h1 : x = one c + y := Subtype.ext (by
          change x.1 = (one c).1 + N • (l : Multiset C)
          rw [hx, hc1, ← nsmul_add, Multiset.singleton_add]
          rfl)
        obtain ⟨h2, h3⟩ := ih hl y rfl
        rw [h1]
        refine ⟨?_, ?_⟩
        · rw [hw.add, h2, hs, List.map_cons, List.sum_cons]
          ring
        · rw [hw.avg, h3, hs, hone, List.map_cons, List.sum_cons, smul_add, mul_smul]
  have hmul : ∀ (d : longMultisets N C) (k : ℕ) (x : longMultisets N C), x.1 = (k + 1) • d.1 →
      w x = (k + 1) * w d ∧ w x • seqMap p x = ((k : ℝ) + 1) • w d • seqMap p d := by
    intro d k
    induction k with
    | zero =>
      intro x hx
      have h1 : x = d := Subtype.ext (by simpa using hx)
      rw [h1]
      simp
    | succ k ih =>
      intro x hx
      let y : longMultisets N C := ⟨(k + 1) • d.1, by
        change N ≤ Multiset.card _
        rw [Multiset.card_nsmul]
        exact le_trans d.2 (Nat.le_mul_of_pos_left _ k.succ_pos)⟩
      obtain ⟨h2, h3⟩ := ih y rfl
      have h1 : x = y + d := Subtype.ext (by rw [hx, succ_nsmul]; rfl)
      rw [h1]
      refine ⟨?_, ?_⟩
      · rw [hw.add, h2]; push_cast; ring
      · rw [hw.avg, h3]; push_cast; module
  refine ⟨s, fun c => div_pos (hw.pos _) hN0, fun D => ?_⟩
  have hD : D.1 ≠ [] := by
    intro h1
    have h2 := D.2
    rw [h1, List.length_nil] at h2
    omega
  let d := seqMultiset D
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  let x : longMultisets (k + 1) C := ⟨(k + 1) • d.1, by
    change k + 1 ≤ Multiset.card _
    rw [Multiset.card_nsmul]
    exact le_trans d.2 (Nat.le_mul_of_pos_left _ k.succ_pos)⟩
  obtain ⟨h1, h2⟩ := key D.1 hD x rfl
  obtain ⟨h3, h4⟩ := hmul d k x rfl
  have h5 : w d = (D.1.map s).sum := by
    refine mul_left_cancel₀ hN0.ne' ?_
    rw [← h1, h3]
    push_cast
    ring
  have h6 : w d • seqMap p d = (D.1.map fun c => s c • p (repeatSeq (k + 1) c)).sum := by
    have h7 : ((k + 1 : ℕ) : ℝ) • (w d • seqMap p d -
        (D.1.map fun c => s c • p (repeatSeq (k + 1) c)).sum) = 0 := by
      rw [smul_sub, ← h2, h4]
      push_cast
      exact sub_self _
    exact sub_eq_zero.mp ((smul_eq_zero.mp h7).resolve_left hN0.ne')
  rw [similarityAverage, ← h6, ← h5, smul_smul, inv_mul_cancel₀ (hw.pos d).ne', one_smul]
  exact (seqMap_seqMultiset h D).symm

/-- A sum of positive weights over a nonempty list is positive. -/
theorem similarity_sum_pos {s : C → ℝ} (hs : ∀ c, 0 < s c) {l : List C} (hl : l ≠ []) :
    0 < (l.map s).sum := by
  refine List.sum_pos _ (fun x hx => ?_) (by simpa using hl)
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  exact hs c

/-- A database of at least one case is not empty. -/
theorem caseSeq_ne_nil (hN : 1 ≤ N) (D : CaseSeq N C) : D.1 ≠ [] := fun h => by
  have h2 := D.2
  rw [h, List.length_nil] at h2
  omega

/-- The similarity-weighted average for a constant database is the vector of its case. In
particular `p̂(c)` is also the belief given any number of replications of `c` (Gilboa, p. 256). -/
theorem claim_20_3_replications {s : C → ℝ} (hs : ∀ c, 0 < s c) (q : C → E) {k : ℕ}
    (hk : 1 ≤ k) (c : C) : similarityAverage s q (List.replicate k c) = q c := by
  have h1 : (k : ℝ) * s c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hs c).ne'
  simp only [similarityAverage, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h1,
    one_smul]

/-- Similarity-weighted averages satisfy Invariance. -/
theorem similarity_invariance {p : CaseSeq N C → E} {s : C → ℝ} {q : C → E}
    (h : ∀ D, p D = similarityAverage s q D.1) : Invariance p := by
  rw [invariance_iff_perm]
  intro D D' hperm
  rw [h, h, similarityAverage, similarityAverage, (hperm.map s).sum_eq, (hperm.map _).sum_eq]

/-- Similarity-weighted averages satisfy Concatenation. -/
theorem similarity_concatenation (hN : 1 ≤ N) {p : CaseSeq N C → E} {s : C → ℝ} {q : C → E}
    (hs : ∀ c, 0 < s c) (h : ∀ D, p D = similarityAverage s q D.1) : Concatenation p := by
  intro D D'
  have h1 := similarity_sum_pos hs (caseSeq_ne_nil hN D)
  have h2 := similarity_sum_pos hs (caseSeq_ne_nil hN D')
  have h3 := add_pos h1 h2
  refine ⟨(D.1.map s).sum / ((D.1.map s).sum + (D'.1.map s).sum), div_pos h1 h3,
    (div_lt_one h3).mpr (by linarith), ?_⟩
  rw [h, h, h]
  simp only [similarityAverage, concatSeq, List.map_append, List.sum_append]
  rw [smul_smul, smul_smul, smul_add]
  congr 2
  · field_simp
  · field_simp
    ring

/-- If the vectors of the cases are on one line, so are all similarity-weighted averages. -/
theorem similarity_collinear (hN : 1 ≤ N) {p : CaseSeq N C → E} {s : C → ℝ} {q : C → E}
    (hs : ∀ c, 0 < s c) (h : ∀ D, p D = similarityAverage s q D.1)
    (hq : Collinear ℝ (Set.range q)) : Collinear ℝ (Set.range p) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hq ⊢
  obtain ⟨o, v, hv⟩ := hq
  choose! t ht using fun c => hv (q c) (Set.mem_range_self c)
  refine ⟨o, v, ?_⟩
  rintro _ ⟨D, rfl⟩
  refine ⟨(D.1.map s).sum⁻¹ * (D.1.map fun c => s c * t c).sum, ?_⟩
  have h1 : ∀ l : List C, (l.map fun c => s c • q c).sum =
      (l.map fun c => s c * t c).sum • v + (l.map s).sum • o := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [ht c, vadd_eq_add]
      module
  rw [h, similarityAverage, h1, vadd_eq_add, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (similarity_sum_pos hs (caseSeq_ne_nil hN D)).ne', one_smul]

/-- **Theorem 11 in general form.** Beliefs may take values in any set `T` that is embedded in a
real vector space, for instance probability vectors or probability measures, and may be given only
for databases with at least `N` cases, where `N` is positive. -/
theorem theorem_11_general (hN : 1 ≤ N) {i : T → E} (hi : Function.Injective i)
    (p : CaseSeq N C → T) :
    (Invariance p ∧ Concatenation (fun D => i (p D)) ∧
      ¬ Collinear ℝ (Set.range fun D => i (p D))) ↔
      ∃ (q : C → T) (s : C → ℝ), ¬ Collinear ℝ (Set.range fun c => i (q c)) ∧ (∀ c, 0 < s c) ∧
        ∀ D, i (p D) = similarityAverage s (fun c => i (q c)) D.1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : Invariance fun D => i (p D) := fun r hr D e => congrArg i (h1 r hr D e)
    obtain ⟨s, hs, h4⟩ := similarity_exists hN h1' h2 h3
    exact ⟨fun c => p (repeatSeq N c), s, fun h5 => h3 (similarity_collinear hN hs h4 h5), hs, h4⟩
  · rintro ⟨q, s, h1, hs, h2⟩
    refine ⟨fun r hr D e => hi (similarity_invariance h2 r hr D e),
      similarity_concatenation hN hs h2, fun h3 => h1 (h3.subset ?_)⟩
    rintro _ ⟨c, rfl⟩
    refine ⟨repeatSeq N c, ?_⟩
    change i (p (repeatSeq N c)) = i (q c)
    rw [h2]
    exact claim_20_3_replications hs _ hN c

/-- **Uniqueness in Theorem 11, general form.** If the vectors of the cases are not all equal, they
are determined by the beliefs, and the weights are determined up to a positive factor. -/
theorem theorem_11_general_unique (hN : 1 ≤ N) {i : T → E} (hi : Function.Injective i)
    {p : CaseSeq N C → T} {q : C → T} {s : C → ℝ} (hs : ∀ c, 0 < s c)
    (h : ∀ D, i (p D) = similarityAverage s (fun c => i (q c)) D.1)
    (hq : ∃ c d, q c ≠ q d) (q' : C → T) (s' : C → ℝ) :
    ((∀ c, 0 < s' c) ∧ ∀ D, i (p D) = similarityAverage s' (fun c => i (q' c)) D.1) ↔
      q' = q ∧ ∃ l : ℝ, 0 < l ∧ ∀ c, s' c = l * s c := by
  constructor
  · rintro ⟨hs', h'⟩
    have hrep : ∀ {u : C → ℝ} {g : C → T}, (∀ c, 0 < u c) →
        (∀ D, i (p D) = similarityAverage u (fun c => i (g c)) D.1) →
        ∀ c, i (p (repeatSeq N c)) = i (g c) := fun hu hg c => by
      rw [hg]
      exact claim_20_3_replications hu _ hN c
    have hqq : q' = q := funext fun c => hi ((hrep hs' h' c).symm.trans (hrep hs h c))
    refine ⟨hqq, ?_⟩
    have hinv : Invariance fun D => i (p D) := similarity_invariance h
    have hweight : ∀ {u : C → ℝ} {g : C → T}, (∀ c, 0 < u c) →
        (∀ D, i (p D) = similarityAverage u (fun c => i (g c)) D.1) →
        IsWeight (seqMap fun D => i (p D)) fun m => (m.1.map u).sum := by
      intro u g hu hg
      have hsum : ∀ m : longMultisets N C, (m.1.map u).sum = (m.1.toList.map u).sum := by
        intro m
        conv_lhs => rw [← Multiset.coe_toList m.1]
        rw [Multiset.map_coe, Multiset.sum_coe]
      have hsum' : ∀ m : longMultisets N C,
          (m.1.map fun c => u c • i (g c)).sum = (m.1.toList.map fun c => u c • i (g c)).sum := by
        intro m
        conv_lhs => rw [← Multiset.coe_toList m.1]
        rw [Multiset.map_coe, Multiset.sum_coe]
      have hpos : ∀ m : longMultisets N C, 0 < (m.1.map u).sum := by
        intro m
        rw [hsum]
        exact similarity_sum_pos hu (caseSeq_ne_nil hN
          ⟨m.1.toList, by rw [Multiset.length_toList]; exact m.2⟩)
      have hval : ∀ m : longMultisets N C, (m.1.map u).sum • seqMap (fun D => i (p D)) m =
          (m.1.map fun c => u c • i (g c)).sum := by
        intro m
        rw [seqMap, hg, similarityAverage, ← hsum, ← hsum', smul_smul,
          mul_inv_cancel₀ (hpos m).ne', one_smul]
      refine ⟨hpos, fun x y => ?_, fun x y => ?_⟩
      · change ((x.1 + y.1).map u).sum = _
        rw [Multiset.map_add, Multiset.sum_add]
      · rw [hval, hval, hval]
        change ((x.1 + y.1).map _).sum = _
        rw [Multiset.map_add, Multiset.sum_add]
    obtain ⟨c, d, hcd⟩ := hq
    have hsingle : ∀ c, seqMap (fun D => i (p D)) (seqMultiset (repeatSeq N c)) = i (q c) :=
      fun c => (seqMap_seqMultiset hinv _).trans (hrep hs h c)
    obtain ⟨l, hl, hll⟩ := isWeight_unique (hweight hs h) (hweight hs' h')
      (o := seqMultiset (repeatSeq N c)) (a := seqMultiset (repeatSeq N d)) (by
        rw [hsingle, hsingle]
        exact fun h1 => hcd (hi h1))
    refine ⟨l, hl, fun c => ?_⟩
    have h1 := hll (seqMultiset (repeatSeq N c))
    have h2 : ∀ u : C → ℝ, ((seqMultiset (repeatSeq N c)).1.map u).sum = N * u c := by
      intro u
      change (((List.replicate N c : List C) : Multiset C).map u).sum = _
      rw [Multiset.map_coe, Multiset.sum_coe, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul]
    rw [h2, h2] at h1
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine mul_left_cancel₀ hN0.ne' ?_
    linarith
  · rintro ⟨rfl, l, hl, hll⟩
    refine ⟨fun c => by rw [hll]; exact mul_pos hl (hs c), fun D => ?_⟩
    have h1 : (D.1.map s').sum = l * (D.1.map s).sum := by
      rw [show s' = fun c => l * s c from funext hll, List.sum_map_mul_left]
    have h2 : (D.1.map fun c => s' c • i (q' c)).sum =
        l • (D.1.map fun c => s c • i (q' c)).sum := by
      simp only [hll, mul_smul]
      rw [List.smul_sum, List.map_map]
      rfl
    rw [h, similarityAverage, similarityAverage, h1, h2, smul_smul, mul_inv, mul_comm l⁻¹,
      mul_assoc, inv_mul_cancel₀ hl.ne', mul_one]

variable {W : Type*} [Fintype W]

/-- Probability vectors on a finite set of states, the set `Δ(Ω)` of Gilboa, p. 254. -/
abbrev ProbVector (W : Type*) [Fintype W] := {x : W → ℝ // (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}

/-- A similarity-weighted average of vectors, coordinate by coordinate. -/
theorem similarityAverage_apply {V : Type*} (s : C → ℝ) (q : C → V → ℝ) (l : List C) (v : V) :
    similarityAverage s q l v = (l.map fun c => s c * q c v).sum / (l.map s).sum := by
  have h1 : ∀ l : List C, (l.map fun c => s c • q c).sum v = (l.map fun c => s c * q c v).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp [ih]
  rw [similarityAverage, Pi.smul_apply, h1, smul_eq_mul, div_eq_inv_mul]

/-- **Theorem 11** (Gilboa, p. 255; Billot, Gilboa, Samet and Schmeidler, 2005). Beliefs about a
finite set of states, given for every nonempty finite sequence of cases, satisfy Invariance and
Concatenation and are not all collinear if and only if formula (∗) holds: they are averages of
probability vectors of the single cases, which are not all collinear, weighted by positive
similarities. The set of cases is arbitrary. -/
theorem theorem_11 (p : CaseSeq 1 C → ProbVector W) :
    (Invariance p ∧ Concatenation (fun D => (p D : W → ℝ)) ∧
      ¬ Collinear ℝ (Set.range fun D => (p D : W → ℝ))) ↔
      ∃ (q : C → ProbVector W) (s : C → ℝ),
        ¬ Collinear ℝ (Set.range fun c => (q c : W → ℝ)) ∧ (∀ c, 0 < s c) ∧
        ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
          (D.1.map fun c => s c * (q c : W → ℝ) v).sum / (D.1.map s).sum := by
  rw [theorem_11_general le_rfl (i := fun x : ProbVector W => (x : W → ℝ))
    Subtype.val_injective p]
  simp only [funext_iff, similarityAverage_apply]

/-- **Uniqueness in Theorem 11** (Gilboa, p. 255). The probability vectors of the cases are unique,
and the similarity function is unique up to multiplication by a positive number. -/
theorem theorem_11_unique {p : CaseSeq 1 C → ProbVector W} {q : C → ProbVector W} {s : C → ℝ}
    (hq : ¬ Collinear ℝ (Set.range fun c => (q c : W → ℝ))) (hs : ∀ c, 0 < s c)
    (h : ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s c * (q c : W → ℝ) v).sum / (D.1.map s).sum)
    (q' : C → ProbVector W) (s' : C → ℝ) :
    ((∀ c, 0 < s' c) ∧ ∀ (D : CaseSeq 1 C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s' c * (q' c : W → ℝ) v).sum / (D.1.map s').sum) ↔
      q' = q ∧ ∃ l : ℝ, 0 < l ∧ ∀ c, s' c = l * s c := by
  rw [← theorem_11_general_unique le_rfl (i := fun x : ProbVector W => (x : W → ℝ))
    Subtype.val_injective hs (fun D => funext fun v => by rw [h, similarityAverage_apply])
    ?_ q' s']
  · simp only [funext_iff, similarityAverage_apply]
  · by_contra hc
    push Not at hc
    refine hq ?_
    rcases isEmpty_or_nonempty C with he | ⟨⟨c⟩⟩
    · rw [Set.range_eq_empty]
      exact collinear_empty ℝ _
    · refine (collinear_singleton ℝ (q c : W → ℝ)).subset ?_
      rintro _ ⟨d, rfl⟩
      simp [hc d c]

/-- **Theorem 11 for a general measurable state space** (Gilboa, p. 255). The same equivalence for
beliefs that are probability measures; the combinations are taken on every measurable set. -/
theorem claim_20_3_measurable_states {S : Type*} [MeasurableSpace S]
    (p : CaseSeq 1 C → MeasureTheory.ProbabilityMeasure S) :
    let i : MeasureTheory.ProbabilityMeasure S → {B : Set S // MeasurableSet B} → ℝ :=
      fun m B => (m : MeasureTheory.Measure S).real B.1
    (Invariance p ∧ Concatenation (fun D => i (p D)) ∧
      ¬ Collinear ℝ (Set.range fun D => i (p D))) ↔
      ∃ (q : C → MeasureTheory.ProbabilityMeasure S) (s : C → ℝ),
        ¬ Collinear ℝ (Set.range fun c => i (q c)) ∧ (∀ c, 0 < s c) ∧
        ∀ (D : CaseSeq 1 C) (B : Set S), MeasurableSet B →
          (p D : MeasureTheory.Measure S).real B =
            (D.1.map fun c => s c * (q c : MeasureTheory.Measure S).real B).sum /
              (D.1.map s).sum := by
  intro i
  have hi : Function.Injective i := by
    intro m m' h
    refine MeasureTheory.ProbabilityMeasure.toMeasure_injective
      (MeasureTheory.Measure.ext fun B hB => ?_)
    have h1 : (m : MeasureTheory.Measure S).real B = (m' : MeasureTheory.Measure S).real B :=
      congrFun h ⟨B, hB⟩
    exact (MeasureTheory.measureReal_eq_measureReal_iff (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)).mp h1
  rw [theorem_11_general le_rfl hi p]
  simp only [funext_iff, similarityAverage_apply, Subtype.forall, i]

/-- **Theorem 11 for databases with many cases** (Gilboa, p. 256). Beliefs that are only given for
databases with at least `N` cases still have the form (∗), and the vector of a case is the belief
given `N` replications of it. -/
theorem claim_20_3_many_cases (hN : 1 ≤ N) (p : CaseSeq N C → ProbVector W)
    (h1 : Invariance p) (h2 : Concatenation (fun D => (p D : W → ℝ)))
    (h3 : ¬ Collinear ℝ (Set.range fun D => (p D : W → ℝ))) :
    ∃ s : C → ℝ, (∀ c, 0 < s c) ∧ ∀ (D : CaseSeq N C) (v : W), (p D : W → ℝ) v =
      (D.1.map fun c => s c * (p (repeatSeq N c) : W → ℝ) v).sum / (D.1.map s).sum := by
  obtain ⟨s, hs, h⟩ := similarity_exists hN (p := fun D => (p D : W → ℝ))
    (fun r hr D e => congrArg _ (h1 r hr D e)) h2 h3
  exact ⟨s, hs, fun D v => by rw [← similarityAverage_apply, ← h]⟩

end Gilboa.CaseBased
