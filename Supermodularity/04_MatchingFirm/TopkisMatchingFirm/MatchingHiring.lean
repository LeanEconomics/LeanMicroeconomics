/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.MatchingExchange

/-!
# Hiring no worker or several workers of a type

Topkis, *Supermodularity and Complementarity*, Section 3.2, p. 97: the model covers firms that hire
no worker of some type, or several workers of one type.

* `claim_3_2_no_worker`, `claim_3_2_no_worker_optimal`: add `m` artificial workers to each type,
  with a quality below all others. The matchings of the larger market are the assignments in which a
  firm may hire no worker of a type, and the optimal ones correspond.
* `IsPooledMatching`: several types of workers come from the same pool, as when a type is
  replicated. The constraint of (3.2.1) must be changed (`claim_3_2_pooled_differs`), and with the
  changed constraint there still is an increasing optimal assignment
  (`claim_3_2_pooled_increasing`).
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### No worker of a type -/

/-- An assignment in which a firm may hire no worker of a type: `p j i = none` when firm `j` hires
no worker of type `i`, and no quality is used more often than it is available. -/
def IsPartialMatching {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (p : Fin m → ι → Option ℝ) :
    Prop :=
  ∀ i z, (Finset.univ.filter fun j => some z = p j i).card ≤ (X i).count z

/-- The labour market with `m` artificial workers of quality `a i` added to each type `i`
(Topkis, p. 97). -/
def withArtificial {ι : Type*} (m : ℕ) (a : ι → ℝ) (X : ι → Multiset ℝ) : ι → Multiset ℝ :=
  fun i => X i + Multiset.replicate m (a i)

/-- Hiring no worker of type `i` is written as hiring an artificial worker, of quality `a i`. -/
def encodeHiring {ι : Type*} (a : ι → ℝ) (p : ι → Option ℝ) : ι → ℝ := fun i => (p i).getD (a i)

/-- Hiring an artificial worker of type `i` is read as hiring no worker of this type. -/
noncomputable def decodeHiring {ι : Type*} (a : ι → ℝ) (x : ι → ℝ) : ι → Option ℝ :=
  fun i => if x i = a i then none else some (x i)

/-- The hired workers of a partial matching are available. -/
theorem IsPartialMatching.mem {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {p : Fin m → ι → Option ℝ}
    (hp : IsPartialMatching X p) {j : Fin m} {i : ι} {z : ℝ} (h : p j i = some z) : z ∈ X i :=
  Multiset.count_pos.1 ((Finset.card_pos.2 ⟨j, by simp [h]⟩).trans_le (hp i z))

/-- Decoding is a left inverse of encoding for the hired workers of a partial matching. -/
theorem decode_encodeHiring {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) {p : Fin m → ι → Option ℝ} (hp : IsPartialMatching X p)
    (j : Fin m) : decodeHiring a (encodeHiring a (p j)) = p j := by
  funext i
  rcases h : p j i with _ | z
  · simp [decodeHiring, encodeHiring, h]
  · simp [decodeHiring, encodeHiring, h, (ha i z (hp.mem h)).ne']

/-- Encoding is a left inverse of decoding. -/
theorem encode_decodeHiring {ι : Type*} (a x : ι → ℝ) :
    encodeHiring a (decodeHiring a x) = x := by
  funext i
  by_cases h : x i = a i <;> simp [decodeHiring, encodeHiring, h]

/-- Permitting a firm to hire no worker of a type (Topkis, p. 97). Add `m` artificial workers to
each type, with a quality strictly below all other qualities. Then the assignments in which a firm
may hire no worker of a type correspond one-to-one to the matchings of the larger labour market. -/
theorem claim_3_2_no_worker {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) :
    Set.BijOn (fun (p : Fin m → ι → Option ℝ) j => encodeHiring a (p j))
      {p | IsPartialMatching X p} {x | IsMatching (withArtificial m a X) x} := by
  refine ⟨fun p hp => isMatching_iff_count.2 fun i z => ?_, fun p hp q hq hpq => ?_,
    fun x hx => ⟨fun j => decodeHiring a (x j), fun i z => ?_, ?_⟩⟩
  · rw [withArtificial, Multiset.count_add, Multiset.count_replicate]
    by_cases hz : a i = z
    · simp only [hz, ↓reduceIte]
      exact ((Finset.card_le_univ _).trans (Fintype.card_fin m).le).trans (Nat.le_add_left _ _)
    · simp only [hz, ↓reduceIte, add_zero]
      refine (Finset.card_le_card fun j hj => ?_).trans (hp i z)
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h1 := hj.2
      rcases h : p j i with _ | y
      · simp only [encodeHiring, h, Option.getD_none] at h1
        exact absurd h1.symm hz
      · simp only [encodeHiring, h, Option.getD_some] at h1
        rw [h1]
  · funext j
    rw [← decode_encodeHiring ha hp j, ← decode_encodeHiring ha hq j]
    exact congrArg (decodeHiring a) (congrFun hpq j)
  · by_cases hz : a i = z
    · have h1 : (Finset.univ.filter fun j => some z = decodeHiring a (x j) i) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j _ h => ?_
        by_cases h2 : x j i = a i
        · simp [decodeHiring, h2] at h
        · simp only [decodeHiring, h2, ↓reduceIte, Option.some.injEq] at h
          exact h2 (h.symm.trans hz.symm)
      rw [h1, Finset.card_empty]
      exact Nat.zero_le _
    · have h1 := isMatching_iff_count.1 hx i z
      rw [withArtificial, Multiset.count_add, Multiset.count_replicate] at h1
      simp only [hz, ↓reduceIte, add_zero] at h1
      refine (Finset.card_le_card fun j hj => ?_).trans h1
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h := hj.2
      by_cases h2 : x j i = a i
      · simp [decodeHiring, h2] at h
      · simpa only [decodeHiring, h2, ↓reduceIte, Option.some.injEq] using h
  · funext j
    exact encode_decodeHiring a (x j)

/-- The matching problem of the larger labour market solves the problem in which a firm may hire no
worker of a type (Topkis, p. 97). Let `G q j` be the profit of firm `j` with the hired workers `q`,
and let `f` be a profit function for which an artificial worker has the same effect as no worker.
Then an assignment is optimal exactly when the corresponding matching is. -/
theorem claim_3_2_no_worker_optimal {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) {G : (ι → Option ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hf : ∀ p : Fin m → ι → Option ℝ, IsPartialMatching X p →
      ∀ j, f (encodeHiring a (p j)) j = G (p j) j)
    {p : Fin m → ι → Option ℝ} (hp : IsPartialMatching X p) :
    p ∈ argmaxOn (fun q : Fin m → ι → Option ℝ => ∑ j, G (q j) j) {q | IsPartialMatching X q} ↔
      (fun j => encodeHiring a (p j)) ∈ optimalMatchings (withArtificial m a X) f := by
  have hB := claim_3_2_no_worker (m := m) ha
  have h1 : ∀ q : Fin m → ι → Option ℝ, IsPartialMatching X q →
      totalProfit f (fun j => encodeHiring a (q j)) = ∑ j, G (q j) j := fun q hq =>
    Finset.sum_congr rfl fun j _ => hf q hq j
  constructor
  · intro h
    refine ⟨hB.mapsTo hp, fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hB.surjOn hx
    dsimp only
    rw [h1 q hq, h1 p hp]
    exact h.2 q hq
  · intro h
    refine ⟨hp, fun q hq => ?_⟩
    have h2 := h.2 _ (hB.mapsTo hq)
    dsimp only at h2 ⊢
    rwa [h1 q hq, h1 p hp] at h2

/-- For each profit function `G` of the hired workers there is a profit function `f` for which an
artificial worker has the same effect as no worker. -/
theorem claim_3_2_no_worker_profit {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {a : ι → ℝ}
    (ha : ∀ i, ∀ z ∈ X i, a i < z) (G : (ι → Option ℝ) → Fin m → ℝ) :
    ∃ f : (ι → ℝ) → Fin m → ℝ, ∀ p : Fin m → ι → Option ℝ, IsPartialMatching X p →
      ∀ j, f (encodeHiring a (p j)) j = G (p j) j :=
  ⟨fun x j => G (decodeHiring a x) j, fun p hp j => by
    dsimp only
    rw [decode_encodeHiring ha hp j]⟩

/-! ### Several workers from one pool -/

/-- The workers of type `i` come from the pool `pool i`, and `Y k` is the multiset of qualities in
the pool `k`. An assignment is a **pooled matching** when, over all types with the same pool, no
quality is used more often than it is available. -/
def IsPooledMatching {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ} (pool : ι → κ)
    (Y : κ → Multiset ℝ) (x : Fin m → ι → ℝ) : Prop :=
  ∀ k z, ∑ i with pool i = k, (Finset.univ.filter fun j => z = x j i).card ≤ (Y k).count z

/-- With one pool for each type the pooled matchings are the matchings. -/
theorem claim_3_2_pooled_id {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {X : ι → Multiset ℝ}
    {x : Fin m → ι → ℝ} : IsPooledMatching id X x ↔ IsMatching X x := by
  rw [isMatching_iff_count]
  refine forall₂_congr fun i z => ?_
  have h1 : (Finset.univ.filter fun k : ι => id k = i) = {i} := by
    ext k
    simp
  rw [h1, Finset.sum_singleton]

/-- Each type of a pooled matching satisfies the constraint of (3.2.1) for its pool. -/
theorem IsPooledMatching.isMatching {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ}
    {pool : ι → κ} {Y : κ → Multiset ℝ} {x : Fin m → ι → ℝ} (hx : IsPooledMatching pool Y x) :
    IsMatching (fun i => Y (pool i)) x := by
  refine isMatching_iff_count.2 fun i z => le_trans ?_ (hx (pool i) z)
  exact Finset.single_le_sum
    (f := fun i => (Finset.univ.filter fun j => z = x j i).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)

/-- When a type of workers is replicated, problem (3.2.1) has to be modified, because the types come
from the same pool (Topkis, p. 97). With one firm, two types and a pool of one worker, (3.2.1) for
the two types separately would let the firm hire this worker twice. -/
theorem claim_3_2_pooled_differs :
    ∃ (pool : Fin 2 → Fin 1) (Y : Fin 1 → Multiset ℝ) (x : Fin 1 → Fin 2 → ℝ),
      IsMatching (fun i => Y (pool i)) x ∧ ¬IsPooledMatching pool Y x := by
  refine ⟨fun _ => 0, fun _ => {1}, fun _ _ => 1, fun i => by simp, fun h => ?_⟩
  have h1 := h 0 1
  simp at h1

/-- An exchange keeps an assignment a pooled matching. -/
theorem IsPooledMatching.exchange {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ}
    {pool : ι → κ} {Y : κ → Multiset ℝ} {x : Fin m → ι → ℝ} (hx : IsPooledMatching pool Y x)
    {j k : Fin m} (h : j ≠ k) : IsPooledMatching pool Y (exchange x j k) := fun l z => by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (hx l z)
  have h1 := congrArg (Multiset.count z) (exchange_map_eq x h i)
  rw [Multiset.count_map, Multiset.count_map] at h1
  exact h1

/-- Theorem 3.2.3 when several types of workers come from one pool: if there is a pooled matching
and `f x j` is supermodular in `(x, j)`, some optimal pooled matching is increasing. -/
theorem claim_3_2_pooled_increasing {ι κ : Type*} [Fintype ι] [DecidableEq κ] {m : ℕ}
    {pool : ι → κ} {Y : κ → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hne : {x : Fin m → ι → ℝ | IsPooledMatching pool Y x}.Nonempty)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2)
      (qualityBox (fun i => Y (pool i)) ×ˢ Set.univ)) :
    ∃ x ∈ argmaxOn (totalProfit f) {x : Fin m → ι → ℝ | IsPooledMatching pool Y x},
      Monotone x := by
  have hfin : {x : Fin m → ι → ℝ | IsPooledMatching pool Y x}.Finite :=
    (claim_3_2_finitely_many fun i => Y (pool i)).subset fun x hx => hx.isMatching
  obtain ⟨x, hx⟩ := maximizers_nonempty_of_finite (f := totalProfit f) hfin hne
  obtain ⟨y, hy, hxy, hmono⟩ := exchange_reaches_monotone hfin
    (fun z hz w ⟨j, k, hjk, _, hw⟩ => hw ▸ IsPooledMatching.exchange hz hjk.ne) hx.1
  exact ⟨y, ⟨hy, fun z hz => (hx.2 z hz).trans (exchange_totalProfit_le_of_reaches
    (qualityBox_isSublattice _) hf (IsPooledMatching.isMatching hx.1).mem_box hxy).2⟩, hmono⟩

end Topkis.MatchingFirm
