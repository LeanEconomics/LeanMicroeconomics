/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import CEFoundations.UtilityRepresentation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Utilitarian rationalizability

Chambers and Echenique, *Revealed Preference Theory*, §11.1.1, pp. 162-164: Theorem 11.5, due to
Fishburn. Given preferences `≽ᵢ` of finitely many agents over a finite set and a transitive relation
`≽₀`, there are utility representations `uᵢ` whose sum increases strictly along `≻₀` and is constant
along `∼₀` iff no finite family of comparisons of `≽₀` between two disjoint lists of alternatives is
matched the other way round by every agent, unless all comparisons involved are indifferences.

The proof follows the book: the theorem of the alternative in integers, cancellation of an
alternative that appears in both lists by the transitivity of `≽₀`, and a matching of the lists for
each agent, here obtained by sorting them. The relation `≽₀` may be incomplete; its transitivity
cannot be dropped (`theorem_11_5_needs_transitive`). Real utilities may be replaced by utilities in
any ordered field, for instance the rationals (`claim_11_5_rational`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {X N : Type*}

/-- `≽₀` is utilitarian rationalizable by the profile `R` with utilities in the ordered field
`K`. -/
def UtilitarianRationalizableIn (K : Type*) [Field K] [LinearOrder K] [Fintype N]
    (R₀ : X → X → Prop) (R : N → X → X → Prop) : Prop :=
  ∃ u : N → X → K, (∀ i x y, R i x y ↔ u i y ≤ u i x) ∧
    (∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
    ∀ x y, IndiffPart R₀ x y → ∑ i, u i x = ∑ i, u i y

/-- `≽₀` is utilitarian rationalizable by `≽₁, …, ≽ₙ`, p. 162: there are real utility
representations `uᵢ` of the `≽ᵢ` such that `x ≻₀ y` implies `∑ uᵢ(x) > ∑ uᵢ(y)` and `x ∼₀ y` implies
`∑ uᵢ(x) = ∑ uᵢ(y)`. -/
def UtilitarianRationalizable [Fintype N] (R₀ : X → X → Prop) (R : N → X → X → Prop) : Prop :=
  ∃ u : N → X → ℝ, (∀ i, Represents (u i) (R i)) ∧
    (∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
    ∀ x y, IndiffPart R₀ x y → ∑ i, u i x = ∑ i, u i y

/-- The condition of Theorem 11.5, p. 162: for all finite disjoint lists `x`, `y` of equal length,
repetitions allowed, and all permutations `σᵢ`, if `x_j ≽₀ y_j` and `y_j ≽ᵢ x_{σᵢ(j)}` throughout
then all these comparisons are indifferences. -/
def FishburnCondition (R₀ : X → X → Prop) (R : N → X → X → Prop) : Prop :=
  ∀ (K : ℕ) (x y : Fin K → X) (σ : N → Equiv.Perm (Fin K)), (∀ k l, x k ≠ y l) →
    (∀ j, R₀ (x j) (y j)) → (∀ i j, R i (y j) (x (σ i j))) →
      (∀ j, IndiffPart R₀ (x j) (y j)) ∧ ∀ i j, IndiffPart (R i) (y j) (x (σ i j))

theorem utilitarianRationalizable_iff_real [Fintype N] {R₀ : X → X → Prop}
    {R : N → X → X → Prop} :
    UtilitarianRationalizable R₀ R ↔ UtilitarianRationalizableIn ℝ R₀ R := Iff.rfl

/-! ### Remarks in the text -/

/-- If `≽₀` is complete, the two conditions say that `u₀ = ∑ uᵢ` is a utility representation of
`≽₀`, p. 162. -/
theorem claim_11_5_complete [Fintype N] {R₀ : X → X → Prop} (hR₀ : CompleteRel R₀)
    (u : N → X → ℝ) :
    ((∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
      ∀ x y, IndiffPart R₀ x y → ∑ i, u i x = ∑ i, u i y) ↔
      Represents (fun x => ∑ i, u i x) R₀ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine (represents_iff_of_complete hR₀).2 ⟨fun x y hxy => ?_, h1⟩
    by_cases hyx : R₀ y x
    · exact (h2 x y ⟨hxy, hyx⟩).ge
    · exact (h1 x y ⟨hxy, hyx⟩).le
  · exact fun h => ⟨fun x y => h.strict_iff.1, fun x y => h.indiff_iff.1⟩

/-- The system of inequalities (I)-(IV) in the proof, p. 163. -/
theorem claim_11_5_system [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔ ∃ u : N → X → ℝ,
      (∀ x y, R₀ x y → ∑ i, u i y ≤ ∑ i, u i x) ∧
      (∀ x y, StrictPart R₀ x y → ∑ i, u i y < ∑ i, u i x) ∧
      (∀ i x y, R i x y → u i y ≤ u i x) ∧ ∀ i x y, StrictPart (R i) x y → u i y < u i x := by
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨u, fun x y hxy => ?_, h2, fun i x y => (h1 i x y).1, fun i x y => (h1 i).strict_iff.1⟩
    by_cases hyx : R₀ y x
    · exact (h3 x y ⟨hxy, hyx⟩).ge
    · exact (h2 x y ⟨hxy, hyx⟩).le
  · rintro ⟨u, h1, h2, h3, h4⟩
    exact ⟨u, fun i => (represents_iff_of_complete (hR i).complete).2 ⟨h3 i, h4 i⟩, h2,
      fun x y h => le_antisymm (h1 y x h.2) (h1 x y h.1)⟩

/-! ### Necessity -/

/-- Necessity in Theorem 11.5. The lists need not be disjoint, the set of alternatives need not be
finite and `≽₀` need not be transitive. -/
theorem utilitarian_necessity {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (h : UtilitarianRationalizableIn K R₀ R) {L : ℕ} {x y : Fin L → X}
    {σ : N → Equiv.Perm (Fin L)} (h0 : ∀ j, R₀ (x j) (y j))
    (hi : ∀ i j, R i (y j) (x (σ i j))) :
    (∀ j, IndiffPart R₀ (x j) (y j)) ∧ ∀ i j, IndiffPart (R i) (y j) (x (σ i j)) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have hle0 : ∀ j ∈ Finset.univ, ∑ i, u i (y j) ≤ ∑ i, u i (x j) := by
    intro j _
    by_cases hyx : R₀ (y j) (x j)
    · exact (h3 _ _ ⟨h0 j, hyx⟩).ge
    · exact (h2 _ _ ⟨h0 j, hyx⟩).le
  have hlei : ∀ i, ∀ j ∈ Finset.univ, u i (x (σ i j)) ≤ u i (y j) :=
    fun i j _ => (h1 i _ _).1 (hi i j)
  have hperm : ∀ i, ∑ j, u i (x (σ i j)) = ∑ j, u i (x j) := fun i =>
    Equiv.sum_comp (σ i) fun j => u i (x j)
  have hsi : ∀ i ∈ Finset.univ, ∑ j, u i (x j) ≤ ∑ j, u i (y j) := fun i _ =>
    (hperm i).symm.le.trans (Finset.sum_le_sum (hlei i))
  have hs0 := Finset.sum_le_sum hle0
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => u i (x j))] at hs0
  have heq := le_antisymm hs0 (Finset.sum_le_sum hsi)
  have heqi := (Finset.sum_eq_sum_iff_of_le hsi).1 heq.symm
  constructor
  · rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => u i (x j))] at heq
    have := (Finset.sum_eq_sum_iff_of_le hle0).1 heq
    intro j
    refine ⟨h0 j, ?_⟩
    by_contra hyx
    exact (h2 _ _ ⟨h0 j, hyx⟩).ne (this j (Finset.mem_univ j))
  · intro i j
    have h4 := (Finset.sum_eq_sum_iff_of_le (hlei i)).1
      ((hperm i).trans (heqi i (Finset.mem_univ i)))
    exact ⟨hi i j, (h1 i _ _).2 (h4 j (Finset.mem_univ j)).ge⟩

/-! ### Matching two lists -/

/-- If every function that increases along the preference `R` has a sum over the list `y` at least
as large as over the list `x`, then the two lists can be matched so that each `y j` is weakly
preferred to its partner. -/
theorem exists_matching [Finite X] {R : X → X → Prop} (hR : IsPreference R) {L : ℕ}
    {x y : Fin L → X}
    (h : ∀ f : X → ℚ, (∀ a b, R a b → f b ≤ f a) → ∑ j, f (x j) ≤ ∑ j, f (y j)) :
    ∃ σ : Equiv.Perm (Fin L), ∀ j, R (y j) (x (σ j)) := by
  classical
  obtain ⟨v, hv⟩ := theorem_1_1_countable hR
  let s := Tuple.sort fun j => v (x j)
  let t := Tuple.sort fun j => v (y j)
  have hs : Monotone fun j => v (x (s j)) := Tuple.monotone_sort fun j => v (x j)
  have ht : Monotone fun j => v (y (t j)) := Tuple.monotone_sort fun j => v (y j)
  have key : ∀ k, v (x (s k)) ≤ v (y (t k)) := by
    intro k
    by_contra hk
    rw [not_le] at hk
    let f : X → ℚ := fun a => if v (x (s k)) ≤ v a then 1 else 0
    have hf := h f fun a b hab => by
      have := (hv a b).1 hab
      simp only [f]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans this) h2
      · exact zero_le_one
      · exact le_rfl
    rw [← Equiv.sum_comp s, ← Equiv.sum_comp t fun j => f (y j)] at hf
    refine absurd hf (not_le.2 (Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩))
    · simp only [f]
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd (hs ?_) h2
        by_contra hj
        exact absurd (h1.trans (ht (not_le.1 hj).le)) (not_le.2 hk)
      · exact zero_le_one
      · exact le_rfl
    · simp only [f, not_le.2 hk, le_refl, ↓reduceIte, zero_lt_one]
  refine ⟨t.symm.trans s, fun j => (hv _ _).2 ?_⟩
  simpa using key (t.symm j)

/-! ### Cancellation -/

/-- The condition of Theorem 11.5 applied to a multiset of comparisons in which an alternative may
occur on both sides: such alternatives are cancelled with the transitivity of `≽₀`. -/
theorem FishburnCondition.multiset [Finite X] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (hc : FishburnCondition R₀ R) (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i))
    (M : Multiset (X × X)) (hM : ∀ p ∈ M, R₀ p.1 p.2)
    (hd : ∀ i, ∀ f : X → ℚ, (∀ a b, R i a b → f b ≤ f a) →
      (M.map fun p => f p.1).sum ≤ (M.map fun p => f p.2).sum) :
    (∀ p ∈ M, IndiffPart R₀ p.1 p.2) ∧ ∀ i, ∀ f : X → ℚ, (∀ a b, R i a b → f b ≤ f a) →
      (M.map fun p => f p.1).sum = (M.map fun p => f p.2).sum := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hdis : ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2
    · obtain ⟨l, rfl⟩ := Quot.exists_rep M
      have hsum : ∀ g : X × X → ℚ, ∑ j : Fin l.length, g (l.get j) =
          (Multiset.map g (l : Multiset (X × X))).sum := fun g => by
        rw [Multiset.map_coe, Multiset.sum_coe]
        exact Fin.sum_univ_fun_getElem l g
      have hmem : ∀ j, l.get j ∈ (l : Multiset (X × X)) := fun j => List.get_mem l j
      have hmatch : ∀ i, ∃ σ : Equiv.Perm (Fin l.length),
          ∀ j, R i (l.get j).2 (l.get (σ j)).1 := fun i =>
        exists_matching (hR i) (x := fun j => (l.get j).1) (y := fun j => (l.get j).2)
          fun f hf => by
            rw [hsum fun p => f p.1, hsum fun p => f p.2]
            exact hd i f hf
      choose σ hσ using hmatch
      obtain ⟨h1, h2⟩ := hc l.length (fun j => (l.get j).1) (fun j => (l.get j).2) σ
        (fun k m => hdis _ (hmem k) _ (hmem m)) (fun j => hM _ (hmem j)) hσ
      refine ⟨fun p hp => ?_, fun i f hf => ?_⟩
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_coe.1 hp)
        exact h1 j
      · have e1 := hsum fun p => f p.1
        have e2 := hsum fun p => f p.2
        refine e1.symm.trans (Eq.trans ?_ e2)
        rw [← Equiv.sum_comp (σ i)]
        exact Finset.sum_congr rfl fun j _ =>
          le_antisymm (hf _ _ (h2 i j).1) (hf _ _ (h2 i j).2)
    · push Not at hdis
      obtain ⟨⟨z, y⟩, hp, ⟨x, z'⟩, hq, hz⟩ := hdis
      obtain rfl : z = z' := hz
      obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hp
      rcases Multiset.mem_cons.1 hq with he | hq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨h1, h2⟩ := ih M₁.card (by rw [← hn, Multiset.card_cons]; lia) M₁
          (fun p hp => hM p (Multiset.mem_cons_of_mem hp))
          (fun i f hf => by simpa using hd i f hf) rfl
        have h0 := hM _ hp
        refine ⟨fun p hp => ?_, fun i f hf => by simpa using h2 i f hf⟩
        rcases Multiset.mem_cons.1 hp with rfl | hp
        · exact ⟨h0, h0⟩
        · exact h1 p hp
      · obtain ⟨M₂, rfl⟩ := Multiset.exists_cons_of_mem hq
        have h0 := hM _ hp
        have h0' := hM _ (Multiset.mem_cons_of_mem hq)
        simp only at h0 h0'
        obtain ⟨h1, h2⟩ := ih ((x, y) ::ₘ M₂).card
          (by rw [← hn]; simp only [Multiset.card_cons]; lia) ((x, y) ::ₘ M₂)
          (fun p hp => by
            rcases Multiset.mem_cons.1 hp with rfl | hp
            · exact ht _ _ _ h0' h0
            · exact hM p (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp)))
          (fun i f hf => by
            have := hd i f hf
            simp only [Multiset.map_cons, Multiset.sum_cons] at this ⊢
            linarith) rfl
        have h3 := h1 (x, y) (Multiset.mem_cons_self _ _)
        refine ⟨fun p hp => ?_, fun i f hf => ?_⟩
        · rcases Multiset.mem_cons.1 hp with rfl | hp
          · exact ⟨h0, ht _ _ _ h3.2 h0'⟩
          · rcases Multiset.mem_cons.1 hp with rfl | hp
            · exact ⟨h0', ht _ _ _ h0 h3.2⟩
            · exact h1 p (Multiset.mem_cons_of_mem hp)
        · have := h2 i f hf
          simp only [Multiset.map_cons, Multiset.sum_cons] at this ⊢
          linarith

/-! ### Sufficiency -/

/-- The rows of the matrix in the proof, p. 163: `1_{N×{x}} - 1_{N×{y}}` for `x ≽₀ y` and
`1_{(i,x)} - 1_{(i,y)}` for `x ≽ᵢ y`. -/
def utilitarianRow [DecidableEq X] [DecidableEq N] (R₀ : X → X → Prop) (R : N → X → X → Prop) :
    {p : X × X // R₀ p.1 p.2} ⊕ {q : N × X × X // R q.1 q.2.1 q.2.2} → N × X → ℚ
  | Sum.inl p, k => (if p.1.1 = k.2 then 1 else 0) - if p.1.2 = k.2 then 1 else 0
  | Sum.inr q, k => if q.1.1 = k.1 then
      (if q.1.2.1 = k.2 then 1 else 0) - (if q.1.2.2 = k.2 then 1 else 0) else 0

/-- The rows of types (II) and (IV), those of strict comparisons. -/
def utilitarianStrict (R₀ : X → X → Prop) (R : N → X → X → Prop) :
    {p : X × X // R₀ p.1 p.2} ⊕ {q : N × X × X // R q.1 q.2.1 q.2.2} → Prop
  | Sum.inl p => StrictPart R₀ p.1.1 p.1.2
  | Sum.inr q => StrictPart (R q.1.1) q.1.2.1 q.1.2.2

/-- Sufficiency in Theorem 11.5, with utilities in an arbitrary ordered field. -/
theorem utilitarian_sufficiency (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop} (ht : TransitiveRel R₀)
    (hR : ∀ i, IsPreference (R i)) (hc : FishburnCondition R₀ R) :
    UtilitarianRationalizableIn K R₀ R := by
  classical
  cases nonempty_fintype X
  have hrow0 : ∀ (θ : N × X → K) (p : {p : X × X // R₀ p.1 p.2}),
      (fun k => (utilitarianRow R₀ R (Sum.inl p) k : K)) ⬝ᵥ θ =
        ∑ i, θ (i, p.1.1) - ∑ i, θ (i, p.1.2) := by
    intro θ p
    simp only [dotProduct, utilitarianRow, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sub_mul, Finset.sum_sub_distrib, apply_ite (Rat.cast (K := K))]
  have hrowi : ∀ (θ : N × X → K) (q : {q : N × X × X // R q.1 q.2.1 q.2.2}),
      (fun k => (utilitarianRow R₀ R (Sum.inr q) k : K)) ⬝ᵥ θ =
        θ (q.1.1, q.1.2.1) - θ (q.1.1, q.1.2.2) := by
    intro θ q
    simp only [dotProduct, utilitarianRow, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1.1]
    · simp [sub_mul, Finset.sum_sub_distrib, apply_ite (Rat.cast (K := K))]
    · intro i _ hi
      simp [hi.symm]
    · simp
  by_contra hno
  have hcert := (integer_marked K (utilitarianRow R₀ R) (utilitarianStrict R₀ R)).not.1 (by
    rintro ⟨θ, h1, h2⟩
    have h3 : ∀ r, 0 ≤ (fun k => (utilitarianRow R₀ R r k : K)) ⬝ᵥ θ := fun r => by
      by_cases hs : utilitarianStrict R₀ R r
      · exact (h2 r hs).le
      · exact h1 r hs
    refine hno ⟨fun i x => θ (i, x), fun i x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y h => ?_,
      fun x y h => ?_⟩
    · have := h3 (Sum.inr ⟨(i, x, y), h⟩)
      rw [hrowi] at this
      exact sub_nonneg.1 this
    · by_contra hn
      have hs := (hR i).complete.strictPart_iff.2 hn
      have := h2 (Sum.inr ⟨(i, y, x), hs.1⟩) hs
      rw [hrowi] at this
      exact absurd h (not_le.2 (sub_pos.1 this))
    · have := h2 (Sum.inl ⟨(x, y), h.1⟩) h
      rw [hrow0] at this
      exact sub_pos.1 this
    · have h4 := h3 (Sum.inl ⟨(x, y), h.1⟩)
      have h5 := h3 (Sum.inl ⟨(y, x), h.2⟩)
      rw [hrow0] at h4 h5
      exact le_antisymm (sub_nonneg.1 h5) (sub_nonneg.1 h4))
  rw [not_not] at hcert
  obtain ⟨z, hz, r, hr, hzr⟩ := hcert
  -- the certificate, tested against a function `f` for agent `i`
  have htest : ∀ (i : N) (f : X → ℚ),
      ∑ p : {p : X × X // R₀ p.1 p.2}, (z (Sum.inl p) : ℚ) * (f p.1.1 - f p.1.2) +
        ∑ q : {q : N × X × X // R q.1 q.2.1 q.2.2}, (z (Sum.inr q) : ℚ) *
          (if q.1.1 = i then f q.1.2.1 - f q.1.2.2 else 0) = 0 := by
    intro i f
    have h1 : ∑ c, f c * ∑ r, (z r : ℚ) * utilitarianRow R₀ R r (i, c) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hz, mul_zero]
    simp only [Finset.mul_sum] at h1
    rw [Finset.sum_comm, Fintype.sum_sum_type] at h1
    refine Eq.trans ?_ h1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun q _ => ?_)
    · simp only [utilitarianRow, mul_left_comm (f _), ← Finset.mul_sum]
      simp [mul_sub, Finset.sum_sub_distrib]
    · simp only [utilitarianRow, mul_left_comm (f _), ← Finset.mul_sum]
      split_ifs with h
      · simp [mul_sub, Finset.sum_sub_distrib]
      · simp
  let M : Multiset (X × X) := ∑ p : {p : X × X // R₀ p.1 p.2}, z (Sum.inl p) • {p.1}
  have hMsum : ∀ g : X × X → ℚ, (M.map g).sum =
      ∑ p : {p : X × X // R₀ p.1 p.2}, (z (Sum.inl p) : ℚ) * g p.1 := by
    intro g
    let φ : Multiset (X × X) →+ ℚ :=
      Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)
    have hφ : ∀ m, φ m = (m.map g).sum := fun _ => rfl
    rw [← hφ, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_nsmul, hφ, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
  have hMR : ∀ p ∈ M, R₀ p.1 p.2 := by
    intro p hp
    obtain ⟨q, -, hq⟩ := Multiset.mem_sum.1 hp
    obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hq)
    exact q.2
  have hterm : ∀ (i : N) (f : X → ℚ), (∀ a b, R i a b → f b ≤ f a) →
      ∀ q ∈ (Finset.univ : Finset {q : N × X × X // R q.1 q.2.1 q.2.2}),
        0 ≤ (z (Sum.inr q) : ℚ) * (if q.1.1 = i then f q.1.2.1 - f q.1.2.2 else 0) := by
    intro i f hf q _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    split_ifs with h
    · exact sub_nonneg.2 (hf _ _ (h ▸ q.2))
    · exact le_rfl
  have hdiff : ∀ f : X → ℚ, (M.map fun p => f p.1).sum - (M.map fun p => f p.2).sum =
      ∑ p : {p : X × X // R₀ p.1 p.2}, (z (Sum.inl p) : ℚ) * (f p.1.1 - f p.1.2) := by
    intro f
    rw [hMsum fun p => f p.1, hMsum fun p => f p.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (mul_sub _ _ _).symm
  obtain ⟨h1, h2⟩ := hc.multiset ht hR M hMR fun i f hf => by
    have h3 := htest i f
    have h4 := Finset.sum_nonneg (hterm i f hf)
    have h5 := hdiff f
    linarith
  rcases r with p | ⟨⟨i, a, b⟩, hab⟩
  · have hp : p.1 ∈ M := Multiset.mem_sum.2 ⟨p, Finset.mem_univ p,
      Multiset.mem_nsmul.2 ⟨hzr.ne', Multiset.mem_singleton_self _⟩⟩
    exact hr.2 (h1 _ hp).2
  · let f : X → ℚ := fun c => if R i c a then 1 else 0
    have hf : ∀ c d, R i c d → f d ≤ f c := by
      intro c d hcd
      simp only [f]
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd ((hR i).trans _ _ _ hcd h3) h4
      · exact zero_le_one
      · exact le_rfl
    have h3 := htest i f
    rw [← hdiff f, h2 i f hf, sub_self, zero_add,
      Finset.sum_eq_zero_iff_of_nonneg (hterm i f hf)] at h3
    have h4 := h3 ⟨(i, a, b), hab⟩ (Finset.mem_univ _)
    have h5 : ¬ R i b a := hr.2
    simp only [f, (hR i).refl a, h5, ↓reduceIte, sub_zero, mul_one, Nat.cast_eq_zero] at h4
    exact hzr.ne' h4

/-- Theorem 11.5 with utilities in an arbitrary ordered field `K`. -/
theorem theorem_11_5_field (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop} (ht : TransitiveRel R₀)
    (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizableIn K R₀ R ↔ FishburnCondition R₀ R :=
  ⟨fun h _ _ _ _ _ h0 hi => utilitarian_necessity h h0 hi,
    utilitarian_sufficiency K ht hR⟩

/-- **Theorem 11.5** (Fishburn; Chambers-Echenique, pp. 162-163). Let `X` be finite, `≽₀` a
transitive relation and `≽₁, …, ≽ₙ` preference relations on `X`. Then `≽₀` is utilitarian
rationalizable by `≽₁, …, ≽ₙ` iff for all finite disjoint sequences `x`, `y` of equal length and all
permutations `σᵢ` with `x_j ≽₀ y_j` and `y_j ≽ᵢ x_{σᵢ(j)}` for all `i`, `j`, all these comparisons
are indifferences. -/
theorem theorem_11_5 [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔ FishburnCondition R₀ R := theorem_11_5_field ℝ ht hR

/-- Rational utilities are enough: a relation that is utilitarian rationalizable with real utilities
is so with rational ones. -/
theorem claim_11_5_rational [Finite X] [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔ UtilitarianRationalizableIn ℚ R₀ R :=
  (theorem_11_5 ht hR).trans (theorem_11_5_field ℚ ht hR).symm

/-- The same characterization without the word disjoint: the condition then ranges over more
sequences but is equivalent. -/
theorem theorem_11_5_all_sequences [Finite X] [Fintype N] {R₀ : X → X → Prop}
    {R : N → X → X → Prop} (ht : TransitiveRel R₀) (hR : ∀ i, IsPreference (R i)) :
    UtilitarianRationalizable R₀ R ↔
      ∀ (K : ℕ) (x y : Fin K → X) (σ : N → Equiv.Perm (Fin K)), (∀ j, R₀ (x j) (y j)) →
        (∀ i j, R i (y j) (x (σ i j))) →
          (∀ j, IndiffPart R₀ (x j) (y j)) ∧ ∀ i j, IndiffPart (R i) (y j) (x (σ i j)) :=
  ⟨fun h _ _ _ _ h0 hi => utilitarian_necessity (K := ℝ) h h0 hi,
    fun h => (theorem_11_5 ht hR).2 fun K x y σ _ => h K x y σ⟩

/-! ### Examples -/

/-- The sequences of length one: a utilitarian society never goes against a unanimous strict
opinion, nor against a unanimous weak one that is strict for somebody. -/
theorem utilitarian_pareto [Fintype N] {R₀ : X → X → Prop} {R : N → X → X → Prop}
    (h : UtilitarianRationalizable R₀ R) {x y : X} (hall : ∀ i, R i y x) :
    ¬ StrictPart R₀ x y ∧ ((∃ i, StrictPart (R i) y x) → ¬ R₀ x y) := by
  have key : R₀ x y → IndiffPart R₀ x y ∧ ∀ i, IndiffPart (R i) y x := fun h0 => by
    obtain ⟨h1, h2⟩ := utilitarian_necessity (K := ℝ) h (L := 1) (x := fun _ => x)
      (y := fun _ => y) (σ := fun _ => Equiv.refl _) (fun _ => h0) fun i _ => hall i
    exact ⟨h1 0, fun i => h2 i 0⟩
  exact ⟨fun hs => hs.2 (key hs.1).1.2, fun ⟨i, hi⟩ h0 => hi.2 ((key h0).2 i).2⟩

/-- An instance of Theorem 11.5: two agents with exactly opposed strict preferences over three
alternatives and the society `1 ∼ 2 ≻ 0`. -/
theorem utilitarian_instance :
    ∃ (R₀ : Fin 3 → Fin 3 → Prop) (R : Fin 2 → Fin 3 → Fin 3 → Prop), IsPreference R₀ ∧
      (∀ i, IsStrictPreference (R i)) ∧ (∀ x y, R 0 x y ↔ R 1 y x) ∧ StrictPart R₀ 1 0 ∧
      IndiffPart R₀ 1 2 ∧ UtilitarianRationalizable R₀ R ∧ FishburnCondition R₀ R := by
  let v : Fin 2 → Fin 3 → ℕ := ![![0, 2, 3], ![2, 1, 0]]
  let w : Fin 3 → ℕ := ![2, 3, 3]
  have hw : ∀ x, w x = ∑ i, v i x := by decide
  have hinj : ∀ i x y, v i x = v i y → x = y := by decide
  have h0 : IsPreference fun x y => w y ≤ w x :=
    ⟨fun x y => le_total _ _, fun _ _ _ h h' => h'.trans h⟩
  have h1 : ∀ i, IsStrictPreference fun x y => v i y ≤ v i x := fun i =>
    ⟨fun x y => le_total _ _, fun _ _ _ h h' => h'.trans h,
      fun x y hne h h' => hne (hinj i x y (le_antisymm h' h))⟩
  have h2 : UtilitarianRationalizable (fun x y => w y ≤ w x) fun i x y => v i y ≤ v i x := by
    have hs : ∀ x, ∑ i, (v i x : ℝ) = (w x : ℝ) := fun x => by
      rw [hw]
      push_cast
      rfl
    refine ⟨fun i x => (v i x : ℝ), fun i x y => Nat.cast_le.symm, fun x y h => ?_,
      fun x y h => ?_⟩
    · rw [hs, hs]
      exact Nat.cast_lt.2 (not_le.1 h.2)
    · rw [hs, hs]
      exact congrArg _ (le_antisymm h.2 h.1)
  exact ⟨_, _, h0, h1, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, h2,
    (theorem_11_5 h0.trans fun i => (h1 i).isPreference).1 h2⟩

/-- The transitivity of `≽₀` cannot be dropped in Theorem 11.5: a cycle `0 ≻₀ 1 ≻₀ 2 ≻₀ 0` with two
agents ranking `0, 1, 2` and `2, 0, 1` satisfies the condition on disjoint sequences and is not
utilitarian rationalizable. -/
theorem theorem_11_5_needs_transitive :
    ∃ (R₀ : Fin 3 → Fin 3 → Prop) (R : Fin 2 → Fin 3 → Fin 3 → Prop), CompleteRel R₀ ∧
      (∀ i, IsPreference (R i)) ∧ FishburnCondition R₀ R ∧ ¬ UtilitarianRationalizable R₀ R := by
  let v : Fin 2 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 0, 2]]
  refine ⟨fun x y => y ≠ x + 2, fun i x y => v i y ≤ v i x, by unfold CompleteRel; decide,
    fun i => ⟨fun x y => le_total _ _, fun _ _ _ h h' => h'.trans h⟩, ?_, ?_⟩
  · intro K x y σ hdis h0 hi
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨fun j => j.elim0, fun _ j => j.elim0⟩
    · exfalso
      have h1 : ∀ a b : Fin 3, b ≠ a + 2 → a ≠ b → b = a + 1 := by decide
      have h2 : ∀ a b : Fin 3, a ≠ b + 1 → b ≠ a + 1 → a = b := by decide
      have h3 : ∀ a : Fin 3, ∃ i, ¬ v i a ≤ v i (a + 1) := by decide
      have hy : ∀ j, y j = x j + 1 := fun j => h1 _ _ (h0 j) (hdis j j)
      have hx : ∀ j k, x j = x k := fun j k =>
        h2 _ _ (hy k ▸ hdis j k) (hy j ▸ hdis k j)
      obtain ⟨i, hn⟩ := h3 (x ⟨0, hK⟩)
      have := hi i ⟨0, hK⟩
      rw [hy, hx (σ i ⟨0, hK⟩) ⟨0, hK⟩] at this
      exact hn this
  · rintro ⟨u, -, h, -⟩
    have h1 := h 0 1 ⟨by decide, by decide⟩
    have h2 := h 1 2 ⟨by decide, by decide⟩
    have h3 := h 2 0 ⟨by decide, by decide⟩
    exact lt_asymm (h1.trans h3) h2

end CE.SocialChoice
