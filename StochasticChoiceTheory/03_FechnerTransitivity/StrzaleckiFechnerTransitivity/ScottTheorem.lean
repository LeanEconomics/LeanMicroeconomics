/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Order.CountableDenseLinearOrder
import StrzaleckiFechnerTransitivity.Fechnerian

/-!
# Scott's theorem

Strzalecki, *Stochastic Choice Theory*, Axiom 3.22 and Theorem 3.23 (pp. 38-39) and Appendix A.3.4
(p. 170): for a finite set `X`, `ρ` has a Fechnerian representation iff it satisfies the Quadruple
condition and Acyclicity.

* The book cites Scott (1964). The proof here uses the theorem of the alternative with integer
  coefficients of Chambers and Echenique (`integer_marked`).
* The theorem needs a finite set `X`, which the book says only in the text before Axiom 3.22. For
  `X = ℤ × ℤ` with the lexicographic order it is false (`theorem_3_23_printed_false`).
* Acyclicity implies the Quadruple condition, for every set `X`
  (`claim_3_6_acyclicity_quadruple`), so for finite `X` Acyclicity alone is enough
  (`theorem_3_23_acyclicity`).
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility

universe u

variable {X : Type u} {ρ : SCF X}

/-! ### Forms of Acyclicity -/

/-- Acyclicity for sequences with an arbitrary finite index set and an arbitrary last index. -/
theorem Acyclicity.of_fintype (h : Acyclicity ρ) {J : Type*} [Finite J] (x y : J → X)
    (f g : Equiv.Perm J) (j₀ : J)
    (hk : ∀ k, k ≠ j₀ → ρ.binary (x (f k)) (y (g k)) ≤ ρ.binary (x k) (y k)) :
    ρ.binary (x j₀) (y j₀) ≤ ρ.binary (x (f j₀)) (y (g j₀)) := by
  classical
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    (Fin.cast h0 (e₀ j₀)).elim0
  let e : J ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ j₀) (Fin.last n))
  have he : e j₀ = Fin.last n := Equiv.swap_apply_left _ _
  have he' : e.symm (Fin.last n) = j₀ := by rw [← he, Equiv.symm_apply_apply]
  have h1 := h n (fun k => x (e.symm k)) (fun k => y (e.symm k)) (e.symm.trans (f.trans e))
    (e.symm.trans (g.trans e)) fun k hne => by
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hk _ fun h0 => hne (by rw [← he, ← h0, Equiv.apply_symm_apply])
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, he'] using h1

/-- Two finite sequences in which every element occurs equally often are rearrangements of each
other. -/
theorem exists_perm_of_card_eq {J : Type*} [Finite J] {a c : J → X}
    (h : ∀ k, Nat.card {j // a j = k} = Nat.card {j // c j = k}) :
    ∃ f : Equiv.Perm J, ∀ j, a (f j) = c j := by
  let e : ∀ k, {j // c j = k} ≃ {j // a j = k} := fun k =>
    (Finite.card_eq.1 (h k).symm).some
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), fun j => ?_⟩
  exact (e (c j) ⟨j, rfl⟩).2

/-- **Acyclicity for balanced systems**: if `ρ(a_j, b_j) ≥ ρ(c_j, d_j)` for all `j`, and every
alternative occurs in `a` and `d` together as often as in `b` and `c` together, then there is
equality for all `j`. The proof applies Acyclicity to all pairs and their reversed pairs. -/
theorem Acyclicity.balanced (h : Acyclicity ρ) {J : Type*} [Finite J] {a b c d : J → X}
    (hb : ∀ k, Nat.card {j // a j = k} + Nat.card {j // d j = k} =
      Nat.card {j // b j = k} + Nat.card {j // c j = k})
    (hj : ∀ j, ρ.binary (c j) (d j) ≤ ρ.binary (a j) (b j)) (j : J) :
    ρ.binary (c j) (d j) = ρ.binary (a j) (b j) := by
  have hsum : ∀ (p q : J → X) (k : X), Nat.card {s // Sum.elim p q s = k} =
      Nat.card {j // p j = k} + Nat.card {j // q j = k} := fun p q k => by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.subtypeSum (p := fun s => Sum.elim p q s = k))
  obtain ⟨f, hf⟩ := exists_perm_of_card_eq (a := Sum.elim a d) (c := Sum.elim c b) fun k => by
    rw [hsum, hsum, hb, add_comm]
  obtain ⟨g, hg⟩ := exists_perm_of_card_eq (a := Sum.elim b c) (c := Sum.elim d a) fun k => by
    rw [hsum, hsum, ← hb, add_comm]
  have h1 := h.of_fintype (Sum.elim a d) (Sum.elim b c) f g (Sum.inl j) fun s _ => by
    rw [hf, hg]
    rcases s with i | i
    · exact hj i
    · change ρ.binary (b i) (a i) ≤ ρ.binary (d i) (c i)
      rw [binary_swap ρ (a i) (b i), binary_swap ρ (c i) (d i)]
      linarith [hj i]
  rw [hf, hg] at h1
  exact le_antisymm (hj j) h1

/-- **Acyclicity implies the Quadruple condition**, for every set `X`. So the Quadruple condition
is redundant in Theorem 3.23. -/
theorem claim_3_6_acyclicity_quadruple (h : Acyclicity ρ) : QuadrupleCondition ρ := by
  classical
  obtain ⟨c, hcard⟩ : ∃ c : X → X → ℕ, ∀ (p : Fin 2 → X) (k : X),
      Nat.card {j // p j = k} = c (p 0) k + c (p 1) k := by
    refine ⟨fun x k => if x = k then 1 else 0, fun p k => ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  have key : ∀ x y z w, ρ.binary w z ≤ ρ.binary x y → ρ.binary y z ≤ ρ.binary x w := by
    intro x y z w h1
    by_contra! h2
    have h3 := h.balanced (a := ![x, y]) (b := ![y, z]) (c := ![w, x]) (d := ![z, w])
      (fun k => by
        rw [hcard, hcard, hcard, hcard]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
      (fun j => by
        fin_cases j
        · exact h1
        · exact h2.le) 1
    exact h2.ne h3
  exact fun x y z w => ⟨key x y z w, key x w z y⟩

/-! ### Necessity -/

/-- Acyclicity holds if `ρ(x, y)` is ordered by the differences `v(x) - v(y)` of a function `v` with
values in an ordered group. -/
theorem acyclicity_of_group {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {v : X → G} (h : ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ v z - v w ≤ v x - v y) :
    Acyclicity ρ := by
  intro n x y f g hk
  by_contra! h1
  have h2 : v (x (f (Fin.last n))) - v (y (g (Fin.last n))) <
      v (x (Fin.last n)) - v (y (Fin.last n)) := by
    rw [← not_le, ← h, not_le]
    exact h1
  have h3 : ∑ k, (v (x (f k)) - v (y (g k))) < ∑ k, (v (x k) - v (y k)) := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨Fin.last n, Finset.mem_univ _, h2⟩
    by_cases hkn : k = Fin.last n
    · rw [hkn]
      exact h2.le
    · exact (h _ _ _ _).1 (hk k hkn)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp f fun k => v (x k),
    Equiv.sum_comp g fun k => v (y k)] at h3
  exact lt_irrefl _ h3

/-- **Acyclicity is necessary** (Strzalecki, p. 39: "plug it into the representation and see what
happens"), for every set `X`. -/
theorem claim_3_6_acyclicity_necessary (h : HasFechnerRep ρ) : Acyclicity ρ := by
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 h
  exact acyclicity_of_group hv

/-! ### Theorem 3.23 -/

/-- **Scott's theorem in the form (A.2)** (Strzalecki, p. 170): if `X` is finite and `ρ` satisfies
Acyclicity, there is `v` with `ρ(x, y) ≥ ρ(z, w)` iff `v(x) - v(y) ≥ v(z) - v(w)`. -/
theorem claim_A_3_4_scott [Finite X] (h : Acyclicity ρ) : ∃ v : X → ℝ, DifferenceRep v ρ := by
  classical
  cases nonempty_fintype X
  let I := {q : (X × X) × (X × X) // ρ.binary q.2.1 q.2.2 ≤ ρ.binary q.1.1 q.1.2}
  let B : I → X → ℚ := fun i k => (if i.1.1.1 = k then 1 else 0) + (if i.1.2.2 = k then 1 else 0) -
    (if i.1.1.2 = k then 1 else 0) - (if i.1.2.1 = k then 1 else 0)
  let s : I → Prop := fun i => ρ.binary i.1.2.1 i.1.2.2 < ρ.binary i.1.1.1 i.1.1.2
  have hone : ∀ (x : X) (v : X → ℝ), ∑ k, ((if x = k then (1 : ℚ) else 0 : ℚ) : ℝ) * v k = v x :=
    fun x v => by
      rw [Finset.sum_eq_single x (fun k _ hk => by simp [hk.symm]) (by simp)]
      simp
  have hB : ∀ (i : I) (v : X → ℝ), (fun k => (B i k : ℝ)) ⬝ᵥ v =
      v i.1.1.1 + v i.1.2.2 - v i.1.1.2 - v i.1.2.1 := fun i v => by
    simp only [B, dotProduct, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hone]
  have halt := CE.Foundations.integer_marked ℝ B s
  by_cases hex : ∃ θ : X → ℝ, (∀ i, ¬ s i → 0 ≤ (fun k => (B i k : ℝ)) ⬝ᵥ θ) ∧
      ∀ i, s i → 0 < (fun k => (B i k : ℝ)) ⬝ᵥ θ
  · obtain ⟨v, h1, h2⟩ := hex
    refine ⟨v, fun x y z w => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · have h4 : 0 ≤ (fun k => (B ⟨((x, y), (z, w)), h3⟩ k : ℝ)) ⬝ᵥ v := by
        by_cases hs : s ⟨((x, y), (z, w)), h3⟩
        · exact (h2 _ hs).le
        · exact h1 _ hs
      rw [hB] at h4
      dsimp only at h4
      linarith
    · by_contra! h4
      have h5 := h2 ⟨((z, w), (x, y)), h4.le⟩ h4
      rw [hB] at h5
      dsimp only at h5
      linarith
  · exfalso
    obtain ⟨m, hm, i₀, hs, hi₀⟩ := not_not.1 fun h1 => hex (halt.2 h1)
    let J := Σ i : I, Fin (m i)
    have hcard : ∀ (p : I → X) (k : X), (Nat.card {j : J // p j.1 = k} : ℚ) =
        ∑ i, (m i : ℚ) * if p i = k then 1 else 0 := fun p k => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := h.balanced (J := J) (a := fun j => j.1.1.1.1) (b := fun j => j.1.1.1.2)
      (c := fun j => j.1.1.2.1) (d := fun j => j.1.1.2.2) (fun k => by
        have h2 := hm k
        simp only [B, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
        rw [← Nat.cast_inj (R := ℚ)]
        push_cast
        rw [hcard fun i => i.1.1.1, hcard fun i => i.1.2.2, hcard fun i => i.1.1.2,
          hcard fun i => i.1.2.1]
        linarith) (fun j => j.1.2) ⟨i₀, ⟨0, hi₀⟩⟩
    exact absurd h1 (ne_of_lt hs)

/-- For finite `X`, **Acyclicity alone characterizes the Fechnerian model**. -/
theorem theorem_3_23_acyclicity [Finite X] : HasFechnerRep ρ ↔ Acyclicity ρ :=
  ⟨claim_3_6_acyclicity_necessary, fun h => hasFechnerRep_iff.2 (claim_A_3_4_scott h)⟩

/-- **Theorem 3.23** (Scott 1964; Strzalecki, p. 39), for finite `X`: `ρ` has a Fechnerian
representation if and only if it satisfies the Quadruple condition and Acyclicity. -/
theorem theorem_3_23 [Finite X] :
    HasFechnerRep ρ ↔ QuadrupleCondition ρ ∧ Acyclicity ρ :=
  ⟨fun h => ⟨claim_3_6_quadruple_necessary h, claim_3_6_acyclicity_necessary h⟩,
    fun h => theorem_3_23_acyclicity.2 h.2⟩

/-- **Theorem 3.23 is false for infinite `X`** (as printed, the statement does not restrict `X`):
on `ℤ × ℤ` with the lexicographic order let `ρ(x, y)` be a strictly increasing function of the
vector `x - y`. The Quadruple condition and Acyclicity hold, but there is no Fechnerian
representation. The set `X` is countable and all binary probabilities are strictly between zero and
one. -/
theorem theorem_3_23_printed_false : ∃ ρ : SCF (ℤ ×ₗ ℤ),
    (∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1) ∧ QuadrupleCondition ρ ∧ Acyclicity ρ ∧
      ¬ HasFechnerRep ρ := by
  have : Countable (ℤ ×ₗ ℤ) := inferInstanceAs (Countable (ℤ × ℤ))
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (ℤ ×ₗ ℤ) ℚ
  let φ : ℤ ×ₗ ℤ → ℝ := fun a => squash ((e a : ℝ) - (e (-a) : ℝ))
  have hφ : StrictMono φ := fun a b hab => by
    refine squash_strictMono ?_
    have h1 : (e a : ℝ) < e b := Rat.cast_lt.2 (e.strictMono hab)
    have h2 : (e (-b) : ℝ) < e (-a) := Rat.cast_lt.2 (e.strictMono (neg_lt_neg hab))
    linarith
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary (fun x y => φ (x - y)) (fun x y => (squash_pos _).le)
    fun x y => by
      have h1 : squash ((e (y - x) : ℝ) - (e (-(y - x)) : ℝ)) =
          1 - squash ((e (x - y) : ℝ) - (e (-(x - y)) : ℝ)) := by
        rw [← squash_neg, neg_sub y x, neg_sub x y, neg_sub]
      dsimp only [φ]
      rw [h1]
      ring
  have hord : ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ z - w ≤ x - y := fun x y z w => by
    rw [hρ, hρ]
    exact hφ.le_iff_le
  have hac : Acyclicity ρ := acyclicity_of_group (v := id) hord
  refine ⟨ρ, fun x y => by rw [hρ]; exact ⟨squash_pos _, squash_lt_one _⟩,
    claim_3_6_acyclicity_quadruple hac, hac, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 h
  have heq : ∀ x y z w : ℤ ×ₗ ℤ, z - w = x - y → v z - v w = v x - v y := fun x y z w h1 =>
    hv.eq_iff.1 (le_antisymm ((hord _ _ _ _).2 h1.le) ((hord _ _ _ _).2 h1.ge))
  have hlt : ∀ x y : ℤ ×ₗ ℤ, x < y → v x < v y := fun x y h1 => by
    have h2 := hv.lt_iff (x := y) (y := x) (z := x) (w := x)
    rw [sub_self, sub_pos, ← not_le, hord, not_le, sub_self, sub_pos] at h2
    exact h2.1 h1
  let a : ℤ → ℤ ×ₗ ℤ := fun n => toLex (0, n)
  have hstep : ∀ n : ℕ, v (a n) - v (a 0) = n * (v (a 1) - v (a 0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := heq (a 1) (a 0) (a (n + 1 : ℕ)) (a n) (by
        simp only [a, ← toLex_sub, Prod.mk_sub_mk]
        push_cast
        simp)
      push_cast at h1 ih ⊢
      linarith
  have h1 : 0 < v (a 1) - v (a 0) := sub_pos.2 (hlt _ _ (by simp [a, Prod.Lex.toLex_lt_toLex]))
  obtain ⟨n, hn⟩ := Archimedean.arch (v (toLex (1, 0)) - v (a 0)) h1
  rw [nsmul_eq_mul, ← hstep] at hn
  have h2 := hlt (a n) (toLex (1, 0)) (by simp [a, Prod.Lex.toLex_lt_toLex])
  linarith

end Strzalecki.FechnerTransitivity
