/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import StrzaleckiPerturbedUtility.AdditiveCost

/-!
# Acyclicity and additive representations

Strzalecki, *Stochastic Choice Theory*, Axiom 3.38 and the text after it (pp. 42-43).

* `Acyclicity` is Axiom 3.38. The pairs `(x_k, A_k)`, `k = 1, …, n`, are indexed by `Fin (n + 1)`,
  so the first pair has index `0` and the last one `Fin.last n`; every `n ≥ 1` of the book is
  covered.
* `HasAdditiveRep` says that the relation `(x, A) ≽* (y, B)` iff `ρ(x, A) ≥ ρ(y, B)` is represented
  by a sum `v(x) + l(A)`.
* `exists_additive_of_noCycle` is the theorem of the alternative behind Theorem 3.39: on a finite
  set `X`, relations on item-menu pairs without cycles have an additive representation. It is stated
  for a family of menus, since it is also used for binary menus.
-/

namespace Strzalecki.PerturbedUtility

open Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-! ### The axiom -/

/-- **Axiom 3.38, Acyclicity, for the menus of the family `𝒜`.** -/
def AcyclicOn (𝒜 : Set (Finset X)) (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, A k ∈ 𝒜) → (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    ρ.P (A (g 0)) (x (f 0)) < ρ.P (A 0) (x 0) →
    (∀ k, k ≠ 0 → k ≠ Fin.last n → ρ.P (A (g k)) (x (f k)) ≤ ρ.P (A k) (x k)) →
    ρ.P (A (Fin.last n)) (x (Fin.last n)) < ρ.P (A (g (Fin.last n))) (x (f (Fin.last n)))

/-- **Axiom 3.38, Acyclicity** (Strzalecki, p. 42): for pairs `x_k ∈ A_k` and permutations `f`, `g`
with `x_{f(k)} ∈ A_{g(k)}`, if `ρ(x_1, A_1) > ρ(x_{f(1)}, A_{g(1)})` and
`ρ(x_k, A_k) ≥ ρ(x_{f(k)}, A_{g(k)})` for `1 < k < n`, then
`ρ(x_n, A_n) < ρ(x_{f(n)}, A_{g(n)})`. -/
def Acyclicity (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    ρ.P (A (g 0)) (x (f 0)) < ρ.P (A 0) (x 0) →
    (∀ k, k ≠ 0 → k ≠ Fin.last n → ρ.P (A (g k)) (x (f k)) ≤ ρ.P (A k) (x k)) →
    ρ.P (A (Fin.last n)) (x (Fin.last n)) < ρ.P (A (g (Fin.last n))) (x (f (Fin.last n)))

theorem acyclicity_iff_univ (ρ : SCF X) : Acyclicity ρ ↔ AcyclicOn Set.univ ρ :=
  ⟨fun h n x A f g _ => h n x A f g, fun h n x A f g => h n x A f g fun _ => trivial⟩

/-- There is no cycle for the weak relation `ge` with a step for the strict relation `gt`. -/
def NoCycle (𝒜 : Set (Finset X)) (ge gt : X × Finset X → X × Finset X → Prop) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, A k ∈ 𝒜) → (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    (∀ k, ge (x k, A k) (x (f k), A (g k))) → ¬ gt (x 0, A 0) (x (f 0), A (g 0))

/-- Axiom 3.38 forbids the cycles with one strict step. -/
theorem AcyclicOn.noCycle {𝒜 : Set (Finset X)} {ρ : SCF X} (h : AcyclicOn 𝒜 ρ) :
    NoCycle 𝒜 (fun a b => ρ.P b.2 b.1 ≤ ρ.P a.2 a.1) fun a b => ρ.P b.2 b.1 < ρ.P a.2 a.1 :=
  fun n x A f g h1 h2 h3 h4 =>
    absurd (h n x A f g h1 h2 h4 fun k _ _ => h3 k) (not_lt.2 (h3 (Fin.last n)))

/-- **The xylophones and the accordions** (Strzalecki, p. 43): the sum of the weights
`v(x) + l(A)` does not depend on how the items and the menus are paired up. -/
theorem claim_3_8_instruments {n : ℕ} (v : X → ℝ) (l : Finset X → ℝ) (x : Fin n → X)
    (A : Fin n → Finset X) (f g : Equiv.Perm (Fin n)) :
    ∑ k, (v (x (f k)) + l (A (g k))) = ∑ k, (v (x k) + l (A k)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp f fun k => v (x k),
    Equiv.sum_comp g fun k => l (A k)]

/-- Additive weights cannot decrease weakly along a cycle and strictly at one step. -/
theorem no_cycle_of_weights {n : ℕ} {v : X → ℝ} {l : Finset X → ℝ} {x : Fin n → X}
    {A : Fin n → Finset X} {f g : Equiv.Perm (Fin n)}
    (h : ∀ k, v (x (f k)) + l (A (g k)) ≤ v (x k) + l (A k)) (k₀ : Fin n) :
    ¬ v (x (f k₀)) + l (A (g k₀)) < v (x k₀) + l (A k₀) := fun hlt =>
  absurd (claim_3_8_instruments v l x A f g)
    (Finset.sum_lt_sum (fun k _ => h k) ⟨k₀, Finset.mem_univ _, hlt⟩).ne

/-! ### Consequences of the axiom -/

/-- **No menu effects** (Strzalecki, p. 43): under Acyclicity `ρ(x, A) ≥ ρ(y, A)` iff
`ρ(x, B) ≥ ρ(y, B)`, for `x, y ∈ A ∩ B`. The set `X` is arbitrary. -/
theorem claim_3_8_no_reversal {ρ : SCF X} (h : Acyclicity ρ) {A B : Finset X} {x y : X}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    ρ.P A y ≤ ρ.P A x ↔ ρ.P B y ≤ ρ.P B x := by
  have key : ∀ {A B : Finset X}, x ∈ A → y ∈ A → x ∈ B → y ∈ B →
      ρ.P A y ≤ ρ.P A x → ρ.P B y ≤ ρ.P B x := by
    intro A B hxA hyA hxB hyB hle
    by_contra hn
    have h1 := h 1 ![y, x] ![B, A] (Equiv.swap 0 1) 1 (fun k => by
      fin_cases k
      · exact ⟨hyB, hxB⟩
      · exact ⟨hxA, hyA⟩) (not_le.1 hn) (fun k h0 h1 => by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1)
    exact absurd h1 (not_lt.2 hle)
  exact ⟨key hxA hyA hxB hyB, key hxB hyB hxA hyA⟩

/-- **The ranking of menus** (Strzalecki, p. 43): under Acyclicity `ρ(x, A) ≥ ρ(x, B)` iff
`ρ(y, A) ≥ ρ(y, B)`, for `x, y ∈ A ∩ B`; the menus need not be nested. -/
theorem claim_3_8_menu_ranking {ρ : SCF X} (h : Acyclicity ρ) {A B : Finset X} {x y : X}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    ρ.P B x ≤ ρ.P A x ↔ ρ.P B y ≤ ρ.P A y := by
  have key : ∀ {x y : X}, x ∈ A → y ∈ A → x ∈ B → y ∈ B →
      ρ.P B x ≤ ρ.P A x → ρ.P B y ≤ ρ.P A y := by
    intro x y hxA hyA hxB hyB hle
    by_contra hn
    have h1 := h 1 ![y, x] ![B, A] 1 (Equiv.swap 0 1) (fun k => by
      fin_cases k
      · exact ⟨hyB, hyA⟩
      · exact ⟨hxA, hxB⟩) (not_le.1 hn) (fun k h0 h1 => by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1)
    exact absurd h1 (not_lt.2 hle)
  exact ⟨key hxA hyA hxB hyB, key hyA hxA hyB hxB⟩

/-- **Example 2.5 violates Acyclicity** (Strzalecki, p. 43): the decoy reverses the ranking of two
alternatives. -/
theorem claim_3_8_example_2_5 : ¬ Acyclicity decoyChoice := fun h => by
  have h1 : decoyChoice.P {0, 1} 1 = 5 / 10 := example_2_5_instance.1
  have h2 : decoyChoice.P {0, 1, 2} 1 = 6 / 10 := example_2_5_instance.2.1
  have h3 := decoyChoice.pair_add (show (0 : Fin 3) ≠ 1 by decide)
  have h4 := decoyChoice.sum_eq_one {0, 1, 2} ⟨0, by decide⟩
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h4
  have h5 := decoyChoice.nonneg {0, 1, 2} 2
  have h6 := (claim_3_8_no_reversal h (A := {0, 1}) (B := {0, 1, 2}) (x := 0) (y := 1) (by decide)
    (by decide) (by decide) (by decide)).1 (by linarith)
  linarith

/-! ### The additive representation -/

/-- `ρ` has an **additive representation** (Strzalecki, p. 42): the relation `(x, A) ≽* (y, B)` iff
`ρ(x, A) ≥ ρ(y, B)` is represented by `v(x) + l(A)`. -/
def HasAdditiveRep (ρ : SCF X) : Prop := ∃ (v : X → ℝ) (l : Finset X → ℝ),
  ∀ (A B : Finset X) (x y : X), x ∈ A → y ∈ B →
    (ρ.P B y ≤ ρ.P A x ↔ v y + l B ≤ v x + l A)

/-- An additive representation gives Acyclicity, for every set `X`. -/
theorem HasAdditiveRep.acyclicity {ρ : SCF X} (h : HasAdditiveRep ρ) : Acyclicity ρ := by
  obtain ⟨v, l, h⟩ := h
  intro n x A f g hm h0 hk
  by_contra hn
  have h1 : ∀ k, v (x (f k)) + l (A (g k)) ≤ v (x k) + l (A k) := fun k => by
    refine (h _ _ _ _ (hm k).1 (hm k).2).1 ?_
    by_cases hk0 : k = 0
    · rw [hk0]; exact h0.le
    by_cases hkn : k = Fin.last n
    · rw [hkn]; exact not_lt.1 hn
    exact hk k hk0 hkn
  refine no_cycle_of_weights h1 0 (not_le.1 fun hle => ?_)
  exact absurd ((h _ _ _ _ (hm 0).2 (hm 0).1).2 hle) (not_le.2 h0)

/-- Two finite sequences in which every element occurs equally often differ by a permutation. -/
theorem exists_perm_of_count {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α)
    (h : ∀ a, (Finset.univ.filter fun k => y k = a).card =
      (Finset.univ.filter fun k => x k = a).card) : ∃ f : Equiv.Perm (Fin n), ∀ k, x (f k) = y k :=
  ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, h a]),
    fun k => Equiv.ofFiberEquiv_map _ k⟩

/-- **Additive representations of relations without cycles.** `X` is finite; the relations are
considered on pairs `(x, A)` with `x ∈ A` and `A ∈ 𝒜`. -/
theorem exists_additive_of_noCycle [Finite X] {𝒜 : Set (Finset X)}
    {ge gt : X × Finset X → X × Finset X → Prop} (hsub : ∀ a b, gt a b → ge a b)
    (h : NoCycle 𝒜 ge gt) : ∃ (v : X → ℝ) (l : Finset X → ℝ),
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ B,
        (ge (x, A) (y, B) → v y + l B ≤ v x + l A) ∧
          (gt (x, A) (y, B) → v y + l B < v x + l A) := by
  classical
  have := Fintype.ofFinite X
  let I := {i : (X × Finset X) × (X × Finset X) // (i.1.2 ∈ 𝒜 ∧ i.1.1 ∈ i.1.2) ∧
    (i.2.2 ∈ 𝒜 ∧ i.2.1 ∈ i.2.2) ∧ ge i.1 i.2}
  let M : I → X ⊕ Finset X → ℚ := fun i => Sum.elim
    (fun z => (if i.1.1.1 = z then 1 else 0) - if i.1.2.1 = z then 1 else 0)
    fun C => (if i.1.1.2 = C then 1 else 0) - if i.1.2.2 = C then 1 else 0
  have hdot : ∀ (i : I) (θ : X ⊕ Finset X → ℝ), (fun k => (M i k : ℝ)) ⬝ᵥ θ =
      (θ (.inl i.1.1.1) + θ (.inr i.1.1.2)) - (θ (.inl i.1.2.1) + θ (.inr i.1.2.2)) := by
    intro i θ
    have hc : ∀ (p : Prop) [Decidable p],
        ((if p then 1 else 0 : ℚ) : ℝ) = if p then 1 else 0 := by
      intro p _
      split_ifs <;> simp
    simp only [dotProduct, Fintype.sum_sum_type, M, Sum.elim_inl, Sum.elim_inr, Rat.cast_sub,
      hc, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have key := (CE.Foundations.integer_marked ℝ M fun i => gt i.1.1 i.1.2).2 ?_
  · obtain ⟨θ, h1, h2⟩ := key
    refine ⟨fun x => θ (.inl x), fun A => θ (.inr A), fun A hA B hB x hx y hy => ⟨fun hg => ?_,
      fun hg => ?_⟩⟩
    · let i : I := ⟨((x, A), (y, B)), ⟨hA, hx⟩, ⟨hB, hy⟩, hg⟩
      by_cases hs : gt (x, A) (y, B)
      · have h3 := h2 i hs
        rw [hdot] at h3
        exact (sub_pos.1 h3).le
      · have h3 := h1 i hs
        rw [hdot] at h3
        exact sub_nonneg.1 h3
    · let i : I := ⟨((x, A), (y, B)), ⟨hA, hx⟩, ⟨hB, hy⟩, hsub _ _ hg⟩
      have h3 := h2 i hg
      rw [hdot] at h3
      exact sub_pos.1 h3
  · rintro ⟨z, h0, i₀, hs, hz⟩
    let J := Σ i : I, Fin (z i)
    let j₀ : J := ⟨i₀, ⟨0, hz⟩⟩
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card J = n + 1 :=
      ⟨Fintype.card J - 1, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨j₀⟩)).symm⟩
    let e₀ : Fin (n + 1) ≃ J := (Fintype.equivFinOfCardEq hn).symm
    let e : Fin (n + 1) ≃ J := (Equiv.swap 0 (e₀.symm j₀)).trans e₀
    have he : e 0 = j₀ := by simp [e]
    have hcount : ∀ {α : Type u} [DecidableEq α] (F G : I → α) (a : α),
        ∑ i, (z i : ℚ) * ((if F i = a then 1 else 0) - if G i = a then 1 else 0) = 0 →
        (Finset.univ.filter fun k : Fin (n + 1) => G (e k).1 = a).card =
          (Finset.univ.filter fun k : Fin (n + 1) => F (e k).1 = a).card := by
      intro α _ F G a hs
      have h1 : ∀ F : I → α, ((Finset.univ.filter fun k : Fin (n + 1) => F (e k).1 = a).card : ℚ) =
          ∑ i, (z i : ℚ) * if F i = a then 1 else 0 := by
        intro F
        rw [Finset.card_filter]
        push_cast
        rw [Equiv.sum_comp e fun j : J => if F j.1 = a then (1 : ℚ) else 0, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ∑ _y : Fin (z i), (if F i = a then (1 : ℚ) else 0) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib] at hs
      rw [← h1, ← h1] at hs
      exact_mod_cast (sub_eq_zero.1 hs).symm
    obtain ⟨f, hf⟩ := exists_perm_of_count (fun k => (e k).1.1.1.1) (fun k => (e k).1.1.2.1)
      fun a => hcount (fun i => i.1.1.1) (fun i => i.1.2.1) a (h0 (.inl a))
    obtain ⟨g, hg⟩ := exists_perm_of_count (fun k => (e k).1.1.1.2) (fun k => (e k).1.1.2.2)
      fun C => hcount (fun i => i.1.1.2) (fun i => i.1.2.2) C (h0 (.inr C))
    refine h n (fun k => (e k).1.1.1.1) (fun k => (e k).1.1.1.2) f g (fun k => (e k).1.2.1.1)
      (fun k => ⟨(e k).1.2.1.2, ?_⟩) (fun k => ?_) ?_
    · rw [hf, hg]
      exact (e k).1.2.2.1.2
    · rw [hf, hg]
      exact (e k).1.2.2.2
    · rw [hf, hg, he]
      exact hs

/-- **Acyclicity is an additive representation** (Strzalecki, pp. 42-43): for a finite set `X`, `ρ`
satisfies Axiom 3.38 iff the relation `≽*` has an additive representation. -/
theorem claim_3_8_additive_iff [Finite X] (ρ : SCF X) : Acyclicity ρ ↔ HasAdditiveRep ρ := by
  refine ⟨fun h => ?_, HasAdditiveRep.acyclicity⟩
  obtain ⟨v, l, h1⟩ := exists_additive_of_noCycle (fun _ _ h => le_of_lt h)
    ((acyclicity_iff_univ ρ).1 h).noCycle
  refine ⟨v, l, fun A B x y hx hy => ⟨(h1 A trivial B trivial x hx y hy).1, fun hle => ?_⟩⟩
  by_contra hn
  exact absurd ((h1 B trivial A trivial y hy x hx).2 (not_le.1 hn)) (not_lt.2 hle)

end Strzalecki.PerturbedUtility
