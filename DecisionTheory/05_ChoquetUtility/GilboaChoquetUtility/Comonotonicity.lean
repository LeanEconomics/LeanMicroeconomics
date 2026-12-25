/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.ChoquetFormulas
import Mathlib.Order.Monotone.Monovary

/-!
# Comonotonic functions

Gilboa, *Theory of Decision under Uncertainty*, Section 16.3 (pp. 212-214).

For a permutation `π` of the states, `greedy v π` is the probability vector `p_π` of p. 213. It
integrates every function that is non-increasing along `π`, so the Choquet integral is additive on
the cone of these functions. Two functions lie in a common cone if and only if they are
comonotonic. On all functions the integral is additive only if `v` is.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames

variable {S : Type*}

/-- `f` and `g` are **comonotonic** (Gilboa, p. 214): there are no states `s`, `t` with
`f s > f t` and `g s < g t`. -/
def Comonotonic (f g : S → ℝ) : Prop := ¬ ∃ s t, f t < f s ∧ g s < g t

theorem comonotonic_iff {f g : S → ℝ} : Comonotonic f g ↔ ∀ s t, f t < f s → g t ≤ g s := by
  unfold Comonotonic
  push Not
  rfl

/-- The definition of the book is Mathlib's `Monovary`. -/
theorem comonotonic_iff_monovary {f g : S → ℝ} : Comonotonic f g ↔ Monovary g f := by
  rw [comonotonic_iff]
  exact ⟨fun h s t hst => h t s hst, fun h s t hst => h hst⟩

theorem Comonotonic.symm {f g : S → ℝ} (h : Comonotonic f g) : Comonotonic g f :=
  fun ⟨s, t, h1, h2⟩ => h ⟨t, s, h2, h1⟩

/-- A constant function is comonotonic with every function. -/
theorem comonotonic_const (c : ℝ) (g : S → ℝ) : Comonotonic (fun _ => c) g :=
  fun ⟨_, _, h, _⟩ => lt_irrefl _ h

theorem Comonotonic.affine {f g : S → ℝ} (h : Comonotonic f g) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Comonotonic (fun s => a * f s + b) g := by
  rw [comonotonic_iff] at h ⊢
  intro s t hst
  exact h s t (lt_of_mul_lt_mul_left (lt_of_add_lt_add_right hst) ha)

variable [Fintype S]

/-- **The criterion for a common permutation** (Gilboa, p. 214): there is a permutation of the
states along which `f` and `g` are both non-increasing if and only if `f` and `g` are
comonotonic. -/
theorem claim_16_3_common_perm {f g : S → ℝ} :
    (∃ π, IsDecreasingPerm π f ∧ IsDecreasingPerm π g) ↔ Comonotonic f g := by
  constructor
  · rintro ⟨π, hf, hg⟩ ⟨s, t, h1, h2⟩
    rcases le_total (π.symm s) (π.symm t) with h | h
    · have := hg h
      simp only [Equiv.apply_symm_apply] at this
      exact not_lt.2 this h2
    · have := hf h
      simp only [Equiv.apply_symm_apply] at this
      exact not_lt.2 this h1
  · intro h
    obtain ⟨π, hπ⟩ := exists_decreasingPerm fun s => f s + g s
    refine ⟨π, fun i j hij => ?_, fun i j hij => ?_⟩
    · by_contra hlt
      have h1 := comonotonic_iff.1 h _ _ (not_le.1 hlt)
      have h2 := hπ hij
      simp only at h2
      linarith [not_le.1 hlt]
    · by_contra hlt
      have h1 := comonotonic_iff.1 h.symm _ _ (not_le.1 hlt)
      have h2 := hπ hij
      simp only at h2
      linarith [not_le.1 hlt]

/-! ### The probability vector of a permutation -/

/-- **The vector `p_π`** (Gilboa, p. 213): for a capacity `v` and a permutation `π`, `greedy v π`
is a probability vector whose value on the first `j` states is `v` of the first `j` states. -/
theorem claim_16_3_perm_prob {v : Finset S → ℝ} (h : IsCapacity v)
    (π : Fin (Fintype.card S) ≃ S) : IsProbVector (greedy v π) ∧
      ∀ j ≤ Fintype.card S, probSet (greedy v π) (ahead π j) = v (ahead π j) := by
  refine ⟨⟨fun s => sub_nonneg.2 (h.mono _ _ (ahead_mono π (Nat.le_succ _))), ?_⟩, fun j hj => ?_⟩
  · rw [greedy_sum_univ, h.empty, h.univ, sub_zero]
  · rw [probSet, greedy_sum_ahead v π hj, h.empty, sub_zero]

/-- The condition of p. 213 determines the vector `p_π`. -/
theorem claim_16_3_perm_prob_unique {v : Finset S → ℝ} (π : Fin (Fintype.card S) ≃ S) {p : S → ℝ}
    (hp : ∀ j ≤ Fintype.card S, probSet p (ahead π j) = v (ahead π j)) : p = greedy v π := by
  classical
  funext s
  have h1 := hp _ (π.symm s).2
  have h2 := hp _ (π.symm s).2.le
  have h3 := ahead_succ π (π.symm s)
  have h4 := notMem_ahead π (π.symm s)
  rw [Equiv.apply_symm_apply] at h3 h4
  rw [greedy, ← h2, ← Nat.succ_eq_add_one, ← h1, Nat.succ_eq_add_one, h3, probSet, probSet,
    Finset.sum_insert h4]
  ring

/-- **The Choquet integral as an expectation** (Gilboa, p. 213): if `f` is non-increasing along
`π`, then `∫ f dv = ∫ f dp_π`. -/
theorem claim_16_3_expectation {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {π : Fin (Fintype.card S) ≃ S} (hπ : IsDecreasingPerm π f) :
    choquet v f = choquet (probSet (greedy v π)) f := by
  rw [choquet_eq_greedy h0 hπ, choquet_probSet]

/-- The functions that are non-increasing along `π` form a convex cone that contains the constants
(Gilboa, p. 215). -/
theorem claim_16_4_cone (π : Fin (Fintype.card S) ≃ S) :
    (∀ c : ℝ, IsDecreasingPerm π fun _ => c) ∧
    (∀ f g, IsDecreasingPerm π f → IsDecreasingPerm π g →
      IsDecreasingPerm π fun s => f s + g s) ∧
    ∀ (c : ℝ) (f : S → ℝ), 0 ≤ c → IsDecreasingPerm π f → IsDecreasingPerm π fun s => c * f s :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ hf hg _ _ hij => add_le_add (hf hij) (hg hij),
    fun _ _ hc hf _ _ hij => mul_le_mul_of_nonneg_left (hf hij) hc⟩

/-- Any two functions of the cone of `π` are comonotonic (Gilboa, p. 215). -/
theorem claim_16_4_cone_comonotonic {π : Fin (Fintype.card S) ≃ S} {f g : S → ℝ}
    (hf : IsDecreasingPerm π f) (hg : IsDecreasingPerm π g) : Comonotonic f g :=
  claim_16_3_common_perm.1 ⟨π, hf, hg⟩

/-! ### Additivity -/

/-- **Comonotonic additivity** (Gilboa, p. 213): `∫ (f + g) dv = ∫ f dv + ∫ g dv` if `f` and `g`
are comonotonic. -/
theorem claim_16_3_comonotonic_additive {v : Finset S → ℝ} (h0 : v ∅ = 0) {f g : S → ℝ}
    (h : Comonotonic f g) : choquet v (fun s => f s + g s) = choquet v f + choquet v g := by
  obtain ⟨π, hf, hg⟩ := claim_16_3_common_perm.2 h
  rw [choquet_eq_greedy h0 hf, choquet_eq_greedy h0 hg,
    choquet_eq_greedy h0 ((claim_16_4_cone π).2.1 f g hf hg), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The Choquet integral is affine in mixtures of comonotonic functions. -/
theorem choquet_mix {v : Finset S → ℝ} (h0 : v ∅ = 0) {f g : S → ℝ} (h : Comonotonic f g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    choquet v (fun s => a * f s + b * g s) = a * choquet v f + b * choquet v g := by
  have h1 : Comonotonic (fun s => a * f s) fun s => b * g s := by
    have h2 := ((h.affine ha 0).symm.affine hb 0).symm
    simpa only [add_zero] using h2
  rw [claim_16_3_comonotonic_additive h0 h1, claim_16_3_homogeneous h0 f ha,
    claim_16_3_homogeneous h0 g hb]

/-- **Additivity for all functions** (Gilboa, pp. 212-213): the Choquet integral is additive for
all `f` and `g` if and only if `v` is additive. The indicator functions of disjoint events show
that the condition is necessary. -/
theorem claim_16_3_additive_iff [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) :
    (∀ f g : S → ℝ, choquet v (fun s => f s + g s) = choquet v f + choquet v g) ↔
      IsAdditiveSet v := by
  constructor
  · intro h A B hAB
    have h1 := h (fun s => if s ∈ A then 1 else 0) fun s => if s ∈ B then 1 else 0
    have h2 : (fun s => (if s ∈ A then (1 : ℝ) else 0) + if s ∈ B then 1 else 0) =
        fun s => if s ∈ A ∪ B then 1 else 0 := by
      funext s
      by_cases hA : s ∈ A
      · simp [hA, Finset.disjoint_left.1 hAB hA]
      · simp [hA]
    rwa [h2, choquet_indicator h0, choquet_indicator h0, choquet_indicator h0] at h1
  · intro h f g
    rw [h.eq_probSet, choquet_probSet, choquet_probSet, choquet_probSet,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- **The vector `p_π` depends on `f`** (Gilboa, p. 213): one vector `p` with
`∫ f dv = ∑ s, p s * f s` for every `f` exists if and only if `v` is additive. -/
theorem claim_16_3_perm_dependence [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) :
    (∃ p : S → ℝ, ∀ f : S → ℝ, choquet v f = ∑ s, p s * f s) ↔ IsAdditiveSet v := by
  constructor
  · rintro ⟨p, hp⟩
    refine (claim_16_3_additive_iff h0).1 fun f g => ?_
    rw [hp, hp, hp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  · intro h
    exact ⟨_, fun f => by rw [h.eq_probSet, choquet_probSet]⟩

/-- The capacity of the unknown coin has no such vector, and its integral is not additive. -/
theorem claim_16_3_not_additive_instance :
    ¬ ∀ f g : Fin 2 → ℝ, choquet coinCapacity (fun s => f s + g s) =
      choquet coinCapacity f + choquet coinCapacity g := fun h =>
  claim_16_1_unknown_coin.2.2.2.2
    ((claim_16_3_additive_iff claim_16_1_unknown_coin.1.empty).1 h)

end Gilboa.ChoquetUtility
