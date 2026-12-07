/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.GeneralEquilibrium.Basic

/-!
Attributed whole-file copy of Volume1/14_GeneralEquilibrium/GeneralEquilibrium/PriceProperties.lean
at repository commit `e95204fd561029e4aaabf3cdb3360ef1af226b77`.

# Equilibrium prices

Kreps I, Proposition 14.4(d–e) and Proposition 14.5, pp. 333–335.
The statements isolate the one-commodity conditions used in the printed proofs.
-/

namespace Kreps.TimeAndUncertainty.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Aggregate excess supply of a commodity. -/
noncomputable def excessSupply (E : Economy H F k) (x : H → Fin k → ℝ)
    (z : F → Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ h, E.endowment h i) + (∑ f, z f i) - ∑ h, x h i

/-- Market clearing means nonnegative aggregate excess supply. -/
theorem excessSupply_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (i : Fin k) : 0 ≤ excessSupply E x z i :=
  sub_nonneg.mpr (he.clearing i)

/-- The value of aggregate excess supply, expanding the finite sums. -/
theorem value_excessSupply (E : Economy H F k) (p : Fin k → ℝ)
    (x : H → Fin k → ℝ) (z : F → Fin k → ℝ) :
    p ⬝ᵥ excessSupply E x z =
      (∑ h, p ⬝ᵥ E.endowment h) + (∑ f, p ⬝ᵥ z f) - ∑ h, p ⬝ᵥ x h := by
  simp only [dotProduct, excessSupply, mul_sub, mul_add, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i f => p i * z f i),
    Finset.sum_comm (f := fun i h => p i * x h i)]

/-- Each component's price times excess supply is zero under aggregate Walras' law. -/
theorem equilibrium_complementarity {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (i : Fin k) :
    p i * excessSupply E x z i = 0 := by
  have hw : p ⬝ᵥ excessSupply E x z = 0 := by
    rw [value_excessSupply, proposition_14_4e_walras he hu, sub_self]
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * excessSupply E x z j :=
    fun j _ => mul_nonneg (hp j) (excessSupply_nonneg he j)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hw i (Finset.mem_univ i)

/-- Proposition 14.4(e): a good in strict excess supply has zero price. -/
theorem proposition_14_4e_free_good {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {i : Fin k}
    (hs : 0 < excessSupply E x z i) : p i = 0 :=
  (mul_eq_zero.mp (equilibrium_complementarity he hp hu i)).resolve_right hs.ne'

/-- Strictly positive prices imply exact clearing under local insatiability. -/
theorem positive_prices_exact_clearing {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 < p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (i : Fin k) :
    (∑ h, x h i) = (∑ h, E.endowment h i) + ∑ f, z f i := by
  have hcomp := equilibrium_complementarity he (fun j => (hp j).le) hu i
  have hz := (mul_eq_zero.mp hcomp).resolve_left (hp i).ne'
  exact (sub_eq_zero.mp hz).symm

/-- A firm can freely dispose of a particular commodity. -/
def FreeDisposalGood (Z : Set (Fin k → ℝ)) (i : Fin k) : Prop :=
  ∀ y ∈ Z, ∀ t : ℝ, 0 ≤ t → y - t • Pi.single i 1 ∈ Z

/-- Proposition 14.4(d), firm case: free disposal of a good excludes a negative price. -/
theorem proposition_14_4d_firm {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} {i : Fin k}
    (hfd : FreeDisposalGood (E.production f) i) : 0 ≤ p i := by
  have h := he.firm_optimal f (z f - Pi.single i 1)
    (by simpa using hfd (z f) (he.production_mem f) 1 zero_le_one)
  simp only [dotProduct_sub, dotProduct_single, mul_one] at h
  linarith

/-- Proposition 14.4(d), consumer case: nondecreasing globally insatiable utility on the
nonnegative orthant excludes negative prices. -/
theorem proposition_14_4d_consumer {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hX : E.consumption h = Set.Ici 0)
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h))
    (hmono : MonotoneOn (E.utility h) (E.consumption h)) (i : Fin k) : 0 ≤ p i := by
  classical
  by_contra hn
  have hpi : p i < 0 := lt_of_not_ge hn
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  let t : ℝ := (|p ⬝ᵥ y - wealth E p z h| + 1) / (-p i)
  have ht : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr hpi.le)
  have hnew : y + t • Pi.single i 1 ∈ E.consumption h := by
    rw [hX] at hy ⊢
    intro j
    change 0 ≤ y j + t * (Pi.single i (1 : ℝ) : Fin k → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht (by by_cases hji : j = i <;> simp [hji]))
  have hle : y ≤ y + t • Pi.single i 1 := by
    intro j
    change y j ≤ y j + t * (Pi.single i (1 : ℝ) : Fin k → ℝ) j
    exact le_add_of_nonneg_right (mul_nonneg ht (by by_cases hji : j = i <;> simp [hji]))
  have htp : t * p i = -(|p ⬝ᵥ y - wealth E p z h| + 1) := by
    dsimp [t]
    field_simp [hpi.ne]
  have hb : p ⬝ᵥ (y + t • Pi.single i 1) ≤ wealth E p z h := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_single]
    simp only [smul_eq_mul, mul_one, htp]
    linarith [le_abs_self (p ⬝ᵥ y - wealth E p z h)]
  have hopt := he.consumer_optimal h _ hnew hb
  exact not_lt_of_ge hopt (hbetter.trans_le (hmono hy hnew hle))

/-- Strict desirability of a good: increasing it alone strictly increases utility. -/
def StrictlyDesirableGood (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ)
    (i : Fin k) : Prop :=
  ∀ y ∈ X, ∀ t : ℝ, 0 < t → y + t • Pi.single i 1 ∈ X ∧ u y < u (y + t • Pi.single i 1)

/-- Proposition 14.5, part 1: a strictly desirable commodity has strictly positive price. -/
theorem proposition_14_5_part1 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H} {i : Fin k}
    (hi : StrictlyDesirableGood (E.consumption h) (E.utility h) i) : 0 < p i := by
  by_contra hn
  have hn' : p i ≤ 0 := le_of_not_gt hn
  obtain ⟨hy, hbetter⟩ := hi (x h) (he.consumption_mem h) 1 zero_lt_one
  have hb : p ⬝ᵥ (x h + (1 : ℝ) • Pi.single i 1) ≤ wealth E p z h := by
    simp only [one_smul, dotProduct_add, dotProduct_single, mul_one]
    linarith [he.budget h]
  exact (not_lt_of_ge (he.consumer_optimal h _ hy hb)) hbetter

/-- Proposition 14.5, part 2: an incremental input to a positively priced output also has
positive price. The hypothesis is required at every feasible production plan as in the book. -/
theorem proposition_14_5_part2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} {i j : Fin k} (hij : i ≠ j)
    (hi : 0 < p i)
    (htech : ∀ y ∈ E.production f, ∃ y' ∈ E.production f,
      0 < y' i - y i ∧ y' j - y j < 0 ∧ ∀ l, l ≠ i → l ≠ j → y' l = y l) :
    0 < p j := by
  classical
  by_contra hn
  have hj : p j ≤ 0 := le_of_not_gt hn
  obtain ⟨y, hy, hdi, hdj, hrest⟩ := htech (z f) (he.production_mem f)
  have hvec : y - z f = (y i - z f i) • Pi.single i 1 +
      (y j - z f j) • Pi.single j 1 := by
    ext l
    by_cases hli : l = i
    · subst l; simp [hij]
    by_cases hlj : l = j
    · subst l; simp [hij.symm]
    simp [hli, hlj, hrest l hli hlj]
  have hval : p ⬝ᵥ y - p ⬝ᵥ z f =
      (y i - z f i) * p i + (y j - z f j) * p j := by
    rw [← dotProduct_sub, hvec, dotProduct_add]
    simp only [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
  have hfirst : 0 < (y i - z f i) * p i := mul_pos hdi hi
  have hsecond : 0 ≤ (y j - z f j) * p j := mul_nonneg_of_nonpos_of_nonpos hdj.le hj
  linarith [he.firm_optimal f y hy]

end Kreps.TimeAndUncertainty.GeneralEquilibrium
