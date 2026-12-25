/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.SonnenscheinMantelDebreu
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Proposition 9.1: as many consumers as goods are needed

Chambers and Echenique, *Revealed Preference Theory*, pp. 130-131. For `p⁰ ∈ int S` let `Z(p)` be
the projection of `p - p⁰` on the subspace orthogonal to `p`, that is `Z(p) = (p · p⁰) p - p⁰`
(`projDiff`), and let `K` be the set of `p ∈ S` with all coordinates at least `ε`, where
`p⁰ᵢ > ε`. Then `Z` is continuous with Walras' law, and it is not on `K` a sum of fewer than `n`
functions with Walras' law and the weak axiom (`proposition_9_1_warp`); in particular it is not the
aggregate excess demand function of fewer than `n` consumers (`proposition_9_1`).

The number of goods must be at least two: for one good Walras' law gives `Z = 0`, which is the sum
over no consumers (`proposition_9_1_printed_false`). In the proof on p. 131 the reason for (9.1)
must read "`p - p⁰` can never be **parallel** to `p`" (`claim_9_1_not_parallel`), and `T(p)` is a
subspace of `ℝⁿ`, not of `ℝⁿ₊`.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice Filter Topology
open MWG.PositiveEquilibriumTheory (unit_dot_le)

variable {n : ℕ}

/-- The excess demand function of the proof of Proposition 9.1: the projection of `p - p⁰` on the
subspace orthogonal to `p`, when `‖p‖ = 1`. -/
def projDiff (p₀ p : Fin n → ℝ) : Fin n → ℝ := (p ⬝ᵥ p₀) • p - p₀

/-- The compact set of the proof of Proposition 9.1. -/
def coordAtLeast (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) := {p | (∀ l, ε ≤ p l) ∧ p ⬝ᵥ p = 1}

/-- **Footnote 1** (Chambers-Echenique, p. 131): `Z(p) = p - p⁰ - p pᵀ (p - p⁰) = p pᵀ p⁰ - p⁰` for
`‖p‖ = 1`; `Z` is continuous and satisfies Walras' law. -/
theorem claim_9_1_footnote (p₀ : Fin n → ℝ) :
    (∀ p : Fin n → ℝ, p ⬝ᵥ p = 1 →
      p - p₀ - (Matrix.vecMulVec p p).mulVec (p - p₀) = projDiff p₀ p ∧
        (Matrix.vecMulVec p p).mulVec p₀ - p₀ = projDiff p₀ p ∧ p ⬝ᵥ projDiff p₀ p = 0) ∧
      Continuous (projDiff p₀) := by
  refine ⟨fun p hp => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [(claim_9_1_1_projection hp _).2.1, dotProduct_sub, hp, projDiff]
    module
  · rw [(claim_9_1_1_projection hp _).2.1, projDiff]
  · rw [projDiff, dotProduct_sub, dotProduct_smul, hp, smul_eq_mul, mul_one, sub_self]
  · unfold projDiff dotProduct
    fun_prop

/-- **(9.1)** (Chambers-Echenique, p. 131): `(p - p⁰) · Z(p) > 0` for `p ≠ p⁰` in `S`. -/
theorem claim_9_1_positive {p₀ p : Fin n → ℝ} (hp₀ : p₀ ∈ priceSphere n) (hp : p ∈ priceSphere n)
    (hne : p ≠ p₀) : 0 < (p - p₀) ⬝ᵥ projDiff p₀ p := by
  obtain ⟨h1, h2⟩ := unit_dot_le hp.2 hp₀.2
  have h3 : p ⬝ᵥ p₀ < 1 := lt_of_le_of_ne h1 fun h => hne (h2 h)
  have h4 : 0 ≤ p ⬝ᵥ p₀ := dot_nonneg_of_nonneg hp.1 hp₀.1
  have h5 : (p - p₀) ⬝ᵥ projDiff p₀ p = 1 - (p ⬝ᵥ p₀) ^ 2 := by
    simp only [projDiff, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, hp.2, hp₀.2,
      dotProduct_comm p₀ p]
    ring
  rw [h5]
  nlinarith

/-- The reason for (9.1): for distinct `p`, `p⁰ ∈ S` the vector `p - p⁰` is never **parallel** to
`p`. The book has "orthogonal"; indeed `p · (p - p⁰) > 0` as well, but that does not give (9.1). -/
theorem claim_9_1_not_parallel {p₀ p : Fin n → ℝ} (hp₀ : p₀ ∈ priceSphere n)
    (hp : p ∈ priceSphere n) (hne : p ≠ p₀) :
    (¬ ∃ t : ℝ, p - p₀ = t • p) ∧ 0 < p ⬝ᵥ (p - p₀) := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 := claim_9_1_positive hp₀ hp hne
    have h2 := ((claim_9_1_footnote p₀).1 p hp.2).2.2
    rw [ht, smul_dotProduct, h2, smul_zero] at h1
    exact lt_irrefl _ h1
  · obtain ⟨h1, h2⟩ := unit_dot_le hp.2 hp₀.2
    have h3 : p ⬝ᵥ p₀ < 1 := lt_of_le_of_ne h1 fun h => hne (h2 h)
    rw [dotProduct_sub, hp.2]
    linarith

theorem coordAtLeast_isCompact (n : ℕ) (ε : ℝ) (hε : 0 < ε) : IsCompact (coordAtLeast n ε) := by
  have h2 : IsClosed {p : Fin n → ℝ | p ⬝ᵥ p = 1} :=
    isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  have e : coordAtLeast n ε =
      Set.Icc (fun _ => ε) (fun _ => 1) ∩ {p : Fin n → ℝ | p ⬝ᵥ p = 1} := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1, priceSphere_le_one ⟨fun l => hε.le.trans (hp.1 l), hp.2⟩⟩, hp.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨h.1, h'⟩
  rw [e]
  exact isCompact_Icc.inter_right h2

theorem coordAtLeast_subset {ε : ℝ} (hε : 0 < ε) : coordAtLeast n ε ⊆ priceSphereInt n :=
  fun _ hp => ⟨fun l => hε.trans_le (hp.1 l), hp.2⟩

/-- The dimension count in the proof of Proposition 9.1: fewer than `n` vectors `ζᵢ` adding up to
zero, together with `p⁰`, leave a nonzero `η` orthogonal to all of them, for `n ≥ 2`. -/
theorem exists_orthogonal {I : Type*} [Fintype I] (hn : 2 ≤ n) (hI : Fintype.card I < n)
    (p₀ : Fin n → ℝ) (ζ : I → Fin n → ℝ) (h0 : ∑ i, ζ i = 0) :
    ∃ η : Fin n → ℝ, η ≠ 0 ∧ p₀ ⬝ᵥ η = 0 ∧ ∀ i, ζ i ⬝ᵥ η = 0 := by
  classical
  have key : ∀ {J : Type _} [Fintype J] (M : Matrix J (Fin n) ℝ), Fintype.card J < n →
      ∃ η : Fin n → ℝ, η ≠ 0 ∧ M.mulVec η = 0 := by
    intro J _ M hJ
    have h1 : LinearMap.ker M.mulVecLin ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hJ)
    obtain ⟨η, hη, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    exact ⟨η, hne, by simpa using hη⟩
  rcases isEmpty_or_nonempty I with hemp | ⟨⟨i₀⟩⟩
  · obtain ⟨η, hne, hη⟩ := key (Matrix.of fun (_ : ULift (Fin 1)) => p₀) (by simp; omega)
    exact ⟨η, hne, congrFun hη ⟨0⟩, fun i => hemp.elim i⟩
  · obtain ⟨η, hne, hη⟩ := key (Matrix.of fun i => if i = i₀ then p₀ else ζ i) hI
    have h1 : p₀ ⬝ᵥ η = 0 := by
      have := congrFun hη i₀
      simpa [Matrix.mulVec] using this
    have h2 : ∀ i, i ≠ i₀ → ζ i ⬝ᵥ η = 0 := fun i hi => by
      have := congrFun hη i
      simpa [Matrix.mulVec, hi] using this
    refine ⟨η, hne, h1, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      have h3 : ∑ j, ζ j ⬝ᵥ η = 0 := by rw [← sum_dotProduct, h0, zero_dotProduct]
      rwa [Finset.sum_eq_single i (fun j _ hj => h2 j hj)
        (fun h => absurd (Finset.mem_univ i) h)] at h3
    · exact h2 i hi

/-- **Proposition 9.1**, for functions with the weak axiom (Chambers-Echenique, pp. 130-131). For
`n ≥ 2`, `p⁰ ∈ int S` and `0 < ε < p⁰ᵢ`, the projection `Z` of `p - p⁰` is not, on
`K = {p ∈ S : pᵢ ≥ ε}`, the sum of fewer than `n` functions satisfying Walras' law and the weak
axiom. -/
theorem proposition_9_1_warp (hn : 2 ≤ n) {p₀ : Fin n → ℝ} (hp₀ : p₀ ∈ priceSphereInt n) {ε : ℝ}
    (hε : 0 < ε) (hεp : ∀ l, ε < p₀ l) {I : Type*} [Fintype I]
    (hI : Fintype.card I < n) (ζ : I → (Fin n → ℝ) → Fin n → ℝ)
    (hW : ∀ i, ∀ p ∈ coordAtLeast n ε, p ⬝ᵥ ζ i p = 0)
    (hA : ∀ i, WARPOn (coordAtLeast n ε) (ζ i)) :
    ¬ ∀ p ∈ coordAtLeast n ε, projDiff p₀ p = ∑ i, ζ i p := by
  intro hsum
  have h0K : p₀ ∈ coordAtLeast n ε := ⟨fun l => (hεp l).le, hp₀.2⟩
  have h0 : ∑ i, ζ i p₀ = 0 := by
    rw [← hsum p₀ h0K, projDiff, hp₀.2, one_smul, sub_self]
  obtain ⟨η, hη, hη0, hηi⟩ := exists_orthogonal hn hI p₀ (fun i => ζ i p₀) h0
  have hηη : 0 < η ⬝ᵥ η := sr_self_pos hη
  let c : ℝ → Fin n → ℝ := fun t => (√(1 + t ^ 2 * (η ⬝ᵥ η)))⁻¹ • (p₀ + t • η)
  have hs : ∀ t : ℝ, 0 < √(1 + t ^ 2 * (η ⬝ᵥ η)) := fun t => Real.sqrt_pos.2 (by positivity)
  have hc : Continuous c := by
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun t => (hs t).ne') ?_
    fun_prop
  have hc0 : c 0 = p₀ := by simp [c]
  have hct : ∀ t, c t ⬝ᵥ c t = 1 := by
    intro t
    have hsq : √(1 + t ^ 2 * (η ⬝ᵥ η)) * √(1 + t ^ 2 * (η ⬝ᵥ η)) = 1 + t ^ 2 * (η ⬝ᵥ η) :=
      Real.mul_self_sqrt (by positivity)
    have hne := (hs t).ne'
    have h1 : (p₀ + t • η) ⬝ᵥ (p₀ + t • η) = 1 + t ^ 2 * (η ⬝ᵥ η) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hp₀.2, hη0, dotProduct_comm η p₀]
      ring
    simp only [c, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul]
    set s := √(1 + t ^ 2 * (η ⬝ᵥ η))
    rw [← hsq]
    field_simp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l, ε < c t l := eventually_all.2 fun l =>
    continuousAt_const.eventually_lt ((continuous_apply l).comp hc).continuousAt
      (by simpa [hc0] using hεp l)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have ht0' : 0 < t := ht0
  have hcK : c t ∈ coordAtLeast n ε := ⟨fun l => (ht l).le, hct t⟩
  have hcne : c t ≠ p₀ := by
    intro h
    have h1 : c t ⬝ᵥ η = 0 := by rw [h, hη0]
    simp only [c, smul_dotProduct, add_dotProduct, hη0, zero_add, smul_eq_mul] at h1
    have := mul_pos (inv_pos.2 (hs t)) (mul_pos ht0' hηη)
    linarith
  -- every consumer satisfies `p⁰ · ζᵢ(p̄) ≥ 0`
  have hpos : ∀ i, 0 ≤ p₀ ⬝ᵥ ζ i (c t) := by
    intro i
    by_contra hlt
    push Not at hlt
    refine hA i _ hcK _ h0K ⟨hlt, le_of_eq ?_⟩
    simp only [c, smul_dotProduct, add_dotProduct]
    rw [hW i p₀ h0K, dotProduct_comm η (ζ i p₀), hηi i]
    simp
  have h1 : 0 ≤ p₀ ⬝ᵥ projDiff p₀ (c t) := by
    rw [hsum _ hcK, dotProduct_sum]
    exact Finset.sum_nonneg fun i _ => hpos i
  have h2 := claim_9_1_positive (priceSphereInt_subset hp₀)
    (priceSphereInt_subset (coordAtLeast_subset hε hcK)) hcne
  rw [sub_dotProduct, ((claim_9_1_footnote p₀).1 _ (hct t)).2.2] at h2
  linarith

/-- **Proposition 9.1** (Chambers-Echenique, p. 130), for `n ≥ 2` goods. There are a continuous `Z`
with Walras' law and a nonempty compact `K ⊆ int S` such that `Z` is not on `K` the aggregate
excess demand function of an economy with fewer than `n` consumers. The consumers only need
complete, transitive and locally nonsatiated preferences with single-valued demand on `K`. -/
theorem proposition_9_1 (hn : 2 ≤ n) : ∃ (Z : (Fin n → ℝ) → Fin n → ℝ) (K : Set (Fin n → ℝ)),
    ContinuousOn Z (priceSphere n) ∧ (∀ p ∈ priceSphere n, p ⬝ᵥ Z p = 0) ∧ K.Nonempty ∧
      IsCompact K ∧ K ⊆ priceSphereInt n ∧
      ∀ k < n, ¬ ∃ E : Economy (Fin k) n, (∀ i, IsPreference (E.pref i)) ∧
        (∀ i, LocallyNonsatiated (E.pref i)) ∧ (∀ p ∈ K, E.SingleValuedAt p) ∧
          Set.EqOn E.excess Z K := by
  have hp₀ := ones_mem_priceSphereInt (n := n) (by omega)
  set p₀ : Fin n → ℝ := fun _ => (√(n : ℝ))⁻¹
  have ha : 0 < (√(n : ℝ))⁻¹ := hp₀.1 ⟨0, by omega⟩
  have hε : 0 < (√(n : ℝ))⁻¹ / 2 := half_pos ha
  have hεp : ∀ l, (√(n : ℝ))⁻¹ / 2 < p₀ l := fun _ => half_lt_self ha
  refine ⟨projDiff p₀, coordAtLeast n ((√(n : ℝ))⁻¹ / 2),
    (claim_9_1_footnote p₀).2.continuousOn, fun p hp => ((claim_9_1_footnote p₀).1 p hp.2).2.2,
    ⟨p₀, fun l => (hεp l).le, hp₀.2⟩, coordAtLeast_isCompact n _ hε, coordAtLeast_subset hε, ?_⟩
  rintro k hk ⟨E, hR, hl, hsv, heq⟩
  refine proposition_9_1_warp hn hp₀ hε hεp (I := Fin k) (by simpa using hk)
    (fun i => indivExcess (E.pref i) (E.endow i)) (fun i p hp => ?_)
    (fun i => (indivExcess_sarpOn (hR i) (hl i) fun p hp => hsv p hp i).warpOn)
    fun p hp => (heq hp).symm
  have h : demandFn (E.pref i) p (p ⬝ᵥ E.endow i) ∈
      demandSet (E.pref i) p (p ⬝ᵥ E.endow i) := by
    rw [demandFn_mem (hsv p hp i)]
    exact Set.mem_singleton _
  rw [indivExcess, dotProduct_sub, demandSet_exhausts (hl i) h, sub_self]

/-- **Proposition 9.1 fails for one good** (p. 130): there Walras' law forces `Z = 0`, which is the
sum of the excess demand functions of no consumers at all. -/
theorem proposition_9_1_printed_false :
    ¬ ∃ (Z : (Fin 1 → ℝ) → Fin 1 → ℝ) (K : Set (Fin 1 → ℝ)),
      ContinuousOn Z (priceSphere 1) ∧ (∀ p ∈ priceSphere 1, p ⬝ᵥ Z p = 0) ∧ K.Nonempty ∧
        IsCompact K ∧ K ⊆ priceSphereInt 1 ∧
        ∀ k < 1, ¬ ∃ E : Economy (Fin k) 1, (∀ i, RegularPref (E.pref i)) ∧
          Set.EqOn E.excess Z K := by
  rintro ⟨Z, K, -, hW, -, -, hK, h⟩
  refine h 0 one_pos ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
    fun p hp => ?_⟩
  have h1 := hK hp
  have h2 := hW p (priceSphereInt_subset h1)
  simp only [dotProduct, Fin.sum_univ_one] at h2
  funext l
  fin_cases l
  simpa [Economy.excess] using ((mul_eq_zero.1 h2).resolve_left (h1.1 0).ne').symm

end CE.GeneralEquilibrium
