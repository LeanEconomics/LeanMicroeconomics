/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.PublicGoodBalance

/-!
# Problems on dominant strategy auctions and public goods

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.6 (p. 94), Problems (a),
(c) and (d). Problem (b) is in `PublicGoodMechanisms`; Problem (e) is about trade.

* `problem_4_a`: a canonical auction in which buyer 1 wins with probability one iff his bid is more
  than twice the bid of buyer 2, and its payment rule.
* `problem_4_c`: every canonical mechanism has the threshold form of Proposition 4.5, but not
  conversely, even if individual rationality and utility zero of the lowest types are added.
  `problem_4_c_fixedShares`: the mechanisms of Proposition 4.8, to which p. 90 refers as Proposition
  4.5, are canonical in three degenerate cases only.
* `problem_4_d`: for every number `N ≥ 2` of agents a canonical mechanism whose payments always
  cover the cost, with a strict surplus at some type vectors, in which every agent is pivotal.
-/

namespace Borgers.DominantExamples

open Borgers.BayesianExamples (DirectMechanism PublicMechanism)

/-! ### Problem (a) -/

/-- The scores `ψ_1(x) = x + k` and `ψ_2(x) = 2 x + k`. -/
def doubleScore (k : ℝ) : Fin 2 → ℝ → ℝ := ![fun x => x + k, fun x => 2 * x + k]

theorem doubleScore_isScore (lo hi : Fin 2 → ℝ) (k : ℝ) : IsScore lo hi (doubleScore k) := by
  constructor
  · intro i x _ y _ hxy
    fin_cases i
    · change x + k < y + k; linarith
    · change 2 * x + k < 2 * y + k; linarith
  · intro i
    fin_cases i
    · exact (continuous_id.add continuous_const).continuousOn
    · exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn

/-- **Problem 4 (a)** (Börgers, p. 94). Yes: take `ψ_1(x) = x + k` and `ψ_2(x) = 2 x + k`, where `k`
is so large that both are nonnegative (`k = 0` if the types are nonnegative). Buyer 1 wins with
probability one iff his type is greater than twice the type of buyer 2. If buyer 1 wins he pays
`2 θ_2`, or his lowest type if this is greater; if buyer 2 wins he pays `θ_1 / 2`, or his lowest
type if this is greater. The good is always sold, and in a tie each buyer wins with probability
`1/2`. -/
theorem problem_4_a {lo hi : Fin 2 → ℝ} {k : ℝ} (h0 : 0 ≤ lo 0 + k) (h1 : 0 ≤ 2 * lo 1 + k)
    {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ) :
    IsScore lo hi (doubleScore k) ∧
      ((canonicalAuction lo hi (doubleScore k)).q θ 0 = 1 ↔ 2 * θ 1 < θ 0) ∧
      ((canonicalAuction lo hi (doubleScore k)).q θ 1 = 1 ↔ θ 0 < 2 * θ 1) ∧
      (θ 0 = 2 * θ 1 → ∀ i, (canonicalAuction lo hi (doubleScore k)).q θ i = 1 / 2) ∧
      (canonicalAuction lo hi (doubleScore k)).t θ 0 =
        (canonicalAuction lo hi (doubleScore k)).q θ 0 * max (lo 0) (2 * θ 1) ∧
      (canonicalAuction lo hi (doubleScore k)).t θ 1 =
        (canonicalAuction lo hi (doubleScore k)).q θ 1 * max (lo 1) (θ 0 / 2) := by
  have a0 := (hθ 0).1
  have a1 := (hθ 1).1
  have s0 : scoreToBeat (doubleScore k) θ 0 = 2 * θ 1 + k := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨by linarith, fun j hj => ?_⟩) ?_
    · rw [Fin.eq_one_of_ne_zero j hj]; exact le_rfl
    · exact (scoreToBeat_le_iff.1 (le_refl (scoreToBeat (doubleScore k) θ 0))).2 1 one_ne_zero
  have s1 : scoreToBeat (doubleScore k) θ 1 = θ 0 + k := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨by linarith, fun j hj => ?_⟩) ?_
    · have : j = 0 := by omega
      rw [this]; exact le_rfl
    · exact (scoreToBeat_le_iff.1 (le_refl (scoreToBeat (doubleScore k) θ 1))).2 0 zero_ne_one
  have e0 : doubleScore k 0 (θ 0) = θ 0 + k := rfl
  have e1 : doubleScore k 1 (θ 1) = 2 * θ 1 + k := rfl
  have p0 := canonicalAuction_pos_iff (lo := lo) (hi := hi) (ψ := doubleScore k) (θ := θ) (i := 0)
  have p1 := canonicalAuction_pos_iff (lo := lo) (hi := hi) (ψ := doubleScore k) (θ := θ) (i := 1)
  rw [s0, e0] at p0
  rw [s1, e1] at p1
  have hsum : (canonicalAuction lo hi (doubleScore k)).q θ 0 +
      (canonicalAuction lo hi (doubleScore k)).q θ 1 ≤ 1 := by
    have := (BayesianExamples.winProb_mem_saleAlloc 0 fun j => doubleScore k j (θ j)).2
    rwa [Fin.sum_univ_two] at this
  refine ⟨doubleScore_isScore lo hi k, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    fun h => ?_, ?_, ?_⟩
  · by_contra hc
    have := p1.2 (by linarith)
    linarith
  · exact canonicalAuction_eq_one (by rw [s0, e0]; linarith)
  · by_contra hc
    have := p0.2 (by linarith)
    linarith
  · exact canonicalAuction_eq_one (by rw [s1, e1]; linarith)
  · have hc : (Finset.univ.filter fun j : Fin 2 => doubleScore k j (θ j) = θ 0 + k).card = 2 := by
      rw [Finset.filter_true_of_mem fun j _ => ?_]
      · simp
      · fin_cases j
        · rfl
        · change 2 * θ 1 + k = _; rw [h]
    have h2 : ∀ i, doubleScore k i (θ i) = θ 0 + k := fun i => by
      fin_cases i
      · rfl
      · change 2 * θ 1 + k = _; rw [h]
    intro i
    rw [(definition_4_3_alloc lo hi (doubleScore k) θ i).1
      ⟨by rw [h2]; linarith, fun j _ => by rw [h2, h2]⟩, h2 i, hc]
    norm_num
  · rw [canonicalAuction_t]
    by_cases h : 2 * θ 1 + k ≤ θ 0 + k
    · congr 1
      refine IsLeast.csInf_eq ⟨⟨⟨le_max_left _ _, max_le (a0.trans (hθ 0).2) ?_⟩, ?_⟩,
        fun x hx => max_le hx.1.1 ?_⟩
      · linarith [(hθ 0).2]
      · rw [s0]; change _ ≤ _ + k; linarith [le_max_right (lo 0) (2 * θ 1)]
      · have h2 : scoreToBeat (doubleScore k) θ 0 ≤ x + k := hx.2
        rw [s0] at h2; linarith
    · rw [canonicalAuction_eq_zero (by rw [s0, e0]; linarith), zero_mul, zero_mul]
  · rw [canonicalAuction_t]
    by_cases h : θ 0 + k ≤ 2 * θ 1 + k
    · congr 1
      refine IsLeast.csInf_eq ⟨⟨⟨le_max_left _ _, max_le (a1.trans (hθ 1).2) ?_⟩, ?_⟩,
        fun x hx => max_le hx.1.1 ?_⟩
      · linarith [(hθ 1).2]
      · rw [s1]; change _ ≤ 2 * _ + k; linarith [le_max_right (lo 1) (θ 0 / 2)]
      · have h2 : scoreToBeat (doubleScore k) θ 1 ≤ 2 * x + k := hx.2
        rw [s1] at h2; linarith
    · rw [canonicalAuction_eq_zero (by rw [s1, e1]; linarith), zero_mul, zero_mul]

/-! ### Problem (c) -/

/-- In a canonical mechanism a mechanism with fixed cost shares can only be hidden in degenerate
cases: if the share of agent `1` is above his lowest type and not above his highest type, the share
of agent `2` is not below his highest type. -/
theorem fixedShares_not_canonical {ι : Type*} [Fintype ι] [DecidableEq ι] {lo hi τ : ι → ℝ} {c : ℝ}
    (hle : ∀ i, lo i ≤ hi i) (hτ : ∀ i, τ i ≤ hi i) {i j : ι} (hij : i ≠ j) (hi1 : lo i < τ i)
    (hj : max (lo j) (τ j) < hi j) : ¬IsCanonicalPublic lo hi c (fixedShares τ) := by
  rintro ⟨ψ, hψ, h⟩
  set m : ι → ℝ := fun k => max (lo k) (τ k) with hmdef
  have hm : ∀ k, m k ∈ Set.Icc (lo k) (hi k) := fun k => ⟨le_max_left _ _, max_le (hle k) (hτ k)⟩
  have hmi : m i = τ i := max_eq_right hi1.le
  have hh : hi j ∈ Set.Icc (lo j) (hi j) := ⟨hle j, le_rfl⟩
  have h1 : c ≤ ∑ k, ψ k (m k) := by
    refine (canonicalPublic_q_iff (lo := lo) (hi := hi)).1.1 ?_
    rw [← (h m hm).1, (fixedShares_of_le fun k => le_max_right _ _).1]
  set m' : ι → ℝ := Function.update m j (hi j)
  have hm' : IsTypeProfile lo hi m' := isTypeProfile_update hm hh
  have h2 : ∑ k, ψ k (m k) < ∑ k, ψ k (m' k) := by
    rw [sum_score_update, ← othersScore_add ψ m j]
    exact add_lt_add_left (hψ.strictMono j (hm j) hh hj) _
  have h3 : ∀ x ∈ Set.Ico (lo i) (τ i), ψ i x + othersScore ψ m' i ≤ c := by
    intro x hx
    have hx' : x ∈ Set.Icc (lo i) (hi i) := ⟨hx.1, hx.2.le.trans (hτ i)⟩
    rw [← sum_score_update]
    refine ((canonicalPublic_q_iff (lo := lo) (hi := hi)).2.1 ?_).le
    rw [← (h _ (isTypeProfile_update hm' hx')).1, (fixedShares_of_not fun h' => ?_).1]
    have := h' i
    rw [Function.update_self] at this
    exact absurd this hx.2.not_ge
  have h4 : ψ i (τ i) + othersScore ψ m' i ≤ c := by
    have h5 : ContinuousWithinAt (fun x => ψ i x + othersScore ψ m' i) (Set.Ico (lo i) (τ i))
        (τ i) := (((hψ.continuousOn i).add continuousOn_const) (τ i) ⟨hi1.le, hτ i⟩).mono
      fun x hx => ⟨hx.1, hx.2.le.trans (hτ i)⟩
    refine h5.closure_le (f := fun x => ψ i x + othersScore ψ m' i) (g := fun _ => c) ?_
      continuousWithinAt_const h3
    rw [closure_Ico hi1.ne]
    exact ⟨hi1.le, le_rfl⟩
  have h6 : ψ i (τ i) + othersScore ψ m' i = ∑ k, ψ k (m' k) := by
    have h7 : m' i = τ i := (Function.update_of_ne hij _ _).trans hmi
    rw [← othersScore_add ψ m' i, h7]
  linarith

/-- **Problem 4 (c)** (Börgers, p. 94). The canonical mechanisms are a proper subclass of the
mechanisms of Proposition 4.5. First part: every canonical mechanism is deterministic and dominant
strategy incentive-compatible, that is, of the threshold form. Second part: for two agents with
types in `[0, 1]` and the cost `1` there is a mechanism with this form that is not canonical, even
though it is ex post individually rational and exactly budget balanced and gives the lowest types
utility zero: equal fixed cost shares. -/
theorem problem_4_c :
    (∀ (lo hi : Fin 2 → ℝ) (c : ℝ) (M : PublicMechanism (Fin 2)), IsCanonicalPublic lo hi c M →
      IsZeroOne lo hi M ∧ IsDSIC lo hi M.toDirect) ∧
    ∃ M : PublicMechanism (Fin 2), IsZeroOne (fun _ => 0) (fun _ => 1) M ∧
      IsDSIC (fun _ => 0) (fun _ => 1) M.toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) M.toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) M.toDirect (fun θ => 1 * M.q θ) ∧
      (∀ i θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        expostUtility M.toDirect (Function.update θ i 0) i = 0) ∧
      ∀ c, ¬IsCanonicalPublic (fun _ => 0) (fun _ => 1) c M := by
  constructor
  · intro lo hi c M hM
    refine ⟨?_, (proposition_4_7 hM).1⟩
    obtain ⟨ψ, -, h⟩ := hM
    intro θ hθ
    rw [(h θ hθ).1]
    exact canonicalPublic_zeroOne lo hi ψ c θ hθ
  · obtain ⟨h1, h2, h3, -⟩ := fixedShares_facts (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1)
      (τ := fun _ => 1 / 2) (c := 1) (by simp)
    refine ⟨fixedShares fun _ => 1 / 2, fixedShares_zeroOne _ _ _, h1, h2, h3, fun i θ _ => ?_,
      fun c => fixedShares_not_canonical (i := 0) (j := 1) (fun _ => zero_le_one)
        (fun _ => by norm_num) zero_ne_one (by norm_num) (by norm_num)⟩
    have h : ¬∀ j, (1 / 2 : ℝ) ≤ Function.update θ i 0 j := fun h => by
      have := h i
      rw [Function.update_self] at this
      norm_num at this
    change _ * (fixedShares fun _ => 1 / 2).q _ - (fixedShares fun _ => 1 / 2).t _ i = 0
    rw [(fixedShares_of_not h).1, (fixedShares_of_not h).2]; simp

/-- The scores `x - a_i` for two agents. -/
def shiftScore (a : Fin 2 → ℝ) : Fin 2 → ℝ → ℝ := fun i x => x - a i

theorem shiftScore_isScore (lo hi a : Fin 2 → ℝ) : IsScore lo hi (shiftScore a) :=
  ⟨fun i _ _ _ _ h => sub_lt_sub_right h (a i), fun _ =>
    (continuous_id.sub continuous_const).continuousOn⟩

theorem shiftScore_sum (a θ : Fin 2 → ℝ) :
    ∑ i, shiftScore a i (θ i) = θ 0 - a 0 + (θ 1 - a 1) := Fin.sum_univ_two _

/-- **Problem 4 (c)** for the mechanisms of Proposition 4.8 (which p. 90 calls Proposition 4.5).
With two agents and nondegenerate type intervals a mechanism with fixed cost shares `τ` is canonical
iff the good is never produced, or it is produced only if both agents have their highest types, or
it is always produced and the shares are the lowest types. -/
theorem problem_4_c_fixedShares {lo hi τ : Fin 2 → ℝ} (hlt : ∀ i, lo i < hi i) (c : ℝ) :
    IsCanonicalPublic lo hi c (fixedShares τ) ↔ (∃ i, hi i < τ i) ∨ τ = hi ∨ τ = lo := by
  have hle : ∀ i, lo i ≤ hi i := fun i => (hlt i).le
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hτ, h1, h2⟩ := hc
    have key : ∀ i j, i ≠ j → lo i < τ i → τ j = hi j := fun i j hij hi1 => by
      by_contra hne
      exact fixedShares_not_canonical hle hτ hij hi1
        (max_lt (hlt j) (lt_of_le_of_ne (hτ j) hne)) h
    by_cases h0 : lo 0 < τ 0
    · have e1 := key 0 1 zero_ne_one h0
      have e0 := key 1 0 one_ne_zero (e1 ▸ hlt 1)
      exact h1 (funext fun i => by fin_cases i <;> assumption)
    · have h0' : ¬lo 1 < τ 1 := fun h' => h0 (key 1 0 one_ne_zero h' ▸ hlt 0)
      push Not at h0 h0'
      have hall : ∀ θ, IsTypeProfile lo hi θ → ∀ i, τ i ≤ θ i := fun θ hθ i => by
        fin_cases i
        · exact h0.trans (hθ 0).1
        · exact h0'.trans (hθ 1).1
      have hp : IsTypeProfile lo hi lo := fun i => ⟨le_rfl, hle i⟩
      refine h2 (funext fun i => ?_)
      have h3 := (proposition_4_7 h).2.2 i lo hp
      rw [Function.update_eq_self] at h3
      change lo i * (fixedShares τ).q lo - (fixedShares τ).t lo i = 0 at h3
      rw [(fixedShares_of_le (hall lo hp)).1, (fixedShares_of_le (hall lo hp)).2] at h3
      linarith
  · rintro (⟨i, hi1⟩ | rfl | rfl)
    · refine ⟨shiftScore fun i => hi i - (c - 1) / 2, shiftScore_isScore _ _ _, fun θ hθ => ?_⟩
      have h1 : ¬∀ i, τ i ≤ θ i := fun h => absurd ((h i).trans (hθ i).2) hi1.not_ge
      have h2 : ∑ i, shiftScore (fun i => hi i - (c - 1) / 2) i (θ i) < c := by
        rw [shiftScore_sum]; linarith [(hθ 0).2, (hθ 1).2]
      exact ⟨(fixedShares_of_not h1).1.trans (canonicalPublic_q_iff.2.2 h2).symm, fun k =>
        ((fixedShares_of_not h1).2 k).trans (canonicalPublic_of_lt h2).2.symm⟩
    · refine ⟨shiftScore fun i => τ i - c / 2, shiftScore_isScore _ _ _, fun θ hθ => ?_⟩
      have h0 := (hθ 0).2
      have h0' := (hθ 1).2
      by_cases h1 : ∀ i, τ i ≤ θ i
      · obtain rfl : θ = τ := funext fun i => le_antisymm (hθ i).2 (h1 i)
        have h2 : c ≤ ∑ i, shiftScore (fun i => θ i - c / 2) i (θ i) := by
          rw [shiftScore_sum]; linarith
        refine ⟨(fixedShares_of_le h1).1.trans (canonicalPublic_q_iff.1.2 h2).symm, fun k =>
          ((fixedShares_of_le h1).2 k).trans (Eq.trans ?_ (canonicalPublic_of_le h2).2.symm)⟩
        refine (IsLeast.csInf_eq (s := producingTypes lo θ (shiftScore fun i => θ i - c / 2) c θ k)
          ⟨⟨⟨hle k, le_rfl⟩, ?_⟩, fun x hx => ?_⟩).symm
        · rw [othersScore_add]; exact h2
        · have h3 := hx.2
          have h4 := othersScore_add (shiftScore fun i => θ i - c / 2) θ k
          rw [shiftScore_sum] at h4
          have h5 : shiftScore (fun i => θ i - c / 2) k (θ k) = θ k - (θ k - c / 2) := rfl
          have h6 : shiftScore (fun i => θ i - c / 2) k x = x - (θ k - c / 2) := rfl
          rw [h6] at h3
          linarith
      · have h2 : ∑ i, shiftScore (fun i => τ i - c / 2) i (θ i) < c := by
          rw [shiftScore_sum]
          by_contra hc
          refine h1 fun i => ?_
          fin_cases i
          · change τ 0 ≤ θ 0; linarith
          · change τ 1 ≤ θ 1; linarith
        exact ⟨(fixedShares_of_not h1).1.trans (canonicalPublic_q_iff.2.2 h2).symm, fun k =>
          ((fixedShares_of_not h1).2 k).trans (canonicalPublic_of_lt h2).2.symm⟩
    · refine ⟨shiftScore fun i => τ i - c / 2, shiftScore_isScore _ _ _, fun θ hθ => ?_⟩
      have h1 : ∀ i, τ i ≤ θ i := fun i => (hθ i).1
      have h2 : c ≤ ∑ i, shiftScore (fun i => τ i - c / 2) i (θ i) := by
        rw [shiftScore_sum]; linarith [h1 0, h1 1]
      refine ⟨(fixedShares_of_le h1).1.trans (canonicalPublic_q_iff.1.2 h2).symm, fun k =>
        ((fixedShares_of_le h1).2 k).trans (Eq.trans ?_ (canonicalPublic_of_le h2).2.symm)⟩
      refine (IsLeast.csInf_eq (s := producingTypes τ hi (shiftScore fun i => τ i - c / 2) c θ k)
        ⟨⟨⟨le_rfl, hle k⟩, ?_⟩, fun x hx => hx.1.1⟩).symm
      rw [← sum_score_update, shiftScore_sum]
      have h3 : ∀ j, τ j ≤ Function.update θ k (τ k) j := fun j => by
        by_cases hj : j = k
        · subst hj; rw [Function.update_self]
        · rw [Function.update_of_ne hj]; exact h1 j
      linarith [h3 0, h3 1]

/-! ### Problem (d) -/

/-- The score `x - 1 + s + (1 - s) / N` for every agent, where `N` is the number of agents. -/
noncomputable def cautiousScore (ι : Type*) [Fintype ι] (s : ℝ) : ι → ℝ → ℝ :=
  fun _ x => x - 1 + s + (1 - s) / Fintype.card ι

/-- **Problem 4 (d)** (Börgers, p. 94). Let there be `N ≥ 2` agents with types in `[0, 1]`, let
`0 < s < 1`, and let the cost be `N s`. The canonical mechanism with the scores `cautiousScore`
produces the good iff `∑ (1 - θ_i) ≤ 1 - s`, and then agent `i` pays `s + ∑_{j ≠ i} (1 - θ_j)`. The
payments always cover the cost, with equality if the good is not produced or all types are `1`, and
with a strict surplus at some type vectors. If the types of the others are `1`, the own type of
agent `i` determines whether the good is produced. -/
theorem problem_4_d {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) {M : PublicMechanism ι} (hM : M = canonicalPublic (fun _ => 0) (fun _ => 1)
      (cautiousScore ι s) (Fintype.card ι * s)) :
    IsCanonicalPublic (fun _ => 0) (fun _ => 1) (Fintype.card ι * s) M ∧
      (∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        (∑ i, (1 - θ i) ≤ 1 - s →
          M.q θ = 1 ∧ ∀ i, M.t θ i = s + ∑ j ∈ Finset.univ.erase i, (1 - θ j)) ∧
        (1 - s < ∑ i, (1 - θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0)) ∧
      (∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        (Fintype.card ι * s) * M.q θ ≤ ∑ i, M.t θ i) ∧
      (∃ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ ∧
        (Fintype.card ι * s) * M.q θ < ∑ i, M.t θ i) ∧
      ∀ i, ∃ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ ∧
        M.q (Function.update θ i 0) = 0 ∧ M.q (Function.update θ i 1) = 1 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hN1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.2 Fintype.one_lt_card
  have hψ : IsScore (fun _ : ι => 0) (fun _ => 1) (cautiousScore ι s) :=
    ⟨fun i x _ y _ h => by simp only [cautiousScore]; linarith, fun i =>
      (((continuous_id.sub continuous_const).add continuous_const).add
        continuous_const).continuousOn⟩
  have hsum : ∀ θ : ι → ℝ, ∑ i, cautiousScore ι s i (θ i) =
      Fintype.card ι * s + ((1 - s) - ∑ i, (1 - θ i)) := fun θ => by
    simp only [cautiousScore, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hform : ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
      (∑ i, (1 - θ i) ≤ 1 - s →
        M.q θ = 1 ∧ ∀ i, M.t θ i = s + ∑ j ∈ Finset.univ.erase i, (1 - θ j)) ∧
      (1 - s < ∑ i, (1 - θ i) → M.q θ = 0 ∧ ∀ i, M.t θ i = 0) := by
    intro θ hθ
    subst hM
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : Fintype.card ι * s ≤ ∑ i, cautiousScore ι s i (θ i) := by rw [hsum]; linarith
      refine ⟨(canonicalPublic_q_iff (lo := fun _ => 0) (hi := fun _ => 1)).1.2 h2, fun i => ?_⟩
      rw [(canonicalPublic_of_le h2).2]
      have h3 : 1 - θ i + ∑ j ∈ Finset.univ.erase i, (1 - θ j) = ∑ j, (1 - θ j) :=
        Finset.add_sum_erase Finset.univ (fun j => 1 - θ j) (Finset.mem_univ i)
      have h4 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (1 - θ j) :=
        Finset.sum_nonneg fun j _ => sub_nonneg.2 (hθ j).2
      have h5 : ∀ x, Fintype.card ι * s ≤ cautiousScore ι s i x +
          othersScore (cautiousScore ι s) θ i ↔ s + ∑ j ∈ Finset.univ.erase i, (1 - θ j) ≤ x := by
        intro x
        have h6 := othersScore_add (cautiousScore ι s) θ i
        rw [hsum, ← h3] at h6
        have h7 : cautiousScore ι s i x = cautiousScore ι s i (θ i) + (x - θ i) := by
          simp only [cautiousScore]; ring
        rw [h7]
        constructor <;> intro h8 <;> linarith
      have h8 : θ i ≤ 1 := (hθ i).2
      exact IsLeast.csInf_eq ⟨⟨⟨by positivity, by linarith⟩, (h5 _).2 le_rfl⟩,
        fun x hx => (h5 x).1 hx.2⟩
    · have h2 : ∑ i, cautiousScore ι s i (θ i) < Fintype.card ι * s := by rw [hsum]; linarith
      exact ⟨(canonicalPublic_q_iff (lo := fun _ => 0) (hi := fun _ => 1)).2.2 h2, fun i =>
        (canonicalPublic_of_lt h2).2⟩
  have hpay : ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → ∑ i, (1 - θ i) ≤ 1 - s →
      ∑ i, M.t θ i = Fintype.card ι * s + (Fintype.card ι - 1) * ∑ i, (1 - θ i) := by
    intro θ hθ h
    have h3 : ∀ i, M.t θ i = s + (∑ j, (1 - θ j) - (1 - θ i)) := fun i => by
      rw [((hform θ hθ).1 h).2 i, ← Finset.add_sum_erase Finset.univ (fun j => 1 - θ j)
        (Finset.mem_univ i)]
      ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hupd : ∀ (i : ι) (x : ℝ), ∑ j, (1 - Function.update (fun _ : ι => (1 : ℝ)) i x j) =
      1 - x := fun i x => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj, sub_self])
      fun h => absurd (Finset.mem_univ i) h, Function.update_self]
  have hone : IsTypeProfile (fun _ : ι => (0 : ℝ)) (fun _ => 1) fun _ => 1 := fun _ =>
    ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨_, hψ, fun θ _ => by subst hM; exact ⟨rfl, fun _ => rfl⟩⟩, hform, fun θ hθ => ?_, ?_,
    fun i => ⟨fun _ => 1, hone, ?_, ?_⟩⟩
  · rcases le_or_gt (∑ i, (1 - θ i)) (1 - s) with h | h
    · rw [hpay θ hθ h, ((hform θ hθ).1 h).1, mul_one]
      have : 0 ≤ ∑ i, (1 - θ i) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hθ j).2
      exact le_add_of_nonneg_right (mul_nonneg (by linarith) this)
    · rw [((hform θ hθ).2 h).1]
      simp only [((hform θ hθ).2 h).2, Finset.sum_const_zero, mul_zero, le_refl]
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    have hp := isTypeProfile_update hone (i := i) (x := s) ⟨h0.le, h1.le⟩
    refine ⟨_, hp, ?_⟩
    rw [hpay _ hp (hupd i s).le, ((hform _ hp).1 (hupd i s).le).1, hupd, mul_one]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) (by linarith))
  · exact ((hform _ (isTypeProfile_update hone ⟨le_rfl, zero_le_one⟩)).2
      (by rw [hupd]; linarith)).1
  · exact ((hform _ (isTypeProfile_update hone ⟨zero_le_one, le_rfl⟩)).1
      (by rw [hupd]; linarith)).1

end Borgers.DominantExamples
