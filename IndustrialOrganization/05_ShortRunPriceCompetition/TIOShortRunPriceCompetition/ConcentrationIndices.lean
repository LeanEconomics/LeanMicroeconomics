/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.CournotOligopoly
import TIOShortRunPriceCompetition.BertrandParadox
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Concentration indices and industry profitability

Tirole, *The Theory of Industrial Organization*, §5.5, pp. 221-223, with Exercises 5.6-5.8 and
their answers (pp. 235-236); §5.6 (pp. 223-224) is verbal.

Shares `αᵢ = qᵢ/Q` (`marketShare`, `IsShares`); the `m`-firm concentration ratio `Rₘ`
(`concRatio`, the largest total share of at most `m` firms; `concRatio_antitone` identifies it
with Tirole's sum of the `m` largest shares), the Herfindahl index `R_H` (`herfindahl`), the
entropy index `R_e` (`entropyIndex`) and the Encaoua–Jacquemin family `Σ αᵢ h(αᵢ)` (`ejIndex`).

* The Encaoua–Jacquemin properties: (a) `EJSymmetric`, (b) the Lorenz condition in footnote 17's
  majorization form `EJLorenz` (with `Majorizes`: `Rₘ ≥ R̃ₘ` for all `m`) and the transfer principle
  `EJTransfer`, (c) `EJEntry`. `claim_5_5_a`: the family with `h` nondecreasing and `α h(α)`
  convex (`IsEJFamily`) is symmetric, satisfies the Lorenz condition (b) in majorization form
  (Hardy–Littlewood–Pólya–Karamata), the transfer principle and (c);
  `claim_5_5_a_extremes`: it is minimal at equal shares and maximal at monopoly. `claim_5_5_b`:
  Herfindahl and entropy belong to the family. `claim_5_5_c`: `Rₘ` satisfies (a), (b), the
  transfer principle and (c); `claim_5_5_d`: for `m ≥ 1`, `Rₘ` is not of the form
  `Σ αᵢ h(αᵢ)` for any `h`. `footnote_5_17_a`, `footnote_5_17_b`: the Lorenz criterion implies
  the transfer principle and gives the minimum at equal shares, the maximum at monopoly;
  `footnote_5_17_c`: conversely, a symmetric index with the transfer principle satisfies the
  Lorenz criterion (Muirhead's lemma, `ci_muirhead_sorted`), and symmetry is needed
  (`footnote_5_17_c_needs_symmetry`).
* Symmetric firms `claim_5_5_e`; Bertrand with `n ≥ 2` firms (`claim_5_5_f`, MWG's
  `exercise_12_C_1`); Cournot profitability falls with `n` (`claim_5_5_g`, from `claim_5_4_o`).
* Cowling–Waterson `eq_5_14` (with `eq_5_14_printed_false`), `eq_5_15` (with
  `eq_5_15_instance`), `exercise_5_6_i`, `exercise_5_6_ii`; Demsetz's Bertrand argument
  `claim_5_5_h` (from `exercise_5_1`); `exercise_5_7`, `exercise_5_7_spread`,
  `exercise_5_7_lorenz`; Cournot welfare rises with `n` (`claim_5_5_i`); `exercise_5_8_i`
  (`ciWelfare`, first-order change as a directional derivative), `exercise_5_8_ii`
  (Cauchy–Schwarz bound `(p√k/ε)√R_H`, attained).

Departures (see the corrections file): the elasticity in (5.14), Exercise 5.6 and Exercise 5.8 is
the true elasticity `ε = −P/(P'Q)` (as in `eq_5_6`); with the printed `ε ≡ −(P'/P)Q`, (5.14) is
false (`eq_5_14_printed_false`). Footnote 17's "transfer principle implies the Lorenz criterion"
holds for symmetric indices (property (a)) and fails without symmetry.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower MWG.NoncooperativeGames MWG.SimultaneousMoveGames

/-! ### Market shares and the three indices (pp. 221-222) -/

/-- Firm `i`'s market share `αᵢ = qᵢ/Q`, `Q = Σⱼ qⱼ` (Tirole, p. 221). -/
noncomputable def marketShare {ι : Type*} [Fintype ι] (q : ι → ℝ) (i : ι) : ℝ :=
  q i / ∑ j, q j

/-- A vector of market shares: nonnegative, summing to one. -/
def IsShares {ι : Type*} [Fintype ι] (α : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

/-- Market shares of nonnegative outputs with positive total output are shares. -/
theorem marketShare_isShares {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hQ : 0 < ∑ j, q j) : IsShares (marketShare q) := by
  refine ⟨fun i => div_nonneg (hq i) hQ.le, ?_⟩
  simp only [marketShare, ← Finset.sum_div]
  exact div_self hQ.ne'

/-- The **`m`-firm concentration ratio** `Rₘ` (Tirole, p. 221): the largest total share of at
most `m` firms. For shares ordered `α₁ ≥ ⋯ ≥ αₙ` this is `α₁ + ⋯ + αₘ` (`concRatio_antitone`);
this form needs no ordering and is invariant under relabelling. -/
noncomputable def concRatio {ι : Type*} [Fintype ι] (α : ι → ℝ) (m : ℕ) : ℝ :=
  (Finset.univ.filter (fun s : Finset ι => s.card ≤ m)).sup' ⟨∅, by simp⟩
    (fun s => ∑ i ∈ s, α i)

/-- The **Herfindahl index** `R_H = Σ αᵢ²` (Tirole, p. 221). -/
def herfindahl {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ := ∑ i, α i ^ 2

/-- The **entropy index** `R_e = Σ αᵢ ln αᵢ` (Tirole, p. 222). -/
noncomputable def entropyIndex {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  ∑ i, α i * Real.log (α i)

/-- The Encaoua–Jacquemin family `R(α) = Σ αᵢ h(αᵢ)` (Tirole, p. 222). -/
def ejIndex {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (α : ι → ℝ) : ℝ := ∑ i, α i * h (α i)

variable {ι : Type*} [Fintype ι]

theorem ci_sum_le_concRatio (α : ι → ℝ) {m : ℕ} {s : Finset ι} (hs : s.card ≤ m) :
    ∑ i ∈ s, α i ≤ concRatio α m :=
  Finset.le_sup' (fun s : Finset ι => ∑ i ∈ s, α i)
    (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)

theorem ci_concRatio_le (α : ι → ℝ) {m : ℕ} {b : ℝ}
    (h : ∀ s : Finset ι, s.card ≤ m → ∑ i ∈ s, α i ≤ b) : concRatio α m ≤ b :=
  Finset.sup'_le _ _ fun s hs => h s (Finset.mem_filter.1 hs).2

theorem ci_concRatio_nonneg (α : ι → ℝ) (m : ℕ) : 0 ≤ concRatio α m := by
  have := ci_sum_le_concRatio α (m := m) (s := ∅) (by simp)
  simpa using this

theorem ci_concRatio_le_one {α : ι → ℝ} (hα : IsShares α) (m : ℕ) : concRatio α m ≤ 1 :=
  ci_concRatio_le α fun s _ => hα.2 ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hα.1 i

/-- Relabelling the firms does not change `Rₘ`. -/
theorem ci_concRatio_comp (α : ι → ℝ) (σ : Equiv.Perm ι) (m : ℕ) :
    concRatio (α ∘ σ) m = concRatio α m := by
  have key : ∀ (β : ι → ℝ) (τ : Equiv.Perm ι), concRatio β m ≤ concRatio (β ∘ τ) m := by
    intro β τ
    refine ci_concRatio_le β fun s hs => ?_
    have e : ∑ i ∈ s.map τ.symm.toEmbedding, (β ∘ τ) i = ∑ i ∈ s, β i := by
      rw [Finset.sum_map]
      simp
    rw [← e]
    exact ci_sum_le_concRatio _ (by rwa [Finset.card_map])
  refine le_antisymm ?_ (key α σ)
  have := key (α ∘ σ) σ.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

/-- **Bridge** (Tirole, p. 221): for nonnegative shares ordered `α₀ ≥ α₁ ≥ ⋯`, `Rₘ` is the sum
of the first `m` shares, Tirole's `Σᵢ₌₁ᵐ αᵢ`. -/
theorem concRatio_antitone {n : ℕ} {α : Fin n → ℝ} (hα : Antitone α) (hnn : ∀ i, 0 ≤ α i)
    (m : ℕ) : concRatio α m = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), α i := by
  set s0 := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m) with hs0
  have hcard : s0.card = min n m := Fin.card_filter_val_lt
  refine le_antisymm (ci_concRatio_le α fun s hs => ?_)
    (ci_sum_le_concRatio α (by rw [hcard]; exact min_le_right _ _))
  rw [← Finset.sum_inter_add_sum_sdiff s s0, ← Finset.sum_inter_add_sum_sdiff s0 s,
    Finset.inter_comm s0 s]
  refine add_le_add le_rfl ?_
  rcases (s \ s0).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · rw [he, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => hnn i
  have hj' := Finset.mem_sdiff.1 hj
  have hjm : m ≤ (j : ℕ) := by
    by_contra hc
    exact hj'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
  have hmn : m < n := lt_of_le_of_lt hjm j.2
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
      simp [this] at hj
    · exact h0
  set i0 : Fin n := ⟨m - 1, by omega⟩ with hi0
  have hup : ∀ k ∈ s \ s0, α k ≤ α i0 := fun k hk => by
    have hk' := Finset.mem_sdiff.1 hk
    have : m ≤ (k : ℕ) := by
      by_contra hc
      exact hk'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    exact hα (Fin.le_def.2 (by simp only [hi0]; omega))
  have hlow : ∀ k ∈ s0 \ s, α i0 ≤ α k := fun k hk => by
    have hk' := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hk).1).2
    exact hα (Fin.le_def.2 (by simp only [hi0]; omega))
  have hc1 := Finset.card_sdiff_add_card_inter s s0
  have hc2 := Finset.card_sdiff_add_card_inter s0 s
  rw [Finset.inter_comm s0 s, hcard, min_eq_right hmn.le] at hc2
  have hcc : (s \ s0).card ≤ (s0 \ s).card := by omega
  calc ∑ i ∈ s \ s0, α i ≤ (s \ s0).card • α i0 := Finset.sum_le_card_nsmul _ _ _ hup
    _ ≤ (s0 \ s).card • α i0 := by
        simp only [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) (hnn i0)
    _ ≤ ∑ i ∈ s0 \ s, α i := Finset.card_nsmul_le_sum _ _ _ hlow

/-- `Rₘ` of `N` equal shares `c ≥ 0` is `min(N, m)·c`. -/
theorem ci_concRatio_const {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    concRatio (fun _ : Fin N => c) m = (min N m : ℕ) * c := by
  rw [concRatio_antitone (fun _ _ _ => le_rfl) (fun _ => hc), Finset.sum_const,
    Fin.card_filter_val_lt, nsmul_eq_mul]

/-- `N ≥ 1` equal shares `1/N` are shares. -/
theorem ci_isShares_equal {N : ℕ} (hN : 1 ≤ N) : IsShares (fun _ : Fin N => 1 / (N : ℝ)) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The single-firm (monopoly) share vector: firm `i₀` has the whole market. -/
def monoShares [DecidableEq ι] (i₀ : ι) : ι → ℝ := fun k => if k = i₀ then 1 else 0

theorem ci_isShares_mono [DecidableEq ι] (i₀ : ι) : IsShares (monoShares i₀) := by
  refine ⟨fun k => by unfold monoShares; split_ifs <;> norm_num, ?_⟩
  simp [monoShares]

/-! ### The Encaoua–Jacquemin properties (p. 222 and footnote 17) -/

/-- Property (a): the index is symmetric (invariant to permutations of the shares). -/
def EJSymmetric (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), R n (α ∘ σ) = R n α

/-- Footnote 17's ordering: `α` majorizes `β` when every `m`-firm ratio of `α` is at least that
of `β` (`Rₘ ≥ R̃ₘ` for all `m`). -/
def Majorizes (α β : ι → ℝ) : Prop := ∀ m, concRatio β m ≤ concRatio α m

/-- Property (b), the Lorenz condition in footnote 17's form: if the shares `α` majorize `β`
(industries of equal size), the index is at least as high for `α`. -/
def EJLorenz (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (α β : Fin n → ℝ), IsShares α → IsShares β → Majorizes α β → R n β ≤ R n α

/-- Transfer of `δ` of the share of firm `j` to firm `i`. -/
def transferShare [DecidableEq ι] (α : ι → ℝ) (i j : ι) (δ : ℝ) : ι → ℝ :=
  fun k => α k + (if k = i then δ else 0) - (if k = j then δ else 0)

/-- The transfer principle (footnote 17): transferring part of a firm's share to a bigger firm
does not decrease the index. -/
def EJTransfer (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (α : Fin n → ℝ) (i j : Fin n) (δ : ℝ), IsShares α → i ≠ j → α j ≤ α i → 0 ≤ δ →
    δ ≤ α j → R n α ≤ R n (transferShare α i j δ)

/-- Property (c): `R(1/n, …, 1/n) ≥ R(1/(n+1), …, 1/(n+1))`. -/
def EJEntry (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → R (n + 1) (fun _ => 1 / ((n : ℝ) + 1)) ≤ R n (fun _ => 1 / (n : ℝ))

/-- The Encaoua–Jacquemin family's conditions on `h` (Tirole, p. 222): `h` nondecreasing (on the
possible positive shares `(0, 1]`) and `α h(α)` convex (on `[0, 1]`). -/
structure IsEJFamily (h : ℝ → ℝ) : Prop where
  mono : MonotoneOn h (Set.Ioc 0 1)
  convex : ConvexOn ℝ (Set.Icc 0 1) (fun a => a * h a)

omit [Fintype ι] in
theorem ci_sum_transferShare [DecidableEq ι] (α : ι → ℝ) (i j : ι) (δ : ℝ) (s : Finset ι) :
    ∑ k ∈ s, transferShare α i j δ k =
      ∑ k ∈ s, α k + (if i ∈ s then δ else 0) - (if j ∈ s then δ else 0) := by
  simp only [transferShare, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem ci_transferShare_isShares [DecidableEq ι] {α : ι → ℝ} (hα : IsShares α) {i j : ι}
    (hij : i ≠ j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ α j) : IsShares (transferShare α i j δ) := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold transferShare
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, hij, ite_false]
      linarith [hα.1 k]
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ite_true, ite_false]; linarith
      · simp only [hki, hkj, ite_false]; linarith [hα.1 k]
  · rw [ci_sum_transferShare]
    simp [hα.2]

/-- A transfer from a smaller firm `j` to a bigger firm `i` raises every `Rₘ` (weakly). -/
theorem ci_concRatio_transfer [DecidableEq ι] (α : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hji : α j ≤ α i) {δ : ℝ} (hδ0 : 0 ≤ δ) (m : ℕ) :
    concRatio α m ≤ concRatio (transferShare α i j δ) m := by
  refine ci_concRatio_le α fun s hs => ?_
  by_cases hjs : j ∈ s
  · by_cases his : i ∈ s
    · have := ci_sum_le_concRatio (transferShare α i j δ) hs
      rw [ci_sum_transferShare] at this
      simp only [his, hjs, ite_true] at this
      linarith
    · set s' := insert i (s.erase j) with hs'
      have hie : i ∉ s.erase j := fun h => his (Finset.mem_of_mem_erase h)
      have hc : s'.card ≤ m := by
        rw [hs', Finset.card_insert_of_notMem hie, Finset.card_erase_of_mem hjs]
        have := Finset.card_pos.2 ⟨j, hjs⟩
        omega
      have h1 := ci_sum_le_concRatio (transferShare α i j δ) hc
      rw [ci_sum_transferShare, hs', Finset.sum_insert hie] at h1
      have hjs' : j ∉ insert i (s.erase j) := by
        simp [hij.symm]
      simp only [Finset.mem_insert_self, ite_true, hjs', ite_false] at h1
      have h2 := Finset.add_sum_erase s α hjs
      linarith
  · have := ci_sum_le_concRatio (transferShare α i j δ) hs
    rw [ci_sum_transferShare] at this
    simp only [hjs, ite_false, sub_zero] at this
    split_ifs at this <;> linarith

/-- Two-point form of convexity: moving `δ` from the smaller value `b` to the larger `a` does not
decrease `φ(a) + φ(b)`. -/
theorem ci_convex_spread {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 1) φ) {a b δ : ℝ}
    (hb : δ ≤ b) (hba : b ≤ a) (hδ : 0 ≤ δ) (ha : a + δ ≤ 1) :
    φ a + φ b ≤ φ (a + δ) + φ (b - δ) := by
  rcases hδ.lt_or_eq with hδ | rfl
  · set u := a + δ
    set v := b - δ
    have huv : 0 < u - v := by simp only [u, v]; linarith
    set t := (a - v) / (u - v) with ht
    have ht0 : 0 ≤ t := div_nonneg (by simp only [v]; linarith) huv.le
    have ht1 : t ≤ 1 := (div_le_one huv).2 (by simp only [u]; linarith)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by simp only [u]; linarith, ha⟩
    have hv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    have e1 : t • u + (1 - t) • v = a := by
      simp only [smul_eq_mul, ht]; field_simp; ring
    have e2 : (1 - t) • u + t • v = b := by
      simp only [smul_eq_mul, ht]; field_simp; simp only [u, v]; ring
    have c1 : φ (t • u + (1 - t) • v) ≤ t • φ u + (1 - t) • φ v :=
      hφ.2 hu hv ht0 (by linarith) (by ring)
    have c2 : φ ((1 - t) • u + t • v) ≤ (1 - t) • φ u + t • φ v :=
      hφ.2 hu hv (by linarith) ht0 (by ring)
    rw [e1] at c1
    rw [e2] at c2
    simp only [smul_eq_mul] at c1 c2
    linarith
  · simp

/-- `Σ_k φ(α'_k)` after a transfer between two distinct firms changes only two terms. -/
theorem ci_sum_transfer_diff [DecidableEq ι] (φ : ℝ → ℝ) (α : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (δ : ℝ) :
    ∑ k, φ (transferShare α i j δ k) - ∑ k, φ (α k) =
      (φ (α i + δ) - φ (α i)) + (φ (α j - δ) - φ (α j)) := by
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hij]
  · simp [transferShare, hij, hij.symm]
  · rintro k ⟨hki, hkj⟩
    simp [transferShare, hki, hkj]

/-! ### Footnote 17: the transfer principle implies the Lorenz criterion (Muirhead's lemma) -/

/-- The sum of the first `m` coordinates of `v` (for ordered shares, `Rₘ`). -/
def ciPartial {n : ℕ} (v : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), v i

theorem ci_partial_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    ciPartial v ((i : ℕ) + 1) = ciPartial v i + v i := by
  unfold ciPartial
  have e : Finset.univ.filter (fun x : Fin n => (x : ℕ) < i + 1) =
      insert i (Finset.univ.filter (fun x : Fin n => (x : ℕ) < i)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [e, Finset.sum_insert (by simp), add_comm]

/-- Sorting a vector decreasingly. -/
theorem ci_sort_antitone {n : ℕ} (α : Fin n → ℝ) :
    Antitone (α ∘ (Fin.revPerm.trans (Tuple.sort α))) := by
  intro i j hij
  have := Tuple.monotone_sort α (Fin.rev_le_rev.2 hij)
  simpa using this

/-- One Robin Hood step (Muirhead's lemma, Hardy–Littlewood–Pólya): for decreasingly ordered
shares with `α` majorizing `β` and `α ≠ β`, a transfer `δ > 0` from a firm `j` to a smaller
firm `k > j` keeps the order and the majorization, and makes one more coordinate agree. -/
theorem ci_muirhead_sorted {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hT : EJTransfer R) {n : ℕ} :
    ∀ (N : ℕ) (α β : Fin n → ℝ), (Finset.univ.filter (fun i => α i ≠ β i)).card ≤ N →
      IsShares α → IsShares β → Antitone α → Antitone β →
      (∀ m, ciPartial β m ≤ ciPartial α m) → R n β ≤ R n α := by
  intro N
  induction N with
  | zero =>
    intro α β hc _ _ _ _ _
    have hab : α = β := funext fun i => by
      by_contra h
      have hi : i ∈ Finset.univ.filter (fun i => α i ≠ β i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
    rw [hab]
  | succ N ih =>
    intro α β hc hα hβ haα haβ hP
    by_cases hab : α = β
    · rw [hab]
    have hex : ∃ i, β i < α i := by
      by_contra hne
      push Not at hne
      apply hab
      have hs : ∑ i, (β i - α i) = 0 := by
        rw [Finset.sum_sub_distrib, hα.2, hβ.2, sub_self]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hne i))).1 hs
      funext i
      linarith [this i (Finset.mem_univ _)]
    set Sj := Finset.univ.filter (fun i => β i < α i) with hSj
    have hSjne : Sj.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp [hSj, hi]⟩
    set j := Sj.max' hSjne with hj
    have hjlt : β j < α j := (Finset.mem_filter.1 (Finset.max'_mem Sj hSjne)).2
    have hjmax : ∀ i, j < i → α i ≤ β i := fun i hi => by
      by_contra h
      push Not at h
      have : i ≤ j := Finset.le_max' Sj i (by simp [hSj, h])
      exact absurd hi (not_lt.2 this)
    -- some later coordinate where `α` is below `β`
    have hP1 : ciPartial β ((j : ℕ) + 1) < ciPartial α ((j : ℕ) + 1) := by
      rw [ci_partial_succ, ci_partial_succ]
      linarith [hP j]
    have hsa := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1) α
    have hsb := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1) β
    have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < (j : ℕ) + 1), α i <
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < (j : ℕ) + 1), β i := by
      unfold ciPartial at hP1
      linarith [hα.2, hβ.2]
    obtain ⟨k0, hk0, hk0'⟩ := Finset.exists_lt_of_sum_lt hlt
    set Sk := Finset.univ.filter (fun i => j < i ∧ α i < β i) with hSk
    have hk0j : j < k0 := by
      have := (Finset.mem_filter.1 hk0).2
      exact Fin.lt_def.2 (by omega)
    have hSkne : Sk.Nonempty := ⟨k0, by simp [hSk, hk0j, hk0']⟩
    set k := Sk.min' hSkne with hk
    have hkmem := (Finset.mem_filter.1 (Finset.min'_mem Sk hSkne)).2
    have hjk : j < k := hkmem.1
    have hklt : α k < β k := hkmem.2
    have hmid : ∀ i, j < i → i < k → α i = β i := fun i h1 h2 => by
      refine le_antisymm (hjmax i h1) ?_
      by_contra h
      push Not at h
      have : k ≤ i := Finset.min'_le Sk i (by simp [hSk, h1, h])
      exact absurd h2 (not_lt.2 this)
    -- the transfer
    set δ := min (α j - β j) (β k - α k) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ α j - β j := min_le_left _ _
    have hδ2 : δ ≤ β k - α k := min_le_right _ _
    have hjk' : j ≠ k := hjk.ne
    set α' := transferShare α k j δ with hα'
    have ej : α' j = α j - δ := by simp [hα', transferShare, hjk']
    have ek : α' k = α k + δ := by simp [hα', transferShare, hjk'.symm]
    have eo : ∀ x, x ≠ j → x ≠ k → α' x = α x := fun x h1 h2 => by
      simp [hα', transferShare, h1, h2]
    have hβ0 := hβ.1 j
    have hα'S : IsShares α' := ci_transferShare_isShares hα hjk'.symm hδ0.le (by linarith)
    have hback : transferShare α' j k δ = α := by
      funext x
      simp only [hα', transferShare]
      ring
    have hCkj : α' k ≤ α' j := by
      have := haβ hjk.le
      rw [ej, ek]
      linarith
    have hstep : R n α' ≤ R n α := by
      have := hT n α' j k δ hα'S hjk' hCkj hδ0.le (by rw [ek]; linarith [hα.1 k])
      rwa [hback] at this
    -- `α'` is ordered
    have hanti : Antitone α' := by
      intro a b hab'
      by_cases haj : a = j
      · rw [haj] at hab' ⊢
        by_cases hbj : b = j
        · rw [hbj]
        by_cases hbk : b = k
        · rw [hbk]; exact hCkj
        have hab2 : j < b := lt_of_le_of_ne hab' (Ne.symm hbj)
        rw [eo b hbj hbk]
        rcases lt_or_gt_of_ne hbk with hbk' | hbk'
        · rw [hmid b hab2 hbk', ej]
          linarith [haβ hab']
        · have := haα hbk'.le
          linarith [hCkj, ek]
      by_cases hak : a = k
      · rw [hak] at hab' ⊢
        by_cases hbk : b = k
        · rw [hbk]
        have hbj : b ≠ j := fun h => by
          rw [h] at hab'
          exact absurd hjk (not_lt.2 hab')
        rw [eo b hbj hbk, ek]
        linarith [haα hab']
      rw [eo a haj hak]
      by_cases hbj : b = j
      · rw [hbj, ej]
        rw [hbj] at hab'
        linarith [haα hab']
      by_cases hbk : b = k
      · rw [hbk]
        rw [hbk] at hab'
        rcases lt_or_gt_of_ne haj with haj' | haj'
        · linarith [haα haj'.le, hCkj, ej]
        · have hak' : a < k := lt_of_le_of_ne hab' hak
          rw [hmid a haj' hak', ek]
          linarith [haβ hab']
      rw [eo b hbj hbk]
      exact haα hab'
    -- the majorization is kept
    have hdiff : ∀ m, ciPartial α m - ciPartial β m =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), (α i - β i) := fun m => by
      unfold ciPartial
      rw [Finset.sum_sub_distrib]
    have hP' : ∀ m, ciPartial β m ≤ ciPartial α' m := by
      intro m
      have e := ci_sum_transferShare α k j δ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m))
      have e' : ciPartial α' m = ciPartial α m +
          (if (k : ℕ) < m then δ else 0) - (if (j : ℕ) < m then δ else 0) := by
        unfold ciPartial
        rw [hα', e]
        simp
      rw [e']
      have hjk2 : (j : ℕ) < k := hjk
      by_cases hjm : (j : ℕ) < m
      · by_cases hkm : (k : ℕ) < m
        · simp only [hjm, hkm, ↓reduceIte]
          linarith [hP m]
        · simp only [hjm, hkm, ↓reduceIte]
          have h1 : ciPartial α m - ciPartial β m =
              ciPartial α ((j : ℕ) + 1) - ciPartial β ((j : ℕ) + 1) := by
            rw [hdiff, hdiff]
            refine (Finset.sum_subset (fun x hx => ?_) (fun x hx hx' => ?_)).symm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
              rw [hmid x (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)), sub_self]
          rw [ci_partial_succ, ci_partial_succ] at h1
          linarith [hP j]
      · have hkm : ¬ (k : ℕ) < m := by omega
        simp only [hjm, hkm, ↓reduceIte]
        linarith [hP m]
    -- fewer disagreements
    have hcard : (Finset.univ.filter (fun i => α' i ≠ β i)).card <
        (Finset.univ.filter (fun i => α i ≠ β i)).card := by
      have hsub : Finset.univ.filter (fun i => α' i ≠ β i) ⊆
          Finset.univ.filter (fun i => α i ≠ β i) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxj : x = j
        · rw [hxj]; exact hjlt.ne'
        by_cases hxk : x = k
        · rw [hxk]; exact hklt.ne
        rwa [eo x hxj hxk] at hx
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2 ?_)
      rcases le_total (α j - β j) (β k - α k) with hm | hm
      · refine ⟨j, by simp [hjlt.ne'], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [ej, hδ, min_eq_left hm]
        ring
      · refine ⟨k, by simp [hklt.ne], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [ek, hδ, min_eq_right hm]
        ring
    exact (ih α' β (by omega) hα'S hβ hanti haβ hP').trans hstep

/-- Sorting decreasingly turns `Rₘ` into the sum of the first `m` coordinates. -/
theorem ci_concRatio_sorted {n : ℕ} {α : Fin n → ℝ} (hα : IsShares α) (m : ℕ) :
    ciPartial (α ∘ (Fin.revPerm.trans (Tuple.sort α))) m = concRatio α m := by
  rw [← ci_concRatio_comp α (Fin.revPerm.trans (Tuple.sort α)) m,
    concRatio_antitone (ci_sort_antitone α) (fun i => hα.1 _)]
  rfl

theorem ci_isShares_comp {n : ℕ} {α : Fin n → ℝ} (hα : IsShares α) (σ : Equiv.Perm (Fin n)) :
    IsShares (α ∘ σ) :=
  ⟨fun i => hα.1 _, by rw [← hα.2]; exact Equiv.sum_comp σ α⟩

/-- **Footnote 17** (Tirole, p. 222), the converse ("transfer principle ⇒ Lorenz criterion"),
for symmetric indices (property (a)): a symmetric index satisfying the transfer principle
satisfies the Lorenz criterion. Muirhead's lemma: if `α` majorizes `β`, then `α` is reached from
`β` by finitely many transfers from smaller to bigger firms (`ci_muirhead_sorted`). -/
theorem footnote_5_17_c {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hS : EJSymmetric R)
    (hT : EJTransfer R) : EJLorenz R := by
  intro n α β hα hβ hmaj
  set σ := Fin.revPerm.trans (Tuple.sort α)
  set τ := Fin.revPerm.trans (Tuple.sort β)
  rw [← hS n α σ, ← hS n β τ]
  refine ci_muirhead_sorted hT _ (α ∘ σ) (β ∘ τ) le_rfl (ci_isShares_comp hα σ)
    (ci_isShares_comp hβ τ) (ci_sort_antitone α) (ci_sort_antitone β) fun m => ?_
  rw [ci_concRatio_sorted hα, ci_concRatio_sorted hβ]
  exact hmaj m

/-- A non-symmetric index used to show that footnote 17's converse needs symmetry: the
two-firm ratio `R₁` plus one when the first of two firms is strictly bigger. -/
noncomputable def ciAsymIndex (n : ℕ) (α : Fin n → ℝ) : ℝ :=
  concRatio α 1 + if h : n = 2 then
    (if α (Fin.cast h.symm 1) < α (Fin.cast h.symm 0) then 1 else 0) else 0

/-- **Footnote 17** (Tirole, p. 222), as printed the converse fails without symmetry: the index
`ciAsymIndex` satisfies the transfer principle but not the Lorenz criterion (the shares
`(0.6, 0.4)` and `(0.4, 0.6)` majorize each other but get different values). -/
theorem footnote_5_17_c_needs_symmetry :
    EJTransfer ciAsymIndex ∧ ¬ EJLorenz ciAsymIndex := by
  refine ⟨fun n α i j δ hα hij hji hδ0 hδ => ?_, fun hL => ?_⟩
  · have h1 := ci_concRatio_transfer α hij hji hδ0 1
    unfold ciAsymIndex
    by_cases hn : n = 2
    · subst hn
      simp only [↓reduceDIte]
      have key : (if α 1 < α 0 then (1 : ℝ) else 0) ≤
          if transferShare α i j δ 1 < transferShare α i j δ 0 then 1 else 0 := by
        have hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
          fin_cases i <;> fin_cases j <;> simp_all
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have e0 : transferShare α 0 1 δ 0 = α 0 + δ := by simp [transferShare]
          have e1 : transferShare α 0 1 δ 1 = α 1 - δ := by simp [transferShare]
          rw [e0, e1]
          split_ifs with ha hb
          · exact le_rfl
          · exact absurd (by linarith) hb
          · exact zero_le_one
          · exact le_rfl
        · have e0 : transferShare α 1 0 δ 0 = α 0 - δ := by simp [transferShare]
          have e1 : transferShare α 1 0 δ 1 = α 1 + δ := by simp [transferShare]
          rw [e0, e1]
          split_ifs with ha hb
          · exact le_rfl
          · linarith
          · exact zero_le_one
          · exact le_rfl
      simpa using add_le_add h1 key
    · simp only [hn, ↓reduceDIte, add_zero]
      exact h1
  · set α : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    have hα : IsShares α := ⟨fun i => by fin_cases i <;> norm_num [α], by
      simp [α, Fin.sum_univ_two]; norm_num⟩
    have hβc : α ∘ Equiv.swap 0 1 = ![2 / 5, 3 / 5] := by
      funext i; fin_cases i <;> simp [α]
    have hβ : IsShares (![2 / 5, 3 / 5] : Fin 2 → ℝ) := hβc ▸ ci_isShares_comp hα _
    have hmaj : Majorizes (![2 / 5, 3 / 5] : Fin 2 → ℝ) α := fun m => by
      rw [← hβc, ci_concRatio_comp]
    have := hL 2 _ α hβ hα hmaj
    have hc : concRatio (![2 / 5, 3 / 5] : Fin 2 → ℝ) 1 = concRatio α 1 := by
      rw [← hβc, ci_concRatio_comp]
    unfold ciAsymIndex at this
    simp only [↓reduceDIte, hc, α] at this
    norm_num at this

/-! ### The family `Σ αᵢ h(αᵢ)` satisfies the properties (p. 222) -/

/-- **Claim** (Tirole, §5.5, p. 222), Encaoua and Jacquemin: every index
`R(α) = Σ αᵢ h(αᵢ)` with `h` nondecreasing and `α h(α)` convex is (a) symmetric, (b) satisfies
the Lorenz condition in footnote 17's majorization form (if `α` majorizes `α̃`, then
`Σ αᵢ h(αᵢ) ≥ Σ α̃ᵢ h(α̃ᵢ)`: the Hardy–Littlewood–Pólya–Karamata inequality, here via Muirhead's
lemma `footnote_5_17_c`) and the transfer principle, and (c) decreases from `n` to `n + 1`
symmetric firms. -/
theorem claim_5_5_a {h : ℝ → ℝ} (hh : IsEJFamily h) :
    EJSymmetric (fun _ α => ejIndex h α) ∧ EJLorenz (fun _ α => ejIndex h α) ∧
      EJTransfer (fun _ α => ejIndex h α) ∧ EJEntry (fun _ α => ejIndex h α) := by
  have hS : EJSymmetric (fun _ α => ejIndex h α) := fun n α σ =>
    Equiv.sum_comp σ (fun k => α k * h (α k))
  have hT : EJTransfer (fun _ α => ejIndex h α) := by
    intro n α i j δ hα hij hji hδ0 hδ
    have hpair : α i + α j ≤ 1 := by
      rw [← hα.2, ← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => hα.1 k
    have key := ci_convex_spread hh.convex hδ hji hδ0 (by linarith)
    have hd := ci_sum_transfer_diff (fun a => a * h a) α hij δ
    simp only [ejIndex] at hd ⊢
    linarith
  refine ⟨hS, footnote_5_17_c hS hT, hT, fun n hn => ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ejIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : h (1 / ((n : ℝ) + 1)) ≤ h (1 / (n : ℝ)) :=
      hh.mono ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
        ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hn)⟩
        (one_div_le_one_div_of_le hn' (by linarith))
    push_cast
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel (by positivity),
      mul_one_div_cancel hn'.ne', one_mul, one_mul]
    exact hm

/-- **Claim** (Tirole, §5.5, p. 222 with footnote 17), for the family `Σ αᵢ h(αᵢ)`: with `N ≥ 1`
firms the index is minimal at equal shares and maximal when a single firm has the whole
market (Jensen's inequality and convexity of `α h(α)` with `0·h(0) = 0`). -/
theorem claim_5_5_a_extremes [DecidableEq ι] {h : ℝ → ℝ} (hh : IsEJFamily h)
    (hN : 1 ≤ Fintype.card ι) {α : ι → ℝ} (hα : IsShares α) (i₀ : ι) :
    ejIndex h (fun _ : ι => 1 / (Fintype.card ι : ℝ)) ≤ ejIndex h α ∧
      ejIndex h α ≤ ejIndex h (monoShares i₀) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN' : (0 : ℝ) < N := by simp only [hNdef]; exact_mod_cast hN
  have hmem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨hα.1 i, by
    rw [← hα.2]
    exact Finset.single_le_sum (fun k _ => hα.1 k) (Finset.mem_univ i)⟩
  refine ⟨?_, ?_⟩
  · have hj := hh.convex.map_sum_le (t := Finset.univ) (w := fun _ => 1 / N) (p := α)
      (fun _ _ => by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]; field_simp)
      (fun i _ => hmem i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hα.2, mul_one] at hj
    simp only [ejIndex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]
    rw [← mul_assoc, mul_one_div_cancel hN'.ne', one_mul]
    exact le_of_mul_le_mul_left hj (by positivity)
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hle : ∀ i, α i * h (α i) ≤ α i * (1 * h 1) := fun i => by
      have c : (fun a => a * h a) ((1 - α i) • 0 + α i • 1) ≤
          (1 - α i) • (fun a => a * h a) 0 + α i • (fun a => a * h a) 1 :=
        hh.convex.2 h0 h1 (by linarith [(hmem i).2]) (hα.1 i) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_mul] at c
      simpa using c
    have hmono : ejIndex h (monoShares i₀) = 1 * h 1 := by
      simp only [ejIndex]
      rw [Fintype.sum_eq_single i₀ fun k hk => by simp [monoShares, hk]]
      simp [monoShares]
    rw [hmono]
    calc ejIndex h α ≤ ∑ i, α i * (1 * h 1) := Finset.sum_le_sum fun i _ => hle i
      _ = 1 * h 1 := by rw [← Finset.sum_mul, hα.2, one_mul]

/-- **Claim** (Tirole, §5.5, p. 222): the Herfindahl index (`h(α) = α`) and the entropy index
(`h(α) = ln α`) belong to the Encaoua–Jacquemin family. -/
theorem claim_5_5_b :
    IsEJFamily id ∧ IsEJFamily Real.log ∧ (∀ α : ι → ℝ, herfindahl α = ejIndex id α) ∧
      ∀ α : ι → ℝ, entropyIndex α = ejIndex Real.log α := by
  refine ⟨⟨fun _ _ _ _ h => h, ?_⟩, ⟨?_, ?_⟩, fun α => ?_, fun α => rfl⟩
  · have e : (fun a : ℝ => a * id a) = fun a => a ^ 2 := by funext a; simp [sq]
    rw [e]
    exact (convexOn_pow 2).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  · exact Real.strictMonoOn_log.monotoneOn.mono fun x hx => hx.1
  · exact Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  · simp [herfindahl, ejIndex, sq]

/-! ### The `m`-firm ratio satisfies the properties but is not in the family (p. 222) -/

/-- **Claim** (Tirole, §5.5, p. 222): for every `m`, the `m`-firm concentration ratio `Rₘ`
satisfies the Encaoua–Jacquemin properties: (a) symmetry, (b) the Lorenz condition (footnote
17), the transfer principle, and (c) `Rₘ(1/n, …) ≥ Rₘ(1/(n+1), …)`. -/
theorem claim_5_5_c (m : ℕ) :
    EJSymmetric (fun _ α => concRatio α m) ∧ EJLorenz (fun _ α => concRatio α m) ∧
      EJTransfer (fun _ α => concRatio α m) ∧ EJEntry (fun _ α => concRatio α m) := by
  refine ⟨fun n α σ => ci_concRatio_comp α σ m, fun n α β _ _ hmaj => hmaj m,
    fun n α i j δ _ hij hji hδ0 _ => ci_concRatio_transfer α hij hji hδ0 m, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only
  rw [ci_concRatio_const (by positivity), ci_concRatio_const (by positivity)]
  rcases le_or_gt m n with hmn | hmn
  · rw [min_eq_right (by omega : m ≤ n + 1), min_eq_right hmn]
    rw [← div_eq_mul_one_div, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) hn' (by linarith)
  · rw [min_eq_left (by omega : n + 1 ≤ m), min_eq_left hmn.le]
    push_cast
    rw [mul_one_div_cancel (by positivity), mul_one_div_cancel hn'.ne']

/-- **Claim** (Tirole, §5.5, p. 222): for `m ≥ 1` the `m`-firm concentration ratio does not
belong to the family: there is no function `h` at all (monotone or not) with
`Rₘ(α) = Σ αᵢ h(αᵢ)` for all share vectors and all numbers of firms. Three share vectors give
a contradiction: `m + 1` equal shares, `m` shares `1/(m+1)` with two shares `1/(2(m+1))`, and
`2(m+1)` equal shares. -/
theorem claim_5_5_d {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ h : ℝ → ℝ, ∀ n (α : Fin n → ℝ), IsShares α → concRatio α m = ejIndex h α := by
  rintro ⟨h, hh⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set a : ℝ := 1 / ((m : ℝ) + 1) with ha
  set b : ℝ := 1 / (2 * ((m : ℝ) + 1)) with hb
  have hconst : ∀ N : ℕ, 1 ≤ N → concRatio (fun _ : Fin N => 1 / (N : ℝ)) m =
      ejIndex h (fun _ : Fin N => 1 / (N : ℝ)) := fun N hN => hh N _ (ci_isShares_equal hN)
  have hej : ∀ (N : ℕ) (c : ℝ), ejIndex h (fun _ : Fin N => c) = N * (c * h c) := by
    intro N c
    simp [ejIndex]
  -- vector 1: m + 1 equal shares
  have E1 := hconst (m + 1) (by omega)
  rw [ci_concRatio_const (by positivity), hej, min_eq_right (by omega)] at E1
  push_cast at E1
  -- vector 3: 2(m+1) equal shares
  have E3 := hconst (2 * (m + 1)) (by omega)
  rw [ci_concRatio_const (by positivity), hej, min_eq_right (by omega)] at E3
  push_cast at E3
  -- vector 2
  set v : Fin (m + 2) → ℝ := fun i => if (i : ℕ) < m then a else b with hv
  have hab : b ≤ a := by
    rw [ha, hb]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvnn : ∀ i, 0 ≤ v i := fun i => by
    simp only [hv]; split_ifs <;> positivity
  have hcardp : (Finset.univ.filter (fun i : Fin (m + 2) => (i : ℕ) < m)).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hcardn : (Finset.univ.filter (fun i : Fin (m + 2) => ¬ (i : ℕ) < m)).card = 2 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + 2)))) (fun i : Fin (m + 2) => (i : ℕ) < m)
    rw [hcardp, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsumv : ∀ g : ℝ → ℝ, ∑ i, g (v i) = m * g a + 2 * g b := by
    intro g
    have e : ∀ i, g (v i) = if (i : ℕ) < m then g a else g b := fun i => by
      simp only [hv]; split_ifs <;> rfl
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcardp, hcardn]
    simp
  have hvs : IsShares v := by
    refine ⟨hvnn, ?_⟩
    have := hsumv id
    simp only [id] at this
    rw [this, ha, hb]
    field_simp
  have hanti : Antitone v := by
    intro i j hij
    simp only [hv]
    have : (i : ℕ) ≤ j := hij
    split_ifs <;> first | exact le_rfl | exact hab | omega
  have E2 := hh (m + 2) v hvs
  rw [concRatio_antitone hanti hvnn] at E2
  have hs0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => (i : ℕ) < m), v i = m * a := by
    rw [Finset.sum_congr rfl (g := fun _ => a) fun i hi => by
      simp only [hv, (Finset.mem_filter.1 hi).2, ite_true]]
    rw [Finset.sum_const, hcardp, nsmul_eq_mul]
  rw [hs0] at E2
  have E2' : (m : ℝ) * a = m * (a * h a) + 2 * (b * h b) := by
    rw [E2]; exact hsumv (fun x => x * h x)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hx : h a = m / ((m : ℝ) + 1) := by
    rw [ha]; field_simp at E1 ⊢; linarith
  have hy : h b = m / (2 * ((m : ℝ) + 1)) := by
    rw [hb]; field_simp at E3 ⊢; linarith
  rw [hx, hy, ha, hb] at E2'
  field_simp at E2'
  nlinarith

/-! ### Footnote 17: consequences of the Lorenz condition -/

/-- Sorting: equal shares are majorized by any share vector (the `m` biggest shares make up at
least the fraction `min(n, m)/n` of the market). -/
theorem ci_concRatio_equal_le {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℝ} (hα : IsShares α) (m : ℕ) :
    concRatio (fun _ : Fin n => 1 / (n : ℝ)) m ≤ concRatio α m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort α) with hσ
  set β := α ∘ σ with hβ
  have hβa : Antitone β := by
    intro i j hij
    have := Tuple.monotone_sort α (Fin.rev_le_rev.2 hij)
    simpa [hβ, hσ] using this
  have hβn : ∀ i, 0 ≤ β i := fun i => hα.1 _
  have hβs : ∑ i, β i = 1 := by rw [hβ, ← hα.2]; exact Equiv.sum_comp σ α
  rw [← ci_concRatio_comp α σ m, ci_concRatio_const (by positivity), concRatio_antitone hβa hβn]
  set s0 := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m) with hs0
  have hcard : s0.card = min n m := Fin.card_filter_val_lt
  have hsplit := Finset.sum_add_sum_compl s0 β
  rw [hβs] at hsplit
  have hA0 : 0 ≤ ∑ i ∈ s0, β i := Finset.sum_nonneg fun i _ => hβn i
  have hB0 : 0 ≤ ∑ i ∈ s0ᶜ, β i := Finset.sum_nonneg fun i _ => hβn i
  rcases le_or_gt n m with hnm | hmn
  · have hc : s0ᶜ.card = 0 := by
      rw [Finset.card_compl, hcard, Fintype.card_fin, min_eq_left hnm, Nat.sub_self]
    rw [Finset.card_eq_zero.1 hc, Finset.sum_empty] at hsplit
    have hA1 : ∑ i ∈ s0, β i = 1 := by linarith
    rw [min_eq_left hnm, hA1, mul_one_div_cancel hn'.ne']
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simpa using hA0
  set i0 : Fin n := ⟨m - 1, by omega⟩ with hi0
  have hlow : ∀ k ∈ s0, β i0 ≤ β k := fun k hk => by
    have := (Finset.mem_filter.1 hk).2
    exact hβa (Fin.le_def.2 (by simp only [hi0]; omega))
  have hup : ∀ k ∈ s0ᶜ, β k ≤ β i0 := fun k hk => by
    have : ¬ (k : ℕ) < m := fun h => (Finset.mem_compl.1 hk) (Finset.mem_filter.2 ⟨by simp, h⟩)
    exact hβa (Fin.le_def.2 (by simp only [hi0]; omega))
  have hA := Finset.card_nsmul_le_sum s0 β (β i0) hlow
  have hB := Finset.sum_le_card_nsmul s0ᶜ β (β i0) hup
  have hcc : s0ᶜ.card = n - m := by
    rw [Finset.card_compl, hcard, Fintype.card_fin, min_eq_right hmn.le]
  rw [hcard, min_eq_right hmn.le, nsmul_eq_mul] at hA
  rw [hcc, nsmul_eq_mul, Nat.cast_sub hmn.le] at hB
  rw [min_eq_right hmn.le]
  have hm' : (m : ℝ) < n := by exact_mod_cast hmn
  have key : (m : ℝ) ≤ n * ∑ i ∈ s0, β i := by
    nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ n - m),
      mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ m)]
  rw [← div_eq_mul_one_div, div_le_iff₀ hn']
  linarith

/-- Any share vector is majorized by the single-firm vector. -/
theorem ci_concRatio_le_mono [DecidableEq ι] {α : ι → ℝ} (hα : IsShares α) (i₀ : ι) (m : ℕ) :
    concRatio α m ≤ concRatio (monoShares i₀) m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    refine (ci_concRatio_le α fun s hs => ?_).trans (ci_concRatio_nonneg _ 0)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs), Finset.sum_empty]
  · refine (ci_concRatio_le_one hα m).trans ?_
    have := ci_sum_le_concRatio (monoShares i₀) (m := m) (s := {i₀})
      (by rw [Finset.card_singleton]; exact h0)
    simpa [monoShares] using this

/-- **Footnote 17** (Tirole, p. 222), first consequence: the Lorenz criterion implies the transfer
principle (a transfer of part of a firm's share to a bigger firm does not decrease the index). -/
theorem footnote_5_17_a {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hR : EJLorenz R) : EJTransfer R :=
  fun n α _ _ _ hα hij hji hδ0 hδ =>
    hR n _ α (ci_transferShare_isShares hα hij hδ0 hδ) hα
      fun m => ci_concRatio_transfer α hij hji hδ0 m

/-- **Footnote 17** (Tirole, p. 222), second consequence: for a given number `n ≥ 1` of firms, an
index satisfying the Lorenz criterion takes its minimum at equal shares and its maximum when a
single firm captures the whole market. -/
theorem footnote_5_17_b {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hR : EJLorenz R) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → ℝ} (hα : IsShares α) (i₀ : Fin n) :
    R n (fun _ => 1 / (n : ℝ)) ≤ R n α ∧ R n α ≤ R n (monoShares i₀) :=
  ⟨hR n α _ hα (ci_isShares_equal hn) (ci_concRatio_equal_le hn hα),
    hR n _ α (ci_isShares_mono i₀) hα (ci_concRatio_le_mono hα i₀)⟩

/-! ### Symmetric firms (p. 222) -/

/-- **Claim** (Tirole, §5.5, p. 222): with `n ≥ 1` symmetric firms (equal shares `1/n`),
`Rₘ = m/n` for `m ≤ n`, `R_H = 1/n` and `R_e = ln(1/n)`; all three decrease strictly with the
number of firms (`Rₘ` for `1 ≤ m ≤ n`). -/
theorem claim_5_5_e {n : ℕ} (hn : 1 ≤ n) :
    (∀ m, m ≤ n → concRatio (fun _ : Fin n => 1 / (n : ℝ)) m = m / n) ∧
      herfindahl (fun _ : Fin n => 1 / (n : ℝ)) = 1 / n ∧
      entropyIndex (fun _ : Fin n => 1 / (n : ℝ)) = Real.log (1 / n) ∧
      (∀ m, 1 ≤ m → m ≤ n → (m : ℝ) / (n + 1) < m / n) ∧ 1 / ((n : ℝ) + 1) < 1 / n ∧
      Real.log (1 / ((n : ℝ) + 1)) < Real.log (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun m hm => ?_, ?_, ?_, fun m hm _ => ?_, ?_, ?_⟩
  · rw [ci_concRatio_const (by positivity), min_eq_right hm, ← div_eq_mul_one_div]
  · simp only [herfindahl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [entropyIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  · exact div_lt_div_of_pos_left (by exact_mod_cast hm) hn' (by linarith)
  · exact one_div_lt_one_div_of_lt hn' (by linarith)
  · exact Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hn' (by linarith))

/-- **Claim** (Tirole, §5.5, p. 222): in the Bertrand model the market price and industry profits
are independent of the number of firms. For every `n ≥ 2` symmetric firms (MWG's `bertrandGame`,
unit cost `c > 0`, `x(c) > 0`), all firms pricing at `c` is a Nash equilibrium, and in every Nash
equilibrium the lowest price is `c` and every firm earns zero (via MWG's `exercise_12_C_1`). -/
theorem claim_5_5_f [DecidableEq ι] {x : ℝ → ℝ} {pbar c : ℝ} (hx : IsBertrandDemand x pbar)
    (hc : 0 < c) (hxc : 0 < x c) (h2 : 2 ≤ Fintype.card ι) :
    IsNashEquilibrium (bertrandGame ι x c) (fun _ => c) ∧
      ∀ p, IsNashEquilibrium (bertrandGame ι x c) p →
        (∃ j, (∀ k, p j ≤ p k) ∧ p j = c) ∧ ∀ k, bertrandProfit x c p k = 0 := by
  refine ⟨fun j t => ?_, fun p hp => ?_⟩
  · change bertrandProfit x c (Function.update (fun _ => c) j t) j ≤
      bertrandProfit x c (fun _ => c) j
    have h0 : bertrandProfit x c (fun _ : ι => c) j = 0 := by simp [bertrandProfit]
    rw [h0]
    rcases le_or_gt t c with ht | ht
    · exact bertrandProfit_le_zero hx.nonneg (by simpa using ht)
    · obtain ⟨k, hk⟩ : ∃ k, k ≠ j := by
        by_contra hcon
        push Not at hcon
        have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by
          rw [hcon a, hcon b]
        omega
      have hs : bertrandSales x (Function.update (fun _ => c) j t) j = 0 :=
        bertrandSales_of_gt (k := k) (by simpa [hk] using ht)
      simp [bertrandProfit, hs]
  · obtain ⟨j, hjmin, hjc⟩ := exercise_12_C_1 hx hc hxc h2 hp
    refine ⟨⟨j, hjmin, hjc⟩, fun k => ?_⟩
    rcases (hjmin k).lt_or_eq with hlt | heq
    · simp [bertrandProfit, bertrandSales_of_gt hlt]
    · simp [bertrandProfit, ← heq, hjc]

/-- **Claim** (Tirole, §5.5, p. 222, referring to §5.4): in the symmetric linear Cournot model
(`P = 1 − Q`, unit cost `c < 1`), the number of firms and profitability are negatively
correlated: from `n` to `n' > n ≥ 1` firms the Herfindahl index `1/n` falls and the aggregate
profit `n(1 − c)²/(n + 1)²` (from `eq_5_13`) falls too (`claim_5_4_o`). -/
theorem claim_5_5_g {c : ℝ} (hc : c < 1) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n < n') :
    herfindahl (fun _ : Fin n' => 1 / (n' : ℝ)) < herfindahl (fun _ : Fin n => 1 / (n : ℝ)) ∧
      (n' : ℝ) * ((1 - c) ^ 2 / ((n' : ℝ) + 1) ^ 2) <
        (n : ℝ) * ((1 - c) ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, (claim_5_4_o hc).2.2.1 hn (le_trans hn hnn.le) hnn⟩
  rw [(claim_5_5_e hn).2.1, (claim_5_5_e (by omega : 1 ≤ n')).2.1]
  exact one_div_lt_one_div_of_lt hn' (by exact_mod_cast hnn)

/-! ### Cowling–Waterson (p. 222-223) and Exercise 5.6 -/

/-- First-order condition of a producing firm in an `n`-firm Cournot equilibrium (MWG's
`IsCournotGenNE`), needing differentiability only at the equilibrium (as in MWG's `cc_foc`). -/
theorem ci_foc [DecidableEq ι] {P : ℝ → ℝ} {C : ι → ℝ → ℝ} {q : ι → ℝ}
    (hq : IsCournotGenNE P C q) {k : ι} (hk : 0 < q k) {Pd Cd : ℝ}
    (hP : HasDerivAt P Pd (∑ j, q j)) (hC : HasDerivAt (C k) Cd (q k)) :
    Pd * q k + P (∑ j, q j) = Cd := by
  set R := ∑ j, q j - q k with hR
  have hQ : q k + R = ∑ j, q j := by rw [hR]; ring
  set f : ℝ → ℝ := fun y => P (y + R) * y - C k y with hf
  have hfeq : ∀ y, cournotGenProfit P C (Function.update q k y) k = f y := by
    intro y
    simp only [cournotGenProfit, Function.update_self, sum_update_eq, hf]
    rfl
  have hP2 : HasDerivAt P Pd (q k + R) := by rw [hQ]; exact hP
  have hd : HasDerivAt f (Pd * 1 * q k + P (q k + R) * 1 - Cd) (q k) := by
    have h1 : HasDerivAt (fun y => y + R) 1 (q k) := (hasDerivAt_id _).add_const R
    exact ((hP2.comp (q k) h1).mul (hasDerivAt_id _)).sub hC
  have hmax : IsLocalMax f (q k) := by
    filter_upwards [Ioi_mem_nhds hk] with y hy
    rw [← hfeq, ← hfeq, Function.update_eq_self]
    exact hq.2 k y (le_of_lt hy)
  have := hmax.hasDerivAt_eq_zero hd
  rw [hQ] at this
  linarith

/-- The Lerner index of every firm with positive output, written with shares (as in
`claim_5_4_n`, local differentiability): `P − Cₖ' = P αₖ/ε`. -/
theorem ci_lerner [DecidableEq ι] {P : ℝ → ℝ} {C : ι → ℝ → ℝ} {q : ι → ℝ}
    (hq : IsCournotGenNE P C q) {k : ι} (hk : 0 < q k) {Pd Cd : ℝ}
    (hP : HasDerivAt P Pd (∑ j, q j)) (hC : HasDerivAt (C k) Cd (q k))
    (hPQ : P (∑ j, q j) ≠ 0) :
    P (∑ j, q j) - Cd = P (∑ j, q j) * marketShare q k /
      TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) := by
  have hf := ci_foc hq hk hP hC
  have hQ : q k ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ k)
  have hQ0 : (∑ j, q j) ≠ 0 := by linarith
  unfold TIO.Monopoly.elasticity marketShare
  rw [← hf]
  field_simp
  ring

/-- **Equation (5.14)** (Tirole, §5.5, p. 222), Cowling and Waterson. In an `n`-firm Cournot
equilibrium with constant marginal costs `Cᵢ(qᵢ) = cᵢqᵢ`, total output `Q > 0`, `P(Q) ≠ 0`,
industry profit is `Π = Σ (p − cᵢ)qᵢ = Σ p αᵢ qᵢ/ε = (pQ/ε) Σ αᵢ²`, with the true
elasticity `ε = −P/(P'Q)` (see `eq_5_6`). Firms with zero output contribute zero to each sum. -/
theorem eq_5_14 [DecidableEq ι] {P : ℝ → ℝ} {Pd : ℝ} {c q : ι → ℝ}
    (hq : IsCournotGenNE P (fun i z => c i * z) q) (hQ : 0 < ∑ j, q j)
    (hP : HasDerivAt P Pd (∑ j, q j)) (hPQ : P (∑ j, q j) ≠ 0) :
    ∑ i, cournotGenProfit P (fun i z => c i * z) q i = ∑ i, (P (∑ j, q j) - c i) * q i ∧
      ∑ i, (P (∑ j, q j) - c i) * q i = ∑ i, P (∑ j, q j) * marketShare q i * q i /
        TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) ∧
      ∑ i, P (∑ j, q j) * marketShare q i * q i /
          TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) =
        P (∑ j, q j) * (∑ j, q j) /
          TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) *
          herfindahl (marketShare q) := by
  refine ⟨Finset.sum_congr rfl fun i _ => by simp only [cournotGenProfit]; ring,
    Finset.sum_congr rfl fun i _ => ?_, ?_⟩
  · rcases (hq.1 i).lt_or_eq with hi | hi
    · have hd : HasDerivAt (fun z => c i * z) (c i) (q i) := by
        simpa using (hasDerivAt_id (q i)).const_mul (c i)
      rw [ci_lerner hq hi hP hd hPQ]
      ring
    · simp [marketShare, ← hi]
  · rw [herfindahl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [marketShare]
    field_simp

/-- **Equation (5.14) with the printed elasticity is false** (Tirole, p. 222). In the linear
duopoly `P = 1 − Q` with zero cost, the Cournot equilibrium `q₁ = q₂ = 1/3` has industry profit
`2/9`, but `(pQ/ε)R_H` with the printed `ε ≡ −(P'/P)Q = 2` is `1/18`. -/
theorem eq_5_14_printed_false :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) ∧
      ∑ i, cournotGenProfit (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) i ≠
        (1 - ∑ _j : Fin 2, (1 : ℝ) / 3) * (∑ _j : Fin 2, (1 : ℝ) / 3) /
          (-(-1 / (1 - ∑ _j : Fin 2, (1 : ℝ) / 3)) * ∑ _j : Fin 2, (1 : ℝ) / 3) *
          herfindahl (marketShare (fun _ : Fin 2 => (1 : ℝ) / 3)) := by
  refine ⟨?_, ?_⟩
  · have h := (eq_5_11 (ι := Fin 2) (c := 0) (by norm_num)).1
    have e : (fun _ : Fin 2 => (1 - (0 : ℝ)) / ((Fintype.card (Fin 2) : ℝ) + 1)) =
        fun _ => (1 : ℝ) / 3 := by
      funext; norm_num
    rwa [e] at h
  · simp [cournotGenProfit, herfindahl, marketShare]
    norm_num

/-- **Equation (5.15)** (Tirole, §5.5, p. 223). With unit-elastic demand `Q = k/p` (inverse
demand `P(Q) = k/Q` for `Q > 0`, `k > 0`) the elasticity is `1` and industry profit at a Cournot
equilibrium with constant marginal costs and `Q > 0` is `Π = k Σ αᵢ² = k R_H`. -/
theorem eq_5_15 [DecidableEq ι] {P : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hPk : ∀ x, 0 < x → P x = k / x)
    {c q : ι → ℝ} (hq : IsCournotGenNE P (fun i z => c i * z) q) (hQ : 0 < ∑ j, q j) :
    TIO.Monopoly.elasticity (1 / (-(k / (∑ j, q j) ^ 2))) (∑ j, q j) (P (∑ j, q j)) = 1 ∧
      ∑ i, cournotGenProfit P (fun i z => c i * z) q i = k * herfindahl (marketShare q) := by
  set Q := ∑ j, q j with hQdef
  have hd : HasDerivAt P (-(k / Q ^ 2)) Q := by
    have h1 := (hasDerivAt_inv hQ.ne').const_mul k
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by field_simp)
    filter_upwards [Ioi_mem_nhds hQ] with y hy
    rw [hPk y hy, div_eq_mul_inv]
  have hPQ : P Q = k / Q := hPk Q hQ
  have heps : TIO.Monopoly.elasticity (1 / (-(k / Q ^ 2))) Q (P Q) = 1 := by
    unfold TIO.Monopoly.elasticity
    rw [hPQ]
    field_simp
  obtain ⟨e1, e2, e3⟩ := eq_5_14 hq hQ hd (by rw [hPQ]; positivity)
  refine ⟨heps, ?_⟩
  rw [e1, e2, e3, heps, hPQ, ← hQdef]
  field_simp

/-- An instance of (5.15)'s hypotheses: with `P(Q) = 1/Q` and unit cost `1`, both firms producing
`1/4` is a Cournot equilibrium (profit `y/(y + 1/4) − y ≤ 1/4` for every `y ≥ 0`). -/
theorem eq_5_15_instance :
    IsCournotGenNE (fun x : ℝ => 1 / x) (fun (_ : Fin 2) z => 1 * z) (fun _ => (1 : ℝ) / 4) := by
  refine ⟨fun _ => by norm_num, fun j y hy => ?_⟩
  simp only [cournotGenProfit, sum_update_eq, Function.update_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key : y / (y + 1 / 4) ≤ 1 / 4 + y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y - 1 / 4)]
  norm_num
  rw [← div_eq_inv_mul]
  linarith

/-- **Exercise 5.6 (i)** (Tirole, p. 223). Under constant returns to scale and Cournot competition,
total industry profit over total industry revenue `pQ` is the Herfindahl index over the
elasticity: `Σ Πⁱ/(pQ) = R_H/ε` (`ε` the true elasticity, as in `eq_5_14`). -/
theorem exercise_5_6_i [DecidableEq ι] {P : ℝ → ℝ} {Pd : ℝ} {c q : ι → ℝ}
    (hq : IsCournotGenNE P (fun i z => c i * z) q) (hQ : 0 < ∑ j, q j)
    (hP : HasDerivAt P Pd (∑ j, q j)) (hPQ : P (∑ j, q j) ≠ 0) :
    (∑ i, cournotGenProfit P (fun i z => c i * z) q i) / (P (∑ j, q j) * ∑ j, q j) =
      herfindahl (marketShare q) / TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) := by
  obtain ⟨e1, e2, e3⟩ := eq_5_14 hq hQ hP hPQ
  rw [e1, e2, e3]
  have : P (∑ j, q j) * ∑ j, q j ≠ 0 := mul_ne_zero hPQ hQ.ne'
  field_simp

/-- **Exercise 5.6 (ii)** (Tirole, p. 223). Under Cournot competition (any differentiable costs),
the average Lerner index `Σᵢ αᵢLᵢ`, `Lᵢ = (p − Cᵢ')/p`, equals `R_H/ε` (`ε` the true
elasticity). Firms with zero output have zero share, so only producing firms' first-order
conditions are used. -/
theorem exercise_5_6_ii [DecidableEq ι] {P : ℝ → ℝ} {Pd : ℝ} {C : ι → ℝ → ℝ} {Cd q : ι → ℝ}
    (hq : IsCournotGenNE P C q) (hP : HasDerivAt P Pd (∑ j, q j))
    (hC : ∀ i, HasDerivAt (C i) (Cd i) (q i)) (hPQ : P (∑ j, q j) ≠ 0) :
    ∑ i, marketShare q i * ((P (∑ j, q j) - Cd i) / P (∑ j, q j)) =
      herfindahl (marketShare q) / TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) := by
  simp only [herfindahl, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hq.1 i).lt_or_eq with hi | hi
  · rw [ci_lerner hq hi hP (hC i) hPQ]
    field_simp
  · simp [marketShare, ← hi]

/-! ### Demsetz: asymmetric Bertrand competition (p. 223) -/

/-- **Claim** (Tirole, §5.5, p. 223), Demsetz's argument in the Bertrand model with constant
marginal costs `c₁ < c₂` (non-drastic case of Exercise 5.1, ties to the low-cost firm): the
lowest-cost firm charges the second-lowest cost `c₂` (the unique equilibrium in which firm 2
does not price below cost), takes the whole market (quantities `D(c₂)` and `0`, shares `(1, 0)`),
which gives the highest value of every index satisfying the Lorenz criterion (footnote 17), and
makes a positive profit; with symmetric firms (cost `c`, `D(c) > 0`) profits are zero
(`claim_5_1_c`). -/
theorem claim_5_5_h {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) {c : ℝ} (hDc : 0 < D c) :
    IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) c₂ c₂ ∧
      bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ ∧ bcTieProfit₂ D c₂ c₂ c₂ = 0 ∧
      marketShare ![D c₂, 0] = monoShares 0 ∧
      (∀ R : (n : ℕ) → (Fin n → ℝ) → ℝ, EJLorenz R → ∀ β : Fin 2 → ℝ, IsShares β →
        R 2 β ≤ R 2 (marketShare ![D c₂, 0])) ∧
      0 < bcTieProfit₁ D c₁ c₂ c₂ ∧ mbProfit D c c c = 0 := by
  obtain ⟨-, hne, hv1, hv2, -⟩ := exercise_5_1 hT h12 hD2 hpm hmono
  have hsh : marketShare ![D c₂, 0] = monoShares 0 := by
    funext i
    fin_cases i <;> simp [marketShare, monoShares, Fin.sum_univ_two, hD2.ne']
  refine ⟨(hne c₂ c₂ le_rfl).2 ⟨rfl, rfl⟩, hv1, hv2, hsh, fun R hR β hβ => ?_, ?_,
    (claim_5_1_c hT hDc).2.2⟩
  · rw [hsh]
    exact (footnote_5_17_b hR (by norm_num) hβ 0).2
  · rw [hv1]
    exact mul_pos (by linarith) hD2

/-! ### Exercise 5.7 (p. 223, answer pp. 235-236) -/

/-- With two firms, a share vector `(x', 1 − x')` majorizes `(x, 1 − x)` when
`1/2 ≤ x ≤ x' ≤ 1`. -/
theorem ci_two_majorizes {x x' : ℝ} (h0 : 1 / 2 ≤ x) (hxx : x ≤ x') (h1 : x' ≤ 1) :
    Majorizes (![x', 1 - x'] : Fin 2 → ℝ) ![x, 1 - x] := by
  have hcr : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → ∀ m,
      concRatio (![y, 1 - y] : Fin 2 → ℝ) m =
        (if 0 < m then y else 0) + (if 1 < m then 1 - y else 0) := by
    intro y hy0 hy1 m
    have hanti : Antitone (![y, 1 - y] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (simp at hij ⊢; try linarith)
    have hnn : ∀ i, 0 ≤ (![y, 1 - y] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> simp <;> linarith
    rw [concRatio_antitone hanti hnn, Finset.sum_filter, Fin.sum_univ_two]
    simp
  intro m
  rw [hcr x h0 (hxx.trans h1), hcr x' (h0.trans hxx) h1]
  split_ifs <;> linarith

/-- Market shares of two firms. -/
theorem ci_marketShare_two (x y : ℝ) :
    marketShare (![x, y] : Fin 2 → ℝ) = ![x / (x + y), y / (x + y)] := by
  funext i
  fin_cases i <;> simp [marketShare, Fin.sum_univ_two]

/-- **Exercise 5.7** (Tirole, p. 223; answer pp. 235-236). Linear demand `Q = 1 − p`, two firms with
constant marginal costs `c₁ = c − d`, `c₂ = c + d` (so `c₁ + c₂ = 2c`), `c < 1`, both firms
producing (`|d| < (1 − c)/3`). (i) The unique Cournot equilibrium is
`q₁ = (1 − c + 3d)/3`, `q₂ = (1 − c − 3d)/3`, with total output `2(1 − c)/3` independent of `d`;
the shares are `(1 − c ± 3d)/(2(1 − c))`. (ii) The Herfindahl index is
`1/2 + 9d²/(2(1 − c)²)` and industry profit is `(1/9)[18c₁(c₁ − 2c) + (2 − 4c + 20c²)]
= 2(1 − c)²/9 + 2d²`; both rise strictly as the firms become more asymmetric (`|d| < |d'|`).
(iii) For `0 ≤ d ≤ d'` (firm 1 the low-cost firm) the shares at `d'` majorize those at `d`, so
every index satisfying the Lorenz criterion is at least as high. -/
theorem exercise_5_7 {c d : ℝ} (hc : c < 1) (hd : |d| < (1 - c) / 3) :
    IsCourEqm (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z)
        ((1 - c + 3 * d) / 3) ((1 - c - 3 * d) / 3) ∧
      (∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z) q₁ q₂ →
        q₁ = (1 - c + 3 * d) / 3 ∧ q₂ = (1 - c - 3 * d) / 3) ∧
      (1 - c + 3 * d) / 3 + (1 - c - 3 * d) / 3 = 2 * (1 - c) / 3 ∧
      marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3] =
        ![(1 - c + 3 * d) / (2 * (1 - c)), (1 - c - 3 * d) / (2 * (1 - c))] ∧
      herfindahl (marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3]) =
        1 / 2 + 9 * d ^ 2 / (2 * (1 - c) ^ 2) ∧
      courIndustry (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z)
          ((1 - c + 3 * d) / 3) ((1 - c - 3 * d) / 3) =
        1 / 9 * (18 * (c - d) * ((c - d) - 2 * c) + (2 - 4 * c + 20 * c ^ 2)) ∧
      1 / 9 * (18 * (c - d) * ((c - d) - 2 * c) + (2 - 4 * c + 20 * c ^ 2)) =
        2 * (1 - c) ^ 2 / 9 + 2 * d ^ 2 := by
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨hdl, hdr⟩ := abs_lt.1 hd
  have e1 : 1 - 2 * (c - d) + (c + d) = 1 - c + 3 * d := by ring
  have e2 : 1 - 2 * (c + d) + (c - d) = 1 - c - 3 * d := by ring
  obtain ⟨hE, hU, hP1, hP2⟩ := claim_5_4_j (c₁ := c - d) (c₂ := c + d) (by linarith)
    (by linarith)
  rw [e1, e2] at hE hU hP1 hP2
  have hsh : marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3] =
      ![(1 - c + 3 * d) / (2 * (1 - c)), (1 - c - 3 * d) / (2 * (1 - c))] := by
    have hS : (1 - c + 3 * d) / 3 + (1 - c - 3 * d) / 3 = 2 * (1 - c) / 3 := by ring
    rw [ci_marketShare_two, hS]
    have e3 : (1 - c + 3 * d) / 3 / (2 * (1 - c) / 3) = (1 - c + 3 * d) / (2 * (1 - c)) := by
      field_simp
    have e4 : (1 - c - 3 * d) / 3 / (2 * (1 - c) / 3) = (1 - c - 3 * d) / (2 * (1 - c)) := by
      field_simp
    rw [e3, e4]
  refine ⟨hE, hU, by ring, hsh, ?_, ?_, by ring⟩
  · rw [hsh]
    simp only [herfindahl, Fin.sum_univ_two]
    simp
    field_simp
    ring
  · simp only [courIndustry]
    rw [hP1, hP2]
    ring

/-- **Exercise 5.7, comparative statics** (Tirole, p. 223): as the costs spread (`|d| < |d'|`,
both firms producing), the Herfindahl index and industry profit rise strictly; for
`0 ≤ d ≤ d'` every index satisfying the Lorenz criterion (footnote 17) rises weakly. -/
theorem exercise_5_7_spread {c d d' : ℝ} (hc : c < 1) (hdd : |d| < |d'|)
    (hd' : |d'| < (1 - c) / 3) :
    herfindahl (marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3]) <
        herfindahl (marketShare ![(1 - c + 3 * d') / 3, (1 - c - 3 * d') / 3]) ∧
      courIndustry (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z)
          ((1 - c + 3 * d) / 3) ((1 - c - 3 * d) / 3) <
        courIndustry (fun Q => 1 - Q) (fun z => (c - d') * z) (fun z => (c + d') * z)
          ((1 - c + 3 * d') / 3) ((1 - c - 3 * d') / 3) := by
  have h1c : 0 < 1 - c := by linarith
  have hd : |d| < (1 - c) / 3 := hdd.trans hd'
  obtain ⟨-, -, -, -, hH, hI, hI'⟩ := exercise_5_7 hc hd
  obtain ⟨-, -, -, -, hH', hI2, hI2'⟩ := exercise_5_7 hc hd'
  have hsq : d ^ 2 < d' ^ 2 := sq_lt_sq.2 hdd
  rw [hH, hH', hI, hI', hI2, hI2']
  refine ⟨?_, by linarith⟩
  have : 9 * d ^ 2 / (2 * (1 - c) ^ 2) < 9 * d' ^ 2 / (2 * (1 - c) ^ 2) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

/-- **Exercise 5.7, any Lorenz index** (Tirole, answer p. 236): with firm 1 the low-cost firm
(`0 ≤ d ≤ d'`, both producing), the shares at `d'` majorize those at `d`, so every concentration
index satisfying the Lorenz criterion (like the three in the text) is at least as high at `d'`. -/
theorem exercise_5_7_lorenz {c d d' : ℝ} (hc : c < 1) (hd : 0 ≤ d) (hdd : d ≤ d')
    (hd' : d' < (1 - c) / 3) {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hR : EJLorenz R) :
    R 2 (marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3]) ≤
      R 2 (marketShare ![(1 - c + 3 * d') / 3, (1 - c - 3 * d') / 3]) := by
  have h1c : 0 < 1 - c := by linarith
  have hsh := (exercise_5_7 hc (d := d) (by rw [abs_of_nonneg hd]; linarith)).2.2.2.1
  have hsh' := (exercise_5_7 hc (d := d') (by rw [abs_of_nonneg (hd.trans hdd)]; linarith)).2.2.2.1
  rw [hsh, hsh']
  have hv : ∀ y : ℝ, (![(1 - c + 3 * y) / (2 * (1 - c)), (1 - c - 3 * y) / (2 * (1 - c))] :
      Fin 2 → ℝ) = ![(1 - c + 3 * y) / (2 * (1 - c)), 1 - (1 - c + 3 * y) / (2 * (1 - c))] := by
    intro y
    funext i
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
  rw [hv d, hv d']
  have hsharesv : ∀ y : ℝ, 0 ≤ y → y < (1 - c) / 3 →
      IsShares (![(1 - c + 3 * y) / (2 * (1 - c)), 1 - (1 - c + 3 * y) / (2 * (1 - c))] :
        Fin 2 → ℝ) := by
    intro y hy0 hy1
    have hle : (1 - c + 3 * y) / (2 * (1 - c)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  refine hR 2 _ _ (hsharesv d' (hd.trans hdd) hd') (hsharesv d hd (hdd.trans_lt hd'))
    (ci_two_majorizes ?_ ?_ ?_)
  · rw [le_div_iff₀ (by positivity)]; linarith
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]; linarith

/-! ### Concentration and welfare (p. 223) -/

/-- Gross consumer surplus for the linear inverse demand `1 − x`: `∫₀^Q (1 − x) dx = Q − Q²/2`. -/
theorem ci_grossUtility_linear (Q : ℝ) :
    TIO.Monopoly.grossUtility (fun x => 1 - x) Q = Q - Q ^ 2 / 2 := by
  unfold TIO.Monopoly.grossUtility
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  simp

/-- **Claim** (Tirole, §5.5, p. 223): in the symmetric case the number of firms is positively
related to welfare under Cournot competition. In the symmetric linear model (`P = 1 − Q`, unit
cost `c < 1`, total output `n(1 − c)/(n + 1)` from `eq_5_11`), total surplus
`W(n) = ∫₀^Q (1 − x) dx − cQ = ((1 − c)²/2)(1 − 1/(n + 1)²)` strictly increases with `n`. -/
theorem claim_5_5_i {c : ℝ} (hc : c < 1) :
    (∀ n : ℕ, TIO.Monopoly.grossUtility (fun x => 1 - x) ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) -
        c * ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) =
        (1 - c) ^ 2 / 2 * (1 - 1 / ((n : ℝ) + 1) ^ 2)) ∧
      StrictMono (fun n : ℕ =>
        TIO.Monopoly.grossUtility (fun x => 1 - x) ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) -
          c * ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1)))) := by
  have hW : ∀ n : ℕ, TIO.Monopoly.grossUtility (fun x => 1 - x)
      ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) - c * ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) =
      (1 - c) ^ 2 / 2 * (1 - 1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [ci_grossUtility_linear]
    have : (0 : ℝ) < n + 1 := by positivity
    field_simp
    ring
  refine ⟨hW, fun m n hmn => ?_⟩
  simp only [hW]
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have h1c : 0 < (1 - c) ^ 2 / 2 := div_pos (pow_pos (by linarith) 2) two_pos
  have : 1 / ((n : ℝ) + 1) ^ 2 < 1 / ((m : ℝ) + 1) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact mul_lt_mul_of_pos_left (by linarith) h1c

/-! ### Exercise 5.8 (p. 223, answer p. 236), Dansby and Willig -/

/-- Aggregate surplus: consumer surplus plus industry profit, at outputs `q`. -/
noncomputable def ciWelfare (P : ℝ → ℝ) (C : ι → ℝ → ℝ) (q : ι → ℝ) : ℝ :=
  TIO.Monopoly.consumerSurplus P (∑ j, q j) + ∑ i, cournotGenProfit P C q i

/-- **Exercise 5.8 (i)** (Tirole, p. 223; answer p. 236). Aggregate surplus `W` (consumer surplus
plus industry profit) equals gross consumer surplus minus total cost, and when outputs move from
`qᵢ` to `qᵢ + t δqᵢ`, the first-order change is `δW = Σ (p − Cᵢ')δqᵢ`: the derivative of
`t ↦ W(q + t δq)` at `t = 0` (inverse demand continuous, costs differentiable at `qᵢ`). -/
theorem exercise_5_8_i {P : ℝ → ℝ} (hP : Continuous P) {C : ι → ℝ → ℝ} {Cd q δq : ι → ℝ}
    (hC : ∀ i, HasDerivAt (C i) (Cd i) (q i)) :
    (∀ r : ι → ℝ, ciWelfare P C r = TIO.Monopoly.grossUtility P (∑ j, r j) - ∑ i, C i (r i)) ∧
      HasDerivAt (fun t => ciWelfare P C (fun i => q i + t * δq i))
        (∑ i, (P (∑ j, q j) - Cd i) * δq i) 0 := by
  have hW : ∀ r : ι → ℝ, ciWelfare P C r =
      TIO.Monopoly.grossUtility P (∑ j, r j) - ∑ i, C i (r i) := by
    intro r
    simp only [ciWelfare, TIO.Monopoly.consumerSurplus, cournotGenProfit,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  refine ⟨hW, ?_⟩
  simp only [hW]
  have hlin : ∀ j, HasDerivAt (fun t : ℝ => q j + t * δq j) (δq j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δq j)).const_add (q j)
  have hin : HasDerivAt (fun t : ℝ => ∑ j, (q j + t * δq j)) (∑ j, δq j) 0 :=
    HasDerivAt.fun_sum fun j _ => hlin j
  have hout : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, P x) (P (∑ j, q j)) (∑ j, q j) :=
    intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable _ _)
      hP.aestronglyMeasurable.stronglyMeasurableAtFilter hP.continuousAt
  have hg := hout.comp_of_eq 0 hin (by simp)
  have hc : HasDerivAt (fun t : ℝ => ∑ i, C i (q i + t * δq i)) (∑ i, Cd i * δq i) 0 :=
    HasDerivAt.fun_sum fun i _ => (hC i).comp_of_eq 0 (hlin i) (by simp)
  refine (hg.sub hc).congr_deriv ?_
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Exercise 5.8 (ii)** (Tirole, p. 223; answer p. 236). At a Cournot equilibrium in which every
firm produces (`qᵢ > 0`), with `P'(Q) < 0` and `p = P(Q) > 0`, the largest first-order welfare
change `δW = Σ (p − Cᵢ')δqᵢ` over changes with `Σ (δqᵢ)² ≤ k` is `(p√k/ε)√R_H` (the true
elasticity `ε = −P/(P'Q)`), attained at `δq ∝ α`: the bound is proportional to the square root
of the Herfindahl index (Cauchy–Schwarz). -/
theorem exercise_5_8_ii [DecidableEq ι] [Nonempty ι] {P : ℝ → ℝ} {Pd : ℝ} {C : ι → ℝ → ℝ}
    {Cd q : ι → ℝ} (hq : IsCournotGenNE P C q) (hpos : ∀ i, 0 < q i)
    (hP : HasDerivAt P Pd (∑ j, q j)) (hC : ∀ i, HasDerivAt (C i) (Cd i) (q i)) (hPd : Pd < 0)
    (hPQ : 0 < P (∑ j, q j)) {k : ℝ} (hk : 0 ≤ k) :
    IsGreatest {w | ∃ δq : ι → ℝ, ∑ i, δq i ^ 2 ≤ k ∧ w = ∑ i, (P (∑ j, q j) - Cd i) * δq i}
      (P (∑ j, q j) * √k / TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) *
        √(herfindahl (marketShare q))) := by
  set Q := ∑ j, q j with hQdef
  set ε := TIO.Monopoly.elasticity (1 / Pd) Q (P Q) with hε
  set α := marketShare q with hα
  set H := herfindahl α with hH
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hεpos : 0 < ε := by
    simp only [hε, TIO.Monopoly.elasticity]
    have : 0 < -(1 / Pd) := by rw [neg_pos]; exact one_div_neg.2 hPd
    positivity
  set r := P Q / ε with hr
  have hrpos : 0 < r := div_pos hPQ hεpos
  have ha : ∀ i, P Q - Cd i = r * α i := fun i => by
    rw [ci_lerner hq (hpos i) hP (hC i) hPQ.ne', hr]
    ring
  have hαpos : ∀ i, 0 < α i := fun i => div_pos (hpos i) hQ
  have hHpos : 0 < H := Finset.sum_pos (fun i _ => by have := hαpos i; positivity)
    Finset.univ_nonempty
  have hsa : √(∑ i, (P Q - Cd i) ^ 2) = r * √H := by
    simp only [ha, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrpos.le]
    rfl
  have hgoal : P Q * √k / ε * √H = r * √H * √k := by rw [hr]; ring
  rw [hgoal]
  refine ⟨⟨fun i => √k * α i / √H, ?_, ?_⟩, ?_⟩
  · have hsH : √H ^ 2 = H := Real.sq_sqrt hHpos.le
    have hsk : √k ^ 2 = k := Real.sq_sqrt hk
    have hsH0 : 0 < √H := Real.sqrt_pos.2 hHpos
    have e : ∑ i, (√k * α i / √H) ^ 2 = k := by
      simp only [div_pow, mul_pow, hsH, hsk, ← Finset.sum_div, ← Finset.mul_sum]
      have hHs : ∑ i, α i ^ 2 = H := rfl
      rw [hHs]
      field_simp
    rw [e]
  · simp only [ha]
    have hsH0 : 0 < √H := Real.sqrt_pos.2 hHpos
    have e : ∑ i, r * α i * (√k * α i / √H) = r * √k / √H * H := by
      rw [hH, herfindahl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    have hsH : √H * √H = H := Real.mul_self_sqrt hHpos.le
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hsH0.ne']
    linear_combination (-(r * √k)) * hsH
  · rintro w ⟨δq, hδ, rfl⟩
    calc ∑ i, (P Q - Cd i) * δq i ≤ √(∑ i, (P Q - Cd i) ^ 2) * √(∑ i, δq i ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ r * √H * √k := by
          rw [hsa]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (by positivity)

end TIO.ShortRunPriceCompetition
