/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesParticipationConstraints.SpenceMirrlees
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Compactness.Compact

/-!
# Any finite number of types

Laffont and Martimort, pp. 97-98: the features of the three-type optimum "hold for any number of
types", and the remark on the monotone hazard rate property with `n` types. Types are `0, ..., N`,
with increasing marginal costs `θ i` (not necessarily equally spaced) and probabilities `ν i > 0`.

* `ManyTypeModel.claim_3_many_optimal_iff`: a menu is optimal among all menus with nonnegative
  outputs satisfying all incentive and participation constraints iff its rents are
  `∑_{j > i} (θ j - θ (j-1)) q j` and its outputs are nonincreasing and maximise the expected
  virtual surplus among nonincreasing outputs. `claim_3_many_exists`: such a menu exists and its
  outputs are unique.
* `claim_3_many_features`: no distortion for the most efficient type, a strict downward distortion
  for all others, whether or not there is bunching, no rent for the least efficient type, all local
  upward constraints bind.
* `claim_3_many_hazard`: under the monotone hazard rate property and equal spacing there is no
  bunching: every output solves its own first-order condition.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **p. 98** (Laffont-Martimort). A finite number of types `0, ..., N` with marginal costs
`θ 0 < ... < θ N` and probabilities `ν i > 0`. -/
structure ManyTypeModel where
  S : ℝ → ℝ
  S' : ℝ → ℝ
  N : ℕ
  θ : ℕ → ℝ
  ν : ℕ → ℝ
  conc : ConcaveFn S S'
  θ_lt : ∀ i < N, θ i < θ (i + 1)
  ν_pos : ∀ i ≤ N, 0 < ν i
  sum_eq : ∑ i ∈ Finset.range (N + 1), ν i = 1
  attain : ∃ b, 0 < b ∧ S' b < θ 0

namespace ManyTypeModel

variable (M : ManyTypeModel)

/-- `Pr(θ < θ i)`, the probability of the types more efficient than `i`. -/
def cum (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, M.ν k

/-- The cost difference between type `i` and the next more efficient type. -/
def step (i : ℕ) : ℝ := M.θ i - M.θ (i - 1)

/-- The virtual cost `θ i + Pr(θ < θ i)/Pr(θ = θ i) (θ i - θ (i-1))`. -/
noncomputable def virt (i : ℕ) : ℝ := M.θ i + M.cum i / M.ν i * M.step i

/-- The rent of type `i` when all local upward constraints and the participation constraint of the
least efficient type bind. -/
def rent (q : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.Ioc i M.N, M.step j * q j

/-- Nonnegative outputs, all incentive constraints, all participation constraints, for a direct
mechanism `m = (q, t)`. -/
def Feasible (m : (ℕ → ℝ) × (ℕ → ℝ)) : Prop :=
  (∀ i ≤ M.N, 0 ≤ m.1 i) ∧
    (∀ i ≤ M.N, ∀ j ≤ M.N, m.2 j - M.θ i * m.1 j ≤ m.2 i - M.θ i * m.1 i) ∧
      ∀ i ≤ M.N, 0 ≤ m.2 i - M.θ i * m.1 i

/-- The principal's expected payoff. -/
def payoff (m : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (M.N + 1), M.ν i * (M.S (m.1 i) - m.2 i)

/-- Admissible output profiles: nonnegative and nonincreasing. -/
def Adm (q : ℕ → ℝ) : Prop := (∀ i ≤ M.N, 0 ≤ q i) ∧ ∀ i j, i ≤ j → j ≤ M.N → q j ≤ q i

/-- The expected virtual surplus of an output profile. -/
noncomputable def value (q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M.N + 1), M.ν i * (M.S (q i) - M.virt i * q i)

variable {M}

theorem mem_range {i : ℕ} : i ∈ Finset.range (M.N + 1) ↔ i ≤ M.N := by
  rw [Finset.mem_range]; omega

theorem θ_strict {i j : ℕ} (hij : i < j) (hj : j ≤ M.N) : M.θ i < M.θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact M.θ_lt i hj
  | succ j hij ih => exact (ih (Nat.le_of_succ_le hj)).trans (M.θ_lt j hj)

theorem θ_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.N) : M.θ i ≤ M.θ j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (θ_strict h hj).le
  · exact le_rfl

theorem step_pos {i : ℕ} (h0 : 0 < i) (hi : i ≤ M.N) : 0 < M.step i :=
  sub_pos.2 (θ_strict (by omega) hi)

theorem cum_pos {i : ℕ} (h0 : 0 < i) (hi : i ≤ M.N) : 0 < M.cum i :=
  Finset.sum_pos (fun k hk => M.ν_pos k (by rw [Finset.mem_range] at hk; omega))
    ⟨0, Finset.mem_range.2 h0⟩

theorem cum_zero : M.cum 0 = 0 := Finset.sum_range_zero _

theorem virt_zero : M.virt 0 = M.θ 0 := by simp [virt, cum_zero]

theorem θ_lt_virt {i : ℕ} (h0 : 0 < i) (hi : i ≤ M.N) : M.θ i < M.virt i := by
  have := mul_pos (div_pos (cum_pos h0 hi) (M.ν_pos i hi)) (step_pos h0 hi)
  unfold virt; linarith

theorem θ_le_virt {i : ℕ} (hi : i ≤ M.N) : M.θ i ≤ M.virt i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact virt_zero.ge
  · exact (θ_lt_virt h hi).le

theorem attain_of_le {c : ℝ} (hc : M.θ 0 ≤ c) : ∃ b, 0 < b ∧ M.S' b < c :=
  M.attain.imp fun _ h => ⟨h.1, h.2.trans_le hc⟩

theorem rent_succ {q : ℕ → ℝ} {i : ℕ} (hi : i < M.N) :
    M.rent q i = M.rent q (i + 1) + M.step (i + 1) * q (i + 1) := by
  unfold rent
  rw [← Finset.sum_Ioc_consecutive _ i.le_succ hi, Nat.Ioc_succ_singleton, Finset.sum_singleton]
  ring

theorem rent_last {q : ℕ → ℝ} : M.rent q M.N = 0 := by simp [rent]

/-- Exchanging the order of summation: the expected rent is the sum of `Pr(θ < θ j)` times the
marginal rents. -/
theorem expected_rent (q : ℕ → ℝ) : ∑ i ∈ Finset.range (M.N + 1), M.ν i * M.rent q i =
    ∑ j ∈ Finset.range (M.N + 1), M.cum j * (M.step j * q j) := by
  simp only [rent, cum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm' fun i j => ?_
  simp only [Finset.mem_range, Finset.mem_Ioc]
  omega

/-- In a feasible menu rents are at least `rent`. -/
theorem rent_le {m : (ℕ → ℝ) × (ℕ → ℝ)} (h : M.Feasible m) {i : ℕ} (hi : i ≤ M.N) :
    M.rent m.1 i ≤ m.2 i - M.θ i * m.1 i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  induction k generalizing i with
  | zero => obtain rfl : i = M.N := by omega
            rw [rent_last]; exact h.2.2 _ le_rfl
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have h2 := h.2.1 i hi (i + 1) (by omega)
    rw [rent_succ (by omega)]
    have e : M.step (i + 1) = M.θ (i + 1) - M.θ i := rfl
    rw [e]; linarith

/-- The payoff of a feasible menu is at most the expected virtual surplus of its outputs, with
equality only if all rents are the minimal ones. -/
theorem payoff_le {m : (ℕ → ℝ) × (ℕ → ℝ)} (h : M.Feasible m) : M.payoff m ≤ M.value m.1 ∧
    (M.value m.1 ≤ M.payoff m → ∀ i ≤ M.N, m.2 i - M.θ i * m.1 i = M.rent m.1 i) := by
  have e : M.value m.1 - M.payoff m =
      ∑ i ∈ Finset.range (M.N + 1), M.ν i * (m.2 i - M.θ i * m.1 i - M.rent m.1 i) := by
    have h1 : ∑ i ∈ Finset.range (M.N + 1), M.ν i * (m.2 i - M.θ i * m.1 i - M.rent m.1 i) =
        ∑ i ∈ Finset.range (M.N + 1), M.ν i * (m.2 i - M.θ i * m.1 i) -
          ∑ i ∈ Finset.range (M.N + 1), M.ν i * M.rent m.1 i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, expected_rent, value, payoff, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (M.ν_pos i (mem_range.1 hi)).ne'
    unfold virt; field_simp; ring
  have hn : ∀ i ∈ Finset.range (M.N + 1),
      0 ≤ M.ν i * (m.2 i - M.θ i * m.1 i - M.rent m.1 i) := fun i hi =>
    mul_nonneg (M.ν_pos i (mem_range.1 hi)).le (sub_nonneg.2 (rent_le h (mem_range.1 hi)))
  have hs := Finset.sum_nonneg hn
  refine ⟨by linarith, fun he i hi => ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (by linarith) i (mem_range.2 hi)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (M.ν_pos i hi).ne')

/-- Outputs of a feasible menu are admissible. -/
theorem adm_of_feasible {m : (ℕ → ℝ) × (ℕ → ℝ)} (h : M.Feasible m) : M.Adm m.1 :=
  ⟨h.1, (claim_3_finite_local_global (linear_crosses fun _ _ hij hj => θ_strict hij hj)
    (fun _ _ _ _ _ hxy => sub_lt_sub_right hxy _) m.1 m.2).2 h.2.1⟩

variable (M) in
/-- The menu with outputs `q` and minimal rents. -/
def menu (q : ℕ → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) := (q, fun i => M.θ i * q i + M.rent q i)

theorem rent_nonneg {q : ℕ → ℝ} (hq : M.Adm q) (i : ℕ) : 0 ≤ M.rent q i :=
  Finset.sum_nonneg fun j hj => by
    rw [Finset.mem_Ioc] at hj
    exact mul_nonneg (step_pos (by omega) hj.2).le (hq.1 j hj.2)

/-- Every admissible output profile is implementable with the minimal rents. -/
theorem menu_feasible {q : ℕ → ℝ} (hq : M.Adm q) :
    M.Feasible (M.menu q) ∧ M.payoff (M.menu q) = M.value q := by
  have hf : M.Feasible (M.menu q) := by
    refine ⟨hq.1, (claim_3_finite_local_global (linear_crosses fun _ _ hij hj => θ_strict hij hj)
      (fun _ _ _ _ _ hxy => sub_lt_sub_right hxy _) _ _).1.2 fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := rent_succ (q := q) hi
      have h2 : M.step (i + 1) = M.θ (i + 1) - M.θ i := rfl
      have h3 := mul_nonneg (step_pos i.succ_pos hi).le (sub_nonneg.2 (hq.2 i (i + 1) i.le_succ hi))
      rw [h2] at h1 h3
      simp only [menu]
      constructor <;> linarith
    · simp only [menu]
      have := rent_nonneg hq i
      linarith
  refine ⟨hf, le_antisymm (payoff_le hf).1 ?_⟩
  have h1 : M.payoff (M.menu q) = ∑ i ∈ Finset.range (M.N + 1),
      M.ν i * (M.S (q i) - M.θ i * q i) - ∑ i ∈ Finset.range (M.N + 1), M.ν i * M.rent q i := by
    rw [payoff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [menu]; ring
  rw [h1, expected_rent, value, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i hi => ?_).le
  have := (M.ν_pos i (mem_range.1 hi)).ne'
  unfold virt; field_simp; ring

/-- **The optimal contract with any number of types** (Laffont-Martimort, pp. 97-98). A menu is
optimal among all feasible menus iff it is feasible, its outputs maximise the expected virtual
surplus over the nonincreasing profiles, and every type gets exactly the rent
`∑_{j > i} (θ j - θ (j-1)) q j`. -/
theorem claim_3_many_optimal_iff {m : (ℕ → ℝ) × (ℕ → ℝ)} :
    IsBest M.Feasible M.payoff m ↔ IsBest M.Adm M.value m.1 ∧
      ∀ i ≤ M.N, m.2 i - M.θ i * m.1 i = M.rent m.1 i := by
  constructor
  · intro h
    have ha := adm_of_feasible h.1
    have h1 := h.2 _ (menu_feasible ha).1
    rw [(menu_feasible ha).2] at h1
    refine ⟨⟨ha, fun q hq => ?_⟩, (payoff_le h.1).2 h1⟩
    have h2 := h.2 _ (menu_feasible hq).1
    rw [(menu_feasible hq).2] at h2
    exact h2.trans (payoff_le h.1).1
  · rintro ⟨h1, h2⟩
    have hf := menu_feasible h1.1
    have e : ∀ i ≤ M.N, m.2 i = (M.menu m.1).2 i := fun i hi => by
      simp only [menu]; linarith [h2 i hi]
    have hm : M.Feasible m := by
      refine ⟨h1.1.1, fun i hi j hj => ?_, fun i hi => ?_⟩
      · rw [e i hi, e j hj]; exact hf.1.2.1 i hi j hj
      · rw [e i hi]; exact hf.1.2.2 i hi
    have hp : M.payoff m = M.value m.1 := by
      rw [← hf.2]
      exact Finset.sum_congr rfl fun i hi => by rw [e i (mem_range.1 hi)]; rfl
    refine ⟨hm, fun m' hm' => ?_⟩
    rw [hp]
    exact (payoff_le hm').1.trans (h1.2 _ (adm_of_feasible hm'))

/-- Capping the outputs of the types `≥ i₀` at the output for a cost `c` below all their virtual
costs keeps the profile admissible and does not reduce the expected virtual surplus; it increases
it strictly if the cap is binding for some type. -/
theorem cap_value {q : ℕ → ℝ} (hq : M.Adm q) {i₀ : ℕ} {c L : ℝ}
    (hL : OutputMax (fun x => M.S x - c * x) L)
    (hc : ∀ j, i₀ ≤ j → j ≤ M.N → c ≤ M.virt j) :
    ∃ q', M.Adm q' ∧ (∀ j, i₀ ≤ j → q' j ≤ L) ∧ M.value q ≤ M.value q' ∧
      (∀ j, i₀ ≤ j → j ≤ M.N → L < q j → M.value q < M.value q') := by
  classical
  refine ⟨fun j => if i₀ ≤ j then min (q j) L else q j, ⟨fun i hi => ?_, fun i j hij hj => ?_⟩,
    fun j hj => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_min (hq.1 i hi) hL.1
    · exact hq.1 i hi
  · have h1 := hq.2 i j hij hj
    dsimp only
    split_ifs with h2 h3 h3
    · exact min_le_min_right _ h1
    · exact (min_le_left _ _).trans h1
    · omega
    · exact h1
  · simp only [hj, ite_true]; exact min_le_right _ _
  · have term : ∀ j ≤ M.N, M.ν j * (M.S (q j) - M.virt j * q j) ≤
        M.ν j * (M.S (if i₀ ≤ j then min (q j) L else q j) -
          M.virt j * (if i₀ ≤ j then min (q j) L else q j)) ∧
        (i₀ ≤ j → L < q j → M.ν j * (M.S (q j) - M.virt j * q j) <
          M.ν j * (M.S (if i₀ ≤ j then min (q j) L else q j) -
            M.virt j * (if i₀ ≤ j then min (q j) L else q j))) := by
      intro j hj
      by_cases h : i₀ ≤ j
      · simp only [h, ite_true]
        rcases le_or_gt (q j) L with h1 | h1
        · rw [min_eq_left h1]; exact ⟨le_rfl, fun _ h2 => absurd h2 (not_lt.2 h1)⟩
        · rw [min_eq_right h1.le]
          have h2 := conc_strict M.conc hL (hq.1 j hj) h1.ne'
          have h3 := mul_nonneg (sub_nonneg.2 (hc j h hj)) (sub_pos.2 h1).le
          have h4 : M.S (q j) - M.virt j * q j < M.S L - M.virt j * L := by linarith
          have h5 := mul_lt_mul_of_pos_left h4 (M.ν_pos j hj)
          exact ⟨h5.le, fun _ _ => h5⟩
      · simp only [h, ite_false]; exact ⟨le_rfl, fun h2 => h2.elim⟩
    refine ⟨Finset.sum_le_sum fun j hj => (term j (mem_range.1 hj)).1, fun j h1 h2 h3 => ?_⟩
    exact Finset.sum_lt_sum (fun j hj => (term j (mem_range.1 hj)).1)
      ⟨j, mem_range.2 h2, (term j h2).2 h1 h3⟩

/-- **Existence and uniqueness with any number of types**: there is an optimal menu, and any two
optimal menus have the same outputs and transfers for all types. -/
theorem claim_3_many_exists : (∃ m, IsBest M.Feasible M.payoff m) ∧
    ∀ m m', IsBest M.Feasible M.payoff m → IsBest M.Feasible M.payoff m' →
      ∀ i ≤ M.N, m.1 i = m'.1 i ∧ m.2 i = m'.2 i := by
  have hL := conc_spec M.conc M.attain
  constructor
  · set L := output M.S (M.θ 0)
    let K : Set (ℕ → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 L) ∩
      {q | ∀ i j, i ≤ j → j ≤ M.N → q j ≤ q i}
    have hK : IsCompact K := by
      refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (continuous_apply j) (continuous_apply i)
    have hne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hL.1⟩, fun _ _ _ _ => le_rfl⟩
    have hcont : ContinuousOn M.value K := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
      · exact M.conc.cont.comp (continuous_apply i).continuousOn fun q hq =>
          (hq.1 i (Set.mem_univ i)).1
      · exact (continuous_const.mul (continuous_apply i)).continuousOn
    obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hcont
    have hqa : M.Adm q := ⟨fun i _ => (hq.1 i (Set.mem_univ i)).1, hq.2⟩
    refine ⟨M.menu q, claim_3_many_optimal_iff.2 ⟨⟨hqa, fun p hp => ?_⟩, fun i _ => ?_⟩⟩
    · obtain ⟨p', hp', h1, h2, -⟩ := cap_value (i₀ := 0) hp hL fun j _ hj =>
        (θ_mono j.zero_le hj).trans (θ_le_virt hj)
      refine h2.trans ?_
      classical
      have e : M.value p' = M.value fun i => if i ≤ M.N then p' i else 0 :=
        Finset.sum_congr rfl fun i hi => by simp only [mem_range.1 hi, ite_true]
      rw [e]
      refine hmax ⟨fun i _ => ?_, fun i j hij hj => ?_⟩
      · dsimp only; split_ifs with h
        · exact ⟨hp'.1 i h, h1 i i.zero_le⟩
        · exact ⟨le_rfl, hL.1⟩
      · simp only [hj, hij.trans hj, ite_true]; exact hp'.2 i j hij hj
    · simp only [menu]; ring
  · intro m m' hm hm'
    obtain ⟨⟨a1, a2⟩, a3⟩ := claim_3_many_optimal_iff.1 hm
    obtain ⟨⟨b1, b2⟩, b3⟩ := claim_3_many_optimal_iff.1 hm'
    have hq : ∀ i ≤ M.N, m.1 i = m'.1 i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k, hk, hne⟩ := hcon
      have hadm : M.Adm fun i => 1 / 2 * m.1 i + 1 / 2 * m'.1 i :=
        ⟨fun i hi => by linarith [a1.1 i hi, b1.1 i hi],
          fun i j hij hj => by linarith [a1.2 i j hij hj, b1.2 i j hij hj]⟩
      have hs := M.conc.strictConcaveOn
      have term : ∀ i ≤ M.N, 1 / 2 * (M.ν i * (M.S (m.1 i) - M.virt i * m.1 i)) +
          1 / 2 * (M.ν i * (M.S (m'.1 i) - M.virt i * m'.1 i)) ≤
          M.ν i * (M.S (1 / 2 * m.1 i + 1 / 2 * m'.1 i) -
            M.virt i * (1 / 2 * m.1 i + 1 / 2 * m'.1 i)) := by
        intro i hi
        have h1 := hs.concaveOn.2 (a1.1 i hi) (b1.1 i hi) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (M.ν_pos i hi).le
        linarith
      have strict : 1 / 2 * (M.ν k * (M.S (m.1 k) - M.virt k * m.1 k)) +
          1 / 2 * (M.ν k * (M.S (m'.1 k) - M.virt k * m'.1 k)) <
          M.ν k * (M.S (1 / 2 * m.1 k + 1 / 2 * m'.1 k) -
            M.virt k * (1 / 2 * m.1 k + 1 / 2 * m'.1 k)) := by
        have h1 := hs.2 (a1.1 k hk) (b1.1 k hk) hne (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h1
        have h2 := mul_lt_mul_of_pos_left h1 (M.ν_pos k hk)
        linarith
      have hsum := Finset.sum_lt_sum (fun i hi => term i (mem_range.1 hi))
        ⟨k, mem_range.2 hk, strict⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have h1 := a2 _ hadm
      have h2 := b2 _ a1
      have h3 := a2 _ b1
      unfold value at h1 h2 h3
      linarith
    refine fun i hi => ⟨hq i hi, ?_⟩
    have h1 := a3 i hi
    have h2 := b3 i hi
    have h3 : M.rent m.1 i = M.rent m'.1 i := Finset.sum_congr rfl fun j hj => by
      rw [hq j (Finset.mem_Ioc.1 hj).2]
    rw [hq i hi] at h1
    linarith

/-- **"These features hold for any number of types"** (Laffont-Martimort, p. 97). At every optimal
menu, with or without bunching: the most efficient type produces his first-best output; every
other type produces strictly less than his first-best output, if that is positive; every local
upward incentive constraint binds; and only the least efficient type gets no rent for sure. -/
theorem claim_3_many_features {m : (ℕ → ℝ) × (ℕ → ℝ)} (hm : IsBest M.Feasible M.payoff m) :
    m.1 0 = output M.S (M.θ 0) ∧
    (∀ i, 0 < i → i ≤ M.N → 0 < output M.S (M.θ i) → m.1 i < output M.S (M.θ i)) ∧
    (∀ i < M.N, m.2 i - M.θ i * m.1 i =
      (m.2 (i + 1) - M.θ (i + 1) * m.1 (i + 1)) + (M.θ (i + 1) - M.θ i) * m.1 (i + 1)) ∧
    m.2 M.N - M.θ M.N * m.1 M.N = 0 := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := claim_3_many_optimal_iff.1 hm
  have hL := conc_spec M.conc M.attain
  have cap : ∀ i₀ ≤ M.N, ∀ c L, OutputMax (fun x => M.S x - c * x) L →
      (∀ j, i₀ ≤ j → j ≤ M.N → c ≤ M.virt j) → m.1 i₀ ≤ L := by
    intro i₀ hi c L hL hc
    by_contra hlt
    obtain ⟨q', hq', -, -, h2⟩ := cap_value a1 hL hc
    exact absurd (a2 q' hq') (not_le.2 (h2 i₀ le_rfl hi (not_le.1 hlt)))
  refine ⟨?_, fun i h0 hi hpos => ?_, fun i hi => ?_, ?_⟩
  · refine le_antisymm (cap 0 (Nat.zero_le _) _ _ hL fun j _ hj =>
      (θ_mono j.zero_le hj).trans (θ_le_virt hj)) ?_
    by_contra hlt
    rw [not_le] at hlt
    classical
    have hadm : M.Adm fun i => if i = 0 then output M.S (M.θ 0) else m.1 i := by
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
      · dsimp only; split_ifs
        · exact hL.1
        · exact a1.1 i hi
      · dsimp only; split_ifs with h1 h2 h2
        · exact le_rfl
        · omega
        · exact (a1.2 0 j j.zero_le hj).trans hlt.le
        · exact a1.2 i j hij hj
    refine absurd (a2 _ hadm) (not_le.2 ?_)
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨0, mem_range.2 (Nat.zero_le _), ?_⟩
    · by_cases h : j = 0
      · subst h; simp only [ite_true, virt_zero]
        exact mul_le_mul_of_nonneg_left (hL.2 _ (a1.1 0 (Nat.zero_le _)))
          (M.ν_pos 0 (Nat.zero_le _)).le
      · simp only [h, ite_false]; exact le_rfl
    · simp only [ite_true, virt_zero]
      exact mul_lt_mul_of_pos_left (conc_strict M.conc hL (a1.1 0 (Nat.zero_le _)) hlt.ne)
        (M.ν_pos 0 (Nat.zero_le _))
  · have hθ := θ_mono i.zero_le hi
    have hs := conc_spec M.conc (attain_of_le hθ)
    obtain ⟨c, hc1, hc2⟩ : ∃ c, M.θ i < c ∧ ∀ j, i ≤ j → j ≤ M.N → c ≤ M.virt j := by
      rcases hi.lt_or_eq with hlt | heq
      · refine ⟨min (M.virt i) (M.θ (i + 1)), lt_min (θ_lt_virt h0 hi) (M.θ_lt i hlt),
          fun j hij hj => ?_⟩
        rcases hij.lt_or_eq with h | rfl
        · exact (min_le_right _ _).trans ((θ_mono h hj).trans (θ_le_virt hj))
        · exact min_le_left _ _
      · refine ⟨M.virt i, θ_lt_virt h0 hi, fun j hij hj => ?_⟩
        obtain rfl : j = i := by omega
        exact le_rfl
    have hsc := conc_spec M.conc (attain_of_le (hθ.trans hc1.le))
    exact (cap i hi c _ hsc hc2).trans_lt (conc_strictAnti M.conc hc1 hs hsc hpos)
  · rw [a3 i hi.le, a3 (i + 1) hi, rent_succ hi]; rfl
  · rw [a3 _ le_rfl, rent_last]

/-- If the virtual costs are nondecreasing in the type, the optimal output of each type is the
output for his own virtual cost. -/
theorem many_separate (hv : ∀ i j, i ≤ j → j ≤ M.N → M.virt i ≤ M.virt j)
    {m : (ℕ → ℝ) × (ℕ → ℝ)} (hm : IsBest M.Feasible M.payoff m) :
    ∀ i ≤ M.N, m.1 i = output M.S (M.virt i) := by
  obtain ⟨⟨a1, a2⟩, -⟩ := claim_3_many_optimal_iff.1 hm
  have hs : ∀ i ≤ M.N, StrictMax (fun x => M.S x - M.virt i * x) (output M.S (M.virt i)) :=
    fun i hi => conc_strictMax M.conc
      (attain_of_le ((θ_mono i.zero_le hi).trans (θ_le_virt hi)))
  have hadm : M.Adm fun i => output M.S (M.virt i) :=
    ⟨fun i hi => (hs i hi).1, fun i j hij hj => conc_anti M.conc (hv i j hij hj)
      (conc_spec M.conc (attain_of_le ((θ_mono i.zero_le (hij.trans hj)).trans
        (θ_le_virt (hij.trans hj)))))
      (conc_spec M.conc (attain_of_le ((θ_mono j.zero_le hj).trans (θ_le_virt hj))))⟩
  intro i hi
  by_contra hne
  refine absurd (a2 _ hadm) (not_le.2 ?_)
  exact Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left
      ((hs j (mem_range.1 hj)).le (a1.1 j (mem_range.1 hj))) (M.ν_pos j (mem_range.1 hj)).le)
    ⟨i, mem_range.2 hi, mul_lt_mul_of_pos_left ((hs i hi).2 _ (a1.1 i hi) hne) (M.ν_pos i hi)⟩

variable (M) in
/-- **Remark, p. 98** (Laffont-Martimort). The monotone hazard rate property with `n` types:
`Pr(θ < θ i)/Pr(θ = θ i)` is increasing in `i`. -/
def MonotoneHazard : Prop := ∀ i < M.N, M.cum i / M.ν i < M.cum (i + 1) / M.ν (i + 1)

/-- **p. 98** (Laffont-Martimort). With equally spaced types and the monotone hazard rate property
the virtual costs are ranked as the true costs, every type produces the output for his own virtual
cost, and there is no bunching: outputs are strictly decreasing where positive. -/
theorem claim_3_many_hazard (hM : M.MonotoneHazard) {d : ℝ}
    (hd : ∀ i < M.N, M.θ (i + 1) - M.θ i = d) {m : (ℕ → ℝ) × (ℕ → ℝ)}
    (hm : IsBest M.Feasible M.payoff m) :
    (∀ i < M.N, M.virt i < M.virt (i + 1)) ∧
    (∀ i ≤ M.N, m.1 i = output M.S (M.virt i) ∧ (0 < m.1 i → M.S' (m.1 i) = M.virt i)) ∧
    ∀ i < M.N, 0 < m.1 i → m.1 (i + 1) < m.1 i := by
  have h1 : ∀ i < M.N, M.virt i < M.virt (i + 1) := by
    intro i hi
    have hθ := M.θ_lt i hi
    have hs : M.step (i + 1) = d := hd i hi
    have hd0 : 0 < d := by rw [← hd i hi]; exact sub_pos.2 hθ
    have hs' : M.cum i / M.ν i * M.step i = M.cum i / M.ν i * d := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp [cum_zero]
      · congr 1
        have := hd (i - 1) (by omega)
        rwa [Nat.sub_add_cancel h0] at this
    have := mul_lt_mul_of_pos_right (hM i hi) hd0
    unfold virt; rw [hs, hs']; linarith
  have h2 : ∀ i j, i ≤ j → j ≤ M.N → M.virt i ≤ M.virt j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (h1 j hj).le
  have h3 := many_separate h2 hm
  have hsp : ∀ i ≤ M.N, OutputMax (fun x => M.S x - M.virt i * x) (output M.S (M.virt i)) :=
    fun i hi => conc_spec M.conc (attain_of_le ((θ_mono i.zero_le hi).trans (θ_le_virt hi)))
  refine ⟨h1, fun i hi => ⟨h3 i hi, fun h0 => ?_⟩, fun i hi h0 => ?_⟩
  · refine (conc_iff_foc M.conc h0).1 ?_
    rw [h3 i hi]; exact hsp i hi
  · rw [h3 i hi.le] at h0 ⊢
    rw [h3 (i + 1) hi]
    exact conc_strictAnti M.conc (h1 i hi) (hsp i hi.le) (hsp (i + 1) hi) h0

/-- Instance: four equally likely types with costs 1, 2, 3, 4 and `S(q) = 2√q`; the monotone hazard
rate property holds. -/
noncomputable def sqrtMany : ManyTypeModel :=
  ⟨fun q => 2 * √q, fun q => 1 / √q, 3, fun i => i + 1, fun _ => 1 / 4, sqrtSurplus.1.concaveFn,
    fun i _ => by push_cast; linarith, fun _ _ => by norm_num, by norm_num,
    sqrtSurplus.2.2.exists_lt (by norm_num)⟩

theorem sqrtMany_hazard : sqrtMany.MonotoneHazard ∧
    ∀ i < sqrtMany.N, sqrtMany.θ (i + 1) - sqrtMany.θ i = 1 := by
  constructor
  · intro i _
    simp only [cum, sqrtMany, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    linarith
  · intro i _
    simp only [sqrtMany]; push_cast; ring

end ManyTypeModel

end Incentives.ParticipationConstraints
