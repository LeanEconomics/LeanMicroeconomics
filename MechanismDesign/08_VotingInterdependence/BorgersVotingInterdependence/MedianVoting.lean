/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.SinglePeakedDomain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Fin.Basic

/-!
# The median voting mechanism and other rules on the single-peaked domain

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 8.6 (p. 150) and Problem
8.6(d) (p. 154).

* `medianOf p`: the median of finitely many positions, a position `p h` with at least half of the
  positions on each side; for an odd number it is given by `le_medianOf_iff`.
* `medianRule`: the median of the agents' best alternatives. `phantomMedian ph`: the median of the
  agents' best alternatives and the fixed positions `ph`, the votes of "phantom" agents. The book
  uses no phantom if the number of agents is odd and one if it is even.
* `claim_8_3_median_range`: the median as a function of one agent's position is that position,
  cut off below and above by two order statistics of the other positions.
* `proposition_8_6_odd`, `proposition_8_6_even`, `proposition_8_6`: with at least two agents these
  rules are dominant strategy incentive-compatible, have range `A` and are not dictatorial.
  `proposition_8_6_one_agent_printed_false`: with one agent every such mechanism is dictatorial.
* `claim_8_3_proposition_8_5_fails`: Proposition 8.5 does not hold on the single-peaked domain.
* `problem_8_d_phantoms`: the same for any number of phantoms (range `A` if there are fewer
  phantoms than agents). `problem_8_d`: a rule that treats two agents differently and is not the
  median rule for any phantoms.
-/

namespace Borgers.VotingInterdependence

variable {I J P A : Type*} [LinearOrder A]

/-- The number of positions at or above `x`. -/
def countAbove [Fintype J] (p : J → A) (x : A) : ℕ := (Finset.univ.filter fun j => x ≤ p j).card

/-- The median of finitely many positions: the position of a median agent (MWG, Definition
21.D.5). It is unique if the number of positions is odd. -/
noncomputable def medianOf [Fintype J] [Nonempty J] (p : J → A) : A :=
  p (MWG.SocialChoice.median_exists p).choose

/-- For an odd number of positions, `x` is at most the median exactly if more than half of the
positions are at or above `x`. -/
theorem le_medianOf_iff [Fintype J] [Nonempty J] (hJ : Odd (Fintype.card J)) (p : J → A) (x : A) :
    x ≤ medianOf p ↔ Fintype.card J < 2 * countAbove p x := by
  obtain ⟨h1, h2⟩ := (MWG.SocialChoice.median_exists p).choose_spec
  change _ ≤ 2 * (Finset.univ.filter fun i => medianOf p ≤ p i).card at h1
  change _ ≤ 2 * (Finset.univ.filter fun i => p i ≤ medianOf p).card at h2
  obtain ⟨q, hq⟩ := hJ
  constructor
  · intro hx
    have h3 : (Finset.univ.filter fun i => medianOf p ≤ p i).card ≤ countAbove p x :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hx.trans hi)
    omega
  · intro h
    by_contra hx
    have hd : Disjoint (Finset.univ.filter fun i => x ≤ p i)
        (Finset.univ.filter fun i => p i ≤ medianOf p) := by
      rw [Finset.disjoint_filter]
      exact fun i _ hi hi' => hx (hi.trans hi')
    have h3 := Finset.card_le_univ ((Finset.univ.filter fun i => x ≤ p i).disjUnion _ hd)
    rw [Finset.card_disjUnion] at h3
    unfold countAbove at h
    omega

/-- The count after one position is changed. -/
theorem countAbove_update [Fintype J] [DecidableEq J] (p : J → A) (j : J) (k x : A) :
    countAbove (Function.update p j k) x =
      ((Finset.univ.erase j).filter fun i => x ≤ p i).card + if x ≤ k then 1 else 0 := by
  unfold countAbove
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The median lies between any position and the median after a change of that position. -/
theorem median_between [Fintype J] [Nonempty J] [DecidableEq J] (hJ : Odd (Fintype.card J))
    (p : J → A) (j : J) (k : A) :
    (p j ≤ medianOf p ∧ medianOf p ≤ medianOf (Function.update p j k)) ∨
      (medianOf (Function.update p j k) ≤ medianOf p ∧ medianOf p ≤ p j) := by
  have key : ∀ x, countAbove p x =
      ((Finset.univ.erase j).filter fun i => x ≤ p i).card + if x ≤ p j then 1 else 0 := by
    intro x
    conv_lhs => rw [← Function.update_eq_self j p]
    exact countAbove_update p j (p j) x
  rcases lt_or_ge (medianOf p) (p j) with h | h
  · refine Or.inr ⟨?_, h.le⟩
    by_contra hc
    -- a point above the median that is counted for `j` and is below the new median
    have h1 : min (p j) (medianOf (Function.update p j k)) ≤ medianOf (Function.update p j k) :=
      min_le_right _ _
    rw [le_medianOf_iff hJ, countAbove_update] at h1
    have h2 : min (p j) (medianOf (Function.update p j k)) ≤ medianOf p := by
      rw [le_medianOf_iff hJ, key]
      simp only [min_le_left, ↓reduceIte]
      split_ifs at h1 <;> omega
    exact absurd h2 (not_le.2 (lt_min h (not_le.1 hc)))
  · rcases h.lt_or_eq with h | h
    · refine Or.inl ⟨h.le, ?_⟩
      have h1 := (le_medianOf_iff hJ p (medianOf p)).1 le_rfl
      rw [key] at h1
      simp only [not_le.2 h, ↓reduceIte] at h1
      rw [le_medianOf_iff hJ, countAbove_update]
      omega
    · rw [h]
      exact (le_total (medianOf p) _).imp (fun h' => ⟨le_rfl, h'⟩) fun h' => ⟨h', le_rfl⟩

/-- **The range of possible medians** (Börgers, p. 150). Let the number `N ≥ 3` of positions be odd.
Given the other positions, let `hi` be the `(N - 1)/2`-th largest and `lo` the `(N + 1)/2`-th
largest of them. Then `lo ≤ hi`, and for every position `k` of agent `j` the median is `k` if
`lo ≤ k ≤ hi`, and otherwise the nearer of `lo` and `hi`. (The book calls the `(N - 1)/2`-th largest
`m₋` and the `(N + 1)/2`-th largest `m₊`, but then uses `m₋` as the smaller number.) -/
theorem claim_8_3_median_range [Fintype J] [Nonempty J] [DecidableEq J]
    (hJ : Odd (Fintype.card J)) (h3 : 3 ≤ Fintype.card J) (p : J → A) (j : J) :
    ∃ lo hi : A, lo ≤ hi ∧
      (∀ x, x ≤ hi ↔
        (Fintype.card J - 1) / 2 ≤ ((Finset.univ.erase j).filter fun i => x ≤ p i).card) ∧
      (∀ x, x ≤ lo ↔
        (Fintype.card J + 1) / 2 ≤ ((Finset.univ.erase j).filter fun i => x ≤ p i).card) ∧
      ∀ k, medianOf (Function.update p j k) = max lo (min hi k) := by
  obtain ⟨q, hq⟩ := hJ
  have hJ : Odd (Fintype.card J) := ⟨q, hq⟩
  let c : A → ℕ := fun x => ((Finset.univ.erase j).filter fun i => x ≤ p i).card
  have hcle : ∀ x, c x ≤ 2 * q := fun x => by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  let u := Finset.univ.inf' Finset.univ_nonempty p
  let v := Finset.univ.sup' Finset.univ_nonempty p
  have hu : ∀ i, u ≤ p i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hv : ∀ i, p i ≤ v := fun i => Finset.le_sup' p (Finset.mem_univ i)
  have hmed : ∀ k x, x ≤ medianOf (Function.update p j k) ↔
      q + 1 ≤ c x + if x ≤ k then 1 else 0 := by
    intro k x
    rw [le_medianOf_iff hJ, countAbove_update, hq]
    change 2 * q + 1 < 2 * (c x + _) ↔ _
    constructor <;> intro h <;> omega
  have hhi : ∀ x, x ≤ medianOf (Function.update p j v) ↔ q ≤ c x := by
    intro x
    rw [hmed]
    by_cases hx : x ≤ v
    · simp only [hx, ↓reduceIte]; omega
    · have h0 : c x = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => ?_)
        exact hx (h.trans (hv i))
      simp only [hx, ↓reduceIte, h0]; omega
  have hlo : ∀ x, x ≤ medianOf (Function.update p j u) ↔ q + 1 ≤ c x := by
    intro x
    rw [hmed]
    by_cases hx : x ≤ u
    · have h0 : c x = 2 * q := by
        change ((Finset.univ.erase j).filter fun i => x ≤ p i).card = _
        rw [Finset.filter_true_of_mem fun i _ => hx.trans (hu i),
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
        omega
      simp only [hx, ↓reduceIte, h0]; omega
    · simp only [hx, ↓reduceIte]; omega
  refine ⟨_, _, ?_, fun x => (hhi x).trans ?_, fun x => (hlo x).trans ?_, fun k => ?_⟩
  · exact (hhi _).2 (Nat.le_of_succ_le ((hlo _).1 le_rfl))
  · rw [hq, show (2 * q + 1 - 1) / 2 = q by omega]
  · rw [hq, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
  · refine eq_of_forall_le_iff fun x => ?_
    rw [le_max_iff, le_min_iff, hmed, hhi, hlo]
    by_cases hx : x ≤ k
    · simp only [hx, ↓reduceIte, and_true]; omega
    · simp only [hx, ↓reduceIte, and_false, or_false]; omega

variable [Finite A] [Nonempty A]

/-- **The median voting mechanism** (Börgers, p. 150): the median of the agents' best
alternatives. -/
noncomputable def medianRule [Fintype I] [Nonempty I] : DirectMechanism I A := fun R =>
  medianOf fun i => bestOf (R i)

/-- The median of the agents' best alternatives and the fixed positions `ph` of additional
"phantom" agents (Börgers, p. 150, with one phantom; Problem 8.6(d)). -/
noncomputable def phantomMedian [Fintype I] [Nonempty I] [Fintype P] (ph : P → A) :
    DirectMechanism I A := fun R => medianOf (Sum.elim (fun i => bestOf (R i)) ph)

omit [Finite A] [Nonempty A] in
theorem countAbove_elim [Fintype I] [Fintype P] (p : I → A) (ph : P → A) (x : A) :
    countAbove (Sum.elim p ph) x = countAbove p x + countAbove ph x := by
  unfold countAbove
  rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
  rfl

theorem le_phantomMedian_iff [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (R : PrefProfile I A) (x : A) :
    x ≤ phantomMedian ph R ↔ Fintype.card I + Fintype.card P <
      2 * (countAbove (fun i => bestOf (R i)) x + countAbove ph x) := by
  rw [phantomMedian, le_medianOf_iff (by rwa [Fintype.card_sum]), Fintype.card_sum,
    countAbove_elim]

/-- For an odd number of agents the median voting mechanism is the rule without phantoms. -/
theorem medianRule_eq_phantomMedian [Fintype I] [Nonempty I] (hodd : Odd (Fintype.card I)) :
    medianRule (I := I) (A := A) = phantomMedian (P := Empty) Empty.elim := by
  funext R
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_phantomMedian_iff _ (by simpa using hodd), medianRule, le_medianOf_iff hodd]
  simp [countAbove]

/-- **Median rules are dominant strategy incentive-compatible** on the single-peaked domain, with
any phantoms that make the total number of votes odd (Börgers, p. 150). -/
theorem phantomMedian_dsic [Fintype I] [Nonempty I] [DecidableEq I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) :
    IsDSICOn (singlePeakedProfiles I A) (phantomMedian ph) := by
  classical
  intro i R hR r' _
  have h := median_between (by rwa [Fintype.card_sum]) (Sum.elim (fun i => bestOf (R i)) ph)
    (Sum.inl i) (bestOf r')
  have e : (fun j => bestOf (Function.update R i r' j)) =
      Function.update (fun j => bestOf (R j)) i (bestOf r') := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [Sum.update_elim_inl, ← e] at h
  exact (hR i).at_bestOf.between h

/-- With fewer phantoms than agents every alternative is chosen at some single-peaked profile. -/
theorem phantomMedian_range [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (hP : Fintype.card P < Fintype.card I) :
    phantomMedian ph '' singlePeakedProfiles I A = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨R, hR, hp⟩ := exists_singlePeaked_profile fun _ : I => x
  refine ⟨R, hR, eq_of_forall_le_iff fun y => ?_⟩
  rw [le_phantomMedian_iff ph hodd]
  simp only [hp]
  have h1 : countAbove ph y ≤ Fintype.card P := Finset.card_le_univ _
  by_cases hy : y ≤ x
  · have : countAbove (fun _ : I => x) y = Fintype.card I := by simp [countAbove, hy]
    simp only [this, hy, iff_true]; omega
  · have : countAbove (fun _ : I => x) y = 0 := by simp [countAbove, hy]
    simp only [this, hy, iff_false]; omega

/-- Let agent `i` be at `v` and all others at `u < v`, and then exchange the two positions. With at
least two agents, a median rule that is at least `w` in the first case, `u < w ≤ v`, is at least `w`
in the second. -/
theorem phantomMedian_exchange [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (hI : 2 ≤ Fintype.card I) (i : I) {u w v : A}
    (huw : u < w) (hwv : w ≤ v) {R R' : PrefProfile I A} (hi : bestOf (R i) = v)
    (hj : ∀ j, j ≠ i → bestOf (R j) = u) (hi' : bestOf (R' i) = u)
    (hj' : ∀ j, j ≠ i → bestOf (R' j) = v) (h : w ≤ phantomMedian ph R) :
    w ≤ phantomMedian ph R' := by
  classical
  rw [le_phantomMedian_iff ph hodd] at h ⊢
  have h1 : countAbove (fun j => bestOf (R j)) w = 1 := by
    refine Finset.card_eq_one.2 ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hi, hwv]
    · simp [hj j hji, hji, not_le.2 huw]
  have h2 : countAbove (fun j => bestOf (R' j)) w = Fintype.card I - 1 := by
    have : (Finset.univ.filter fun j => w ≤ bestOf (R' j)) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      by_cases hji : j = i
      · subst hji; simp [hi', not_le.2 huw]
      · simp [hj' j hji, hji, hwv]
    unfold countAbove
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

/-- With at least two agents and two alternatives no median rule is dictatorial. -/
theorem phantomMedian_not_dictatorial [Fintype I] [Nonempty I] [Fintype P] (ph : P → A)
    (hodd : Odd (Fintype.card I + Fintype.card P)) (hI : 2 ≤ Fintype.card I) [Nontrivial A] :
    ¬ IsDictatorialOn (singlePeakedProfiles I A) (phantomMedian (I := I) ph) := by
  classical
  rintro ⟨i, hd⟩
  obtain ⟨u, v, huv⟩ := exists_pair_lt A
  obtain ⟨R, hR, hp⟩ := exists_singlePeaked_profile fun j : I => if j = i then v else u
  obtain ⟨R', hR', hp'⟩ := exists_singlePeaked_profile fun j : I => if j = i then u else v
  have e : phantomMedian ph R = v := by
    rw [← bestOf_eq (hd R hR), hp i]; simp
  have e' : phantomMedian ph R' = u := by
    rw [← bestOf_eq (hd R' hR'), hp' i]; simp
  have := phantomMedian_exchange (R := R) (R' := R') ph hodd hI i huv le_rfl (by simp [hp])
    (fun j hj => by simp [hp, hj]) (by simp [hp']) (fun j hj => by simp [hp', hj]) e.ge
  rw [e'] at this
  exact absurd this huv.not_ge

/-- **Proposition 8.6**, odd number of agents (Börgers, p. 150). The median voting mechanism is
dominant strategy incentive-compatible on the single-peaked domain, its range is `A`, and with more
than one agent and more than one alternative it is not dictatorial. -/
theorem proposition_8_6_odd [Fintype I] [DecidableEq I] [Nonempty I]
    (hodd : Odd (Fintype.card I)) :
    IsDSICOn (singlePeakedProfiles I A) medianRule ∧
      medianRule '' singlePeakedProfiles I A = Set.univ ∧
      (2 ≤ Fintype.card I → Nontrivial A →
        ¬ IsDictatorialOn (singlePeakedProfiles I A) medianRule) := by
  have h : Odd (Fintype.card I + Fintype.card Empty) := by simpa using hodd
  rw [medianRule_eq_phantomMedian hodd]
  exact ⟨phantomMedian_dsic _ h, phantomMedian_range _ h (by simpa using Fintype.card_pos),
    fun hI _ => phantomMedian_not_dictatorial _ h hI⟩

/-- **Proposition 8.6**, even number of agents (Börgers, p. 150). The median of the agents' best
alternatives and one fixed alternative `a` is dominant strategy incentive-compatible on the
single-peaked domain, its range is `A`, and it is not dictatorial. -/
theorem proposition_8_6_even [Fintype I] [DecidableEq I] [Nonempty I]
    (heven : Even (Fintype.card I)) (a : A) :
    IsDSICOn (singlePeakedProfiles I A) (phantomMedian fun _ : Unit => a) ∧
      phantomMedian (fun _ : Unit => a) '' singlePeakedProfiles I A = Set.univ ∧
      (Nontrivial A →
        ¬ IsDictatorialOn (singlePeakedProfiles I A) (phantomMedian fun _ : Unit => a)) := by
  have h : Odd (Fintype.card I + Fintype.card Unit) := by simpa using heven.add_one
  have hI : 2 ≤ Fintype.card I := by
    have := Fintype.card_pos (α := I)
    obtain ⟨m, hm⟩ := heven
    omega
  exact ⟨phantomMedian_dsic _ h, phantomMedian_range _ h (by rw [Fintype.card_unit]; exact hI),
    fun _ => phantomMedian_not_dictatorial _ h hI⟩

omit [Finite A] [Nonempty A] in
/-- **Proposition 8.6** (Börgers, p. 150). If `A` has at least three elements and there are at least
two agents, there is a dominant strategy incentive-compatible direct mechanism on the domain of
single-peaked preferences that has range `A` and is not dictatorial. -/
theorem proposition_8_6 [Finite I] [DecidableEq I] (hI : 2 ≤ Nat.card I) (hA : 3 ≤ Nat.card A) :
    ∃ f : DirectMechanism I A, IsDSICOn (singlePeakedProfiles I A) f ∧
      f '' singlePeakedProfiles I A = Set.univ ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) f := by
  have := Fintype.ofFinite I
  have := Nat.finite_of_card_ne_zero (α := A) (by omega)
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  rw [Nat.card_eq_fintype_card] at hI
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  rcases Nat.even_or_odd (Fintype.card I) with h | h
  · obtain ⟨h1, h2, h3⟩ := proposition_8_6_even (A := A) h (Classical.arbitrary A)
    exact ⟨_, h1, h2, h3 inferInstance⟩
  · obtain ⟨h1, h2, h3⟩ := proposition_8_6_odd (A := A) h
    exact ⟨_, h1, h2, h3 hI inferInstance⟩

omit [Finite A] [Nonempty A] in
/-- **Proposition 8.5 fails on the single-peaked domain** (Börgers, Section 8.3). With at least two
agents and three alternatives there is a mechanism on this domain that is monotone, set-monotone,
respects unanimity and has range `A`, but is not dictatorial. -/
theorem claim_8_3_proposition_8_5_fails [Finite I] (hI : 2 ≤ Nat.card I)
    (hA : 3 ≤ Nat.card A) :
    ∃ f : DirectMechanism I A, IsMonotoneOn (singlePeakedProfiles I A) f ∧
      IsSetMonotoneOn (singlePeakedProfiles I A) f ∧
      RespectsUnanimityOn (singlePeakedProfiles I A) f ∧
      f '' singlePeakedProfiles I A = Set.univ ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) f := by
  classical
  obtain ⟨f, h1, h2, h3⟩ := proposition_8_6 (I := I) hI hA
  have hM := problem_8_a_proposition_8_2 (fun _ : I => {r : LinearPref A | IsSinglePeaked r}) h1
  exact ⟨f, hM, problem_8_a_proposition_8_3 _ hM, problem_8_a_proposition_8_4_onto _ hM h2, h2, h3⟩

omit [Finite A] [Nonempty A] in
/-- Proposition 8.6 needs a second agent, which the book does not say: with one agent every dominant
strategy incentive-compatible mechanism with range `A` is dictatorial, also on the single-peaked
domain. -/
theorem proposition_8_6_one_agent_printed_false [Unique I] {f : DirectMechanism I A}
    (hf : IsDSICOn (singlePeakedProfiles I A) f)
    (hr : f '' singlePeakedProfiles I A = Set.univ) :
    IsDictatorialOn (singlePeakedProfiles I A) f := by
  refine ⟨default, fun R hR a => ?_⟩
  obtain ⟨R', hR', rfl⟩ := hr.ge (Set.mem_univ a)
  have e : Function.update R default (R' default) = R' := by
    funext j
    rw [Unique.eq_default j, Function.update_self]
  have := hf default R hR (R' default) (by rwa [e])
  rwa [e] at this

/-- **Problem 8.6(d)** (Börgers, p. 154), generalised median rules. For any phantom votes that make
the total odd, the median rule is dominant strategy incentive-compatible on the single-peaked
domain and, with at least two agents, not dictatorial; with fewer phantoms than agents its range is
`A`. -/
theorem problem_8_d_phantoms [Fintype I] [Nonempty I] [DecidableEq I] [Nontrivial A] [Fintype P]
    (ph : P → A) (hodd : Odd (Fintype.card I + Fintype.card P)) (hI : 2 ≤ Fintype.card I) :
    IsDSICOn (singlePeakedProfiles I A) (phantomMedian ph) ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) (phantomMedian (I := I) ph) ∧
      (Fintype.card P < Fintype.card I →
        phantomMedian ph '' singlePeakedProfiles I A = Set.univ) :=
  ⟨phantomMedian_dsic ph hodd, phantomMedian_not_dictatorial ph hodd hI,
    phantomMedian_range ph hodd⟩

/-- The rule that picks agent `i`'s best alternative, but nothing to the right of both `α` and
agent `j`'s best alternative. -/
noncomputable def limitedRule (i j : I) (α : A) : DirectMechanism I A := fun R =>
  min (bestOf (R i)) (max α (bestOf (R j)))

/-- **Problem 8.6(d)** (Börgers, p. 154). For any number of agents `≥ 2` and an alternative `α` that
has others on both sides, `limitedRule i j α` is dominant strategy incentive-compatible on the
single-peaked domain, has range `A`, is not dictatorial, and differs from the rules in the proof of
Proposition 8.6, and indeed from the median rule with any phantoms. -/
theorem problem_8_d [Fintype I] [Nonempty I] [DecidableEq I] {i j : I} (hij : i ≠ j) {u α v : A}
    (hu : u < α) (hv : α < v) :
    IsDSICOn (singlePeakedProfiles I A) (limitedRule i j α) ∧
      limitedRule i j α '' singlePeakedProfiles I A = Set.univ ∧
      ¬ IsDictatorialOn (singlePeakedProfiles I A) (limitedRule i j α) ∧
      (Odd (Fintype.card I) → ∃ R ∈ singlePeakedProfiles I A,
        limitedRule i j α R ≠ medianRule R) ∧
      ∀ (P : Type) [Fintype P] (ph : P → A), Odd (Fintype.card I + Fintype.card P) →
        ∃ R ∈ singlePeakedProfiles I A, limitedRule i j α R ≠ phantomMedian ph R := by
  obtain ⟨R, hR, hp⟩ := exists_singlePeaked_profile fun l : I => if l = i then v else u
  obtain ⟨R', hR', hp'⟩ := exists_singlePeaked_profile fun l : I => if l = i then u else v
  have e : limitedRule i j α R = α := by
    simp [limitedRule, hp, hij.symm, hu.le, hv.le]
  have e' : limitedRule i j α R' = u := by
    simp [limitedRule, hp', hij.symm, (hu.trans hv).le]
  have hdiff : ∀ (P : Type) [Fintype P] (ph : P → A), Odd (Fintype.card I + Fintype.card P) →
      ∃ R ∈ singlePeakedProfiles I A, limitedRule i j α R ≠ phantomMedian ph R := by
    intro P _ ph hodd
    by_contra hc
    push Not at hc
    have hI : 2 ≤ Fintype.card I := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    have := phantomMedian_exchange (R := R) (R' := R') ph hodd hI i hu hv.le (by simp [hp])
      (fun j hj => by simp [hp, hj]) (by simp [hp']) (fun j hj => by simp [hp', hj])
      (by rw [← hc R hR, e])
    rw [← hc R' hR', e'] at this
    exact absurd this hu.not_ge
  refine ⟨fun l T hT r' _ => ?_, Set.eq_univ_of_forall fun x => ?_, ?_, fun hodd => ?_, hdiff⟩
  · have hsp := (hT l).at_bestOf
    by_cases hli : l = i
    · subst hli
      simp only [limitedRule, Function.update_self, Function.update_of_ne hij.symm]
      rcases le_total (bestOf (T l)) (max α (bestOf (T j))) with h | h
      · rw [min_eq_left h]; exact hsp.1 _
      · rw [min_eq_right h]; exact hsp.between (Or.inr ⟨min_le_right _ _, h⟩)
    · by_cases hlj : l = j
      · subst hlj
        simp only [limitedRule, Function.update_self, Function.update_of_ne hij]
        refine hsp.between ?_
        rcases le_total (bestOf (T i)) (max α (bestOf (T l))) with h | h
        · rw [min_eq_left h]
          rcases le_max_iff.1 h with h | h
          · rw [min_eq_left (h.trans (le_max_left _ _))]
            exact (le_total (bestOf (T l)) (bestOf (T i))).imp (fun h => ⟨h, le_rfl⟩)
              fun h => ⟨le_rfl, h⟩
          · exact Or.inr ⟨min_le_left _ _, h⟩
        · rw [min_eq_right h]
          rcases le_total α (bestOf (T l)) with h' | h'
          · rw [max_eq_right h']
            exact (le_total (bestOf (T l)) _).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩
          · rw [max_eq_left h'] at h ⊢
            exact Or.inl ⟨h', le_min h (le_max_left _ _)⟩
      · simp only [limitedRule, Function.update_of_ne (Ne.symm hli),
          Function.update_of_ne (Ne.symm hlj)]
        exact pref_refl _ _
  · obtain ⟨T, hT, hq⟩ := exists_singlePeaked_profile fun _ : I => x
    exact ⟨T, hT, by simp [limitedRule, hq]⟩
  · rintro ⟨l, hl⟩
    have h1 := bestOf_eq (hl R hR)
    rw [e, hp l] at h1
    split_ifs at h1
    · exact hv.ne' h1
    · exact hu.ne h1
  · rw [medianRule_eq_phantomMedian hodd]
    exact hdiff Empty Empty.elim (by simpa using hodd)

/-- A concrete case of Proposition 8.6 and Problem 8.6(d): three agents and three alternatives. -/
theorem proposition_8_6_instance :
    IsDSICOn (singlePeakedProfiles (Fin 3) (Fin 3)) medianRule ∧
      ¬ IsDictatorialOn (singlePeakedProfiles (Fin 3) (Fin 3)) medianRule ∧
      IsDSICOn (singlePeakedProfiles (Fin 3) (Fin 3)) (limitedRule 0 1 1) ∧
      ∃ R ∈ singlePeakedProfiles (Fin 3) (Fin 3), limitedRule 0 1 1 R ≠ medianRule R := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  obtain ⟨h1, -, h3⟩ := proposition_8_6_odd (I := Fin 3) (A := Fin 3) hodd
  obtain ⟨g1, -, -, g4, -⟩ := problem_8_d (i := (0 : Fin 3)) (j := 1) (by decide)
    (u := (0 : Fin 3)) (α := 1) (v := 2) (by decide) (by decide)
  exact ⟨h1, h3 (by decide) inferInstance, g1, g4 hodd⟩

end Borgers.VotingInterdependence
