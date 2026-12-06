/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.RandomProposerSPE
import ORShapleyValue.Axioms

/-!
# Stationary equilibria of the random-proposer game: the Shapley value (O&R, p. 296)

**Exercise 296.1(e)** (O&R, §14.4.2, p. 296; Hart and Mas-Colell 1996): with `0 ≤ ρ < 1` and
`v(S ∪ {i}) ≥ v(S) + v({i})`, every stationary subgame perfect equilibrium of the game of
`ORShapleyValue.RandomProposerSPE` has payoffs equal to the Shapley value.

* A **stationary** profile (`IsRPStationary`) proposes and answers independently of the history.
  Its **value** `V S k` (`IsRPValue`) is the expected payoff of `k` from the start of a period
  with active set `S`, through the one-period recursion. The value is the expected payoff: the
  `T`-period payoffs equal `V` with continuation `V` (`rpPay_value_const`) and tend to `V` for
  every bounded payoff assigned to unended plays (`rpPay_tendsto_value`).
* **Equilibrium conditions** at every node, against the continuation value `V`: proposers make
  `S`-feasible proposals and no `S`-feasible proposal gives more (`IsRPProposerOptimal`);
  responders answer **in the fixed order** given by `rank`, each optimally at the node where all
  earlier responders accepted (`IsRPSeqResponderOptimal`). The stationary profile of (a) meets all
  of them (`rpStationary_isStationarySPE`) and is also Nash among responders answering
  simultaneously (`rpStationary_isSimResponderOptimal`).
* **(e), corrected**: under these conditions (stationarity is not even needed) every proposal on
  the path gives the family `x^{S,i}` read off from `V` (`rpValueFamily`), it is accepted unless
  `v(S) = v(S ∖ {i}) + v({i})`, this family satisfies (a)'s conditions, its averages are `V`, and
  hence `V S = φ(S, v)` for every `S ⊆ N` (`exercise_296_1_e`); in particular the expected payoff
  of a stationary subgame perfect equilibrium, as the limit of the `T`-period payoffs with payoff
  `0` for unended plays, is `φ(N, v)` (`exercise_296_1_e_stationary`).
* **False with simultaneous answers**: if the responders answer simultaneously (Nash among
  responders), a three-player unanimity game has a stationary equilibrium in which, with all
  three active, everybody rejects everything (no single answer matters) and the payoffs are `0`,
  not the Shapley value (`exercise_296_1_e_simultaneous_false`); this profile violates the
  sequential conditions (`exercise_296_1_e_simultaneous_not_seq`).
* The hypothesis `v(S) ≥ 0` is not used.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-- **Exercise 296.1(e)** (O&R, p. 296). A responder `j`'s continuation value after a rejection
of `i`'s proposal at `S`, read off a value function `V`: `ρ V(S)ⱼ + (1 − ρ) V(S ∖ {i})ⱼ`. -/
noncomputable def rpRejectVal (ρ : ℝ) (V : Finset U → U → ℝ) (S : Finset U) (i j : U) : ℝ :=
  ρ * V S j + (1 - ρ) * V (S.erase i) j

/-- **Exercise 296.1(e)** (O&R, p. 296). A value function as a (history-independent)
continuation payoff. -/
def rpValFn (V : Finset U → U → ℝ) : List (RPEvent U) → Finset U → U → ℝ := fun _ S k => V S k

/-- **Exercise 296.1(e)** (O&R, p. 296). A stationary profile: proposals and answers do not
depend on the history. -/
def IsRPStationary (σ : U → RPStrategy U) : Prop :=
  ∀ j h h' S, (σ j).propose h S = (σ j).propose h' S ∧
    ∀ i y, (σ j).respond h S i y = (σ j).respond h' S i y

/-- **Exercise 296.1(e)** (O&R, p. 296). `V` is the value of the profile `σ`: at every period
start (active set `S ⊆ N`, any history) the expected payoff over one period with continuation
`V` is `V` itself. -/
def IsRPValue (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U) (V : Finset U → U → ℝ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ k ∈ S, V S k = rpPay G ρ σ (rpValFn V) 1 h S k

/-- **Exercise 296.1(e)** (O&R, p. 296). Proposers are optimal against the continuation value
`V`: every proposal is `S`-feasible and no `S`-feasible proposal gives the proposer more. -/
def IsRPProposerOptimal (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (V : Finset U → U → ℝ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ i ∈ S, G.IsSFeasible S ((σ i).propose h S) ∧
    ∀ z : U → ℝ, G.IsSFeasible S z →
      rpOutcome G ρ σ (rpValFn V) h S i z i ≤
        rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i

/-- **Exercise 296.1(e)** (O&R, p. 296). Responders answer in the fixed order given by `rank`
(later = larger rank), and `respond` is read as the answer at the node where all earlier
responders accepted (the only node where the answer matters). At that node, if all later
responders accept, accepting gives `yⱼ` and rejecting the continuation value: the answer is
optimal. -/
def IsRPSeqResponderOptimal (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (V : Finset U → U → ℝ) (rank : U → ℕ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ i ∈ S, ∀ y : U → ℝ, ∀ j ∈ S.erase i,
    (∀ l ∈ S.erase i, rank j < rank l → (σ l).respond h S i y = true) →
      ((σ j).respond h S i y = true → rpRejectVal ρ V S i j ≤ y j) ∧
      ((σ j).respond h S i y = false → y j ≤ rpRejectVal ρ V S i j)

/-- **Exercise 296.1(e)** (O&R, p. 296). The simultaneous reading: the responders' answers are a
Nash equilibrium among the responders, against the continuation value `V`. -/
def IsRPSimResponderOptimal (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (V : Finset U → U → ℝ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ i ∈ S, ∀ y : U → ℝ, ∀ j ∈ S.erase i, ∀ τ : RPStrategy U,
    rpOutcome G ρ (Function.update σ j τ) (rpValFn V) h S i y j ≤
      rpOutcome G ρ σ (rpValFn V) h S i y j

/-- **Exercise 296.1(e)** (O&R, p. 296). A stationary subgame perfect equilibrium with value `V`
and responders answering in the order `rank`. -/
def IsRPStationarySPE (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U) (V : Finset U → U → ℝ)
    (rank : U → ℕ) : Prop :=
  IsRPStationary σ ∧ IsRPValue G ρ σ V ∧ IsRPProposerOptimal G ρ σ V ∧
    IsRPSeqResponderOptimal G ρ σ V rank

/-- **Exercise 296.1(e)** (O&R, p. 296). The proposal family read off from `V`: responders get
their continuation values `ρ V(S)ⱼ + (1 − ρ) V(S ∖ {i})ⱼ`, the proposer the rest of `v(S)`. -/
noncomputable def rpValueFamily (G : TUGame U) (ρ : ℝ) (V : Finset U → U → ℝ)
    (S : Finset U) (i k : U) : ℝ :=
  if k = i then G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j else rpRejectVal ρ V S i k

/-! ### The value is the expected payoff -/

/-- One period of `rpPay`. -/
theorem rpPay_one_eq (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (F : List (RPEvent U) → Finset U → U → ℝ) (h : List (RPEvent U)) (S : Finset U) (k : U) :
    rpPay G ρ σ F 1 h S k =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, rpOutcome G ρ σ F h S i ((σ i).propose h S) k := rfl

/-- The outcome at a proposal node depends on the continuation only through `k`'s payoff at `S`
and, if `k` is not the proposer, at `S ∖ {i}`. -/
theorem rpOutcome_congr {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {W W' : List (RPEvent U) → Finset U → U → ℝ} {h : List (RPEvent U)} {S : Finset U}
    {i : U} (y : U → ℝ) {k : U} (hS : ∀ h', W h' S k = W' h' S k)
    (hE : i ≠ k → ∀ h', W h' (S.erase i) k = W' h' (S.erase i) k) :
    rpOutcome G ρ σ W h S i y k = rpOutcome G ρ σ W' h S i y k := by
  unfold rpOutcome
  by_cases hik : i = k
  · simp only [hik, hS, ↓reduceIte]
  · simp only [hik, hS, hE hik, ↓reduceIte]

/-- **Exercise 296.1(e)** (O&R, p. 296). If `V` is the value of `σ`, the `T`-period expected
payoff with continuation `V` is `V`, for every horizon `T`. -/
theorem rpPay_value_const {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} (hV : IsRPValue G ρ σ V) :
    ∀ T h S, S ⊆ G.N → ∀ k ∈ S, rpPay G ρ σ (rpValFn V) T h S k = V S k := by
  intro T
  induction T with
  | zero => intro h S _ k _; rfl
  | succ T ih =>
    intro h S hS k hk
    rw [hV h S hS k hk, rpPay_one_eq]
    change (1 / (S.card : ℝ)) * ∑ i ∈ S,
      rpOutcome G ρ σ (rpPay G ρ σ (rpValFn V) T) h S i ((σ i).propose h S) k = _
    congr 1
    refine Finset.sum_congr rfl fun i hi => rpOutcome_congr _ (fun h' => ih h' S hS k hk)
      fun hik h' => ih h' (S.erase i) ((Finset.erase_subset i S).trans hS) k
        (Finset.mem_erase.2 ⟨Ne.symm hik, hk⟩)

/-- **Exercise 296.1(e)** (O&R, p. 296). For `0 ≤ ρ < 1` the value is the expected payoff of
the infinite game: whatever payoff `F` within `M` of `V` is assigned to plays still running
after `T` periods, the `T`-period expected payoffs tend to `V`. -/
theorem rpPay_tendsto_value {G : TUGame U} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {σ : U → RPStrategy U} {V : Finset U → U → ℝ} (hV : IsRPValue G ρ σ V) {M : ℝ}
    (hM : 0 ≤ M) {k : U} {F : List (RPEvent U) → Finset U → U → ℝ}
    (hF : ∀ h S, S ⊆ G.N → k ∈ S → |F h S k - V S k| ≤ M) :
    ∀ h S, S ⊆ G.N → k ∈ S →
      Filter.Tendsto (fun T => rpPay G ρ σ F T h S k) Filter.atTop (nhds (V S k)) := by
  intro h S hS hk
  have hup := rpPay_le_of_fallback (G := G) hρ0 hρ1.le σ (F := F) (F' := rpValFn V) hM
    (fun h' S' hS' hk' => by
      have e1 := hF h' S' hS' hk'
      have e2 := le_abs_self (F h' S' k - V S' k)
      change F h' S' k ≤ V S' k + M
      linarith)
  have hlo := rpPay_le_of_fallback (G := G) hρ0 hρ1.le σ (F := rpValFn V) (F' := F) hM
    (fun h' S' hS' hk' => by
      have e1 := hF h' S' hS' hk'
      have e2 := neg_abs_le (F h' S' k - V S' k)
      change V S' k ≤ F h' S' k + M
      linarith)
  have ht : Filter.Tendsto (fun T => M * rpTail ρ (S.card - 1) T) Filter.atTop (nhds 0) := by
    simpa using (rpTail_tendsto hρ0 hρ1 (S.card - 1)).const_mul M
  have hc : ∀ T, rpPay G ρ σ (rpValFn V) T h S k = V S k := fun T =>
    rpPay_value_const hV T h S hS k hk
  have hg : Filter.Tendsto (fun T => V S k - M * rpTail ρ (S.card - 1) T) Filter.atTop
      (nhds (V S k)) := by
    simpa using (tendsto_const_nhds (x := V S k)).sub ht
  have hh : Filter.Tendsto (fun T => V S k + M * rpTail ρ (S.card - 1) T) Filter.atTop
      (nhds (V S k)) := by
    simpa using (tendsto_const_nhds (x := V S k)).add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg hh ?_ ?_
  · intro T
    have e := hlo T h S hS hk
    rw [hc] at e
    change V S k - M * rpTail ρ (S.card - 1) T ≤ rpPay G ρ σ F T h S k
    linarith
  · intro T
    have e := hup T h S hS hk
    rw [hc] at e
    change rpPay G ρ σ F T h S k ≤ V S k + M * rpTail ρ (S.card - 1) T
    linarith

/-! ### The stationary profile of (a) is a stationary equilibrium -/

/-- **Exercise 296.1(e)** (O&R, p. 296). The stationary profile of (a), for a collection `x`
meeting (a)'s conditions, `0 ≤ ρ ≤ 1` and `v(S ∪ {i}) ≥ v(S) + v({i})`, is a stationary subgame
perfect equilibrium with value `x^S` (`avgProposal x`), for any order of the responders. -/
theorem rpStationary_isStationarySPE {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : IsHMCFamily G ρ x) (rank : U → ℕ) :
    IsRPStationarySPE G ρ (rpStationary ρ x) (avgProposal x) rank := by
  refine ⟨fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩,
    fun h S hS k _ => (rpPay_stationary hx _ 0 h hS k).symm,
    fun h S hS i hi => ⟨hx.1 S hS i hi, fun z hz => ?_⟩,
    fun h S _ i _ y j _ _ => ⟨fun ha => ?_, fun hr => ?_⟩⟩
  · have hn := rp_proposer_node hsup hρ0 hρ1 hx (rpStationary ρ x i)
      (W := rpValFn (avgProposal x)) hS hi (fun _ => le_rfl) h hz
    rw [Function.update_eq_self] at hn
    exact hn.1.trans hn.2.ge
  · exact of_decide_eq_true ha
  · exact le_of_lt (not_le.1 (of_decide_eq_false hr))

/-- **Exercise 296.1(e)** (O&R, p. 296). The stationary profile of (a) is also a Nash
equilibrium among the responders answering simultaneously, at every proposal node. -/
theorem rpStationary_isSimResponderOptimal {G : TUGame U} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : Finset U → U → U → ℝ) :
    IsRPSimResponderOptimal G ρ (rpStationary ρ x) (avgProposal x) := by
  intro h S _ i _ y j hj τ
  exact rp_responder_node hρ0 hρ1 τ (Finset.ne_of_mem_erase hj).symm (fun _ => le_rfl)
    (fun _ => le_rfl) h y (Finset.mem_of_mem_erase hj)

/-! ### Part (e): every equilibrium with sequential answers gives the Shapley value -/

/-- With sequential answers, if every responder is offered more than his continuation value,
everybody accepts (otherwise the last rejecter would gain by accepting). -/
theorem rpSeq_all_accept {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hR : IsRPSeqResponderOptimal G ρ σ V rank)
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) {y : U → ℝ}
    (hy : ∀ j ∈ S.erase i, rpRejectVal ρ V S i j < y j) :
    ∀ j ∈ S.erase i, (σ j).respond h S i y = true := by
  by_contra hne
  obtain ⟨A, hAdef⟩ : ∃ A : Finset U,
      A = (S.erase i).filter (fun j => (σ j).respond h S i y = false) := ⟨_, rfl⟩
  have hA : A.Nonempty := by
    by_contra hAe
    apply hne
    intro j hj
    by_contra hjf
    exact hAe ⟨j, by rw [hAdef]; exact Finset.mem_filter.2 ⟨hj, by simpa using hjf⟩⟩
  obtain ⟨j, hjA, hjmax⟩ := Finset.exists_max_image A rank hA
  rw [hAdef] at hjA hjmax
  obtain ⟨hj, hjf⟩ := Finset.mem_filter.1 hjA
  have hlater : ∀ l ∈ S.erase i, rank j < rank l → (σ l).respond h S i y = true := by
    intro l hl hlt
    by_contra hlf
    exact absurd (hjmax l (Finset.mem_filter.2 ⟨hl, by simpa using hlf⟩)) (not_le.2 hlt)
  exact absurd ((hR h S hS i hi y j hj hlater).2 hjf) (not_le.2 (hy j hj))

/-- With sequential answers and optimal proposers, the proposer gets at least what is left of
`v(S)` after paying every responder his continuation value. -/
theorem rpSeq_proposer_ge {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) (h : List (RPEvent U)) {S : Finset U}
    (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j ≤
      rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨e, he, hce⟩ : ∃ e : ℝ, 0 < e ∧ ((S.erase i).card : ℝ) * e < ε := by
    refine ⟨ε / ((S.erase i).card + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨z, hz⟩ : ∃ z : U → ℝ, z = fun j => if j = i then
      G.v S - ∑ l ∈ S.erase i, (rpRejectVal ρ V S i l + e) else rpRejectVal ρ V S i j + e :=
    ⟨_, rfl⟩
  have hzoff : ∀ j ∈ S.erase i, z j = rpRejectVal ρ V S i j + e := fun j hj => by
    simp only [hz, Finset.ne_of_mem_erase hj, ↓reduceIte]
  have hzi : z i = G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j -
      ((S.erase i).card : ℝ) * e := by
    simp only [hz, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hzf : G.IsSFeasible S z := by
    change ∑ j ∈ S, z j = G.v S
    rw [← Finset.add_sum_erase S _ hi, Finset.sum_congr rfl hzoff]
    simp only [hz, ↓reduceIte]
    ring
  have hacc := rpSeq_all_accept hR h hS hi (y := z) fun j hj => by rw [hzoff j hj]; linarith
  have hout : rpOutcome G ρ σ (rpValFn V) h S i z i = z i := by
    unfold rpOutcome
    rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
  have hle := (hP h S hS i hi).2 z hzf
  rw [hout, hzi] at hle
  linarith

/-- With sequential answers and optimal proposers, at every proposal node on the path: every
responder gets his continuation value; if the proposal is accepted the proposer gets the rest
of `v(S)`; if it is rejected he gets `ρ V(S)ᵢ + (1 − ρ) v({i})`. -/
theorem rpSeq_outcome {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) (h : List (RPEvent U)) {S : Finset U}
    (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    (∀ k ∈ S.erase i, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
        rpRejectVal ρ V S i k) ∧
      ((∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
        rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i =
          G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j) ∧
      (¬ (∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
        rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i =
          ρ * V S i + (1 - ρ) * G.v {i}) := by
  have hB := rpSeq_proposer_ge hP hR h hS hi
  have hfeas : ∑ j ∈ S, (σ i).propose h S j = G.v S := (hP h S hS i hi).1
  rw [← Finset.add_sum_erase S _ hi] at hfeas
  by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
  · have hout : ∀ k, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
        (σ i).propose h S k := fun k => by
      unfold rpOutcome
      rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
    have hR1 : ∀ j ∈ S.erase i, rpRejectVal ρ V S i j ≤ (σ i).propose h S j := fun j hj =>
      (hR h S hS i hi _ j hj fun l hl _ => hacc l hl).1 (hacc j hj)
    have hsle := Finset.sum_le_sum hR1
    rw [hout] at hB
    have hseq : ∑ j ∈ S.erase i, rpRejectVal ρ V S i j =
        ∑ j ∈ S.erase i, (σ i).propose h S j := by linarith
    have heach := (Finset.sum_eq_sum_iff_of_le hR1).1 hseq
    refine ⟨fun k hk => ?_, fun _ => ?_, fun hn => absurd hacc hn⟩
    · rw [hout]
      exact (heach k hk).symm
    · rw [hout]
      linarith
  · refine ⟨fun k hk => ?_, fun hn => absurd hn hacc, fun _ => ?_⟩
    · unfold rpOutcome
      rw [ite_eq_right_of_eq_false _ _ (eq_false hacc)]
      simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte, rpValFn, rpRejectVal]
    · unfold rpOutcome
      rw [ite_eq_right_of_eq_false _ _ (eq_false hacc)]
      simp only [↓reduceIte, rpValFn]

/-- The induction step of (e): if `V` is efficient on every `S ∖ {i}`, then it is efficient on
`S`, every proposer gets exactly the rest of `v(S)` after the responders' continuation values,
and a rejected proposal forces `v(S) = v(S ∖ {i}) + v({i})`. -/
theorem rpSeq_efficient_step {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hV : IsRPValue G ρ σ V) (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) (h : List (RPEvent U)) {S : Finset U}
    (hS : S ⊆ G.N) (hne : S.Nonempty)
    (hIH : ∀ i ∈ S, ∑ j ∈ S.erase i, V (S.erase i) j = G.v (S.erase i)) :
    ∑ k ∈ S, V S k = G.v S ∧ ∀ i ∈ S,
      rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i =
          G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j ∧
        (¬ (∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
          G.v S = G.v (S.erase i) + G.v {i}) := by
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hne
  have hn0 : (S.card : ℝ) ≠ 0 := hnpos.ne'
  obtain ⟨o, ho⟩ : ∃ o : U → U → ℝ,
      ∀ i k, o i k = rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : U → ℝ,
      ∀ i, δ i = o i i - (G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j) :=
    ⟨_, fun _ => rfl⟩
  have hVk : ∀ k ∈ S, (S.card : ℝ) * V S k = ∑ i ∈ S, o i k := fun k hk => by
    have e := hV h S hS k hk
    rw [rpPay_one_eq] at e
    rw [Finset.sum_congr rfl fun i _ => ho i k, e, ← mul_assoc, mul_one_div_cancel hn0,
      one_mul]
  have hrow : ∀ i ∈ S, ∑ k ∈ S, o i k = δ i + G.v S := fun i hi => by
    have hoff := (rpSeq_outcome hP hR h hS hi).1
    rw [← Finset.add_sum_erase S _ hi,
      Finset.sum_congr rfl fun k hk => (ho i k).trans (hoff k hk), hδ i]
    ring
  have hW : (S.card : ℝ) * ∑ k ∈ S, V S k = ∑ i ∈ S, δ i + S.card * G.v S := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hVk, Finset.sum_comm, Finset.sum_congr rfl hrow,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hδ0 : ∀ i ∈ S, 0 ≤ δ i := fun i hi => by
    rw [hδ i, ho i i]
    linarith [rpSeq_proposer_ge hP hR h hS hi]
  have hΔ0 : 0 ≤ ∑ l ∈ S, δ l := Finset.sum_nonneg hδ0
  have hsuper : ∀ i ∈ S, 0 ≤ G.v S - G.v (S.erase i) - G.v {i} := fun i hi => by
    have hsub := hsup (S.erase i) ((Finset.erase_subset i S).trans hS) i (hS hi)
      (Finset.notMem_erase i S)
    rw [Finset.insert_erase hi] at hsub
    linarith
  have hrej : ∀ i ∈ S, ¬ (∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
      (S.card : ℝ) * δ i = ρ * ∑ l ∈ S, δ l -
        S.card * (1 - ρ) * (G.v S - G.v (S.erase i) - G.v {i}) := fun i hi hn => by
    have hoi := (rpSeq_outcome hP hR h hS hi).2.2 hn
    have hsumR : ∑ j ∈ S.erase i, rpRejectVal ρ V S i j =
        ρ * (∑ k ∈ S, V S k - V S i) + (1 - ρ) * G.v (S.erase i) := by
      simp only [rpRejectVal]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hIH i hi,
        ← Finset.add_sum_erase S (V S) hi]
      ring
    rw [hδ i, ho i i, hoi, hsumR]
    linear_combination ρ * hW
  have hle : ∀ i ∈ S, (S.card : ℝ) * δ i ≤ ρ * ∑ l ∈ S, δ l := fun i hi => by
    by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
    · have hoi := (rpSeq_outcome hP hR h hS hi).2.1 hacc
      have hz : δ i = 0 := by rw [hδ i, ho i i, hoi]; ring
      rw [hz, mul_zero]
      exact mul_nonneg hρ0 hΔ0
    · rw [hrej i hi hacc]
      have : 0 ≤ (S.card : ℝ) * (1 - ρ) * (G.v S - G.v (S.erase i) - G.v {i}) :=
        mul_nonneg (mul_nonneg hnpos.le (by linarith)) (hsuper i hi)
      linarith
  have hsumle := Finset.sum_le_sum hle
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsumle
  have hΔ : ∑ l ∈ S, δ l = 0 := by
    have h1 : ∑ l ∈ S, δ l ≤ ρ * ∑ l ∈ S, δ l := le_of_mul_le_mul_left hsumle hnpos
    by_contra hne'
    have hpos : 0 < ∑ l ∈ S, δ l := lt_of_le_of_ne hΔ0 (Ne.symm hne')
    have := mul_pos (by linarith : (0 : ℝ) < 1 - ρ) hpos
    linarith
  have hδz : ∀ i ∈ S, δ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hδ0).1 hΔ
  refine ⟨?_, fun i hi => ⟨?_, fun hn => ?_⟩⟩
  · rw [hΔ, zero_add] at hW
    exact mul_left_cancel₀ hn0 hW
  · have := hδz i hi
    rw [hδ i, ho i i] at this
    linarith
  · have e := hrej i hi hn
    rw [hδz i hi, hΔ, mul_zero, mul_zero, zero_sub] at e
    have e2 : ((S.card : ℝ) * (1 - ρ)) * (G.v S - G.v (S.erase i) - G.v {i}) = 0 := by
      linarith
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact absurd e3 (mul_pos hnpos (by linarith)).ne'
    · linarith

/-- With sequential answers and optimal proposers, the value is efficient on every `S ⊆ N`:
`∑_{k ∈ S} V(S)ₖ = v(S)` (by strong induction on `|S|`). -/
theorem rpSeq_efficient {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hV : IsRPValue G ρ σ V) (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) :
    ∀ S ⊆ G.N, ∑ k ∈ S, V S k = G.v S := by
  have key : ∀ n : ℕ, ∀ S : Finset U, S.card = n → S ⊆ G.N → ∑ k ∈ S, V S k = G.v S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp [G.v_empty]
      · exact (rpSeq_efficient_step hρ0 hρ1 hsup hV hP hR [] hS hne fun i hi =>
          ih _ (hSn ▸ Finset.card_erase_lt_of_mem hi) _ rfl
            ((Finset.erase_subset i S).trans hS)).1
  exact fun S hS => key S.card S rfl hS

/-- **Exercise 296.1(e)** (O&R, p. 296), corrected: responders answer in a fixed order. Let
`0 ≤ ρ < 1`, `v(S ∪ {i}) ≥ v(S) + v({i})`, and let `σ` with value `V` have optimal proposers
and sequentially optimal responders (stationarity is not needed). Then at every proposal node
on the path the outcome is the family `x^{S,i}` read off from `V` (`rpValueFamily`), and the
proposal is accepted unless `v(S) = v(S ∖ {i}) + v({i})`; this family satisfies (a)'s
conditions, its averages are `V`, and `V(S) = φ(S, v)` for every `S ⊆ N`. -/
theorem exercise_296_1_e {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hV : IsRPValue G ρ σ V) (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) :
    (∀ h S, S ⊆ G.N → ∀ i ∈ S,
      (∀ k ∈ S, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
          rpValueFamily G ρ V S i k) ∧
      ((∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) ∨
        G.v S = G.v (S.erase i) + G.v {i})) ∧
    IsHMCFamily G ρ (rpValueFamily G ρ V) ∧
    (∀ S ⊆ G.N, ∀ k ∈ S, avgProposal (rpValueFamily G ρ V) S k = V S k) ∧
    (∀ S ⊆ G.N, ∀ k ∈ S, V S k = shapley (subgame G S) k) := by
  have heff := rpSeq_efficient hρ0 hρ1 hsup hV hP hR
  have hnode : ∀ h S, S ⊆ G.N → ∀ i ∈ S,
      (∀ k ∈ S, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
          rpValueFamily G ρ V S i k) ∧
      ((∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) ∨
        G.v S = G.v (S.erase i) + G.v {i}) := by
    intro h S hS i hi
    have hstep := rpSeq_efficient_step hρ0 hρ1 hsup hV hP hR h hS ⟨i, hi⟩ fun l _ =>
      heff _ ((Finset.erase_subset l S).trans hS)
    obtain ⟨hii, hrj⟩ := hstep.2 i hi
    refine ⟨fun k hk => ?_, ?_⟩
    · by_cases hki : k = i
      · subst hki
        rw [hii]
        simp only [rpValueFamily, ↓reduceIte]
      · rw [(rpSeq_outcome hP hR h hS hi).1 k (Finset.mem_erase.2 ⟨hki, hk⟩)]
        simp only [rpValueFamily, hki, ↓reduceIte]
    · by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
      · exact Or.inl hacc
      · exact Or.inr (hrj hacc)
  have havg : ∀ S ⊆ G.N, ∀ k ∈ S, avgProposal (rpValueFamily G ρ V) S k = V S k := by
    intro S hS k hk
    rw [hV [] S hS k hk, rpPay_one_eq, avgProposal]
    congr 1
    exact Finset.sum_congr rfl fun i hi => ((hnode [] S hS i hi).1 k hk).symm
  have hx : IsHMCFamily G ρ (rpValueFamily G ρ V) := by
    refine ⟨fun S _ i hi => ?_, fun S hS i _ j hj hji => ?_⟩
    · change ∑ j ∈ S, rpValueFamily G ρ V S i j = G.v S
      have hoff : ∀ j ∈ S.erase i, rpValueFamily G ρ V S i j = rpRejectVal ρ V S i j :=
        fun j hj => by simp only [rpValueFamily, Finset.ne_of_mem_erase hj, ↓reduceIte]
      rw [← Finset.add_sum_erase S _ hi, Finset.sum_congr rfl hoff]
      simp only [rpValueFamily, ↓reduceIte]
      ring
    · have e1 : rpValueFamily G ρ V S i j = rpRejectVal ρ V S i j := by
        simp only [rpValueFamily, hji, ↓reduceIte]
      rw [e1, rejectValue, havg S hS j hj, havg (S.erase i)
        ((Finset.erase_subset i S).trans hS) j (Finset.mem_erase.2 ⟨hji, hj⟩)]
      rfl
  refine ⟨hnode, hx, havg, fun S hS k hk => ?_⟩
  rw [← havg S hS k hk]
  exact exercise_296_1_e_unique hρ1 hx S hS k hk

/-- **Exercise 296.1(e)** (O&R, p. 296). Let `0 ≤ ρ < 1` and `v(S ∪ {i}) ≥ v(S) + v({i})`. In
every stationary subgame perfect equilibrium (responders answering in a fixed order) the value
of every player `k ∈ N` is his Shapley value, and so is his expected payoff, the limit of the
`T`-period expected payoffs (payoff `0` for unended plays), after every history. -/
theorem exercise_296_1_e_stationary {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hσ : IsRPStationarySPE G ρ σ V rank) :
    (∀ k ∈ G.N, V G.N k = shapley G k) ∧ ∀ h k, k ∈ G.N →
      Filter.Tendsto (fun T => rpPay G ρ σ (fun _ _ _ => 0) T h G.N k) Filter.atTop
        (nhds (shapley G k)) := by
  obtain ⟨_, hV, hP, hR⟩ := hσ
  have hsh := (exercise_296_1_e hρ0 hρ1 hsup hV hP hR).2.2.2
  have hN : ∀ k ∈ G.N, V G.N k = shapley G k := fun k hk => by
    rw [hsh G.N subset_rfl k hk, subgame_self]
  refine ⟨hN, fun h k hk => ?_⟩
  rw [← hN k hk]
  refine rpPay_tendsto_value hρ0 hρ1 hV (M := ∑ S' ∈ G.N.powerset, |V S' k|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun _ S' hS' _ => ?_) h G.N subset_rfl hk
  rw [zero_sub, abs_neg]
  exact Finset.single_le_sum (f := fun S' => |V S' k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.2 hS')

/-! ### Simultaneous answers: a counterexample -/

/-- The three-player unanimity game `v(S) = 1` iff `S = N` used in the counterexample. -/
def rpSimGame : TUGame (Fin 3) := unanimityGame Finset.univ Finset.univ 1

/-- The profile of the counterexample: `j` proposes `v(S)` for himself and `0` for the others,
and accepts iff his offer is nonnegative, except with all three active, where he rejects
everything. -/
noncomputable def rpSimProfile (j : Fin 3) : RPStrategy (Fin 3) where
  propose := fun _ S k => if k = j then rpSimGame.v S else 0
  respond := fun _ S _ y => if S.card = 3 then false else decide (0 ≤ y j)

/-- The worth in the counterexample game. -/
theorem rpSim_v (S : Finset (Fin 3)) :
    rpSimGame.v S = if (Finset.univ : Finset (Fin 3)).Nonempty ∧ Finset.univ ⊆ S then 1 else 0 :=
  rfl

/-- Coalitions other than `N` have worth `0`. -/
theorem rpSim_v_zero {S : Finset (Fin 3)} (hS : S.card ≠ 3) : rpSimGame.v S = 0 := by
  rw [rpSim_v]
  split_ifs with hT
  · exfalso
    apply hS
    rw [Finset.univ_subset_iff.1 hT.2]
    simp
  · rfl

/-- `v(N) = 1`. -/
theorem rpSim_v_univ : rpSimGame.v Finset.univ = 1 := by
  rw [rpSim_v]
  simp

/-- Worths are nonnegative. -/
theorem rpSim_v_nonneg (S : Finset (Fin 3)) : 0 ≤ rpSimGame.v S := by
  rw [rpSim_v]
  split_ifs <;> norm_num

/-- With value `0`, a rejected proposal gives everybody `0`. -/
theorem rpSim_outcome (ρ : ℝ) (σ' : Fin 3 → RPStrategy (Fin 3)) (h : List (RPEvent (Fin 3)))
    (S : Finset (Fin 3)) (i : Fin 3) (y : Fin 3 → ℝ) (k : Fin 3) :
    rpOutcome rpSimGame ρ σ' (rpValFn fun _ _ => 0) h S i y k =
      if ∀ j ∈ S.erase i, (σ' j).respond h S i y = true then y k else 0 := by
  have hk : rpSimGame.v {k} = 0 := rpSim_v_zero (by simp)
  unfold rpOutcome
  by_cases hacc : ∀ j ∈ S.erase i, (σ' j).respond h S i y = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hacc), ite_eq_left_of_eq_true _ _ (eq_true hacc)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc),
      ite_eq_right_of_eq_false _ _ (eq_false hacc)]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte, hk, rpValFn, mul_zero, add_zero]
    · simp only [hik, ↓reduceIte, rpValFn, mul_zero, add_zero]

/-- With all three active, a proposal is rejected even if one responder deviates. -/
theorem rpSim_reject3 {S : Finset (Fin 3)} (hS : S.card = 3) {i j : Fin 3}
    (σ' : Fin 3 → RPStrategy (Fin 3)) (hσ' : ∀ l, l ≠ j → σ' l = rpSimProfile l)
    (h : List (RPEvent (Fin 3))) (y : Fin 3 → ℝ) :
    ¬ ∀ l ∈ S.erase i, (σ' l).respond h S i y = true := by
  intro hall
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := i)
  have h2 := Finset.pred_card_le_card_erase (s := S.erase i) (a := j)
  obtain ⟨l, hl⟩ : ((S.erase i).erase j).Nonempty := Finset.card_pos.1 (by omega)
  have e := hall l (Finset.mem_of_mem_erase hl)
  rw [hσ' l (Finset.ne_of_mem_erase hl)] at e
  simp [rpSimProfile, hS] at e

/-- On the path of the counterexample profile everybody gets `0`. -/
theorem rpSim_term (ρ : ℝ) (h : List (RPEvent (Fin 3))) (S : Finset (Fin 3)) (i k : Fin 3) :
    rpOutcome rpSimGame ρ rpSimProfile (rpValFn fun _ _ => 0) h S i
      ((rpSimProfile i).propose h S) k = 0 := by
  rw [rpSim_outcome]
  by_cases hS : S.card = 3
  · split_ifs with hacc
    · exact absurd hacc (rpSim_reject3 hS rpSimProfile (j := i) (fun _ _ => rfl) h _)
    · rfl
  · have hv : rpSimGame.v S = 0 := rpSim_v_zero hS
    split_ifs <;> simp [rpSimProfile, hv]

/-- **Exercise 296.1(e)** (O&R, p. 296), the printed statement is false if the responders answer
simultaneously. For every `0 ≤ ρ < 1` there is a three-player game satisfying the book's
hypotheses (`v(S ∪ {i}) ≥ v(S) + v({i})`, `v ≥ 0`) and a stationary profile with value `V`
whose proposers are optimal and whose responders are a Nash equilibrium at every proposal node,
but whose value is not efficient and not the Shapley value: with all three active everybody
rejects everything (a single acceptance changes nothing), so `V ≡ 0`. -/
theorem exercise_296_1_e_simultaneous_false : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
    ∃ (G : TUGame (Fin 3)) (σ : Fin 3 → RPStrategy (Fin 3)) (V : Finset (Fin 3) → Fin 3 → ℝ),
      (∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S)) ∧
      (∀ S, 0 ≤ G.v S) ∧ IsRPStationary σ ∧ IsRPValue G ρ σ V ∧
      IsRPProposerOptimal G ρ σ V ∧ IsRPSimResponderOptimal G ρ σ V ∧
      ∑ k ∈ G.N, V G.N k < G.v G.N ∧ ¬ ∀ k ∈ G.N, V G.N k = shapley G k := by
  intro ρ _ _
  refine ⟨rpSimGame, rpSimProfile, fun _ _ => 0, ?_, rpSim_v_nonneg,
    fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ i _ hiS
    have hS3 : S.card ≠ 3 := by
      intro h3
      have := Finset.eq_univ_of_card S (by simpa using h3)
      exact hiS (this ▸ Finset.mem_univ i)
    rw [rpSim_v_zero hS3, rpSim_v_zero (by simp)]
    simpa using rpSim_v_nonneg (insert i S)
  · intro h S _ k _
    rw [rpPay_one_eq, Finset.sum_eq_zero fun i _ => rpSim_term ρ h S i k, mul_zero]
  · intro h S _ i hi
    refine ⟨?_, fun z hz => ?_⟩
    · change ∑ k ∈ S, (if k = i then rpSimGame.v S else 0) = rpSimGame.v S
      simp [hi]
    · rw [rpSim_outcome, rpSim_term]
      split_ifs with hacc
      · by_cases hS3 : S.card = 3
        · exact absurd hacc (rpSim_reject3 hS3 rpSimProfile (j := i) (fun _ _ => rfl) h z)
        · have hz' : ∑ k ∈ S, z k = rpSimGame.v S := hz
          rw [← Finset.add_sum_erase S _ hi, rpSim_v_zero hS3] at hz'
          have hnn : 0 ≤ ∑ k ∈ S.erase i, z k := Finset.sum_nonneg fun j hj => by
            have e := hacc j hj
            simpa [rpSimProfile, hS3] using e
          linarith
      · exact le_rfl
  · intro h S _ i _ y j hj τ
    rw [rpSim_outcome, rpSim_outcome]
    have hupd : ∀ l, l ≠ j → Function.update rpSimProfile j τ l = rpSimProfile l :=
      fun l hl => Function.update_of_ne hl _ _
    split_ifs with h1 h2 h2
    · exact le_rfl
    · by_contra hlt
      have hpos : 0 < y j := lt_of_not_ge hlt
      by_cases hS3 : S.card = 3
      · exact rpSim_reject3 hS3 _ hupd h y h1
      · apply h2
        intro l hl
        by_cases hlj : l = j
        · subst hlj
          simp [rpSimProfile, hS3, hpos.le]
        · rw [← hupd l hlj]
          exact h1 l hl
    · have e := h2 j hj
      by_cases hS3 : S.card = 3
      · simp [rpSimProfile, hS3] at e
      · simpa [rpSimProfile, hS3] using e
    · exact le_rfl
  · change ∑ k ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) < rpSimGame.v Finset.univ
    rw [Finset.sum_const_zero, rpSim_v_univ]
    norm_num
  · intro hall
    have he := shapley_efficient rpSimGame
    rw [← Finset.sum_congr rfl hall] at he
    change ∑ k ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) = rpSimGame.v Finset.univ at he
    rw [Finset.sum_const_zero, rpSim_v_univ] at he
    norm_num at he

/-- **Exercise 296.1(e)** (O&R, p. 296). The counterexample profile violates the sequential
responder conditions for every order of the responders: with all three active, the last
responder rejects an offer above his continuation value `0`. -/
theorem exercise_296_1_e_simultaneous_not_seq (ρ : ℝ) (rank : Fin 3 → ℕ) :
    ¬ IsRPSeqResponderOptimal rpSimGame ρ rpSimProfile (fun _ _ => 0) rank := by
  intro hR
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image ((Finset.univ : Finset (Fin 3)).erase 0) rank ⟨1, by decide⟩
  have e := (hR [] Finset.univ subset_rfl 0 (Finset.mem_univ 0) (fun _ => 1) j hj
    fun l hl hlt => absurd (hmax l hl) (not_le.2 hlt)).2 (by simp [rpSimProfile])
  norm_num [rpRejectVal] at e

end OR.ShapleyValue
