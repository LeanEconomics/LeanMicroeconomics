/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMachineGames.Examples
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Best responses to a finite machine (O&R §9.3, pp. 168-169)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.3, pp. 168-169: the decision
problem of a player facing a finite machine, Lemma 168.1, Lemma 168.2 and Exercise 169.1. Two
players `Fin 2` (except in Exercise 169.1); book period `t` is Lean index `t - 1`.

## The opponent of a finite machine (a finite discounted Markov decision problem)

Player `j = opp i` faces the machine `M = ⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩` of player `i` (finitely many states,
finitely many actions of `j`). `bellmanOp δ u M` is the Bellman operator
`V ↦ (q ↦ max_x [(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))])`; it is a `δ`-contraction in the sup
metric (`bellmanOp_contracting`), so it has a unique fixed point (`exists_bellman_fixedPoint`,
`bellman_fixedPoint_unique`, Banach's theorem from Mathlib). `brActions δ u M V q` is O&R's `Aⱼ(q)`
(the maximisers), `brSlack` the loss of an action. Every strategy of `j` yields at most `V(qᵢ⁰)`,
less `δᵗ` times the loss of its period-`t` action (`br_payoff_le`); a strategy playing from `Aⱼ`
along its own path attains `V(qᵢ⁰)` (`br_payoff_eq`); `brMachine M σ` implements a policy `σ`
with the states of `M` (`br_payoff_brMachine`). Hence `V(q)` is the largest payoff from state `q`
(`br_isGreatest`, `claim_9_3_b`), best responses are characterised (`claim_9_3_c`) and one is
implemented with `c(Mᵢ)` states (`claim_9_3_d`).

## Results

* `claim_9_3_a`, `lemma_168_1`: an unused state can be removed without changing the outcome path,
  so in a Nash equilibrium of a machine game every state is used.
* `lemma_168_2` (finite action sets): in a Nash equilibrium `c(M₁*) = c(M₂*)` and the executed
  strategy pair is a Nash equilibrium of the δ-discounted repeated game; `lemma_168_2_br`: the
  form used later (`Uⱼ = V(qᵢ⁰)`, and for `δ > 0` every equilibrium action of `j` lies in
  `Aⱼ(qᵢᵗ)`).
* `exercise_169_1`: machine games with `n` players (`NMachine`, transitions read the other players'
  actions; `nLexGame`, a machine game by `nLexGame_isNMachineGame`) and a three-player game with a
  Nash equilibrium of complexities `(2, 2, 1)`.

## Departures (docs/corrections.md)

* The Derman step (`max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` is attained) needs finite action sets: with compact
  action sets `[0, 1]` and continuous payoffs the maximum need not exist
  (`claim_9_3_b_printed_false`); Lemma 168.2 is proved with finite action sets.
* `Aⱼ(q)` must maximise `(1 − δ) uⱼ + δ Vⱼ ∘ τᵢ` (with the normalised `Vⱼ = max Uⱼ`), not the
  printed `uⱼ + δ Vⱼ ∘ τᵢ` (`claim_9_3_c_book_set_false`); and the "only if" of the
  characterisation holds only at the states reached on the strategy's own path
  (`claim_9_3_c_printed_false`). For the "only if" `δ > 0` is needed.
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Outcomes of a two-player profile -/

/-- The outcome in which player `i` plays `y` and his opponent plays `x`. -/
def mkProf (i : Fin 2) (y : A i) (x : A (opp i)) : Profile A := fun k =>
  if h : k = i then h ▸ y else ((eq_or_eq_opp i k).resolve_left h) ▸ x

theorem mkProf_self (i : Fin 2) (y : A i) (x : A (opp i)) : mkProf i y x i = y := by
  simp [mkProf]

theorem mkProf_opp (i : Fin 2) (y : A i) (x : A (opp i)) : mkProf i y x (opp i) = x := by
  unfold mkProf
  split_ifs with h
  · exact absurd h (opp_ne i)
  · rfl

theorem mkProf_eq (i : Fin 2) (a : Profile A) : mkProf i (a i) (a (opp i)) = a :=
  pd_ext i (mkProf_self _ _ _) (mkProf_opp _ _ _)

/-- A unilateral change of player `i`'s strategy that agrees with his strategy at every history
on the outcome path does not change the outcome path. -/
theorem outcome_update_of_onPath (s : RProfile A) (i : Fin 2) (f : RStrategy A i)
    (hf : ∀ t, f (seqPrefix (outcome s) t) = s i (seqPrefix (outcome s) t)) :
    outcome (Function.update s i f) = outcome s := by
  have hp : ∀ t, play (Function.update s i f) (seqPrefix (outcome s) t) = outcome s t := by
    intro t
    have e : outcome s t = play s (seqPrefix (outcome s) t) := by
      change play s (histFrom s [] t) = _
      rw [histFrom_eq, List.nil_append]
      rfl
    rw [e]
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [play, Function.update_self]
      exact hf t
    · simp only [play, Function.update_of_ne hk]
  have hh : ∀ t, histFrom (Function.update s i f) [] t = seqPrefix (outcome s) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hq : pathFrom (Function.update s i f) [] t = outcome s t := by
        unfold pathFrom
        rw [ih, hp]
      rw [histFrom_succ', ih, seqPrefix_succ, hq]
  funext t
  change play _ (histFrom _ [] t) = _
  rw [hh, hp]

/-! ## The decision problem of the opponent of a finite machine -/

variable {Q : Type*}

/-- Player `opp i`'s payoff in a period in which player `i`'s machine `M` is in state `q` and he
plays `x`. -/
def brReward (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (q : Q)
    (x : A (opp i)) : ℝ :=
  u (opp i) (mkProf i (M.out q) x)

/-- The (normalised) Bellman objective `(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))` of the opponent
`j = opp i` of the machine `M`. -/
def brObj (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (V : Q → ℝ)
    (q : Q) (x : A (opp i)) : ℝ :=
  (1 - δ) * brReward u M q x + δ * V (M.trans q x)

/-- The Bellman operator `V ↦ (q ↦ max_x [(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))])` of the
opponent of `M` (finitely many actions). -/
noncomputable def bellmanOp {i : Fin 2} [Fintype (A (opp i))] [Nonempty (A (opp i))] (δ : ℝ)
    (u : Fin 2 → Profile A → ℝ) (M : MMachine A i Q) (V : Q → ℝ) : Q → ℝ :=
  fun q => Finset.univ.sup' Finset.univ_nonempty (brObj δ u M V q)

/-- O&R's `Aⱼ(q)` (p. 168), normalised: the maximisers of the Bellman objective at state `q`. -/
def brActions (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (V : Q → ℝ)
    (q : Q) : Set (A (opp i)) :=
  {x | ∀ y, brObj δ u M V q y ≤ brObj δ u M V q x}

/-- The loss `V(q) − [(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))]` of the action `x` at state `q`. -/
def brSlack (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (V : Q → ℝ)
    (q : Q) (x : A (opp i)) : ℝ :=
  V q - brObj δ u M V q x

/-- The state of player `i`'s machine `M` in period `t` of the outcome path of `s`. -/
def brState {i : Fin 2} (M : MMachine A i Q) (s : RProfile A) (t : ℕ) : Q :=
  M.state ((seqPrefix (outcome s) t).map fun a => a (opp i))

variable {i : Fin 2} [Fintype (A (opp i))] [Nonempty (A (opp i))] {δ : ℝ}
  {u : Fin 2 → Profile A → ℝ} {M : MMachine A i Q}

/-- The Bellman operator moves values by at most `δ` times their sup distance. -/
theorem bellmanOp_dist_le [Fintype Q] (h0 : 0 ≤ δ) (V W : Q → ℝ) :
    dist (bellmanOp δ u M V) (bellmanOp δ u M W) ≤ δ * dist V W := by
  refine (dist_pi_le_iff (mul_nonneg h0 dist_nonneg)).2 fun q => ?_
  have key : ∀ V W : Q → ℝ, bellmanOp δ u M V q ≤ bellmanOp δ u M W q + δ * dist V W := by
    intro V W
    refine Finset.sup'_le _ _ fun x _ => ?_
    have h1 : brObj δ u M W q x ≤ bellmanOp δ u M W q :=
      Finset.le_sup' (brObj δ u M W q) (Finset.mem_univ x)
    have h2 : V (M.trans q x) - W (M.trans q x) ≤ dist V W :=
      (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist V W _))
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    simp only [brObj] at h1 ⊢
    linarith
  rw [Real.dist_eq, abs_le]
  constructor
  · have := key W V
    rw [dist_comm] at this
    linarith
  · have := key V W
    linarith

/-- For `0 ≤ δ < 1` the Bellman operator is a contraction (sup metric, finitely many states). -/
theorem bellmanOp_contracting [Fintype Q] (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ContractingWith ⟨δ, h0⟩ (bellmanOp δ u M) :=
  ⟨(NNReal.coe_lt_coe (r₁ := ⟨δ, h0⟩) (r₂ := 1)).1 h1,
    LipschitzWith.of_dist_le_mul fun V W => bellmanOp_dist_le h0 V W⟩

/-- The Bellman equation has a solution (Banach's fixed point theorem). -/
theorem exists_bellman_fixedPoint [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ V : Q → ℝ, bellmanOp δ u M V = V := by
  let _ : Fintype Q := Fintype.ofFinite Q
  exact ⟨_, (bellmanOp_contracting h0 h1).fixedPoint_isFixedPt⟩

/-- The solution of the Bellman equation is unique. -/
theorem bellman_fixedPoint_unique [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {V W : Q → ℝ}
    (hV : bellmanOp δ u M V = V) (hW : bellmanOp δ u M W = W) : V = W := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have h := bellmanOp_dist_le (u := u) (M := M) h0 V W
  rw [hV, hW] at h
  have : dist V W ≤ 0 := by nlinarith [dist_nonneg (x := V) (y := W)]
  exact dist_le_zero.1 this

/-- At a solution of the Bellman equation every action has a nonnegative loss. -/
theorem brSlack_nonneg {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (q : Q) (x : A (opp i)) :
    0 ≤ brSlack δ u M V q x := by
  have h : brObj δ u M V q x ≤ bellmanOp δ u M V q :=
    Finset.le_sup' (brObj δ u M V q) (Finset.mem_univ x)
  rw [hV] at h
  simp only [brSlack]
  linarith

/-- At a solution of the Bellman equation, `x ∈ Aⱼ(q)` iff `x` has zero loss. -/
theorem mem_brActions_iff {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (q : Q) (x : A (opp i)) :
    x ∈ brActions δ u M V q ↔ brSlack δ u M V q x = 0 := by
  have hq : V q = bellmanOp δ u M V q := by rw [hV]
  constructor
  · intro hx
    have h1 : bellmanOp δ u M V q ≤ brObj δ u M V q x := Finset.sup'_le _ _ fun y _ => hx y
    have h2 := brSlack_nonneg hV q x
    simp only [brSlack] at h2 ⊢
    linarith
  · intro hx y
    have h1 : brObj δ u M V q y ≤ bellmanOp δ u M V q :=
      Finset.le_sup' (brObj δ u M V q) (Finset.mem_univ y)
    simp only [brSlack] at hx
    linarith

omit [Fintype (A (opp i))] in
/-- With finitely many actions, `Aⱼ(q)` is nonempty at every state: there is a policy choosing a
member of `Aⱼ(q)` at each state. -/
theorem exists_brPolicy [Finite (A (opp i))] (V : Q → ℝ) :
    ∃ σ : Q → A (opp i), ∀ q, σ q ∈ brActions δ u M V q := by
  let _ : Fintype (A (opp i)) := Fintype.ofFinite _
  have h : ∀ q, ∃ x, x ∈ brActions δ u M V q := fun q => by
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (brObj δ u M V q)
      Finset.univ_nonempty
    exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩
  exact ⟨fun q => (h q).choose, fun q => (h q).choose_spec⟩

/-- A solution of the Bellman equation on finitely many states is bounded. -/
theorem abs_le_sum_abs [Fintype Q] (V : Q → ℝ) (q : Q) : |V q| ≤ ∑ q', |V q'| :=
  Finset.single_le_sum (f := fun q' => |V q'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)

/-- **Upper bound.** Against `M`, every strategy of `j = opp i` yields at most `V(qᵢ⁰)`, and at most
`V(qᵢ⁰) − δᵗ` times the loss of its period-`t` action. -/
theorem br_payoff_le [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (t : ℕ) :
    discValue δ u s (opp i) ≤
      V M.init - δ ^ t * brSlack δ u M V (brState M s t) (outcome s t (opp i)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  refine disc_le_machine h0 h1 hu M V (abs_le_sum_abs V) (brSlack δ u M V)
    (fun q x => brSlack_nonneg hV q x) (fun q a ha => ?_) s hs t
  simp only [brSlack, brObj, brReward, ← ha, mkProf_eq]
  linarith

/-- Against `M`, every strategy of `j = opp i` yields at most `V(qᵢ⁰)`. -/
theorem br_payoff_le_value [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) : discValue δ u s (opp i) ≤ V M.init := by
  have h := br_payoff_le h0 h1 hu hV s hs 0
  have := brSlack_nonneg hV (brState M s 0) (outcome s 0 (opp i))
  simp only [pow_zero, one_mul] at h
  linarith

/-- **Attainment.** A strategy of `j` whose action in every period of its own outcome path lies in
`Aⱼ(qᵢᵗ)` yields `V(qᵢ⁰)`. -/
theorem br_payoff_eq [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)))
    (hc : ∀ t, outcome s t (opp i) ∈ brActions δ u M V (brState M s t)) :
    discValue δ u s (opp i) = V M.init := by
  let _ : Fintype Q := Fintype.ofFinite Q
  refine disc_eq_of_bellman (w := fun t => u (opp i) (outcome s t))
    (V := fun t => V (brState M s t)) h0 h1 ⟨B, fun t => hu _⟩
    ⟨_, fun t => abs_le_sum_abs V _⟩ fun t => ?_
  have hm := outcome_machine M s hs t
  have hz := (mem_brActions_iff hV _ _).1 (hc t)
  have hp : mkProf i (M.out (brState M s t)) (outcome s t (opp i)) = outcome s t := by
    rw [show M.out (brState M s t) = outcome s t i from hm.1.symm, mkProf_eq]
  simp only [brSlack, brObj, brReward, hp] at hz
  change (1 - δ) * u (opp i) (outcome s t) + δ * V (brState M s (t + 1)) = V (brState M s t)
  rw [show brState M s (t + 1) = M.trans (brState M s t) (outcome s t (opp i)) from hm.2]
  linarith

/-- **Conserving on the path.** For `δ > 0`, a strategy of `j` that yields at least `V(qᵢ⁰)` plays
a member of `Aⱼ(qᵢᵗ)` in every period of its own outcome path. -/
theorem br_conserving [Finite Q] (hδ : 0 < δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (hopt : V M.init ≤ discValue δ u s (opp i))
    (t : ℕ) : outcome s t (opp i) ∈ brActions δ u M V (brState M s t) := by
  have h := br_payoff_le hδ.le h1 hu hV s hs t
  have hn := brSlack_nonneg hV (brState M s t) (outcome s t (opp i))
  have hp := pow_pos hδ t
  refine (mem_brActions_iff hV _ _).2 (le_antisymm ?_ hn)
  by_contra hc
  push Not at hc
  nlinarith

/-- The machine of `j = opp i` that implements the stationary policy `σ` against `M` (O&R,
p. 169): states `Qᵢ`, initial state `qᵢ⁰`, output `σ`, transition `(q, x) ↦ τᵢ(q, σ(q))`. -/
def brMachine (M : MMachine A i Q) (σ : Q → A (opp i)) : MMachine A (opp i) Q :=
  ⟨M.init, σ, fun q _ => M.trans q (σ q)⟩

omit [Fintype (A (opp i))] [Nonempty (A (opp i))] in
/-- Against `M`, the machine `brMachine M σ` plays `σ(qᵢᵗ)` in every period. -/
theorem outcome_brMachine (σ : Q → A (opp i)) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (t : ℕ) :
    let s' := Function.update s (opp i)
      (fun h => (brMachine M σ).act (h.map fun a => a (opp (opp i))))
    outcome s' t (opp i) = σ (brState M s' t) := by
  intro s'
  have hsM : ∀ h, s' i h = M.act (h.map fun a => a (opp i)) := fun h => by
    simp only [s', Function.update_of_ne (opp_ne i).symm, hs]
  have hsN : ∀ h, s' (opp i) h = (brMachine M σ).act (h.map fun a => a (opp (opp i))) :=
    fun h => by simp only [s', Function.update_self]
  have key : ∀ t, (brMachine M σ).state ((seqPrefix (outcome s') t).map
      fun a => a (opp (opp i))) = brState M s' t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have e : brState M s' (t + 1) = M.trans (brState M s' t) (outcome s' t (opp i)) :=
        (outcome_machine M s' hsM t).2
      have o : outcome s' t (opp i) = σ ((brMachine M σ).state ((seqPrefix (outcome s') t).map
          fun a => a (opp (opp i)))) := (outcome_machine (brMachine M σ) s' hsN t).1
      rw [(outcome_machine (brMachine M σ) s' hsN t).2, e, o, ih]
      rfl
  rw [(outcome_machine (brMachine M σ) s' hsN t).1, ← key t]
  rfl

/-- The machine implementing a policy that chooses from `Aⱼ(q)` at every state attains
`V(qᵢ⁰)`. -/
theorem br_payoff_brMachine [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V)
    {σ : Q → A (opp i)} (hσ : ∀ q, σ q ∈ brActions δ u M V q) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    discValue δ u (Function.update s (opp i)
      (fun h => (brMachine M σ).act (h.map fun a => a (opp (opp i))))) (opp i) = V M.init := by
  refine br_payoff_eq h0 h1 hu hV _ (fun h => ?_) fun t => ?_
  · simp only [Function.update_of_ne (opp_ne i).symm, hs]
  · rw [outcome_brMachine σ s hs t]
    exact hσ _

omit [Fintype (A (opp i))] [Nonempty (A (opp i))] in
/-- A deviation of `j = opp i` leaves player `i` following his machine. -/
theorem update_opp_follows (s : RProfile A) (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)))
    (τ : RStrategy A (opp i)) (h : RHist A) :
    Function.update s (opp i) τ i h = M.act (h.map fun a => a (opp i)) := by
  rw [Function.update_of_ne (opp_ne i).symm, hs]

/-- **Value of the decision problem.** For a solution `V` of the Bellman equation, `V(qᵢ⁰)` is the
largest payoff `j = opp i` can obtain against `M`, and it is attained. -/
theorem br_isGreatest [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    IsGreatest (Set.range fun τ : RStrategy A (opp i) =>
      discValue δ u (Function.update s (opp i) τ) (opp i)) (V M.init) := by
  obtain ⟨σ, hσ⟩ := exists_brPolicy (δ := δ) (u := u) (M := M) V
  refine ⟨⟨_, br_payoff_brMachine h0 h1 hu hV hσ s hs⟩, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact br_payoff_le_value h0 h1 hu hV _ (update_opp_follows s hs τ)

/-- **Claim** (O&R, §9.3, p. 168, citing Derman 1970). With finitely many actions, player `j`'s
problem `max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` against a finite machine has a solution. Precisely: the Bellman
equation has a solution `V` (`exists_bellman_fixedPoint`), and for every state `q`,
`V(q) = max_{sⱼ} Uⱼ(Mᵢ*(q), sⱼ)`, the maximum being attained (`Mᵢ*(q)` is `M.startAt q`, the
machine started in state `q`; for `q = qᵢ⁰` it is `M` itself). -/
theorem claim_9_3_b [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B) :
    ∃ V : Q → ℝ, bellmanOp δ u M V = V ∧ ∀ q (s : RProfile A),
      (∀ h, s i h = (M.startAt q).act (h.map fun a => a (opp i))) →
      IsGreatest (Set.range fun τ : RStrategy A (opp i) =>
        discValue δ u (Function.update s (opp i) τ) (opp i)) (V q) := by
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u) (M := M) h0 h1
  exact ⟨V, hV, fun q s hs => br_isGreatest (M := M.startAt q) h0 h1 hu hV s hs⟩

/-- **Claim** (O&R, §9.3, p. 168), "if" direction. A strategy of `j` that plays a member of
`Aⱼ(qᵢᵗ)` in every period of its outcome path is a best response to `M` (for `0 ≤ δ < 1`). -/
theorem claim_9_3_c_if [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)))
    (hc : ∀ t, outcome s t (opp i) ∈ brActions δ u M V (brState M s t))
    (τ : RStrategy A (opp i)) :
    discValue δ u (Function.update s (opp i) τ) (opp i) ≤ discValue δ u s (opp i) := by
  rw [br_payoff_eq h0 h1 hu hV s hs hc]
  exact br_payoff_le_value h0 h1 hu hV _ (update_opp_follows s hs τ)

/-- **Claim** (O&R, §9.3, p. 168). For `0 < δ < 1`, a strategy `sⱼ` of `j` is a best response to
the strategy of the finite machine `M` iff the action it plays when `M` is in state `q` is a
member of `Aⱼ(q)`, the "only if" holding at the states `qᵢᵗ` of `sⱼ`'s own outcome path (the
printed "only if" at every state is false: `claim_9_3_c_printed_false`). Here `Aⱼ(q)` is the
argmax of the normalised objective `(1 − δ) uⱼ + δ Vⱼ ∘ τᵢ` (`claim_9_3_c_book_set_false`). -/
theorem claim_9_3_c [Finite Q] (hδ : 0 < δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    (∀ τ : RStrategy A (opp i),
      discValue δ u (Function.update s (opp i) τ) (opp i) ≤ discValue δ u s (opp i)) ↔
      ∀ t, outcome s t (opp i) ∈ brActions δ u M V (brState M s t) := by
  refine ⟨fun hopt t => br_conserving hδ h1 hu hV s hs ?_ t,
    fun hc τ => claim_9_3_c_if hδ.le h1 hu hV s hs hc τ⟩
  obtain ⟨⟨τ, hτ⟩, -⟩ := br_isGreatest hδ.le h1 hu hV s hs
  rw [← hτ]
  exact hopt τ

omit [Fintype (A (opp i))] in
/-- **Claim** (O&R, §9.3, pp. 168-169). There is a best response of `j` to the finite machine `M`
implemented by a machine with the same states as `M` (so `c(Mᵢ*)` states): initial state `qᵢ⁰`,
output a policy `a*ⱼ` choosing from `Aⱼ(q)`, transition `τⱼ(q, x) = τᵢ(q, fⱼ(q))`. -/
theorem claim_9_3_d [Finite Q] [Finite (A (opp i))] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B)
    (s : RProfile A) (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    ∃ N : MMachine A (opp i) Q, N.init = M.init ∧ (∀ q x, N.trans q x = M.trans q (N.out q)) ∧
      ∀ τ : RStrategy A (opp i), discValue δ u (Function.update s (opp i) τ) (opp i) ≤
        discValue δ u (Function.update s (opp i)
          (fun h => N.act (h.map fun a => a (opp (opp i))))) (opp i) := by
  let _ : Fintype (A (opp i)) := Fintype.ofFinite _
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u) (M := M) h0 h1
  obtain ⟨σ, hσ⟩ := exists_brPolicy (δ := δ) (u := u) (M := M) V
  refine ⟨brMachine M σ, rfl, fun _ _ => rfl, fun τ => ?_⟩
  rw [br_payoff_brMachine h0 h1 hu hV hσ s hs]
  exact br_payoff_le_value h0 h1 hu hV _ (update_opp_follows s hs τ)

/-! ## The characterisation of best responses as printed -/

/-- The objective printed on p. 168, `uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))` (payoff not normalised). -/
def bookObj (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (M : MMachine A i Q) (V : Q → ℝ) (q : Q)
    (x : A (opp i)) : ℝ :=
  u (opp i) (mkProf i (M.out q) x) + δ * V (M.trans q x)

/-- Player `0`'s machine of the normalisation counterexample: in state `0` he plays `0` and stays
while player `1` plays `1`; otherwise he moves to the absorbing state `1`, where he plays `1`. -/
def bookM : MMachine PDA 0 (Fin 2) := ⟨0, fun q => q, fun q x => if q = 0 ∧ x = 1 then 0 else 1⟩

/-- Player `1`'s payoffs of the normalisation counterexample: `1` for `(0, 0)`, `1/2` for `(0, 1)`,
`0` when player `0` plays `1`. -/
noncomputable def uB : Fin 2 → Profile PDA → ℝ :=
  fun _ a => if a 0 = 0 then (if a (opp 0) = 1 then 1 / 2 else 1) else 0

/-- The profile of the counterexamples: player `0` follows the machine `M`, player `1` always
plays `0`. -/
def followAndZero (M : MMachine PDA 0 (Fin 2)) : RProfile PDA :=
  fun k h => if k = 0 then M.act (h.map fun a => a (opp 0)) else 0

theorem followAndZero_zero (M : MMachine PDA 0 (Fin 2)) (h : RHist PDA) :
    followAndZero M 0 h = M.act (h.map fun a => a (opp 0)) := rfl

theorem followAndZero_opp (M : MMachine PDA 0 (Fin 2)) (h : RHist PDA) :
    followAndZero M (opp 0) h = 0 := by
  simp [followAndZero, opp_ne]

theorem outcome_followAndZero (M : MMachine PDA 0 (Fin 2)) (t : ℕ) :
    outcome (followAndZero M) t (opp 0) = 0 :=
  followAndZero_opp M (histFrom (followAndZero M) [] t)

/-- The book's objective, unlike the normalised one, can select a wrong action. -/
theorem brReward_uB (q x : Fin 2) :
    brReward uB bookM q x = if q = 0 then (if x = 1 then 1 / 2 else 1) else 0 := by
  simp only [brReward, uB, mkProf_self, mkProf_opp]
  rfl

/-- **Claim** (O&R, §9.3, p. 168), with the set `Aⱼ(q)` as printed (maximisers of
`uⱼ(fᵢ(q), aⱼ) + δVⱼ(τᵢ(q, aⱼ))`, with `Vⱼ` the normalised value `max Uⱼ`), is false: the payoff
term must be weighted by `1 − δ`. For `δ = 3/4`, the machine `bookM` and the payoffs `uB`, the
values are `Vⱼ = (1/2, 0)` (the Bellman equation holds, so by `claim_9_3_b` they are the maximal
payoffs from each state); the strategy "always `0`" plays a member of the printed `Aⱼ(q)` in every
period, yet it is not a best response. -/
theorem claim_9_3_c_book_set_false :
    bellmanOp (3 / 4) uB bookM ![1 / 2, 0] = ![1 / 2, 0] ∧
    (∀ t, ∀ y, bookObj (3 / 4) uB bookM ![1 / 2, 0] (brState bookM (followAndZero bookM) t) y ≤
      bookObj (3 / 4) uB bookM ![1 / 2, 0] (brState bookM (followAndZero bookM) t)
        (outcome (followAndZero bookM) t (opp 0))) ∧
    ¬ ∀ τ : RStrategy PDA (opp 0),
      discValue (3 / 4) uB (Function.update (followAndZero bookM) (opp 0) τ) (opp 0) ≤
        discValue (3 / 4) uB (followAndZero bookM) (opp 0) := by
  have hobj : ∀ q x, brObj (3 / 4) uB bookM ![1 / 2, 0] q x =
      (1 - 3 / 4) * (if q = 0 then (if x = 1 then 1 / 2 else 1) else 0) +
        3 / 4 * ![(1 / 2 : ℝ), 0] (if q = 0 ∧ x = 1 then 0 else 1) := fun q x => by
    rw [brObj, brReward_uB]
    rfl
  have hV : bellmanOp (3 / 4) uB bookM ![1 / 2, 0] = ![1 / 2, 0] := by
    funext q
    obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · rw [hobj]; norm_num
        · rw [hobj]; norm_num
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj (3 / 4) uB bookM ![1 / 2, 0] 0)
          (Finset.mem_univ 1))
        rw [hobj]; norm_num
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · rw [hobj]; simp
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj (3 / 4) uB bookM ![1 / 2, 0] 1)
          (Finset.mem_univ 0))
        rw [hobj]; simp
  have hst : ∀ t, brState bookM (followAndZero bookM) (t + 1) = 1 := fun t => by
    have e : brState bookM (followAndZero bookM) (t + 1) = bookM.trans
        (brState bookM (followAndZero bookM) t) (outcome (followAndZero bookM) t (opp 0)) :=
      (outcome_machine bookM (followAndZero bookM) (followAndZero_zero bookM) t).2
    rw [e, outcome_followAndZero]
    simp [bookM]
  have hu : ∀ a, |uB (opp 0) a| ≤ 1 := fun a => by
    unfold uB
    split_ifs <;> norm_num
  refine ⟨hV, fun t y => ?_, fun hbr => ?_⟩
  · rw [outcome_followAndZero]
    cases t with
    | zero =>
      change bookObj _ _ _ _ 0 y ≤ bookObj _ _ _ _ 0 0
      obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
      · exact le_rfl
      · simp only [bookObj, uB, mkProf_self, mkProf_opp]
        norm_num [bookM]
    | succ t =>
      rw [hst t]
      simp only [bookObj, uB, mkProf_self, mkProf_opp]
      norm_num [bookM]
  · have h0 := ((claim_9_3_c (by norm_num) (by norm_num) hu hV (followAndZero bookM)
      (followAndZero_zero bookM)).1 hbr 0) 1
    rw [outcome_followAndZero] at h0
    change brObj _ _ _ _ 0 1 ≤ brObj _ _ _ _ 0 0 at h0
    rw [hobj, hobj] at h0
    norm_num at h0

/-- The grim machine of Figure 166.2 as player `0`'s machine. -/
def grim0 : MMachine PDA 0 (Fin 2) := grimM

/-- **Claim** (O&R, §9.3, p. 168), "only if" as printed (at every state of player `i`'s machine),
is false. In the Prisoner's Dilemma of Figure 166.1 with `δ ∈ [1/2, 1)`, against the grim machine
(values `V = (3, 1)`), the strategy "always `C`" is a best response, but after the history in
which player `1` played `D` the grim machine is in state `𝒟` and "always `C`" plays `C`, which is
not in `Aⱼ(𝒟) = {D}`. -/
theorem claim_9_3_c_printed_false {δ : ℝ} (hδ : 1 / 2 ≤ δ) (h1 : δ < 1) :
    bellmanOp δ pd5U grim0 ![3, 1] = ![3, 1] ∧
    (∀ τ : RStrategy PDA (opp 0),
      discValue δ pd5U (Function.update (followAndZero grim0) (opp 0) τ) (opp 0) ≤
        discValue δ pd5U (followAndZero grim0) (opp 0)) ∧
    ∃ h : RHist PDA, grim0.state (h.map fun a => a (opp 0)) = 1 ∧
      followAndZero grim0 (opp 0) h ∉
        brActions δ pd5U grim0 ![3, 1] 1 := by
  have hobj : ∀ q x, brObj δ pd5U grim0 ![3, 1] q x =
      (1 - δ) * pdTab x q + δ * ![(3 : ℝ), 1] (![![0, 1], ![1, 1]] q x) := fun q x => by
    rw [brObj, brReward, pd5U_eq, mkProf_opp, opp_opp, mkProf_self]
    rfl
  have hV : bellmanOp δ pd5U grim0 ![3, 1] = ![3, 1] := by
    funext q
    obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · rw [hobj]; norm_num [pdTab]; linarith
        · rw [hobj]; norm_num [pdTab]; linarith
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj δ pd5U
          grim0 ![3, 1] 0) (Finset.mem_univ 0))
        rw [hobj]; norm_num [pdTab]; ring
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · rw [hobj]; norm_num [pdTab]; linarith
        · rw [hobj]; norm_num [pdTab]
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj δ pd5U
          grim0 ![3, 1] 1) (Finset.mem_univ 1))
        rw [hobj]; norm_num [pdTab]
  have hu : ∀ a, |pd5U (opp 0) a| ≤ 5 := pd5U_abs_le _
  have hst : ∀ t, brState grim0 (followAndZero grim0) t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have e : brState grim0 (followAndZero grim0) (t + 1) = grim0.trans
          (brState grim0 (followAndZero grim0) t) (outcome (followAndZero grim0) t (opp 0)) :=
        (outcome_machine grim0 (followAndZero grim0) (followAndZero_zero grim0) t).2
      rw [e, outcome_followAndZero, ih]
      rfl
  refine ⟨hV, fun τ => claim_9_3_c_if (by linarith) h1 hu hV _ (followAndZero_zero grim0)
    (fun t y => ?_) τ, ⟨[fun _ => 1], rfl, fun hm => ?_⟩⟩
  · rw [outcome_followAndZero, hst t]
    obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
    · exact le_rfl
    · rw [hobj, hobj]; norm_num [pdTab]; linarith
  · have := hm 1
    rw [followAndZero_opp, hobj, hobj] at this
    norm_num [pdTab] at this
    linarith

/-! ## Infinite action sets: no best response (the Derman step needs finiteness) -/

/-- A discounted payoff of a stream bounded above by `c` and strictly below it in some period
`k` (with `δᵏ > 0`) is strictly below `c`. -/
theorem discPayoff_lt_of_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {w : ℕ → ℝ} (hw : BoundedStream w)
    {c : ℝ} (hc : ∀ t, w t ≤ c) {k : ℕ} (hk : w k < c) (hδk : 0 < δ ^ k) :
    discPayoff δ w < c := by
  have hlt : ∑' t, δ ^ t * w t < ∑' t, δ ^ t * c :=
    Summable.tsum_lt_tsum (i := k) (fun t => mul_le_mul_of_nonneg_left (hc t) (pow_nonneg h0 t))
      (mul_lt_mul_of_pos_left hk hδk) (summable_disc hw h0 h1)
      ((summable_geometric_of_lt_one h0 h1).mul_right c)
  have hcst := discPayoff_const h0 h1 c
  unfold discPayoff at hcst ⊢
  rw [← hcst]
  exact mul_lt_mul_of_pos_left hlt (by linarith)

/-- The compact action set `[0, 1]` of both players in the counterexample. -/
abbrev UI : Fin 2 → Type := fun _ => Set.Icc (0 : ℝ) 1

/-- The continuous payoffs `uₖ(a) = a₀ a₁` of the counterexample. -/
def uI : Fin 2 → Profile UI → ℝ := fun _ a => (a 0 : ℝ) * (a 1 : ℝ)

/-- Player `0`'s two-state machine of the counterexample: in state `0` he plays `1` and stays as
long as player `1` plays less than `1`; when player `1` plays `1` he moves to the absorbing state
`1`, in which he plays `0`. -/
noncomputable def trapM : MMachine UI 0 (Fin 2) :=
  ⟨0, fun q => if q = 0 then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, by norm_num⟩,
    fun q x => if q = 0 ∧ (x : ℝ) < 1 then 0 else 1⟩

/-- **Claim** (O&R, §9.3, p. 168), printed for arbitrary action sets, is false. With compact
action sets `[0, 1]`, continuous payoffs `uₖ(a) = a₀a₁` and the two-state machine `trapM` of
player `0`, for every `δ ∈ (0, 1)` player `1`'s payoffs against `trapM` have supremum `1`, which
no strategy attains: `max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` does not exist, so the proof of Lemma 168.2 needs
finite action sets (assumed in `lemma_168_2`). -/
theorem claim_9_3_b_printed_false :
    (∀ k, CompactSpace (UI k)) ∧ (∀ k, Continuous (uI k)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ s : RProfile UI,
      (∀ h, s 0 h = trapM.act (h.map fun a => a (opp 0))) →
      (∀ τ : RStrategy UI (opp 0),
        discValue δ uI (Function.update s (opp 0) τ) (opp 0) < 1) ∧
      (∀ ε > 0, ∃ τ : RStrategy UI (opp 0),
        1 - ε < discValue δ uI (Function.update s (opp 0) τ) (opp 0)) ∧
      ¬ ∃ τ' : RStrategy UI (opp 0), ∀ τ : RStrategy UI (opp 0),
        discValue δ uI (Function.update s (opp 0) τ) (opp 0) ≤
          discValue δ uI (Function.update s (opp 0) τ') (opp 0) := by
  refine ⟨fun _ => inferInstance, fun _ => ((continuous_subtype_val.comp (continuous_apply 0)).mul
    (continuous_subtype_val.comp (continuous_apply 1))), fun δ hδ h1 s hs => ?_⟩
  have hfol : ∀ τ : RStrategy UI (opp 0), ∀ h,
      Function.update s (opp 0) τ 0 h = trapM.act (h.map fun a => a (opp 0)) :=
    fun τ h => update_opp_follows (M := trapM) s hs τ h
  have hle : ∀ (a : Profile UI), uI (opp 0) a ≤ 1 := fun a => by
    simp only [uI]
    exact (mul_le_mul (a 0).2.2 (a 1).2.2 (a 1).2.1 zero_le_one).trans (by norm_num)
  have hbd : ∀ (s' : RProfile UI), BoundedStream (fun t => uI (opp 0) (outcome s' t)) :=
    fun s' => ⟨1, fun t => by
      simp only [uI]
      rw [abs_of_nonneg (mul_nonneg (outcome s' t 0).2.1 (outcome s' t 1).2.1)]
      exact hle _⟩
  have hlt : ∀ τ : RStrategy UI (opp 0),
      discValue δ uI (Function.update s (opp 0) τ) (opp 0) < 1 := by
    intro τ
    set s' := Function.update s (opp 0) τ
    have m0 := outcome_machine trapM s' (hfol τ) 0
    have m1 := outcome_machine trapM s' (hfol τ) 1
    have hx : (outcome s' 0 (opp 0) : ℝ) ≤ 1 := (outcome s' 0 (opp 0)).2.2
    have e0 : (outcome s' 0 0 : ℝ) = 1 := by rw [m0.1]; rfl
    rcases hx.lt_or_eq with hx | hx
    · refine discPayoff_lt_of_le hδ.le h1 (hbd s') (fun t => hle _) (k := 0) ?_ (by simp)
      change (outcome s' 0 0 : ℝ) * (outcome s' 0 1 : ℝ) < 1
      rw [e0, one_mul]
      exact hx
    · refine discPayoff_lt_of_le hδ.le h1 (hbd s') (fun t => hle _) (k := 1) ?_ (by simpa)
      have hq : trapM.state ((seqPrefix (outcome s') 1).map fun a => a (opp 0)) = 1 := by
        rw [m0.2]
        change trapM.trans 0 _ = 1
        simp only [trapM, hx, lt_irrefl, and_false, ↓reduceIte]
      have e1 : (outcome s' 1 0 : ℝ) = 0 := by rw [m1.1, hq]; rfl
      change (outcome s' 1 0 : ℝ) * (outcome s' 1 1 : ℝ) < 1
      rw [e1, zero_mul]
      exact one_pos
  have hsup : ∀ ε > 0, ∃ τ : RStrategy UI (opp 0),
      1 - ε < discValue δ uI (Function.update s (opp 0) τ) (opp 0) := by
    intro ε hε
    set c : ℝ := 1 - min ε 1 / 2 with hc
    have hc0 : 0 ≤ c := by have := min_le_right ε 1; rw [hc]; linarith
    have hc1 : c < 1 := by have := lt_min hε one_pos; rw [hc]; linarith
    let τ : RStrategy UI (opp 0) := fun _ => ⟨c, hc0, hc1.le⟩
    refine ⟨τ, ?_⟩
    set s' := Function.update s (opp 0) τ
    have hτ : ∀ t, (outcome s' t (opp 0) : ℝ) = c := fun t => by
      have e : outcome s' t (opp 0) = τ (histFrom s' [] t) := by
        change s' (opp 0) (histFrom s' [] t) = _
        simp only [s', Function.update_self]
      rw [e]
    have hq : ∀ t, trapM.state ((seqPrefix (outcome s') t).map fun a => a (opp 0)) = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [(outcome_machine trapM s' (hfol τ) t).2, ih]
        simp only [trapM, hτ t, hc1, and_self, ↓reduceIte]
    have hw : (fun t => uI (opp 0) (outcome s' t)) = fun _ => c := by
      funext t
      change (outcome s' t 0 : ℝ) * (outcome s' t 1 : ℝ) = c
      rw [(outcome_machine trapM s' (hfol τ) t).1, hq t]
      change (1 : ℝ) * (outcome s' t (opp 0) : ℝ) = c
      rw [hτ t, one_mul]
    change 1 - ε < discPayoff δ (fun t => uI (opp 0) (outcome s' t))
    rw [hw, discPayoff_const hδ.le h1, hc]
    have := min_le_left ε 1
    linarith
  refine ⟨hlt, hsup, ?_⟩
  rintro ⟨τ', hτ'⟩
  obtain ⟨τ, hτ⟩ := hsup _ (sub_pos.2 (hlt τ'))
  have := hτ' τ
  linarith

end OR.MachineGames

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Unused states (Lemma 168.1) -/

open Classical in
/-- The machine `M` restricted to a set `S` of its states containing the initial state; a
transition leaving `S` is redirected to the initial state. -/
noncomputable def restrictM {Q I O : Type*} (M : Machine Q I O) (S : Set Q) (h0 : M.init ∈ S) :
    Machine S I O :=
  ⟨⟨M.init, h0⟩, fun q => M.out q,
    fun q x => if h : M.trans q x ∈ S then ⟨_, h⟩ else ⟨M.init, h0⟩⟩

/-- A transition of the restricted machine that stays in `S` is the original transition. -/
theorem restrictM_trans_val {Q I O : Type*} (M : Machine Q I O) (S : Set Q) (h0 : M.init ∈ S)
    (q : S) (x : I) (h : M.trans q x ∈ S) : ((restrictM M S h0).trans q x : Q) = M.trans q x := by
  simp [restrictM, h]

/-- **Claim** (O&R, §9.3, p. 168). If a state `q` of player `i`'s machine is not used when the
machines operate, it can be eliminated without changing the outcome path: there is a machine
with fewer states giving the same outcome path, hence the same payoffs `Uₖ` for every δ and every
constituent game. (Hence, by Definition 165.1, the pair is not a Nash equilibrium:
`lemma_168_1`.) -/
theorem claim_9_3_a (P : MProfile A) (i : Fin 2) (q : Fin (P i).1)
    (hq : ∀ t, mState (machinesOf P) t i ≠ q) :
    ∃ N : FinMachine A i, complexity N < complexity (P i) ∧
      mPath (machinesOf (Function.update P i N)) = mPath (machinesOf P) ∧
      ∀ (δ : ℝ) (u : Fin 2 → Profile A → ℝ) k,
        mgU δ u (Function.update P i N) k = mgU δ u P k := by
  set M := machinesOf P i with hMdef
  set S : Set (Fin (P i).1) := Set.range fun t => mState (machinesOf P) t i with hS
  have h0 : M.init ∈ S := ⟨0, (def_9_2_b (machinesOf P)).1 i⟩
  set R := restrictM M S h0 with hR
  set s := mStrategies (machinesOf P) with hsdef
  have hmem : ∀ t, M.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) ∈ S := fun t =>
    ⟨t, by dsimp only; rw [(mState_eq_state (machinesOf P) t i).1, mPath_eq_outcome]⟩
  have key : ∀ t, (R.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) : Fin (P i).1) =
      M.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hm := hmem (t + 1)
      simp only [seqPrefix_succ, List.map_append, List.map_cons, List.map_nil,
        Machine.state_append_singleton] at hm ⊢
      rw [← ih] at hm ⊢
      exact restrictM_trans_val M S h0 _ _ hm
  have hpath : mPath (machinesOf (Function.update P i (toFinMachine R))) =
      mPath (machinesOf P) := by
    rw [mPath_eq_outcome, mPath_eq_outcome, mStrategies_update]
    refine outcome_update_of_onPath _ i _ fun t => ?_
    rw [mStrategies_apply, (def_9_2_c (toFinMachine R) R).2.2.1]
    change M.out (R.state _ : Fin (P i).1) = M.out (M.state _)
    rw [key t]
  refine ⟨toFinMachine R, ?_, hpath, fun δ u k => ?_⟩
  · have h := Finite.card_subtype_lt (p := fun x => x ∈ S) (x := q)
      (by rintro ⟨t, ht⟩; exact hq t ht)
    change Nat.card S < (P i).1
    rwa [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h
  · simp only [mgU, payoffU, hpath]

/-- **Lemma 168.1** (O&R, p. 168). If `(M₁*, M₂*)` is a Nash equilibrium of a machine game, then
every state `qᵢ` of every machine `Mᵢ*` is used: `qᵢᵗ(M₁*, M₂*) = qᵢ` for some period `t`. -/
theorem lemma_168_1 {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (i : Fin 2) (q : Fin (P i).1) :
    ∃ t, mState (machinesOf P) t i = q := by
  by_contra h
  push Not at h
  obtain ⟨N, hc, -, hU⟩ := claim_9_3_a P i q h
  exact hG.no_better_simpler hP i N ⟨(hU δ u i).ge, hc.le, Or.inr hc⟩

/-! ## Lemma 168.2 -/

/-- Bounded payoffs of a game with finitely many outcomes. -/
theorem abs_u_le_sum [Fintype (Profile A)] (u : Fin 2 → Profile A → ℝ) (k : Fin 2)
    (a : Profile A) : |u k a| ≤ ∑ k', ∑ b, |u k' b| :=
  (Finset.single_le_sum (f := fun b => |u k b|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun k' => ∑ b, |u k' b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))

/-- With finite action sets, against the machine of player `i` in a profile, player `j = opp i` has
a finite machine with `c(Mᵢ)` states whose payoff is at least that of every repeated-game strategy
(the machine of `claim_9_3_d`). -/
theorem exists_brFinMachine [∀ k, Finite (A k)] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (i : Fin 2) :
    ∃ N : FinMachine A (opp i), complexity N = complexity (P i) ∧
      ∀ τ : RStrategy A (opp i), discValue δ u
        (Function.update (mStrategies (machinesOf P)) (opp i) τ) (opp i) ≤
          mgU δ u (Function.update P (opp i) N) (opp i) := by
  let _ : Fintype (Profile A) := Fintype.ofFinite _
  have : Nonempty (A (opp i)) := ⟨(P (opp i)).2.out (P (opp i)).2.init⟩
  obtain ⟨N, -, -, hN⟩ := claim_9_3_d (u := u) (M := machinesOf P i) h0 h1
    (abs_u_le_sum u (opp i)) (mStrategies (machinesOf P)) (mStrategies_apply _ i)
  refine ⟨⟨(P i).1, N⟩, rfl, fun τ => ?_⟩
  rw [mgU_update]
  exact hN τ

/-- **Lemma 168.2** (O&R, pp. 168-169), with finite action sets (O&R's Derman step needs them:
`claim_9_3_b_printed_false`). If `(M₁*, M₂*)` is a Nash equilibrium of a machine game then
`c(M₁*) = c(M₂*)`, and the pair of strategies of the repeated game executed by `(M₁*, M₂*)` is a
Nash equilibrium of the δ-discounted repeated game. -/
theorem lemma_168_2 [∀ k, Finite (A k)] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    complexity (P 0) = complexity (P 1) ∧ IsNE (discPrefers δ) u (mStrategies (machinesOf P)) := by
  let _ : Fintype (Profile A) := Fintype.ofFinite _
  have hc : ∀ i, complexity (P (opp i)) ≤ complexity (P i) := fun i => by
    obtain ⟨N, hN, hbr⟩ := exists_brFinMachine h0 h1 u P i
    by_contra hlt
    push Not at hlt
    refine hG.no_better_simpler hP (opp i) N ⟨?_, by rw [hN]; exact hlt.le,
      Or.inr (by rw [hN]; exact hlt)⟩
    have := hbr (mStrategies (machinesOf P) (opp i))
    rwa [Function.update_eq_self, ← mgU_eq_discValue] at this
  have heq : ∀ i, complexity (P (opp i)) = complexity (P i) := fun i =>
    le_antisymm (hc i) (by have := hc (opp i); rwa [opp_opp] at this)
  have hbr : ∀ i (τ : RStrategy A (opp i)),
      discValue δ u (Function.update (mStrategies (machinesOf P)) (opp i) τ) (opp i) ≤
        discValue δ u (mStrategies (machinesOf P)) (opp i) := fun i τ => by
    obtain ⟨N, hN, hbr⟩ := exists_brFinMachine h0 h1 u P i
    refine (hbr τ).trans (not_lt.1 fun hlt => hG.no_better_simpler hP (opp i) N
      ⟨?_, by rw [hN, heq i], Or.inl ?_⟩)
    · rw [mgU_eq_discValue]
      exact hlt.le
    · rw [mgU_eq_discValue]
      exact hlt
  refine ⟨by have := heq 0; rw [opp_zero] at this; exact this.symm, ?_⟩
  rw [isNE_disc_iff_discValue (abs_u_le_sum u) h0 h1]
  intro k τ
  obtain ⟨i, rfl⟩ : ∃ i, k = opp i := ⟨opp k, (opp_opp k).symm⟩
  exact hbr i τ

/-- **Lemma 168.2** (O&R, pp. 168-169), the form used in the proofs of Lemma 170.1 and
Proposition 171.1. In a Nash equilibrium of a machine game with finite action sets, for every
solution `V` of player `j = opp i`'s Bellman equation against `Mᵢ*`: `Uⱼ(M₁*, M₂*) = V(qᵢ⁰)`, and
for `δ > 0` player `j`'s action in every period `t` is in `Aⱼ(qᵢᵗ(M₁*, M₂*))`. -/
theorem lemma_168_2_br [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    {V : Fin (P i).1 → ℝ} (hV : bellmanOp δ u (machinesOf P i) V = V) :
    mgU δ u P (opp i) = V (machinesOf P i).init ∧
      (0 < δ → ∀ t, mPath (machinesOf P) t (opp i) ∈
        brActions δ u (machinesOf P i) V (mState (machinesOf P) t i)) := by
  have hNE := (isNE_disc_iff_discValue (abs_u_le_sum u) h0 h1 _).1 (lemma_168_2 h0 h1 hG hP).2
  set s := mStrategies (machinesOf P) with hsdef
  have hs := mStrategies_apply (machinesOf P) i
  obtain ⟨⟨τ, hτ⟩, hmax⟩ := br_isGreatest h0 h1 (abs_u_le_sum u (opp i)) hV s hs
  have hval : discValue δ u s (opp i) = V (machinesOf P i).init := by
    refine le_antisymm (hmax ⟨s (opp i), by simp only [Function.update_eq_self]⟩) ?_
    rw [← hτ]
    exact hNE (opp i) τ
  refine ⟨by rw [mgU_eq_discValue, hval], fun hδ t => ?_⟩
  have hc := (claim_9_3_c hδ h1 (abs_u_le_sum u (opp i)) hV s hs).1 (hNE (opp i)) t
  have hst : brState (machinesOf P i) s t = mState (machinesOf P) t i := by
    rw [(mState_eq_state (machinesOf P) t i).1, mPath_eq_outcome]
    rfl
  rw [mPath_eq_outcome, ← hst]
  exact hc

/-! ## Machine games with more than two players (Exercise 169.1) -/

/-- The actions of the players other than `i`. -/
abbrev Others {ι : Type*} (B : ι → Type*) (i : ι) := (j : {j : ι // j ≠ i}) → B j

/-- The other players' actions in an outcome. -/
def othersOf {ι : Type*} {B : ι → Type*} (i : ι) (a : Profile B) : Others B i := fun j => a j

/-- A machine of player `i` of an `n`-player game in the sense of Chapter 9: its transitions read
the other players' actions (Exercise 169.1, three players). -/
abbrev NMachine {ι : Type*} (B : ι → Type*) (i : ι) (Q : Type*) := Machine Q (Others B i) (B i)

/-- The finite machines of player `i` (states `Fin n`), the strategies of the machine game. -/
abbrev NFinMachine {ι : Type*} (B : ι → Type*) (i : ι) := Σ n : ℕ, NMachine B i (Fin n)

/-- Profiles of finite machines. -/
abbrev NProfile {ι : Type*} (B : ι → Type*) := (i : ι) → NFinMachine B i

/-- The repeated-game strategies executed by a profile of finite machines. -/
def nStrat {ι : Type*} {B : ι → Type*} (P : NProfile B) : RProfile B :=
  fun k h => (P k).2.act (h.map (othersOf k))

/-- The outcome path of a profile of finite machines. -/
def nPath {ι : Type*} {B : ι → Type*} (P : NProfile B) : ℕ → Profile B :=
  runPath fun k => (P k).2.comap (othersOf k)

/-- Player `i`'s δ-discounted payoff `Uᵢ` of a profile of finite machines. -/
noncomputable def nU {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) (P : NProfile B)
    (i : ι) : ℝ :=
  discPayoff δ (fun t => u i (nPath P t))

/-- The complexity (number of states) of a finite machine. -/
def nComplexity {ι : Type*} {B : ι → Type*} {i : ι} (N : NFinMachine B i) : ℕ := N.1

/-- The outcome path of a machine profile is the outcome of the strategies it executes. -/
theorem nPath_eq {ι : Type*} {B : ι → Type*} (P : NProfile B) : nPath P = outcome (nStrat P) := by
  rw [nPath, runPath_eq_outcome]
  congr 1
  funext k h
  exact Machine.act_comap _ _ h

/-- Replacing player `k`'s machine replaces his executed strategy. -/
theorem nStrat_update {ι : Type*} [DecidableEq ι] {B : ι → Type*} (P : NProfile B) (k : ι)
    (N : NFinMachine B k) :
    nStrat (Function.update P k N) =
      Function.update (nStrat P) k (fun h => N.2.act (h.map (othersOf k))) := by
  funext l h
  by_cases hl : l = k
  · subst hl
    rw [Function.update_self l _ (nStrat P)]
    change (Function.update P l N l).2.act _ = _
    rw [Function.update_self]
  · rw [Function.update_of_ne hl _ (nStrat P)]
    change (Function.update P k N l).2.act _ = _
    rw [Function.update_of_ne hl]
    rfl

/-- The printed clause of Definition 165.1 for `n` players: `≻ᵢ` whenever `Uᵢ` rises at equal
complexity, or complexity falls at equal `Uᵢ`. -/
def IsNMachineGame {ι : Type*} [DecidableEq ι] {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ)
    (G : StrategicGame ι (NFinMachine B)) : Prop :=
  ∀ i (P P' : NProfile B),
    (nU δ u P' i < nU δ u P i ∧ nComplexity (P i) = nComplexity (P' i)) ∨
      (nU δ u P i = nU δ u P' i ∧ nComplexity (P i) < nComplexity (P' i)) →
      Strict (G.pref i) P P'

/-- Lexicographic preferences of the `n`-player machine game. -/
def nLexPref {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) (i : ι)
    (P P' : NProfile B) : Prop :=
  nU δ u P' i < nU δ u P i ∨ (nU δ u P i = nU δ u P' i ∧ nComplexity (P i) ≤ nComplexity (P' i))

/-- Lexicographic preferences are preference orderings. -/
theorem isPreference_nLexPref {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ)
    (i : ι) : IsPreference (nLexPref δ u i) where
  complete P P' := by
    rcases lt_trichotomy (nU δ u P i) (nU δ u P' i) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (nComplexity (P i)) (nComplexity (P' i)) with hc | hc
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hc⟩)
    · exact Or.inl (Or.inl h)
  refl P := Or.inr ⟨rfl, le_rfl⟩
  trans P P' P'' h1 h2 := by
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

/-- The lexicographic `n`-player machine game. -/
def nLexGame {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) :
    StrategicGame ι (NFinMachine B) :=
  ⟨nLexPref δ u, isPreference_nLexPref δ u⟩

/-- Strict lexicographic preference: a higher payoff, or the same payoff with fewer states. -/
theorem strict_nLexPref_iff {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) (i : ι)
    (P P' : NProfile B) : Strict (nLexPref δ u i) P P' ↔
      nU δ u P' i < nU δ u P i ∨
        (nU δ u P i = nU δ u P' i ∧ nComplexity (P i) < nComplexity (P' i)) := by
  unfold Strict nLexPref
  constructor
  · rintro ⟨h1 | ⟨h1, h1'⟩, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, lt_of_le_of_ne h1' fun he => h2 (Or.inr ⟨h1.symm, he.ge⟩)⟩
  · rintro (h | ⟨h, h'⟩)
    · refine ⟨Or.inl h, ?_⟩
      rintro (h2 | ⟨h2, -⟩)
      · exact lt_asymm h h2
      · exact h.ne h2
    · refine ⟨Or.inr ⟨h, h'.le⟩, ?_⟩
      rintro (h2 | ⟨-, h2⟩)
      · exact h2.ne h
      · exact absurd h2 (not_le.mpr h')

/-- The lexicographic `n`-player machine game satisfies the clause of Definition 165.1. -/
theorem nLexGame_isNMachineGame {ι : Type*} [DecidableEq ι] {B : ι → Type*} (δ : ℝ)
    (u : ι → Profile B → ℝ) : IsNMachineGame δ u (nLexGame δ u) := by
  intro i P P' h
  rw [show (nLexGame δ u).pref i = nLexPref δ u i from rfl, strict_nLexPref_iff]
  rcases h with ⟨h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr h

/-- Nash equilibria of the lexicographic `n`-player machine game. -/
theorem nLexGame_isNE_iff {ι : Type*} [DecidableEq ι] {B : ι → Type*} (δ : ℝ)
    (u : ι → Profile B → ℝ) (P : NProfile B) :
    (nLexGame δ u).IsNashEquilibrium P ↔ ∀ i (N : NFinMachine B i),
      nU δ u (Function.update P i N) i ≤ nU δ u P i ∧
        (nU δ u (Function.update P i N) i = nU δ u P i →
          nComplexity (P i) ≤ nComplexity N) := by
  rw [StrategicGame.isNashEquilibrium_iff_not_strict]
  refine forall_congr' fun i => forall_congr' fun N => ?_
  rw [show (nLexGame δ u).pref i = nLexPref δ u i from rfl, strict_nLexPref_iff,
    Function.update_self]
  constructor
  · intro h
    exact ⟨not_lt.mp fun h' => h (Or.inl h'), fun he => not_lt.mp fun h' => h (Or.inr ⟨he, h'⟩)⟩
  · rintro ⟨h1, h2⟩ (h | ⟨he, hc⟩)
    · exact absurd h (not_lt.mpr h1)
    · exact absurd (h2 he) (not_le.mpr hc)

/-! ### The example: two players alternate, a third is indifferent -/

/-- Action sets `{0, 1}` for three players. -/
abbrev B3 : Fin 3 → Type := fun _ => Fin 2

/-- Players `0` and `1` get `1` when their actions match and `0` otherwise; player `2` always
gets `0`. -/
def u3 : Fin 3 → Profile B3 → ℝ := fun k a => if k = 2 then 0 else if a 0 = a 1 then 1 else 0

/-- The two-state machine that alternates `0, 1, 0, 1, …` whatever it reads. -/
def altM {I : Type*} : Machine (Fin 2) I (Fin 2) := ⟨0, id, fun q _ => q + 1⟩

/-- The one-state machine that always plays `0`. -/
def constM {I : Type*} : Machine (Fin 1) I (Fin 2) := ⟨0, fun _ => 0, fun _ _ => 0⟩

/-- The equilibrium of Exercise 169.1: players `0` and `1` use `altM` (two states), player `2`
uses `constM` (one state). -/
def P3 : NProfile B3 := fun k => if k = 2 then ⟨1, constM⟩ else ⟨2, altM⟩

/-- The parity of `t` as an action. -/
def par (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt _ two_pos⟩

/-- `altM` plays the parity of the length of the history. -/
theorem altM_act {I : Type*} (g : List I) :
    (altM : Machine (Fin 2) I (Fin 2)).act g = par g.length := by
  have key : ∀ (g : List I) (q : Fin 2),
      ((g.foldl (altM : Machine (Fin 2) I (Fin 2)).trans q : Fin 2) : ℕ) =
        ((q : ℕ) + g.length) % 2 := by
    intro g
    induction g with
    | nil => intro q; simp [Nat.mod_eq_of_lt q.2]
    | cons x g ih =>
      intro q
      rw [List.foldl_cons, ih, List.length_cons]
      change (((q + 1 : Fin 2) : ℕ) + _) % 2 = _
      rw [Fin.val_add]
      have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
      rw [h1]
      omega
  apply Fin.ext
  change ((Machine.state altM g : Fin 2) : ℕ) = g.length % 2
  rw [Machine.state, key]
  change (((0 : Fin 2) : ℕ) + g.length) % 2 = _
  rw [Fin.val_zero, zero_add]

/-- A player following `altM` plays the parity of the period. -/
theorem outcome_alt (s : RProfile B3) (k : Fin 3) {I : Type*} (f : Profile B3 → I)
    (h : ∀ g, s k g = (altM : Machine (Fin 2) I (Fin 2)).act (g.map f)) (t : ℕ) :
    outcome s t k = par t := by
  change s k (histFrom s [] t) = _
  rw [h, altM_act, List.length_map, length_histFrom, List.length_nil, zero_add]

/-- A player following a one-state machine plays a constant action. -/
theorem outcome_one (s : RProfile B3) (k : Fin 3) {I : Type*} (N : Machine (Fin 1) I (Fin 2))
    (f : Profile B3 → I) (h : ∀ g, s k g = N.act (g.map f)) (t : ℕ) :
    outcome s t k = N.out 0 := by
  change s k (histFrom s [] t) = _
  rw [h]
  exact congrArg N.out (Subsingleton.elim _ _)

theorem u3_abs_le (k : Fin 3) (a : Profile B3) : |u3 k a| ≤ 1 := by
  unfold u3
  split_ifs <;> norm_num

/-- If, in every period, players `0` and `1` match exactly when `x` equals the parity of the
period, then the payoff of player `k ∈ {0, 1}` is below `1` (for `0 < δ < 1`). -/
theorem u3_lt {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (s : RProfile B3) (k : Fin 3) (hk : k ≠ 2)
    (x : Fin 2) (hm : ∀ t : ℕ, outcome s t 0 = outcome s t 1 ↔ x = par t) :
    discPayoff δ (fun t => u3 k (outcome s t)) < 1 := by
  have hb : ∀ t, u3 k (outcome s t) ≤ 1 := fun t => (le_abs_self _).trans (u3_abs_le _ _)
  have hne : ∃ t : ℕ, ¬ x = par t := by
    fin_cases x
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨t, hxt⟩ := hne
  refine discPayoff_lt_of_le hδ.le h1 ⟨1, fun t => u3_abs_le _ _⟩ hb (k := t) ?_ (pow_pos hδ t)
  have : ¬ outcome s t 0 = outcome s t 1 := fun h => hxt ((hm t).1 h)
  simp only [u3, hk, this, ↓reduceIte]
  norm_num

/-- **Exercise 169.1** (O&R, p. 169). A three-player game whose machine game has a Nash
equilibrium in which the numbers of states differ: players `0` and `1` (actions `{0, 1}`) get `1`
when their actions match and `0` otherwise, player `2` always gets `0`. With lexicographic
preferences (a machine game: `nLexGame_isNMachineGame`), for every `δ ∈ (0, 1)` the profile in
which players `0` and `1` alternate `0, 1, 0, …` with two-state machines and player `2` uses a
one-state machine is a Nash equilibrium, with complexities `(2, 2, 1)`. (Lemma 168.2 fails for
three players: player `2`'s machine need not mirror the others'.) -/
theorem exercise_169_1 {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) :
    IsNMachineGame δ u3 (nLexGame δ u3) ∧ (nLexGame δ u3).IsNashEquilibrium P3 ∧
      nComplexity (P3 0) = 2 ∧ nComplexity (P3 1) = 2 ∧ nComplexity (P3 2) = 1 := by
  refine ⟨nLexGame_isNMachineGame δ u3, ?_, rfl, rfl, rfl⟩
  rw [nLexGame_isNE_iff]
  have hP : ∀ t, nPath P3 t 0 = par t ∧ nPath P3 t 1 = par t := fun t => by
    rw [nPath_eq]
    exact ⟨outcome_alt _ 0 (othersOf 0) (fun g => rfl) t,
      outcome_alt _ 1 (othersOf 1) (fun g => rfl) t⟩
  have hU : ∀ k, k ≠ 2 → nU δ u3 P3 k = 1 := fun k hk => by
    have : (fun t => u3 k (nPath P3 t)) = fun _ => 1 := funext fun t => by
      simp only [u3, hk, (hP t).1, (hP t).2, ↓reduceIte]
    rw [nU, this, discPayoff_const hδ.le h1]
  have hle : ∀ k (P : NProfile B3), nU δ u3 P k ≤ 1 := fun k P => by
    have := discPayoff_mono hδ.le h1 ⟨1, fun t => u3_abs_le k (nPath P t)⟩
      ⟨1, fun _ => by norm_num⟩ (fun t => (le_abs_self _).trans (u3_abs_le k (nPath P t)))
    rwa [discPayoff_const hδ.le h1] at this
  have h2 : ∀ P : NProfile B3, nU δ u3 P 2 = 0 := fun P => by
    have : (fun t => u3 2 (nPath P t)) = fun _ => 0 := funext fun t => by simp [u3]
    rw [nU, this, discPayoff_const hδ.le h1]
  intro k ⟨n, N⟩
  have hn : 0 < n := Fin.pos N.init
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · refine ⟨(hle _ _).trans (hU 0 (by decide)).ge, fun he => ?_⟩
    change 2 ≤ n
    by_contra hn2
    obtain rfl : n = 1 := by omega
    have hlt := u3_lt hδ h1 (nStrat (Function.update P3 0 ⟨1, N⟩)) 0 (by decide) (N.out 0)
      fun t => by
        rw [outcome_one _ 0 N (othersOf 0) (fun g => by
            rw [nStrat_update, Function.update_self]) t,
          outcome_alt _ 1 (othersOf 1) (fun g => by
            rw [nStrat_update, Function.update_of_ne (by decide)]; rfl) t]
    rw [nU, nPath_eq, hU 0 (by decide)] at he
    linarith
  · refine ⟨(hle _ _).trans (hU 1 (by decide)).ge, fun he => ?_⟩
    change 2 ≤ n
    by_contra hn2
    obtain rfl : n = 1 := by omega
    have hlt := u3_lt hδ h1 (nStrat (Function.update P3 1 ⟨1, N⟩)) 1 (by decide) (N.out 0)
      fun t => by
        rw [outcome_one _ 1 N (othersOf 1) (fun g => by
            rw [nStrat_update, Function.update_self]) t,
          outcome_alt _ 0 (othersOf 0) (fun g => by
            rw [nStrat_update, Function.update_of_ne (by decide)]; rfl) t, eq_comm]
    rw [nU, nPath_eq, hU 1 (by decide)] at he
    linarith
  · exact ⟨by rw [h2, h2], fun _ => hn⟩

end OR.MachineGames
