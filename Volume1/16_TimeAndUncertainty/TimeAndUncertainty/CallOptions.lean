/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.TerminalSpanning
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Sort

/-!
# Primary securities and European calls

Kreps I, Problem 16.10, p. 435. The exact call payoffs are
max(d(realized state) − d(strike state), 0). An increasing enumeration gives
a lower triangular payoff matrix with positive diagonal. Nonsingularity proves
terminal replication; TerminalSpanning gives dynamic completeness. The final
source wrapper derives the enumeration from injectivity and accepts the book's
arbitrary labels with the maximal dividend distinguished.

The primary security's positive payment at every terminal node is explicit.
Assumption 16.5 alone only requires nonnegative dividends. If a zero payment is
allowed, the constructed two-terminal-node example is viable and satisfies
16.5, but its transfer space is incomplete. Thus this boundary cannot silently
be included in the positive-payment theorem. The concrete call family also has
explicit viable quotes and satisfies 16.5 on a nontrivial horizon.
-/

namespace Kreps.TimeAndUncertainty

/-- The literal primary security and calls, after increasing enumeration of terminal dividends. -/
noncomputable def callPayoffMatrix {n : ℕ} (d : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i => Fin.cases (d i) (fun j => max (d i - d j.castSucc) 0)

/-- Calls with strikes above the realized primary dividend have zero payoffs, making the ordered
matrix lower triangular. -/
theorem callPayoffMatrix_lower {n : ℕ} {d : Fin (n + 1) → ℝ} (hd : StrictMono d) :
    (callPayoffMatrix d).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  revert hij
  refine Fin.cases ?_ (fun j => ?_) j
  · intro h
    exact (not_lt_of_ge (Fin.zero_le i) h).elim
  · intro h
    change max (d i - d j.castSucc) 0 = 0
    apply max_eq_right
    apply sub_nonpos.mpr
    apply hd.monotone
    change i.val ≤ j.val
    change i.val < j.val + 1 at h
    omega

/-- A positive lowest primary dividend and distinct successive dividends give positive diagonal
entries. -/
theorem callPayoffMatrix_diagonal_pos {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) : ∀ i, 0 < callPayoffMatrix d i i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0
  · change 0 < max (d j.succ - d j.castSucc) 0
    exact (sub_pos.mpr (hd j.castSucc_lt_succ)).trans_le (le_max_left _ _)

/-- The determinant is nonzero by the triangular formula and positive diagonal. -/
theorem callPayoffMatrix_det_ne_zero {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) : (callPayoffMatrix d).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (callPayoffMatrix_lower hd)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (callPayoffMatrix_diagonal_pos hd h0 i).ne'

/-- The exact primary-plus-call payoff matrix replicates every terminal payoff vector. -/
theorem call_options_span {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) (v : Fin (n + 1) → ℝ) :
    ∃ a : Fin (n + 1) → ℝ, (callPayoffMatrix d).mulVec a = v := by
  apply (Matrix.mulVec_surjective_iff_isUnit.mpr ?_) v
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (callPayoffMatrix_det_ne_zero hd h0))

/-- A concrete primary/call market on any finite event tree, trading before terminal nodes and
paying only at those nodes. -/
noncomputable def callOptionMarket {N : Type*} {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) (d : Fin (n + 1) → ℝ)
    (q : N → Fin (n + 1) → ℝ) : Securities N (Fin (n + 1)) := by
  classical
  exact ⟨T.predecessor, fun m _ => ¬ Terminal T m, q,
    fun m i => if hm : Terminal T m then callPayoffMatrix d (e.symm ⟨m, hm⟩) i else 0⟩

open Classical in
/-- Every terminal unit claim is replicated by an explicit portfolio obtained from the
nonsingular payoff matrix. -/
theorem callOptionMarket_spans {N : Type*} {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) (q : N → Fin (n + 1) → ℝ) :
    ∀ s : TerminalState T, ∃ a : Fin (n + 1) → ℝ, ∀ m,
      (∑ i, a i * (callOptionMarket T e d q).dividend m i) = if m = s.val then 1 else 0 := by
  classical
  intro s
  obtain ⟨a, ha⟩ := call_options_span hd h0 (Pi.single (e.symm s) 1)
  refine ⟨a, fun m => ?_⟩
  by_cases hm : Terminal T m
  · have hh := congrFun ha (e.symm ⟨m, hm⟩)
    have he : e.symm ⟨m, hm⟩ = e.symm s ↔ m = s.val := by
      rw [e.symm.injective.eq_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simpa only [callOptionMarket, dite_eq_left hm, Matrix.mulVec, dotProduct,
      mul_comm, Pi.single_apply, he] using hh
  · have hms : m ≠ s.val := fun h => hm (h.symm ▸ s.property)
    simp [callOptionMarket, hm, hms]

/-- Problem 16.10 for an increasingly enumerated dividend vector, including the full event-tree
completeness conclusion. -/
theorem problem_16_10_sorted {N : Type*} [Fintype N] {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) {d : Fin (n + 1) → ℝ}
    (hd : StrictMono d) (h0 : 0 < d 0) (q : N → Fin (n + 1) → ℝ)
    (hv : Viable (callOptionMarket T e d q)) :
    Module.finrank ℝ (transferSpace (callOptionMarket T e d q)) = Fintype.card N - 1 :=
  terminal_spanning_complete T _ rfl (fun _ hn _ => hn)
    (callOptionMarket_spans T e hd h0 q) hv

/-- Distinct real values on an arbitrary finite type admit an increasing enumeration; sorted
labels are derived. -/
theorem increasing_enumeration {X : Type*} [Fintype X] {n : ℕ}
    (hc : Fintype.card X = n) {d : X → ℝ} (hd : Function.Injective d) :
    ∃ e : Fin n ≃ X, StrictMono (d ∘ e) := by
  let : LinearOrder X := LinearOrder.lift' d hd
  let e := monoEquivOfFin X hc
  exact ⟨e.toEquiv, fun _ _ h => e.strictMono h⟩

open Classical in
/-- Collecting coefficients by security index preserves the total payoff, even when selected
indices repeat. -/
theorem collect_portfolio_weights {I S : Type*} [Fintype I] [Fintype S]
    (f : I → S) (a : I → ℝ) (v : S → ℝ) :
    (∑ s, (∑ i, if f i = s then a i else 0) * v s) = ∑ i, a i * v (f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

open Classical in
/-- Problem 16.10 in the printed indexing: a primary security with distinct positive terminal
dividends and one call at each nonmaximal strike gives complete markets under viability. No
sorted-label, spanning or pricing-uniqueness premise is assumed. -/
theorem problem_16_10 {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ m, ¬ Terminal T m → ∀ i, A.trades m i)
    (hoff : ∀ m, ¬ Terminal T m → ∀ i, A.dividend m i = 0)
    (s0 : S) (d : TerminalState T → ℝ) (hd : Function.Injective d)
    (hpos : ∀ s, 0 < d s) (hprimary : ∀ s : TerminalState T, A.dividend s.val s0 = d s)
    (smax : TerminalState T) (hmax : ∀ s, s ≠ smax → d s < d smax)
    (hcall : ∀ s : TerminalState T, s ≠ smax → ∃ i : S,
      ∀ t : TerminalState T, A.dividend t.val i = max (d t - d s) 0)
    (hv : Viable A) : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  let : Nonempty (TerminalState T) := ⟨smax⟩
  obtain ⟨n, hc⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt (Fintype.card_pos (α := TerminalState T)))
  obtain ⟨e, he⟩ := increasing_enumeration hc hd
  have hlast : e (Fin.last n) = smax := by
    by_contra hn
    have hlt := hmax _ hn
    obtain ⟨j, hj⟩ := e.surjective smax
    have hle := he.monotone (Fin.le_last j)
    change d (e j) ≤ d (e (Fin.last n)) at hle
    rw [hj] at hle
    linarith
  have hstrikes : ∀ j : Fin n, e j.castSucc ≠ smax := by
    intro j h
    have heq : j.castSucc = Fin.last n := e.injective (h.trans hlast.symm)
    exact (ne_of_lt j.castSucc_lt_last) heq
  choose f hf using fun j : Fin n => hcall (e j.castSucc) (hstrikes j)
  let index : Fin (n + 1) → S := Fin.cases s0 f
  have hpay : ∀ (t : TerminalState T) i,
      A.dividend t.val (index i) = callPayoffMatrix (d ∘ e) (e.symm t) i := by
    intro t i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [index, callPayoffMatrix, Fin.cases_zero, Function.comp_apply,
        e.apply_symm_apply] using hprimary t
    · simpa only [index, callPayoffMatrix, Fin.cases_succ, Function.comp_apply,
        e.apply_symm_apply] using hf j t
  apply terminal_spanning_complete T A ht htrade ?_ hv
  intro s
  obtain ⟨a, ha⟩ := call_options_span he (hpos (e 0)) (Pi.single (e.symm s) 1)
  refine ⟨fun i => ∑ j, if index j = i then a j else 0, fun m => ?_⟩
  rw [collect_portfolio_weights]
  by_cases hm : Terminal T m
  · have hh := congrFun ha (e.symm ⟨m, hm⟩)
    have hei : e.symm ⟨m, hm⟩ = e.symm s ↔ m = s.val := by
      rw [e.symm.injective.eq_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, hei] at hh
    calc
      (∑ i, a i * A.dividend m (index i)) =
          ∑ i, callPayoffMatrix (d ∘ e) (e.symm ⟨m, hm⟩) i * a i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hpay ⟨m, hm⟩ i, mul_comm]
      _ = _ := hh
  · have hms : m ≠ s.val := fun h => hm (h.symm ▸ s.property)
    simp [hoff m hm, hms]

/-- Present-value quotes supply a concrete viable price system for the primary/call family. -/
theorem callOptionMarket_viable_quotes {N : Type*} [Fintype N] {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) (d : Fin (n + 1) → ℝ) :
    ∃ q, Viable (callOptionMarket T e d q) := by
  let q := presentValuePrice T (callOptionMarket T e d 0) (fun _ => 1)
  refine ⟨q, (lemma_16_11b T _ rfl (fun _ => zero_lt_one) ?_).1⟩
  intro m s _
  rfl

/-- The concrete family satisfies Assumption 16.5 on a nontrivial horizon with nonnegative
dividends. -/
theorem callOptionMarket_bookSecurities {N : Type*} {n : ℕ} (T : EventTree N)
    (e : Fin (n + 1) ≃ TerminalState T) {d : Fin (n + 1) → ℝ}
    (hd : ∀ i, 0 ≤ d i) (q : N → Fin (n + 1) → ℝ)
    (hr : ¬ Terminal T T.root) : BookSecurities T (callOptionMarket T e d q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro m i
    by_cases hm : Terminal T m
    · change 0 ≤ dite (Terminal T m) _ _
      rw [dite_eq_left hm]
      refine Fin.cases (hd _) (fun _ => le_max_right _ _) i
    · simp [callOptionMarket, hm]
  · intro m i hm
    change ¬ Terminal T m at hm
    simpa only [Terminal, not_forall, Classical.not_not] using hm
  · intro m i hm
    have hterm : Terminal T m := by
      by_contra hn
      simp [callOptionMarket, hn] at hm
    have hne : T.root ≠ m := fun he => hr (he.symm ▸ hterm)
    exact ⟨T.root, ⟨root_mem_ancestry T m, hne⟩, hr⟩

/-- The two-date tree with one initial and two terminal contingencies. -/
def twoTerminalTree : EventTree (Fin 3) where
  root := 0
  predecessor := fun m => if m = 0 then none else some 0
  date := fun m => if m = 0 then 0 else 1
  root_predecessor := by simp
  root_unique := by intro m hm; simpa using hm
  earlier := by
    intro m p hm
    by_cases hz : m = 0
    · simp [hz] at hm
    · simp only [hz, ite_false, Option.some.injEq] at hm
      subst p
      simp [hz]

/-- A primary payoff vector (0,1) and the call struck at zero have identical payoffs and unit
initial prices. -/
def zeroLowestDividendMarket : Securities (Fin 3) (Fin 2) where
  predecessor := fun m => if m = 0 then none else some 0
  trades := fun m _ => m = 0
  price := fun m _ => if m = 0 then 1 else 0
  dividend := fun m _ => if m = 2 then 1 else 0

/-- The two assets are exactly the primary security and its zero-strike call, with distinct
primary dividends. -/
theorem zeroLowestDividendMarket_payoffs :
    zeroLowestDividendMarket.dividend 1 0 = 0 ∧
    zeroLowestDividendMarket.dividend 2 0 = 1 ∧
    (∀ m : Fin 3, zeroLowestDividendMarket.dividend m 1 =
      max (zeroLowestDividendMarket.dividend m 0 - 0) 0) := by
  norm_num [zeroLowestDividendMarket]
  intro m
  fin_cases m <;> norm_num

/-- The zero-dividend state receives no transfer from any portfolio; only the other state can be
financed. -/
theorem zeroLowestDividendMarket_transfer (y : Fin 3 → Fin 2 → ℝ) :
    transfer zeroLowestDividendMarket y = ![-(y 0 0 + y 0 1), 0, y 0 0 + y 0 1] := by
  funext m
  fin_cases m
  · simp [transfer, inherited, zeroLowestDividendMarket, Fin.sum_univ_two]
  · simp [transfer, inherited, zeroLowestDividendMarket]
  · simp [transfer, inherited, zeroLowestDividendMarket, Fin.sum_univ_two]

/-- Strictly positive unit state prices annihilate every attainable transfer in the boundary
example. -/
theorem zeroLowestDividendMarket_pricing :
    (fun _ : Fin 3 => (1 : ℝ)) ∈ PricingVectors (transferSpace zeroLowestDividendMarket) := by
  refine ⟨fun _ => zero_lt_one, ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := (mem_transferSpace _ _).mp hx
  rw [zeroLowestDividendMarket_transfer y]
  simp [dotProduct, Fin.sum_univ_succ]

/-- The zero-lowest-dividend example is economically viable under the chapter's original
definition. -/
theorem zeroLowestDividendMarket_viable : Viable zeroLowestDividendMarket :=
  viable_of_pricing zeroLowestDividendMarket_pricing

/-- The boundary example satisfies every general security restriction in Assumption 16.5. -/
theorem zeroLowestDividendMarket_bookSecurities :
    BookSecurities twoTerminalTree zeroLowestDividendMarket := by
  have hdesc (m : Fin 3) (hm : m ≠ 0) : StrictDescendant twoTerminalTree 0 m :=
    ⟨root_mem_ancestry twoTerminalTree m, Ne.symm hm⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro m s
    simp only [zeroLowestDividendMarket]
    split_ifs <;> norm_num
  · intro m s hm
    change m = 0 at hm
    subst m
    exact ⟨1, hdesc 1 (by decide)⟩
  · intro m s hm
    have he : m = 2 := by
      by_contra hn
      simp [zeroLowestDividendMarket, hn] at hm
    subst m
    exact ⟨0, hdesc 2 (by decide), rfl⟩

/-- Allowing a zero lowest primary dividend invalidates completeness, despite viability and
distinct terminal dividends. -/
theorem zeroLowestDividendMarket_incomplete :
    Module.finrank ℝ (transferSpace zeroLowestDividendMarket) ≠ Fintype.card (Fin 3) - 1 := by
  intro hd
  have ha := lemma_16_10_necessary zeroLowestDividendMarket_pricing hd 0 1
  obtain ⟨y, _, he⟩ := (mem_transferSpace _ _).mp ha
  rw [zeroLowestDividendMarket_transfer y] at he
  have hz := congrFun he 1
  norm_num [arrowTransfer, Pi.single_apply] at hz

end Kreps.TimeAndUncertainty
