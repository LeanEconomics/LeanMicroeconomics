/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.SellingMechanisms
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Correlated discrete signals: beliefs, interim payoffs and revenue

Krishna, *Auction Theory*, Section 10.2, pp. 151-152. Each buyer has finitely many signals.

* `SignalLaw`: the joint distribution of the signals; `marginal` and `beliefs`, the matrix `Π_i` of
  the conditional probabilities `π(x_{-i} | x_i)`.
* `interimPayoff` and `IsBayesEq`: expected payoffs given the own signal, and Bayesian-Nash
  equilibrium of any mechanism.
* `revenue_add_payoffs`: revenue and expected payoffs add up to the expected value of the object to
  the buyer who gets it. `revenue_le_surplus`: no feasible and individually rational mechanism earns
  more than the expected highest value; `extraction_consequences` describes the case of equality.
* `exists_lottery`: if `Π_i` has full row rank, every vector is of the form `Π_i c`.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X B : ι → Type*} [∀ i, Fintype (X i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
variable (X) in
/-- The profiles `x_{-i}` of the signals of the buyers other than `i`. -/
abbrev OthersSignals (i : ι) : Type _ := ∀ j : {j // j ≠ i}, X j

/-- The profile `(x_i, x_{-i})`. -/
def glue (i : ι) (s : X i) (y : OthersSignals X i) : ∀ j, X j := (Equiv.piSplitAt i X).symm (s, y)

omit [Fintype ι] [∀ i, Fintype (X i)] in
@[simp]
theorem glue_self (i : ι) (s : X i) (y : OthersSignals X i) : glue i s y i = s := by
  simp [glue]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem glue_ne (i : ι) (s : X i) (y : OthersSignals X i) (j : {j // j ≠ i}) :
    glue i s y j = y j := by
  simp [glue, j.2]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem glue_eta (i : ι) (x : ∀ j, X j) : glue i (x i) (fun j => x j) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · exact glue_ne i _ _ ⟨j, h⟩

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem glue_update (i : ι) (s z : X i) (y : OthersSignals X i) :
    Function.update (glue i s y) i z = glue i z y := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h, glue_ne i s y ⟨j, h⟩, glue_ne i z y ⟨j, h⟩]

/-- Sums over all profiles, one buyer's signal at a time. -/
theorem sum_glue (i : ι) (f : (∀ j, X j) → ℝ) :
    ∑ x, f x = ∑ s, ∑ y : OthersSignals X i, f (glue i s y) := by
  rw [← Fintype.sum_prod_type' fun s y => f (glue i s y)]
  exact (Equiv.sum_comp (Equiv.piSplitAt i X).symm f).symm

/-- The profile of the signals `a` and `b` of two buyers. -/
def pairUp {X : Fin 2 → Type*} (a : X 0) (b : X 1) : ∀ j, X j := (piFinTwoEquiv X).symm (a, b)

theorem pairUp_zero {X : Fin 2 → Type*} (a : X 0) (b : X 1) : pairUp a b 0 = a := rfl

theorem pairUp_one {X : Fin 2 → Type*} (a : X 0) (b : X 1) : pairUp a b 1 = b := rfl

/-- Sums over the profiles of two buyers. -/
theorem sum_pairUp {X : Fin 2 → Type*} [∀ i, Fintype (X i)] (f : (∀ j, X j) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f (pairUp a b) := by
  rw [← Fintype.sum_prod_type' fun a b => f (pairUp a b)]
  exact (Equiv.sum_comp (piFinTwoEquiv X).symm f).symm

omit [∀ i, Fintype (X i)] in
variable (X) in
/-- **The joint distribution of the signals** (Krishna, p. 151). The signals may be correlated. -/
structure SignalLaw [∀ i, Fintype (X i)] where
  p : (∀ j, X j) → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

variable (P : SignalLaw X)

/-- The probability that buyer `i` has the signal `s`. -/
def SignalLaw.marginal (i : ι) (s : X i) : ℝ := ∑ y : OthersSignals X i, P.p (glue i s y)

/-- **The matrix of beliefs** `Π_i` (Krishna, p. 152): the row of the signal `s` consists of the
conditional probabilities `π(x_{-i} | s)`. If `s` has probability zero, the row is zero. -/
noncomputable def SignalLaw.beliefs (i : ι) : Matrix (X i) (OthersSignals X i) ℝ :=
  Matrix.of fun s y => P.p (glue i s y) / P.marginal i s

variable {P}

theorem SignalLaw.marginal_nonneg (i : ι) (s : X i) : 0 ≤ P.marginal i s :=
  Finset.sum_nonneg fun _ _ => P.nonneg _

theorem SignalLaw.p_le_marginal (i : ι) (x : ∀ j, X j) : P.p x ≤ P.marginal i (x i) := by
  have := Finset.single_le_sum (f := fun y : OthersSignals X i => P.p (glue i (x i) y))
    (fun _ _ => P.nonneg _) (Finset.mem_univ fun j : {j // j ≠ i} => x j)
  rwa [glue_eta] at this

theorem SignalLaw.beliefs_nonneg (i : ι) (s : X i) (y : OthersSignals X i) :
    0 ≤ P.beliefs i s y := div_nonneg (P.nonneg _) (P.marginal_nonneg i s)

/-- The joint probability is the marginal probability times the conditional one. -/
theorem SignalLaw.marginal_mul_beliefs (i : ι) (s : X i) (y : OthersSignals X i) :
    P.marginal i s * P.beliefs i s y = P.p (glue i s y) := by
  by_cases h : P.marginal i s = 0
  · have := P.p_le_marginal i (glue i s y)
    rw [glue_self, h] at this
    rw [h, zero_mul]
    exact le_antisymm (P.nonneg _) this
  · exact mul_div_cancel₀ _ h

/-- Each row of `Π_i` adds up to one. -/
theorem SignalLaw.sum_beliefs {i : ι} {s : X i} (h : P.marginal i s ≠ 0) :
    ∑ y, P.beliefs i s y = 1 := by
  change ∑ y, P.p (glue i s y) / P.marginal i s = 1
  rw [← Finset.sum_div]
  exact div_self h

/-! ### Payoffs and equilibrium -/

variable (P)

/-- The expected payoff of buyer `i` with the signal `s` who sends the message `b`, when the others
follow the strategies `β`. -/
noncomputable def interimPayoff (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (i : ι) (s : X i) (b : B i) : ℝ :=
  ∑ y, P.beliefs i s y *
    outcomePayoff Γ v i (Function.update (playAt β (glue i s y)) i b) (glue i s y)

/-- **Bayesian-Nash equilibrium** of a mechanism: no buyer has a better message at any signal. For
truthful strategies in a direct mechanism this is incentive compatibility. -/
def IsBayesEq (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i) : Prop :=
  ∀ i s b, interimPayoff P Γ v β i s b ≤ interimPayoff P Γ v β i s (β i s)

/-- The seller's expected revenue. -/
def revenue (Γ : Mechanism B) (β : ∀ i, X i → B i) : ℝ := ∑ x, P.p x * ∑ i, Γ.pay (playAt β x) i

/-- The expected highest value: the largest total surplus. -/
noncomputable def surplus (v : ι → (∀ j, X j) → ℝ) : ℝ := ∑ x, P.p x * ⨆ i, v i x

variable {P}

/-- The expected payoff from the prescribed message. -/
theorem interimPayoff_self (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (i : ι) (s : X i) : interimPayoff P Γ v β i s (β i s) =
      ∑ y, P.beliefs i s y * outcomePayoff Γ v i (playAt β (glue i s y)) (glue i s y) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← playAt_update_signal, glue_update]

/-- An ex post equilibrium is a Bayesian-Nash equilibrium whatever the distribution of the
signals. -/
theorem IsExPostEq.isBayesEq {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (h : IsExPostEq Γ v β) (P : SignalLaw X) : IsBayesEq P Γ v β := by
  intro i s b
  rw [interimPayoff_self]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h (glue i s y) i b) (P.beliefs_nonneg i s y)

/-- Expected payoffs before the signals are known. -/
theorem sum_marginal_payoff (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i)
    (i : ι) : ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) =
      ∑ x, P.p x * outcomePayoff Γ v i (playAt β x) x := by
  rw [sum_glue i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [interimPayoff_self, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, P.marginal_mul_beliefs]

/-- **Revenue and payoffs share the value of the object**: revenue plus all expected payoffs is the
expected value of the object to the buyer who gets it. -/
theorem revenue_add_payoffs (Γ : Mechanism B) (v : ι → (∀ j, X j) → ℝ) (β : ∀ i, X i → B i) :
    revenue P Γ β + ∑ i, ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) =
      ∑ x, P.p x * ∑ i, Γ.alloc (playAt β x) i * v i x := by
  simp only [sum_marginal_payoff]
  rw [Finset.sum_comm, revenue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [outcomePayoff]
  ring

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- The value of the object to the buyer who gets it is at most the highest value, if the object is
allocated with total probability at most one and values are nonnegative. -/
theorem alloc_value_le {v : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} (hv : ∀ i, 0 ≤ v i x)
    {a : ι → ℝ} (ha : a ∈ saleAlloc ι) : ∑ i, a i * v i x ≤ ⨆ i, v i x := by
  have hle : ∀ i, v i x ≤ ⨆ i, v i x := fun i =>
    le_ciSup (Finite.bddAbove_range fun i => v i x) i
  have h0 : 0 ≤ ⨆ i, v i x := Real.iSup_nonneg hv
  calc ∑ i, a i * v i x ≤ ∑ i, a i * ⨆ i, v i x :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha.1 i)
    _ = (∑ i, a i) * ⨆ i, v i x := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ⨆ i, v i x := mul_le_mul_of_nonneg_right ha.2 h0
    _ = ⨆ i, v i x := one_mul _

/-- **The best possible outcome for the seller** (Krishna, p. 151): no mechanism in which the buyers
participate voluntarily, whatever its messages and its strategies, has a higher expected revenue
than the expected highest value. The seller may keep the object. -/
theorem revenue_le_surplus {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (hv : ∀ i x, 0 ≤ v i x) (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) : revenue P Γ β ≤ surplus P v := by
  have h1 := revenue_add_payoffs (P := P) Γ v β
  have h2 : 0 ≤ ∑ i, ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (P.marginal_nonneg i s) (hir i s)
  have h3 : ∑ x, P.p x * ∑ i, Γ.alloc (playAt β x) i * v i x ≤ surplus P v :=
    Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (alloc_value_le (fun i => hv i x) (hf _)) (P.nonneg x)
  linarith

/-- **Full extraction** means that expected payoffs are zero and the allocation is efficient: if the
revenue is the expected highest value, then at every signal of positive probability the expected
payoff is zero, and at every profile of positive probability the value of the object to the buyer
who gets it is the highest value. -/
theorem extraction_consequences {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (hv : ∀ i x, 0 ≤ v i x) (hf : ∀ b, Γ.alloc b ∈ saleAlloc ι)
    (hir : ∀ i s, 0 ≤ interimPayoff P Γ v β i s (β i s)) (h : revenue P Γ β = surplus P v) :
    (∀ i s, 0 < P.marginal i s → interimPayoff P Γ v β i s (β i s) = 0) ∧
      ∀ x, 0 < P.p x → ∑ i, Γ.alloc (playAt β x) i * v i x = ⨆ i, v i x := by
  have h1 := revenue_add_payoffs (P := P) Γ v β
  have hn : ∀ i ∈ Finset.univ, 0 ≤ ∑ s, P.marginal i s * interimPayoff P Γ v β i s (β i s) :=
    fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (P.marginal_nonneg i s) (hir i s)
  have hle : ∀ x ∈ Finset.univ, P.p x * ∑ i, Γ.alloc (playAt β x) i * v i x ≤
      P.p x * ⨆ i, v i x := fun x _ =>
    mul_le_mul_of_nonneg_left (alloc_value_le (fun i => hv i x) (hf _)) (P.nonneg x)
  have h2 := Finset.sum_nonneg hn
  have h3 := Finset.sum_le_sum hle
  rw [h, surplus] at h1
  constructor
  · intro i s hs
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (by linarith) i (Finset.mem_univ i)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (P.marginal_nonneg i s) (hir i s)).1 h4 s (Finset.mem_univ s)
    exact (mul_eq_zero.1 h5).resolve_left hs.ne'
  · intro x hx
    have h4 := (Finset.sum_eq_sum_iff_of_le hle).1 (by linarith) x (Finset.mem_univ x)
    exact mul_left_cancel₀ hx.ne' h4

/-- Conversely, if the allocation is efficient and all expected payoffs are zero, the revenue is the
expected highest value. -/
theorem revenue_eq_surplus {Γ : Mechanism B} {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i}
    (he : EfficientRule v fun x => Γ.alloc (playAt β x))
    (h0 : ∀ i s, interimPayoff P Γ v β i s (β i s) = 0) : revenue P Γ β = surplus P v := by
  have h1 := revenue_add_payoffs (P := P) Γ v β
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero] at h1
  rw [h1, surplus]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hx := he x
  have h2 : ∀ i, Γ.alloc (playAt β x) i * v i x = Γ.alloc (playAt β x) i * ⨆ i, v i x := by
    intro i
    rcases (hx.1.1 i).eq_or_lt with h | h
    · simp only at h
      rw [← h, zero_mul, zero_mul]
    · have : Nonempty ι := ⟨i⟩
      rw [le_antisymm (le_ciSup (Finite.bddAbove_range fun i => v i x) i) (ciSup_le (hx.2 i h))]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, hx.1.2, one_mul]

/-! ### Full rank -/

/-- **Full row rank** (Krishna, p. 152): if the rank of `Π_i` is the number `t_i` of signals of
buyer `i`, then for every vector `u` there is `c` with `Π_i c = u`. -/
theorem exists_lottery {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) (u : X i → ℝ) :
    ∃ c : OthersSignals X i → ℝ, ∀ s, ∑ y, P.beliefs i s y * c y = u s := by
  have htop : (P.beliefs i).mulVecLin.range = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, ← h]
    rfl
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.1 htop u
  exact ⟨c, fun s => congrFun hc s⟩

/-- If `Π_i` has full row rank, all signals of buyer `i` have positive probability. -/
theorem marginal_pos_of_rank {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) (s : X i) :
    0 < P.marginal i s := by
  obtain ⟨c, hc⟩ := exists_lottery h fun _ => 1
  refine lt_of_le_of_ne (P.marginal_nonneg i s) fun h0 => ?_
  have h1 := hc s
  have h2 : ∀ y, P.beliefs i s y = 0 := fun y => by
    change P.p (glue i s y) / P.marginal i s = 0
    rw [← h0, div_zero]
  simp [h2] at h1

/-- Full row rank requires that buyer `i` has at most as many signals as there are profiles of the
others' signals, `t_i ≤ ∏_{j ≠ i} t_j`. -/
theorem card_le_of_rank {i : ι} (h : (P.beliefs i).rank = Fintype.card (X i)) :
    Fintype.card (X i) ≤ ∏ j : {j // j ≠ i}, Fintype.card (X j) := by
  classical
  rw [← h, ← Fintype.card_pi]
  exact Matrix.rank_le_card_width _

end Krishna.InterdependentMechanisms
