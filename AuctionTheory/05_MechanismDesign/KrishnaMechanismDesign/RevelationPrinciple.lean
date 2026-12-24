/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.DirectMechanisms
import KrishnaPrivateValues.FirstPrice
import KrishnaPrivateValues.SecondPrice

/-!
# Selling mechanisms and the revelation principle

Krishna, *Auction Theory*, §5.1 and §5.1.1 (pp. 61-63).

* `Mechanism B`: an allocation rule and a payment rule for arbitrary message sets `B_i`;
  `Mechanism.IsEquilibrium`: every value's message maximises the expected payoff, an integral over
  the others' values, against all messages.
* `Mechanism.direct`: the composition of a mechanism with a strategy profile (Figure 5.1).
  `proposition_5_1`: the revelation principle. No measurability is needed: the payoffs in the direct
  mechanism are the same integrals.
* `ofFormat`: the standard auctions of Chapter 2 as mechanisms, with their symmetric equilibria
  (`isEquilibrium_ofFormat_iff`), the display on p. 62 (`claim_5_formats`), and the direct
  mechanisms of the first- and second-price auctions.

MWG's Proposition 23.D.1 is the same principle for types that range over a whole type space; here
the equilibrium condition is imposed at the possible values only.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} {B : ι → Type*}

/-- **§5.1** (Krishna, p. 61): a selling mechanism `(B, π, μ)`. At the messages `b`, buyer `i` gets
the object with probability `alloc b i` and makes the expected payment `pay b i`. The message sets
`B i` are arbitrary. -/
structure Mechanism {ι : Type*} (B : ι → Type*) where
  alloc : (∀ i, B i) → ι → ℝ
  pay : (∀ i, B i) → ι → ℝ

namespace Mechanism

variable (Γ : Mechanism B)

/-- **Figure 5.1** (Krishna, pp. 62-63): the direct mechanism that computes the messages `β(x)` for
the buyers, `Q = π ∘ β` and `M = μ ∘ β`. -/
def direct (β : ∀ i, ℝ → B i) : DirectMechanism ι where
  Q x := Γ.alloc fun j => β j (x j)
  M x := Γ.pay fun j => β j (x j)

variable [Fintype ι] [DecidableEq ι]

/-- The expected payoff of buyer `i` with value `x` who sends the message `b` when the others follow
the strategies `β_j`. -/
noncomputable def interimPayoff (E : Env ι) (β : ∀ i, ℝ → B i) (i : ι) (x : ℝ) (b : B i) : ℝ :=
  ∫ y, (Γ.alloc (Function.update (fun j => β j (y j)) i b) i * x -
    Γ.pay (Function.update (fun j => β j (y j)) i b) i) ∂E.prior

/-- **p. 62** (Krishna): `β` is an equilibrium of the mechanism if for every buyer `i` and every
value `x` the message `β_i(x)` maximises `i`'s expected payoff given the others' strategies. -/
def IsEquilibrium (E : Env ι) (β : ∀ i, ℝ → B i) : Prop :=
  ∀ i, ∀ x ∈ E.X i, ∀ b, Γ.interimPayoff E β i x b ≤ Γ.interimPayoff E β i x (β i x)

omit [Fintype ι] in
/-- Reporting `z` to the direct mechanism is sending the message `β_i(z)`. -/
theorem play_update (β : ∀ i, ℝ → B i) (y : ι → ℝ) (i : ι) (z : ℝ) :
    (fun j => β j (Function.update y i z j)) = Function.update (fun j => β j (y j)) i (β i z) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The expected payoff from the report `z` in the direct mechanism is that from the message
`β_i(z)` in the original mechanism. -/
theorem direct_interimPayoff (E : Env ι) (β : ∀ i, ℝ → B i) (i : ι) (x z : ℝ) :
    (Γ.direct β).interimPayoff E i x z = Γ.interimPayoff E β i x (β i z) := by
  simp only [DirectMechanism.interimPayoff, direct, play_update, interimPayoff]

variable {Γ}

/-- **Proposition 5.1** (Krishna, p. 62), the revelation principle. For every equilibrium `β` of a
mechanism there is a direct mechanism in which (1) reporting the value truthfully is an equilibrium,
and (2) the outcome at every profile of values is that of the given equilibrium. Each buyer's
expected payoff at each value is also the same. -/
theorem proposition_5_1 {E : Env ι} {β : ∀ i, ℝ → B i} (h : Γ.IsEquilibrium E β) :
    ∃ K : DirectMechanism ι, K.IsIC E ∧
      (∀ x, K.Q x = Γ.alloc (fun j => β j (x j)) ∧ K.M x = Γ.pay fun j => β j (x j)) ∧
      ∀ i x, K.payoff E i x = Γ.interimPayoff E β i x (β i x) := by
  refine ⟨Γ.direct β, fun i x hx z _ => ?_, fun x => ⟨rfl, rfl⟩,
    fun i x => Γ.direct_interimPayoff E β i x x⟩
  rw [DirectMechanism.payoff, direct_interimPayoff, direct_interimPayoff]
  exact h i x hx (β i z)

/-- The direct mechanism of Proposition 5.1 is individually rational iff no buyer has a negative
expected payoff in the original equilibrium. -/
theorem direct_isIR_iff {E : Env ι} {β : ∀ i, ℝ → B i} :
    (Γ.direct β).IsIR E ↔ ∀ i, ∀ x ∈ E.X i, 0 ≤ Γ.interimPayoff E β i x (β i x) := by
  simp only [DirectMechanism.IsIR, DirectMechanism.payoff, direct_interimPayoff]

/-- Truth-telling is an equilibrium of a direct mechanism, seen as a mechanism whose messages are
real numbers, only if it is incentive compatible. (Reports outside `X_i` are also messages here, so
the converse needs a condition on them.) -/
theorem isIC_of_isEquilibrium {E : Env ι} {Γ : Mechanism fun _ : ι => ℝ}
    (h : Γ.IsEquilibrium E fun _ x => x) :
    (DirectMechanism.mk Γ.alloc Γ.pay).IsIC E := by
  intro i x hx z _
  exact h i x hx z

end Mechanism

/-! ### Standard auctions as mechanisms -/

variable [Fintype ι]

/-- **p. 62** (Krishna): a standard auction is a mechanism. The messages are the bids. -/
noncomputable def ofFormat (A : Format ι) : Mechanism fun _ : ι => ℝ where
  alloc b i := winProb A.reserve b i
  pay b i := A.payment b i

/-- **p. 62** (Krishna): the allocation and payment rules of the first- and second-price auctions
without a reserve price. If `b_i` is the highest bid, buyer `i` gets the object; he pays `b_i` in
the first-price and the highest competing bid in the second-price auction; everybody else gets and
pays nothing. In a tie, `winProb` gives each highest bidder the same chance. -/
theorem claim_5_formats [DecidableEq ι] [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) {i : ι}
    (hi : ∀ j, j ≠ i → b j < b i) :
    (ofFormat (firstPrice ι 0)).alloc b i = 1 ∧ (ofFormat (secondPrice ι 0)).alloc b i = 1 ∧
      (ofFormat (firstPrice ι 0)).pay b i = b i ∧
      (ofFormat (secondPrice ι 0)).pay b i = highestRival b i ∧
      ∀ j, j ≠ i → (ofFormat (firstPrice ι 0)).alloc b j = 0 ∧
        (ofFormat (secondPrice ι 0)).alloc b j = 0 ∧
        (ofFormat (firstPrice ι 0)).pay b j = 0 ∧ (ofFormat (secondPrice ι 0)).pay b j = 0 := by
  have h1 : winProb 0 b i = 1 := winProb_of_forall_lt (hb i) hi
  have h2 : max 0 (highestRival b i) = highestRival b i := by
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    exact max_eq_right (hj ▸ hb j)
  refine ⟨h1, h1, ?_, ?_, fun j hj => ?_⟩
  · simp only [ofFormat, firstPrice_payment, h1, one_mul]
  · simp only [ofFormat, secondPrice_payment, h1, one_mul, h2]
  · have h0 : winProb 0 b j = 0 := winProb_of_lt (hi j hj)
    refine ⟨h0, h0, ?_, ?_⟩
    · simp only [ofFormat, firstPrice_payment, h0, zero_mul]
    · simp only [ofFormat, secondPrice_payment, h0, zero_mul]

variable [DecidableEq ι]

/-- The expected payoffs in the mechanism are those of Chapter 2. -/
theorem ofFormat_interimPayoff (A : Format ι) (E : Env ι) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    (ofFormat A).interimPayoff E β i x b = A.interimPayoff E.μ β i x b := by
  simp only [Mechanism.interimPayoff, ofFormat, Format.interimPayoff, Format.payoff_eq]
  rfl

/-- A symmetric equilibrium of an auction in the sense of Chapter 2 is an equilibrium of the
mechanism in the sense of §5.1. -/
theorem isEquilibrium_ofFormat_iff {A : Format ι} (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) :
    (ofFormat A).IsEquilibrium (Env.ofDists fun _ => D) (fun _ => β) ↔ A.IsSymmetricEq D β := by
  rw [Format.isSymmetricEq_iff hA hβ]
  simp only [Mechanism.IsEquilibrium, ofFormat_interimPayoff]
  rfl

/-- The revelation principle applied to the first-price auction: the direct mechanism that bids
`β^I(x) = E[Y₁ | Y₁ < x]` for the buyers is incentive compatible. -/
theorem firstPrice_direct_isIC [Nontrivial ι] (D : ValueDist) :
    ((ofFormat (firstPrice ι 0)).direct fun _ => firstPriceBid D (Fintype.card ι)).IsIC
      (Env.ofDists fun _ => D) := by
  have hβ := (firstPriceBid_monotone D (Fintype.one_lt_card (α := ι))).measurable.aemeasurable
    (μ := D.law)
  have h := (isEquilibrium_ofFormat_iff (firstPrice_isMeasurable 0) hβ).2
    (proposition_2_2 (ι := ι) D)
  intro i x hx z _
  rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
  exact h i x hx _

/-- The direct mechanism of the second-price auction with reserve price `r`, in which the buyers bid
their values. -/
noncomputable def secondPriceDirect (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℝ) :
    DirectMechanism ι := (ofFormat (secondPrice ι r)).direct fun _ x => x

theorem secondPriceDirect_Q (r : ℝ) (x : ι → ℝ) (i : ι) :
    (secondPriceDirect ι r).Q x i = winProb r x i := rfl

theorem secondPriceDirect_M (r : ℝ) (x : ι → ℝ) (i : ι) :
    (secondPriceDirect ι r).M x i = winProb r x i * max r (highestRival x i) :=
  secondPrice_payment r x i

/-- In the second-price auction no bid does better than the value, whatever the others bid. This is
Proposition 2.1; for `r ≥ 0` it holds also with a single buyer, who faces the reserve price
only. -/
theorem secondPriceDirect_dominant {r : ℝ} (hr0 : 0 ≤ r) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    (secondPriceDirect ι r).Q (Function.update y i z) i * x -
        (secondPriceDirect ι r).M (Function.update y i z) i ≤
      (secondPriceDirect ι r).Q (Function.update y i x) i * x -
        (secondPriceDirect ι r).M (Function.update y i x) i := by
  rcases subsingleton_or_nontrivial ι with hs | hs
  · have hw : ∀ b : ι → ℝ, winProb r b i = if r ≤ b i then 1 else 0 := fun b => by
      split_ifs with h
      · exact winProb_of_forall_lt h fun j hj => absurd (Subsingleton.elim j i) hj
      · exact winProb_of_lt_reserve (not_le.1 h)
    have hr : ∀ b : ι → ℝ, highestRival b i = 0 := fun b => by
      have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      unfold highestRival orderStat
      simp
    simp only [secondPriceDirect_Q, secondPriceDirect_M, hw, hr, Function.update_self,
      max_eq_left hr0]
    split_ifs <;> linarith
  · have h := secondPrice_payoff_le_self r y i x z
    rw [Format.payoff_eq, Format.payoff_eq] at h
    exact h

end Krishna.MechanismDesign
