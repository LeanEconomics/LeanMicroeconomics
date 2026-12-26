/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenStrategies
import KrishnaMultipleInterdependent.EqualGradients

/-!
# Several different objects

Krishna, *Auction Theory*, §18.2.2, pp. 263-265. A finite set `α` of different objects is for sale.
The value of a bundle is the sum of the values `v a i x` of its objects (additive separability).

* `ObjectMechanism`: for every profile of messages, the probabilities with which the buyers get each
  object, and one payment for every buyer. `claim_18_welfare`: a rule maximises the total value of
  all bundles if and only if it allocates every object efficiently.
* `objectwise`: one mechanism for each object, with the payments added. `objectwise_exPost`: if
  truth-telling is an ex post equilibrium of each, it is one of the combination, although a buyer
  may misreport to several mechanisms at once.
* `proposition_18_4`: with informationally separable values that satisfy the single crossing
  condition for every object, truth-telling is an efficient ex post equilibrium of the generalized
  VCG mechanism.
* `claim_18_sequence`: a sequence of English auctions is efficient too. Bidders may react to
  everything that happened in the earlier auctions.
* `claim_18_nonseparable`: the condition on gradients for each single object, from the arguments
  that lead to Proposition 18.3, and `claim_18_nonseparable_example`: nonseparable values for which
  no mechanism is efficient.
* `claim_18_nonseparable_printed_false`: efficiency can be attained for some values that are not
  separable.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

/-! ### Mechanisms for several objects -/

/-- A mechanism for the objects `α`: given the messages, `alloc b a i` is the probability that buyer
`i` gets object `a`, and `pay b i` is the expected payment of buyer `i`. With additive values the
joint distribution of the winners of different objects is irrelevant. -/
structure ObjectMechanism (α : Type*) {ι : Type*} (B : ι → Type*) where
  alloc : (∀ i, B i) → α → ι → ℝ
  pay : (∀ i, B i) → ι → ℝ

variable {α ι : Type*} [Fintype α] {X B : ι → Type*}

/-- The expected payoff of buyer `i` at the messages `b` and the signals `x`, if the value of a
bundle is the sum of the values `v a i x` of the objects in it. -/
def objectPayoff (Γ : ObjectMechanism α B) (v : α → ι → (∀ j, X j) → ℝ) (i : ι) (b : ∀ j, B j)
    (x : ∀ j, X j) : ℝ := ∑ a, Γ.alloc b a i * v a i x - Γ.pay b i

/-- **Ex post equilibrium** of a mechanism for several objects: at every profile of signals no other
message is better for any buyer while the others follow `β`. -/
def IsObjectExPostEq [DecidableEq ι] (Γ : ObjectMechanism α B) (v : α → ι → (∀ j, X j) → ℝ)
    (β : ∀ i, X i → B i) : Prop :=
  ∀ x i, ∀ b : B i, objectPayoff Γ v i (Function.update (playAt β x) i b) x ≤
    objectPayoff Γ v i (playAt β x) x

/-- **p. 264** (Krishna): "the problem of allocating the objects efficiently neatly decomposes". The
total value of all bundles is maximal at every profile of signals if and only if every object is
allocated efficiently, that is, only to buyers who value it most. -/
theorem claim_18_welfare [Fintype ι] {v : α → ι → (∀ j, X j) → ℝ}
    {Q : (∀ j, X j) → α → ι → ℝ} (hQ : ∀ x a, Q x a ∈ lotteries ι) :
    (∀ a, EfficientRule (v a) fun x => Q x a) ↔
      ∀ x, ∀ q : α → ι → ℝ, (∀ a, q a ∈ lotteries ι) →
        ∑ a, ∑ i, q a i * v a i x ≤ ∑ a, ∑ i, Q x a i * v a i x := by
  classical
  constructor
  · intro h x q hq
    exact Finset.sum_le_sum fun a _ =>
      (efficientRule_iff_welfare fun x => hQ x a).1 (h a) x (q a) (hq a)
  · intro h a
    rw [efficientRule_iff_welfare fun x => hQ x a]
    intro x l hl
    have h1 := h x (Function.update (Q x) a l) fun c => by
      by_cases hc : c = a
      · subst hc; rwa [Function.update_self]
      · rw [Function.update_of_ne hc]; exact hQ x c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun a => ∑ i, Q x a i * v a i x) (Finset.mem_univ a)] at h1
    have h2 : ∑ c ∈ Finset.univ.erase a, ∑ i, Function.update (Q x) a l c i * v c i x =
        ∑ c ∈ Finset.univ.erase a, ∑ i, Q x c i * v c i x :=
      Finset.sum_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [h2, Function.update_self] at h1
    linarith

/-! ### One mechanism for every object -/

/-- The combination of one direct mechanism `Γ a` for every object `a`: all of them get the same
reports, and the payments are added. -/
def objectwise (Γ : α → Mechanism X) : ObjectMechanism α X where
  alloc r a i := (Γ a).alloc r i
  pay r i := ∑ a, (Γ a).pay r i

/-- The payoff in the combination is the sum of the payoffs. -/
theorem objectwise_payoff (Γ : α → Mechanism X) (v : α → ι → (∀ j, X j) → ℝ) (i : ι)
    (r x : ∀ j, X j) :
    objectPayoff (objectwise Γ) v i r x = ∑ a, outcomePayoff (Γ a) (v a) i r x := by
  simp only [objectPayoff, objectwise, outcomePayoff, Finset.sum_sub_distrib]

/-- **p. 265** (Krishna): if truth-telling is an ex post equilibrium of each mechanism in isolation,
then no buyer can gain from misreporting signals to several of them simultaneously. -/
theorem objectwise_exPost [DecidableEq ι] {Γ : α → Mechanism X} {v : α → ι → (∀ j, X j) → ℝ}
    (h : ∀ a, IsExPostEq (Γ a) (v a) (truthful X)) :
    IsObjectExPostEq (objectwise Γ) v (truthful X) := by
  intro x i z
  rw [objectwise_payoff, objectwise_payoff]
  exact Finset.sum_le_sum fun a _ => h a x i z

/-- The values in the **separable model** (Krishna, p. 264). The signal of buyer `i` is a vector
`(x_a^i)_a` with one number for every object, and the value `v_a^i(x_a^1, …, x_a^N)` of object `a`
depends only on the signals that pertain to `a`. -/
def separableValue [Fintype ι] (V : α → Valuations ι) (a : α) (i : ι)
    (x : ∀ j, ∀ a, SignalOf (V a) j) : ℝ := valueOf (V a) i fun j => x j a

/-- **The generalized VCG mechanism for several objects** (Krishna, pp. 264-265): each buyer reports
all signals. Object `a` goes to the buyer with the highest value for `a` at the reports that pertain
to `a`, for the price `v_a^i(y_a^i(x_a^{-i}), x_a^{-i})` of Chapter 10. -/
noncomputable def objectVCG [Fintype ι] [DecidableEq ι] (V : α → Valuations ι) :
    ObjectMechanism α fun i => ∀ a, SignalOf (V a) i :=
  objectwise fun a => directOf (X := fun i => ∀ a, SignalOf (V a) i) (generalizedVCG (V a))
    fun _ x => x a

/-- **Proposition 18.4** (Krishna, p. 265). The buyers' valuations for the objects are additively
and informationally separable, and for each object they satisfy the single crossing condition (the
book assumes this on p. 264 and does not repeat it in the proposition). Then truth-telling is an ex
post equilibrium of the generalized VCG mechanism, and every object goes to a buyer who values it
most. -/
theorem proposition_18_4 [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : α → Valuations ι}
    (hV : ∀ a, (V a).SingleCrossing) :
    IsObjectExPostEq (objectVCG V) (separableValue V) (truthful _) ∧
      ∀ a, EfficientRule (separableValue V a) fun x => (objectVCG V).alloc x a :=
  ⟨objectwise_exPost fun a =>
      (claim_18_statistic (hV a) (X := fun i => ∀ a, SignalOf (V a) i) fun _ x => x a).1,
    fun a => (claim_18_statistic (hV a) (X := fun i => ∀ a, SignalOf (V a) i) fun _ x => x a).2⟩

/-- **Proposition 18.4** in terms of total value: at all signals the allocation maximises the sum of
the values of all bundles over all lotteries. -/
theorem proposition_18_4_welfare [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : α → Valuations ι}
    (hV : ∀ a, (V a).SingleCrossing) (x : ∀ j, ∀ a, SignalOf (V a) j) (q : α → ι → ℝ)
    (hq : ∀ a, q a ∈ lotteries ι) :
    ∑ a, ∑ i, q a i * separableValue V a i x ≤
      ∑ a, ∑ i, (objectVCG V).alloc x a i * separableValue V a i x :=
  (claim_18_welfare fun x a => ((proposition_18_4 hV).2 a x).1).1 (proposition_18_4 hV).2 x q hq

omit [Fintype α] in
/-- The hypothesis of Proposition 18.4 holds, for any set of objects and two buyers, for the values
`v_a^i = x_a^i + x_a^j / 2`. -/
theorem proposition_18_4_instance :
    ∃ V : α → Valuations (Fin 2), (∀ a, (V a).SingleCrossing) ∧
      ∀ a x, separableValue V a 0 x = x 0 a + 1 / 2 * x 1 a ∧
        separableValue V a 1 x = 1 / 2 * x 0 a + x 1 a :=
  ⟨fun _ => symmetricLinear (1 / 2) (by norm_num),
    fun _ => symmetricLinear_singleCrossing (1 / 2) (by norm_num) (by norm_num),
    fun _ _ => symmetricLinear_v (1 / 2) (by norm_num) _⟩

/-! ### A sequence of English auctions -/

/-- A plan of one bidder for a sequence of `n` English auctions: for every auction `a` and every
history, that is, the contingent plans that all bidders carried out in the auctions before `a`, a
contingent plan for auction `a`. The history contains at least as much as a bidder can observe. -/
abbrev SequencePlan (ι : Type*) (n : ℕ) :=
  ∀ a : Fin n, (∀ b : Fin n, b < a → ι → ExitPlan ι) → ExitPlan ι

/-- The contingent plans that are carried out in the auctions of the sequence. -/
def sequencePlay {n : ℕ} (σ : ι → SequencePlan ι n) (a : Fin n) : ι → ExitPlan ι := fun i =>
  σ i a fun b _ => sequencePlay σ b
termination_by a

/-- **p. 265** (Krishna): "in the separable model the `K` objects would also be efficiently
allocated in a sequence of English auctions. This assumes, of course, that the valuations for each
object `a` are such that an efficient equilibrium exists." Let `β a` be an efficient ex post
equilibrium of the English auction for object `a`. If the bidders follow `β a` in each auction,
whatever has happened before, then every object goes to a bidder who values it most, and at no
signals `x` does any plan `d` for the whole sequence, however it depends on the history, give a
bidder a higher total payoff. -/
theorem claim_18_sequence [Fintype ι] [DecidableEq ι] {n : ℕ} {V : Fin n → Valuations ι}
    {β : Fin n → ι → ℝ → ExitPlan ι} (h : ∀ a, IsExPostEquilibrium (V a) (β a))
    (he : ∀ a, IsEfficient (V a) (β a)) (x : Fin n → ι → ℝ) (hx : ∀ a, x a ∈ (V a).box) :
    (∀ i, ∀ d : SequencePlan ι n,
      ∑ a, englishPayoff (V a) (x a)
          (sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a) i ≤
        ∑ a, englishPayoff (V a) (x a) (sequencePlay (fun j a _ => β a j (x a j)) a) i) ∧
      ∀ a, ∀ i ∈ winners (sequencePlay (fun j a _ => β a j (x a j)) a),
        IsMaximal (V a).v (x a) i := by
  have hplay : ∀ a, sequencePlay (fun j a _ => β a j (x a j)) a = plansAt (β a) (x a) := by
    intro a
    funext j
    rw [sequencePlay]
    rfl
  constructor
  · intro i d
    refine Finset.sum_le_sum fun a _ => ?_
    have hdev : sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a =
        Function.update (plansAt (β a) (x a)) i
          (sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a i) := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj, sequencePlay, Function.update_of_ne hj]
        rfl
    rw [hdev, hplay]
    exact h a (x a) (hx a) i _
  · intro a i hi
    rw [hplay] at hi
    exact he a (x a) (hx a) i hi

/-- **p. 265** (Krishna): an efficient equilibrium of the sequence of English auctions exists if the
valuations for each object satisfy the average crossing condition of Chapter 9. -/
theorem claim_18_sequence_averageCrossing [Fintype ι] [DecidableEq ι] {n : ℕ}
    {V : Fin n → Valuations ι} (hV : ∀ a, (V a).AverageCrossing) :
    ∃ β : Fin n → ι → ℝ → ExitPlan ι, ∀ x : Fin n → ι → ℝ, (∀ a, x a ∈ (V a).box) →
      (∀ i, ∀ d : SequencePlan ι n,
        ∑ a, englishPayoff (V a) (x a)
            (sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a) i ≤
          ∑ a, englishPayoff (V a) (x a) (sequencePlay (fun j a _ => β a j (x a j)) a) i) ∧
        ∀ a, ∀ i ∈ winners (sequencePlay (fun j a _ => β a j (x a j)) a),
          IsMaximal (V a).v (x a) i := by
  choose β h1 h2 using fun a => proposition_9_2 (hV a)
  exact ⟨β, fun x hx => claim_18_sequence h1 h2 x hx⟩

/-! ### Values that are not separable -/

variable {L : ℕ} {D : ι → Set (Fin L → ℝ)}

/-- **p. 265** (Krishna): "the arguments leading up to Proposition 18.3" for several objects. Values
are additive, but the value of each object may depend on all signals. Suppose that a mechanism has
an efficient ex post equilibrium. At the signals `x`, with `x^i` interior, buyers `i` and `j` tie
for object `a₀` and all others value it less, while every other object `c` has a single buyer `m c`
with the highest value; and values are continuous in the signal of `i`. Then the gradients `a` and
`b` of the values of `i` and `j` for `a₀` satisfy `a = 0` or `b = c a` with `c ≤ 1`. -/
theorem claim_18_nonseparable [Fintype ι] [DecidableEq ι] {B : ι → Type*}
    {Γ : ObjectMechanism α B} {v : α → ι → (∀ j, D j) → ℝ} {β : ∀ i, D i → B i}
    (h : IsObjectExPostEq Γ v β) (he : ∀ a, EfficientRule (v a) fun x => Γ.alloc (playAt β x) a)
    {a₀ : α} {i j : ι} (hij : i ≠ j) {x : ∀ j, D j} (hD : D i ∈ nhds (x i : Fin L → ℝ))
    {a b : Fin L → ℝ} (ha : OwnGradient (v a₀ i) i x a) (hb : OwnGradient (v a₀ j) i x b)
    (htie : v a₀ j x = v a₀ i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v a₀ k) i x ∧ v a₀ k x < v a₀ i x) {m : α → ι}
    (hm : ∀ c, c ≠ a₀ → ∀ k, OwnContinuous (v c k) i x ∧ (k ≠ m c → v c k x < v c (m c) x)) :
    a = 0 ∨ ∃ c : ℝ, c ≤ 1 ∧ b = c • a := by
  classical
  refine (gradient_weak_iff a b).1 fun t ht => ?_
  by_contra hcon
  rw [not_le] at hcon
  have hself : ∀ w : (∀ j, D j) → ℝ, ∀ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, w (Function.update x i z) = g z) → g (x i) = w x := fun w g hg => by
    rw [← hg (x i), Function.update_eq_self]
  -- near `x` the other objects have the same winners
  have hnear : ∀ p : α × ι, ∀ᶠ z in nhds (x i : Fin L → ℝ), ∀ hz : z ∈ D i, p.1 ≠ a₀ →
      p.2 ≠ m p.1 →
        v p.1 p.2 (Function.update x i ⟨z, hz⟩) < v p.1 (m p.1) (Function.update x i ⟨z, hz⟩) := by
    rintro ⟨c, k⟩
    by_cases hc : c = a₀
    · exact .of_forall fun z hz h1 => absurd hc h1
    · by_cases hk : k = m c
      · exact .of_forall fun z hz _ h2 => absurd hk h2
      · obtain ⟨⟨g, hg1, hg2⟩, h1⟩ := hm c hc k
        obtain ⟨⟨g', hg1', hg2'⟩, -⟩ := hm c hc (m c)
        have h2 := hg2.eventually_lt hg2' (by
          rw [hself _ _ hg1, hself _ _ hg1']; exact h1 hk)
        filter_upwards [h2] with z hz hzD _ _
        simp only [hg1, hg1']
        exact hz
  have hN := (Filter.eventually_all.2 hnear).and hD
  obtain ⟨f, hf, hfa⟩ := ha
  have hg : ∀ k : {k // k ≠ i}, ∃ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, v a₀ k (Function.update x i z) = g z) ∧
        ((k : ι) = j → HasSignalGradient g b (x i)) ∧ ((k : ι) ≠ j → ContinuousAt g (x i)) := by
    intro k
    by_cases hk : (k : ι) = j
    · obtain ⟨g, h1, h2⟩ := hb
      exact ⟨g, fun z => by rw [hk]; exact h1 z, fun _ => h2, fun h => absurd hk h⟩
    · obtain ⟨g, h1, h2⟩ := (hlow k k.2 hk).1
      exact ⟨g, h1, fun h => absurd h hk, fun _ => h2⟩
  choose g hg1 hg2 hg3 using hg
  obtain ⟨y, hy, z, hz, h1, ⟨k, h2⟩, h3⟩ := exists_reversal (g := g) (b := fun _ => b)
    (T := {k | (k : ι) = j}) ⟨⟨j, hij.symm⟩, rfl⟩ hfa
    (fun k hk => ⟨hg2 k hk, by
      rw [hself _ _ (hg1 k), hself _ _ hf, show (k : ι) = j from hk]; exact htie⟩)
    (fun k hk => ⟨hg3 k hk, by rw [hself _ _ (hg1 k), hself _ _ hf]; exact (hlow k k.2 hk).2⟩)
    ht (fun k _ => hcon) hN
  set y' : D i := ⟨y, hy.2⟩ with hy'
  set z' : D i := ⟨z, hz.2⟩ with hz'
  -- the allocation of `a₀`
  have hay : Γ.alloc (playAt β (Function.update x i y')) a₀ i = 1 :=
    (he a₀).eq_one (x := Function.update x i y') fun k hk => by
      rw [hg1 ⟨k, hk⟩, hf]; exact h1 ⟨k, hk⟩
  have haz : Γ.alloc (playAt β (Function.update x i z')) a₀ i = 0 :=
    (he a₀).eq_zero (x := Function.update x i z') (k := k) (by rw [hg1 k, hf]; exact h2)
  -- the allocation of the other objects
  have hother : ∀ c, c ≠ a₀ → Γ.alloc (playAt β (Function.update x i y')) c i =
      Γ.alloc (playAt β (Function.update x i z')) c i := by
    intro c hc
    by_cases hi : i = m c
    · rw [(he c).eq_one (x := Function.update x i y') fun k hk => by
          have := hy.1 (c, k) hy.2 hc (hi ▸ hk)
          rw [← hi] at this; exact this,
        (he c).eq_one (x := Function.update x i z') fun k hk => by
          have := hz.1 (c, k) hz.2 hc (hi ▸ hk)
          rw [← hi] at this; exact this]
    · rw [(he c).eq_zero (x := Function.update x i y') (hy.1 (c, i) hy.2 hc hi),
        (he c).eq_zero (x := Function.update x i z') (hz.1 (c, i) hz.2 hc hi)]
  have hsum : ∀ w : ∀ j, D j, ∑ c ∈ Finset.univ.erase a₀,
      Γ.alloc (playAt β (Function.update x i y')) c i * v c i w = ∑ c ∈ Finset.univ.erase a₀,
        Γ.alloc (playAt β (Function.update x i z')) c i * v c i w := fun w =>
    Finset.sum_congr rfl fun c hc => by rw [hother c (Finset.ne_of_mem_erase hc)]
  have hpay : ∀ (s : D i) (w : ∀ j, D j),
      objectPayoff Γ v i (playAt β (Function.update x i s)) w =
        Γ.alloc (playAt β (Function.update x i s)) a₀ i * v a₀ i w + ∑ c ∈ Finset.univ.erase a₀,
          Γ.alloc (playAt β (Function.update x i s)) c i * v c i w -
            Γ.pay (playAt β (Function.update x i s)) i := fun s w => by
    rw [objectPayoff, Finset.add_sum_erase Finset.univ
      (fun c => Γ.alloc (playAt β (Function.update x i s)) c i * v c i w) (Finset.mem_univ a₀)]
  have h4 := h (Function.update x i y') i (β i z')
  have h5 := h (Function.update x i z') i (β i y')
  rw [← playAt_update_signal, Function.update_idem, hpay, hpay, hay, haz, hsum] at h4
  rw [← playAt_update_signal, Function.update_idem, hpay, hpay, hay, haz, hsum] at h5
  rw [hf] at h4 h5
  linarith

/-- The values of the nonseparable example: buyer 1 values each object at the own signal for it.
Buyer 2 has the value `x_a^2 + x_b^1 / 2` for the first object, which depends on the signal of buyer
1 for the second one, and the value `x_b^2` for the second object. -/
noncomputable def nonseparableValue (a i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  if a = 0 ∧ i = 1 then (x 1 : Fin 2 → ℝ) 0 + (x 0 : Fin 2 → ℝ) 1 / 2 else (x i : Fin 2 → ℝ) a

/-- **p. 265** (Krishna): "in general, the valuations need not be separable. In that case,
efficiency cannot be attained." An example with two buyers, two objects and signals in the unit
square: the value of the first object to buyer 2 is `x_a^2 + x_b^1 / 2`, all other values depend
only on the signal of the same buyer for the same object. No mechanism has an efficient ex post
equilibrium. -/
theorem claim_18_nonseparable_example {B : Fin 2 → Type*} (Γ : ObjectMechanism (Fin 2) B)
    (β : ∀ i : Fin 2, unitSquare i → B i) :
    ¬ (IsObjectExPostEq Γ nonseparableValue β ∧
      ∀ a, EfficientRule (nonseparableValue a) fun x => Γ.alloc (playAt β x) a) := by
  rintro ⟨h, he⟩
  -- `x¹ = (1/2, 1/2)` and `x² = (1/4, 1/4)`
  let q : unitSquare (1 : Fin 2) :=
    ⟨fun _ => 1 / 4, fun _ => by simp, fun _ => by simp only [Pi.one_apply]; norm_num⟩
  let x : ∀ j : Fin 2, unitSquare j := Function.update (fun j => centre j) 1 q
  have hx0 : x 0 = centre 0 := Function.update_of_ne (by decide) _ _
  have hx1 : x 1 = q := Function.update_self _ _ _
  have hu : ∀ z : unitSquare (0 : Fin 2), Function.update x 0 z 1 = q := fun z => by
    rw [Function.update_of_ne (by decide), hx1]
  have hc : ∀ a s : Fin 2 → ℝ, ∀ r : ℝ, ContinuousAt (fun z => a ⬝ᵥ z + r) s := fun a s r =>
    (hasSignalGradient_affine a s r).continuousAt
  have hv00 : OwnGradient (nonseparableValue 0 0) 0 x ![1, 0] :=
    ⟨fun z => ![1, 0] ⬝ᵥ z + 0, fun z => by
      simp [nonseparableValue, dotProduct, Fin.sum_univ_two], hasSignalGradient_affine _ _ _⟩
  have hv01 : OwnGradient (nonseparableValue 0 1) 0 x ![0, 1 / 2] :=
    ⟨fun z => ![0, 1 / 2] ⬝ᵥ z + 1 / 4, fun z => by
      simp only [nonseparableValue, and_self, ↓reduceIte, hu, Function.update_self, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, q]
      ring, hasSignalGradient_affine _ _ _⟩
  have hres := claim_18_nonseparable (a₀ := 0) (i := 0) (j := 1) (m := fun _ => 0) h he
    (by decide) (x := x) (by rw [hx0]; exact centre_interior 0) hv00 hv01 ?_ ?_ ?_
  · rcases hres with h1 | ⟨c, -, h1⟩
    · have := congrFun h1 0
      simp at this
    · have := congrFun h1 1
      simp at this
  · simp only [nonseparableValue, and_self, ↓reduceIte, hx0, hx1, q, centre, zero_ne_one,
      and_false]
    norm_num
  · intro k h0 h1
    omega
  · intro c hc0 k
    obtain rfl : c = 1 := by omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · refine ⟨⟨fun z => ![0, 1] ⬝ᵥ z + 0, fun z => ?_, hc _ _ _⟩, fun h1 => absurd rfl h1⟩
      simp [nonseparableValue, dotProduct, Fin.sum_univ_two]
    · refine ⟨⟨fun z => ![0, 0] ⬝ᵥ z + 1 / 4, fun z => ?_, hc _ _ _⟩, fun _ => ?_⟩
      · simp only [nonseparableValue, one_ne_zero, false_and, ↓reduceIte, hu, q, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [nonseparableValue, one_ne_zero, false_and, ↓reduceIte, hx0, hx1, q, centre]
        norm_num

/-- Private values that are not separable: object `a` is worth `x_a^i + x_c^i / 2` to buyer `i`,
where `c` is the other object. -/
noncomputable def mixedValue (a i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  (x i : Fin 2 → ℝ) a + (x i : Fin 2 → ℝ) (Fin.rev a) / 2

/-- **p. 265** (Krishna), as a statement about all nonseparable values, is false: "in general, the
valuations need not be separable and buyers' valuations for object `a` may depend on both `x_a^i`
and `x_b^i`. In that case, efficiency cannot be attained." The private values
`x_a^i + x_c^i / 2` depend on both signals, but there is a direct mechanism with truth-telling as an
efficient ex post equilibrium, a second-price auction for each object. What is not possible in
general is to extract two different numbers for the same object. -/
theorem claim_18_nonseparable_printed_false :
    ∃ Γ : ObjectMechanism (Fin 2) fun j : Fin 2 => unitSquare j,
      IsObjectExPostEq Γ mixedValue (truthful _) ∧
        ∀ a, EfficientRule (mixedValue a) fun x => Γ.alloc x a := by
  set V : Valuations (Fin 2) := Valuations.linear (fun i j => if i = j then 1 else 0)
    (fun _ => 3 / 2) (fun _ => by norm_num) (fun i j => by split_ifs <;> norm_num)
    (fun i => by simp) with hVdef
  have hV : V.SingleCrossing := linear_singleCrossing fun i j hij => by simp [hij]
  let τ : Fin 2 → ∀ i : Fin 2, unitSquare i → SignalOf V i := fun a i z =>
    ⟨(z : Fin 2 → ℝ) a + (z : Fin 2 → ℝ) (Fin.rev a) / 2, by
      have h0 := z.2.1 a
      have h1 := z.2.1 (Fin.rev a)
      have h2 := z.2.2 a
      have h3 := z.2.2 (Fin.rev a)
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h2 h3
      constructor
      · linarith
      · change _ ≤ (3 / 2 : ℝ)
        linarith⟩
  have hval : ∀ a, (fun (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) =>
      valueOf V i (playAt (τ a) x)) = mixedValue a := by
    intro a
    funext i x
    have h1 : ∀ r : ∀ j, SignalOf V j, valueOf V i r =
        ∑ j, (if i = j then (1 : ℝ) else 0) * (r j : ℝ) := fun r => rfl
    simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have key := fun a => claim_18_statistic hV (τ a)
  simp only [hval] at key
  exact ⟨objectwise fun a => directOf (generalizedVCG V) (τ a),
    objectwise_exPost fun a => (key a).1, fun a => (key a).2⟩

end Krishna.MultipleInterdependent
