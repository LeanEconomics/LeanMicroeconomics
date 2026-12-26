/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.CrossingNecessity
import KrishnaMultipleInterdependent.SignalGradients

/-!
# Proposition 18.3: efficiency with multidimensional signals

Krishna, *Auction Theory*, §18.2.1, pp. 261-263. One object is for sale. The signal of buyer `i` is
a vector in a set `D i ⊆ ℝ^L`, and values depend on all signals. Mechanisms, ex post equilibria and
efficient rules are those of Chapter 10; ties may be broken in any way, and also at random.

* `claim_18_monotone`: in an ex post equilibrium of any mechanism, if a change of the own signal
  raises a buyer's value, it does not lower the probability of getting the object.
* `equation_18_4`: the necessary condition in terms of directions, for a tie of any number of
  buyers. In every direction in which the value of `i` increases, the value of *some* rival who ties
  with `i` does not increase faster.
* `proposition_18_3`: if exactly two buyers tie, the gradient of the rival's value is a multiple
  `c a`, `c ≤ 1`, of the gradient `a` of the own value, or `a = 0`.
* `proposition_18_3_impossible`: so there is no efficient mechanism if the level curves cross.
* `claim_18_non_generic`: any efficient situation of this kind with `a ≠ 0` and `L ≥ 2` is destroyed
  by an arbitrarily small linear perturbation of the rival's value.
* `claim_18_statistic`: if every buyer's signals matter only through a one-dimensional statistic and
  the single crossing condition holds for the statistics, there is an efficient mechanism.

As printed, Proposition 18.3 requires *equal* gradients. This is refuted in the module
`EqualGradients`.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

variable {ι : Type*} {L : ℕ}

/-! ### Monotonicity in values -/

/-- **p. 262** (Krishna): "ex post incentive compatible mechanisms must be monotonic in values: an
increase in the value resulting from a change in his own signal must increase the chances that a
buyer wins". Here signals are elements of any sets, the mechanism is arbitrary, and efficiency is
not assumed. The chances cannot decrease; they may stay the same. -/
theorem claim_18_monotone [DecidableEq ι] {X B : ι → Type*} {Γ : Mechanism B}
    {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i} (h : IsExPostEq Γ v β) (i : ι) (x : ∀ j, X j)
    (y z : X i) (hv : v i (Function.update x i y) < v i (Function.update x i z)) :
    Γ.alloc (playAt β (Function.update x i y)) i ≤
      Γ.alloc (playAt β (Function.update x i z)) i := by
  have h1 := h (Function.update x i y) i (β i z)
  have h2 := h (Function.update x i z) i (β i y)
  rw [← playAt_update_signal, Function.update_idem] at h1 h2
  simp only [outcomePayoff] at h1 h2
  nlinarith

/-- **p. 261** (Krishna): if buyer `i` is pivotal at `x^{-i}` with the signals `y` and `z`, then
`v^i(y, x^{-i}) ≥ M^i(y, x^{-i}) - M^i(z, x^{-i}) ≥ v^i(z, x^{-i})`. This is (10.1), which holds for
signals in arbitrary sets. -/
theorem claim_18_pivotal [Fintype ι] [DecidableEq ι] {X B : ι → Type*} {Γ : Mechanism B}
    {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i : ι} {x : ∀ j, X j} {y z : X i}
    (hp : IsPivotal v i x y z) :
    v i (Function.update x i z) ≤ Γ.pay (playAt β (Function.update x i y)) i -
        Γ.pay (playAt β (Function.update x i z)) i ∧
      Γ.pay (playAt β (Function.update x i y)) i - Γ.pay (playAt β (Function.update x i z)) i ≤
        v i (Function.update x i y) ∧
      v i (Function.update x i z) ≤ v i (Function.update x i y) :=
  have h1 := equation_10_1 h he hp
  ⟨h1.1, h1.2, h1.1.trans h1.2⟩

/-! ### Gradients with respect to the own signal -/

variable [DecidableEq ι] {D : ι → Set (Fin L → ℝ)}

/-- `∇w(x^i, x^{-i}) = a`: as a function of the signal vector of buyer `i`, `w` is differentiable at
`x^i`, and `a` is the vector of the `L` partial derivatives (Krishna, p. 263). -/
def OwnGradient (w : (∀ j, D j) → ℝ) (i : ι) (x : ∀ j, D j) (a : Fin L → ℝ) : Prop :=
  ∃ f : (Fin L → ℝ) → ℝ, (∀ z : D i, w (Function.update x i z) = f z) ∧
    HasSignalGradient f a (x i)

/-- As a function of the signal vector of buyer `i`, `w` is continuous at `x^i`. -/
def OwnContinuous (w : (∀ j, D j) → ℝ) (i : ι) (x : ∀ j, D j) : Prop :=
  ∃ f : (Fin L → ℝ) → ℝ, (∀ z : D i, w (Function.update x i z) = f z) ∧ ContinuousAt f (x i)

variable [Fintype ι]

/-- **(18.4)** (Krishna, p. 263), corrected and for any number of tied buyers. Suppose that a
mechanism has an efficient ex post equilibrium. At the signals `x` buyer `i` and the buyers in `T`
have the same value and all others a lower one, `x^i` is an interior signal, and the values are
differentiable in `x^i`, with the gradients `a` for `i` and `b k` for `k ∈ T`; the lower values need
only be continuous. Then for every direction `t` with `a · t > 0` there is a `k ∈ T` with
`b k · t ≤ a · t`. -/
theorem equation_18_4 {B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, D j) → ℝ}
    {β : ∀ i, D i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i : ι} {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {T : Set ι} (hiT : i ∉ T) (hT : T.Nonempty)
    {a : Fin L → ℝ} {b : ι → Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : ∀ k ∈ T, OwnGradient (v k) i x (b k) ∧ v k x = v i x)
    (hlow : ∀ k, k ≠ i → k ∉ T → OwnContinuous (v k) i x ∧ v k x < v i x) (t : Fin L → ℝ)
    (ht : 0 < a ⬝ᵥ t) : ∃ k ∈ T, b k ⬝ᵥ t ≤ a ⬝ᵥ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hfa⟩ := ha
  have hself : ∀ w : (∀ j, D j) → ℝ, ∀ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, w (Function.update x i z) = g z) → g (x i) = w x := fun w g hg => by
    rw [← hg (x i), Function.update_eq_self]
  -- the values of the others as functions of the signal of `i`
  have hg : ∀ k : {k // k ≠ i}, ∃ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, v k (Function.update x i z) = g z) ∧
        ((k : ι) ∈ T → HasSignalGradient g (b k) (x i)) ∧ ((k : ι) ∉ T → ContinuousAt g (x i)) := by
    intro k
    by_cases hk : (k : ι) ∈ T
    · obtain ⟨g, h1, h2⟩ := (hb k hk).1
      exact ⟨g, h1, fun _ => h2, fun h => absurd hk h⟩
    · obtain ⟨g, h1, h2⟩ := (hlow k k.2 hk).1
      exact ⟨g, h1, fun h => absurd h hk, fun _ => h2⟩
  choose g hg1 hg2 hg3 using hg
  obtain ⟨k₀, hk₀⟩ := hT
  obtain ⟨y, hy, z, hz, h1, ⟨k, h2⟩, h3⟩ := exists_reversal (g := g) (b := fun k => b k)
    (T := {k | (k : ι) ∈ T}) ⟨⟨k₀, fun h => hiT (h ▸ hk₀)⟩, hk₀⟩ hfa
    (fun k hk => ⟨hg2 k hk, by rw [hself _ _ (hg1 k), hself _ _ hf]; exact (hb k hk).2⟩)
    (fun k hk => ⟨hg3 k hk, by rw [hself _ _ (hg1 k), hself _ _ hf]; exact (hlow k k.2 hk).2⟩)
    ht (fun k hk => hcon k hk) hD
  have hp : IsPivotal v i x ⟨y, hy⟩ ⟨z, hz⟩ := by
    refine ⟨fun k hk => ?_, k, ?_⟩
    · rw [hg1 ⟨k, hk⟩, hf]
      exact h1 ⟨k, hk⟩
    · rw [hg1 k, hf]
      exact h2
  have h4 := (claim_18_pivotal h he hp).2.2
  rw [hf, hf] at h4
  exact absurd h3 (not_lt.2 h4)

/-- **Proposition 18.3** (Krishna, pp. 262-263), corrected. Suppose that a mechanism, direct or not,
has an efficient ex post equilibrium. Let `x` be signals, with `x^i` interior, at which the values
of buyers `i` and `j` are equal and higher than all others, and let `a` and `b` be the gradients of
`v^i` and `v^j` with respect to the signals of `i`. Then the gradients are parallel, with the
smaller one for `j`: `b = c a` for some `c ≤ 1`, or else `a = 0`. The gradients need not be equal,
as the book states. -/
theorem proposition_18_3 {B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, D j) → ℝ}
    {β : ∀ i, D i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i j : ι} (hij : i ≠ j) {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x) :
    a = 0 ∨ ∃ c : ℝ, c ≤ 1 ∧ b = c • a := by
  refine (gradient_weak_iff a b).1 fun t ht => ?_
  obtain ⟨k, -, h1⟩ := equation_18_4 h he hD (T := {j}) (b := fun _ => b)
    (fun h => hij (Set.mem_singleton_iff.1 h)) ⟨j, rfl⟩ ha
    (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact ⟨hb, htie⟩)
    (fun k hki hkj => hlow k hki fun h => hkj (Set.mem_singleton_iff.2 h)) t ht
  exact h1

/-- **Proposition 18.3** with the standing assumption of p. 259 that all signals have a nonnegative
effect on all values: if the own value reacts to the own signal at all, the rival's gradient is
`c a` with `0 ≤ c ≤ 1`. -/
theorem proposition_18_3_nonneg {B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, D j) → ℝ}
    {β : ∀ i, D i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i j : ι} (hij : i ≠ j) {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hne : a ≠ 0) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ b = c • a := by
  obtain h1 | ⟨c, hc, hbc⟩ := proposition_18_3 h he hij hD ha hb htie hlow
  · exact absurd h1 hne
  · refine ⟨c, ?_, hc, hbc⟩
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (funext hn)
    have h2 : 0 < a l := lt_of_le_of_ne (ha0 l) (Ne.symm hl)
    have h3 : 0 ≤ c * a l := by
      have := hb0 l
      rw [hbc] at this
      exact this
    exact nonneg_of_mul_nonneg_left h3 h2

/-- **p. 262** (Krishna): "as long as the level curves `v^i = p` and `v^j = p` intersect, efficiency
is impossible". Precisely, if at a tie of `i` and `j` the gradients are linearly independent, then
no mechanism has an efficient ex post equilibrium. -/
theorem proposition_18_3_impossible {v : ι → (∀ j, D j) → ℝ} {i j : ι} (hij : i ≠ j)
    {x : ∀ j, D j} (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ}
    (ha : OwnGradient (v i) i x a) (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x)
    (hind : LinearIndependent ℝ ![a, b]) {B : ι → Type*} (Γ : Mechanism B) (β : ∀ i, D i → B i) :
    ¬ (IsExPostEq Γ v β ∧ EfficientRule v fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  rw [LinearIndependent.pair_iff] at hind
  obtain h1 | ⟨c, -, hbc⟩ := proposition_18_3 h he hij hD ha hb htie hlow
  · exact one_ne_zero (hind 1 0 (by rw [h1]; simp)).1
  · exact one_ne_zero (neg_eq_zero.1 (hind c (-1) (by rw [hbc]; simp)).2)

/-! ### Non-genericity -/

/-- **p. 263** (Krishna): the condition "is nongeneric in the sense that a slight perturbation in
the valuation functions will cause it to be violated". Suppose that buyers `i` and `j` tie at `x`,
that the gradient `a` of `v^i` is nonnegative and not zero, and that there are at least two
dimensions. For every `δ > 0`, however small, one can add `δ (z_l - x_l^i)` to the value of `j`,
where `z` is the signal of `i` and `l` one of any two given dimensions, such that no mechanism has
an efficient ex post equilibrium any more. The tie at `x` remains, and the partial derivatives of
`v^j` do not decrease. -/
theorem claim_18_non_generic {v : ι → (∀ j, D j) → ℝ} {i j : ι} (hij : i ≠ j) {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x) (ha0 : 0 ≤ a)
    (hne : a ≠ 0) {l m : Fin L} (hlm : l ≠ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n ∈ ({l, m} : Set (Fin L)), ∀ (B : ι → Type*) (Γ : Mechanism B) (β : ∀ i, D i → B i),
      ¬ (IsExPostEq Γ (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) β ∧
        EfficientRule (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n))
            fun x => Γ.alloc (playAt β x)) := by
  -- necessary conditions for the perturbed values
  have key : ∀ n : Fin L, (∃ (B : ι → Type _) (Γ : Mechanism B) (β : ∀ i, D i → B i),
      IsExPostEq Γ (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) β ∧
        EfficientRule (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n))
            fun x => Γ.alloc (playAt β x)) → ∃ c : ℝ, b + δ • Pi.single n 1 = c • a := by
    rintro n ⟨B, Γ, β, h, he⟩
    have hvi : Function.update v j (fun r =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) i = v i :=
      Function.update_of_ne hij _ _
    have hvj : Function.update v j (fun r =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) j = fun r =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n) := Function.update_self _ _ _
    have hgrad : OwnGradient (fun r : ∀ j, D j =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) i x (b + δ • Pi.single n 1) := by
      obtain ⟨g, hg1, hg2⟩ := hb
      refine ⟨fun z => g z + δ * (z n - (x i : Fin L → ℝ) n), fun z => ?_, ?_⟩
      · simp only [hg1, Function.update_self]
      · have h1 : HasFDerivAt (fun z : Fin L → ℝ => δ * (z n - (x i : Fin L → ℝ) n))
            (δ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) n)
            (x i : Fin L → ℝ) :=
          ((hasFDerivAt_apply n (x i : Fin L → ℝ)).sub_const _).const_mul δ
        refine (hg2.fun_add h1).congr_fderiv ?_
        ext w
        simp [gradientForm_apply, add_dotProduct, smul_dotProduct]
    have hres := proposition_18_3 (a := a) (b := b + δ • Pi.single n 1) h he hij hD
      (by rw [hvi]; exact ha) (by rw [hvj]; exact hgrad) (by rw [hvi, hvj]; simp [htie])
      (fun k hki hkj => by rw [Function.update_of_ne hkj, hvi]; exact hlow k hki hkj)
    obtain h1 | ⟨c, -, hc⟩ := hres
    · exact absurd h1 hne
    · exact ⟨c, hc⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := key l (hcon l (by simp))
  obtain ⟨c', hc'⟩ := key m (hcon m (by simp))
  -- then `a` would have components of opposite signs
  have h1 := congrFun hc l
  have h2 := congrFun hc m
  have h3 := congrFun hc' l
  have h4 := congrFun hc' m
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne hlm, Pi.single_eq_of_ne hlm.symm, mul_zero, add_zero] at h1 h2 h3 h4
  have h5 : δ = (c - c') * a l := by linarith
  have h6 : δ = (c' - c) * a m := by linarith
  have h7 := ha0 l
  have h8 := ha0 m
  simp only [Pi.zero_apply] at h7 h8
  rcases le_total c c' with hle | hle
  · have := mul_nonneg (sub_nonneg.2 hle) h7
    linarith
  · have := mul_nonneg (sub_nonneg.2 hle) h8
    linarith

/-! ### One-dimensional statistics -/

omit [DecidableEq ι] in
/-- **p. 263** (Krishna): "the one exception occurs when buyer `i`'s signals affect all buyers'
values in the same manner so the relevant information can effectively be reduced to a
one-dimensional variable". Suppose that the signal `x^i`, in any set, matters only through the
number `τ_i(x^i)` in `[0, ω_i]`, and that the values as functions of these numbers satisfy the
single crossing condition. Then the direct mechanism that computes the numbers and applies the
generalized VCG mechanism of Chapter 10 has truth-telling as an efficient ex post equilibrium. -/
theorem claim_18_statistic [DecidableEq ι] [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing)
    {X : ι → Type*} (τ : ∀ i, X i → SignalOf V i) :
    IsExPostEq (directOf (generalizedVCG V) τ) (fun i x => valueOf V i (playAt τ x)) (truthful X) ∧
      EfficientRule (fun i x => valueOf V i (playAt τ x))
        (directOf (generalizedVCG V) τ).alloc := by
  obtain ⟨h1, h2⟩ := proposition_10_1 hV
  refine ⟨fun x i z => ?_, fun x => h2 (playAt τ x)⟩
  have := h1 (playAt τ x) i (τ i z)
  rw [playAt_truthful, ← playAt_update_signal] at this
  exact this

end Krishna.MultipleInterdependent
