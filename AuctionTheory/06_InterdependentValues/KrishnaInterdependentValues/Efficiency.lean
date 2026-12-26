/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.EnglishEquilibrium
import KrishnaInterdependentValues.NoisySignals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# Efficiency

Krishna, *Auction Theory*, §6.6 (pp. 101-102).

* `IsEfficientAt`: the object goes to a bidder with the highest value.
* `SingleCrossing`: condition (6.10), `∂v_i/∂x_i (x) ≥ ∂v_j/∂x_i (x)`.
* `OwnEffect`: the condition `u₁ ≥ u_j` at every profile, to which (6.10) is said to reduce in the
  symmetric case. `equation_6_10_reduction_false`: neither condition implies the other, because the
  two derivatives in (6.10) belong to `u` at two different profiles.
* `SingleCrossing.valuesOrdered`, `OwnEffect.valuesOrdered`: each of the two conditions implies that
  the values are ordered like the signals; the second by the line integral argument of p. 102.
* `proposition_6_7`: the equilibria of the three auctions are efficient under either condition.
* `example_6_4`: `v₁ = x₁/3 + 2 x₂/3`, `v₂ = 2 x₁/3 + x₂/3`: the equilibria are inefficient.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **An efficient allocation** (Krishna, p. 101) for the values `V`: the object is sold, and only
bidders with the highest value have a positive chance to get it. -/
def IsEfficientAt {ι : Type*} [Fintype ι] (V : ι → ℝ) (q : ι → ℝ) : Prop :=
  ∑ i, q i = 1 ∧ ∀ i, 0 < q i → ∀ j, V j ≤ V i

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- **The single crossing condition (6.10)** (Krishna, p. 101): for all `i ≠ j` and all profiles
`x`, the signal `x_i` has at least as large an effect on `v_i` as on `v_j`. The derivatives are
taken within `[0, ω]`. -/
def SingleCrossing : Prop :=
  ∀ x ∈ cube (k + 2) M.ω, ∀ i j, j ≠ i → ∃ a b,
    HasDerivWithinAt (fun t => M.val i (Function.update x i t)) a (closedSupport M.ω) (x i) ∧
      HasDerivWithinAt (fun t => M.val j (Function.update x i t)) b (closedSupport M.ω) (x i) ∧
      b ≤ a

/-- **The condition `u₁ ≥ u_j`** (Krishna, p. 102): at every profile the derivative of `u` with
respect to its first argument is at least the derivative with respect to any other argument. -/
def OwnEffect : Prop :=
  ∀ y ∈ cube (k + 2) M.ω, ∃ u' : (Fin (k + 2) → ℝ) →L[ℝ] ℝ,
    HasFDerivWithinAt M.u u' (cube (k + 2) M.ω) y ∧
      ∀ l : Fin (k + 1), u' (Pi.single l.succ 1) ≤ u' (Pi.single 0 1)

/-- **The values are ordered like the signals** (Krishna, p. 102): `x_i ≥ x_j` implies
`v_i(x) ≥ v_j(x)`. -/
def ValuesOrdered : Prop :=
  ∀ x ∈ cube (k + 2) M.ω, ∀ i j, x j ≤ x i → M.val j x ≤ M.val i x

variable {M}

/-- `v_i(x)` is `u` at any arrangement of the signals with `x_i` in the first place. -/
theorem u_arrange (τ : Equiv.Perm (Fin (k + 2))) (x : Fin (k + 2) → ℝ) :
    M.u (x ∘ τ) = M.val (τ 0) x := by
  have h0 : ownFirstPerm (τ 0) 0 = τ 0 := by simp [ownFirstPerm]
  have h1 : x ∘ τ = (x ∘ ownFirstPerm (τ 0)) ∘ ((ownFirstPerm (τ 0))⁻¹ * τ : Equiv.Perm _) := by
    funext m; simp
  rw [h1, M.u_comp_perm _ (by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h0]), SymmetricModel.val, ownFirst_eq_comp]
  rfl

/-- **The single crossing condition (6.10) orders the values** (Krishna, p. 102). Raise `x_i` from
`x_j` to its actual level: at the start the two values agree, and `v_i` rises at least as fast as
`v_j`. -/
theorem SingleCrossing.valuesOrdered (h : M.SingleCrossing) : M.ValuesOrdered := by
  intro x hx i j hij
  by_cases hji : j = i
  · rw [hji]
  have hci := mem_cube.1 hx i
  have hcj := mem_cube.1 hx j
  have hsub : Set.Icc (x j) (x i) ⊆ closedSupport M.ω := (ordConnected_closedSupport _).out hcj hci
  have hd : ∀ t ∈ Set.Icc (x j) (x i), ∃ a b,
      HasDerivWithinAt (fun t => M.val i (Function.update x i t)) a (closedSupport M.ω) t ∧
      HasDerivWithinAt (fun t => M.val j (Function.update x i t)) b (closedSupport M.ω) t ∧
      b ≤ a := fun t ht => by
    have hx' : Function.update x i t ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
      by_cases hm : m = i
      · subst hm; rw [Function.update_self]; exact hsub ht
      · rw [Function.update_of_ne hm]; exact mem_cube.1 hx m
    have := h _ hx' i j hji
    simpa only [Function.update_idem, Function.update_self] using this
  choose! a b ha hb hab using hd
  have hmono : MonotoneOn (fun t => M.val i (Function.update x i t) -
      M.val j (Function.update x i t)) (Set.Icc (x j) (x i)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun t => a t - b t)
      (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · exact (((ha t ht).sub (hb t ht)).mono hsub).continuousWithinAt
    · have ht' := interior_subset ht
      exact ((ha t ht').sub (hb t ht')).mono (interior_subset.trans hsub)
    · exact sub_nonneg.2 (hab t (interior_subset ht))
  have h1 := hmono (Set.left_mem_Icc.2 hij) (Set.right_mem_Icc.2 hij) hij
  simp only [Function.update_eq_self] at h1
  have h2 : M.val i (Function.update x i (x j)) = M.val j (Function.update x i (x j)) :=
    M.val_eq_of_eq (by rw [Function.update_self, Function.update_of_ne hji])
  rw [h2, sub_self] at h1
  linarith

/-- **The line integral argument** (Krishna, p. 102): if `u₁ ≥ u_j` at all profiles, then the values
are ordered like the signals. The derivative of `u` along the line from `(x_j, x_i, x_{-ij})` to
`(x_i, x_j, x_{-ij})` is `(u₁ - u_j) (x_i - x_j) ≥ 0`. -/
theorem OwnEffect.valuesOrdered (h : M.OwnEffect) : M.ValuesOrdered := by
  intro x hx i j hij
  by_cases hji : j = i
  · rw [hji]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
  set y := ownFirst i x with hy
  set y' : Fin (k + 2) → ℝ := y ∘ Equiv.swap 0 l.succ with hy'
  have hyc : y ∈ cube (k + 2) M.ω := (ownFirst_mem_cube i).2 hx
  have hyc' : y' ∈ cube (k + 2) M.ω := mem_cube.2 fun m => mem_cube.1 hyc _
  have e1 : M.val i x = M.u y := rfl
  have e2 : M.val (i.succAbove l) x = M.u y' := by
    have h1 : y' = x ∘ (ownFirstPerm i * Equiv.swap 0 l.succ : Equiv.Perm _) := by
      rw [hy', hy, ownFirst_eq_comp]; rfl
    rw [h1, u_arrange]
    simp [ownFirstPerm]
  have hy0 : y 0 = x i := rfl
  have hyl : y l.succ = x (i.succAbove l) := rfl
  set d := x i - x (i.succAbove l)
  have hd : 0 ≤ d := sub_nonneg.2 hij
  have hdiff : y - y' = d • (Pi.single 0 1 - Pi.single l.succ 1 : Fin (k + 2) → ℝ) := by
    funext m
    simp only [hy', Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : m = 0
    · subst h0
      rw [Equiv.swap_apply_left, hy0, hyl, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm]
      ring
    by_cases h1 : m = l.succ
    · subst h1
      rw [Equiv.swap_apply_right, hy0, hyl, Pi.single_eq_same, Pi.single_eq_of_ne h0]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
      ring
  set α : ℝ → Fin (k + 2) → ℝ := fun t => y' + t • (y - y')
  have hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ cube (k + 2) M.ω := fun t ht => mem_cube.2 fun m => by
    have hc := (ordConnected_closedSupport M.ω).convex (mem_cube.1 hyc' m) (mem_cube.1 hyc m)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
    have : α t m = (1 - t) • y' m + t • y m := by
      simp only [α, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]; exact hc
  have hαd : ∀ t, HasDerivWithinAt α (y - y') (Set.Icc 0 1) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (y - y')).const_add y'
    exact (this.congr_deriv (one_smul _ _)).hasDerivWithinAt
  choose! u' hu' hle using h
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => M.u (α t))
      (u' (α t) (y - y')) (Set.Icc 0 1) t := fun t ht =>
    (hu' _ (hα t ht)).comp_hasDerivWithinAt t (hαd t) hα
  have hmono : MonotoneOn (fun t => M.u (α t)) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => u' (α t) (y - y')) (fun t ht => (hcomp t ht).continuousWithinAt)
      (fun t ht => (hcomp t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    rw [hdiff, map_smul, map_sub, smul_eq_mul]
    exact mul_nonneg hd (sub_nonneg.2 (hle _ (hα t (interior_subset ht)) l))
  have h1 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h3 : α 0 = y' := by simp [α]
  have h4 : α 1 = y := by simp [α]
  simp only [h3, h4] at h1
  rw [e1, e2]
  exact h1

/-! ### Efficient equilibria -/

/-- A sealed-bid auction without a reserve price gives the object to a bidder with the highest
signal, if all bidders follow the same increasing strategy. -/
theorem sealedBid_efficient (h : M.ValuesOrdered) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) (h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) :
    ∀ x ∈ cube (k + 2) M.ω, IsEfficientAt (fun i => M.val i x) (winProb 0 fun j => β (x j)) := by
  intro x hx
  refine ⟨sum_winProb ⟨0, h0 _ (mem_cube.1 hx 0)⟩, fun i hi j => ?_⟩
  have h1 := (mem_winners.1 (winProb_pos_iff.1 hi)).2 j
  exact h x hx i j ((hβ.le_iff_le (mem_cube.1 hx j) (mem_cube.1 hx i)).1 h1)

/-- The object is always sold in the English auction. -/
theorem englishRun_sum {ι : Type*} [Fintype ι] (σ : ι → EnglishStrategy ι) (n : ℕ)
    (s : ClockState ι) (h0 : (active s).Nonempty) (hn : (active s).card ≤ n) :
    ∑ i, (englishRun σ n s).1 i = 1 := by
  have hsum : ∀ (T : Finset ι) (g : ι → ℝ) (c : ℝ), (∀ i ∈ T, g i = c) →
      (∀ i, i ∉ T → g i = 0) → ∑ i, g i = T.card * c := fun T g c h1 h2 => by
    rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi => h2 i hi,
      Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 h0) (by omega)
  | succ n ih =>
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)
      · obtain ⟨h1, h2, -⟩ := englishRun_of_all_leave n h hall
        rw [hsum _ _ _ h1 h2, mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.2 h0).ne')]
      · rw [englishRun_of_some_stay n h hall]
        have hlt := card_active_exitAt_lt (σ := σ) (Finset.Subset.refl (active s)) h0
        refine ih _ ?_ (by omega)
        push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        exact ⟨i, mem_active_exitAt.2 ⟨hi, fun h' => hne h'.2⟩⟩
    · obtain ⟨h1, h2, -⟩ := englishRun_of_card_le_one σ n h
      have hc : (active s).card = 1 := le_antisymm h (Finset.card_pos.2 h0)
      rw [hsum _ _ _ h1 h2, hc]; simp

/-- The English auction gives the object to a bidder with the highest signal. -/
theorem english_efficient (h : M.ValuesOrdered) (hu : M.StrictTogether) :
    ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (englishOutcome (M.englishProfile x)).1 := by
  intro x hx
  refine ⟨englishRun_sum _ _ _ ?_ ?_, fun i hi j => ?_⟩
  · exact ⟨0, by rw [active_englishStart]; exact Finset.mem_univ _⟩
  · rw [active_englishStart, Finset.card_univ]
  · refine h x hx i j ?_
    by_contra hc
    have h1 : j ≠ i := fun h' => hc (by rw [h'])
    have h2 := (englishOutcome_englishBid hu hx i).2.1 ((not_le.1 hc).trans_le
      (le_highestRival x h1))
    exact hi.ne' h2

/-- **Proposition 6.7** (Krishna, p. 102): with symmetric interdependent values and affiliated
signals, suppose the single crossing condition holds, either in the form (6.10), or in the form
`u₁ ≥ u_j`. Then the second-price, English and first-price auctions have symmetric equilibria
that are efficient: at all signals the object goes to a bidder with the highest value. The
equilibria are those of Propositions 6.1, 6.2 and 6.3. -/
theorem proposition_6_7 (hu : M.StrictTogether) (hR : M.FirstPriceRegular) {v : ℝ → ℝ → ℝ}
    (hv : M.IsReducedValue v) (hsc : M.SingleCrossing ∨ M.OwnEffect) :
    (M.IsSymmetricEq (secondPrice _ 0) (fun x => v x x) ∧ ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (winProb 0 fun j => v (x j) (x j))) ∧
    (M.englishModel.IsBNEOn (fun _ => M.types) M.englishBid ∧ ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (englishOutcome (M.englishProfile x)).1) ∧
    (M.IsSymmetricEq (firstPrice _ 0) (M.firstPriceBid v) ∧ ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (winProb 0 fun j => M.firstPriceBid v (x j))) := by
  have ho : M.ValuesOrdered := hsc.elim SingleCrossing.valuesOrdered OwnEffect.valuesOrdered
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  obtain ⟨-, p1, -, p2⟩ := firstPriceBid_properties hv hR
  have h1 := proposition_6_1 hv hs
  have h2 := sealedBid_efficient ho hs hv.diag_nonneg
  have h3 := proposition_6_3 hv hR hs
  have h4 := sealedBid_efficient ho (p2 hs).1 fun s h => (p1 s h).1
  exact ⟨⟨h1, h2⟩, ⟨proposition_6_2_model hu, english_efficient ho hu⟩, h3, h4⟩

end SymmetricModel

/-! ### The two forms of the condition -/

/-- The same joint density of the signals with other values. -/
theorem PairData.withValue {w : ℝ} {φ q q' : ℝ × ℝ → ℝ} (h : PairData w φ q) (hm : Measurable q')
    (hq : ∀ a a' b b', 0 ≤ a → a ≤ a' → a' ≤ w → 0 ≤ b → b ≤ b' → b' ≤ w → q' (a, b) ≤ q' (a', b'))
    (h0 : q' (0, 0) = 0) : PairData w φ q' :=
  { h with q_meas := hm, q_mono := hq, q_zero := h0 }

theorem fin_two_pair : ∀ i j : Fin 2, j ≠ i → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide

/-- With two bidders (6.10) says that `u₁(a, b) ≥ u₂(b, a)`, and the other condition that
`u₁(a, b) ≥ u₂(a, b)`, if `u` has the partial derivatives `u₁` and `u₂`. -/
theorem pairModel_crossing {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hq : ∀ a b, HasFDerivAt q
      (u₁ a b • ContinuousLinearMap.fst ℝ ℝ ℝ + u₂ a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b)) :
    ((pairModel h).SingleCrossing ↔
      ∀ a b, a ∈ Set.Icc 0 w → b ∈ Set.Icc 0 w → u₂ b a ≤ u₁ a b) ∧
    ((pairModel h).OwnEffect ↔
      ∀ a b, a ∈ Set.Icc 0 w → b ∈ Set.Icc 0 w → u₂ a b ≤ u₁ a b) := by
  have hclosed : closedSupport (pairModel h).ω = Set.Icc 0 w := by
    ext x; exact pairModel_closed h
  have hud : ∀ x ∈ Set.Icc 0 w, UniqueDiffWithinAt ℝ (Set.Icc 0 w) x := uniqueDiffOn_Icc h.pos
  have d1 : ∀ a b, HasDerivAt (fun t => q (t, b)) (u₁ a b) a := fun a b => by
    exact ((hq a b).comp_hasDerivAt a ((hasDerivAt_id a).prodMk
      (hasDerivAt_const a b))).congr_deriv (by simp)
  have d2 : ∀ a b, HasDerivAt (fun t => q (a, t)) (u₂ a b) b := fun a b => by
    exact ((hq a b).comp_hasDerivAt b ((hasDerivAt_const b a).prodMk
      (hasDerivAt_id b))).congr_deriv (by simp)
  have hmem : ∀ x, x ∈ cube 2 (pairModel h).ω ↔ x 0 ∈ Set.Icc 0 w ∧ x 1 ∈ Set.Icc 0 w := fun x => by
    rw [mem_cube, Fin.forall_fin_two, hclosed]
  constructor
  · constructor
    · intro hs a b ha hb
      obtain ⟨c, d, hc, hd, hdc⟩ := hs ![a, b] ((hmem _).2 ⟨ha, hb⟩) 0 1 (by decide)
      rw [hclosed] at hc hd
      have e1 : (fun t => (pairModel h).val 0 (Function.update ![a, b] 0 t)) = fun t => q (t, b)
          := by
        funext t; rw [(pairModel_val h _).1]; simp
      have e2 : (fun t => (pairModel h).val 1 (Function.update ![a, b] 0 t)) = fun t => q (b, t)
          := by
        funext t; rw [(pairModel_val h _).2]; simp
      rw [e1] at hc
      rw [e2] at hd
      have h1 := (hud a ha).eq_deriv _ hc (d1 a b).hasDerivWithinAt
      have h2 := (hud a ha).eq_deriv _ hd (d2 b a).hasDerivWithinAt
      rwa [h1, h2] at hdc
    · intro hs x hx i j hij
      obtain ⟨h0, h1⟩ := (hmem x).1 hx
      rcases fin_two_pair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨u₁ (x 0) (x 1), u₂ (x 1) (x 0), ?_, ?_, hs _ _ h0 h1⟩
        · refine HasDerivAt.hasDerivWithinAt ((d1 (x 0) (x 1)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).1.trans (by simp)))
        · refine HasDerivAt.hasDerivWithinAt ((d2 (x 1) (x 0)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).2.trans (by simp)))
      · refine ⟨u₁ (x 1) (x 0), u₂ (x 0) (x 1), ?_, ?_, hs _ _ h1 h0⟩
        · refine HasDerivAt.hasDerivWithinAt ((d1 (x 1) (x 0)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).2.trans (by simp)))
        · refine HasDerivAt.hasDerivWithinAt ((d2 (x 0) (x 1)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).1.trans (by simp)))
  · have hF : ∀ x : Fin 2 → ℝ, HasFDerivAt (pairModel h).u
        ((u₁ (x 0) (x 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          u₂ (x 0) (x 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) x := fun x =>
      HasFDerivAt.comp (g := q) (f := fun x : Fin 2 → ℝ => (x 0, x 1)) x (hq (x 0) (x 1))
          ((hasFDerivAt_apply 0 x).prodMk (hasFDerivAt_apply 1 x))
    constructor
    · intro hs a b ha hb
      obtain ⟨u', h1, h2⟩ := hs ![a, b] ((hmem _).2 ⟨ha, hb⟩)
      have hU : UniqueDiffWithinAt ℝ (cube 2 (pairModel h).ω) ![a, b] := by
        have : cube 2 (pairModel h).ω = Set.univ.pi fun _ : Fin 2 => Set.Icc 0 w := by
          rw [cube, hclosed]
        rw [this]
        exact UniqueDiffWithinAt.univ_pi fun i => hud _ (by
          revert i; rw [Fin.forall_fin_two]; exact ⟨ha, hb⟩)
      have h3 := hU.eq h1 (hF ![a, b]).hasFDerivWithinAt
      have h4 := h2 0
      rw [h3] at h4
      simpa using h4
    · intro hs x hx
      obtain ⟨h0, h1⟩ := (hmem x).1 hx
      refine ⟨_, (hF x).hasFDerivWithinAt, fun l => ?_⟩
      rw [show l = 0 from Fin.ext (by omega)]
      simpa using hs _ _ h0 h1

/-- **(6.10) is not the same as `u₁ ≥ u₂` at every profile** (Krishna, p. 102, claims that it
reduces to it). In (6.10) the derivative of `v_i` is `u₁` at `(x_i, x_j)`, but that of `v_j` is
`u₂` at `(x_j, x_i)`. For `u(a, b) = a² + b² / 2` condition (6.10) holds, but `u₁ ≥ u₂` fails at
`(0, 1)`; for `u(a, b) = a² (1 + b)` it is the other way round. Both values belong to symmetric
models. Either condition is sufficient for Proposition 6.7. -/
theorem equation_6_10_reduction_false :
    (∃ M : SymmetricModel 0, M.SingleCrossing ∧ ¬ M.OwnEffect) ∧
      ∃ M : SymmetricModel 0, M.OwnEffect ∧ ¬ M.SingleCrossing := by
  have hfst : ∀ a b : ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b)
      :=
    fun a b => hasFDerivAt_fst
  have hsnd : ∀ a b : ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b)
      :=
    fun a b => hasFDerivAt_snd
  constructor
  · have hP : PairData 2 sharedNoiseDensity fun p => p.1 ^ 2 + 1 / 2 * p.2 ^ 2 :=
      noiseData.withValue (by fun_prop) (fun a a' b b' h1 h2 _ h3 h4 _ => by
        have := pow_le_pow_left₀ h1 h2 2
        have := pow_le_pow_left₀ h3 h4 2
        simp only; linarith) (by norm_num)
    obtain ⟨c1, c2⟩ := pairModel_crossing hP (u₁ := fun a _ => 2 * a) (u₂ := fun _ b => b)
      fun a b => by
        refine (((hfst a b).pow 2).add (((hsnd a b).pow 2).const_mul (1 / 2))).congr_fderiv ?_
        ext <;> simp
    refine ⟨pairModel hP, c1.2 fun a b ha _ => by linarith [ha.1], fun h => ?_⟩
    have := c2.1 h 0 1 (by norm_num) (by norm_num)
    norm_num at this
  · have hP : PairData 2 sharedNoiseDensity fun p => p.1 ^ 2 * (1 + p.2) :=
      noiseData.withValue (by fun_prop) (fun a a' b b' h1 h2 _ h3 h4 _ => by
        have := pow_le_pow_left₀ h1 h2 2
        exact mul_le_mul this (by linarith) (by linarith) (by positivity)) (by norm_num)
    obtain ⟨c1, c2⟩ := pairModel_crossing hP (u₁ := fun a b => 2 * a * (1 + b))
      (u₂ := fun a _ => a ^ 2) fun a b => by
        refine (((hfst a b).pow 2).mul ((hsnd a b).const_add 1)).congr_fderiv ?_
        ext <;> simp
        ring
    refine ⟨pairModel hP, c2.2 fun a b ha hb => ?_, fun h => ?_⟩
    · nlinarith [ha.1, ha.2, hb.1, mul_nonneg ha.1 hb.1]
    · have := c1.1 h 0 1 (by norm_num) (by norm_num)
      norm_num at this

/-! ### Example 6.4 -/

/-- **Example 6.4: symmetric equilibria may be inefficient** (Krishna, p. 101). Two bidders have the
values `v₁ = x₁/3 + 2 x₂/3` and `v₂ = 2 x₁/3 + x₂/3`, and affiliated signals with any joint density
that satisfies the regularity conditions. The three auctions have the symmetric equilibria of
Propositions 6.1-6.3. In each of them, whenever the two signals differ, which is almost always the
case, the object goes to the bidder with the lower value, and the allocation is inefficient. The
single crossing condition (6.10) fails. -/
theorem example_6_4 {w : ℝ} {φ : ℝ × ℝ → ℝ}
    (h : PairData w φ fun p => 1 / 3 * p.1 + 2 / 3 * p.2) (hR : (pairModel h).FirstPriceRegular) :
    (∀ x, (pairModel h).val 0 x = 1 / 3 * x 0 + 2 / 3 * x 1 ∧
      (pairModel h).val 1 x = 2 / 3 * x 0 + 1 / 3 * x 1) ∧
    (∀ᵐ x ∂(pairModel h).law, x ∈ cube 2 (pairModel h).ω ∧ x 0 ≠ x 1) ∧
    ((pairModel h).IsSymmetricEq (secondPrice _ 0) (fun x => x) ∧
      (pairModel h).englishModel.IsBNEOn (fun _ => (pairModel h).types) (pairModel h).englishBid ∧
      (pairModel h).IsSymmetricEq (firstPrice _ 0)
        ((pairModel h).firstPriceBid fun x y => 1 / 3 * x + 2 / 3 * y)) ∧
    (∀ x ∈ cube 2 (pairModel h).ω, x 0 ≠ x 1 → ∀ q ∈ ({winProb 0 x,
        (englishOutcome ((pairModel h).englishProfile x)).1,
        winProb 0 fun j => (pairModel h).firstPriceBid (fun x y => 1 / 3 * x + 2 / 3 * y) (x j)} :
          Set (Fin 2 → ℝ)),
      ¬ IsEfficientAt (fun i => (pairModel h).val i x) q ∧
        ∀ i j, 0 < q i → i ≠ j → (pairModel h).val i x < (pairModel h).val j x) ∧
    ¬ (pairModel h).SingleCrossing := by
  set M := pairModel h with hM
  have hv : M.IsReducedValue fun x y => 1 / 3 * x + 2 / 3 * y := pairModel_value h
  have hval : ∀ x, M.val 0 x = 1 / 3 * x 0 + 2 / 3 * x 1 ∧
      M.val 1 x = 2 / 3 * x 0 + 1 / 3 * x 1 := fun x =>
    ⟨(pairModel_val h x).1, (pairModel_val h x).2.trans (by simp only; ring)⟩
  have hso : M.StrictOwn := fun t t' z ht _ _ => by
    change 1 / 3 * t + 2 / 3 * z 0 < 1 / 3 * t' + 2 / 3 * z 0
    linarith
  have hu := hso.strictTogether
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  have hd : (fun x : ℝ => 1 / 3 * x + 2 / 3 * x) = fun x => x := by funext x; ring
  obtain ⟨-, p1, -, p2⟩ := SymmetricModel.firstPriceBid_properties hv hR
  -- the bidder with the higher signal has the lower value
  have hlow : ∀ x : Fin 2 → ℝ, ∀ i j, x j < x i → M.val i x < M.val j x := by
    intro x i j hij
    obtain ⟨v0, v1⟩ := hval x
    rcases fin_two_pair i j (fun h' => hij.ne (by rw [h'])) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [v0, v1]; linarith
    · rw [v0, v1]; linarith
  have hbid : ∀ {β : ℝ → ℝ}, StrictMonoOn β (closedSupport M.ω) →
      (∀ s ∈ closedSupport M.ω, 0 ≤ β s) → ∀ x ∈ cube 2 M.ω,
        ∑ i, winProb 0 (fun j => β (x j)) i = 1 ∧
          ∀ i j, 0 < winProb 0 (fun j => β (x j)) i → x j ≤ x i := fun hβ h0 x hx =>
    ⟨sum_winProb ⟨0, h0 _ (mem_cube.1 hx 0)⟩, fun i j hi => (hβ.le_iff_le (mem_cube.1 hx j)
      (mem_cube.1 hx i)).1 ((mem_winners.1 (winProb_pos_iff.1 hi)).2 j)⟩
  refine ⟨hval, ?_, ⟨?_, SymmetricModel.proposition_6_2_model hu,
    SymmetricModel.proposition_6_3 hv hR hs⟩, fun x hx hne q hq => ?_, fun hsc => ?_⟩
  · filter_upwards [M.ae_law_injective] with x hx
    exact ⟨hx.1, fun h' => absurd (hx.2 h') (by decide)⟩
  · have := SymmetricModel.proposition_6_1 hv hs
    rwa [hd] at this
  · have key : ∑ i, q i = 1 ∧ ∀ i j, 0 < q i → x j ≤ x i := by
      rcases hq with rfl | rfl | rfl
      · exact hbid (β := fun x => x) (fun _ _ _ _ h => h) (fun s hs => hs.1) x hx
      · refine ⟨?_, fun i j hi => ?_⟩
        · refine SymmetricModel.englishRun_sum _ _ _ ⟨0, ?_⟩ ?_
          · rw [active_englishStart]; exact Finset.mem_univ _
          · rw [active_englishStart, Finset.card_univ]
        · by_contra hc
          exact hi.ne' ((SymmetricModel.englishOutcome_englishBid hu hx i).2.1
            ((not_le.1 hc).trans_le (le_highestRival x fun h' => hc (by rw [h']))))
      · exact hbid (p2 hs).1 (fun s hs => (p1 s hs).1) x hx
    have hlt : ∀ i j, 0 < q i → i ≠ j → M.val i x < M.val j x := fun i j hi hij => by
      refine hlow x i j (lt_of_le_of_ne (key.2 i j hi) fun h' => hne ?_)
      rcases fin_two_pair i j hij.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h'.symm, h']
    refine ⟨fun he => ?_, hlt⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra hc
      push Not at hc
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hc i
      rw [key.1] at this
      linarith
    have hij : i ≠ i + 1 := (by decide : ∀ i : Fin 2, i ≠ i + 1) i
    exact absurd (he.2 i hi (i + 1)) (not_le.2 (hlt i (i + 1) hi hij))
  · have hx : (![w, 0] : Fin 2 → ℝ) ∈ cube 2 M.ω := by
      rw [mem_cube, Fin.forall_fin_two]
      exact ⟨(pairModel_closed h).2 ⟨h.pos.le, le_rfl⟩, (pairModel_closed h).2 ⟨le_rfl, h.pos.le⟩⟩
    exact absurd (hsc.valuesOrdered _ hx 0 1 (by simpa using h.pos.le))
      (not_le.2 (hlow _ 0 1 (by simpa using h.pos)))

/-- The hypotheses of Example 6.4 hold, for example, for the signals of Example 6.2. -/
theorem example_6_4_instance : ∃ h : PairData 2 sharedNoiseDensity fun p =>
    1 / 3 * p.1 + 2 / 3 * p.2, (pairModel h).FirstPriceRegular := by
  have hP : PairData 2 sharedNoiseDensity fun p => 1 / 3 * p.1 + 2 / 3 * p.2 :=
    noiseData.withValue (by fun_prop) (fun a a' b b' _ h2 _ _ h4 _ => by simp only; linarith)
      (by norm_num)
  refine ⟨hP, (pairModel_regular hP (r := fun t => 2 / t)
    (hP.integrable_slice sharedNoiseDensity_le_one)
    (fun t h0 h2 => ?_) (fun t h0 h2 => ?_) fun a b ha hab _ _ => ?_).1⟩
  · obtain ⟨h3, h4⟩ := sharedNoise_mass h0 h2
    rw [h4]; positivity
  · rw [(sharedNoise_mass h0 h2).2]
    field_simp
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun s hs => ?_)
    rw [Set.uIcc_of_le hab] at hs
    exact (ha.trans_le hs.1).ne'

end Krishna.InterdependentValues
