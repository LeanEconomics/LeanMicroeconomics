/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Lattice

/-!
# Affiliation and the cross derivatives of the log density

Krishna, *Auction Theory*, Appendix D, p. 285: for a density that is positive and twice
continuously differentiable in the interior of a product of intervals, (D.1) is equivalent to
(D.2), `∂² ln f / ∂xᵢ ∂xⱼ ≥ 0` for all `i ≠ j`.

* `equation_D_2_iff`: the equivalence on a product of open intervals.
* `equation_D_2_iff_closure`: (D.1) on the closed product of intervals, for a density that is
  continuous up to the boundary, where it may vanish.
* `affiliated_prod_iff_deriv`: the case of two variables.
-/

namespace Krishna.Foundations

/-- The cross second derivative `∂² g / ∂xⱼ ∂xᵢ` of a function of several real variables. -/
noncomputable def crossDeriv {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ) (i j : ι)
    (x : ι → ℝ) : ℝ :=
  deriv (fun t => deriv (fun s => g (Function.update (Function.update x i s) j t)) (x i)) (x j)

/-- Two variables: a `C²` function on an open rectangle has increasing differences iff its cross
derivative is nonnegative. -/
theorem increasing_differences_iff_deriv {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (hA' : A.OrdConnected) (hB' : B.OrdConnected) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (A ×ˢ B)) :
    (∀ s ∈ A, ∀ s' ∈ A, ∀ t ∈ B, ∀ t' ∈ B, s ≤ s' → t ≤ t' →
      φ (s', t) + φ (s, t') ≤ φ (s', t') + φ (s, t)) ↔
    ∀ s ∈ A, ∀ t ∈ B, 0 ≤ deriv (fun t => deriv (fun s => φ (s, t)) s) t := by
  have hAB : IsOpen (A ×ˢ B) := hA.prod hB
  have hd : ∀ s ∈ A, ∀ t ∈ B,
      HasDerivAt (fun s => φ (s, t)) (fderiv ℝ φ (s, t) (1, 0)) s := by
    intro s hs t ht
    have h1 : HasFDerivAt φ (fderiv ℝ φ (s, t)) (s, t) :=
      ((hφ.differentiableOn (by norm_num)).differentiableAt
        (hAB.mem_nhds ⟨hs, ht⟩)).hasFDerivAt
    exact h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have hG : DifferentiableOn ℝ (fun p => fderiv ℝ φ p (1, 0)) (A ×ˢ B) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) (A ×ˢ B) :=
      hφ.fderiv_of_isOpen hAB (by norm_num)
    exact (h1.differentiableOn (by norm_num)).clm_apply (differentiableOn_const _)
  have hd2 : ∀ s ∈ A, ∀ t ∈ B, DifferentiableAt ℝ (fun t => fderiv ℝ φ (s, t) (1, 0)) t := by
    intro s hs t ht
    exact ((hG (s, t) ⟨hs, ht⟩).differentiableAt (hAB.mem_nhds ⟨hs, ht⟩)).comp t
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hcross : ∀ s ∈ A, ∀ t ∈ B, deriv (fun t => deriv (fun s => φ (s, t)) s) t =
      deriv (fun t => fderiv ℝ φ (s, t) (1, 0)) t := by
    intro s hs t ht
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hB.mem_nhds ht] with t' ht'
    exact (hd s hs t' ht').deriv
  constructor
  · intro h s hs t ht
    rw [hcross s hs t ht]
    have hmono : MonotoneOn (fun t => fderiv ℝ φ (s, t) (1, 0)) B := by
      intro t₁ h₁ t₂ h₂ h12
      have hdiff := (hd s hs t₂ h₂).sub (hd s hs t₁ h₁)
      have hm : MonotoneOn (fun s => φ (s, t₂) - φ (s, t₁)) A := by
        intro s₁ hs₁ s₂ hs₂ hss
        have := h s₁ hs₁ s₂ hs₂ t₁ h₁ t₂ h₂ hss h12
        simp only
        linarith
      have h0 : 0 ≤ derivWithin (fun s => φ (s, t₂) - φ (s, t₁)) A s := hm.derivWithin_nonneg
      rw [derivWithin_of_isOpen hA hs] at h0
      have h1 : deriv (fun s => φ (s, t₂) - φ (s, t₁)) s = _ := hdiff.deriv
      rw [h1] at h0
      simp only
      linarith
    have h0 : 0 ≤ derivWithin (fun t => fderiv ℝ φ (s, t) (1, 0)) B t := hmono.derivWithin_nonneg
    rwa [derivWithin_of_isOpen hB ht] at h0
  · intro h s hs s' hs' t ht t' ht' hss htt
    have hmono : ∀ r ∈ A, MonotoneOn (fun t => fderiv ℝ φ (r, t) (1, 0)) B := by
      intro r hr
      refine monotoneOn_of_deriv_nonneg hB'.convex
        (fun t ht => (hd2 r hr t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd2 r hr t (interior_subset ht)).differentiableWithinAt) fun t ht => ?_
      rw [← hcross r hr t (interior_subset ht)]
      exact h r hr t (interior_subset ht)
    have hm : MonotoneOn (fun s => φ (s, t') - φ (s, t)) A := by
      refine monotoneOn_of_deriv_nonneg hA'.convex
        (fun r hr => ((hd r hr t' ht').sub (hd r hr t ht)).continuousAt.continuousWithinAt)
        (fun r hr => ((hd r (interior_subset hr) t' ht').sub
          (hd r (interior_subset hr) t ht)).differentiableAt.differentiableWithinAt)
        fun r hr => ?_
      have hr' := interior_subset hr
      have h1 : deriv (fun s => φ (s, t') - φ (s, t)) r = _ :=
        ((hd r hr' t' ht').sub (hd r hr' t ht)).deriv
      rw [h1, sub_nonneg]
      exact hmono r hr' ht ht' htt
    have := hm hs hs' hss
    simp only at this
    linarith

/-- **(D.1) ⇔ (D.2)** (Krishna, p. 285), on a product `U` of open intervals, bounded or not: a
positive `C²` function is affiliated on `U` iff all off-diagonal second derivatives of its
logarithm are nonnegative on `U`. -/
theorem equation_D_2_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Set ℝ}
    (hI : ∀ i, IsOpen (I i)) (hI' : ∀ i, (I i).OrdConnected) {f : (ι → ℝ) → ℝ}
    (hf : ∀ x ∈ Set.univ.pi I, 0 < f x) (hC : ContDiffOn ℝ 2 f (Set.univ.pi I)) :
    AffiliatedOn (Set.univ.pi I) f ↔
      ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → 0 ≤ crossDeriv (fun x => Real.log (f x)) i j x := by
  have hup : ∀ x ∈ Set.univ.pi I, ∀ i, ∀ s ∈ I i, Function.update x i s ∈ Set.univ.pi I := by
    intro x hx i s hs k _
    by_cases hk : k = i
    · subst hk
      simpa using hs
    · simpa [hk] using hx k trivial
  have hlog : ContDiffOn ℝ 2 (fun x => Real.log (f x)) (Set.univ.pi I) :=
    hC.log fun x hx => (hf x hx).ne'
  -- the two-variable section through `x`
  have hsec : ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j →
      ((∀ s ∈ I i, ∀ s' ∈ I i, ∀ t ∈ I j, ∀ t' ∈ I j, s ≤ s' → t ≤ t' →
        Real.log (f (Function.update (Function.update x i s') j t)) +
            Real.log (f (Function.update (Function.update x i s) j t')) ≤
          Real.log (f (Function.update (Function.update x i s') j t')) +
            Real.log (f (Function.update (Function.update x i s) j t))) ↔
      ∀ s ∈ I i, ∀ t ∈ I j, 0 ≤ deriv (fun t => deriv (fun s =>
        Real.log (f (Function.update (Function.update x i s) j t))) s) t) := by
    intro x hx i j hij
    refine increasing_differences_iff_deriv (hI i) (hI j) (hI' i) (hI' j)
      (φ := fun p => Real.log (f (Function.update (Function.update x i p.1) j p.2))) ?_
    refine hlog.comp (g := fun x => Real.log (f x)) ?_
      (fun p hp => hup _ (hup x hx i _ hp.1) j _ hp.2)
    refine ContDiff.contDiffOn (contDiff_pi.2 fun k => ?_)
    by_cases hk : k = j
    · subst hk
      simpa using contDiff_snd
    · by_cases hk' : k = i
      · subst hk'
        simpa [hij] using contDiff_fst
      · simpa [hk, hk'] using contDiff_const
  rw [affiliatedOn_pi_iff_pairwise hf]
  have hpos : ∀ a ∈ Set.univ.pi I, ∀ b ∈ Set.univ.pi I, ∀ c ∈ Set.univ.pi I,
      ∀ d ∈ Set.univ.pi I, (f a * f b ≤ f c * f d ↔
        Real.log (f a) + Real.log (f b) ≤ Real.log (f c) + Real.log (f d)) := by
    intro a ha b hb c hc d hd
    rw [← Real.log_mul (hf a ha).ne' (hf b hb).ne', ← Real.log_mul (hf c hc).ne' (hf d hd).ne',
      Real.log_le_log_iff (mul_pos (hf a ha) (hf b hb)) (mul_pos (hf c hc) (hf d hd))]
  constructor
  · intro h x hx i j hij
    have := (hsec x hx i j hij).1 ?_ (x i) (hx i trivial) (x j) (hx j trivial)
    · exact this
    · intro s hs s' hs' t ht t' ht' hss htt
      set z := Function.update (Function.update x i s) j t with hz
      have hzm : z ∈ Set.univ.pi I := hup _ (hup x hx i s hs) j t ht
      have hzi : z i = s := by simp [hz, hij]
      have hzj : z j = t := by simp [hz]
      have h1 := h z hzm i j hij s' hs' t' ht' (hzi.trans_le hss) (hzj.trans_le htt)
      have e1 : Function.update z i s' = Function.update (Function.update x i s') j t := by
        rw [hz, Function.update_comm hij.symm, Function.update_idem]
      have e2 : Function.update z j t' = Function.update (Function.update x i s) j t' := by
        rw [hz, Function.update_idem]
      rw [e2, e1, Function.update_idem] at h1
      exact (hpos _ (hup _ (hup x hx i s' hs') j t ht) _ (hup _ (hup x hx i s hs) j t' ht') _
        (hup _ (hup x hx i s' hs') j t' ht') _ hzm).1 h1
  · intro h x hx i j hij s hs t ht hxs hxt
    have h1 := (hsec x hx i j hij).2 ?_ (x i) (hx i trivial) s hs (x j) (hx j trivial) t ht hxs hxt
    · rw [Function.update_eq_self, Function.update_eq_self] at h1
      have e1 : Function.update (Function.update x i s) j (x j) = Function.update x i s := by
        rw [Function.update_comm hij, Function.update_eq_self]
      rw [e1] at h1
      exact (hpos _ (hup x hx i s hs) _ (hup x hx j t ht) _ (hup _ (hup x hx i s hs) j t ht) _
        hx).2 h1
    · intro s hs t ht
      have := h _ (hup _ (hup x hx i s hs) j t ht) i j hij
      simp only [crossDeriv] at this
      have e1 : Function.update (Function.update x i s) j t i = s := by simp [hij]
      have e2 : Function.update (Function.update x i s) j t j = t := by simp
      rw [e1, e2] at this
      refine this.trans_eq ?_
      congr 1
      funext t'
      congr 1
      funext s'
      have e3 : Function.update (Function.update (Function.update x i s) j t) i s' =
          Function.update (Function.update x i s') j t := by
        rw [Function.update_comm hij.symm, Function.update_idem]
      rw [e3, Function.update_idem]

/-- The affiliation inequality extends from a set to its closure by continuity, so that nothing
need be assumed about the density at the boundary beyond continuity. -/
theorem AffiliatedOn.closure {α : Type*} [Lattice α] [TopologicalSpace α] [ContinuousSup α]
    [ContinuousInf α] {S : Set α} (hS : IsSublattice S) {f : α → ℝ}
    (hf : ContinuousOn f (_root_.closure S)) (h : AffiliatedOn S f) :
    AffiliatedOn (_root_.closure S) f := by
  intro x hx y hy
  have hxy : (x, y) ∈ _root_.closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have hne : (nhdsWithin (x, y) (S ×ˢ S)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxy
  have cl : IsClosed (_root_.closure S) := isClosed_closure
  have hsup : x ⊔ y ∈ _root_.closure S :=
    map_mem_closure₂ continuous_sup hx hy fun a ha b hb => hS.supClosed ha hb
  have hinf : x ⊓ y ∈ _root_.closure S :=
    map_mem_closure₂ continuous_inf hx hy fun a ha b hb => hS.infClosed ha hb
  have t : ∀ φ : α × α → α, Continuous φ → φ (x, y) ∈ _root_.closure S →
      (∀ p ∈ S ×ˢ S, φ p ∈ S) →
      Filter.Tendsto (fun p => f (φ p)) (nhdsWithin (x, y) (S ×ˢ S)) (nhds (f (φ (x, y)))) := by
    intro φ hφ hmem hmaps
    refine (hf _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact hφ.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact subset_closure (hmaps p hp)
  refine le_of_tendsto_of_tendsto
    ((t Prod.fst continuous_fst hx fun p hp => hp.1).mul
      (t Prod.snd continuous_snd hy fun p hp => hp.2))
    ((t (fun p => p.1 ⊔ p.2) continuous_sup hsup fun p hp => hS.supClosed hp.1 hp.2).mul
      (t (fun p => p.1 ⊓ p.2) continuous_inf hinf fun p hp => hS.infClosed hp.1 hp.2)) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact h p.1 hp.1 p.2 hp.2

/-- **(D.1) ⇔ (D.2) on closed intervals** (Krishna, p. 285): (D.1) on the whole product of
intervals `closure U` is equivalent to (D.2) in its interior `U`, when `f` is positive and `C²` in
`U` and continuous up to the boundary. The density may vanish on the boundary. -/
theorem equation_D_2_iff_closure {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Set ℝ}
    (hI : ∀ i, IsOpen (I i)) (hI' : ∀ i, (I i).OrdConnected) {f : (ι → ℝ) → ℝ}
    (hf : ∀ x ∈ Set.univ.pi I, 0 < f x) (hC : ContDiffOn ℝ 2 f (Set.univ.pi I))
    (hc : ContinuousOn f (closure (Set.univ.pi I))) :
    AffiliatedOn (closure (Set.univ.pi I)) f ↔
      ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → 0 ≤ crossDeriv (fun x => Real.log (f x)) i j x := by
  have : ContinuousSup (ι → ℝ) := ⟨continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).sup ((continuous_apply i).comp continuous_snd)⟩
  have : ContinuousInf (ι → ℝ) := ⟨continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).inf ((continuous_apply i).comp continuous_snd)⟩
  rw [← equation_D_2_iff hI hI' hf hC]
  exact ⟨fun h => h.mono subset_closure, fun h => h.closure (isSublattice_pi_linearOrder _ _) hc⟩

/-- **(D.1) ⇔ (D.2) for two variables** (Krishna, p. 285), for a function on `ℝ × ℝ`. -/
theorem affiliated_prod_iff_deriv {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (hA' : A.OrdConnected) (hB' : B.OrdConnected) {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ A ×ˢ B, 0 < f p) (hC : ContDiffOn ℝ 2 f (A ×ˢ B)) :
    AffiliatedOn (A ×ˢ B) f ↔ ∀ s ∈ A, ∀ t ∈ B,
      0 ≤ deriv (fun t => deriv (fun s => Real.log (f (s, t))) s) t := by
  have hS : IsSublattice (A ×ˢ B) :=
    isSublattice_prod_set ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
      ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  rw [← increasing_differences_iff_deriv hA hB hA' hB' (φ := fun p => Real.log (f p))
    (hC.log fun x hx => (hf x hx).ne'), affiliatedOn_iff_log_supermodular hS hf]
  constructor
  · intro h s hs s' hs' t ht t' ht' hss htt
    have := h (s', t) ⟨hs', ht⟩ (s, t') ⟨hs, ht'⟩
    rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hss, sup_eq_right.2 htt,
      inf_eq_right.2 hss, inf_eq_left.2 htt] at this
  · rintro h ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total s s' with h1 | h1 <;> rcases le_total t t' with h2 | h2
    · simp [h1, h2, add_comm]
    · have := h s hs s' hs' t' ht' t ht h1 h2
      simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      linarith
    · have := h s' hs' s hs t ht t' ht' h1 h2
      simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      linarith
    · simp [h1, h2]

end Krishna.Foundations
