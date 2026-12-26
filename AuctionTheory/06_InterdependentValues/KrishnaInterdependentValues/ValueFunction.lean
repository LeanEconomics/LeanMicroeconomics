/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.HighestSignal

/-!
# The function v(x, y) and the implications of affiliation

Krishna, *Auction Theory*, pp. 85-89, equation (6.3).

* `IsReducedValue M v`: `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` where the joint density of `(X₁, Y₁)` is
  positive, extended to `[0, ω]²` so that `v` stays nondecreasing. The densities determine `v` only
  up to this freedom, which is harmless: the results hold for every such `v`.
* `isReducedValue_reducedValue`: such a `v` exists for every symmetric model.
* `claim_6_v_strict`: `v` is strictly increasing in `x` if `u` is strictly increasing in the own
  signal. The book assumes this.
* `HasPosDiag`: the joint density of `(X₁, Y₁)` is positive and finite at `(y, y)`, `0 < y < ω`.
* `StrictTogether`: the monotonicity of `u` that makes `v(x, x)` strictly increasing
  (`IsReducedValue.strictMonoOn_diag`).
* Two bidders: `v(x, y) = u(x, y)`. Private values: `v(x, y) = x`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- A payoff-relevant function of the profile that has the properties of `u`: nonnegative and
nondecreasing on `[0, ω]^N`, and symmetric in the others' signals. -/
structure IsValueLike (H : (Fin (k + 2) → ℝ) → ℝ) : Prop where
  meas : Measurable H
  symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y)
  mono : MonotoneOn H (cube (k + 2) M.ω)
  nonneg : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x

theorem zero_mem_closedSupport : (0 : ℝ) ∈ closedSupport M.ω :=
  ⟨le_rfl, by exact_mod_cast M.ω_pos.le⟩

theorem u_nonneg {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) M.ω) : 0 ≤ M.u x := by
  rw [← M.u_zero]
  exact M.u_mono (mem_cube.2 fun _ => M.zero_mem_closedSupport) hx fun i => (mem_cube.1 hx i).1

theorem isValueLike_u : M.IsValueLike M.u :=
  ⟨M.u_meas, M.u_symm, M.u_mono, fun _ hx => M.u_nonneg hx⟩

/-- Expected values given a type exist. -/
theorem integrable_u_belief {t : ℝ} (ht : t ∈ M.types) :
    Integrable (fun w => M.u (Fin.cons t w)) (M.belief t) :=
  (M.integrable_belief_iff ht _).2 (M.u_int_slice t ht)

/-- The joint density of `(X₁, Y₁)` is finite at `(t, s)`. -/
def FiniteAt (t s : ℝ) : Prop :=
  IntegrableOn (fun z : Fin k → ℝ => M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)))
    (Set.Iic fun _ => s)

variable {M}

theorem finiteAt_of_mem_pairs {t s : ℝ} (h : (t, s) ∈ M.pairs) : M.FiniteAt t s :=
  not_imp_comm.1 integral_undef (ne_of_gt h)

theorem mem_closedSupport_of_mem_pairs {t s : ℝ} (h : (t, s) ∈ M.pairs) :
    t ∈ closedSupport M.ω ∧ s ∈ closedSupport M.ω := by
  by_contra hn
  refine absurd h ?_
  have : ∀ z : Fin k → ℝ, M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) = 0 := fun z =>
    M.f_zero _ fun hw => hn ⟨(cons_mem_cube.1 hw).1, (cons_mem_cube.1 (cons_mem_cube.1 hw).2).1⟩
  simp [pairs, pairMass, this]

theorem cons_cons_mem_cube {t s : ℝ} {z : Fin k → ℝ} (ht : t ∈ closedSupport M.ω)
    (hs : s ∈ closedSupport M.ω) (hz : z ∈ cube k M.ω) :
    (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
  cons_mem_cube.2 ⟨ht, cons_mem_cube.2 ⟨hs, hz⟩⟩

theorem cons_cons_mono {t t' s s' : ℝ} {z z' : Fin k → ℝ} (ht : t ≤ t') (hs : s ≤ s')
    (hz : z ≤ z') : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ≤
      Fin.cons t' (Fin.cons s' z' : Fin (k + 1) → ℝ) :=
  Fin.cons_le_cons.2 ⟨ht, Fin.cons_le_cons.2 ⟨hs, hz⟩⟩

theorem IsValueLike.integrableOn {H : (Fin (k + 2) → ℝ) → ℝ} (hH : M.IsValueLike H) {t s : ℝ}
    (h : (t, s) ∈ M.pairs) :
    IntegrableOn (fun z : Fin k → ℝ => H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
      M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) (Set.Iic fun _ => s) := by
  obtain ⟨ht, hs⟩ := mem_closedSupport_of_mem_pairs h
  refine ((finiteAt_of_mem_pairs h).const_mul
    (H (Fin.cons t (Fin.cons s fun _ => s : Fin (k + 1) → ℝ)))).mono'
    ((hH.meas.mul M.f_meas).comp (measurable_cons_cons t s)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun z hz => ?_)
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hH.nonneg _ hx) (M.f_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hH.mono hx
      (cons_cons_mem_cube ht hs (mem_cube.2 fun _ => hs))
      (cons_cons_mono le_rfl le_rfl hz)) (M.f_nonneg _)
  · simp [M.f_zero _ hx]

/-- **`E[H(X) | X₁ = t, Y₁ = s]` is nondecreasing in `(t, s)`** for affiliated signals and a
nondecreasing function `H` of the profile. -/
theorem IsValueLike.condVal_mono {H : (Fin (k + 2) → ℝ) → ℝ} (hH : M.IsValueLike H)
    {t t' s s' : ℝ} (h : (t, s) ∈ M.pairs) (h' : (t', s') ∈ M.pairs) (ht : t ≤ t') (hs : s ≤ s') :
    M.condVal H t s ≤ M.condVal H t' s' := by
  set c : (ℝ × ℝ) × (Fin k → ℝ) → (Fin (k + 2) → ℝ) :=
    fun q => Fin.cons q.1.1 (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)
  have hc : Measurable c :=
    (measurable_fin_cons (k + 1)).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c]
  have hD : IsSublattice (c ⁻¹' cube (k + 2) M.ω) :=
    ⟨fun p hp q hq => by
      rw [Set.mem_preimage, hsup]; exact (isSublattice_cube _ _).supClosed hp hq,
    fun p hp q hq => by
      rw [Set.mem_preimage, hinf]; exact (isSublattice_cube _ _).infClosed hp hq⟩
  exact condMeanOn_mono (f := fun q => M.f (c q)) (γ := fun q => H (c q))
    (affiliatedLaw_volume_pi (Fin k)) (M.f_aff.comp hsup hinf) (M.f_meas.comp hc)
    (fun _ => M.f_nonneg _) hD (hc (measurableSet_cube _ _)) (fun p hp => M.f_zero _ hp)
    (fun p hp q hq hpq => hH.mono hp hq (cons_cons_mono hpq.1.1 hpq.1.2 hpq.2)) (hH.meas.comp hc)
    (show ((t, s) : ℝ × ℝ) ≤ (t', s') from ⟨ht, hs⟩) measurableSet_Iic measurableSet_Iic
    (strongSetLE_Iic fun _ => hs) (hH.integrableOn h) (hH.integrableOn h') h h'

/-- Conditional expectations depend only on the values for profiles with `X₁ = t`, `Y₁ = s`. -/
theorem condVal_congr {H H' : (Fin (k + 2) → ℝ) → ℝ} {t s : ℝ}
    (h : ∀ z ∈ Set.Iic fun _ : Fin k => s,
      (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω →
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) =
        H' (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) :
    M.condVal H t s = M.condVal H' t s := by
  unfold condVal
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · simp only [h z hz hx]
  · simp only [M.f_zero _ hx, mul_zero]

/-- A strict comparison of two functions of the profile. -/
theorem IsValueLike.condVal_lt {H H' : (Fin (k + 2) → ℝ) → ℝ} (hH : M.IsValueLike H)
    (hH' : M.IsValueLike H') {t s : ℝ} (hp : (t, s) ∈ M.pairs)
    (h : ∀ z ∈ Set.Iic fun _ : Fin k => s,
      (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω →
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) <
        H' (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) :
    M.condVal H t s < M.condVal H' t s := by
  unfold condVal
  refine div_lt_div_of_pos_right ?_ hp
  have i1 := hH.integrableOn hp
  have i2 := hH'.integrableOn hp
  rw [← sub_pos, ← integral_sub i2 i1]
  have hle : ∀ z ∈ Set.Iic fun _ : Fin k => s,
      0 ≤ H' (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) -
        H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) := fun z hz => by
    by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
        cube (k + 2) M.ω
    · rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.2 (h z hz hx).le) (M.f_nonneg _)
    · simp [M.f_zero _ hx]
  have hle' := (ae_restrict_iff' (μ := (volume : Measure (Fin k → ℝ))) measurableSet_Iic).2
    (Filter.Eventually.of_forall hle)
  rw [integral_pos_iff_support_of_nonneg_ae hle' (i2.sub i1)]
  have hpos : 0 < ∫ z in Set.Iic (fun _ : Fin k => s),
      M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) := hp
  rw [integral_pos_iff_support_of_nonneg (fun _ => M.f_nonneg _) (finiteAt_of_mem_pairs hp),
    Measure.restrict_apply' measurableSet_Iic] at hpos
  rw [Measure.restrict_apply' measurableSet_Iic]
  refine hpos.trans_le (measure_mono fun z hz => ⟨?_, hz.2⟩)
  have hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω := by
    by_contra hx; exact hz.1 (M.f_zero _ hx)
  rw [Function.mem_support, ← sub_mul]
  exact mul_ne_zero (sub_pos.2 (h z hz.2 hx)).ne' hz.1

/-! ### The function v -/

/-- **`v` is the function (6.3)** (Krishna, p. 88): `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` wherever the
joint density of `(X₁, Y₁)` is positive. At the remaining pairs in `[0, ω]²`, where the conditional
expectation has no meaning, the values of `v` are only required to keep `v` nondecreasing in both
arguments; and `v(0, 0) = 0`. -/
structure IsReducedValue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : Prop where
  eq_condVal : ∀ t s, (t, s) ∈ M.pairs → v t s = M.condVal M.u t s
  mono : ∀ t ∈ closedSupport M.ω, ∀ t' ∈ closedSupport M.ω, ∀ s ∈ closedSupport M.ω,
    ∀ s' ∈ closedSupport M.ω, t ≤ t' → s ≤ s' → v t s ≤ v t' s'
  zero : v 0 0 = 0

/-- `v(t, s) ≤ u(t, s, ..., s)`. -/
theorem condVal_le {t s : ℝ} (h : (t, s) ∈ M.pairs) :
    M.condVal M.u t s ≤ M.u (Fin.cons t fun _ => s) := by
  obtain ⟨ht, hs⟩ := mem_closedSupport_of_mem_pairs h
  have hp : 0 < M.pairMass t s := h
  rw [condVal, div_le_iff₀ hp, pairMass, ← integral_const_mul]
  refine setIntegral_mono_on (M.isValueLike_u.integrableOn h)
    ((finiteAt_of_mem_pairs h).const_mul _) measurableSet_Iic fun z hz => ?_
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · refine mul_le_mul_of_nonneg_right (M.u_mono hx
      (cons_mem_cube.2 ⟨ht, mem_cube.2 fun _ => hs⟩) (Fin.cons_le_cons.2 ⟨le_rfl, ?_⟩))
      (M.f_nonneg _)
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · simpa using hz l
  · simp [M.f_zero _ hx]

/-- The least nondecreasing version of `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` on `[0, ω]²`. -/
noncomputable def reducedValue (M : SymmetricModel k) (t s : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => M.condVal M.u p.1 p.2) '' {p | p ∈ M.pairs ∧ p.1 ≤ t ∧ p.2 ≤ s})

/-- **(6.3) defines a function `v` that is nondecreasing in both arguments** (Krishna, pp. 88-89),
for every symmetric model. -/
theorem isReducedValue_reducedValue : M.IsReducedValue M.reducedValue := by
  have hbdd : ∀ t ∈ closedSupport M.ω, ∀ s ∈ closedSupport M.ω, BddAbove
      ((fun p : ℝ × ℝ => M.condVal M.u p.1 p.2) '' {p | p ∈ M.pairs ∧ p.1 ≤ t ∧ p.2 ≤ s}) := by
    rintro t ht s hs
    refine ⟨M.u (Fin.cons t fun _ => s), ?_⟩
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    obtain ⟨h3, h4⟩ := mem_closedSupport_of_mem_pairs hp
    exact (condVal_le hp).trans (M.u_mono (cons_mem_cube.2 ⟨h3, mem_cube.2 fun _ => h4⟩)
      (cons_mem_cube.2 ⟨ht, mem_cube.2 fun _ => hs⟩) (Fin.cons_le_cons.2 ⟨h1, fun _ => h2⟩))
  have hnn : ∀ t s, 0 ≤ M.reducedValue t s := fun t s => by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨p, -, rfl⟩
    exact M.condVal_nonneg (fun _ hx => M.u_nonneg hx) _ _
  have h0 := M.zero_mem_closedSupport
  refine ⟨fun t s h => ?_, fun t ht t' ht' s hs s' hs' h1 h2 => ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨(t, s), ⟨h, le_rfl, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    exact M.isValueLike_u.condVal_mono hp h h1 h2
  · rcases Set.eq_empty_or_nonempty {p | p ∈ M.pairs ∧ p.1 ≤ t ∧ p.2 ≤ s} with he | hne
    · have : M.reducedValue t s = 0 := by simp [reducedValue, he]
      rw [this]; exact hnn _ _
    · refine csSup_le_csSup (hbdd t' ht' s' hs') (hne.image _) (Set.image_mono ?_)
      exact fun p hp => ⟨hp.1, hp.2.1.trans h1, hp.2.2.trans h2⟩
  · refine le_antisymm (Real.sSup_le ?_ le_rfl) (hnn _ _)
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    obtain ⟨h3, h4⟩ := mem_closedSupport_of_mem_pairs hp
    refine (condVal_le hp).trans (le_of_eq ?_)
    have e1 : p.1 = 0 := le_antisymm h1 h3.1
    have e2 : p.2 = 0 := le_antisymm h2 h4.1
    rw [e1, e2]
    refine Eq.trans (congrArg M.u (funext fun i => ?_)) M.u_zero
    refine Fin.cases ?_ (fun l => ?_) i <;> simp

namespace IsReducedValue

variable {v : ℝ → ℝ → ℝ}

theorem nonneg (hv : M.IsReducedValue v) {t s : ℝ} (ht : t ∈ closedSupport M.ω)
    (hs : s ∈ closedSupport M.ω) : 0 ≤ v t s := by
  rw [← hv.zero]
  exact hv.mono _ M.zero_mem_closedSupport _ ht _ M.zero_mem_closedSupport _ hs ht.1 hs.1

/-- The bid function `x ↦ v(x, x)` is nondecreasing on `[0, ω]`. -/
theorem monotoneOn_diag (hv : M.IsReducedValue v) :
    MonotoneOn (fun x => v x x) (closedSupport M.ω) :=
  fun x hx y hy h => hv.mono x hx y hy x hx y hy h h

/-- `v` is determined where the joint density of `(X₁, Y₁)` is positive. -/
theorem eq_of_mem_pairs (hv : M.IsReducedValue v) {v' : ℝ → ℝ → ℝ} (hv' : M.IsReducedValue v')
    {t s : ℝ} (h : (t, s) ∈ M.pairs) : v t s = v' t s :=
  (hv.eq_condVal t s h).trans (hv'.eq_condVal t s h).symm

end IsReducedValue

/-- `u` with the own signal cut off at `a`. -/
def cutOwn (M : SymmetricModel k) (a : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  M.u (Fin.cons (min a (x 0)) (Fin.tail x))

theorem isValueLike_cutOwn {a : ℝ} (ha : a ∈ closedSupport M.ω) :
    M.IsValueLike (M.cutOwn a) := by
  have hmem : ∀ x ∈ cube (k + 2) M.ω, (Fin.cons (min a (x 0)) (Fin.tail x) :
      Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := fun x hx =>
    cons_mem_cube.2 ⟨by
      rcases min_choice a (x 0) with h | h <;> rw [h]
      exacts [ha, mem_cube.1 hx 0], mem_cube.2 fun i => mem_cube.1 hx _⟩
  refine ⟨?_, fun σ x y => ?_, fun x hx y hy hxy => ?_, fun x hx => M.u_nonneg (hmem x hx)⟩
  · have h1 : Measurable fun x : Fin (k + 2) → ℝ => (min a (x 0), Fin.tail x) :=
      (measurable_const.min (measurable_pi_apply 0)).prodMk
        (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    exact M.u_meas.comp ((measurable_fin_cons (k + 1)).comp h1)
  · simp only [cutOwn, Fin.cons_zero, Fin.tail_cons]
    exact M.u_symm σ _ _
  · exact M.u_mono (hmem x hx) (hmem y hy)
      (Fin.cons_le_cons.2 ⟨min_le_min le_rfl (hxy 0), fun i => hxy _⟩)

/-- `u` is strictly increasing in the own signal (Krishna, p. 85). -/
def StrictOwn (M : SymmetricModel k) : Prop :=
  ∀ t t' w, t < t' → (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω →
    (Fin.cons t' w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω → M.u (Fin.cons t w) < M.u (Fin.cons t' w)

/-- **`v` is strictly increasing in `x`** (Krishna, p. 89, there an assumption) follows from `u`
being strictly increasing in the own signal, where `v` is defined by the densities. More generally
`v(t, s) < v(t', s')` if `t < t'` and `s ≤ s'`; in particular `v(x, x)` is strictly increasing. -/
theorem claim_6_v_strict (hu : M.StrictOwn) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {t t' s s' : ℝ} (h : (t, s) ∈ M.pairs) (h' : (t', s') ∈ M.pairs) (ht : t < t') (hs : s ≤ s') :
    v t s < v t' s' := by
  obtain ⟨h1, -⟩ := mem_closedSupport_of_mem_pairs h
  obtain ⟨h2, -⟩ := mem_closedSupport_of_mem_pairs h'
  rw [hv.eq_condVal _ _ h, hv.eq_condVal _ _ h']
  have hc := isValueLike_cutOwn h1
  calc M.condVal M.u t s = M.condVal (M.cutOwn t) t s :=
        condVal_congr fun z _ _ => by simp [cutOwn]
    _ ≤ M.condVal (M.cutOwn t) t' s' := hc.condVal_mono h h' ht.le hs
    _ < M.condVal M.u t' s' := hc.condVal_lt M.isValueLike_u h' fun z _ hx => by
        have := hu t t' (Fin.cons s' z) ht (cons_mem_cube.2 ⟨h1, (cons_mem_cube.1 hx).2⟩) hx
        simpa [cutOwn, min_eq_left ht.le] using this

/-- The joint density of `(X₁, Y₁)` is positive and finite on the interior of the diagonal. This
regularity condition ties the values `v(y, y)`, which concern an event of probability zero, to the
joint distribution. -/
def HasPosDiag (M : SymmetricModel k) : Prop := ∀ y ∈ openSupport M.ω, (y, y) ∈ M.pairs

/-- **The value rises if the own signal and the highest other signals rise together**: for every
profile `w` of the others, `θ ↦ u(θ, min(w, θ))` is strictly increasing on `[0, ω]`. This is what
the three auctions need. It holds if `u` is strictly increasing in the own signal, but also, for
example, if `u` depends only on the highest signal, as in Example 6.1. -/
def StrictTogether (M : SymmetricModel k) : Prop :=
  ∀ w ∈ cube (k + 1) M.ω, StrictMonoOn
    (fun θ => M.u (Fin.cons θ fun l => min (w l) θ)) (closedSupport M.ω)

theorem min_mem_closedSupport {a b : ℝ} (ha : a ∈ closedSupport M.ω)
    (hb : b ∈ closedSupport M.ω) : min a b ∈ closedSupport M.ω := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem StrictOwn.strictTogether (hu : M.StrictOwn) : M.StrictTogether := by
  intro w hw θ hθ θ' hθ' h
  have hm : ∀ θ ∈ closedSupport M.ω, (fun l => min (w l) θ) ∈ cube (k + 1) M.ω := fun θ hθ =>
    mem_cube.2 fun l => min_mem_closedSupport (mem_cube.1 hw l) hθ
  have h1 : (Fin.cons θ fun l => min (w l) θ : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
    cons_mem_cube.2 ⟨hθ, hm θ hθ⟩
  have h2 : (Fin.cons θ' fun l => min (w l) θ : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
    cons_mem_cube.2 ⟨hθ', hm θ hθ⟩
  exact (hu θ θ' _ h h1 h2).trans_le (M.u_mono h2 (cons_mem_cube.2 ⟨hθ', hm θ' hθ'⟩)
    (Fin.cons_le_cons.2 ⟨le_rfl, fun l => min_le_min le_rfl h.le⟩))

/-- `u` with all signals cut off at `a`. -/
def cutAll (M : SymmetricModel k) (a : ℝ) (x : Fin (k + 2) → ℝ) : ℝ := M.u fun j => min (x j) a

theorem isValueLike_cutAll {a : ℝ} (ha : a ∈ closedSupport M.ω) :
    M.IsValueLike (M.cutAll a) := by
  have hmem : ∀ x ∈ cube (k + 2) M.ω, (fun j => min (x j) a) ∈ cube (k + 2) M.ω := fun x hx =>
    mem_cube.2 fun j => min_mem_closedSupport (mem_cube.1 hx j) ha
  have hc : ∀ (t : ℝ) (y : Fin (k + 1) → ℝ),
      (fun j => min ((Fin.cons t y : Fin (k + 2) → ℝ) j) a) =
        Fin.cons (min t a) fun l => min (y l) a := fun t y => by
    funext j; refine Fin.cases rfl (fun l => rfl) j
  refine ⟨?_, fun σ x y => ?_, fun x hx y hy hxy => ?_, fun x hx => M.u_nonneg (hmem x hx)⟩
  · exact M.u_meas.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i).min measurable_const)
  · simp only [cutAll, hc]
    exact M.u_symm σ _ fun l => min (y l) a
  · exact M.u_mono (hmem x hx) (hmem y hy) fun i => min_le_min (hxy i) le_rfl

/-- **`v(x, x)` is strictly increasing on `[0, ω]`** if values rise when signals rise together. -/
theorem IsReducedValue.strictMonoOn_diag (hu : M.StrictTogether) (hd : M.HasPosDiag)
    {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) :
    StrictMonoOn (fun x => v x x) (closedSupport M.ω) := by
  have key : ∀ t t', (t, t) ∈ M.pairs → (t', t') ∈ M.pairs → t < t' → v t t < v t' t' := by
    intro t t' h h' ht
    obtain ⟨h1, -⟩ := mem_closedSupport_of_mem_pairs h
    obtain ⟨h2, -⟩ := mem_closedSupport_of_mem_pairs h'
    rw [hv.eq_condVal _ _ h, hv.eq_condVal _ _ h']
    have hc := isValueLike_cutAll h1
    calc M.condVal M.u t t = M.condVal (M.cutAll t) t t :=
          condVal_congr fun z hz _ => by
            refine congrArg M.u (funext fun j => ?_)
            refine Fin.cases (min_self t).symm (fun j => Fin.cases (min_self t).symm
              (fun j => ?_) j) j
            exact (min_eq_left (hz j)).symm
      _ ≤ M.condVal (M.cutAll t) t' t' := hc.condVal_mono h h' ht.le ht.le
      _ < M.condVal M.u t' t' := hc.condVal_lt M.isValueLike_u h' fun z hz hx => by
          have hw := (cons_mem_cube.1 hx).2
          have := hu _ hw h1 h2 ht
          have e1 : M.cutAll t (Fin.cons t' (Fin.cons t' z : Fin (k + 1) → ℝ)) =
              M.u (Fin.cons t fun l => min ((Fin.cons t' z : Fin (k + 1) → ℝ) l) t) := by
            refine congrArg M.u (funext fun j => ?_)
            exact Fin.cases (min_eq_right ht.le) (fun l => rfl) j
          have e2 : (fun l => min ((Fin.cons t' z : Fin (k + 1) → ℝ) l) t') = Fin.cons t' z := by
            funext l
            exact Fin.cases (min_self t') (fun l => min_eq_left (hz l)) l
          rw [e1]
          simp only [e2] at this
          exact this
  intro x hx y hy hxy
  obtain ⟨a, ha1, ha2⟩ := exists_between hxy
  obtain ⟨b, hb1, hb2⟩ := exists_between ha2
  have ha : a ∈ openSupport M.ω := ⟨hx.1.trans_lt ha1,
    lt_of_lt_of_le (by exact_mod_cast ha2) hy.2⟩
  have hb : b ∈ openSupport M.ω := ⟨ha.1.trans hb1,
    lt_of_lt_of_le (by exact_mod_cast hb2) hy.2⟩
  have hca := openSupport_subset_closedSupport _ ha
  have hcb := openSupport_subset_closedSupport _ hb
  calc v x x ≤ v a a := hv.monotoneOn_diag hx hca ha1.le
    _ < v b b := key a b (hd a ha) (hd b hb) hb1
    _ ≤ v y y := hv.monotoneOn_diag hcb hy hb2.le

/-- **`v(y, y) < v(x, y)` for `y < x`**, at pairs with positive density. The highest signal of the
others is `y`, so raising the own signal from `y` to `x` raises the value. -/
theorem IsReducedValue.diag_lt (hu : M.StrictTogether) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {x y : ℝ} (h : (y, y) ∈ M.pairs) (h' : (x, y) ∈ M.pairs) (hyx : y < x) : v y y < v x y := by
  obtain ⟨h1, -⟩ := mem_closedSupport_of_mem_pairs h
  obtain ⟨h2, -⟩ := mem_closedSupport_of_mem_pairs h'
  rw [hv.eq_condVal _ _ h, hv.eq_condVal _ _ h']
  have hc := isValueLike_cutAll h1
  calc M.condVal M.u y y = M.condVal (M.cutAll y) y y :=
        condVal_congr fun z hz _ => by
          refine congrArg M.u (funext fun j => ?_)
          refine Fin.cases (min_self y).symm (fun j => Fin.cases (min_self y).symm
            (fun j => ?_) j) j
          exact (min_eq_left (hz j)).symm
    _ ≤ M.condVal (M.cutAll y) x y := hc.condVal_mono h h' hyx.le le_rfl
    _ < M.condVal M.u x y := hc.condVal_lt M.isValueLike_u h' fun z hz hx => by
        have hw := (cons_mem_cube.1 hx).2
        have := hu _ hw h1 h2 hyx
        have e1 : M.cutAll y (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) =
            M.u (Fin.cons y fun l => min ((Fin.cons y z : Fin (k + 1) → ℝ) l) y) := by
          refine congrArg M.u (funext fun j => ?_)
          exact Fin.cases (min_eq_right hyx.le) (fun l => rfl) j
        have e2 : (fun l => min ((Fin.cons y z : Fin (k + 1) → ℝ) l) x) = Fin.cons y z := by
          funext l
          exact Fin.cases (min_eq_left hyx.le) (fun l => min_eq_left ((hz l).trans hyx.le)) l
        rw [e1]
        simp only [e2] at this
        exact this

/-! ### Special cases -/

/-- **Two bidders**: `v(x, y) = u(x, y)`. -/
theorem isReducedValue_two (M : SymmetricModel 0) :
    M.IsReducedValue fun x y => M.u (Fin.cons x fun _ => y) := by
  have hz : ∀ (y : ℝ) (z : Fin 0 → ℝ), (Fin.cons y z : Fin 1 → ℝ) = fun _ => y := fun y z => by
    funext i; refine Fin.cases rfl (fun l => l.elim0) i
  refine ⟨fun t s h => ?_, fun t ht t' ht' s hs s' hs' h1 h2 => ?_, ?_⟩
  · have hp : 0 < M.pairMass t s := h
    simp only [condVal, hz]
    rw [integral_const_mul, eq_div_iff hp.ne', pairMass]
    simp only [hz]
  · exact M.u_mono (cons_mem_cube.2 ⟨ht, mem_cube.2 fun _ => hs⟩)
      (cons_mem_cube.2 ⟨ht', mem_cube.2 fun _ => hs'⟩) (Fin.cons_le_cons.2 ⟨h1, fun _ => h2⟩)
  · refine Eq.trans (congrArg M.u (funext fun i => ?_)) M.u_zero
    refine Fin.cases ?_ (fun l => ?_) i <;> simp

/-- **Private values** (Krishna, p. 89): if `v_i(x) = x_i`, then `v(x, y) = x`. -/
theorem isReducedValue_private (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) :
    M.IsReducedValue fun x _ => x := by
  refine ⟨fun t s h => ?_, fun _ _ _ _ _ _ _ _ h _ => h, rfl⟩
  have hp : 0 < M.pairMass t s := h
  have : M.condVal M.u t s = M.condVal (fun _ => t) t s :=
    condVal_congr fun z _ hx => by rw [hu _ hx, Fin.cons_zero]
  rw [this, condVal, integral_const_mul]
  exact (mul_div_cancel_right₀ _ hp.ne').symm

end SymmetricModel

end Krishna.InterdependentValues
