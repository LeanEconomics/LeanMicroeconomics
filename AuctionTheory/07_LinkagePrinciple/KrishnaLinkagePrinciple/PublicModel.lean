/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.AllPayAuction

/-!
# The symmetric model with a public signal

Krishna, *Auction Theory*, §7.2 (p. 108). The seller observes a random variable `S`. The value of
bidder `i` is `u(S, X_i, X_{-i})`, and `(S, X₁, ..., X_N)` are affiliated with a joint density that
is symmetric in the signals of the bidders. The public signal is not exchangeable with them.

* `PublicModel k`: the model with `N = k + 2` bidders. `S` is real valued with values in `[0, ω_S]`.
* `PublicModel.states`: the realizations `s` with a positive density and finite expected values.
* `PublicModel.given s`: the symmetric model of Chapter 6 that the bidders face if `S = s` has
  been made public. All results of Chapter 6 apply to it, in particular its equilibria are
  equilibria of the auction with the public signal `s`.
* `PublicModel.IsHidden M`: `M` is the symmetric model without the public signal, where `S` has
  been integrated out.
* `equation_7_4`, `equation_7_5`, `equation_7_6`: `v(x, y)` and `v̂(s, x, y)`.
* `claim_7_publicValue_mono`, `claim_7_publicValue_zero`: `v̂` is nondecreasing in all three
  arguments, and `v̂(0, 0, 0) = 0`.

The value at the profile `x = 0` is a null event. In the model given `s` it is set to zero, so that
the normalization `v̂(s, 0, 0) = 0` of Chapter 6 holds; `v̂(s, x, y)` at positive signals is not
affected. The book has `v_i(0) = 0` only if the public signal is zero as well. It is important
that `v̂(s, x, x)` need not tend to `0` as `x → 0`; then condition (2) of Proposition 7.1 fails,
and the proofs in the next modules do not use it.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- **The symmetric model with a public signal** (Krishna, p. 108): the joint density `f(s, x)` of
`(S, X₁, ..., X_N)`, affiliated in all `N + 1` arguments and symmetric in `x`, and the values
`v_i = u(s, x_i, x_{-i})`, nondecreasing in all arguments and symmetric in `x_{-i}`. Expected values
are finite, before anything is known, given `S = s` and the own signal, and given the own signal. -/
structure PublicModel (k : ℕ) where
  ωS : EReal
  ω : EReal
  f : ℝ → (Fin (k + 2) → ℝ) → ℝ
  u : ℝ → (Fin (k + 2) → ℝ) → ℝ
  ω_pos : 0 < ω
  f_meas : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => f p.1 p.2
  f_nonneg : ∀ s x, 0 ≤ f s x
  f_one : ∫ p : ℝ × (Fin (k + 2) → ℝ), f p.1 p.2 = 1
  f_symm : ∀ s, SymmetricDensity (f s)
  f_aff : Affiliated fun p : ℝ × (Fin (k + 2) → ℝ) => f p.1 p.2
  f_zero : ∀ s x, ¬ (s ∈ closedSupport ωS ∧ x ∈ cube (k + 2) ω) → f s x = 0
  u_meas : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => u p.1 p.2
  u_symm : ∀ s, ∀ (σ : Equiv.Perm (Fin (k + 1))) x y,
    u s (Fin.cons x (y ∘ σ)) = u s (Fin.cons x y)
  u_mono : ∀ s ∈ closedSupport ωS, ∀ s' ∈ closedSupport ωS, ∀ x ∈ cube (k + 2) ω,
    ∀ x' ∈ cube (k + 2) ω, s ≤ s' → x ≤ x' → u s x ≤ u s' x'
  u_zero : u 0 (fun _ => 0) = 0
  u_int : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) => u p.1 p.2 * f p.1 p.2
  u_int_slice : ∀ s t, 0 < (∫ w : Fin (k + 1) → ℝ, f s (Fin.cons t w)) →
    Integrable fun w : Fin (k + 1) → ℝ => u s (Fin.cons t w) * f s (Fin.cons t w)

namespace PublicModel

variable {k : ℕ} (P : PublicModel k)

/-- The marginal density of the public signal. -/
noncomputable def stateDensity (s : ℝ) : ℝ := ∫ x, P.f s x

/-- The realizations of the public signal with positive density and finite expected values. Almost
every realization belongs to this set (`ae_states`). -/
def states : Set ℝ := {s | 0 < P.stateDensity s ∧ Integrable fun x => P.u s x * P.f s x}

variable {P}

theorem f_int {s : ℝ} (hs : s ∈ P.states) : Integrable (P.f s) := by
  by_contra h
  exact absurd (integral_undef h) (ne_of_gt hs.1)

theorem states_subset : P.states ⊆ closedSupport P.ωS := fun s hs => by
  by_contra h
  refine absurd hs.1 (not_lt.2 (le_of_eq ?_))
  exact integral_eq_zero_of_ae (.of_forall fun x => P.f_zero s x fun h' => h h'.1)

theorem u_nonneg {s : ℝ} (hs : s ∈ closedSupport P.ωS) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ cube (k + 2) P.ω) : 0 ≤ P.u s x := by
  have h0 : (0 : ℝ) ∈ closedSupport P.ω := ⟨le_rfl, by exact_mod_cast P.ω_pos.le⟩
  have h1 : (0 : ℝ) ∈ closedSupport P.ωS := mem_closed_of_le le_rfl hs.1 hs
  rw [← P.u_zero]
  exact P.u_mono 0 h1 s hs _ (mem_cube.2 fun _ => h0) x hx hs.1 fun i => (mem_cube.1 hx i).1

theorem uf_nonneg (s : ℝ) (x : Fin (k + 2) → ℝ) : 0 ≤ P.u s x * P.f s x := by
  by_cases h : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
  · exact mul_nonneg (u_nonneg h.1 h.2) (P.f_nonneg s x)
  · rw [P.f_zero s x h, mul_zero]

theorem integrable_f : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) => P.f p.1 p.2 := by
  by_contra h
  have := P.f_one
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- Outside of `states` the density of the public signal and the bidders' signals is zero, up to a
null set. -/
theorem ae_states : ∀ᵐ s, s ∉ P.states → ∀ᵐ x, P.f s x = 0 := by
  have h1 := (integrable_f (P := P)).prod_right_ae
  have h2 := P.u_int.prod_right_ae
  filter_upwards [h1, h2] with s h1 h2 hs
  have h3 : ¬ 0 < P.stateDensity s := fun h => hs ⟨h, h2⟩
  have h4 : P.stateDensity s = 0 :=
    le_antisymm (not_lt.1 h3) (integral_nonneg fun x => P.f_nonneg s x)
  exact (integral_eq_zero_iff_of_nonneg (fun x => P.f_nonneg s x) h1).1 h4

theorem measurable_stateDensity : Measurable P.stateDensity :=
  (P.f_meas.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurableSet_states : MeasurableSet P.states := by
  have hm : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.u p.1 p.2 * P.f p.1 p.2 :=
    P.u_meas.mul P.f_meas
  exact (measurableSet_lt measurable_const measurable_stateDensity).inter
    (measurableSet_integrable hm.stronglyMeasurable)

/-- The value of the first bidder given the public signal, set to zero at the profile `0`. -/
noncomputable def givenValue (P : PublicModel k) (s : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  ({fun _ => 0}ᶜ : Set (Fin (k + 2) → ℝ)).indicator (P.u s) x

theorem givenValue_of_ne {s : ℝ} {x : Fin (k + 2) → ℝ} (h : x ≠ fun _ => 0) :
    P.givenValue s x = P.u s x := Set.indicator_of_mem h _

theorem givenValue_zero (s : ℝ) : P.givenValue s (fun _ => 0) = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_singleton _)) _

theorem cons_ne_zero_ae (t : ℝ) :
    ∀ᵐ w : Fin (k + 1) → ℝ, (Fin.cons t w : Fin (k + 2) → ℝ) ≠ fun _ => 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (measure_singleton (μ := volume) (fun _ : Fin (k + 1) => (0 : ℝ)))] with w hw h
  exact hw (funext fun j => by simpa using congrFun h j.succ)

/-- **The model given `S = s`** (Krishna, p. 108): the bidders know the public signal `s`, and their
signals have the conditional density `f(s, ·) / f_S(s)`. -/
noncomputable def given (P : PublicModel k) (s : ℝ) (hs : s ∈ P.states) : SymmetricModel k where
  ω := P.ω
  f x := P.f s x / P.stateDensity s
  u := P.givenValue s
  ω_pos := P.ω_pos
  f_meas := (P.f_meas.comp measurable_prodMk_left).div_const _
  f_nonneg x := div_nonneg (P.f_nonneg s x) hs.1.le
  f_one := by rw [integral_div]; exact div_self hs.1.ne'
  f_symm σ x := congrArg (· / P.stateDensity s) (P.f_symm s σ x)
  f_aff x y := by
    have h := P.f_aff (s, x) (s, y)
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] at h
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right h (mul_self_nonneg _)
  f_zero x hx := by rw [P.f_zero s x fun h => hx h.2, zero_div]
  u_meas := (P.u_meas.comp measurable_prodMk_left).indicator (measurableSet_singleton _).compl
  u_symm σ x y := by
    by_cases h : (Fin.cons x y : Fin (k + 2) → ℝ) = fun _ => 0
    · have h0 : x = 0 := by simpa using congrFun h 0
      have hy : y = fun _ => 0 := funext fun j => by simpa using congrFun h j.succ
      subst h0; subst hy; rfl
    · have h' : (Fin.cons x (y ∘ σ) : Fin (k + 2) → ℝ) ≠ fun _ => 0 := fun h' => h (by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using congrFun h' 0
        · simpa using congrFun h' (σ.symm j).succ)
      rw [givenValue_of_ne h, givenValue_of_ne h', P.u_symm]
  u_mono x hx y hy hxy := by
    have hsc := states_subset hs
    by_cases h : x = fun _ => 0
    · rw [h, givenValue_zero]
      by_cases h' : y = fun _ => 0
      · rw [h', givenValue_zero]
      · rw [givenValue_of_ne h']; exact u_nonneg hsc hy
    · have h' : y ≠ fun _ => 0 := fun h' => h (funext fun j =>
        le_antisymm ((hxy j).trans_eq (congrFun h' j)) (mem_cube.1 hx j).1)
      rw [givenValue_of_ne h, givenValue_of_ne h']
      exact P.u_mono s hsc s hsc x hx y hy le_rfl hxy
  u_zero := givenValue_zero s
  u_int := by
    refine (hs.2.div_const (P.stateDensity s)).congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := volume) (fun _ : Fin (k + 2) => (0 : ℝ)))] with x hx
    rw [givenValue_of_ne hx, mul_div_assoc]
  u_int_slice t ht := by
    rw [integral_div] at ht
    have h := P.u_int_slice s t ((div_pos_iff_of_pos_right hs.1).1 ht)
    refine (h.div_const (P.stateDensity s)).congr ?_
    filter_upwards [cons_ne_zero_ae t] with w hw
    rw [givenValue_of_ne hw, mul_div_assoc]

/-- **The model without public information** (Krishna, p. 108, before (7.4)): `M` is the symmetric
model in which the public signal has been integrated out. The signals of the bidders have the
marginal density `f̄(x) = ∫ f(s, x) ds`, and the value of the first bidder given all signals is
`E[u(S, x) | X = x]`. As in `given`, nothing is required at the null profile `x = 0`. The field
`off` chooses the version of the joint density that is zero at impossible public signals; by
`ae_states` it is no restriction on the joint law. -/
structure IsHidden (P : PublicModel k) (M : SymmetricModel k) : Prop where
  ω_eq : M.ω = P.ω
  int : ∀ x, Integrable fun s => P.f s x
  int_u : ∀ x, x ≠ (fun _ => 0) → Integrable fun s => P.u s x * P.f s x
  off : ∀ᵐ s, s ∉ P.states → ∀ x, P.f s x = 0
  density : ∀ x, M.f x = ∫ s, P.f s x
  value : ∀ x, x ≠ (fun _ => 0) → M.u x * M.f x = ∫ s, P.u s x * P.f s x

/-! ### The value functions `v` and `v̂` -/

/-- The profile with `X₁ = x`, `Y₁ = y` and the remaining signals `z`. -/
def profile (x y : ℝ) (z : Fin k → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)

theorem measurable_profile : Measurable fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
    profile q.1.1 q.1.2 q.2 :=
  (measurable_fin_cons (k + 1)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

theorem measurable_profile_slice (x y : ℝ) : Measurable fun z : Fin k → ℝ => profile x y z :=
  (measurable_profile (k := k)).comp (measurable_prodMk_left (x := ((x, y) : ℝ × ℝ)))

theorem profile_mono {x x' y y' : ℝ} {z z' : Fin k → ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (hz : z ≤ z') : profile x y z ≤ profile x' y' z' :=
  SymmetricModel.cons_cons_mono hx hy hz

theorem profile_ne_zero {x y : ℝ} (h : ¬ (x = 0 ∧ y = 0)) (z : Fin k → ℝ) :
    profile x y z ≠ fun _ => 0 := fun h' =>
  h ⟨by simpa [profile] using congrFun h' 0, by simpa [profile] using congrFun h' 1⟩

/-- The joint density of `(S, X₁, Y₁)` at `(s, x, y)`, up to the factor `N - 1`. -/
noncomputable def publicMass (P : PublicModel k) (s x y : ℝ) : ℝ :=
  ∫ z in Set.Iic (fun _ : Fin k => y), P.f s (profile x y z)

/-- **`v̂(s, x, y) = E[V₁ | S = s, X₁ = x, Y₁ = y]`** (Krishna, equation (7.5), p. 108), through the
joint density. -/
noncomputable def publicValue (P : PublicModel k) (s x y : ℝ) : ℝ :=
  (∫ z in Set.Iic (fun _ : Fin k => y), P.u s (profile x y z) * P.f s (profile x y z)) /
    P.publicMass s x y

theorem publicMass_nonneg (s x y : ℝ) : 0 ≤ P.publicMass s x y :=
  integral_nonneg fun _ => P.f_nonneg _ _

theorem pairMass_given {s : ℝ} (hs : s ∈ P.states) (x y : ℝ) :
    (P.given s hs).pairMass x y = P.publicMass s x y / P.stateDensity s := by
  rw [publicMass, ← integral_div]; rfl

theorem mem_pairs_given {s : ℝ} (hs : s ∈ P.states) {x y : ℝ} :
    (x, y) ∈ (P.given s hs).pairs ↔ 0 < P.publicMass s x y := by
  change 0 < (P.given s hs).pairMass x y ↔ _
  rw [pairMass_given hs, div_pos_iff_of_pos_right hs.1]

/-- **Equation (7.5)** (Krishna, p. 108): `v̂(s, ·, ·)` is the function `v` of Chapter 6 for the
model given `S = s`, at all pairs of signals that are possible given `s`, except `(0, 0)`. -/
theorem equation_7_5 {s : ℝ} (hs : s ∈ P.states) {v : ℝ → ℝ → ℝ}
    (hv : (P.given s hs).IsReducedValue v) {x y : ℝ} (h : 0 < P.publicMass s x y)
    (h0 : ¬ (x = 0 ∧ y = 0)) : v x y = P.publicValue s x y := by
  rw [hv.eq_condVal x y ((mem_pairs_given hs).2 h), SymmetricModel.condVal, pairMass_given hs,
    publicValue]
  have e : ∫ z in Set.Iic (fun _ : Fin k => y),
      (P.given s hs).u (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) *
        (P.given s hs).f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) =
      (∫ z in Set.Iic (fun _ : Fin k => y), P.u s (profile x y z) * P.f s (profile x y z)) /
        P.stateDensity s := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun z => ?_)
    change P.givenValue s (profile x y z) * (P.f s (profile x y z) / P.stateDensity s) = _
    rw [givenValue_of_ne (profile_ne_zero h0 z)]
    exact (mul_div_assoc _ _ _).symm
  rw [e, div_div_div_cancel_right₀ hs.1.ne']

theorem profile_mem_cube {x y : ℝ} {z : Fin k → ℝ} : profile x y z ∈ cube (k + 2) P.ω ↔
    x ∈ closedSupport P.ω ∧ y ∈ closedSupport P.ω ∧ z ∈ cube k P.ω := by
  rw [profile, cons_mem_cube, cons_mem_cube]

theorem integrableOn_of_mass {s x y : ℝ} (h : 0 < P.publicMass s x y) :
    IntegrableOn (fun z : Fin k → ℝ => P.f s (profile x y z)) (Set.Iic fun _ => y) := by
  by_contra hi
  exact absurd (integral_undef hi) (ne_of_gt h)

theorem integrableOn_value {s x y : ℝ} (h : 0 < P.publicMass s x y) :
    IntegrableOn (fun z : Fin k → ℝ => P.u s (profile x y z) * P.f s (profile x y z))
      (Set.Iic fun _ => y) := by
  have hm : Measurable fun z : Fin k → ℝ => (s, profile x y z) :=
    measurable_const.prodMk (measurable_profile_slice x y)
  refine ((integrableOn_of_mass h).const_mul (P.u s (profile x y fun _ => y))).mono'
    ((P.u_meas.comp hm).mul (P.f_meas.comp hm)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (uf_nonneg _ _)]
  by_cases hc : s ∈ closedSupport P.ωS ∧ profile x y z ∈ cube (k + 2) P.ω
  · obtain ⟨h1, h2, h3⟩ := profile_mem_cube.1 hc.2
    refine mul_le_mul_of_nonneg_right ?_ (P.f_nonneg _ _)
    exact P.u_mono s hc.1 s hc.1 _ hc.2 _
      (profile_mem_cube.2 ⟨h1, h2, mem_cube.2 fun _ => h2⟩) le_rfl
      (profile_mono le_rfl le_rfl hz)
  · simp only [P.f_zero _ _ hc, mul_zero, le_refl]

/-- **"Because of affiliation, `v̂` is an increasing function of its arguments"** (Krishna, p. 108):
`v̂` is nondecreasing in all three arguments jointly, at the points where the joint density of
`(S, X₁, Y₁)` is positive. -/
theorem claim_7_publicValue_mono {s s' x x' y y' : ℝ} (h : 0 < P.publicMass s x y)
    (h' : 0 < P.publicMass s' x' y') (hs : s ≤ s') (hx : x ≤ x') (hy : y ≤ y') :
    P.publicValue s x y ≤ P.publicValue s' x' y' := by
  set c : (ℝ × ℝ × ℝ) × (Fin k → ℝ) → ℝ × (Fin (k + 2) → ℝ) :=
    fun q => (q.1.1, profile q.1.2.1 q.1.2.2 q.2) with hcdef
  have hc : Measurable c := (measurable_fst.comp measurable_fst).prodMk
    (measurable_profile.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  have hS : IsSublattice (closedSupport P.ωS ×ˢ cube (k + 2) P.ω) :=
    ⟨fun p hp q hq => ⟨LinearOrder.supClosed _ hp.1 hq.1,
        (isSublattice_cube _ _).supClosed hp.2 hq.2⟩,
      fun p hp q hq => ⟨LinearOrder.infClosed _ hp.1 hq.1,
        (isSublattice_cube _ _).infClosed hp.2 hq.2⟩⟩
  have hD : IsSublattice (c ⁻¹' (closedSupport P.ωS ×ˢ cube (k + 2) P.ω)) :=
    ⟨fun p hp q hq => by
      rw [Set.mem_preimage, hsup]; exact hS.supClosed hp hq,
    fun p hp q hq => by
      rw [Set.mem_preimage, hinf]; exact hS.infClosed hp hq⟩
  exact condMeanOn_mono (f := fun q => P.f (c q).1 (c q).2) (γ := fun q => P.u (c q).1 (c q).2)
    (affiliatedLaw_volume_pi (Fin k)) (P.f_aff.comp hsup hinf) (P.f_meas.comp hc)
    (fun _ => P.f_nonneg _ _) hD
    (hc ((measurableSet_closedSupport _).prod (measurableSet_cube _ _)))
    (fun p hp => P.f_zero _ _ hp)
    (fun p hp q hq hpq => P.u_mono _ hp.1 _ hq.1 _ hp.2 _ hq.2 hpq.1.1
      (profile_mono hpq.1.2.1 hpq.1.2.2 hpq.2))
    (P.u_meas.comp hc) (show ((s, x, y) : ℝ × ℝ × ℝ) ≤ (s', x', y') from ⟨hs, hx, hy⟩)
    measurableSet_Iic measurableSet_Iic (strongSetLE_Iic fun _ => hy) (integrableOn_value h)
    (integrableOn_value h') h h'

/-- **`v̂(0, 0, 0) = 0`** (Krishna, p. 108). -/
theorem claim_7_publicValue_zero : P.publicValue 0 0 0 = 0 := by
  have : ∫ z in Set.Iic (fun _ : Fin k => (0 : ℝ)),
      P.u 0 (profile 0 0 z) * P.f 0 (profile 0 0 z) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    by_cases hc : (0 : ℝ) ∈ closedSupport P.ωS ∧ profile 0 0 z ∈ cube (k + 2) P.ω
    · have hz0 : z = fun _ => 0 := funext fun j =>
        le_antisymm (hz j) (mem_cube.1 (profile_mem_cube.1 hc.2).2.2 j).1
      have : profile 0 0 z = fun _ => 0 := by
        rw [hz0]; funext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [profile]
      rw [this, P.u_zero, zero_mul]
    · rw [P.f_zero _ _ hc, mul_zero]
  rw [publicValue, this, zero_div]

namespace IsHidden

variable {M : SymmetricModel k}

/-- The joint density of the public signal and the lower signals, given `X₁ = x` and `Y₁ = y`, is
integrable at the possible pairs. -/
theorem integrable_joint (h : P.IsHidden M) {x y : ℝ} (hp : (x, y) ∈ M.pairs) :
    Integrable (fun p : ℝ × (Fin k → ℝ) => P.f p.1 (profile x y p.2))
      (volume.prod (volume.restrict (Set.Iic fun _ => y))) ∧
    (¬ (x = 0 ∧ y = 0) →
      Integrable (fun p : ℝ × (Fin k → ℝ) => P.u p.1 (profile x y p.2) * P.f p.1 (profile x y p.2))
        (volume.prod (volume.restrict (Set.Iic fun _ => y)))) := by
  have hm : Measurable fun p : ℝ × (Fin k → ℝ) => (p.1, profile x y p.2) :=
    measurable_fst.prodMk ((measurable_profile_slice x y).comp measurable_snd)
  constructor
  · refine (integrable_prod_iff' (P.f_meas.comp hm).aestronglyMeasurable).2
      ⟨.of_forall fun z => h.int (profile x y z), ?_⟩
    refine (SymmetricModel.finiteAt_of_mem_pairs hp).congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply, Real.norm_of_nonneg (P.f_nonneg _ _)]
    exact h.density _
  · intro h0
    refine (integrable_prod_iff' ((P.u_meas.mul P.f_meas).comp hm).aestronglyMeasurable).2
      ⟨.of_forall fun z => h.int_u _ (profile_ne_zero h0 z), ?_⟩
    refine (M.isValueLike_u.integrableOn hp).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply, Function.comp_apply, Real.norm_of_nonneg (uf_nonneg _ _)]
    exact h.value _ (profile_ne_zero h0 z)

/-- The joint density of `(X₁, Y₁)` is the integral over the public signal. -/
theorem pairMass_eq (h : P.IsHidden M) {x y : ℝ} (hp : (x, y) ∈ M.pairs) :
    M.pairMass x y = ∫ s, P.publicMass s x y := by
  unfold SymmetricModel.pairMass publicMass
  rw [integral_integral_swap (h.integrable_joint hp).1]
  exact integral_congr_ae (.of_forall fun z => h.density _)

/-- **Equation (7.4)** (Krishna, p. 108): `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` is the ratio of
integrals over the public signal and the remaining signals: the public information has been
integrated out. -/
theorem equation_7_4 (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {x y : ℝ}
    (hp : (x, y) ∈ M.pairs) (h0 : ¬ (x = 0 ∧ y = 0)) :
    v x y = (∫ s, ∫ z in Set.Iic (fun _ : Fin k => y),
      P.u s (profile x y z) * P.f s (profile x y z)) / ∫ s, P.publicMass s x y := by
  rw [hv.eq_condVal x y hp, SymmetricModel.condVal, h.pairMass_eq hp,
    integral_integral_swap ((h.integrable_joint hp).2 h0)]
  congr 1
  exact integral_congr_ae (.of_forall fun z => h.value _ (profile_ne_zero h0 z))

/-- `v̂(s, x, y)` times the density of `(S, X₁, Y₁)` is the integral of the values. -/
theorem publicValue_mul (h : P.IsHidden M) {x y : ℝ} (hp : (x, y) ∈ M.pairs) :
    ∀ᵐ s, P.publicValue s x y * P.publicMass s x y = ∫ z in Set.Iic (fun _ : Fin k => y),
      P.u s (profile x y z) * P.f s (profile x y z) := by
  filter_upwards [(h.integrable_joint hp).1.prod_right_ae] with s hs
  rcases (publicMass_nonneg (P := P) s x y).eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun z => P.f_nonneg _ _) hs).1 h1.symm
    refine (integral_eq_zero_of_ae (h2.mono fun z hz => ?_)).symm
    have hz' : P.f s (profile x y z) = 0 := hz
    simp only [hz', mul_zero, Pi.zero_apply]
  · rw [publicValue, div_mul_cancel₀ _ h1.ne']

/-- **Equation (7.6)** (Krishna, p. 108): `v(x, y) = E[v̂(S, X₁, Y₁) | X₁ = x, Y₁ = y]`. -/
theorem equation_7_6 (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {x y : ℝ}
    (hp : (x, y) ∈ M.pairs) (h0 : ¬ (x = 0 ∧ y = 0)) :
    v x y = (∫ s, P.publicValue s x y * P.publicMass s x y) / ∫ s, P.publicMass s x y := by
  rw [h.equation_7_4 hv hp h0, integral_congr_ae (h.publicValue_mul hp)]

end IsHidden

end PublicModel

end Krishna.LinkagePrinciple
