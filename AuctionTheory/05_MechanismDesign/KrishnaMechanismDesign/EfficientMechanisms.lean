/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.ExpectedRevenue

/-!
# Efficient mechanisms: VCG

Krishna, *Auction Theory*, §5.3 and §5.3.1 (pp. 75-76).

The setup is slightly more general than in the text: the feasible allocations are an arbitrary set
`A` of vectors with entries in `[-1, 1]`, so that the results apply to the sale of an object
(`saleAlloc`), to bilateral trade (§5.3.3) and to the problems at the end of the chapter.

* `IsEfficientRule E A Q`: (5.19). `welfare`, `welfareOthers`: (5.20), (5.21). `expWelfare E Q i z`:
  `E[W(z, X_{-i})]`.
* `vcg E Q`: the VCG mechanism, (5.22). `vcgAt s Q` is the version in which the lowest type `α_i` is
  replaced by a type `s_i`.
* `vcgAt_dominant`: truth-telling is weakly dominant; `vcg_payoff`, `vcg_isIC`, `vcg_isIR`,
  `vcg_convex_monotone`: the properties of `U_i^V`.
* `efficient_payoff_eq`: in every efficient and incentive compatible mechanism
  `U_i(x) = U_i(s) + E[W(x, X_{-i})] - E[W(s, X_{-i})]`, however ties are broken.
* `proposition_5_5`: VCG maximises the expected payments.

The means of the values are assumed to be finite.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι]

/-! ### Efficient allocation rules -/

/-- The feasible quantities are bounded by `1` in absolute value. -/
def BoundedAlloc (A : Set (ι → ℝ)) : Prop := ∀ a ∈ A, ∀ i, |a i| ≤ 1

/-- The feasible quantities are nonnegative. -/
def NonnegAlloc (A : Set (ι → ℝ)) : Prop := ∀ a ∈ A, ∀ i, 0 ≤ a i

theorem saleAlloc_bounded : BoundedAlloc (saleAlloc ι) := fun a ha i => by
  rw [abs_of_nonneg (ha.1 i)]; exact saleAlloc_le_one ha i

theorem saleAlloc_nonneg : NonnegAlloc (saleAlloc ι) := fun _ ha => ha.1

/-- **(5.20)** (Krishna, p. 75): social welfare `W(x) = ∑ Q_j(x) x_j`. -/
def welfare (Q : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ j, Q x j * x j

/-- **(5.19)** (Krishna, p. 75): an allocation rule is efficient if at every profile of values it
maximises social welfare over the feasible allocations. -/
structure IsEfficientRule (E : Env ι) (A : Set (ι → ℝ)) (Q : (ι → ℝ) → ι → ℝ) : Prop where
  meas : ∀ i, Measurable fun x => Q x i
  mem : ∀ x, E.IsProfile x → Q x ∈ A
  opt : ∀ x, E.IsProfile x → ∀ a ∈ A, ∑ j, a j * x j ≤ welfare Q x

variable [DecidableEq ι]

/-- **(5.21)** (Krishna, p. 75): the welfare of the agents other than `i`,
`W_{-i}(x) = ∑_{j ≠ i} Q_j(x) x_j`. -/
def welfareOthers (Q : (ι → ℝ) → ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, Q x j * x j

theorem welfare_eq_add (Q : (ι → ℝ) → ι → ℝ) (i : ι) (x : ι → ℝ) :
    welfare Q x = Q x i * x i + welfareOthers Q i x :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

/-- The expected welfare `E[W(z, X_{-i})]` when agent `i` has the value `z`. -/
noncomputable def expWelfare (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  ∫ y, welfare Q (Function.update y i z) ∂E.prior

variable {E : Env ι} {A : Set (ι → ℝ)} {Q Q' : (ι → ℝ) → ι → ℝ}

omit [DecidableEq ι] in
/-- All efficient rules have the same welfare. -/
theorem welfare_congr (hQ : IsEfficientRule E A Q) (hQ' : IsEfficientRule E A Q') {x : ι → ℝ}
    (hx : E.IsProfile x) : welfare Q x = welfare Q' x :=
  le_antisymm (hQ'.opt x hx _ (hQ.mem x hx)) (hQ.opt x hx _ (hQ'.mem x hx))

theorem expWelfare_congr (hQ : IsEfficientRule E A Q) (hQ' : IsEfficientRule E A Q') {i : ι}
    {z : ℝ} (hz : z ∈ E.X i) : expWelfare E Q i z = expWelfare E Q' i z :=
  integral_congr_ae ((E.ae_isProfile_update hz).mono fun _ hy => welfare_congr hQ hQ' hy)

/-- The welfare that the allocation at the report `z` has at the value `x`. -/
theorem sum_update_eq (Q : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    ∑ j, Q (Function.update y i z) j * Function.update y i x j =
      Q (Function.update y i z) i * x + welfareOthers Q i (Function.update y i z) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, welfareOthers]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `Q_i(z, y_{-i})` is a slope of the welfare in agent `i`'s value at `z`. -/
theorem IsEfficientRule.slope (hQ : IsEfficientRule E A Q) {y : ι → ℝ} (hy : E.IsProfile y) {i : ι}
    {x z : ℝ} (hx : x ∈ E.X i) (hz : z ∈ E.X i) :
    welfare Q (Function.update y i z) + Q (Function.update y i z) i * (x - z) ≤
      welfare Q (Function.update y i x) := by
  have h := hQ.opt _ (Env.isProfile_update hy hx) _ (hQ.mem _ (Env.isProfile_update hy hz))
  rw [sum_update_eq] at h
  rw [welfare_eq_add Q i, Function.update_self]
  linarith

/-! ### Integrability -/

theorem integrable_update_eval (hE : E.FiniteMeans) (i : ι) (z : ℝ) (j : ι) :
    Integrable (fun y : ι → ℝ => Function.update y i z j) E.prior := by
  have := E.isProbabilityMeasure_prior
  by_cases h : j = i
  · subst h; simp
  · simpa only [Function.update_of_ne h] using Env.integrable_eval hE j

omit [Fintype ι] in
theorem measurable_update_const (i : ι) (z : ℝ) :
    Measurable fun y : ι → ℝ => Function.update y i z := measurable_update_left

/-- A bounded allocation times a value is integrable, also when agent `i`'s value is fixed. -/
theorem integrable_alloc_mul_update (hE : E.FiniteMeans) (hm : ∀ i, Measurable fun x => Q x i)
    (hb : ∀ x, E.IsProfile x → ∀ i, |Q x i| ≤ 1) {i : ι} {z : ℝ} (hz : z ∈ E.X i) (j : ι) (t : ℝ) :
    Integrable (fun y => Q (Function.update y i z) j * Function.update y i t j) E.prior := by
  refine (integrable_update_eval hE i t j).bdd_mul (c := 1)
    ((hm j).comp (measurable_update_const i z)).aestronglyMeasurable ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy using hb _ hy j

omit [DecidableEq ι] in
theorem integrable_alloc_mul (hE : E.FiniteMeans)
    (hm : ∀ i, AEStronglyMeasurable (fun x => Q x i) E.prior)
    (hb : ∀ x, E.IsProfile x → ∀ i, |Q x i| ≤ 1) (j : ι) :
    Integrable (fun x : ι → ℝ => Q x j * x j) E.prior := by
  refine (Env.integrable_eval hE j).bdd_mul (c := 1) (hm j) ?_
  filter_upwards [E.ae_isProfile] with y hy using hb _ hy j

omit [DecidableEq ι] in
theorem IsEfficientRule.bdd (hQ : IsEfficientRule E A Q) (hA : BoundedAlloc A) :
    ∀ x, E.IsProfile x → ∀ i, |Q x i| ≤ 1 := fun x hx i => hA _ (hQ.mem x hx) i

theorem integrable_welfare_update (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {i : ι} {z : ℝ} (hz : z ∈ E.X i) :
    Integrable (fun y => welfare Q (Function.update y i z)) E.prior :=
  integrable_finsetSum _ fun j _ => integrable_alloc_mul_update hE hQ.meas (hQ.bdd hA) hz j z

omit [DecidableEq ι] in
theorem integrable_welfare (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) : Integrable (welfare Q) E.prior :=
  integrable_finsetSum _ fun j _ => integrable_alloc_mul hE
    (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) j

theorem integrable_welfareOthers_update (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {i : ι} {z : ℝ} (hz : z ∈ E.X i) :
    Integrable (fun y => welfareOthers Q i (Function.update y i z)) E.prior :=
  integrable_finsetSum _ fun j _ => integrable_alloc_mul_update hE hQ.meas (hQ.bdd hA) hz j z

theorem integrable_alloc_update (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : Integrable (fun y => Q (Function.update y i z) i) E.prior := by
  have := E.isProbabilityMeasure_prior
  refine Integrable.of_bound (C := 1)
    ((hQ.meas i).comp (measurable_update_const i z)).aestronglyMeasurable ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy using hQ.bdd hA _ hy i

/-- The expected welfare is an integrable function of agent `i`'s value, and its mean is the
expected welfare. -/
theorem integrable_expWelfare (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) :
    Integrable (expWelfare E Q i) (E.μ i) ∧
      ∫ x, welfare Q x ∂E.prior = ∫ z, expWelfare E Q i z ∂(E.μ i) :=
  E.integral_update i (integrable_welfare hE hA hQ)

/-- `E[W(z, X_{-i})]` splits into agent `i`'s part and that of the others. -/
theorem expWelfare_split (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {i : ι} {z : ℝ} (hz : z ∈ E.X i) : expWelfare E Q i z =
      (DirectMechanism.mk Q 0).q E i z * z +
        ∫ y, welfareOthers Q i (Function.update y i z) ∂E.prior := by
  have h : ∀ y, welfare Q (Function.update y i z) = Q (Function.update y i z) i * z +
      welfareOthers Q i (Function.update y i z) := fun y => by
    rw [welfare_eq_add Q i, Function.update_self]
  simp only [expWelfare, h]
  rw [integral_add ((integrable_alloc_update hA hQ hz).mul_const z)
    (integrable_welfareOthers_update hE hA hQ hz), integral_mul_const]
  rfl

/-! ### The VCG mechanism -/

/-- The VCG mechanism with base types `s_i`: agent `i` pays the difference between the welfare when
his value is `s_i` and the welfare of the others at the reports. -/
def vcgAt (s : ι → ℝ) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  Q := Q
  M x i := welfare Q (Function.update x i (s i)) - welfareOthers Q i x

/-- **(5.22)** (Krishna, p. 75): the VCG mechanism, `M_i^V(x) = W(α_i, x_{-i}) - W_{-i}(x)`. -/
def vcg (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι := vcgAt E.lo Q

theorem equation_5_22 (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι) :
    (vcg E Q).M x i = welfare Q (Function.update x i (E.lo i)) - welfareOthers Q i x := rfl

/-- **p. 76** (Krishna): the payoff from the report `z` at the value `x` in the VCG mechanism is
`∑ Q_j(z, x_{-i}) x_j - W(s_i, x_{-i})`. -/
theorem vcgAt_payoff_report (s : ι → ℝ) (Q : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    (vcgAt s Q).Q (Function.update y i z) i * x - (vcgAt s Q).M (Function.update y i z) i =
      ∑ j, Q (Function.update y i z) j * Function.update y i x j -
        welfare Q (Function.update y i (s i)) := by
  rw [sum_update_eq]
  simp only [vcgAt, Function.update_idem]
  ring

/-- **p. 76** (Krishna): truth-telling is a weakly dominant strategy in the VCG mechanism: whatever
the others report, no report gives a higher payoff than the truth. The payoff at the truth is
`W(x) - W(α_i, x_{-i})`. -/
theorem vcgAt_dominant (hQ : IsEfficientRule E A Q) (s : ι → ℝ) {y : ι → ℝ} (hy : E.IsProfile y)
    {i : ι} {x z : ℝ} (hx : x ∈ E.X i) (hz : z ∈ E.X i) :
    (vcgAt s Q).Q (Function.update y i z) i * x - (vcgAt s Q).M (Function.update y i z) i ≤
        (vcgAt s Q).Q (Function.update y i x) i * x - (vcgAt s Q).M (Function.update y i x) i ∧
      (vcgAt s Q).Q (Function.update y i x) i * x - (vcgAt s Q).M (Function.update y i x) i =
        welfare Q (Function.update y i x) - welfare Q (Function.update y i (s i)) := by
  rw [vcgAt_payoff_report, vcgAt_payoff_report]
  exact ⟨sub_le_sub_right (hQ.opt _ (Env.isProfile_update hy hx) _
    (hQ.mem _ (Env.isProfile_update hy hz))) _, rfl⟩

theorem vcgAt_isRegular (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) : (vcgAt s Q).IsRegular E := by
  refine ⟨fun i z hz => integrable_alloc_update hA hQ hz, fun i z hz => ?_⟩
  simp only [vcgAt, Function.update_idem]
  exact (integrable_welfare_update hE hA hQ (hs i)).sub
    (integrable_welfareOthers_update hE hA hQ hz)

/-- **p. 76** (Krishna): the VCG mechanism is incentive compatible. -/
theorem vcgAt_isIC (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) : (vcgAt s Q).IsIC E := by
  intro i x hx z hz
  have hreg := vcgAt_isRegular hE hA hQ hs
  refine integral_mono_ae (((hreg.allocInt i z hz).mul_const x).sub (hreg.payInt i z hz))
    (((hreg.allocInt i x hx).mul_const x).sub (hreg.payInt i x hx)) ?_
  filter_upwards [E.ae_isProfile] with y hy using (vcgAt_dominant hQ s hy hx hz).1

/-- **p. 76** (Krishna): `U_i^V(x_i) = E[W(x_i, X_{-i}) - W(α_i, X_{-i})]`. -/
theorem vcgAt_payoff (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) {i : ι} {x : ℝ} (hx : x ∈ E.X i) :
    (vcgAt s Q).payoff E i x = expWelfare E Q i x - expWelfare E Q i (s i) := by
  rw [expWelfare, expWelfare, ← integral_sub (integrable_welfare_update hE hA hQ hx)
    (integrable_welfare_update hE hA hQ (hs i))]
  refine integral_congr_ae (E.ae_isProfile.mono fun y hy => ?_)
  exact (vcgAt_dominant hQ s hy hx hx).2

/-- If agent `i` never gets a negative quantity, `E[W(z, X_{-i})]` is nondecreasing in `z`. -/
theorem expWelfare_monotoneOn (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hN : NonnegAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) : MonotoneOn (expWelfare E Q i) (E.X i) := by
  intro z hz x hx hzx
  refine integral_mono_ae (integrable_welfare_update hE hA hQ hz)
    (integrable_welfare_update hE hA hQ hx) ?_
  filter_upwards [E.ae_isProfile] with y hy
  have h1 := hQ.slope hy hx hz
  have h2 := mul_nonneg (hN _ (hQ.mem _ (Env.isProfile_update hy hz)) i) (sub_nonneg.2 hzx)
  linarith

/-- **p. 76** (Krishna): `U_i^V` is convex and nondecreasing, and `U_i^V(α_i) = 0`. That it is
nondecreasing uses that the quantities are nonnegative; the values may be negative. -/
theorem vcg_convex_monotone (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hN : NonnegAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) :
    ConvexOn ℝ (E.X i) ((vcg E Q).payoff E i) ∧ MonotoneOn ((vcg E Q).payoff E i) (E.X i) ∧
      (vcg E Q).payoff E i (E.lo i) = 0 := by
  have hs : E.IsProfile E.lo := E.lo_mem
  refine ⟨(vcgAt_isIC hE hA hQ hs).convexOn_payoff (vcgAt_isRegular hE hA hQ hs) i,
    fun z hz x hx hzx => ?_, ?_⟩
  · rw [vcg, vcgAt_payoff hE hA hQ hs hz, vcgAt_payoff hE hA hQ hs hx]
    exact sub_le_sub_right (expWelfare_monotoneOn hE hA hN hQ i hz hx hzx) _
  · rw [vcg, vcgAt_payoff hE hA hQ hs (E.lo_mem i), sub_self]

/-- **p. 76** (Krishna): the VCG mechanism is incentive compatible and individually rational. -/
theorem claim_5_vcg (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hN : NonnegAlloc A)
    (hQ : IsEfficientRule E A Q) :
    (vcg E Q).IsRegular E ∧ (vcg E Q).IsIC E ∧ (vcg E Q).IsIR E := by
  have hs : E.IsProfile E.lo := E.lo_mem
  refine ⟨vcgAt_isRegular hE hA hQ hs, vcgAt_isIC hE hA hQ hs, fun i x hx => ?_⟩
  obtain ⟨-, h1, h2⟩ := vcg_convex_monotone hE hA hN hQ i
  rw [← h2]
  exact h1 (E.lo_mem i) hx (E.lo_le hx)

/-! ### All efficient mechanisms -/

/-- In every efficient and incentive compatible mechanism the payoff functions are
`U_i(x) = U_i(s) + E[W(x, X_{-i})] - E[W(s, X_{-i})]`. Two such mechanisms may break ties
differently. -/
theorem efficient_payoff_eq (hE : E.FiniteMeans) (hA : BoundedAlloc A) {K : DirectMechanism ι}
    (hK : K.IsRegular E) (hIC : K.IsIC E) (hQ : IsEfficientRule E A K.Q) {i : ι} {s x : ℝ}
    (hs : s ∈ E.X i) (hx : x ∈ E.X i) :
    K.payoff E i x = K.payoff E i s + expWelfare E K.Q i x - expWelfare E K.Q i s := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  obtain ⟨c, hc⟩ := DirectMechanism.payoff_equivalence hK (vcgAt_isRegular hE hA hQ hlo) hIC
    (vcgAt_isIC hE hA hQ hlo) (i := i) fun z _ => rfl
  have h1 := (hc x hx).1
  have h2 := (hc s hs).1
  rw [vcgAt_payoff hE hA hQ hlo hx] at h1
  rw [vcgAt_payoff hE hA hQ hlo hs] at h2
  linarith

/-- If two functions on an interval are both slopes of the same function, they differ at countably
many points only. -/
theorem slopes_countable {X : Set ℝ} (hX : X.OrdConnected) {q q' : ℝ → ℝ} (hq : MonotoneOn q X)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, x < y → q' x ≤ q y) (h2 : ∀ x ∈ X, ∀ y ∈ X, x < y → q x ≤ q' y) :
    {x ∈ X | q x ≠ q' x}.Countable := by
  have hmax : {x ∈ X | ∀ y ∈ X, y ≤ x}.Subsingleton := fun x hx y hy =>
    le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hmin : {x ∈ X | ∀ y ∈ X, x ≤ y}.Subsingleton := fun x hx y hy =>
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  refine ((hq.countable_not_continuousWithinAt.union hmax.countable).union
    hmin.countable).mono fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not, not_forall, not_le,
    exists_prop] at hn
  obtain ⟨⟨hc, hM⟩, hm⟩ := hn
  have hc := hc hx.1
  obtain ⟨b, hb, hxb⟩ := hM hx.1
  obtain ⟨a, ha, hax⟩ := hm hx.1
  refine hx.2 (le_antisymm ?_ ?_)
  · have h3 : Filter.Tendsto q (nhdsWithin x (Set.Ioo a x)) (nhds (q x)) :=
      hc.mono_left (nhdsWithin_mono _ fun t ht => hX.out ha hx.1 ⟨ht.1.le, ht.2.le⟩)
    rw [nhdsWithin_Ioo_eq_nhdsLT hax] at h3
    refine le_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsLT hax] with t ht
      using h2 t (hX.out ha hx.1 ⟨ht.1.le, ht.2.le⟩) x hx.1 ht.2
  · have h3 : Filter.Tendsto q (nhdsWithin x (Set.Ioo x b)) (nhds (q x)) :=
      hc.mono_left (nhdsWithin_mono _ fun t ht => hX.out hx.1 hb ⟨ht.1.le, ht.2.le⟩)
    rw [nhdsWithin_Ioo_eq_nhdsGT hxb] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsGT hxb] with t ht
      using h1 x hx.1 t (hX.out hx.1 hb ⟨ht.1.le, ht.2.le⟩) ht.1

/-- The probabilities `q_i` of any two efficient rules agree except at countably many values. -/
theorem efficient_q_countable (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (hQ' : IsEfficientRule E A Q') (i : ι) :
    {x ∈ E.X i | (vcg E Q).q E i x ≠ (vcg E Q').q E i x}.Countable := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  have hr := vcgAt_isRegular hE hA hQ hlo
  have hr' := vcgAt_isRegular hE hA hQ' hlo
  have hic := vcgAt_isIC hE hA hQ hlo
  have hic' := vcgAt_isIC hE hA hQ' hlo
  have hU : ∀ x ∈ E.X i, (vcgAt E.lo Q).payoff E i x = (vcgAt E.lo Q').payoff E i x :=
    fun x hx => by
      rw [vcgAt_payoff hE hA hQ hlo hx, vcgAt_payoff hE hA hQ' hlo hx,
        expWelfare_congr hQ hQ' hx, expWelfare_congr hQ hQ' (E.lo_mem i)]
  refine slopes_countable (E.ordConnected i) (hic.monotoneOn_q hr i) (fun x hx y hy hxy => ?_)
    fun x hx y hy hxy => ?_
  · have h1 := (DirectMechanism.equation_5_5 hr').1 hic' i x hx y hy
    have h2 := (DirectMechanism.equation_5_5 hr).1 hic i y hy x hx
    rw [hU x hx, hU y hy] at h2
    change (vcgAt E.lo Q').q E i x ≤ (vcgAt E.lo Q).q E i y
    nlinarith
  · have h1 := (DirectMechanism.equation_5_5 hr).1 hic i x hx y hy
    have h2 := (DirectMechanism.equation_5_5 hr').1 hic' i y hy x hx
    rw [hU x hx, hU y hy] at h1
    change (vcgAt E.lo Q).q E i x ≤ (vcgAt E.lo Q').q E i y
    nlinarith

/-- **Proposition 5.5** (Krishna, p. 76). Let `K` be an efficient, incentive compatible and
individually rational mechanism. Its payoffs are at least those of the VCG mechanism at every value.
With the same allocation rule its expected payments are at most those of the VCG mechanism at every
value; if `K` breaks ties in another way, this holds at all but countably many values. -/
theorem proposition_5_5 (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {K : DirectMechanism ι} (hK : K.IsRegular E) (hKe : IsEfficientRule E A K.Q)
    (hIC : K.IsIC E) (hIR : K.IsIR E) (i : ι) :
    (∀ x ∈ E.X i, (vcg E Q).payoff E i x ≤ K.payoff E i x) ∧
      (∀ x ∈ E.X i, K.m E i x ≤ (vcg E K.Q).m E i x) ∧
      {x ∈ E.X i | (vcg E Q).m E i x < K.m E i x}.Countable := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  have h1 : ∀ {Q₀}, IsEfficientRule E A Q₀ → ∀ x ∈ E.X i,
      (vcg E Q₀).payoff E i x ≤ K.payoff E i x := fun hQ₀ x hx => by
    rw [vcg, vcgAt_payoff hE hA hQ₀ hlo hx, efficient_payoff_eq hE hA hK hIC hKe (E.lo_mem i) hx,
      expWelfare_congr hQ₀ hKe hx, expWelfare_congr hQ₀ hKe (E.lo_mem i)]
    linarith [hIR i _ (E.lo_mem i)]
  have h2 : ∀ {Q₀}, IsEfficientRule E A Q₀ → ∀ x ∈ E.X i,
      (vcg E Q₀).q E i x = K.q E i x → K.m E i x ≤ (vcg E Q₀).m E i x := fun {Q₀} hQ₀ x hx heq => by
    have h3 : (vcgAt E.lo Q₀).payoff E i x ≤ K.payoff E i x := h1 hQ₀ x hx
    rw [DirectMechanism.payoff_eq (vcgAt_isRegular hE hA hQ₀ hlo) hx,
      DirectMechanism.payoff_eq hK hx] at h3
    change (vcg E Q₀).q E i x * x - (vcg E Q₀).m E i x ≤ _ at h3
    rw [heq] at h3
    linarith
  refine ⟨h1 hQ, fun x hx => h2 hKe x hx rfl, ?_⟩
  refine (efficient_q_countable hE hA hQ hKe i).mono fun x hx => ?_
  refine ⟨hx.1, fun h => ?_⟩
  exact absurd (h2 hQ x hx.1 h) (not_le.2 hx.2)

/-- For every incentive compatible mechanism with bounded quantities, the expected revenue is the
expected welfare of its allocation rule minus the agents' expected payoffs. -/
theorem revenue_eq_welfare (hE : E.FiniteMeans) {K : DirectMechanism ι} (hK : K.IsRegular E)
    (hm : K.IsMeasurable E) (hb : ∀ x, E.IsProfile x → ∀ i, |K.Q x i| ≤ 1) (hIC : K.IsIC E) :
    (∀ i, Integrable (K.payoff E i) (E.μ i)) ∧
      K.revenue E = ∫ x, welfare K.Q x ∂E.prior - ∑ i, ∫ z, K.payoff E i z ∂(E.μ i) := by
  have := E.prob
  have := E.isProbabilityMeasure_prior
  have hq : ∀ i, ∀ z ∈ E.X i, |K.q E i z| ≤ 1 := fun i z hz => by
    have h := norm_integral_le_of_norm_le_const (μ := E.prior) (C := 1)
      (f := fun y => K.Q (Function.update y i z) i)
      ((E.ae_isProfile_update hz).mono fun y hy => hb _ hy i)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hU : ∀ i, Integrable (K.payoff E i) (E.μ i) := fun i => by
    have hlip : ∀ x ∈ E.X i, ∀ y ∈ E.X i, |K.payoff E i y - K.payoff E i x| ≤ 1 * |y - x| :=
      fun x hx y hy => hIC.payoff_lipschitz hK (hq i) hx hy
    have hcont : ContinuousOn (K.payoff E i) (E.X i) :=
      (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]; simpa using hlip y hy x hx).continuousOn
    have hmeas : AEStronglyMeasurable (K.payoff E i) (E.μ i) := by
      have h := hcont.aestronglyMeasurable (μ := E.μ i) (E.measurableSet_X i)
      rwa [Measure.restrict_eq_self_of_ae_mem (E.carried i)] at h
    refine Integrable.mono' (((hE i).sub (integrable_const (E.lo i))).abs.add
      (integrable_const |K.payoff E i (E.lo i)|)) hmeas ((E.carried i).mono fun x hx => ?_)
    have h := hlip _ (E.lo_mem i) x hx
    rw [one_mul] at h
    calc ‖K.payoff E i x‖ = |(K.payoff E i x - K.payoff E i (E.lo i)) +
          K.payoff E i (E.lo i)| := by rw [Real.norm_eq_abs]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left h _)
  refine ⟨hU, ?_⟩
  have hQx := fun i => integrable_alloc_mul hE hm hb i
  have h1 : ∀ i, ∫ z, K.m E i z ∂(E.μ i) =
      ∫ x, K.Q x i * x i ∂E.prior - ∫ z, K.payoff E i z ∂(E.μ i) := fun i => by
    obtain ⟨h2, h3⟩ := E.integral_update i (hQx i)
    rw [h3, ← integral_sub h2 (hU i)]
    refine integral_congr_ae ((E.carried i).mono fun z hz => ?_)
    simp only [Function.update_self, integral_mul_const]
    rw [DirectMechanism.payoff_eq hK hz]
    change _ = K.q E i z * z - _
    ring
  rw [DirectMechanism.revenue, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
  congr 1
  exact (integral_finsetSum _ fun i _ => hQx i).symm

/-- **Proposition 5.5** (Krishna, p. 76) for the ex ante expected payments: the VCG mechanism
maximises `E[m_i(X_i)]` for each agent, for any tie-breaking, if the values have no atoms (in the
text they have densities). The total expected payment is maximal without that condition. -/
theorem proposition_5_5_exAnte (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {K : DirectMechanism ι} (hK : K.IsRegular E)
    (hKe : IsEfficientRule E A K.Q) (hIC : K.IsIC E) (hIR : K.IsIR E) :
    (∀ i, (∀ x, E.μ i {x} = 0) → Integrable (K.m E i) (E.μ i) →
        ∫ x, K.m E i x ∂(E.μ i) ≤ ∫ x, (vcg E Q).m E i x ∂(E.μ i)) ∧
      K.revenue E ≤ (vcg E Q).revenue E := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  have hVr := vcgAt_isRegular hE hA hQ hlo
  have hVic := vcgAt_isIC hE hA hQ hlo
  have hV := revenue_eq_welfare (K := vcgAt E.lo Q) hE hVr
    (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) hVic
  have hKr := revenue_eq_welfare hE hK (fun i => (hKe.meas i).aestronglyMeasurable)
    (hKe.bdd hA) hIC
  have h55 := fun i => proposition_5_5 hE hA hQ hK hKe hIC hIR i
  refine ⟨fun i hna hmi => ?_, ?_⟩
  · have hVm : Integrable ((vcg E Q).m E i) (E.μ i) := by
      have hint := (E.integral_update i (integrable_alloc_mul hE
        (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) i)).1
      refine (hint.sub (hV.1 i)).congr ((E.carried i).mono fun z hz => ?_)
      simp only [Pi.sub_apply, Function.update_self, integral_mul_const]
      rw [DirectMechanism.payoff_eq hVr hz]
      change (vcgAt E.lo Q).q E i z * z - _ = _
      rw [vcg]
      ring
    refine integral_mono_ae hmi hVm ?_
    have h0 : E.μ i {x ∈ E.X i | (vcg E Q).m E i x < K.m E i x} = 0 := by
      rw [← Set.biUnion_of_singleton {x ∈ E.X i | (vcg E Q).m E i x < K.m E i x}]
      exact (measure_biUnion_null_iff (h55 i).2.2).2 fun x _ => hna x
    filter_upwards [E.carried i, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hn
    by_contra hlt
    exact hn ⟨hx, not_le.1 hlt⟩
  · rw [hKr.2, vcg, hV.2]
    have h1 : ∫ x, welfare K.Q x ∂E.prior = ∫ x, welfare (vcgAt E.lo Q).Q x ∂E.prior :=
      integral_congr_ae (E.ae_isProfile.mono fun x hx => welfare_congr hKe hQ hx)
    rw [h1]
    refine sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _
    exact integral_mono_ae (hV.1 i) (hKr.1 i) ((E.carried i).mono fun x hx => (h55 i).1 x hx)

end Krishna.MechanismDesign
