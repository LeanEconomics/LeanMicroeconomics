/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.SealedBidGames

/-!
# The second-price auction with interdependent values

Krishna, *Auction Theory*, §6.2 (pp. 89-90) and p. 93.

* `proposition_6_1`: `β^II(x) = v(x, x)` is a symmetric equilibrium, against all real bids. The only
  hypothesis is that `x ↦ v(x, x)` is strictly increasing, which follows if `u` is strictly
  increasing in the own signal (`proposition_6_1_strictOwn`).
* `proposition_6_1_unique`: it is the only symmetric equilibrium in increasing strategies, at
  interior signals, if `x ↦ v(x, x)` is continuous there and the highest signal of the others falls
  into every neighbourhood of `x`, on both sides, with positive probability given `x`.
* `secondPrice_not_dominant`: `β^II` is not a dominant strategy as soon as some bidder's value can
  be below his bid.
* `secondPrice_noRegret_two`, `secondPrice_regret`: with two bidders there is no regret ex post.
  With more bidders there is, whenever a winner's value can be below the price.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The integral over a set on which a function is nonnegative, and outside which it is nonpositive,
is the largest among all sets. -/
theorem setIntegral_le_of_sign {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (iA : IntegrableOn g A μ)
    (iB : IntegrableOn g B μ) (h1 : ∀ s ∈ B, s ∉ A → 0 ≤ g s) (h2 : ∀ s ∈ A, s ∉ B → g s ≤ 0) :
    ∫ s in A, g s ∂μ ≤ ∫ s in B, g s ∂μ := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  refine integral_mono ((integrable_indicator_iff hA).2 iA) ((integrable_indicator_iff hB).2 iB)
    fun s => ?_
  by_cases ha : s ∈ A <;> by_cases hb : s ∈ B
  · simp [ha, hb]
  · simpa [ha, hb] using h2 s ha hb
  · simpa [ha, hb] using h1 s hb ha
  · simp [ha, hb]

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- The price in the second-price auction is integrable where a bid wins. -/
theorem integrableOn_secondPrice {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω)) {t : ℝ}
    (ht : t ∈ M.types) (b : ℝ) :
    IntegrableOn (fun s => max 0 (β s)) (M.below β b) (M.highestLaw t) := by
  have := M.isProbabilityMeasure_highestLaw ht
  have hS := measurableSet_below hβ b
  refine Integrable.of_bound (C := max 0 b)
    ((aestronglyMeasurable_const (b := (0 : ℝ))).sup (aestronglyMeasurable_highestLaw hβ
      ht)).restrict
    ((ae_restrict_iff' hS).2 (.of_forall fun s hs => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le_max le_rfl hs.2.le

/-- The expected profit in the second-price auction (Krishna, p. 89):
`Π(b, t) = ∫_{β(s) < b} (v(t, s) - β(s)) dG(s | t)`. -/
theorem secondPrice_interim (hv : M.IsReducedValue v) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) {t : ℝ}
    (ht : t ∈ M.types) (i : Fin (k + 2)) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun s => v t s - β s) (M.below β b) (M.highestLaw t) ∧
    (M.auction (secondPrice _ 0)).interim (fun _ => β) i t b =
      ∫ s in M.below β b, (v t s - β s) ∂(M.highestLaw t) := by
  have hS := measurableSet_below hβ.monotoneOn b
  have h := interim_eq_setIntegral (secondPrice_paysByHighest 0) hv hβ ht i (b := b) hb
    (integrableOn_secondPrice hβ.monotoneOn ht b)
  have e : Set.EqOn (fun s => v t s - max 0 (β s)) (fun s => v t s - β s) (M.below β b) :=
    fun s hs => by simp only [max_eq_right (hβ0 s hs.1)]
  exact ⟨(h.1.sub (integrableOn_secondPrice hβ.monotoneOn ht b)).congr_fun e hS,
    h.2.trans (setIntegral_congr_fun hS e)⟩

/-- **Proposition 6.1** (Krishna, p. 89). In the second-price auction `β^II(x) = v(x, x)` is a
symmetric equilibrium: when the others follow `β^II`, the bid `v(x, x)` is optimal against all
alternative bids, for every type `x`. It is only assumed that `x ↦ v(x, x)` is strictly increasing
on `[0, ω]`. Here `v` is any function that satisfies (6.3), see `IsReducedValue`. -/
theorem proposition_6_1 (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.IsSymmetricEq (secondPrice _ 0) fun x => v x x := by
  intro i t ht b
  have htc := M.types_subset ht
  have h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ v s s := fun s hs => hv.nonneg hs hs
  obtain ⟨i1, e1⟩ := secondPrice_interim hv hd h0 ht i (h0 t htc)
  have hB := measurableSet_below (M := M) hd.monotoneOn (v t t)
  have hpos : ∀ s ∈ M.below (fun x => v x x) (v t t), 0 ≤ v t s - v s s := fun s hs =>
    sub_nonneg.2 (hv.mono s hs.1 t htc s hs.1 s hs.1 ((hd.lt_iff_lt hs.1 htc).1 hs.2).le le_rfl)
  rw [e1]
  rcases lt_or_ge b 0 with hb | hb
  · rw [interim_of_lt_reserve (secondPrice_paysByHighest 0) _ i t hb]
    exact setIntegral_nonneg hB hpos
  · obtain ⟨i2, e2⟩ := secondPrice_interim hv hd h0 ht i hb
    rw [e2]
    refine setIntegral_le_of_sign (measurableSet_below hd.monotoneOn b) hB i2 i1
      (fun s hs _ => hpos s hs) fun s hs hn => ?_
    have hle : t ≤ s := by
      by_contra h
      exact hn ⟨hs.1, hd hs.1 htc (not_le.1 h)⟩
    exact sub_nonpos.2 (hv.mono t htc s hs.1 s hs.1 s hs.1 hle le_rfl)

/-- **Proposition 6.1** under the book's assumption that a bidder's value is strictly increasing in
his own signal (Krishna, p. 85). -/
theorem proposition_6_1_strictOwn (hu : M.StrictOwn) (hd : M.HasPosDiag) :
    M.IsSymmetricEq (secondPrice _ 0) fun x => M.reducedValue x x :=
  proposition_6_1 isReducedValue_reducedValue
    (isReducedValue_reducedValue.strictMonoOn_diag hu.strictTogether hd)

/-- **Uniqueness** (Krishna, p. 90): if `β ≥ 0` is a strictly increasing symmetric equilibrium of
the second-price auction, then `β(x) = v(x, x)` for all `0 < x < ω`. It is assumed that `v(x, x)` is
continuous in `x`, and that given `X₁ = x` the highest signal `Y₁` of the others lies in every
interval `(a, x)` and `(x, c)` with positive probability. The strategy need not be continuous or
differentiable. -/
theorem proposition_6_1_unique (hv : M.IsReducedValue v)
    (hc : ContinuousOn (fun x => v x x) (openSupport M.ω))
    (hreg : ∀ x ∈ openSupport M.ω, x ∈ M.types ∧
      (∀ a < x, 0 < M.highestLaw x (Set.Ioo a x)) ∧ ∀ c > x, 0 < M.highestLaw x (Set.Ioo x c))
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s)
    (hE : M.IsSymmetricEq (secondPrice _ 0) β) : ∀ x ∈ openSupport M.ω, β x = v x x := by
  have hoc := openSupport_subset_closedSupport M.ω
  -- a strict loss on an interval of positive probability
  have key : ∀ x ∈ openSupport M.ω, ∀ g : ℝ → ℝ, ∀ a c : ℝ, 0 < M.highestLaw x (Set.Ioo a c) →
      IntegrableOn g (Set.Ioo a c) (M.highestLaw x) →
      (∀ s ∈ Set.Ioo a c, s ∈ closedSupport M.ω → g s < 0) →
      ∫ s in Set.Ioo a c, g s ∂(M.highestLaw x) < 0 := by
    intro x hx g a c hpos hi hg
    have hae : ∀ᵐ s ∂((M.highestLaw x).restrict (Set.Ioo a c)), g s < 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [M.ae_highestLaw (hreg x hx).1] with s hs hsI using hg s hsI hs.1
    have := (integral_pos_iff_support_of_nonneg_ae (μ := (M.highestLaw x).restrict (Set.Ioo a c))
      (f := fun s => -g s) (hae.mono fun s hs => by simpa using hs.le) hi.neg).2 (by
        refine lt_of_lt_of_le (by rwa [Measure.restrict_apply_univ] :
          0 < (M.highestLaw x).restrict (Set.Ioo a c) Set.univ) (measure_mono_ae ?_)
        filter_upwards [hae] with s hs _ using (neg_pos.2 hs).ne')
    rw [integral_neg] at this
    linarith
  -- comparison of the bids `β(a)` and `β(c)`
  have cmp : ∀ x ∈ openSupport M.ω, ∀ a ∈ closedSupport M.ω, ∀ c ∈ closedSupport M.ω, a < c →
      IntegrableOn (fun s => v x s - β s) (Set.Ioo a c) (M.highestLaw x) ∧
      (M.auction (secondPrice _ 0)).interim (fun _ => β) 0 x (β c) -
        (M.auction (secondPrice _ 0)).interim (fun _ => β) 0 x (β a) =
        ∫ s in Set.Ioo a c, (v x s - β s) ∂(M.highestLaw x) := by
    intro x hx a ha c hc' hac
    obtain ⟨i1, e1⟩ := secondPrice_interim hv hβ hβ0 (hreg x hx).1 0 (hβ0 c hc')
    obtain ⟨-, e2⟩ := secondPrice_interim hv hβ hβ0 (hreg x hx).1 0 (hβ0 a ha)
    have hBa := measurableSet_below (M := M) hβ.monotoneOn (β a)
    have hsub : M.below β (β a) ⊆ M.below β (β c) := fun s hs => ⟨hs.1, hs.2.trans (hβ ha hc' hac)⟩
    have hdiff : (M.below β (β c) \ M.below β (β a) : Set ℝ) =ᵐ[M.highestLaw x] Set.Ioo a c := by
      have h0 : M.highestLaw x {a} = 0 :=
        M.highestLaw_absolutelyContinuous x (measure_singleton a)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
      refine propext ?_
      rw [below_eq hβ hc', below_eq hβ ha]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨lt_of_le_of_ne (not_lt.1 fun h => h3 ⟨h1, h⟩) fun h => hs h.symm, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨(ordConnected_closedSupport _).out ha hc' ⟨h1.le, h2.le⟩, h2⟩,
          fun h => absurd h.2 (not_lt.2 h1.le)⟩
    refine ⟨(integrableOn_congr_set_ae hdiff).1 (i1.mono_set Set.sdiff_subset), ?_⟩
    rw [e1, e2, ← setIntegral_congr_set hdiff, setIntegral_sdiff hBa i1 hsub]
  have hA : ∀ x ∈ openSupport M.ω, ∀ z ∈ closedSupport M.ω, z < x → β z ≤ v x x := by
    intro x hx z hz hzx
    by_contra hcon
    obtain ⟨i1, e1⟩ := cmp x hx z hz x (hoc hx) hzx
    have := key x hx _ z x ((hreg x hx).2.1 z hzx) i1 fun s hs hsc => by
      have h1 := hβ hz hsc hs.1
      have h2 := hv.mono x (hoc hx) x (hoc hx) s hsc x (hoc hx) le_rfl hs.2.le
      linarith [not_le.1 hcon]
    have h3 := hE 0 x (hreg x hx).1 (β z)
    unfold auction at e1
    unfold auction at h3
    linarith
  have hB : ∀ x ∈ openSupport M.ω, ∀ z ∈ closedSupport M.ω, x < z → v x x ≤ β z := by
    intro x hx z hz hxz
    by_contra hcon
    obtain ⟨i1, e1⟩ := cmp x hx x (hoc hx) z hz hxz
    have := key x hx (fun s => β s - v x s) x z ((hreg x hx).2.2 z hxz)
      (i1.neg.congr (.of_forall fun s => by simp)) fun s hs hsc => by
      have h1 := hβ hsc hz hs.2
      have h2 := hv.mono x (hoc hx) x (hoc hx) x (hoc hx) s hsc le_rfl hs.1.le
      linarith [not_le.1 hcon]
    have h3 := hE 0 x (hreg x hx).1 (β z)
    have h4 : ∫ s in Set.Ioo x z, (β s - v x s) ∂(M.highestLaw x) =
        -∫ s in Set.Ioo x z, (v x s - β s) ∂(M.highestLaw x) := by
      rw [← integral_neg]; simp
    unfold auction at e1
    unfold auction at h3
    linarith
  intro x hx
  have hcx : ContinuousAt (fun x => v x x) x :=
    hc.continuousAt ((isOpen_openSupport _).mem_nhds hx)
  have hopen := (isOpen_openSupport M.ω).mem_nhds hx
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hcx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy hyo
    exact hA y hyo x (hoc hx) hy
  · refine le_of_tendsto (hcx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy hyo
    exact hB y hyo x (hoc hx) hy

/-! ### Dominance and regret -/

/-- **Not a dominant strategy** (Krishna, pp. 89-90): suppose that at some profile of signals bidder
`i`'s value is below his equilibrium bid `v(x_i, x_i)`. Then `β^II` is not always optimal, and in
particular not dominant: if the others bid an amount between the two, bidder `i` wins at a loss. -/
theorem secondPrice_not_dominant {i : Fin (k + 2)}
    {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) M.ω) (h : M.val i x < v (x i) (x i)) :
    ¬ (M.auction (secondPrice _ 0)).IsAlwaysOptimal i (fun x => v x x) ∧
      ¬ (M.auction (secondPrice _ 0)).IsDominant i fun x => v x x := by
  have hval : 0 ≤ M.val i x := M.u_nonneg ((ownFirst_mem_cube i).2 hx)
  obtain ⟨a, ha1, ha2⟩ := exists_between h
  have key : ¬ (M.auction (secondPrice _ 0)).IsAlwaysOptimal i fun x => v x x := by
    intro hopt
    have h1 := hopt x (fun _ => a) (-1)
    have hr : ∀ b : ℝ, highestRival (Function.update (fun _ : Fin (k + 2) => a) i b) i = a :=
      fun b => by
        rw [highestRival_update]
        obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun _ : Fin (k + 2) => a) i
        exact hj
    have e1 : (M.auction (secondPrice _ 0)).payoff i
        (Function.update (fun _ => a) i (-1)) x = 0 :=
      payoff_of_lt_reserve (secondPrice_paysByHighest 0) _ i
        (by rw [Function.update_self]; exact neg_one_lt_zero) _
    have e2 : (M.auction (secondPrice _ 0)).payoff i
        (Function.update (fun _ => a) i (v (x i) (x i))) x = M.val i x - a := by
      refine (secondPrice_payoff 0 _ i _).trans ?_
      rw [hr, max_eq_right (hval.trans ha1.le), winProb_of_forall_lt, one_mul]
      · rw [Function.update_self]; exact hval.trans (ha1.trans ha2).le
      · intro j hj
        rw [Function.update_self, Function.update_of_ne hj]; exact ha2
    rw [e1, e2] at h1
    linarith
  exact ⟨key, fun hdom => key hdom.isAlwaysOptimal⟩

/-- The payoffs when the others follow a strictly increasing strategy and nobody has the same
signal. -/
theorem payoff_equilibrium {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) (hr : ∀ s ∈ closedSupport M.ω,
      A.reserve ≤ β s) {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) M.ω) (i : Fin (k + 2))
    (h : highestRival x i < x i) (V : ℝ) :
    A.payoff (fun j => β (x j)) i V = V - p (β (x i)) (β (highestRival x i)) := by
  have hlt : ∀ j, j ≠ i → x j < x i := (highestRival_lt_iff x i _).1 h
  have h1 := payoff_of_no_tie hA hβ.monotoneOn hx i (hr _ (mem_cube.1 hx i))
    (fun j hj he => (hlt j hj).ne (hβ.injOn (mem_cube.1 hx j) (mem_cube.1 hx i) he)) V
  rw [Function.update_eq_self i (fun j => β (x j))] at h1
  rw [h1, Set.indicator_of_mem]
  exact ⟨highestRival_mem hx i, hβ (highestRival_mem hx i) (mem_cube.1 hx i) h⟩

/-- **Regret in the second-price auction** (Krishna, p. 93): if bidder `i` has the highest signal
and his value is below the price `v(y₁, y₁)`, where `y₁` is the highest signal of the others, then
`β^II` is not optimal for him once the signals are known. Such profiles exist in general when there
are three or more bidders, for instance in `uniformAverage_regret`; with two bidders there are
none. -/
theorem secondPrice_regret (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ cube (k + 2) M.ω) {i : Fin (k + 2)} (h1 : highestRival x i < x i)
    (h2 : M.val i x < v (highestRival x i) (highestRival x i)) :
    (M.auction (secondPrice _ 0)).payoff i (playAt (fun _ x => v x x) x) x <
        (M.auction (secondPrice _ 0)).payoff i
          (Function.update (playAt (fun _ x => v x x) x) i (-1)) x ∧
      ¬ (M.auction (secondPrice _ 0)).NoRegret (fun _ x => v x x) ∧
      ¬ (M.auction (secondPrice _ 0)).IsExPost fun _ x => v x x := by
  have e1 : (M.auction (secondPrice _ 0)).payoff i
      (Function.update (playAt (fun _ x => v x x) x) i (-1)) x = 0 :=
    payoff_of_lt_reserve (secondPrice_paysByHighest 0) _ i
      (by rw [Function.update_self]; exact neg_one_lt_zero) _
  have e2 : (M.auction (secondPrice _ 0)).payoff i (playAt (fun _ x => v x x) x) x < 0 := by
    have h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ v s s := fun s hs => hv.nonneg hs hs
    refine lt_of_eq_of_lt (payoff_equilibrium (secondPrice_paysByHighest 0) hd h0 hx i h1 _) ?_
    rw [max_eq_right (h0 _ (highestRival_mem hx i))]
    linarith
  rw [e1]
  have key : ¬ (M.auction (secondPrice _ 0)).NoRegret fun _ x => v x x := fun hn =>
    absurd (hn i x (-1)) (by rw [e1]; exact not_le.2 e2)
  exact ⟨e2, key, fun h => key h.2⟩

/-- **Two bidders**: there is no regret in the second-price auction. For all signals in `[0, ω]`,
the bid `β^II(x) = v(x, x) = u(x, x)` is optimal even if the signals are known, and even if `β^II`
is only nondecreasing. So the claim on p. 93 that the equilibrium is not an ex post equilibrium
needs three bidders, as the book says. -/
theorem secondPrice_noRegret_two (M : SymmetricModel 0) {x : Fin 2 → ℝ} (hx : x ∈ cube 2 M.ω)
    (i : Fin 2) (b : ℝ) :
    (M.auction (secondPrice _ 0)).payoff i
        (Function.update (playAt (fun _ t => M.u (Fin.cons t fun _ => t)) x) i b) x ≤
      (M.auction (secondPrice _ 0)).payoff i
        (playAt (fun _ t => M.u (Fin.cons t fun _ => t)) x) x := by
  set β : ℝ → ℝ := fun t => M.u (Fin.cons t fun _ => t)
  have hβ : MonotoneOn β (closedSupport M.ω) :=
    (isReducedValue_two M).monotoneOn_diag
  have hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s := fun s hs => (isReducedValue_two M).nonneg hs hs
  have hy := highestRival_mem hx i
  set y := highestRival x i with hydef
  have hval : M.val i x = M.u (Fin.cons (x i) fun _ => y) := by
    refine congrArg M.u (funext fun l => ?_)
    refine Fin.cases rfl (fun l => ?_) l
    change i.removeNth x l = y
    rw [hydef, highestRival_eq_orderStat]
    exact le_antisymm (le_orderStat_one _ l) ((orderStat_one_le_iff _ _).2 fun j => by
      rw [show j = l from Fin.ext (by omega)])
  have hP : highestRival (playAt (fun _ => β) x) i = β y := highestRival_comp hβ hx i
  -- the payoff from any bid is a fraction of `V - price`
  have e : ∀ a : Fin 2 → ℝ, highestRival a i = β y → (M.auction (secondPrice _ 0)).payoff i a x =
      winProb 0 a i * (M.val i x - β y) := fun a ha => by
    refine (secondPrice_payoff 0 a i _).trans ?_
    rw [ha, max_eq_right (hβ0 y hy)]
  rw [e _ (by rw [highestRival_update]; exact hP), e _ hP]
  have hxi := mem_cube.1 hx i
  have hself : playAt (fun _ => β) x i = β (x i) := rfl
  rcases lt_trichotomy (β (x i)) (β y) with h | h | h
  · have hlt : x i ≤ y := by
      by_contra hn; exact absurd h (not_lt.2 (hβ hy hxi (not_le.1 hn).le))
    have hle : M.val i x ≤ β y := by
      rw [hval]
      exact (isReducedValue_two M).mono _ hxi _ hy _ hy _ hy hlt le_rfl
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq (playAt (fun _ => β) x) i
    rw [winProb_of_lt (i := i) (j := j) (b := playAt (fun _ => β) x)
      (by rw [hself, ← hj, hP]; exact h), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) (sub_nonpos.2 hle)
  · have hz : M.val i x = β y := by
      rw [hval]
      rcases le_total (x i) y with h' | h'
      · refine le_antisymm ((isReducedValue_two M).mono _ hxi _ hy _ hy _ hy h' le_rfl) ?_
        rw [← h]
        exact (isReducedValue_two M).mono _ hxi _ hxi _ hxi _ hy le_rfl h'
      · refine le_antisymm ?_ ((isReducedValue_two M).mono _ hy _ hxi _ hy _ hy h' le_rfl)
        rw [← h]
        exact (isReducedValue_two M).mono _ hxi _ hxi _ hy _ hxi le_rfl h'
    rw [hz]; simp
  · have hlt : y ≤ x i := by
      by_contra hn; exact absurd h (not_lt.2 (hβ hxi hy (not_le.1 hn).le))
    have hle : β y ≤ M.val i x := by
      rw [hval]
      exact (isReducedValue_two M).mono _ hy _ hxi _ hy _ hy hlt le_rfl
    rw [winProb_of_forall_lt (i := i) (b := playAt (fun _ => β) x) (hβ0 _ hxi)
      ((highestRival_lt_iff _ i _).1 (by rw [hP]; exact h)), one_mul]
    exact mul_le_of_le_one_left (sub_nonneg.2 hle) (winProb_le_one _ _ _)

end SymmetricModel

end Krishna.InterdependentValues
