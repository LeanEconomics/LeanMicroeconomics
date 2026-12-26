/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.DominantAverages
import KrishnaEnglishEfficiency.Valuations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Break-even conditions: local analysis

Krishna, *Auction Theory*, Section 9.5, pp. 137-140.

The break-even conditions (9.6) are stated in the book for prices at which no active bidder has
reached his highest signal. `BreakEvenAt V c p z` extends them to all prices. The vector `c` lists
the signals at which bidders stop: `c_i = x_i` for a bidder who has dropped out with signal `x_i`,
and `c_i = ω_i` for an active one. At the price `p` the vector `z ≤ c` satisfies the conditions if
no value `v_i(z)` exceeds `p`, and `v_i(z) = p` for every `i` with `z_i < c_i`.

At such a point the bidders with `v_i(z) = p` have maximal values, so the average crossing
condition applies to them. This gives two results near a solution:

* `CrossingNear.le` and `CrossingNear.lt`: solutions are ordered by the price, and so unique. This
  replaces the appeal to the uniqueness theorem for differential equations, which does not apply
  directly: `v` is only `C¹`, so the right-hand side of the equation need not be Lipschitz.
* `breakEven_extend`: a solution at `p₀` extends to prices slightly above `p₀`. Lemma E.1 gives the
  direction of motion. The construction stays inside the box, so no extension of `v` beyond the
  highest or lowest signals is needed.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- **Break-even conditions** (Krishna, (9.6), p. 137), for all prices. Signals stop at the caps
`c`: no value exceeds the price `p`, and all bidders below their caps have the value `p`. -/
def BreakEvenAt (V : Valuations ι) (c : ι → ℝ) (p : ℝ) (z : ι → ℝ) : Prop :=
  0 ≤ z ∧ z ≤ c ∧ ∀ i, V.v i z ≤ p ∧ (z i < c i → V.v i z = p)

/-- A solution of the break-even conditions is a signal profile. -/
theorem BreakEvenAt.mem_box {V : Valuations ι} {c : ι → ℝ} (hc : c ∈ V.box) {p : ℝ} {z : ι → ℝ}
    (h : BreakEvenAt V c p z) : z ∈ V.box := ⟨h.1, h.2.1.trans hc.2⟩

/-- The inequalities of the average crossing condition persist within distance `ε` of `x₀`, for
every group `S` of bidders with value `p₀` at `x₀`; each row of the matrix of partial derivatives
may be evaluated at a different point. -/
def CrossingNear (V : Valuations ι) (x₀ : ι → ℝ) (p₀ ε : ℝ) : Prop :=
  ∀ ξ : ι → ι → ℝ, (∀ i, ξ i ∈ V.box ∧ dist (ξ i) x₀ < ε) → ∀ S : Finset ι,
    (∀ i ∈ S, V.v i x₀ = p₀) → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      V.dv i j (ξ i) * (S.card : ℝ) < ∑ k ∈ S, V.dv k j (ξ k)

/-- If no value at `x₀` exceeds `p₀`, the average crossing inequalities persist near `x₀`. -/
theorem crossingNear {V : Valuations ι} (hV : V.AverageCrossing) {x₀ : ι → ℝ} (hx : x₀ ∈ V.box)
    {p₀ : ℝ} (hp : ∀ i, V.v i x₀ ≤ p₀) : ∃ ε > 0, CrossingNear V x₀ p₀ ε := by
  classical
  have hev : ∀ᶠ ξ : ι → ι → ℝ in nhdsWithin (fun _ => x₀) (Set.univ.pi fun _ => V.box),
      ∀ S : Finset ι, ∀ i j : ι, (∀ i ∈ S, V.v i x₀ = p₀) → i ∈ S → j ∈ S → i ≠ j →
        V.dv i j (ξ i) * (S.card : ℝ) < ∑ k ∈ S, V.dv k j (ξ k) := by
    rw [Filter.eventually_all]; intro S
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases h : (∀ i ∈ S, V.v i x₀ = p₀) ∧ i ∈ S ∧ j ∈ S ∧ i ≠ j
    · obtain ⟨hS, hi, hj, hij⟩ := h
      have ht : ∀ k, Filter.Tendsto (fun ξ : ι → ι → ℝ => V.dv k j (ξ k))
          (nhdsWithin (fun _ => x₀) (Set.univ.pi fun _ => V.box)) (nhds (V.dv k j x₀)) := by
        intro k
        refine (V.dv_cont k j x₀ hx).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_apply k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · exact eventually_mem_nhdsWithin.mono fun ξ hξ => hξ k (Set.mem_univ k)
      have h0 := (lt_average_iff ⟨i, hi⟩).1
        (hV S x₀ hx (fun l hl k => (hp k).trans_eq (hS l hl).symm) i hi j hj hij)
      exact (((ht i).mul_const _).eventually_lt (tendsto_finsetSum S fun k _ => ht k) h0).mono
        fun _ h _ _ _ _ => h
    · exact Filter.Eventually.of_forall fun ξ hS hi hj hij => absurd ⟨hS, hi, hj, hij⟩ h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ε, hε, fun ξ hξ S hS i hi j hj hij => ?_⟩
  exact hball ⟨Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => (hξ i).2),
    fun i _ => (hξ i).1⟩ S i j hS hi hj hij

/-- The mean value theorem for all bidders at once, between two points near `x₀`. -/
theorem exists_rows {V : Valuations ι} {x₀ : ι → ℝ} {ε : ℝ} {y z : ι → ℝ} (hy : y ∈ V.box)
    (hz : z ∈ V.box) (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε) :
    ∃ ξ : ι → ι → ℝ, (∀ i, ξ i ∈ V.box ∧ dist (ξ i) x₀ < ε) ∧
      ∀ i, V.v i y - V.v i z = ∑ j, V.dv i j (ξ i) * (y j - z j) := by
  choose ξ hξ h using fun i => V.mean_value i hz hy
  exact ⟨ξ, fun i => ⟨V.convex_box.segment_subset hz hy (hξ i),
    (convex_ball x₀ ε).segment_subset hzε hyε (hξ i)⟩, h⟩

/-- The averaging comparison for the matrix of partial derivatives near `x₀`. -/
theorem CrossingNear.averaging {V : Valuations ι} {x₀ : ι → ℝ} {p₀ ε : ℝ}
    (hN : CrossingNear V x₀ p₀ ε) {y z : ι → ℝ} (hy : y ∈ V.box) (hz : z ∈ V.box)
    (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε) {S : Finset ι} (hS : ∀ i ∈ S, V.v i x₀ = p₀)
    (hoff : ∀ i, i ∉ S → y i = z i) {t : ℝ} (hP : ∃ i ∈ S, z i < y i)
    (hup : ∀ i ∈ S, z i < y i → V.v i y - V.v i z ≤ t)
    (hlo : ∀ i ∈ S, y i ≤ z i → t ≤ V.v i y - V.v i z) (ht : t ≤ 0 ∨ ∃ i ∈ S, y i ≤ z i) :
    False := by
  classical
  obtain ⟨ξ, hξ, hrow⟩ := exists_rows hy hz hyε hzε
  have hsum : ∀ i, V.v i y - V.v i z = ∑ j ∈ S, V.dv i j (ξ i) * (y j - z j) := by
    intro i
    rw [hrow i]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    rw [hoff j hj, sub_self, mul_zero]
  refine EnglishEfficiency.averaging (S := S) (w := fun _ => 1) (M := fun i j => V.dv i j (ξ i))
    (d := fun j => y j - z j) (t := t) (fun _ _ => one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    simpa using hN ξ hξ S hS i hi j hj hij
  · intro j hj
    simp only [one_mul]
    exact Finset.sum_pos' (fun k _ => V.dv_nonneg k j _ (hξ k).1)
      ⟨j, hj, V.dv_own_pos j _ (hξ j).1⟩
  · exact hP.imp fun i hi => ⟨hi.1, sub_pos.2 hi.2⟩
  · intro i hi hd
    rw [← hsum i]
    exact hup i hi (sub_pos.1 hd)
  · intro i hi hd
    rw [← hsum i]
    exact hlo i hi (sub_nonpos.1 hd)
  · exact ht.imp id fun h => h.imp fun i hi => ⟨hi.1, sub_nonpos.2 hi.2⟩

/-- **Local monotonicity.** Near `x₀`, let `y` satisfy the break-even conditions at the price `p`
and `z` at a price `q ≥ p`, for the coordinates in which they differ. Then `y ≤ z`. The two points
may have different caps. -/
theorem CrossingNear.le {V : Valuations ι} {x₀ : ι → ℝ} {p₀ ε : ℝ} (hN : CrossingNear V x₀ p₀ ε)
    {y z : ι → ℝ} (hy : y ∈ V.box) (hz : z ∈ V.box) (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε)
    {p q : ℝ} (hpq : p ≤ q) (h1 : ∀ i, z i < y i → V.v i z = q ∧ V.v i y ≤ p ∧ V.v i x₀ = p₀)
    (h2 : ∀ i, y i < z i → V.v i y = p ∧ V.v i z ≤ q ∧ V.v i x₀ = p₀) : y ≤ z := by
  classical
  by_contra hc
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hc
  refine hN.averaging hy hz hyε hzε (S := Finset.univ.filter fun i => y i ≠ z i) (t := p - q)
    ?_ ?_ ?_ ?_ ?_ (Or.inl (by linarith))
  · intro i hi
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 hi).2 with h | h
    · exact (h2 i h).2.2
    · exact (h1 i h).2.2
  · intro i hi
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  · exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 hi₀).ne'⟩, not_le.1 hi₀⟩
  · intro i _ hi
    linarith [(h1 i hi).1, (h1 i hi).2.1]
  · intro i hi hle
    have := h2 i (lt_of_le_of_ne hle (Finset.mem_filter.1 hi).2)
    linarith [this.1, this.2.1]

/-- **Strictness.** Near `x₀`, let `y ≤ z` satisfy the break-even conditions at prices `p < q`. A
bidder whose coordinate does not move has a value strictly below `q` at `z`. -/
theorem CrossingNear.lt {V : Valuations ι} {x₀ : ι → ℝ} {p₀ ε : ℝ} (hN : CrossingNear V x₀ p₀ ε)
    {y z : ι → ℝ} (hy : y ∈ V.box) (hz : z ∈ V.box) (hyε : dist y x₀ < ε) (hzε : dist z x₀ < ε)
    {p q : ℝ} (hpq : p < q) (hyz : y ≤ z)
    (h1 : ∀ i, y i < z i → V.v i y = p ∧ V.v i z ≤ q ∧ V.v i x₀ = p₀) {i : ι} (hi : y i = z i)
    (hi₀ : V.v i x₀ = p₀) (hip : V.v i y ≤ p) : V.v i z < q := by
  classical
  by_contra hc
  by_cases hP : ∃ j, y j < z j
  · obtain ⟨j, hj⟩ := hP
    refine hN.averaging hz hy hzε hyε (S := insert i (Finset.univ.filter fun i => y i ≠ z i))
      (t := q - p) ?_ ?_ ⟨j, ?_, hj⟩ ?_ ?_ (Or.inr ⟨i, Finset.mem_insert_self _ _, hi.ge⟩)
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi₀
      · exact (h1 k (lt_of_le_of_ne (hyz k) (Finset.mem_filter.1 hk).2)).2.2
    · intro k hk
      by_contra h
      exact hk (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ k, fun h' => h h'.symm⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj.ne⟩)
    · intro k _ hk
      linarith [(h1 k hk).1, (h1 k hk).2.1]
    · intro k hk hle
      rcases Finset.mem_insert.1 hk with rfl | hk
      · linarith [not_lt.1 hc]
      · exact absurd (le_antisymm (hyz k) hle) (Finset.mem_filter.1 hk).2
  · have : y = z := funext fun j => le_antisymm (hyz j) (not_lt.1 fun h => hP ⟨j, h⟩)
    rw [← this] at hc
    linarith [not_lt.1 hc]

/-! ### Extending a solution to higher prices -/

/-- The signal profile with the coordinates `u` for the bidders in `A` and `x₀` for the others. -/
def extendBy (A : Finset ι) [DecidablePred (· ∈ A)] (x₀ : ι → ℝ) (u : A → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ A then u ⟨i, h⟩ else x₀ i

omit [Fintype ι] in
/-- Coordinates in `A`. -/
theorem extendBy_mem {A : Finset ι} [DecidablePred (· ∈ A)] {x₀ : ι → ℝ} {u : A → ℝ} (i : A) :
    extendBy A x₀ u i = u i := by simp [extendBy]

omit [Fintype ι] in
/-- Coordinates outside `A`. -/
theorem extendBy_notMem {A : Finset ι} [DecidablePred (· ∈ A)] {x₀ : ι → ℝ} {u : A → ℝ} {i : ι}
    (hi : i ∉ A) : extendBy A x₀ u i = x₀ i := by simp [extendBy, hi]

/-- `extendBy` does not increase distances. -/
theorem dist_extendBy_le (A : Finset ι) [DecidablePred (· ∈ A)] (x₀ : ι → ℝ) (u v : A → ℝ) :
    dist (extendBy A x₀ u) (extendBy A x₀ v) ≤ dist u v := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases hi : i ∈ A
  · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem, extendBy_mem]
    exact dist_le_pi_dist u v ⟨i, hi⟩
  · rw [extendBy_notMem hi, extendBy_notMem hi, dist_self]
    exact dist_nonneg

/-- The matrix of partial derivatives of the bidders in `A`, all of whom have maximal values, has
dominant averages (Krishna, pp. 139-140). -/
theorem dominantAverage_of_crossing {V : Valuations ι} (hV : V.AverageCrossing) {x : ι → ℝ}
    (hx : x ∈ V.box) {A : Finset ι} (hA : ∀ l ∈ A, IsMaximal V.v x l) :
    DominantAverage (Matrix.of fun i j : A => V.dv i j x) := by
  have hs : ∀ j : ι, ∑ k : A, V.dv k j x = ∑ k ∈ A, V.dv k j x := fun j =>
    Finset.sum_coe_sort A fun k => V.dv k j x
  constructor
  · intro i j hij
    have := hV A x hx hA i i.2 j j.2 fun h => hij (Subtype.ext h)
    simpa only [average, Fintype.card_coe, Matrix.of_apply, hs] using this
  · intro j
    have hc : (0 : ℝ) < A.card := by exact_mod_cast (Finset.card_pos (s := A)).2 ⟨j, j.2⟩
    simp only [Fintype.card_coe, Matrix.of_apply, hs]
    exact mul_pos (one_div_pos.2 hc) (Finset.sum_pos' (fun k _ => V.dv_nonneg k j x hx)
      ⟨j, j.2, V.dv_own_pos j x hx⟩)

/-- **Local existence** (Krishna, pp. 139-140). A solution of the break-even conditions at the price
`p₀` extends to a continuous family of solutions at the prices in `[p₀, p₀ + δ]`. -/
theorem breakEven_extend {V : Valuations ι} (hV : V.AverageCrossing) {c : ι → ℝ} (hc : c ∈ V.box)
    {p₀ : ℝ} {x₀ : ι → ℝ} (h₀ : BreakEvenAt V c p₀ x₀) :
    ∃ δ > 0, ∃ ζ : ℝ → ι → ℝ, ζ p₀ = x₀ ∧ ContinuousOn ζ (Set.Icc p₀ (p₀ + δ)) ∧
      ∀ p ∈ Set.Icc p₀ (p₀ + δ), BreakEvenAt V c p (ζ p) := by
  classical
  have hx : x₀ ∈ V.box := h₀.mem_box hc
  set A : Finset ι := Finset.univ.filter fun i => x₀ i < c i with hAdef
  have hAm : ∀ i, i ∈ A ↔ x₀ i < c i := fun i => by simp [hAdef]
  rcases A.eq_empty_or_nonempty with hA | hA
  · refine ⟨1, one_pos, fun _ => x₀, rfl, continuousOn_const, fun p hp => ⟨h₀.1, h₀.2.1, ?_⟩⟩
    intro i
    refine ⟨(h₀.2.2 i).1.trans hp.1, fun hi => ?_⟩
    rw [← hAm, hA] at hi
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨a₀, ha₀⟩ := hA
  have : Nonempty A := ⟨⟨a₀, ha₀⟩⟩
  have hval : ∀ i ∈ A, V.v i x₀ = p₀ := fun i hi => (h₀.2.2 i).2 ((hAm i).1 hi)
  have hmax : ∀ l ∈ A, IsMaximal V.v x₀ l := fun l hl k =>
    (h₀.2.2 k).1.trans_eq (hval l hl).symm
  obtain ⟨ε₁, hε₁, hN⟩ := crossingNear hV hx fun i => (h₀.2.2 i).1
  -- the linear map and the direction of motion
  set B : Matrix A A ℝ := Matrix.of fun i j : A => V.dv i j x₀ with hB
  have hDA : DominantAverage B := dominantAverage_of_crossing hV hx hmax
  obtain ⟨w, ⟨hw, hBw⟩, -⟩ := lemma_E_1 hDA
  have hinj : Function.Injective B.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    exact hDA.weighted.eq_zero hu
  set L : (A → ℝ) ≃L[ℝ] (A → ℝ) :=
    (LinearEquiv.ofInjectiveEndo B.mulVecLin hinj).toContinuousLinearEquiv with hL
  have hLa : ∀ u, L u = B.mulVec u := fun u => rfl
  set N : ℝ := ((‖(L.symm : (A → ℝ) →L[ℝ] (A → ℝ))‖₊ : NNReal) : ℝ) with hNdef
  have hNpos : 0 < N := by
    rcases L.subsingleton_or_nnnorm_symm_pos with h | h
    · exact absurd (h.elim w 0) fun h0 => (hw ⟨a₀, ha₀⟩).ne' (congrFun h0 _)
    · exact_mod_cast h
  obtain ⟨m, hm0, hmw⟩ : ∃ m > 0, ∀ i, m < w i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    exact ⟨w i / 2, by linarith [hw i], fun k => by
      linarith [hi k (Finset.mem_univ k), hw i]⟩
  set W : ℝ := ‖w‖ + 1 with hWdef
  have hW : 0 < W := by positivity
  -- the constant of the linear approximation
  set κ : ℝ := min (N⁻¹ / 2) (N⁻¹ / 2 * m / W) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ N⁻¹ / 2 := min_le_left _ _
  have hκ2 : κ * W ≤ N⁻¹ / 2 * m := by
    rw [← le_div_iff₀ hW]; exact min_le_right _ _
  obtain ⟨κ', hκ'⟩ : ∃ k : NNReal, (k : ℝ) = κ := ⟨⟨κ, hκ0.le⟩, rfl⟩
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  -- a neighbourhood in which everything holds
  have hev : ∀ᶠ u in nhdsWithin x₀ V.box, (∀ i j, |V.dv i j u - V.dv i j x₀| <
      κ / Fintype.card A) ∧ ∀ k, V.v k x₀ < p₀ → V.v k u < p₀ := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro j
      have := (V.dv_cont i j x₀ hx).tendsto.eventually
        (Metric.ball_mem_nhds (V.dv i j x₀) (div_pos hκ0 hcard))
      exact this
    · rw [Filter.eventually_all]; intro k
      by_cases hk : V.v k x₀ < p₀
      · exact ((V.v_cont k x₀ hx).eventually_lt continuousWithinAt_const hk).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  set s : Set (A → ℝ) := {u | extendBy A x₀ u ∈ V.box ∧ dist (extendBy A x₀ u) x₀ < ε} with hs
  set f : (A → ℝ) → (A → ℝ) := fun u i => V.v i (extendBy A x₀ u) with hf
  have happ : ApproximatesLinearOn f (L : (A → ℝ) →L[ℝ] (A → ℝ)) s κ' := by
    intro u hu v hv
    rw [hκ']
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hκ0.le (norm_nonneg _))).2 fun i => ?_
    obtain ⟨ξ, hξ, hrow⟩ := exists_rows hu.1 hv.1 hu.2 hv.2
    have h1 : f u i - f v i = ∑ j : A, V.dv i j (ξ i) * (u j - v j) := by
      rw [show f u i - f v i = V.v i (extendBy A x₀ u) - V.v i (extendBy A x₀ v) from rfl,
        hrow i, ← Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by
          rw [extendBy_notMem hj, extendBy_notMem hj, sub_self, mul_zero],
        ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun j _ => by rw [extendBy_mem, extendBy_mem]
    have h2 : (L : (A → ℝ) →L[ℝ] (A → ℝ)) (u - v) i = ∑ j : A, V.dv i j x₀ * (u j - v j) := rfl
    have h3 : (f u - f v - (L : (A → ℝ) →L[ℝ] (A → ℝ)) (u - v)) i =
        ∑ j : A, (V.dv i j (ξ i) - V.dv i j x₀) * (u j - v j) := by
      rw [Pi.sub_apply, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3]
    have hξb := hball ⟨Metric.mem_ball.2 ((hξ i).2.trans_le (min_le_right _ _)), (hξ i).1⟩
    calc ‖∑ j : A, (V.dv i j (ξ i) - V.dv i j x₀) * (u j - v j)‖
        ≤ ∑ _j : A, κ / Fintype.card A * ‖u - v‖ := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hξb.1 i j).le (norm_le_pi_norm (u - v) j) (norm_nonneg _)
            (by positivity)
      _ = κ * ‖u - v‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  -- the length of the extension
  obtain ⟨g, hg0, hg⟩ : ∃ g > 0, ∀ i ∈ A, x₀ i + g ≤ c i := by
    obtain ⟨i, hi, hmin⟩ := A.exists_min_image (fun i => c i - x₀ i) ⟨a₀, ha₀⟩
    exact ⟨c i - x₀ i, sub_pos.2 ((hAm i).1 hi), fun k hk => by linarith [hmin k hk]⟩
  set δ := min g (ε / 2) / (W + m) with hδ
  have hWm : 0 < W + m := by positivity
  have hδ0 : 0 < δ := div_pos (lt_min hg0 (by positivity)) hWm
  have hδg : δ * (W + m) ≤ g := by
    rw [hδ, div_mul_cancel₀ _ hWm.ne']; exact min_le_left _ _
  have hδε : δ * (W + m) < ε := by
    rw [hδ, div_mul_cancel₀ _ hWm.ne']; exact (min_le_right _ _).trans_lt (by linarith)
  set u₀ : A → ℝ := fun i => x₀ i with hu₀
  have hext₀ : extendBy A x₀ u₀ = x₀ := by
    funext i
    by_cases hi : i ∈ A
    · simp [extendBy, hu₀]
    · exact extendBy_notMem hi
  have hu₀s : u₀ ∈ s := by
    refine ⟨?_, ?_⟩
    · rw [hext₀]; exact hx
    · rw [hext₀, dist_self]; exact hε0
  have hwW : ∀ i, w i ≤ W := fun i =>
    ((le_abs_self _).trans (norm_le_pi_norm w i)).trans (by simp [hWdef])
  -- the ball around the first-order prediction
  have hbox : ∀ r ∈ Set.Icc 0 δ, ∀ u ∈ Metric.closedBall (u₀ + r • w) (m * r),
      (∀ i : A, x₀ i ≤ u i ∧ u i ≤ c i) ∧ dist u u₀ < ε := by
    intro r hr u hu
    have hui : ∀ i : A, |u i - (x₀ i + r * w i)| ≤ m * r := fun i =>
      (dist_le_pi_dist u (u₀ + r • w) i).trans (Metric.mem_closedBall.1 hu)
    have hrW : r * (W + m) ≤ δ * (W + m) := mul_le_mul_of_nonneg_right hr.2 hWm.le
    have h1 : ∀ i : A, x₀ i ≤ u i ∧ u i ≤ x₀ i + r * (W + m) := by
      intro i
      have h2 := abs_le.1 (hui i)
      have h3 := mul_le_mul_of_nonneg_left (hmw i).le hr.1
      have h4 := mul_le_mul_of_nonneg_left (hwW i) hr.1
      constructor <;> linarith
    refine ⟨fun i => ⟨(h1 i).1, (h1 i).2.trans ?_⟩, ?_⟩
    · linarith [hg i i.2]
    · refine lt_of_le_of_lt ((dist_pi_le_iff (mul_nonneg hr.1 hWm.le)).2 fun i => ?_)
        (hrW.trans_lt hδε)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (h1 i).1)]
      linarith [(h1 i).2]
  have hsub : ∀ r ∈ Set.Icc 0 δ, Metric.closedBall (u₀ + r • w) (m * r) ⊆ s := by
    intro r hr u hu
    obtain ⟨h1, h2⟩ := hbox r hr u hu
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (hx.1 i).trans (h1 ⟨i, hi⟩).1
      · rw [extendBy_notMem hi]; exact hx.1 i
    · by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (h1 ⟨i, hi⟩).2.trans (hc.2 i)
      · rw [extendBy_notMem hi]; exact hx.2 i
    · have h3 := dist_extendBy_le A x₀ u u₀
      rw [hext₀] at h3
      exact h3.trans_lt h2
  have hf₀ : f u₀ = fun _ => p₀ := by
    funext i
    rw [show f u₀ i = V.v i (extendBy A x₀ u₀) from rfl, hext₀]
    exact hval i i.2
  -- the target price is in the image of the ball
  have hsurj : ∀ r ∈ Set.Icc 0 δ, ∃ u ∈ Metric.closedBall (u₀ + r • w) (m * r),
      f u = fun _ => p₀ + r := by
    intro r hr
    have h1 := happ.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse
      (mul_nonneg hm0.le hr.1) (hsub r hr)
    refine h1 (Metric.mem_closedBall.2 ?_)
    rw [hκ', show ((L.toNonlinearRightInverse.nnnorm : NNReal) : ℝ) = N from rfl]
    have hb : u₀ + r • w ∈ s := hsub r hr (Metric.mem_closedBall_self (mul_nonneg hm0.le hr.1))
    have h2 := happ _ hb _ hu₀s
    rw [hκ', add_sub_cancel_left, hf₀] at h2
    have h3 : (L : (A → ℝ) →L[ℝ] (A → ℝ)) (r • w) = fun _ => r := by
      rw [show (L : (A → ℝ) →L[ℝ] (A → ℝ)) (r • w) = B.mulVec (r • w) from rfl,
        Matrix.mulVec_smul, hBw]
      funext i; simp
    rw [h3] at h2
    have h4 : dist (fun _ : A => p₀ + r) (f (u₀ + r • w)) ≤ κ * ‖r • w‖ := by
      rw [dist_comm, dist_eq_norm]
      refine le_trans (le_of_eq (congrArg _ ?_)) h2
      funext i
      simp only [Pi.sub_apply]
      ring
    refine h4.trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    have h5 : κ * (r * ‖w‖) ≤ N⁻¹ / 2 * m * r := by
      calc κ * (r * ‖w‖) = κ * ‖w‖ * r := by ring
        _ ≤ κ * W * r := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ0.le) hr.1
          simp [hWdef]
        _ ≤ _ := mul_le_mul_of_nonneg_right hκ2 hr.1
    refine h5.trans ?_
    have h6 : N⁻¹ / 2 ≤ N⁻¹ - κ := by linarith
    calc N⁻¹ / 2 * m * r = N⁻¹ / 2 * (m * r) := by ring
      _ ≤ (N⁻¹ - κ) * (m * r) := mul_le_mul_of_nonneg_right h6 (mul_nonneg hm0.le hr.1)
  choose! u hu hfu using hsurj
  have hanti : AntilipschitzWith (‖(L.symm : (A → ℝ) →L[ℝ] (A → ℝ))‖₊⁻¹ - κ')⁻¹
      (s.domRestrict f) := by
    refine happ.antilipschitz (Or.inr ?_)
    rw [← NNReal.coe_lt_coe]
    rw [hκ', NNReal.coe_inv, ← hNdef]
    have : 0 < N⁻¹ := inv_pos.2 hNpos
    linarith
  set K : ℝ := (((‖(L.symm : (A → ℝ) →L[ℝ] (A → ℝ))‖₊⁻¹ - κ')⁻¹ : NNReal) : ℝ) with hK
  have hdist : ∀ r ∈ Set.Icc 0 δ, ∀ r' ∈ Set.Icc 0 δ, dist (u r) (u r') ≤ K * dist r r' := by
    intro r hr r' hr'
    have h1 := hanti.le_mul_dist ⟨u r, hsub r hr (hu r hr)⟩ ⟨u r', hsub r' hr' (hu r' hr')⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    change dist (f (u r)) (f (u r')) ≤ _
    rw [hfu r hr, hfu r' hr']
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    simp
  have hmemI : ∀ p ∈ Set.Icc p₀ (p₀ + δ), p - p₀ ∈ Set.Icc 0 δ := fun p hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h00 : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ0.le⟩
  have hzero : extendBy A x₀ (u 0) = x₀ := by
    have := hu 0 h00
    simp only [zero_smul, add_zero, mul_zero, Metric.closedBall_zero, Set.mem_singleton_iff] at this
    rw [this, hext₀]
  refine ⟨δ, hδ0, fun p => extendBy A x₀ (u (p - p₀)), ?_, ?_, ?_⟩
  · simp only [sub_self]; exact hzero
  · refine Metric.continuousOn_iff.2 fun p hp e he => ⟨e / (K + 1), by positivity, ?_⟩
    intro q hq hqp
    have hK0 : 0 ≤ K := NNReal.coe_nonneg _
    have h1 := (dist_extendBy_le A x₀ (u (q - p₀)) (u (p - p₀))).trans
      (hdist _ (hmemI q hq) _ (hmemI p hp))
    rw [show dist (q - p₀) (p - p₀) = dist q p by simp [Real.dist_eq]] at h1
    refine h1.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hqp
    nlinarith [dist_nonneg (x := q) (y := p)]
  · intro p hp
    have hr := hmemI p hp
    have hus := hsub _ hr (hu _ hr)
    have hb := (hbox _ hr _ (hu _ hr)).1
    have hA' : ∀ i ∈ A, V.v i (extendBy A x₀ (u (p - p₀))) = p := by
      intro i hi
      have := congrFun (hfu _ hr) ⟨i, hi⟩
      rw [show f (u (p - p₀)) ⟨i, hi⟩ = V.v i (extendBy A x₀ (u (p - p₀))) from rfl] at this
      rw [this]; ring
    have hle : x₀ ≤ extendBy A x₀ (u (p - p₀)) := by
      intro i
      by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (hb ⟨i, hi⟩).1
      · rw [extendBy_notMem hi]
    refine ⟨hus.1.1, fun i => ?_, fun i => ?_⟩
    · beta_reduce
      by_cases hi : i ∈ A
      · rw [show i = ((⟨i, hi⟩ : A) : ι) from rfl, extendBy_mem]
        exact (hb ⟨i, hi⟩).2
      · rw [extendBy_notMem hi]; exact h₀.2.1 i
    · by_cases hi : i ∈ A
      · exact ⟨(hA' i hi).le, fun _ => hA' i hi⟩
      · refine ⟨?_, fun h => absurd ((hAm i).2 ?_) hi⟩
        · rcases hp.1.eq_or_lt with hpe | hplt
          · simp only [← hpe, sub_self]
            rw [hzero]; exact (h₀.2.2 i).1
          · rcases (h₀.2.2 i).1.lt_or_eq with hlt | heq
            · have := hball ⟨Metric.mem_ball.2 (hus.2.trans_le (min_le_right _ _)), hus.1⟩
              exact (this.2 i hlt).le.trans hp.1
            · refine (hN.lt hx hus.1 (by rw [dist_self]; exact hε₁)
                (hus.2.trans_le (min_le_left _ _)) hplt hle (fun j hj => ?_)
                (extendBy_notMem hi).symm heq heq.le).le
              have hjA : j ∈ A := by
                by_contra hjA
                rw [extendBy_notMem hjA] at hj
                exact lt_irrefl _ hj
              exact ⟨hval j hjA, (hA' j hjA).le, hval j hjA⟩
        · beta_reduce at h
          rwa [extendBy_notMem hi] at h

end Krishna.EnglishEfficiency
