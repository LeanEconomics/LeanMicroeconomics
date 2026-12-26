/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.PowerNested
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The Engel curve correction

Chambers and Echenique, *Revealed Preference Theory*, Section 5.2.2 (pp. 76-77): Engel curves with
normal demand, the adjusted sequence for a distinguished element, and Proposition 5.1.

The sequence is `k 0, …, k N` (the book's `k_1, …, k_L`, with `N = L - 1`), the distinguished
position is `l ≤ N`. An adjustment is the sequence `m` of incomes; the adjusted bundles are
`e (k j) (m j)`. The equations of the text have a unique solution
(`claim_5_2_2_adjustment_unique`), because Engel curves with normal demand are continuous
(`claim_5_2_2_continuous`). The book states Proposition 5.1 for the last element of the sequence;
it is proved here for every distinguished element (`proposition_5_1_any`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι : Type*} [Fintype ι]

/-- An **Engel curve** for prices `p` through the observed bundle `x`, with normal demand (the
three properties of p. 76), on nonnegative incomes. -/
structure IsEngelCurve (p x : ι → ℝ) (e : ℝ → ι → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ y → 0 ≤ e y
  observed : e (p ⬝ᵥ x) = x
  normal : ∀ y y', 0 ≤ y → y ≤ y' → e y ≤ e y'
  budget : ∀ y, 0 ≤ y → p ⬝ᵥ e y = y

/-- An instance: the ray through a bundle with positive expenditure. -/
theorem isEngelCurve_ray {p x : ι → ℝ} (hx : 0 ≤ x) (h : 0 < p ⬝ᵥ x) :
    IsEngelCurve p x fun y => (y / p ⬝ᵥ x) • x where
  nonneg _ hy := smul_nonneg (div_nonneg hy h.le) hx
  observed := by rw [div_self h.ne', one_smul]
  normal _ _ _ hle := smul_le_smul_of_nonneg_right (div_le_div_of_nonneg_right hle h.le) hx
  budget y _ := by rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne']

/-! ### Continuity and the income equation -/

/-- **Continuity is implied by normality** (Chambers-Echenique, p. 76): the demand for each good is
even Lipschitz in income. -/
theorem claim_5_2_2_continuous {p x : ι → ℝ} (hp : ∀ i, 0 < p i) {e : ℝ → ι → ℝ}
    (he : IsEngelCurve p x e) : ContinuousOn e (Set.Ici 0) := by
  refine continuousOn_pi.2 fun i => ?_
  have key : ∀ y y', 0 ≤ y → y ≤ y' → |e y i - e y' i| ≤ (p i)⁻¹ * |y - y'| := by
    intro y y' hy hle
    have h1 : p ⬝ᵥ (e y' - e y) = y' - y := by
      rw [dotProduct_sub, he.budget y hy, he.budget y' (hy.trans hle)]
    have h2 : p i * (e y' i - e y i) ≤ p ⬝ᵥ (e y' - e y) :=
      Finset.single_le_sum (f := fun i => p i * (e y' - e y) i)
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (he.normal y y' hy hle j)))
        (Finset.mem_univ i)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (he.normal y y' hy hle i)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hle), ← h1, le_inv_mul_iff₀ (hp i)]
    exact h2
  have hlip : LipschitzOnWith (Real.toNNReal (p i)⁻¹) (fun y => e y i) (Set.Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 (hp i)).le]
    rcases le_total y y' with h | h
    · exact key y y' hy h
    · rw [abs_sub_comm, abs_sub_comm y]
      exact key y' y hy' h
  exact hlip.continuousOn

/-- The cost at other prices `q` of the bundles of an Engel curve is strictly increasing. -/
theorem engel_cost_strictMono {p q x : ι → ℝ} (hq : ∀ i, 0 < q i) {e : ℝ → ι → ℝ}
    (he : IsEngelCurve p x e) {y y' : ℝ} (hy : 0 ≤ y) (hlt : y < y') : q ⬝ᵥ e y < q ⬝ᵥ e y' := by
  refine strong_dot_lt hq (lt_of_le_of_ne (he.normal y y' hy hlt.le) fun h => ?_)
  have h1 := he.budget y hy
  rw [h, he.budget y' (hy.trans hlt.le)] at h1
  exact hlt.ne' h1

/-- **The income equation has exactly one solution** (Chambers-Echenique, p. 76): for prices `q` and
an amount `c ≥ 0` there is exactly one income at which the bundle of the Engel curve costs `c` at
the prices `q`. -/
theorem claim_5_2_2_income_equation {p q x : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {e : ℝ → ι → ℝ} (he : IsEngelCurve p x e) {c : ℝ} (hc : 0 ≤ c) :
    ∃! m, 0 ≤ m ∧ q ⬝ᵥ e m = c := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := he.budget 1 zero_le_one
    simp [dotProduct] at this
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => q i / p i
  have hγ : 0 < q i₀ / p i₀ := div_pos (hq _) (hp _)
  have hbig : ∀ m, 0 ≤ m → q i₀ / p i₀ * m ≤ q ⬝ᵥ e m := by
    intro m hm
    have h1 : q i₀ / p i₀ * m = ∑ i, q i₀ / p i₀ * (p i * e m i) := by
      rw [← Finset.mul_sum]
      exact congrArg _ (he.budget m hm).symm
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hp i)).1 (hi₀ i)) (he.nonneg m hm i)
  have hzero : e 0 = 0 := by
    by_contra h
    have h1 := strong_dot_lt hp (lt_of_le_of_ne (he.nonneg 0 le_rfl) (Ne.symm h))
    rw [dotProduct_zero, he.budget 0 le_rfl] at h1
    exact h1.false
  have hM : 0 ≤ c / (q i₀ / p i₀) := div_nonneg hc hγ.le
  have hcont : ContinuousOn (fun m => q ⬝ᵥ e m) (Set.Icc 0 (c / (q i₀ / p i₀))) := by
    have h1 := continuousOn_pi.1 ((claim_5_2_2_continuous hp he).mono
      (fun _ h => h.1 : Set.Icc 0 (c / (q i₀ / p i₀)) ⊆ Set.Ici 0))
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h1 i)
  have hmem : c ∈ Set.Icc (q ⬝ᵥ e 0) (q ⬝ᵥ e (c / (q i₀ / p i₀))) := by
    refine ⟨by simpa [hzero] using hc, ?_⟩
    have := hbig _ hM
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  obtain ⟨m, hm, hmc⟩ := intermediate_value_Icc hM hcont hmem
  refine ⟨m, ⟨hm.1, hmc⟩, fun m' ⟨h0, h1⟩ => ?_⟩
  simp only at hmc
  rcases lt_trichotomy m m' with h | h | h
  · have := engel_cost_strictMono hq he hm.1 h
    linarith
  · exact h.symm
  · have := engel_cost_strictMono hq he h0 h
    linarith

/-! ### The adjusted sequence -/

variable (D : Dataset κ (Orthant ι)) (e : κ → ℝ → ι → ℝ) (k : ℕ → κ) (N l : ℕ)

/-- The incomes `m 0, …, m N` of the adjusted sequence when position `l` is distinguished
(pp. 76-77). The distinguished income is the observed one. Before `l`, the income is the cost of the
next adjusted bundle; after `l`, the previous adjusted bundle costs as much as the present one at
the previous prices. -/
structure IsAdjustment (m : ℕ → ℝ) : Prop where
  nonneg : ∀ j ≤ N, 0 ≤ m j
  base : m l = D.p (k l) ⬝ᵥ D.x (k l)
  before : ∀ j < l, m j = D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1))
  after : ∀ j, l ≤ j → j < N →
    D.p (k j) ⬝ᵥ e (k j) (m j) = D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1))

variable {D e k N l}

/-- **The adjusted sequence exists and is unique** (Chambers-Echenique, pp. 76-77). -/
theorem claim_5_2_2_adjustment_unique (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N) :
    ∃ m, IsAdjustment D e k N l m ∧
      ∀ m', IsAdjustment D e k N l m' → ∀ j ≤ N, m' j = m j := by
  have hcost : ∀ (q y : ι → ℝ), (∀ i, 0 < q i) → 0 ≤ y → 0 ≤ q ⬝ᵥ y := fun q y hq hy =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le (hy i)
  have hm0 : 0 ≤ D.p (k l) ⬝ᵥ D.x (k l) := hcost _ _ (D.price_pos _) (D.mem _)
  -- the income after position `l + i`
  have hsol : ∀ (a b : κ) (y : ℝ), ∃ m, 0 ≤ y →
      0 ≤ m ∧ D.p a ⬝ᵥ e a y = D.p a ⬝ᵥ e b m := by
    intro a b y
    by_cases hy : 0 ≤ y
    · obtain ⟨m, ⟨h0, h1⟩, -⟩ := claim_5_2_2_income_equation (D.price_pos b) (D.price_pos a) (he b)
        (hcost _ _ (D.price_pos a) ((he a).nonneg y hy))
      exact ⟨m, fun _ => ⟨h0, h1.symm⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose sol hsol using hsol
  let bwd : ℕ → ℝ := fun i => Nat.rec (D.p (k l) ⬝ᵥ D.x (k l))
    (fun i r => D.p (k (l - (i + 1))) ⬝ᵥ e (k (l - i)) r) i
  let fwd : ℕ → ℝ := fun i => Nat.rec (D.p (k l) ⬝ᵥ D.x (k l))
    (fun i r => sol (k (l + i)) (k (l + (i + 1))) r) i
  have hb0 : ∀ i, 0 ≤ bwd i := by
    intro i
    induction i with
    | zero => exact hm0
    | succ i ih => exact hcost _ _ (D.price_pos _) ((he _).nonneg _ ih)
  have hf0 : ∀ i, 0 ≤ fwd i := by
    intro i
    induction i with
    | zero => exact hm0
    | succ i ih => exact (hsol _ _ _ ih).1
  let m : ℕ → ℝ := fun j => if j ≤ l then bwd (l - j) else fwd (j - l)
  have hmb : ∀ j, j ≤ l → m j = bwd (l - j) := fun j hj => by simp only [m, hj, ↓reduceIte]
  have hmf : ∀ j, l ≤ j → m j = fwd (j - l) := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · simp only [m, le_refl, ↓reduceIte, Nat.sub_self]
      rfl
    · have : ¬ j ≤ l := by lia
      simp only [m, this, ↓reduceIte]
  have hadj : IsAdjustment D e k N l m := by
    refine ⟨fun j _ => ?_, ?_, fun j hj => ?_, fun j hj _ => ?_⟩
    · rcases le_total j l with h | h
      · rw [hmb j h]; exact hb0 _
      · rw [hmf j h]; exact hf0 _
    · rw [hmb l le_rfl, Nat.sub_self]
      rfl
    · obtain ⟨i, rfl⟩ : ∃ i, l = j + 1 + i := ⟨l - (j + 1), by lia⟩
      rw [hmb j (by lia), hmb (j + 1) (by lia), show j + 1 + i - j = i + 1 by lia,
        show j + 1 + i - (j + 1) = i by lia]
      change D.p (k (j + 1 + i - (i + 1))) ⬝ᵥ e (k (j + 1 + i - i)) (bwd i) = _
      rw [show j + 1 + i - (i + 1) = j by lia, show j + 1 + i - i = j + 1 by lia]
    · obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by lia⟩
      rw [hmf (l + i) (by lia), hmf (l + i + 1) (by lia), show l + i - l = i by lia,
        show l + i + 1 - l = i + 1 by lia]
      exact (hsol (k (l + i)) (k (l + (i + 1))) (fwd i) (hf0 i)).2
  refine ⟨m, hadj, fun m' h' j hj => ?_⟩
  rcases le_total j l with h | h
  · obtain ⟨i, hi⟩ : ∃ i, j + i = l := ⟨l - j, by lia⟩
    clear hj
    induction i generalizing j with
    | zero =>
      obtain rfl : j = l := by lia
      rw [h'.base, hadj.base]
    | succ i ih =>
      rw [h'.before j (by lia), hadj.before j (by lia), ih (j + 1) (by lia) (by lia)]
  · obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by lia⟩
    induction i with
    | zero => rw [add_zero, h'.base, hadj.base]
    | succ i ih =>
      have h1 := ih (by lia) (by lia)
      have h2 := h'.after (l + i) (by lia) (by lia)
      have h3 := hadj.after (l + i) (by lia) (by lia)
      rw [h1] at h2
      exact (claim_5_2_2_income_equation (D.price_pos (k (l + i + 1))) (D.price_pos (k (l + i)))
        (he _) (hcost _ _ (D.price_pos _) ((he _).nonneg _ (hadj.nonneg (l + i) (by lia))))).unique
          ⟨h'.nonneg _ hj, h2.symm⟩ ⟨hadj.nonneg _ hj, h3.symm⟩

/-- The adjusted bundle at the distinguished position is the observed one. -/
theorem IsAdjustment.distinguished (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) {m : ℕ → ℝ}
    (hm : IsAdjustment D e k N l m) : e (k l) (m l) = D.x (k l) := by
  rw [hm.base, (he _).observed]

/-- **The adjusted sequence is a chain of revealed preference** (Chambers-Echenique, pp. 76-77):
every adjusted bundle costs exactly as much as the next one at its own prices, so that
`x̂ 0 ≽ᴿ x̂ 1 ≽ᴿ ⋯ ≽ᴿ x̂ N`. This holds for all sequences. -/
theorem claim_5_2_2_chain (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k))
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m) {j : ℕ} (hj : j < N) :
    D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1)) = D.p (k j) ⬝ᵥ e (k j) (m j) := by
  rcases lt_or_ge j l with h | h
  · rw [← hm.before j h, (he _).budget _ (hm.nonneg j (by lia))]
  · exact (hm.after j h hj).symm

/-! ### Proposition 5.1 -/

/-- Along a chain of revealed preference the adjustment lowers the incomes before the distinguished
position (the induction in the proof of Proposition 5.1). -/
theorem engel_income_before (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N)
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j)) {j : ℕ} (hj : j ≤ l) :
    m j ≤ D.p (k j) ⬝ᵥ D.x (k j) := by
  obtain ⟨i, hi⟩ : ∃ i, j + i = l := ⟨l - j, by lia⟩
  induction i generalizing j with
  | zero =>
    obtain rfl : j = l := by lia
    exact hm.base.le
  | succ i ih =>
    have h1 := ih (j := j + 1) (by lia) (by lia)
    have h2 := (he (k (j + 1))).normal _ _ (hm.nonneg (j + 1) (by lia)) h1
    rw [(he _).observed] at h2
    rw [hm.before j (by lia)]
    exact (strong_dot_le (D.price_pos _) h2).trans (hR j (by lia))

/-- Along a chain of revealed preference the adjustment raises the incomes after the distinguished
position. -/
theorem engel_income_after (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k))
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j)) {j : ℕ} (hj : l ≤ j)
    (hjN : j ≤ N) : D.p (k j) ⬝ᵥ D.x (k j) ≤ m j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by lia⟩
  induction i with
  | zero => exact hm.base.ge
  | succ i ih =>
    rw [show l + (i + 1) = l + i + 1 from rfl] at hjN ⊢
    have h1 := ih (by lia) (by lia)
    by_contra hlt
    rw [not_le] at hlt
    have h2 := engel_cost_strictMono (D.price_pos (k (l + i))) (he (k (l + i + 1)))
      (hm.nonneg _ hjN) hlt
    rw [← hm.after (l + i) (by lia) (by lia), (he _).budget _ (hm.nonneg _ (by lia)),
      (he _).observed] at h2
    linarith [hR (l + i) (by lia)]

/-- **Proposition 5.1 for every distinguished element.** A cycle
`x^{k_0} ≽ᴿ ⋯ ≽ᴿ x^{k_N} ≻ᴿ x^{k_0}` stays one after the adjustment. -/
theorem proposition_5_1_any (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N)
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j))
    (hP : D.p (k N) ⬝ᵥ D.x (k 0) < D.p (k N) ⬝ᵥ D.x (k N)) :
    (∀ j < N, D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1)) ≤ D.p (k j) ⬝ᵥ e (k j) (m j)) ∧
      D.p (k N) ⬝ᵥ e (k 0) (m 0) < D.p (k N) ⬝ᵥ e (k N) (m N) := by
  refine ⟨fun j hj => (claim_5_2_2_chain he hm hj).le, ?_⟩
  have h1 := (he (k 0)).normal _ _ (hm.nonneg 0 (Nat.zero_le _))
    (engel_income_before he hl hm hR (Nat.zero_le l))
  rw [(he _).observed] at h1
  rw [(he (k N)).budget _ (hm.nonneg N le_rfl)]
  exact ((strong_dot_le (D.price_pos _) h1).trans_lt hP).trans_le
    (engel_income_after he hm hR hl le_rfl)

/-- **Proposition 5.1** (Chambers-Echenique, p. 77): if `x^{k_0} ≽ᴿ ⋯ ≽ᴿ x^{k_N} ≻ᴿ x^{k_0}` and
the last element is distinguished, then the adjusted sequence satisfies
`x̂^{k_0} ≽ᴿ ⋯ ≽ᴿ x̂^{k_N} ≻ᴿ x̂^{k_0}`. As in the proof of the book, the last bundle is not
changed and no income is raised. -/
theorem proposition_5_1 (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k))
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N N m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j))
    (hP : D.p (k N) ⬝ᵥ D.x (k 0) < D.p (k N) ⬝ᵥ D.x (k N)) :
    (∀ j < N, D.p (k j) ⬝ᵥ e (k (j + 1)) (m (j + 1)) ≤ D.p (k j) ⬝ᵥ e (k j) (m j)) ∧
      D.p (k N) ⬝ᵥ e (k 0) (m 0) < D.p (k N) ⬝ᵥ e (k N) (m N) ∧
      e (k N) (m N) = D.x (k N) ∧ ∀ j ≤ N, m j ≤ D.p (k j) ⬝ᵥ D.x (k j) :=
  have h := proposition_5_1_any he le_rfl hm hR hP
  ⟨h.1, h.2, hm.distinguished he, fun _ => engel_income_before he le_rfl hm hR⟩

/-- The adjusted sequence as a dataset: the adjusted bundles at the observed prices. -/
def adjustedData (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) {m : ℕ → ℝ}
    (hm : IsAdjustment D e k N l m) : Dataset (Fin (N + 1)) (Orthant ι) where
  x j := e (k j) (m j)
  p j := D.p (k j)
  mem _ := (he _).nonneg _ (hm.nonneg _ (Nat.lt_succ_iff.1 (Fin.is_lt _)))
  price_pos _ := D.price_pos _

/-- **The construction never eliminates a violation of GARP** (Chambers-Echenique, p. 77): if the
sequence violates GARP, the adjusted data violate GARP. -/
theorem claim_5_2_2_never_eliminates (he : ∀ k, IsEngelCurve (D.p k) (D.x k) (e k)) (hl : l ≤ N)
    {m : ℕ → ℝ} (hm : IsAdjustment D e k N l m)
    (hR : ∀ j < N, D.p (k j) ⬝ᵥ D.x (k (j + 1)) ≤ D.p (k j) ⬝ᵥ D.x (k j))
    (hP : D.p (k N) ⬝ᵥ D.x (k 0) < D.p (k N) ⬝ᵥ D.x (k N)) : ¬ (adjustedData he hm).GARP := by
  obtain ⟨h1, h2⟩ := proposition_5_1_any he hl hm hR hP
  rw [Dataset.GARP, claim_1_3_acyclic_iff_no_cycle, not_not]
  exact ⟨N + 1, fun j => e (k j) (m j), by lia,
    fun j hj => ⟨⟨j, by lia⟩, rfl, h1 j (by lia)⟩, ⟨N, by lia⟩, rfl, h2⟩

/-! ### The example of Figure 5.3 -/

/-- The nested data of Figure 5.3(a), with numbers: `(2, 5)` at prices `(1, 2)` and `(15, 6)` at
prices `(2, 1)`; the incomes are 12 and 36. -/
def nestedData : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1, 2] ![2, 1] ![2, 5] ![15, 6] (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)

/-- **Figure 5.3** (Chambers-Echenique, pp. 74-76): the choices at the nested budgets satisfy GARP,
but the choices adjusted along the Engel curves through the observed bundles violate it. The
correction can therefore reveal a violation, and by Proposition 5.1 it never removes one. -/
theorem claim_5_2_2_figure_5_3 : nestedData.GARP ∧
    ∃ (e : Bool → ℝ → Fin 2 → ℝ)
      (he : ∀ k, IsEngelCurve (nestedData.p k) (nestedData.x k) (e k)) (k : ℕ → Bool) (m : ℕ → ℝ)
      (hm : IsAdjustment nestedData e k 1 1 m), ¬ (adjustedData he hm).WARP := by
  have hf : nestedData.p false ⬝ᵥ nestedData.x false = 12 := by
    norm_num [nestedData, grossPair, dotProduct, Fin.sum_univ_two]
  have ht : nestedData.p true ⬝ᵥ nestedData.x true = 36 := by
    norm_num [nestedData, grossPair, dotProduct, Fin.sum_univ_two]
  constructor
  · refine claim_5_2_nested _ fun k l => ?_
    cases k <;> cases l
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ?_)
      rw [hf, ht]
      exact claim_5_2_nested_instance
    · refine Or.inr (Or.inr ?_)
      rw [hf, ht]
      exact claim_5_2_nested_instance
    · exact Or.inl rfl
  · have he : ∀ k, IsEngelCurve (nestedData.p k) (nestedData.x k)
        ((fun k y => (y / nestedData.p k ⬝ᵥ nestedData.x k) • nestedData.x k) k) := by
      intro k
      refine isEngelCurve_ray (nestedData.mem k) ?_
      cases k
      · rw [hf]; norm_num
      · rw [ht]; norm_num
    obtain ⟨m, hm, -⟩ := claim_5_2_2_adjustment_unique (k := fun j => decide (j = 1)) (N := 1)
      (l := 1) he le_rfl
    refine ⟨_, he, _, m, hm, fun hW => ?_⟩
    have h1 : m 1 = 36 := by rw [hm.base]; exact ht
    have h0 : m 0 = 27 := by
      rw [hm.before 0 one_pos, h1]
      norm_num [nestedData, grossPair, dotProduct, Fin.sum_univ_two]
    refine hW 0 1 ?_ ?_
    · norm_num [adjustedData, h0, h1, nestedData, grossPair, dotProduct, Fin.sum_univ_two]
    · norm_num [adjustedData, h0, h1, nestedData, grossPair, dotProduct, Fin.sum_univ_two]

end CE.DemandProduction
