/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.CournotExistence

/-!
# Cournot equilibrium: convergence to the competitive equilibrium

Tirole, *The Theory of Industrial Organization*, §5.7.1.3, pp. 226-228.

**Novshek–Sonnenschein (1978).** Each firm has a U-shaped average cost `C(q)/q` with minimum
`c` at the minimum efficient scale `1`, and `C(0) = 0`; the family `C_α(q) = αC(q/α)`
(`clScaledCost`) has minimum efficient scale `α` (`claim_5_7_m`) and the same minimum average
cost `c` (`footnote_5_27`). With free entry from infinitely many potential firms
(`IsFreeEntryCournot`), the total output of any Cournot equilibrium lies in `[Q* − α, Q*]`,
`P(Q*) = c` (`claim_5_7_n`, with an equilibrium instance `claim_5_7_n_instance`), so it
converges to the competitive output as `α → 0` (`claim_5_7_o`).

**Hart's island example.** A monopolist with ten units (marginal cost `0` up to capacity `10`)
facing `K` islands, each with ten unit-demand consumers of valuations `1, …, 10` (`hartSales`,
`hartRevenue`, uniform price `p`): with one island the maximal revenue is `30`, attained by
selling five units (price `6`) or six units (price `5`) (`claim_5_7_p`); the printed claim that
it sells "only the monopoly quantity 5" is imprecise (`claim_5_7_p_printed`). With at least ten
islands it sells all ten units at price `10` (`claim_5_7_q`). The continuous version:
per-island price and cost `C̃_K(q̃) = C(Kq̃)/K` with marginal cost `C'(Kq̃)` (`claim_5_7_r`).

Cited and not formalised: the existence results of Novshek–Sonnenschein; Allen–Hellwig (1986)
and Vives (1986) (footnote 28).
-/

namespace TIO.ShortRunPriceCompetition

open Filter Topology

/-! ### The Novshek–Sonnenschein example (pp. 226-227) -/

/-- The scaled cost `C_α(q) = αC(q/α)` (Tirole, p. 227). -/
noncomputable def clScaledCost (C : ℝ → ℝ) (α q : ℝ) : ℝ := α * C (q / α)

/-- Average cost of `C_α` at `q` is the average cost of `C` at `q/α`. -/
theorem cl_avg {C : ℝ → ℝ} {α q : ℝ} (hα : α ≠ 0) (hq : q ≠ 0) :
    clScaledCost C α q / q = C (q / α) / (q / α) := by
  unfold clScaledCost
  field_simp

/-- **Footnote 27** (Tirole, §5.7.1.3, p. 227): `min_q C_α(q)/q = min_q C(q/α)/(q/α)`, reached
for `q/α = 1` and equal to `c`. If `C(x)/x ≥ c` for `x > 0` and `C(1) = c`, then for `α > 0`:
`C_α(q)/q = C(q/α)/(q/α)`, `C_α(q)/q ≥ c` for `q > 0`, and `C_α(α)/α = c`. -/
theorem footnote_5_27 {C : ℝ → ℝ} {c α : ℝ} (hα : 0 < α) (hmin : ∀ x, 0 < x → c ≤ C x / x)
    (hC1 : C 1 = c) :
    (∀ q, 0 < q → clScaledCost C α q / q = C (q / α) / (q / α)) ∧
    (∀ q, 0 < q → c ≤ clScaledCost C α q / q) ∧ clScaledCost C α α / α = c := by
  refine ⟨fun q hq => cl_avg hα.ne' hq.ne', fun q hq => ?_, ?_⟩
  · rw [cl_avg hα.ne' hq.ne']
    exact hmin _ (div_pos hq hα)
  · rw [cl_avg hα.ne' hα.ne', div_self hα.ne', hC1, div_one]

/-- **Claim** (Tirole, §5.7.1.3, p. 227): "the MES of `C_α` is `α`". If `1` is the unique
minimum efficient scale of `C` (`C(x)/x > c` for `x > 0`, `x ≠ 1`, and `C(1) = c`), then `α` is
the unique minimum efficient scale of `C_α`. -/
theorem claim_5_7_m {C : ℝ → ℝ} {c α : ℝ} (hα : 0 < α)
    (hstrict : ∀ x, 0 < x → x ≠ 1 → c < C x / x) (hC1 : C 1 = c) :
    clScaledCost C α α / α = c ∧ ∀ q, 0 < q → q ≠ α → c < clScaledCost C α q / q := by
  refine ⟨?_, fun q hq hqα => ?_⟩
  · rw [cl_avg hα.ne' hα.ne', div_self hα.ne', hC1, div_one]
  · rw [cl_avg hα.ne' hq.ne']
    refine hstrict _ (div_pos hq hα) fun h => hqα ?_
    rwa [div_eq_one_iff_eq hα.ne'] at h

/-- A **free-entry Cournot equilibrium** (Tirole, p. 227) with infinitely many potential firms
`i ∈ ℕ`, a common cost `Cf`, and the finite set `E` of firms that may produce (outputs `q i`,
all others produce `0`): no firm in `E` gains by changing its output, and no firm outside `E`
gains by entering with any output (its current profit is `−Cf 0`). -/
def IsFreeEntryCournot (P Cf : ℝ → ℝ) (E : Finset ℕ) (q : ℕ → ℝ) : Prop :=
  (∀ i ∈ E, 0 ≤ q i ∧ ∀ y, 0 ≤ y →
      y * P (∑ k ∈ E, q k - q i + y) - Cf y ≤ q i * P (∑ k ∈ E, q k) - Cf (q i)) ∧
    ∀ j ∉ E, ∀ y, 0 ≤ y → y * P (∑ k ∈ E, q k + y) - Cf y ≤ -Cf 0

/-- **Claim** (Tirole, §5.7.1.3, p. 227): in any free-entry Cournot equilibrium of the economy
with costs `C_α`, total output `Q` lies in `[Q* − α, Q*]`, where `Q* = D(c)` (`P(Q*) = c`) is the
Walrasian output of the limit economy. (Operating firms would lose money if `Q > Q*`; a
nonoperating firm entering at scale `α` would earn `αP(Q + α) − C_α(α) > αc − C_α(α) = 0` if
`Q < Q* − α`.) -/
theorem claim_5_7_n {P C : ℝ → ℝ} {c α Qs : ℝ} (hα : 0 < α) (hP : StrictAntiOn P (Set.Ici 0))
    (hC0 : C 0 = 0) (hmin : ∀ x, 0 < x → c ≤ C x / x) (hC1 : C 1 = c) (hQs : 0 ≤ Qs)
    (hPQs : P Qs = c) {E : Finset ℕ} {q : ℕ → ℝ}
    (heq : IsFreeEntryCournot P (clScaledCost C α) E q) :
    Qs - α ≤ ∑ k ∈ E, q k ∧ ∑ k ∈ E, q k ≤ Qs := by
  have hCf0 : clScaledCost C α 0 = 0 := by simp [clScaledCost, hC0]
  have hQ0 : 0 ≤ ∑ k ∈ E, q k := Finset.sum_nonneg fun i hi => (heq.1 i hi).1
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset E
    have hent := heq.2 j hj α hα.le
    have hCα : clScaledCost C α α = α * c := by
      simp only [clScaledCost, div_self hα.ne', hC1]
    have hPlt : P Qs < P (∑ k ∈ E, q k + α) :=
      hP (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hQs) (by linarith)
    rw [hCα, hCf0] at hent
    rw [hPQs] at hPlt
    nlinarith [mul_lt_mul_of_pos_left hPlt hα]
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, hi, hqi⟩ : ∃ i ∈ E, 0 < q i := by
      by_contra hall
      push Not at hall
      have : ∑ k ∈ E, q k ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hdev := (heq.1 i hi).2 0 le_rfl
    rw [zero_mul, hCf0, sub_zero] at hdev
    have hcost : c * q i ≤ clScaledCost C α (q i) := by
      have h := hmin (q i / α) (div_pos hqi hα)
      rw [le_div_iff₀ (div_pos hqi hα)] at h
      unfold clScaledCost
      have : c * q i = α * (c * (q i / α)) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h hα.le
    have hPlt : P (∑ k ∈ E, q k) < P Qs :=
      hP (Set.mem_Ici.2 hQs) (Set.mem_Ici.2 hQ0) hlt
    rw [hPQs] at hPlt
    nlinarith [mul_lt_mul_of_pos_left hPlt hqi]

/-- A U-shaped average cost: `C(0) = 0` and `C(q) = (q² + 1)/2` for `q ≠ 0` (average cost
`(q + 1/q)/2`, minimum `1` at `q = 1`). -/
noncomputable def clCostU (q : ℝ) : ℝ := if q = 0 then 0 else (q ^ 2 + 1) / 2

/-- **Claim 5.7.n, instance**: `P(Q) = 2 − Q`, `C = clCostU` (so `c = 1`, `Q* = 1`), `α = 1`:
a single firm producing `2/3` is a free-entry Cournot equilibrium, and `2/3 ∈ [0, 1]`. -/
theorem claim_5_7_n_instance :
    StrictAntiOn (fun Q : ℝ => 2 - Q) (Set.Ici 0) ∧ clCostU 0 = 0 ∧
    (∀ x, 0 < x → 1 ≤ clCostU x / x) ∧ (∀ x, 0 < x → x ≠ 1 → 1 < clCostU x / x) ∧
    clCostU 1 = 1 ∧ (fun Q : ℝ => 2 - Q) 1 = 1 ∧
    IsFreeEntryCournot (fun Q => 2 - Q) (clScaledCost clCostU 1) {0} (fun _ => 2 / 3) ∧
    (1 : ℝ) - 1 ≤ ∑ k ∈ ({0} : Finset ℕ), (fun _ => (2 / 3 : ℝ)) k ∧
    ∑ k ∈ ({0} : Finset ℕ), (fun _ => (2 / 3 : ℝ)) k ≤ 1 := by
  have hCf : ∀ y, clScaledCost clCostU 1 y = clCostU y := fun y => by simp [clScaledCost]
  refine ⟨fun x _ y _ h => show 2 - y < 2 - x by linarith, by simp [clCostU], fun x hx => ?_,
    fun x hx hx1 => ?_, by norm_num [clCostU], by norm_num,
    ⟨fun i hi => ⟨by norm_num, fun y hy => ?_⟩,
      fun j _ y hy => ?_⟩, by norm_num, by norm_num⟩
  · rw [le_div_iff₀ hx]
    simp only [clCostU, hx.ne', ↓reduceIte]
    nlinarith [sq_nonneg (x - 1)]
  · rw [lt_div_iff₀ hx]
    simp only [clCostU, hx.ne', ↓reduceIte]
    have := lt_of_le_of_ne (sq_nonneg (x - 1)) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hx1)))
    nlinarith
  · rw [hCf, hCf]
    simp only [Finset.sum_singleton]
    by_cases h0 : y = 0
    · subst h0; norm_num [clCostU]
    · norm_num [clCostU, h0]
      nlinarith [sq_nonneg (y - 2 / 3)]
  · rw [hCf, hCf]
    simp only [Finset.sum_singleton]
    by_cases h0 : y = 0
    · subst h0; norm_num [clCostU]
    · norm_num [clCostU, h0]
      nlinarith [sq_nonneg (y - 4 / 9)]

/-- **Claim** (Tirole, §5.7.1.3, p. 227): "one indeed gets a competitive equilibrium in the
limit when `α` converges to zero". If, for every `α > 0`, total output `Q(α)` lies in
`[Q* − α, Q*]` (as `claim_5_7_n` shows for every free-entry equilibrium), then `Q(α) → Q*` and,
for `P` continuous at `Q*`, the price tends to `P(Q*) = c`. -/
theorem claim_5_7_o {P Q : ℝ → ℝ} {Qs : ℝ} (hQ : ∀ α, 0 < α → Qs - α ≤ Q α ∧ Q α ≤ Qs)
    (hPc : ContinuousAt P Qs) :
    Tendsto Q (𝓝[>] 0) (𝓝 Qs) ∧ Tendsto (fun α => P (Q α)) (𝓝[>] 0) (𝓝 (P Qs)) := by
  have hlow : Tendsto (fun α : ℝ => Qs - α) (𝓝[>] 0) (𝓝 Qs) := by
    have : Tendsto (fun α : ℝ => Qs - α) (𝓝 0) (𝓝 (Qs - 0)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto Q (𝓝[>] 0) (𝓝 Qs) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact (hQ α hα).1
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact (hQ α hα).2
  exact ⟨h1, hPc.tendsto.comp h1⟩

/-- **Claim 5.7.o, instance**: `Q(α) = Q* − α/2`, `P(Q) = 2 − Q`. -/
theorem claim_5_7_o_instance :
    Tendsto (fun α : ℝ => 1 - α / 2) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α : ℝ => 2 - (1 - α / 2)) (𝓝[>] 0) (𝓝 (2 - 1)) :=
  claim_5_7_o (P := fun Q => 2 - Q) (Q := fun α => 1 - α / 2) (Qs := 1)
    (fun α hα => ⟨by linarith, by linarith⟩) (by fun_prop)

/-! ### Hart's island example (pp. 227-228) -/

/-- Number of consumers, over `K` islands each with ten unit-demand consumers of valuations
`1, …, 10`, willing to buy at price `p`. -/
noncomputable def hartDemand (K : ℕ) (p : ℝ) : ℕ :=
  K * ((Finset.Icc 1 10).filter fun v : ℕ => p ≤ (v : ℝ)).card

/-- Units sold at the uniform price `p` by the monopolist with ten units (capacity `10`). -/
noncomputable def hartSales (K : ℕ) (p : ℝ) : ℕ := min 10 (hartDemand K p)

/-- Revenue (= profit, marginal cost `0` up to capacity) at the uniform price `p`. -/
noncomputable def hartRevenue (K : ℕ) (p : ℝ) : ℝ := p * hartSales K p

/-- For `k − 1 < p ≤ k` (`k ≥ 1`) the consumers buying are those with valuation `≥ k`. -/
theorem hart_sales_of (K k : ℕ) {p : ℝ} (hk : 1 ≤ k) (h1 : (k : ℝ) - 1 < p) (h2 : p ≤ k) :
    hartSales K p = min 10 (K * (10 + 1 - k)) := by
  have hf : ((Finset.Icc 1 10).filter fun v : ℕ => p ≤ (v : ℝ)) = Finset.Icc k 10 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨-, hv10⟩, hpv⟩
      refine ⟨?_, hv10⟩
      by_contra hlt
      push Not at hlt
      have : (v : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · rintro ⟨hkv, hv10⟩
      exact ⟨⟨le_trans hk hkv, hv10⟩, h2.trans (by exact_mod_cast hkv)⟩
  rw [hartSales, hartDemand, hf, Nat.card_Icc]

/-- Above the highest valuation nothing is sold. -/
theorem hart_sales_gt (K : ℕ) {p : ℝ} (hp : 10 < p) : hartSales K p = 0 := by
  have hf : ((Finset.Icc 1 10).filter fun v : ℕ => p ≤ (v : ℝ)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun v hv => ?_
    have : (v : ℝ) ≤ 10 := by exact_mod_cast (Finset.mem_Icc.1 hv).2
    linarith
  rw [hartSales, hartDemand, hf, Finset.card_empty, mul_zero, min_eq_right (Nat.zero_le _)]

/-- Ceiling bookkeeping for a price in `(0, 10]`. -/
theorem hart_ceil {p : ℝ} (hp : 0 < p) (hp10 : p ≤ 10) :
    1 ≤ ⌈p⌉₊ ∧ ⌈p⌉₊ ≤ 10 ∧ (⌈p⌉₊ : ℝ) - 1 < p ∧ p ≤ ⌈p⌉₊ := by
  refine ⟨Nat.ceil_pos.2 hp, Nat.ceil_le.2 (by exact_mod_cast hp10), ?_, Nat.le_ceil p⟩
  have := Nat.ceil_lt_add_one hp.le
  linarith

/-- **Claim** (Tirole, §5.7.1.3, p. 227), corrected: Hart's monopolist with ten units facing ten
unit-demand consumers with valuations `10, 9, …, 1` earns at most `30`, and earns `30` exactly by
selling five units (price `6`) or six units (price `5`): the monopoly quantity is `5` or `6`. -/
theorem claim_5_7_p :
    (∀ p : ℝ, hartRevenue 1 p ≤ 30) ∧ hartSales 1 6 = 5 ∧ hartRevenue 1 6 = 30 ∧
    hartSales 1 5 = 6 ∧ hartRevenue 1 5 = 30 ∧
    ∀ p : ℝ, hartRevenue 1 p = 30 → hartSales 1 p = 5 ∨ hartSales 1 p = 6 := by
  have h6 : hartSales 1 6 = 5 := by
    rw [hart_sales_of 1 6 (by norm_num) (by norm_num) (by norm_num)]; decide
  have h5 : hartSales 1 5 = 6 := by
    rw [hart_sales_of 1 5 (by norm_num) (by norm_num) (by norm_num)]; decide
  -- revenue in the three price ranges
  have key : ∀ p : ℝ, 0 < p → p ≤ 10 →
      hartRevenue 1 p ≤ 30 ∧ (hartRevenue 1 p = 30 → hartSales 1 p = 5 ∨ hartSales 1 p = 6) := by
    intro p hp hp10
    obtain ⟨hk1, hk10, hkl, hku⟩ := hart_ceil hp hp10
    have hs := hart_sales_of 1 ⌈p⌉₊ hk1 hkl hku
    unfold hartRevenue
    generalize ⌈p⌉₊ = k at *
    constructor
    · interval_cases k <;> norm_num [hs] at hkl hku ⊢ <;> linarith
    · intro h
      rw [hs] at h ⊢
      interval_cases k <;> norm_num at hkl hku h ⊢ <;> linarith
  refine ⟨fun p => ?_, h6, ?_, h5, ?_, fun p hp => ?_⟩
  · rcases le_or_gt p 0 with h0 | h0
    · unfold hartRevenue
      nlinarith [(Nat.cast_nonneg (hartSales 1 p) : (0 : ℝ) ≤ hartSales 1 p)]
    · rcases le_or_gt p 10 with h10 | h10
      · exact (key p h0 h10).1
      · rw [hartRevenue, hart_sales_gt 1 h10]; norm_num
  · rw [hartRevenue, h6]; norm_num
  · rw [hartRevenue, h5]; norm_num
  · rcases le_or_gt p 0 with h0 | h0
    · unfold hartRevenue at hp
      nlinarith [(Nat.cast_nonneg (hartSales 1 p) : (0 : ℝ) ≤ hartSales 1 p)]
    · rcases le_or_gt p 10 with h10 | h10
      · exact (key p h0 h10).2 hp
      · rw [hartRevenue, hart_sales_gt 1 h10] at hp; norm_num at hp

/-- **Claim** (Tirole, §5.7.1.3, p. 227), as printed: "the monopolist will sell only the monopoly
quantity 5". This is imprecise: selling six units (at price `5`) is equally profitable, so `5` is
not the unique profit-maximizing quantity. -/
theorem claim_5_7_p_printed :
    ¬ ∀ p : ℝ, hartRevenue 1 p = 30 → hartSales 1 p = 5 := by
  intro h
  have := h 5 claim_5_7_p.2.2.2.2.1
  rw [claim_5_7_p.2.2.2.1] at this
  norm_num at this

/-- **Claim** (Tirole, §5.7.1.3, p. 227): "if the consumption side is replicated at least ten
times ..., the monopolist can sell his ten units at price `10`". With `K ≥ 10` islands, price
`10` sells all ten units (to consumers of valuation `10`), for revenue `100`, the maximum
possible: no distortion. -/
theorem claim_5_7_q (K : ℕ) (hK : 10 ≤ K) :
    hartSales K 10 = 10 ∧ hartRevenue K 10 = 100 ∧ ∀ p : ℝ, hartRevenue K p ≤ 100 := by
  have h10 : hartSales K 10 = 10 := by
    rw [hart_sales_of K 10 (by norm_num) (by norm_num) (by norm_num)]
    exact min_eq_left (by omega)
  refine ⟨h10, by rw [hartRevenue, h10]; norm_num, fun p => ?_⟩
  have hs : (hartSales K p : ℝ) ≤ 10 := by exact_mod_cast min_le_left _ _
  have hs0 : (0 : ℝ) ≤ hartSales K p := Nat.cast_nonneg _
  unfold hartRevenue
  rcases le_or_gt p 10 with hp | hp
  · rcases le_or_gt p 0 with h0 | h0
    · nlinarith
    · nlinarith
  · rw [hart_sales_gt K hp]; norm_num

/-- **Claim** (Tirole, §5.7.1.3, pp. 227-228): the continuous island version. With `K > 0`
islands, demand `q = KD(p)` and `P` inverse to `D`, the market price for output `q` is
`P(q/K) = P(q̃)`, `q̃ = q/K`; the per-island cost is `C̃_K(q̃) = C(Kq̃)/K` with marginal cost
`C̃_K'(q̃) = C'(Kq̃)`, which for `K ≥ 1` and nondecreasing `C'` lies above `C'` ("shifts to the
northwest"); `C̃₁ = C`. -/
theorem claim_5_7_r {P D C C' : ℝ → ℝ} {K : ℝ} (hK : 0 < K) (hPD : ∀ p, P (D p) = p)
    (hC : ∀ q, HasDerivAt C (C' q) q) :
    (∀ p, P (K * D p / K) = p) ∧
    (∀ x, HasDerivAt (fun x => C (K * x) / K) (C' (K * x)) x) ∧
    (1 ≤ K → MonotoneOn C' (Set.Ici 0) → ∀ x, 0 ≤ x → C' x ≤ C' (K * x)) ∧
    (fun x => C (1 * x) / 1) = C := by
  refine ⟨fun p => by rw [mul_div_cancel_left₀ _ hK.ne', hPD], fun x => ?_,
    fun hK1 hm x hx => hm (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (by positivity))
      (le_mul_of_one_le_left hx hK1), by funext x; simp⟩
  have := ((hC (K * x)).comp x ((hasDerivAt_id' x).const_mul K)).div_const K
  exact this.congr_deriv (by field_simp)

/-- **Claim 5.7.r, instance**: `D(p) = 1 − p`, `P(Q) = 1 − Q`, `C(q) = q²/2` (`C' = q`), `K = 2`. -/
theorem claim_5_7_r_instance :
    (∀ p : ℝ, 1 - 2 * (1 - p) / 2 = p) ∧
      ∀ x : ℝ, HasDerivAt (fun x => (2 * x) ^ 2 / 2 / 2) (2 * x) x := by
  have h := claim_5_7_r (P := fun Q => 1 - Q) (D := fun p => 1 - p) (C := fun q => q ^ 2 / 2)
    (C' := fun q => q) (K := 2) (by norm_num) (fun p => by ring)
    (fun q => ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by push_cast; ring))
  exact ⟨h.1, h.2.1⟩

end TIO.ShortRunPriceCompetition
