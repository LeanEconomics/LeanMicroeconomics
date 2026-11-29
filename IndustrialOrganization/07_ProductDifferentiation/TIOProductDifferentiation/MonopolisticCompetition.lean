/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.CircularCity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Monopolistic competition

Tirole, *The Theory of Industrial Organization*, §7.2, pp. 287-289.

* `ChamberlinI`, `ChamberlinII`, `ChamberlinIII`, `IsChamberlin` (`claim_7_2_a`): Chamberlin's
  three properties for a symmetric configuration of single-product firms; `chamberlin_instance`:
  independent monopolies with zero profit satisfy all three.
* `salopDemandVec`: the circular-city demand with an arbitrary price vector;
  `mc_salopDemandVec_zero` links it with `salopDemand`. `claim_7_2_a`: the zero-profit
  equilibrium of Salop's model (`f = t/n²`, `p = c + t/n`) satisfies (i) and (ii) but not
  (iii): a price cut by one firm strictly lowers its neighbour's demand.
* `PerfectSymmetry`: the perfect-symmetry axiom of footnote 19; `footnote_7_19_weaker`:
  it follows from (iii); `footnote_7_19`: logit demands (`logitDemand`) satisfy it, and
  `footnote_7_19_logit_not_iii`: they violate (iii), so the axiom is strictly weaker.
* `claim_7_2_b_no_mes`: with `AC = c + f/q` there is no minimum efficient scale;
  `claim_7_2_b`: with a U-shaped average cost and a perfect substitute sold at `p_j`, the only
  output at which firm `i` makes zero (maximal) profit while firm `j` keeps positive sales is
  the efficient scale `q*` at `p = AC(q*)`; `claim_7_2_b_converse`, `claim_7_2_b_instance`.
* `figure_7_3`: tangency of a downward-sloping residual demand with the average-cost curve at
  zero maximal profit implies `q^c < q*` (the "excess capacity" of the conventional wisdom);
  `figure_7_3_instance`. `figure_7_4`: the residual demand for perfect substitutes is flat at
  `p_j` and then decreasing.

Departures (see `docs/corrections.md`): "negligible" in (iii) is formalised as "zero"; the
properties are stated for symmetric configurations, firm `0` being representative.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory Topology

/-! ### Chamberlin's definition (p. 287) -/

/-- Property (i) for a symmetric configuration in which all firms charge `p` (by symmetry
firm `0` is representative): firm `0` faces a downward-sloping demand around `p`. The demand
system `D P j` gives firm `j`'s demand at the price vector `P`. -/
def ChamberlinI (D : (ℕ → ℝ) → ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ ε > 0, StrictAntiOn (fun x => D (Function.update (fun _ => p) 0 x) 0) (Set.Ioo (p - ε) (p + ε))

/-- Property (ii): each firm makes no profit, `(p − c)D − f = 0`. -/
def ChamberlinII (D : (ℕ → ℝ) → ℕ → ℝ) (c f p : ℝ) : Prop :=
  (p - c) * D (fun _ => p) 0 - f = 0

/-- Property (iii), with "negligible" read as "zero": a price change by one firm (firm `0`)
leaves the demand of every other firm `j = 1, …, n − 1` unchanged. -/
def ChamberlinIII (D : (ℕ → ℝ) → ℕ → ℝ) (n : ℕ) (p : ℝ) : Prop :=
  ∀ j ∈ Finset.Ico 1 n, ∀ x, D (Function.update (fun _ => p) 0 x) j = D (fun _ => p) j

/-- **Definition** (Tirole, §7.2, p. 287; Chamberlin 1933). Monopolistic competition: each
firm produces at most one product and (i) faces a downward-sloping demand, (ii) makes no
profit, (iii) has only a negligible effect on the demand of any other firm by changing its
price. -/
def IsChamberlin (D : (ℕ → ℝ) → ℕ → ℝ) (n : ℕ) (c f p : ℝ) : Prop :=
  ChamberlinI D p ∧ ChamberlinII D c f p ∧ ChamberlinIII D n p

/-- The definition is not vacuous: `n` independent monopolies with demand `2 − pⱼ`, zero
marginal cost, fixed cost `1`, all pricing at `1`, satisfy (i)-(iii). -/
theorem chamberlin_instance (n : ℕ) :
    IsChamberlin (fun P j => 2 - P j) n 0 1 1 := by
  refine ⟨⟨1, one_pos, fun u _ v _ huv => ?_⟩, by norm_num [ChamberlinII], ?_⟩
  · simp only [Function.update_self]; linarith
  · intro j hj x
    have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
    simp only [Function.update_of_ne hj0]

/-! ### Salop's zero-profit equilibrium (p. 287) -/

/-- The circular city with an arbitrary price vector: firm `i` sits at `i/n` and charges `P i`;
its demand is the length of the set of consumers for whom it is weakly cheapest among the `n`
firms and affordable (linear transport cost `t`). -/
noncomputable def salopDemandVec (t sbar : ℝ) (n : ℕ) (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  volume.real {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ P i + t * arcDist θ ((i : ℝ) / n) ≤ sbar ∧
    ∀ k ∈ Finset.range n, P i + t * arcDist θ ((i : ℝ) / n) ≤ P k + t * arcDist θ ((k : ℝ) / n)}

/-- Firm `0`'s demand when it charges `q` and every other firm charges `p` is the demand
`salopDemand` of `TIOProductDifferentiation.CircularCity`. -/
theorem mc_salopDemandVec_zero (t sbar : ℝ) (n : ℕ) (q p : ℝ) :
    salopDemandVec t sbar n (Function.update (fun _ => p) 0 q) 0 =
      salopDemand (linT t) sbar n q p := by
  unfold salopDemandVec salopDemand
  congr 1
  ext θ
  simp only [Set.mem_ofPred_eq, Function.update_self, Nat.cast_zero, zero_div, linT]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
    have := h2 k (Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
    rwa [Function.update_of_ne hk0] at this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [Function.update_of_ne hk0.ne']
      exact h2 k (Finset.mem_Ico.2 ⟨hk0, Finset.mem_range.1 hk⟩)

/-- **Claim** (Tirole, §7.2, p. 287). Properties (i) and (ii) are satisfied by the zero-profit
equilibrium of the Salop model (`n ≥ 2` firms, `f = t/n²`, price `c + t/n`, covered market
`c + 3t/(2n) < s̄`), but (iii) is not: if firm `0` cuts its price by `t/n`, the demand of its
neighbour, firm `1`, strictly falls. -/
theorem claim_7_2_a {t c sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : c + 3 * t / (2 * n) < sbar) :
    ChamberlinI (salopDemandVec t sbar n) (c + t / n) ∧
      ChamberlinII (salopDemandVec t sbar n) c (t / n ^ 2) (c + t / n) ∧
      ¬ ChamberlinIII (salopDemandVec t sbar n) n (c + t / n) ∧
      salopDemandVec t sbar n (Function.update (fun _ => c + t / n) 0 (c + t / n - t / n)) 1 <
        salopDemandVec t sbar n (fun _ => c + t / n) 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have htn : 0 < t / n := by positivity
  have h3 : 3 * t / (2 * n) = t / n + t / n / 2 := by field_simp; ring
  set p := c + t / n with hp
  -- the strict fall of firm 1's demand
  have hfall : salopDemandVec t sbar n (Function.update (fun _ => p) 0 (p - t / n)) 1 <
      salopDemandVec t sbar n (fun _ => p) 1 := by
    set A := {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ (fun _ => p) 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤
      sbar ∧ ∀ k ∈ Finset.range n, (fun _ => p) 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤
        (fun _ => p) k + t * arcDist θ ((k : ℝ) / n)} with hA
    set P' := Function.update (fun _ => p) 0 (p - t / n) with hP'
    set B := {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ P' 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤ sbar ∧
      ∀ k ∈ Finset.range n, P' 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤
        P' k + t * arcDist θ ((k : ℝ) / n)} with hB
    have hP'1 : P' 1 = p := Function.update_of_ne one_ne_zero _ _
    have hP'le : ∀ k, P' k ≤ p := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hP', Function.update_self]; linarith
      · rw [hP', Function.update_of_ne hk.ne']
    set I := Set.Ioo (1 / (2 * (n : ℝ))) (1 / n) with hI
    have h1n : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2
    have hhalf : 1 / (2 * (n : ℝ)) = 1 / n / 2 := by field_simp
    have hBA : B ⊆ A := by
      rintro θ ⟨h0, h1, h2⟩
      refine ⟨h0, by rw [hP'1] at h1; exact h1, fun k hk => ?_⟩
      have := h2 k hk
      rw [hP'1] at this
      linarith [hP'le k]
    -- a consumer in `I` is within `1/n − θ` of firm 1, and at least that far from all firms
    have hd1 : ∀ θ ∈ I, arcDist θ (((1 : ℕ) : ℝ) / n) = 1 / n - θ := by
      rintro θ ⟨hθ1, hθ2⟩
      rw [hhalf] at hθ1
      unfold arcDist
      rw [Nat.cast_one, abs_of_neg (by linarith), neg_sub]
      exact min_eq_left (by linarith)
    have hdk : ∀ θ ∈ I, ∀ k ∈ Finset.range n, 1 / n - θ ≤ arcDist θ ((k : ℝ) / n) := by
      rintro θ ⟨hθ1, hθ2⟩ k hk
      rw [hhalf] at hθ1
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
      have hkn' : (k : ℝ) / n ≤ 1 - 1 / n := by
        rw [div_le_iff₀ hnr]; field_simp; linarith
      have hk0 : (0 : ℝ) ≤ k / n := by positivity
      unfold arcDist
      refine le_min ?_ ?_
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [Nat.cast_zero, zero_div, sub_zero]
          rw [abs_of_pos (by linarith)]; linarith
        · have : (1 : ℝ) / n ≤ k / n := by
            gcongr; exact_mod_cast hk
          rw [abs_of_neg (by linarith)]; linarith
      · have : |θ - k / n| ≤ 1 - 1 / n + θ := by
          rw [abs_sub_le_iff]; constructor <;> linarith
        linarith
    have hIA : I ⊆ A := by
      intro θ hθ
      have hθ' := hθ
      obtain ⟨hθ1, hθ2⟩ := hθ'
      rw [hhalf] at hθ1
      refine ⟨⟨by linarith [one_div_pos.2 hnr], by linarith⟩, ?_, fun k hk => ?_⟩
      · simp only
        rw [hd1 θ hθ]
        have : t * (1 / n - θ) ≤ t / n / 2 := by
          have : t * (1 / n - θ) = t / n - t * θ := by ring
          rw [this]; nlinarith
        linarith
      · simp only
        rw [hd1 θ hθ]
        have := hdk θ hθ k hk
        nlinarith
    have hIB : Disjoint B I := by
      rw [Set.disjoint_left]
      rintro θ ⟨_, _, h2⟩ hθ
      have h := h2 0 (Finset.mem_range.2 (by omega))
      rw [hP'1, hd1 θ hθ] at h
      rw [hP', Function.update_self, Nat.cast_zero, zero_div] at h
      obtain ⟨hθ1, hθ2⟩ := hθ
      have hθ0 : 0 ≤ θ := by rw [hhalf] at hθ1; linarith [one_div_pos.2 hnr]
      have harc : arcDist θ 0 ≤ θ := by
        unfold arcDist; rw [sub_zero, abs_of_nonneg hθ0]; exact min_le_left _ _
      have : t * arcDist θ 0 ≤ t * θ := mul_le_mul_of_nonneg_left harc ht.le
      have e : t * (1 / n - θ) = t / n - t * θ := by ring
      have : t * θ < t / n := by
        have := mul_lt_mul_of_pos_left hθ2 ht
        rwa [mul_one_div] at this
      linarith
    have hAfin : volume A ≠ ⊤ :=
      (measure_mono (fun θ hθ => hθ.1) |>.trans_lt measure_Icc_lt_top).ne
    have hBfin : volume B ≠ ⊤ :=
      (measure_mono (fun θ hθ => hθ.1) |>.trans_lt measure_Icc_lt_top).ne
    have hIfin : volume I ≠ ⊤ := measure_Ioo_lt_top.ne
    have hvolI : volume.real I = 1 / n / 2 := by
      rw [hI, Real.volume_real_Ioo_of_le (by rw [hhalf]; linarith [one_div_pos.2 hnr]), hhalf]
      ring
    have hunion : volume.real (B ∪ I) = volume.real B + volume.real I :=
      measureReal_union hIB measurableSet_Ioo hBfin hIfin
    have hmono : volume.real (B ∪ I) ≤ volume.real A :=
      measureReal_mono (Set.union_subset hBA hIA) hAfin
    have hpos : 0 < 1 / (n : ℝ) / 2 := by positivity
    change volume.real B < volume.real A
    linarith
  refine ⟨?_, ?_, fun hIII => ?_, hfall⟩
  · -- (i): local demand `(p + t/n − x)/t`
    refine ⟨min (t / n) (sbar - c - 3 * t / (2 * n)), lt_min htn (by linarith),
      fun u hu v hv huv => ?_⟩
    have hε1 := min_le_left (t / n) (sbar - c - 3 * t / (2 * n))
    have hε2 := min_le_right (t / n) (sbar - c - 3 * t / (2 * n))
    set m := min (t / n) (sbar - c - 3 * t / (2 * n)) with hm
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hv1, hv2⟩ := hv
    rw [h3] at hε2
    simp only
    rw [mc_salopDemandVec_zero, mc_salopDemandVec_zero,
      claim_7_1_k_demand ht hn (by linarith) (by linarith) (by linarith),
      claim_7_1_k_demand ht hn (by linarith) (by linarith) (by linarith)]
    exact div_lt_div_of_pos_right (by linarith) ht
  · -- (ii): zero profit
    unfold ChamberlinII
    have e : (fun _ : ℕ => p) = Function.update (fun _ => p) 0 p := by
      rw [Function.update_eq_self]
    have h2n : t / (2 * n) = t / n / 2 := by field_simp
    rw [e, mc_salopDemandVec_zero, salop_lin_demand_self ht hn (by rw [h3] at hs; linarith),
      hp]
    field_simp
    ring
  · have := hIII 1 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) (p - t / n)
    linarith

/-! ### Footnote 19: the perfect-symmetry axiom (p. 287) -/

/-- **Footnote 19** (Tirole, §7.2, p. 287). The perfect-symmetry (absence-of-localization)
axiom for a demand system `D A j` of `n` goods, where `A i ∈ α` collects good `i`'s
instruments (price, advertising level, ...): a change in good `i`'s instruments does not affect
the ratio of good `j`'s sales to good `k`'s sales, for all `j, k ≠ i` (cross-multiplied, so
that zero sales are allowed). -/
def PerfectSymmetry {α : Type*} (D : (ℕ → α) → ℕ → ℝ) (n : ℕ) (A : ℕ → α) : Prop :=
  ∀ i < n, ∀ x : α, ∀ j < n, ∀ k < n, j ≠ i → k ≠ i →
    D (Function.update A i x) j * D A k = D A j * D (Function.update A i x) k

/-- **Footnote 19** (p. 287): the axiom is implied by property (iii) (no cross effects at all):
it is a weaker property. -/
theorem footnote_7_19_weaker {α : Type*} {D : (ℕ → α) → ℕ → ℝ} {n : ℕ} {A : ℕ → α}
    (h : ∀ i < n, ∀ x : α, ∀ j < n, j ≠ i → D (Function.update A i x) j = D A j) :
    PerfectSymmetry D n A := by
  intro i hi x j hj k hk hji hki
  rw [h i hi x j hj hji, h i hi x k hk hki]

/-- Logit (multinomial) demand: good `j`'s share `exp(v(A j)) / Σₖ exp(v(A k))`. -/
noncomputable def logitDemand {α : Type*} (v : α → ℝ) (n : ℕ) (A : ℕ → α) (j : ℕ) : ℝ :=
  Real.exp (v (A j)) / ∑ k ∈ Finset.range n, Real.exp (v (A k))

/-- **Footnote 19**, instance: logit demands satisfy the perfect-symmetry axiom at every
instrument profile. -/
theorem footnote_7_19 {α : Type*} (v : α → ℝ) (n : ℕ) (A : ℕ → α) :
    PerfectSymmetry (logitDemand v n) n A := by
  intro i _ x j _ k _ hji hki
  unfold logitDemand
  rw [Function.update_of_ne hji, Function.update_of_ne hki]
  ring

/-- Logit demands violate (iii): with two goods priced at `0` (utility `−p`), raising good
`0`'s price to `1` raises good `1`'s demand from `1/2`. So the axiom is strictly weaker than
(iii). -/
theorem footnote_7_19_logit_not_iii :
    logitDemand (fun p : ℝ => -p) 2 (fun _ => 0) 1 = 1 / 2 ∧
      logitDemand (fun p : ℝ => -p) 2 (Function.update (fun _ => 0) 0 1) 1 ≠ 1 / 2 := by
  unfold logitDemand
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.update_self, Function.update_of_ne one_ne_zero, neg_zero, Real.exp_zero]
  refine ⟨by norm_num, fun h => ?_⟩
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  rw [div_eq_iff (by positivity)] at h
  have : Real.exp (-1) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at this
  norm_num at this

/-! ### Excess capacity (p. 288) -/

/-- **Claim** (Tirole, §7.2, p. 288). In the location example the average cost is
`c + f/q`, strictly decreasing for `f > 0`: there is no minimum efficient scale
(`q* = +∞`). -/
theorem claim_7_2_b_no_mes {c f : ℝ} (hf : 0 < f) :
    StrictAntiOn (fun q => c + f / q) (Set.Ioi 0) ∧
      ¬ ∃ qs > 0, ∀ q > 0, c + f / qs ≤ c + f / q := by
  refine ⟨fun u hu v hv huv => ?_, fun ⟨qs, hqs, h⟩ => ?_⟩
  · simp only
    have := div_lt_div_of_pos_left hf (Set.mem_Ioi.1 hu) huv
    linarith
  · have := h (2 * qs) (by linarith)
    have := div_lt_div_of_pos_left hf hqs (show qs < 2 * qs by linarith)
    linarith

/-- **Claim** (Tirole, §7.2, p. 288): the flaw in the excess-capacity argument. Firm `i` has a
U-shaped average cost `AC`, strictly decreasing on `(0, q*]` and strictly increasing on
`[q*, ∞)`. Firm `j` sells the same good at `p_j`, so firm `i`'s residual demand is flat at
`p_j` up to the market demand `D(p_j)` (figure 7.4). If firm `i` produces `qᵢ ∈ (0, D(p_j))`
at `p_j` (so firm `j` keeps the positive quantity `D(p_j) − qᵢ`), makes zero profit there,
and cannot make a positive profit at any output on the flat part, then `qᵢ = q*` and
`p_j = AC(q*)`: firm `i` produces at the efficient scale, with no excess capacity. -/
theorem claim_7_2_b {AC : ℝ → ℝ} {qs pj Dj qi : ℝ} (hqs : 0 < qs)
    (hdec : StrictAntiOn AC (Set.Ioc 0 qs)) (hinc : StrictMonoOn AC (Set.Ici qs))
    (hqi : 0 < qi) (hqiD : qi < Dj) (hzero : (pj - AC qi) * qi = 0)
    (hmax : ∀ q, 0 < q → q < Dj → (pj - AC q) * q ≤ 0) :
    qi = qs ∧ pj = AC qs := by
  have hpj : pj = AC qi := by
    rcases mul_eq_zero.1 hzero with h | h
    · linarith
    · linarith
  -- `AC qs` is the minimum of `AC`
  have hmin : ∀ q, 0 < q → AC qs ≤ AC q := by
    intro q hq
    rcases le_total q qs with h | h
    · rcases h.lt_or_eq with h | h
      · exact (hdec ⟨hq, h.le⟩ ⟨hqs, le_rfl⟩ h).le
      · rw [h]
    · rcases h.lt_or_eq with h | h
      · exact (hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h).le
      · rw [h]
  have hle : ∀ q, 0 < q → q < Dj → pj ≤ AC q := by
    intro q hq hqD
    by_contra hlt
    push Not at hlt
    have := mul_pos (sub_pos.2 hlt) hq
    linarith [hmax q hq hqD]
  rcases lt_or_ge qs Dj with hD | hD
  · -- `q*` is available on the flat part: `p_j ≤ AC(q*) ≤ AC(qᵢ) = p_j`
    have h1 := hle qs hqs hD
    have h2 := hmin qi hqi
    have heq : AC qi = AC qs := by linarith
    refine ⟨?_, by linarith⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hdec ⟨hqi, h.le⟩ ⟨hqs, le_rfl⟩ h]
    · linarith [hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h]
  · -- otherwise a larger output on the flat part has lower average cost
    exfalso
    have hm : AC ((qi + Dj) / 2) < AC qi :=
      hdec ⟨hqi, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith [hle ((qi + Dj) / 2) (by linarith) (by linarith)]

/-- **Claim** (Tirole, §7.2, p. 288), converse: if the flat part extends beyond `q*`
(`q* < D(p_j)`) and `p_j = AC(q*)`, then producing `q*` leaves firm `j` the positive quantity
`D(p_j) − q*`, gives firm `i` zero profit, and no output on the flat part gives positive
profit. -/
theorem claim_7_2_b_converse {AC : ℝ → ℝ} {qs Dj : ℝ} (hqs : 0 < qs)
    (hdec : StrictAntiOn AC (Set.Ioc 0 qs)) (hinc : StrictMonoOn AC (Set.Ici qs))
    (hD : qs < Dj) :
    0 < Dj - qs ∧ (AC qs - AC qs) * qs = 0 ∧
      ∀ q, 0 < q → q < Dj → (AC qs - AC q) * q ≤ 0 := by
  refine ⟨by linarith, by ring, fun q hq _ => mul_nonpos_of_nonpos_of_nonneg ?_ hq.le⟩
  rcases le_total q qs with h | h
  · rcases h.lt_or_eq with h | h
    · linarith [hdec ⟨hq, h.le⟩ ⟨hqs, le_rfl⟩ h]
    · rw [h]; simp
  · rcases h.lt_or_eq with h | h
    · linarith [hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h]
    · rw [h]; simp

/-- The U-shape hypotheses have an instance: `AC(q) = q + 1/q`, with `q* = 1`. -/
theorem claim_7_2_b_instance :
    StrictAntiOn (fun q : ℝ => q + q⁻¹) (Set.Ioc 0 1) ∧
      StrictMonoOn (fun q : ℝ => q + q⁻¹) (Set.Ici 1) := by
  refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
  · obtain ⟨hu0, _⟩ := hu
    obtain ⟨hv0, hv1⟩ := hv
    simp only
    have huv1 : u * v < 1 := by nlinarith
    have e : u + u⁻¹ - (v + v⁻¹) = (v - u) * (1 - u * v) / (u * v) := by field_simp; ring
    have : 0 < (v - u) * (1 - u * v) / (u * v) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  · have hu1 : (1 : ℝ) ≤ u := hu
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    simp only
    have huv1 : 1 < u * v := by nlinarith
    have e : v + v⁻¹ - (u + u⁻¹) = (v - u) * (u * v - 1) / (u * v) := by
      field_simp; ring
    have : 0 < (v - u) * (u * v - 1) / (u * v) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith

/-- **Figure 7.3** (Tirole, §7.2, p. 288): the conventional wisdom. If firm `i`'s residual
inverse demand `P` is downward sloping at `q^c > 0` (`P'(q^c) < 0`), its maximal profit
`(P(q) − AC(q))q` is zero and attained at `q^c` (tangency of residual demand and average
cost), and average cost is differentiable at `q^c` and strictly increasing on `[q*, ∞)`, then
`AC'(q^c) = P'(q^c) < 0` and `q^c < q*`: output falls short of the efficient scale. -/
theorem figure_7_3 {P AC : ℝ → ℝ} {qc qs dP dA : ℝ} (hqc : 0 < qc)
    (hzero : P qc = AC qc) (hle : ∀ q, 0 < q → (P q - AC q) * q ≤ 0)
    (hP : HasDerivAt P dP qc) (hdP : dP < 0) (hA : HasDerivAt AC dA qc)
    (hinc : StrictMonoOn AC (Set.Ici qs)) :
    dA = dP ∧ dA < 0 ∧ qc < qs := by
  have hloc : IsLocalMax (fun q => P q - AC q) qc := by
    filter_upwards [eventually_gt_nhds hqc] with q hq
    have := hle q hq
    have h : P q - AC q ≤ 0 := by
      by_contra h'
      push Not at h'
      linarith [mul_pos h' hq]
    simp only [hzero, sub_self]
    exact h
  have hd := hloc.hasDerivAt_eq_zero (hP.sub hA)
  have heq : dA = dP := by linarith
  refine ⟨heq, by linarith, ?_⟩
  by_contra hge
  push Not at hge
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hA).mono_left
    (nhdsWithin_mono qc (fun y (hy : y ∈ Set.Ioi qc) => ne_of_gt hy))
  have hev : ∀ᶠ y in 𝓝[>] qc, slope AC qc y < 0 ∧ qc < y :=
    (hslope.eventually (gt_mem_nhds (by linarith : dA < 0))).and self_mem_nhdsWithin
  obtain ⟨y, hy, hqy⟩ := hev.exists
  rw [slope_def_field] at hy
  have := hinc (Set.mem_Ici.2 hge) (Set.mem_Ici.2 (by linarith)) hqy
  have : 0 < (AC y - AC qc) / (y - qc) := div_pos (by linarith) (by linarith)
  linarith

/-- The hypotheses of figure 7.3 have an instance: `AC(q) = q + 1/q` (`q* = 1`) and the
residual demand `P(q) = 4 − 3q`, tangent to `AC` at `q^c = 1/2`. -/
theorem figure_7_3_instance :
    (fun q : ℝ => 4 - 3 * q) (1 / 2) = (fun q : ℝ => q + q⁻¹) (1 / 2) ∧
      (∀ q : ℝ, 0 < q → ((4 - 3 * q) - (q + q⁻¹)) * q ≤ 0) ∧
      HasDerivAt (fun q : ℝ => 4 - 3 * q) (-3) (1 / 2) ∧
      HasDerivAt (fun q : ℝ => q + q⁻¹) (1 + -((1 / 2) ^ 2)⁻¹) (1 / 2) ∧
      StrictMonoOn (fun q : ℝ => q + q⁻¹) (Set.Ici 1) := by
  refine ⟨by norm_num, fun q hq => ?_, ?_, ?_, claim_7_2_b_instance.2⟩
  · have e : ((4 - 3 * q) - (q + q⁻¹)) * q = -(2 * q - 1) ^ 2 := by field_simp; ring
    rw [e]; nlinarith [sq_nonneg (2 * q - 1)]
  · have := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).const_sub 4
    simpa using this
  · exact (hasDerivAt_id _).add (hasDerivAt_inv (by norm_num))

/-- **Figure 7.4** (Tirole, §7.2, p. 288): the demand curve for perfectly substitutable goods.
If the market inverse demand `Pm` is strictly decreasing with `Pm(Q) = p_j`, firm `i`'s residual
inverse demand `min(p_j, Pm(q))` is flat at `p_j` up to `Q` and strictly decreasing beyond. -/
theorem figure_7_4 {Pm : ℝ → ℝ} {pj Q : ℝ} (hPm : StrictAnti Pm) (hQ : Pm Q = pj) :
    (∀ q, q ≤ Q → min pj (Pm q) = pj) ∧ StrictAntiOn (fun q => min pj (Pm q)) (Set.Ici Q) := by
  refine ⟨fun q hq => min_eq_left (hQ ▸ hPm.antitone hq), fun u hu v hv huv => ?_⟩
  have hu' : Pm u ≤ pj := hQ ▸ hPm.antitone (Set.mem_Ici.1 hu)
  have hv' : Pm v ≤ pj := hQ ▸ hPm.antitone (Set.mem_Ici.1 hv)
  simp only [min_eq_right hu', min_eq_right hv']
  exact hPm huv

end TIO.ProductDifferentiation
