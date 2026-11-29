/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
# Signals: the Holmström-Shavell informativeness theorem, finite version

Tirole, *The Theory of the Firm*, §3, p. 54 (after (14)), and the Remark of §2.2, p. 42.

Profit (the agent's own performance) `i < n` and an extra signal `j < k` (the price of inputs, the
performance of other firms, …) have joint probabilities `g(e)ᵢⱼ` under effort `e`; a scheme
`w(i, j)` gives the manager `∑ᵢⱼ g(e)ᵢⱼ u(w(i, j)) - Φ(e)` (`sigEU`) and costs the shareholders
`∑ᵢⱼ g(e*)ᵢⱼ w(i, j)` (`sigCost`) at the induced effort `e*`. The signal is *uninformative*
(`SigUninformative`, the finite form of (13)-(14)) when the likelihood ratio
`g(e)ᵢⱼ / g(e*)ᵢⱼ` does not depend on `j`.

"The optimal incentive scheme uses the extra information `s` if and only if `s` is informative
about `e` given that `Π` is already available":

* `holmstrom_shavell_if`: if the signal is uninformative, every scheme can be replaced by one
  that ignores the signal, gives the manager the same expected utility under every effort, and
  costs no more (strictly less if the scheme used the signal and `u` is strictly concave);
  `holmstrom_shavell_if_optimal`: every optimal scheme ignores the signal. Any set of efforts.
* `holmstrom_shavell_only_if`: two efforts (high `true`, low `false`, `Φ(low) < Φ(high)`); if the
  signal is informative at some profit level, every feasible scheme that ignores the signal can
  be strictly improved (a perturbation along which the cost falls at first order while the
  participation and incentive constraints improve); `holmstrom_shavell_only_if_optimal`: every
  optimal scheme uses the signal.

The many-agents Remark (p. 42; Baiman-Demski, Holmström): "an agent's optimal wage structure
depends only on his performance if and only if performances are independent". Here `i` is the
agent's performance and `j` the other agent's, whose distribution `r` is unaffected by the agent's
effort.

* `claim_2_2_remark_if`: independent performances, `g(e)ᵢⱼ = p(e)ᵢ rⱼ`: every optimal wage depends
  only on own performance.
* `claim_2_2_remark_only_if`: two performance levels, two efforts that change the distribution of
  own performance: if performances are dependent, the other's performance is informative, so
  every optimal wage depends on it.
* `claim_2_2_remark_counterexample`: with three performance levels the "only if" fails:
  performances are dependent, the other's performance is uninformative, and every optimal wage
  ignores it (correction).
-/

namespace TIO.TheoryOfTheFirm

open Finset Filter Topology

/-- The manager's expected utility `∑ᵢⱼ g(e)ᵢⱼ u(w(i, j)) - Φ(e)`. -/
noncomputable def sigEU {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (Φ : ε → ℝ)
    (u : ℝ → ℝ) (e : ε) (w : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, g e i j * u (w i j) - Φ e

/-- The expected wage `∑ᵢⱼ g(e)ᵢⱼ w(i, j)`. -/
noncomputable def sigCost {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (e : ε)
    (w : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, g e i j * w i j

/-- The scheme `w` induces `e*` (incentive compatibility) and gives the manager at least `U₀`. -/
def SigFeasible {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (Φ : ε → ℝ) (u : ℝ → ℝ)
    (U₀ : ℝ) (es : ε) (w : Fin n → Fin k → ℝ) : Prop :=
  U₀ ≤ sigEU g Φ u es w ∧ ∀ e, sigEU g Φ u e w ≤ sigEU g Φ u es w

/-- The signal is uninformative about effort given profit: the likelihood ratio
`g(e)ᵢⱼ / g(e*)ᵢⱼ` does not depend on `j` (cross-multiplied). -/
def SigUninformative {ε : Type*} {n k : ℕ} (g : ε → Fin n → Fin k → ℝ) (es : ε) : Prop :=
  ∀ e i j j', g e i j * g es i j' = g e i j' * g es i j

/-- **Holmström-Shavell, "if"** (Tirole, §3, p. 54). If the signal is uninformative, any scheme
`w` can be replaced by a scheme `w̄(i)` that ignores the signal, gives the manager the same
expected utility under every effort (so it is feasible whenever `w` is), and costs no more at
`e*`; strictly less if `u` is strictly concave and `w` depends on the signal. Here `u(w̄(i))` is
the conditional expectation of `u(w(i, ·))` given profit `i`. -/
theorem holmstrom_shavell_if {ε : Type*} {n k : ℕ} (hk : 0 < k) {g : ε → Fin n → Fin k → ℝ}
    {Φ : ε → ℝ} {u : ℝ → ℝ} {es : ε} (hpos : ∀ i j, 0 < g es i j)
    (hun : SigUninformative g es) (hu : Continuous u) (hmono : StrictMono u)
    (hconc : ConcaveOn ℝ Set.univ u) (w : Fin n → Fin k → ℝ) :
    ∃ wbar : Fin n → ℝ, (∀ e, sigEU g Φ u e (fun i _ => wbar i) = sigEU g Φ u e w) ∧
      sigCost g es (fun i _ => wbar i) ≤ sigCost g es w ∧
      (StrictConcaveOn ℝ Set.univ u → (∃ i j j', w i j ≠ w i j') →
        sigCost g es (fun i _ => wbar i) < sigCost g es w) := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  set m : Fin n → ℝ := fun i => ∑ j, g es i j with hm
  have hm0 : ∀ i, 0 < m i := fun i => sum_pos (fun j _ => hpos i j) hne
  set V : Fin n → ℝ := fun i => (∑ j, g es i j * u (w i j)) / m i with hV
  -- `V i` lies between the utilities of the smallest and the largest wage
  have hex : ∀ i, ∃ c, u c = V i := by
    intro i
    obtain ⟨jl, _, hjl⟩ := exists_min_image univ (w i) hne
    obtain ⟨jh, _, hjh⟩ := exists_max_image univ (w i) hne
    have hle : w i jl ≤ w i jh := hjl jh (mem_univ _)
    have h1 : u (w i jl) ≤ V i := by
      change u (w i jl) ≤ (∑ j, g es i j * u (w i j)) / m i
      rw [le_div_iff₀ (hm0 i)]
      change u (w i jl) * ∑ j, g es i j ≤ _
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hmono.monotone (hjl j (mem_univ _))) (hpos i j).le
    have h2 : V i ≤ u (w i jh) := by
      change (∑ j, g es i j * u (w i j)) / m i ≤ u (w i jh)
      rw [div_le_iff₀ (hm0 i)]
      change _ ≤ u (w i jh) * ∑ j, g es i j
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_comm (u (w i jh))]
      exact mul_le_mul_of_nonneg_left (hmono.monotone (hjh j (mem_univ _))) (hpos i j).le
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hu.continuousOn ⟨h1, h2⟩
    exact ⟨c, hc⟩
  choose wbar hwbar using hex
  -- the cost: Jensen given profit
  have hq : ∀ i, ∑ j, g es i j / m i = 1 := fun i => by
    rw [← sum_div, div_self (hm0 i).ne']
  have hVq : ∀ i, V i = ∑ j, g es i j / m i * u (w i j) := fun i => by
    change (∑ j, g es i j * u (w i j)) / m i = _
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  have hcost_i : ∀ i, ∑ j, g es i j * wbar i = m i * wbar i := fun i => by rw [← sum_mul]
  have hjensen : ∀ i, wbar i ≤ ∑ j, g es i j / m i * w i j := by
    intro i
    have := hconc.le_map_sum (t := univ) (w := fun j => g es i j / m i) (p := w i)
      (fun j _ => div_nonneg (hpos i j).le (hm0 i).le) (hq i) (fun j _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    rw [← hVq i, ← hwbar i] at this
    exact hmono.le_iff_le.1 this
  have hpt : ∀ i, ∑ j, g es i j * wbar i ≤ ∑ j, g es i j * w i j := by
    intro i
    rw [hcost_i]
    have h := mul_le_mul_of_nonneg_left (hjensen i) (hm0 i).le
    rw [mul_sum] at h
    refine h.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    field_simp [(hm0 i).ne']
  refine ⟨wbar, fun e => ?_, sum_le_sum fun i _ => hpt i, fun hsc ⟨i₀, j, j', hjj⟩ => ?_⟩
  · -- the same expected utility under every effort
    unfold sigEU
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have key : (∑ j, g e i j) * (∑ j', g es i j' * u (w i j')) =
        m i * ∑ j', g e i j' * u (w i j') := by
      rw [hm, sum_mul_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
      have := hun e i j j'
      linear_combination u (w i j') * this
    rw [← sum_mul, hwbar i, hV]
    field_simp [(hm0 i).ne']
    linarith [key]
  · unfold sigCost
    refine sum_lt_sum (fun i _ => hpt i) ⟨i₀, mem_univ _, ?_⟩
    have hs : wbar i₀ < ∑ j, g es i₀ j / m i₀ * w i₀ j := by
      have := (hsc.lt_map_sum_iff_of_pos (t := univ) (w := fun j => g es i₀ j / m i₀)
        (p := w i₀) (fun j _ => div_pos (hpos i₀ j) (hm0 i₀)) (hq i₀)
        (fun j _ => Set.mem_univ _)).2 ⟨j, mem_univ _, j', mem_univ _, hjj⟩
      simp only [smul_eq_mul] at this
      rw [← hVq i₀, ← hwbar i₀] at this
      exact hmono.lt_iff_lt.1 this
    rw [hcost_i]
    have h := mul_lt_mul_of_pos_left hs (hm0 i₀)
    rw [mul_sum] at h
    refine h.trans_le (le_of_eq (sum_congr rfl fun j _ => ?_))
    field_simp [(hm0 i₀).ne']

/-- **Holmström-Shavell, "if"** (Tirole, §3, p. 54), for optimal schemes: if the signal is
uninformative and `u` is strictly concave, every cheapest feasible scheme ignores the signal. -/
theorem holmstrom_shavell_if_optimal {ε : Type*} {n k : ℕ} (hk : 0 < k)
    {g : ε → Fin n → Fin k → ℝ} {Φ : ε → ℝ} {u : ℝ → ℝ} {U₀ : ℝ} {es : ε}
    (hpos : ∀ i j, 0 < g es i j) (hun : SigUninformative g es) (hu : Continuous u)
    (hmono : StrictMono u) (hsc : StrictConcaveOn ℝ Set.univ u) {w : Fin n → Fin k → ℝ}
    (hw : SigFeasible g Φ u U₀ es w)
    (hopt : ∀ w', SigFeasible g Φ u U₀ es w' → sigCost g es w ≤ sigCost g es w') :
    ∀ i j j', w i j = w i j' := by
  obtain ⟨wbar, heu, -, hlt⟩ := holmstrom_shavell_if hk hpos hun hu hmono hsc.concaveOn w (Φ := Φ)
  by_contra h
  push Not at h
  have hfeas : SigFeasible g Φ u U₀ es (fun i _ => wbar i) := by
    refine ⟨?_, fun e => ?_⟩
    · rw [heu]; exact hw.1
    · rw [heu, heu]; exact hw.2 e
  have := hopt _ hfeas
  have := hlt hsc h
  linarith

/-- A bump at the cell `(i', j')`. -/
noncomputable def sigBump {n k : ℕ} (i' : Fin n) (j' : Fin k) (x : ℝ) : Fin n → Fin k → ℝ :=
  fun i j => if i = i' then (if j = j' then x else 0) else 0

theorem sig_sum_bump {n k : ℕ} (c : Fin n → Fin k → ℝ) (i' : Fin n) (j' : Fin k) (x : ℝ) :
    ∑ i, ∑ j, c i j * sigBump i' j' x i j = c i' j' * x := by
  simp [sigBump, mul_ite, sum_ite_eq']

/-- A function with positive derivative at `0` increases to the right of `0`. -/
theorem sig_eventually_gt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hpos : 0 < f') :
    ∀ᶠ t in 𝓝[>] 0, f 0 < f t := by
  have hs := hf.tendsto_slope_zero_right
  filter_upwards [hs.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : (0 : ℝ) < t := htp
  have := (mul_pos_iff_of_pos_left (inv_pos.2 htp')).1 ht
  linarith

/-- The derivative of `t ↦ ∑ᵢⱼ cᵢⱼ u(w̄ᵢ + t aᵢⱼ)` at `0`. -/
theorem sig_hasDerivAt {n k : ℕ} {u du : ℝ → ℝ} (hud : ∀ w, HasDerivAt u (du w) w)
    (c : Fin n → Fin k → ℝ) (wbar : Fin n → ℝ) (a : Fin n → Fin k → ℝ) :
    HasDerivAt (fun t => ∑ i, ∑ j, c i j * u (wbar i + t * a i j))
      (∑ i, ∑ j, c i j * (du (wbar i) * a i j)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  refine HasDerivAt.const_mul (c i j) ?_
  have hl : HasDerivAt (fun t : ℝ => wbar i + t * a i j) (a i j) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (a i j)).const_add (wbar i)).congr_deriv (one_mul _)
  have h2 : HasDerivAt u (du (wbar i)) (wbar i + 0 * a i j) := by simpa using hud (wbar i)
  exact h2.comp 0 hl

/-- **Holmström-Shavell, "only if"** (Tirole, §3, p. 54), two efforts. High effort `true` is
induced, `Φ(false) < Φ(true)`, probabilities are positive and sum to one, `u' > 0` is strictly
decreasing. If the signal is informative at some profit level `i₀` (the likelihood ratio
`g(false)/g(true)` differs at two signals), then every feasible scheme `w̄(i)` that ignores the
signal is strictly more expensive than some other feasible scheme. -/
theorem holmstrom_shavell_only_if {n k : ℕ} {g : Bool → Fin n → Fin k → ℝ} {Φ : Bool → ℝ}
    {u du : ℝ → ℝ} {U₀ : ℝ} (hpos : ∀ e i j, 0 < g e i j)
    (hsum : ∀ e, ∑ i, ∑ j, g e i j = 1) (hΦ : Φ false < Φ true)
    (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w) (hsa : StrictAnti du)
    {i₀ : Fin n} {j₁ j₂ : Fin k}
    (hinf : g false i₀ j₁ * g true i₀ j₂ ≠ g false i₀ j₂ * g true i₀ j₁) {wbar : Fin n → ℝ}
    (hfeas : SigFeasible g Φ u U₀ true fun i _ => wbar i) :
    ∃ w', SigFeasible g Φ u U₀ true w' ∧ sigCost g true w' < sigCost g true fun i _ => wbar i := by
  have humono : StrictMono u := strictMono_of_hasDerivAt_pos hud hdu
  -- orient the two signals: `ρ(ja) < ρ(jb)` with `ρ = g(false)/g(true)` at `i₀`
  obtain ⟨ja, jb, hab⟩ : ∃ ja jb : Fin k,
      g false i₀ ja / g true i₀ ja < g false i₀ jb / g true i₀ jb := by
    rcases lt_or_gt_of_ne hinf with h | h
    · refine ⟨j₁, j₂, ?_⟩
      rw [div_lt_div_iff₀ (hpos _ _ _) (hpos _ _ _)]; linarith
    · refine ⟨j₂, j₁, ?_⟩
      rw [div_lt_div_iff₀ (hpos _ _ _) (hpos _ _ _)]; linarith
  -- the scheme is not constant in profit
  obtain ⟨ilo, ihi, hlohi⟩ : ∃ ilo ihi, wbar ilo < wbar ihi := by
    by_contra hc
    push Not at hc
    have hconst : ∀ i, wbar i = wbar i₀ := fun i => le_antisymm (hc i₀ i) (hc i i₀)
    have hE : ∀ e, sigEU g Φ u e (fun i _ => wbar i) = u (wbar i₀) - Φ e := by
      intro e
      unfold sigEU
      have : ∑ i, ∑ j, g e i j * u (wbar i) = ∑ i, ∑ j, g e i j * u (wbar i₀) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hconst i]
      rw [this]
      simp only [← sum_mul, hsum e, one_mul]
    have := hfeas.2 false
    rw [hE, hE] at this
    linarith
  set κ : Fin n → ℝ := fun i => du (wbar i) with hκ
  have hκ0 : ∀ i, 0 < κ i := fun i => hdu _
  set ρa := g false i₀ ja / g true i₀ ja with hρa
  set ρb := g false i₀ jb / g true i₀ jb with hρb
  set ρlo := g false ilo j₁ / g true ilo j₁ with hρlo
  set ρhi := g false ihi j₁ / g true ihi j₁ with hρhi
  set δ := ρb - ρa with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Δ := ρhi - ρlo
  set γ := 1 / κ ihi - 1 / κ ilo with hγ
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos]
    exact one_div_lt_one_div_of_lt (hκ0 ihi) (hsa hlohi)
  set K := ∑ i, ∑ j, g true i j * (1 / κ i) with hK
  have hK0 : 0 < K := by
    refine sum_pos (fun i _ => sum_pos (fun j _ => mul_pos (hpos _ _ _)
      (one_div_pos.2 (hκ0 i))) ?_) ?_
    · exact ⟨j₁, mem_univ _⟩
    · exact ⟨i₀, mem_univ _⟩
  set c := δ / (2 * (|Δ| + 1)) with hc
  have hc0 : 0 < c := div_pos hδ0 (by positivity)
  set ζ := c * γ / (2 * K) with hζ
  have hζ0 : 0 < ζ := div_pos (mul_pos hc0 hγ0) (by positivity)
  -- the direction
  set a : Fin n → Fin k → ℝ := fun i j =>
    sigBump i₀ ja (1 / (g true i₀ ja * κ i₀)) i j - sigBump i₀ jb (1 / (g true i₀ jb * κ i₀)) i j +
      c * (sigBump ilo j₁ (1 / (g true ilo j₁ * κ ilo)) i j -
        sigBump ihi j₁ (1 / (g true ihi j₁ * κ ihi)) i j) + ζ * (1 / κ i) with ha
  have hlin : ∀ C : Fin n → Fin k → ℝ, ∑ i, ∑ j, C i j * a i j =
      C i₀ ja * (1 / (g true i₀ ja * κ i₀)) - C i₀ jb * (1 / (g true i₀ jb * κ i₀)) +
        c * (C ilo j₁ * (1 / (g true ilo j₁ * κ ilo)) -
          C ihi j₁ * (1 / (g true ihi j₁ * κ ihi))) + ζ * ∑ i, ∑ j, C i j * (1 / κ i) := by
    intro C
    have hpt : ∀ i j, C i j * a i j =
        C i j * sigBump i₀ ja (1 / (g true i₀ ja * κ i₀)) i j -
          C i j * sigBump i₀ jb (1 / (g true i₀ jb * κ i₀)) i j +
          c * (C i j * sigBump ilo j₁ (1 / (g true ilo j₁ * κ ilo)) i j -
            C i j * sigBump ihi j₁ (1 / (g true ihi j₁ * κ ihi)) i j) +
          ζ * (C i j * (1 / κ i)) := by
      intro i j
      simp only [ha]
      ring
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sig_sum_bump]
  -- first-order effects
  have hP : ∑ i, ∑ j, g true i j * (κ i * a i j) = ζ := by
    have := hlin fun i j => g true i j * κ i
    simp only [mul_assoc] at this ⊢
    rw [this]
    have hs : ∑ i, ∑ j, g true i j * (κ i * (1 / κ i)) = 1 := by
      have e : ∀ i j, g true i j * (κ i * (1 / κ i)) = g true i j := fun i j => by
        field_simp [(hκ0 i).ne']
      simp only [e]
      exact hsum true
    rw [hs]
    field_simp [(hpos true i₀ ja).ne', (hpos true i₀ jb).ne', (hpos true ilo j₁).ne',
      (hpos true ihi j₁).ne', (hκ0 i₀).ne', (hκ0 ilo).ne', (hκ0 ihi).ne']
    ring
  have hL : ∑ i, ∑ j, g false i j * (κ i * a i j) = ρa - ρb + c * (ρlo - ρhi) + ζ := by
    have := hlin fun i j => g false i j * κ i
    simp only [mul_assoc] at this ⊢
    rw [this]
    have hs : ∑ i, ∑ j, g false i j * (κ i * (1 / κ i)) = 1 := by
      have e : ∀ i j, g false i j * (κ i * (1 / κ i)) = g false i j := fun i j => by
        field_simp [(hκ0 i).ne']
      simp only [e]
      exact hsum false
    rw [hs, hρa, hρb, hρlo, hρhi]
    field_simp [(hpos true i₀ ja).ne', (hpos true i₀ jb).ne', (hpos true ilo j₁).ne',
      (hpos true ihi j₁).ne', (hκ0 i₀).ne', (hκ0 ilo).ne', (hκ0 ihi).ne']
  have hC : ∑ i, ∑ j, g true i j * a i j = -(c * γ) + ζ * K := by
    rw [hlin, hγ, hK]
    field_simp [(hpos true i₀ ja).ne', (hpos true i₀ jb).ne', (hpos true ilo j₁).ne',
      (hpos true ihi j₁).ne', (hκ0 i₀).ne', (hκ0 ilo).ne', (hκ0 ihi).ne']
    ring
  -- signs
  have hICd : 0 < ζ - (ρa - ρb + c * (ρlo - ρhi) + ζ) := by
    have h1 : c * |Δ| ≤ δ / 2 := by
      rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg Δ]
    have h2 : -(c * |Δ|) ≤ c * Δ := by
      have := neg_abs_le Δ
      nlinarith
    have h3 : c * (ρlo - ρhi) = -(c * Δ) := by ring
    rw [h3]
    linarith
  have hCd : -(c * γ) + ζ * K < 0 := by
    have : ζ * K = c * γ / 2 := by rw [hζ]; field_simp
    rw [this]
    linarith [mul_pos hc0 hγ0]
  -- the perturbed schemes
  set W : ℝ → Fin n → Fin k → ℝ := fun t i j => wbar i + t * a i j with hW
  have hW0 : W 0 = fun i _ => wbar i := by
    funext i j; simp [hW]
  have dP := sig_hasDerivAt hud (g true) wbar a
  have dL := sig_hasDerivAt hud (g false) wbar a
  have dC : HasDerivAt (fun t => ∑ i, ∑ j, g true i j * W t i j)
      (∑ i, ∑ j, g true i j * a i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine HasDerivAt.const_mul _ ?_
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (a i j)).const_add (wbar i)).congr_deriv
      (one_mul _)
  have e1 := sig_eventually_gt dP (by rw [hP]; exact hζ0)
  have e2 := sig_eventually_gt (dP.sub dL)
    (by rw [hP, hL]; exact hICd)
  have e3 := sig_eventually_gt dC.neg (by rw [hC]; linarith)
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  simp only [Pi.sub_apply, Pi.neg_apply, hW, zero_mul, add_zero] at h1 h2 h3
  have hf1 : U₀ ≤ ∑ i, ∑ j, g true i j * u (wbar i) - Φ true := hfeas.1
  have hf2 : ∑ i, ∑ j, g false i j * u (wbar i) - Φ false ≤
      ∑ i, ∑ j, g true i j * u (wbar i) - Φ true := hfeas.2 false
  refine ⟨W t, ⟨?_, fun e => ?_⟩, ?_⟩
  · change U₀ ≤ ∑ i, ∑ j, g true i j * u (wbar i + t * a i j) - Φ true
    linarith
  · cases e
    · change ∑ i, ∑ j, g false i j * u (wbar i + t * a i j) - Φ false ≤
        ∑ i, ∑ j, g true i j * u (wbar i + t * a i j) - Φ true
      linarith
    · exact le_rfl
  · change ∑ i, ∑ j, g true i j * (wbar i + t * a i j) < ∑ i, ∑ j, g true i j * wbar i
    linarith

/-- **Holmström-Shavell, "only if"** (Tirole, §3, p. 54), for optimal schemes: if the signal is
informative, no cheapest feasible scheme ignores it. -/
theorem holmstrom_shavell_only_if_optimal {n k : ℕ} {g : Bool → Fin n → Fin k → ℝ}
    {Φ : Bool → ℝ} {u du : ℝ → ℝ} {U₀ : ℝ} (hpos : ∀ e i j, 0 < g e i j)
    (hsum : ∀ e, ∑ i, ∑ j, g e i j = 1) (hΦ : Φ false < Φ true)
    (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w) (hsa : StrictAnti du)
    {i₀ : Fin n} {j₁ j₂ : Fin k}
    (hinf : g false i₀ j₁ * g true i₀ j₂ ≠ g false i₀ j₂ * g true i₀ j₁)
    {w : Fin n → Fin k → ℝ} (hw : SigFeasible g Φ u U₀ true w)
    (hopt : ∀ w', SigFeasible g Φ u U₀ true w' → sigCost g true w ≤ sigCost g true w') :
    ∃ i j j', w i j ≠ w i j' := by
  by_contra h
  push Not at h
  have hw' : w = fun i _ => w i j₁ := funext fun i => funext fun j => h i j j₁
  rw [hw'] at hw hopt
  obtain ⟨w', hf, hlt⟩ := holmstrom_shavell_only_if hpos hsum hΦ hud hdu hsa hinf hw
  linarith [hopt w' hf]

/-- **Remark** (Tirole, §2.2, p. 42), "if": when the agent's performance `i` and the other agent's
performance `j` are independent, `g(e)ᵢⱼ = p(e)ᵢ rⱼ` (the other's performance is unaffected by
this agent's effort), every optimal wage structure depends only on the agent's own performance. -/
theorem claim_2_2_remark_if {ε : Type*} {n k : ℕ} (hk : 0 < k) {p : ε → Fin n → ℝ}
    {r : Fin k → ℝ} {Φ : ε → ℝ} {u : ℝ → ℝ} {U₀ : ℝ} {es : ε} (hp : ∀ i, 0 < p es i)
    (hr : ∀ j, 0 < r j) (hu : Continuous u) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ Set.univ u) {w : Fin n → Fin k → ℝ}
    (hw : SigFeasible (fun e i j => p e i * r j) Φ u U₀ es w)
    (hopt : ∀ w', SigFeasible (fun e i j => p e i * r j) Φ u U₀ es w' →
      sigCost (fun e i j => p e i * r j) es w ≤ sigCost (fun e i j => p e i * r j) es w') :
    ∀ i j j', w i j = w i j' :=
  holmstrom_shavell_if_optimal hk (fun i j => mul_pos (hp i) (hr j))
    (fun _ _ _ _ => by ring) hu hmono hsc hw hopt

/-- With two own-performance levels, if the other agent's performance has a distribution `r`
unaffected by effort, effort changes the distribution of own performance, and performances are
dependent under high effort, then the other's performance is informative. -/
theorem claim_2_2_remark_informative {k : ℕ} {g : Bool → Fin 2 → Fin k → ℝ}
    (hpos : ∀ e i j, 0 < g e i j) (hmarg : ∀ j, g true 0 j + g true 1 j = g false 0 j + g false 1 j)
    (hown : ∑ j, g true 0 j ≠ ∑ j, g false 0 j) {j₁ j₂ : Fin k}
    (hdep : g true 0 j₁ * g true 1 j₂ ≠ g true 0 j₂ * g true 1 j₁) :
    ∃ i j j', g false i j * g true i j' ≠ g false i j' * g true i j := by
  by_contra h
  push Not at h
  set P0 := ∑ j, g true 0 j
  set P1 := ∑ j, g true 1 j
  set Q0 := ∑ j, g false 0 j
  set Q1 := ∑ j, g false 1 j
  have hP1 : 0 < P1 := sum_pos (fun j _ => hpos _ _ _) ⟨j₁, mem_univ _⟩
  -- summing the uninformativeness identities over `j'`
  have hrow : ∀ i j, g false i j * (∑ j', g true i j') = (∑ j', g false i j') * g true i j := by
    intro i j
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j' _ => by linarith [h i j j']
  have htot : P0 + P1 = Q0 + Q1 := by
    simp only [P0, P1, Q0, Q1, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hmarg j
  have hD : P0 - Q0 ≠ 0 := sub_ne_zero.2 hown
  have hprop : ∀ j, g true 0 j * P1 = g true 1 j * P0 := by
    intro j
    have h0 : g false 0 j * P0 = Q0 * g true 0 j := hrow 0 j
    have h1 : g false 1 j * P1 = Q1 * g true 1 j := hrow 1 j
    have hm := hmarg j
    have : (g true 0 j * P1 - g true 1 j * P0) * (P0 - Q0) = 0 := by
      linear_combination (P0 * P1) * hm + P1 * h0 + P0 * h1 - (g true 1 j * P0) * htot
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hD
  apply hdep
  have a1 := hprop j₁
  have a2 := hprop j₂
  have : (g true 0 j₁ * g true 1 j₂) * P1 = (g true 0 j₂ * g true 1 j₁) * P1 := by
    linear_combination g true 1 j₂ * a1 - g true 1 j₁ * a2
  exact mul_right_cancel₀ hP1.ne' this

/-- **Remark** (Tirole, §2.2, p. 42), "only if", for two own-performance levels and two efforts:
if the other agent's performance has a distribution unaffected by this agent's effort, effort
changes the distribution of own performance, and the performances are dependent, then every
optimal wage structure depends on the other agent's performance. -/
theorem claim_2_2_remark_only_if {k : ℕ} {g : Bool → Fin 2 → Fin k → ℝ} {Φ : Bool → ℝ}
    {u du : ℝ → ℝ} {U₀ : ℝ} (hpos : ∀ e i j, 0 < g e i j)
    (hsum : ∀ e, ∑ i, ∑ j, g e i j = 1) (hΦ : Φ false < Φ true)
    (hmarg : ∀ j, g true 0 j + g true 1 j = g false 0 j + g false 1 j)
    (hown : ∑ j, g true 0 j ≠ ∑ j, g false 0 j) {j₁ j₂ : Fin k}
    (hdep : g true 0 j₁ * g true 1 j₂ ≠ g true 0 j₂ * g true 1 j₁)
    (hud : ∀ w, HasDerivAt u (du w) w) (hdu : ∀ w, 0 < du w) (hsa : StrictAnti du)
    {w : Fin 2 → Fin k → ℝ} (hw : SigFeasible g Φ u U₀ true w)
    (hopt : ∀ w', SigFeasible g Φ u U₀ true w' → sigCost g true w ≤ sigCost g true w') :
    ∃ i j j', w i j ≠ w i j' := by
  obtain ⟨i, j, j', hne⟩ := claim_2_2_remark_informative hpos hmarg hown hdep
  exact holmstrom_shavell_only_if_optimal hpos hsum hΦ hud hdu hsa (i₀ := i) (j₁ := j)
    (j₂ := j') (by intro h; exact hne (by linarith)) hw hopt

/-- The joint distributions of the counterexample: three own-performance levels, two levels of
the other agent's performance. High effort: rows `(1/8, 1/8), (1/8, 1/8), (1/8, 3/8)`; low effort:
`(3/16, 3/16), (1/16, 1/16), (1/8, 3/8)`. -/
noncomputable def sigCex (e : Bool) : Fin 3 → Fin 2 → ℝ :=
  if e then ![![1 / 8, 1 / 8], ![1 / 8, 1 / 8], ![1 / 8, 3 / 8]]
  else ![![3 / 16, 3 / 16], ![1 / 16, 1 / 16], ![1 / 8, 3 / 8]]

/-- **Remark** (Tirole, §2.2, p. 42), counterexample to "only if" with three performance levels.
In `sigCex` the probabilities are positive and sum to one, the other agent's performance has the
same distribution `(3/8, 5/8)` under both efforts, effort changes the distribution of own
performance, and the performances are dependent; yet the other's performance is uninformative,
so (for strictly concave `u`) every optimal wage depends only on own performance. -/
theorem claim_2_2_remark_counterexample :
    (∀ e i j, 0 < sigCex e i j) ∧ (∀ e, ∑ i, ∑ j, sigCex e i j = 1) ∧
      (∀ j, ∑ i, sigCex true i j = ∑ i, sigCex false i j) ∧
      ∑ j, sigCex true 0 j ≠ ∑ j, sigCex false 0 j ∧
      sigCex true 0 0 * sigCex true 2 1 ≠ sigCex true 0 1 * sigCex true 2 0 ∧
      SigUninformative sigCex true ∧
      ∀ {Φ : Bool → ℝ} {u : ℝ → ℝ} {U₀ : ℝ}, Continuous u → StrictMono u →
        StrictConcaveOn ℝ Set.univ u → ∀ w, SigFeasible sigCex Φ u U₀ true w →
        (∀ w', SigFeasible sigCex Φ u U₀ true w' → sigCost sigCex true w ≤ sigCost sigCex true w') →
        ∀ i j j', w i j = w i j' := by
  have hun : SigUninformative sigCex true := by
    intro e i j j'
    cases e <;> fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [sigCex]
  have hpos : ∀ e i j, 0 < sigCex e i j := by
    intro e i j
    cases e <;> fin_cases i <;> fin_cases j <;> norm_num [sigCex]
  refine ⟨hpos, ?_, ?_, ?_, ?_, hun, fun hu hmono hsc w hw hopt =>
    holmstrom_shavell_if_optimal (by norm_num) (hpos true) hun hu hmono hsc hw hopt⟩
  · intro e
    cases e <;> simp [sigCex, Fin.sum_univ_succ] <;> norm_num
  · intro j
    fin_cases j <;> simp [sigCex, Fin.sum_univ_succ] <;> norm_num
  · simp [sigCex, Fin.sum_univ_succ]; norm_num
  · simp [sigCex]; norm_num

/-- `u(w) = -e^{-w}` has derivative `e^{-w}`. -/
theorem sig_negexp_hasDerivAt (w : ℝ) :
    HasDerivAt (fun w => -Real.exp (-w)) (Real.exp (-w)) w := by
  have := (hasDerivAt_neg w).exp.neg
  convert this using 1
  ring

/-- The informative example: high effort rows `(1/8, 1/8), (3/8, 3/8)`; low effort rows
`(1/4, 3/8), (1/4, 1/8)`. -/
noncomputable def sigInf (e : Bool) : Fin 2 → Fin 2 → ℝ :=
  if e then ![![1 / 8, 1 / 8], ![3 / 8, 3 / 8]] else ![![1 / 4, 3 / 8], ![1 / 4, 1 / 8]]

/-- An instance of the hypotheses of `holmstrom_shavell_only_if`: in `sigInf` the signal is
informative at profit level `0`; with `u(w) = -e^{-w}`, `Φ(true) = 1/10`, `Φ(false) = 0` and
`U₀ = -1`, the scheme `w̄ = (0, log 2)` that ignores the signal is feasible; hence it can be
strictly improved by a scheme that uses the signal. -/
theorem holmstrom_shavell_instance :
    ∃ w', SigFeasible sigInf (fun e => if e then 1 / 10 else 0) (fun w => -Real.exp (-w)) (-1)
      true w' ∧ sigCost sigInf true w' <
        sigCost sigInf true fun i _ => (![0, Real.log 2] : Fin 2 → ℝ) i := by
  have hl : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hpos : ∀ e i j, 0 < sigInf e i j := by
    intro e i j
    cases e <;> fin_cases i <;> fin_cases j <;> norm_num [sigInf]
  refine holmstrom_shavell_only_if (du := fun w => Real.exp (-w)) hpos ?_ (by norm_num)
    sig_negexp_hasDerivAt (fun w => Real.exp_pos _)
    (fun x y hxy => Real.exp_lt_exp.2 (neg_lt_neg hxy)) (i₀ := 0) (j₁ := 0) (j₂ := 1)
    (by norm_num [sigInf]) ⟨?_, fun e => ?_⟩
  · intro e
    cases e <;> simp [sigInf, Fin.sum_univ_succ] <;> norm_num
  · simp [sigEU, sigInf, Fin.sum_univ_succ, hl]
    norm_num
  · cases e
    · simp [sigEU, sigInf, Fin.sum_univ_succ, hl]
      norm_num
    · exact le_rfl

/-- An instance of the hypotheses of `holmstrom_shavell_if` (and of `claim_2_2_remark_if`):
independent performances `g(e)ᵢⱼ = p(e)ᵢ/2`, with `u(w) = -e^{-w}`; the signal-dependent scheme
`w(i, j) = j` is strictly improved by a scheme that ignores the signal. -/
theorem holmstrom_shavell_if_instance :
    ∃ wbar : Fin 2 → ℝ, (∀ e, sigEU (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
        (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2))
        (fun e => if e then 1 / 10 else 0) (fun w => -Real.exp (-w)) e (fun i _ => wbar i) =
      sigEU (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
        (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2))
        (fun e => if e then 1 / 10 else 0) (fun w => -Real.exp (-w)) e (fun _ j => (j : ℝ))) ∧
      sigCost (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
        (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2)) true
          (fun i _ => wbar i) <
        sigCost (fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
          (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2)) true
          (fun _ j => (j : ℝ)) := by
  have hsc : StrictConcaveOn ℝ Set.univ fun w : ℝ => -Real.exp (-w) := by
    have hd : deriv (fun w : ℝ => -Real.exp (-w)) = fun w => Real.exp (-w) := by
      funext w
      exact (sig_negexp_hasDerivAt w).deriv
    refine StrictAnti.strictConcaveOn_univ_of_deriv (by fun_prop) ?_
    rw [hd]
    exact fun a b hab => Real.exp_lt_exp.2 (neg_lt_neg hab)
  obtain ⟨wbar, heu, -, hlt⟩ := holmstrom_shavell_if (by norm_num)
    (g := fun (e : Bool) (i : Fin 2) (_ : Fin 2) =>
      (if e then ![1 / 4, 3 / 4] else ![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (1 / 2))
    (es := true) (by intro i j; fin_cases i <;> norm_num) (fun _ _ _ _ => by ring)
    (by fun_prop) (fun x y hxy => by simpa using Real.exp_lt_exp.2 (neg_lt_neg hxy))
    hsc.concaveOn (Φ := fun e => if e then 1 / 10 else 0) fun _ j => (j : ℝ)
  exact ⟨wbar, heu, hlt hsc ⟨0, 0, 1, by norm_num⟩⟩

end TIO.TheoryOfTheFirm
