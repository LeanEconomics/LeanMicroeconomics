/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Exchange
import MWGPositiveEquilibriumTheory.Exercises17BB

/-!
# Existence of competitive equilibrium with endowments on the boundary (O&R, §13.6.1, p. 270)

O&R state (p. 270, citing Arrow and Hahn 1971, Theorem 5, p. 119) that an exchange economy in
which every preference relation is increasing has a competitive equilibrium; endowments need
only satisfy `∑ᵢ ωᵢ ≫ 0`. `ORCore.Exchange` proves this when every `ωᵢ ≫ 0` (`claim_13_6_b`)
and for strictly quasi-concave strongly monotone utilities (`claim_13_6_b_utility`). This
module proves two further cases with only `∑ᵢ ωᵢ ≫ 0`, both from MWG's quasiequilibrium
existence theorem (Proposition 17.BB.2, `proposition_17_BB_2`) for the ownership economy of
`ExchangeEconomy.generalExistenceHyp`:

* `claim_13_6_b_stronglyMonotone`: every `≿ᵢ` strongly monotone (no strict convexity, no
  utility representation). The quasiequilibrium price is `≫ 0` (MWG's small type after
  Proposition 17.BB.1, `smalltype_17_BB_price_pos`); a consumer with positive wealth has the
  cheaper bundle `0` and maximizes his preferences (`proposition_17_BB_1`); a consumer with
  wealth `0` can afford only the bundle `0` at prices `≫ 0`, so maximizes trivially.
* `claim_13_6_b_indecomposable`: each `≿ᵢ` strongly monotone in a nonempty set `Dᵢ` of desired
  goods, and the economy indecomposable in MWG's sense (Exercise 17.BB.2, `exercise_17_BB_2`):
  every quasiequilibrium is then an equilibrium.

Instances: `claim_13_6_b_stronglyMonotone_example` (linear utilities, the second agent owns
nothing, so neither `claim_13_6_b` nor the indecomposable case applies, and linear utilities
are not strictly quasi-concave) and `claim_13_6_b_indecomposable_example` (two agents, each
caring only for the good the other owns: preferences increasing but not strongly monotone,
`exchCrossBox_not_stronglyMonotone`, and no endowment `≫ 0`).

O&R's general statement (increasing preferences only) remains OPEN: it needs Arrow–Hahn's
resource-relatedness argument turning a quasiequilibrium with some zero prices and some
zero-wealth agents into an equilibrium; see the source map.
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-- From a Walrasian equilibrium (MWG 16.B.3) of the ownership economy of
`generalExistenceHyp` with `p ≠ 0` to an O&R competitive equilibrium. -/
theorem ExchangeEconomy.exists_compEq_of_priv (E : ExchangeEconomy ι ℓ)
    {a : MWG.CompetitiveMarkets.Allocation ι Unit ℓ} {p : Fin ℓ → ℝ}
    (h : (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)).IsWalrasEqm a p) (hp : p ≠ 0) :
    ∃ p x, E.IsCompEq p x := by
  have hW : E.toMWG.IsWalrasEqm a.x p :=
    (isWalrasEqm_iff_toPriv E.toMWG isCRSTechnology_nonposOrthant _ a.x p).2
      ⟨a.y (), (h.1 ()).1, h⟩
  obtain ⟨x, hx⟩ := E.exists_compEq_of_walras hW hp
  exact ⟨p, x, hx⟩

/-- **Claim** (O&R, §13.6.1, p. 270), the case of strongly monotone preferences with only
`∑ᵢ ωᵢ ≫ 0` (some agents may own nothing): an exchange economy in which every `≿ᵢ` is strongly
monotone (hence increasing) has a competitive equilibrium. Proof: MWG's quasiequilibrium
(`proposition_17_BB_2`) has prices `≫ 0` (`smalltype_17_BB_price_pos`); agents with positive
wealth maximize (`proposition_17_BB_1`, cheaper bundle `0`), agents with zero wealth can afford
only `0`. Generalises `claim_13_6_b_utility` (no strict convexity, no utility). -/
theorem claim_13_6_b_stronglyMonotone (E : ExchangeEconomy ι ℓ)
    (hsm : ∀ i, PrefStronglyMonotone (nonnegOrthant ℓ) (E.pref i)) :
    ∃ p x, E.IsCompEq p x := by
  have := E.nonempty
  have hH := E.generalExistenceHyp fun i => exch_prefMonotone_of_stronglyMonotone E.hℓ (hsm i)
  obtain ⟨a, p, hq⟩ := MWG.PositiveEquilibriumTheory.proposition_17_BB_2 hH
  have hp0 : ∀ l, 0 ≤ p l :=
    MWG.PositiveEquilibriumTheory.smalltype_17_BB_price_nonneg (hH.Y_fd ()) (hq.2.1 ())
  have hpos : ∀ l, 0 < p l :=
    MWG.PositiveEquilibriumTheory.smalltype_17_BB_price_pos hq hp0 hH.shares.2
      (xh := fun _ => 0) (yh := fun _ => 0) (fun _ _ => le_refl 0) (fun _ => hH.Y_zero ())
      (fun l => by
        simpa [Finset.sum_apply, CoreEconomy.toPriv, ExchangeEconomy.toMWG] using E.total_pos l)
      (fun _ x hx v hv k => add_nonneg (hx k) (hv k)) hH.X_convex hH.rational hH.cont hsm
  refine E.exists_compEq_of_priv ⟨hq.2.1, fun i => ?_, hq.2.2.2⟩ hq.1
  by_cases hw : 0 < (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)).wealth a p i
  · exact MWG.PositiveEquilibriumTheory.proposition_17_BB_1 hq (hH.X_convex i) (hH.rational i)
      (hH.cont i) ⟨0, fun _ => le_refl 0, by rw [dotProduct_zero]; exact hw⟩
  · push Not at hw
    obtain ⟨hxi, hbud, -⟩ := hq.2.2.1 i
    have hzero : ∀ z ∈ nonnegOrthant ℓ,
        p ⬝ᵥ z ≤ (E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)).wealth a p i → z = 0 :=
      fun z hz hzb => funext fun k => by
        have hnn : ∀ l ∈ Finset.univ, 0 ≤ p l * z l := fun l _ => mul_nonneg (hp0 l) (hz l)
        have h1 : ∑ l, p l * z l ≤ 0 := hzb.trans hw
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
          (le_antisymm h1 (Finset.sum_nonneg hnn)) k (Finset.mem_univ k)
        rcases mul_eq_zero.1 hterm with h | h
        · exact absurd h (hpos k).ne'
        · exact h
    refine ⟨⟨hxi, hbud⟩, fun z hz => ?_⟩
    rw [hzero z hz.1 hz.2, hzero _ hxi hbud]
    exact ((E.pref_rational i).1 0 (fun _ => le_refl 0) 0 (fun _ => le_refl 0)).elim id id

/-- **Claim** (O&R, §13.6.1, p. 270), the indecomposable case with only `∑ᵢ ωᵢ ≫ 0`: if each
`≿ᵢ` is strongly monotone in a nonempty set `Dᵢ` of desired goods (so increasing) and the
economy is indecomposable (for every split of the agents into two nonempty groups, someone in
the first desires a good owned by someone in the second; MWG Exercise 17.BB.2), a competitive
equilibrium exists. Proof: MWG's quasiequilibrium (`proposition_17_BB_2`) is an equilibrium by
`exercise_17_BB_2`. -/
theorem claim_13_6_b_indecomposable (E : ExchangeEconomy ι ℓ) (D : ι → Set (Fin ℓ))
    (hD : ∀ i, (D i).Nonempty)
    (hmono : ∀ i, MWG.PositiveEquilibriumTheory.PrefStronglyMonotoneIn (D i) (E.pref i))
    (hind : MWG.PositiveEquilibriumTheory.Indecomposable D E.ω) : ∃ p x, E.IsCompEq p x := by
  have := E.nonempty
  have hH := E.generalExistenceHyp fun i x hx y hy hxy => by
    obtain ⟨l, hl⟩ := hD i
    exact hmono i x hx y hy (fun k _ => (hxy k).le) ⟨l, hl, hxy l⟩
  obtain ⟨a, p, hq⟩ := MWG.PositiveEquilibriumTheory.proposition_17_BB_2 hH
  exact E.exists_compEq_of_priv (MWG.PositiveEquilibriumTheory.exercise_17_BB_2
    (E := E.toMWG.toPriv fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => rfl) (fun _ => rfl)
    hH.rational hH.cont hmono (fun i k => E.ω_mem i k)
    (fun l => by
      simpa [Finset.sum_apply, CoreEconomy.toPriv, ExchangeEconomy.toMWG] using E.total_pos l)
    hind hq) hq.1

/-! ### Instances -/

/-- The endowments `ω₁ = (1, 1)`, `ω₂ = (0, 0)` (the second agent owns nothing). -/
def exchZeroEndow : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

/-- The endowments `exchZeroEndow` are bundles in `ℝ²₊`. -/
theorem exchZeroEndow_mem (i : Fin 2) : exchZeroEndow i ∈ nonnegOrthant 2 := fun k => by
  fin_cases i <;> fin_cases k <;> simp [exchZeroEndow]

/-- The total endowment `(1, 1)` is `≫ 0`. -/
theorem exchZeroEndow_total (k : Fin 2) : 0 < ∑ i, exchZeroEndow i k := by
  fin_cases k <;> simp [exchZeroEndow, Fin.sum_univ_two]

/-- Instance of `claim_13_6_b_stronglyMonotone`: the linear economy with `ω₁ = (1, 1)`,
`ω₂ = (0, 0)` has a competitive equilibrium (no endowment hypothesis of `claim_13_6_b`, no
strict quasi-concavity as in `claim_13_6_b_utility`). -/
theorem claim_13_6_b_stronglyMonotone_example :
    ∃ p x, (linearExchange (by norm_num) exchZeroEndow exchZeroEndow_mem
      exchZeroEndow_total).IsCompEq p x :=
  claim_13_6_b_stronglyMonotone _ fun _ => exchLinU_stronglyMonotone

/-- The utility `x_{i.rev}` of agent `i ∈ {0, 1}` of `exchCrossBox`: he cares only for good
`i.rev` (agent `0` for good `1`, agent `1` for good `0`). -/
def exchCrossU (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := x i.rev

/-- The utilities `exchCrossU i` give convex preferences. -/
theorem exchCrossU_prefConvex (i : Fin 2) :
    PrefConvex (nonnegOrthant 2) (utilityPref (exchCrossU i)) := by
  intro x _ y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant 2 hy.1 hz.1 ha hb hab, ?_⟩
  have h1 : x i.rev ≤ y i.rev := hy.2
  have h2 : x i.rev ≤ z i.rev := hz.2
  change x i.rev ≤ (a • y + b • z) i.rev
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx : a * x i.rev + b * x i.rev = x i.rev := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- The two-agent, two-good economy with `ω₁ = (1, 0)`, `ω₂ = (0, 1)` in which each agent
cares only for the good the other owns (`exchCrossU`). -/
def exchCrossBox : ExchangeEconomy (Fin 2) 2 where
  hℓ := by norm_num
  ω := exchUnitEndow
  ω_mem := exchUnitEndow_mem
  total_pos := exchUnitEndow_total
  pref := fun i => utilityPref (exchCrossU i)
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun i _ _ _ _ hxy => (hxy i.rev).le
  pref_cont := fun i => prefContinuous_utilityPref
    (show Continuous (exchCrossU i) from continuous_apply _).continuousOn
  pref_quasiConcave := exchCrossU_prefConvex

/-- The desired goods of `exchCrossBox`: `Dᵢ = {i.rev}`. -/
def exchCrossD (i : Fin 2) : Set (Fin 2) := {i.rev}

/-- In `exchCrossBox` agent `0`'s preferences are not strongly monotone (more of good `0`
leaves him indifferent), so `claim_13_6_b_stronglyMonotone` does not apply. -/
theorem exchCrossBox_not_stronglyMonotone :
    ¬ PrefStronglyMonotone (nonnegOrthant 2) (exchCrossBox.pref 0) := by
  intro h
  have h0 : (0 : Fin 2 → ℝ) ∈ nonnegOrthant 2 := fun _ => le_refl 0
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := fun k => by
    fin_cases k <;> simp
  have hle : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun k => by
    fin_cases k <;> simp
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun he => by
    simpa using congrFun he 0
  refine (h 0 h0 _ h1 hle hne).2 ?_
  change exchCrossU 0 ![1, 0] ≤ exchCrossU 0 0
  simp [exchCrossU]

/-- Instance of `claim_13_6_b_indecomposable`: `exchCrossBox` (no endowment `≫ 0`, preferences
not strongly monotone) has a competitive equilibrium. -/
theorem claim_13_6_b_indecomposable_example : ∃ p x, exchCrossBox.IsCompEq p x := by
  refine claim_13_6_b_indecomposable exchCrossBox exchCrossD (fun i => ⟨i.rev, rfl⟩)
    (fun i x _ y _ _ hlt => ?_) ?_
  · obtain ⟨l, hl, hxy⟩ := hlt
    have hl' : l = i.rev := hl
    subst hl'
    exact ⟨hxy.le, not_le.2 hxy⟩
  · rintro G ⟨i, hi⟩ ⟨k, hk⟩
    have hki : k = i.rev := by
      fin_cases i <;> fin_cases k <;> simp_all
    subst hki
    refine ⟨i, hi, i.rev, hk, i.rev, rfl, ?_⟩
    change 0 < exchUnitEndow i.rev i.rev
    fin_cases i <;> simp [exchUnitEndow]

end OR.Core
