/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.AlternatingMoves
import TIOShortRunPriceCompetition.RationingRules

/-!
# Markov perfect equilibria: profits bounded away from zero (Tirole, §6.7.2.3-4, pp. 266-268)

The alternating-move price game of `AlternatingMoves.lean` on a finite ordered price grid with
perfect substitutes: industry profit `ind` (`Π(p) = (p − c)D(p) ≥ 0`), firm profit `bsProf`
(all of the market below the rival's price, half at equal prices, nothing above).

**§6.7.2.3 Profits are bounded away from zero.** For a symmetric Markov perfect equilibrium
(solving (6.17)), with `p*` the smallest best reply to `p^m + k`:
Case a, `p* ≥ p^m` (`claim_6_7_j_case_a`): from every price a firm about to move earns at least
`δ²Π(p^m − k)/(1 − δ⁴)`, and one whose rival moves at least `δ³Π(p^m − k)/(1 − δ⁴)`; per period
this tends to `Π(p^m − k)/4` (`claim_6_7_j_case_a_limit`). Case b, `p* < p^m`
(`claim_6_7_j_case_b`): every reaction to `p^m` is `≥ p*` (the step the book leaves implicit),
and `(1 − δ)W(p^m) ≥ (δ/(1 + δ))(Π(p^m) − Π(p*)/2) ≥ (δ/(1 + δ))Π(p^m)/2`. `claim_6_7_j`
combines them for any symmetric MPE. The asymmetric case (`claim_6_7_j_asym`): in EVERY MPE
at least one firm is in Case a or Case b (the firm whose rival does not undercut `p^m + k`
below `p^m`, or else the keener undercutter), with the limit form `claim_6_7_j_asym_limit`
(per-period profit `≥ (1/4 − ε)Π` for `δ` close to 1). Footnote 49 (`footnote_6_49`); the
per-firm reading of "each firm's per-period profit exceeds `(4/7)Π(p^m)`" is refuted
(`claim_6_7_k_per_firm`, `claim_6_7_k_table`).

**§6.7.2.4 Exercise 6.11.** `R*(p) = p̲` for `p̲ < p < p^m`, `p^m` otherwise (`rsR`). On any
grid, `(R*, R*)` is an MPE under the book's definition of `p̲` plus explicit fine-grid and
`δ`-close-to-1 conditions (`exercise_6_11`), with an instance for `D = 1 − p`, `c = 0`, grid
`1/12`, every `δ ∈ [9/10, 1)` (`exercise_6_11_instance`).

**§6.4.1 Remark 1.** With capacities `1/4` each and efficient rationing (`kcSales`,
`kcProfit`), the Table 6.1 strategies are not an MPE for any `δ ∈ [0, 1)`
(`remark_6_4_1_capacity`).

Departures (docs/corrections.md): the bounds of §6.7.2.3 are proved as stated by the proof
(Case b bounds the value at `p^m` only); the `(4/7)`/`(2/3)` focal-price
characterisation and the uniqueness / renegotiation-proofness of `(R*, R*)` are OPEN (cited
Maskin–Tirole 1988).
-/

namespace TIO.DynamicPriceCompetition

open Filter Topology

variable {S : Type*} [Fintype S] [LinearOrder S]

/-- Firm profit on an ordered price grid with perfect substitutes (Tirole, p. 266): with
industry profit `ind p = (p − c)D(p)`, a firm charging `p_k` against `p_h` earns `ind p_k` if
`p_k < p_h`, half of it if `p_k = p_h`, and nothing if `p_k > p_h`. -/
noncomputable def bsProf (ind : S → ℝ) (k h : S) : ℝ :=
  if k < h then ind k else if k = h then ind k / 2 else 0

omit [Fintype S] in
theorem bsProf_of_lt (ind : S → ℝ) {k h : S} (hkh : k < h) : bsProf ind k h = ind k := by
  simp [bsProf, hkh]

omit [Fintype S] in
theorem bsProf_of_gt (ind : S → ℝ) {k h : S} (hkh : h < k) : bsProf ind k h = 0 := by
  simp [bsProf, not_lt.2 hkh.le, hkh.ne']

omit [Fintype S] in
theorem bsProf_nonneg {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) (k h : S) : 0 ≤ bsProf ind k h := by
  unfold bsProf; split_ifs
  · exact hind k
  · linarith [hind k]
  · exact le_rfl

omit [Fintype S] in
theorem bsProf_ge_half {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) {k h : S} (hkh : k ≤ h) :
    ind k / 2 ≤ bsProf ind k h := by
  unfold bsProf; split_ifs with h1 h2
  · linarith [hind k]
  · exact le_rfl
  · exact absurd (lt_of_le_of_ne hkh h2) h1

omit [Fintype S] in
theorem bsProf_le {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) (k h : S) : bsProf ind k h ≤ ind k := by
  unfold bsProf; split_ifs
  · exact le_rfl
  · linarith [hind k]
  · exact hind k

omit [LinearOrder S] in
/-- A lower bound on `W_k` from a lower bound on every price in the support of the reaction. -/
theorem mpb_W_ge {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 prof δ V W α) {k : S} {c : ℝ}
    (hc : ∀ ℓ, 0 < α k ℓ → c ≤ prof k ℓ + δ * V ℓ) : c ≤ W k := by
  rw [hs.2.1 k]
  calc c = ∑ ℓ, α k ℓ * c := by rw [← Finset.sum_mul, hs.2.2.2.2.1 k, one_mul]
    _ ≤ ∑ ℓ, α k ℓ * (prof k ℓ + δ * V ℓ) := Finset.sum_le_sum fun ℓ _ => by
        rcases (hs.2.2.2.2.2 k ℓ).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hc ℓ h0) h0.le

omit [LinearOrder S] in
/-- A price played with positive probability is a best reply (complementary slackness). -/
theorem mpb_support {prof : S → S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 prof δ V W α) {h k : S} (hk : 0 < α h k) : V h = prof k h + δ * W k := by
  have := hs.2.2.1 h k
  rcases mul_eq_zero.1 this with e | e
  · linarith
  · exact absurd e hk.ne'

/-- **§6.7.2.3, Case a** (Tirole, pp. 266-267): if every reaction to `p^m + k` is at least
`p^m` (`p* ≥ p^m`), then from every price a firm about to move earns at least
`δ²Π(p^m − k)/(1 − δ⁴)` and a firm whose rival is about to move at least `δ³Π(p^m − k)/(1 − δ⁴)`
(`lo` plays `p^m − k`, `mm` plays `p^m`, `mp` plays `p^m + k`; only `lo < mm` is used). -/
theorem claim_6_7_j_case_a {ind : S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 (bsProf ind) δ V W α) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {lo mm mp : S} (hlo : lo < mm) (ha : ∀ ℓ, 0 < α mp ℓ → mm ≤ ℓ) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ V h) ∧ ∀ k, δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ W k := by
  have hV4 := hs.2.2.2.1
  have hWmp : δ * (ind lo + δ * W lo) ≤ W mp := mpb_W_ge hs fun ℓ hℓ => by
    have h1 := hV4 ℓ lo
    rw [bsProf_of_lt ind (lt_of_lt_of_le hlo (ha ℓ hℓ))] at h1
    have h2 := bsProf_nonneg hind mp ℓ
    nlinarith
  have hV1 : ∀ h, δ ^ 2 * (ind lo + δ * W lo) ≤ V h := fun h => by
    have h1 := hV4 h mp
    have h2 := bsProf_nonneg hind mp h
    have h3 := mul_le_mul_of_nonneg_left hWmp hδ0
    nlinarith
  have hW1 : ∀ k, δ ^ 3 * (ind lo + δ * W lo) ≤ W k := fun k => mpb_W_ge hs fun ℓ _ => by
    have h2 := bsProf_nonneg hind k ℓ
    have h3 := mul_le_mul_of_nonneg_left (hV1 ℓ) hδ0
    nlinarith
  have h4 : 0 < 1 - δ ^ 4 := by
    have : δ ^ 4 < 1 := pow_lt_one₀ hδ0 hδ1 (by norm_num)
    linarith
  have hWlo : δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ W lo := by
    rw [div_le_iff₀ h4]; have := hW1 lo; nlinarith
  have key : δ * (δ ^ 3 * ind lo / (1 - δ ^ 4)) ≤ δ * W lo := mul_le_mul_of_nonneg_left hWlo hδ0
  have e1 : δ ^ 2 * ind lo / (1 - δ ^ 4) =
      δ ^ 2 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  have e2 : δ ^ 3 * ind lo / (1 - δ ^ 4) =
      δ ^ 3 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  refine ⟨fun h => ?_, fun k => ?_⟩
  · rw [e1]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hV1 h)
  · rw [e2]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hW1 k)

/-- **§6.7.2.3, Case a, the book's form** (p. 267): `δ²/(1 − δ⁴) = (δ²/(1 + δ + δ² + δ³))/(1 − δ)`,
and the per-period profit `(1 − δ)·δ²Π/(1 − δ⁴) → Π/4` as `δ → 1`. -/
theorem claim_6_7_j_case_a_limit :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → δ ^ 2 / (1 - δ ^ 4) = δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3) / (1 - δ)) ∧
    Tendsto (fun δ : ℝ => δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3)) (𝓝 1) (𝓝 (1 / 4)) := by
  refine ⟨fun δ _ _ => ?_, ?_⟩
  · have e : 1 - δ ^ 4 = (1 + δ + δ ^ 2 + δ ^ 3) * (1 - δ) := by ring
    rw [e, div_div]
  · have hc : ContinuousAt (fun δ : ℝ => δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    convert hc.tendsto using 2
    norm_num

/-- **§6.7.2.3, Case b** (Tirole, p. 267): let `p* < p^m` be the smallest best reply to
`p^m + k` (`ps`, `mm`, `mp`). Then `Π(p*) + δW(p*) ≥ Π(p^m) + δW(p^m)`; every reaction to `p^m`
is at least `p*` (this justifies the book's "a firm committed to `p^m` is at worst undercut to
`p*`"); `W(p^m) ≥ δΠ(p*)/2 + δ²W(p*)`; hence `(1 − δ)W(p^m) ≥ (δ/(1 + δ))(Π(p^m) − Π(p*)/2) ≥
(δ/(1 + δ))Π(p^m)/2`. -/
theorem claim_6_7_j_case_b {ind : S → ℝ} {δ : ℝ} {V W : S → ℝ} {α : S → S → ℝ}
    (hs : IsEq617 (bsProf ind) δ V W α) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ)
    {mm mp ps : S} (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) (hps : ps < mm)
    (hbest : ∀ p, bsProf ind p mp + δ * W p ≤ bsProf ind ps mp + δ * W ps)
    (hleast : ∀ p, p < ps → bsProf ind p mp + δ * W p < bsProf ind ps mp + δ * W ps) :
    ind mm + δ * W mm ≤ ind ps + δ * W ps ∧ (∀ ℓ, 0 < α mm ℓ → ps ≤ ℓ) ∧
    δ * (ind ps / 2 + δ * W ps) ≤ W mm ∧
    δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * W mm ∧
    δ / (1 + δ) * (ind mm / 2) ≤ (1 - δ) * W mm := by
  have hV4 := hs.2.2.2.1
  have h1 : ind mm + δ * W mm ≤ ind ps + δ * W ps := by
    have := hbest mm
    rwa [bsProf_of_lt ind hmp, bsProf_of_lt ind (hps.trans hmp)] at this
  have h2 : ∀ ℓ, 0 < α mm ℓ → ps ≤ ℓ := by
    intro ℓ hℓ
    by_contra hl
    replace hl := not_le.1 hl
    have e := mpb_support hs hℓ
    have hl2 := hleast ℓ hl
    rw [bsProf_of_lt ind ((hl.trans hps).trans hmp), bsProf_of_lt ind (hps.trans hmp)] at hl2
    rw [bsProf_of_lt ind (hl.trans hps)] at e
    have h3 := hV4 mm ps
    rw [bsProf_of_lt ind hps] at h3
    linarith
  have h3 : δ * (ind ps / 2 + δ * W ps) ≤ W mm := mpb_W_ge hs fun ℓ hℓ => by
    have e1 := hV4 ℓ ps
    have e2 := bsProf_ge_half hind (h2 ℓ hℓ)
    have e3 := bsProf_nonneg hind mm ℓ
    nlinarith
  have h4 : δ * (ind mm - ind ps / 2) ≤ (1 - δ ^ 2) * W mm := by
    have := mul_le_mul_of_nonneg_left h1 hδ0
    nlinarith
  have hp : 0 < 1 + δ := by linarith
  have h5 : δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * W mm := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith
  refine ⟨h1, h2, h3, h5, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5⟩
  linarith [hmax ps]

/-- **Claim** (Tirole, §6.7.2.3, pp. 266-267; §6.4.2, p. 256, `claim_6_4_f`): in every symmetric
Markov perfect equilibrium of the alternating-move Bertrand game on a finite grid (with
`Π ≥ 0` maximal at `p^m`, and grid prices `p^m − k < p^m < p^m + k`), profits are bounded away
from zero: either (Case a) from EVERY price a firm about to move has value at least
`δ²Π(p^m − k)/(1 − δ⁴)`, or (Case b) a firm committed to `p^m` has value `W(p^m)` with
`(1 − δ)W(p^m) ≥ (δ/(1 + δ))Π(p^m)/2`; both per-period bounds tend to one-fourth of the
respective profit as `δ → 1` (`claim_6_7_j_case_a_limit`). -/
theorem claim_6_7_j {ind : S → ℝ} {δ : ℝ} {α : S → S → ℝ}
    (heq : IsAmMPE (bsProf ind) (bsProf ind) δ α α) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {lo mm mp : S} (hlo : lo < mm) (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ amValue (bsProf ind) δ α α h) ∨
    δ / (1 + δ) * (ind mm / 2) ≤
      (1 - δ) * amW (bsProf ind) δ α (amValue (bsProf ind) δ α α) mm := by
  classical
  obtain ⟨V, W, hs⟩ := (claim_6_7_i hδ0 hδ1).1 heq
  obtain ⟨hv, hw⟩ := eq_6_17_value hδ0 hδ1 hs
  have eV : amValue (bsProf ind) δ α α = V := funext hv
  rw [eV, ← funext hw]
  set f : S → ℝ := fun p => bsProf ind p mp + δ * W p with hf
  have hne : (Finset.univ.filter fun p => ∀ q, f q ≤ f p).Nonempty := by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f ⟨lo, Finset.mem_univ _⟩
    exact ⟨p, by simpa using fun q => hp q (Finset.mem_univ q)⟩
  set ps := (Finset.univ.filter fun p => ∀ q, f q ≤ f p).min' hne with hpsdef
  have hpsmem := Finset.min'_mem _ hne
  rw [← hpsdef] at hpsmem
  have hbest : ∀ q, f q ≤ f ps := (Finset.mem_filter.1 hpsmem).2
  have hleast : ∀ p, p < ps → f p < f ps := by
    intro p hp
    by_contra hc
    replace hc := not_lt.1 hc
    have hmem : p ∈ Finset.univ.filter fun p => ∀ q, f q ≤ f p :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q => (hbest q).trans hc⟩
    exact absurd (Finset.min'_le _ p hmem) (by rw [← hpsdef]; exact not_le.2 hp)
  rcases le_or_gt mm ps with hcase | hcase
  · left
    refine (claim_6_7_j_case_a (mp := mp) hs hind hδ0 hδ1 hlo fun ℓ hℓ => ?_).1
    have e := mpb_support hs hℓ
    have hmem : ℓ ∈ Finset.univ.filter fun p => ∀ q, f q ≤ f p :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q => by
        have := hs.2.2.2.1 mp q; simp only [hf]; linarith⟩
    exact hcase.trans (by rw [hpsdef]; exact Finset.min'_le _ ℓ hmem)
  · right
    exact (claim_6_7_j_case_b hs hind hδ0 hmp hmax hcase hbest hleast).2.2.2.2

/-! ### §6.7.2.3 The asymmetric case -/

omit [LinearOrder S] in
/-- The dynamic-programming facts of ONE firm in a (possibly asymmetric) Markov perfect
equilibrium (Tirole, §6.7.2.2, p. 266, without symmetry): with `V` its value when about to move
and `W = amW` its value when committed while the rival reacts by `ρ`, every price `p_k` gives
`Π(p_k, p_h) + δW_k ≤ V_h`, with equality on the support of its own reaction `α`. -/
theorem mpb_dp {prof : S → S → ℝ} {δ : ℝ} {ρ α : S → S → ℝ} (hα : IsAmReaction α)
    (hρ : IsAmReaction ρ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : IsAmBestReply prof δ ρ α) :
    (∀ h k, prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k ≤ amValue prof δ ρ α h) ∧
    ∀ h k, 0 < α h k →
      amValue prof δ ρ α h = prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k := by
  have hc := (claim_6_7_h hα hρ hδ0 hδ1).1 hb
  have h4 : ∀ h k, prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k ≤
      amValue prof δ ρ α h := fun h k => by
    rw [amW_rel]; exact hc h k
  refine ⟨h4, fun h k hk => ?_⟩
  have h1 : amValue prof δ ρ α h =
      ∑ k, α h k * (prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k) :=
    (am_bellman hα hρ hδ0 hδ1 h).trans (Finset.sum_congr rfl fun k _ => by rw [amW_rel])
  have hz : ∑ k, α h k * (amValue prof δ ρ α h -
      (prof k h + δ * amW prof δ ρ (amValue prof δ ρ α) k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hα h).2, one_mul]
    rw [← h1, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg ((hα h).1 k) (sub_nonneg.2 (h4 h k))).1 hz k (Finset.mem_univ k)
  rcases mul_eq_zero.1 this with e | e
  · exact absurd e hk.ne'
  · linarith

omit [LinearOrder S] in
/-- A lower bound on `W_k = ∑_ℓ ρ_kℓ[Π(p_k, p_ℓ) + δV_ℓ]` from a lower bound on every price in
the support of the rival's reaction `ρ` to `p_k`. -/
theorem mpb_amW_ge {prof : S → S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {V : S → ℝ}
    (hρ : IsAmReaction ρ) {k : S} {c : ℝ} (hc : ∀ ℓ, 0 < ρ k ℓ → c ≤ prof k ℓ + δ * V ℓ) :
    c ≤ amW prof δ ρ V k := by
  unfold amW
  calc c = ∑ ℓ, ρ k ℓ * c := by rw [← Finset.sum_mul, (hρ k).2, one_mul]
    _ ≤ ∑ ℓ, ρ k ℓ * (prof k ℓ + δ * V ℓ) := Finset.sum_le_sum fun ℓ _ => by
        rcases ((hρ k).1 ℓ).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hc ℓ h0) h0.le

omit [Fintype S] in
/-- On a finite ordered grid every function has a smallest maximiser (the `p*` of p. 266). -/
theorem mpb_least_argmax [Finite S] (f : S → ℝ) (x : S) :
    ∃ ps, (∀ q, f q ≤ f ps) ∧ ∀ p, p < ps → f p < f ps := by
  classical
  have := Fintype.ofFinite S
  have hne : (Finset.univ.filter fun p => ∀ q, f q ≤ f p).Nonempty := by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f ⟨x, Finset.mem_univ _⟩
    exact ⟨p, by simpa using fun q => hp q (Finset.mem_univ q)⟩
  have hmem := Finset.min'_mem _ hne
  refine ⟨_, (Finset.mem_filter.1 hmem).2, fun p hp => ?_⟩
  by_contra hc
  replace hc := not_lt.1 hc
  have hpm : p ∈ Finset.univ.filter fun p => ∀ q, f q ≤ f p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q => ((Finset.mem_filter.1 hmem).2 q).trans hc⟩
  exact absurd (Finset.min'_le _ p hpm) (not_le.2 hp)

/-- **§6.7.2.3, Case a for one firm of an asymmetric equilibrium** (Tirole, pp. 266-267): if
every reaction of the RIVAL (`ρ`) to `p^m + k` is at least `p^m`, then from every price the
firm, when about to move, earns at least `δ²Π(p^m − k)/(1 − δ⁴)`, and when committed at least
`δ³Π(p^m − k)/(1 − δ⁴)`. Only the firm's own optimality is used. -/
theorem claim_6_7_j_asym_case_a {ind : S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {V : S → ℝ}
    (hρ : IsAmReaction ρ) (hle : ∀ h k, bsProf ind k h + δ * amW (bsProf ind) δ ρ V k ≤ V h)
    (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {lo mm mp : S} (hlo : lo < mm) (ha : ∀ ℓ, 0 < ρ mp ℓ → mm ≤ ℓ) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ V h) ∧
    ∀ k, δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ amW (bsProf ind) δ ρ V k := by
  set W := amW (bsProf ind) δ ρ V with hWdef
  have hWmp : δ * (ind lo + δ * W lo) ≤ W mp := mpb_amW_ge hρ fun ℓ hℓ => by
    have h1 := hle ℓ lo
    rw [bsProf_of_lt ind (lt_of_lt_of_le hlo (ha ℓ hℓ))] at h1
    have h2 := bsProf_nonneg hind mp ℓ
    nlinarith
  have hV1 : ∀ h, δ ^ 2 * (ind lo + δ * W lo) ≤ V h := fun h => by
    have h1 := hle h mp
    have h2 := bsProf_nonneg hind mp h
    have h3 := mul_le_mul_of_nonneg_left hWmp hδ0
    nlinarith
  have hW1 : ∀ k, δ ^ 3 * (ind lo + δ * W lo) ≤ W k := fun k => mpb_amW_ge hρ fun ℓ _ => by
    have h2 := bsProf_nonneg hind k ℓ
    have h3 := mul_le_mul_of_nonneg_left (hV1 ℓ) hδ0
    nlinarith
  have h4 : 0 < 1 - δ ^ 4 := by
    have : δ ^ 4 < 1 := pow_lt_one₀ hδ0 hδ1 (by norm_num)
    linarith
  have hWlo : δ ^ 3 * ind lo / (1 - δ ^ 4) ≤ W lo := by
    rw [div_le_iff₀ h4]; have := hW1 lo; nlinarith
  have key : δ * (δ ^ 3 * ind lo / (1 - δ ^ 4)) ≤ δ * W lo := mul_le_mul_of_nonneg_left hWlo hδ0
  have e1 : δ ^ 2 * ind lo / (1 - δ ^ 4) =
      δ ^ 2 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  have e2 : δ ^ 3 * ind lo / (1 - δ ^ 4) =
      δ ^ 3 * (ind lo + δ * (δ ^ 3 * ind lo / (1 - δ ^ 4))) := by
    field_simp; ring
  refine ⟨fun h => ?_, fun k => ?_⟩
  · rw [e1]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hV1 h)
  · rw [e2]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hW1 k)

/-- **§6.7.2.3, Case b for one firm of an asymmetric equilibrium** (Tirole, p. 267): if `p* <
p^m` is a best reply of the firm to `p^m + k` (only `Π(p*) + δW(p*) ≥ Π(p^m) + δW(p^m)` is used)
and every reaction of the RIVAL to `p^m` is at least `p*`, then `(1 − δ)W(p^m) ≥
(δ/(1 + δ))(Π(p^m) − Π(p*)/2) ≥ (δ/(1 + δ))Π(p^m)/2`. -/
theorem claim_6_7_j_asym_case_b {ind : S → ℝ} {δ : ℝ} {ρ : S → S → ℝ} {V : S → ℝ}
    (hρ : IsAmReaction ρ) (hle : ∀ h k, bsProf ind k h + δ * amW (bsProf ind) δ ρ V k ≤ V h)
    (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ) {mm mp ps : S} (hmp : mm < mp)
    (hmax : ∀ j, ind j ≤ ind mm) (hps : ps < mm)
    (hbest : bsProf ind mm mp + δ * amW (bsProf ind) δ ρ V mm ≤
      bsProf ind ps mp + δ * amW (bsProf ind) δ ρ V ps)
    (hriv : ∀ ℓ, 0 < ρ mm ℓ → ps ≤ ℓ) :
    δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * amW (bsProf ind) δ ρ V mm ∧
    δ / (1 + δ) * (ind mm / 2) ≤ (1 - δ) * amW (bsProf ind) δ ρ V mm := by
  set W := amW (bsProf ind) δ ρ V with hWdef
  have h1 : ind mm + δ * W mm ≤ ind ps + δ * W ps := by
    rwa [bsProf_of_lt ind hmp, bsProf_of_lt ind (hps.trans hmp)] at hbest
  have h3 : δ * (ind ps / 2 + δ * W ps) ≤ W mm := mpb_amW_ge hρ fun ℓ hℓ => by
    have e1 := hle ℓ ps
    have e2 := bsProf_ge_half hind (hriv ℓ hℓ)
    have e3 := bsProf_nonneg hind mm ℓ
    nlinarith
  have h4 : δ * (ind mm - ind ps / 2) ≤ (1 - δ ^ 2) * W mm := by
    have := mul_le_mul_of_nonneg_left h1 hδ0
    nlinarith
  have hp : 0 < 1 + δ := by linarith
  have h5 : δ / (1 + δ) * (ind mm - ind ps / 2) ≤ (1 - δ) * W mm := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith
  refine ⟨h5, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5⟩
  linarith [hmax ps]

/-- **Claim** (Tirole, §6.7.2.3, p. 266: "a basically similar proof shows that, even in an
asymmetric equilibrium, at least one firm must earn an average profit of no less than
`Π(p^m)/4`"), precise version for every `δ ∈ [0, 1)`: in EVERY Markov perfect equilibrium
`(α₁, α₂)` of the alternating-move Bertrand game on a finite grid (`Π ≥ 0` maximal at `p^m`,
grid prices `p^m − k < p^m < p^m + k`), at least one firm `i` has either (Case a) value at least
`δ²Π(p^m − k)/(1 − δ⁴)` from every price when about to move, or (Case b) value `Wⁱ(p^m)` when
committed to `p^m` with `(1 − δ)Wⁱ(p^m) ≥ (δ/(1 + δ))Π(p^m)/2`. With `p*ᵢ` the smallest best reply
of firm `i` to `p^m + k`: if `p*₂ ≥ p^m` firm 1 is in Case a, if `p*₁ ≥ p^m` firm 2 is; otherwise
the firm with the smaller `p*ᵢ` (the keener undercutter) is in Case b. Firm 1's value is
`amValue (bsProf ind) δ α₂ α₁`, firm 2's `amValue (bsProf ind) δ α₁ α₂`. -/
theorem claim_6_7_j_asym {ind : S → ℝ} {δ : ℝ} {α₁ α₂ : S → S → ℝ}
    (heq : IsAmMPE (bsProf ind) (bsProf ind) δ α₁ α₂) (hind : ∀ j, 0 ≤ ind j) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {lo mm mp : S} (hlo : lo < mm) (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) :
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ amValue (bsProf ind) δ α₂ α₁ h) ∨
    (∀ h, δ ^ 2 * ind lo / (1 - δ ^ 4) ≤ amValue (bsProf ind) δ α₁ α₂ h) ∨
    δ / (1 + δ) * (ind mm / 2) ≤
      (1 - δ) * amW (bsProf ind) δ α₂ (amValue (bsProf ind) δ α₂ α₁) mm ∨
    δ / (1 + δ) * (ind mm / 2) ≤
      (1 - δ) * amW (bsProf ind) δ α₁ (amValue (bsProf ind) δ α₁ α₂) mm := by
  obtain ⟨hα₁, hα₂, hb₁, hb₂⟩ := heq
  obtain ⟨hle₁, hs₁⟩ := mpb_dp hα₁ hα₂ hδ0 hδ1 hb₁
  obtain ⟨hle₂, hs₂⟩ := mpb_dp hα₂ hα₁ hδ0 hδ1 hb₂
  set V₁ := amValue (bsProf ind) δ α₂ α₁
  set V₂ := amValue (bsProf ind) δ α₁ α₂
  set W₁ := amW (bsProf ind) δ α₂ V₁
  set W₂ := amW (bsProf ind) δ α₁ V₂
  obtain ⟨p₁, hb1, hl1⟩ := mpb_least_argmax (fun p => bsProf ind p mp + δ * W₁ p) lo
  obtain ⟨p₂, hb2, hl2⟩ := mpb_least_argmax (fun p => bsProf ind p mp + δ * W₂ p) lo
  -- every reaction of firm `i` to `p` is at least `p*ᵢ`, for `p = p^m + k` and for `p = p^m`
  have hr₁ : ∀ ℓ, 0 < α₁ mp ℓ → p₁ ≤ ℓ := fun ℓ hℓ => by
    by_contra hc
    have e := hs₁ mp ℓ hℓ
    have e2 := hl1 ℓ (not_le.1 hc)
    have e3 := hle₁ mp p₁
    linarith
  have hr₂ : ∀ ℓ, 0 < α₂ mp ℓ → p₂ ≤ ℓ := fun ℓ hℓ => by
    by_contra hc
    have e := hs₂ mp ℓ hℓ
    have e2 := hl2 ℓ (not_le.1 hc)
    have e3 := hle₂ mp p₂
    linarith
  rcases le_or_gt mm p₂ with c2 | c2
  · exact Or.inl (claim_6_7_j_asym_case_a hα₂ hle₁ hind hδ0 hδ1 hlo
      fun ℓ hℓ => c2.trans (hr₂ ℓ hℓ)).1
  rcases le_or_gt mm p₁ with c1 | c1
  · exact Or.inr (Or.inl (claim_6_7_j_asym_case_a hα₁ hle₂ hind hδ0 hδ1 hlo
      fun ℓ hℓ => c1.trans (hr₁ ℓ hℓ)).1)
  have hm₁ : ∀ ℓ, 0 < α₁ mm ℓ → p₁ ≤ ℓ := fun ℓ hℓ => by
    by_contra hl
    replace hl := not_le.1 hl
    have e := hs₁ mm ℓ hℓ
    have hl2 := hl1 ℓ hl
    rw [bsProf_of_lt ind ((hl.trans c1).trans hmp), bsProf_of_lt ind (c1.trans hmp)] at hl2
    rw [bsProf_of_lt ind (hl.trans c1)] at e
    have h3 := hle₁ mm p₁
    rw [bsProf_of_lt ind c1] at h3
    linarith
  have hm₂ : ∀ ℓ, 0 < α₂ mm ℓ → p₂ ≤ ℓ := fun ℓ hℓ => by
    by_contra hl
    replace hl := not_le.1 hl
    have e := hs₂ mm ℓ hℓ
    have hl2 := hl2 ℓ hl
    rw [bsProf_of_lt ind ((hl.trans c2).trans hmp), bsProf_of_lt ind (c2.trans hmp)] at hl2
    rw [bsProf_of_lt ind (hl.trans c2)] at e
    have h3 := hle₂ mm p₂
    rw [bsProf_of_lt ind c2] at h3
    linarith
  rcases le_total p₂ p₁ with c | c
  · exact Or.inr (Or.inr (Or.inr (claim_6_7_j_asym_case_b hα₁ hle₂ hind hδ0 hmp hmax c2
      (hb2 mm) fun ℓ hℓ => c.trans (hm₁ ℓ hℓ)).2))
  · exact Or.inr (Or.inr (Or.inl (claim_6_7_j_asym_case_b hα₂ hle₁ hind hδ0 hmp hmax c1
      (hb1 mm) fun ℓ hℓ => c.trans (hm₂ ℓ hℓ)).2))

/-- **Claim** (Tirole, §6.7.2.3, p. 266), the asymmetric case in limit form ("for `δ` close to
1"): for every `ε > 0`, for all `δ < 1` close enough to 1, in every Markov perfect equilibrium
at least one firm earns per period (`(1 − δ)` times its value) at least `(1/4 − ε)Π(p^m − k)`
from every price when about to move, or at least `(1/4 − ε)Π(p^m)` when committed to `p^m`. -/
theorem claim_6_7_j_asym_limit {ind : S → ℝ} (hind : ∀ j, 0 ≤ ind j) {lo mm mp : S}
    (hlo : lo < mm) (hmp : mm < mp) (hmax : ∀ j, ind j ≤ ind mm) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[<] 1, ∀ α₁ α₂ : S → S → ℝ, IsAmMPE (bsProf ind) (bsProf ind) δ α₁ α₂ →
      (∀ h, (1 / 4 - ε) * ind lo ≤ (1 - δ) * amValue (bsProf ind) δ α₂ α₁ h) ∨
      (∀ h, (1 / 4 - ε) * ind lo ≤ (1 - δ) * amValue (bsProf ind) δ α₁ α₂ h) ∨
      (1 / 4 - ε) * ind mm ≤
        (1 - δ) * amW (bsProf ind) δ α₂ (amValue (bsProf ind) δ α₂ α₁) mm ∨
      (1 / 4 - ε) * ind mm ≤
        (1 - δ) * amW (bsProf ind) δ α₁ (amValue (bsProf ind) δ α₁ α₂) mm := by
  have ta : Tendsto (fun δ : ℝ => δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3)) (𝓝[<] 1) (𝓝 (1 / 4)) :=
    claim_6_7_j_case_a_limit.2.mono_left nhdsWithin_le_nhds
  have tb : Tendsto (fun δ : ℝ => δ / (1 + δ) / 2) (𝓝[<] 1) (𝓝 (1 / 4)) := by
    have hc : ContinuousAt (fun δ : ℝ => δ / (1 + δ) / 2) 1 :=
      ContinuousAt.div_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) _
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    norm_num at this ⊢
    exact this
  have e0 : ∀ᶠ δ in 𝓝[<] (1 : ℝ), 0 < δ :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))
  have e1 : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ < 1 := self_mem_nhdsWithin
  have ea := ta.eventually (lt_mem_nhds (show 1 / 4 - ε < 1 / 4 by linarith))
  have eb := tb.eventually (lt_mem_nhds (show 1 / 4 - ε < 1 / 4 by linarith))
  filter_upwards [e0, e1, ea, eb] with δ h0 h1 ha hb α₁ α₂ heq
  have hlo0 := hind lo
  have hmm0 := hind mm
  have h1d : 0 < 1 - δ := by linarith
  have hca : (1 / 4 - ε) * ind lo ≤ (1 - δ) * (δ ^ 2 * ind lo / (1 - δ ^ 4)) := by
    have e : (1 - δ) * (δ ^ 2 * ind lo / (1 - δ ^ 4)) =
        δ ^ 2 / (1 + δ + δ ^ 2 + δ ^ 3) * ind lo := by
      have : 1 - δ ^ 4 = (1 + δ + δ ^ 2 + δ ^ 3) * (1 - δ) := by ring
      rw [this]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right ha.le hlo0
  have hcb : (1 / 4 - ε) * ind mm ≤ δ / (1 + δ) * (ind mm / 2) := by
    have e : δ / (1 + δ) * (ind mm / 2) = δ / (1 + δ) / 2 * ind mm := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hb.le hmm0
  rcases claim_6_7_j_asym heq hind h0.le h1 hlo hmp hmax with c | c | c | c
  · exact Or.inl fun h => hca.trans (mul_le_mul_of_nonneg_left (c h) h1d.le)
  · exact Or.inr (Or.inl fun h => hca.trans (mul_le_mul_of_nonneg_left (c h) h1d.le))
  · exact Or.inr (Or.inr (Or.inl (hcb.trans c)))
  · exact Or.inr (Or.inr (Or.inr (hcb.trans c)))

/-- **Footnote 49** (Tirole, p. 266): with a continuum of prices there is no best way to undercut:
if profit is strictly increasing on `[a, p_j)`, no price in `[a, p_j)` maximises it there. -/
theorem footnote_6_49 {ind : ℝ → ℝ} {a pj : ℝ} (hmono : StrictMonoOn ind (Set.Ico a pj)) :
    ¬ ∃ p ∈ Set.Ico a pj, ∀ q ∈ Set.Ico a pj, ind q ≤ ind p := by
  rintro ⟨p, hp, hmax⟩
  have hq : (p + pj) / 2 ∈ Set.Ico a pj := ⟨by linarith [hp.1, hp.2], by linarith [hp.2]⟩
  have := hmono hp hq (by linarith [hp.2])
  linarith [hmax _ hq]

omit [Fintype S] in
/-- **Claim** (Tirole, §6.7.2.3, p. 267), per-firm reading refuted: when both firms charge the
same price `p` (a symmetric steady state), each earns `Π(p)/2 ≤ Π(p^m)/2 < (4/7)Π(p^m)` per
period, so "each firm's per-period profit exceeds `(4/7)Π(p^m)`" cannot hold per firm. -/
theorem claim_6_7_k_per_firm {ind : S → ℝ} {mm : S} (hmax : ∀ j, ind j ≤ ind mm)
    (hpos : 0 < ind mm) (p : S) : bsProf ind p p < 4 / 7 * ind mm := by
  simp only [bsProf, lt_irrefl, ↓reduceIte]
  linarith [hmax p]

/-- **Claim** (Tirole, p. 267), the per-firm reading fails in the Table 6.1 equilibrium: at the
focal price each firm's per-period profit (×36) is `(1 − δ)V(p₃) = 4.5 = Π(p^m)/2 < (4/7)·9`,
while the industry's, `9`, does exceed `(4/7)Π(p^m)`. -/
theorem claim_6_7_k_table {δ : ℝ} (hδ : 5 / 9 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) * amValue kd36 δ (kdReaction (kdAlpha δ)) (kdReaction (kdAlpha δ)) 3 = 9 / 2 ∧
    (9 / 2 : ℝ) < 4 / 7 * 9 ∧ 4 / 7 * 9 ≤ (9 : ℝ) := by
  obtain ⟨h1, -⟩ := claim_6_4_d hδ hδ1
  obtain ⟨h2, -⟩ := (claim_6_4_d hδ hδ1).2
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [h1, h2]
  have : 1 - δ ≠ 0 := by linarith
  field_simp

/-! ### §6.7.2.4 The renegotiation-proof equilibrium -/

/-- The reaction function `R*` of §6.7.2.4 (Tirole, p. 267): `R*(p) = p̲` if `p̲ < p < p^m`,
`p^m` otherwise (`lo` plays `p̲`, `mm` plays `p^m`). -/
def rsR (lo mm : S) : S → S := fun h => if lo < h ∧ h < mm then lo else mm

/-- `Π(p^m)/(2(1 − δ))`: the value at the focal price `p^m`. -/
noncomputable def rsA (ind : S → ℝ) (δ : ℝ) (mm : S) : ℝ := ind mm / 2 / (1 - δ)

/-- The valuations `V(p)` of `(R*, R*)`. -/
noncomputable def mpbRsV (ind : S → ℝ) (δ : ℝ) (lo mm : S) (h : S) : ℝ :=
  if lo < h ∧ h < mm then (1 + δ) * ind lo + δ ^ 2 * rsA ind δ mm
  else if h = mm then rsA ind δ mm else if mm < h then ind mm + δ * rsA ind δ mm
  else δ * rsA ind δ mm

/-- The valuations `W(p)` of `(R*, R*)`. -/
noncomputable def mpbRsW (ind : S → ℝ) (δ : ℝ) (lo mm : S) (k : S) : ℝ :=
  if k ≤ lo then ind k + δ * rsA ind δ mm else if k < mm then δ ^ 2 * rsA ind δ mm
  else if k = mm then rsA ind δ mm else δ * rsA ind δ mm

omit [Fintype S] in
/-- The four regions of the grid: `p ≤ p̲`, `p̲ < p < p^m`, `p = p^m`, `p > p^m`. -/
theorem rs_cases (lo mm h : S) :
    h ≤ lo ∨ (lo < h ∧ h < mm) ∨ h = mm ∨ mm < h := by
  rcases le_or_gt h lo with h1 | h1
  · exact Or.inl h1
  · rcases lt_trichotomy h mm with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))

/-- **Exercise 6.11** (Tirole, p. 267; Answer: see Maskin–Tirole 1988), general form: on any
finite ordered grid, with `Π ≥ 0` maximal at `p^m`, nondecreasing up to `p̲ < p^m`, `(R*, R*)` is
a symmetric Markov perfect equilibrium (against all behaviour strategies) whenever
(C1) `(1 + δ)Π(p̲) ≥ δΠ(p^m)/2` and (C2) `(1 + δ)Π(p) < δΠ(p^m)/2` for `p < p̲` (the book's
definition of `p̲`), (C3) `(1 + 2δ)Π(p̲) ≤ δΠ(p^m)` (a fine grid: `Π(p̲) ≈ Π(p^m)/4`) and (C4)
`Π(p) ≤ (1 + δ)Π(p̲) + δ²Π(p^m)/2` for `p̲ < p < p^m` (`δ` close to 1 given the grid). -/
theorem exercise_6_11 {ind : S → ℝ} {δ : ℝ} {lo mm : S} (hind : ∀ j, 0 ≤ ind j)
    (hmax : ∀ j, ind j ≤ ind mm) (hmono : ∀ j, j ≤ lo → ind j ≤ ind lo) (hlo : lo < mm)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (C1 : δ * ind mm / 2 ≤ (1 + δ) * ind lo)
    (C2 : ∀ j, j < lo → (1 + δ) * ind j < δ * ind mm / 2)
    (C3 : (1 + 2 * δ) * ind lo ≤ δ * ind mm)
    (C4 : ∀ k, lo < k → k < mm → ind k ≤ (1 + δ) * ind lo + δ ^ 2 * ind mm / 2) :
    IsAmMPE (bsProf ind) (bsProf ind) δ (amPure (rsR lo mm)) (amPure (rsR lo mm)) := by
  set A := rsA ind δ mm with hAdef
  set M := ind mm
  set L := ind lo
  have h1d : 0 < 1 - δ := by linarith
  have hA : A = M / 2 + δ * A := by rw [hAdef, rsA]; field_simp; ring
  have hA0 : 0 ≤ A := by rw [hAdef, rsA]; have := hind mm; positivity
  have hm1 : δ * A ≤ A := by nlinarith
  have hm2 : δ ^ 2 * A ≤ δ * A := by nlinarith
  have hm3 : δ ^ 3 * A ≤ δ ^ 2 * A := by nlinarith
  have hp3 : 0 ≤ δ ^ 3 * A := by positivity
  have hA1 : δ * A - δ ^ 2 * A = δ * M / 2 := by linear_combination δ * hA
  have hA2 : δ ^ 2 * A - δ ^ 3 * A = δ ^ 2 * M / 2 := by linear_combination δ ^ 2 * hA
  have hL0 : 0 ≤ L := hind lo
  have hLM : 2 * L ≤ M := by nlinarith [hind mm]
  have hLM1 : (1 + δ) * L ≤ (1 + δ) * (M / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hVin : ∀ h, lo < h → h < mm → mpbRsV ind δ lo mm h = (1 + δ) * L + δ ^ 2 * A :=
    fun h h1 h2 => by simp [mpbRsV, h1, h2, hAdef, L]
  have hVmm : mpbRsV ind δ lo mm mm = A := by simp [mpbRsV, hAdef]
  have hVgt : ∀ h, mm < h → mpbRsV ind δ lo mm h = M + δ * A := fun h h1 => by
    simp [mpbRsV, h1, h1.ne', not_lt.2 h1.le, hAdef, M]
  have hVle : ∀ h, h ≤ lo → mpbRsV ind δ lo mm h = δ * A := fun h h1 => by
    simp [mpbRsV, not_lt.2 h1, (lt_of_le_of_lt h1 hlo).ne, not_lt.2 (h1.trans hlo.le), hAdef]
  have hWle : ∀ k, k ≤ lo → mpbRsW ind δ lo mm k = ind k + δ * A := fun k h1 => by
    simp [mpbRsW, h1, hAdef]
  have hWin : ∀ k, lo < k → k < mm → mpbRsW ind δ lo mm k = δ ^ 2 * A := fun k h1 h2 => by
    simp [mpbRsW, not_le.2 h1, h2, hAdef]
  have hWmm : mpbRsW ind δ lo mm mm = A := by simp [mpbRsW, not_le.2 hlo, hAdef]
  have hWgt : ∀ k, mm < k → mpbRsW ind δ lo mm k = δ * A := fun k h1 => by
    simp [mpbRsW, not_le.2 (hlo.trans h1), not_lt.2 h1.le, h1.ne', hAdef]
  have hRin : ∀ h, lo < h → h < mm → rsR lo mm h = lo := fun h h1 h2 => by simp [rsR, h1, h2]
  have hRout : ∀ h, ¬ (lo < h ∧ h < mm) → rsR lo mm h = mm := fun h h1 => by simp [rsR, h1]
  refine (claim_6_7_i hδ0 hδ1).2 ⟨mpbRsV ind δ lo mm, mpbRsW ind δ lo mm,
    isEq617_of (fun h => ?_) (fun k => ?_) (fun h k => ?_) (fun h => (amPure_reaction _ h).2)
      (fun h k => (amPure_reaction _ h).1 k)⟩
  · rw [amPure_sum]
    rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
    · rw [hRout h (fun c => absurd c.1 (not_lt.2 hh)), hVle h hh, hWmm,
        bsProf_of_gt ind (lt_of_le_of_lt hh hlo)]
      ring
    · rw [hRin h hh1 hh2, hVin h hh1 hh2, hWle lo le_rfl, bsProf_of_lt ind hh1]
      ring
    · subst hh
      rw [hRout _ (fun c => lt_irrefl _ c.2), hVmm, hWmm]
      simp only [bsProf, lt_irrefl, ↓reduceIte]
      linarith
    · rw [hRout h (fun c => absurd c.2 (not_lt.2 hh.le)), hVgt h hh, hWmm, bsProf_of_lt ind hh]
  · rw [amPure_sum]
    rcases rs_cases lo mm k with hk | ⟨hk1, hk2⟩ | hk | hk
    · rw [hRout k (fun c => absurd c.1 (not_lt.2 hk)), hWle k hk, hVmm,
        bsProf_of_lt ind (lt_of_le_of_lt hk hlo)]
    · rw [hRin k hk1 hk2, hWin k hk1 hk2, hVle lo le_rfl, bsProf_of_gt ind hk1]
      ring
    · subst hk
      rw [hRout _ (fun c => lt_irrefl _ c.2), hVmm, hWmm]
      simp only [bsProf, lt_irrefl, ↓reduceIte]
      linarith
    · rw [hRout k (fun c => absurd c.2 (not_lt.2 hk.le)), hWgt k hk, hVmm, bsProf_of_gt ind hk]
      ring
  · have hP0 := bsProf_nonneg hind k h
    have hPle := bsProf_le hind k h
    rcases rs_cases lo mm k with hk | ⟨hk1, hk2⟩ | hk | hk
    · rw [hWle k hk]
      have hkL := hmono k hk
      have hkM : (1 + δ) * ind k ≤ (1 + δ) * (M / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hdk : δ * ind k ≤ δ * L := mul_le_mul_of_nonneg_left hkL hδ0
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh]
        rcases lt_trichotomy k h with c | c | c
        · rw [bsProf_of_lt ind c]
          have := C2 k (lt_of_lt_of_le c hh)
          nlinarith
        · subst c
          simp only [bsProf, lt_irrefl, ↓reduceIte]
          have : δ * (2 * ind k) ≤ δ * (2 * L) := by nlinarith
          nlinarith
        · rw [bsProf_of_gt ind c]
          have : δ * (2 * L) ≤ δ * M := mul_le_mul_of_nonneg_left hLM hδ0
          nlinarith
      · rw [hVin h hh1 hh2]; nlinarith
      · subst hh; rw [hVmm]; nlinarith
      · rw [hVgt h hh]; nlinarith
    · rw [hWin k hk1 hk2]
      have hC4 := C4 k hk1 hk2
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh, bsProf_of_gt ind (lt_of_le_of_lt hh hk1)]; nlinarith
      · rw [hVin h hh1 hh2]; nlinarith
      · subst hh; rw [hVmm]; nlinarith
      · rw [hVgt h hh]; nlinarith [hmax k]
    · rw [hk, hWmm]
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh, bsProf_of_gt ind (lt_of_le_of_lt hh hlo)]; linarith
      · rw [hVin h hh1 hh2, bsProf_of_gt ind hh2]; nlinarith
      · subst hh; rw [hVmm]; simp only [bsProf, lt_irrefl, ↓reduceIte]; linarith
      · rw [hVgt h hh, bsProf_of_lt ind hh]
    · rw [hWgt k hk]
      rcases rs_cases lo mm h with hh | ⟨hh1, hh2⟩ | hh | hh
      · rw [hVle h hh, bsProf_of_gt ind ((lt_of_le_of_lt hh hlo).trans hk)]; linarith
      · rw [hVin h hh1 hh2, bsProf_of_gt ind (hh2.trans hk)]; nlinarith
      · subst hh; rw [hVmm, bsProf_of_gt ind hk]; linarith
      · rw [hVgt h hh]; nlinarith [hmax k]

/-- Industry profit `p(1 − p)` (`D(p) = 1 − p`, `c = 0`) on the finer grid `p_j = j/12`. -/
noncomputable def rsInd12 (j : Fin 13) : ℝ := ((j : ℕ) : ℝ) / 12 * (1 - ((j : ℕ) : ℝ) / 12)

/-- **Exercise 6.11**, an instance (Tirole, p. 267): with `D(p) = 1 − p`, `c = 0` and the grid
`p_j = j/12`, `p^m = 1/2` (`j = 6`) and `p̲ = 1/12` (`j = 1`: `(1 + δ)Π(p̲) ≥ δΠ(p^m)/2 >
(1 + δ)Π(p̲ − k)`), and `(R*, R*)` is a Markov perfect equilibrium for every `δ ∈ [9/10, 1)`. -/
theorem exercise_6_11_instance {δ : ℝ} (hδ : 9 / 10 ≤ δ) (hδ1 : δ < 1) :
    (δ * rsInd12 6 / 2 ≤ (1 + δ) * rsInd12 1 ∧ (1 + δ) * rsInd12 0 < δ * rsInd12 6 / 2) ∧
    IsAmMPE (bsProf rsInd12) (bsProf rsInd12) δ (amPure (rsR 1 6)) (amPure (rsR 1 6)) := by
  refine ⟨⟨by norm_num [rsInd12]; linarith, by norm_num [rsInd12]; linarith⟩,
    exercise_6_11 (fun j => ?_) (fun j => ?_) (fun j hj => ?_) (by decide) (by linarith) hδ1
      ?_ (fun j hj => ?_) ?_ (fun k h1 h2 => ?_)⟩
  · fin_cases j <;> norm_num [rsInd12]
  · fin_cases j <;> norm_num [rsInd12]
  · fin_cases j <;> simp [rsInd12, Fin.le_def] at hj ⊢
    norm_num
  · norm_num [rsInd12]; linarith
  · fin_cases j <;> simp [rsInd12, Fin.lt_def] at hj ⊢
    linarith
  · norm_num [rsInd12]; linarith
  · fin_cases k <;> simp [rsInd12, Fin.lt_def] at h1 h2 ⊢ <;> nlinarith

/-! ### §6.4.1 Remark 1: the Table 6.1 equilibrium under capacity constraints -/

/-- **Remark 1** (Tirole, §6.4.1, p. 255), the capacity-constrained alternating-move game: sales
of a firm with capacity `K` charging `p` against the rival's `p'` (`D(p) = 1 − p`). The lower
price sells `min(K, D(p))`; at equal prices each sells `min(K, D(p)/2)`; the higher price
serves `min(K, D̃(p))`, with `D̃` the efficient-rationing residual demand (Ch 5's `effResid`)
left by the rival's sales `min(K, D(p'))`. -/
noncomputable def kcSales (K p p' : ℝ) : ℝ :=
  if p < p' then min K (1 - p) else if p = p' then min K ((1 - p) / 2)
  else min K (ShortRunPriceCompetition.effResid (fun q => 1 - q) (min K (1 - p')) p)

/-- Firm profit `p_k · sales` on the grid `p_h = h/6` (`c = 0`) with capacities `1/4` each
(Tirole, p. 255: the stationary capacity `D(p₃)/2`). -/
noncomputable def kcProfit (k h : Fin 7) : ℝ :=
  kdPrice k * kcSales (1 / 4) (kdPrice k) (kdPrice h)

/-- The capacity-constrained profits used below: at `p₃` a firm earns `1/8` (its capacity
`1/4` times `1/2`) whether its rival charges `p₃`, `p₂` or `p₁` (the rival's capacity leaves
residual demand `1/2 − 1/4 = 1/4`), and at `p₁` it earns `1/24` (capacity binds) whatever the
rival charges among `p₁, p₂, p₃`. -/
theorem kc_values :
    kcProfit 3 3 = 1 / 8 ∧ kcProfit 3 2 = 1 / 8 ∧ kcProfit 3 1 = 1 / 8 ∧
    kcProfit 1 1 = 1 / 24 ∧ kcProfit 1 2 = 1 / 24 ∧ kcProfit 1 3 = 1 / 24 := by
  norm_num [kcProfit, kcSales, kdPrice, ShortRunPriceCompetition.effResid]

/-- **Remark 1** (Tirole, §6.4.1, p. 255): with capacities `1/4` each (the stationary capacity
at `p₃`), the Table 6.1 equilibrium at `p₃` is no longer an equilibrium: for EVERY `δ ∈ [0, 1)`
and every probability `a` of relenting at `p₁`, the Table 6.1 strategies `kdReaction a` are not
a Markov perfect equilibrium of the capacity-constrained alternating-move game. The threat to
answer `p₂` by `p₁` is not credible: charging `p₃` against `p₂` earns `1/8` (the rival cannot
serve the market), versus `1/24` at `p₁`, and leads to the focal price at once; in equilibrium
`V(p₁) ≤ V(p₃)`, so the deviation gains at least `(1 + δ)/12`. (Without capacity constraints
these strategies are an MPE for `δ ∈ [5/9, 1)`, `exercise_6_10`.) -/
theorem remark_6_4_1_capacity {δ a : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsAmMPE kcProfit kcProfit δ (kdReaction a) (kdReaction a) := by
  rintro ⟨hR, -, hb, -⟩
  have ha0 : 0 ≤ a := by simpa [kdReaction] using (hR 1).1 3
  have ha1 : 0 ≤ 1 - a := by simpa [kdReaction] using (hR 1).1 1
  have hc := (claim_6_7_h hR hR hδ0 hδ1).1 hb
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := kc_values
  set V := amValue kcProfit δ (kdReaction a) (kdReaction a)
  have b3 : V 3 = 8⁻¹ + δ * 8⁻¹ + δ ^ 2 * V 3 := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v1] using
      am_bellman (prof := kcProfit) hR hR hδ0 hδ1 3
  have b1 : V 1 = (1 - a) * (24⁻¹ + δ * ((1 - a) * 24⁻¹ + a * 24⁻¹) +
      δ ^ 2 * ((1 - a) * V 1 + a * V 3)) + a * (8⁻¹ + δ * 8⁻¹ + δ ^ 2 * V 3) := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v1, v3, v4, v6] using
      am_bellman (prof := kcProfit) hR hR hδ0 hδ1 1
  have b2 : V 2 = 24⁻¹ + δ * ((1 - a) * 24⁻¹ + a * 24⁻¹) +
      δ ^ 2 * ((1 - a) * V 1 + a * V 3) := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v4, v5, v6] using
      am_bellman (prof := kcProfit) hR hR hδ0 hδ1 2
  have d : 8⁻¹ + δ * 8⁻¹ + δ ^ 2 * V 3 ≤ V 2 := by
    simpa [amReward, kdReaction, Fin.sum_univ_succ, v1, v2] using hc 2 3
  have hE : V 1 - V 3 = -(1 - a) * (1 + δ) / 12 + δ ^ 2 * (1 - a) ^ 2 * (V 1 - V 3) := by
    linear_combination b1 - b3
  have hP : (1 + δ) / 12 ≤ δ ^ 2 * (1 - a) * (V 1 - V 3) := by linarith
  have hX : δ ^ 2 * (1 - a) * (V 1 - V 3) * (1 - δ ^ 2 * (1 - a) ^ 2) =
      -(δ ^ 2 * (1 - a) ^ 2 * (1 + δ) / 12) := by
    linear_combination (δ ^ 2 * (1 - a)) * hE
  have hq : δ ^ 2 < 1 := by nlinarith
  have ht : (1 - a) ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < 1 - δ ^ 2 * (1 - a) ^ 2 := by nlinarith [sq_nonneg δ, sq_nonneg (1 - a)]
  have h1 : 0 < δ ^ 2 * (1 - a) * (V 1 - V 3) * (1 - δ ^ 2 * (1 - a) ^ 2) :=
    mul_pos (by linarith) hpos
  have h2 : 0 ≤ δ ^ 2 * (1 - a) ^ 2 * (1 + δ) / 12 := by positivity
  linarith

end TIO.DynamicPriceCompetition
