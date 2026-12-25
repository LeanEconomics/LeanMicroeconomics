/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Division of money among several agents: definitions and necessity of comonotonicity

Chambers and Echenique, *Revealed Preference Theory*, §10.3, pp. 149-151. Finitely many agents
divide an amount of money; the disagreement point is `0` for all agents and all observations.

* `IsBargainingUtility`: strictly increasing, strictly concave utilities with `u 0 = 0` and infinite
  slope at `0`. "Smooth" is read as: continuous on `[0, ∞)` and continuously differentiable on
  `(0, ∞)`, which is what the construction in the book gives.
* `IsBargainingTransform`: the functions `g : [0, ∞) → ℝ ∪ {-∞}` of the book, as functions with
  values in the extended reals; `SmoothTransform` is their smoothness on `(0, ∞)`.
* `Comonotonic`, `GRationalizable`, `MaxminRationalizable`, and for reference
  `UtilitarianRationalizable` and `NashRationalizable`.

Proved here: `g`-rationalizable data (`g` smooth) and maxmin rationalizable data are comonotonic,
which the book derives "from the first-order conditions"; the argument has to treat shares equal to
`0` and the value `g 0 = -∞` separately.
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- The set `B(m, d)` of divisions of at most `m` that give every agent at least the disagreement
outcome, p. 150. -/
def divisionSet (m : ℝ) (d : ι → ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ m ∧ ∀ i, d i ≤ y i}

omit [Fintype ι] in
/-- Comonotonic data, p. 151. -/
def Comonotonic (x : κ → ι → ℝ) : Prop :=
  (∀ i j k l, x k i < x l i → x k j < x l j) ∧ ∀ i j k, x k i = 0 ↔ x k j = 0

/-- The utilities admitted in the definition of `g`-rationalizability, p. 150. -/
structure IsBargainingUtility (u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  strictMono : StrictMonoOn u (Set.Ici 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u
  continuousOn : ContinuousOn u (Set.Ici 0)
  smooth : ContDiffOn ℝ 1 u (Set.Ioi 0)
  inada : Filter.Tendsto (deriv u) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

/-- A strictly increasing concave function `g : [0, ∞) → ℝ ∪ {-∞}`, p. 150. -/
structure IsBargainingTransform (g : ℝ → EReal) : Prop where
  strictMono : StrictMonoOn g (Set.Ici 0)
  ne_top : ∀ z, 0 ≤ z → g z ≠ ⊤
  concave : ∀ y z, 0 ≤ y → 0 ≤ z → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (a : EReal) * g y + (b : EReal) * g z ≤ g (a * y + b * z)

/-- `g` is smooth on `(0, ∞)`, where it is finite. -/
def SmoothTransform (g : ℝ → EReal) : Prop := ContDiffOn ℝ 1 (fun z => (g z).toReal) (Set.Ioi 0)

/-- `g`-rationalizable data, p. 150. -/
def GRationalizable (g : ℝ → EReal) (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
    ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x k i))

/-- Maxmin rationalizable data, pp. 150-151. -/
def MaxminRationalizable [Nonempty ι] (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, StrictMonoOn (u i) (Set.Ici 0) ∧ StrictConcaveOn ℝ (Set.Ici 0) (u i) ∧
    u i 0 = 0) ∧ ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0,
      Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => u i (x k i)

/-- Data rationalizable by the utilitarian theory: the sum of the utilities is maximal. -/
def UtilitarianRationalizable (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
    ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, u i (y i) ≤ ∑ i, u i (x k i)

/-- Data rationalizable by the Nash bargaining theory: the Nash product is maximal. -/
def NashRationalizable (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
    ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∏ i, u i (y i) ≤ ∏ i, u i (x k i)

/-- **"Take the disagreement outcome to be zero"**, p. 150: with a fixed disagreement point `d ≥ 0`,
divisions of `m` that respect `d` are the divisions of the surplus `m - ∑ i, d i`, shifted by `d`.
-/
theorem claim_10_3_normalization {m : ℝ} {d y : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    y ∈ divisionSet m d ↔ (fun i => y i - d i) ∈ divisionSet (m - ∑ i, d i) 0 := by
  simp only [divisionSet, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Pi.zero_apply]
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨fun i => sub_nonneg.2 (h3 i), by linarith, fun i => sub_nonneg.2 (h3 i)⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨fun i => (hd i).trans (sub_nonneg.1 (h1 i)), by linarith, fun i => sub_nonneg.1 (h1 i)⟩

omit [Fintype ι] in
/-- A finite sum of real numbers, computed in the extended reals. -/
theorem ereal_coe_sum (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Moving `e` from agent `j` to agent `i`. -/
theorem exists_transfer {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {i j : ι} (hij : i ≠ j) {e : ℝ}
    (hi : 0 ≤ x i + e) (hj : 0 ≤ x j - e) : ∃ y ∈ divisionSet (∑ i, x i) 0, y i = x i + e ∧
      y j = x j - e ∧ ∀ k, k ≠ i → k ≠ j → y k = x k := by
  classical
  let y : ι → ℝ := Function.update (Function.update x i (x i + e)) j (x j - e)
  have hyj : y j = x j - e := Function.update_self _ _ _
  have hyi : y i = x i + e := by
    simp only [y]
    rw [Function.update_of_ne hij, Function.update_self]
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k h1 h2 => by
    simp only [y]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have h0 : ∀ k, 0 ≤ y k := fun k => by
    by_cases h1 : k = j
    · rw [h1, hyj]; exact hj
    by_cases h2 : k = i
    · rw [h2, hyi]; exact hi
    rw [hyk k h2 h1]; exact hx k
  refine ⟨y, ⟨h0, le_of_eq ?_, h0⟩, hyi, hyj, hyk⟩
  have hsplit : ∀ f : ι → ℝ,
      ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  rw [hsplit y, hsplit x, hyi, hyj, Finset.sum_congr rfl fun k hk => ?_]
  · ring
  · have h1 := Finset.mem_erase.1 hk
    exact hyk k (Finset.mem_erase.1 h1.2).1 h1.1

/-- If a sum over agents is maximal among all divisions, a transfer between two agents does not
raise the sum of their two terms. -/
theorem transfer_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {S : ι → ℝ → ℝ} {P : ℝ → Prop}
    (hP : ∀ i, P (x i))
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0, (∀ i, P (y i)) → ∑ i, S i (y i) ≤ ∑ i, S i (x i))
    {i j : ι} (hij : i ≠ j) {e : ℝ} (hi : 0 ≤ x i + e) (hj : 0 ≤ x j - e) (hPi : P (x i + e))
    (hPj : P (x j - e)) : S i (x i + e) + S j (x j - e) ≤ S i (x i) + S j (x j) := by
  classical
  obtain ⟨y, hy, hyi, hyj, hyk⟩ := exists_transfer hx hij hi hj
  have h1 := hmax y hy fun k => by
    by_cases h1 : k = j
    · rw [h1, hyj]; exact hPj
    by_cases h2 : k = i
    · rw [h2, hyi]; exact hPi
    rw [hyk k h2 h1]; exact hP k
  have hsplit : ∀ f : ι → ℝ,
      ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  rw [hsplit fun k => S k (y k), hsplit fun k => S k (x k), hyi, hyj,
    Finset.sum_congr rfl fun k hk => by
      rw [hyk k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]] at h1
  linarith

/-- `g` is finite except possibly at `0`. -/
theorem IsBargainingTransform.coe_toReal {g : ℝ → EReal} (hg : IsBargainingTransform g) {z : ℝ}
    (hz : 0 ≤ z) (h : g z ≠ ⊥) : ((g z).toReal : EReal) = g z :=
  EReal.coe_toReal (hg.ne_top z hz) h

theorem IsBargainingTransform.ne_bot {g : ℝ → EReal} (hg : IsBargainingTransform g) {z : ℝ}
    (hz : 0 < z) : g z ≠ ⊥ :=
  (bot_le.trans_lt (hg.strictMono Set.self_mem_Ici (Set.mem_Ici.2 hz.le) hz)).ne'

/-- The real-valued part of `g` is strictly increasing where `g` is finite. -/
theorem IsBargainingTransform.toReal_lt {g : ℝ → EReal} (hg : IsBargainingTransform g) {y z : ℝ}
    (hy : 0 ≤ y) (h : g y ≠ ⊥) (hyz : y < z) : (g y).toReal < (g z).toReal := by
  have h1 := hg.strictMono (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (hy.trans hyz.le)) hyz
  rw [← hg.coe_toReal hy h, ← hg.coe_toReal (hy.trans hyz.le) (hg.ne_bot (hy.trans_lt hyz))] at h1
  exact EReal.coe_lt_coe_iff.1 h1

/-- The real-valued part of `g` is concave on every convex set where `g` is finite. -/
theorem IsBargainingTransform.toReal_concaveOn {g : ℝ → EReal} (hg : IsBargainingTransform g)
    {s : Set ℝ} (hs : Convex ℝ s) (h0 : ∀ z ∈ s, 0 ≤ z) (h : ∀ z ∈ s, g z ≠ ⊥) :
    ConcaveOn ℝ s fun z => (g z).toReal := by
  refine ⟨hs, fun y hy z hz a b ha hb hab => ?_⟩
  have h1 := hg.concave y z (h0 y hy) (h0 z hz) a b ha hb hab
  have hm := hs hy hz ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  rw [← hg.coe_toReal (h0 y hy) (h y hy), ← hg.coe_toReal (h0 z hz) (h z hz),
    ← hg.coe_toReal (h0 _ hm) (h _ hm)] at h1
  exact_mod_cast h1

/-- Utilities are positive at positive amounts. -/
theorem IsBargainingUtility.pos {u : ℝ → ℝ} (hu : IsBargainingUtility u) {z : ℝ} (hz : 0 < z) :
    0 < u z := by
  have := hu.strictMono Set.self_mem_Ici (Set.mem_Ici.2 hz.le) hz
  rwa [hu.zero] at this

theorem IsBargainingUtility.nonneg {u : ℝ → ℝ} (hu : IsBargainingUtility u) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ u z := by
  rcases hz.eq_or_lt with rfl | h
  · exact hu.zero.ge
  · exact (hu.pos h).le

theorem IsBargainingUtility.differentiableAt {u : ℝ → ℝ} (hu : IsBargainingUtility u) {z : ℝ}
    (hz : 0 < z) : DifferentiableAt ℝ u z :=
  (hu.smooth.contDiffAt (Ioi_mem_nhds hz)).differentiableAt one_ne_zero

/-- By the Inada condition the average slope from `0` is arbitrarily large near `0`. -/
theorem IsBargainingUtility.exists_steep {u : ℝ → ℝ} (hu : IsBargainingUtility u) (K : ℝ) :
    ∃ r > 0, ∀ e, 0 < e → e < r → K * e ≤ u e := by
  have h := hu.inada.eventually_ge_atTop K
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨r, hr, fun e he her => ?_⟩
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope u he
    (hu.continuousOn.mono fun z hz => hz.1)
    fun z hz => (hu.differentiableAt hz.1).differentiableWithinAt
  have h1 : K ≤ deriv u c := hr' ⟨hc.1, hc.2.trans her⟩
  rw [hc', hu.zero, sub_zero, sub_zero, le_div_iff₀ he] at h1
  exact h1

/-- **Interior shares**: if a positive amount is divided so as to maximize `∑ i, g (u i (x i))`,
every agent receives a positive share. If `g 0 = -∞` this holds because positive divisions have a
finite sum; if `g 0` is finite, by the Inada conditions. -/
theorem shares_pos {g : ℝ → EReal} (hg : IsBargainingTransform g) {u : ι → ℝ → ℝ}
    (hu : ∀ i, IsBargainingUtility (u i)) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : 0 < ∑ i, x i)
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0, ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x i))) (i : ι) :
    0 < x i := by
  classical
  by_contra hcon
  have hxi : x i = 0 := le_antisymm (not_lt.1 hcon) (hx i)
  by_cases hbot : g 0 = ⊥
  · have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    have hq : 0 < (∑ i, x i) / Fintype.card ι := div_pos hm hn
    have h1 := hmax (fun _ => (∑ i, x i) / Fintype.card ι) ⟨fun _ => hq.le, by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hn.ne'],
        fun _ => hq.le⟩
    rw [← Finset.add_sum_erase _ (fun i => g (u i (x i))) (Finset.mem_univ i), hxi, (hu i).zero,
      hbot, EReal.bot_add, le_bot_iff] at h1
    have h2 : ∑ j, g (u j ((∑ i, x i) / Fintype.card ι)) =
        ((∑ j, (g (u j ((∑ i, x i) / Fintype.card ι))).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (hg.coe_toReal ((hu j).pos hq).le (hg.ne_bot ((hu j).pos hq))).symm
    rw [h2] at h1
    exact EReal.coe_ne_bot _ h1
  · have hfin : ∀ z, 0 ≤ z → g z ≠ ⊥ := fun z hz => by
      rcases hz.eq_or_lt with rfl | h
      · exact hbot
      · exact hg.ne_bot h
    let G : ℝ → ℝ := fun z => (g z).toReal
    have hGc : ConcaveOn ℝ (Set.Ici 0) G :=
      hg.toReal_concaveOn (convex_Ici 0) (fun z hz => hz) fun z hz => hfin z hz
    have hGm : StrictMonoOn G (Set.Ici 0) := fun y hy z _ hyz => hg.toReal_lt hy (hfin y hy) hyz
    obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
      by_contra hall
      push Not at hall
      exact absurd (Finset.sum_nonpos fun j _ => hall j) (not_le.2 hm)
    have hij : i ≠ j := fun h => by rw [← h, hxi] at hj; exact lt_irrefl _ hj
    have hmaxG : ∀ y ∈ divisionSet (∑ i, x i) 0, (∀ i, 0 ≤ y i) →
        ∑ i, G (u i (y i)) ≤ ∑ i, G (u i (x i)) := by
      intro y hy _
      have h1 := hmax y hy
      have h2 : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, g (u i (y i)) =
          ((∑ i, G (u i (y i)) : ℝ) : EReal) := fun y hy => by
        rw [ereal_coe_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (hg.coe_toReal ((hu i).nonneg (hy i)) (hfin _ ((hu i).nonneg (hy i)))).symm
      rw [h2 y hy.1, h2 x hx] at h1
      exact EReal.coe_le_coe_iff.1 h1
    have hφc : ConcaveOn ℝ (Set.Ici 0) fun z => G (u j z) := by
      refine ⟨convex_Ici 0, fun y hy z hz a b ha hb hab => ?_⟩
      have hy' := (hu j).nonneg hy
      have hz' := (hu j).nonneg hz
      refine (hGc.2 hy' hz' ha hb hab).trans (hGm.monotoneOn (convex_Ici 0 hy' hz' ha hb hab)
        ((hu j).nonneg (convex_Ici 0 hy hz ha hb hab)) ((hu j).strictConcave.concaveOn.2 hy hz ha
          hb hab))
    have hs : 0 < G 1 - G 0 :=
      sub_pos.2 (hGm Set.self_mem_Ici (Set.mem_Ici.2 zero_le_one) one_pos)
    set s := G 1 - G 0 with hsdef
    set L := (G (u j (x j / 2)) - G (u j 0)) / (x j / 2 - 0) with hL
    obtain ⟨r, hr, hsteep⟩ := (hu i).exists_steep ((L + 1) / s)
    have hcont : ∃ r' > 0, ∀ e, 0 < e → e < r' → u i e ≤ 1 := by
      have h1 := (hu i).continuousOn 0 Set.self_mem_Ici
      have h2 : ∀ᶠ z in nhdsWithin 0 (Set.Ici 0), u i z < 1 :=
        h1.eventually_lt_const (by rw [(hu i).zero]; exact one_pos)
      obtain ⟨r', hr', h3⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
      exact ⟨r', hr', fun e he her => (h3 ⟨he.le, her⟩).le⟩
    obtain ⟨r', hr', hle1⟩ := hcont
    obtain ⟨e, he0, he⟩ := exists_between (lt_min (lt_min hr hr') (half_pos hj))
    have he1 := he.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have he2 := he.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have he3 := he.trans_le (min_le_right _ _)
    have h1 := transfer_le hx (S := fun i z => G (u i z)) (P := fun z => 0 ≤ z) hx hmaxG hij
      (e := e) (by linarith [hx i]) (by linarith) (by linarith [hx i]) (by linarith)
    simp only [hxi, zero_add, (hu i).zero] at h1
    have h2 : G 0 + u i e * s ≤ G (u i e) := by
      have := hGc.2 (Set.self_mem_Ici (a := (0 : ℝ))) (Set.mem_Ici.2 (zero_le_one' ℝ))
        (sub_nonneg.2 (hle1 e he0 he2)) ((hu i).nonneg he0.le) (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
      rw [hsdef]
      linarith
    have h3 : (L + 1) * e ≤ u i e * s := by
      have := mul_le_mul_of_nonneg_right (hsteep e he0 he1) hs.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne'] at this
    have h4 : G (u j (x j)) - G (u j (x j - e)) ≤ L * e := by
      have e1 := hφc.slope_anti_adjacent (x := 0) (y := x j / 2) (z := x j) Set.self_mem_Ici hj.le
        (half_pos hj) (half_lt_self hj)
      have e2 := hφc.slope_anti_adjacent (x := x j / 2) (y := x j - e) (z := x j)
        (half_pos hj).le hj.le (by linarith) (by linarith)
      have e3 : (G (u j (x j)) - G (u j (x j - e))) / (x j - (x j - e)) ≤ L := by
        refine le_trans ?_ e1
        have := hφc.slope_anti_adjacent (x := x j / 2) (y := x j - e) (z := x j)
          (half_pos hj).le hj.le (by linarith) (by linarith)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
        linarith
      rw [div_le_iff₀ (by linarith)] at e3
      linarith
    linarith

/-- **First-order conditions**: at a maximizer with positive shares the derivatives of
`z ↦ g (u i z)` coincide. -/
theorem foc_eq {g : ℝ → EReal} (hg : IsBargainingTransform g) (hs : SmoothTransform g)
    {u : ι → ℝ → ℝ} (hu : ∀ i, IsBargainingUtility (u i)) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0, ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x i))) (i j : ι) :
    deriv (fun z => (g (u i z)).toReal) (x i) = deriv (fun z => (g (u j z)).toReal) (x j) := by
  classical
  by_cases hij : i = j
  · rw [hij]
  have hd : ∀ i, DifferentiableAt ℝ (fun z => (g (u i z)).toReal) (x i) := fun i => by
    have h1 : DifferentiableAt ℝ (fun z => (g z).toReal) (u i (x i)) :=
      (hs.contDiffAt (Ioi_mem_nhds ((hu i).pos (hx i)))).differentiableAt one_ne_zero
    exact h1.comp (x i) ((hu i).differentiableAt (hx i))
  have hmaxG : ∀ y ∈ divisionSet (∑ i, x i) 0, (∀ i, 0 < y i) →
      ∑ i, (g (u i (y i))).toReal ≤ ∑ i, (g (u i (x i))).toReal := by
    intro y hy hy0
    have h1 := hmax y hy
    have h2 : ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∑ i, g (u i (y i)) =
        ((∑ i, (g (u i (y i))).toReal : ℝ) : EReal) := fun y hy => by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (hg.coe_toReal ((hu i).pos (hy i)).le (hg.ne_bot ((hu i).pos (hy i)))).symm
    rw [h2 y hy0, h2 x hx] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hloc : IsLocalMax (fun e => (g (u i (x i + e))).toReal + (g (u j (x j - e))).toReal) 0 := by
    have hm : Set.Ioo (-(x i)) (x j) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [hx i]) (hx j)
    filter_upwards [hm] with e he
    have := transfer_le (fun i => (hx i).le) (S := fun i z => (g (u i z)).toReal)
      (P := fun z => 0 < z) hx hmaxG hij (e := e) (by linarith [he.1]) (by linarith [he.2])
      (by linarith [he.1]) (by linarith [he.2])
    simpa using this
  have h1 : HasDerivAt (fun e => (g (u i (x i + e))).toReal)
      (deriv (fun z => (g (u i z)).toReal) (x i)) 0 := by
    have h := (hd i).hasDerivAt
    rw [← add_zero (x i)] at h
    simpa using h.comp_const_add (x i) 0
  have h2 : HasDerivAt (fun e => (g (u j (x j - e))).toReal)
      (-deriv (fun z => (g (u j z)).toReal) (x j)) 0 := by
    have h := (hd j).hasDerivAt
    rw [← sub_zero (x j)] at h
    simpa using h.comp_const_sub (x j) 0
  have := hloc.hasDerivAt_eq_zero (h1.add h2)
  linarith

/-- **Theorem 10.8, (II) implies (I)** (p. 151): `g`-rationalizable data are comonotonic, for a
smooth `g`. -/
theorem GRationalizable.comonotonic {g : ℝ → EReal} (hg : IsBargainingTransform g)
    (hs : SmoothTransform g) {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) (h : GRationalizable g x) :
    Comonotonic x := by
  obtain ⟨u, hu, hmax⟩ := h
  have hzero : ∀ i j k, x k i = 0 → x k j = 0 := by
    intro i j k hi
    by_contra hj
    have hm : 0 < ∑ i, x k i :=
      Finset.sum_pos' (fun i _ => hx k i)
        ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hx k j) (Ne.symm hj)⟩
    exact (shares_pos hg hu (hx k) hm (hmax k) i).ne' hi
  refine ⟨fun i j k l hkl => ?_, fun i j k => ⟨hzero i j k, hzero j i k⟩⟩
  have hl : ∀ j, 0 < x l j := fun j => lt_of_le_of_ne (hx l j) fun h =>
    ((hx k i).trans_lt hkl).ne' (hzero j i l h.symm)
  by_cases hk : x k i = 0
  · rw [hzero i j k hk]
    exact hl j
  have hk' : ∀ j, 0 < x k j := fun j => lt_of_le_of_ne (hx k j) fun h => hk (hzero j i k h.symm)
  have hanti : ∀ i, StrictAntiOn (deriv fun z => (g (u i z)).toReal) (Set.Ioi 0) := by
    intro i
    have hG := hg.toReal_concaveOn (convex_Ioi 0) (fun z hz => le_of_lt hz)
      fun z hz => hg.ne_bot hz
    refine StrictConcaveOn.strictAntiOn_deriv ⟨convex_Ioi 0, fun y hy z hz hyz a b ha hb hab => ?_⟩
      fun z hz => ?_
    · have hy' := (hu i).pos hy
      have hz' := (hu i).pos hz
      have h1 := hG.2 hy' hz' ha.le hb.le hab
      have h2 := (hu i).strictConcave.2 (Set.mem_Ici.2 (le_of_lt hy)) (Set.mem_Ici.2 (le_of_lt hz))
        hyz ha hb hab
      have h3 : 0 < a • u i y + b • u i z := by
        simp only [smul_eq_mul]
        exact add_pos (mul_pos ha hy') (mul_pos hb hz')
      exact h1.trans_lt (hg.toReal_lt h3.le (hg.ne_bot h3) h2)
    · have h1 : DifferentiableAt ℝ (fun z => (g z).toReal) (u i z) :=
        (hs.contDiffAt (Ioi_mem_nhds ((hu i).pos hz))).differentiableAt one_ne_zero
      exact h1.comp z ((hu i).differentiableAt hz)
  have h1 := hanti i (hk' i) (hl i) hkl
  rw [foc_eq hg hs hu hl (hmax l) i j, foc_eq hg hs hu hk' (hmax k) i j] at h1
  exact ((hanti j).lt_iff_gt (hl j) (hk' j)).1 h1

/-- **"Since each `u i` is strictly increasing, `u i (x i) = u j (x j)`"** (p. 151): a division that
maximizes the smallest utility gives all agents the same utility. Continuity at `0` is not
needed. -/
theorem claim_10_3_maxmin_equal [Nonempty ι] {u : ι → ℝ → ℝ}
    (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0)) (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i))
    (h0 : ∀ i, u i 0 = 0) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0,
      Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => u i (x i)) (i j : ι) :
    u i (x i) = u j (x j) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsum0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  rcases hsum0.eq_or_lt with hm | hm
  · have : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hm.symm i (Finset.mem_univ i)
    rw [this i, this j, h0, h0]
  set v := Finset.univ.inf' Finset.univ_nonempty fun i => u i (x i) with hv
  have hvle : ∀ i, v ≤ u i (x i) := fun i =>
    Finset.inf'_le (fun i => u i (x i)) (Finset.mem_univ i)
  have hvpos : 0 < v := by
    have hq : 0 < (∑ i, x i) / Fintype.card ι := div_pos hm hn
    have h1 := hmax (fun _ => (∑ i, x i) / Fintype.card ι) ⟨fun _ => hq.le, by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hn.ne'],
        fun _ => hq.le⟩
    refine lt_of_lt_of_le ((Finset.lt_inf'_iff _).2 fun i _ => ?_) h1
    have := hu i Set.self_mem_Ici (Set.mem_Ici.2 hq.le) hq
    rwa [h0] at this
  have key : ∀ j, u j (x j) = v := by
    intro j
    by_contra hne
    have hlt : v < u j (x j) := lt_of_le_of_ne (hvle j) (Ne.symm hne)
    have hxj : 0 < x j := by
      refine lt_of_le_of_ne (hx j) fun h => ?_
      rw [← h, h0] at hlt
      exact lt_asymm hvpos hlt
    have huj : 0 < u j (x j) := hvpos.trans hlt
    set t := (u j (x j) - v) / (2 * u j (x j)) with ht
    have ht0 : 0 < t := div_pos (sub_pos.2 hlt) (by linarith)
    have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    set e := t * x j with he
    have he0 : 0 < e := mul_pos ht0 hxj
    let y : ι → ℝ := fun k => if k = j then x j - e else x k + e / Fintype.card ι
    have hej : e < x j := by rw [he]; exact mul_lt_of_lt_one_left hxj ht1
    have hen : 0 < e / Fintype.card ι := div_pos he0 hn
    have hy0 : ∀ k, 0 ≤ y k := fun k => by
      simp only [y]
      split_ifs
      · linarith
      · linarith [hx k]
    have hys : ∑ k, y k ≤ ∑ k, x k := by
      have h1 : ∀ k, y k ≤ x k + e / Fintype.card ι - if k = j then e else 0 := by
        intro k
        simp only [y]
        split_ifs with hk
        · rw [hk]; linarith
        · linarith
      refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, mul_div_cancel₀ _ hn.ne', Finset.sum_ite_eq' _ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    have h1 := hmax y ⟨hy0, hys, hy0⟩
    refine absurd h1 (not_le.2 ((Finset.lt_inf'_iff _).2 fun k _ => ?_))
    simp only [y]
    split_ifs with hk
    · rw [hk]
      have h2 := (hcu j).2 (Set.self_mem_Ici (a := (0 : ℝ))) (Set.mem_Ici.2 hxj.le) ht0.le
        (sub_pos.2 ht1).le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, h0] at h2
      rw [show x j - e = (1 - t) * x j by rw [he]; ring]
      refine lt_of_lt_of_le ?_ h2
      have h3 : t * u j (x j) = (u j (x j) - v) / 2 := by rw [ht]; field_simp
      linarith
    · exact (hvle k).trans_lt (hu k (hx k) (Set.mem_Ici.2 (by linarith [hx k])) (by linarith))
  rw [key i, key j]

omit [Fintype ι] in
/-- Data for which strictly increasing utilities with value `0` at `0` give all agents the same
utility in every observation are comonotonic. -/
theorem comonotonic_of_equal {u : ι → ℝ → ℝ} (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (h0 : ∀ i, u i 0 = 0) {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (h : ∀ k i j, u i (x k i) = u j (x k j)) : Comonotonic x := by
  refine ⟨fun i j k l hkl => ?_, fun i j k => ?_⟩
  · rw [← (hu j).lt_iff_lt (hx k j) (hx l j), ← h k i j, ← h l i j]
    exact hu i (hx k i) (hx l i) hkl
  · have key : ∀ i, x k i = 0 ↔ u i (x k i) = 0 := fun i => by
      have := ((hu i).eq_iff_eq (hx k i) Set.self_mem_Ici).symm
      rwa [h0 i] at this
    rw [key i, key j, h k i j]

/-- **Theorem 10.8, (III) implies (I)** (p. 151): maxmin rationalizable data are comonotonic. -/
theorem MaxminRationalizable.comonotonic [Nonempty ι] {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (h : MaxminRationalizable x) : Comonotonic x := by
  obtain ⟨u, hu, hmax⟩ := h
  exact comonotonic_of_equal (fun i => (hu i).1) (fun i => (hu i).2.2) hx fun k =>
    claim_10_3_maxmin_equal (fun i => (hu i).1) (fun i => (hu i).2.1.concaveOn)
      (fun i => (hu i).2.2) (hx k) (hmax k)

end CE.Games
