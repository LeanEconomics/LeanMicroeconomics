/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.LucasGame

/-!
# Lucas's game has no stable set (O&R, §14.2, p. 279, claim 14.2 e)

O&R remark (p. 279) that a game may have no stable set, citing Lucas (1969). This module
completes Lucas's proof (W. F. Lucas, RAND RM-5543, 1968 = Trans. AMS 137 (1969) 219–229) for
the game `lucasGame` of `ORStableSetsNucleolus.LucasGame`, which proves step (I).

**Indexing.** As in `LucasGame`, Lucas's player `h` is the index `h - 1` of `Fin 10`; Lucas's
players `7, 9` are the indices `6, 8`. A cyclic quadruple `(i, j, k, r)` (`lucasCyclic`) is one
of Lucas's `(i, j, r, k) = (1,3,4,5), (3,5,6,1), (5,1,2,3)`, i.e. the indices `(0,2,4,3)`,
`(2,4,0,5)`, `(4,0,2,1)`, with `r = j + 1` (Lucas) and `T_i = {i, r, 7, 9}`.

* Points of `B` from odd coordinates (`lucas_B_mk`); `E ≠ ∅` (`lucasE_nonempty`).
* Domination at a point of `E_i` (`lucas_dom_Ei_unpack`): only via `T_i`, with
  `y_r > 0` and `y(T_i) ≤ 2`.
* **Step (II)** (Lucas §6, (13)–(14)): no point of `C ∪ F` dominates a point of `E`
  (`lucas_step_II`).
* Domination within `E` (Lucas §7): `y ∈ E` dominates `x ∈ E_i` iff `y ∈ E_j`, `y_7 > x_7`,
  `y_9 > x_9` and `y(i r 7 9) ≤ 2`, i.e. `y_7 + y_9 ≤ y_j` (`lucas_dom_E_char`,
  `lucas_dom_E_mk`). The regions `G_h(z)` (`lucasG`): `E ∩ Dom⁻¹ x = G_j(x)` for `x ∈ E_i`
  (`lucas_dominators_eq_G`), and `G_j(x) ≠ ∅` (`lucasG_nonempty`).
* **Step (III)** (Lucas §7, (15)–(18)): `E` has no solution, i.e. no `K ⊆ E` is internally
  stable and dominates every point of `E \ K` (`lucas_step_III`). Only the inclusions `⊆` of
  Lucas's identities `E ∩ Dom⁻¹ G_k(z) = G_i(z)`, `E ∩ Dom⁻¹ G_j(z) = G_k(z)` are used, and
  his unproved "`Dom G_j(z) ⊇ G_i(z)`" is proved by an explicit construction.
* **Main theorem** (`lucasGame_not_exists_stableSet`): Lucas's game has no stable set.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### Domination at a point of `E_i` -/

/-- **Lucas, §6, (12).** If `y ∈ B` dominates `x ∈ E_i` (via some `S`, necessarily
`T_i = {i, r, 7, 9}`), then `y_i > x_i`, `y_r > 0`, `y_7 > x_7`, `y_9 > x_9` and
`y(i r 7 9) ≤ v(T_i) = 2`. -/
theorem lucas_dom_Ei_unpack {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasB y) {S : Finset (Fin 10)}
    (h : Dominates lucasGame S y x) :
    x i < y i ∧ 0 < y r ∧ x 6 < y 6 ∧ x 8 < y 8 ∧ y i + y r + y 6 + y 8 ≤ 2 := by
  have hS := lucas_dominates_Ei hc hx hy h
  subst hS
  obtain ⟨-, -, -, hlt, hle⟩ := h
  have hxb := hx.1
  have hxj := hx.2.1
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [lucasV_two (by decide +kernel)] at hle
    have := hxb.2.2.1
    simp only [Fin.isValue, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, forall_eq_or_imp,
      forall_eq] at hle hlt
    refine ⟨hlt.1, by linarith [hlt.2.1], hlt.2.2.1, hlt.2.2.2, by linarith⟩
  · rw [lucasV_two (by decide +kernel)] at hle
    have := hxb.2.2.2.1
    simp only [Fin.isValue, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, forall_eq_or_imp,
      forall_eq] at hle hlt
    refine ⟨hlt.1, by linarith [hlt.2.1], hlt.2.2.1, hlt.2.2.2, by linarith⟩
  · rw [lucasV_two (by decide +kernel)] at hle
    have := hxb.2.1
    simp only [Fin.isValue, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, forall_eq_or_imp,
      forall_eq] at hle hlt
    refine ⟨hlt.1, by linarith [hlt.2.1], hlt.2.2.1, hlt.2.2.2, by linarith⟩

/-- A point of the hypercube `B` from its odd coordinates `c_1, c_3, c_5, c_7, c_9 ∈ [0, 1]`
(the even coordinates are `1 - c_{h-1}`). -/
theorem lucas_B_mk {c0 c2 c4 c6 c8 : ℝ} (h0 : 0 ≤ c0) (h0' : c0 ≤ 1) (h2 : 0 ≤ c2)
    (h2' : c2 ≤ 1) (h4 : 0 ≤ c4) (h4' : c4 ≤ 1) (h6 : 0 ≤ c6) (h6' : c6 ≤ 1) (h8 : 0 ≤ c8)
    (h8' : c8 ≤ 1) :
    lucasB ![c0, 1 - c0, c2, 1 - c2, c4, 1 - c4, c6, 1 - c6, c8, 1 - c8] := by
  refine ⟨lucas_mem_imputations.2 ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · rw [lucas_sum_univ]
    simp
    ring
  all_goals simp

/-- A point of `E_i` lies in `E`. -/
theorem lucasEi_E {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x : Fin 10 → ℝ}
    (hx : lucasEi i j k x) : lucasE x :=
  lucasE_iff.2 ⟨i, j, k, r, hc, hx⟩

/-- `E` is nonempty: the point with Lucas's `x_3 = x_5 = 1`, `x_1 = x_7 = x_9 = 0` lies in
`E_1`. -/
theorem lucasE_nonempty : lucasE ![0, 1 - 0, 1, 1 - 1, 1, 1 - 1, 0, 1 - 0, 0, 1 - 0] := by
  refine Or.inl ⟨lucas_B_mk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Step (II): `C ∪ F` dominates no point of `E` -/

/-- **Lucas, §6, step (II)**, `E ∩ Dom (C ∪ F) = ∅` (with (13) for `C` and (14) for `F`): no
point `y` of the core or of `F` dominates a point `x ∈ E`, via any coalition. Domination is
only possible via `T_i = {i, r, 7, 9}` (`lucas_dom_Ei_unpack`), and then `y_r > 0` and
`y(i r 7 9) ≤ 2` contradict each of `C`, `F_{jk}`, `F_p`, `F_{79}`, `F_{135}`. -/
theorem lucas_step_II {x y : Fin 10 → ℝ} (hx : lucasE x) (hy : y ∈ lucasGame.core ∨ lucasF y)
    (S : Finset (Fin 10)) : ¬ Dominates lucasGame S y x := by
  intro h
  obtain ⟨i, j, k, r, hc, hxi⟩ := lucasE_iff.1 hx
  have hyB : lucasB y := hy.elim lucas_core_subset_B lucasF_B
  obtain ⟨d1, d2, d3, d4, d5⟩ := lucas_dom_Ei_unpack hc hxi hyB h
  have hb := lucasB_bounds hyB
  obtain ⟨y0, y0'⟩ := hb 0
  obtain ⟨y2, y2'⟩ := hb 2
  obtain ⟨y4, y4'⟩ := hb 4
  obtain ⟨y6, y6'⟩ := hb 6
  obtain ⟨y8, y8'⟩ := hb 8
  obtain ⟨-, p0, p2, p4, p6, p8⟩ := hyB
  have hy' : 4 ≤ y 0 + y 2 + y 4 + y 6 + y 8 ∨ lucasF y :=
    hy.imp (fun hC => (lucas_mem_core_iff.1 hC).2) id
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hy' with hC | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ |
      ⟨-, f1, f2, f3, f4, f5⟩ | ⟨-, f1, f2, f3, f4, f5⟩ | ⟨-, f1, f2⟩ | ⟨-, f1, f2, f3⟩ <;>
    linarith

/-! ### Domination within `E` and the regions `G_h(z)` -/

/-- **Lucas, §7**, the regions `G_h(z) = {x ∈ E_h : x_7 > z_7, x_9 > z_9, x(h' h+1 7 9) ≤ 2}`,
`h'` the predecessor of `h` in the cycle `1 → 3 → 5 → 1`. On `E_h` one has `x_{h'} = 1` and
`x_{h+1} = 1 - x_h`, so the last condition reads `x_7 + x_9 ≤ x_h`. Here `(h, a, b)` is the
cyclic triple starting at `h` (so `lucasEi h a b` is `E_h`). -/
def lucasG (h a b : Fin 10) (z x : Fin 10 → ℝ) : Prop :=
  lucasEi h a b x ∧ z 6 < x 6 ∧ z 8 < x 8 ∧ x 6 + x 8 ≤ x h

/-- **Lucas, §7**, domination within `E`: if `y ∈ E` dominates `x ∈ E_i`, then `y ∈ G_j(x)`,
i.e. `y ∈ E_j`, `y_7 > x_7`, `y_9 > x_9` and `y_7 + y_9 ≤ y_j` (Lucas's `y(i r 7 9) ≤ 2`).
(Points of `E_i ∪ E_k` have `y_j = 1`, hence `y_r = 0`, and cannot dominate via `T_i`.) -/
theorem lucas_dom_E_char {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasE y) {S : Finset (Fin 10)}
    (h : Dominates lucasGame S y x) : lucasG j k i x y := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := lucas_dom_Ei_unpack hc hx (lucasE_B hy) h
  obtain ⟨-, p0, p2, p4, p6, p8⟩ := lucasE_B hy
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hy with ⟨hB, e1, e2, e3, e4⟩ | ⟨hB, e1, e2, e3, e4⟩ | ⟨hB, e1, e2, e3, e4⟩ <;>
    first
    | exact ⟨⟨hB, e1, e2, e3, e4⟩, d3, d4, by linarith⟩
    | (exfalso; linarith)

/-- **Lucas, §7**, the converse: every `y ∈ G_j(x)` dominates `x ∈ E_i` via
`T_i = {i, r, 7, 9}` (`y_i = 1 > x_i`, `y_r = 1 - y_j > 0 = x_r`, and
`y(i r 7 9) = 2 - y_j + y_7 + y_9 ≤ 2 = v(T_i)`). -/
theorem lucas_dom_E_mk {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasG j k i x y) : Dominates lucasGame {i, r, 6, 8} y x := by
  obtain ⟨⟨hB, e1, e2, e3, e4⟩, g1, g2, g3⟩ := hy
  obtain ⟨hxB, x1, x2, x3, x4⟩ := hx
  obtain ⟨hyI, p0, p2, p4, p6, p8⟩ := hB
  obtain ⟨hxI, q0, q2, q4, q6, q8⟩ := hxB
  refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hyI, hxI, ?_, ?_⟩ <;>
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals first
    | (intro h hh
       simp only [Finset.mem_insert, Finset.mem_singleton] at hh
       rcases hh with rfl | rfl | rfl | rfl <;> linarith)
    | (rw [lucasV_two (by decide +kernel)]
       simp
       linarith)

/-- The successor of a cyclic quadruple `(i, j, k, r)` is again cyclic: `(j, k, i, r')`. -/
theorem lucasCyclic_next {i j k r : Fin 10} (hc : lucasCyclic i j k r) :
    ∃ r', lucasCyclic j k i r' := by
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨5, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨1, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨3, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Lucas, §7**, `E ∩ Dom⁻¹ x = G_j(x)` for `x ∈ E_i`: the points of `E` dominating `x` are
exactly the points of `G_j(x)`. -/
theorem lucas_dominators_eq_G {i j k r : Fin 10} (hc : lucasCyclic i j k r)
    {x y : Fin 10 → ℝ} (hx : lucasEi i j k x) :
    (lucasE y ∧ ∃ S, Dominates lucasGame S y x) ↔ lucasG j k i x y := by
  constructor
  · rintro ⟨hy, S, h⟩
    exact lucas_dom_E_char hc hx hy h
  · intro hy
    obtain ⟨r', hc'⟩ := lucasCyclic_next hc
    exact ⟨lucasEi_E hc' hy.1, _, lucas_dom_E_mk hc hx hy⟩

/-- **Lucas, §7**, `G_j(x) ≠ ∅` for `x ∈ E_i` ("it is clear that the `G_j(y)` are
nonempty"): with `ε = (1 - x_7 - x_9)/4 > 0`, the point of `E_j` with `y_7 = x_7 + ε`,
`y_9 = x_9 + ε` and `y_j = y_7 + y_9 < 1` lies in `G_j(x)`. -/
theorem lucasG_nonempty {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x : Fin 10 → ℝ}
    (hx : lucasEi i j k x) : ∃ y, lucasG j k i x y := by
  obtain ⟨hxB, -, -, -, h4⟩ := hx
  obtain ⟨x6, -⟩ := lucasB_bounds hxB 6
  obtain ⟨x8, -⟩ := lucasB_bounds hxB 8
  set e : ℝ := (1 - x 6 - x 8) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : x 6 + x 8 + 2 * e < 1 := by rw [he]; linarith
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨![1, 1 - 1, x 6 + x 8 + 2 * e, 1 - (x 6 + x 8 + 2 * e), 1, 1 - 1, x 6 + e,
      1 - (x 6 + e), x 8 + e, 1 - (x 8 + e)], ⟨lucas_B_mk (by norm_num) le_rfl (by linarith)
      (by linarith) (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · refine ⟨![1, 1 - 1, 1, 1 - 1, x 6 + x 8 + 2 * e, 1 - (x 6 + x 8 + 2 * e), x 6 + e,
      1 - (x 6 + e), x 8 + e, 1 - (x 8 + e)], ⟨lucas_B_mk (by norm_num) le_rfl (by norm_num)
      le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · refine ⟨![x 6 + x 8 + 2 * e, 1 - (x 6 + x 8 + 2 * e), 1, 1 - 1, 1, 1 - 1, x 6 + e,
      1 - (x 6 + e), x 8 + e, 1 - (x 8 + e)], ⟨lucas_B_mk (by linarith) (by linarith)
      (by norm_num) le_rfl (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-! ### Step (III): `E` has no solution -/

/-- **Lucas, §7, (15)–(18)**, for a fixed cyclic triple `(i, j, k)` and `z ∈ K ∩ E_j`. Here `K`
is a subset of `E` that is internally stable and dominates every point of `E \ K` (Lucas's
(3'), (4')).
* (15) `K ∩ G_k(z) = ∅`: points of `G_k(z)` dominate `z`.
* (16) `K ∩ G_i(z) ≠ ∅`: a point `w ∈ G_k(z)` is not in `K`, so it is dominated by some
  `u ∈ K`, and `u ∈ G_i(w) ⊆ G_i(z)`.
* (17) `G_j(z) ⊆ K`: a point of `G_j(z) \ K` would be dominated by a point of
  `G_k(z) ∩ K`.
* (18) `u ∈ G_i(z)` is dominated by a point `w ∈ G_j(u) ⊆ G_j(z) ⊆ K`, contradicting internal
  stability. -/
theorem lucas_step_III_aux {i j k ri rj rk : Fin 10} (hci : lucasCyclic i j k ri)
    (hcj : lucasCyclic j k i rj) (hck : lucasCyclic k i j rk) {K : Set (Fin 10 → ℝ)}
    (hK : ∀ x ∈ K, lucasE x) (hint : ∀ y ∈ K, ∀ x ∈ K, ∀ S, ¬ Dominates lucasGame S y x)
    (hext : ∀ x, lucasE x → x ∉ K → ∃ y ∈ K, ∃ S, Dominates lucasGame S y x)
    {z : Fin 10 → ℝ} (hzK : z ∈ K) (hz : lucasEi j k i z) : False := by
  -- (15)
  have h15 : ∀ w, lucasG k i j z w → w ∉ K := fun w hw hwK =>
    hint w hwK z hzK _ (lucas_dom_E_mk hcj hz hw)
  -- (16)
  obtain ⟨w, hw⟩ := lucasG_nonempty hcj hz
  obtain ⟨u, huK, S, hu⟩ := hext w (lucasEi_E hck hw.1) (h15 w hw)
  have hu' : lucasG i j k w u := lucas_dom_E_char hck hw.1 (hK u huK) hu
  have hG : lucasG i j k z u :=
    ⟨hu'.1, hw.2.1.trans hu'.2.1, hw.2.2.1.trans hu'.2.2.1, hu'.2.2.2⟩
  -- (17)
  have h17 : ∀ x, lucasG j k i z x → x ∈ K := by
    intro x hx
    by_contra hxK
    obtain ⟨v, hvK, S', hv⟩ := hext x (lucasEi_E hcj hx.1) hxK
    have hv' : lucasG k i j x v := lucas_dom_E_char hcj hx.1 (hK v hvK) hv
    exact h15 v ⟨hv'.1, hx.2.1.trans hv'.2.1, hx.2.2.1.trans hv'.2.2.1, hv'.2.2.2⟩ hvK
  -- (18)
  obtain ⟨w', hw'⟩ := lucasG_nonempty hci hG.1
  exact hint w' (h17 w' ⟨hw'.1, hG.2.1.trans hw'.2.1, hG.2.2.1.trans hw'.2.2.1, hw'.2.2.2⟩)
    u huK _ (lucas_dom_E_mk hci hG.1 hw')

/-- **Lucas, §7, step (III)**: there is no solution `K'` for `E`, i.e. no `K ⊆ E` that is
internally stable (no point of `K` dominates another, Lucas's (3')) and dominates every point
of `E \ K` (Lucas's (4')). `K ≠ ∅` because `E ≠ ∅`; a point `z ∈ K` lies in some `E_j`, and
`lucas_step_III_aux` applies to the cyclic triple with middle `j`. -/
theorem lucas_step_III : ¬ ∃ K : Set (Fin 10 → ℝ), (∀ x ∈ K, lucasE x) ∧
    (∀ y ∈ K, ∀ x ∈ K, ∀ S, ¬ Dominates lucasGame S y x) ∧
    (∀ x, lucasE x → x ∉ K → ∃ y ∈ K, ∃ S, Dominates lucasGame S y x) := by
  rintro ⟨K, hK, hint, hext⟩
  obtain ⟨z, hzK⟩ : K.Nonempty := by
    by_cases he : ![0, 1 - 0, 1, 1 - 1, 1, 1 - 1, 0, 1 - 0, 0, 1 - 0] ∈ K
    · exact ⟨_, he⟩
    · obtain ⟨y, hy, -⟩ := hext _ lucasE_nonempty he
      exact ⟨y, hy⟩
  rcases hK z hzK with h | h | h
  · exact lucas_step_III_aux (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hK hint hext hzK h
  · exact lucas_step_III_aux (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) hK hint
      hext hzK h
  · exact lucas_step_III_aux (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hK hint hext hzK h

/-! ### Main theorem -/

/-- **Claim 14.2 e** (O&R, §14.2, p. 279; Lucas 1969): Lucas's ten-player game has no stable
set. Proof (Lucas §4): a stable set `Y` contains the core (`proposition_279_2_a`), hence by
step (I) (`lucas_step_I`) and internal stability `Y ⊆ C ∪ E ∪ F`. By step (II)
(`lucas_step_II`) a point of `E \ Y` can only be dominated by a point of `Y ∩ E`, so
`Y ∩ E` would be a solution for `E`, contradicting step (III) (`lucas_step_III`). -/
theorem lucasGame_not_exists_stableSet : ¬ ∃ Y, IsStableSet lucasGame Y := by
  rintro ⟨Y, hY⟩
  have hcore := proposition_279_2_a hY
  obtain ⟨hYA, hint, hext⟩ := hY
  have hsub : ∀ y ∈ Y, y ∈ lucasGame.core ∨ lucasE y ∨ lucasF y := by
    intro y hy
    by_cases hC : y ∈ lucasGame.core
    · exact Or.inl hC
    by_cases hE : lucasE y
    · exact Or.inr (Or.inl hE)
    by_cases hF : lucasF y
    · exact Or.inr (Or.inr hF)
    obtain ⟨c, hc, S, hd⟩ := lucas_step_I (hYA hy) hC hE hF
    exact absurd hd (hint y hy c (hcore hc) S)
  refine lucas_step_III ⟨{x | x ∈ Y ∧ lucasE x}, fun x hx => hx.2,
    fun y hy x hx S => hint x hx.1 y hy.1 S, fun x hx hxK => ?_⟩
  have hxY : x ∉ Y := fun h => hxK ⟨h, hx⟩
  obtain ⟨y, hy, S, hd⟩ := hext x (lucasE_B hx).1 hxY
  rcases hsub y hy with hC | hE | hF
  · exact absurd hd (lucas_step_II hx (Or.inl hC) S)
  · exact ⟨y, ⟨hy, hE⟩, S, hd⟩
  · exact absurd hd (lucas_step_II hx (Or.inr hF) S)

end OR.StableSetsNucleolus
