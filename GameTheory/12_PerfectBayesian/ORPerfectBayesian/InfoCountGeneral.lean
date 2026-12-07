/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.AssociatedGeneral

/-!
# The size of the information sets of the associated game (general form)

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, p. 232: in the associated game the
information set of player `i` after `(θ, h)` is `I(θᵢ, h)`, which has `|Θ₋ᵢ|` members. For the
sequentialised associated game `sqForm G` of `ORPerfectBayesian.AssociatedGeneral` (several
movers after a history), the information set `I(θᵢ, h, r)` of the `r`-th mover `i` at `h` also
records the components already chosen at `h` by the `r` earlier movers, each unseen by `i`.

* `sqCompLists F h M`: the lists of components `⟨k, b⟩` along the movers `M`, with `b ∈ Aₖ(h)`;
  `ncard_sqCompLists`: there are `∏_{k ∈ M} |Aₖ(h)|` of them.
* `exists_take_sqComps`: every such list along the first `r` movers at `h` is the list of the
  first `r` components of some `x ∈ A(h)` (`A(h) = ×ₖ Aₖ(h)`, through `exists_comp_agree`).
* `ncard_info_sq`: `|I(θᵢ, h, r)| = ∏_{j ≠ i} |Θⱼ| · ∏_{s < r} |A_{k_s}(h)|`, where `k_s` is the
  `s`-th mover at `h`; `ncard_info_sq_first`: for the first mover (`r = 0`) this is O&R's
  `|Θ₋ᵢ|`.

## Assumptions

None beyond those of `sqForm G` (`N` and the type sets finite): `Set.ncard` is `0` on infinite
sets, and both sides vanish together when some `Aₖ(h)` is infinite.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-- The lists of components `⟨k, b⟩` along the movers `M` with `b ∈ Aₖ(h)`. -/
def sqCompLists (F : SimultaneousGameForm N X B) (h : List X) (M : List N) :
    Set (List ((i : N) × B i)) :=
  {L | L.map Sigma.fst = M ∧ ∀ e ∈ L, e.2 ∈ F.actionSetOf e.1 h}

/-- There are `∏_{k ∈ M} |Aₖ(h)|` lists of components along `M`. -/
theorem ncard_sqCompLists (F : SimultaneousGameForm N X B) (h : List X) (M : List N) :
    (sqCompLists F h M).ncard = (M.map fun k => (F.actionSetOf k h).ncard).prod := by
  induction M with
  | nil =>
    have e : sqCompLists F h [] = {[]} := by
      ext L
      constructor
      · rintro ⟨hL, -⟩
        exact List.map_eq_nil_iff.mp hL
      · rintro rfl
        exact ⟨rfl, by simp⟩
    rw [e, Set.ncard_singleton, List.map_nil, List.prod_nil]
  | cons k M ih =>
    have e : sqCompLists F h (k :: M) =
        (fun p : B k × List ((i : N) × B i) => (⟨k, p.1⟩ : (i : N) × B i) :: p.2) ''
          (F.actionSetOf k h ×ˢ sqCompLists F h M) := by
      ext L
      constructor
      · rintro ⟨hL, hA⟩
        obtain ⟨⟨k', b⟩, L', rfl, hk, hL'⟩ := List.map_eq_cons_iff.mp hL
        obtain rfl : k' = k := hk
        exact ⟨(b, L'), ⟨hA _ List.mem_cons_self,
          hL', fun e he => hA e (List.mem_cons_of_mem _ he)⟩, rfl⟩
      · rintro ⟨⟨b, L'⟩, ⟨hb, hL', hA⟩, rfl⟩
        refine ⟨by simp [hL'], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hb
        · exact hA e he
    have hinj : Injective fun p : B k × List ((i : N) × B i) =>
        (⟨k, p.1⟩ : (i : N) × B i) :: p.2 := by
      rintro ⟨b₁, L₁⟩ ⟨b₂, L₂⟩ e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      exact Prod.ext (sigma_mk_injective e1) e2
    rw [e, Set.ncard_image_of_injective _ hinj, Set.ncard_prod, ih, List.map_cons,
      List.prod_cons]

variable [Fintype N] (F : SimultaneousGameForm N X B)

/-- The first `r` components of a vector `x' ∈ A(h)` form a list of components along the first
`r` movers at `h`. -/
theorem take_sqComps_mem {h : List X} {x' : X} (hx' : h ++ [x'] ∈ F.form.H) (r : ℕ) :
    (sqComps F h x').take r ∈ sqCompLists F h ((sqMovers F h).take r) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [sqComps, ← List.map_take, List.map_map]
    exact List.map_id' _
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take he)
    exact ⟨x', hx', rfl⟩

/-- Every list of components along the first `r` movers at `h` (each in its `Aₖ(h)`) is the list
of the first `r` components of some `x' ∈ A(h)` (`A(h) = ×ₖ Aₖ(h)`). -/
theorem exists_take_sqComps {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) :
    ∀ r, r ≤ (sqMovers F h).length → ∀ L ∈ sqCompLists F h ((sqMovers F h).take r),
      ∃ x', h ++ [x'] ∈ F.form.H ∧ (sqComps F h x').take r = L := by
  intro r
  induction r with
  | zero =>
    rintro - L ⟨hL, -⟩
    rw [List.take_zero, List.map_eq_nil_iff] at hL
    exact ⟨x, hx, by rw [hL, List.take_zero]⟩
  | succ r ih =>
    intro hr L ⟨hL, hA⟩
    have hrl : r < (sqMovers F h).length := hr
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[r]? = some k := ⟨_, List.getElem?_eq_getElem hrl⟩
    rw [List.take_add_one, hk, Option.toList_some] at hL
    obtain ⟨L₀, L₁, rfl, hL₀, hL₁⟩ := List.map_eq_append_iff.mp hL
    obtain ⟨⟨k', b⟩, rfl, hk'⟩ := List.map_eq_singleton_iff.mp hL₁
    have hk'' : k' = k := hk'
    subst hk''
    obtain ⟨x₀, hx₀, e₀⟩ := ih (Nat.le_of_succ_le hr) L₀
      ⟨hL₀, fun e he => hA e (List.mem_append_left _ he)⟩
    obtain ⟨z, hz, hzb⟩ := hA ⟨k', b⟩ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨y, hy, hag, hyk⟩ := exists_comp_agree F hx₀ hz hk
    refine ⟨y, hy, ?_⟩
    have hc : (sqComps F h y)[r]? = some ⟨k', F.comp k' y⟩ := by
      rw [sqComps, List.getElem?_map, hk]
      rfl
    rw [List.take_add_one, hc, Option.toList_some, hyk, ← e₀,
      show F.comp k' z = b from hzb,
      (take_sqComps_eq_iff F).mpr fun j hj => (hag j hj).symm]

variable [DecidableEq N] [∀ i, Fintype (Θ i)] {F} (G : BEGOA F Θ)

/-- The information set `I(θᵢ, h, r)` of the `r`-th mover `i` at `h` is the image of the type
profiles `θ'` with `θ'ᵢ = θᵢ` and the lists of components along the earlier movers. -/
theorem info_sqPos_eq_image {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[r]? = some i) :
    (sqForm G).info (sqPos F θ h x r) =
      (fun p : ((j : N) → Θ j) × List ((j : N) × B j) =>
        sqHist F p.1 h ++ p.2.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)) ''
        ({θ' | θ' i = θ i} ×ˢ sqCompLists F h ((sqMovers F h).take r)) := by
  rw [info_sqPos G hi]
  ext l
  constructor
  · rintro ⟨θ', x', hx', hθ, rfl⟩
    refine ⟨(θ', (sqComps F h x').take r), ⟨hθ, take_sqComps_mem F hx' r⟩, ?_⟩
    simp only [sqPos, sqBlock, ← List.map_take]
  · rintro ⟨⟨θ', L⟩, ⟨hθ, hL⟩, rfl⟩
    obtain ⟨x', hx', e⟩ :=
      exists_take_sqComps F hx r (sq_lt_of_getElem_opt_eq_some hi).le L hL
    refine ⟨θ', x', hx', hθ, ?_⟩
    simp only [sqPos, sqBlock, ← List.map_take, e]

/-- **Claim** (O&R, §12.3, p. 232), for simultaneous moves. The information set
`I(θᵢ, h, r)` of the `r`-th mover `i` at `h` (`(h, x) ∈ H`) has
`∏_{j ≠ i} |Θⱼ| · ∏_{s < r} |A_{k_s}(h)|` members: the types of the other players times the
action sets `A_{k_s}(h)` of the movers `k_s` before `i` at `h`, whose choices `i` does not see. -/
theorem ncard_info_sq {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[r]? = some i) :
    ((sqForm G).info (sqPos F θ h x r)).ncard =
      (∏ j ∈ Finset.univ.erase i, Fintype.card (Θ j)) *
        (((sqMovers F h).take r).map fun k => (F.actionSetOf k h).ncard).prod := by
  classical
  have hinj : Injective fun p : ((j : N) → Θ j) × List ((j : N) × B j) =>
      sqHist F p.1 h ++ p.2.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B) := by
    rintro ⟨θ₁, L₁⟩ ⟨θ₂, L₂⟩ e
    have e1 := congrArg sqHead e
    have e2 := congrArg sqTrail e
    rw [sqHead_sqHist_append, sqHead_sqHist_append] at e1
    rw [sqTrail_append_map_comp, sqTrail_append_map_comp, sqTrail_sqHist,
      sqTrail_sqHist, List.nil_append, List.nil_append] at e2
    exact Prod.ext (Option.some_injective _ e1) e2
  rw [info_sqPos_eq_image G hx hi, Set.ncard_image_of_injective _ hinj, Set.ncard_prod,
    ncard_sqCompLists]
  congr 1
  have hs : {θ' : (j : N) → Θ j | θ' i = θ i} =
      ↑(Finset.univ.filter fun θ' : (j : N) → Θ j => θ' i = θ i) := by
    ext
    simp
  rw [hs, Set.ncard_coe_finset]
  have key : ((Finset.univ.filter fun θ' : (j : N) → Θ j => θ' i = θ i).card : ℝ) =
      ∏ j ∈ Finset.univ.erase i, (Fintype.card (Θ j) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have := sum_ite_prod_erase (fun j (_ : Θ j) => (1 : ℝ)) i (θ i)
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun θ' _ => by split_ifs <;> simp
  exact_mod_cast key

/-- **Claim** (O&R, §12.3, p. 232), for simultaneous moves. The information set
`I(θᵢ, h)` of the first mover `i` at `h` (`(h, x) ∈ H`) has `|Θ₋ᵢ| = ∏_{j ≠ i} |Θⱼ|` members,
as in O&R's associated game. -/
theorem ncard_info_sq_first {θ : (i : N) → Θ i} {h : List X} {x : X} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[0]? = some i) :
    ((sqForm G).info (sqHist F θ h)).ncard = ∏ j ∈ Finset.univ.erase i, Fintype.card (Θ j) := by
  rw [← sqPos_zero F θ h x, ncard_info_sq G hx hi, List.take_zero, List.map_nil,
    List.prod_nil, mul_one]

end OR.PerfectBayesian
