/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.IncompleteInformation
import KrishnaPackagesPositions.PositionsVCG

/-!
# The generalised second-price auction

Krishna, *Auction Theory*, §17.2, pp. 244-245, and Problem 17.5, p. 248.

In the sealed-bid generalised second-price auction (GSP) the bidder with the `k`-th highest bid gets
position `k` and pays the next bid `b^{k+1}` per unit. Ties are broken by any fixed rule: a *ranking
rule* `ρ` gives for all bids `b` an order `ρ b 1, ρ b 2, …` of the bidders with decreasing bids. All
results hold for every ranking rule.

* `claim_17_gsp_nash_iff`: all pure equilibria of the GSP with complete information, for any numbers
  `K < N` of positions and bidders. If the bidder with rank `k` takes a position `m > k`, he pays
  `b^{m+1}`; if he takes a position `m < k`, he pays `b^m`, because he pushes the holder of that
  position down. The bids are an equilibrium if and only if nobody gains by such a move, and nobody
  has a negative payoff.
* `claim_17_gsp_vcg`: the GSP has an equilibrium with the allocation and payments of the VCG
  mechanism.

Problem 17.5 is treated in the module `GSPEquilibria`.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects Krishna.Foundations

variable {ι : Type*} [Fintype ι]

/-! ### Rankings -/

/-- If at least `m` bidders other than the one with rank `k` bid at least `t`, then the `m`-th
highest of the other bids is at least `t`. -/
theorem IsRanking.le_other {b : ι → ℝ} {e : ℕ → ι} (h : IsRanking b e) {k : ℕ} (hk : 1 ≤ k)
    {m : ℕ} (hm : 1 ≤ m) (hmN : m + 1 ≤ Fintype.card ι) {t : ℝ}
    {B : Finset ι} (hB : e k ∉ B) (hcard : m ≤ B.card) (ht : ∀ l ∈ B, t ≤ b l) :
    t ≤ if k ≤ m then b (e (m + 1)) else b (e m) := by
  classical
  by_contra hlt
  have hrank : ∀ q, 1 ≤ q → q ≤ Fintype.card ι → b (e q) < t →
      B ⊆ ((Finset.Icc 1 (q - 1)).erase k).image e := fun q hq hqN hbq l hl => by
    obtain ⟨r, hr, hrN, rfl⟩ := h.exists_rank l
    refine Finset.mem_image.2 ⟨r, Finset.mem_erase.2 ⟨fun hc => ?_, Finset.mem_Icc.2 ⟨hr, ?_⟩⟩, rfl⟩
    · rw [hc] at hl; exact hB hl
    · by_contra hn
      have := h.anti q r hq (by omega) hrN
      linarith [ht _ hl]
  split_ifs at hlt with hkm
  · have h1 := Finset.card_le_card (hrank (m + 1) (by omega) hmN (not_le.1 hlt))
    have h2 := h1.trans Finset.card_image_le
    rw [Nat.add_sub_cancel, Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hk, hkm⟩),
      Nat.card_Icc] at h2
    omega
  · have h1 := Finset.card_le_card (hrank m hm (by omega) (not_le.1 hlt))
    have h2 := h1.trans Finset.card_image_le
    have h3 := Finset.card_le_card (Finset.erase_subset k (Finset.Icc 1 (m - 1)))
    rw [Nat.card_Icc] at h3
    omega

/-- If the bidder with rank `k` changes his bid and obtains rank `m`, then the next bid below him is
the old bid of rank `m + 1` if `k ≤ m`, and the old bid of rank `m` if `m < k`. -/
theorem IsRanking.next_bid {b b' : ι → ℝ} {e e' : ℕ → ι} (h : IsRanking b e)
    (h' : IsRanking b' e') {k m : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (hm : 1 ≤ m)
    (hmN : m + 1 ≤ Fintype.card ι) (hkm : e' m = e k) (hb : ∀ j, j ≠ e k → b' j = b j) :
    b' (e' (m + 1)) = if k ≤ m then b (e (m + 1)) else b (e m) := by
  classical
  have hset : ∀ (c : ℕ → ι) (r q : ℕ), (∀ i j, 1 ≤ i → i ≤ Fintype.card ι → 1 ≤ j →
      j ≤ Fintype.card ι → c i = c j → i = j) → 1 ≤ r → r ≤ Fintype.card ι →
      q ≤ Fintype.card ι → c r ∉ ((Finset.Icc 1 q).erase r).image c ∧
        (((Finset.Icc 1 q).erase r).image c).card = ((Finset.Icc 1 q).erase r).card := by
    intro c r q hc hr hrN hq
    constructor
    · intro hmem
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact hj.1 (hc _ _ hj.2.1 (by omega) hr hrN he)
    · refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hi hj
      exact hc _ _ hi.2.1 (by omega) hj.2.1 (by omega) hij
  refine le_antisymm ?_ ?_
  · obtain ⟨h1, h2⟩ := hset e' m (m + 1) h'.inj hm (by omega) hmN
    refine h.le_other hk hm hmN (B := ((Finset.Icc 1 (m + 1)).erase m).image e')
      (by rwa [← hkm]) ?_ fun l hl => ?_
    · rw [h2, Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hm, by omega⟩), Nat.card_Icc]
      omega
    · rw [← hb l fun hc => h1 (by rw [hkm, ← hc]; exact hl)]
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact h'.anti j (m + 1) hj.2.1 hj.2.2 hmN
  · have key : ∀ q, q ≤ Fintype.card ι → m ≤ ((Finset.Icc 1 q).erase k).card →
        b (e q) ≤ b' (e' (m + 1)) := fun q hqN hq => by
      obtain ⟨h1, h2⟩ := hset e k q h.inj hk hkN hqN
      have h3 := h'.le_other hm hm hmN (t := b (e q))
        (B := ((Finset.Icc 1 q).erase k).image e) (by rwa [hkm]) (by rwa [h2]) fun l hl => by
          rw [hb l fun hc => h1 (by rw [← hc]; exact hl)]
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
          rw [Finset.mem_erase, Finset.mem_Icc] at hj
          exact h.anti j q hj.2.1 hj.2.2 hqN
      rwa [ite_eq_left le_rfl] at h3
    split_ifs with hc
    · refine key (m + 1) hmN ?_
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hk, by omega⟩), Nat.card_Icc]
      omega
    · refine key m (by omega) ?_
      rw [Finset.erase_eq_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
      omega

/-- For different bids the ranking is unique. -/
theorem IsRanking.unique {b : ι → ℝ} (hinj : Function.Injective b) {e e' : ℕ → ι}
    (h : IsRanking b e) (h' : IsRanking b e') {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    e k = e' k := by
  classical
  have key : ∀ {e e' : ℕ → ι}, IsRanking b e → IsRanking b e' → b (e k) ≤ b (e' k) := by
    intro e e' h h'
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.Icc 1 k).image e ⊆ (Finset.Icc 1 (k - 1)).image e' := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_Icc] at hr
      obtain ⟨q, hq, hqN, he⟩ := h'.exists_rank (e r)
      refine Finset.mem_image.2 ⟨q, Finset.mem_Icc.2 ⟨hq, ?_⟩, he⟩
      by_contra hn
      have h1 := h'.anti k q hk (by omega) hqN
      have h2 := h.anti r k hr.1 hr.2 hkN
      rw [he] at h1
      linarith
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_image_of_injOn fun i hi j hj hij => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
        exact h.inj i j hi.1 (by omega) hj.1 (by omega) hij, Nat.card_Icc, Nat.card_Icc] at h1
    omega
  exact hinj (le_antisymm (key h h') (key h' h))

/-- Bids can be prescribed by the rank of the values. -/
theorem IsRanking.exists_bids {x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e) (β : ℕ → ℝ) :
    ∃ b : ι → ℝ, ∀ r, 1 ≤ r → r ≤ Fintype.card ι → b (e r) = β r := by
  choose r hr using h.exists_rank
  exact ⟨fun i => β (r i), fun q hq hqN => by
    have := hr (e q)
    simp only
    rw [h.inj _ _ this.1 this.2.1 hq hqN this.2.2]⟩

/-- Strictly decreasing bids are ranked by the given order, and they are different. -/
theorem isRanking_of_strict {b x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e)
    (hb : ∀ r, 1 ≤ r → r < Fintype.card ι → b (e (r + 1)) < b (e r)) :
    IsRanking b e ∧ Function.Injective b := by
  have hs : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι → b (e k) < b (e j) := by
    intro j k hj hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun hk => hb j hj hk
    | succ k hjk ih => exact fun hk => (hb k (by omega) hk).trans (ih (by omega))
  refine ⟨⟨h.inj, fun j k hj hjk hk => ?_⟩, fun i l hil => ?_⟩
  · rcases hjk.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (hs j k hj h1 hk).le
  · obtain ⟨j, hj, hjN, rfl⟩ := h.exists_rank i
    obtain ⟨k, hk, hkN, rfl⟩ := h.exists_rank l
    rcases lt_trichotomy j k with h1 | h1 | h1
    · exact absurd hil (hs j k hj h1 hkN).ne'
    · rw [h1]
    · exact absurd hil (hs k j hk h1 hjN).ne

/-! ### The auction -/

/-- A rule that ranks the bidders by their bids and breaks ties in some way. -/
def IsRankingRule (ρ : (ι → ℝ) → ℕ → ι) : Prop := ∀ b, IsRanking b (ρ b)

/-- Ranking rules exist. -/
theorem exists_rankingRule [Nonempty ι] : ∃ ρ : (ι → ℝ) → ℕ → ι, IsRankingRule ρ := by
  choose ρ hρ using fun b : ι → ℝ => exists_ranking b
  exact ⟨ρ, hρ⟩

variable [DecidableEq ι]

/-- The payoff in the generalised second-price auction (Krishna, p. 244): the bidder with the `k`-th
highest bid gets position `k` at the price `b^{k+1}` per unit. For `k > K` the payoff is `0`, since
`α_k = 0`. -/
def gspPayoff (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (b : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι), if ρ b k = i then α k * (v - b (ρ b (k + 1))) else 0

/-- The total payment `α_k b^{k+1}` of the bidder with the `k`-th highest bid. -/
def gspPayment (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι), if ρ b k = i then α k * b (ρ b (k + 1)) else 0

/-- Payoff and payment of the bidder with rank `k`. -/
theorem gspPayoff_eq {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) (α : ℕ → ℝ) (b : ι → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (v : ℝ) :
    gspPayoff α ρ b (ρ b k) v = α k * (v - b (ρ b (k + 1))) ∧
      gspPayment α ρ b (ρ b k) = α k * b (ρ b (k + 1)) := by
  have h : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 (Fintype.card ι),
      if ρ b j = ρ b k then f j else 0) = f k := fun f => by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have : ρ b j ≠ ρ b k := fun he => hne ((hρ b).inj _ _ hj.1 hj.2 hk hkN he)
      simp only [this, ↓reduceIte]
    · intro hc
      exact absurd (Finset.mem_Icc.2 ⟨hk, hkN⟩) hc
  exact ⟨h fun j => α j * (v - b (ρ b (j + 1))), h fun j => α j * b (ρ b (j + 1))⟩

/-- An equilibrium of the generalised second-price auction with complete information: the bids are
nonnegative, and no bidder gains by another nonnegative bid. -/
def IsGSPEquilibrium (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (x b : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∀ (i : ι) (d : ℝ), 0 ≤ d →
    gspPayoff α ρ (Function.update b i d) i (x i) ≤ gspPayoff α ρ b i (x i)

/-- The generalised second-price auction with complete information as a game in normal form. -/
def gspGame (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (x : ι → ℝ) : Game ι fun _ => Set.Ici (0 : ℝ) where
  payoff i b := gspPayoff α ρ (fun j => (b j : ℝ)) i (x i)

/-- The equilibria are the Nash equilibria of this game. -/
theorem isGSPEquilibrium_iff_isNash (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (x : ι → ℝ)
    (b : ι → Set.Ici (0 : ℝ)) :
    IsGSPEquilibrium α ρ x (fun j => (b j : ℝ)) ↔ IsNash (gspGame α ρ x) b := by
  have h : ∀ i (d : Set.Ici (0 : ℝ)), (fun j => ((Function.update b i d j : Set.Ici (0 : ℝ)) : ℝ)) =
      Function.update (fun j => (b j : ℝ)) i d := fun i d => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine ⟨fun h1 i d => ?_, fun h1 => ⟨fun i => (b i).2, fun i d hd => ?_⟩⟩
  · have := h1.2 i d d.2
    rw [← h i d] at this
    exact this
  · have := h1 i ⟨d, hd⟩
    simp only [gspGame] at this
    rw [h i ⟨d, hd⟩] at this
    exact this

variable {α : ℕ → ℝ} {K : ℕ}

/-- **All equilibria of the GSP** (Krishna, Problem 17.5 b, p. 248, for any numbers `K < N` of
positions and bidders). Write `x^k` and `b^k` for the value and the bid of the bidder with the
`k`-th highest bid. Nonnegative bids are an equilibrium if and only if for every rank `k`

* `α_k (x^k - b^{k+1}) ≥ 0`,
* `α_k (x^k - b^{k+1}) ≥ α_m (x^k - b^{m+1})` for all positions `m > k`,
* `α_k (x^k - b^{k+1}) ≥ α_m (x^k - b^m)` for all positions `m < k`.

This holds for every rule that breaks ties. -/
theorem claim_17_gsp_nash_iff (hα : IsPositions α K) (hK : K < Fintype.card ι)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    IsGSPEquilibrium α ρ x b ↔ ∀ k, 1 ≤ k → k ≤ Fintype.card ι →
      0 ≤ α k * (x (ρ b k) - b (ρ b (k + 1))) ∧
      (∀ m, k < m → m ≤ K →
        α m * (x (ρ b k) - b (ρ b (m + 1))) ≤ α k * (x (ρ b k) - b (ρ b (k + 1)))) ∧
      ∀ m, 1 ≤ m → m < k → m ≤ K →
        α m * (x (ρ b k) - b (ρ b m)) ≤ α k * (x (ρ b k) - b (ρ b (k + 1))) := by
  -- the payoff of the bidder with rank `k` who deviates to the bid `d`
  have hdev : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ∀ d, ∃ m, 1 ≤ m ∧ m ≤ Fintype.card ι ∧
      ρ (Function.update b (ρ b k) d) m = ρ b k ∧
      gspPayoff α ρ (Function.update b (ρ b k) d) (ρ b k) (x (ρ b k)) = α m * (x (ρ b k) -
        Function.update b (ρ b k) d (ρ (Function.update b (ρ b k) d) (m + 1))) ∧
      (m ≤ K → Function.update b (ρ b k) d (ρ (Function.update b (ρ b k) d) (m + 1)) =
        if k ≤ m then b (ρ b (m + 1)) else b (ρ b m)) := by
    intro k hk hkN d
    obtain ⟨m, hm, hmN, he⟩ := (hρ (Function.update b (ρ b k) d)).exists_rank (ρ b k)
    refine ⟨m, hm, hmN, he, ?_, fun hmK => ?_⟩
    · have := (gspPayoff_eq hρ α (Function.update b (ρ b k) d) hm hmN (x (ρ b k))).1
      rwa [he] at this
    · exact (hρ b).next_bid (hρ _) hk hkN hm (by omega) he fun j hj => Function.update_of_ne hj _ _
  constructor
  · rintro ⟨-, hN⟩ k hk hkN
    rw [← (gspPayoff_eq hρ α b hk hkN (x (ρ b k))).1]
    set u := gspPayoff α ρ b (ρ b k) (x (ρ b k)) with hu
    have h0 : 0 ≤ u := by
      refine le_trans ?_ (hN (ρ b k) 0 le_rfl)
      obtain ⟨m, hm, hmN, he, h1, -⟩ := hdev k hk hkN 0
      rw [h1]
      rcases le_or_gt m K with hmK | hmK
      · have h2 := (hρ (Function.update b (ρ b k) 0)).anti m (m + 1) hm (by omega) (by omega)
        rw [he, Function.update_self] at h2
        exact mul_nonneg (hα.nonneg hm) (by linarith [hx (ρ b k)])
      · rw [hα.zero m hmK, zero_mul]
    -- a bid slightly above the `m`-th highest of the other bids
    have key : ∀ m, 1 ≤ m → m ≤ K →
        α m * (x (ρ b k) - if k ≤ m then b (ρ b (m + 1)) else b (ρ b m)) ≤ u := by
      intro m hm hmK
      set c := if k ≤ m then b (ρ b (m + 1)) else b (ρ b m) with hc
      have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> exact hb _
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hαm := hα.pos m hm hmK
      have hη : 0 < δ / α m := div_pos hδ hαm
      have hηδ : α m * (δ / α m) = δ := mul_div_cancel₀ δ hαm.ne'
      rcases le_or_gt (x (ρ b k)) (c + δ / α m) with h2 | h2
      · have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h2) hαm.le
        linarith
      · refine le_trans ?_ (add_le_add_left (hN (ρ b k) (c + δ / α m) (by linarith)) δ)
        obtain ⟨m', hm', hmN', he, h3, -⟩ := hdev k hk hkN (c + δ / α m)
        have hmm : m' ≤ m := by
          by_contra hlt
          rw [not_le] at hlt
          have hr := hρ (Function.update b (ρ b k) (c + δ / α m))
          have hnot : ρ b k ∉ (Finset.Icc 1 m).image
              (ρ (Function.update b (ρ b k) (c + δ / α m))) := fun hmem => by
            obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hmem
            rw [Finset.mem_Icc] at hj
            have := hr.inj j m' hj.1 (by omega) hm' hmN' (hje.trans he.symm)
            omega
          have h4 := (hρ b).le_other hk hm (by omega) (t := c + δ / α m) hnot (by
            rw [Finset.card_image_of_injOn fun i hi j hj hij => by
                rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
                exact hr.inj i j hi.1 (by omega) hj.1 (by omega) hij, Nat.card_Icc]
            omega) fun l hl => by
              have hne : l ≠ ρ b k := fun hc => hnot (by rwa [hc] at hl)
              rw [← Function.update_of_ne hne (c + δ / α m) b]
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
              rw [Finset.mem_Icc] at hj
              have := hr.anti j m' hj.1 (by omega) hmN'
              rwa [he, Function.update_self] at this
          rw [← hc] at h4
          linarith
        have h5 := (hρ (Function.update b (ρ b k) (c + δ / α m))).anti m' (m' + 1) hm' (by omega)
          (by omega)
        rw [he, Function.update_self] at h5
        rw [h3]
        have h6 := mul_le_mul_of_nonneg_right (hα.le_of_le hm' hmm)
          (sub_nonneg.2 h2.le)
        have h7 := mul_le_mul_of_nonneg_left (sub_le_sub_left h5 (x (ρ b k))) (hα.nonneg hm')
        have h8 : α m * (x (ρ b k) - (c + δ / α m)) = α m * (x (ρ b k) - c) - δ := by
          rw [← sub_sub, mul_sub, hηδ]
        linarith
    refine ⟨h0, fun m hkm hmK => ?_, fun m hm hmk hmK => ?_⟩
    · have := key m (by omega) hmK
      rwa [ite_eq_left hkm.le] at this
    · have := key m hm hmK
      rwa [ite_eq_right (not_le.2 hmk)] at this
  · refine fun h => ⟨hb, fun i d _ => ?_⟩
    obtain ⟨k, hk, hkN, rfl⟩ := (hρ b).exists_rank i
    obtain ⟨m, hm, hmN, he, h1, h2⟩ := hdev k hk hkN d
    obtain ⟨h3, h4, h5⟩ := h k hk hkN
    rw [h1, (gspPayoff_eq hρ α b hk hkN (x (ρ b k))).1]
    rcases le_or_gt m K with hmK | hmK
    · rw [h2 hmK]
      split_ifs with hkm
      · rcases hkm.eq_or_lt with h6 | h6
        · rw [← h6]
        · exact h4 m h6 hmK
      · exact h5 m hm (not_le.1 hkm) hmK
    · rw [hα.zero m hmK, zero_mul]
      exact h3

/-- The bids `b^1 = t` and `α_{k-1} b^k = ∑_{j=k}^{K+1} (α_{j-1} - α_j) x^j` for `2 ≤ k ≤ K + 1`,
for which the payments in the GSP are the VCG payments; `b^k = x^k` for `k > K + 1`. These are the
drop-out prices of (17.5) and (17.6):
`b^k = x^k - (α_k / α_{k-1}) (x^k - b^{k+1})`. -/
noncomputable def vcgBid (α : ℕ → ℝ) (K : ℕ) (x : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then t else if k ≤ K + 1 then positionPay α K x (k - 1) / α (k - 1) else x k

/-- **An equilibrium of the GSP with the VCG outcome** (Krishna, Problem 17.5 a, p. 248, for any
numbers `K < N`, `K ≥ 1`). Let `x^1 > x^2 > … > x^N ≥ 0`. If the bidder with the `k`-th highest
value bids `vcgBid`, and the first one bids any `t ≥ x^1`, then the bids are an equilibrium,
positions are allotted in the order of the values, and all payments are those of the VCG
mechanism. -/
theorem claim_17_gsp_vcg (hα : IsPositions α K) (hK1 : 1 ≤ K) (hK : K < Fintype.card ι)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) {t : ℝ} (ht : x (e 1) ≤ t) {b : ι → ℝ}
    (hb : ∀ r, 1 ≤ r → r ≤ Fintype.card ι → b (e r) = vcgBid α K (fun j => x (e j)) t r) :
    IsGSPEquilibrium α ρ x b ∧ ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ρ b k = e k ∧
      gspPayment α ρ b (e k) = positionPay α K (fun j => x (e j)) k := by
  have hstrict : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι → x (e k) < x (e j) :=
    fun j k hj hjk hk => lt_of_le_of_ne (he.anti j k hj hjk.le hk) fun hc => by
      have := he.inj _ _ (by omega) hk hj (by omega) (hinj hc)
      omega
  -- the bids for the positions
  have hpay : ∀ k, 1 ≤ k → k ≤ K →
      α k * b (e (k + 1)) = positionPay α K (fun j => x (e j)) k := fun k hk hkK => by
    rw [hb (k + 1) (by omega) (by omega), vcgBid]
    simp only [show k + 1 ≠ 1 by omega, show k + 1 ≤ K + 1 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    exact mul_div_cancel₀ _ (hα.pos k hk hkK).ne'
  have hlast : ∀ k, K + 1 ≤ k → k ≤ Fintype.card ι → b (e k) = x (e k) := fun k hk hkN => by
    rcases hk.eq_or_lt with h | h
    · subst h
      have h1 := hpay K hK1 le_rfl
      rw [positionPay_eq_menu, menuPrice_step le_rfl, menuPrice_of_lt (Nat.lt_succ_self K),
        hα.zero _ (Nat.lt_succ_self K), sub_zero, add_zero] at h1
      exact mul_left_cancel₀ (hα.pos K hK1 le_rfl).ne' h1
    · rw [hb k (by omega) hkN, vcgBid]
      simp only [show k ≠ 1 by omega, show ¬ k ≤ K + 1 by omega, ↓reduceIte]
  have hstep : ∀ k, 2 ≤ k → k ≤ K →
      α (k - 1) * b (e k) = (α (k - 1) - α k) * x (e k) + α k * b (e (k + 1)) := fun k hk hkK => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 := hpay m (by omega) (by omega)
    have h2 := hpay (m + 1) (by omega) hkK
    rw [positionPay_eq_menu, menuPrice_step (by omega),
      ← positionPay_eq_menu α K (fun j => x (e j)) (m + 1), ← h2] at h1
    rw [Nat.add_sub_cancel]
    exact h1
  have hle : ∀ k, 2 ≤ k → k ≤ Fintype.card ι → b (e k) ≤ x (e k) := by
    intro k hk hkN
    induction hkN using Nat.decreasingInduction with
    | self => exact (hlast _ (by omega) le_rfl).le
    | of_succ k hkN ih =>
      rcases le_or_gt k K with h | h
      · have h1 := hstep k hk h
        have h2 := (ih (by omega)).trans (hstrict k (k + 1) (by omega) (by omega) hkN).le
        have h3 := mul_le_mul_of_nonneg_left h2 (hα.nonneg (k := k) (by omega))
        exact le_of_mul_le_mul_left (by linarith) (hα.pos (k - 1) (by omega) (by omega))
      · exact (hlast k h (by omega)).le
  have hdec : ∀ r, 1 ≤ r → r < Fintype.card ι → b (e (r + 1)) < b (e r) := by
    intro r hr hrN
    have h1 := (hle (r + 1) (by omega) hrN).trans_lt (hstrict r (r + 1) hr (by omega) hrN)
    rcases hr.eq_or_lt with h | h
    · subst h
      rw [hb 1 le_rfl (by omega), vcgBid]
      simp only [↓reduceIte]
      exact h1.trans_le ht
    rcases le_or_gt r K with h2 | h2
    · have h3 := hstep r h h2
      have h4 := hα.lt_succ (k := r - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hr] at h4
      have h5 := mul_lt_mul_of_pos_left h1 (sub_pos.2 h4)
      exact lt_of_mul_lt_mul_left (by linarith) (hα.nonneg (k := r - 1) (by omega))
    · rw [hlast r h2 (by omega)]
      exact h1
  obtain ⟨hrank, hbinj⟩ := isRanking_of_strict he hdec
  have hρe : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ρ b k = e k := fun k hk hkN =>
    (hρ b).unique hbinj hrank hk hkN
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    obtain ⟨r, hr, hrN, rfl⟩ := he.exists_rank i
    have h1 := hrank.anti r _ hr hrN le_rfl
    rw [hlast _ (by omega) le_rfl] at h1
    exact (hx _).trans h1
  have hopt : ∀ k m, 1 ≤ k → k ≤ Fintype.card ι → 1 ≤ m →
      α m * x (e k) - positionPay α K (fun j => x (e j)) m ≤
        α k * x (e k) - positionPay α K (fun j => x (e j)) k := fun k m hk hkN hm => by
    rw [positionPay_eq_menu, positionPay_eq_menu]
    exact menu_optimal hα hk (fun j h1 h2 => he.anti _ _ (by omega) (by omega) hkN)
      (fun j h1 h2 => he.anti _ _ hk (by omega) (by omega)) hm
  have hval : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → α k * (x (ρ b k) - b (ρ b (k + 1))) =
      α k * x (e k) - positionPay α K (fun j => x (e j)) k := fun k hk hkN => by
    rcases le_or_gt k K with h | h
    · rw [hρe k hk hkN, hρe (k + 1) (by omega) (by omega), mul_sub, hpay k hk h]
    · rw [hα.zero k h, positionPay_eq_menu, menuPrice_of_lt h]; ring
  refine ⟨(claim_17_gsp_nash_iff hα hK hρ hx hb0).2 fun k hk hkN => ⟨?_, ?_, ?_⟩,
    fun k hk hkN => ⟨hρe k hk hkN, ?_⟩⟩
  · rw [hval k hk hkN]
    have := hopt k (K + 1) hk hkN (by omega)
    rw [hα.zero _ (Nat.lt_succ_self K), positionPay_eq_menu,
      menuPrice_of_lt (Nat.lt_succ_self K)] at this
    linarith
  · intro m hkm hmK
    rw [hval k hk hkN, hρe k hk hkN, hρe (m + 1) (by omega) (by omega), mul_sub,
      hpay m (by omega) hmK]
    exact hopt k m hk hkN (by omega)
  · intro m hm hmk hmK
    rw [hval k hk hkN, hρe k hk hkN, hρe m hm (by omega)]
    refine le_trans ?_ (hopt k m hk hkN hm)
    rw [← hpay m hm hmK, mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hdec m hm (by omega)).le (hα.nonneg hm)) _
  · have h1 := (gspPayoff_eq hρ α b hk hkN 0).2
    rw [hρe k hk hkN] at h1
    rw [h1]
    rcases le_or_gt k K with h | h
    · rw [hρe (k + 1) (by omega) (by omega), hpay k hk h]
    · rw [hα.zero k h, zero_mul, positionPay_eq_menu, menuPrice_of_lt h]

end Krishna.PackagesPositions
