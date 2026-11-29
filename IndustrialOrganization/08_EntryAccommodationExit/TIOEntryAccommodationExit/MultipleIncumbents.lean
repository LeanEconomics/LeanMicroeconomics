/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.StackelbergSpenceDixit
import TIOShortRunPriceCompetition.CournotOligopoly

/-!
# Multiple incumbents, buyout, and other forms of capital

Tirole, §8.2.2.2-§8.2.3, pp. 320-323, with the Answers to Exercises 8.5 and 8.6, pp. 354-355.

* §8.2.2.2, the subscription game (`subPay`, `subU`): with money returned when the project is not
  realised, the pure-strategy Nash equilibria are exactly the profiles with both contributions
  `≤ 1/3` (project not implemented, payoff-equivalent to nobody contributing) and the continuum
  `a₁ + a₂ = 1`, `a₁ ∈ [1/3, 2/3]` (`claim_8_2_p`); without a refund the first kind shrinks to
  `(0, 0)` and the continuum is unchanged (`claim_8_2_p_norefund`); `(0, 0)` is an equilibrium
  although the project is socially valuable (`claim_8_2_p_underprovision`).
* Two incumbents and an entrant (`miK3`, `miProfit`, `miPib`, `miU`): conditional on deterrence
  each incumbent wants the highest capital (`claim_8_2_q`), and Exercise 8.5 (Gilbert-Vives): at
  any entry-accommodating Nash equilibrium of the incumbents `Π¹ + Π² ≥ Πᵇ`, for any decreasing
  inverse demand (`exercise_8_5`), with the Answer's implicit hypotheses explicit and a concrete
  example built on the Spence-Dixit entrant of `StackelbergSpenceDixit` (`exercise_8_5_example`).
* §8.2.2.3, buyout: a monopoly owning both firms' assets earns at least the duopoly industry profit
  and a buyout weakly raises the entrant's post-entry payoff (`claim_8_2_r`, `claim_8_2_r_entrant`,
  `claim_8_2_r_example`).
* Exercise 8.6, learning by doing: the monopolist's unique global optimum `qᴬ = qᴮ = d/(2 − λ)`
  for `λ² < 4` (`exercise_8_6_i`), no optimum for `λ ≥ 2` (`exercise_8_6_i_printed`); the Cournot
  formulas (`exercise_8_6_ii`, from Ch 5's `claim_5_4_j`); the unobserved case as a Nash
  equilibrium with `q₁ᴬ = (3 + λ)d/(6 − 2λ²)` for `0 ≤ λ ≤ 1` (`exercise_8_6_ii_a`); the observed
  case as a subgame-perfect equilibrium (Ch 5's `IsTwoStageSPE`) with
  `q₁ᴬ = (9 + 4λ)d/(18 − 8λ²)` for `λ ≥ 0`, `4λ² + 3λ ≤ 6` (`exercise_8_6_ii_b`); the comparison
  (`exercise_8_6_ii_compare`), firm 1's gain from being observed (`exercise_8_6_ii_gain`) and the
  fixed-cost remark (`exercise_8_6_ii_fixed_cost`).

Departures (see the corrections file): the subscription game's qualifier "if the money is given
back" does not create the continuum (it exists either way) but enlarges the no-project
equilibria; the excess over $1 is not refunded; Exercise 8.5 needs `P` decreasing, a common unit
cost for the entrant, `f > 0` and nonnegative net entry profit; Exercise 8.6 holds only on
explicit regions of `λ`. Maskin (1986), Gilbert-Vives' general model, Waldman (1987) and
McLean-Riordan (1985) are cited only.
-/

namespace TIO.EntryAccommodationExit

/-! ## §8.2.2.2 The subscription game (p. 320) -/

/-- **The subscription game** (Tirole, §8.2.2.2, p. 320). Two members contribute `aᵢ ≥ 0`; the
project, costing $1 and worth $2/3 to each, is implemented iff `a₁ + a₂ ≥ 1`. If it is
implemented, member `i` gets `2/3 − aᵢ` (any excess over $1 is not refunded); if not, the money
is returned (`refund = true`, payoff `0`) or kept (`refund = false`, payoff `−aᵢ`). -/
noncomputable def subPay (refund : Bool) (ai aj : ℝ) : ℝ :=
  if 1 ≤ ai + aj then 2 / 3 - ai else if refund then 0 else -ai

/-- The subscription game's payoff on nonnegative contributions `SDCap`. -/
noncomputable def subU (refund : Bool) (a b : SDCap) : ℝ := subPay refund a.1 b.1

theorem subPay_of_le (refund : Bool) {ai aj : ℝ} (h : 1 ≤ ai + aj) :
    subPay refund ai aj = 2 / 3 - ai := by
  unfold subPay; split_ifs; rfl

theorem subPay_of_lt_true {ai aj : ℝ} (h : ai + aj < 1) : subPay true ai aj = 0 := by
  simp [subPay, not_le.mpr h]

theorem subPay_of_lt_false {ai aj : ℝ} (h : ai + aj < 1) : subPay false ai aj = -ai := by
  simp [subPay, not_le.mpr h]

theorem subPay_le_zero_of_lt (refund : Bool) {ai aj : ℝ} (hai : 0 ≤ ai) (h : ai + aj < 1) :
    subPay refund ai aj ≤ 0 := by
  cases refund
  · rw [subPay_of_lt_false h]; linarith
  · rw [subPay_of_lt_true h]

/-- A best response never over-subscribes: if `a₁ + a₂ > 1` the member's contribution is zero. -/
theorem sub_nec_gt (refund : Bool) {a b : ℝ} (ha0 : 0 ≤ a)
    (h : ∀ a', 0 ≤ a' → subPay refund a' b ≤ subPay refund a b) (hab : 1 < a + b) : a = 0 := by
  by_contra ha
  have hv := subPay_of_le refund hab.le
  rcases lt_or_ge b 1 with hb1 | hb1
  · have := h (1 - b) (by linarith)
    rw [subPay_of_le refund (by linarith), hv] at this
    have ha' : a ≤ 1 - b := by linarith
    exact ha (by linarith)
  · have := h 0 le_rfl
    rw [subPay_of_le refund (by linarith), hv] at this
    exact ha (by linarith)

/-- At `a₁ + a₂ = 1` a best response has `aᵢ ≤ 2/3`. -/
theorem sub_nec_eq (refund : Bool) {a b : ℝ}
    (h : ∀ a', 0 ≤ a' → subPay refund a' b ≤ subPay refund a b) (hab : a + b = 1) :
    a ≤ 2 / 3 := by
  by_contra ha
  have := h 0 le_rfl
  rw [subPay_of_le refund hab.ge] at this
  have h0 : subPay refund 0 b ≤ 0 := subPay_le_zero_of_lt refund le_rfl (by linarith)
  cases refund
  · rw [subPay_of_lt_false (by linarith)] at this; linarith
  · rw [subPay_of_lt_true (by linarith)] at this; linarith

/-- With refunds, at `a₁ + a₂ < 1` a best response needs the rival's `aⱼ ≤ 1/3`. -/
theorem sub_nec_lt_true {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ a', 0 ≤ a' → subPay true a' b ≤ subPay true a b) (hab : a + b < 1) : b ≤ 1 / 3 := by
  have := h (1 - b) (by linarith)
  rw [subPay_of_le true (by linarith), subPay_of_lt_true hab] at this
  linarith

/-- Without refunds, at `a₁ + a₂ < 1` a best response is `aᵢ = 0`. -/
theorem sub_nec_lt_false {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ a', 0 ≤ a' → subPay false a' b ≤ subPay false a b) (hab : a + b < 1) : a = 0 := by
  have := h 0 le_rfl
  rw [subPay_of_lt_false (by linarith), subPay_of_lt_false hab] at this
  linarith

/-- Sufficient conditions for a best response in the subscription game. -/
theorem sub_suff (refund : Bool) {a b : ℝ}
    (hc : (a + b = 1 ∧ a ≤ 2 / 3) ∨
      (a + b < 1 ∧ b ≤ 1 / 3 ∧ (refund = false → a = 0))) :
    ∀ a', 0 ≤ a' → subPay refund a' b ≤ subPay refund a b := by
  intro a' ha'
  have hdev : subPay refund a' b ≤ max (b - 1 / 3) 0 := by
    rcases le_or_gt 1 (a' + b) with h1 | h1
    · rw [subPay_of_le refund h1]
      exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (subPay_le_zero_of_lt refund ha' h1)
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [subPay_of_le refund h1.ge]
    have : max (b - 1 / 3) 0 = b - 1 / 3 := max_eq_left (by linarith)
    linarith
  · have hm : max (b - 1 / 3) 0 = 0 := max_eq_right (by linarith)
    cases refund
    · rw [subPay_of_lt_false h1, h3 rfl]; linarith
    · rw [subPay_of_lt_true h1]; linarith

/-- **Claim** (Tirole, §8.2.2.2, p. 320), with refund when the project is not realised. The
pure-strategy Nash equilibria of the subscription game are exactly: both contributions at most
`1/3` (the project is not implemented, and every member gets `0`, as when nobody contributes),
and the continuum `a₁ + a₂ = 1` with `a₁ ∈ [1/3, 2/3]`. -/
theorem claim_8_2_p (a b : SDCap) :
    ShortRunPriceCompetition.IsNashPair (subU true) (subU true) a b ↔
      (a.1 ≤ 1 / 3 ∧ b.1 ≤ 1 / 3) ∨ (a.1 + b.1 = 1 ∧ 1 / 3 ≤ a.1 ∧ a.1 ≤ 2 / 3) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ a', 0 ≤ a' → subPay true a' b ≤ subPay true a b := fun a' h => h1 ⟨a', h⟩
    have h2' : ∀ b', 0 ≤ b' → subPay true b' a ≤ subPay true b a := fun b' h => h2 ⟨b', h⟩
    simp only
    rcases lt_trichotomy (a + b) 1 with hab | hab | hab
    · left
      exact ⟨sub_nec_lt_true hb h2' (by linarith), sub_nec_lt_true ha h1' hab⟩
    · right
      have := sub_nec_eq true h2' (by linarith)
      exact ⟨hab, by linarith, sub_nec_eq true h1' hab⟩
    · exfalso
      have e1 := sub_nec_gt true ha h1' hab
      have e2 := sub_nec_gt true hb h2' (by linarith)
      linarith
  · intro h
    simp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun x => sub_suff true (Or.inr ⟨by linarith, h2, by simp⟩) x.1 x.2,
        fun x => sub_suff true (Or.inr ⟨by linarith, h1, by simp⟩) x.1 x.2⟩
    · refine ⟨fun x => sub_suff true (Or.inl ⟨h1, h3⟩) x.1 x.2,
        fun x => sub_suff true (Or.inl ⟨by linarith, by linarith⟩) x.1 x.2⟩

/-- **Claim** (Tirole, §8.2.2.2, p. 320), without refund. The pure-strategy Nash equilibria are
exactly `(0, 0)` and the same continuum `a₁ + a₂ = 1`, `a₁ ∈ [1/3, 2/3]`: the continuum does not
depend on the refund rule. -/
theorem claim_8_2_p_norefund (a b : SDCap) :
    ShortRunPriceCompetition.IsNashPair (subU false) (subU false) a b ↔
      (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 + b.1 = 1 ∧ 1 / 3 ≤ a.1 ∧ a.1 ≤ 2 / 3) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ a', 0 ≤ a' → subPay false a' b ≤ subPay false a b := fun a' h => h1 ⟨a', h⟩
    have h2' : ∀ b', 0 ≤ b' → subPay false b' a ≤ subPay false b a := fun b' h => h2 ⟨b', h⟩
    simp only
    rcases lt_trichotomy (a + b) 1 with hab | hab | hab
    · left
      exact ⟨sub_nec_lt_false ha h1' hab, sub_nec_lt_false hb h2' (by linarith)⟩
    · right
      have := sub_nec_eq false h2' (by linarith)
      exact ⟨hab, by linarith, sub_nec_eq false h1' hab⟩
    · exfalso
      have e1 := sub_nec_gt false ha h1' hab
      have e2 := sub_nec_gt false hb h2' (by linarith)
      linarith
  · intro h
    simp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun x => sub_suff false (Or.inr ⟨by linarith, by linarith, fun _ => h1⟩) x.1 x.2,
        fun x => sub_suff false (Or.inr ⟨by linarith, by linarith, fun _ => h2⟩) x.1 x.2⟩
    · refine ⟨fun x => sub_suff false (Or.inl ⟨h1, h3⟩) x.1 x.2,
        fun x => sub_suff false (Or.inl ⟨by linarith, by linarith⟩) x.1 x.2⟩

/-- **Claim** (Tirole, §8.2.2.2, p. 320): underprovision. The project's social value `4/3`
exceeds its cost `1`, yet nobody contributing is a Nash equilibrium under either refund rule,
and with refunds every equilibrium of the first kind leaves both members with payoff `0`. -/
theorem claim_8_2_p_underprovision (refund : Bool) :
    1 < 2 / 3 + (2 / 3 : ℝ) ∧
      ShortRunPriceCompetition.IsNashPair (subU refund) (subU refund) ⟨0, le_rfl⟩ ⟨0, le_rfl⟩ ∧
      ∀ a b : SDCap, a.1 ≤ 1 / 3 → b.1 ≤ 1 / 3 → subU true a b = 0 ∧ subU true b a = 0 := by
  refine ⟨by norm_num, ?_, fun a b ha hb => ?_⟩
  · cases refund
    · exact (claim_8_2_p_norefund _ _).2 (Or.inl ⟨rfl, rfl⟩)
    · exact (claim_8_2_p _ _).2 (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact ⟨subPay_of_lt_true (by linarith), subPay_of_lt_true (by linarith)⟩

/-! ## §8.2.2.2 Two incumbents, one entrant; Exercise 8.5 (pp. 320-321, 354) -/

/-- The entrant's capacity (Tirole, Exercise 8.5, p. 321): `K₃ = R₃(K₁ + K₂)` if
`K₁ + K₂ < Kᵇ`, and `0` if `K₁ + K₂ ≥ Kᵇ`. -/
noncomputable def miK3 (R₃ : ℝ → ℝ) (Kb S : ℝ) : ℝ := if S < Kb then R₃ S else 0

/-- Incumbent `i`'s profit (Tirole, Exercise 8.5, p. 321):
`Πⁱ = Kᵢ(P(K₁ + K₂ + K₃) − c₀ − c)`, with `c₀` the investment and `c` the ex post variable cost
per unit, the incumbent using its capacity. -/
noncomputable def miProfit (P : ℝ → ℝ) (c₀ c : ℝ) (R₃ : ℝ → ℝ) (Kb Ki Kj : ℝ) : ℝ :=
  Ki * (P (Ki + Kj + miK3 R₃ Kb (Ki + Kj)) - c₀ - c)

/-- The industry profit when the incumbents just deter entry (Tirole, Exercise 8.5, p. 321):
`Πᵇ = Kᵇ(P(Kᵇ) − c₀ − c)`. -/
def miPib (P : ℝ → ℝ) (c₀ c Kb : ℝ) : ℝ := Kb * (P Kb - c₀ - c)

/-- The incumbents' simultaneous capacity game on nonnegative capacities. -/
noncomputable def miU (P : ℝ → ℝ) (c₀ c : ℝ) (R₃ : ℝ → ℝ) (Kb : ℝ) (k k' : SDCap) : ℝ :=
  miProfit P c₀ c R₃ Kb k.1 k'.1

theorem miK3_of_lt {R₃ : ℝ → ℝ} {Kb S : ℝ} (h : S < Kb) : miK3 R₃ Kb S = R₃ S := by
  unfold miK3; split_ifs; rfl

theorem miK3_of_le {R₃ : ℝ → ℝ} {Kb S : ℝ} (h : Kb ≤ S) : miK3 R₃ Kb S = 0 := by
  unfold miK3; split_ifs with h1
  · linarith
  · rfl

/-- **Exercise 8.5** (Tirole, p. 321; Answer p. 354). Two incumbents choose `K₁, K₂ ≥ 0`
simultaneously; the entrant (unit cost `c₀ + c`, fixed entry cost `f > 0`) installs
`K₃ = R₃(K₁ + K₂)` if `K₁ + K₂ < Kᵇ` and stays out otherwise. If the inverse demand `P` is
decreasing and the incumbents' Nash equilibrium allows entry, with the entrant's net profit
`R₃(P(K₁ + K₂ + R₃) − c₀ − c) − f` nonnegative (it chose to enter), then `Π¹ + Π² ≥ Πᵇ`: there is
no underinvestment in entry deterrence. -/
theorem exercise_8_5 {P : ℝ → ℝ} {c₀ c Kb f : ℝ} {R₃ : ℝ → ℝ} (hP : Antitone P) (hf : 0 < f)
    {k₁ k₂ : SDCap}
    (hNE : ShortRunPriceCompetition.IsNashPair (miU P c₀ c R₃ Kb) (miU P c₀ c R₃ Kb) k₁ k₂)
    (hS : k₁.1 + k₂.1 < Kb) (hR : 0 ≤ R₃ (k₁.1 + k₂.1))
    (hprof : f ≤ R₃ (k₁.1 + k₂.1) * (P (k₁.1 + k₂.1 + R₃ (k₁.1 + k₂.1)) - c₀ - c)) :
    miPib P c₀ c Kb ≤ miProfit P c₀ c R₃ Kb k₁.1 k₂.1 + miProfit P c₀ c R₃ Kb k₂.1 k₁.1 := by
  obtain ⟨K₁, h₁⟩ := k₁
  obtain ⟨K₂, h₂⟩ := k₂
  simp only at hS hR hprof ⊢
  set R := R₃ (K₁ + K₂) with hRdef
  have hpr1 : miProfit P c₀ c R₃ Kb K₁ K₂ = K₁ * (P (K₁ + K₂ + R) - c₀ - c) := by
    rw [miProfit, miK3_of_lt hS]
  have hpr2 : miProfit P c₀ c R₃ Kb K₂ K₁ = K₂ * (P (K₁ + K₂ + R) - c₀ - c) := by
    rw [miProfit, add_comm K₂ K₁, miK3_of_lt hS]
  rw [hpr1, hpr2]
  rcases le_or_gt (K₁ + K₂ + R) Kb with hcase | hcase
  · -- firm 1 could raise its capacity to `Kᵇ − K₂` and deter entry
    have hdev := hNE.1 ⟨Kb - K₂, by linarith⟩
    have hv : miU P c₀ c R₃ Kb ⟨Kb - K₂, by linarith⟩ ⟨K₂, h₂⟩ =
        (Kb - K₂) * (P Kb - c₀ - c) := by
      simp only [miU, miProfit]
      rw [miK3_of_le (by linarith), show Kb - K₂ + K₂ + 0 = Kb by ring]
    have hv1 : miU P c₀ c R₃ Kb ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ = K₁ * (P (K₁ + K₂ + R) - c₀ - c) := hpr1
    rw [hv, hv1] at hdev
    have hPm : P Kb ≤ P (K₁ + K₂ + R) := hP hcase
    have : K₂ * (P Kb - c₀ - c) ≤ K₂ * (P (K₁ + K₂ + R) - c₀ - c) :=
      mul_le_mul_of_nonneg_left (by linarith) h₂
    rw [miPib]
    nlinarith
  · -- otherwise firm 1 could take the entrant's place, contradicting equilibrium
    exfalso
    have hdev := hNE.1 ⟨K₁ + R, by linarith⟩
    have hv : miU P c₀ c R₃ Kb ⟨K₁ + R, by linarith⟩ ⟨K₂, h₂⟩ =
        (K₁ + R) * (P (K₁ + K₂ + R) - c₀ - c) := by
      simp only [miU, miProfit]
      rw [miK3_of_le (by linarith), show K₁ + R + K₂ + 0 = K₁ + K₂ + R by ring]
    have hv1 : miU P c₀ c R₃ Kb ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ = K₁ * (P (K₁ + K₂ + R) - c₀ - c) := hpr1
    rw [hv, hv1] at hdev
    nlinarith

/-- **Claim** (Tirole, §8.2.2.2, p. 321, Gilbert and Vives 1986). (i) When entry is just deterred,
`K₁ + K₂ = Kᵇ`, the incumbents' profits `Kᵢ(P(Kᵇ) − c₀ − c)` add up to `Πᵇ`, and since the price
exceeds the total unit cost each incumbent's profit is strictly increasing in its own share of
`Kᵇ`: conditional on deterrence each wants to contribute as much as it can. (ii) Only
overinvestment can occur: at an entry-accommodating Nash equilibrium of the incumbents the
industry profit is not below `Πᵇ` (Exercise 8.5). -/
theorem claim_8_2_q {P : ℝ → ℝ} {c₀ c Kb f : ℝ} {R₃ : ℝ → ℝ} :
    (∀ K₁ K₂ : ℝ, K₁ + K₂ = Kb →
      K₁ * (P Kb - c₀ - c) + K₂ * (P Kb - c₀ - c) = miPib P c₀ c Kb) ∧
    (c₀ + c < P Kb → ∀ K K' : ℝ, K < K' → K * (P Kb - c₀ - c) < K' * (P Kb - c₀ - c)) ∧
    (Antitone P → 0 < f → ∀ k₁ k₂ : SDCap,
      ShortRunPriceCompetition.IsNashPair (miU P c₀ c R₃ Kb) (miU P c₀ c R₃ Kb) k₁ k₂ →
      k₁.1 + k₂.1 < Kb → 0 ≤ R₃ (k₁.1 + k₂.1) →
      f ≤ R₃ (k₁.1 + k₂.1) * (P (k₁.1 + k₂.1 + R₃ (k₁.1 + k₂.1)) - c₀ - c) →
      ¬ miProfit P c₀ c R₃ Kb k₁.1 k₂.1 + miProfit P c₀ c R₃ Kb k₂.1 k₁.1 <
        miPib P c₀ c Kb) := by
  refine ⟨fun K₁ K₂ h => by rw [miPib, ← h]; ring, fun h K K' hK => ?_, ?_⟩
  · exact mul_lt_mul_of_pos_right hK (by linarith)
  · intro hP hf k₁ k₂ hNE hS hR hprof
    exact not_lt.mpr (exercise_8_5 hP hf hNE hS hR hprof)

/-- **Exercise 8.5, a concrete example** (Tirole, p. 321). With `P(Q) = 1 − Q`, `c₀ = c = 0`,
the Spence-Dixit entrant `R₃(S) = (1 − S)/2` and `f = 1/625` (so `Kᵇ = 1 − 2√f = 23/25` and
`K₃` is exactly the entrant's best response `sdR2 f` of `StackelbergSpenceDixit`), all the
hypotheses of `exercise_8_5` hold at the entry-accommodating Nash equilibrium `K₁ = K₂ = 1/3`,
and `Πᵇ = 46/625 < 1/9 = Π¹ + Π²`. -/
theorem exercise_8_5_example :
    Antitone (fun Q : ℝ => 1 - Q) ∧ (0 : ℝ) < 1 / 625 ∧
      (∀ S, miK3 (fun S => (1 - S) / 2) (23 / 25) S = sdR2 (1 / 625) S) ∧
      ShortRunPriceCompetition.IsNashPair
        (miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25))
        (miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25))
        ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ ∧
      (1 / 3 + 1 / 3 : ℝ) < 23 / 25 ∧ (0 : ℝ) ≤ (1 - (1 / 3 + 1 / 3)) / 2 ∧
      (1 / 625 : ℝ) ≤ (1 - (1 / 3 + 1 / 3)) / 2 *
        (1 - (1 / 3 + 1 / 3 + (1 - (1 / 3 + 1 / 3)) / 2) - 0 - 0) ∧
      miPib (fun Q => 1 - Q) 0 0 (23 / 25) = 46 / 625 ∧
      miProfit (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) (1 / 3) (1 / 3) +
        miProfit (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) (1 / 3) (1 / 3) =
          1 / 9 := by
  have hval : miProfit (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) (1 / 3) (1 / 3) =
      1 / 18 := by
    rw [miProfit, miK3_of_lt (by norm_num)]; norm_num
  have hbr : ∀ x : SDCap, miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) x
      ⟨1 / 3, by norm_num⟩ ≤ miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25)
      ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ := by
    rintro ⟨b, hb⟩
    simp only [miU]
    rw [hval]
    rcases lt_or_ge (b + 1 / 3) (23 / 25) with h | h
    · rw [miProfit, miK3_of_lt h]
      nlinarith [sq_nonneg (b - 1 / 3)]
    · rw [miProfit, miK3_of_le h]
      nlinarith
  refine ⟨fun x y hxy => by simp only; linarith, by norm_num, fun S => ?_, ⟨hbr, hbr⟩,
    by norm_num, by norm_num, by norm_num, by rw [miPib]; norm_num, by rw [hval]; norm_num⟩
  have hsq : Real.sqrt (1 / 625) = 1 / 25 := by
    rw [show (1 / 625 : ℝ) = (1 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkb : sdKb (1 / 625) = 23 / 25 := by rw [sdKb, hsq]; norm_num
  unfold miK3 sdR2
  rw [hkb]

/-! ## Linear Cournot equilibria (used in §8.2.2.3 and Exercise 8.6) -/

/-- Cournot competition with demand `1 − Q` and unit costs `c₁`, `c₂` (weak inequalities): firm `i`
produces `(1 + cⱼ − 2cᵢ)/3` and earns its square. -/
theorem lbd_cournot {c₁ c₂ : ℝ} (h1 : 0 ≤ 1 + c₂ - 2 * c₁) (h2 : 0 ≤ 1 + c₁ - 2 * c₂) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₁ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) = ((1 + c₂ - 2 * c₁) / 3) ^ 2 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₂ * z)
        ((1 + c₁ - 2 * c₂) / 3) ((1 + c₂ - 2 * c₁) / 3) = ((1 + c₁ - 2 * c₂) / 3) ^ 2 := by
  simp only [ShortRunPriceCompetition.IsCourEqm, ShortRunPriceCompetition.IsCourBR,
    ShortRunPriceCompetition.courProfit]
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨by linarith, fun y _ => ?_⟩⟩, by ring, by ring⟩
  · nlinarith [sq_nonneg (y - (1 + c₂ - 2 * c₁) / 3)]
  · nlinarith [sq_nonneg (y - (1 + c₁ - 2 * c₂) / 3)]

/-- Cournot competition when firm 2's cost is too high to produce: `((1 − c₁)/2, 0)` is a Cournot
equilibrium with firm 1 earning the monopoly profit `((1 − c₁)/2)²`. -/
theorem lbd_cournot_mono {c₁ c₂ : ℝ} (h1 : 0 ≤ 1 - c₁) (h2 : 1 + c₁ - 2 * c₂ ≤ 0) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 - c₁) / 2) 0 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₁ * z)
        ((1 - c₁) / 2) 0 = ((1 - c₁) / 2) ^ 2 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₂ * z) 0 ((1 - c₁) / 2) =
        0 := by
  simp only [ShortRunPriceCompetition.IsCourEqm, ShortRunPriceCompetition.IsCourBR,
    ShortRunPriceCompetition.courProfit]
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨le_rfl, fun y hy => ?_⟩⟩, by ring, by ring⟩
  · nlinarith [sq_nonneg (y - (1 - c₁) / 2)]
  · nlinarith

/-! ## §8.2.2.3 Entry for buyout (p. 321) -/

/-- **Claim** (Tirole, §8.2.2.3, p. 321): "a monopoly can do at least as well as duopolists as
long as it owns the two firms' assets". After entry the firms' (post-entry) actions are
`x₁ ∈ A₁`, `x₂ ∈ A₂` with profits `U₁(x₁, x₂)`, `U₂(x₂, x₁)`; a monopoly owning both firms' assets
chooses both actions. If `(m₁, m₂)` maximises the joint profit, its profit is at least the
industry profit at any duopoly outcome, in particular at every Nash equilibrium. -/
theorem claim_8_2_r {A₁ A₂ : Type*} (U₁ : A₁ → A₂ → ℝ) (U₂ : A₂ → A₁ → ℝ) (m₁ : A₁) (m₂ : A₂)
    (hm : ∀ x₁ x₂, U₁ x₁ x₂ + U₂ x₂ x₁ ≤ U₁ m₁ m₂ + U₂ m₂ m₁) (x₁ : A₁) (x₂ : A₂) :
    U₁ x₁ x₂ + U₂ x₂ x₁ ≤ U₁ m₁ m₂ + U₂ m₂ m₁ :=
  hm x₁ x₂

/-- **Claim** (Tirole, §8.2.2.3, p. 321): the prospect of a buyout encourages entry. If the
entrant obtains its threat-point profit `U₂` plus a share `θ ≥ 0` of the gain from merging, its
post-entry payoff is at least `U₂`, strictly so if `θ > 0` and the gain is positive. -/
theorem claim_8_2_r_entrant {A₁ A₂ : Type*} (U₁ : A₁ → A₂ → ℝ) (U₂ : A₂ → A₁ → ℝ) (m₁ : A₁)
    (m₂ : A₂) (hm : ∀ x₁ x₂, U₁ x₁ x₂ + U₂ x₂ x₁ ≤ U₁ m₁ m₂ + U₂ m₂ m₁) (x₁ : A₁) (x₂ : A₂)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    U₂ x₂ x₁ ≤ U₂ x₂ x₁ + θ * (U₁ m₁ m₂ + U₂ m₂ m₁ - (U₁ x₁ x₂ + U₂ x₂ x₁)) ∧
      (0 < θ → U₁ x₁ x₂ + U₂ x₂ x₁ < U₁ m₁ m₂ + U₂ m₂ m₁ →
        U₂ x₂ x₁ < U₂ x₂ x₁ + θ * (U₁ m₁ m₂ + U₂ m₂ m₁ - (U₁ x₁ x₂ + U₂ x₂ x₁))) := by
  have := hm x₁ x₂
  refine ⟨by nlinarith, fun hθ' hgap => ?_⟩
  have : 0 < θ * (U₁ m₁ m₂ + U₂ m₂ m₁ - (U₁ x₁ x₂ + U₂ x₂ x₁)) :=
    mul_pos hθ' (by linarith)
  linarith

/-- **Claim** (Tirole, §8.2.2.3, p. 321), an example: Cournot duopoly with `P(Q) = 1 − Q` and zero
costs. The Cournot equilibrium `(1/3, 1/3)` gives industry profit `2/9`; a monopoly owning both
plants earns at most, and at `(1/4, 1/4)` exactly, `1/4 > 2/9`. -/
theorem claim_8_2_r_example :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => 0 * z) (fun z => 0 * z)
        (1 / 3) (1 / 3) ∧
      (∀ q₁ q₂ : ℝ, ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) q₁ q₂ +
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) q₂ q₁ ≤ 1 / 4) ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 4) (1 / 4) +
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 4) (1 / 4) =
          1 / 4 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 3) (1 / 3) +
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 3) (1 / 3) =
          2 / 9 ∧ (2 / 9 : ℝ) < 1 / 4 := by
  obtain ⟨hE, hp1, -⟩ := lbd_cournot (c₁ := 0) (c₂ := 0) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 0 - 2 * 0) / 3 = 1 / 3 by norm_num] at hE hp1
  refine ⟨hE, fun q₁ q₂ => ?_, ?_, ?_, by norm_num⟩
  · simp only [ShortRunPriceCompetition.courProfit]
    nlinarith [sq_nonneg (q₁ + q₂ - 1 / 2)]
  · simp only [ShortRunPriceCompetition.courProfit]; norm_num
  · rw [hp1]; norm_num

/-! ## §8.2.3 Learning by doing: Exercise 8.6 (pp. 322, 354-355) -/

/-- The monopolist's two-period profit (Tirole, Exercise 8.6(i), p. 322; Answer p. 354): demand
`q = 1 − p` in periods A and B, unit cost `c` in A and `c − λqᴬ` in B, `δ = 1`:
`(1 − qᴬ − c)qᴬ + (1 − qᴮ − (c − λqᴬ))qᴮ`. -/
def lbdMono (c lam qA qB : ℝ) : ℝ := (1 - qA - c) * qA + (1 - qB - (c - lam * qA)) * qB

/-- The quadratic form `x² + y² − λxy` is nonnegative for `λ² ≤ 4`. -/
theorem lbd_form_nonneg {lam : ℝ} (hl : lam ^ 2 ≤ 4) (x y : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 - lam * x * y := by
  have h1 : 0 ≤ (1 - lam ^ 2 / 4) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
  nlinarith [sq_nonneg (x - lam * y / 2)]

/-- The quadratic form `x² + y² − λxy` is positive definite for `λ² < 4`. -/
theorem lbd_form_pos {lam : ℝ} (hl : lam ^ 2 < 4) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 - lam * x * y := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    have hx : x ≠ 0 := by tauto
    have := pow_pos (abs_pos.mpr hx) 2
    simp only [sq_abs] at this
    nlinarith
  · have h1 : 0 < (1 - lam ^ 2 / 4) * y ^ 2 :=
      mul_pos (by linarith) (pow_pos (abs_pos.mpr hy) 2 |>.trans_eq (sq_abs y))
    nlinarith [sq_nonneg (x - lam * y / 2)]

/-- **Exercise 8.6(i)** (Tirole, p. 322; Answer p. 354). For `λ² < 4` the monopolist's two-period
profit has the unique global maximum `qᴬ = qᴮ = d/(2 − λ)`, `d = 1 − c`; in particular the
first-period output is `d/(2 − λ)` (nonnegative when `d ≥ 0`, `λ < 2`). -/
theorem exercise_8_6_i {c lam : ℝ} (hl : lam ^ 2 < 4) :
    (∀ a b : ℝ, lbdMono c lam a b ≤
      lbdMono c lam ((1 - c) / (2 - lam)) ((1 - c) / (2 - lam))) ∧
    (∀ a b : ℝ, lbdMono c lam ((1 - c) / (2 - lam)) ((1 - c) / (2 - lam)) ≤ lbdMono c lam a b →
      a = (1 - c) / (2 - lam) ∧ b = (1 - c) / (2 - lam)) ∧
    (0 ≤ 1 - c → 0 ≤ (1 - c) / (2 - lam)) := by
  have hl2 : lam < 2 := by nlinarith
  set q := (1 - c) / (2 - lam) with hq
  have hne : 2 - lam ≠ 0 := (sub_pos.mpr hl2).ne'
  have hfoc : (2 - lam) * q = 1 - c := by rw [hq]; field_simp
  have key : ∀ a b : ℝ, lbdMono c lam q q - lbdMono c lam a b =
      (a - q) ^ 2 + (b - q) ^ 2 - lam * (a - q) * (b - q) := by
    intro a b
    unfold lbdMono
    linear_combination (a - q + (b - q)) * hfoc
  refine ⟨fun a b => ?_, fun a b h => ?_, fun hd => div_nonneg hd (by linarith)⟩
  · have := key a b
    have := lbd_form_nonneg hl.le (a - q) (b - q)
    linarith
  · by_contra hne
    have hne' : a - q ≠ 0 ∨ b - q ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hne ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have := key a b
    have := lbd_form_pos hl hne'
    linarith

/-- **Exercise 8.6(i), the printed claim fails for `λ ≥ 2`** (Tirole, p. 322). With `d = 1 − c > 0`
and `λ ≥ 2` the monopolist's profit is unbounded above (on equal nonnegative outputs), so there
is no optimal first-period output. -/
theorem exercise_8_6_i_printed {c lam : ℝ} (hd : 0 < 1 - c) (hl : 2 ≤ lam) :
    ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < lbdMono c lam t t := by
  intro M
  refine ⟨(|M| + 1) / (2 * (1 - c)), by positivity, ?_⟩
  set t := (|M| + 1) / (2 * (1 - c)) with ht
  have h2t : 2 * (1 - c) * t = |M| + 1 := by rw [ht]; field_simp
  have : lbdMono c lam t t = 2 * (1 - c) * t + (lam - 2) * t ^ 2 := by unfold lbdMono; ring
  rw [this, h2t]
  have : 0 ≤ (lam - 2) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
  linarith [le_abs_self M]

/-- **Exercise 8.6(ii), the second-period Cournot game** (Tirole, p. 322). With unit costs `c₁ᴮ`,
`c₂ᴮ` and `1 + cⱼᴮ − 2cᵢᴮ > 0`, the Cournot equilibrium is unique, with
`qᵢᴮ = (1 + cⱼᴮ − 2cᵢᴮ)/3` and `Πᵢᴮ = (1 + cⱼᴮ − 2cᵢᴮ)²/9` (Ch 5's `claim_5_4_j`). -/
theorem exercise_8_6_ii {c₁ c₂ : ℝ} (h1 : 0 < 1 + c₂ - 2 * c₁) (h2 : 0 < 1 + c₁ - 2 * c₂) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) ∧
      (∀ q₁ q₂, ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z)
        (fun z => c₂ * z) q₁ q₂ → q₁ = (1 + c₂ - 2 * c₁) / 3 ∧ q₂ = (1 + c₁ - 2 * c₂) / 3) ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₁ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) = (1 + c₂ - 2 * c₁) ^ 2 / 9 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₂ * z)
        ((1 + c₁ - 2 * c₂) / 3) ((1 + c₂ - 2 * c₁) / 3) = (1 + c₁ - 2 * c₂) ^ 2 / 9 := by
  have e1 : 1 + c₂ - 2 * c₁ = 1 - 2 * c₁ + c₂ := by ring
  have e2 : 1 + c₁ - 2 * c₂ = 1 - 2 * c₂ + c₁ := by ring
  rw [e1, e2]
  exact ShortRunPriceCompetition.claim_5_4_j (by linarith) (by linarith)

/-- Firm 1's two-period profit with an entrant in period B (Tirole, Exercise 8.6(ii)):
`(1 − q₁ᴬ − c)q₁ᴬ + q₁ᴮ(1 − q₁ᴮ − q₂ᴮ) − (c − λq₁ᴬ)q₁ᴮ`. -/
def lbdTot (c lam qA q₁ q₂ : ℝ) : ℝ :=
  (1 - qA - c) * qA +
    ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => (c - lam * qA) * z) q₁ q₂

/-- Firm 1's payoff in the unobserved case (a): a plan `(q₁ᴬ, q₁ᴮ)` against firm 2's `q₂ᴮ`.
Since firm 2 does not observe `q₁ᴬ`, the game is strategically simultaneous. -/
def lbdUa1 (c lam : ℝ) (x : SDCap × SDCap) (y : SDCap) : ℝ := lbdTot c lam x.1.1 x.2.1 y.1

/-- Firm 2's payoff in the unobserved case (a). -/
def lbdUa2 (c : ℝ) (y : SDCap) (x : SDCap × SDCap) : ℝ :=
  ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) y.1 x.2.1

/-- The unobserved-case first-period output `(3 + λ)d/(6 − 2λ²)`, `d = 1 − c`. -/
noncomputable def lbdQa (c lam : ℝ) : ℝ := (3 + lam) * (1 - c) / (6 - 2 * lam ^ 2)

/-- The observed-case first-period output `(9 + 4λ)d/(18 − 8λ²)`, `d = 1 − c`. -/
noncomputable def lbdQb (c lam : ℝ) : ℝ := (9 + 4 * lam) * (1 - c) / (18 - 8 * lam ^ 2)

/-- Firm 1's reduced profit in the observed case when the second-period Cournot game is interior:
`(d − q)q + (d + 2λq)²/9`. -/
noncomputable def lbdV (c lam q : ℝ) : ℝ := (1 - c - q) * q + ((1 - c + 2 * lam * q) / 3) ^ 2

theorem lbdQa_foc {c lam : ℝ} (hl : lam ^ 2 < 3) :
    (6 - 2 * lam ^ 2) * lbdQa c lam = (3 + lam) * (1 - c) := by
  have : 6 - 2 * lam ^ 2 ≠ 0 := by nlinarith
  rw [lbdQa]; field_simp

theorem lbdQb_foc {c lam : ℝ} (hl : 4 * lam ^ 2 < 9) :
    (18 - 8 * lam ^ 2) * lbdQb c lam = (9 + 4 * lam) * (1 - c) := by
  have : 18 - 8 * lam ^ 2 ≠ 0 := by nlinarith
  rw [lbdQb]; field_simp

/-- `lbdV` is maximised globally at `lbdQb` when `4λ² < 9`, with the exact quadratic gap. -/
theorem lbdV_gap {c lam : ℝ} (hl : 4 * lam ^ 2 < 9) (q : ℝ) :
    lbdV c lam (lbdQb c lam) - lbdV c lam q = (1 - 4 * lam ^ 2 / 9) * (q - lbdQb c lam) ^ 2 := by
  have hfoc := lbdQb_foc (c := c) hl
  unfold lbdV
  linear_combination ((q - lbdQb c lam) / 9) * hfoc

/-- **Exercise 8.6(ii)(a)** (Tirole, p. 322; Answer p. 354): first-period output not observed by
the entrant. For `d = 1 − c ≥ 0` and `0 ≤ λ ≤ 1`, the plan `q₁ᴬ = (3 + λ)d/(6 − 2λ²)`,
`q₁ᴮ = (d + 2λq₁ᴬ)/3` of firm 1 and `q₂ᴮ = (d − λq₁ᴬ)/3` of firm 2 form a Nash equilibrium (global
best responses over all nonnegative plans). The first-order conditions are the Answer's
`(1 − c − 2q₁ᴬ) + λq₁ᴮ = 0` with `q₁ᴮ = (1 − c + 2λq̄₁ᴬ)/3` at `q̄₁ᴬ = q₁ᴬ`; firm 2's quantity is
the Cournot one at the anticipated cost `c − λq̄₁ᴬ`. For `λ > 1` firm 2's formula would be
negative. -/
theorem exercise_8_6_ii_a {c lam : ℝ} (hd : 0 ≤ 1 - c) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∃ (hA : 0 ≤ lbdQa c lam) (hB : 0 ≤ (1 - c + 2 * lam * lbdQa c lam) / 3)
      (h2 : 0 ≤ (1 - c - lam * lbdQa c lam) / 3),
      ShortRunPriceCompetition.IsNashPair (lbdUa1 c lam) (lbdUa2 c)
        (⟨lbdQa c lam, hA⟩, ⟨(1 - c + 2 * lam * lbdQa c lam) / 3, hB⟩)
        ⟨(1 - c - lam * lbdQa c lam) / 3, h2⟩ ∧
      (1 - c - 2 * lbdQa c lam) + lam * ((1 - c + 2 * lam * lbdQa c lam) / 3) = 0 ∧
      (1 - c - lam * lbdQa c lam) / 3 = (1 + (c - lam * lbdQa c lam) - 2 * c) / 3 := by
  have hl3 : lam ^ 2 < 3 := by nlinarith
  have hden : 0 < 6 - 2 * lam ^ 2 := by nlinarith
  have hfoc := lbdQa_foc (c := c) hl3
  set qa := lbdQa c lam with hqa
  have hA : 0 ≤ qa := by rw [hqa, lbdQa]; positivity
  have hle : lam * qa ≤ 1 - c := by
    have h6 : (6 - 2 * lam ^ 2) * (lam * qa) ≤ (6 - 2 * lam ^ 2) * (1 - c) := by
      have : (6 - 2 * lam ^ 2) * (lam * qa) = lam * (3 + lam) * (1 - c) := by
        linear_combination lam * hfoc
      rw [this]
      have : 0 ≤ (1 - c) * ((1 - lam) * (lam + 2)) := mul_nonneg hd (by nlinarith)
      nlinarith
    exact le_of_mul_le_mul_left h6 hden
  have hB : 0 ≤ (1 - c + 2 * lam * qa) / 3 := by
    have := mul_nonneg hl0 hA; linarith
  have h2 : 0 ≤ (1 - c - lam * qa) / 3 := by linarith
  have hfoc1 : (1 - c - 2 * qa) + lam * ((1 - c + 2 * lam * qa) / 3) = 0 := by
    linear_combination (-1 / 3 : ℝ) * hfoc
  refine ⟨hA, hB, h2, ⟨?_, ?_⟩, hfoc1, by ring⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [lbdUa1, lbdTot, ShortRunPriceCompetition.courProfit]
    have hform := lbd_form_nonneg (lam := lam) (by nlinarith) (a - qa)
      (b - (1 - c + 2 * lam * qa) / 3)
    nlinarith [hfoc1]
  · rintro ⟨y, hy⟩
    simp only [lbdUa2, ShortRunPriceCompetition.courProfit]
    nlinarith [sq_nonneg (y - (1 - c - lam * qa) / 3)]

/-- Firm 1's second-period output in the observed case: Cournot if firm 2 is active
(`λq ≤ d`), monopoly otherwise. -/
noncomputable def lbdS1 (c lam q : ℝ) : ℝ :=
  if lam * q ≤ 1 - c then (1 - c + 2 * lam * q) / 3 else (1 - c + lam * q) / 2

/-- Firm 2's second-period output in the observed case. -/
noncomputable def lbdS2 (c lam q : ℝ) : ℝ :=
  if lam * q ≤ 1 - c then (1 - c - lam * q) / 3 else 0

theorem lbdS1_nonneg {c lam q : ℝ} (hd : 0 ≤ 1 - c) (hl : 0 ≤ lam) (hq : 0 ≤ q) :
    0 ≤ lbdS1 c lam q := by
  have := mul_nonneg hl hq
  unfold lbdS1; split_ifs <;> linarith

theorem lbdS2_nonneg (c lam q : ℝ) : 0 ≤ lbdS2 c lam q := by
  unfold lbdS2; split_ifs with h
  · linarith
  · exact le_rfl

/-- In each second-period subgame of the observed case, `(lbdS1, lbdS2)` is a Cournot equilibrium
and firm 1's total profit is at most `lbdV`, with equality when firm 2 is active. -/
theorem lbd_subgame {c lam q : ℝ} (hd : 0 ≤ 1 - c) (hl : 0 ≤ lam) (hq : 0 ≤ q) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => (c - lam * q) * z)
        (fun z => c * z) (lbdS1 c lam q) (lbdS2 c lam q) ∧
      lbdTot c lam q (lbdS1 c lam q) (lbdS2 c lam q) ≤ lbdV c lam q ∧
      (lam * q ≤ 1 - c → lbdTot c lam q (lbdS1 c lam q) (lbdS2 c lam q) = lbdV c lam q) := by
  have hlq := mul_nonneg hl hq
  rcases le_or_gt (lam * q) (1 - c) with h | h
  · have hs1 : lbdS1 c lam q = (1 + c - 2 * (c - lam * q)) / 3 := by
      simp only [lbdS1, h, ↓reduceIte]; ring
    have hs2 : lbdS2 c lam q = (1 + (c - lam * q) - 2 * c) / 3 := by
      simp only [lbdS2, h, ↓reduceIte]; ring
    obtain ⟨hE, hp, -⟩ := lbd_cournot (c₁ := c - lam * q) (c₂ := c) (by linarith) (by linarith)
    have hv : lbdTot c lam q (lbdS1 c lam q) (lbdS2 c lam q) = lbdV c lam q := by
      rw [lbdTot, hs1, hs2, hp, lbdV]; ring
    exact ⟨hs1 ▸ hs2 ▸ hE, hv.le, fun _ => hv⟩
  · have hs1 : lbdS1 c lam q = (1 - (c - lam * q)) / 2 := by
      unfold lbdS1; split_ifs with h'
      · linarith
      · ring
    have hs2 : lbdS2 c lam q = 0 := by
      unfold lbdS2; split_ifs with h'
      · linarith
      · rfl
    obtain ⟨hE, hp, -⟩ := lbd_cournot_mono (c₁ := c - lam * q) (c₂ := c) (by linarith)
      (by linarith)
    refine ⟨hs1 ▸ hs2 ▸ hE, ?_, fun h' => absurd h' (not_le.mpr h)⟩
    rw [lbdTot, hs1, hs2, hp, lbdV]
    nlinarith

/-- **Exercise 8.6(ii)(b)** (Tirole, p. 322; Answer p. 354): first-period output observed by the
entrant. For `d = 1 − c ≥ 0`, `λ ≥ 0` and `4λ² + 3λ ≤ 6` (so that `4λ² < 9`, firm 1's reduced
profit is concave, and firm 2 is active at the optimum), there is a subgame-perfect equilibrium
of the two-stage game (Ch 5's `IsTwoStageSPE`; firm 2 has no first-stage move) in which every
second-period subgame is played as the Cournot equilibrium and `q₁ᴬ = (9 + 4λ)d/(18 − 8λ²)`; its
first-order condition is the Answer's `(1 − c − 2q₁ᴬ) + (dΠ₁ᴮ/dc₁ᴮ)(dc₁ᴮ/dq₁ᴬ) = 0` with
`dΠ₁ᴮ/dc₁ᴮ = −4(1 + c₂ᴮ − 2c₁ᴮ)/9` and `dc₁ᴮ/dq₁ᴬ = −λ`, i.e.
`(1 − c − 2q₁ᴬ) + (4λ/9)(d + 2λq₁ᴬ) = 0`. -/
theorem exercise_8_6_ii_b {c lam : ℝ} (hd : 0 ≤ 1 - c) (hl0 : 0 ≤ lam)
    (hl : 4 * lam ^ 2 + 3 * lam ≤ 6) :
    ∃ (hq : 0 ≤ lbdQb c lam) (s₁ s₂ : SDCap × Unit → SDCap),
      ShortRunPriceCompetition.IsTwoStageSPE
        (fun h a₁ a₂ => lbdTot c lam h.1.1 a₁.1 a₂.1)
        (fun _ a₂ a₁ => ShortRunPriceCompetition.courProfit (fun Q => 1 - Q)
          (fun z => c * z) a₂.1 a₁.1)
        ⟨lbdQb c lam, hq⟩ () s₁ s₂ ∧
      (∀ h, (s₁ h).1 = lbdS1 c lam h.1.1 ∧ (s₂ h).1 = lbdS2 c lam h.1.1) ∧
      lam * lbdQb c lam ≤ 1 - c ∧
      (1 - c - 2 * lbdQb c lam) + 4 * lam / 9 * (1 - c + 2 * lam * lbdQb c lam) = 0 := by
  have hl9 : 4 * lam ^ 2 < 9 := by nlinarith
  have hden : 0 < 18 - 8 * lam ^ 2 := by nlinarith
  have hfoc := lbdQb_foc (c := c) hl9
  have hq : 0 ≤ lbdQb c lam := by rw [lbdQb]; positivity
  have hle : lam * lbdQb c lam ≤ 1 - c := by
    have h6 : (18 - 8 * lam ^ 2) * (lam * lbdQb c lam) ≤ (18 - 8 * lam ^ 2) * (1 - c) := by
      have : (18 - 8 * lam ^ 2) * (lam * lbdQb c lam) = lam * (9 + 4 * lam) * (1 - c) := by
        linear_combination lam * hfoc
      rw [this]
      have : 0 ≤ (1 - c) * (3 * (6 - 4 * lam ^ 2 - 3 * lam)) := mul_nonneg hd (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h6 hden
  let s₁ : SDCap × Unit → SDCap := fun h => ⟨lbdS1 c lam h.1.1, lbdS1_nonneg hd hl0 h.1.2⟩
  let s₂ : SDCap × Unit → SDCap := fun h => ⟨lbdS2 c lam h.1.1, lbdS2_nonneg c lam h.1.1⟩
  have hsub : ∀ h : SDCap × Unit, ShortRunPriceCompetition.IsNashPair
      (fun a₁ a₂ : SDCap => lbdTot c lam h.1.1 a₁.1 a₂.1)
      (fun a₂ a₁ : SDCap => ShortRunPriceCompetition.courProfit (fun Q => 1 - Q)
        (fun z => c * z) a₂.1 a₁.1) (s₁ h) (s₂ h) := by
    intro h
    obtain ⟨⟨hE1, hE1'⟩, ⟨hE2, hE2'⟩⟩ := (lbd_subgame (c := c) hd hl0 h.1.2).1
    refine ⟨fun b => ?_, fun b => hE2' b.1 b.2⟩
    simp only [lbdTot]
    linarith [hE1' b.1 b.2]
  have hval : lbdTot c lam (lbdQb c lam) (lbdS1 c lam (lbdQb c lam))
      (lbdS2 c lam (lbdQb c lam)) = lbdV c lam (lbdQb c lam) :=
    (lbd_subgame (c := c) hd hl0 hq).2.2 hle
  refine ⟨hq, s₁, s₂, ⟨hsub, fun y t => ?_, fun y t => ?_⟩, fun _ => ⟨rfl, rfl⟩, hle, ?_⟩
  · have h1 := (hsub (y, ())).1 (t (y, ()))
    have h2 := (lbd_subgame (c := c) hd hl0 y.2).2.1
    have h3 := lbdV_gap (c := c) hl9 y.1
    have h4 : 0 ≤ (1 - 4 * lam ^ 2 / 9) * (y.1 - lbdQb c lam) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    simp only at h1 ⊢
    change _ ≤ lbdTot c lam (lbdQb c lam) (lbdS1 c lam (lbdQb c lam))
      (lbdS2 c lam (lbdQb c lam))
    rw [hval]
    change _ ≤ lbdTot c lam y.1 (lbdS1 c lam y.1) (lbdS2 c lam y.1) at h1
    linarith
  · exact (hsub (⟨lbdQb c lam, hq⟩, y)).2 (t (⟨lbdQb c lam, hq⟩, y))
  · linear_combination (-1 / 9 : ℝ) * hfoc

/-- **Exercise 8.6(ii), comparison** (Tirole, p. 322; Answer p. 354): on the common region
`0 < λ`, `4λ² + 3λ ≤ 6`, with `d = 1 − c > 0`, first-period output is strictly higher when it is
observed: `(3 + λ)d/(6 − 2λ²) < (9 + 4λ)d/(18 − 8λ²)`; the difference of the cross products is
`6λ(1 + λ)d`. -/
theorem exercise_8_6_ii_compare {c lam : ℝ} (hd : 0 < 1 - c) (hl0 : 0 < lam)
    (hl : 4 * lam ^ 2 + 3 * lam ≤ 6) : lbdQa c lam < lbdQb c lam := by
  have h1 : 0 < 6 - 2 * lam ^ 2 := by nlinarith
  have h2 : 0 < 18 - 8 * lam ^ 2 := by nlinarith
  rw [lbdQa, lbdQb, div_lt_div_iff₀ h1 h2]
  have : 0 < (1 - c) * (6 * lam * (1 + lam)) := by positivity
  nlinarith

/-- **Exercise 8.6(ii), firm 1 gains when firm 2 observes its first-period output** (Tirole,
Answer p. 355). On the region of `exercise_8_6_ii_compare`, firm 1's equilibrium profit in the
unobserved case equals `lbdV` at the unobserved output `(3 + λ)d/(6 − 2λ²)`, and is strictly
below `lbdV` at the observed output `(9 + 4λ)d/(18 − 8λ²)`, which is its equilibrium profit in
the observed case (`lbd_subgame`, `exercise_8_6_ii_b`). -/
theorem exercise_8_6_ii_gain {c lam : ℝ} (hd : 0 < 1 - c) (hl0 : 0 < lam)
    (hl : 4 * lam ^ 2 + 3 * lam ≤ 6) :
    lbdTot c lam (lbdQa c lam) ((1 - c + 2 * lam * lbdQa c lam) / 3)
        ((1 - c - lam * lbdQa c lam) / 3) = lbdV c lam (lbdQa c lam) ∧
      lbdV c lam (lbdQa c lam) < lbdV c lam (lbdQb c lam) := by
  have hl9 : 4 * lam ^ 2 < 9 := by nlinarith
  refine ⟨by simp only [lbdTot, ShortRunPriceCompetition.courProfit, lbdV]; ring, ?_⟩
  have hgap := lbdV_gap (c := c) hl9 (lbdQa c lam)
  have hlt := exercise_8_6_ii_compare hd hl0 hl
  have : 0 < (1 - 4 * lam ^ 2 / 9) * (lbdQa c lam - lbdQb c lam) ^ 2 :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-- **Exercise 8.6(ii), fixed cost of entry** (Tirole, p. 322; Answer p. 355). In the observed
case firm 2's second-period profit `(d − λq₁ᴬ)²/9` (zero once `λq₁ᴬ ≥ d`) is nonincreasing in
`q₁ᴬ`, an output `q₁ᴬ = d/λ` leaves it zero, so with a fixed entry cost `f > 0` entry can be
deterred; and if entry is profitable at the accommodating output `(9 + 4λ)d/(18 − 8λ²)`, every
entry-deterring output exceeds it: firm 1 must push its output beyond that level to deter. -/
theorem exercise_8_6_ii_fixed_cost {c lam f : ℝ} (hd : 0 ≤ 1 - c) (hl0 : 0 < lam) :
    (∀ q q', 0 ≤ q → q ≤ q' →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q')
          (lbdS1 c lam q') ≤
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
          (lbdS1 c lam q)) ∧
    ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z)
      (lbdS2 c lam ((1 - c) / lam)) (lbdS1 c lam ((1 - c) / lam)) = 0 ∧
    (∀ q, 0 ≤ q →
      f < ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z)
        (lbdS2 c lam (lbdQb c lam)) (lbdS1 c lam (lbdQb c lam)) →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
        (lbdS1 c lam q) - f < 0 → lbdQb c lam < q) := by
  have hpr : ∀ q, 0 ≤ q →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
        (lbdS1 c lam q) = (max (1 - c - lam * q) 0 / 3) ^ 2 := by
    intro q hq
    simp only [ShortRunPriceCompetition.courProfit, lbdS1, lbdS2]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have hmono : ∀ q q', 0 ≤ q → q ≤ q' →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q')
          (lbdS1 c lam q') ≤
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
          (lbdS1 c lam q) := by
    intro q q' hq hqq
    rw [hpr q hq, hpr q' (hq.trans hqq)]
    have hm : max (1 - c - lam * q') 0 ≤ max (1 - c - lam * q) 0 :=
      max_le_max (by nlinarith) le_rfl
    have h0 : 0 ≤ max (1 - c - lam * q') 0 := le_max_right _ _
    have h1 : max (1 - c - lam * q') 0 / 3 ≤ max (1 - c - lam * q) 0 / 3 := by linarith
    exact pow_le_pow_left₀ (by linarith) h1 2
  refine ⟨hmono, ?_, fun q hq hf hdet => ?_⟩
  · rw [hpr _ (div_nonneg hd hl0.le), mul_div_cancel₀ _ hl0.ne']; simp
  · by_contra hc
    have := hmono q (lbdQb c lam) hq (not_lt.mp hc)
    linarith

end TIO.EntryAccommodationExit
