import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfResult
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrh

/-!
# Fouvry–Iwaniec (1997): Pillar 2 — Buchstab Sieve Assembly (`primeSum_lower_bound`)

Combines:
- Pillar 1 (`typeI_beyond_half`, level `D = X^{56/100}`)
- Pillar 3 (`typeII_grh_buchstab_bound` on `[X^{8/100}, X^{496/1000})`)
- Elementary Buchstab identities on `admissiblePairs X` and `oddEvenBall X'`
- `oddEvenBall_typeI_sum` (`D_B = X'^{96/100}`, `s_B = 12`)
- `oddEvenPrimes_card_lower` for `ballSifted X' (Nat.sqrt X' + 1)`
- Thin strip `[X^{496/1000}, √X]` with `z_p = ⌊X^{2/100}⌋₊`, `s_p = 3` (`1 + Φ(3) ≤ 5/3`),
  remainders folding with multiplicity 1 into `typeI_beyond_half`
to prove `primeSum X ≥ c₁ * X / log X` (with verified `+0.28 * partialBias z0 * X / log X` margin!).
-/

open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

/-! ### Section 1: Exact 1-Step Buchstab Identities -/

/-- Exact 1-step Buchstab identity on `admissiblePairs X` splitting `[z0, sq)` at `z1`. -/
lemma buchstab_admissible_identity (X z0 z1 sq : ℕ) (h01 : z0 ≤ z1) (h1s : z1 ≤ sq) :
    siftedSum X sq = siftedSum X z0 -
      (∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p) -
      (∑ p ∈ (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p) := by
  set P_all := (Finset.Ico z0 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P_lo := (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P_hi := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hP_union : P_all = P_lo ∪ P_hi := by
    ext p; simp only [P_all, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases h : p < z1
      · left; exact ⟨⟨h1, h⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hP_disj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_lo, P_hi, Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  suffices hmain : siftedSum X z0 = siftedSum X sq + ∑ p ∈ P_all, siftedSumDiv X p p by
    rw [hP_union, Finset.sum_union hP_disj] at hmain; linarith
  unfold siftedSum siftedSumDiv
  set S_z0 := (admissiblePairs X).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < z0 → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2)
  set S_sq := (admissiblePairs X).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < sq → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2)
  let F : ℕ → Finset (ℕ × ℕ) := fun p =>
    (admissiblePairs X).filter (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2 ∧
      ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2)
  have hF_disj : ∀ p1 ∈ P_all, ∀ p2 ∈ P_all, p1 ≠ p2 → Disjoint (F p1) (F p2) := by
    intro p1 hp1 p2 hp2 hne
    rw [Finset.disjoint_left]; intro lm h1 h2
    rcases Finset.mem_filter.1 h1 with ⟨_, hd1, hno1⟩
    rcases Finset.mem_filter.1 h2 with ⟨_, hd2, hno2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno2 p1 (Finset.mem_filter.1 hp1).2.1 hlt hd1
    · exact hno1 p2 (Finset.mem_filter.1 hp2).2.1 hgt hd2
  have hS_disj : Disjoint S_sq (P_all.biUnion F) := by
    rw [Finset.disjoint_left]; intro lm h1 h2
    rcases Finset.mem_filter.1 h1 with ⟨_, hno⟩
    rcases Finset.mem_biUnion.1 h2 with ⟨p, hp, hlmF⟩
    exact hno p (Finset.mem_filter.1 hp).2.1 (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).2
      (Finset.mem_filter.1 hlmF).2.1
  have hS_eq : S_z0 = S_sq ∪ P_all.biUnion F := by
    ext lm; simp only [S_z0, S_sq, P_all, F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hlmA, hno0⟩
      by_cases hnosq : ∀ q : ℕ, Nat.Prime q → q < sq → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2
      · exact Or.inl ⟨hlmA, hnosq⟩
      · right
        have hge5 : 5 ≤ lm.1 ^ 2 + lm.2 ^ 2 := admissible_norm_ge_five hlmA
        set p := (lm.1 ^ 2 + lm.2 ^ 2).minFac
        have hpr : Nat.Prime p := Nat.minFac_prime (by omega)
        have hpdvd : p ∣ lm.1 ^ 2 + lm.2 ^ 2 := Nat.minFac_dvd _
        have hno_lt : ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2 := fun q hq hqlt hqdvd =>
          not_lt.2 (Nat.minFac_le_of_dvd hq.two_le hqdvd) hqlt
        have hp_ge_z0 : z0 ≤ p := by
          by_contra hlt; exact hno0 p hpr (by omega) hpdvd
        have hp_lt_sq : p < sq := by
          by_contra hge
          apply hnosq; intro q hq hqlt hqdvd
          exact hno_lt q hq (by omega) hqdvd
        have hmemA := mem_admissiblePairs.1 hlmA
        have hp4 : p % 4 = 1 :=
          prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hpr hpdvd
        exact ⟨p, ⟨⟨hp_ge_z0, hp_lt_sq⟩, hpr, hp4⟩, hlmA, hpdvd, hno_lt⟩
    · rintro (⟨hlmA, hnosq⟩ | ⟨p, ⟨⟨hp0, _⟩, _, _⟩, hlmA, _, hnop⟩)
      · exact ⟨hlmA, fun q hq hqlt => hnosq q hq (by omega)⟩
      · exact ⟨hlmA, fun q hq hqlt => hnop q hq (by omega)⟩
  rw [hS_eq, Finset.sum_union hS_disj, Finset.sum_biUnion hF_disj]

/-- Buchstab upper inequality on `oddEvenBall X'`:
`∑_{z0 ≤ p < z1, p ≡ 1 (4)} (ballSiftedDiv X' p p).card ≤ (ballSifted X' z0).card - (ballSifted X' sq).card`. -/
lemma buchstab_ball_upper (X' z0 z1 sq : ℕ) (h01 : z0 ≤ z1) (h1s : z1 ≤ sq) :
    ∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1), ((ballSiftedDiv X' p p).card : ℝ) ≤
      ((ballSifted X' z0).card : ℝ) - ((ballSifted X' sq).card : ℝ) := by
  set P_lo := (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hdisj_P : ∀ p1 ∈ P_lo, ∀ p2 ∈ P_lo, p1 ≠ p2 → Disjoint (ballSiftedDiv X' p1 p1) (ballSiftedDiv X' p2 p2) :=
    fun p1 hp1 p2 hp2 hne => ballSiftedDiv_disjoint X' (Finset.mem_filter.1 hp1).2.1 (Finset.mem_filter.1 hp2).2.1 hne
  have hdisj_sq : Disjoint (ballSifted X' sq) (P_lo.biUnion (fun p => ballSiftedDiv X' p p)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_filter.1 h1 with ⟨_, hno⟩
    rcases Finset.mem_biUnion.1 h2 with ⟨p, hp, hw⟩
    exact hno p (Finset.mem_filter.1 hp).2.1 (lt_of_lt_of_le (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).2 h1s)
      (Finset.mem_filter.1 hw).2.1
  have hsub : ballSifted X' sq ∪ P_lo.biUnion (fun p => ballSiftedDiv X' p p) ⊆ ballSifted X' z0 := by
    refine Finset.union_subset ?_ (Finset.biUnion_subset.2 fun p hp w hw => ?_)
    · intro w hw; rcases Finset.mem_filter.1 hw with ⟨hwB, hno⟩
      exact Finset.mem_filter.2 ⟨hwB, fun q hq hqlt => hno q hq (by omega)⟩
    · rcases Finset.mem_filter.1 hw with ⟨hwB, _, hno⟩
      have hp0 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).1
      exact Finset.mem_filter.2 ⟨hwB, fun q hq hqlt => hno q hq (by omega)⟩
  have hnat : (ballSifted X' sq).card + ∑ p ∈ P_lo, (ballSiftedDiv X' p p).card ≤ (ballSifted X' z0).card := by
    rw [← Finset.card_biUnion hdisj_P, ← Finset.card_union_of_disjoint hdisj_sq]
    exact Finset.card_le_card hsub
  have hR : ((ballSifted X' sq).card : ℝ) + ∑ p ∈ P_lo, ((ballSiftedDiv X' p p).card : ℝ) ≤
      ((ballSifted X' z0).card : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### Section 2: Lower Bound on `ballSifted X' (Nat.sqrt X' + 1)` and Upper Bound on `ballSifted X' z0` -/

/-- Lower bound on `ballSifted X' (Nat.sqrt X' + 1)` directly via `oddEvenPrimes_card_lower`. -/
lemma ballSifted_sqrt_lower :
    ∃ X_sq : ℕ, 10000 ≤ X_sq ∧ ∀ X : ℕ, X_sq ≤ X →
      let X' := X + X / 25000
      (2 - 1 / 50 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ ((ballSifted X' (Nat.sqrt X' + 1)).card : ℝ) := by
  obtain ⟨Clow, hClow, hZ_lo⟩ := oddEvenPrimes_card_lower
  have hE1 : ∀ᶠ x : ℝ in atTop,
      (Clow * (2 * x) / ((1 / 2 : ℝ) * Real.log x) ^ (16 : ℝ) +
        4 * Real.sqrt (2 * x) * Real.log (2 * x) + 4 * Real.sqrt (2 * x) + 4) ≤ (1 / 100 : ℝ) * x ∧
      Real.log (2 * x) ≤ (1 + 1 / 200 : ℝ) * Real.log x ∧ (1000 : ℝ) ≤ Real.log x := by
    have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1000 (10000 * (Clow + 1))))
    have hsq := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    have hsq2 := hsq.bound (show (0 : ℝ) < 1 by norm_num)
    have hrp := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually (eventually_ge_atTop (10000 : ℝ))
    filter_upwards [hlog, hsq2, hrp, eventually_ge_atTop (100000 : ℝ)] with x hxl hxsq hxrp hx100
    have hxpos : 0 < x := by linarith
    have hl1000 : (1000 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hxl
    have hlC : 10000 * (Clow + 1) ≤ Real.log x := (le_max_right _ _).trans hxl
    have hlog2x : Real.log (2 * x) ≤ (1 + 1 / 200 : ℝ) * Real.log x := by
      rw [Real.log_mul (by norm_num) hxpos.ne']
      linarith [Real.log_two_lt_d9]
    have ht1 : Clow * (2 * x) / ((1 / 2 : ℝ) * Real.log x) ^ (16 : ℝ) ≤ (1 / 300 : ℝ) * x := by
      have hge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by linarith
      have hp : (1 / 2 : ℝ) * Real.log x ≤ ((1 / 2 : ℝ) * Real.log x) ^ (16 : ℝ) := by
        calc (1 / 2 : ℝ) * Real.log x = ((1 / 2 : ℝ) * Real.log x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((1 / 2 : ℝ) * Real.log x) ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
      calc Clow * (2 * x) / ((1 / 2 : ℝ) * Real.log x) ^ (16 : ℝ)
          ≤ Clow * (2 * x) / ((1 / 2 : ℝ) * Real.log x) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) hp
        _ = (4 * Clow / Real.log x) * x := by ring
        _ ≤ (1 / 300 : ℝ) * x := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith)]; linarith) hxpos.le
    have hsq2x : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (by positivity)
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log x), Real.norm_of_nonneg (by positivity), one_mul] at hxsq
    have ht2 : 4 * Real.sqrt (2 * x) * Real.log (2 * x) + 4 * Real.sqrt (2 * x) + 4 ≤ (1 / 300 : ℝ) * x := by
      have hl_le : Real.log (2 * x) ≤ 2 * x ^ (1 / 4 : ℝ) := by linarith
      have hprod : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x / x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hxpos, eq_div_iff (by positivity), ← Real.rpow_add hxpos]; norm_num
      have h1 : 4 * Real.sqrt (2 * x) * Real.log (2 * x) ≤ 16 * (x / x ^ (1 / 4 : ℝ)) := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hsq2x (by norm_num : (0 : ℝ) ≤ 4)) hl_le
          (Real.log_nonneg (by linarith)) (by positivity)
        linarith
      have h2 : 4 * Real.sqrt (2 * x) ≤ 8 * (x / x ^ (1 / 4 : ℝ)) := by
        have : x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
          have : (1 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by linarith
          nlinarith [(by positivity : (0 : ℝ) ≤ x ^ (1 / 2 : ℝ))]
        linarith
      have h3 : x / x ^ (1 / 4 : ℝ) ≤ x / 10000 := div_le_div_of_nonneg_left hxpos.le (by norm_num) hxrp
      linarith
    exact ⟨by linarith, hlog2x, hl1000⟩
  rw [Filter.eventually_atTop] at hE1
  obtain ⟨X_thr, hX_thr⟩ := hE1
  let X_sq : ℕ := max 100000 ⌈X_thr⌉₊
  refine ⟨X_sq, by dsimp [X_sq]; omega, fun X hX => ?_⟩
  intro X'
  have hX_100k : 100000 ≤ X := (le_max_left 100000 ⌈X_thr⌉₊).trans hX
  have hX_ge : X_thr ≤ (X : ℝ) := (Nat.le_ceil X_thr).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  obtain ⟨he_err, he_log, he_1000⟩ := hX_thr (X : ℝ) hX_ge
  have hX'_ge : X ≤ X' := by dsimp only [X']; omega
  have hX'_le2 : X' ≤ 2 * X := by dsimp only [X']; omega
  set N0 := Nat.sqrt X' + 1
  have hN0_64 : 64 ≤ N0 := by
    have : 64 ≤ Nat.sqrt X' := Nat.le_sqrt.2 (by omega)
    omega
  have hN0_lt : N0 < X' := by
    have h1 : Nat.sqrt X' ≤ X' / 100 := by
      have hsq := Nat.sqrt_le X'
      by_contra hgt; push_neg at hgt
      have : (X' / 100 + 1) ^ 2 ≤ Nat.sqrt X' ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : 100 * (X' / 100 + 1) > X' := by omega
      nlinarith
    omega
  have hsub : oddEvenPrimes N0 X' ⊆ ballSifted X' N0 := by
    intro z hz
    have hzi := mem_oddEvenPrimes.1 hz
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 hzi.2.2.1, hzi.2.2.2.2⟩, ?_⟩
    intro q hq hqlt hqdvd
    rcases (Nat.dvd_prime hzi.2.2.2.1).1 hqdvd with h1 | h2
    · exact hq.ne_one h1
    · omega
  have hcard_ge : ((oddEvenPrimes N0 X').card : ℝ) ≤ ((ballSifted X' N0).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlo := hZ_lo N0 X' hN0_64 hN0_lt
  have hlogN0 : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (N0 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (X : ℝ) < ((Nat.sqrt X' + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast lt_of_le_of_lt hX'_ge (Nat.lt_succ_sqrt X')
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, hsq.le⟩
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < X))] at this
  have hX'_R2 : (X' : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hX'_le2
  have hX'_geX : (X : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'_ge
  have hN0_le : (N0 : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) + 1 := by
    have h1 : (Nat.sqrt X' : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast (Nat.sqrt_le X').trans hX'_le2
    dsimp only [N0]; push_cast; linarith
  have hdiff_ge : (X : ℝ) - Real.sqrt (2 * (X : ℝ)) - 1 ≤ ((X' - N0 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN0_lt.le]; linarith
  have hlogX'_le : Real.log (X' : ℝ) ≤ (1 + 1 / 200 : ℝ) * Real.log (X : ℝ) :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < X')) hX'_R2).trans he_log
  have hlogX'_pos : 0 < Real.log (X' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X'))
  have hCerr : Clow * (X' : ℝ) / (Real.log (N0 : ℝ)) ^ (16 : ℝ) ≤
      Clow * (2 * (X : ℝ)) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (16 : ℝ) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX'_R2 hClow.le) (by positivity)
      (Real.rpow_le_rpow (by linarith) hlogN0 (by norm_num))
  have hsqerr : 4 * Real.sqrt (X' : ℝ) * Real.log (X' : ℝ) ≤ 4 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX'_R2) (by norm_num))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < X')) hX'_R2) hlogX'_pos.le (by positivity)
  have hnum : (2 - 1 / 100 : ℝ) * (X : ℝ) ≤ ((oddEvenPrimes N0 X').card : ℝ) * Real.log (X' : ℝ) := by
    linarith
  have hden : ((oddEvenPrimes N0 X').card : ℝ) * Real.log (X' : ℝ) ≤
      ((ballSifted X' N0).card : ℝ) * ((1 + 1 / 200 : ℝ) * Real.log (X : ℝ)) :=
    mul_le_mul hcard_ge hlogX'_le hlogX'_pos.le (by positivity)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hratio : (2 - 1 / 50 : ℝ) * (1 + 1 / 200 : ℝ) ≤ 2 - 1 / 100 := by norm_num
  have hfinal : (2 - 1 / 50 : ℝ) * (X : ℝ) ≤ ((ballSifted X' N0).card : ℝ) * Real.log (X : ℝ) := by
    have h1 : (2 - 1 / 50 : ℝ) * (1 + 1 / 200 : ℝ) * (X : ℝ) ≤
        ((ballSifted X' N0).card : ℝ) * ((1 + 1 / 200 : ℝ) * Real.log (X : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hratio (show 0 ≤ (X : ℝ) by positivity)
      linarith
    have h2 : (1 + 1 / 200 : ℝ) * ((2 - 1 / 50 : ℝ) * (X : ℝ)) ≤
        (1 + 1 / 200 : ℝ) * (((ballSifted X' N0).card : ℝ) * Real.log (X : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h2 (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ hlogX_pos]; exact hfinal

/-- Ratio comparison `sieveV0 z ≤ sieveProdB z * ((√z - 1) / (√z - 2))` via `prod_one_sub_inv_sq_ge`. -/
lemma sieveV0_le_sieveProdB_mul (z : ℕ) (hz : 100 ≤ z) :
    sieveV0 z ≤ sieveProdB z * ((Nat.sqrt z : ℝ) / ((Nat.sqrt z : ℝ) - 1)) := by
  have hsq10 : 10 ≤ Nat.sqrt z := Nat.le_sqrt.2 (by omega)
  have hsqR : (10 : ℝ) ≤ (Nat.sqrt z : ℝ) := by exact_mod_cast hsq10
  unfold sieveV0 sieveProdB
  set P1 := (Finset.range z).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P3 := (Finset.range z).filter (fun q => Nat.Prime q ∧ q % 4 = 3)
  set P3s := (Finset.range z).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z)
  have hsplit : (Finset.Ico 3 z).filter Nat.Prime = P1 ∪ P3 := by
    ext p; simp only [P1, P3, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨h3, hlt⟩, hpr⟩
      rcases hpr.eq_two_or_odd with rfl | hodd
      · omega
      · by_cases h1 : p % 4 = 1
        · exact Or.inl ⟨hlt, hpr, h1⟩
        · exact Or.inr ⟨hlt, hpr, by omega⟩
    · rintro (⟨hlt, hpr, h1⟩ | ⟨hlt, hpr, h3⟩) <;> exact ⟨⟨by have := hpr.two_le; omega, hlt⟩, hpr⟩
  have hdisj : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]; intro p h1 h3
    simp only [P1, P3, Finset.mem_filter] at h1 h3; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hP1_eq : (∏ p ∈ P1, if p % 4 = 1 then ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 else 1 - 1 / (p : ℝ) ^ 2) =
      ∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have h4 := (Finset.mem_filter.1 hp).2.2
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.ne_zero
    rw [if_pos h4]; field_simp [hp0]; ring
  have hP3_eq : (∏ q ∈ P3, if q % 4 = 1 then ((q : ℝ) - 1) ^ 2 / (q : ℝ) ^ 2 else 1 - 1 / (q : ℝ) ^ 2) =
      ∏ q ∈ P3, (1 - 1 / (q : ℝ) ^ 2) :=
    Finset.prod_congr rfl fun q hq => by rw [if_neg (by have := (Finset.mem_filter.1 hq).2.2; omega)]
  rw [hP1_eq, hP3_eq]
  have hsub : P3s ⊆ P3 := fun q hq => by
    simp only [P3s, P3, Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  rw [← Finset.prod_sdiff hsub]
  have htail_ge : 1 - 1 / (Nat.sqrt z : ℝ) ≤ ∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2) := by
    have hsub_Ico : P3 \ P3s ⊆ Finset.Ico (Nat.sqrt z) z := by
      intro q hq
      rcases Finset.mem_sdiff.1 hq with ⟨hq3, hnot⟩
      rcases Finset.mem_filter.1 hq3 with ⟨hqlt, hqpr, hqmod⟩
      have hqsq : z ≤ q ^ 2 := by
        by_contra hlt; exact hnot (Finset.mem_filter.2 ⟨hqlt, hqpr, hqmod, by omega⟩)
      have hqge : Nat.sqrt z ≤ q := by
        by_contra hlt
        have h1 : q + 1 ≤ Nat.sqrt z := by omega
        have h2 : (q + 1) ^ 2 ≤ Nat.sqrt z ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 := Nat.sqrt_le z
        nlinarith
      exact Finset.mem_Ico.2 ⟨hqge, Finset.mem_range.1 hqlt⟩
    have h1 := prod_one_sub_inv_sq_ge (Nat.sqrt z) z (by omega)
    refine h1.trans ?_
    rw [← Finset.prod_sdiff hsub_Ico]
    have hle1 : ∏ k ∈ Finset.Ico (Nat.sqrt z) z \ (P3 \ P3s), (1 - 1 / (k : ℝ) ^ 2) ≤ 1 := by
      have hprod_le : ∀ s : Finset ℕ, (∀ k ∈ s, 2 ≤ k) → ∏ k ∈ s, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a t ha ih =>
          intro hs; rw [Finset.prod_insert ha]
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self _ _)
          have ha_nn : 0 ≤ 1 - 1 / (a : ℝ) ^ 2 := by
            have : 1 / (a : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            linarith
          have ha_le1 : 1 - 1 / (a : ℝ) ^ 2 ≤ 1 := by
            have : 0 ≤ 1 / (a : ℝ) ^ 2 := by positivity
            linarith
          have ht_nn : 0 ≤ ∏ k ∈ t, (1 - 1 / (k : ℝ) ^ 2) := Finset.prod_nonneg fun k hk => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs k (Finset.mem_insert_of_mem hk)
            have : 1 / (k : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            linarith
          nlinarith [ih fun k hk => hs k (Finset.mem_insert_of_mem hk)]
      exact hprod_le _ fun k hk => by
        have := (Finset.mem_Ico.1 (Finset.mem_sdiff.1 hk).1).1; omega
    have hnn : 0 ≤ ∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2) := Finset.prod_nonneg fun q hq => by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 (Finset.mem_sdiff.1 hq).1).2.1.two_le
      have : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    nlinarith
  have hP1_nn : 0 ≤ ∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) := Finset.prod_nonneg fun p hp => by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.ne_zero
    rw [show 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 by field_simp [hp0]; ring]
    positivity
  have hP3s_nn : 0 ≤ ∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2) := Finset.prod_nonneg fun q hq => by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hq).2.1.two_le
    have : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hinv_ge1 : (1 : ℝ) ≤ (1 - 1 / (Nat.sqrt z : ℝ)) * ((Nat.sqrt z : ℝ) / ((Nat.sqrt z : ℝ) - 1)) := by
    field_simp [(show (Nat.sqrt z : ℝ) ≠ 0 by linarith), (show (Nat.sqrt z : ℝ) - 1 ≠ 0 by linarith)]; ring_nf; exact le_rfl
  have hmul := mul_le_mul_of_nonneg_right htail_ge
    (show 0 ≤ (Nat.sqrt z : ℝ) / ((Nat.sqrt z : ℝ) - 1) from div_nonneg (by positivity) (by linarith))
  have hprod_ge1 : 1 ≤ (∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2)) * ((Nat.sqrt z : ℝ) / ((Nat.sqrt z : ℝ) - 1)) := by linarith
  calc (∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2))) * (∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2))
      = (∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2))) * (∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2)) * 1 := (mul_one _).symm
    _ ≤ (∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2))) * (∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2)) *
          ((∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2)) * ((Nat.sqrt z : ℝ) / ((Nat.sqrt z : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hprod_ge1 (mul_nonneg hP1_nn hP3s_nn)
    _ = (∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2))) *
          ((∏ q ∈ P3 \ P3s, (1 - 1 / (q : ℝ) ^ 2)) * (∏ q ∈ P3s, (1 - 1 / (q : ℝ) ^ 2))) *
          ((Nat.sqrt z : ℝ) / ((Nat.sqrt z : ℝ) - 1)) := by ring

/-- Sharp upper bound on `ballSifted X' z0` at level `D_B = X'^{96/100}` (`s_B ≥ 12`, `sievePhi 12 < 10^{-8}`)
directly from `oddEvenBall_typeI_sum`, `linear_sieve_main_bounds`, and `gMertens_prod_upper`. -/
lemma ballSifted_z0_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X' z0 : ℕ) (D : ℝ),
      16 ≤ X' → 5 ≤ z0 → (z0 : ℝ) ≤ D → D ≤ (X' : ℝ) →
      let s := Real.log D / Real.log (z0 : ℝ)
      ((ballSifted X' z0).card : ℝ) ≤
        (Real.pi * (X' : ℝ) / 4) * sieveV0 z0 *
          (1 + sievePhi s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) +
        C * (Real.sqrt ((X' : ℝ) * D) + D) := by
  obtain ⟨L0, hL0, hmert0⟩ := gMertens_prod_upper
  let LM : ℝ := 1 + L0 + 2 * L0
  have hLM : 1 ≤ LM := by dsimp only [LM]; linarith
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Ct, hCt, htypeI⟩ := oddEvenBall_typeI_sum
  refine ⟨max Cs (Ct + 1), le_trans hCs (le_max_left _ _), fun X' z0 D hX' hz0 hz0D hDX' => ?_⟩
  intro s
  have hz0_2 : (2 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ z0)
  have hD1 : 1 < D := by linarith
  set PB := (gPrimaryPrimes (z0 - 1)).filter (fun π => 5 ≤ gnorm π)
  set L := sortPrimaryPrimes PB
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 ((sortPrimaryPrimes_mem _).1 hp)).1).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  let ω : GaussianInt → ℝ := fun d => 1 / (gnorm d : ℝ)
  have hω_mul : ∀ d p : GaussianInt, IsPrimary d → IsPrimaryPrime p → p ∉ gPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p := fun d p _ _ _ => by
    dsimp only [ω]; rw [gnorm_primary, gnorm_mul, Nat.cast_mul]; ring
  set X0 : ℝ := Real.pi * (X' : ℝ) / 4
  let A_cnt : GaussianInt → ℝ := fun d => ∑ _w ∈ (oddEvenBall X').filter (fun w => d ∣ w), (1 : ℝ)
  let r : GaussianInt → ℝ := fun d => A_cnt d - X0 * ω d
  have hA_eq : A_cnt = fun d => X0 * ω d + r d := by ext d; dsimp only [r]; ring
  have hsub_sift : ballSifted X' z0 ⊆ (oddEvenBall X').filter (fun w => (1 : GaussianInt) ∣ w ∧ ∀ π ∈ L, ¬ π ∣ w) := by
    intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hwB, hno⟩
    refine Finset.mem_filter.2 ⟨hwB, one_dvd w, fun π hπ hπw => ?_⟩
    have hπPB := (sortPrimaryPrimes_mem _).1 hπ
    rcases Finset.mem_filter.1 hπPB with ⟨hπg, hgn5⟩
    rcases mem_gPrimaryPrimes.1 hπg with ⟨hπpp, hgn_le⟩
    have hgn_dvd : gnorm π ∣ gnorm w := gnorm_dvd_of_dvd hπw
    rcases primaryPrime_dichotomy hπpp with h2 | ⟨hpr, _⟩ | ⟨q, hq, _, hqeq⟩
    · rw [h2, gnorm_gOnePlusI] at hgn5; omega
    · exact hno (gnorm π) hpr (by omega) hgn_dvd
    · have hqgn : gnorm π = q ^ 2 := by rw [hqeq, gnorm_natCast]
      have hqlt : q < z0 := by
        have : q ^ 2 < z0 := by omega
        nlinarith [hq.two_le]
      exact hno q hq hqlt (dvd_trans (dvd_pow_self q (by norm_num)) (hqgn ▸ hgn_dvd))
  have hsift0 := (sieveUpperLower_sift_bounds (oddEvenBall X') (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    id D 1 isPrimary_one L hLp hLnd hLdisj).1
  have hsift_le : ((ballSifted X' z0).card : ℝ) ≤ sieveUpperSum A_cnt D 1 L := by
    have hc : ((ballSifted X' z0).card : ℝ) ≤
        ∑ _w ∈ (oddEvenBall X').filter (fun w => (1 : GaussianInt) ∣ w ∧ ∀ π ∈ L, ¬ π ∣ w), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_le_card hsub_sift
    exact hc.trans hsift0
  rw [hA_eq, (sieveUpperLower_linear X0 ω r D 1 L).1,
    (sieveUpperLower_eq_mul_G ω hω_mul D 1 isPrimary_one L hLp hLnd hLdisj).1] at hsift_le
  rw [show ω 1 = 1 by dsimp only [ω]; rw [gnorm_one]; norm_num, one_mul] at hsift_le
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := fun p hp => by
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 ((sortPrimaryPrimes_mem _).1 hp)).2
    have : 1 / (gnorm p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
    exact ⟨by dsimp only [ω]; positivity, by dsimp only [ω]; linarith⟩
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    intro w₁ z₁ hw₁ hw₁z₁
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogw_pos : 0 < Real.log w₁ := lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hw₁)
    have hlogw_ge : (1 / 2 : ℝ) ≤ Real.log w₁ := le_trans hlog2.le (Real.log_le_log (by norm_num) hw₁)
    have hlogz_ge : Real.log w₁ ≤ Real.log z₁ := Real.log_le_log (by linarith) hw₁z₁
    have hlogz_pos : 0 < Real.log z₁ := lt_of_lt_of_le hlogw_pos hlogz_ge
    set S := PB.filter (fun p => w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁)
    have hlist_eq : ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod =
        ∏ p ∈ S, (1 - ω p)⁻¹ := by
      dsimp only [L]
      have hperm := ((sortPrimaryPrimes_perm PB).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)
      rw [hperm.prod_eq]
      have hto : (PB.toList.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).Perm S.toList := by
        refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList S)).2 fun p => by simp [S]
      rw [(hto.map _).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hlist_eq]
    set W : ℕ := max 2 ⌈w₁⌉₊
    set Z : ℕ := ⌊z₁⌋₊ + 1
    by_cases hWZ : Z ≤ W
    · have hSemp : S = ∅ := by
        ext p; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hpPB, h1, h2⟩
        have hWle : W ≤ gnorm p := max_le (by have := (Finset.mem_filter.1 hpPB).2; omega) (Nat.ceil_le.2 h1)
        have hZgt : gnorm p < Z := Nat.lt_succ_of_le (Nat.le_floor h2)
        omega
      rw [hSemp, Finset.prod_empty]
      have h1 : (1 : ℝ) ≤ Real.log z₁ / Real.log w₁ := (one_le_div hlogw_pos).2 hlogz_ge
      have h2 : (1 : ℝ) ≤ 1 + LM / Real.log w₁ := by
        have : 0 ≤ LM / Real.log w₁ := by positivity
        linarith
      nlinarith
    · push_neg at hWZ
      set A := (gPrimeAnnulus W Z).filter (fun p => 5 ≤ gnorm p)
      have hSA : S ⊆ A := by
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpPB, h1, h2⟩
        rcases Finset.mem_filter.1 hpPB with ⟨hpP, h5⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hpP).1, ?_⟩, ?_⟩, h5⟩
        · have := Nat.le_floor h2; omega
        · exact max_le (by omega) (Nat.ceil_le.2 h1)
      have hprod_S : ∏ p ∈ S, (1 - ω p)⁻¹ ≤ ∏ p ∈ A, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
        have hstep1 : ∏ p ∈ S, (1 - ω p)⁻¹ ≤ ∏ p ∈ S, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
          have hind : ∀ s : Finset GaussianInt, s ⊆ PB →
              ∏ p ∈ s, (1 - ω p)⁻¹ ≤ ∏ p ∈ s, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a t ha ih =>
              intro hs; rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha5 : (5 : ℝ) ≤ (gnorm a : ℝ) := by exact_mod_cast (Finset.mem_filter.1 (hs (Finset.mem_insert_self _ _))).2
              have h1 : 0 < 1 - 1 / ((gnorm a : ℝ) - 1) := by
                have : 1 / ((gnorm a : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
              have h2 : 1 - 1 / ((gnorm a : ℝ) - 1) ≤ 1 - ω a := by
                dsimp only [ω]
                have := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (gnorm a : ℝ) - 1) (by linarith : (gnorm a : ℝ) - 1 ≤ (gnorm a : ℝ))
                linarith
              have h3 : (1 - ω a)⁻¹ ≤ (1 - 1 / ((gnorm a : ℝ) - 1))⁻¹ := inv_anti₀ h1 h2
              have hnn : 0 ≤ ∏ p ∈ t, (1 - ω p)⁻¹ := Finset.prod_nonneg fun p hp => by
                have hp5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 (hs (Finset.mem_insert_of_mem hp))).2
                have : 1 / (gnorm p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp5
                dsimp only [ω]; exact inv_nonneg.2 (by linarith)
              exact mul_le_mul h3 (ih fun p hp => hs (Finset.mem_insert_of_mem hp)) hnn (inv_nonneg.2 h1.le)
          exact hind S (Finset.filter_subset _ _)
        refine hstep1.trans ?_
        rw [← Finset.prod_sdiff hSA]
        have hge1 : ∀ q ∈ A, (1 : ℝ) ≤ (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := fun q hq => by
          have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hq).2
          have hpos : 0 < 1 - 1 / ((gnorm q : ℝ) - 1) := by
            have : 1 / ((gnorm q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
          exact (one_le_inv₀ hpos).2 (by have : 0 ≤ 1 / ((gnorm q : ℝ) - 1) := div_nonneg (by norm_num) (by linarith); linarith)
        have h1 : (1 : ℝ) ≤ ∏ q ∈ A \ S, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := by
          have hind : ∀ s : Finset GaussianInt, (∀ q ∈ s, (1 : ℝ) ≤ (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) →
              1 ≤ ∏ q ∈ s, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a t ha ih =>
              intro hs; rw [Finset.prod_insert ha]
              have h1' := hs a (Finset.mem_insert_self _ _)
              have h2' := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
              nlinarith
          exact hind (A \ S) fun q hq => hge1 q (Finset.mem_sdiff.1 hq).1
        have hnn : 0 ≤ ∏ q ∈ S, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := Finset.prod_nonneg fun q hq => by linarith [hge1 q (hSA hq)]
        nlinarith
      have hmA := hmert0 W Z (le_max_left 2 _) hWZ.le
      have hlogW_ge : Real.log w₁ ≤ Real.log (W : ℝ) :=
        Real.log_le_log (by linarith) ((Nat.le_ceil w₁).trans (by exact_mod_cast le_max_right 2 ⌈w₁⌉₊))
      have hlogW_pos : 0 < Real.log (W : ℝ) := lt_of_lt_of_le hlogw_pos hlogW_ge
      have hlogZ_le : Real.log (Z : ℝ) ≤ Real.log z₁ + 1 := by
        have hZ2 : (Z : ℝ) ≤ 2 * z₁ := by dsimp only [Z]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ z₁)]
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) hZ2
        rw [Real.log_mul (by norm_num) (by linarith)] at h1
        linarith [Real.log_two_lt_d9]
      have hratio : Real.log (Z : ℝ) / Real.log (W : ℝ) ≤ (Real.log z₁ / Real.log w₁) * (1 + 1 / Real.log w₁) := by
        have h1 : Real.log (Z : ℝ) / Real.log (W : ℝ) ≤ (Real.log z₁ + 1) / Real.log w₁ :=
          (div_le_div_of_nonneg_right hlogZ_le hlogW_pos.le).trans (div_le_div_of_nonneg_left (by linarith) hlogw_pos hlogW_ge)
        have h2 : (Real.log z₁ + 1) / Real.log w₁ = (Real.log z₁ / Real.log w₁) * (1 + 1 / Real.log z₁) := by
          field_simp [hlogw_pos.ne', hlogz_pos.ne']
        have h3 : 1 / Real.log z₁ ≤ 1 / Real.log w₁ := one_div_le_one_div_of_le hlogw_pos hlogz_ge
        have h4 : 0 ≤ Real.log z₁ / Real.log w₁ := div_nonneg hlogz_pos.le hlogw_pos.le
        nlinarith
      have hL0W : 1 + L0 / Real.log (W : ℝ) ≤ 1 + L0 / Real.log w₁ := by
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ L0 by linarith) hlogw_pos hlogW_ge; linarith
      have hinv2 : 1 / Real.log w₁ ≤ 2 := by rw [div_le_iff₀ hlogw_pos]; linarith
      have hprod1 : (1 + 1 / Real.log w₁) * (1 + L0 / Real.log w₁) ≤ 1 + LM / Real.log w₁ := by
        have hsq : (1 / Real.log w₁) * (L0 / Real.log w₁) ≤ (2 * L0) / Real.log w₁ := by
          have : 0 ≤ L0 / Real.log w₁ := by positivity
          calc (1 / Real.log w₁) * (L0 / Real.log w₁) ≤ 2 * (L0 / Real.log w₁) := mul_le_mul_of_nonneg_right hinv2 this
            _ = (2 * L0) / Real.log w₁ := by ring
        dsimp only [LM]
        have heq1 : (1 + 1 / Real.log w₁) * (1 + L0 / Real.log w₁) =
            1 + 1 / Real.log w₁ + L0 / Real.log w₁ + (1 / Real.log w₁) * (L0 / Real.log w₁) := by ring
        have heq2 : 1 + (1 + L0 + 2 * L0) / Real.log w₁ =
            1 + 1 / Real.log w₁ + L0 / Real.log w₁ + (2 * L0) / Real.log w₁ := by ring
        linarith
      calc ∏ p ∈ S, (1 - ω p)⁻¹ ≤ ∏ p ∈ A, (1 - 1 / ((gnorm p : ℝ) - 1))⁻¹ := hprod_S
        _ ≤ (Real.log (Z : ℝ) / Real.log (W : ℝ)) * (1 + L0 / Real.log (W : ℝ)) := hmA
        _ ≤ ((Real.log z₁ / Real.log w₁) * (1 + 1 / Real.log w₁)) * (1 + L0 / Real.log w₁) :=
            mul_le_mul hratio hL0W (by positivity) (by positivity)
        _ = (Real.log z₁ / Real.log w₁) * ((1 + 1 / Real.log w₁) * (1 + L0 / Real.log w₁)) := by ring
        _ ≤ (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
  have hmain_sieve := (hlin ω L (fun p hp => by have := (Finset.mem_filter.1 ((sortPrimaryPrimes_mem _).1 hp)).2; omega)
    hω_bd hLpair hmert_ω D (z0 : ℝ) hz0_2 hz0D
    (fun p hp => by exact_mod_cast (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 ((sortPrimaryPrimes_mem _).1 hp)).1).2.trans (by omega : z0 - 1 ≤ z0))).1
  have hV_eq : sieveV ω L = sieveV0 z0 := by
    rw [sieveV_eq_prod]
    have hperm : (L.map (fun π => 1 - ω π)).prod = (PB.toList.map (fun π => 1 - ω π)).prod :=
      ((sortPrimaryPrimes_perm PB).map _).prod_eq
    rw [hperm, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact prod_primary_one_sub_inv_eq_sieveV0 z0 (by omega)
  have hG_le : sieveGPlus ω D L ≤ sieveV0 z0 * (1 + sievePhi s + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    unfold sieveAPlus at hmain_sieve; rw [hV_eq] at hmain_sieve; linarith
  -- Remainder sum via oddEvenBall_typeI_sum!
  have hrem := (abs_sieveUpperLower_le r D hD1 1 isPrimary_one L hLp hLnd hLdisj).1
  rw [gnorm_one, Nat.cast_one, one_mul] at hrem
  set Dn : ℕ := ⌊D⌋₊
  have hDn_ge1 : 1 ≤ Dn := Nat.floor_pos.2 (by linarith)
  have hDn_leX' : Dn ≤ X' := by exact_mod_cast ((Nat.floor_le (by linarith : 0 ≤ D)).trans hDX')
  have hsub_D : (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D) ⊆
      (gPrimaryBall Dn).filter (fun d => IsCoprime (2 : GaussianInt) d) := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hdS, hlt⟩
    have hmem := mem_subProds_iff 1 isPrimary_one L hLp d hdS
    have hgn_le : gnorm d ≤ Dn := Nat.le_floor hlt.le
    have hcop2 : IsCoprime (2 : GaussianInt) d := by
      -- Every prime factor of d is in PB, hence has odd norm ≥ 5, so IsCoprime 2 d!
      have hd0 : d ≠ 0 := isPrimary_ne_zero hmem.1
      have hgn_odd : gnorm d % 2 = 1 := by
        rw [gnorm_eq_prod_gPrimeFactors hd0]
        have hind : ∀ s : Finset GaussianInt, (∀ π ∈ s, gnorm π % 2 = 1) →
            (∏ π ∈ s, gnorm π ^ gVal d π) % 2 = 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a t ha ih =>
            intro hs; rw [Finset.prod_insert ha, Nat.mul_mod]
            have ha1 : gnorm a % 2 = 1 := hs a (Finset.mem_insert_self _ _)
            have hap : (gnorm a ^ gVal d a) % 2 = 1 := by rw [Nat.pow_mod, ha1, one_pow]; rfl
            rw [hap, ih fun π hπ => hs π (Finset.mem_insert_of_mem hπ)]
        refine hind (gPrimeFactors d) fun π hπ => ?_
        have hπL := hmem.2.2 hπ
        rw [gPrimeFactors_one, Finset.empty_union, List.mem_toFinset, sortPrimaryPrimes_mem] at hπL
        rcases Finset.mem_filter.1 hπL with ⟨hπg, hgn5⟩
        rcases primaryPrime_dichotomy (mem_gPrimaryPrimes.1 hπg).1 with h2 | ⟨hpr, h4⟩ | ⟨q, hq, hq3, hqeq⟩
        · rw [h2, gnorm_gOnePlusI] at hgn5; omega
        · change gnorm π % 4 = 1 at h4; omega
        · rw [hqeq, gnorm_natCast]; change q % 4 = 3 at hq3; have : q % 2 = 1 := by omega
          rw [sq, Nat.mul_mod, this]
      exact (isCoprime_oddEven_natCast (by norm_num : 1 ≤ 2) (Nat.coprime_two_right.2 (Nat.odd_iff.2 hgn_odd))).symm
    exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmem.1, hgn_le⟩, hcop2⟩
  have hrem_bd : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d| ≤
      Ct * (Real.sqrt ((X' : ℝ) * D) + D) := by
    have hrew : ∀ d : GaussianInt, |r d| = |(((oddEvenBall X').filter (fun w => d ∣ w)).card : ℝ) -
        (Real.pi * (X' : ℝ) / 4) / (gnorm d : ℝ)| := fun d => by
      dsimp only [r, A_cnt, X0, ω]; rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one_div]
    have h1 : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d| ≤
        Ct * (Real.sqrt ((X' : ℝ) * (Dn : ℝ)) + (Dn : ℝ)) := by
      calc ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d|
          ≤ ∑ d ∈ (gPrimaryBall Dn).filter (fun d => IsCoprime (2 : GaussianInt) d), |r d| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_D (fun _ _ _ => abs_nonneg _)
        _ = ∑ d ∈ (gPrimaryBall Dn).filter (fun d => IsCoprime (2 : GaussianInt) d),
              |(((oddEvenBall X').filter (fun w => d ∣ w)).card : ℝ) -
                (Real.pi * (X' : ℝ) / 4) / (gnorm d : ℝ)| :=
              Finset.sum_congr rfl fun d _ => hrew d
        _ ≤ Ct * (Real.sqrt ((X' : ℝ) * (Dn : ℝ)) + (Dn : ℝ)) := htypeI X' Dn hX' hDn_ge1 hDn_leX'
    have hDn_leD : (Dn : ℝ) ≤ D := Nat.floor_le (by linarith)
    have hsq : Real.sqrt ((X' : ℝ) * (Dn : ℝ)) ≤ Real.sqrt ((X' : ℝ) * D) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDn_leD (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCt.le)
  have hH_nn : 0 ≤ sieveHPlus s := (sieveHPlus_pos (by
    dsimp only [s]; rw [le_div_iff₀ (Real.log_pos (by linarith))]; linarith [Real.log_le_log (by linarith) hz0D])).le
  have hmain_le : X0 * sieveGPlus ω D L ≤
      X0 * sieveV0 z0 * (1 + sievePhi s + max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    have h1 := mul_le_mul_of_nonneg_left hG_le (show 0 ≤ X0 by dsimp only [X0]; positivity)
    rw [← mul_assoc] at h1
    have h2 : Cs ≤ max Cs (Ct + 1) := le_max_left _ _
    have h3 : 0 ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
      mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hD1.le) _) hH_nn
    have h4 : 0 ≤ X0 * sieveV0 z0 := mul_nonneg (by dsimp only [X0]; positivity) (sieveV0_pos z0).le
    have hstep : 1 + sievePhi s + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ≤
        1 + sievePhi s + max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s := by
      have hm := mul_le_mul_of_nonneg_right h2 h3
      have hrew1 : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s = Cs * ((Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by ring
      have hrew2 : max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s = max Cs (Ct + 1) * ((Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hstep h4)
  have hrem_le : sieveUpperSum r D 1 L ≤ max Cs (Ct + 1) * (Real.sqrt ((X' : ℝ) * D) + D) := by
    have hC2 : Ct ≤ max Cs (Ct + 1) := le_trans (by linarith) (le_max_right Cs (Ct + 1))
    exact (le_abs_self _).trans (hrem.trans (hrem_bd.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))))
  linarith only [hsift_le, hmain_le, hrem_le]

/-! ### Section 3: Lower Bound on `siftedSum X z0` and Thin-Strip Upper Bound via `typeI_beyond_half` -/

/-- Sifting element for `(l, m) ∈ admissiblePairs X`: product of `π ∈ sievePrimesII z` with `gnorm π ∣ l^2 + m^2`. -/
noncomputable def elemA (z : ℕ) (lm : ℕ × ℕ) : GaussianInt :=
  ∏ π ∈ (sievePrimesII z).filter (fun π => gnorm π ∣ lm.1 ^ 2 + lm.2 ^ 2), π

lemma prime_dvd_elemA_iff {z : ℕ} {π : GaussianInt} (hπ : π ∈ sievePrimesII z) (lm : ℕ × ℕ) :
    π ∣ elemA z lm ↔ gnorm π ∣ lm.1 ^ 2 + lm.2 ^ 2 := by
  have hpp := (mem_sievePrimesII_spec hπ).1
  constructor
  · intro hdvd
    unfold elemA at hdvd
    have hprime_prod : ∀ s : Finset GaussianInt, (∀ q ∈ s, IsPrimaryPrime q) →
        π ∣ ∏ q ∈ s, q → π ∈ s := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ h; simp at h; exact absurd (isUnit_of_dvd_one h) hpp.2.not_isUnit
      | @insert a t ha ih =>
        intro hs h; rw [Finset.prod_insert ha] at h
        rcases hpp.2.dvd_or_dvd h with hpa | hpt
        · have ha_pp := hs a (Finset.mem_insert_self a t)
          have hass : Associated π a := hpp.2.associated_of_dvd ha_pp.2 hpa
          exact (primary_unique hpp.1 ha_pp.1 hass) ▸ Finset.mem_insert_self a t
        · exact Finset.mem_insert_of_mem (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hpt)
    exact (Finset.mem_filter.1 (hprime_prod _ (fun q hq => (mem_sievePrimesII_spec (Finset.mem_filter.1 hq).1).1) hdvd)).2
  · intro hgn; unfold elemA; exact Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨hπ, hgn⟩)

lemma subProds_dvd_elemA_iff {z : ℕ} {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z)) (lm : ℕ × ℕ) :
    d ∣ elemA z lm ↔ gnorm d ∣ lm.1 ^ 2 + lm.2 ^ 2 := by
  have hs := subProds_sieveListII_spec hd
  have hd_eq : Associated d (∏ π ∈ gPrimeFactors d, π) := by
    have hfac := associated_prod_gPrimeFactors d (isPrimary_ne_zero hs.1)
    have hprod : ∏ π ∈ gPrimeFactors d, π ^ gVal d π = ∏ π ∈ gPrimeFactors d, π :=
      Finset.prod_congr rfl fun π hπ => by rw [hs.2.2.1 π hπ, pow_one]
    rwa [hprod] at hfac
  constructor
  · intro hd_dvd
    rw [hs.2.2.2]
    have hprod_dvd : ∀ s : Finset GaussianInt, s ⊆ sievePrimesII z →
        (∀ π ∈ s, gnorm π ∣ lm.1 ^ 2 + lm.2 ^ 2) → (∏ π ∈ s, gnorm π) ∣ lm.1 ^ 2 + lm.2 ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro hsub hdiv; rw [Finset.prod_insert ha]
        have hcop : Nat.Coprime (gnorm a) (∏ π ∈ t, gnorm π) := Nat.Coprime.prod_right fun π hπ =>
          sievePrimesII_coprime_gnorm (hsub (Finset.mem_insert_self a t)) (hsub (Finset.mem_insert_of_mem hπ))
            (fun h => ha (h ▸ hπ))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdiv a (Finset.mem_insert_self a t))
          (ih (fun π hπ => hsub (Finset.mem_insert_of_mem hπ)) (fun π hπ => hdiv π (Finset.mem_insert_of_mem hπ)))
    exact hprod_dvd (gPrimeFactors d) hs.2.1 fun π hπ =>
      (prime_dvd_elemA_iff (hs.2.1 hπ) lm).1 ((mem_gPrimeFactors.1 hπ).2.2.trans hd_dvd)
  · intro hgn_dvd
    rw [hd_eq.dvd_iff_dvd_left]
    have hprod_dvd_g : ∀ s : Finset GaussianInt, s ⊆ sievePrimesII z →
        (∀ π ∈ s, π ∣ elemA z lm) → (∏ π ∈ s, π) ∣ elemA z lm := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro hsub hdiv; rw [Finset.prod_insert ha]
        have ha_pp := (mem_sievePrimesII_spec (hsub (Finset.mem_insert_self a t))).1
        have hcop : IsCoprime a (∏ π ∈ t, π) := IsCoprime.prod_right fun π hπ => by
          have hπ_pp := (mem_sievePrimesII_spec (hsub (Finset.mem_insert_of_mem hπ))).1
          rw [← gCoprime_iff_isCoprime ha_pp.2.ne_zero hπ_pp.2.ne_zero]
          refine ⟨ha_pp.2.ne_zero, hπ_pp.2.ne_zero, ?_⟩
          rw [gPrimeFactors_prime ha_pp, gPrimeFactors_prime hπ_pp, Finset.disjoint_singleton]
          exact fun h => ha (h ▸ hπ)
        exact hcop.mul_dvd (hdiv a (Finset.mem_insert_self a t))
          (ih (fun π hπ => hsub (Finset.mem_insert_of_mem hπ)) (fun π hπ => hdiv π (Finset.mem_insert_of_mem hπ)))
    exact hprod_dvd_g (gPrimeFactors d) hs.2.1 fun π hπ =>
      (prime_dvd_elemA_iff (hs.2.1 hπ) lm).2 (dvd_trans (Finset.dvd_prod_of_mem gnorm hπ) (hs.2.2.2 ▸ hgn_dvd))

/-- On `admissiblePairs X`, no inert prime divides `l^2 + m^2`, so sifting by `sieveListII z` equals `siftedSum X z`! -/
lemma admissible_sift_eq_filter_elemA (X z : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((admissiblePairs X).filter P).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) =
    ((admissiblePairs X).filter P).filter (fun lm => (1 : GaussianInt) ∣ elemA z lm ∧ ∀ π ∈ sieveListII z, ¬ π ∣ elemA z lm) := by
  ext lm; simp only [Finset.mem_filter, one_dvd, true_and]
  constructor
  · rintro ⟨⟨hlmA, hP⟩, hno⟩
    refine ⟨⟨hlmA, hP⟩, fun π hπ => ?_⟩
    have hmem : π ∈ sievePrimesII z := (sortPrimaryPrimes_mem _).1 hπ
    rw [prime_dvd_elemA_iff hmem]
    rcases (mem_sievePrimesII_spec hmem).2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, hq, _, hq2, _, hgn⟩
    · exact hno (gnorm π) hp (mem_sievePrimesII_spec hmem).2.1
    · rw [hgn]; intro hq2d
      exact hno q hq (by nlinarith [hq.two_le]) (dvd_trans (dvd_pow_self q (by norm_num)) hq2d)
  · rintro ⟨⟨hlmA, hP⟩, hall⟩
    refine ⟨⟨hlmA, hP⟩, fun q hq hqlt hqdvd => ?_⟩
    have hmemA := mem_admissiblePairs.1 hlmA
    have hq4 : q % 4 = 1 := prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hq hqdvd
    have hmem : repPrime q ∈ sievePrimesII z := Finset.mem_union_left _
      (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 hqlt, hq, hq4⟩, rfl⟩)
    have hnd := hall (repPrime q) ((sortPrimaryPrimes_mem _).2 hmem)
    rw [prime_dvd_elemA_iff hmem, (repPrime_spec hq hq4).2] at hnd
    exact hnd hqdvd

/-- **Lower bound on `siftedSum X z0`** at level `D = X^{56/100}` (`s ≥ 7`) using `typeI_beyond_half`. -/
lemma siftedSum_z0_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X z0 : ℕ) (D : ℝ),
      16 ≤ X → 5 ≤ z0 → (z0 : ℝ) ≤ D → D ≤ (X : ℝ) ^ (56 / 100 : ℝ) →
      let s := Real.log D / Real.log (z0 : ℝ)
      totalMass X * sieveProdA z0 *
          (1 - sievePsi s - C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) -
        C * (X : ℝ) ^ (99 / 100 : ℝ) ≤ siftedSum X z0 := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Ct, hCt, htypeI⟩ := typeI_beyond_half
  refine ⟨max Cs (Ct + 1), le_trans hCs (le_max_left _ _), fun X z0 D hX hz0 hz0D hDX => ?_⟩
  intro s
  have hz0_2 : (2 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ z0)
  have hD1 : 1 < D := by linarith
  set L := sieveListII z0
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  set ω := multOfLocal omega1Local
  let A_wt : GaussianInt → ℝ := fun d => ∑ lm ∈ (admissiblePairs X).filter (fun lm => d ∣ elemA z0 lm), pairWeight lm
  let r : GaussianInt → ℝ := fun d => A_wt d - totalMass X * ω d
  have hA_eq : A_wt = fun d => totalMass X * ω d + r d := by ext d; dsimp only [r]; ring
  have hsift := (sieveUpperLower_sift_bounds (admissiblePairs X) pairWeight (fun lm _ => pairWeight_nonneg lm)
    (elemA z0) D 1 isPrimary_one L hLp hLnd hLdisj).2
  have hfilt_eq : (admissiblePairs X).filter (fun lm => (1 : GaussianInt) ∣ elemA z0 lm ∧ ∀ π ∈ L, ¬ π ∣ elemA z0 lm) =
      (admissiblePairs X).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < z0 → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) := by
    have h := admissible_sift_eq_filter_elemA X z0 (fun _ => True)
    simpa using h.symm
  rw [hfilt_eq] at hsift
  change sieveLowerSum A_wt D 1 L ≤ siftedSum X z0 at hsift
  rw [hA_eq, (sieveUpperLower_linear (totalMass X) ω r D 1 L).2,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega1Local) D 1 isPrimary_one L hLp hLnd hLdisj).2] at hsift
  rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := fun p hp => by
    have hsp := mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · have : 2 / (gnorm p : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
    · norm_num
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert z0 ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hmain_sieve := (hlin ω L (fun p hp => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.2.1; omega)
    hω_bd hLpair hmert_ω D (z0 : ℝ) hz0_2 hz0D
    (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.1.le)).2
  have hV_eq : sieveV ω L = sieveProdA z0 := by
    rw [← sieveV1_eq_sieveProdA]; exact (sieveV_omega_eq z0 1).2.1
  have hG_ge : sieveProdA z0 * (1 - sievePsi s - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      sieveGMinus ω D L := by
    unfold sieveAMinus at hmain_sieve; rw [hV_eq] at hmain_sieve; linarith
  -- Remainder sum via typeI_beyond_half!
  have hrem := (abs_sieveUpperLower_le r D hD1 1 isPrimary_one L hLp hLnd hLdisj).2
  rw [gnorm_one, Nat.cast_one, one_mul] at hrem
  set S_good := ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < D)).filter (fun d => IsGoodModulus (gnorm d))
  have hrem_zero : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), d ∉ S_good → r d = 0 := by
    intro d hd hnot
    rcases Finset.mem_filter.1 hd with ⟨hdS, _⟩
    rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, hω0, _⟩ | ⟨hgood, _, _⟩
    · have hA0 : A_wt d = 0 := by
        dsimp only [A_wt]
        refine Finset.sum_eq_zero fun lm hlm => ?_
        rcases Finset.mem_filter.1 hlm with ⟨hlmA, hd_dvd⟩
        have hgn_dvd : gnorm d ∣ lm.1 ^ 2 + lm.2 ^ 2 := (subProds_dvd_elemA_iff hdS lm).1 hd_dvd
        have hmemA := mem_admissiblePairs.1 hlmA
        have hq4 := prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hq (hq_dvd.trans hgn_dvd)
        omega
      dsimp only [r, ω]; rw [hA0, hω0, mul_zero, sub_zero]
    · exact False.elim (hnot (Finset.mem_filter.2 ⟨hd, hgood⟩))
  have hsum_rem : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d| ≤ Ct * (X : ℝ) ^ (99 / 100 : ℝ) := by
    have hred : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d| = ∑ d ∈ S_good, |r d| := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      rw [hrem_zero d hd hnot, abs_zero]
    rw [hred]
    have hmatch : ∀ d ∈ S_good, |r d| = |divMass X (gnorm d) - ((rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ)) * totalMass X| := by
      intro d hd
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨hdS, _⟩
      have hAd : A_wt d = divMass X (gnorm d) := by
        dsimp only [A_wt, divMass]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext lm; simp only [Finset.mem_filter, subProds_dvd_elemA_iff hdS]
      have hω_eq : ω d = (rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ) := by
        rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, _, _⟩ | ⟨_, hω1, _⟩
        · exfalso; have := hgood.2.2 q hq hq_dvd; omega
        · exact hω1.symm
      dsimp only [r]; rw [hAd, hω_eq, mul_comm (totalMass X)]
    rw [Finset.sum_congr rfl hmatch]
    have hinj : Set.InjOn gnorm (S_good : Set GaussianInt) :=
      (subProds_sieveListII_inj_gnorm z0).mono fun d hd => (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1
    rw [← Finset.sum_image (f := fun n : ℕ => |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X|) hinj]
    have hsub_Icc : S_good.image gnorm ⊆ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨_, hlt⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hgood.1, Nat.le_floor (hlt.le.trans hDX)⟩, hgood⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => abs_nonneg _)).trans (htypeI X hX)
  have htot_nn : 0 ≤ totalMass X := Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm
  have hV_nn : 0 ≤ sieveProdA z0 := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos z0).le
  have hH_nn : 0 ≤ sieveHMinus s := (sieveHMinus_pos s).le
  have hmain_ge : totalMass X * sieveProdA z0 *
        (1 - sievePsi s - max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      totalMass X * sieveGMinus ω D L := by
    have h1 := mul_le_mul_of_nonneg_left hG_ge htot_nn
    rw [← mul_assoc] at h1
    have h2 : Cs ≤ max Cs (Ct + 1) := le_max_left _ _
    have h3 : 0 ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s :=
      mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hD1.le) _) hH_nn
    have hstep : 1 - sievePsi s - max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s ≤
        1 - sievePsi s - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s := by
      have hm := mul_le_mul_of_nonneg_right h2 h3
      have hrew1 : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s = Cs * ((Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) := by ring
      have hrew2 : max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s = max Cs (Ct + 1) * ((Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hstep (mul_nonneg htot_nn hV_nn)).trans h1
  have hrem_ge : -(max Cs (Ct + 1) * (X : ℝ) ^ (99 / 100 : ℝ)) ≤ sieveLowerSum r D 1 L := by
    have hC2 : Ct ≤ max Cs (Ct + 1) := le_trans (by linarith) (le_max_right Cs (Ct + 1))
    have habs : |sieveLowerSum r D 1 L| ≤ max Cs (Ct + 1) * (X : ℝ) ^ (99 / 100 : ℝ) :=
      hrem.trans (hsum_rem.trans (mul_le_mul_of_nonneg_right hC2 (by positivity)))
    exact (abs_le.1 habs).1
  linarith only [hsift, hmain_ge, hrem_ge]

/-- **Thin-strip upper bound (`thin_strip_upper`)**:
For `5 ≤ zp < z1 ≤ sq`, `zp ≤ X^{56/100} / sq`:
`∑_{z1 ≤ p < sq, p ≡ 1(4)} siftedSumDiv X p p`
`≤ totalMass X * sieveProdA zp * (5 / 3 + C * (log (X^{56/100} / sq))^{-1/10}) * (∑_{z1 ≤ p < sq, p ≡ 1(4)} 2 / p)`
`  + C * X^{99/100}`,
where all remainders fold with multiplicity 1 into `typeI_beyond_half`! -/
lemma thin_strip_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X zp z1 sq : ℕ),
      16 ≤ X → 5 ≤ zp → zp < z1 → z1 ≤ sq →
      (zp : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / (sq : ℝ) →
      let P_thin := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
      let D_min := (X : ℝ) ^ (56 / 100 : ℝ) / (sq : ℝ)
      ∑ p ∈ P_thin, siftedSumDiv X p p ≤
        totalMass X * sieveProdA zp * (5 / 3 + C * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
          (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) +
        C * (X : ℝ) ^ (99 / 100 : ℝ) := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Ct, hCt, htypeI⟩ := typeI_beyond_half
  refine ⟨max Cs (Ct + 1), le_trans hCs (le_max_left _ _), fun X zp z1 sq hX hzp hzp1 h1s hD3 => ?_⟩
  intro P_thin D_min
  have hzp_2 : (2 : ℝ) ≤ (zp : ℝ) := by exact_mod_cast (by omega : 2 ≤ zp)
  have hzp_pos : (0 : ℝ) < (zp : ℝ) := by linarith
  have hDmin_ge_zp3 : (zp : ℝ) ^ (3 : ℕ) ≤ D_min := hD3
  have hDmin_ge_zp : (zp : ℝ) ≤ D_min := by
    have : (zp : ℝ) ≤ (zp : ℝ) ^ (3 : ℕ) := by
      calc (zp : ℝ) = (zp : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (zp : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hDmin_1 : 1 < D_min := by linarith
  have hlogDmin_pos : 0 < Real.log D_min := Real.log_pos hDmin_1
  set L := sieveListII zp
  have hLp : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ q ∈ L, q ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  set ω := multOfLocal omega1Local
  have hω_bd : ∀ q ∈ L, 0 ≤ ω q ∧ ω q < 1 := fun q hq => by
    have hsp := mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · have : 2 / (gnorm q : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
    · norm_num
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun q => decide (w₁ ≤ (gnorm q : ℝ) ∧ (gnorm q : ℝ) ≤ z₁))).map (fun q => (1 - ω q)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert zp ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hV_eq : sieveV ω L = sieveProdA zp := by
    rw [← sieveV1_eq_sieveProdA]; exact (sieveV_omega_eq zp 1).2.1
  -- Per-prime upper bound with explicit remainder sum!
  let remP : ℕ → ℝ := fun p =>
    ∑ d ∈ ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < (X : ℝ) ^ (56 / 100 : ℝ) / (p : ℝ))).filter
        (fun d => IsGoodModulus (gnorm d)),
      |divMass X (p * gnorm d) - ((rhoSqNegOne (p * gnorm d) : ℝ) / ((p * gnorm d : ℕ) : ℝ)) * totalMass X|
  have hpt : ∀ p ∈ P_thin,
      siftedSumDiv X p p ≤
        totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * ((2 : ℝ) / (p : ℝ)) +
        remP p := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
    rcases Finset.mem_Ico.1 hpI with ⟨hz1p, hpsq⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpsq_R : (p : ℝ) ≤ (sq : ℝ) := by exact_mod_cast hpsq.le
    set Dp : ℝ := (X : ℝ) ^ (56 / 100 : ℝ) / (p : ℝ)
    have hDmin_le_Dp : D_min ≤ Dp := div_le_div_of_nonneg_left (by positivity) hp_pos hpsq_R
    have hDp_ge_zp3 : (zp : ℝ) ^ (3 : ℕ) ≤ Dp := hDmin_ge_zp3.trans hDmin_le_Dp
    have hDp_ge_zp : (zp : ℝ) ≤ Dp := hDmin_ge_zp.trans hDmin_le_Dp
    have hDp1 : 1 < Dp := lt_of_lt_of_le hDmin_1 hDmin_le_Dp
    -- Step 1: siftedSumDiv X p p ≤ siftedSumDiv X p zp
    have hmon : siftedSumDiv X p p ≤ siftedSumDiv X p zp := by
      unfold siftedSumDiv
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun lm hlm => ?_) (fun lm _ _ => pairWeight_nonneg lm)
      rcases Finset.mem_filter.1 hlm with ⟨hlmA, hpd, hno⟩
      exact Finset.mem_filter.2 ⟨hlmA, hpd, fun q hq hqlt => hno q hq (by omega)⟩
    -- Step 2: Apply Rosser-Iwaniec upper sieve to A_p := {lm ∈ admissiblePairs X | p ∣ lm.1^2 + lm.2^2}!
    set Ap := (admissiblePairs X).filter (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2)
    set Xp : ℝ := ((2 : ℝ) / (p : ℝ)) * totalMass X
    let A_wt : GaussianInt → ℝ := fun d => ∑ lm ∈ Ap.filter (fun lm => d ∣ elemA zp lm), pairWeight lm
    let r : GaussianInt → ℝ := fun d => A_wt d - Xp * ω d
    have hA_eq : A_wt = fun d => Xp * ω d + r d := by ext d; dsimp only [r]; ring
    have hsift := (sieveUpperLower_sift_bounds Ap pairWeight (fun lm _ => pairWeight_nonneg lm)
      (elemA zp) Dp 1 isPrimary_one L hLp hLnd hLdisj).1
    have hfilt_eq : Ap.filter (fun lm => (1 : GaussianInt) ∣ elemA zp lm ∧ ∀ q ∈ L, ¬ q ∣ elemA zp lm) =
        (admissiblePairs X).filter (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2 ∧
          ∀ q : ℕ, Nat.Prime q → q < zp → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) := by
      rw [← admissible_sift_eq_filter_elemA X zp (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2)]
      ext lm; simp only [Ap, Finset.mem_filter]; tauto
    rw [hfilt_eq] at hsift
    change siftedSumDiv X p zp ≤ sieveUpperSum A_wt Dp 1 L at hsift
    rw [hA_eq, (sieveUpperLower_linear Xp ω r Dp 1 L).1,
      (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega1Local) Dp 1 isPrimary_one L hLp hLnd hLdisj).1] at hsift
    rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
    have hmain_sieve := (hlin ω L (fun q hq => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)).2.2.1; omega)
      hω_bd hLpair hmert_ω Dp (zp : ℝ) hzp_2 hDp_ge_zp
      (fun q hq => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)).2.1.le)).1
    set sp : ℝ := Real.log Dp / Real.log (zp : ℝ)
    have hsp3 : (3 : ℝ) ≤ sp := by
      dsimp only [sp]; rw [le_div_iff₀ (Real.log_pos (by linarith))]
      have h1 := Real.log_le_log (by positivity) hDp_ge_zp3
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hPhi_le : sievePhi sp ≤ 2 / 3 := by
      have h1 := sievePhi_antitone (by norm_num : (1 : ℝ) ≤ 3) (by linarith : (1 : ℝ) ≤ sp) hsp3
      have h2 := (abs_le.1 (abs_sievePhi_le (s := 3) (by norm_num))).2
      have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
      rw [hfl] at h2; norm_num [Nat.factorial] at h2; linarith
    have hHP_le1 : sieveHPlus sp ≤ 1 := by
      unfold sieveHPlus; split_ifs with h3
      · have hsp_eq : sp = 3 := le_antisymm h3 hsp3
        rw [hsp_eq, div_self (by norm_num), one_mul]; exact Real.exp_le_one_iff.2 (by norm_num)
      · exact Real.exp_le_one_iff.2 (by linarith)
    have hlog_mono : (Real.log Dp) ^ (-(1 / 10 : ℝ)) ≤ (Real.log D_min) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlogDmin_pos (Real.log_le_log (by linarith) hDmin_le_Dp) (by norm_num)
    have hG_le : sieveGPlus ω Dp L ≤ sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) := by
      unfold sieveAPlus at hmain_sieve; rw [hV_eq] at hmain_sieve
      have hV_nn : 0 ≤ sieveProdA zp := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos zp).le
      have h1 : 1 + sievePhi sp + Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) * sieveHPlus sp ≤
          5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := by
        have ha : Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) * sieveHPlus sp ≤ Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := by
          calc _ ≤ Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hHP_le1 (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hDp1.le) _))
            _ = Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) := mul_one _
            _ ≤ Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hV_nn
      linarith
    -- Match remainder sum with remP p!
    have hrem := (abs_sieveUpperLower_le r Dp hDp1 1 isPrimary_one L hLp hLnd hLdisj).1
    rw [gnorm_one, Nat.cast_one, one_mul] at hrem
    have hrem_eq : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp), |r d| = remP p := by
      set S_good := ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp)).filter (fun d => IsGoodModulus (gnorm d))
      have hzero : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp), d ∉ S_good → r d = 0 := by
        intro d hd hnot
        rcases Finset.mem_filter.1 hd with ⟨hdS, _⟩
        rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, hω0, _⟩ | ⟨hgood, _, _⟩
        · have hA0 : A_wt d = 0 := by
            dsimp only [A_wt]; refine Finset.sum_eq_zero fun lm hlm => ?_
            rcases Finset.mem_filter.1 hlm with ⟨hlmAp, hd_dvd⟩
            have hlmA := (Finset.mem_filter.1 hlmAp).1
            have hgn_dvd := (subProds_dvd_elemA_iff hdS lm).1 hd_dvd
            have hmemA := mem_admissiblePairs.1 hlmA
            have hq4 := prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hq (hq_dvd.trans hgn_dvd)
            omega
          dsimp only [r, ω]; rw [hA0, hω0, mul_zero, sub_zero]
        · exact False.elim (hnot (Finset.mem_filter.2 ⟨hd, hgood⟩))
      have hred : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp), |r d| = ∑ d ∈ S_good, |r d| := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => by rw [hzero d hd hnot, abs_zero]
      rw [hred]
      refine Finset.sum_congr rfl fun d hd => ?_
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨hdS, _⟩
      have hcop_pd : Nat.Coprime p (gnorm d) := by
        refine (hpr.coprime_iff_not_dvd).2 fun hp_dvd => ?_
        have hs := subProds_sieveListII_spec hdS
        rw [hs.2.2.2] at hp_dvd
        have hex : ∃ π ∈ gPrimeFactors d, p ∣ gnorm π := by
          have hind : ∀ s : Finset GaussianInt, p ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p ∣ gnorm π := by
            intro s; induction s using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hpr.ne_one
            | @insert a t ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hpr.dvd_mul.1 h with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a t, h1⟩
              · rcases ih h2 with ⟨π, hπ, hpπ⟩; exact ⟨π, Finset.mem_insert_of_mem hπ, hpπ⟩
          exact hind _ hp_dvd
        rcases hex with ⟨π, hπ, hpπ⟩
        have hπ_sp := mem_sievePrimesII_spec (hs.2.1 hπ)
        have hle := Nat.le_of_dvd (by omega) hpπ
        omega
      have hAd : A_wt d = divMass X (p * gnorm d) := by
        dsimp only [A_wt, Ap, divMass]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext lm; simp only [Finset.mem_filter, subProds_dvd_elemA_iff hdS]
        constructor
        · rintro ⟨⟨hlmA, hpd⟩, hdd⟩; exact ⟨hlmA, hcop_pd.mul_dvd_of_dvd_of_dvd hpd hdd⟩
        · rintro ⟨hlmA, hpd⟩; exact ⟨⟨hlmA, dvd_trans (dvd_mul_right p _) hpd⟩, dvd_trans (dvd_mul_left _ p) hpd⟩
      have hgood_pd : IsGoodModulus (p * gnorm d) := by
        refine ⟨Nat.mul_pos hpr.pos hgood.1, (Nat.squarefree_mul hcop_pd).2 ⟨hpr.squarefree, hgood.2.1⟩, fun q hq hqd => ?_⟩
        rcases hq.dvd_mul.1 hqd with hqp | hqdn
        · rcases (Nat.dvd_prime hpr).1 hqp with h1 | h2
          · exact absurd h1 hq.ne_one
          · rwa [h2]
        · exact hgood.2.2 q hq hqdn
      have hω_eq : Xp * ω d = ((rhoSqNegOne (p * gnorm d) : ℝ) / ((p * gnorm d : ℕ) : ℝ)) * totalMass X := by
        have hω1 : (rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ) = ω d := by
          rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, _, _⟩ | ⟨_, hω1, _⟩
          · exfalso; have := hgood.2.2 q hq hq_dvd; omega
          · exact hω1
        have hrho_mul : rhoSqNegOne (p * gnorm d) = 2 * rhoSqNegOne (gnorm d) := by
          rw [rhoSqNegOne_eq_two_pow hgood_pd, rhoSqNegOne_eq_two_pow hgood,
              Nat.primeFactors_mul hpr.ne_zero (Nat.ne_of_gt hgood.1), hpr.primeFactors,
              Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 fun h => by
                have hdv := Nat.dvd_of_mem_primeFactors h
                exact hpr.not_dvd_one ((Nat.dvd_gcd dvd_rfl hdv).trans (by rw [hcop_pd.gcd_eq_one]))),
              Finset.card_singleton, pow_add, pow_one]
        dsimp only [Xp]; rw [← hω1, hrho_mul]; push_cast; ring
      dsimp only [r]; rw [hAd, hω_eq]
    have hXp_nn : 0 ≤ Xp := mul_nonneg (by positivity) (Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm)
    have hmain_p : Xp * sieveGPlus ω Dp L ≤
        totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * ((2 : ℝ) / (p : ℝ)) := by
      calc Xp * sieveGPlus ω Dp L
          ≤ Xp * (sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hG_le hXp_nn
        _ = totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * ((2 : ℝ) / (p : ℝ)) := by
              dsimp only [Xp]; ring
    have hrem_p : sieveUpperSum r Dp 1 L ≤ remP p := (le_abs_self _).trans (hrem.trans hrem_eq.le)
    linarith [hmon, hsift, hmain_p, hrem_p]
  -- Sum hpt over p ∈ P_thin and fold ∑_{p ∈ P_thin} remP p with multiplicity 1 into typeI_beyond_half!
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  have hfold_rem : ∑ p ∈ P_thin, remP p ≤ Ct * (X : ℝ) ^ (99 / 100 : ℝ) := by
    let S_p : ℕ → Finset GaussianInt := fun p =>
      ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < (X : ℝ) ^ (56 / 100 : ℝ) / (p : ℝ))).filter
        (fun d => IsGoodModulus (gnorm d))
    let Im_p : ℕ → Finset ℕ := fun p => (S_p p).image (fun d => p * gnorm d)
    have hIm_eq : ∀ p ∈ P_thin, remP p = ∑ n ∈ Im_p p, |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X| := by
      intro p hp
      have hpr := (Finset.mem_filter.1 hp).2.1
      have hinj : Set.InjOn (fun d : GaussianInt => p * gnorm d) (S_p p : Set GaussianInt) := by
        intro d1 hd1 d2 hd2 heq
        have hgn_eq : gnorm d1 = gnorm d2 := mul_left_cancel₀ hpr.ne_zero heq
        exact subProds_sieveListII_inj_gnorm zp
          (Finset.mem_filter.1 (Finset.mem_filter.1 hd1).1).1
          (Finset.mem_filter.1 (Finset.mem_filter.1 hd2).1).1 hgn_eq
      exact (Finset.sum_image (f := fun n : ℕ => |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X|) hinj).symm
    rw [Finset.sum_congr rfl hIm_eq]
    have hIm_disj : ∀ p1 ∈ P_thin, ∀ p2 ∈ P_thin, p1 ≠ p2 → Disjoint (Im_p p1) (Im_p p2) := by
      intro p1 hp1 p2 hp2 hne
      rw [Finset.disjoint_left]; intro n h1 h2
      rcases Finset.mem_image.1 h1 with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨d2, hd2, heq⟩
      have hpr1 := (Finset.mem_filter.1 hp1).2.1; have hpr2 := (Finset.mem_filter.1 hp2).2.1
      have hz1_p2 : z1 ≤ p2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp2).1).1
      have hp2_dvd : p2 ∣ p1 * gnorm d1 := ⟨gnorm d2, heq.symm⟩
      rcases hpr2.dvd_mul.1 hp2_dvd with h21 | h2d
      · rcases (Nat.dvd_prime hpr1).1 h21 with h1' | h2'
        · exact hpr2.ne_one h1'
        · exact hne h2'.symm
      · have hs1 := subProds_sieveListII_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hd1).1).1
        rw [hs1.2.2.2] at h2d
        have hex : ∃ π ∈ gPrimeFactors d1, p2 ∣ gnorm π := by
          have hind : ∀ s : Finset GaussianInt, p2 ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p2 ∣ gnorm π := by
            intro s; induction s using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hpr2.ne_one
            | @insert a t ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hpr2.dvd_mul.1 h with ha' | ht'
              · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
              · rcases ih ht' with ⟨π, hπ, hpπ⟩; exact ⟨π, Finset.mem_insert_of_mem hπ, hpπ⟩
          exact hind _ h2d
        rcases hex with ⟨π, hπ, hp2π⟩
        have hπ_sp := mem_sievePrimesII_spec (hs1.2.1 hπ)
        have hle := Nat.le_of_dvd (by omega) hp2π
        omega
    rw [← Finset.sum_biUnion hIm_disj]
    have hsub_all : P_thin.biUnion Im_p ⊆ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus := by
      intro n hn
      rcases Finset.mem_biUnion.1 hn with ⟨p, hp, hnIm⟩
      rcases Finset.mem_image.1 hnIm with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨hdS, hlt⟩
      have hcop_pd : Nat.Coprime p (gnorm d) := by
        refine hpr.coprime_iff_not_dvd.2 fun hpd => ?_
        have hs := subProds_sieveListII_spec hdS; rw [hs.2.2.2] at hpd
        have hex : ∃ π ∈ gPrimeFactors d, p ∣ gnorm π := by
          have hind : ∀ s : Finset GaussianInt, p ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p ∣ gnorm π := by
            intro s; induction s using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hpr.ne_one
            | @insert a t ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hpr.dvd_mul.1 h with ha' | ht'
              · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
              · rcases ih ht' with ⟨π, hπ, hpπ⟩; exact ⟨π, Finset.mem_insert_of_mem hπ, hpπ⟩
          exact hind _ hpd
        rcases hex with ⟨π, hπ, hpπ⟩
        have hπ_sp := mem_sievePrimesII_spec (hs.2.1 hπ)
        have hle := Nat.le_of_dvd (by omega) hpπ
        have := (Finset.mem_Ico.1 hpI).1; omega
      have hgood_pd : IsGoodModulus (p * gnorm d) := by
        refine ⟨Nat.mul_pos hpr.pos hgood.1, (Nat.squarefree_mul hcop_pd).2 ⟨hpr.squarefree, hgood.2.1⟩, fun q hq hqd => ?_⟩
        rcases hq.dvd_mul.1 hqd with hqp | hqdn
        · rcases (Nat.dvd_prime hpr).1 hqp with h1 | h2
          · exact absurd h1 hq.ne_one
          · rwa [h2]
        · exact hgood.2.2 q hq hqdn
      have hle_D : p * gnorm d ≤ ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have := (lt_div_iff₀ hp_pos).1 hlt
        push_cast; linarith
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.mul_pos hpr.pos hgood.1, hle_D⟩, hgood_pd⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => abs_nonneg _)).trans (htypeI X hX)
  have hC1 : Cs ≤ max Cs (Ct + 1) := le_max_left _ _
  have hC2 : Ct ≤ max Cs (Ct + 1) := le_trans (by linarith) (le_max_right Cs (Ct + 1))
  have htot_nn : 0 ≤ totalMass X := Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm
  have hV_nn : 0 ≤ sieveProdA zp := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos zp).le
  have hlog_nn : 0 ≤ (Real.log D_min) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hlogDmin_pos.le _
  have hsum_nn : 0 ≤ ∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hmain_up : totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
        (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) ≤
      totalMass X * sieveProdA zp * (5 / 3 + max Cs (Ct + 1) * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
        (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg htot_nn hV_nn)) hsum_nn
    nlinarith
  have hrem_up : Ct * (X : ℝ) ^ (99 / 100 : ℝ) ≤ max Cs (Ct + 1) * (X : ℝ) ^ (99 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  linarith

/-! ### Section 4: Final Buchstab Sieve Assembly (`primeSum_lower_bound`) -/

/-- Comparison `∑_{z1 ≤ p < sq, p ≡ 1(4)} 2 / p ≤ ∑_{π ∈ gPrimeAnnulus z1 sq} 1 / gnorm π`. -/
lemma sum_thin_two_div_le_gPrimeAnnulus (z1 sq : ℕ) (hz1 : 5 ≤ z1) (h1s : z1 ≤ sq) :
    ∑ p ∈ (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / (p : ℝ) ≤
      ∑ π ∈ gPrimeAnnulus z1 sq, (1 : ℝ) / (gnorm π : ℝ) := by
  set P := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set A := gPrimeAnnulus z1 sq
  let fib : ℕ → Finset GaussianInt := fun p => A.filter (fun π => gnorm π = p)
  have hfib_card : ∀ p ∈ P, (fib p).card = 2 := fun p hp => by
    rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
    rcases Finset.mem_Ico.1 hpI with ⟨h1, h2⟩
    have heq : fib p = (gPrimaryPrimes p).filter (fun π => gnorm π = p) := by
      ext π; simp only [fib, A, gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes]
      constructor
      · rintro ⟨⟨⟨hπpp, _⟩, _⟩, hgn⟩; exact ⟨⟨hπpp, hgn.le⟩, hgn⟩
      · rintro ⟨⟨hπpp, _⟩, hgn⟩; exact ⟨⟨⟨hπpp, by omega⟩, by omega⟩, hgn⟩
    rw [heq]; exact card_primaryPrimes_with_gnorm_split hpr hp4
  have hfib_disj : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → Disjoint (fib p1) (fib p2) :=
    fun _ _ _ _ hne => Finset.disjoint_left.2 fun _ h1 h2 =>
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hsub : P.biUnion fib ⊆ A := Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
  have hsum_eq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) = ∑ π ∈ P.biUnion fib, (1 : ℝ) / (gnorm π : ℝ) := by
    rw [Finset.sum_biUnion hfib_disj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hconst : ∀ π ∈ fib p, (1 : ℝ) / (gnorm π : ℝ) = (1 : ℝ) / (p : ℝ) := fun π hπ => by
      rw [(Finset.mem_filter.1 hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card p hp]; ring
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)


end FouvryIwaniec1997
