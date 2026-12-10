import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Arithmetic
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTerm
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Mellin
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTerm

/-!
Assembly of Theorem 1.1 from the lemma families. Everything in this file is proved.

`conductor_estimate` is (3.12) for one conductor `q > 1`; `main` is the end of Section 3.5 and 3.6:
choice of `η` in terms of `ε`, sum over the conductors `q ∣ N`, division by `φ(N)`.
-/

namespace GouB2

/-- Size of the kernel with the factor `N^(s+t)` on the two lines: `|N^(s+t)| = N^(2η) N`. -/
theorem norm_kerN (η : ℝ) (N : ℕ) (hN : 1 ≤ N) (p : ℝ × ℝ) :
    ‖kerN η N p‖ = ‖Wker (sg η p.1) (sg η p.2)‖ * ((N : ℝ) ^ (2 * η) * (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hre : (sg η p.1 + sg η p.2).re = 2 * η + 1 := by
    simp only [sg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    ring
  unfold kerN
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), hre, Real.rpow_add hN0, Real.rpow_one]

/-- Paper (3.12) for one conductor `q > 1`: the conductor-`q` contribution is `N φ*(q) Iq` up to
`O(N^(1+2η) q^(1-ω+ε))`. From `Tq_double_integral`, `error_integral`, `main_integral`. -/
theorem conductor_estimate (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ q N : ℕ, 1 < q → 1 ≤ N →
        ‖Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)‖ ≤
          C * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ (1 - ω + ε) := by
  intro ε hε
  obtain ⟨η₁, hη₁, hη₁', hE⟩ := error_integral ω hω hω' hRC hGRH ε hε
  refine ⟨η₁, hη₁, hη₁', ?_⟩
  intro η hη hηlt
  obtain ⟨C₁, hC₁, hE1⟩ := hE η hη hηlt
  have hη16 : η < 1 / 16 := lt_of_lt_of_le hηlt hη₁'
  obtain ⟨C₂, hC₂, hM⟩ := main_integral η hη hη16 ε hε
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro q N hq hN
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hIntE, hBndE⟩ := hE1 q hq
  obtain ⟨hIntM, hBndM⟩ := hM q hq N hN
  obtain ⟨hIntL, hTq⟩ := Tq_double_integral hGRH η hη (by linarith) q N hq hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hNN : 0 ≤ (N : ℝ) ^ (2 * η) * (N : ℝ) := by positivity
  -- the constant (1/2π)^2 has norm at most one
  have h2pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have hcn : ‖(1 / (2 * (Real.pi : ℂ))) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_div, norm_one, h2pi]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hpi
    have h0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
    calc (1 / (2 * Real.pi)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 := one_pow 2
  -- split the integral into error part and main part
  have hd : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      kerN η N p * (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))) := by
    refine (hIntL.sub hIntM).congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Pi.sub_apply]
    ring
  have hsplit : (∫ p : ℝ × ℝ, kerN η N p * Lam q (sg η p.1) (sg η p.2)) =
      (∫ p : ℝ × ℝ, kerN η N p * (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))) +
      (∫ p : ℝ × ℝ, kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) := by
    rw [← MeasureTheory.integral_add hd hIntM]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    show kerN η N p * Lam q (sg η p.1) (sg η p.2) =
      kerN η N p * (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)) +
        kerN η N p * Mmain η q (sg η p.1) (sg η p.2)
    ring
  -- the error part
  have hDbound : ‖∫ p : ℝ × ℝ, kerN η N p *
      (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))‖ ≤
      (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₁ * (q : ℝ) ^ (1 - ω + ε)) := by
    calc ‖∫ p : ℝ × ℝ, kerN η N p *
          (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))‖
        ≤ ∫ p : ℝ × ℝ, ‖kerN η N p *
          (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ p : ℝ × ℝ, ‖Wker (sg η p.1) (sg η p.2)‖ *
            ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖ *
            ((N : ℝ) ^ (2 * η) * (N : ℝ)) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
          show ‖kerN η N p * (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))‖ =
            ‖Wker (sg η p.1) (sg η p.2)‖ *
              ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖ *
              ((N : ℝ) ^ (2 * η) * (N : ℝ))
          rw [norm_mul, norm_kerN η N hN p]
          ring
      _ = (∫ p : ℝ × ℝ, ‖Wker (sg η p.1) (sg η p.2)‖ *
            ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖) *
            ((N : ℝ) ^ (2 * η) * (N : ℝ)) := MeasureTheory.integral_mul_const _ _
      _ ≤ (C₁ * (q : ℝ) ^ (1 - ω + ε)) * ((N : ℝ) ^ (2 * η) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hBndE hNN
      _ = (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₁ * (q : ℝ) ^ (1 - ω + ε)) := by ring
  have hqpow : (q : ℝ) ^ ε ≤ (q : ℝ) ^ (1 - ω + ε) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hrew : Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N) =
      (1 / (2 * (Real.pi : ℂ))) ^ 2 * (∫ p : ℝ × ℝ, kerN η N p *
        (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))) +
      ((1 / (2 * (Real.pi : ℂ))) ^ 2 *
          (∫ p : ℝ × ℝ, kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) -
        (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)) := by
    rw [hTq, hsplit]
    ring
  have hA : ‖(1 / (2 * (Real.pi : ℂ))) ^ 2 * (∫ p : ℝ × ℝ, kerN η N p *
      (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)))‖ ≤
      (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₁ * (q : ℝ) ^ (1 - ω + ε)) := by
    rw [norm_mul]
    calc ‖(1 / (2 * (Real.pi : ℂ))) ^ 2‖ * ‖∫ p : ℝ × ℝ, kerN η N p *
          (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))‖
        ≤ 1 * ((N : ℝ) ^ (2 * η) * (N : ℝ) * (C₁ * (q : ℝ) ^ (1 - ω + ε))) :=
          mul_le_mul hcn hDbound (norm_nonneg _) zero_le_one
      _ = (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₁ * (q : ℝ) ^ (1 - ω + ε)) := one_mul _
  have hB : C₂ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ ε ≤
      C₂ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ (1 - ω + ε) := by
    have h0 : 0 ≤ C₂ * (N : ℝ) ^ (2 * η) * (N : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hqpow h0
  rw [hrew]
  calc ‖(1 / (2 * (Real.pi : ℂ))) ^ 2 * (∫ p : ℝ × ℝ, kerN η N p *
          (Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2))) +
        ((1 / (2 * (Real.pi : ℂ))) ^ 2 *
            (∫ p : ℝ × ℝ, kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) -
          (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N))‖
      ≤ (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₁ * (q : ℝ) ^ (1 - ω + ε)) +
          C₂ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ (1 - ω + ε) :=
        (norm_add_le _ _).trans (add_le_add hA (hBndM.trans hB))
    _ = (C₁ + C₂) * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ (1 - ω + ε) := by ring

/-- Absorbing one factor `N` into `φ(N) N^ε`. -/
private theorem absorb {φ N CA K R Q P : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hφ : 0 ≤ φ) (hCA : 0 ≤ CA)
    (htot : N ≤ CA * Q * φ) (hRQ : R * Q ≤ P) : K * R * N ≤ φ * (CA * K * P) := by
  calc K * R * N ≤ K * R * (CA * Q * φ) := mul_le_mul_of_nonneg_left htot (mul_nonneg hK hR)
    _ = φ * (CA * K * (R * Q)) := by ring
    _ ≤ φ * (CA * K * P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRQ (mul_nonneg hCA hK)) hφ

/-- Theorem 1.1 with the named definitions. -/
theorem main (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      |gsum N - (N : ℝ) * SS N| ≤ C * (N : ℝ) ^ (1 - ω + ε) := by
  -- parameters: ε₁ = ε/8 for all auxiliary losses, then η small in terms of ε₁ and ε
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = ε / 8 := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; positivity
  obtain ⟨C₁, hC₁, hdet⟩ := detection ε₁ hε₁
  obtain ⟨C₂, hC₂, hq1⟩ := q1_term hGRH ε₁ hε₁
  obtain ⟨η₁, hη₁, hη₁', hce⟩ := conductor_estimate ω hω hω' hRC hGRH ε₁ hε₁
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (η₁ / 2) (min (1 / 32) (ε / 8)) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hη_lt : η < η₁ := by
    rw [hηdef]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_32 : η ≤ 1 / 32 := by
    rw [hηdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη_ε : η ≤ ε / 8 := by
    rw [hηdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hη16 : η < 1 / 16 := by linarith
  obtain ⟨C₅, hC₅, hcond⟩ := hce η hη hη_lt
  obtain ⟨C₄, hC₄, hI1⟩ := I1_bound η hη hη16
  have hκ : 0 ≤ 1 - ω + ε₁ := by linarith
  obtain ⟨C₃, hC₃, hdiv⟩ := divisor_sum_rpow_le (1 - ω + ε₁) hκ ε₁ hε₁
  obtain ⟨CA, hCA, htot⟩ := totient_lower ε₁ hε₁
  refine ⟨C₁ + CA * (C₂ + C₅ * C₃ + C₄), by positivity, 1, ?_⟩
  intro N hN hEven
  have hN0 : 0 < N := hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hφpos : (0 : ℝ) < (Nat.totient N : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  -- splitting off the conductor 1
  have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hN0.ne'
  have hS : ∑ q ∈ N.divisors, Tq q N = Tq 1 N + ∑ q ∈ N.divisors.erase 1, Tq q N :=
    (Finset.add_sum_erase N.divisors (fun q => Tq q N) h1mem).symm
  have hI : ∑ q ∈ N.divisors, ((phiStar q : ℕ) : ℂ) * Iq η q N =
      ((phiStar 1 : ℕ) : ℂ) * Iq η 1 N +
        ∑ q ∈ N.divisors.erase 1, ((phiStar q : ℕ) : ℂ) * Iq η q N :=
    (Finset.add_sum_erase N.divisors (fun q => ((phiStar q : ℕ) : ℂ) * Iq η q N) h1mem).symm
  have hphi1 : phiStar 1 = 1 := by simp [phiStar]
  have hT3 := conductor_main η hη hη16 N hN0 hEven
  have hIer : ∑ q ∈ N.divisors.erase 1, ((phiStar q : ℕ) : ℂ) * Iq η q N =
      ((Nat.totient N : ℕ) : ℂ) * ((SS N : ℝ) : ℂ) - (N : ℂ) * Efun 2 - Iq η 1 N := by
    have h := hT3
    rw [hI, hphi1, Nat.cast_one, one_mul] at h
    linear_combination h
  have hsumsub : ∑ q ∈ N.divisors.erase 1,
        (Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)) =
      (∑ q ∈ N.divisors.erase 1, Tq q N) -
        (N : ℂ) * ∑ q ∈ N.divisors.erase 1, ((phiStar q : ℕ) : ℂ) * Iq η q N := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hident : ((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) -
        (N : ℂ) * (((Nat.totient N : ℕ) : ℂ) * ((SS N : ℝ) : ℂ)) =
      (((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) - ∑ q ∈ N.divisors, Tq q N) +
        (Tq 1 N - (N : ℂ) ^ 2 * Efun 2) +
        (∑ q ∈ N.divisors.erase 1, (Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N))) -
        (N : ℂ) * Iq η 1 N := by
    rw [hsumsub]
    linear_combination hS + (N : ℂ) * hIer
  -- the four bounds
  have b1 := hdet N hN
  have b2 := hq1 N hN
  have b3 : ‖∑ q ∈ N.divisors.erase 1,
        (Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N))‖ ≤
      C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₃ * (N : ℝ) ^ (1 - ω + ε₁ + ε₁)) := by
    have hterm : ∀ q ∈ N.divisors.erase 1,
        ‖Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)‖ ≤
          C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ (1 - ω + ε₁) := by
      intro q hq
      have hq1' : q ≠ 1 := (Finset.mem_erase.mp hq).1
      have hqpos : 0 < q := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hq).2
      exact hcond q N (by omega) hN
    have h0 : 0 ≤ C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) := by positivity
    calc ‖∑ q ∈ N.divisors.erase 1,
            (Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N))‖
        ≤ ∑ q ∈ N.divisors.erase 1,
            ‖Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ N.divisors.erase 1,
            C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ (1 - ω + ε₁) := Finset.sum_le_sum hterm
      _ = C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) *
            ∑ q ∈ N.divisors.erase 1, (q : ℝ) ^ (1 - ω + ε₁) := by rw [Finset.mul_sum]
      _ ≤ C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * ∑ q ∈ N.divisors, (q : ℝ) ^ (1 - ω + ε₁) := by
          refine mul_le_mul_of_nonneg_left ?_ h0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun q _ _ => by positivity)
      _ ≤ C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₃ * (N : ℝ) ^ (1 - ω + ε₁ + ε₁)) :=
          mul_le_mul_of_nonneg_left (hdiv N hN) h0
  have b4 : ‖(N : ℂ) * Iq η 1 N‖ ≤ C₄ * (N : ℝ) ^ (2 * η) * (N : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    calc (N : ℝ) * ‖Iq η 1 N‖ ≤ (N : ℝ) * (C₄ * (N : ℝ) ^ (2 * η)) :=
          mul_le_mul_of_nonneg_left (hI1 N hN) hNpos.le
      _ = C₄ * (N : ℝ) ^ (2 * η) * (N : ℝ) := by ring
  -- exponent bookkeeping
  have hp1 : (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (1 - ω + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hp2 : (N : ℝ) ^ (1 / 2 + ε₁) * (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (1 - ω + ε) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hp3 : (N : ℝ) ^ (2 * η) * (N : ℝ) ^ (1 - ω + ε₁ + ε₁) * (N : ℝ) ^ ε₁ ≤
      (N : ℝ) ^ (1 - ω + ε) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hp4 : (N : ℝ) ^ (2 * η) * (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (1 - ω + ε) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hφ0 : (0 : ℝ) ≤ (Nat.totient N : ℝ) := hφpos.le
  have htotN := htot N hN
  have e1 : C₁ * (Nat.totient N : ℝ) * (N : ℝ) ^ ε₁ ≤
      (Nat.totient N : ℝ) * (C₁ * (N : ℝ) ^ (1 - ω + ε)) := by
    calc C₁ * (Nat.totient N : ℝ) * (N : ℝ) ^ ε₁
        ≤ C₁ * (Nat.totient N : ℝ) * (N : ℝ) ^ (1 - ω + ε) :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC₁.le hφ0)
      _ = (Nat.totient N : ℝ) * (C₁ * (N : ℝ) ^ (1 - ω + ε)) := by ring
  have e2 : C₂ * (N : ℝ) ^ (1 / 2 + ε₁) * (N : ℝ) ≤
      (Nat.totient N : ℝ) * (CA * C₂ * (N : ℝ) ^ (1 - ω + ε)) :=
    absorb hC₂.le (by positivity) hφ0 hCA.le htotN hp2
  have e3 : C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₃ * (N : ℝ) ^ (1 - ω + ε₁ + ε₁)) ≤
      (Nat.totient N : ℝ) * (CA * (C₅ * C₃) * (N : ℝ) ^ (1 - ω + ε)) := by
    have h := absorb (K := C₅ * C₃) (R := (N : ℝ) ^ (2 * η) * (N : ℝ) ^ (1 - ω + ε₁ + ε₁))
      (by positivity) (by positivity) hφ0 hCA.le htotN hp3
    calc C₅ * (N : ℝ) ^ (2 * η) * (N : ℝ) * (C₃ * (N : ℝ) ^ (1 - ω + ε₁ + ε₁))
        = C₅ * C₃ * ((N : ℝ) ^ (2 * η) * (N : ℝ) ^ (1 - ω + ε₁ + ε₁)) * (N : ℝ) := by ring
      _ ≤ (Nat.totient N : ℝ) * (CA * (C₅ * C₃) * (N : ℝ) ^ (1 - ω + ε)) := h
  have e4 : C₄ * (N : ℝ) ^ (2 * η) * (N : ℝ) ≤
      (Nat.totient N : ℝ) * (CA * C₄ * (N : ℝ) ^ (1 - ω + ε)) :=
    absorb hC₄.le (by positivity) hφ0 hCA.le htotN hp4
  -- from the complex identity to the real inequality
  have hD : (Nat.totient N : ℝ) * |gsum N - (N : ℝ) * SS N| =
      ‖((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) -
        (N : ℂ) * (((Nat.totient N : ℕ) : ℂ) * ((SS N : ℝ) : ℂ))‖ := by
    have hcast : ((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) -
        (N : ℂ) * (((Nat.totient N : ℕ) : ℂ) * ((SS N : ℝ) : ℂ)) =
        (((Nat.totient N : ℝ) * (gsum N - (N : ℝ) * SS N) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ0]
  have hmain : (Nat.totient N : ℝ) * |gsum N - (N : ℝ) * SS N| ≤
      (Nat.totient N : ℝ) * ((C₁ + CA * (C₂ + C₅ * C₃ + C₄)) * (N : ℝ) ^ (1 - ω + ε)) := by
    rw [hD, hident]
    calc ‖(((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) - ∑ q ∈ N.divisors, Tq q N) +
            (Tq 1 N - (N : ℂ) ^ 2 * Efun 2) +
            (∑ q ∈ N.divisors.erase 1,
              (Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N))) -
            (N : ℂ) * Iq η 1 N‖
        ≤ ‖((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) - ∑ q ∈ N.divisors, Tq q N‖ +
            ‖Tq 1 N - (N : ℂ) ^ 2 * Efun 2‖ +
            ‖∑ q ∈ N.divisors.erase 1,
              (Tq q N - (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N))‖ +
            ‖(N : ℂ) * Iq η 1 N‖ :=
          (norm_sub_le _ _).trans (add_le_add norm_add₃_le le_rfl)
      _ ≤ (Nat.totient N : ℝ) * (C₁ * (N : ℝ) ^ (1 - ω + ε)) +
            (Nat.totient N : ℝ) * (CA * C₂ * (N : ℝ) ^ (1 - ω + ε)) +
            (Nat.totient N : ℝ) * (CA * (C₅ * C₃) * (N : ℝ) ^ (1 - ω + ε)) +
            (Nat.totient N : ℝ) * (CA * C₄ * (N : ℝ) ^ (1 - ω + ε)) := add_le_add (add_le_add (add_le_add (b1.trans e1) (b2.trans e2)) (b3.trans e3))
            (b4.trans e4)
      _ = (Nat.totient N : ℝ) * ((C₁ + CA * (C₂ + C₅ * C₃ + C₄)) * (N : ℝ) ^ (1 - ω + ε)) := by
          ring
  exact le_of_mul_le_mul_left hmain hφpos

end GouB2
