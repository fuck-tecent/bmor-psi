import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonDualFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

/-!
# Friedlander-Iwaniec 1998: Off-Diagonal S2 Dispersion Sum Bound for Fixed Bad-Prime Product

Combines the smoothing gap, the small-`E` 2D Poisson dual sum (`s2_small_E_poisson_dual_sum_bound`),
the large-`E` continuous integral tail, and the large-`E` discrete tail into the complete
non-asymptotic theorem `subPairS2_offdiag_fixed_Qbad_bound`.
-/

set_option maxHeartbeats 2400000 in
/-- Exact non-asymptotic off-diagonal error bound for a fixed Bonferroni subset `S` and any
sub-collection `OffQ` of off-diagonal pairs `(z₁, z₂) ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁` sharing
the same bad-prime product `Q_bad`. -/
theorem subPairS2_offdiag_fixed_Qbad_bound {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ {P₀ k D₀ D₁ M₀ M₁ Q_bad E_star : ℕ} {δ_ang η : ℝ} {S : Finset ℕ} {α : ℕ → ℝ},
        1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
        4 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
        1 ≤ Q_bad → 1 ≤ E_star →
        0 < δ_ang → δ_ang ≤ 1 / 4 → 0 < η → η ≤ δ_ang / 4 →
        (∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≤ P₀) →
        (∀ d, |α d| ≤ 1) →
        ∀ (OffQ : Finset (GaussianInt × GaussianInt)),
          (∀ zz ∈ OffQ,
            zz.1 ∈ gBoxAll D₀ D₁ ∧ zz.2 ∈ gBoxAll D₀ D₁ ∧
            gCross zz.1 zz.2 ≠ 0 ∧
            0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im ∧
            (∏ p ∈ S ∪ ((zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.filter
              (fun p => Odd p ∧ p ≤ P₀)), p) = Q_bad) →
          let T_div : ℝ := (D₁ : ℝ) ^ ε
          |∑ zz ∈ OffQ, α zz.1.norm.toNat * α zz.2.norm.toNat *
              (subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 -
               subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2)| ≤
          C_tot * ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
            ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) +
             (1 / (η ^ 8 * δ_ang ^ 137)) *
               ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) +
                 (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) +
             (1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ)) +
             (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
               (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))) := by
  classical
  obtain ⟨C_f8, hCf8_pos, hdecay⟩ := s2Phi_fourier_decay8
  obtain ⟨C_df, hCdf_pos, hdf⟩ := dual_freq_anisotropic_count_bound (ε := ε) hε
  obtain ⟨C_d, hCd_pos, hdiv_bd⟩ := divisor_card_le_rpow (ε := ε / 4) (by positivity)
  -- Universal constant combining `C_f8`, `C_df`, `C_d`, `ε`
  let C_div1 : ℝ := max C_d 1
  let C_log : ℝ := (1 / (ε / 4) + 1) * (10 ^ 9 + 3 : ℝ) ^ (ε / 4)
  let C_tot : ℝ := 10 ^ 25 * (C_f8 + 1) * (C_df + 1) * C_div1 ^ 5 * C_log
  refine ⟨C_tot, by positivity, fun {P₀ k D₀ D₁ M₀ M₁ Q_bad E_star δ_ang η S α}
      hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hQ hE_star hδ hδ4 hη hη4 hS hα OffQ hOffQ => ?_⟩
  intro T_div
  have hη8 : η ≤ 1 / 8 := by linarith
  have hD₁ : 1 ≤ D₁ := hD₀.trans hD₀₁
  have hM₀_1 : 1 ≤ M₀ := by omega
  have hM₁ : 1 ≤ M₁ := hM₀_1.trans hM₀₁
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_1
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hQR : (0 : ℝ) < (Q_bad : ℝ) := by exact_mod_cast hQ
  have hEsR : (0 : ℝ) < (E_star : ℝ) := by exact_mod_cast hE_star
  have h4k_ge1 : (1 : ℝ) ≤ (4 ^ k : ℝ) := one_le_pow₀ (by norm_num)
  have hQ_ge1 : (1 : ℝ) ≤ (Q_bad : ℝ) := by exact_mod_cast hQ
  have hD₁_ge1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
  have hDM_ge1 : (1 : ℝ) ≤ (D₁ : ℝ) * (M₁ : ℝ) := one_le_mul_of_one_le_of_one_le hD₁_ge1 hM₁_ge1
  have hTdiv_ge1 : (1 : ℝ) ≤ T_div := Real.one_le_rpow hD₁_ge1 hε.le
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  have hB_pos : 0 < B := by positivity
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  -- Helper: `|Δ| ≤ D₁` for every `zz ∈ OffQ`, and `τ(n) ≤ C_div1 * n ^ (ε/4)` for `1 ≤ n`
  have htau_bd : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div1 * (n : ℝ) ^ (ε / 4) := fun n hn => by
    calc (n.divisors.card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 4) := hdiv_bd n hn
      _ ≤ C_div1 * (n : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hΔ_le_D1 : ∀ zz ∈ OffQ, (gCross zz.1 zz.2).natAbs ≤ D₁ := fun zz hzz => by
    obtain ⟨hz1, hz2, _, _, _⟩ := hOffQ zz hzz
    have h1 := (mem_gBoxAll_iff.mp hz1).2.2.2
    have h2 := (mem_gBoxAll_iff.mp hz2).2.2.2
    have hsq : (gCross zz.1 zz.2) ^ 2 ≤ (D₁ : ℤ) ^ 2 := by
      have hlag : (zz.1.re * zz.2.re + zz.1.im * zz.2.im) ^ 2 + (gCross zz.1 zz.2) ^ 2 = zz.1.norm * zz.2.norm := by
        unfold gCross; rw [gnorm_eq, gnorm_eq]; ring
      have hprod : zz.1.norm * zz.2.norm ≤ (D₁ : ℤ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (gnorm_nonneg _) (by positivity)
      nlinarith [sq_nonneg (zz.1.re * zz.2.re + zz.1.im * zz.2.im)]
    have hnat : ((gCross zz.1 zz.2).natAbs) ^ 2 ≤ D₁ ^ 2 := by
      have : ((gCross zz.1 zz.2).natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) ^ 2 := by rwa [Int.natAbs_sq]
      exact_mod_cast this
    nlinarith
  have htau_Δ : ∀ zz ∈ OffQ, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ C_div1 * T_div := fun zz hzz => by
    have hne := (hOffQ zz hzz).2.2.1
    have h1 : 1 ≤ (gCross zz.1 zz.2).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    have hle := hΔ_le_D1 zz hzz
    calc ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ)
        ≤ C_div1 * ((gCross zz.1 zz.2).natAbs : ℝ) ^ (ε / 4) := htau_bd _ h1
      _ ≤ C_div1 * (D₁ : ℝ) ^ (ε / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)) (by positivity)
      _ ≤ C_div1 * T_div :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD₁_ge1 (by linarith)) (by positivity)
  -- Step 1: Choose a sheared lattice decomposition `L_of zz` for EVERY `zz ∈ OffQ` via `Classical.choose`!
  have hex_L : ∀ zz ∈ OffQ,
      ∃ L : List SignedShearedLat,
        L.length ≤ 1024 * 16 ^ k * Q_bad ^ 2 * ((gCross zz.1 zz.2).natAbs.divisors.card) ^ 3 ∧
        (∀ b₁ b₂ : ℤ,
          (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
          if validBS2 P₀ k S zz.1 zz.2 b₁ b₂ then (1 : ℝ) else 0) ∧
        (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
          ((validWMod2 k 3 zz.1 zz.2).card : ℝ) * oddLocalDensityS2 P₀ S zz.1 zz.2 /
            (4 * ((gCross zz.1 zz.2).natAbs : ℝ)) ∧
        (∀ Λ ∈ L,
          (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
          Odd Λ.E ∧ Odd Λ.g ∧
          Λ.E * Λ.g ^ 2 ∣ (gCross zz.1 zz.2).natAbs ∧
          Λ.E * (gCross zz.1 zz.2).natAbs ≤ 4 ^ k * Λ.det ∧
          Λ.g * Λ.a₂₂ ≤ 32 * 4 ^ k * Q_bad * (gCross zz.1 zz.2).natAbs ∧
          (gCross zz.1 zz.2).natAbs ≤ 4 ^ k * Λ.g * Λ.a₂₂ ∧
          (∀ m₁ m₂ : ℤ,
            let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
            gCross zz.1 zz.2 ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * zz.1.re - m₂ ^ 2 * zz.2.re) ∧
            gCross zz.1 zz.2 ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * zz.1.im - m₂ ^ 2 * zz.2.im)) ∧
          (∀ n : ℤ × ℤ,
            (Λ.E : ℤ) ∣ (Λ.pt n).1 ∧ (Λ.E : ℤ) ∣ (Λ.pt n).2 ∧
            ((Λ.E * (gCross zz.1 zz.2).natAbs : ℕ) : ℤ) ∣
              (4 ^ k : ℤ) * ((Λ.pt n).2 ^ 2 * zz.1.re - (Λ.pt n).1 ^ 2 * zz.2.re) ∧
            ((Λ.E * (gCross zz.1 zz.2).natAbs : ℕ) : ℤ) ∣
              (4 ^ k : ℤ) * ((Λ.pt n).1 ^ 2 * zz.2.im - (Λ.pt n).2 ^ 2 * zz.1.im))) := by
    intro zz hzz
    obtain ⟨hz1, hz2, hΔ, _, hQeq⟩ := hOffQ zz hzz
    have h1 := mem_gBoxAll_iff.mp hz1
    have h2 := mem_gBoxAll_iff.mp hz2
    have hdec := exists_s2_sheared_lattice_decomp (P₀ := P₀) (k := k) hS h1.1 h2.1 h1.2.1 h2.2.1 hΔ
    dsimp only at hdec
    rw [hQeq] at hdec
    exact hdec
  let L_of (zz : GaussianInt × GaussianInt) : List SignedShearedLat :=
    if h : zz ∈ OffQ then (hex_L zz h).choose else []
  have hL_spec : ∀ zz (h : zz ∈ OffQ),
      (L_of zz).length ≤ 1024 * 16 ^ k * Q_bad ^ 2 * ((gCross zz.1 zz.2).natAbs.divisors.card) ^ 3 ∧
      (∀ b₁ b₂ : ℤ,
        ((L_of zz).map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        if validBS2 P₀ k S zz.1 zz.2 b₁ b₂ then (1 : ℝ) else 0) ∧
      ((L_of zz).map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
        ((validWMod2 k 3 zz.1 zz.2).card : ℝ) * oddLocalDensityS2 P₀ S zz.1 zz.2 /
          (4 * ((gCross zz.1 zz.2).natAbs : ℝ)) ∧
      (∀ Λ ∈ L_of zz,
        (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
        Odd Λ.E ∧ Odd Λ.g ∧
        Λ.E * Λ.g ^ 2 ∣ (gCross zz.1 zz.2).natAbs ∧
        Λ.E * (gCross zz.1 zz.2).natAbs ≤ 4 ^ k * Λ.det ∧
        Λ.g * Λ.a₂₂ ≤ 32 * 4 ^ k * Q_bad * (gCross zz.1 zz.2).natAbs ∧
        (gCross zz.1 zz.2).natAbs ≤ 4 ^ k * Λ.g * Λ.a₂₂ ∧
        (∀ m₁ m₂ : ℤ,
          let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
          gCross zz.1 zz.2 ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * zz.1.re - m₂ ^ 2 * zz.2.re) ∧
          gCross zz.1 zz.2 ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * zz.1.im - m₂ ^ 2 * zz.2.im)) ∧
        (∀ n : ℤ × ℤ,
          (Λ.E : ℤ) ∣ (Λ.pt n).1 ∧ (Λ.E : ℤ) ∣ (Λ.pt n).2 ∧
          ((Λ.E * (gCross zz.1 zz.2).natAbs : ℕ) : ℤ) ∣
            (4 ^ k : ℤ) * ((Λ.pt n).2 ^ 2 * zz.1.re - (Λ.pt n).1 ^ 2 * zz.2.re) ∧
          ((Λ.E * (gCross zz.1 zz.2).natAbs : ℕ) : ℤ) ∣
            (4 ^ k : ℤ) * ((Λ.pt n).1 ^ 2 * zz.2.im - (Λ.pt n).2 ^ 2 * zz.1.im))) := fun zz h => by
    dsimp only [L_of]; rw [dif_pos h]; exact (hex_L zz h).choose_spec
  -- Length upper bound in `ℝ` uniform over `zz ∈ OffQ`
  let L_max : ℝ := 1024 * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) ^ 2 * (C_div1 * T_div) ^ 3
  have hL_max_le : ∀ zz ∈ OffQ, ((L_of zz).length : ℝ) ≤ L_max := fun zz hzz => by
    have h1 := (hL_spec zz hzz).1
    have h2 : ((L_of zz).length : ℝ) ≤ 1024 * (16 ^ k : ℝ) * (Q_bad : ℝ) ^ 2 *
        ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 3 := by exact_mod_cast h1
    have h16 : (16 ^ k : ℝ) = (4 ^ k : ℝ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h16] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (htau_Δ zz hzz) 3) (by positivity))
  -- Step 2: Pointwise decomposition of `|subPairS2 - subMainS2|` for each `zz ∈ OffQ` into 4 terms!
  have hpt_decomp : ∀ zz ∈ OffQ,
      |subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2| ≤
      (512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) +
      (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ =>
        |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p| +
        |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p|).sum +
      (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
        (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum +
      (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
        ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum := by
    intro zz hzz
    obtain ⟨hz1, hz2, hΔ, hdot, _⟩ := hOffQ zz hzz
    obtain ⟨_, hind, hdens, hinv⟩ := hL_spec zz hzz
    have hz1_lo := (mem_gBoxAll_iff.mp hz1).2.2.1
    have hz1_hi := (mem_gBoxAll_iff.mp hz1).2.2.2
    have hz2_lo := (mem_gBoxAll_iff.mp hz2).2.2.1
    have hz2_hi := (mem_gBoxAll_iff.mp hz2).2.2.2
    obtain ⟨hsand_lo, hsand_hi⟩ := subPairS2_sandwich_tsum (P₀ := P₀) (k := k) hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 S hz1 hz2 hΔ hdot
    obtain ⟨hI_lo, hI_hi, hI_gap, hI_ub⟩ := s2Phi_integral_sandwich_and_gap (k := k) hD₀ hM₀_1 hM₀₁ hM₁2 hδ hδ4 hη hη4 hz1_lo hz2_lo hΔ
    obtain ⟨R, hR, hsupp_lo, hsupp_hi⟩ := s2Phi_compact_support (k := k) (δ_ang := δ_ang) hD₀ hD₀₁ hM₀_1 hM₀₁ hη hη8 hz1_hi hz2_hi hΔ
    -- Express `∑'_p (if validBS2 then Φ p else 0)` as `∑_{Λ ∈ L_of zz} Λ.sgn * ∑'_n Φ(Λ.pt n)`!
    have hexpand_tsum : ∀ (Φ : ℝ × ℝ → ℝ), (∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → Φ p = 0) →
        (∑' p : ℤ × ℤ, if validBS2 P₀ k S zz.1 zz.2 p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
        ((L_of zz).map fun Λ => (Λ.sgn : ℝ) * ∑' n : ℤ × ℤ, Φ
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
           (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum := by
      intro Φ hsupp
      let N : ℕ := Nat.ceil R + 1
      let Box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hzero_out : ∀ p : ℤ × ℤ, p ∉ Box → Φ ((p.1 : ℝ), (p.2 : ℝ)) = 0 := fun p hp => by
        apply hsupp; by_contra hnot; push Not at hnot; dsimp only at hnot
        have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by dsimp only [N]; push_cast; linarith)
        have h1 : -(N : ℤ) ≤ p.1 ∧ p.1 ≤ (N : ℤ) := by
          have := abs_le.mp (hnot.1.trans hRN)
          exact ⟨by exact_mod_cast (show ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.1 : ℝ) by push_cast; exact this.1),
                 by exact_mod_cast this.2⟩
        have h2 : -(N : ℤ) ≤ p.2 ∧ p.2 ≤ (N : ℤ) := by
          have := abs_le.mp (hnot.2.trans hRN)
          exact ⟨by exact_mod_cast (show ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.2 : ℝ) by push_cast; exact this.1),
                 by exact_mod_cast this.2⟩
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2⟩)
      have htsum_eq_box : ∀ (g : ℤ × ℤ → ℝ), (∀ p, p ∉ Box → g p = 0) → (∑' p, g p) = ∑ p ∈ Box, g p :=
        fun g hg => tsum_eq_sum hg
      rw [htsum_eq_box _ (fun p hp => by rw [hzero_out p hp, ite_self])]
      have hrewrite : ∀ p ∈ Box,
          (if validBS2 P₀ k S zz.1 zz.2 p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
          ((L_of zz).map fun Λ => (Λ.sgn : ℝ) * if Λ.mem p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0).sum := by
        intro p _
        have h1 : (if validBS2 P₀ k S zz.1 zz.2 p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
            (if validBS2 P₀ k S zz.1 zz.2 p.1 p.2 then (1 : ℝ) else 0) * Φ ((p.1 : ℝ), (p.2 : ℝ)) := by
          split_ifs <;> ring
        rw [h1, ← hind p.1 p.2, ← List.sum_map_mul_right]
        congr 1; refine List.map_congr_left fun Λ _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hrewrite]
      -- Swap `∑ p ∈ Box` and `List.sum`
      have hswap : ∀ (Ls : List SignedShearedLat),
          (∑ p ∈ Box, (Ls.map fun Λ => (Λ.sgn : ℝ) * if Λ.mem p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0).sum) =
          (Ls.map fun Λ => (Λ.sgn : ℝ) * ∑' n : ℤ × ℤ, Φ
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
             (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum := by
        intro Ls
        induction Ls with
        | nil => simp
        | cons Λ rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          congr 1
          rw [← Finset.mul_sum, ← htsum_eq_box _ (fun p hp => by rw [hzero_out p hp, ite_self]),
              Λ.tsum_indicator_eq Φ ⟨R, hR, hsupp⟩]
      exact hswap (L_of zz)
    -- Express `subMainS2` = `ρ * I_main` where `ρ = ∑_{Λ ∈ L_of zz} Λ.sgn / Λ.det ≥ 0`!
    set ρ : ℝ := ((L_of zz).map fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ)).sum
    set I_lo : ℝ := ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p
    set I_hi : ℝ := ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p
    set I_main : ℝ := (|(gCross zz.1 zz.2 : ℝ)| / (4 * (4 ^ k : ℝ))) * radIntegral M₀ M₁ * polarDispKernel δ_ang zz.1 zz.2
    have hρ_nn : 0 ≤ ρ := by
      rw [hdens]
      have hodd_nn : 0 ≤ oddLocalDensityS2 P₀ S zz.1 zz.2 := by
        unfold oddLocalDensityS2
        refine Finset.prod_nonneg fun p _ => ?_
        unfold localS2Factor; split_ifs <;> positivity
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hodd_nn) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hmain_eq : subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 = ρ * I_main := by
      unfold subMainS2 archMain
      rw [hdens]
      dsimp only [I_main]
      have hΔabsR : ((gCross zz.1 zz.2).natAbs : ℝ) = |(gCross zz.1 zz.2 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hΔne : |(gCross zz.1 zz.2 : ℝ)| ≠ 0 := (abs_pos.mpr (by exact_mod_cast hΔ)).ne'
      have h4ne : (4 ^ k : ℝ) ≠ 0 := pow_ne_zero k (by norm_num)
      rw [hΔabsR]
      generalize ((validWMod2 k 3 zz.1 zz.2).card : ℝ) = cW
      generalize oddLocalDensityS2 P₀ S zz.1 zz.2 = dOdd
      generalize radIntegral M₀ M₁ = rI
      generalize polarDispKernel δ_ang zz.1 zz.2 = pD
      generalize |(gCross zz.1 zz.2 : ℝ)| = Δa at hΔne ⊢
      field_simp [hΔne, h4ne]; ring
    have hρ_le : ρ ≤ (4 ^ k : ℝ) * L_max / |(gCross zz.1 zz.2 : ℝ)| := by
      have h1 : ρ ≤ ((L_of zz).map fun _ => (4 ^ k : ℝ) / |(gCross zz.1 zz.2 : ℝ)|).sum := by
        dsimp only [ρ]
        have hlist_le : ∀ (Ls : List SignedShearedLat),
            (∀ Λ ∈ Ls, (Λ.sgn : ℝ) / (Λ.det : ℝ) ≤ (4 ^ k : ℝ) / |(gCross zz.1 zz.2 : ℝ)|) →
            (Ls.map fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ)).sum ≤ (Ls.map fun _ => (4 ^ k : ℝ) / |(gCross zz.1 zz.2 : ℝ)|).sum := by
          intro Ls hLs; induction Ls with
          | nil => simp
          | cons Λ rest ih =>
            simp only [List.map_cons, List.sum_cons]
            linarith [hLs Λ (List.mem_cons_self ..), ih (fun Λ' h' => hLs Λ' (List.mem_cons_of_mem _ h'))]
        refine hlist_le (L_of zz) fun Λ hΛ => ?_
        obtain ⟨hsgn, _, _, _, hdet_lb, _⟩ := hinv Λ hΛ
        have hsgn_le1 : (Λ.sgn : ℝ) ≤ 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
        have hdet_pos : (0 : ℝ) < (Λ.det : ℝ) := by exact_mod_cast Λ.det_pos
        have hΔabsR : ((gCross zz.1 zz.2).natAbs : ℝ) = |(gCross zz.1 zz.2 : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hΔ_le_4det : |(gCross zz.1 zz.2 : ℝ)| ≤ (4 ^ k : ℝ) * (Λ.det : ℝ) := by
          have h1 : (gCross zz.1 zz.2).natAbs ≤ Λ.E * (gCross zz.1 zz.2).natAbs :=
            Nat.le_mul_of_pos_left _ Λ.hE
          rw [← hΔabsR]; exact_mod_cast (h1.trans hdet_lb)
        calc (Λ.sgn : ℝ) / (Λ.det : ℝ) ≤ 1 / (Λ.det : ℝ) := div_le_div_of_nonneg_right hsgn_le1 hdet_pos.le
          _ ≤ (4 ^ k : ℝ) / |(gCross zz.1 zz.2 : ℝ)| := by
              rw [div_le_div_iff₀ hdet_pos (abs_pos.mpr (by exact_mod_cast hΔ)), one_mul]; exact hΔ_le_4det
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
      calc ρ ≤ ((L_of zz).length : ℝ) * ((4 ^ k : ℝ) / |(gCross zz.1 zz.2 : ℝ)|) := h1
        _ ≤ L_max * ((4 ^ k : ℝ) / |(gCross zz.1 zz.2 : ℝ)|) :=
            mul_le_mul_of_nonneg_right (hL_max_le zz hzz) (by positivity)
        _ = (4 ^ k : ℝ) * L_max / |(gCross zz.1 zz.2 : ℝ)| := by ring
    have hgap_term : ρ * (I_hi - I_lo) ≤
        512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      have hI_diff_nn : 0 ≤ I_hi - I_lo := by linarith
      calc ρ * (I_hi - I_lo)
          ≤ ((4 ^ k : ℝ) * L_max / |(gCross zz.1 zz.2 : ℝ)|) *
              (512 * (|(gCross zz.1 zz.2 : ℝ)| / (4 ^ k : ℝ)) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
            mul_le_mul hρ_le hI_gap hI_diff_nn (by positivity)
        _ = 512 * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
            have hΔne : |(gCross zz.1 zz.2 : ℝ)| ≠ 0 := (abs_pos.mpr (by exact_mod_cast hΔ)).ne'
            have h4ne : (4 ^ k : ℝ) ≠ 0 := pow_ne_zero k (by norm_num)
            field_simp [hΔne, h4ne]
        _ ≤ 512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
            have hnn : 0 ≤ 512 * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by positivity
            calc 512 * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))
                = 1 * (512 * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := (one_mul _).symm
              _ ≤ (4 ^ k : ℝ) * (512 * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
                  mul_le_mul_of_nonneg_right h4k_ge1 hnn
              _ = 512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by ring
    -- Split list sum into `E ≤ E_star` and `E_star < E`!
    have hlist_split : ∀ (f : SignedShearedLat → ℝ) (Ls : List SignedShearedLat),
        (Ls.map f).sum = ((Ls.filter fun Λ => decide (Λ.E ≤ E_star)).map f).sum +
          ((Ls.filter fun Λ => decide (E_star < Λ.E)).map f).sum := by
      intro f Ls
      induction Ls with
      | nil => simp
      | cons Λ rest ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hE : Λ.E ≤ E_star
        · have hnot : ¬ E_star < Λ.E := by omega
          simp [hE, hnot, ih]; ring
        · have hgt : E_star < Λ.E := by omega
          simp [hE, hgt, ih]; ring
    have hlist_abs_le : ∀ (f g : SignedShearedLat → ℝ) (Ls : List SignedShearedLat),
        (∀ Λ ∈ Ls, |f Λ| ≤ g Λ) → |(Ls.map f).sum| ≤ (Ls.map g).sum := by
      intro f g Ls hfg
      induction Ls with
      | nil => simp
      | cons Λ rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add (hfg Λ (List.mem_cons_self ..))
          (ih fun Λ' h' => hfg Λ' (List.mem_cons_of_mem _ h')))
    have hI_lo_nn : 0 ≤ I_lo :=
      MeasureTheory.integral_nonneg fun p => s2PhiLo_nonneg hη hη8 zz.1 zz.2 p
    have hI_hi_nn : 0 ≤ I_hi := hI_lo_nn.trans (hI_lo.trans hI_hi)
    have hHi_pt_nn : ∀ Λ : SignedShearedLat, 0 ≤ ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
        ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) :=
      fun _ => tsum_nonneg fun _ => s2PhiHi_nonneg hη hη8 zz.1 zz.2 _
    have hLo_le_Hi_tsum : ∀ Λ : SignedShearedLat,
        (∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))) ≤
        ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) := by
      intro Λ
      rw [← Λ.tsum_indicator_eq (s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2) ⟨R, hR, hsupp_lo⟩,
          ← Λ.tsum_indicator_eq (s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2) ⟨R, hR, hsupp_hi⟩]
      let N : ℕ := Nat.ceil R + 1
      let Box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hout : ∀ (Φ : ℝ × ℝ → ℝ), (∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → Φ p = 0) →
          ∀ p : ℤ × ℤ, p ∉ Box → (if Λ.mem p.1 p.2 then Φ ((p.1 : ℝ), (p.2 : ℝ)) else 0) = 0 := by
        intro Φ hΦ p hp
        have h0 : Φ ((p.1 : ℝ), (p.2 : ℝ)) = 0 := by
          apply hΦ; by_contra hnot; push Not at hnot; dsimp only at hnot
          have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by dsimp only [N]; push_cast; linarith)
          have h1 := abs_le.mp (hnot.1.trans hRN); have h2 := abs_le.mp (hnot.2.trans hRN)
          exact hp (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (show ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.1 : ℝ) by push_cast; exact h1.1), by exact_mod_cast h1.2⟩,
             Finset.mem_Icc.mpr ⟨by exact_mod_cast (show ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.2 : ℝ) by push_cast; exact h2.1), by exact_mod_cast h2.2⟩⟩)
        rw [h0, ite_self]
      rw [tsum_eq_sum (hout _ hsupp_lo), tsum_eq_sum (hout _ hsupp_hi)]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs
      · exact s2PhiLo_le_s2PhiHi hη hη8 zz.1 zz.2 _
      · exact le_rfl
    have hIhi_det_le : ∀ Λ ∈ L_of zz,
        (1 / (Λ.det : ℝ)) * I_hi ≤ (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ) := by
      intro Λ hΛ
      obtain ⟨_, _, _, _, hdet_lb, _⟩ := hinv Λ hΛ
      have hdet_pos : (0 : ℝ) < (Λ.det : ℝ) := by exact_mod_cast Λ.det_pos
      have hER' : (0 : ℝ) < (Λ.E : ℝ) := by exact_mod_cast Λ.hE
      have hΔabsR : ((gCross zz.1 zz.2).natAbs : ℝ) = |(gCross zz.1 zz.2 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hdiv_le : (|(gCross zz.1 zz.2 : ℝ)| / (4 ^ k : ℝ)) / (Λ.det : ℝ) ≤ 1 / (Λ.E : ℝ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) hER', one_mul, mul_comm]
        rw [← hΔabsR]; exact_mod_cast hdet_lb
      calc (1 / (Λ.det : ℝ)) * I_hi
          ≤ (1 / (Λ.det : ℝ)) * (16 * (|(gCross zz.1 zz.2 : ℝ)| / (4 ^ k : ℝ)) * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hI_ub (by positivity)
        _ = (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) * ((|(gCross zz.1 zz.2 : ℝ)| / (4 ^ k : ℝ)) / (Λ.det : ℝ)) := by ring
        _ ≤ (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) * (1 / (Λ.E : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ) := by ring
    -- Bound BOTH `subPairS2 - subMainS2` and `subMainS2 - subPairS2`!
    have herr_side : ∀ (isHi : Bool),
        let Φ := if isHi then s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 else s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
        let I_Φ := if isHi then I_hi else I_lo
        |((L_of zz).map fun Λ => (Λ.sgn : ℝ) * (∑' n : ℤ × ℤ, Φ
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * I_Φ)).sum| ≤
        (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ =>
          |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
            (1 / (Λ.det : ℝ)) * I_lo| +
          |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
            (1 / (Λ.det : ℝ)) * I_hi|).sum +
        (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
          (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum +
        (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
          ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum := by
      intro isHi Φ I_Φ
      let f_err (Λ : SignedShearedLat) : ℝ :=
        (Λ.sgn : ℝ) * (∑' n : ℤ × ℤ, Φ
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * I_Φ)
      change |((L_of zz).map f_err).sum| ≤ _
      rw [hlist_split f_err (L_of zz)]
      have hsmall := hlist_abs_le f_err (fun Λ =>
          |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
            (1 / (Λ.det : ℝ)) * I_lo| +
          |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
            (1 / (Λ.det : ℝ)) * I_hi|)
        ((L_of zz).filter fun Λ => decide (Λ.E ≤ E_star)) fun Λ hΛ => by
        have hΛ' : Λ ∈ L_of zz := (List.mem_filter.mp hΛ).1
        have hsgn := (hinv Λ hΛ').1
        have hsgn1 : |(Λ.sgn : ℝ)| = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
        dsimp only [f_err]
        rw [abs_mul, hsgn1, one_mul]
        dsimp only [Φ, I_Φ]; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · linarith [abs_nonneg (∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
            (1 / (Λ.det : ℝ)) * I_hi)]
        · linarith [abs_nonneg (∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
            (1 / (Λ.det : ℝ)) * I_lo)]
      have hlarge := hlist_abs_le f_err (fun Λ =>
          (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ) +
          ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)))
        ((L_of zz).filter fun Λ => decide (E_star < Λ.E)) fun Λ hΛ => by
        have hΛ' : Λ ∈ L_of zz := (List.mem_filter.mp hΛ).1
        have hsgn := (hinv Λ hΛ').1
        have hsgn1 : |(Λ.sgn : ℝ)| = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
        dsimp only [f_err]
        rw [abs_mul, hsgn1, one_mul]
        have htri : |∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
              (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) - (1 / (Λ.det : ℝ)) * I_Φ| ≤
            |∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
              (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))| + |(1 / (Λ.det : ℝ)) * I_Φ| :=
          abs_sub _ _
        have h1 : |∑' n : ℤ × ℤ, Φ ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ),
              (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))| ≤
            ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) := by
          dsimp only [Φ]; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [abs_of_nonneg (tsum_nonneg fun _ => s2PhiLo_nonneg hη hη8 zz.1 zz.2 _)]
            exact hLo_le_Hi_tsum Λ
          · rw [abs_of_nonneg (hHi_pt_nn Λ)]
        have h2 : |(1 / (Λ.det : ℝ)) * I_Φ| ≤ (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ) := by
          have hI_le : I_Φ ≤ I_hi := by dsimp only [I_Φ]; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact hI_lo.trans hI_hi; exact le_rfl
          have hI_nn : 0 ≤ I_Φ := by dsimp only [I_Φ]; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact hI_lo_nn; exact hI_hi_nn
          rw [abs_of_nonneg (mul_nonneg (by positivity) hI_nn)]
          exact (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans (hIhi_det_le Λ hΛ')
        linarith
      have hadd_map : ∀ (f g : SignedShearedLat → ℝ) (Ls : List SignedShearedLat),
          (Ls.map fun Λ => f Λ + g Λ).sum = (Ls.map f).sum + (Ls.map g).sum := fun f g Ls => by
        induction Ls with
        | nil => simp
        | cons a t ih => simp [ih]; ring
      rw [hadd_map] at hlarge
      linarith [abs_add_le
        (((L_of zz).filter fun Λ => decide (Λ.E ≤ E_star)).map f_err).sum
        (((L_of zz).filter fun Λ => decide (E_star < Λ.E)).map f_err).sum]
    have hdiff_id : ∀ (Φ : ℝ × ℝ → ℝ) (I_Φ : ℝ),
        ((L_of zz).map fun Λ => (Λ.sgn : ℝ) * ∑' n : ℤ × ℤ, Φ
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum -
        ρ * I_Φ =
        ((L_of zz).map fun Λ => (Λ.sgn : ℝ) * (∑' n : ℤ × ℤ, Φ
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * I_Φ)).sum := by
      intro Φ I_Φ
      dsimp only [ρ]
      rw [← List.sum_map_mul_right]
      have hsub_map : ∀ (f g : SignedShearedLat → ℝ) (Ls : List SignedShearedLat),
          (Ls.map f).sum - (Ls.map g).sum = (Ls.map fun Λ => f Λ - g Λ).sum := fun f g Ls => by
        induction Ls with
        | nil => simp
        | cons a t ih => simp [← ih]; ring
      rw [hsub_map]
      congr 1; refine List.map_congr_left fun Λ _ => by ring
    rw [abs_le]
    constructor
    · -- Lower bound: `subMainS2 - subPairS2 ≤ ...`
      have h1 : subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 ≤
          ρ * (I_main - I_lo) -
            ((L_of zz).map fun Λ => (Λ.sgn : ℝ) * (∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
              (1 / (Λ.det : ℝ)) * I_lo)).sum := by
        rw [hmain_eq, ← hdiff_id (s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2) I_lo,
            ← hexpand_tsum _ hsupp_lo]
        linarith [hsand_lo]
      have h2 : ρ * (I_main - I_lo) ≤ ρ * (I_hi - I_lo) :=
        mul_le_mul_of_nonneg_left (by linarith [hI_hi]) hρ_nn
      have h3 := (abs_le.mp (herr_side false)).1
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      linarith [hgap_term]
    · -- Upper bound: `subPairS2 - subMainS2 ≤ ...`
      have h1 : subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 ≤
          ρ * (I_hi - I_main) +
            ((L_of zz).map fun Λ => (Λ.sgn : ℝ) * (∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
              (1 / (Λ.det : ℝ)) * I_hi)).sum := by
        rw [hmain_eq, ← hdiff_id (s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2) I_hi,
            ← hexpand_tsum _ hsupp_hi]
        linarith [hsand_hi]
      have h2 : ρ * (I_hi - I_main) ≤ ρ * (I_hi - I_lo) :=
        mul_le_mul_of_nonneg_left (by linarith [hI_lo]) hρ_nn
      have h3 := (abs_le.mp (herr_side true)).2
      simp only [↓reduceIte] at h3
      linarith [hgap_term]
  -- Step 3: Triangle inequality over `OffQ` splitting into 4 sums: `Sum1 + Sum2 + Sum3 + Sum4`!
  have htri_all :
      |∑ zz ∈ OffQ, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2)| ≤
      (∑ _zz ∈ OffQ, 512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) +
      (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ =>
        |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p| +
        |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p|).sum) +
      (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
        (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum) +
      (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
        ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum) := by
    calc |∑ zz ∈ OffQ, α zz.1.norm.toNat * α zz.2.norm.toNat *
            (subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2)|
        ≤ ∑ zz ∈ OffQ, |α zz.1.norm.toNat * α zz.2.norm.toNat *
            (subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ zz ∈ OffQ, |subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2| := by
          refine Finset.sum_le_sum fun zz _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |α zz.1.norm.toNat| * |α zz.2.norm.toNat| ≤ 1 := by
            have := mul_le_mul (hα zz.1.norm.toNat) (hα zz.2.norm.toNat) (abs_nonneg _) zero_le_one
            linarith
          nlinarith [abs_nonneg (subPairS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS2 P₀ k δ_ang M₀ M₁ S zz.1 zz.2)]
      _ ≤ ∑ zz ∈ OffQ, _ := Finset.sum_le_sum hpt_decomp
      _ = _ := by simp only [Finset.sum_add_distrib]
  -- Bound `OffQ.card ≤ 81 * D₁ ^ 2`
  have hOffQ_card : (OffQ.card : ℝ) ≤ 81 * (D₁ : ℝ) ^ 2 := by
    have hsub : OffQ ⊆ gDisk D₁ ×ˢ gDisk D₁ := fun zz hzz =>
      Finset.mem_product.mpr ⟨mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp (hOffQ zz hzz).1).2.2.2,
        mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp (hOffQ zz hzz).2.1).2.2.2⟩
    have hdisk : (gDisk D₁).card ≤ 9 * D₁ := by
      unfold gDisk
      have h1 : (Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ)).card = 2 * Nat.sqrt D₁ + 1 := by
        rw [Int.card_Icc]; omega
      calc ((Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ) ×ˢ
              Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ)).image _).card
          ≤ (Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ) ×ˢ
              Finset.Icc (-(Nat.sqrt D₁ : ℤ)) (Nat.sqrt D₁ : ℤ)).card := Finset.card_image_le
        _ = (2 * Nat.sqrt D₁ + 1) * (2 * Nat.sqrt D₁ + 1) := by rw [Finset.card_product, h1]
        _ ≤ (3 * Nat.sqrt D₁) * (3 * Nat.sqrt D₁) := by
            have hsq1 : 1 ≤ Nat.sqrt D₁ := Nat.le_sqrt.mpr (by simpa using hD₁)
            exact Nat.mul_le_mul (by omega) (by omega)
        _ = 9 * (Nat.sqrt D₁ * Nat.sqrt D₁) := by ring
        _ ≤ 9 * D₁ := Nat.mul_le_mul_left 9 (Nat.sqrt_le D₁)
    have hprod : OffQ.card ≤ 81 * D₁ ^ 2 := by
      calc OffQ.card ≤ (gDisk D₁ ×ˢ gDisk D₁).card := Finset.card_le_card hsub
        _ = (gDisk D₁).card * (gDisk D₁).card := Finset.card_product _ _
        _ ≤ (9 * D₁) * (9 * D₁) := Nat.mul_le_mul hdisk hdisk
        _ = 81 * D₁ ^ 2 := by ring
    exact_mod_cast hprod
  -- =========================================================================
  -- BOUND 1: Smoothing gap (`Sum1`)
  -- =========================================================================
  have hSum1 : (∑ _zz ∈ OffQ, 512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤
      (10 ^ 10 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
        ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsqrt_rel : (D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤ 2 * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) := by
      have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
      have hsq : ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ^ 2 ≤ (2 * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        rw [mul_div_assoc', div_le_iff₀ hD₀R]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((M₁ : ℝ) / (D₀ : ℝ)), Real.sqrt_nonneg ((D₁ : ℝ) * (M₁ : ℝ))]
    calc (OffQ.card : ℝ) * (512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))
        ≤ (81 * (D₁ : ℝ) ^ 2) * (512 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hOffQ_card (by positivity)
      _ = 41472 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * (D₁ : ℝ) * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := by ring
      _ ≤ 41472 * (4 ^ k : ℝ) * L_max * (η / δ_ang) * (D₁ : ℝ) * (2 * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_rel (by positivity)
      _ = (82944 * 1024 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
            ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) := by dsimp only [L_max]; ring
      _ ≤ (10 ^ 10 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
            ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) := by
          have hnn : 0 ≤ C_div1 ^ 3 * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
              ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) := by positivity
          nlinarith
  -- =========================================================================
  -- BOUND 3: Large-`E` continuous integral tail (`Sum3`)
  -- =========================================================================
  have hSum3 : (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
        (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum) ≤
      (10 ^ 8 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 2 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
        ((1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))) := by
    -- Group by `E ∈ Icc (E_star + 1) D₁`!
    have hpt3 : ∀ zz ∈ OffQ,
        (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
          (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum ≤
        ∑ E ∈ Finset.Icc (E_star + 1) D₁,
          if E ∣ (gCross zz.1 zz.2).natAbs then
            L_max * ((16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ))
          else 0 := by
      intro zz hzz
      have hΔle := hΔ_le_D1 zz hzz
      have hinv := (hL_spec zz hzz).2.2.2
      -- Every `Λ ∈ L_of zz` with `E_star < Λ.E` has `Λ.E ∣ |Δ|`, hence `Λ.E ∈ Icc (E_star + 1) D₁`!
      let Ls := (L_of zz).filter (fun Λ => decide (E_star < Λ.E))
      have hE_mem : ∀ Λ ∈ Ls, Λ.E ∈ Finset.Icc (E_star + 1) D₁ ∧ Λ.E ∣ (gCross zz.1 zz.2).natAbs := by
        intro Λ hΛ
        rcases List.mem_filter.mp hΛ with ⟨hΛL, hgt⟩
        have hgt' : E_star < Λ.E := of_decide_eq_true hgt
        have hEdvd : Λ.E ∣ (gCross zz.1 zz.2).natAbs := dvd_trans (dvd_mul_right _ _) (hinv Λ hΛL).2.2.2.1
        have hΔpos : 0 < (gCross zz.1 zz.2).natAbs := Int.natAbs_pos.mpr (hOffQ zz hzz).2.2.1
        have hEle : Λ.E ≤ D₁ := (Nat.le_of_dvd hΔpos hEdvd).trans hΔle
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, hEle⟩, hEdvd⟩
      have hgroup : (Ls.map fun Λ => (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum =
          ∑ E ∈ Finset.Icc (E_star + 1) D₁,
            ((Ls.filter (fun Λ => decide (Λ.E = E))).map fun _ =>
              (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ)).sum := by
        have haux : ∀ (M : List SignedShearedLat), (∀ Λ ∈ M, Λ.E ∈ Finset.Icc (E_star + 1) D₁) →
            (M.map fun Λ => (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum =
            ∑ E ∈ Finset.Icc (E_star + 1) D₁,
              ((M.filter (fun Λ => decide (Λ.E = E))).map fun _ =>
                (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ)).sum := by
          intro M hM
          induction M with
          | nil => simp
          | cons Λ rest ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            rw [ih (fun Λ' h' => hM Λ' (List.mem_cons_of_mem _ h'))]
            have hmem := hM Λ (List.mem_cons_self ..)
            have hadd : ∀ E ∈ Finset.Icc (E_star + 1) D₁,
                (((if decide (Λ.E = E) = true then Λ :: rest.filter (fun Λ' => decide (Λ'.E = E))
                   else rest.filter (fun Λ' => decide (Λ'.E = E))).map fun _ =>
                  (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ)).sum) =
                (if E = Λ.E then (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ) else 0) +
                ((rest.filter (fun Λ' => decide (Λ'.E = E))).map fun _ =>
                  (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ)).sum := by
              intro E _
              by_cases hEq : Λ.E = E
              · subst hEq; simp
              · have hne : E ≠ Λ.E := Ne.symm hEq
                simp [hEq, hne]
            rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq' _ Λ.E, if_pos hmem]
        exact haux Ls (fun Λ hΛ => (hE_mem Λ hΛ).1)
      rw [hgroup]
      refine Finset.sum_le_sum fun E _ => ?_
      by_cases hEdvd : E ∣ (gCross zz.1 zz.2).natAbs
      · rw [if_pos hEdvd, List.map_const', List.sum_replicate, nsmul_eq_mul]
        have hlen_le : ((Ls.filter (fun Λ => decide (Λ.E = E))).length : ℝ) ≤ L_max := by
          have h1 : (Ls.filter (fun Λ => decide (Λ.E = E))).length ≤ (L_of zz).length :=
            (List.length_filter_le _ _).trans (List.length_filter_le _ _)
          exact (by exact_mod_cast h1 : _ ≤ ((L_of zz).length : ℝ)).trans (hL_max_le zz hzz)
        exact mul_le_mul_of_nonneg_right hlen_le (by positivity)
      · rw [if_neg hEdvd]
        have hnil : Ls.filter (fun Λ => decide (Λ.E = E)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro Λ hΛ hdec
          have hEq : Λ.E = E := of_decide_eq_true hdec
          exact hEdvd (hEq ▸ (hE_mem Λ hΛ).2)
        rw [hnil]; simp
    calc (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
            (16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (Λ.E : ℝ)).sum)
        ≤ ∑ zz ∈ OffQ, ∑ E ∈ Finset.Icc (E_star + 1) D₁,
            if E ∣ (gCross zz.1 zz.2).natAbs then
              L_max * ((16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ))
            else 0 := Finset.sum_le_sum hpt3
      _ = ∑ E ∈ Finset.Icc (E_star + 1) D₁, ∑ zz ∈ OffQ,
            if E ∣ (gCross zz.1 zz.2).natAbs then
              L_max * ((16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ))
            else 0 := Finset.sum_comm
      _ ≤ ∑ E ∈ Finset.Icc (E_star + 1) D₁,
            (180 * (D₁ : ℝ) ^ 2 / (E : ℝ)) * (L_max * ((16 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E : ℝ))) := by
          refine Finset.sum_le_sum fun E hE_mem => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hE1 : 1 ≤ E := by have := (Finset.mem_Icc.mp hE_mem).1; omega
          have hsub : OffQ.filter (fun zz => E ∣ (gCross zz.1 zz.2).natAbs) ⊆
              (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
                gCross zz.1 zz.2 ≠ 0 ∧ E ∣ (gCross zz.1 zz.2).natAbs) := by
            intro zz hzz
            rcases Finset.mem_filter.mp hzz with ⟨hmem, hdvd⟩
            obtain ⟨hz1, hz2, hΔ, _, _⟩ := hOffQ zz hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz1, hz2⟩, hΔ, hdvd⟩
          have hcard := ((by exact_mod_cast Finset.card_le_card hsub : _ ≤ _) :
              ((OffQ.filter (fun zz => E ∣ (gCross zz.1 zz.2).natAbs)).card : ℝ) ≤ _).trans
              (card_gBox_gCross_dvd_le hD₀ hD₀₁ hD₁2 hE1)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2880 * L_max * (1 / δ_ang) * (D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) *
            ∑ E ∈ Finset.Icc (E_star + 1) D₁, (1 : ℝ) / (E : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ => by ring
      _ ≤ (2880 * L_max * (1 / δ_ang) * (D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * (2 / (E_star : ℝ)) := by
          have htail := (sum_inv_sq_tail_le (P := E_star) (N := D₁) hE_star).trans
            (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hEsR.le)
          exact mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (5760 * 1024 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 2 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
            ((1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))) := by
          dsimp only [L_max]; ring
      _ ≤ (10 ^ 8 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 2 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
            ((1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))) := by
          have hnn : 0 ≤ C_div1 ^ 3 * ((4 ^ k : ℝ) ^ 2 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
              ((1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))) := by positivity
          nlinarith
  -- =========================================================================
  -- BOUND 4: Large-`E` discrete sum tail (`Sum4`) via `E ∣ b₁, b₂, w` + `dual_freq_anisotropic_count_bound`!
  -- =========================================================================
  have hSum4 : (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
        ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum) ≤
      (10 ^ 9 * C_df * C_div1 ^ 4 * C_log) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
        (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
          (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
           ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by
    let E_cap : ℕ := min D₁ (min ⌊B⌋₊ (Nat.sqrt (3 * M₁)))
    let H_E (E : ℕ) : ℕ := ⌊B / (E : ℝ)⌋₊
    let R_E (E : ℕ) : ℕ := 3 * M₁ / (E ^ 2)
    let discSet (E : ℕ) : Finset ((GaussianInt × GaussianInt) × (ℤ × ℤ)) :=
      (((gDisk D₁ ×ˢ gDisk D₁).filter
          (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
        ((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
          (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
        (fun q => ∃ w' ∈ gDisk (R_E E), w' ≠ 0 ∧
          (w' * star q.1.2).im = -((4 ^ k * E : ℕ) : ℤ) * q.2.1 ^ 2 ∧
          (w' * star q.1.1).im = -((4 ^ k * E : ℕ) : ℤ) * q.2.2 ^ 2)
    -- Step 4a: For each `zz ∈ OffQ` and `Λ ∈ L_of zz` with `E_star < Λ.E`, bound `∑'_n s2PhiHi(Λ.pt n)` by fiber card in `discSet Λ.E`!
    have hlat_disc : ∀ zz ∈ OffQ, ∀ Λ ∈ L_of zz, E_star < Λ.E →
        (∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))) ≤
        if Λ.E ≤ E_cap then
          (((Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ) ×ˢ Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ)).filter
            (fun hh => (zz, hh) ∈ discSet Λ.E)).card : ℝ)
        else 0 := by
      intro zz hzz Λ hΛ hE_gt
      obtain ⟨hz1, hz2, hΔ, hdot, _⟩ := hOffQ zz hzz
      have hz1_hi := (mem_gBoxAll_iff.mp hz1).2.2.2
      have hz2_hi := (mem_gBoxAll_iff.mp hz2).2.2.2
      have hinv := (hL_spec zz hzz).2.2.2 Λ hΛ
      have hE_pos : 0 < Λ.E := Λ.hE
      have hER' : (0 : ℝ) < (Λ.E : ℝ) := by exact_mod_cast hE_pos
      have hE_dvd_Δ : Λ.E ∣ (gCross zz.1 zz.2).natAbs := dvd_trans (dvd_mul_right _ _) hinv.2.2.2.1
      have hE_le_D1 : Λ.E ≤ D₁ := (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hE_dvd_Δ).trans (hΔ_le_D1 zz hzz)
      obtain ⟨R, hR, _, hsupp_hi⟩ := s2Phi_compact_support (k := k) (δ_ang := δ_ang) hD₀ hD₀₁ hM₀_1 hM₀₁ hη hη8 hz1_hi hz2_hi hΔ
      rw [← Λ.tsum_indicator_eq (s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2) ⟨R, hR, hsupp_hi⟩]
      let N : ℕ := Nat.ceil R + 1
      let Box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hout : ∀ p : ℤ × ℤ, p ∉ Box →
          (if Λ.mem p.1 p.2 then s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) else 0) = 0 := fun p hp => by
        have h0 : s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) = 0 := by
          apply hsupp_hi; by_contra hnot; push Not at hnot; dsimp only at hnot
          have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by dsimp only [N]; push_cast; linarith)
          have h1 := abs_le.mp (hnot.1.trans hRN); have h2 := abs_le.mp (hnot.2.trans hRN)
          exact hp (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (show ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.1 : ℝ) by push_cast; exact h1.1), by exact_mod_cast h1.2⟩,
             Finset.mem_Icc.mpr ⟨by exact_mod_cast (show ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.2 : ℝ) by push_cast; exact h2.1), by exact_mod_cast h2.2⟩⟩)
        rw [h0, ite_self]
      rw [tsum_eq_sum hout]
      -- Every nonzero term `p ∈ Box` gives `b₁' = p.1 / E ≥ 1`, `b₂' = p.2 / E ≥ 1`, `w' = star w₀ ∈ gDisk (R_E E)`, AND forces `Λ.E ≤ E_cap`!
      have hpoint_prop : ∀ p ∈ Box, Λ.mem p.1 p.2 → s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 →
          Λ.E ≤ E_cap ∧ (zz, (p.2 / (Λ.E : ℤ), p.1 / (Λ.E : ℤ))) ∈ discSet Λ.E ∧
          (Λ.E : ℤ) ∣ p.1 ∧ (Λ.E : ℤ) ∣ p.2 := by
        intro p _ hmem hne
        obtain ⟨n, hn⟩ := (SignedShearedLat.mem_iff_exists_pt Λ p.1 p.2).mp hmem
        have hpt := hinv.2.2.2.2.2.2.2.2 n
        rw [hn] at hpt
        obtain ⟨hb1_pos, hb1_B, hb2_pos, hb2_B, hwn_3M1⟩ :=
          s2PhiHi_nonzero_bounds hD₀ hD₀₁ hM₀_1 hM₀₁ hη hη8 hz1_hi hz2_hi hΔ hne
        obtain ⟨hE1, hE2, hEre, hEim⟩ := hpt
        have hb1_eq : (Λ.E : ℤ) * (p.1 / (Λ.E : ℤ)) = p.1 := Int.mul_ediv_cancel' hE1
        have hb2_eq : (Λ.E : ℤ) * (p.2 / (Λ.E : ℤ)) = p.2 := Int.mul_ediv_cancel' hE2
        have hEZ_pos : (0 : ℤ) < (Λ.E : ℤ) := by exact_mod_cast hE_pos
        have hb1'_pos : 1 ≤ p.1 / (Λ.E : ℤ) := by
          have hp1Z : 0 < p.1 := by exact_mod_cast hb1_pos
          have : 0 < p.1 / (Λ.E : ℤ) := pos_of_mul_pos_right (hb1_eq.symm ▸ hp1Z) hEZ_pos.le
          omega
        have hb2'_pos : 1 ≤ p.2 / (Λ.E : ℤ) := by
          have hp2Z : 0 < p.2 := by exact_mod_cast hb2_pos
          have : 0 < p.2 / (Λ.E : ℤ) := pos_of_mul_pos_right (hb2_eq.symm ▸ hp2Z) hEZ_pos.le
          omega
        have hE_le_B : (Λ.E : ℝ) ≤ B := by
          have h1 : (Λ.E : ℤ) ≤ p.1 := by
            rw [← hb1_eq]; exact le_mul_of_one_le_right hEZ_pos.le hb1'_pos
          exact le_trans (by exact_mod_cast h1) hb1_B
        have hE_le_flB : Λ.E ≤ ⌊B⌋₊ := Nat.le_floor hE_le_B
        have h1_le_H : ((p.1 / (Λ.E : ℤ) : ℤ) : ℝ) ≤ B / (Λ.E : ℝ) := by
          rw [le_div_iff₀ hER']; have : ((p.1 / (Λ.E : ℤ) : ℤ) : ℝ) * (Λ.E : ℝ) = (p.1 : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) hb1_eq; push_cast at this; linarith
          linarith
        have h2_le_H : ((p.2 / (Λ.E : ℤ) : ℤ) : ℝ) ≤ B / (Λ.E : ℝ) := by
          rw [le_div_iff₀ hER']; have : ((p.2 / (Λ.E : ℤ) : ℤ) : ℝ) * (Λ.E : ℝ) = (p.2 : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) hb2_eq; push_cast at this; linarith
          linarith
        have hmem_Icc : ∀ x : ℤ, 1 ≤ x → (x : ℝ) ≤ B / (Λ.E : ℝ) → x ∈ Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ) := by
          intro x hx1 hxB
          have hxN : x.natAbs ≤ H_E Λ.E := Nat.le_floor (by
            have h1 : (x.natAbs : ℝ) = (x : ℝ) := by
              rw [← Int.cast_natCast x.natAbs, Int.natAbs_of_nonneg (by omega)]
            exact h1.le.trans hxB)
          rw [Finset.mem_Icc]; have : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (by omega)
          omega
        -- Construct `w₀ = wMapInt / E` and `w' = star w₀`!
        have hEΔ_dvd_re : ((Λ.E : ℤ) * gCross zz.1 zz.2) ∣ (4 ^ k : ℤ) * (p.2 ^ 2 * zz.1.re - p.1 ^ 2 * zz.2.re) := by
          have h1 : ((Λ.E : ℤ) * gCross zz.1 zz.2) ∣ ((Λ.E * (gCross zz.1 zz.2).natAbs : ℕ) : ℤ) := by
            rw [Nat.cast_mul]; exact mul_dvd_mul_left _ (Int.dvd_natAbs.mpr (dvd_refl _))
          exact dvd_trans h1 hEre
        have hEΔ_dvd_im : ((Λ.E : ℤ) * gCross zz.1 zz.2) ∣ (4 ^ k : ℤ) * (p.1 ^ 2 * zz.2.im - p.2 ^ 2 * zz.1.im) := by
          have h1 : ((Λ.E : ℤ) * gCross zz.1 zz.2) ∣ ((Λ.E * (gCross zz.1 zz.2).natAbs : ℕ) : ℤ) := by
            rw [Nat.cast_mul]; exact mul_dvd_mul_left _ (Int.dvd_natAbs.mpr (dvd_refl _))
          exact dvd_trans h1 hEim
        let w₀ : GaussianInt :=
          ⟨((4 ^ k : ℤ) * (p.2 ^ 2 * zz.1.re - p.1 ^ 2 * zz.2.re)) / ((Λ.E : ℤ) * gCross zz.1 zz.2),
           ((4 ^ k : ℤ) * (p.1 ^ 2 * zz.2.im - p.2 ^ 2 * zz.1.im)) / ((Λ.E : ℤ) * gCross zz.1 zz.2)⟩
        have hw0_re : (Λ.E : ℤ) * gCross zz.1 zz.2 * w₀.re = (4 ^ k : ℤ) * (p.2 ^ 2 * zz.1.re - p.1 ^ 2 * zz.2.re) :=
          Int.mul_ediv_cancel' hEΔ_dvd_re
        have hw0_im : (Λ.E : ℤ) * gCross zz.1 zz.2 * w₀.im = (4 ^ k : ℤ) * (p.1 ^ 2 * zz.2.im - p.2 ^ 2 * zz.1.im) :=
          Int.mul_ediv_cancel' hEΔ_dvd_im
        have hEΔ_ne : (Λ.E : ℤ) * gCross zz.1 zz.2 ≠ 0 := mul_ne_zero (by exact_mod_cast hE_pos.ne') hΔ
        have hw0_z1 : (w₀ * zz.1).im = ((4 ^ k * Λ.E : ℕ) : ℤ) * (p.1 / (Λ.E : ℤ)) ^ 2 := by
          apply Int.eq_of_mul_eq_mul_left hEΔ_ne
          rw [gmul_im, Nat.cast_mul]; push_cast; unfold gCross at hw0_re hw0_im ⊢
          have hp1_sq : (Λ.E : ℤ) ^ 2 * (p.1 / (Λ.E : ℤ)) ^ 2 = p.1 ^ 2 := by
            rw [← mul_pow, hb1_eq]
          linear_combination zz.1.im * hw0_re + zz.1.re * hw0_im -
            (4 ^ k : ℤ) * (zz.1.re * zz.2.im - zz.1.im * zz.2.re) * hp1_sq
        have hw0_z2 : (w₀ * zz.2).im = ((4 ^ k * Λ.E : ℕ) : ℤ) * (p.2 / (Λ.E : ℤ)) ^ 2 := by
          apply Int.eq_of_mul_eq_mul_left hEΔ_ne
          rw [gmul_im, Nat.cast_mul]; push_cast; unfold gCross at hw0_re hw0_im ⊢
          have hp2_sq : (Λ.E : ℤ) ^ 2 * (p.2 / (Λ.E : ℤ)) ^ 2 = p.2 ^ 2 := by
            rw [← mul_pow, hb2_eq]
          linear_combination zz.2.im * hw0_re + zz.2.re * hw0_im -
            (4 ^ k : ℤ) * (zz.1.re * zz.2.im - zz.1.im * zz.2.re) * hp2_sq
        have hw0_ne0 : w₀ ≠ 0 := by
          intro h0; have hz : (w₀ * zz.1).im = 0 := by rw [h0, zero_mul]; rfl
          rw [hw0_z1] at hz
          have : (0 : ℤ) < ((4 ^ k * Λ.E : ℕ) : ℤ) * (p.1 / (Λ.E : ℤ)) ^ 2 := by positivity
          omega
        have hw0_norm_pos : 1 ≤ w₀.norm := by
          have hnn := gnorm_nonneg w₀
          have hne0 : w₀.norm ≠ 0 := fun h0 => hw0_ne0 (by
            rw [gnorm_eq] at h0
            have hre0 : w₀.re = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w₀.re, sq_nonneg w₀.im])
            have him0 : w₀.im = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w₀.re, sq_nonneg w₀.im])
            exact Zsqrtd.ext hre0 him0)
          omega
        -- `E^2 * w₀.norm = wMap.norm ≤ 3 * M₁`, so `E^2 ≤ 3 * M₁` AND `w₀.norm ≤ R_E Λ.E`!
        have hE2_w0 : ((Λ.E : ℝ) ^ 2) * (w₀.norm : ℝ) ≤ 3 * (M₁ : ℝ) := by
          have hreR : (Λ.E : ℝ) * (w₀.re : ℝ) = (wMap k zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ))).1 := by
            unfold wMap; dsimp only
            have hΔR : (gCross zz.1 zz.2 : ℝ) ≠ 0 := by exact_mod_cast hΔ
            have h1 : (Λ.E : ℝ) * (gCross zz.1 zz.2 : ℝ) * (w₀.re : ℝ) =
                (4 ^ k : ℝ) * ((p.2 : ℝ) ^ 2 * (zz.1.re : ℝ) - (p.1 : ℝ) ^ 2 * (zz.2.re : ℝ)) := by exact_mod_cast hw0_re
            field_simp [hΔR]; linarith
          have himR : (Λ.E : ℝ) * (w₀.im : ℝ) = (wMap k zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ))).2 := by
            unfold wMap; dsimp only
            have hΔR : (gCross zz.1 zz.2 : ℝ) ≠ 0 := by exact_mod_cast hΔ
            have h1 : (Λ.E : ℝ) * (gCross zz.1 zz.2 : ℝ) * (w₀.im : ℝ) =
                (4 ^ k : ℝ) * ((p.1 : ℝ) ^ 2 * (zz.2.im : ℝ) - (p.2 : ℝ) ^ 2 * (zz.1.im : ℝ)) := by exact_mod_cast hw0_im
            field_simp [hΔR]; linarith
          have heq : (Λ.E : ℝ) ^ 2 * (w₀.norm : ℝ) =
              (wMap k zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ))).1 ^ 2 + (wMap k zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ))).2 ^ 2 := by
            rw [← hreR, ← himR, gnorm_eq]; push_cast; ring
          rw [heq]; exact hwn_3M1
        have hE2_w0Z : (Λ.E ^ 2 : ℕ) * w₀.norm.toNat ≤ 3 * M₁ := by
          have h1 : ((Λ.E ^ 2 : ℕ) : ℝ) * (w₀.norm.toNat : ℝ) ≤ (3 * M₁ : ℕ) := by
            have hcast : (w₀.norm.toNat : ℝ) = (w₀.norm : ℝ) := by
              have : (w₀.norm.toNat : ℤ) = w₀.norm := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            rw [hcast]; push_cast; exact hE2_w0
          exact_mod_cast h1
        have hE_le_sqrt : Λ.E ≤ Nat.sqrt (3 * M₁) := by
          refine Nat.le_sqrt.mpr ?_
          have h1 : 1 ≤ w₀.norm.toNat := by omega
          have h2 : Λ.E * Λ.E ≤ Λ.E ^ 2 * w₀.norm.toNat := by rw [sq]; exact Nat.le_mul_of_pos_right _ h1
          exact h2.trans hE2_w0Z
        have hw0_le_RE : w₀.norm ≤ (R_E Λ.E : ℤ) := by
          have hN : w₀.norm.toNat ≤ R_E Λ.E :=
            (Nat.le_div_iff_mul_le (pow_pos hE_pos 2)).mpr (by rw [mul_comm]; exact hE2_w0Z)
          have : (w₀.norm.toNat : ℤ) = w₀.norm := Int.toNat_of_nonneg (by omega)
          rw [← this]; exact_mod_cast hN
        have hE_cap_ok : Λ.E ≤ E_cap := le_min hE_le_D1 (le_min hE_le_flB hE_le_sqrt)
        refine ⟨hE_cap_ok, ?_, hE1, hE2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨mem_gDisk_of_norm_le hz1_hi, mem_gDisk_of_norm_le hz2_hi⟩, hΔ, hdot⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hmem_Icc _ hb2'_pos h2_le_H, hmem_Icc _ hb1'_pos h1_le_H⟩,
            Or.inl (show p.2 / (Λ.E : ℤ) ≠ 0 by omega)⟩⟩,
          star w₀, ?_, ?_, ?_, ?_⟩
        · refine mem_gDisk_of_norm_le ?_
          have hsn : (star w₀).norm = w₀.norm := by rw [gnorm_eq, gnorm_eq]; change w₀.re ^ 2 + (-w₀.im) ^ 2 = _; ring
          rwa [hsn]
        · intro h0; apply hw0_ne0; have := congrArg star h0; simpa using this
        · have h1 : (star w₀ * star zz.2).im = -(w₀ * zz.2).im := by
            rw [gmul_im, gmul_im]; change w₀.re * (-zz.2.im) + (-w₀.im) * zz.2.re = _; ring
          rw [h1, hw0_z2]; ring
        · have h1 : (star w₀ * star zz.1).im = -(w₀ * zz.1).im := by
            rw [gmul_im, gmul_im]; change w₀.re * (-zz.1.im) + (-w₀.im) * zz.1.re = _; ring
          rw [h1, hw0_z1]; ring
      by_cases hcap : Λ.E ≤ E_cap
      · rw [if_pos hcap]
        have hle_ind : (∑ p ∈ Box, if Λ.mem p.1 p.2 then s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) else 0) ≤
            ((Box.filter (fun p => Λ.mem p.1 p.2 ∧ s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0)).card : ℝ) := by
          -- Rewrite card as sum of indicators
          have hcard : ((Box.filter (fun p => Λ.mem p.1 p.2 ∧ s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0)).card : ℝ) =
              ∑ p ∈ Box, if Λ.mem p.1 p.2 ∧ s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hcard]
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases h1 : Λ.mem p.1 p.2
          · by_cases h2 : s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) = 0
            · simp [h1, h2]
            · rw [if_pos h1, if_pos ⟨h1, h2⟩]; exact s2PhiHi_le_one hη hη8 zz.1 zz.2 _
          · simp [h1]
        have hinj : (Box.filter (fun p => Λ.mem p.1 p.2 ∧ s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0)).card ≤
            ((Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ) ×ˢ Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet Λ.E)).card := by
          refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (p.2 / (Λ.E : ℤ), p.1 / (Λ.E : ℤ))) ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpB, hmem, hne⟩
            obtain ⟨_, hdisc, _, _⟩ := hpoint_prop p hpB hmem hne
            have hhh := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hdisc).1).2).1
            exact Finset.mem_filter.mpr ⟨hhh, hdisc⟩
          · intro p hp q hq heq
            rcases Finset.mem_filter.mp hp with ⟨hpB, hpm, hpne⟩
            rcases Finset.mem_filter.mp hq with ⟨hqB, hqm, hqne⟩
            obtain ⟨_, _, hp1, hp2⟩ := hpoint_prop p hpB hpm hpne
            obtain ⟨_, _, hq1, hq2⟩ := hpoint_prop q hqB hqm hqne
            have he1 : p.1 / (Λ.E : ℤ) = q.1 / (Λ.E : ℤ) := congrArg Prod.snd heq
            have he2 : p.2 / (Λ.E : ℤ) = q.2 / (Λ.E : ℤ) := congrArg Prod.fst heq
            exact Prod.ext
              (by rw [← Int.mul_ediv_cancel' hp1, ← Int.mul_ediv_cancel' hq1, he1])
              (by rw [← Int.mul_ediv_cancel' hp2, ← Int.mul_ediv_cancel' hq2, he2])
        exact hle_ind.trans (by exact_mod_cast hinj)
      · rw [if_neg hcap]
        refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
        split_ifs with hmem
        · by_contra hne; exact hcap (hpoint_prop p hp hmem hne).1
        · rfl
    -- Step 4b: Group over `E ∈ Icc (E_star + 1) E_cap` and apply `dual_freq_anisotropic_count_bound`!
    have hpt4 : ∀ zz ∈ OffQ,
        (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
          ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum ≤
        ∑ E ∈ Finset.Icc (E_star + 1) E_cap,
          L_max * (((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
            (fun hh => (zz, hh) ∈ discSet E)).card : ℝ) := by
      intro zz hzz
      let Ls := (L_of zz).filter (fun Λ => decide (E_star < Λ.E))
      have h1 : (Ls.map fun Λ => ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum ≤
          (Ls.map fun Λ => if Λ.E ≤ E_cap then
            (((Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ) ×ˢ Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet Λ.E)).card : ℝ) else 0).sum := by
        have haux : ∀ (M : List SignedShearedLat) (f g : SignedShearedLat → ℝ),
            (∀ Λ ∈ M, f Λ ≤ g Λ) → (M.map f).sum ≤ (M.map g).sum := fun M f g hfg => by
          induction M with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith [hfg a (List.mem_cons_self ..), ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
        refine haux Ls _ _ fun Λ hΛ => ?_
        rcases List.mem_filter.mp hΛ with ⟨hΛL, hgt⟩
        exact hlat_disc zz hzz Λ hΛL (of_decide_eq_true hgt)
      have h2 : (Ls.map fun Λ => if Λ.E ≤ E_cap then
            (((Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ) ×ˢ Finset.Icc (-(H_E Λ.E : ℤ)) (H_E Λ.E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet Λ.E)).card : ℝ) else 0).sum ≤
          ∑ E ∈ Finset.Icc (E_star + 1) E_cap,
            L_max * (((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet E)).card : ℝ) := by
        have haux_gen : ∀ (f : ℕ → ℝ) (M : List SignedShearedLat), (∀ Λ ∈ M, E_star < Λ.E) →
            (M.map fun Λ => if Λ.E ≤ E_cap then f Λ.E else 0).sum =
            ∑ E ∈ Finset.Icc (E_star + 1) E_cap,
              ((M.filter (fun Λ => decide (Λ.E = E))).length : ℝ) * f E := by
          intro f M hM
          induction M with
          | nil => simp
          | cons Λ rest ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            rw [ih fun Λ' h' => hM Λ' (List.mem_cons_of_mem _ h')]
            have hgt := hM Λ (List.mem_cons_self ..)
            have hadd : ∀ E ∈ Finset.Icc (E_star + 1) E_cap,
                (((if decide (Λ.E = E) = true then Λ :: rest.filter (fun Λ' => decide (Λ'.E = E))
                   else rest.filter (fun Λ' => decide (Λ'.E = E))).length : ℝ) * f E) =
                (if E = Λ.E then f Λ.E else 0) +
                ((rest.filter (fun Λ' => decide (Λ'.E = E))).length : ℝ) * f E := by
              intro E _
              by_cases hEq : Λ.E = E
              · subst hEq; simp; ring
              · have hne : E ≠ Λ.E := Ne.symm hEq
                simp [hEq, hne]
            rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq' _ Λ.E]
            by_cases hle : Λ.E ≤ E_cap
            · rw [if_pos hle, if_pos (Finset.mem_Icc.mpr ⟨by omega, hle⟩)]
            · rw [if_neg hle, if_neg (fun h => hle (Finset.mem_Icc.mp h).2)]
        rw [haux_gen (fun E => (((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
          (fun hh => (zz, hh) ∈ discSet E)).card : ℝ)) Ls (fun Λ hΛ => of_decide_eq_true (List.mem_filter.mp hΛ).2)]
        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hlen : (Ls.filter (fun Λ => decide (Λ.E = E))).length ≤ (L_of zz).length :=
          (List.length_filter_le _ _).trans (List.length_filter_le _ _)
        exact (by exact_mod_cast hlen : _ ≤ ((L_of zz).length : ℝ)).trans (hL_max_le zz hzz)
      exact h1.trans h2
    calc (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (E_star < Λ.E))).map fun Λ =>
            ∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
              ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ))).sum)
        ≤ ∑ zz ∈ OffQ, ∑ E ∈ Finset.Icc (E_star + 1) E_cap,
            L_max * (((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet E)).card : ℝ) := Finset.sum_le_sum hpt4
      _ = ∑ E ∈ Finset.Icc (E_star + 1) E_cap, L_max *
            (∑ zz ∈ OffQ, (((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet E)).card : ℝ)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ => by rw [← Finset.mul_sum]
      _ ≤ ∑ E ∈ Finset.Icc (E_star + 1) E_cap, L_max * ((discSet E).card : ℝ) := by
          refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hfib : (∑ zz ∈ OffQ, ((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
              (fun hh => (zz, hh) ∈ discSet E)).card) ≤ (discSet E).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) ?_ ?_
            · intro x hx; exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
            · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
              cases heq; rfl
          exact_mod_cast hfib
      _ ≤ ∑ E ∈ Finset.Icc (E_star + 1) E_cap, L_max *
            (C_df * ((4 ^ k * E).divisors.card : ℝ) * (H_E E : ℝ) ^ (2 + ε) *
              ((D₁ : ℝ) * (Real.log ((R_E E : ℝ) + 2) + 1) + (R_E E : ℝ))) := by
          refine Finset.sum_le_sum fun E hE_mem => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hE1 : 1 ≤ E := by have := (Finset.mem_Icc.mp hE_mem).1; omega
          have hE_cap := (Finset.mem_Icc.mp hE_mem).2
          have hE_flB : E ≤ ⌊B⌋₊ := (le_trans hE_cap (min_le_right _ _)).trans (min_le_left _ _)
          have hE_sqrt : E ≤ Nat.sqrt (3 * M₁) := (le_trans hE_cap (min_le_right _ _)).trans (min_le_right _ _)
          have hHE1 : 1 ≤ H_E E := by
            refine Nat.le_floor ?_
            rw [Nat.cast_one, le_div_iff₀ (by exact_mod_cast hE1), one_mul]
            exact (by exact_mod_cast hE_flB : (E : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le hB_pos.le)
          have hRE1 : 1 ≤ R_E E := by
            refine (Nat.le_div_iff_mul_le (pow_pos hE1 2)).mpr ?_
            rw [one_mul, sq]; exact Nat.le_sqrt.mp hE_sqrt
          have hcard_eq : ((discSet E).card : ℝ) =
              ((letI := Classical.propDecidable;
                ((((gDisk D₁ ×ˢ gDisk D₁).filter
                    (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
                  ((Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ) ×ˢ Finset.Icc (-(H_E E : ℤ)) (H_E E : ℤ)).filter
                    (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
                  (fun q => ∃ w' ∈ gDisk (R_E E), w' ≠ 0 ∧
                    (w' * star q.1.2).im = -((4 ^ k * E : ℕ) : ℤ) * q.2.1 ^ 2 ∧
                    (w' * star q.1.1).im = -((4 ^ k * E : ℕ) : ℤ) * q.2.2 ^ 2)).card) : ℝ) := by
            apply congrArg (Nat.cast (R := ℝ))
            apply congrArg Finset.card
            ext q; simp only [discSet, Finset.mem_filter, Finset.mem_product]
          rw [hcard_eq]
          exact hdf D₁ (H_E E) (R_E E) (4 ^ k * E) hD₁ hHE1 hRE1 (Nat.mul_pos (pow_pos (by norm_num) k) hE1)
      _ ≤ ∑ E ∈ Finset.Icc (E_star + 1) E_cap,
            (10 ^ 5 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε)) *
              ((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * ((1 : ℝ) / (E : ℝ) ^ 2) +
               (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * ((1 : ℝ) / (E : ℝ) ^ 4)) := by
          refine Finset.sum_le_sum fun E hE_mem => ?_
          have hE1 : 1 ≤ E := by have := (Finset.mem_Icc.mp hE_mem).1; omega
          have hE_D1 : E ≤ D₁ := (Finset.mem_Icc.mp hE_mem).2.trans (min_le_left _ _)
          have hER' : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE1
          have htau_E : ((4 ^ k * E).divisors.card : ℝ) ≤ C_div1 * (4 ^ k : ℝ) * T_div := by
            have h1 := htau_bd (4 ^ k * E) (Nat.mul_pos (pow_pos (by norm_num) k) hE1)
            have h2 : ((4 ^ k * E : ℕ) : ℝ) ^ (ε / 4) ≤ (4 ^ k : ℝ) * (D₁ : ℝ) ^ (ε / 4) := by
              rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
              push_cast
              refine mul_le_mul ?_ (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hE_D1) (by positivity))
                (by positivity) (by positivity)
              calc (4 ^ k : ℝ) ^ (ε / 4) ≤ (4 ^ k : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le h4k_ge1 (by linarith)
                _ = (4 ^ k : ℝ) := Real.rpow_one _
            have h3 : (D₁ : ℝ) ^ (ε / 4) ≤ T_div := Real.rpow_le_rpow_of_exponent_le hD₁_ge1 (by linarith)
            calc ((4 ^ k * E).divisors.card : ℝ) ≤ C_div1 * ((4 ^ k * E : ℕ) : ℝ) ^ (ε / 4) := h1
              _ ≤ C_div1 * ((4 ^ k : ℝ) * T_div) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
              _ = C_div1 * (4 ^ k : ℝ) * T_div := by ring
          have hHE_le : (H_E E : ℝ) ≤ B / (E : ℝ) := Nat.floor_le (by positivity)
          have hHE_pow : (H_E E : ℝ) ^ (2 + ε) ≤ 8 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) *
              (Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E : ℝ) ^ 2) := by
            have hB_le : B ≤ 2 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ((1 : ℝ) / 4) := by
              dsimp only [B]; rw [mul_comm (M₁ : ℝ)]
              exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
            have hBe : (B / (E : ℝ)) ^ ε ≤ 2 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) := by
              calc (B / (E : ℝ)) ^ ε ≤ B ^ ε :=
                    Real.rpow_le_rpow (by positivity) (div_le_self hB_pos.le (by exact_mod_cast hE1)) hε.le
                _ ≤ (2 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ ε := Real.rpow_le_rpow hB_pos.le hB_le hε.le
                _ = (2 : ℝ) ^ ε * (((D₁ : ℝ) * (M₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ ε :=
                    Real.mul_rpow (by norm_num) (by positivity)
                _ ≤ 2 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) := by
                    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
                    · calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                        _ = 2 := Real.rpow_one _
                    · rw [← Real.rpow_mul (by positivity)]
                      exact Real.rpow_le_rpow_of_exponent_le hDM_ge1 (by linarith)
            have hB2_le : (B / (E : ℝ)) ^ 2 ≤ 4 * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E : ℝ) ^ 2 := by
              rw [div_pow, hB_sq, mul_comm (M₁ : ℝ)]
              exact div_le_div_of_nonneg_right (div_le_self (by positivity) h4k_ge1) (by positivity)
            calc (H_E E : ℝ) ^ (2 + ε) ≤ (B / (E : ℝ)) ^ (2 + ε) :=
                  Real.rpow_le_rpow (by positivity) hHE_le (by positivity)
              _ = (B / (E : ℝ)) ^ (2 : ℝ) * (B / (E : ℝ)) ^ ε := Real.rpow_add (by positivity) 2 ε
              _ = (B / (E : ℝ)) ^ 2 * (B / (E : ℝ)) ^ ε := by rw [Real.rpow_two]
              _ ≤ (4 * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E : ℝ) ^ 2) * (2 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2)) :=
                  mul_le_mul hB2_le hBe (by positivity) (by positivity)
              _ = 8 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) * (Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E : ℝ) ^ 2) := by ring
          have hRE_le : (R_E E : ℝ) ≤ 3 * (M₁ : ℝ) / (E : ℝ) ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast (Nat.div_mul_le_self (3 * M₁) (E ^ 2))
          have hlog_RE : Real.log ((R_E E : ℝ) + 2) + 1 ≤ C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) := by
            have h1 := log_add_two_le_rpow (ε := ε / 4) (by positivity) (by positivity : (0 : ℝ) ≤ (R_E E : ℝ))
            have h2 : (R_E E : ℝ) + 2 ≤ (5 : ℝ) * ((D₁ : ℝ) * (M₁ : ℝ)) := by
              have hE2_ge1 : (1 : ℝ) ≤ (E : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hE1)
              have h3M : (R_E E : ℝ) ≤ 3 * (M₁ : ℝ) := hRE_le.trans (div_le_self (by positivity) hE2_ge1)
              have hM1_DM : (M₁ : ℝ) ≤ (D₁ : ℝ) * (M₁ : ℝ) := le_mul_of_one_le_left hM₁R.le hD₁_ge1
              linarith
            have h3 : ((R_E E : ℝ) + 2) ^ (ε / 4) ≤ (5 : ℝ) ^ (ε / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity)]
              exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
            have h5_le : (5 : ℝ) ^ (ε / 4) ≤ (10 ^ 9 + 3 : ℝ) ^ (ε / 4) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
            calc Real.log ((R_E E : ℝ) + 2) + 1 ≤ (1 / (ε / 4) + 1) * ((R_E E : ℝ) + 2) ^ (ε / 4) := h1
              _ ≤ (1 / (ε / 4) + 1) * ((10 ^ 9 + 3 : ℝ) ^ (ε / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4)) :=
                  mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h5_le (by positivity))) (by positivity)
              _ = C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) := by dsimp only [C_log]; ring
          have hClog_ge1 : (1 : ℝ) ≤ C_log := by
            dsimp only [C_log]
            have h1 : (1 : ℝ) ≤ 1 / (ε / 4) + 1 := by linarith [show 0 < 1 / (ε / 4) by positivity]
            have h2 : (1 : ℝ) ≤ (10 ^ 9 + 3 : ℝ) ^ (ε / 4) := Real.one_le_rpow (by norm_num) (by positivity)
            exact one_le_mul_of_one_le_of_one_le h1 h2
          have hbracket : (D₁ : ℝ) * (Real.log ((R_E E : ℝ) + 2) + 1) + (R_E E : ℝ) ≤
              3 * C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * ((D₁ : ℝ) + (M₁ : ℝ) / (E : ℝ) ^ 2) := by
            have hDM_e4 : (1 : ℝ) ≤ ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) := Real.one_le_rpow hDM_ge1 (by positivity)
            have hp1 : (D₁ : ℝ) * (Real.log ((R_E E : ℝ) + 2) + 1) ≤
                C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * (D₁ : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hlog_RE hD₁R.le
              linarith
            have hp2 : (R_E E : ℝ) ≤ 3 * C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * ((M₁ : ℝ) / (E : ℝ) ^ 2) := by
              have h3 : (1 : ℝ) ≤ C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) := one_le_mul_of_one_le_of_one_le hClog_ge1 hDM_e4
              have hnnM : 0 ≤ 3 * ((M₁ : ℝ) / (E : ℝ) ^ 2) := by positivity
              have hmul := mul_le_mul_of_nonneg_right h3 hnnM
              have h1 : 3 * (M₁ : ℝ) / (E : ℝ) ^ 2 = 1 * (3 * ((M₁ : ℝ) / (E : ℝ) ^ 2)) := by ring
              have h2 : 3 * C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * ((M₁ : ℝ) / (E : ℝ) ^ 2) =
                  (C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4)) * (3 * ((M₁ : ℝ) / (E : ℝ) ^ 2)) := by ring
              linarith [hRE_le, hmul, h1, h2]
            have hnnD : 0 ≤ C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * (D₁ : ℝ) := by positivity
            have hrew : 3 * C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * ((D₁ : ℝ) + (M₁ : ℝ) / (E : ℝ) ^ 2) =
                3 * (C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * (D₁ : ℝ)) +
                3 * C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * ((M₁ : ℝ) / (E : ℝ) ^ 2) := by ring
            linarith
          have hDM_combine : ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) ≤
              ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε := by
            rw [← Real.rpow_add (by positivity)]
            exact Real.rpow_le_rpow_of_exponent_le hDM_ge1 (by linarith)
          have hlogRE_nn : 0 ≤ Real.log ((R_E E : ℝ) + 2) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (R_E E)])
          calc L_max * (C_df * ((4 ^ k * E).divisors.card : ℝ) * (H_E E : ℝ) ^ (2 + ε) *
                ((D₁ : ℝ) * (Real.log ((R_E E : ℝ) + 2) + 1) + (R_E E : ℝ)))
              ≤ L_max * (C_df * (C_div1 * (4 ^ k : ℝ) * T_div) *
                  (8 * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) * (Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E : ℝ) ^ 2)) *
                  (3 * C_log * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4) * ((D₁ : ℝ) + (M₁ : ℝ) / (E : ℝ) ^ 2))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine mul_le_mul ?_ hbracket (by positivity) (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_left htau_E hCdf_pos.le) hHE_pow (by positivity) (by positivity)
            _ = (24 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div *
                  (((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 2) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (ε / 4))) *
                  ((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * ((1 : ℝ) / (E : ℝ) ^ 2) +
                   (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * ((1 : ℝ) / (E : ℝ) ^ 4)) := by ring
            _ ≤ (10 ^ 5 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε)) *
                  ((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * ((1 : ℝ) / (E : ℝ) ^ 2) +
                   (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * ((1 : ℝ) / (E : ℝ) ^ 4)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have h1 := mul_le_mul_of_nonneg_left hDM_combine
                  (show 0 ≤ 24 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div by positivity)
                have hnn : 0 ≤ C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε := by positivity
                have hmul := mul_le_mul_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 10 ^ 5) hnn
                have hL : 24 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε =
                    24 * (C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) := by ring
                have hR : 10 ^ 5 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε =
                    10 ^ 5 * (C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) := by ring
                linarith
      _ ≤ (10 ^ 9 * C_df * C_div1 ^ 4 * C_log) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
            (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
              (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
               ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have ht2 : (∑ E ∈ Finset.Icc (E_star + 1) E_cap, (1 : ℝ) / (E : ℝ) ^ 2) ≤ 2 / (E_star : ℝ) :=
            (sum_inv_sq_tail_le (P := E_star) (N := E_cap) hE_star).trans
              (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hEsR.le)
          have ht4 : (∑ E ∈ Finset.Icc (E_star + 1) E_cap, (1 : ℝ) / (E : ℝ) ^ 4) ≤ 2 / (E_star : ℝ) ^ 3 :=
            sum_inv_pow4_tail_le hE_star
          have hsum_le : (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * (∑ E ∈ Finset.Icc (E_star + 1) E_cap, (1 : ℝ) / (E : ℝ) ^ 2) +
              (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * (∑ E ∈ Finset.Icc (E_star + 1) E_cap, (1 : ℝ) / (E : ℝ) ^ 4) ≤
              2 * (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                   ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by
            have h1 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) by positivity)
            have h2 := mul_le_mul_of_nonneg_left ht4 (show 0 ≤ (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) by positivity)
            have hrew : (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * (2 / (E_star : ℝ)) +
                (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) * (2 / (E_star : ℝ) ^ 3) =
                2 * (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                     ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by ring
            linarith
          calc _ ≤ (10 ^ 5 * C_df * C_div1 * C_log * L_max * (4 ^ k : ℝ) * T_div * (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε)) *
                (2 * (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                      ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (2 * 10 ^ 5 * 1024 * C_df * C_div1 ^ 4 * C_log) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
                  (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
                    (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                     ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by
                dsimp only [L_max]; ring
            _ ≤ _ := by
                have hnn : 0 ≤ C_df * C_div1 ^ 4 * C_log * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
                    (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
                      (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                       ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by positivity
                have hmul := mul_le_mul_of_nonneg_right (by norm_num : (2 * 10 ^ 5 * 1024 : ℝ) ≤ 10 ^ 9) hnn
                have hL : (2 * 10 ^ 5 * 1024 * C_df * C_div1 ^ 4 * C_log) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
                    (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
                      (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                       ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) =
                    (2 * 10 ^ 5 * 1024 : ℝ) * (C_df * C_div1 ^ 4 * C_log * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
                    (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
                      (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                       ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))) := by ring
                have hR : (10 ^ 9 * C_df * C_div1 ^ 4 * C_log) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
                    (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
                      (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                       ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) =
                    (10 ^ 9 : ℝ) * (C_df * C_div1 ^ 4 * C_log * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
                    (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
                      (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
                       ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))) := by ring
                rw [hL, hR]; exact hmul
  -- =========================================================================
  -- BOUND 2: Small-`E` Poisson dual sum (`Sum2`) via `s2_small_E_poisson_dual_sum_bound`!
  -- =========================================================================
  have hCdiv_ge1 : (1 : ℝ) ≤ C_div1 := le_max_right _ _
  have hSum2 := s2_small_E_poisson_dual_sum_bound hε hε_le hCf8_pos hCdf_pos hCdiv_ge1 hdecay hdf htau_bd
    hD₀ hD₀₁ hD₁2 hM₀_1 hM₀₁ hM₁2 hQ hE_star hδ hδ4 hη hη4 OffQ
    (fun zz hzz => by obtain ⟨h1, h2, h3, h4, _⟩ := hOffQ zz hzz; exact ⟨h1, h2, h3, h4⟩)
    L_of hL_max_le (fun zz hzz => (hL_spec zz hzz).2.2.2)
  -- =========================================================================
  -- FINAL ASSEMBLY: Combine `hSum1`, `hSum2`, `hSum3`, `hSum4`!
  -- =========================================================================
  have hClog_ge1 : (1 : ℝ) ≤ C_log := by
    dsimp only [C_log]
    have h1 : (1 : ℝ) ≤ 1 / (ε / 4) + 1 := by linarith [show 0 < 1 / (ε / 4) by positivity]
    have h2 : (1 : ℝ) ≤ (10 ^ 9 + 3 : ℝ) ^ (ε / 4) := Real.one_le_rpow (by norm_num) (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hpow_le : ∀ (a b c : ℕ), a ≤ 16 → b ≤ 12 → c ≤ 7 →
      (4 ^ k : ℝ) ^ a * (Q_bad : ℝ) ^ b * T_div ^ c ≤ (4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7 :=
    fun a b c ha hb hc =>
      mul_le_mul (mul_le_mul (pow_le_pow_right₀ h4k_ge1 ha) (pow_le_pow_right₀ hQ_ge1 hb) (by positivity) (by positivity))
        (pow_le_pow_right₀ hTdiv_ge1 hc) (by positivity) (by positivity)
  have hconst_le : ∀ (A : ℝ) (p1 p2 : ℕ), A ≤ 10 ^ 25 → p1 ≤ 5 →
      A * (if p2 = 0 then (1 : ℝ) else C_f8) * (if p2 = 2 then C_df else if p2 = 1 then C_df else 1) * C_div1 ^ p1 * (if p2 = 0 then 1 else C_log) ≤ C_tot := by
    intro A p1 p2 hA hp1
    dsimp only [C_tot]
    have h1 : (if p2 = 0 then (1 : ℝ) else C_f8) ≤ C_f8 + 1 := by split_ifs <;> linarith
    have h2 : (if p2 = 2 then C_df else if p2 = 1 then C_df else 1) ≤ C_df + 1 := by split_ifs <;> linarith
    have h3 : C_div1 ^ p1 ≤ C_div1 ^ 5 := pow_le_pow_right₀ hCdiv_ge1 hp1
    have h4 : (if p2 = 0 then (1 : ℝ) else C_log) ≤ C_log := by split_ifs; exact hClog_ge1; exact le_rfl
    have hnn1 : 0 ≤ (if p2 = 0 then (1 : ℝ) else C_f8) := by split_ifs <;> positivity
    have hnn2 : 0 ≤ (if p2 = 2 then C_df else if p2 = 1 then C_df else 1) := by split_ifs <;> positivity
    have hnn4 : 0 ≤ (if p2 = 0 then (1 : ℝ) else C_log) := by split_ifs <;> positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hA h1 hnn1 (by norm_num)) h2 hnn2 (by positivity)) h3 (by positivity) (by positivity)) h4 hnn4 (by positivity)
  have h1' : (10 ^ 10 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
        ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) ≤
      C_tot * ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        ((η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hpow_le 3 2 3 (by omega) (by omega) (by omega)) (by positivity) (by positivity)) (by positivity)
    simpa using hconst_le (10 ^ 10) 3 0 (by norm_num) (by omega)
  have h2' : (10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
        ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        (1 / (η ^ 8 * δ_ang ^ 137)) *
          ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) ≤
      C_tot * ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        ((1 / (η ^ 8 * δ_ang ^ 137)) *
          ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))) := by
    have hc : 10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log ≤ C_tot := by
      simpa using hconst_le (10 ^ 25) 5 2 (by norm_num) le_rfl
    have hlog_nn : 0 ≤ Real.log ((E_star : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hnn : 0 ≤ ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        ((1 / (η ^ 8 * δ_ang ^ 137)) *
        ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hc hnn
    have hL : (10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
        ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        (1 / (η ^ 8 * δ_ang ^ 137)) *
          ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) =
        (10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
        (((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
          ((1 / (η ^ 8 * δ_ang ^ 137)) *
            ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))))) := by ring
    have hR : C_tot * ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        ((1 / (η ^ 8 * δ_ang ^ 137)) *
          ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))) =
        C_tot * (((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
          ((1 / (η ^ 8 * δ_ang ^ 137)) *
            ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))))) := by ring
    rw [hL, hR]; exact hmul
  have h3' : (10 ^ 8 * C_div1 ^ 3) * ((4 ^ k : ℝ) ^ 2 * (Q_bad : ℝ) ^ 2 * T_div ^ 3) *
        ((1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))) ≤
      C_tot * ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        ((1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hpow_le 2 2 3 (by omega) (by omega) (by omega)) (by positivity) (by positivity)) (by positivity)
    simpa using hconst_le (10 ^ 8) 3 0 (by norm_num) (by omega)
  have h4' : (10 ^ 9 * C_df * C_div1 ^ 4 * C_log) * ((4 ^ k : ℝ) ^ 3 * (Q_bad : ℝ) ^ 2 * T_div ^ 4) *
        (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
          (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
           ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) ≤
      C_tot * ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        ((((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
          (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
           ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))) := by
    have hc : 10 ^ 9 * C_df * C_div1 ^ 4 * C_log ≤ C_tot := by
      dsimp only [C_tot]
      have h1 : (1 : ℝ) ≤ C_f8 + 1 := by linarith
      have h2 : C_df ≤ C_df + 1 := by linarith
      have h3 : C_div1 ^ 4 ≤ C_div1 ^ 5 := pow_le_pow_right₀ hCdiv_ge1 (by omega)
      have hA : (10 ^ 9 : ℝ) ≤ 10 ^ 25 := by norm_num
      calc 10 ^ 9 * C_df * C_div1 ^ 4 * C_log
          = (10 ^ 9 * 1) * C_df * C_div1 ^ 4 * C_log := by ring
        _ ≤ (10 ^ 25 * (C_f8 + 1)) * (C_df + 1) * C_div1 ^ 5 * C_log :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul hA h1 zero_le_one (by norm_num)) h2 hCdf_pos.le (by positivity)) h3 (by positivity) (by positivity)) (by positivity)
    have hmul := mul_le_mul hc (hpow_le 3 2 4 (by omega) (by omega) (by omega)) (by positivity) (by positivity)
    have hnn : 0 ≤ (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
        (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
         ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) := by positivity
    have hres := mul_le_mul_of_nonneg_right hmul hnn
    linarith
  have hSum2' : (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ =>
      |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
        (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p| +
      |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
        (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p|).sum) ≤
      (10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
        ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
        (1 / (η ^ 8 * δ_ang ^ 137)) *
          ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) := hSum2
  rw [mul_add, mul_add, mul_add]
  linarith [htri_all, hSum1, hSum2', hSum3, hSum4, h1', h2', h3', h4']

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
