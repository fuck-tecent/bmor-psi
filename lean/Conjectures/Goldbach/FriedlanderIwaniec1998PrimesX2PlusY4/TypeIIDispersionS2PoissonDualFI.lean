import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonShellFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

/-!
# Friedlander-Iwaniec 1998: Small-E Dual Poisson Sum Bound for Off-Diagonal S2

Aggregates the single-lattice 2D Poisson dyadic shell bound (`s2_single_lat_poisson_shell_bound`)
over all active off-diagonal pairs `(z₁, z₂) ∈ OffQ` and all small-`E` sheared lattices `Λ ∈ L_of zz`
(`Λ.E ≤ E_star`), using `dual_freq_anisotropic_count_bound` on each dyadic shell `j`.
-/

set_option maxHeartbeats 1200000 in
/-- Aggregated small-`E` 2D Poisson dual-sum bound over all `(z₁, z₂) ∈ OffQ` and `Λ ∈ L_of zz`
with `Λ.E ≤ E_star`. -/
theorem s2_small_E_poisson_dual_sum_bound
    {ε C_f8 C_df C_div1 : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hCf8_pos : 0 < C_f8) (hCdf_pos : 0 < C_df) (hCdiv_ge1 : 1 ≤ C_div1)
    (hdecay : ∀ {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ},
        1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
        0 < δ_ang → δ_ang ≤ 1 / 4 → 0 < η → η ≤ δ_ang / 4 →
        ∀ {z₁ z₂ : GaussianInt},
          (D₀ : ℤ) ≤ z₁.norm → z₁.norm ≤ (D₁ : ℤ) →
          (D₀ : ℤ) ≤ z₂.norm → z₂.norm ≤ (D₁ : ℤ) →
          gCross z₁ z₂ ≠ 0 → 0 < z₁.re * z₂.re + z₁.im * z₂.im →
          let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
          let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
          let W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
          ∀ ξ₁ ξ₂ : ℝ,
            ‖∫ x : ℝ, ∫ y : ℝ, (s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ (x, y) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W /
                (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8 ∧
            ‖∫ x : ℝ, ∫ y : ℝ, (s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ (x, y) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W /
                (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8)
    (hdf : ∀ (D₁ H_u R_w c_mul : ℕ), 1 ≤ D₁ → 1 ≤ H_u → 1 ≤ R_w → 1 ≤ c_mul →
        letI := Classical.propDecidable
        ((((gDisk D₁ ×ˢ gDisk D₁).filter
            (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
          ((Finset.Icc (-(H_u : ℤ)) (H_u : ℤ) ×ˢ Finset.Icc (-(H_u : ℤ)) (H_u : ℤ)).filter
            (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
          (fun q => ∃ w' ∈ gDisk R_w, w' ≠ 0 ∧
            (w' * star q.1.2).im = -(c_mul : ℤ) * q.2.1 ^ 2 ∧
            (w' * star q.1.1).im = -(c_mul : ℤ) * q.2.2 ^ 2)).card ≤
        C_df * (c_mul.divisors.card : ℝ) * (H_u : ℝ) ^ (2 + ε) *
          ((D₁ : ℝ) * (Real.log ((R_w : ℝ) + 2) + 1) + (R_w : ℝ)))
    (htau_bd : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div1 * (n : ℝ) ^ (ε / 4))
    {k D₀ D₁ M₀ M₁ Q_bad E_star : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₀_1 : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hQ : 1 ≤ Q_bad) (hE_star : 1 ≤ E_star)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    (OffQ : Finset (GaussianInt × GaussianInt))
    (hOffQ : ∀ zz ∈ OffQ,
      zz.1 ∈ gBoxAll D₀ D₁ ∧ zz.2 ∈ gBoxAll D₀ D₁ ∧
      gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
    (L_of : GaussianInt × GaussianInt → List SignedShearedLat)
    (hL_max_le : ∀ zz ∈ OffQ,
      ((L_of zz).length : ℝ) ≤ 1024 * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) ^ 2 * (C_div1 * (D₁ : ℝ) ^ ε) ^ 3)
    (hL_inv : ∀ zz ∈ OffQ, ∀ Λ ∈ L_of zz,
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
          (4 ^ k : ℤ) * ((Λ.pt n).1 ^ 2 * zz.2.im - (Λ.pt n).2 ^ 2 * zz.1.im))) :
    let T_div : ℝ := (D₁ : ℝ) ^ ε
    let C_log : ℝ := (1 / (ε / 4) + 1) * (10 ^ 9 + 3 : ℝ) ^ (ε / 4)
    (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ =>
      |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
        (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p| +
      |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
        (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p|).sum) ≤
    (10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
      ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
      (1 / (η ^ 8 * δ_ang ^ 137)) *
        ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) +
          (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) := by
  intro T_div C_log
  have hD₁ : 1 ≤ D₁ := hD₀.trans hD₀₁
  have hM₁ : 1 ≤ M₁ := hM₀_1.trans hM₀₁
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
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
  let L_max : ℝ := 1024 * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) ^ 2 * (C_div1 * T_div) ^ 3
  have hΔ_le_D1 : ∀ zz ∈ OffQ, (gCross zz.1 zz.2).natAbs ≤ D₁ := fun zz hzz => by
    obtain ⟨hz1, hz2, _, _⟩ := hOffQ zz hzz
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
  let H_u (j g : ℕ) : ℕ := ⌊36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)⌋₊
  let R_w (j E : ℕ) : ℕ :=
    ⌊10 ^ 9 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((E : ℝ) ^ 2) *
      ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))⌋₊ + 1
  let c_mul_fn (E g : ℕ) : ℕ := 8 * 4 ^ k * Q_bad * E * g ^ 2
  let dualSet (j E g : ℕ) : Finset ((GaussianInt × GaussianInt) × (ℤ × ℤ)) :=
    (((gDisk D₁ ×ˢ gDisk D₁).filter
        (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
      ((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
        (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
      (fun q => ∃ w' ∈ gDisk (R_w j E), w' ≠ 0 ∧
        (w' * star q.1.2).im = -(c_mul_fn E g : ℤ) * q.2.1 ^ 2 ∧
        (w' * star q.1.1).im = -(c_mul_fn E g : ℤ) * q.2.2 ^ 2)
  let pref0 : ℝ := (65536 * C_f8 / (η ^ 8 * δ_ang ^ 137)) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ))
  let G_max (j : ℕ) : ℕ := min D₁ ⌊36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / B⌋₊
  let shellTotal (j : ℕ) : ℝ :=
    ∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
      pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max * ((dualSet j E g).card : ℝ)))
  let K_shell : ℝ :=
    (10 ^ 24 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
      ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
      (1 / (η ^ 8 * δ_ang ^ 137)) *
        ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) +
          (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))
  have hClog_ge1 : (1 : ℝ) ≤ C_log := by
    dsimp only [C_log]
    have h1 : (1 : ℝ) ≤ 1 / (ε / 4) + 1 := by linarith [show 0 < 1 / (ε / 4) by positivity]
    have h2 : (1 : ℝ) ≤ (10 ^ 9 + 3 : ℝ) ^ (ε / 4) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  -- Step 2a: Bound `shellTotal j ≤ K_shell * (1 / 2 : ℝ) ^ j`!
  have hshellTotal_le : ∀ j : ℕ, shellTotal j ≤ K_shell * (1 / 2 : ℝ) ^ j := by
    intro j
    dsimp only [shellTotal]
    have hterm_Eg : ∀ E ∈ Finset.Icc 1 (min E_star D₁), ∀ g ∈ Finset.Icc 1 (G_max j),
        pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max * ((dualSet j E g).card : ℝ))) ≤
        (10 ^ 23 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
          ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
          (1 / (η ^ 8 * δ_ang ^ 137)) *
          (1 / 2 : ℝ) ^ j * ((1 : ℝ) / (g : ℝ) ^ 2) *
          ((D₁ : ℝ) ^ 2 * ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ)))) := by
      intro E hE_mem g hg_mem
      have hE1 : 1 ≤ E := (Finset.mem_Icc.mp hE_mem).1
      have hE_D1 : E ≤ D₁ := (Finset.mem_Icc.mp hE_mem).2.trans (min_le_right _ _)
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg_mem).1
      have hg_D1 : g ≤ D₁ := (Finset.mem_Icc.mp hg_mem).2.trans (min_le_left _ _)
      have hg_fl : g ≤ ⌊36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / B⌋₊ :=
        (Finset.mem_Icc.mp hg_mem).2.trans (min_le_right _ _)
      have hER' : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE1
      have hgR' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      have hHu1 : 1 ≤ H_u j g := by
        refine Nat.le_floor ?_
        rw [Nat.cast_one, le_div_iff₀ (by positivity), one_mul]
        have h1 : (g : ℝ) ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / B :=
          (by exact_mod_cast hg_fl : (g : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        exact (le_div_iff₀ hB_pos).mp h1
      have hRw1 : 1 ≤ R_w j E := by dsimp only [R_w]; omega
      have hcm1 : 1 ≤ c_mul_fn E g := by
        dsimp only [c_mul_fn]
        have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
        have hg2 : 1 ≤ g ^ 2 := Nat.one_le_pow 2 g hg1
        have h1 : 1 ≤ 8 * 4 ^ k := by omega
        have h2 : 1 ≤ 8 * 4 ^ k * Q_bad := Nat.mul_pos h1 hQ
        have h3 : 1 ≤ 8 * 4 ^ k * Q_bad * E := Nat.mul_pos h2 hE1
        exact Nat.mul_pos h3 hg2
      have hcard_df := hdf D₁ (H_u j g) (R_w j E) (c_mul_fn E g) hD₁ hHu1 hRw1 hcm1
      -- Bound `τ(c_mul_fn E g) ≤ 8 * C_div1 * (4^k) * Q_bad * T_div^2`
      have htau_cm : ((c_mul_fn E g).divisors.card : ℝ) ≤ 8 * C_div1 * (4 ^ k : ℝ) * (Q_bad : ℝ) * T_div ^ 2 := by
        have h1 := htau_bd (c_mul_fn E g) hcm1
        have hcm_le : (c_mul_fn E g : ℝ) ≤ (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * (D₁ : ℝ) ^ 3 := by
          dsimp only [c_mul_fn]; push_cast
          have hE_R : (E : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hE_D1
          have hg_R : (g : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hg_D1
          have hEg2 : (E : ℝ) * (g : ℝ) ^ 2 ≤ (D₁ : ℝ) ^ 3 := by
            calc (E : ℝ) * (g : ℝ) ^ 2 ≤ (D₁ : ℝ) * (D₁ : ℝ) ^ 2 :=
                  mul_le_mul hE_R (pow_le_pow_left₀ hgR'.le hg_R 2) (by positivity) hD₁R.le
              _ = (D₁ : ℝ) ^ 3 := by ring
          have hnn : 0 ≤ 8 * (4 ^ k : ℝ) * (Q_bad : ℝ) := by positivity
          calc 8 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (E : ℝ) * (g : ℝ) ^ 2
              = (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * ((E : ℝ) * (g : ℝ) ^ 2) := by ring
            _ ≤ (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * (D₁ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hEg2 hnn
        have hrp : (c_mul_fn E g : ℝ) ^ (ε / 4) ≤ (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * T_div ^ 2 := by
          calc (c_mul_fn E g : ℝ) ^ (ε / 4)
              ≤ ((8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * (D₁ : ℝ) ^ 3) ^ (ε / 4) :=
                Real.rpow_le_rpow (by positivity) hcm_le (by positivity)
            _ = (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) ^ (ε / 4) * ((D₁ : ℝ) ^ 3) ^ (ε / 4) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ ≤ (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * T_div ^ 2 := by
                refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                · have hge1 : (1 : ℝ) ≤ 8 * (4 ^ k : ℝ) * (Q_bad : ℝ) := by nlinarith
                  calc (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) ^ (ε / 4) ≤ (8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
                    _ = 8 * (4 ^ k : ℝ) * (Q_bad : ℝ) := Real.rpow_one _
                · rw [← Real.rpow_natCast (D₁ : ℝ) 3, ← Real.rpow_mul hD₁R.le]
                  have hT2 : T_div ^ 2 = (D₁ : ℝ) ^ (2 * ε) := by
                    dsimp only [T_div]; rw [← Real.rpow_natCast, ← Real.rpow_mul hD₁R.le]; ring_nf
                  rw [hT2]
                  exact Real.rpow_le_rpow_of_exponent_le hD₁_ge1 (by linarith)
        calc ((c_mul_fn E g).divisors.card : ℝ) ≤ C_div1 * (c_mul_fn E g : ℝ) ^ (ε / 4) := h1
          _ ≤ C_div1 * ((8 * (4 ^ k : ℝ) * (Q_bad : ℝ)) * T_div ^ 2) := mul_le_mul_of_nonneg_left hrp (by positivity)
          _ = 8 * C_div1 * (4 ^ k : ℝ) * (Q_bad : ℝ) * T_div ^ 2 := by ring
      -- Bound `(H_u j g) ^ (2 + ε)` using `T_div = D₁ ^ ε`!
      have hHu_le : (H_u j g : ℝ) ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B) :=
        Nat.floor_le (by positivity)
      have hHu_pow : (H_u j g : ℝ) ^ (2 + ε) ≤
          (36 ^ 3) * (8 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 5) * ((Q_bad : ℝ) ^ 3) * T_div *
            ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)))) := by
        have h1_B : 1 / B ≤ (2 ^ k : ℝ) := by
          dsimp only [B]; rw [div_le_iff₀ hB_pos]
          have h1 : (1 : ℝ) ≤ ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.one_le_rpow (by rw [mul_comm]; exact hDM_ge1) (by norm_num)
          have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
          have hmul : (2 ^ k : ℝ) * (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) =
              2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) := by field_simp [h2k_ne]
          rw [hmul]; linarith
        have hbase_le : 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B) ≤
            (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) * (D₁ : ℝ) := by
          have h2k_le_4k : (2 ^ k : ℝ) ≤ (4 ^ k : ℝ) := pow_le_pow_left₀ (by norm_num) (by norm_num) k
          have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
          calc 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)
              = (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ)) * (1 / B) / (g : ℝ) := by ring
            _ ≤ (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ)) * (2 ^ k : ℝ) / 1 :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1_B (by positivity)) zero_lt_one hg1R
            _ ≤ (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ)) * (4 ^ k : ℝ) := by
                rw [div_one]; exact mul_le_mul_of_nonneg_left h2k_le_4k (by positivity)
            _ = (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) * (D₁ : ℝ) := by ring
        have heps_part : (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)) ^ ε ≤
            36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) * T_div := by
          have hA_ge1 : (1 : ℝ) ≤ 36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) := by
            have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            have h4k2 : (1 : ℝ) ≤ (4 ^ k : ℝ) ^ 2 := one_le_pow₀ h4k_ge1
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h2j) h4k2) hQ_ge1
          calc (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)) ^ ε
              ≤ ((36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) * (D₁ : ℝ)) ^ ε :=
                Real.rpow_le_rpow (by positivity) hbase_le hε.le
            _ = (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) ^ ε * T_div :=
                Real.mul_rpow (by positivity) hD₁R.le
            _ ≤ (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) * T_div := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                calc (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) ^ ε
                    ≤ (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ)) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)
                  _ = 36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) := Real.rpow_one _
        have hsq_part : (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)) ^ 2 =
            (36 ^ 2 / 4) * (4 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 3) * ((Q_bad : ℝ) ^ 2) *
              ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)))) := by
          rw [div_pow, mul_pow (g : ℝ) B 2, hB_sq]
          have h2sq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
          have hsq_ne : Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hgR'.ne', hsq_ne, (by positivity : (4 ^ k : ℝ) ≠ 0)]
          rw [← h2sq]
        have h8j : (4 : ℝ) ^ j * (2 : ℝ) ^ j = (8 : ℝ) ^ j := by rw [← mul_pow]; norm_num
        calc (H_u j g : ℝ) ^ (2 + ε)
            ≤ (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)) ^ (2 + ε) :=
              Real.rpow_le_rpow (by positivity) hHu_le (by positivity)
          _ = (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)) ^ 2 *
              (36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((g : ℝ) * B)) ^ ε := by
              rw [Real.rpow_add (by positivity), Real.rpow_two]
          _ ≤ ((36 ^ 2 / 4) * (4 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 3) * ((Q_bad : ℝ) ^ 2) *
                ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ))))) *
              (36 * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 2) * (Q_bad : ℝ) * T_div) := by
              rw [hsq_part]; exact mul_le_mul_of_nonneg_left heps_part (by positivity)
          _ = (36 ^ 3 / 4) * ((4 : ℝ) ^ j * (2 : ℝ) ^ j) * ((4 ^ k : ℝ) ^ 5) * ((Q_bad : ℝ) ^ 3) * T_div *
                ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)))) := by ring
          _ ≤ (36 ^ 3) * (8 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 5) * ((Q_bad : ℝ) ^ 3) * T_div *
                ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)))) := by
              rw [h8j]
              have hnn : 0 ≤ (8 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 5) * ((Q_bad : ℝ) ^ 3) * T_div *
                  ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)))) := by positivity
              nlinarith
      -- Bound `(D₁ * (log(R_w + 2) + 1) + R_w)`!
      have hRw_le : (R_w j E : ℝ) ≤
          (10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((E : ℝ) ^ 2) *
            ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) + 1 := by
        dsimp only [R_w]; push_cast
        linarith [Nat.floor_le (show 0 ≤ 10 ^ 9 * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) *
          ((E : ℝ) ^ 2) * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) by positivity)]
      have hlog_Rw : Real.log ((R_w j E : ℝ) + 2) + 1 ≤
          C_log * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div := by
        have h1 := log_add_two_le_rpow (ε := ε / 4) (by positivity) (by positivity : (0 : ℝ) ≤ (R_w j E : ℝ))
        have hE_D1R : (E : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hE_D1
        have hprod_ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * (D₁ : ℝ) ^ 4 := by
          have h16j : (1 : ℝ) ≤ (16 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have h4k8 : (1 : ℝ) ≤ (4 ^ k : ℝ) ^ 8 := one_le_pow₀ h4k_ge1
          have hQ6 : (1 : ℝ) ≤ (Q_bad : ℝ) ^ 6 := one_le_pow₀ hQ_ge1
          have hD4 : (1 : ℝ) ≤ (D₁ : ℝ) ^ 4 := one_le_pow₀ hD₁_ge1
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h16j h4k8) hQ6) hD4
        have hRw2_le : (R_w j E : ℝ) + 2 ≤
            (10 ^ 9 + 3 : ℝ) * ((16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * (D₁ : ℝ) ^ 4) := by
          have hED : (E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) ≤ (D₁ : ℝ) ^ 4 := by
            calc (E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))
                ≤ (D₁ : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / 1) :=
                  mul_le_mul (pow_le_pow_left₀ hER'.le hE_D1R 2)
                    (div_le_div_of_nonneg_left (by positivity) zero_lt_one hM₁_ge1) (by positivity) (by positivity)
              _ = (D₁ : ℝ) ^ 4 := by ring
          have hnn : 0 ≤ (10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) := by positivity
          have hle1 : (10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) *
              ((E : ℝ) ^ 2) * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) ≤
              (10 ^ 9 : ℝ) * ((16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * (D₁ : ℝ) ^ 4) := by
            calc _ = ((10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) *
                  ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) := by ring
              _ ≤ ((10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) * (D₁ : ℝ) ^ 4 :=
                  mul_le_mul_of_nonneg_left hED hnn
              _ = _ := by ring
          linarith
        have h16_rp : ((16 : ℝ) ^ j) ^ (ε / 4) ≤ (2 : ℝ) ^ j := by
          have h16_eq : (16 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 4 := by rw [← pow_mul, mul_comm j 4, pow_mul]; norm_num
          rw [h16_eq, ← Real.rpow_natCast ((2 : ℝ) ^ j) 4, ← Real.rpow_mul (by positivity)]
          have hexp : ((4 : ℕ) : ℝ) * (ε / 4) = ε := by push_cast; ring
          rw [hexp]
          calc ((2 : ℝ) ^ j) ^ ε ≤ ((2 : ℝ) ^ j) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
            _ = (2 : ℝ) ^ j := Real.rpow_one _
        have hrest_rp : (((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) ^ (ε / 4) ≤ ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) := by
          have hge1 : (1 : ℝ) ≤ ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ h4k_ge1) (one_le_pow₀ hQ_ge1)
          calc _ ≤ (((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
            _ = _ := Real.rpow_one _
        have hD4_rp : ((D₁ : ℝ) ^ 4) ^ (ε / 4) = T_div := by
          rw [← Real.rpow_natCast (D₁ : ℝ) 4, ← Real.rpow_mul hD₁R.le]
          dsimp only [T_div]; congr 1; push_cast; ring
        calc Real.log ((R_w j E : ℝ) + 2) + 1
            ≤ (1 / (ε / 4) + 1) * ((R_w j E : ℝ) + 2) ^ (ε / 4) := h1
          _ ≤ (1 / (ε / 4) + 1) * ((10 ^ 9 + 3 : ℝ) *
                ((16 : ℝ) ^ j * (((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) * (D₁ : ℝ) ^ 4)) ^ (ε / 4) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (by positivity)
              linarith [show (10 ^ 9 + 3 : ℝ) * ((16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * (D₁ : ℝ) ^ 4) =
                (10 ^ 9 + 3 : ℝ) * ((16 : ℝ) ^ j * (((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) * (D₁ : ℝ) ^ 4) by ring]
          _ = C_log * (((16 : ℝ) ^ j) ^ (ε / 4) * ((((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) ^ (ε / 4)) * ((D₁ : ℝ) ^ 4) ^ (ε / 4)) := by
              dsimp only [C_log]
              rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]; ring
          _ ≤ C_log * ((2 : ℝ) ^ j * (((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6)) * T_div) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [hD4_rp]
              exact mul_le_mul_of_nonneg_right (mul_le_mul h16_rp hrest_rp (by positivity) (by positivity)) (by positivity)
          _ = C_log * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div := by ring
      have hbracket : (D₁ : ℝ) * (Real.log ((R_w j E : ℝ) + 2) + 1) + (R_w j E : ℝ) ≤
          (2 * 10 ^ 9 * C_log) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div *
            ((D₁ : ℝ) + ((E : ℝ) ^ 2) * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) := by
        have h2_le_16 : (2 : ℝ) ^ j ≤ (16 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        have hfac_ge1 : (1 : ℝ) ≤ C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div := by
          have h16j : (1 : ℝ) ≤ (16 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have h4k8 : (1 : ℝ) ≤ (4 ^ k : ℝ) ^ 8 := one_le_pow₀ h4k_ge1
          have hQ6 : (1 : ℝ) ≤ (Q_bad : ℝ) ^ 6 := one_le_pow₀ hQ_ge1
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hClog_ge1 h16j) h4k8) hQ6) hTdiv_ge1
        have hp1 : (D₁ : ℝ) * (Real.log ((R_w j E : ℝ) + 2) + 1) ≤
            C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div * (D₁ : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_Rw hD₁R.le
          have h2 : C_log * (2 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div ≤
              C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_le_16 (by positivity)) (by positivity)) (by positivity)) (by positivity)
          calc (D₁ : ℝ) * (Real.log ((R_w j E : ℝ) + 2) + 1)
              ≤ (D₁ : ℝ) * (C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 hD₁R.le)
            _ = _ := by ring
        have hp2 : (R_w j E : ℝ) ≤
            (10 ^ 9 * C_log) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div *
              ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) +
            C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div * (D₁ : ℝ) := by
          have hC_T : (1 : ℝ) ≤ C_log * T_div := one_le_mul_of_one_le_of_one_le hClog_ge1 hTdiv_ge1
          have hA : (10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * ((E : ℝ) ^ 2) *
              ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)) ≤
              (10 ^ 9 * C_log) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div *
                ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) := by
            have hnn : 0 ≤ (10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) *
                ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) := by positivity
            have heq1 : (10 ^ 9 * C_log) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div *
                ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) =
                (C_log * T_div) * ((10 ^ 9 : ℝ) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) *
                ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ)))) := by ring
            rw [heq1]; nlinarith
          have hB : (1 : ℝ) ≤ C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div * (D₁ : ℝ) :=
            one_le_mul_of_one_le_of_one_le hfac_ge1 hD₁_ge1
          linarith [hRw_le]
        have hnnD : 0 ≤ C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div * (D₁ : ℝ) := by positivity
        have hnnE : 0 ≤ C_log * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div *
            ((E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) := by positivity
        nlinarith
      -- Combine EVERYTHING cleanly!
      have hsqrt_cancel : Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) * ((D₁ : ℝ) ^ 2 / Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ))) = (D₁ : ℝ) := by
        rw [Real.sqrt_div hM₁R.le, Real.sqrt_mul hM₁R.le]
        have hMne : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
        have hDne : Real.sqrt (D₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₁R).ne'
        field_simp [hMne, hDne]; rw [Real.sq_sqrt hD₁R.le]
      have hpow_j : (1 / 256 : ℝ) ^ j * (8 : ℝ) ^ j * (16 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have hcard_comb : ((dualSet j E g).card : ℝ) ≤
          (C_df * (8 * C_div1 * (4 ^ k : ℝ) * (Q_bad : ℝ) * T_div ^ 2) *
            ((36 ^ 3) * (8 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 5) * ((Q_bad : ℝ) ^ 3) * T_div *
              ((D₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ))))) *
            ((2 * 10 ^ 9 * C_log) * (16 : ℝ) ^ j * ((4 ^ k : ℝ) ^ 8) * ((Q_bad : ℝ) ^ 6) * T_div *
              ((D₁ : ℝ) + ((E : ℝ) ^ 2) * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))))) := by
        have hcard_eq : (dualSet j E g).card =
            (letI := Classical.propDecidable;
             ((((gDisk D₁ ×ˢ gDisk D₁).filter
                 (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)) ×ˢ
               ((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
                 (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0))).filter
               (fun q => ∃ w' ∈ gDisk (R_w j E), w' ≠ 0 ∧
                 (w' * star q.1.2).im = -(c_mul_fn E g : ℤ) * q.2.1 ^ 2 ∧
                 (w' * star q.1.1).im = -(c_mul_fn E g : ℤ) * q.2.2 ^ 2)).card) := by
          congr 1; ext q; simp only [dualSet, Finset.mem_filter, Finset.mem_product]
        have hcard_df' : ((dualSet j E g).card : ℝ) ≤
            C_df * ((c_mul_fn E g).divisors.card : ℝ) * (H_u j g : ℝ) ^ (2 + ε) *
              ((D₁ : ℝ) * (Real.log ((R_w j E : ℝ) + 2) + 1) + (R_w j E : ℝ)) := by
          rw [hcard_eq]; exact hcard_df
        have hlogRw_nn : 0 ≤ Real.log ((R_w j E : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (R_w j E)])
        refine hcard_df'.trans ?_
        refine mul_le_mul ?_ hbracket (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left htau_cm hCdf_pos.le) hHu_pow (by positivity) (by positivity)
      calc pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max * ((dualSet j E g).card : ℝ)))
          ≤ pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max * _)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcard_comb (by positivity)) (by positivity)) (by positivity)
        _ = (65536 * 1024 * 8 * 36 ^ 3 * 2 * 10 ^ 9 * C_f8 * C_df * C_div1 ^ 4 * C_log) *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              ((1 / 256 : ℝ) ^ j * (8 : ℝ) ^ j * (16 : ℝ) ^ j) * ((1 : ℝ) / (g : ℝ) ^ 2) *
              ((Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) * ((D₁ : ℝ) ^ 2 / Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)))) *
                (((D₁ : ℝ) + ((E : ℝ) ^ 2) * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) / (E : ℝ))) := by
            dsimp only [pref0, L_max]; ring
        _ = (65536 * 1024 * 8 * 36 ^ 3 * 2 * 10 ^ 9 * C_f8 * C_df * C_div1 ^ 4 * C_log) *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              (1 / 2 : ℝ) ^ j * ((1 : ℝ) / (g : ℝ) ^ 2) *
              ((D₁ : ℝ) ^ 2 * ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ)))) := by
            rw [hpow_j, hsqrt_cancel]
            have hdivE : (D₁ : ℝ) * (((D₁ : ℝ) + (E : ℝ) ^ 2 * ((D₁ : ℝ) ^ 2 / (M₁ : ℝ))) / (E : ℝ)) =
                (D₁ : ℝ) ^ 2 * ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ))) := by
              field_simp [hER'.ne', hM₁R.ne']
            rw [hdivE]
        _ ≤ (10 ^ 23 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              (1 / 2 : ℝ) ^ j * ((1 : ℝ) / (g : ℝ) ^ 2) *
              ((D₁ : ℝ) ^ 2 * ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ)))) := by
            have hC45 : C_div1 ^ 4 ≤ C_div1 ^ 5 := by
              rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hCdiv_ge1
            have hconst : (65536 * 1024 * 8 * 36 ^ 3 * 2 * 10 ^ 9 : ℝ) ≤ 10 ^ 23 := by norm_num
            have hnn : 0 ≤ C_f8 * C_df * C_log *
                ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
                (1 / (η ^ 8 * δ_ang ^ 137)) * (1 / 2 : ℝ) ^ j * ((1 : ℝ) / (g : ℝ) ^ 2) *
                ((D₁ : ℝ) ^ 2 * ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ)))) := by positivity
            have h1 := mul_le_mul hconst hC45 (by positivity) (by norm_num)
            have h2 := mul_le_mul_of_nonneg_right h1 hnn
            linarith
    -- Sum `hterm_Eg` over `g ∈ Icc 1 (G_max j)` and `E ∈ Icc 1 (min E_star D₁)`!
    have hsum_g : (∑ g ∈ Finset.Icc 1 (G_max j), (1 : ℝ) / (g : ℝ) ^ 2) ≤ 2 :=
      sum_inv_sq_Icc_le_two (G_max j)
    have hsum_E : (∑ E ∈ Finset.Icc 1 (min E_star D₁), ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ)))) ≤
        (Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)) := by
      rw [Finset.sum_add_distrib]
      have hharm : (∑ E ∈ Finset.Icc 1 (min E_star D₁), (1 : ℝ) / (E : ℝ)) ≤ Real.log ((E_star : ℝ) + 2) + 1 := by
        have hsub : Finset.Icc 1 (min E_star D₁) ⊆ Finset.Icc 1 E_star := Finset.Icc_subset_Icc le_rfl (min_le_left _ _)
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (harmonic_sum_Icc_le hE_star)
        have hlog : Real.log (E_star : ℝ) ≤ Real.log ((E_star : ℝ) + 2) :=
          Real.log_le_log hEsR (by linarith)
        linarith
      have hlin : (∑ E ∈ Finset.Icc 1 (min E_star D₁), (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ))) ≤
          (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)) := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (∑ E ∈ Finset.Icc 1 (min E_star D₁), (E : ℝ))
            ≤ ∑ _E ∈ Finset.Icc 1 (min E_star D₁), (E_star : ℝ) :=
              Finset.sum_le_sum fun E hE => by exact_mod_cast ((Finset.mem_Icc.mp hE).2.trans (min_le_left _ _))
          _ = ((Finset.Icc 1 (min E_star D₁)).card : ℝ) * (E_star : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (E_star : ℝ) * (E_star : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hEsR.le
              have hc : (Finset.Icc 1 (min E_star D₁)).card ≤ E_star := by rw [Nat.card_Icc]; omega
              exact_mod_cast hc
          _ = (E_star : ℝ) ^ 2 := by ring
      linarith
    calc (∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
            pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max * ((dualSet j E g).card : ℝ))))
        ≤ ∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
            (10 ^ 23 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              (1 / 2 : ℝ) ^ j * ((1 : ℝ) / (g : ℝ) ^ 2) *
              ((D₁ : ℝ) ^ 2 * ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ)))) :=
          Finset.sum_le_sum fun E hE => Finset.sum_le_sum fun g hg => hterm_Eg E hE g hg
      _ = ((10 ^ 23 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
            ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
            (1 / (η ^ 8 * δ_ang ^ 137)) * (D₁ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) *
          ((∑ g ∈ Finset.Icc 1 (G_max j), (1 : ℝ) / (g : ℝ) ^ 2) *
           (∑ E ∈ Finset.Icc 1 (min E_star D₁), ((1 : ℝ) / (E : ℝ) + (E : ℝ) * ((D₁ : ℝ) / (M₁ : ℝ))))) := by
          rw [mul_comm (∑ g ∈ Finset.Icc 1 (G_max j), (1 : ℝ) / (g : ℝ) ^ 2), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ ((10 ^ 23 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
            ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
            (1 / (η ^ 8 * δ_ang ^ 137)) * (D₁ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) *
          (2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum_g hsum_E
            (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)) (by positivity)
      _ ≤ K_shell * (1 / 2 : ℝ) ^ j := by
          dsimp only [K_shell]
          have hlog_nn : 0 ≤ Real.log ((E_star : ℝ) + 2) := Real.log_nonneg (by linarith)
          have hnn : 0 ≤ C_f8 * C_df * C_div1 ^ 5 * C_log *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) *
              (1 / 2 : ℝ) ^ j := by positivity
          have h1 : (2 * 10 ^ 23 : ℝ) ≤ 10 ^ 24 := by norm_num
          have hmul := mul_le_mul_of_nonneg_right h1 hnn
          have hL : ((10 ^ 23 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
                ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
                (1 / (η ^ 8 * δ_ang ^ 137)) * (D₁ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) *
              (2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) =
              (2 * 10 ^ 23 : ℝ) * (C_f8 * C_df * C_div1 ^ 5 * C_log *
                ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
                (1 / (η ^ 8 * δ_ang ^ 137)) *
                ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) *
                (1 / 2 : ℝ) ^ j) := by ring
          have hR : (10 ^ 24 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
                ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
                (1 / (η ^ 8 * δ_ang ^ 137)) *
                ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) *
                (1 / 2 : ℝ) ^ j =
              (10 ^ 24 : ℝ) * (C_f8 * C_df * C_div1 ^ 5 * C_log *
                ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
                (1 / (η ^ 8 * δ_ang ^ 137)) *
                ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) *
                (1 / 2 : ℝ) ^ j) := by ring
          rw [hL, hR]; exact hmul
  have hpref0_nn : 0 ≤ pref0 := by positivity
  have hLmax_nn : 0 ≤ L_max := by positivity
  have hsumm_shellTotal : Summable shellTotal :=
    Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg fun E _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (div_nonneg hpref0_nn (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg (by norm_num) j) (mul_nonneg hLmax_nn (Nat.cast_nonneg _))))
      hshellTotal_le ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K_shell)
  -- Step 2b: Apply `s2_single_lat_poisson_shell_bound` to every `zz ∈ OffQ`, `Λ ∈ L_of zz` (`Λ.E ≤ E_star`), and pull `∑_zz` inside `∑'_j`!
  let shellFn (zz : GaussianInt × GaussianInt) (Λ : SignedShearedLat) (j : ℕ) : ℝ :=
    pref0 / (Λ.E : ℝ) * ((1 / 256 : ℝ) ^ j *
      (((Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ) ×ˢ Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ)).filter
        (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧
          ∃ w' ∈ gDisk (R_w j Λ.E), w' ≠ 0 ∧
            (w' * star zz.2).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.1 ^ 2 ∧
            (w' * star zz.1).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.2 ^ 2)).card : ℝ))
  have hsumm_fn : ∀ zz ∈ OffQ, ∀ Λ ∈ L_of zz, Summable (shellFn zz Λ) := by
    intro zz _ Λ _
    let C_hu : ℝ := 36 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) + 1
    have hgeom : Summable (fun j : ℕ => (pref0 / (Λ.E : ℝ) * (9 * C_hu ^ 2)) * (1 / 64 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (div_nonneg hpref0_nn (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (by norm_num) j) (Nat.cast_nonneg _))) (fun j => ?_) hgeom
    have hcard : (((Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ) ×ˢ Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ)).filter
          (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧ ∃ w' ∈ gDisk (R_w j Λ.E), w' ≠ 0 ∧
            (w' * star zz.2).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.1 ^ 2 ∧
            (w' * star zz.1).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.2 ^ 2)).card : ℝ) ≤ 9 * C_hu ^ 2 * (4 : ℝ) ^ j := by
      have h1 : ((Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ) ×ˢ Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ)).filter
          (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧ ∃ w' ∈ gDisk (R_w j Λ.E), w' ≠ 0 ∧
            (w' * star zz.2).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.1 ^ 2 ∧
            (w' * star zz.1).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.2 ^ 2)).card ≤
          (2 * H_u j Λ.g + 1) ^ 2 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Int.card_Icc, ← sq]
        have heq : ((H_u j Λ.g : ℤ) + 1 - -(H_u j Λ.g : ℤ)).toNat = 2 * H_u j Λ.g + 1 := by omega
        rw [heq]
      have hHu_le : (H_u j Λ.g : ℝ) ≤ C_hu * (2 : ℝ) ^ j := by
        have hfl : (H_u j Λ.g : ℝ) ≤ 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) :=
          Nat.floor_le (by positivity)
        have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        dsimp only [C_hu]
        have : 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) =
            (36 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B)) * (2 : ℝ) ^ j := by ring
        linarith
      have h2H1 : 2 * (H_u j Λ.g : ℝ) + 1 ≤ 3 * C_hu * (2 : ℝ) ^ j := by
        have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hC1 : (1 : ℝ) ≤ C_hu := by
          dsimp only [C_hu]
          have hnn : 0 ≤ 36 * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / ((Λ.g : ℝ) * B) := by positivity
          linarith
        have h1le : (1 : ℝ) ≤ C_hu * (2 : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hC1 h2j1
        linarith
      calc _ ≤ (((2 * H_u j Λ.g + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 * (H_u j Λ.g : ℝ) + 1) ^ 2 := by push_cast; ring
        _ ≤ (3 * C_hu * (2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) h2H1 2
        _ = 9 * C_hu ^ 2 * ((2 : ℝ) ^ j) ^ 2 := by ring
        _ = 9 * C_hu ^ 2 * (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    dsimp only [shellFn]
    calc pref0 / (Λ.E : ℝ) * ((1 / 256 : ℝ) ^ j * _)
        ≤ pref0 / (Λ.E : ℝ) * ((1 / 256 : ℝ) ^ j * (9 * C_hu ^ 2 * (4 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
      _ = (pref0 / (Λ.E : ℝ) * (9 * C_hu ^ 2)) * ((1 / 256 : ℝ) * 4) ^ j := by rw [mul_pow]; ring
      _ = (pref0 / (Λ.E : ℝ) * (9 * C_hu ^ 2)) * (1 / 64 : ℝ) ^ j := by norm_num
  have hlat_pois : ∀ zz ∈ OffQ, ∀ Λ ∈ L_of zz,
      |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
        (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p| +
      |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
          ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
        (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p| ≤
      ∑' j : ℕ, shellFn zz Λ j := by
    intro zz hzz Λ hΛ
    obtain ⟨hz1, hz2, hΔ, hdot⟩ := hOffQ zz hzz
    have hz1_lo := (mem_gBoxAll_iff.mp hz1).2.2.1
    have hz1_hi := (mem_gBoxAll_iff.mp hz1).2.2.2
    have hz2_lo := (mem_gBoxAll_iff.mp hz2).2.2.1
    have hz2_hi := (mem_gBoxAll_iff.mp hz2).2.2.2
    have hinv := hL_inv zz hzz Λ hΛ
    have hlo := s2_single_lat_poisson_shell_bound hCf8_pos hdecay hD₀ hD₀₁ hD₁2 hM₀_1 hM₀₁ hM₁2 hQ
      hδ hδ4 hη hη4 hz1_lo hz1_hi hz2_lo hz2_hi hΔ hdot Λ hinv.2.2.2.2.1 hinv.2.2.2.2.2.1
      hinv.2.2.2.2.2.2.2.1 false
    have hhi := s2_single_lat_poisson_shell_bound hCf8_pos hdecay hD₀ hD₀₁ hD₁2 hM₀_1 hM₀₁ hM₁2 hQ
      hδ hδ4 hη hη4 hz1_lo hz1_hi hz2_lo hz2_hi hΔ hdot Λ hinv.2.2.2.2.1 hinv.2.2.2.2.2.1
      hinv.2.2.2.2.2.2.2.1 true
    have hhalf : ∀ j : ℕ,
        (32768 * C_f8 / (η ^ 8 * δ_ang ^ 137)) * Real.sqrt ((M₁ : ℝ) / (D₁ : ℝ)) / (Λ.E : ℝ) *
          ((1 / 256 : ℝ) ^ j *
            (((Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ) ×ˢ Finset.Icc (-(H_u j Λ.g : ℤ)) (H_u j Λ.g : ℤ)).filter
              (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧
                ∃ w' ∈ gDisk (R_w j Λ.E), w' ≠ 0 ∧
                  (w' * star zz.2).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.1 ^ 2 ∧
                  (w' * star zz.1).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.2 ^ 2)).card : ℝ)) =
        (1 / 2 : ℝ) * shellFn zz Λ j := fun j => by dsimp only [shellFn, pref0]; ring
    dsimp only at hlo hhi
    simp only [Bool.false_eq_true, ↓reduceIte] at hlo
    simp only [↓reduceIte] at hhi
    have hsum_eq : (∑' j : ℕ, (1 / 2 : ℝ) * shellFn zz Λ j) + (∑' j : ℕ, (1 / 2 : ℝ) * shellFn zz Λ j) =
        ∑' j : ℕ, shellFn zz Λ j := by
      rw [tsum_mul_left]; ring
    have hlo' : _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * shellFn zz Λ j := hlo.trans_eq (tsum_congr hhalf)
    have hhi' : _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * shellFn zz Λ j := hhi.trans_eq (tsum_congr hhalf)
    linarith
  -- Pull the finite sum over `zz ∈ OffQ` and `Λ ∈ (L_of zz).filter (E ≤ E_star)` INSIDE `∑'_j`!
  have hsumm_list_aux : ∀ (zz : GaussianInt × GaussianInt) (M : List SignedShearedLat),
      (∀ Λ ∈ M, Summable (shellFn zz Λ)) →
      Summable (fun j => (M.map fun Λ => shellFn zz Λ j).sum) := by
    intro zz M hM; induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hM a (List.mem_cons_self ..)).add (ih fun x hx => hM x (List.mem_cons_of_mem _ hx))
  have hswap_list : ∀ (zz : GaussianInt × GaussianInt), zz ∈ OffQ →
      (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => ∑' j : ℕ, shellFn zz Λ j).sum =
      ∑' j : ℕ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum := by
    intro zz hzz
    have haux : ∀ (M : List SignedShearedLat), (∀ Λ ∈ M, Summable (shellFn zz Λ)) →
        (M.map fun Λ => ∑' j : ℕ, shellFn zz Λ j).sum = ∑' j : ℕ, (M.map fun Λ => shellFn zz Λ j).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons Λ rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hM Λ (List.mem_cons_self ..)
        have hrest : ∀ Λ' ∈ rest, Summable (shellFn zz Λ') := fun Λ' h' => hM Λ' (List.mem_cons_of_mem _ h')
        have h2 := hsumm_list_aux zz rest hrest
        rw [ih hrest, ← h1.tsum_add h2]
    exact haux _ fun Λ hΛ => hsumm_fn zz hzz Λ (List.mem_filter.mp hΛ).1
  have hsumm_zz : ∀ zz ∈ OffQ,
      Summable (fun j : ℕ => (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum) :=
    fun zz hzz => hsumm_list_aux zz _ fun Λ hΛ => hsumm_fn zz hzz Λ (List.mem_filter.mp hΛ).1
  -- For each fixed `j : ℕ`, bound `∑ zz ∈ OffQ, ∑ Λ ∈ L_of zz (E ≤ E_star), shellFn zz Λ j ≤ shellTotal j`!
  have hper_j : ∀ j : ℕ,
      (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum) ≤
      shellTotal j := by
    intro j
    -- Notice if `Λ.g > G_max j`, then `H_u j Λ.g = 0`, so `(hh.1 ≠ 0 ∨ hh.2 ≠ 0)` in `Icc 0 0 ×ˢ Icc 0 0` is EMPTY!
    have hzero_big_g : ∀ zz ∈ OffQ, ∀ Λ ∈ L_of zz, G_max j < Λ.g → shellFn zz Λ j = 0 := by
      intro zz hzz Λ hΛ hgt
      have hinv := hL_inv zz hzz Λ hΛ
      have hg_le_D1 : Λ.g ≤ D₁ := by
        have h1 : Λ.g ∣ (gCross zz.1 zz.2).natAbs :=
          dvd_trans (dvd_trans (dvd_pow_self _ (by norm_num)) (dvd_mul_left _ _)) hinv.2.2.2.1
        exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (hOffQ zz hzz).2.2.1) h1).trans (hΔ_le_D1 zz hzz)
      have hgt_fl : ⌊36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) / B⌋₊ < Λ.g := by
        dsimp only [G_max] at hgt; omega
      have hHu0 : H_u j Λ.g = 0 := by
        have hgR : (0 : ℝ) < (Λ.g : ℝ) := by exact_mod_cast Λ.hg
        dsimp only [H_u]; rw [Nat.floor_eq_zero]
        rw [div_lt_one (mul_pos hgR hB_pos)]
        have hlt := (Nat.floor_lt (by positivity)).mp hgt_fl
        have h1 : 36 * (2 : ℝ) ^ j * (4 ^ k : ℝ) * (Q_bad : ℝ) * (D₁ : ℝ) < (Λ.g : ℝ) * B := by
          rwa [div_lt_iff₀ hB_pos] at hlt
        linarith
      dsimp only [shellFn]
      rw [hHu0]
      have hemp : ((Finset.Icc (-(0 : ℤ)) (0 : ℤ) ×ˢ Finset.Icc (-(0 : ℤ)) (0 : ℤ)).filter
          (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧ ∃ w' ∈ gDisk (R_w j Λ.E), w' ≠ 0 ∧
            (w' * star zz.2).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.1 ^ 2 ∧
            (w' * star zz.1).im = -(c_mul_fn Λ.E Λ.g : ℤ) * hh.2 ^ 2)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro hh hhh hcond
        rcases Finset.mem_product.mp hhh with ⟨h1, h2⟩
        simp only [neg_zero, Finset.mem_Icc] at h1 h2
        rcases hcond.1 with hne | hne <;> omega
      simp only [Nat.cast_zero]
      rw [hemp]; simp
    -- Group each `zz ∈ OffQ` by `(E, g) ∈ Icc 1 (min E_star D₁) ×ˢ Icc 1 (G_max j)`!
    have hzz_group : ∀ zz ∈ OffQ,
        (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum ≤
        ∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
          pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max *
            (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
              (fun hh => (zz, hh) ∈ dualSet j E g)).card : ℝ))) := by
      intro zz hzz
      obtain ⟨hz1, hz2, hΔ, hdot⟩ := hOffQ zz hzz
      have hz1_hi := (mem_gBoxAll_iff.mp hz1).2.2.2
      have hz2_hi := (mem_gBoxAll_iff.mp hz2).2.2.2
      let Ls := (L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))
      have hmem_E : ∀ Λ ∈ Ls, Λ.E ∈ Finset.Icc 1 (min E_star D₁) := fun Λ hΛ => by
        rcases List.mem_filter.mp hΛ with ⟨hΛL, hle⟩
        have hE_Es : Λ.E ≤ E_star := of_decide_eq_true hle
        have hEdvd : Λ.E ∣ (gCross zz.1 zz.2).natAbs :=
          dvd_trans (dvd_mul_right _ _) (hL_inv zz hzz Λ hΛL).2.2.2.1
        have hE_D1 : Λ.E ≤ D₁ := (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hEdvd).trans (hΔ_le_D1 zz hzz)
        exact Finset.mem_Icc.mpr ⟨Λ.hE, le_min hE_Es hE_D1⟩
      -- Express `(Ls.map (shellFn zz · j)).sum` as sum over `(E, g)`!
      have hfib_eq : ∀ E g : ℕ,
          (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
            (fun hh => (hh.1 ≠ 0 ∨ hh.2 ≠ 0) ∧ ∃ w' ∈ gDisk (R_w j E), w' ≠ 0 ∧
              (w' * star zz.2).im = -(c_mul_fn E g : ℤ) * hh.1 ^ 2 ∧
              (w' * star zz.1).im = -(c_mul_fn E g : ℤ) * hh.2 ^ 2)).card : ℝ) =
          (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
            (fun hh => (zz, hh) ∈ dualSet j E g)).card : ℝ) := by
        intro E g; congr 1; congr 1; ext hh
        simp only [Finset.mem_filter, dualSet, Finset.mem_product]
        have hzz_ok : zz ∈ (gDisk D₁ ×ˢ gDisk D₁).filter
            (fun zz => gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_gDisk_of_norm_le hz1_hi, mem_gDisk_of_norm_le hz2_hi⟩, hΔ, hdot⟩
        constructor
        · rintro ⟨⟨hh1, hh2⟩, hne, hw⟩
          exact ⟨⟨hh1, hh2⟩, ⟨⟨⟨mem_gDisk_of_norm_le hz1_hi, mem_gDisk_of_norm_le hz2_hi⟩, hΔ, hdot⟩, ⟨hh1, hh2⟩, hne⟩, hw⟩
        · rintro ⟨⟨hh1, hh2⟩, ⟨_, _, hne⟩, hw⟩
          exact ⟨⟨hh1, hh2⟩, hne, hw⟩
      have haux_gen : ∀ (f : ℕ → ℕ → ℝ) (M : List SignedShearedLat),
          (∀ Λ ∈ M, Λ.E ∈ Finset.Icc 1 (min E_star D₁) ∧
            (Λ.g ≤ G_max j → shellFn zz Λ j = f Λ.E Λ.g) ∧
            (G_max j < Λ.g → shellFn zz Λ j = 0)) →
          (M.map fun Λ => shellFn zz Λ j).sum =
          ∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
            ((M.filter (fun Λ => decide (Λ.E = E ∧ Λ.g = g))).length : ℝ) * f E g := by
        intro f M hM
        induction M with
        | nil => simp
        | cons Λ rest ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rw [ih fun Λ' h' => hM Λ' (List.mem_cons_of_mem _ h')]
          obtain ⟨hE_in, hval_le, hval_gt⟩ := hM Λ (List.mem_cons_self ..)
          have hadd : ∀ E ∈ Finset.Icc 1 (min E_star D₁), ∀ g ∈ Finset.Icc 1 (G_max j),
              (((if decide (Λ.E = E ∧ Λ.g = g) = true then Λ :: rest.filter (fun Λ' => decide (Λ'.E = E ∧ Λ'.g = g))
                 else rest.filter (fun Λ' => decide (Λ'.E = E ∧ Λ'.g = g))).length : ℝ) * f E g) =
              (if E = Λ.E ∧ g = Λ.g then f Λ.E Λ.g else 0) +
              ((rest.filter (fun Λ' => decide (Λ'.E = E ∧ Λ'.g = g))).length : ℝ) * f E g := by
            intro E _ g _
            by_cases hEq : Λ.E = E ∧ Λ.g = g
            · rcases hEq with ⟨rfl, rfl⟩
              simp only [and_self, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              ring
            · have hne : ¬ (E = Λ.E ∧ g = Λ.g) := fun h => hEq ⟨h.1.symm, h.2.symm⟩
              simp [hEq, hne]
          rw [Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun g hg => hadd E hE g hg]
          simp_rw [Finset.sum_add_distrib]
          have hsingle : (∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
              if E = Λ.E ∧ g = Λ.g then f Λ.E Λ.g else 0) =
              if Λ.g ≤ G_max j then f Λ.E Λ.g else 0 := by
            have hinner : ∀ E : ℕ, (∑ g ∈ Finset.Icc 1 (G_max j), if E = Λ.E ∧ g = Λ.g then f Λ.E Λ.g else 0) =
                if E = Λ.E then (if Λ.g ≤ G_max j then f Λ.E Λ.g else 0) else 0 := by
              intro E
              by_cases hE : E = Λ.E
              · subst hE
                simp only [true_and, ↓reduceIte]
                rw [Finset.sum_ite_eq' _ Λ.g]
                by_cases hg : Λ.g ≤ G_max j
                · rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_Icc.mpr ⟨Λ.hg, hg⟩) h),
                      ite_eq_left_iff.mpr (fun h => absurd hg h)]
                · rw [ite_eq_right_iff.mpr (fun h => absurd (Finset.mem_Icc.mp h).2 hg),
                      ite_eq_right_iff.mpr (fun h => absurd h hg)]
              · simp [hE]
            simp_rw [hinner]
            rw [Finset.sum_ite_eq' _ Λ.E, ite_eq_left_iff.mpr (fun h => absurd hE_in h)]
          rw [hsingle]
          have hfirst : shellFn zz Λ j = if Λ.g ≤ G_max j then f Λ.E Λ.g else 0 := by
            by_cases hg : Λ.g ≤ G_max j
            · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]; exact hval_le hg
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]; exact hval_gt (by omega)
          rw [hfirst]
      rw [haux_gen (fun E g => pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j *
            (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
              (fun hh => (zz, hh) ∈ dualSet j E g)).card : ℝ))) Ls (fun Λ hΛ =>
        ⟨hmem_E Λ hΛ,
         fun _ => by dsimp only [shellFn]; rw [hfib_eq Λ.E Λ.g],
         fun hgt => hzero_big_g zz hzz Λ (List.mem_filter.mp hΛ).1 hgt⟩)]
      refine Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun g _ => ?_
      have hlen : (Ls.filter (fun Λ => decide (Λ.E = E ∧ Λ.g = g))).length ≤ (L_of zz).length :=
        (List.length_filter_le _ _).trans (List.length_filter_le _ _)
      have hlenR : ((Ls.filter (fun Λ => decide (Λ.E = E ∧ Λ.g = g))).length : ℝ) ≤ L_max :=
        (by exact_mod_cast hlen : _ ≤ ((L_of zz).length : ℝ)).trans (hL_max_le zz hzz)
      have hnn : 0 ≤ pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j *
          (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
            (fun hh => (zz, hh) ∈ dualSet j E g)).card : ℝ)) :=
        mul_nonneg (div_nonneg hpref0_nn (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg (by norm_num) j) (Nat.cast_nonneg _))
      calc ((Ls.filter (fun Λ => decide (Λ.E = E ∧ Λ.g = g))).length : ℝ) * _
          ≤ L_max * _ := mul_le_mul_of_nonneg_right hlenR hnn
        _ = _ := by ring
    calc (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum)
        ≤ ∑ zz ∈ OffQ, ∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
            pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max *
              (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
                (fun hh => (zz, hh) ∈ dualSet j E g)).card : ℝ))) := Finset.sum_le_sum hzz_group
      _ = ∑ E ∈ Finset.Icc 1 (min E_star D₁), ∑ g ∈ Finset.Icc 1 (G_max j),
            pref0 / (E : ℝ) * ((1 / 256 : ℝ) ^ j * (L_max *
              (∑ zz ∈ OffQ, (((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
                (fun hh => (zz, hh) ∈ dualSet j E g)).card : ℝ)))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ shellTotal j := by
          dsimp only [shellTotal]
          refine Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hLmax_nn) (pow_nonneg (by norm_num) j)) (div_nonneg hpref0_nn (Nat.cast_nonneg _))
          have hfib : (∑ zz ∈ OffQ, ((Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ) ×ˢ Finset.Icc (-(H_u j g : ℤ)) (H_u j g : ℤ)).filter
              (fun hh => (zz, hh) ∈ dualSet j E g)).card) ≤ (dualSet j E g).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) ?_ ?_
            · intro x hx; exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
            · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq; cases heq; rfl
          exact_mod_cast hfib
  -- Combine Step 2a and Step 2b via `tsum_geometric_two`!
  have hsum_step : (∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ =>
        |∑' n : ℤ × ℤ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η zz.1 zz.2 p| +
        |∑' n : ℤ × ℤ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2
            ((Λ.u₀ : ℝ) + (Λ.a₁₁ : ℝ) * (n.1 : ℝ), (Λ.v₀ : ℝ) + (Λ.a₂₁ : ℝ) * (n.1 : ℝ) + (Λ.a₂₂ : ℝ) * (n.2 : ℝ)) -
          (1 / (Λ.det : ℝ)) * ∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η zz.1 zz.2 p|).sum) ≤
      ∑' j : ℕ, shellTotal j := by
    calc _ ≤ ∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => ∑' j : ℕ, shellFn zz Λ j).sum := by
          refine Finset.sum_le_sum fun zz hzz => ?_
          have haux : ∀ (M : List SignedShearedLat) (f g : SignedShearedLat → ℝ),
              (∀ Λ ∈ M, f Λ ≤ g Λ) → (M.map f).sum ≤ (M.map g).sum := fun M f g hfg => by
            induction M with
            | nil => simp
            | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith [hfg a (List.mem_cons_self ..), ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
          exact haux _ _ _ fun Λ hΛ => hlat_pois zz hzz Λ (List.mem_filter.mp hΛ).1
      _ = ∑ zz ∈ OffQ, ∑' j : ℕ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum :=
          Finset.sum_congr rfl fun zz hzz => hswap_list zz hzz
      _ = ∑' j : ℕ, ∑ zz ∈ OffQ, (((L_of zz).filter (fun Λ => decide (Λ.E ≤ E_star))).map fun Λ => shellFn zz Λ j).sum :=
          (Summable.tsum_finsetSum hsumm_zz).symm
      _ ≤ ∑' j : ℕ, shellTotal j :=
          Summable.tsum_le_tsum hper_j (summable_sum hsumm_zz) hsumm_shellTotal
  calc _ ≤ ∑' j : ℕ, shellTotal j := hsum_step
    _ ≤ ∑' j : ℕ, K_shell * (1 / 2 : ℝ) ^ j :=
        hsumm_shellTotal.tsum_le_tsum hshellTotal_le ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K_shell)
    _ = K_shell * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ ≤ _ := by
        dsimp only [K_shell]
        have hlog_nn : 0 ≤ Real.log ((E_star : ℝ) + 2) := Real.log_nonneg (by linarith)
        have hnn : 0 ≤ C_f8 * C_df * C_div1 ^ 5 * C_log *
            ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
            (1 / (η ^ 8 * δ_ang ^ 137)) *
            ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) := by positivity
        have h1 : (2 * 10 ^ 24 : ℝ) ≤ 10 ^ 25 := by norm_num
        have hmul := mul_le_mul_of_nonneg_right h1 hnn
        have hL : (10 ^ 24 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) * 2 =
            (2 * 10 ^ 24 : ℝ) * (C_f8 * C_df * C_div1 ^ 5 * C_log *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))) := by ring
        have hR : (10 ^ 25 * C_f8 * C_df * C_div1 ^ 5 * C_log) *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) =
            (10 ^ 25 : ℝ) * (C_f8 * C_df * C_div1 ^ 5 * C_log *
              ((4 ^ k : ℝ) ^ 16 * (Q_bad : ℝ) ^ 12 * T_div ^ 7) *
              (1 / (η ^ 8 * δ_ang ^ 137)) *
              ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))) := by ring
        rw [hL, hR]; exact hmul

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
