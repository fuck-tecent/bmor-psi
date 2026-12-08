import Mathlib
import Conjectures.Goldbach.KcRadicalLargeConductorPrimes

namespace KcLem116V2

private lemma nat_mul_le_pow (N κ : ℕ) (hN : 2 ≤ N) (hκ : 1 ≤ κ) : N * κ ≤ N ^ κ := by
  induction κ with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have h1 : N * (m + 1) ≤ N ^ (m + 1) := ih (by omega)
      have h2 : N ≤ N ^ (m + 1) := by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc N * (m + 1 + 1) = N * (m + 1) + N := by ring
        _ ≤ N ^ (m + 1) + N ^ (m + 1) := Nat.add_le_add h1 h2
        _ = 2 * N ^ (m + 1) := by ring
        _ ≤ N * N ^ (m + 1) := Nat.mul_le_mul_right _ hN
        _ = N ^ (m + 1 + 1) := by ring

theorem main_v2 :
    ∀ (As A₀ C₀ : ℝ), 1 ≤ As → 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
        let L := Real.log (N : ℝ);
        (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ L ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
          ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), 8 * L ^ (As + A₀) < (χ.conductor : ℝ) →
            ∀ P : ℝ, Real.exp (L ^ ((4 : ℝ) / 5)) ≤ P → P ≤ (N : ℝ) →
              ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ → ∀ u₁ v₁ : ℕ, u₁ ≤ v₁ → P < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * P →
                ‖∑ p ∈ (Finset.Icc u₁ v₁).filter (fun p : ℕ => Nat.Prime p),
                  (χ (p : ZMod (N * κ))) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (u : ℂ) * Complex.I)‖ ≤
                  P * Real.exp (-(L ^ ((1 : ℝ) / 30))) := by
  intro As A₀ C₀ hAs hA0 hC0
  obtain ⟨C₃, hC3, hD3⟩ := KcRad.wt_deriv3
  obtain ⟨N₀, hN₀, hnum⟩ := KcRad.numeric (max As A₀) A₀ C₀ C₃ (le_trans hAs (le_max_left _ _)) hA0 hC0 hC3
  refine ⟨N₀, fun N hN _hN3 hrad κ hκ1 hκ inst χ hcond P hP1 hP2 u hu u₁ v₁ huv hu₁ hv₁ => ?_⟩
  obtain ⟨hL1, h8, hradlt, hδ1, hfin⟩ := hnum N hN
  have hδ : 0 < Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := Real.exp_pos _
  have hN3 : 3 ≤ N := le_trans hN₀ hN
  have huR : (8 : ℝ) < (u₁ : ℝ) := by linarith
  have hu8 : 8 ≤ u₁ := by exact_mod_cast huR.le
  have hpow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (As + A₀) :=
    Real.one_le_rpow hL1 (by linarith)
  have hcond1 : χ.conductor ≠ 1 := by
    intro h
    rw [h] at hcond
    norm_num at hcond
    linarith
  have hQ1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hQle : χ.conductor ≤ N ^ κ :=
    le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) χ.conductor_dvd_level)
      (nat_mul_le_pow N κ (by omega) hκ1)
  have hLAs : (Real.log (N : ℝ)) ^ As ≤ (Real.log (N : ℝ)) ^ (max As A₀) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLA0 : (Real.log (N : ℝ)) ^ A₀ ≤ (Real.log (N : ℝ)) ^ (max As A₀) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hrad' : ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ As := by
    simpa [Nat.cast_prod] using hrad
  have hmain : ‖∑ p ∈ (Finset.Icc u₁ v₁).filter Nat.Prime,
      (χ ((p : ℕ) : ZMod (N * κ)) : ℂ) * ((p : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
      P * Real.exp (-(Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)) := by
    apply KcRad.prime_sum_le_of_theta χ u₁ v₁ (by omega) huv u
    intro x hax hxb
    have hxR : (x : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hxb
    have haxR : (u₁ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
    have hcop : ∀ p ∈ Finset.Icc u₁ x, p.Prime → Nat.Coprime p (N * κ) := by
      intro p hp hpp
      apply Nat.Coprime.mul_right
      · rw [Nat.Prime.coprime_iff_not_dvd hpp]
        intro hdvd
        have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩
        have hd : p ∣ N.primeFactors.prod id := Finset.dvd_prod_of_mem id hmem
        have hpos : 0 < N.primeFactors.prod id :=
          Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
        have hle : p ≤ N.primeFactors.prod id := Nat.le_of_dvd hpos hd
        have hleR : (p : ℝ) ≤ ((N.primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hle
        have hap : (u₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        linarith
      · rw [Nat.Prime.coprime_iff_not_dvd hpp]
        intro hdvd
        have hle : p ≤ κ := Nat.le_of_dvd (by omega) hdvd
        have hleR : (p : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hle
        have hap : (u₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        linarith
    have key := KcRad.theta_bound_core C₃ hD3 χ hcond1 u₁ x hu8 hax (by linarith) hcop
      (Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)))) hδ hδ1 u
    have fin := hfin κ χ.conductor P u (x : ℝ) hκ hQ1 hQle hP1 hP2 hu (by linarith)
      (by linarith)
    exact key.trans fin
  refine le_trans (le_of_eq (congrArg norm ?_)) hmain
  refine Finset.sum_congr (by ext p; simp) fun p hp => ?_
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hcp : (p : ℂ) ^ ((u : ℂ) * Complex.I) =
      Complex.exp ((Real.log (p : ℝ) : ℂ) * (u : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
    have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.ofReal_log (Nat.cast_nonneg p)]
    rw [hlog, mul_assoc]
  rw [hcp]

end KcLem116V2

theorem Conjectures.Goldbach.KcTargetLem116CharactersLargeConductorV2 : (∀ (As A₀ C₀ : ℝ), 1 ≤ As → 0 < A₀ → 0 < C₀ →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    let L := Real.log (N : ℝ);
    (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ L ^ As →
    ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
      ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), 8 * L ^ (As + A₀) < (χ.conductor : ℝ) →
        ∀ P : ℝ, Real.exp (L ^ ((4 : ℝ) / 5)) ≤ P → P ≤ (N : ℝ) →
          ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ → ∀ u₁ v₁ : ℕ, u₁ ≤ v₁ → P < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * P →
            ‖∑ p ∈ (Finset.Icc u₁ v₁).filter (fun p : ℕ => Nat.Prime p),
              (χ (p : ZMod (N * κ))) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (u : ℂ) * Complex.I)‖ ≤
              P * Real.exp (-(L ^ ((1 : ℝ) / 30)))) := by
  classical
  exact KcLem116V2.main_v2
