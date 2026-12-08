import Mathlib
import Conjectures.Goldbach.KcRadicalLargeConductorPrimes

namespace KcRadV2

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

theorem main_v2 : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ C₀ : ℝ, 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
          8 * (Real.log (N : ℝ)) ^ (As + A₀) < (χ.conductor : ℝ) →
        ∀ Pp : ℝ, Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ≤ Pp → Pp ≤ (N : ℝ) →
        ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ →
        ∀ a b : ℕ, Pp < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * Pp →
        ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
          (χ ((p : ℕ) : ZMod (N * κ)) : ℂ) * ((p : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
          Pp * Real.exp (-(Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := by
  intro rad As hAs A₀ C₀ hA0 hC0
  obtain ⟨C₃, hC3, hD3⟩ := KcRad.wt_deriv3
  obtain ⟨N₀, hN₀, hnum⟩ := KcRad.numeric (max As A₀) A₀ C₀ C₃ (le_trans hAs (le_max_left _ _)) hA0 hC0 hC3
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hrad κ hκ1 hκ inst χ hcond Pp hPp1 hPp2 u hu a b ha hab hb
  obtain ⟨hL1, h8, hradlt, hδ1, hfin⟩ := hnum N hN
  have hδ : 0 < Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := Real.exp_pos _
  have hN3 : 3 ≤ N := le_trans hN₀ hN
  have haR : (8 : ℝ) < (a : ℝ) := by linarith
  have ha8 : 8 ≤ a := by exact_mod_cast haR.le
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
  apply KcRad.prime_sum_le_of_theta χ a b (by omega) hab u
  intro x hax hxb
  have hxR : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
  have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
  have hcop : ∀ p ∈ Finset.Icc a x, p.Prime → Nat.Coprime p (N * κ) := by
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
      have hap : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      have hradeq : rad N = ((N.primeFactors.prod id : ℕ) : ℝ) := rfl
      linarith
    · rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hdvd
      have hle : p ≤ κ := Nat.le_of_dvd (by omega) hdvd
      have hleR : (p : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hle
      have hap : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      linarith
  have key := KcRad.theta_bound_core C₃ hD3 χ hcond1 a x ha8 hax (by linarith) hcop
    (Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)))) hδ hδ1 u
  have fin := hfin κ χ.conductor Pp u (x : ℝ) hκ hQ1 hQle hPp1 hPp2 hu (by linarith)
    (by linarith)
  exact key.trans fin

end KcRadV2

theorem Conjectures.Goldbach.KcRadicalLargeConductorPrimesV2 : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ C₀ : ℝ, 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
          8 * (Real.log (N : ℝ)) ^ (As + A₀) < (χ.conductor : ℝ) →
        ∀ Pp : ℝ, Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ≤ Pp → Pp ≤ (N : ℝ) →
        ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ →
        ∀ a b : ℕ, Pp < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * Pp →
        ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
          (χ ((p : ℕ) : ZMod (N * κ)) : ℂ) * ((p : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
          Pp * Real.exp (-(Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := by
  exact KcRadV2.main_v2
