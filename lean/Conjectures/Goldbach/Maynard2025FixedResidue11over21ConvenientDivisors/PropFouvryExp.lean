import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvryExpPart3
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropFouvryExp
theorem fouvry_exponential {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100) :
    ∃ (X₀ C_fouv : ℝ), 16 ≤ X₀ ∧ 0 < C_fouv ∧
      ∀ (a : ℤ), a ≠ 0 →
      ∀ (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        X₀ ≤ x → (1 : ℝ) / 2 ≤ Q → 1 ≤ R → 1 ≤ M → 16 ≤ N →
        Q ≤ x → R ≤ x → M ≤ x → N ≤ x →
        1 ≤ Δ → Δ ≤ N → 1 ≤ H₂ → (H₂ : ℝ) ≤ x ^ (4 : ℕ) →
        (a.natAbs : ℝ) ≤ x ^ (η / 100) →
        (H₂ : ℝ) * (a.natAbs : ℝ) * x ^ Erdos287.ClassicalDI.spectralLoss ≤
          Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2) →
        128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) ≤ x ^ (3 : ℕ) →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        RoughSupported (z0Param x) α →
        ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
          C_fouv * x ^ η * (N ^ 2 / Q) *
            (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
             (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
               ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
                (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
                ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
                (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
             (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)) := by
  obtain ⟨C_simp, hCsimp, hsimp⟩ := dispersionE2_simplify_fouvry
  obtain ⟨C_f, hCf, hpart⟩ := fouvry_partition_rough_pairs (ε := η / 6) (by positivity)
  obtain ⟨X_DI, C_DI, hXDI16, hCDI, hDI⟩ := fouvry_di_theorem12 (η := η / 4) (by positivity) (by linarith only [hη_le])
  obtain ⟨C_τ, hCτ, hτ_raw⟩ := divisors_rpow_le_rpow (B := 1) (ε := η / 24) (by norm_num) (by positivity)
  set K_τ : ℝ := max 1 (C_τ * (4 : ℝ) ^ (η / 24))
  set K_log : ℝ := 1 + 48 / η
  set X₀ : ℝ := max X_DI ((100 * 704 * Real.exp 6) ^ (4 : ℕ))
  set C_part : ℝ := Real.sqrt 80 * (Real.sqrt (36 * 24) * K_τ ^ 2 * (5 * K_log) +
    Real.sqrt (432 * K_log ^ 3) * (C_DI * 20000 * 102400 * K_τ ^ 4 * (4 * K_log)) ^ ((1 : ℝ) / 4))
  set C_fouv : ℝ := C_simp * (7 * K_log) * C_f * C_part + 10752 * Real.pi
  have hX₀16 : 16 ≤ X₀ := hXDI16.trans (le_max_left _ _)
  have hKτ1 : 1 ≤ K_τ := le_max_left _ _
  have hKlog_pos : 0 < K_log := by dsimp only [K_log]; positivity
  have hCpart_pos : 0 < C_part := by dsimp only [C_part]; positivity
  have hCfouv_pos : 0 < C_fouv := by dsimp only [C_fouv]; positivity
  refine ⟨X₀, C_fouv, hX₀16, hCfouv_pos, ?_⟩
  intro a ha x Q R M N Δ H₂ lam α hx hQ hR hM hN hQx hRx hMx hNx hΔ _hΔN hH₂ hH₂x ha_x hY_cond hW_cap hlam hα hrough
  have hx16 : 16 ≤ x := hX₀16.trans hx
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hx0 : 0 < x := by linarith only [hx16]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hN0 : 0 < N := by linarith only [hN]
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hH₂1 : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂

  by_cases h2NQ : 2 * N ≤ Q
  · rw [h5PropFouvryExp_dispersionE2_eq_zero_of_two_N_le_Q a Q R M N Δ H₂ lam α hQ (by linarith only [hN]) hΔ h2NQ, norm_zero]
    positivity
  have hQ2N : Q < 2 * N := lt_of_not_ge h2NQ
  have hx_DI : X_DI ≤ x := (le_max_left _ _).trans hx
  have hx_Y : max 16 ((100 * 704 * Real.exp 6) ^ (4 : ℕ)) ≤ x := max_le hx16 ((le_max_right _ _).trans hx)
  have hlogx_pow : 1 + Real.log x ≤ K_log * x ^ (η / 48) := by
    have h0 := h5PropFouvryExp_one_add_log_le_rpow_f (a := η / 48) (by positivity) hx1
    have h1 : 1 + 1 / (η / 48) = K_log := by dsimp only [K_log]; field_simp [hη.ne']
    rwa [h1] at h0
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hτ_box : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (4 * N ^ 2) ((H₂ : ℝ) * (4 * N)) →
      (m.divisors.card : ℝ) ≤ K_τ * x ^ (5 * η / 24) := by
    intro m hm hle
    have h4x5 : max (4 * N ^ 2) ((H₂ : ℝ) * (4 * N)) ≤ 4 * x ^ (5 : ℕ) := by
      refine max_le ?_ ?_
      · have h1 : N ^ 2 ≤ x ^ (5 : ℕ) := (pow_le_pow_left₀ hN0.le hNx 2).trans (pow_le_pow_right₀ hx1 (by norm_num))
        linarith only [h1]
      · have h1 := mul_le_mul hH₂x hNx hN0.le (pow_nonneg hx0.le 4)
        linarith only [h1, show x ^ (4 : ℕ) * x = x ^ (5 : ℕ) by ring]
    have hm_x : (m : ℝ) ≤ 4 * x ^ (5 : ℕ) := hle.trans h4x5
    have h0 : (m.divisors.card : ℝ) ≤ C_τ * (m : ℝ) ^ (η / 24) := by
      simpa only [Real.rpow_one] using hτ_raw m hm
    have h1 : (m : ℝ) ^ (η / 24) ≤ (4 : ℝ) ^ (η / 24) * x ^ (5 * η / 24) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_x (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hx0.le 5), ← Real.rpow_natCast x 5, ← Real.rpow_mul hx0.le]
      congr 2; push_cast; ring
    have h2 : (m.divisors.card : ℝ) ≤ (C_τ * (4 : ℝ) ^ (η / 24)) * x ^ (5 * η / 24) :=
      h0.trans ((mul_le_mul_of_nonneg_left h1 hCτ.le).trans_eq (by ring))
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hx0.le _))
  set TermD : ℝ := Real.sqrt (Q * (H₂ : ℝ) / N ^ 2)
  set TermO : ℝ := (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
    ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
     (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
     ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
     (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4))
  set B_unif : ℝ := C_f * C_part * x ^ (5 * η / 6) * (N ^ 2 / Q) * (TermD + TermO)
  have hBunif_nn : 0 ≤ B_unif := by dsimp only [B_unif, TermD, TermO]; positivity

  set S_N : Finset (ℕ × ℕ) := (dyadicIoc N ×ˢ dyadicIoc N).filter
    (fun p => Nat.Coprime p.1 p.2 ∧ IsRoughGt (z0Param x) p.1 ∧ IsRoughGt (z0Param x) p.2)
  have hSN_hyp : ∀ p ∈ S_N, 1 ≤ p.1 ∧ p.1 ≤ ⌊2 * N⌋₊ ∧ 1 ≤ p.2 ∧ p.2 ≤ ⌊2 * N⌋₊ ∧
      Nat.Coprime p.1 p.2 ∧ IsRoughGt (z0Param x) p.1 ∧ IsRoughGt (z0Param x) p.2 := by
    intro p hp
    obtain ⟨hp_prod, hcop, hr1, hr2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_prod
    exact ⟨by have := (Finset.mem_Ioc.mp h1).1; omega, (Finset.mem_Ioc.mp h1).2,
      by have := (Finset.mem_Ioc.mp h2).1; omega, (Finset.mem_Ioc.mp h2).2, hcop, hr1, hr2⟩
  obtain ⟨J, parts, hJ_le, hunique, hsub_SN, hcross⟩ := hpart x N S_N hx16 (by linarith only [hN]) hNx hSN_hyp

  have hB_ok : ∀ (ξ : ℝ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
              Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
            (lam q r₁ * starRingEnd ℂ (lam q r₂) *
              SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                  (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Finset.Icc 1 H₂,
                  SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                  SwitchSqrt.eC (
                    (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                        ((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)) *
                      ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                    ((n₁ * r₂ : ℕ) : ℝ))‖ ≤ B_unif := by
    intro ξ σ hσ
    set Qset : Finset ℕ := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
    set Triples : Finset (ℕ × ℕ × ℕ) := (Qset ×ˢ (dyadicIoc R ×ˢ dyadicIoc R)).filter
      (fun t => Nat.Coprime t.2.1 a.natAbs ∧ Nat.Coprime t.2.2 a.natAbs ∧
        Nat.Coprime t.2.1 t.2.2 ∧ Nat.Coprime t.2.2 t.1)
    let coeffT : ℕ × ℕ × ℕ → ℂ := fun t =>
      ((SwitchSqrt.bumpFun ((t.1 : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (t.1 : ℝ))) *
      (lam t.1 t.2.1 * starRingEnd ℂ (lam t.1 t.2.2) *
        SwitchSqrt.eC (-(ξ * Real.log (t.2.1 : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (t.2.2 : ℝ))) /
        ((t.1 * t.2.1 * t.2.2 : ℕ) : ℂ))
    let c_coeff : ℕ × ℕ → ℕ → ℂ := fun p h =>
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then α p.1 * starRingEnd ℂ (α p.2) * SwitchSqrt.eC (ξ * Real.log (h : ℝ)) else 0
    let Z_of : Finset (ℕ × ℕ) → ℕ × ℕ × ℕ → ℂ := fun Pset t =>
      ∑ p ∈ Pset.filter (fun p =>
          Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|),
        ∑ h ∈ Finset.Icc 1 H₂,
          if Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2 then
            c_coeff p h * SwitchSqrt.eC (
              (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (h5PropFouvryExp_kQuot t.1 p : ℝ)) *
                ((((p.2 * t.2.1 : ℕ) : ZMod (p.1 * t.2.2))⁻¹).val : ℝ)) / ((p.1 * t.2.2 : ℕ) : ℝ))
          else 0
    have hsplit_J :
        (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) *
          ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
            ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
              (lam q r₁ * starRingEnd ℂ (lam q r₂) *
                SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
              ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
                ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                    Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                    (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                  α n₁ * starRingEnd ℂ (α n₂) *
                  ∑ h ∈ Finset.Icc 1 H₂,
                    SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                    SwitchSqrt.eC (
                      (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                          ((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)) *
                        ((((n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                      ((n₁ * r₂ : ℕ) : ℝ))) =
        ∑ j : Fin J, ∑ t ∈ Triples, coeffT t * Z_of (parts j) t := by
      have hQ_drop : ∀ (F : ℕ → ℂ),
          (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) * F q) =
          ∑ q ∈ Qset,
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (q : ℝ))) * F q := by
        intro F
        have hsub : Qset ⊆ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs) := fun q hq => by
          obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨h1, h2⟩
        symm
        refine Finset.sum_subset hsub fun q hq hnot => ?_
        have hq_le : (q : ℝ) ≤ Q / 2 := by
          by_contra hgt; push Not at hgt
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
          exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hgt⟩)
        have hbf : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 :=
          SwitchSqrt.bumpFun_eq_zero_of_le (by rw [div_le_iff₀ hQ0]; linarith only [hq_le])
        simp [hbf]
      rw [hQ_drop]
      have hinner_eq : ∀ t : ℕ × ℕ × ℕ,
          (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (t.1 * t.2.1)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                Nat.Coprime n₂ (t.1 * t.2.2) ∧ Nat.Coprime n₁ n₂ ∧
                (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Finset.Icc 1 H₂,
                SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                SwitchSqrt.eC (
                  (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                      ((((n₂ : ℤ) - (n₁ : ℤ)) / (t.1 : ℤ) : ℤ) : ℝ)) *
                    ((((n₂ * t.2.1 : ℕ) : ZMod (n₁ * t.2.2))⁻¹).val : ℝ)) /
                  ((n₁ * t.2.2 : ℕ) : ℝ))) =
          ∑ j : Fin J, Z_of (parts j) t := by
        intro t
        let termP : ℕ × ℕ → ℂ := fun p =>
          if Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧
              Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)| ∧ Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2 then
            ∑ h ∈ Finset.Icc 1 H₂, c_coeff p h * SwitchSqrt.eC (
              (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (h5PropFouvryExp_kQuot t.1 p : ℝ)) *
                ((((p.2 * t.2.1 : ℕ) : ZMod (p.1 * t.2.2))⁻¹).val : ℝ)) / ((p.1 * t.2.2 : ℕ) : ℝ))
          else 0
        have hlhs : (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (t.1 * t.2.1)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                  Nat.Coprime n₂ (t.1 * t.2.2) ∧ Nat.Coprime n₁ n₂ ∧
                  (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Finset.Icc 1 H₂,
                  SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                  SwitchSqrt.eC (
                    (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                        ((((n₂ : ℤ) - (n₁ : ℤ)) / (t.1 : ℤ) : ℤ) : ℝ)) *
                      ((((n₂ * t.2.1 : ℕ) : ZMod (n₁ * t.2.2))⁻¹).val : ℝ)) /
                    ((n₁ * t.2.2 : ℕ) : ℝ))) =
            ∑ p ∈ S_N, termP p := by
          rw [show (∑ p ∈ S_N, termP p) = ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
                if Nat.Coprime n₁ n₂ ∧ IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂ then termP (n₁, n₂) else 0 by
            dsimp only [S_N]; rw [Finset.sum_filter, Finset.sum_product]]
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
          have hpush : (if Nat.Coprime n₁ (t.1 * t.2.1) then
                ∑ n₂ ∈ dyadicIoc N,
                  if Nat.Coprime n₂ (t.1 * t.2.2) ∧ Nat.Coprime n₁ n₂ ∧
                      (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| then
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Finset.Icc 1 H₂,
                      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                      SwitchSqrt.eC (
                        (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                            ((((n₂ : ℤ) - (n₁ : ℤ)) / (t.1 : ℤ) : ℤ) : ℝ)) *
                          ((((n₂ * t.2.1 : ℕ) : ZMod (n₁ * t.2.2))⁻¹).val : ℝ)) /
                        ((n₁ * t.2.2 : ℕ) : ℝ))
                  else 0
              else 0) =
              ∑ n₂ ∈ dyadicIoc N,
                if Nat.Coprime n₁ (t.1 * t.2.1) ∧ Nat.Coprime n₂ (t.1 * t.2.2) ∧ Nat.Coprime n₁ n₂ ∧
                    (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| then
                  α n₁ * starRingEnd ℂ (α n₂) *
                  ∑ h ∈ Finset.Icc 1 H₂,
                    SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                    SwitchSqrt.eC (
                      (-((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) *
                          ((((n₂ : ℤ) - (n₁ : ℤ)) / (t.1 : ℤ) : ℤ) : ℝ)) *
                        ((((n₂ * t.2.1 : ℕ) : ZMod (n₁ * t.2.2))⁻¹).val : ℝ)) /
                      ((n₁ * t.2.2 : ℕ) : ℝ))
                else 0 := by
            by_cases h1 : Nat.Coprime n₁ (t.1 * t.2.1)
            · rw [ite_eq_left h1]
              exact Finset.sum_congr rfl fun n₂ _ => by simp only [eq_true h1, true_and]
            · rw [ite_eq_right h1]
              exact (Finset.sum_eq_zero fun n₂ _ => by simp only [eq_false h1, false_and, ↓reduceIte]).symm
          rw [hpush]
          refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
          have hn1_pos : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn₁).1; omega
          have hn2_pos : 1 ≤ n₂ := by have := (Finset.mem_Ioc.mp hn₂).1; omega
          dsimp only [termP]
          by_cases hr1 : IsRoughGt (z0Param x) n₁
          · by_cases hr2 : IsRoughGt (z0Param x) n₂
            · simp only [Nat.coprime_mul_iff_right]
              by_cases hA : (Nat.Coprime n₁ t.1 ∧ Nat.Coprime n₁ t.2.1) ∧
                  (Nat.Coprime n₂ t.1 ∧ Nat.Coprime n₂ t.2.2) ∧ Nat.Coprime n₁ n₂ ∧
                  (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|
              · have hB : Nat.Coprime n₁ n₂ ∧ IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂ :=
                  ⟨hA.2.2.1, hr1, hr2⟩
                have hC : Nat.Coprime n₁ t.1 ∧ Nat.Coprime n₂ t.1 ∧ (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                    Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ Nat.Coprime n₁ t.2.1 ∧ Nat.Coprime n₂ t.2.2 :=
                  ⟨hA.1.1, hA.2.1.1, hA.2.2.2.1, hA.2.2.2.2, hA.1.2, hA.2.1.2⟩
                rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, Finset.mul_sum]
                refine Finset.sum_congr rfl fun h _ => by
                  dsimp only [c_coeff, h5PropFouvryExp_kQuot]; simp only [hn1_pos, hn2_pos, and_self, ↓reduceIte]; ring
              · rw [ite_eq_right hA]
                by_cases hB : Nat.Coprime n₁ n₂ ∧ IsRoughGt (z0Param x) n₁ ∧ IsRoughGt (z0Param x) n₂
                · have hC : ¬ (Nat.Coprime n₁ t.1 ∧ Nat.Coprime n₂ t.1 ∧ (t.1 : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ Nat.Coprime n₁ t.2.1 ∧ Nat.Coprime n₂ t.2.2) :=
                    fun h => hA ⟨⟨h.1, h.2.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2.2⟩, hB.1, h.2.2.1, h.2.2.2.1⟩
                  rw [ite_eq_left hB, ite_eq_right hC]
                · rw [ite_eq_right hB]
            · have hα2 : α n₂ = 0 := by by_contra hne; exact hr2 (hrough n₂ hne)
              simp [hr2, hα2]
          · have hα1 : α n₁ = 0 := by by_contra hne; exact hr1 (hrough n₁ hne)
            simp [hr1, hα1]
        have hrhs : (∑ j : Fin J, Z_of (parts j) t) = ∑ p ∈ S_N, termP p := by
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J))) parts := by
            intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro p hp1 hp2
            exact hne ((hunique p (hsub_SN j₁ hp1)).unique hp1 hp2)
          have hbi : (Finset.univ : Finset (Fin J)).biUnion parts = S_N := by
            ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun ⟨j, hj⟩ => hsub_SN j hj, fun hp => let ⟨j, hj, _⟩ := hunique p hp; ⟨j, hj⟩⟩
          rw [← hbi, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [Z_of, termP]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hA : Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|
          · by_cases hB : Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2
            · have hAB : Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧
                  Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)| ∧ Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2 :=
                ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2⟩
              rw [ite_eq_left hA, ite_eq_left hAB]
              exact Finset.sum_congr rfl fun h _ => ite_eq_left hB
            · have hAB : ¬ (Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧
                  Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)| ∧ Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2) :=
                fun h => hB ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
              rw [ite_eq_left hA, ite_eq_right hAB]
              exact Finset.sum_eq_zero fun h _ => ite_eq_right hB
          · have hAB : ¬ (Nat.Coprime p.1 t.1 ∧ Nat.Coprime p.2 t.1 ∧ (t.1 : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧
                Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)| ∧ Nat.Coprime p.1 t.2.1 ∧ Nat.Coprime p.2 t.2.2) :=
              fun h => hA ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            rw [ite_eq_right hA, ite_eq_right hAB]
        exact hlhs.trans hrhs.symm
      rw [Finset.sum_comm]
      trans (∑ t ∈ Triples, coeffT t * ∑ j : Fin J, Z_of (parts j) t)
      · trans (∑ q ∈ Qset, ∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R,
            if Nat.Coprime r₁ a.natAbs ∧ Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q then
              coeffT (q, r₁, r₂) * ∑ j : Fin J, Z_of (parts j) (q, r₁, r₂)
            else 0)
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          by_cases h1 : Nat.Coprime r₁ a.natAbs
          · rw [ite_eq_left h1, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            by_cases h2 : Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q
            · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
              dsimp only [coeffT]
              rw [hinner_eq (q, r₁, r₂)]; ring
            · have hnot : ¬ (Nat.Coprime r₁ a.natAbs ∧ Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) :=
                fun h => h2 h.2
              rw [ite_eq_right h2, ite_eq_right hnot]
          · rw [ite_eq_right h1]
            exact (Finset.sum_eq_zero fun r₂ _ => ite_eq_right (fun h => h1 h.1)).symm
        · symm
          dsimp only [Triples]
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_product _ _ _
      · refine Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
    rw [hsplit_J]
    have hQ_props3 : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ) ∧ q ≤ ⌊3 * Q⌋₊ + 1 := fun q hq =>
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2.2,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
    have hper_j : ∀ j : Fin J, ‖∑ t ∈ Triples, coeffT t * Z_of (parts j) t‖ ≤
        C_part * x ^ (2 * η / 3) * (N ^ 2 / Q) * (TermD + TermO) := fun j => by
      have hPj_sub : ∀ p ∈ parts j, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N ∧ Nat.Coprime p.1 p.2 := fun p hp => by
        obtain ⟨hp_p, hcop, _, _⟩ := Finset.mem_filter.mp (hsub_SN j hp)
        exact ⟨(Finset.mem_product.mp hp_p).1, (Finset.mem_product.mp hp_p).2, hcop⟩
      exact h5PropFouvryExp_fouvry_single_part_bound hη hη_le hCDI hKτ1 hKlog_pos ha hσ hx_Y hQ hR hN hQ2N hRx hNx hΔ hH₂ hH₂x
        ha_x hY_cond hW_cap hlogx_pow hτ_box
        (fun U V W neg B' hU hV hW hR' hRx' hUx' hVx' hWx' hY' =>
          hDI x R U V W neg B' hx_DI hU hV hW hR' hRx' hUx' hVx' hWx' hY')
        hQ_props3 hPj_sub (hcross j) hlam hα
    have hsum_J : ‖∑ j : Fin J, ∑ t ∈ Triples, coeffT t * Z_of (parts j) t‖ ≤
        ∑ _j : Fin J, C_part * x ^ (2 * η / 3) * (N ^ 2 / Q) * (TermD + TermO) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hper_j j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_J
    have hfin := mul_le_mul_of_nonneg_right hJ_le (show 0 ≤ C_part * x ^ (2 * η / 3) * (N ^ 2 / Q) * (TermD + TermO) by
      dsimp only [TermD, TermO]; positivity)
    refine hsum_J.trans (hfin.trans_eq ?_)
    have hx_add : x ^ (η / 6) * x ^ (2 * η / 3) = x ^ (5 * η / 6) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    dsimp only [B_unif]
    calc C_f * x ^ (η / 6) * (C_part * x ^ (2 * η / 3) * (N ^ 2 / Q) * (TermD + TermO))
        = C_f * C_part * (x ^ (η / 6) * x ^ (2 * η / 3)) * (N ^ 2 / Q) * (TermD + TermO) := by ring
      _ = _ := by rw [hx_add]

  have hmain := hsimp a x Q R M N Δ H₂ lam α B_unif hx16 hQ (by linarith only [hR]) hM (by linarith only [hN])
    hQx hRx hMx hNx hH₂x hBunif_nn hlam hα hB_ok
  have hterm1 : C_simp * (6 * Real.log x + 1) * B_unif ≤
      (C_simp * (7 * K_log) * C_f * C_part) * x ^ η * (N ^ 2 / Q) * (TermD + TermO) := by
    have h61 : 6 * Real.log x + 1 ≤ (7 * K_log) * x ^ (η / 48) :=
      (by linarith only [hlogx_nn] : 6 * Real.log x + 1 ≤ 7 * (1 + Real.log x)).trans
        ((mul_le_mul_of_nonneg_left hlogx_pow (by norm_num)).trans_eq (by ring))
    have hx_le : x ^ (η / 48) * x ^ (5 * η / 6) ≤ x ^ η := by
      rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
    have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h61 hCsimp.le) hBunif_nn
    have hm2 := mul_le_mul_of_nonneg_left hx_le (show 0 ≤ C_simp * (7 * K_log) * C_f * C_part * (N ^ 2 / Q) * (TermD + TermO) by
      dsimp only [TermD, TermO]; positivity)
    refine hm1.trans ((le_of_eq (by dsimp only [B_unif]; ring)).trans (hm2.trans_eq (by ring)))
  have hterm2 : (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / Q + 1)) / (Q * R ^ 2) ≤
      (10752 * Real.pi) * x ^ η * (N ^ 2 / Q) * ((H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)) := by
    have h4NQ : 4 * N / Q + 1 ≤ 6 * N / Q := by
      have h1 : (1 : ℝ) ≤ 2 * N / Q := by rw [one_le_div hQ0]; linarith only [hQ2N]
      have h2 : 6 * N / Q = 4 * N / Q + 2 * N / Q := by ring
      linarith only [h1, h2]
    have ha_xη : (a.natAbs : ℝ) ≤ x ^ η :=
      ha_x.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη]))
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_xη (by positivity : 0 ≤ 1792 * Real.pi)) (sq_nonneg (H₂ : ℝ)))
      h4NQ (by positivity) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ Q * R ^ 2 by positivity)
    refine hdiv.trans_eq ?_
    field_simp [hQ0.ne', hR0.ne', hN0.ne']; ring
  refine hmain.trans ((add_le_add hterm1 hterm2).trans ?_)
  have hnn1 : 0 ≤ (C_simp * (7 * K_log) * C_f * C_part) * x ^ η * (N ^ 2 / Q) * ((H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)) := by positivity
  have hnn2 : 0 ≤ (10752 * Real.pi) * x ^ η * (N ^ 2 / Q) * (TermD + TermO) := by dsimp only [TermD, TermO]; positivity
  dsimp only [C_fouv]
  linarith only [hnn1, hnn2]

end PropFouvryExp

end Conjectures.Goldbach.Maynard11over21

