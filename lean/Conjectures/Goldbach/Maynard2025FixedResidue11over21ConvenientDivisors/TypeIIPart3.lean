import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPart2
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
lemma h5TypeII_vaughan_term3_pieceA_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sep2 C_comb x_sep2 x Q₁ Q₂ N M : ℝ} {k₀ C_K2 L' U' U : ℕ}
    {C_mu C_lam C_conv C_SW_all : ℝ → ℝ} {f_μ f_Λ β : ℕ → ℂ}
    (_hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsep2Pos : 0 < C_sep2) (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep2Le : (A + 4) + (3 * C_K2 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_mu A') (max (C_lam A') (C_conv A')))
    (hCmuPos : ∀ A', 0 < C_mu A') (hClamPos : ∀ A', 0 < C_lam A')
    (hxSep2 : x_sep2 ≤ x) (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hL'1 : 1 ≤ L')
    (hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ))
    (hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ))
    (hUge10 : x ^ ((1 : ℝ) / 10) ≤ (U : ℝ))
    (hUge3 : (3 : ℝ) ≤ (U : ℝ)) (hUge1 : (1 : ℝ) ≤ (U : ℝ))
    (hKℓLe : ((Nat.log 2 U' + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hNormμ : ∀ d, ‖f_μ d‖ ≤ 1) (hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ)
    (hSWmu : ∀ D' : ℝ, 3 ≤ D' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_mu D' f_μ)
    (hSW_fΛ : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ)
    (hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀)
    (hSep2 : ∀ (x' Q₁' Q₂' D_s K_s M' C_box : ℝ) (L'' U'' : ℕ) (f₁ f₂ β' : ℕ → ℂ),
      x_sep2 ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s → x' ^ ((1 : ℝ) / 10) ≤ K_s → 1 ≤ M' → D_s * K_s * M' ≤ (2 * c₂) * x' →
      1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ m ∈ dyadicIoc M',
        ‖f₁ d * f₂ k * β' m‖ ≤ ((d * k * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ K₁ K₂ M₁ M₂ : ℕ,
        ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ → ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ →
        ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
              f₁ d * f₂ k * β' m * apWeightC a (q₁ * q₂) (d * k * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 4) + (3 * C_K2 : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ m ∈ dyadicIoc M',
            if d * k ∈ Finset.Icc L'' U'' then f₁ d * f₂ k * β' m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ ≤
        (C_sep2 + C_box) * x' / (Real.log x') ^ (A + 4))
    (hCombBox : ∀ (x' Q₁' Q₂' R_s S_s M' : ℝ) (k_R k_S : ℕ) (f_R f_S β' : ℕ → ℂ),
      16 ≤ x' → MaynardModuliRegion x' ε Q₁' Q₂' →
      x' ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁' * Q₂' →
      1 ≤ k_R → k_R ≤ 2 → 1 ≤ k_S → k_S ≤ 2 →
      1 ≤ R_s → 1 ≤ S_s → 1 ≤ M' →
      (c₁ / 8) * x' ≤ R_s * S_s * M' → R_s * S_s * M' ≤ (4 * c₂) * x' →
      x' ^ (2 * internalEps ε) * (Q₁' * Q₂') ≤ R_s * S_s →
      R_s * S_s ≤ x' ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
      (4 * (R_s * S_s)) ^ ((1 : ℝ) / 4) ≤ R_s →
      (4 * (R_s * S_s)) ^ ((1 : ℝ) / 4) ≤ S_s →
      DivisorBounded B_comb f_R → DivisorBounded B_comb f_S → DivisorBounded B_comb β' →
      RoughSupported (z0Param x') f_R → RoughSupported (z0Param x') f_S →
      (∀ i' ∈ Finset.range k_R, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * R_s) f_R) →
      (∀ j' ∈ Finset.range k_S, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * S_s) f_S) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ Finset.Ioc ⌊R_s⌋₊ ⌊(2 : ℝ) ^ k_R * R_s⌋₊,
            ∑ ℓ ∈ Finset.Ioc ⌊S_s⌋₊ ⌊(2 : ℝ) ^ k_S * S_s⌋₊,
              ∑ m ∈ dyadicIoc M', f_R u * f_S ℓ * β' m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖ ≤
        C_comb * x' / (Real.log x') ^ A_box) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
          if d * k ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) ≤
    16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) := by
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  have h8rt : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
  let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
  let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
  have hDyadA : ∀ q : ℕ,
      (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
        if d * k ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0) =
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
          if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a q (d * k * m) else 0 := by
    intro q
    have hIoc : Finset.Ioc U U' = Finset.Ioc ⌊(U : ℝ)⌋₊ U' := by simp
    rw [hIoc, h5TypeII_sum_Ioc_eq_sum_dyadic_filter hUge1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hIn : ∀ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)),
        (if d ≤ U' then ∑ k ∈ Finset.Ioc ⌊(U : ℝ)⌋₊ U',
          if d * k ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_ℓ, ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
          if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a q (d * k * m) else 0 := by
      intro d _
      rw [h5TypeII_sum_Ioc_eq_sum_dyadic_filter hUge1]
      by_cases hdU' : d ≤ U'
      · simp only [hdU', ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hkU' : k ≤ U'
        · simp only [hkU', g_D, g_K, hdU', ↓reduceIte]; split_ifs
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          · simp
        · simp only [hkU', g_K, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
      · simp only [hdU', g_D, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
  have hEachA : ∀ i ∈ Finset.range K_ℓ, ∀ j ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
            if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) ≤
      (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4) := by
    intro i _ j _
    let D_s : ℝ := (2 : ℝ) ^ i * (U : ℝ)
    let K_s : ℝ := (2 : ℝ) ^ j * (U : ℝ)
    have hDgeU : (U : ℝ) ≤ D_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num); dsimp [D_s]; nlinarith only [this, hUge1]
    have hKgeU : (U : ℝ) ≤ K_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); dsimp [K_s]; nlinarith only [this, hUge1]
    have hD1 : 1 ≤ D_s := hUge1.trans hDgeU
    have hK1 : 1 ≤ K_s := hUge1.trans hKgeU
    by_cases hAct : N / 4 ≤ D_s * K_s ∧ D_s * K_s ≤ 2 * N
    · obtain ⟨hDKlo, hDKhi⟩ := hAct
      have hBd : ∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ m ∈ dyadicIoc M,
          ‖g_D d * g_K k * β m‖ ≤ ((d * k * m).divisors.card : ℝ) ^ k₀ := by
        intro d hd k hk m hm
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have h1 : ‖g_D d‖ ≤ 1 := by dsimp [g_D]; split_ifs; exact hNormμ d; simp
        have h2 : ‖g_K k‖ ≤ 1 := by dsimp [g_K]; split_ifs; exact hNormΛ k; simp
        rw [norm_mul, norm_mul]
        calc _ ≤ (1 * 1) * ((d * k * m).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
                (hβk0 m hm (d * k * m) (dvd_mul_left m (d * k)) (Nat.mul_pos (Nat.mul_pos hd1 hk1) hm1)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine hSep2 x Q₁ Q₂ D_s K_s M C_comb L' U' g_D g_K β
        hxSep2 hQ1 hQ2 hQ34 hD1 (hUge10.trans hKgeU) hM1 (by nlinarith only [hDKhi, hNMhi, hM1]) hL'1 hCcombPos.le hBd ?_
      intro D₁ D₂ K₁ K₂ M₁ M₂ hD1' hD2' hK1' hK2' hM1' hM2'
      let I_D := Finset.Icc D₁ (min D₂ U')
      let I_K := Finset.Icc K₁ (min K₂ U')
      let I_M := Finset.Icc M₁ M₂
      let f_R : ℕ → ℂ := fun d => if d ∈ I_D then f_μ d else 0
      let f_S : ℕ → ℂ := fun k => if k ∈ I_K then f_Λ k else 0
      let β' : ℕ → ℂ := fun m => if m ∈ I_M then β m else 0
      have hSubD : I_D ⊆ Finset.Ioc ⌊D_s⌋₊ ⌊(2 : ℝ) ^ 1 * D_s⌋₊ := fun d hd => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hD1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hD2')⟩
      have hSubK : I_K ⊆ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊ := fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hK2')⟩
      have hSubM : I_M ⊆ dyadicIoc M := fun m hm =>
        Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1' (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hM2'⟩
      have hEqC : ∀ q : ℕ,
          (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
            g_D d * g_K k * β m * apWeightC a q (d * k * m)) =
          ∑ d ∈ Finset.Ioc ⌊D_s⌋₊ ⌊(2 : ℝ) ^ 1 * D_s⌋₊,
            ∑ k ∈ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊,
              ∑ m ∈ dyadicIoc M, f_R d * f_S k * β' m * apWeightC a q (d * k * m) := fun q => by
        have hTrim :
            (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
              g_D d * g_K k * β m * apWeightC a q (d * k * m)) =
            ∑ d ∈ I_D, ∑ k ∈ I_K, ∑ m ∈ I_M, f_μ d * f_Λ k * β m * apWeightC a q (d * k * m) := by
          symm; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left D₂ U'))]
          · refine Finset.sum_congr rfl fun d hd => ?_
            have hdU' : d ≤ U' := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left K₂ U'))]
            · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m _ => ?_
              have hkU' : k ≤ U' := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
              simp only [g_D, g_K, hdU', hkU', ↓reduceIte]
            · intro k hk hNot
              have hgt : ¬ k ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_min (Finset.mem_Icc.mp hk).2 h⟩)
              exact Finset.sum_eq_zero fun m _ => by simp only [g_K, hgt, ↓reduceIte, mul_zero, zero_mul]
          · intro d hd hNot
            have hgt : ¬ d ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_min (Finset.mem_Icc.mp hd).2 h⟩)
            exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by simp only [g_D, hgt, ↓reduceIte, zero_mul]
        rw [hTrim]; symm; rw [← Finset.sum_subset hSubD]
        · refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_subset hSubK]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [← Finset.sum_subset hSubM]
            · exact Finset.sum_congr rfl fun m hm => by simp only [f_R, f_S, β', hd, hk, hm, ↓reduceIte]
            · intro m _ hmNot; simp only [β', hmNot, ↓reduceIte, mul_zero, zero_mul]
          · intro k _ hkNot; exact Finset.sum_eq_zero fun m _ => by simp only [f_S, hkNot, ↓reduceIte, mul_zero, zero_mul]
        · intro d _ hdNot; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by simp only [f_R, hdNot, ↓reduceIte, zero_mul]
      simp_rw [hEqC]
      have h4DK : (4 * (D_s * K_s)) ^ ((1 : ℝ) / 4) ≤ 2 * N ^ ((1 : ℝ) / 4) := by
        have h1 : (4 * (D_s * K_s)) ^ ((1 : ℝ) / 4) ≤ (8 * N) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hDKhi]) (by norm_num)
        have h2 : (8 * N) ^ ((1 : ℝ) / 4) = (8 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by linarith only [hNge1])
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h8rt (Real.rpow_nonneg (by linarith only [hNge1]) _))
      have hQDK : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ D_s * K_s := by
        calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 4) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
              have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 4 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
              have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
              nlinarith only [h1, hnn]
          _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 4 := by
              rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
          _ ≤ N / 4 := div_le_div_of_nonneg_right hNlo (by norm_num)
          _ ≤ D_s * K_s := hDKlo
      have hDK47 : D_s * K_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
        calc D_s * K_s ≤ 2 * N := hDKhi
          _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
              mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
          _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
      have hD2x : D_s ≤ 2 * x := by
        have : D_s ≤ D_s * K_s := by nlinarith only [hD1, hK1]
        linarith only [this, hDKhi, h4Nle2x, hNge1]
      have hK2x : K_s ≤ 2 * x := by
        have : K_s ≤ D_s * K_s := by nlinarith only [hD1, hK1]
        linarith only [this, hDKhi, h4Nle2x, hNge1]
      have hSW_R : ∀ i' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * D_s) f_R := fun i' hi' => by
        have hi0 : i' = 0 := by have := Finset.mem_range.mp hi'; omega
        subst hi0; simp only [pow_zero, one_mul]
        have h1 := siegelWalfiszSubinterval_restrict_Icc
          (hSWmu D_s (hUge3.trans hDgeU) ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hDgeU)) hD2x) D₁ (min D₂ U')
        exact h5TypeII_typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hCmuPos A').le, by rw [hCSWdef]; exact le_max_left _ _⟩) hD1 h1
      have hSW_S : ∀ j' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * K_s) f_S := fun j' hj' => by
        have hj0 : j' = 0 := by have := Finset.mem_range.mp hj'; omega
        subst hj0; simp only [pow_zero, one_mul]
        have h1 := siegelWalfiszSubinterval_restrict_Icc
          (hSW_fΛ K_s (hUge3.trans hKgeU) ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hKgeU)) hK2x) K₁ (min K₂ U')
        exact h5TypeII_typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hClamPos A').le, by rw [hCSWdef]; exact (le_max_left _ _).trans (le_max_right _ _)⟩) hK1 h1
      have hDivR : DivisorBounded B_comb f_R := fun n hn => by
        dsimp [f_R]; split_ifs
        · exact h5TypeII_typeII_divisorBounded_mono hBcomb1 hDivμ n hn
        · simp only [norm_zero]; positivity
      have hDivS : DivisorBounded B_comb f_S := fun n hn => by
        dsimp [f_S]; split_ifs
        · exact h5TypeII_typeII_divisorBounded_mono hBcomb1 hDivΛ n hn
        · simp only [norm_zero]; positivity
      have hDivβ' : DivisorBounded B_comb β' := fun n hn => by
        dsimp [β']; split_ifs
        · exact h5TypeII_typeII_divisorBounded_mono hB0leBcomb hDivβ n hn
        · simp only [norm_zero]; positivity
      have hRoughR : RoughSupported (z0Param x) f_R := fun d hd => by
        dsimp [f_R] at hd; split_ifs at hd
        · exact hRoughμ d hd
        · exact (hd rfl).elim
      have hRoughS : RoughSupported (z0Param x) f_S := fun k hk => by
        dsimp [f_S] at hk; split_ifs at hk
        · exact hRoughΛ k hk
        · exact (hk rfl).elim
      have hCall := hCombBox x Q₁ Q₂ D_s K_s M 1 1 f_R f_S β'
        hx16 hReg hQlo le_rfl (by omega) le_rfl (by omega) hD1 hK1 hM1
        (by nlinarith only [hDKlo, hNMlo, hM1, hc1, hxPos]) (by nlinarith only [hDKhi, hNMhi, hM1, hc1, hc12, hxPos])
        hQDK hDK47 (h4DK.trans (hUge2N14.trans hDgeU)) (h4DK.trans (hUge2N14.trans hKgeU))
        hDivR hDivS hDivβ' hRoughR hRoughS hSW_R hSW_S
      exact hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep2Le))
    · have hZero : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ m ∈ dyadicIoc M,
            if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a q (d * k * m) else 0) = 0 := fun q => by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hmem
        · exfalso
          have hdGt : D_s < (d : ℝ) := by
            have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
            linarith [Nat.lt_floor_add_one D_s]
          have hdLe : (d : ℝ) ≤ 2 * D_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by linarith only [hD1]))
          have hkGt : K_s < (k : ℝ) := by
            have : (⌊K_s⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
            linarith [Nat.lt_floor_add_one K_s]
          have hkLe : (k : ℝ) ≤ 2 * K_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith only [hK1]))
          have hpGt : N < (d : ℝ) * (k : ℝ) := by
            have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((d * k : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
            push_cast at h1; linarith [Nat.lt_floor_add_one N]
          have hpLe : (d : ℝ) * (k : ℝ) ≤ 2 * N := by
            have h1 : ((d * k : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
            push_cast at h1; linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith only [hNge1])]
          apply hAct; refine ⟨?_, ?_⟩
          · have := mul_le_mul hdLe hkLe (Nat.cast_nonneg _) (by linarith only [hD1]); linarith only [hpGt, this]
          · have := mul_lt_mul'' hdGt hkGt (by linarith only [hD1]) (by linarith only [hK1]); linarith only [this, hpLe]
        · rfl
      dsimp only [D_s, K_s] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity
  have hTriA : ∀ q₁ q₂ : ℕ,
      ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
        if d * k ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
          if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ :=
    fun q₁ q₂ => by rw [hDyadA]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSwapA :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
            ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
              if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) =
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ,
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ m ∈ dyadicIoc M,
              if d * k ∈ Finset.Icc L' U' then g_D d * g_K k * β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖ := by
    calc
      _ = ∑ q₁ ∈ _, ∑ i ∈ _, ∑ q₂ ∈ _, ∑ j ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ _, ∑ q₁ ∈ _, ∑ j ∈ _, ∑ q₂ ∈ _, _ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ ≤ ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ((C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriA q₁ q₂).trans_eq hSwapA).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hEachA i hi j hj)
    _ = (K_ℓ : ℝ) * (K_ℓ : ℝ) * ((C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * ((C_sep2 + C_comb) * x / (Real.log x) ^ (A + 4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hKℓLe hKℓLe (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 2) := by
      rw [show A + 4 = (A + 2) + 2 by ring, Real.rpow_add hlogPos (A + 2) 2, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
    _ ≤ 16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))


end
end Conjectures.Goldbach.Maynard11over21
