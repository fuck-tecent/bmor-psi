import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPart3
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
private lemma vaughan_term3_pieceB_box_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_comb x Q₁ Q₂ N M D_s K_s L_s : ℝ}
    {C_K3 U U' D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ}
    {C_mu C_lam C_conv C_SW_all : ℝ → ℝ} {f_μ f_Λ f_1 β : ℕ → ℂ}
    (_hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hBcomb3 : 3 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep3Le : (A + 5) + (4 * C_K3 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_mu A') (max (C_lam A') (C_conv A')))
    (hClamPos : ∀ A', 0 < C_lam A') (hCconvPos : ∀ A', 0 < C_conv A')
    (hx16 : 16 ≤ x)
    (h8eps : (8 : ℝ) ≤ x ^ (internalEps ε / 2))
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hM1 : 1 ≤ M) (hNMlo : c₁ * x ≤ N * M) (hNMhi : N * M ≤ c₂ * x)
    (hNlo : x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N)
    (hNhi : N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε))
    (hNge1 : 1 ≤ N) (h4Nle2x : 4 * N ≤ 2 * x)
    (hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ))
    (hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ))
    (hUge3 : (3 : ℝ) ≤ (U : ℝ))
    (hDgeU : (U : ℝ) ≤ D_s) (hKgeU : (U : ℝ) ≤ K_s)
    (hD1 : 1 ≤ D_s) (hK1 : 1 ≤ K_s) (hL1 : 1 ≤ L_s)
    (hDKLlo : N / 8 ≤ D_s * K_s * L_s) (hDKLhi : D_s * K_s * L_s ≤ 2 * N)
    (hD1' : ⌊D_s⌋₊ < D₁) (hD2' : D₂ ≤ ⌊2 * D_s⌋₊)
    (hK1' : ⌊K_s⌋₊ < K₁) (hK2' : K₂ ≤ ⌊2 * K_s⌋₊)
    (hL1' : ⌊L_s⌋₊ < L₁) (hL2' : L₂ ≤ ⌊2 * L_s⌋₊)
    (hM1' : ⌊M⌋₊ < M₁) (hM2' : M₂ ≤ ⌊2 * M⌋₊)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDiv1 : DivisorBounded 1 f_1) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ) (hRough1 : RoughSupported (z0Param x) f_1)
    (hSWconv : ∀ (D' L' R' : ℝ) (D₁' D₂' L₁' L₂' : ℕ),
      3 ≤ D' → 1 ≤ L' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → L' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → D' * L' ≤ R' →
      ⌊D'⌋₊ < D₁' → D₂' ≤ ⌊2 * D'⌋₊ → 1 ≤ L₁' → L₂' ≤ ⌊2 * L'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv R' (restrictedConv (Finset.Icc D₁' D₂') (Finset.Icc L₁' L₂') f_μ f_1))
    (hSW_fΛ : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ)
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
    let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
    let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
    let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
          g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖) ≤
    C_comb * x / (Real.log x) ^ ((A + 5) + (4 * C_K3 : ℝ)) := by
  intro g_D g_K g_L
  let ε₁ : ℝ := internalEps ε
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have h8rt : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 2 ^ 4 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; simpa using h
  let I_D := Finset.Icc D₁ (min D₂ U')
  let I_K := Finset.Icc K₁ (min K₂ U')
  let I_L := Finset.Icc L₁ (min L₂ U')
  let I_M := Finset.Icc M₁ M₂
  let f_DL : ℕ → ℂ := restrictedConv I_D I_L f_μ f_1
  let f_S : ℕ → ℂ := fun k => if k ∈ I_K then f_Λ k else 0
  let β' : ℕ → ℂ := fun m => if m ∈ I_M then β m else 0
  have hI_D1 : ∀ d ∈ I_D, 1 ≤ d := fun d hd => by have : 1 ≤ ⌊D_s⌋₊ := Nat.le_floor hD1; have := (Finset.mem_Icc.mp hd).1; omega
  have hI_L1 : ∀ ℓ ∈ I_L, 1 ≤ ℓ := fun ℓ hℓ => by have : 1 ≤ ⌊L_s⌋₊ := Nat.le_floor hL1; have := (Finset.mem_Icc.mp hℓ).1; omega
  have hDivDL : DivisorBounded 3 f_DL := by
    simpa only [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using
      divisorBounded_restrictedConv (I₁ := I_D) (I₂ := I_L) zero_le_one zero_le_one hI_D1 hI_L1 hDivμ hDiv1
  have hRoughDL : RoughSupported (z0Param x) f_DL := roughSupported_restrictedConv hRoughμ hRough1
  have hDLmem : ∀ d ∈ I_D, ∀ ℓ ∈ I_L, d * ℓ ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊ := fun d hd ℓ hℓ => by
    have hdGt : D_s < (d : ℝ) := by
      have : (⌊D_s⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD1' (Finset.mem_Icc.mp hd).1)
      linarith [Nat.lt_floor_add_one D_s]
    have hdLe : (d : ℝ) ≤ 2 * D_s :=
      (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans ((min_le_left _ _).trans hD2'))).trans (Nat.floor_le (by linarith only [hD1]))
    have hℓGt : L_s < (ℓ : ℝ) := by
      have : (⌊L_s⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL1' (Finset.mem_Icc.mp hℓ).1)
      linarith [Nat.lt_floor_add_one L_s]
    have hℓLe : (ℓ : ℝ) ≤ 2 * L_s :=
      (Nat.cast_le.mpr ((Finset.mem_Icc.mp hℓ).2.trans ((min_le_left _ _).trans hL2'))).trans (Nat.floor_le (by linarith only [hL1]))
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor ?_⟩
    · by_contra hle; push Not at hle
      have h1 : ((d * ℓ : ℕ) : ℝ) ≤ D_s * L_s := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      push_cast at h1; linarith only [h1, mul_lt_mul'' hdGt hℓGt (by linarith only [hD1]) (by linarith only [hL1])]
    · push_cast
      have h1 := mul_le_mul hdLe hℓLe (Nat.cast_nonneg _) (by linarith only [hD1])
      linarith only [h1, show (2 * D_s) * (2 * L_s) = (2 : ℝ) ^ 2 * (D_s * L_s) by ring]
  have hSubK : I_K ⊆ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊ := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1' h1, by simpa only [pow_one] using h2.trans ((min_le_left _ _).trans hK2')⟩
  have hSubM : I_M ⊆ dyadicIoc M := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hM1' (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hM2'⟩
  have hEqComb : ∀ q : ℕ,
      (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
        g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
      ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊,
        ∑ k ∈ Finset.Ioc ⌊K_s⌋₊ ⌊(2 : ℝ) ^ 1 * K_s⌋₊,
          ∑ m ∈ dyadicIoc M, f_DL r * f_S k * β' m * apWeightC a q (r * k * m) := by
    intro q
    have hTrim :
        (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
          g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
        ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ d ∈ I_D, ∑ ℓ ∈ I_L, f_μ d * f_1 ℓ * (f_Λ k * β m * apWeightC a q (d * ℓ * k * m)) := by
      have hStep1 :
          (∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
            g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
          ∑ d ∈ I_D, ∑ k ∈ I_K, ∑ ℓ ∈ I_L, ∑ m ∈ I_M,
            f_μ d * f_1 ℓ * (f_Λ k * β m * apWeightC a q (d * ℓ * k * m)) := by
        symm; rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left D₂ U'))]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdU' : d ≤ U' := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left K₂ U'))]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkU' : k ≤ U' := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left L₂ U'))]
            · refine Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun m _ => ?_
              have hℓU' : ℓ ≤ U' := (Finset.mem_Icc.mp hℓ).2.trans (min_le_right _ _)
              simp only [g_D, g_K, g_L, hdU', hkU', hℓU', ↓reduceIte]
              rw [show d * k * ℓ * m = d * ℓ * k * m by ring]; ring
            · intro ℓ hℓ hNot
              have hgt : ¬ ℓ ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, le_min (Finset.mem_Icc.mp hℓ).2 h⟩)
              exact Finset.sum_eq_zero fun m _ => by simp only [g_L, hgt, ↓reduceIte, mul_zero, zero_mul]
          · intro k hk hNot
            have hgt : ¬ k ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_min (Finset.mem_Icc.mp hk).2 h⟩)
            exact Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun m _ => by simp only [g_K, hgt, ↓reduceIte, mul_zero, zero_mul]
        · intro d hd hNot
          have hgt : ¬ d ≤ U' := fun h => hNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_min (Finset.mem_Icc.mp hd).2 h⟩)
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun m _ => by simp only [g_D, hgt, ↓reduceIte, zero_mul]
      rw [hStep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc (∑ d ∈ I_D, ∑ ℓ ∈ I_L, ∑ m ∈ I_M, _) = ∑ d ∈ I_D, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hTrim]
    have hIn : ∀ k ∈ I_K, ∀ m ∈ I_M,
        (∑ d ∈ I_D, ∑ ℓ ∈ I_L, f_μ d * f_1 ℓ * (f_Λ k * β m * apWeightC a q (d * ℓ * k * m))) =
        ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊, f_DL r * f_Λ k * β m * apWeightC a q (r * k * m) :=
      fun k _ m _ => (sum_mul_eq_sum_restrictedConv hDLmem (w := fun r => f_Λ k * β m * apWeightC a q (r * k * m))).trans
        (Finset.sum_congr rfl fun r _ => by ring)
    calc
      _ = ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊,
            f_DL r * f_Λ k * β m * apWeightC a q (r * k * m) :=
        Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => hIn k hk m hm
      _ = ∑ r ∈ Finset.Ioc ⌊D_s * L_s⌋₊ ⌊(2 : ℝ) ^ 2 * (D_s * L_s)⌋₊, ∑ k ∈ I_K, ∑ m ∈ I_M,
            f_DL r * f_Λ k * β m * apWeightC a q (r * k * m) := by
        calc _ = ∑ k ∈ I_K, ∑ r ∈ _, ∑ m ∈ I_M, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        symm; rw [← Finset.sum_subset hSubK]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_subset hSubM]
          · exact Finset.sum_congr rfl fun m hm => by simp only [f_S, β', hk, hm, ↓reduceIte]
          · intro m _ hmNot; simp only [β', hmNot, ↓reduceIte, mul_zero, zero_mul]
        · intro k _ hkNot; exact Finset.sum_eq_zero fun m _ => by simp only [f_S, hkNot, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hEqComb]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hDK1 : 1 ≤ D_s * K_s := one_le_mul_of_one_le_of_one_le hD1 hK1
  have hKL1 : 1 ≤ K_s * L_s := one_le_mul_of_one_le_of_one_le hK1 hL1
  have hDL1 : 1 ≤ D_s * L_s := one_le_mul_of_one_le_of_one_le hD1 hL1
  have h4RS : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ 2 * N ^ ((1 : ℝ) / 4) := by
    have h1 : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ (8 * N) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hDKLhi, show (D_s * L_s) * K_s = D_s * K_s * L_s by ring]) (by norm_num)
    have h2 : (8 * N) ^ ((1 : ℝ) / 4) = (8 : ℝ) ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) (by linarith only [hNge1])
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h8rt (Real.rpow_nonneg (by linarith only [hNge1]) _))
  have hR4 : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ D_s * L_s :=
    h4RS.trans (hUge2N14.trans (hDgeU.trans (by nlinarith only [hD1, hL1])))
  have hS4 : (4 * ((D_s * L_s) * K_s)) ^ ((1 : ℝ) / 4) ≤ K_s :=
    h4RS.trans (hUge2N14.trans hKgeU)
  have hQRS : x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (D_s * L_s) * K_s := by
    calc x ^ (2 * ε₁) * (Q₁ * Q₂) ≤ (x ^ (ε₁ / 2) / 8) * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by
          have h1 : (1 : ℝ) ≤ x ^ (ε₁ / 2) / 8 := by rw [le_div_iff₀ (by norm_num)]; linarith only [h8eps]
          have hnn : 0 ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := by positivity
          nlinarith only [h1, hnn]
      _ = (x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂)) / 8 := by
          rw [show (5 : ℝ) / 2 * ε₁ = ε₁ / 2 + 2 * ε₁ by ring, Real.rpow_add hxPos]; ring
      _ ≤ N / 8 := div_le_div_of_nonneg_right hNlo (by norm_num)
      _ ≤ (D_s * L_s) * K_s := by linarith only [hDKLlo, show (D_s * L_s) * K_s = D_s * K_s * L_s by ring]
  have hRShi : (D_s * L_s) * K_s ≤ x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by
    calc (D_s * L_s) * K_s ≤ 2 * N := by linarith only [hDKLhi, show (D_s * L_s) * K_s = D_s * K_s * L_s by ring]
      _ ≤ x ^ (ε₁ / 2) * x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁) :=
          mul_le_mul ((by norm_num : (2 : ℝ) ≤ 8).trans h8eps) hNhi (by linarith only [hNge1]) (by positivity)
      _ = x ^ ((4 : ℝ) / 7 - 2 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
  have hD2x : D_s ≤ 2 * x := by
    have : D_s ≤ D_s * K_s * L_s := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith only [hD1]) hKL1
    linarith only [this, hDKLhi, h4Nle2x, hNge1]
  have hK2x : K_s ≤ 2 * x := by
    have : K_s ≤ D_s * K_s * L_s := (le_mul_of_one_le_left (by linarith only [hK1]) hD1).trans (le_mul_of_one_le_right (by positivity) hL1)
    linarith only [this, hDKLhi, h4Nle2x, hNge1]
  have hL2x : L_s ≤ 2 * x := by
    have : L_s ≤ D_s * K_s * L_s := le_mul_of_one_le_left (by linarith only [hL1]) hDK1
    linarith only [this, hDKLhi, h4Nle2x, hNge1]
  have hD20 : x ^ ((1 : ℝ) / 20) ≤ D_s :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hDgeU)
  have hK20 : x ^ ((1 : ℝ) / 20) ≤ K_s :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans (hUge18.trans hKgeU)
  have hSW_R : ∀ i' ∈ Finset.range 2, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i' * (D_s * L_s)) f_DL := fun i' hi' => by
    have hiLt : i' < 2 := Finset.mem_range.mp hi'
    let R' : ℝ := (2 : ℝ) ^ i' * (D_s * L_s)
    have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i' := one_le_pow₀ (by norm_num)
    have h2iLe2 : (2 : ℝ) ^ i' ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i' ≤ 1 by omega)).trans_eq (pow_one 2)
    have hR'geD : D_s ≤ R' := by
      dsimp [R']
      exact (le_mul_of_one_le_right (by linarith only [hD1]) hL1).trans (le_mul_of_one_le_left (by positivity) h2iGe1)
    have hR'2x : R' ≤ 2 * x := by
      have h1 : R' ≤ 2 * (D_s * K_s * L_s) := by
        dsimp [R']
        have h2 : D_s * L_s ≤ D_s * K_s * L_s := by
          rw [show D_s * K_s * L_s = (D_s * L_s) * K_s by ring]
          exact le_mul_of_one_le_right (by positivity) hK1
        exact (mul_le_mul_of_nonneg_right h2iLe2 (by positivity)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      linarith only [h1, hDKLhi, h4Nle2x, hNge1]
    have hConv := hSWconv D_s L_s R' D₁ (min D₂ U') L₁ (min L₂ U')
      (hUge3.trans hDgeU) hL1 ((hUge3.trans hDgeU).trans hR'geD)
      hD20 hD2x hL2x (hD20.trans hR'geD) hR'2x
      (by dsimp [R']; exact le_mul_of_one_le_left (by positivity) h2iGe1)
      hD1' ((min_le_left _ _).trans hD2') (by have : 1 ≤ ⌊L_s⌋₊ := Nat.le_floor hL1; omega) ((min_le_left _ _).trans hL2')
    exact h5TypeII_typeII_siegelWalfiszAt_mono (show (1 : ℝ) + 1 + 1 ≤ B_comb by linarith only [hBcomb3])
      (fun A' _ => ⟨(hCconvPos A').le, by rw [hCSWdef]; exact (le_max_right _ _).trans (le_max_right _ _)⟩)
      (hD1.trans hR'geD) hConv
  have hSW_S : ∀ j' ∈ Finset.range 1, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j' * K_s) f_S := fun j' hj' => by
    have hj0 : j' = 0 := by have := Finset.mem_range.mp hj'; omega
    subst hj0; simp only [pow_zero, one_mul]
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSW_fΛ K_s (hUge3.trans hKgeU) hK20 hK2x) K₁ (min K₂ U')
    exact h5TypeII_typeII_siegelWalfiszAt_mono hBcomb1 (fun A' _ => ⟨(hClamPos A').le, by rw [hCSWdef]; exact (le_max_left _ _).trans (le_max_right _ _)⟩) hK1 h1
  have hDivS : DivisorBounded B_comb f_S := fun n hn => by
    dsimp [f_S]; split_ifs
    · exact h5TypeII_typeII_divisorBounded_mono hBcomb1 hDivΛ n hn
    · simp only [norm_zero]; positivity
  have hDivβ' : DivisorBounded B_comb β' := fun n hn => by
    dsimp [β']; split_ifs
    · exact h5TypeII_typeII_divisorBounded_mono hB0leBcomb hDivβ n hn
    · simp only [norm_zero]; positivity
  have hRoughS : RoughSupported (z0Param x) f_S := fun k hk => by
    dsimp [f_S] at hk; split_ifs at hk
    · exact hRoughΛ k hk
    · exact (hk rfl).elim
  have hCall := hCombBox x Q₁ Q₂ (D_s * L_s) K_s M 2 1 f_DL f_S β'
    hx16 hReg hQlo (by omega) le_rfl le_rfl (by omega)
    (by nlinarith only [hD1, hL1]) hK1 hM1
    (by nlinarith only [hDKLlo, hNMlo, hM1, hc1, hxPos, show (D_s * L_s) * K_s * M = D_s * K_s * L_s * M by ring])
    (by nlinarith only [hDKLhi, hNMhi, hM1, hc1, hc12, hxPos, show (D_s * L_s) * K_s * M = D_s * K_s * L_s * M by ring])
    hQRS hRShi hR4 hS4 (h5TypeII_typeII_divisorBounded_mono hBcomb3 hDivDL) hDivS hDivβ'
    hRoughDL hRoughS hSW_R hSW_S
  exact hCall.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) hAsep3Le))


private lemma vaughan_term3_pieceB_le
    {a : ℤ} {ε A B₀ B_comb A_box c₁ c₂ C_sep3 C_comb x_sep3 x Q₁ Q₂ N M : ℝ}
    {k₀ C_K3 L' U' U : ℕ}
    {C_mu C_lam C_conv C_SW_all : ℝ → ℝ}
    {f_μ f_Λ f_1 β : ℕ → ℂ}
    (hε : 0 < ε) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCsep3Pos : 0 < C_sep3) (hCcombPos : 0 < C_comb)
    (hBcomb1 : 1 ≤ B_comb) (hBcomb3 : 3 ≤ B_comb) (hB0leBcomb : B₀ ≤ B_comb)
    (hAsep3Le : (A + 5) + (4 * C_K3 : ℝ) ≤ A_box)
    (hCSWdef : C_SW_all = fun A' => max (C_mu A') (max (C_lam A') (C_conv A')))
    (hClamPos : ∀ A', 0 < C_lam A') (hCconvPos : ∀ A', 0 < C_conv A')
    (hxSep3 : x_sep3 ≤ x) (hx16 : 16 ≤ x)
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
    (hUge3 : (3 : ℝ) ≤ (U : ℝ))
    (hUge1 : (1 : ℝ) ≤ (U : ℝ))
    (hKℓLe : ((Nat.log 2 U' + 1 : ℕ) : ℝ) ≤ 4 * Real.log x)
    (hNormμ : ∀ d, ‖f_μ d‖ ≤ 1) (hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1) (hNorm1 : ∀ ℓ, ‖f_1 ℓ‖ ≤ 1)
    (hDivμ : DivisorBounded 1 f_μ) (hDivΛ : DivisorBounded 1 f_Λ) (hDiv1 : DivisorBounded 1 f_1) (hDivβ : DivisorBounded B₀ β)
    (hRoughμ : RoughSupported (z0Param x) f_μ) (hRoughΛ : RoughSupported (z0Param x) f_Λ) (hRough1 : RoughSupported (z0Param x) f_1)
    (hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀)
    (hSWconv : ∀ (D' L' R' : ℝ) (D₁' D₂' L₁' L₂' : ℕ),
      3 ≤ D' → 1 ≤ L' → 3 ≤ R' → x ^ ((1 : ℝ) / 20) ≤ D' → D' ≤ 2 * x → L' ≤ 2 * x →
      x ^ ((1 : ℝ) / 20) ≤ R' → R' ≤ 2 * x → D' * L' ≤ R' →
      ⌊D'⌋₊ < D₁' → D₂' ≤ ⌊2 * D'⌋₊ → 1 ≤ L₁' → L₂' ≤ ⌊2 * L'⌋₊ →
      SiegelWalfiszSubintervalAt ((1 : ℝ) + 1 + 1) C_conv R' (restrictedConv (Finset.Icc D₁' D₂') (Finset.Icc L₁' L₂') f_μ f_1))
    (hSW_fΛ : ∀ K' : ℝ, 3 ≤ K' → x ^ ((1 : ℝ) / 20) ≤ K' → K' ≤ 2 * x → SiegelWalfiszSubintervalAt 1 C_lam K' f_Λ)
    (hSep3 : ∀ (x' Q₁' Q₂' D_s K_s L_s M' C_box : ℝ) (L'' U'' : ℕ) (g₁ g₂ g₃ β' : ℕ → ℂ),
      x_sep3 ≤ x' → 1 ≤ Q₁' → 1 ≤ Q₂' → Q₁' * Q₂' ≤ x' ^ ((3 : ℝ) / 4) →
      1 ≤ D_s → x' ^ ((1 : ℝ) / 10) ≤ K_s → 1 ≤ L_s → 1 ≤ M' →
      D_s * K_s * L_s * M' ≤ (2 * c₂) * x' → 1 ≤ L'' → 0 ≤ C_box →
      (∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M',
        ‖g₁ d * g₂ k * g₃ ℓ * β' m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ k₀) →
      (∀ D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ,
        ⌊D_s⌋₊ < D₁ → D₂ ≤ ⌊2 * D_s⌋₊ → ⌊K_s⌋₊ < K₁ → K₂ ≤ ⌊2 * K_s⌋₊ →
        ⌊L_s⌋₊ < L₁ → L₂ ≤ ⌊2 * L_s⌋₊ → ⌊M'⌋₊ < M₁ → M₂ ≤ ⌊2 * M'⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
              g₁ d * g₂ k * g₃ ℓ * β' m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖ ≤
          C_box * x' / (Real.log x') ^ ((A + 5) + (4 * C_K3 : ℝ))) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M',
            if d * k * ℓ ∈ Finset.Icc L'' U'' then g₁ d * g₂ k * g₃ ℓ * β' m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
        (C_sep3 + C_box) * x' / (Real.log x') ^ (A + 5))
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
      (∀ i ∈ Finset.range k_R, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ i * R_s) f_R) →
      (∀ j ∈ Finset.range k_S, SiegelWalfiszAt B_comb C_SW_all ((2 : ℝ) ^ j * S_s) f_S) →
      ∑ q₁ ∈ (dyadicIoc Q₁').filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂').filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ r ∈ Finset.Ioc ⌊R_s⌋₊ ⌊(2 : ℝ) ^ k_R * R_s⌋₊,
            ∑ s ∈ Finset.Ioc ⌊S_s⌋₊ ⌊(2 : ℝ) ^ k_S * S_s⌋₊,
              ∑ m ∈ dyadicIoc M', f_R r * f_S s * β' m * apWeightC a (q₁ * q₂) (r * s * m)‖ ≤
        C_comb * x' / (Real.log x') ^ A_box) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
    64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let K_ℓ : ℕ := Nat.log 2 U' + 1
  let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
  let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
  let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0
  have hDyadB : ∀ q : ℕ,
      (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
        if d * k * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) =
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
          ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U'
            then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0 := by
    intro q
    have hIocU : Finset.Ioc U U' = Finset.Ioc ⌊(U : ℝ)⌋₊ U' := by simp
    have hIoc1 : Finset.Ioc 1 U' = Finset.Ioc ⌊(1 : ℝ)⌋₊ U' := by simp
    rw [hIocU, h5TypeII_sum_Ioc_eq_sum_dyadic_filter hUge1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hInD : ∀ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)),
        (if d ≤ U' then ∑ k ∈ Finset.Ioc ⌊(U : ℝ)⌋₊ U', ∑ ℓ ∈ Finset.Ioc 1 U',
          if d * k * ℓ ∈ Finset.Icc L' U'
          then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 else 0) =
        ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
          ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)), ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U'
            then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0 := by
      intro d _
      rw [h5TypeII_sum_Ioc_eq_sum_dyadic_filter hUge1]
      by_cases hdU' : d ≤ U'
      · simp only [hdU', ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hInK : ∀ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
            (if k ≤ U' then ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0 else 0) =
            ∑ t ∈ Finset.range K_ℓ, ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
              if d * k * ℓ ∈ Finset.Icc L' U'
              then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0 := by
          intro k _
          rw [hIoc1, h5TypeII_sum_Ioc_eq_sum_dyadic_filter le_rfl]
          by_cases hkU' : k ≤ U'
          · simp only [hkU', ↓reduceIte]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [mul_one]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            by_cases hℓU' : ℓ ≤ U'
            · simp only [hℓU', g_D, g_K, g_L, hdU', hkU', ↓reduceIte]; split_ifs
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
              · simp
            · simp only [hℓU', g_L, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
          · simp only [hkU', g_K, ↓reduceIte, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hInK, Finset.sum_comm]
      · simp only [hdU', g_D, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hInD, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hEachB : ∀ i ∈ Finset.range K_ℓ, ∀ j ∈ Finset.range K_ℓ, ∀ t ∈ Finset.range K_ℓ,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
            ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
              if d * k * ℓ ∈ Finset.Icc L' U'
              then g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
      (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5) := by
    intro i _ j _ t _
    let D_s : ℝ := (2 : ℝ) ^ i * (U : ℝ)
    let K_s : ℝ := (2 : ℝ) ^ j * (U : ℝ)
    let L_s : ℝ := (2 : ℝ) ^ t
    have hDgeU : (U : ℝ) ≤ D_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num); dsimp [D_s]; nlinarith only [this, hUge1]
    have hKgeU : (U : ℝ) ≤ K_s := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); dsimp [K_s]; nlinarith only [this, hUge1]
    have hD1 : 1 ≤ D_s := hUge1.trans hDgeU
    have hK1 : 1 ≤ K_s := hUge1.trans hKgeU
    have hL1 : 1 ≤ L_s := one_le_pow₀ (by norm_num)
    by_cases hAct : N / 8 ≤ D_s * K_s * L_s ∧ D_s * K_s * L_s ≤ 2 * N
    · obtain ⟨hDKLlo, hDKLhi⟩ := hAct
      have hBd : ∀ d ∈ dyadicIoc D_s, ∀ k ∈ dyadicIoc K_s, ∀ ℓ ∈ dyadicIoc L_s, ∀ m ∈ dyadicIoc M,
          ‖g_D d * g_K k * g_L ℓ * β m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ k₀ := by
        intro d hd k hk ℓ hℓ m hm
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have h1 : ‖g_D d‖ ≤ 1 := by dsimp [g_D]; split_ifs; exact hNormμ d; simp
        have h2 : ‖g_K k‖ ≤ 1 := by dsimp [g_K]; split_ifs; exact hNormΛ k; simp
        have h3 : ‖g_L ℓ‖ ≤ 1 := by dsimp [g_L]; split_ifs; exact hNorm1 ℓ; simp
        rw [norm_mul, norm_mul, norm_mul]
        calc _ ≤ ((1 * 1) * 1) * ((d * k * ℓ * m).divisors.card : ℝ) ^ k₀ :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num))
                (hβk0 m hm (d * k * ℓ * m) (dvd_mul_left m (d * k * ℓ))
                  (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hk1) hℓ1) hm1)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine hSep3 x Q₁ Q₂ D_s K_s L_s M C_comb L' U' g_D g_K g_L β
        hxSep3 hQ1 hQ2 hQ34 hD1 (hUge10.trans hKgeU) hL1 hM1
        (by nlinarith only [hDKLhi, hNMhi, hM1]) hL'1 hCcombPos.le hBd ?_
      intro D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ hD1' hD2' hK1' hK2' hL1' hL2' hM1' hM2'
      exact vaughan_term3_pieceB_box_le (B_comb := B_comb) (A_box := A_box) (C_K3 := C_K3)
        hε hc1 hc12 hCcombPos hBcomb1 hBcomb3 hB0leBcomb hAsep3Le
        hCSWdef hClamPos hCconvPos hx16 h8eps hReg hQlo hM1 hNMlo hNMhi hNlo hNhi
        hNge1 h4Nle2x hUge2N14 hUge18 hUge3 hDgeU hKgeU hD1 hK1 hL1 hDKLlo hDKLhi
        hD1' hD2' hK1' hK2' hL1' hL2' hM1' hM2'
        hDivμ hDivΛ hDiv1 hDivβ hRoughμ hRoughΛ hRough1 hSWconv hSW_fΛ hCombBox
    · have hZero : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D_s, ∑ k ∈ dyadicIoc K_s, ∑ ℓ ∈ dyadicIoc L_s, ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U' then g_D d * g_K k * g_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) = 0 := fun q => by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk =>
          Finset.sum_eq_zero fun ℓ hℓ => Finset.sum_eq_zero fun m _ => ?_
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
          have hℓGt : L_s < (ℓ : ℝ) := by
            have : (⌊L_s⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ).1
            linarith [Nat.lt_floor_add_one L_s]
          have hℓLe : (ℓ : ℝ) ≤ 2 * L_s := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by linarith only [hL1]))
          have hpGt : N < (d : ℝ) * (k : ℝ) * (ℓ : ℝ) := by
            have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ ((d * k * ℓ : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hmem).1)
            push_cast at h1; linarith [Nat.lt_floor_add_one N]
          have hpLe : (d : ℝ) * (k : ℝ) * (ℓ : ℝ) ≤ 2 * N := by
            have h1 : ((d * k * ℓ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hmem).2.trans hU')
            push_cast at h1; linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith only [hNge1])]
          apply hAct; refine ⟨?_, ?_⟩
          · have := mul_le_mul (mul_le_mul hdLe hkLe (Nat.cast_nonneg _) (by linarith only [hD1])) hℓLe (Nat.cast_nonneg _) (by positivity)
            linarith only [hpGt, this]
          · have := mul_lt_mul'' (mul_lt_mul'' hdGt hkGt (by linarith only [hD1]) (by linarith only [hK1])) hℓGt (by positivity) (by linarith only [hL1])
            linarith only [this, hpLe]
        · rfl
      dsimp only [D_s, K_s, L_s] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]; positivity
  have hTriB : ∀ q₁ q₂ : ℕ,
      ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
        if d * k * ℓ ∈ Finset.Icc L' U'
        then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
      ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
          ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
            if d * k * ℓ ∈ Finset.Icc L' U'
            then g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ := fun q₁ q₂ => by
    rw [hDyadB]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  have hSwapB := h5TypeII_sum_swap_2_3
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range K_ℓ) (Finset.range K_ℓ) (Finset.range K_ℓ)
    (fun q₁ q₂ i j t =>
      ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ i * (U : ℝ)), ∑ k ∈ dyadicIoc ((2 : ℝ) ^ j * (U : ℝ)),
        ∑ ℓ ∈ dyadicIoc ((2 : ℝ) ^ t), ∑ m ∈ dyadicIoc M,
          if d * k * ℓ ∈ Finset.Icc L' U'
          then g_D d * g_K k * g_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖)
  calc
    _ ≤ ∑ i ∈ Finset.range K_ℓ, ∑ j ∈ Finset.range K_ℓ, ∑ t ∈ Finset.range K_ℓ,
          ((C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5)) :=
      ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriB q₁ q₂).trans_eq hSwapB).trans
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEachB i hi j hj t ht)
    _ = (K_ℓ : ℝ) * (K_ℓ : ℝ) * (K_ℓ : ℝ) * ((C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5)) := by simp [mul_assoc]
    _ ≤ (4 * Real.log x) * (4 * Real.log x) * (4 * Real.log x) * ((C_sep3 + C_comb) * x / (Real.log x) ^ (A + 5)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hKℓLe hKℓLe (Nat.cast_nonneg _) (by positivity)) hKℓLe (Nat.cast_nonneg _) (by positivity))
        (by positivity)
    _ = 64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 2) := by
      rw [show A + 5 = (A + 2) + 3 by ring, Real.rpow_add hlogPos (A + 2) 3, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hlogPos (A + 2)).ne', hlogPos.ne']; ring
    _ ≤ 64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith))





private lemma vaughan_term3_le
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        X₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        let U : ℕ := ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ Finset.Icc L' U',
              (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
                ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                  (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                  (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                  (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) *
              (∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (n * m))‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let k₀ : ℕ := ⌈B₀⌉₊
  let B_comb : ℝ := max B₀ 3
  have hBcomb1 : 1 ≤ B_comb := le_trans (by norm_num) (le_max_right B₀ 3)
  have hBcomb3 : 3 ≤ B_comb := le_max_right B₀ 3
  let A_sep2 : ℝ := A + 4
  let A_sep3 : ℝ := A + 5
  let C_K2 : ℕ := ⌈2 * A_sep2 + (2 : ℝ) ^ (4 * k₀ + 6) + 300⌉₊
  let C_K3 : ℕ := ⌈2 * A_sep3 + (2 : ℝ) ^ (4 * k₀ + 8) + 300⌉₊
  let A_box : ℝ := max (A_sep2 + (3 * C_K2 : ℝ)) (A_sep3 + (4 * C_K3 : ℝ))
  have hAboxPos : 0 < A_box := lt_of_lt_of_le (by dsimp [A_sep2]; positivity) (le_max_left _ _)
  obtain ⟨C_mu, hCmuPos, hSWmu⟩ := siegelWalfiszSubinterval_moebius_rough hGRH (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_lam, hClamPos, hSWlam⟩ := siegelWalfiszSubinterval_vonMangoldt_rough hGRH (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨C_conv, hCconvPos, hSWconv⟩ := siegelWalfiszSubinterval_convolve (ε := 1 / 20) (B₁ := 1) (B₂ := 1)
    (c₂ := 1) (C_SW₁ := C_mu) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun A' _ => hCmuPos A')
  let C_SW_all : ℝ → ℝ := fun A' => max (C_mu A') (max (C_lam A') (C_conv A'))
  obtain ⟨C_sep2, hCsep2Pos, x_sep2, hxSep2_16, hSep2⟩ :=
    vaughan_two_var_separated_le k₀ a A_sep2 (2 * c₂) (by dsimp [A_sep2]; positivity) (by linarith)
  obtain ⟨C_sep3, hCsep3Pos, x_sep3, hxSep3_16, hSep3⟩ :=
    vaughan_three_var_separated_le k₀ a A_sep3 (2 * c₂) (by dsimp [A_sep3]; positivity) (by linarith)
  obtain ⟨C_comb, hCcombPos, hCombBox⟩ := q1q2_combined_box_le (C_SW := C_SW_all) hComb ha hε hAboxPos
    hBcomb1 (show 0 < c₁ / 8 by linarith) (show c₁ / 8 ≤ 4 * c₂ by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (ε₁ / 2) ∧ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 8) ∧ (4 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
    have h1 := (tendsto_rpow_atTop (show 0 < ε₁ / 2 by linarith)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop (4 : ℝ)
    filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    exact ⟨hx1, (by norm_num : (3 : ℝ) ≤ 4).trans hx2,
      hx2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max x_sep2 (max x_sep3 (max 16 x₁))
  let C_big : ℝ := 2 * (16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb))
  refine ⟨C_big, by dsimp [C_big]; positivity, X₀, hxSep2_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hxBig hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ U
  have hxSep2 : x_sep2 ≤ x := (le_max_left _ _).trans hxBig
  have hxSep3 : x_sep3 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxBig)
  have hx16 : 16 ≤ x := hxSep2_16.trans hxSep2
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2xPos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  obtain ⟨h8eps, h3_8, h4_37⟩ :=
    hx₁ x ((le_max_right 16 x₁).trans ((le_max_right x_sep3 _).trans ((le_max_right x_sep2 _).trans hxBig)))
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge1 : 1 ≤ N := (Real.one_le_rpow (by linarith) (by norm_num)).trans hNge12
  have h4Nle2x : 4 * N ≤ 2 * x := by
    have hN47 : N ≤ x ^ ((4 : ℝ) / 7) := hNhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h2le : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := (by norm_num : (2 : ℝ) ≤ 4).trans h4_37
    calc 4 * N = 2 * (2 * N) := by ring
      _ ≤ 2 * (x ^ ((3 : ℝ) / 7) * x ^ ((4 : ℝ) / 7)) := mul_le_mul_of_nonneg_left (mul_le_mul h2le hN47 (by linarith) (by positivity)) (by norm_num)
      _ = 2 * x := by rw [← Real.rpow_add hxPos]; norm_num
  have hL'1 : 1 ≤ L' := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor hNge1; omega
  have hU'le2x : U' ≤ ⌊2 * x⌋₊ := hU'.trans (Nat.floor_mono (by linarith only [h4Nle2x, hNge1]))
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
  have hUge2N14 : 2 * N ^ ((1 : ℝ) / 4) ≤ (U : ℝ) := by
    have h1 : (1 : ℝ) ≤ N ^ ((1 : ℝ) / 4) := Real.one_le_rpow hNge1 (by norm_num)
    have h2 := Nat.lt_floor_add_one (4 * N ^ ((1 : ℝ) / 4))
    dsimp [U]; linarith only [h1, h2]
  have hUge18 : x ^ ((1 : ℝ) / 8) ≤ (U : ℝ) := by
    have h1 : x ^ ((1 : ℝ) / 8) ≤ N ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul hxPos.le] at this
      simpa only [show (1 : ℝ) / 2 * (1 / 4) = 1 / 8 by norm_num] using this
    linarith only [h1, hUge2N14, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
  have hUge10 : x ^ ((1 : ℝ) / 10) ≤ (U : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hUge18
  have hUge3 : (3 : ℝ) ≤ (U : ℝ) := h3_8.trans hUge18
  have hUge1 : (1 : ℝ) ≤ (U : ℝ) := by linarith only [hUge3]

  by_cases hU'1 : 1 ≤ U'
  · let f_μ : ℕ → ℂ := fun d => if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
    let f_Λ : ℕ → ℂ := fun k =>
      if k ≤ ⌊2 * x⌋₊ ∧ IsRoughGt (z0Param x) k
      then ((ArithmeticFunction.vonMangoldt k / Real.log (2 * x) : ℝ) : ℂ) else 0
    let f_1 : ℕ → ℂ := fun ℓ => if IsRoughGt (z0Param x) ℓ then (1 : ℂ) else 0
    have hNormμ : ∀ d, ‖f_μ d‖ ≤ 1 := fun d => by
      dsimp [f_μ]; split_ifs
      · rw [Complex.norm_intCast]
        rcases eq_or_ne (ArithmeticFunction.moebius d) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree d := by by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp
    have hNormΛ : ∀ k, ‖f_Λ k‖ ≤ 1 := fun k => by
      dsimp [f_Λ]; split_ifs with hk
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog2xPos.le),
          div_le_one hlog2xPos]
        by_cases hk0 : k = 0
        · subst hk0; simp [ArithmeticFunction.map_zero, hlog2xPos.le]
        · have hkLe : (k : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hk.1).trans (Nat.floor_le (by linarith))
          exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) hkLe)
      · simp
    have hNorm1 : ∀ ℓ, ‖f_1 ℓ‖ ≤ 1 := fun ℓ => by dsimp [f_1]; split_ifs <;> simp
    have hDiv1_of : ∀ {f : ℕ → ℂ}, (∀ n, ‖f n‖ ≤ 1) → DivisorBounded 1 f := fun hf n hn => by
      have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      exact (hf n).trans (by simpa using hd1)
    have hDivμ : DivisorBounded 1 f_μ := hDiv1_of hNormμ
    have hDivΛ : DivisorBounded 1 f_Λ := hDiv1_of hNormΛ
    have hDiv1 : DivisorBounded 1 f_1 := hDiv1_of hNorm1
    have hRoughμ : RoughSupported (z0Param x) f_μ := fun d hd => by by_contra h; exact hd (by simp [f_μ, h])
    have hRoughΛ : RoughSupported (z0Param x) f_Λ := fun k hk => by by_contra h; exact hk (by simp [f_Λ, h])
    have hRough1 : RoughSupported (z0Param x) f_1 := fun ℓ hℓ => by by_contra h; exact hℓ (by simp [f_1, h])
    have hSW_fΛ : ∀ K_s : ℝ, 3 ≤ K_s → x ^ ((1 : ℝ) / 20) ≤ K_s → K_s ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_lam K_s f_Λ := fun K_s hK3 hK20 hK2x => by
      have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWlam x K_s hx16 hK3 hK20 hK2x) 1 ⌊2 * x⌋₊
      have hEqf : (fun k => if k ∈ Finset.Icc 1 ⌊2 * x⌋₊ then
            (if IsRoughGt (z0Param x) k then ((ArithmeticFunction.vonMangoldt k / Real.log (2 * x) : ℝ) : ℂ) else 0) else 0) = f_Λ := by
        funext k; dsimp [f_Λ]
        by_cases hk0 : k = 0
        · subst hk0; simp [ArithmeticFunction.map_zero]
        · simp only [Finset.mem_Icc, show 1 ≤ k by omega, true_and]
          by_cases h1' : k ≤ ⌊2 * x⌋₊ <;> by_cases h2' : IsRoughGt (z0Param x) k <;> simp [h1', h2']
      rwa [hEqf] at h1
    have hβk0 : ∀ m ∈ dyadicIoc M, ∀ r : ℕ, m ∣ r → 1 ≤ r → ‖β m‖ ≤ (r.divisors.card : ℝ) ^ k₀ := fun m hm r hmr hr1 => by
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hdivM : (m.divisors.card : ℝ) ≤ (r.divisors.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hmr))
      have hdm1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
      calc ‖β m‖ ≤ (m.divisors.card : ℝ) ^ B₀ := hDivβ m hm1
        _ ≤ (m.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hdm1 (Nat.le_ceil B₀)
        _ = (m.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ (r.divisors.card : ℝ) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hdivM k₀
    have hRewrite : ∀ q : ℕ,
        (∑ n ∈ Finset.Icc L' U',
          (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
            ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
              (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) *
          (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
        ((Real.log (2 * x) : ℝ) : ℂ) *
        ((∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
            if d * k ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0) +
         (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
            if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0)) := by
      intro q
      have hScale :
          (∑ n ∈ Finset.Icc L' U',
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) *
            (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
          ((Real.log (2 * x) : ℝ) : ℂ) *
          (∑ n ∈ Finset.Icc L' U',
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                f_μ d * f_Λ k * f_1 ((n / d) / k)) *
            (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
        have hnU' : n ≤ U' := (Finset.mem_Icc.mp hn).2
        rw [← mul_assoc]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        have hkLe : k ≤ ⌊2 * x⌋₊ :=
          ((Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans ((Nat.div_le_self n d).trans hnU')).trans hU'le2x
        dsimp [f_μ, f_Λ, f_1]; simp only [hkLe, true_and]
        split_ifs
        · have hne : ((Real.log (2 * x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog2xPos.ne'
          push_cast; field_simp [hne]
        all_goals simp
      rw [hScale, h5TypeII_sum_Icc_vaughan3_eq_sum_mul3 hL'1 f_μ f_Λ f_1 (fun n => ∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))]
      congr 1
      have hIocU : Finset.Icc (U + 1) U' = Finset.Ioc U U' := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hSpL : Finset.Icc 1 U' = insert 1 (Finset.Ioc 1 U') := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIocU]
      have hSplit : ∀ d ∈ Finset.Ioc U U', ∀ k ∈ Finset.Ioc U U',
          (∑ ℓ ∈ Finset.Icc 1 U', if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) =
          (if d * k ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * m) else 0) +
          (∑ ℓ ∈ Finset.Ioc 1 U', if d * k * ℓ ∈ Finset.Icc L' U'
            then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a q (d * k * ℓ * m) else 0) := fun d _ k _ => by
        rw [hSpL, Finset.sum_insert (by simp)]
        have hf1 : f_1 1 = 1 := by
          have hR1 : IsRoughGt (z0Param x) 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
          simp [f_1, hR1]
        simp only [mul_one, hf1]
      simp_rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun k hk => hSplit d hd k hk, Finset.sum_add_distrib]
    let K_ℓ : ℕ := Nat.log 2 U' + 1
    have hKℓLe : (K_ℓ : ℝ) ≤ 4 * Real.log x :=
      h5TypeII_nat_log2_add_one_le_three_log hx16 (((Nat.cast_le.mpr hU').trans (Nat.floor_le (by linarith))).trans (by linarith only [h4Nle2x, hxPos]))
    let g_D : ℕ → ℂ := fun d => if d ≤ U' then f_μ d else 0
    let g_K : ℕ → ℂ := fun k => if k ≤ U' then f_Λ k else 0
    let g_L : ℕ → ℂ := fun ℓ => if ℓ ≤ U' then f_1 ℓ else 0

    have hPieceA :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
              if d * k ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0‖) ≤
        16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      h5TypeII_vaughan_term3_pieceA_le (B_comb := B_comb) (A_box := A_box) (C_K2 := C_K2)
        hε hc1 hc12 hCsep2Pos hCcombPos hBcomb1 (le_max_left B₀ 3) (le_max_left _ _)
        rfl hCmuPos hClamPos hxSep2 hx16 h8eps hReg hQlo hQ34
        hM1 hNMlo hNMhi hNlo hNhi hNge1 h4Nle2x hL' hU' hL'1
        hUge2N14 hUge18 hUge10 hUge3 hUge1 hKℓLe
        hNormμ hNormΛ hDivμ hDivΛ hDivβ hRoughμ hRoughΛ
        (fun D' h3 h20 h2x => hSWmu x D' hx16 h3 h20 h2x) hSW_fΛ hβk0 hSep2 hCombBox

    have hPieceB :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖) ≤
        64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) :=
      vaughan_term3_pieceB_le (B_comb := B_comb) (A_box := A_box) (C_K3 := C_K3)
        hε hc1 hc12 hCsep3Pos hCcombPos hBcomb1 hBcomb3 (le_max_left B₀ 3) (le_max_right _ _)
        rfl hClamPos hCconvPos hxSep3 hx16 h8eps hReg hQlo hQ34
        hM1 hNMlo hNMhi hNlo hNhi hNge1 h4Nle2x hL' hU' hL'1
        hUge2N14 hUge18 hUge10 hUge3 hUge1 hKℓLe
        hNormμ hNormΛ hNorm1 hDivμ hDivΛ hDiv1 hDivβ hRoughμ hRoughΛ hRough1 hβk0
        (fun D' L' R' D₁' D₂' L₁' L₂' hD3 hL1' hR'3 hD20 hD2x hL2x hR'20 hR'2x hDLR hD1a hD2a hL1a hL2a =>
          hSWconv x D' L' R' D₁' D₂' L₁' L₂' f_μ f_1 hx16 hD3 hL1' hR'3 hD20 hD2x hL2x hR'20 hR'2x
            (by simpa only [one_mul] using hDLR)
            hD1a hD2a hL1a hL2a hDivμ hDiv1 hRoughμ hRough1 (hSWmu x D' hx16 hD3 hD20 hD2x))
        hSW_fΛ hSep3 hCombBox
    simp_rw [hRewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2xPos.le, ← Finset.mul_sum]
    have hTriAB :
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖(∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
                if d * k ∈ Finset.Icc L' U'
                then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0) +
             (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
                if d * k * ℓ ∈ Finset.Icc L' U'
                then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0)‖) ≤
        (16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb)) * x / (Real.log x) ^ (A + 1) := by
      have h1 := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
          norm_add_le
            (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U',
              if d * k ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * m) else 0)
            (∑ d ∈ Finset.Ioc U U', ∑ k ∈ Finset.Ioc U U', ∑ ℓ ∈ Finset.Ioc 1 U',
              if d * k * ℓ ∈ Finset.Icc L' U'
              then f_μ d * f_Λ k * f_1 ℓ * ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0)
      simp only [Finset.sum_add_distrib] at h1
      linarith only [h1, hPieceA, hPieceB, show
        16 * (C_sep2 + C_comb) * x / (Real.log x) ^ (A + 1) + 64 * (C_sep3 + C_comb) * x / (Real.log x) ^ (A + 1) =
        (16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb)) * x / (Real.log x) ^ (A + 1) by ring]
    calc
      _ ≤ (2 * Real.log x) * ((16 * (C_sep2 + C_comb) + 64 * (C_sep3 + C_comb)) * x / (Real.log x) ^ (A + 1)) :=
        mul_le_mul hLog2xLe hTriAB (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = C_big * x / (Real.log x) ^ A := by
        dsimp [C_big]
        rw [Real.rpow_add hlogPos A 1, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']
  · have hEmp : Finset.Icc L' U' = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hEmp, Finset.sum_empty, norm_zero, Finset.sum_const_zero]
    dsimp [C_big]; positivity


private lemma card_two_tuple_fiber_le {I₁ I₂ : Finset ℕ} {r : ℕ} (hr1 : 1 ≤ r) :
    ((I₁ ×ˢ I₂).filter (fun t => t.1 * t.2 = r)).card ≤ r.divisors.card := by
  let S := (I₁ ×ˢ I₂).filter (fun t => t.1 * t.2 = r)
  have hInj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    dsimp only at heq; subst heq
    have hp1 : a₁ * b₁ = r := (Finset.mem_filter.mp h1).2
    have hp2 : a₁ * b₂ = r := (Finset.mem_filter.mp h2).2
    have ha0 : 0 < a₁ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp1; omega
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha0 (hp1.trans hp2.symm))
  have hSub : S.image Prod.fst ⊆ r.divisors := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨⟨t.2, ((Finset.mem_filter.mp ht).2).symm⟩, by omega⟩
  calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ r.divisors.card := Finset.card_le_card hSub


private lemma basicTypeII_prime_power_body_le
    {a : ℤ} {A c₂ C_phi M_a logFac x Q : ℝ} {k₀ B_e X : ℕ} {Bad : Finset (ℕ × ℕ)}
    (hc2pos : 0 < c₂) (hCphiPos : 0 < C_phi) (hMa1 : 1 ≤ M_a)
    (hMaDef : M_a = max (4 * c₂ + (a.natAbs : ℝ) + 1) 1)
    (hLogFacDef : logFac = Real.log (2 * M_a) + 3)
    (hBe1 : 2 ^ (4 * k₀ + 2) + 2 ^ 8 ≤ B_e)
    (hBe2 : 3 + 2 ^ (2 * k₀ + 1) ≤ B_e)
    (hx16 : 16 ≤ x) (hQ1' : 1 ≤ Q) (hQleX : Q ≤ x)
    (hX3 : 3 ≤ X) (hXleR : (X : ℝ) ≤ 4 * c₂ * x)
    (hLog18 : (Real.log x) ^ (A + (B_e : ℝ) + 4) ≤ x ^ ((1 : ℝ) / 8))
    (hBadCard : (Bad.card : ℝ) ≤ 16 * c₂ * x * Real.log x / x ^ ((1 : ℝ) / 4))
    (hPhi : ∀ Q' : ℝ, 1 ≤ Q' → (∑ q ∈ dyadicIoc Q', (q.divisors.card : ℝ) ^ 1 / (Nat.totient q : ℝ)) ≤
      C_phi * (Real.log (max Q' 3)) ^ (2 ^ 1 + 1)) :
    Real.sqrt (Bad.card : ℝ) *
      (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * k₀ + 2 * 1)))) *
       Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
         ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) +
       (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
         Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * k₀ + 1)))) ≤
    (Real.sqrt (16 * c₂) *
      (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
       C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))))) * x / (Real.log x) ^ (A + 1) := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLogFacNn : 0 ≤ logFac := by
    rw [hLogFacDef]
    have : 0 ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    linarith only [this]
  let Y : ℕ := X + a.natAbs + 1
  have hY1 : 1 ≤ Y := by dsimp [Y]; omega
  have hYle : (Y : ℝ) ≤ M_a * x := by
    dsimp [Y]; rw [hMaDef]; push_cast
    have h1 : 4 * c₂ + (a.natAbs : ℝ) + 1 ≤ max (4 * c₂ + (a.natAbs : ℝ) + 1) 1 := le_max_left _ _
    have h2 : (a.natAbs : ℝ) + 1 ≤ ((a.natAbs : ℝ) + 1) * x := by
      have hnn : (0 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by positivity
      nlinarith only [hnn, hx16]
    nlinarith only [hXleR, h1, h2, hxPos]
  have hLogX : Real.log (X : ℝ) + 1 ≤ logFac * Real.log x := by
    have h4le : 4 * c₂ ≤ M_a := by
      rw [hMaDef]; linarith [le_max_left (4 * c₂ + (a.natAbs : ℝ) + 1) 1, Nat.cast_nonneg (α := ℝ) a.natAbs]
    have h1 : (X : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hXleR, h4le, hMa1, hxPos]
    have h2 : Real.log (X : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
      rw [← Real.log_mul (by positivity) hxPos.ne']
      exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) h1
    have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    rw [hLogFacDef]; nlinarith only [h2, h3, hlogGe2]
  have hLogXnn : 0 ≤ Real.log (X : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)); linarith
  have hLogY : Real.log (Y : ℝ) + 1 ≤ logFac * Real.log x := by
    have h1 : (Y : ℝ) ≤ (2 * M_a) * x := by nlinarith only [hYle, hMa1, hxPos]
    have h2 : Real.log (Y : ℝ) ≤ Real.log (2 * M_a) + Real.log x := by
      rw [← Real.log_mul (by positivity) hxPos.ne']
      exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h1
    have h3 : (0 : ℝ) ≤ Real.log (2 * M_a) := Real.log_nonneg (by linarith only [hMa1])
    rw [hLogFacDef]; nlinarith only [h2, h3, hlogGe2]
  have hLogYnn : 0 ≤ Real.log (Y : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1); linarith
  have hDivX : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
      (4 * c₂ * logFac ^ (2 ^ k)) * x * (Real.log x) ^ (2 ^ k) := fun k => by
    calc _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k) := sum_divisors_pow_le_log k (by omega)
      _ ≤ (4 * c₂ * x) * (logFac * Real.log x) ^ (2 ^ k) :=
        mul_le_mul hXleR (pow_le_pow_left₀ hLogXnn hLogX _) (by positivity) (by positivity)
      _ = (4 * c₂ * logFac ^ (2 ^ k)) * x * (Real.log x) ^ (2 ^ k) := by rw [mul_pow]; ring
  have hDivShift8 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1)))) ≤
      (2 * M_a * logFac ^ (2 ^ 8)) * x * (Real.log x) ^ (2 ^ 8) := by
    let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    have hSplitS := (Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => a < (n : ℤ))
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)).symm
    have hSide : ∀ T : Finset ℕ, T ⊆ S →
        Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
        (∑ n ∈ T, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8) ≤
        ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by
      intro T hTsub hInj
      have hImg : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
        intro m hm
        obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp (hTsub hnT)
        exact Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hnI).2; dsimp [Y]; omega⟩
      rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 8)) (fun u hu v hv h => hInj hu hv h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
    have hP' := hSide (S.filter (fun n : ℕ => a < (n : ℤ))) (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
      dsimp only at heq; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    have hN' := hSide (S.filter (fun n : ℕ => ¬ a < (n : ℤ))) (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
      dsimp only at heq
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
    have h2to1 : (∑ n ∈ S, (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8) ≤
        2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 8) := by linarith only [hSplitS, hP', hN']
    calc _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 8)) :=
          h2to1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log 8 hY1) (by norm_num))
      _ ≤ 2 * ((M_a * x) * (logFac * Real.log x) ^ (2 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hYle (pow_le_pow_left₀ hLogYnn hLogY _) (by positivity) (by positivity)) (by norm_num)
      _ = (2 * M_a * logFac ^ (2 ^ 8)) * x * (Real.log x) ^ (2 ^ 8) := by rw [mul_pow]; ring
  have hRtPow : ∀ d : ℕ, Real.sqrt ((Real.log x) ^ d) ≤ (Real.log x) ^ d := fun d =>
    Real.sqrt_le_iff.mpr ⟨by positivity, by have h : (1 : ℝ) ≤ (Real.log x) ^ d := one_le_pow₀ (by linarith only [hlogGe2]); nlinarith only [h]⟩
  have hF1 : Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * k₀ + 2 * 1)))) ≤
      Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt (Real.sqrt x) *
        (Real.log x) ^ (2 ^ (4 * k₀ + 2)) := by
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hDivX (4 * k₀ + 2)))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hRtPow _)).trans (hRtPow _)) (by positivity))
  have hF2 : Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) ≤
      Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ 8) := by
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDivShift8)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hRtPow _)).trans (hRtPow _)) (by positivity))
  have hF12 :
      Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * k₀ + 2 * 1)))) *
      Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) ≤
      (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) * Real.sqrt x * (Real.log x) ^ B_e := by
    have hPowB : (Real.log x) ^ (2 ^ (4 * k₀ + 2)) * (Real.log x) ^ (2 ^ 8) ≤ (Real.log x) ^ B_e := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlogGe2]) hBe1
    calc _ ≤ (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ (4 * k₀ + 2))) *
          (Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) * Real.sqrt (Real.sqrt x) * (Real.log x) ^ (2 ^ 8)) :=
        mul_le_mul hF1 hF2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) *
          (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) *
          ((Real.log x) ^ (2 ^ (4 * k₀ + 2)) * (Real.log x) ^ (2 ^ 8)) := by ring
      _ = (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) * Real.sqrt x *
          ((Real.log x) ^ (2 ^ (4 * k₀ + 2)) * (Real.log x) ^ (2 ^ 8)) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (by positivity)
  have hF3 :
      (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * k₀ + 1))) ≤
      (C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1)))) * Real.sqrt x * (Real.log x) ^ B_e := by
    have hPhiQ : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤ C_phi * 8 * (Real.log x) ^ 3 := by
      have h1 := hPhi Q hQ1'; simp only [pow_one] at h1
      have hLogMax : Real.log (max Q 3) ≤ 2 * Real.log x := by
        have := Real.log_le_log (by positivity) (max_le hQleX (show (3 : ℝ) ≤ x by linarith only [hx16]))
        linarith only [this, hlogPos]
      have hPow := pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right Q (3 : ℝ)])) hLogMax 3
      rw [mul_pow] at hPow
      exact h1.trans (by simpa [mul_assoc, show (2 : ℝ) ^ 3 = 8 by norm_num] using mul_le_mul_of_nonneg_left hPow hCphiPos.le)
    have hRt3 : Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * k₀ + 1))) ≤
        Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))) * Real.sqrt x * (Real.log x) ^ (2 ^ (2 * k₀ + 1)) := by
      have h1 := Real.sqrt_le_sqrt (hDivX (2 * k₀ + 1))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hRtPow _) (by positivity))
    have hPowB : (Real.log x) ^ 3 * (Real.log x) ^ (2 ^ (2 * k₀ + 1)) ≤ (Real.log x) ^ B_e := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlogGe2]) hBe2
    calc _ ≤ (C_phi * 8 * (Real.log x) ^ 3) *
          (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))) * Real.sqrt x * (Real.log x) ^ (2 ^ (2 * k₀ + 1))) :=
        mul_le_mul hPhiQ hRt3 (Real.sqrt_nonneg _) (by positivity)
      _ = (C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1)))) * Real.sqrt x *
          ((Real.log x) ^ 3 * (Real.log x) ^ (2 ^ (2 * k₀ + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowB (by positivity)
  have hRtBad : Real.sqrt (Bad.card : ℝ) ≤
      Real.sqrt (16 * c₂) * Real.sqrt x * Real.log x / x ^ ((1 : ℝ) / 8) := by
    have h1 := Real.sqrt_le_sqrt hBadCard
    have hEq : Real.sqrt (16 * c₂ * x * Real.log x / x ^ ((1 : ℝ) / 4)) =
        Real.sqrt (16 * c₂) * Real.sqrt x * Real.sqrt (Real.log x) / x ^ ((1 : ℝ) / 8) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (x ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hxPos.le,
        show ((1 : ℝ) / 4) * ((1 : ℝ) / 2) = (1 : ℝ) / 8 by norm_num]
    rw [hEq] at h1
    have hRtL : Real.sqrt (Real.log x) ≤ Real.log x := by simpa using hRtPow 1
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRtL (by positivity)) (by positivity))
  have hLogRat : Real.log x * (Real.log x) ^ B_e / x ^ ((1 : ℝ) / 8) ≤ 1 / (Real.log x) ^ (A + 1) := by
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos _), one_mul]
    calc Real.log x * (Real.log x) ^ B_e * (Real.log x) ^ (A + 1)
          = (Real.log x) ^ (A + (B_e : ℝ) + 2) := by
            nth_rw 1 [← Real.rpow_one (Real.log x)]
            rw [← Real.rpow_natCast (Real.log x) B_e, ← Real.rpow_add hlogPos, ← Real.rpow_add hlogPos]
            congr 1; ring
      _ ≤ (Real.log x) ^ (A + (B_e : ℝ) + 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 8) := hLog18
  have hSumF := add_le_add hF12 hF3
  have hLhsNn : 0 ≤
      Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * k₀ + 2 * 1)))) *
      Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) +
      (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * k₀ + 1))) := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

      (mul_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  calc
    _ ≤ (Real.sqrt (16 * c₂) * Real.sqrt x * Real.log x / x ^ ((1 : ℝ) / 8)) *
        (((Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) +
          C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1)))) * Real.sqrt x * (Real.log x) ^ B_e) := by
      refine mul_le_mul hRtBad ?_ hLhsNn (by positivity)
      linarith only [hSumF, show
        (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
         Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) * Real.sqrt x * (Real.log x) ^ B_e +
        (C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1)))) * Real.sqrt x * (Real.log x) ^ B_e =
        ((Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
          Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8)))) +
         C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1)))) * Real.sqrt x * (Real.log x) ^ B_e by ring]
    _ = (Real.sqrt (16 * c₂) *
          (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
           C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))))) *
        (Real.sqrt x * Real.sqrt x) * (Real.log x * (Real.log x) ^ B_e / x ^ ((1 : ℝ) / 8)) := by ring
    _ = (Real.sqrt (16 * c₂) *
          (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
           C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))))) *
        x * (Real.log x * (Real.log x) ^ B_e / x ^ ((1 : ℝ) / 8)) := by rw [Real.mul_self_sqrt hxPos.le]
    _ ≤ (Real.sqrt (16 * c₂) *
          (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
           Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
           C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))))) *
        x * (1 / (Real.log x) ^ (A + 1)) := mul_le_mul_of_nonneg_left hLogRat (by positivity)
    _ = _ := by ring


private lemma basicTypeII_prime_power_head_le
    {a : ℤ} {A x Q : ℝ} {k₀ B_e X : ℕ}
    (hx16 : 16 ≤ x) (hQ1' : 1 ≤ Q) (hQ34 : Q ≤ x ^ ((3 : ℝ) / 4)) (hQleX : Q ≤ x)
    (hLog18 : (Real.log x) ^ (A + (B_e : ℝ) + 4) ≤ x ^ ((1 : ℝ) / 8)) :
    (if 1 ≤ a ∧ a.natAbs ≤ X then
      ((a.natAbs.divisors.card : ℝ) ^ (k₀ + 1)) * (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) else 0) ≤
    (2 * ((a.natAbs + 1 : ℝ) ^ (k₀ + 1)) * 2 * 4) * x / (Real.log x) ^ (A + 1) := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  split_ifs
  · have hTauA : (a.natAbs.divisors.card : ℝ) ≤ (a.natAbs + 1 : ℝ) := by
      by_cases ha0 : a.natAbs = 0
      · simp [ha0]
      · have hSub : a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
            have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
            Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.mem_divisors.mp hd).1⟩
        exact_mod_cast ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc])).trans (Nat.le_succ _)
    have hSumTauQ : (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) ≤ 2 * Q * (4 * (Real.log x) ^ 2) := by
      have hFl1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith only [hQ1'])
      have hSub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hLog : Real.log (⌊2 * Q⌋₊ : ℝ) + 1 ≤ 2 * Real.log x := by
        have h3 : Real.log (⌊2 * Q⌋₊ : ℝ) ≤ Real.log (2 * Q) := Real.log_le_log (by exact_mod_cast hFl1) (Nat.floor_le (by linarith only [hQ1']))
        have h4 : Real.log (2 * Q) ≤ Real.log x + Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by linarith only [hQ1'])]
          linarith only [Real.log_le_log (by linarith only [hQ1']) hQleX]
        linarith [Real.log_two_lt_d9, hlogGe2]
      have hLogNn : 0 ≤ Real.log (⌊2 * Q⌋₊ : ℝ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
      calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ 1) := by
            simpa using Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log (⌊2 * Q⌋₊ : ℝ) + 1) ^ (2 ^ 1) := sum_divisors_pow_le_log 1 hFl1
        _ ≤ (2 * Q) * (2 * Real.log x) ^ 2 :=
          mul_le_mul (Nat.floor_le (by linarith only [hQ1'])) (pow_le_pow_left₀ hLogNn hLog 2) (by positivity) (by linarith only [hQ1'])
        _ = 2 * Q * (4 * (Real.log x) ^ 2) := by ring
    have hQlog : Q * (Real.log x) ^ 2 ≤ x / (Real.log x) ^ (A + 1) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos _)]
      calc Q * (Real.log x) ^ 2 * (Real.log x) ^ (A + 1)
            = Q * (Real.log x) ^ (A + 3) := by
              rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hlogPos]; congr 2; ring
        _ ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ (A + (B_e : ℝ) + 4) :=
            mul_le_mul hQ34 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2])
              (by linarith only [Nat.cast_nonneg (α := ℝ) B_e])) (by positivity) (by positivity)
        _ ≤ x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 8) := mul_le_mul_of_nonneg_left hLog18 (by positivity)
        _ = x ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_add hxPos]; norm_num
        _ ≤ x := by
            simpa only [Real.rpow_one] using
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
                (show (7 : ℝ) / 8 ≤ 1 by norm_num))
    calc _ ≤ ((a.natAbs + 1 : ℝ) ^ (k₀ + 1)) * (2 * Q * (4 * (Real.log x) ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hTauA _) hSumTauQ (by positivity) (by positivity)
      _ = ((a.natAbs + 1 : ℝ) ^ (k₀ + 1) * 2 * 4) * (Q * (Real.log x) ^ 2) := by ring
      _ ≤ ((a.natAbs + 1 : ℝ) ^ (k₀ + 1) * 2 * 4) * (x / (Real.log x) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_left hQlog (by positivity)
      _ ≤ (2 * ((a.natAbs + 1 : ℝ) ^ (k₀ + 1)) * 2 * 4) * x / (Real.log x) ^ (A + 1) := by
          rw [mul_div_assoc']; refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hxPos.le) (by positivity)
          have : (0 : ℝ) ≤ (a.natAbs + 1 : ℝ) ^ (k₀ + 1) := by positivity
          linarith only [this]
  · positivity




private lemma basicTypeII_prime_power_err_le
    {a : ℤ} {ε A B₀ c₁ c₂ : ℝ} (hε : 0 < ε) (_hA : 0 < A) (_hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' v : ℕ) (β : ℕ → ℂ),
        X₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → v ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
              (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) *
                (∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (n * m))‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨C_phi, hCphiPos, hPhi⟩ := sum_dyadicIoc_tau_pow_div_totient_le 1
  obtain ⟨B_e, hBe⟩ : ∃ B_e : ℕ, B_e = 2 ^ (4 * k₀ + 2) + 2 ^ 8 + 20 := ⟨_, rfl⟩
  let M_a : ℝ := max (4 * c₂ + (a.natAbs : ℝ) + 1) 1
  let logFac : ℝ := Real.log (2 * M_a) + 3
  have hMa1 : 1 ≤ M_a := le_max_right _ _
  have hEv : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (A + (B_e : ℝ) + 4) ≤ x ^ ((1 : ℝ) / 8) ∧
      (4 : ℝ) ≤ x ^ ((1 : ℝ) / 10) ∧ 3 ≤ 4 * c₂ * x := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + (B_e : ℝ) + 4) (by norm_num : (0 : ℝ) < 1 / 8)).bound (by norm_num : (0 : ℝ) < 1)
    have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (4 : ℝ)
    filter_upwards [ho, h4, eventually_ge_atTop (max 16 (3 / (4 * c₂) + 1))] with x hx h4x hxB
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hxB
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    have h3 : 3 ≤ 4 * c₂ * x := by
      have hle : 3 / (4 * c₂) + 1 ≤ x := (le_max_right _ _).trans hxB
      have heq : 4 * c₂ * (3 / (4 * c₂)) = 3 := by field_simp [hc2pos.ne']
      nlinarith only [hle, heq, hc2pos]
    refine ⟨?_, h4x, h3⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let C_head : ℝ := 2 * ((a.natAbs + 1 : ℝ) ^ (k₀ + 1)) * 2 * 4
  let C_body : ℝ :=
    Real.sqrt (16 * c₂) *
      (Real.sqrt (Real.sqrt (4 * c₂ * logFac ^ (2 ^ (4 * k₀ + 2)))) *
       Real.sqrt (Real.sqrt (2 * M_a * logFac ^ (2 ^ 8))) +
       C_phi * 8 * Real.sqrt (4 * c₂ * logFac ^ (2 ^ (2 * k₀ + 1))))
  let C_big : ℝ := 4 * (C_head + C_body) + 1
  refine ⟨C_big, by dsimp [C_big, C_head, C_body]; positivity, X₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ N M L' v β hxBig hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hv hDivβ
  have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hxBig
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  obtain ⟨hLog18, h4_10, h4cx3⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge1 : 1 ≤ N := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hNge12
  have hNleX : N ≤ x := hNhi.trans (by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
        (show (4 : ℝ) / 7 - (5 : ℝ) / 2 * ε₁ ≤ 1 by linarith only [hε1Pos])))
  have hLog2xLe : Real.log (2 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith only [hx16]) (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)).trans_eq (by rw [Real.log_pow]; ring)
  let All := Finset.Icc 1 ⌊2 * N⌋₊ ×ˢ dyadicIoc M
  let Bad := ((Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)) ×ˢ dyadicIoc M
  let prod2 : ℕ × ℕ → ℕ := fun t => t.1 * t.2
  let coeff2 : ℕ × ℕ → ℂ := fun t =>
    (if IsRoughGt (z0Param x) t.1 then ((ArithmeticFunction.vonMangoldt t.1 / (2 * Real.log x) : ℝ) : ℂ) else 0) * β t.2
  have hBadSub : Bad ⊆ All := by
    intro t ht
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor hNge1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi.trans hv⟩, hm⟩
  have hEqBad : ∀ q : ℕ,
      (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) *
          (∑ m ∈ dyadicIoc M, β m * apWeightC a q (n * m))) =
      ((2 * Real.log x : ℝ) : ℂ) * ∑ t ∈ Bad, coeff2 t * apWeightC a q (prod2 t) := fun q => by
    dsimp [Bad, coeff2, prod2]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · have hne : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast hlogPos.ne'
      push_cast; field_simp [hne]
    · simp
  simp_rw [hEqBad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * Real.log x by positivity), ← Finset.mul_sum]
  let X : ℕ := ⌊4 * c₂ * x⌋₊
  have hX3 : 3 ≤ X := Nat.le_floor h4cx3
  have hXleR : (X : ℝ) ≤ 4 * c₂ * x := Nat.floor_le (by positivity)
  have hProdMem : ∀ t ∈ All, 1 ≤ prod2 t ∧ prod2 t ≤ X := fun t ht => by
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp ht
    have hn1 : 1 ≤ t.1 := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ t.2 := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hnLe : (t.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith only [hNge1]))
    have hmLe : (t.2 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM1]))
    refine ⟨Nat.mul_pos hn1 hm1, Nat.le_floor ?_⟩
    dsimp [prod2]; push_cast
    have := mul_le_mul hnLe hmLe (Nat.cast_nonneg _) (by linarith only [hNge1])
    linarith only [this, hNMhi, show (2 * N) * (2 * M) = 4 * (N * M) by ring]
  have hCoeffBd : ∀ t ∈ All, ‖coeff2 t‖ ≤ ((prod2 t).divisors.card : ℝ) ^ k₀ := fun t ht => by
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp ht
    have hn1 : 1 ≤ t.1 := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ t.2 := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hpr1 : 1 ≤ prod2 t := (hProdMem t ht).1
    have h1 : ‖if IsRoughGt (z0Param x) t.1 then ((ArithmeticFunction.vonMangoldt t.1 / (2 * Real.log x) : ℝ) : ℂ) else 0‖ ≤ 1 := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)),
          div_le_one (by positivity)]
        have hnLe : (t.1 : ℝ) ≤ 2 * x := ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith only [hNge1]))).trans (by linarith only [hNleX])
        exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast hn1) hnLe).trans hLog2xLe)
      · simp
    have h2 : ‖β t.2‖ ≤ ((prod2 t).divisors.card : ℝ) ^ k₀ := by
      have hdivM : (t.2.divisors.card : ℝ) ≤ ((prod2 t).divisors.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left t.2 t.1)))
      have hdm1 : (1 : ℝ) ≤ (t.2.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd t.2, by omega⟩⟩)
      calc ‖β t.2‖ ≤ (t.2.divisors.card : ℝ) ^ B₀ := hDivβ t.2 hm1
        _ ≤ (t.2.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hdm1 (Nat.le_ceil B₀)
        _ = (t.2.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ ((prod2 t).divisors.card : ℝ) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hdivM k₀
    dsimp [coeff2]; rw [norm_mul]
    calc _ ≤ 1 * ((prod2 t).divisors.card : ℝ) ^ k₀ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hBadCard : (Bad.card : ℝ) ≤ 16 * c₂ * x * Real.log x / x ^ ((1 : ℝ) / 4) := by
    have hPPsub : (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
        (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0) := by
      intro n hn
      obtain ⟨hnI, hP⟩ := Finset.mem_filter.mp hn
      have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor hNge1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hnI).1; omega, (Finset.mem_Icc.mp hnI).2.trans hv⟩, hP⟩
    have hPPcard : (((Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
        Real.sqrt (2 * N) * (4 * Real.log x) := by
      have h1 := (Finset.card_le_card hPPsub).trans (card_nonprime_prime_powers_Icc_le ⌊2 * N⌋₊)
      have hRt : (Nat.sqrt ⌊2 * N⌋₊ : ℝ) ≤ Real.sqrt (2 * N) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith only [hNge1])]
        have hsq : Nat.sqrt ⌊2 * N⌋₊ * Nat.sqrt ⌊2 * N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.sqrt_le ⌊2 * N⌋₊
        calc (Nat.sqrt ⌊2 * N⌋₊ : ℝ) ^ 2 = ((Nat.sqrt ⌊2 * N⌋₊ * Nat.sqrt ⌊2 * N⌋₊ : ℕ) : ℝ) := by rw [sq]; push_cast; rfl
          _ ≤ (⌊2 * N⌋₊ : ℝ) := Nat.cast_le.mpr hsq
          _ ≤ 2 * N := Nat.floor_le (by linarith only [hNge1])
      have hLg : ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * Real.log x :=
        h5TypeII_nat_log2_add_one_le_three_log hx16 ((Nat.floor_le (by linarith only [hNge1])).trans (by linarith only [hNleX, hxPos]))
      calc _ ≤ (Nat.sqrt ⌊2 * N⌋₊ : ℝ) * ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ Real.sqrt (2 * N) * (4 * Real.log x) := mul_le_mul hRt hLg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
      have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hM1]))
    have hRtNge : x ^ ((1 : ℝ) / 4) ≤ Real.sqrt N := by
      have h1 := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hxPos.le, ← Real.sqrt_eq_rpow] at h1
      simpa only [show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num] using h1
    have hRt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc
      (Bad.card : ℝ) = (((Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) *
          ((dyadicIoc M).card : ℝ) := by dsimp [Bad]; simp [Finset.card_product]
      _ ≤ (Real.sqrt (2 * N) * (4 * Real.log x)) * (2 * M) :=
        mul_le_mul hPPcard hCardM (Nat.cast_nonneg _) (by positivity)
      _ = 8 * Real.sqrt 2 * ((N * M) / Real.sqrt N) * Real.log x := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hSq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith only [hNge1])
        field_simp [(Real.sqrt_pos.mpr (by linarith only [hNge1] : 0 < N)).ne']
        nlinarith only [hSq]
      _ ≤ 8 * 2 * ((c₂ * x) / x ^ ((1 : ℝ) / 4)) * Real.log x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hRt2 (by norm_num))
            (div_le_div₀ (by positivity) hNMhi (by positivity) hRtNge) (by positivity) (by norm_num))
          hlogPos.le
      _ = 16 * c₂ * x * Real.log x / x ^ ((1 : ℝ) / 4) := by ring
  have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        (q.divisors.card : ℝ) * ‖∑ t ∈ Bad, coeff2 t * apWeightC a q (prod2 t)‖) ≤
      (C_head + C_body) * x / (Real.log x) ^ (A + 1) := by
    intro Q hQge hQle
    have hQ1' : 1 ≤ Q := (by nlinarith only [hQ1, hQ2] : 1 ≤ Q₁ * Q₂).trans hQge
    have hQ34 : Q ≤ x ^ ((3 : ℝ) / 4) := by
      calc Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) :=
          mul_le_mul ((by norm_num : (2 : ℝ) ≤ 4).trans h4_10) hQprod11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
    have hQleX : Q ≤ x := hQ34.trans (by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (3 : ℝ) / 4 ≤ 1 by norm_num)))
    have hSS := smallSets_tuple_apC_le 1 k₀ 1 a X hX3 Q All Bad hBadSub prod2 hProdMem coeff2 hCoeffBd
      (fun r hr => by simpa using card_two_tuple_fiber_le (Finset.mem_Icc.mp hr).1)
    simp only [pow_one] at hSS
    have hHead : (if 1 ≤ a ∧ a.natAbs ≤ X then
          ((a.natAbs.divisors.card : ℝ) ^ (k₀ + 1)) * (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ)) else 0) ≤
        C_head * x / (Real.log x) ^ (A + 1) :=
      basicTypeII_prime_power_head_le (a := a) (A := A) (k₀ := k₀) (B_e := B_e) (X := X)
        hx16 hQ1' hQ34 hQleX hLog18
    have hBe1 : 2 ^ (4 * k₀ + 2) + 2 ^ 8 ≤ B_e := by rw [hBe]; omega
    have hBe2 : 3 + 2 ^ (2 * k₀ + 1) ≤ B_e := by
      have hlt : 2 ^ (2 * k₀ + 1) ≤ 2 ^ (4 * k₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hBe]; omega
    have hBody :
        Real.sqrt (Bad.card : ℝ) *
          (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * k₀ + 2 * 1)))) *
           Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
             ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (1 + 1))))) +
           (∑ q ∈ dyadicIoc Q, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) *
             Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * k₀ + 1)))) ≤
        C_body * x / (Real.log x) ^ (A + 1) :=
      basicTypeII_prime_power_body_le (a := a) (A := A) (c₂ := c₂) (C_phi := C_phi) (M_a := M_a)
        (logFac := logFac) (k₀ := k₀) (B_e := B_e) (X := X) (Bad := Bad)
        hc2pos hCphiPos hMa1 rfl rfl hBe1 hBe2 hx16 hQ1' hQleX hX3 hXleR hLog18 hBadCard hPhi
    linarith only [hSS, hHead, hBody, show
      C_head * x / (Real.log x) ^ (A + 1) + C_body * x / (Real.log x) ^ (A + 1) =
      (C_head + C_body) * x / (Real.log x) ^ (A + 1) by ring]
  have hMerge := q1q2_sum_le_two_dyadic_single_q a hQ1 hQ2
    (fun q => ‖∑ t ∈ Bad, coeff2 t * apWeightC a q (prod2 t)‖) (fun _ => norm_nonneg _)
  have h1 := hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2])
  have h2 := hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl
  calc
    (2 * Real.log x) * _ ≤ (2 * Real.log x) * (2 * (C_head + C_body) * x / (Real.log x) ^ (A + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hMerge, h1, h2, show
        (C_head + C_body) * x / (Real.log x) ^ (A + 1) + (C_head + C_body) * x / (Real.log x) ^ (A + 1) =
        2 * (C_head + C_body) * x / (Real.log x) ^ (A + 1) by ring]
    _ = 4 * (C_head + C_body) * x / (Real.log x) ^ A := by
      rw [Real.rpow_add hlogPos A 1, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', hlogPos.ne']; ring
    _ ≤ C_big * x / (Real.log x) ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_big]; linarith) hxPos.le) (by positivity)





theorem basicTypeII_one_prime
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hSmooth : LemmaTripleSmoothHyp)
    (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ N M : ℝ) (L' U' : ℕ) (β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ M → c₁ * x ≤ N * M → N * M ≤ c₂ * x →
        x ^ ((5 : ℝ) / 2 * internalEps ε) * (Q₁ * Q₂) ≤ N →
        N ≤ x ^ ((4 : ℝ) / 7 - (5 : ℝ) / 2 * internalEps ε) →
        ⌊N⌋₊ < L' → U' ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime,
              ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C₁, hC1Pos, X₁, hX1_16, hT1⟩ := h5TypeII_vaughan_term1_le hSmooth ha hε hA hB0 hc1 hc12
  obtain ⟨C₂, hC2Pos, X₂, hX2_16, hT2⟩ := h5TypeII_vaughan_term2_le hGRH hSmooth hComb ha hε hA hB0 hc1 hc12
  obtain ⟨C₃, hC3Pos, X₃, hX3_16, hT3⟩ := vaughan_term3_le hGRH hComb ha hε hA hB0 hc1 hc12
  obtain ⟨C_pp, hCppPos, X_pp, hXpp_16, hPP⟩ := basicTypeII_prime_power_err_le (a := a) hε hA hB0 hc1 hc12

  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x < x ^ ((1 : ℝ) / 2) ∧ (4 : ℝ) < x ^ ((3 : ℝ) / 8) := by
    have hLL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ)
    have h4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_gt_atTop (4 : ℝ)
    filter_upwards [hLL, h4, eventually_ge_atTop (16 : ℝ)] with x hll h4x hx16
    refine ⟨?_, h4x⟩
    dsimp [z0Param]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpow : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hll 3; norm_num at this; exact this
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨X_z, hXz⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max (max X₁ X₂) (max (max X₃ X_pp) (max 16 X_z))
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := C₁ + C₂ + C₃ + C_pp
  let C_small : ℝ := 32 * c₂ * X₀ ^ 2 * ((4 * c₂ * X₀ + 1) ^ k₀) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ N M L' U' β hx16 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hU' hDivβ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hNge12 : x ^ ((1 : ℝ) / 2) ≤ N := by
    calc x ^ ((1 : ℝ) / 2) ≤ x ^ ((5 : ℝ) / 2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ ((5 : ℝ) / 2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
      _ ≤ x ^ ((5 : ℝ) / 2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ ≤ N := hNlo
  have hNge4 : 4 ≤ N := (by
    have h1 := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h16] : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2)).trans hNge12
  by_cases hxBig : X₀ ≤ x
  · have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxBig)
    have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hxBig)
    have hx3 : X₃ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hxBig))
    have hxPP : X_pp ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hxBig))
    obtain ⟨hzLt, h4_38⟩ := hXz x ((le_max_right 16 X_z).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hxBig)))
    let S_Q := ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) ×ˢ
      ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    let w : (ℕ × ℕ) → ℕ → ℂ := fun qq n => ∑ m ∈ dyadicIoc M, β m * apWeightC a (qq.1 * qq.2) (n * m)

    have hPrEq : ∀ qq : ℕ × ℕ,
        (∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, w qq p) =
        ∑ n ∈ Finset.Icc L' U', ((1 / Real.log (n : ℝ) : ℝ) : ℂ) *
          (if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0) := fun qq => by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hpr : n.Prime
      · have hlogPosN : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
        simp only [hpr, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        have hne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogPosN.ne'
        simp only [one_div, Complex.ofReal_inv]
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      · simp only [hpr, ↓reduceIte, mul_zero]
    rw [← Finset.sum_product']
    dsimp only [w] at hPrEq
    simp_rw [hPrEq]
    have hU_lt_L' : ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊ < L' := by
      have h1 : x ^ ((3 : ℝ) / 8) ≤ N ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hNge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hxPos.le] at this
        simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
      have hEq : N ^ ((1 : ℝ) / 4) * N ^ ((3 : ℝ) / 4) = N := by rw [← Real.rpow_add (by linarith)]; norm_num
      have h4N : 4 * N ^ ((1 : ℝ) / 4) < N := by
        nlinarith only [h1, h4_38, hEq, show (0 : ℝ) < N ^ ((1 : ℝ) / 4) by positivity]
      have hL'gt : N < (L' : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast hL'
        linarith [Nat.lt_floor_add_one N]
      exact_mod_cast ((Nat.floor_le (by positivity)).trans_lt (h4N.trans hL'gt))

    have hPref : ∀ v ∈ Finset.Icc L' U',
        (∑ qq ∈ S_Q, ‖∑ n ∈ Finset.Icc L' v,
          if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0‖) ≤
        C_big * x / (Real.log x) ^ A := by
      intro v hv
      have hvU' : v ≤ ⌊2 * N⌋₊ := (Finset.mem_Icc.mp hv).2.trans hU'
      let U : ℕ := ⌊4 * N ^ ((1 : ℝ) / 4)⌋₊
      have hSplitV : ∀ qq : ℕ × ℕ,
          (∑ n ∈ Finset.Icc L' v, if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w qq n else 0) =
          (∑ n ∈ Finset.Icc L' v, (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) -
          (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) := fun qq => by
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnGtN : N < (n : ℝ) := by
          have : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL' (Finset.mem_Icc.mp hn).1)
          linarith [Nat.lt_floor_add_one N]
        by_cases hpr : n.Prime
        · have hR : IsRoughGt (z0Param x) n := fun p hp hpn => by
            rw [(Nat.prime_dvd_prime_iff_eq hp hpr).mp hpn]; linarith only [hzLt, hNge12, hnGtN]
          simp only [hpr, hR, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
        · by_cases hlam : ArithmeticFunction.vonMangoldt n = 0
          · simp only [hpr, hlam, not_false_eq_true, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
              Complex.ofReal_zero, ite_self, zero_mul, sub_self]
          · simp only [hpr, hlam, not_false_eq_true, ne_eq, and_self, ↓reduceIte, sub_self]
      have hVaugh : ∀ qq : ℕ × ℕ,
          (∑ n ∈ Finset.Icc L' v, (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w qq n) =
          (∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w qq n) -
          (∑ n ∈ Finset.Icc L' v,
            (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w qq n) +
          (∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w qq n) := fun qq => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnGtU : U < n := lt_of_lt_of_le hU_lt_L' (Finset.mem_Icc.mp hn).1
        have hId := congrArg (Complex.ofReal : ℝ → ℂ) (rough_vaughan_identity (z0Param x) U U n hnGtU)
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
          apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_intCast] at hId
        rw [hId]; ring
      dsimp only [S_Q]; rw [Finset.sum_product]
      have hTri : ∀ q₁ q₂ : ℕ,
          ‖∑ n ∈ Finset.Icc L' v, if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * w (q₁, q₂) n else 0‖ ≤
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ Finset.Icc L' v,
            (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n‖ +
          ‖∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w (q₁, q₂) n‖ := fun q₁ q₂ => by
        rw [hSplitV (q₁, q₂), hVaugh (q₁, q₂)]
        have h1 := norm_sub_le
          ((∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n) -
           (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n) +
           (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n))
          (∑ n ∈ (Finset.Icc L' v).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            (if IsRoughGt (z0Param x) n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * w (q₁, q₂) n)
        have h2 := norm_add_le
          ((∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n) -
           (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n))
          (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc (U + 1) n).filter (fun d => d ∣ n),
              ∑ k ∈ (Finset.Icc (U + 1) (n / d)).filter (fun k => k ∣ (n / d)),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) k then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
                (if IsRoughGt (z0Param x) ((n / d) / k) then (1 : ℂ) else 0)) * w (q₁, q₂) n)
        have h3 := norm_sub_le
          (∑ n ∈ Finset.Icc L' v, (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ n),
              (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
              (if IsRoughGt (z0Param x) (n / d) then (Real.log ((n / d : ℕ) : ℝ) : ℂ) else 0)) * w (q₁, q₂) n)
          (∑ n ∈ Finset.Icc L' v, (∑ r ∈ (Finset.Icc 1 (U * U)).filter (fun r => r ∣ n),
              (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ r ∧ r / d ≤ U),
                (if IsRoughGt (z0Param x) d then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                (if IsRoughGt (z0Param x) (r / d) then (ArithmeticFunction.vonMangoldt (r / d) : ℂ) else 0)) *
              (if IsRoughGt (z0Param x) (n / r) then (1 : ℂ) else 0)) * w (q₁, q₂) n)
        linarith only [h1, h2, h3]
      have hB1 := hT1 x Q₁ Q₂ N M L' v β hx1 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB2 := hT2 x Q₁ Q₂ N M L' v β hx2 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB3 := hT3 x Q₁ Q₂ N M L' v β hx3 hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hB4 := hPP x Q₁ Q₂ N M L' v β hxPP hReg hQlo hM1 hNMlo hNMhi hNlo hNhi hL' hvU' hDivβ
      have hSum := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ => hTri q₁ q₂
      simp only [Finset.sum_add_distrib] at hSum
      dsimp only [w] at hSum
      linarith only [hSum, hB1, hB2, hB3, hB4, show
        C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A + C₃ * x / (Real.log x) ^ A + C_pp * x / (Real.log x) ^ A =
        C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring]
    have hL'ge3 : 3 ≤ L' := by have : 4 ≤ ⌊N⌋₊ := Nat.le_floor hNge4; omega
    have hAbel := abel_sum_decreasing_norm_le S_Q (B := C_big * x / (Real.log x) ^ A)
      (c := fun n : ℕ => 1 / Real.log (n : ℝ))
      (by dsimp [C_big]; positivity)
      (fun n hn => one_div_nonneg.mpr (Real.log_nonneg (by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega))))
      (fun v hv => one_div_le_one_div_of_le
        (Real.log_pos (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 1 < v by omega)))
        (Real.log_le_log (by have := (Finset.mem_Icc.mp hv).1; exact_mod_cast (show 0 < v by omega)) (by push_cast; linarith)))
      hPref
    refine hAbel.trans ?_
    have hFacLe1 : (if L' ≤ U' then 1 / Real.log (L' : ℝ) else 0) ≤ 1 := by
      split_ifs
      · rw [div_le_one (Real.log_pos (by exact_mod_cast (show 1 < L' by omega)))]
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans (show (3 : ℝ) ≤ (L' : ℝ) by exact_mod_cast hL'ge3))
        rwa [Real.log_exp] at h2
      · norm_num
    calc
      _ ≤ 1 * (C_big * x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_right hFacLe1 (by dsimp [C_big]; positivity)
      _ = C_big * x / (Real.log x) ^ A := one_mul _
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity)
  ·
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
    have hX0pos : 0 < X₀ := lt_of_lt_of_le hxPos hxLt.le
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
    have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
    have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
      have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
        (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
      linarith only [h1, hQle, hxLt]
    have h2M : 2 * M ≤ 4 * c₂ * X₀ := by nlinarith only [hNMhi, hNge4, hM1, hc1, hc12, hxLt]
    have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ m ∈ dyadicIoc M, β m * apWeightC a (q₁ * q₂) (p * m)‖ ≤
          8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀) := by
      intro q₁ hq1 q₂ hq2
      have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
      have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
      have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
        have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
        have h1 := norm_apWeightC_le a (q₁ * q₂) r
        have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      have hCardP : (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) ≤ 2 * N := by
        have hSub : (Finset.Icc L' U').filter Nat.Prime ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun p hp => by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith only [hNge4])
          exact Finset.mem_Icc.mpr ⟨by omega, this.2.trans hU'⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hNge4]))
      have hCardM : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
        have hSub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hM1]))
      calc
        _ ≤ ∑ _p ∈ (Finset.Icc L' U').filter Nat.Prime, ∑ _m ∈ dyadicIoc M, (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hmLe : (m : ℝ) ≤ 4 * c₂ * X₀ := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM1]))).trans h2M
          have hSub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
              have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
              Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
          have hTau : (m.divisors.card : ℝ) ≤ 4 * c₂ * X₀ + 1 :=
            ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (m.divisors.card : ℝ) ≤ (m : ℝ))).trans (by linarith only [hmLe])
          have hd1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
          have hβ : ‖β m‖ ≤ (4 * c₂ * X₀ + 1) ^ k₀ :=
            (hDivβ m hm1).trans ((Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)).trans
              ((Real.rpow_natCast _ k₀).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀)))
          rw [norm_mul]
          calc _ ≤ (4 * c₂ * X₀ + 1) ^ k₀ * 2 := mul_le_mul hβ (hAp2 _) (norm_nonneg _) (by positivity)
            _ = 2 * (4 * c₂ * X₀ + 1) ^ k₀ := mul_comm _ _
        _ = (((Finset.Icc L' U').filter Nat.Prime).card : ℝ) * ((dyadicIoc M).card : ℝ) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) := by simp [mul_assoc]
        _ ≤ (2 * N) * (2 * M) * (2 * (4 * c₂ * X₀ + 1) ^ k₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCardP hCardM (Nat.cast_nonneg _) (by linarith only [hNge4])) (by positivity)
        _ = 8 * (N * M) * (4 * c₂ * X₀ + 1) ^ k₀ := by ring
        _ ≤ 8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀ := by
          have hnn : 0 ≤ (4 * c₂ * X₀ + 1) ^ k₀ := by positivity
          nlinarith only [hNMhi, hnn]
    have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (8 * c₂ * x * ((4 * c₂ * X₀ + 1) ^ k₀)) :=
      (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
          (by positivity))
    refine hSumLe.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    calc (2 * X₀) * (2 * X₀) * (8 * c₂ * x * (4 * c₂ * X₀ + 1) ^ k₀) * (Real.log x) ^ A
          = 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log x) ^ A := by ring
      _ ≤ 32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogPow (by positivity)
      _ = (32 * c₂ * X₀ ^ 2 * (4 * c₂ * X₀ + 1) ^ k₀ * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le



end
end Conjectures.Goldbach.Maynard11over21
