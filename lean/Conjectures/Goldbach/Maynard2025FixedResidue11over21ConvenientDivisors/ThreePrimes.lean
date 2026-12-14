import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart6
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
private lemma threePrimes_rough_box_le
    (hGRH : ExploreCentralWindowType2.GrhHyp) (hFouvry : PropFouvryHyp)
    (hSmallDiv : PropSmallDivisorHyp) (hTD : PropTripleDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A c₁ c₂ : ℝ} (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ P₁ P₂ P₃ : ℝ) (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        z1Param x ε ≤ P₁ → P₁ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₂ → P₂ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        z1Param x ε ≤ P₃ → P₃ ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε) →
        c₁ * x ≤ P₁ * P₂ * P₃ → P₁ * P₂ * P₃ ≤ c₂ * x →
        ⌊P₁⌋₊ < L₁ → U₁ ≤ ⌊2 * P₁⌋₊ →
        ⌊P₂⌋₊ < L₂ → U₂ ≤ ⌊2 * P₂⌋₊ →
        ⌊P₃⌋₊ < L₃ → U₃ ≤ ⌊2 * P₃⌋₊ →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)),
              ∑ m₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε)),
                ∑ m₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε)),
                  apWeightC a (q₁ * q₂) (m₁ * m₂ * m₃)‖ ≤
          C_1 * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW, hCSWpos, x_sw, hxSW16, hSWpkg⟩ := h5ThreePrimes_threePrimes_sw_package hGRH
  let E_dec1 : ℕ := h5ThreePrimes_smallSetsExp 2 3 A + 2
  let A_2 : ℝ := A + (E_dec1 : ℝ) + 1
  have hA2pos : 0 < A_2 := by dsimp [A_2]; positivity
  obtain ⟨C_v, hCvPos, x_v, hxV16, hVterm⟩ :=
    h5ThreePrimes_threePrimes_vterm_le hGRH hFouvry hSmallDiv ha hε hA (by positivity : 0 < c₁ / 2) (by linarith only [hc1, hc12] : c₁ / 2 ≤ c₂) hCSWpos
  obtain ⟨C_dec, hCdecPos, x_dec, hxDec16, hDec⟩ := h5ThreePrimes_threePrimes_decouple_d_le (a := a) (A := A) (c₂ := c₂) hA (by linarith only [hc1, hc12])
  obtain ⟨C_2, hC2Pos, x_2, hx2_16, hStep2⟩ := h5ThreePrimes_threePrimes_step2_le hGRH hFouvry hSmallDiv hTD ha hε hA2pos hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop,
      z0Param x ≤ z1Param x ε ∧
      (1 / c₁) ≤ x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3) := by
    have hExpPos : 0 < (4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3 := by linarith only [hε1Le]
    have h1 := (tendsto_rpow_atTop hExpPos).eventually_ge_atTop (1 / c₁)
    have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (Real.log x) :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2
    filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    refine ⟨?_, hx1⟩
    dsimp [z0Param, z1Param]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) ?_
    have h8 : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by nlinarith only [hx2, sq_nonneg (Real.log (Real.log x))]
    have h18 : 1 / (Real.log (Real.log x)) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    linarith only [h18, hε1Pos]
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max (max x_sw x_v) (max (max x_dec x_2) x_ev)
  let C_1 : ℝ := 2 * C_v + C_dec + 5 * C_2
  refine ⟨C_1, by positivity, x₀, ((hxSW16.trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃
    hx0 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3
  have hxSW : x_sw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx0
  have hxV : x_v ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx0
  have hxDec : x_dec ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx2 : x_2 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx0
  have hx16 : 16 ≤ x := hxSW16.trans hxSW
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  obtain ⟨hz0z1, hc1Exp⟩ := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hx0))
  obtain ⟨hSWα_pkg, hSWp_pkg, hSWone_pkg, _⟩ := hSWpkg x hxSW
  have hQ1 := hReg.1; have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hy3_100, hy3_16, _, _⟩ := y3Param_bounds_of_region hε hx16 hReg hQlo
  let y₁ : ℝ := y3Param x ε Q₁ Q₂
  have hy1_ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hy3_100
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by positivity)
  have hP1_1 : 1 ≤ P₁ := hZ1ge1.trans hP1lo
  have hP2_1 : 1 ≤ P₂ := hZ1ge1.trans hP2lo
  have hP3_1 : 1 ≤ P₃ := hZ1ge1.trans hP3lo
  have hL1_1 : 1 ≤ L₁ := by have : 1 ≤ ⌊P₁⌋₊ := Nat.le_floor hP1_1; omega
  have hL2_1 : 1 ≤ L₂ := by have : 1 ≤ ⌊P₂⌋₊ := Nat.le_floor hP2_1; omega
  have hL3_1 : 1 ≤ L₃ := by have : 1 ≤ ⌊P₃⌋₊ := Nat.le_floor hP3_1; omega
  have hP23_13 : x ^ ((1 : ℝ) / 3) ≤ P₂ * P₃ := by
    have hP23 : c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) ≤ P₂ * P₃ := by
      rw [div_le_iff₀ (by positivity)]
      exact hProdLo.trans (by
        have := mul_le_mul_of_nonneg_right hP1hi (mul_nonneg (by linarith only [hP2_1]) (by linarith only [hP3_1]))
        linarith only [this, show P₂ * P₃ * x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) = x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) * (P₂ * P₃) by ring,
          show P₁ * P₂ * P₃ = P₁ * (P₂ * P₃) by ring])
    calc x ^ ((1 : ℝ) / 3) ≤ c₁ * x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) := by
            have h1 := mul_le_mul_of_nonneg_left hc1Exp hc1.le
            rw [mul_one_div_cancel hc1.ne'] at h1
            calc x ^ ((1 : ℝ) / 3) = 1 * x ^ ((1 : ℝ) / 3) := (one_mul _).symm
              _ ≤ (c₁ * x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ - (1 : ℝ) / 3)) * x ^ ((1 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = c₁ * x ^ ((4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
      _ = c₁ * x / x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) := by
            rw [mul_div_assoc]; congr 1
            rw [eq_div_iff (Real.rpow_pos_of_pos hxPos _).ne', ← Real.rpow_add hxPos,
              show (4 : ℝ) / 7 - (4 : ℝ) / 5 * ε₁ + ((3 : ℝ) / 7 + (4 : ℝ) / 5 * ε₁) = 1 by ring, Real.rpow_one]
      _ ≤ P₂ * P₃ := hP23
  let α_b : ℕ → ℂ := fun d => (buchstabAlpha (z0Param x) (z1Param x ε) d : ℂ)
  let one1 : ℕ → ℂ := fun e => if e = 1 then (1 : ℂ) else 0
  let S₂ := (Finset.Icc L₂ U₂).filter (IsRoughGt (z1Param x ε))
  let S₃ := (Finset.Icc L₃ U₃).filter (IsRoughGt (z1Param x ε))
  have hSubS2 : S₂ ⊆ dyadicIoc P₂ := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hU2⟩
  have hSubS3 : S₃ ⊆ dyadicIoc P₃ := fun m hm =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL3 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hU3⟩
  let γ_m : ℕ → ℂ := restrictedConv S₂ S₃ (fun _ => 1) (fun _ => 1)
  have hDivγ : DivisorBounded 1 γ_m := by
    have h0 : DivisorBounded 0 (fun _ => (1 : ℂ)) := fun _ _ => by rw [norm_one, Real.rpow_zero]
    have h := divisorBounded_restrictedConv (I₁ := S₂) (I₂ := S₃) le_rfl le_rfl
      (fun m hm => hL2_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => hL3_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) h0 h0
    simpa only [show (0 : ℝ) + 0 + 1 = 1 by norm_num] using h

  have hV1bound :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
            ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
                if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
                then α_b d * apWeightC a (q₁ * q₂) (d * 1 * p * (m₂ * m₃) * n) else 0‖) ≤
      2 * C_v * x / (Real.log x) ^ A :=
    h5ThreePrimes_threePrimes_rough_v1_le hReg hQlo hy1_ge1 hP1_1 hP2_1 hP3_1 hP1lo hP1hi hProdLo hProdHi hL1 hU1
      hP23_13 hSubS2 hSubS3 rfl hDivγ hSWα_pkg hSWp_pkg hSWone_pkg
      (fun E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ =>
        hVterm x Q₁ Q₂ E_sc M_sc P_k y_k L_E U_E L_M U_M L_k U_k β γ hxV)

  let J₁ : ℕ := ⌊(Real.log x) ^ E_dec1⌋₊
  let kY₁ : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
  have hJ1ge4 : 4 ≤ J₁ := Nat.le_floor (by
    have h2 : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogGe2]
    have hE2 : 2 ≤ E_dec1 := by have := h5ThreePrimes_smallSetsExp_ge_two 2 3 A; dsimp [E_dec1]; omega
    exact h2.trans (pow_le_pow_right₀ (by linarith only [hlogGe2]) hE2))
  have hJ1lePow : (J₁ : ℝ) ≤ (Real.log x) ^ E_dec1 := Nat.floor_le (pow_nonneg hlogPos.le E_dec1)
  let w_const : ℕ → ℂ := fun _ => (1 : ℂ)
  have hDivConst : DivisorBounded 1 w_const := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [w_const]; rw [norm_one, Real.rpow_one]; exact hd1
  have hS2bd : ∀ u ∈ S₂, 1 ≤ u ∧ u ≤ ⌊4 * P₂⌋₊ := fun u hu =>
    ⟨hL2_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2.trans (hU2.trans (Nat.floor_mono (by linarith only [hP2_1])))⟩
  have hS3bd : ∀ v ∈ S₃, 1 ≤ v ∧ v ≤ ⌊4 * P₃⌋₊ := fun v hv =>
    ⟨hL3_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2.trans (hU3.trans (Nat.floor_mono (by linarith only [hP3_1])))⟩
  have hDecBound := hDec x Q₁ Q₂ y₁ P₂ P₃ P₁ L₁ U₁ S₂ S₃ w_const w_const α_b
    hxDec hQ1 hQ2 hQ34 hy1_ge1 (hy3_16.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])))
    ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hP1lo)
    hP2_1 hP3_1 (by linarith only [hProdHi, show P₂ * P₃ * P₁ = P₁ * P₂ * P₃ by ring])
    hL1_1 hU1 hS2bd hS3bd hDivConst hDivConst
    (fun d => by dsimp [α_b]; rw [Complex.norm_real]; exact abs_buchstabAlpha_le_one _ _ d)
  have hPiece2 : ∀ (A₁ B₁ : ℕ) (E₁ : ℝ), h5ThreePrimes_IsShortPiece y₁ J₁ A₁ B₁ E₁ →
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc A₁ B₁,
            ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
              w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁)‖) ≤
      C_2 * x / (Real.log x) ^ A_2 := fun A₁ B₁ E₁ hSP1 => by
    have hEqP : ∀ q : ℕ,
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc A₁ B₁,
          ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b d₁ * apWeightC a q (u * v * d₁ * n₁)) =
        ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
          ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, α_b d₁ * apWeightC a q (d₁ * n₁ * m₂ * m₃) := fun q => by
      calc _ = ∑ u ∈ S₂, ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ v ∈ S₃,
                ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                  α_b d₁ * apWeightC a q (d₁ * n₁ * u * v) := by
              refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n₁ _ => by
                simp only [w_const, one_mul, show u * v * d₁ * n₁ = d₁ * n₁ * u * v by ring]
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ u ∈ S₂, ∑ v ∈ S₃,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)),
                α_b d₁ * apWeightC a q (d₁ * n₁ * u * v) := Finset.sum_comm
        _ = ∑ d₁ ∈ Finset.Icc A₁ B₁, ∑ u ∈ S₂,
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / A₁ + 1) (U₁ / A₁)).filter (IsRoughGt (z0Param x)), ∑ v ∈ S₃,
                α_b d₁ * apWeightC a q (d₁ * n₁ * u * v) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [hEqP]
    exact hStep2 x Q₁ Q₂ P₁ P₂ P₃ L₁ U₁ L₂ U₂ L₃ U₃ A₁ B₁ J₁ E₁
      hx2 hReg hQlo hP1lo hP1hi hP2lo hP2hi hP3lo hP3hi hProdLo hProdHi hL1 hU1 hL2 hU2 hL3 hU3 hJ1ge4 hSP1
  have hOnePiece : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ u ∈ S₂, ∑ v ∈ S₃, ∑ n₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n₁)‖) ≤ C_2 * x / (Real.log x) ^ A := by
    have hEq1 : ∀ q : ℕ,
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ n₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z0Param x)),
          w_const u * w_const v * α_b 1 * apWeightC a q (u * v * 1 * n₁)) =
        ∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc 1 1,
          ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / 1 + 1) (U₁ / 1)).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b d₁ * apWeightC a q (u * v * d₁ * n₁) := fun q => by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.div_one, Nat.div_one, show L₁ - 1 + 1 = L₁ by omega]
    simp_rw [hEq1]
    exact (hPiece2 1 1 ((1 : ℝ) / 2) (h5ThreePrimes_isShortPiece_one hy1_ge1 (by omega))).trans
      (div_le_div_of_nonneg_left (mul_nonneg hC2Pos.le hxPos.le) (Real.rpow_pos_of_pos hlogPos A)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by dsimp [A_2]; linarith [Nat.cast_nonneg (α := ℝ) E_dec1])))
  have hShortPieces : (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ j ∈ Finset.range kY₁, ∑ t ∈ Finset.range J₁,
            ∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t),
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / h5ThreePrimes_shortLo j J₁ t + 1) (U₁ / h5ThreePrimes_shortLo j J₁ t)).filter (IsRoughGt (z0Param x)),
                w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁)‖) ≤
      4 * C_2 * x / (Real.log x) ^ A := by
    have hEach : ∀ j ∈ Finset.range kY₁, ∀ t ∈ Finset.range J₁,
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t),
              ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / h5ThreePrimes_shortLo j J₁ t + 1) (U₁ / h5ThreePrimes_shortLo j J₁ t)).filter (IsRoughGt (z0Param x)),
                w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁)‖) ≤
        C_2 * x / (Real.log x) ^ A_2 := fun j _ t ht => by
      by_cases hNon : h5ThreePrimes_shortLo j J₁ t ≤ h5ThreePrimes_shortHi y₁ j J₁ t
      · exact hPiece2 (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t) ((2 ^ j : ℕ) : ℝ)
          (h5ThreePrimes_isShortPiece_shortIcc (by linarith only [hy1_ge1]) (by omega) (Finset.mem_range.mp ht) hNon)
      · simp only [Finset.Icc_eq_empty hNon, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
        exact div_nonneg (mul_nonneg hC2Pos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _)
    have hkY1le : (kY₁ : ℝ) ≤ 4 * Real.log x :=
      h5ThreePrimes_nat_log2_add_one_le_four_log_3p hx16 (((Nat.floor_le (by linarith only [hy1_ge1])).trans
        (hy3_16.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x)))).trans (by linarith only [hx16]))
    calc _ ≤ ∑ j ∈ Finset.range kY₁, ∑ t ∈ Finset.range J₁, (C_2 * x / (Real.log x) ^ A_2) :=
          ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans_eq
            (h5ThreePrimes_sum_comm_2_2 _ _ _ _ _)).trans
            (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => hEach j hj t ht)
      _ = (kY₁ : ℝ) * (J₁ : ℝ) * (C_2 * x / (Real.log x) ^ A_2) := by simp [mul_assoc]
      _ ≤ (4 * Real.log x * (Real.log x) ^ E_dec1) * (C_2 * x / (Real.log x) ^ A_2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hkY1le hJ1lePow (Nat.cast_nonneg J₁) (by positivity)) (by positivity)
      _ = 4 * C_2 * x / (Real.log x) ^ A := by
          dsimp [A_2]; rw [Real.rpow_add hlogPos, Real.rpow_add hlogPos, Real.rpow_natCast, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos E_dec1).ne', hlogPos.ne']
  have hMainSplit : ∀ q : ℕ,
      (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, apWeightC a q (m₁ * m₂ * m₃)) =
      (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ (Finset.Icc 1 U₁).filter (IsRoughGt (z0Param x)),
        if d * n ∈ Finset.Icc L₁ U₁ then w_const u * w_const v * α_b d * apWeightC a q (u * v * d * n) else 0) -
      (∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
        ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then α_b d * apWeightC a q (d * 1 * p * (m₂ * m₃) * n) else 0) := fun q => by
    have hSw : (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, apWeightC a q (m₁ * m₂ * m₃)) =
        ∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃, ∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), apWeightC a q (m₁ * m₂ * m₃) := by
      calc _ = ∑ m₂ ∈ S₂, ∑ m₁ ∈ _, ∑ m₃ ∈ S₃, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hSw]
    have hIn : ∀ m₂ m₃ : ℕ,
        (∑ m₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z1Param x ε)), apWeightC a q (m₁ * m₂ * m₃)) =
        (∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ (Finset.Icc 1 U₁).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₁ U₁ then w_const m₂ * w_const m₃ * α_b d * apWeightC a q (m₂ * m₃ * d * n) else 0) -
        (∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
            then α_b d * apWeightC a q (d * 1 * p * (m₂ * m₃) * n) else 0) := fun m₂ m₃ => by
      refine (h5ThreePrimes_buchstab_Icc_expand hz0z1 hy1_ge1 hL1_1 (fun m₁ => apWeightC a q (m₁ * m₂ * m₃))).trans
        (congrArg₂ Sub.sub ?_ ?_)
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · simp only [w_const, one_mul, α_b, show d * n * m₂ * m₃ = m₂ * m₃ * d * n by ring]
        · rfl
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · simp only [α_b, show d * p * n * m₂ * m₃ = d * 1 * p * (m₂ * m₃) * n by ring]
        · rfl
    simp_rw [hIn, Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hMainSplit (q₁ * q₂))).trans_le ?_
  have hTot := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
    Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
      h5ThreePrimes_norm_sub_le_decouple_four
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ (Finset.Icc 1 U₁).filter (IsRoughGt (z0Param x)),
          if d * n ∈ Finset.Icc L₁ U₁ then w_const u * w_const v * α_b d * apWeightC a (q₁ * q₂) (u * v * d * n) else 0)
        (∑ u ∈ S₂, ∑ v ∈ S₃, ∑ n ∈ (Finset.Icc L₁ U₁).filter (IsRoughGt (z0Param x)),
            w_const u * w_const v * α_b 1 * apWeightC a (q₁ * q₂) (u * v * 1 * n))
        (∑ j ∈ Finset.range kY₁, ∑ t ∈ Finset.range J₁,
          ∑ u ∈ S₂, ∑ v ∈ S₃, ∑ d₁ ∈ Finset.Icc (h5ThreePrimes_shortLo j J₁ t) (h5ThreePrimes_shortHi y₁ j J₁ t),
            ∑ n₁ ∈ (Finset.Icc ((L₁ - 1) / h5ThreePrimes_shortLo j J₁ t + 1) (U₁ / h5ThreePrimes_shortLo j J₁ t)).filter (IsRoughGt (z0Param x)),
              w_const u * w_const v * α_b d₁ * apWeightC a (q₁ * q₂) (u * v * d₁ * n₁))
        (∑ m₂ ∈ S₂, ∑ m₃ ∈ S₃,
          ∑ p ∈ (Finset.Icc 1 ⌊z1Param x ε⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
            ∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊, ∑ n ∈ Finset.Icc 1 U₁,
              if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L₁ U₁
              then α_b d * apWeightC a (q₁ * q₂) (d * 1 * p * (m₂ * m₃) * n) else 0)
  simp only [Finset.sum_add_distrib] at hTot
  linarith only [hTot, hDecBound, hOnePiece, hShortPieces, hV1bound,
    show C_dec * x / (Real.log x) ^ A + C_2 * x / (Real.log x) ^ A + 4 * C_2 * x / (Real.log x) ^ A + 2 * C_v * x / (Real.log x) ^ A =
      C_1 * x / (Real.log x) ^ A by dsimp [C_1]; ring]




private lemma threePrimes_prime_box_small_x_le
    {a : ℤ} {A c₂ X₀ x Q₁ Q₂ : ℝ} {P : Fin 3 → ℝ} {constraints : List (MonomialConstraint 3)}
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hP1 : ∀ i : Fin 3, 1 ≤ P i) (hProdHi : (∏ i : Fin 3, P i) ≤ c₂ * x) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
      (64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hQ1leX : Q₁ ≤ x := (le_mul_of_one_le_right (by linarith only [hQ1]) hQ2).trans hQleX
  have hQ2leX : Q₂ ≤ x := (le_mul_of_one_le_left (by linarith only [hQ2]) hQ1).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := fun Q hQ hQle => by
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hQ]))
    linarith only [h1, hQle, hxLt]
  have hBoxCard : ((dyadicBox P).card : ℝ) ≤ 8 * c₂ * x := by
    have hCard1 : ∀ i : Fin 3, ((dyadicIoc (P i)).card : ℝ) ≤ 2 * P i := fun i =>
      (Nat.cast_le.mpr (by rw [dyadicIoc, Nat.card_Ioc]; omega : (dyadicIoc (P i)).card ≤ ⌊2 * P i⌋₊)).trans (Nat.floor_le (by linarith only [hP1 i]))
    dsimp [dyadicBox]; rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three]
    rw [Fin.prod_univ_three] at hProdHi
    calc ((dyadicIoc (P 0)).card : ℝ) * ((dyadicIoc (P 1)).card : ℝ) * ((dyadicIoc (P 2)).card : ℝ)
        ≤ (2 * P 0) * (2 * P 1) * (2 * P 2) :=
          mul_le_mul (mul_le_mul (hCard1 0) (hCard1 1) (Nat.cast_nonneg _) (by linarith only [hP1 0])) (hCard1 2) (Nat.cast_nonneg _)
            (mul_nonneg (by linarith only [hP1 0]) (by linarith only [hP1 1]))
      _ = 8 * (P 0 * P 1 * P 2) := by ring
      _ ≤ 8 * (c₂ * x) := mul_le_mul_of_nonneg_left hProdHi (by norm_num)
      _ = 8 * c₂ * x := by ring
  have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤ 16 * c₂ * x := fun q₁ hq1 q₂ hq2 => by
    have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith only [h1, h2, h3]
    calc _ ≤ ∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              ‖apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n), (2 : ℝ) :=
          Finset.sum_le_sum fun n _ => hAp2 _
      _ = (((dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n)).card : ℝ) * 2 := by simp
      _ ≤ ((dyadicBox P).card : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) zero_le_two
      _ ≤ (8 * c₂ * x) * 2 := mul_le_mul_of_nonneg_right hBoxCard zero_le_two
      _ = 16 * c₂ * x := by ring
  have hLogLe : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  calc _ ≤ ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (16 * c₂ * x) :=
        Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2
    _ = (((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).card : ℝ) *
        (((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)).card : ℝ) * (16 * c₂ * x) := by simp [mul_assoc]
    _ ≤ ((2 * X₀) * (2 * X₀)) * (16 * c₂ * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by linarith only [hx16, hxLt])) (by positivity)
    _ = (64 * c₂ * X₀ ^ 2) * x := by ring
    _ ≤ (64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
        calc (64 * c₂ * X₀ ^ 2) * x * (Real.log x) ^ A
            ≤ (64 * c₂ * X₀ ^ 2) * x * (Real.log X₀) ^ A :=
              mul_le_mul_of_nonneg_left hLogLe (by positivity)
          _ = (64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A) * x := by ring






theorem threePrimes_prime_box_of_engines
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hFouvry : PropFouvryHyp)
    (hSmallDiv : PropSmallDivisorHyp)
    (hZhang : PropZhangHyp)
    (hSmooth : LemmaTripleSmoothHyp)
    (hComb : LemmaTripleCombinedHyp)
    (hTD : PropTripleDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) (W_max : ℕ) {ε A c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ : ℝ) (P : Fin 3 → ℝ) (constraints : List (MonomialConstraint 3)),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (∀ i : Fin 3, z1Param x ε ≤ P i ∧ P i ≤ x ^ ((3 : ℝ) / 7 + (4 : ℝ) / 5 * internalEps ε)) →
        c₁ * x ≤ (∏ i : Fin 3, P i) → (∏ i : Fin 3, P i) ≤ c₂ * x →
        (constraints.map MonomialConstraint.sepWidth).sum ≤ W_max →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
              apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖ ≤
          C * x / (Real.log x) ^ A := by
  let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * 0 + 2 * 3) + 300⌉₊
  let A_box : ℝ := A + ((3 * C_K : ℕ) : ℝ)
  have hAboxPos : 0 < A_box := by dsimp [A_box]; positivity
  obtain ⟨C_err, hCerrPos, x_sep, hxSep16, hSep⟩ :=
    separation_monomial_apC (r := 3) 0 W_max a A c₂ hA (by linarith only [hc1, hc12])
  obtain ⟨C_rem, hCremPos, x_rem, hxRem16, hRem⟩ :=
    h5ThreePrimes_threePrimes_prime_sub_rough_le hGRH hZhang hSmooth hComb ha hε hAboxPos hc1 hc12
  obtain ⟨C_rgh, hCrghPos, x_rgh, hxRgh16, hRgh⟩ :=
    threePrimes_rough_box_le hGRH hFouvry hSmallDiv hTD ha hε hAboxPos hc1 hc12
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16]) _), one_mul] using hx
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max (max x_sep x_rem) (max x_rgh x_ev)
  have hX0_16 : 16 ≤ X₀ := (hxSep16.trans (le_max_left _ _)).trans (le_max_left _ _)
  let C_big : ℝ := C_err + C_rem + C_rgh
  let C_small : ℝ := 64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ P constraints hx16 hReg hQlo hPbds hProdLo hProdHi hWsum
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlogPos : 0 < Real.log x := by linarith only [hlogGe2]
  have hZ1ge1 : 1 ≤ z1Param x ε := Real.one_le_rpow (by linarith only [hx16]) (by have := (internalEps_props hε).1; positivity)
  have hP1 : ∀ i : Fin 3, 1 ≤ P i := fun i => hZ1ge1.trans (hPbds i).1
  by_cases hxBig : X₀ ≤ x
  · have hxSep : x_sep ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hxBig
    have hxRem : x_rem ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hxBig
    have hxRgh : x_rgh ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hxBig
    have hLog17 : (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7) := hxEv x ((le_max_right _ _).trans ((le_max_right _ _).trans hxBig))
    have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
    let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
    have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by linarith only [hlogGe2]))
    have hPivot : ∀ c ∈ constraints, (K : ℝ) ≤ P c.pivot := fun c _ => by
      have h1 : (K : ℝ) ≤ (Real.log x) ^ C_K := Nat.floor_le (by positivity)
      have h2 : x ^ ((1 : ℝ) / 7) ≤ z1Param x ε :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [(internalEps_props hε).1])
      exact h1.trans (hLog17.trans (h2.trans (hPbds c.pivot).1))
    let α_pr : (Fin 3 → ℕ) → ℂ := fun n => if ∀ i : Fin 3, (n i).Prime then 1 else 0
    have hαBd : ∀ n ∈ dyadicBox P, ‖α_pr n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ (0 : ℕ) := fun n _ => by
      rw [pow_zero]; dsimp [α_pr]; split_ifs <;> simp
    have hFiltEq : ∀ q : ℕ,
        (∑ n ∈ (dyadicBox P).filter (fun n => (∀ i : Fin 3, (n i).Prime) ∧ ∀ c ∈ constraints, c.holds n),
          apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ n ∈ (dyadicBox P).filter (fun n => ∀ c ∈ constraints, c.holds n),
          α_pr n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [α_pr]; by_cases h1 : ∀ i : Fin 3, (n i).Prime <;> by_cases h2 : ∀ c ∈ constraints, c.holds n <;> simp [h1, h2]
    simp_rw [hFiltEq]
    have hSepRes := hSep x Q₁ Q₂ P constraints α_pr hxSep hReg.1 hReg.2.1 hQ34 hP1 hProdHi hWsum hPivot hαBd
    refine hSepRes.trans ?_
    have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox P K j, α_pr n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
        (C_rem + C_rgh) * x / (Real.log x) ^ A_box := by
      intro j hj
      have hjG := (Finset.mem_filter.mp hj).1
      let lo : Fin 3 → ℕ := fun i => ⌊P i⌋₊ + j i * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K + 1
      let hi : Fin 3 → ℕ := fun i => ⌊P i⌋₊ + (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K
      have hIocEq : ∀ i : Fin 3, subIoc ⌊P i⌋₊ ⌊2 * P i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
        ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * P i⌋₊ := fun i => by
        have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
        have h1 : (j i + 1) * (⌊2 * P i⌋₊ - ⌊P i⌋₊) / K ≤ ⌊2 * P i⌋₊ - ⌊P i⌋₊ :=
          (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
        have h2 : ⌊P i⌋₊ ≤ ⌊2 * P i⌋₊ := Nat.floor_mono (by linarith only [hP1 i])
        dsimp [hi]; omega
      have hSubEq : ∀ q : ℕ,
          (∑ n ∈ subBox P K j, α_pr n * apWeightC a q (∏ i : Fin 3, n i)) =
          ∑ p₁ ∈ (Finset.Icc (lo 0) (hi 0)).filter Nat.Prime,
            ∑ p₂ ∈ (Finset.Icc (lo 1) (hi 1)).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc (lo 2) (hi 2)).filter Nat.Prime, apWeightC a q (p₁ * p₂ * p₃) := fun q => by
        let e3 : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
          { toFun := fun s => ![s.1.1, s.1.2, s.2], invFun := fun t => ((t 0, t 1), t 2),
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun t => by ext i; fin_cases i <;> rfl }
        symm
        simp_rw [Finset.sum_filter]
        rw [show (∑ p₁ ∈ Finset.Icc (lo 0) (hi 0), if p₁.Prime then ∑ p₂ ∈ Finset.Icc (lo 1) (hi 1), if p₂.Prime then
              ∑ p₃ ∈ Finset.Icc (lo 2) (hi 2), if p₃.Prime then apWeightC a q (p₁ * p₂ * p₃) else 0 else 0 else 0) =
            ∑ s ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
              if s.1.1.Prime ∧ s.1.2.Prime ∧ s.2.Prime then apWeightC a q (s.1.1 * s.1.2 * s.2) else 0 by
          symm; rw [Finset.sum_product, Finset.sum_product]; symm
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          by_cases h1 : p₁.Prime
          · simp only [h1, true_and, ↓reduceIte]; refine Finset.sum_congr rfl fun p₂ _ => ?_
            by_cases h2 : p₂.Prime
            · simp only [h2, true_and, ↓reduceIte]
            · simp only [h2, false_and, ↓reduceIte, Finset.sum_const_zero]
          · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]]
        refine Finset.sum_nbij e3.toFun ?_ (fun _ _ _ _ h => e3.injective h) ?_ ?_
        · intro s hs; obtain ⟨h12, h3⟩ := Finset.mem_product.mp hs; obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
          exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
        · intro t ht
          exact ⟨e3.symm t, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨by simpa [e3, hIocEq 0] using Fintype.mem_piFinset.mp ht 0,
             by simpa [e3, hIocEq 1] using Fintype.mem_piFinset.mp ht 1⟩,
            by simpa [e3, hIocEq 2] using Fintype.mem_piFinset.mp ht 2⟩, e3.apply_symm_apply t⟩
        · intro s _
          have hAll : (∀ i : Fin 3, (![s.1.1, s.1.2, s.2] i).Prime) ↔ s.1.1.Prime ∧ s.1.2.Prime ∧ s.2.Prime :=
            ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
          dsimp only [e3, α_pr]
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          by_cases hp : s.1.1.Prime ∧ s.1.2.Prime ∧ s.2.Prime <;> simp [hp, hAll]
      simp_rw [hSubEq]
      rw [Fin.prod_univ_three] at hProdLo hProdHi
      have hBrem := hRem x Q₁ Q₂ (P 0) (P 1) (P 2) (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
        hxRem hReg hQlo (hPbds 0).1 (hPbds 0).2 (hPbds 1).1 (hPbds 1).2 (hPbds 2).1 (hPbds 2).2
        hProdLo hProdHi (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
        (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1) (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      have hBrgh := hRgh x Q₁ Q₂ (P 0) (P 1) (P 2) (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
        hxRgh hReg hQlo (hPbds 0).1 (hPbds 0).2 (hPbds 1).1 (hPbds 1).2 (hPbds 2).1 (hPbds 2).2
        hProdLo hProdHi (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
        (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1) (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      have hTri := Finset.sum_le_sum (s := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)) fun q₁ _ =>
        Finset.sum_le_sum (s := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)) fun q₂ _ =>
          norm_le_norm_sub_add
            (∑ p₁ ∈ (Finset.Icc (lo 0) (hi 0)).filter Nat.Prime, ∑ p₂ ∈ (Finset.Icc (lo 1) (hi 1)).filter Nat.Prime,
              ∑ p₃ ∈ (Finset.Icc (lo 2) (hi 2)).filter Nat.Prime, apWeightC a (q₁ * q₂) (p₁ * p₂ * p₃))
            (∑ m₁ ∈ (Finset.Icc (lo 0) (hi 0)).filter (IsRoughGt (z1Param x ε)),
              ∑ m₂ ∈ (Finset.Icc (lo 1) (hi 1)).filter (IsRoughGt (z1Param x ε)),
                ∑ m₃ ∈ (Finset.Icc (lo 2) (hi 2)).filter (IsRoughGt (z1Param x ε)), apWeightC a (q₁ * q₂) (m₁ * m₂ * m₃))
      simp only [Finset.sum_add_distrib] at hTri
      linarith only [hTri, hBrem, hBrgh,
        show C_rem * x / (Real.log x) ^ A_box + C_rgh * x / (Real.log x) ^ A_box = (C_rem + C_rgh) * x / (Real.log x) ^ A_box by ring]
    have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
      have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
      calc _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
        _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
        _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
    have hSumGood :
        (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ n ∈ subBox P K j, α_pr n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
        (C_rem + C_rgh) * x / (Real.log x) ^ A := by
      calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
              (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n),
              ((C_rem + C_rgh) * x / (Real.log x) ^ A_box) := Finset.sum_le_sum hEachJ
        _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
              (fun j => ∀ n ∈ subBox P K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
            ((C_rem + C_rgh) * x / (Real.log x) ^ A_box) := by simp
        _ ≤ (Real.log x) ^ (3 * C_K) * ((C_rem + C_rgh) * x / (Real.log x) ^ A_box) :=
          mul_le_mul_of_nonneg_right hCardG (by positivity)
        _ = (C_rem + C_rgh) * x / (Real.log x) ^ A := by
          dsimp [A_box]; rw [Real.rpow_add hlogPos, Real.rpow_natCast]
          field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
    have hCbigLe : C_err * x / (Real.log x) ^ A + (C_rem + C_rgh) * x / (Real.log x) ^ A ≤
        max C_big C_small * x / (Real.log x) ^ A :=
      (by linarith only [show C_err * x / (Real.log x) ^ A + (C_rem + C_rgh) * x / (Real.log x) ^ A =
          C_big * x / (Real.log x) ^ A by dsimp [C_big]; ring] :
        C_err * x / (Real.log x) ^ A + (C_rem + C_rgh) * x / (Real.log x) ^ A ≤ C_big * x / (Real.log x) ^ A).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
    exact (add_le_add le_rfl hSumGood).trans hCbigLe
  ·
    have hQleX : Q₁ * Q₂ ≤ x :=
      (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
          (show (11 : ℝ) / 21 - (200 / 21) * ε ≤ 1 by linarith only [hε])).trans_eq (Real.rpow_one x))
    have hSmall := threePrimes_prime_box_small_x_le (a := a) (A := A) (c₂ := c₂) (X₀ := X₀)
      (P := P) (constraints := constraints) hA (by linarith only [hc1, hc12]) hx16 (lt_of_not_ge hxBig) hReg.1 hReg.2.1 hQleX hP1 hProdHi
    have hCsmLe : 64 * c₂ * X₀ ^ 2 * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end

end Conjectures.Goldbach.Maynard11over21
