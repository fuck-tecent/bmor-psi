import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPrepPart1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
theorem q1q2_smooth_box_le
    (hSmooth : LemmaTripleSmoothHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ K L M : ℝ) (K₁ K₂ L₁ L₂ M₁ M₂ : ℕ) (η β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (1 : ℝ) / 2 ≤ K → 1 ≤ L → 1 ≤ M →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ (2 * internalEps ε) * (Q₁ * Q₂) ≤ K * L →
        K * L ≤ x ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
        K ≤ 8 * (K * L) ^ ((1 : ℝ) / 4) →
        ⌊K⌋₊ < K₁ → K₂ ≤ ⌊2 * K⌋₊ →
        ⌊L⌋₊ < L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        ⌊M⌋₊ < M₁ → M₂ ≤ ⌊2 * M⌋₊ →
        DivisorBounded B₀ η → DivisorBounded B₀ β →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
                η k * β m * apWeightC a (q₁ * q₂) (k * m * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, hε1_100⟩ := internalEps_props hε
  have hε1_1000 : ε₁ ≤ (1 : ℝ) / 1000 := hε1Le.trans (by norm_num)
  let B_f : ℝ := 2 * B₀ + 2
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity

  obtain ⟨C_br, hCbrPos, hBrun⟩ := brun_typeI_smooth_apC a (ε := ε₁ / 2) (B₀ := 2 * B₀ + 1)
    (c_x := 4 * c₂) (A := A_up) (by linarith) (by linarith) (by linarith) hAupPos

  obtain ⟨C_sm, hCsmPos, hSm⟩ := lemmaTripleSmooth_gt_of_ge hSmooth ha (ε := ε₁ / 2) (A := A_up)
    (B₀ := B₀) (c₁ := c₁) (c₂ := c₂) (by linarith) (by linarith) hAupPos hB0 hc1 hc12

  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 8 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)

  have hEv : ∀ᶠ x : ℝ in atTop,
      2 ≤ z0Param x ∧
      (4 : ℝ) * c₂ ≤ x ^ (ε₁ / 2) ∧
      (2 : ℝ) ≤ x ^ (ε₁ / 2) ∧
      (8 : ℝ) ^ 4 ≤ x ^ ((1 : ℝ) / 10) ∧
      (2 : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 10) ∧
      (16 : ℝ) ≤ x ^ (ε₁ / 2) ∧
      (4 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have hz := z0Param_eventually_ge_log_rpow 1
    have hP1 : ∀ᶠ x : ℝ in atTop, max (max (4 * c₂) 16) 2 ≤ x ^ (ε₁ / 2) :=
      (tendsto_rpow_atTop (show 0 < ε₁ / 2 by linarith)).eventually_ge_atTop _
    have hP2 : ∀ᶠ x : ℝ in atTop, max (max ((8 : ℝ) ^ 4) (2 / c₁)) 4 ≤ x ^ ((1 : ℝ) / 10) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop _
    filter_upwards [hz, hP1, hP2, eventually_ge_atTop (16 : ℝ)] with x hzx hp1 hp2 hx16
    have hz2 : 2 ≤ z0Param x := by
      have hLog : 2 ≤ Real.log (2 * x) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
        have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
        linarith [Real.log_two_gt_d9]
      rw [Real.rpow_one] at hzx
      exact hLog.trans hzx
    exact ⟨hz2, (le_max_left _ _).trans ((le_max_left _ _).trans hp1), (le_max_right _ _).trans hp1,
      (le_max_left _ _).trans ((le_max_left _ _).trans hp2), (le_max_right _ _).trans ((le_max_left _ _).trans hp2),
      (le_max_right _ _).trans ((le_max_left _ _).trans hp1), (le_max_right _ _).trans hp2⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := 2 * (max C_br C_sm + C_div)
  let C_small : ℝ :=
    64 * c₂ * X₀ ^ 2 * ((8 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ K L M K₁ K₂ L₁ L₂ M₁ M₂ η β hx16 hReg hQlo hKhalf hL1 hM1 hKLMlo hKLMhi hQKL hKLhi hK4
    hK1 hK2 hL1' hL2 hM1' hM2 hDivη hDivβ
  have hxPos : 0 < x := by linarith
  have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hz2, h4c2, h2eps, h84, h2c1, h16eps, h4_10⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)

    let I_K := Finset.Icc K₁ K₂
    let I_M := Finset.Icc M₁ M₂
    let I_L := (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))
    let J_KM := Finset.Icc 1 ⌊4 * (K * M)⌋₊
    let X : ℕ := ⌊8 * c₂ * x⌋₊
    let f_KM : ℕ → ℂ := restrictedConv I_K I_M η β
    let f_tot : ℕ → ℂ := restrictedConv J_KM I_L f_KM (fun _ => 1)
    have h1I : ∀ {R : ℝ} {U V : ℕ}, ⌊R⌋₊ < U → ∀ u ∈ Finset.Icc U V, 1 ≤ u :=
      fun hU u hu => by have := (Finset.mem_Icc.mp hu).1; omega
    have hSubI : ∀ {R : ℝ} {U V : ℕ}, ⌊R⌋₊ < U → V ≤ ⌊2 * R⌋₊ → Finset.Icc U V ⊆ dyadicIoc R :=
      fun hU hV u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hU (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hV⟩
    have hJKM : ∀ k ∈ I_K, ∀ m ∈ I_M, k * m ∈ J_KM := fun k hk m hm => by
      have h := restrictedConv_mem_Ioc (by linarith) (by linarith) (hSubI hK1 hK2) (hSubI hM1' hM2) hk hm
      simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp h
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hXmem : ∀ u ∈ J_KM, ∀ ℓ ∈ I_L, u * ℓ ∈ Finset.Icc 1 X := fun u hu ℓ hℓ => by
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1; omega
      have huLe : (u : ℝ) ≤ 4 * (K * M) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      have hℓLe : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2.trans hL2)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hℓ1, Nat.le_floor ?_⟩
      push_cast
      have h1 := mul_le_mul huLe hℓLe (Nat.cast_nonneg _) (by positivity)
      linarith only [h1, hKLMhi, show (4 * (K * M)) * (2 * L) = 8 * (K * L * M) by ring]
    have hSumEqKM : ∀ q : ℕ,
        (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, η k * β m * apWeightC a q (k * m * ℓ)) =
        ∑ u ∈ J_KM, f_KM u * ∑ ℓ ∈ I_L, apWeightC a q (u * ℓ) := fun q => by
      have h1 : (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, η k * β m * apWeightC a q (k * m * ℓ)) =
          ∑ k ∈ I_K, ∑ m ∈ I_M, η k * β m * (∑ ℓ ∈ I_L, apWeightC a q (k * m * ℓ)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      exact sum_mul_eq_sum_restrictedConv (w := fun u => ∑ ℓ ∈ I_L, apWeightC a q (u * ℓ)) hJKM
    have hSumEqTot : ∀ q : ℕ,
        (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, η k * β m * apWeightC a q (k * m * ℓ)) =
        ∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n := fun q => by
      rw [hSumEqKM q]
      have h1 : (∑ u ∈ J_KM, f_KM u * ∑ ℓ ∈ I_L, apWeightC a q (u * ℓ)) =
          ∑ u ∈ J_KM, ∑ ℓ ∈ I_L, f_KM u * (1 : ℂ) * apWeightC a q (u * ℓ) :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [h1]; exact sum_mul_eq_sum_restrictedConv (w := fun n => apWeightC a q n) hXmem
    have hDivKM : DivisorBounded (2 * B₀ + 1) f_KM := by
      simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
        divisorBounded_restrictedConv hB0 hB0 (h1I hK1) (h1I hM1') hDivη hDivβ
    have hDivTot : DivisorBounded B_f f_tot := by
      have h1L : ∀ ℓ ∈ I_L, 1 ≤ ℓ := fun ℓ hℓ => h1I hL1' ℓ (Finset.mem_filter.mp hℓ).1
      have h1_db : DivisorBounded 0 (fun _ : ℕ => (1 : ℂ)) := fun n _ => by simp
      have h := divisorBounded_restrictedConv (I₁ := J_KM) (by linarith) le_rfl (fun u hu => (Finset.mem_Icc.mp hu).1) h1L hDivKM h1_db
      simpa only [B_f, show 2 * B₀ + 1 + 0 + 1 = 2 * B₀ + 2 by ring] using h

    have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n‖) ≤
        max C_br C_sm * x / (Real.log x) ^ A_up := by
      intro Q hQge hQle
      have hQ1' : 1 ≤ Q := (by nlinarith only [hQ1, hQ2] : 1 ≤ Q₁ * Q₂).trans hQge
      have hQ34 : Q ≤ x ^ ((3 : ℝ) / 4) := by
        calc
          Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) :=
            mul_le_mul ((by norm_num : (2 : ℝ) ≤ 4).trans h4_10) hQprod11 (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hQleX : Q ≤ x := hQ34.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num))
      have hKpos : 0 < K := by linarith only [hKhalf]
      have hLpos : 0 < L := by linarith only [hL1]
      have hMpos : 0 < M := by linarith only [hM1]
      have hQpos' : 0 < Q := by linarith only [hQ1']
      by_cases hKsmall : K < x ^ ε₁
      ·
        simp_rw [← hSumEqTot, hSumEqKM]
        have hK'ge1 : 1 ≤ 2 * K * M := by nlinarith only [hKhalf, hM1]
        have hK'Q : (2 * K * M) * Q ≤ x ^ (1 - ε₁ / 2) := by

          have hKLpos : 0 < K * L := by positivity
          have hRat : K * Q / (K * L) ≤ 2 / x ^ ε₁ := by
            rw [div_le_div_iff₀ hKLpos (by positivity)]
            calc
              K * Q * x ^ ε₁ ≤ x ^ ε₁ * (2 * Q₁ * Q₂) * x ^ ε₁ :=
                mul_le_mul_of_nonneg_right (mul_le_mul hKsmall.le hQle hQpos'.le (by positivity)) (by positivity)
              _ = 2 * ((x ^ ε₁ * x ^ ε₁) * (Q₁ * Q₂)) := by ring
              _ = 2 * (x ^ (2 * ε₁) * (Q₁ * Q₂)) := by rw [← Real.rpow_add hxPos, ← two_mul]
              _ ≤ 2 * (K * L) := mul_le_mul_of_nonneg_left hQKL (by norm_num)
          calc
            (2 * K * M) * Q = 2 * (K * L * M) * (K * Q / (K * L)) := by field_simp [hKLpos.ne', hKpos.ne']
            _ ≤ 2 * (c₂ * x) * (2 / x ^ ε₁) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hKLMhi (by norm_num)) hRat (by positivity) (by positivity)
            _ = (4 * c₂) * x / x ^ ε₁ := by ring
            _ ≤ x ^ (ε₁ / 2) * x / x ^ ε₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4c2 hxPos.le) (by positivity)
            _ = x ^ (ε₁ / 2) * x ^ (1 : ℝ) / x ^ ε₁ := by rw [Real.rpow_one]
            _ = x ^ (ε₁ / 2 + 1 - ε₁) := by rw [← Real.rpow_add hxPos, ← Real.rpow_sub hxPos]
            _ = x ^ (1 - ε₁ / 2) := by congr 1; ring
        have hK'leX : 2 * K * M ≤ x := by
          have h1 : 2 * K * M ≤ (2 * K * M) * Q := by nlinarith only [hK'ge1, hQ1']
          exact h1.trans (hK'Q.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show 1 - ε₁ / 2 ≤ 1 by linarith only [hε1Pos])))
        have h2c4c : 2 * c₂ * x ≤ 4 * c₂ * x := by nlinarith only [hc1, hc12, hxPos]
        have h1 := hBrun x (z0Param x) Q (2 * K * M) L 1 ⌊4 * (K * M)⌋₊ L₁ L₂ f_KM
          hx16 hz2 le_rfl hQ1' hQleX hK'ge1 hK'leX hL1
          (by linarith only [hKLMhi, h2c4c, show (2 * K * M) * L = 2 * (K * L * M) by ring])
          hK'Q le_rfl (Nat.floor_mono (by linarith only [])) (by omega) hL2 hDivKM
        exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
      ·
        have hKge : x ^ ε₁ ≤ K := le_of_not_gt hKsmall
        have hKe' : x ^ (ε₁ / 2) ≤ K :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])).trans hKge
        have hKLge12 : x ^ ((1 : ℝ) / 2) ≤ K * L := by
          calc
            x ^ ((1 : ℝ) / 2) ≤ x ^ (2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos])
            _ = x ^ (2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
            _ ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
            _ ≤ K * L := hQKL
        have hLge : x ^ (ε₁ / 2) ≤ L := by
          have hLlo : x ^ ((3 : ℝ) / 8 - 1 / 10) ≤ L := by
            have hK4pos : 0 < (K * L) ^ ((1 : ℝ) / 4) := by positivity
            have h1 : (K * L) ^ ((3 : ℝ) / 4) / 8 ≤ L := by
              rw [div_le_iff₀ (by norm_num)]
              have hEq : (K * L) ^ ((3 : ℝ) / 4) * (K * L) ^ ((1 : ℝ) / 4) = K * L := by
                rw [← Real.rpow_add (by positivity)]; norm_num
              have h2 : L * (8 * (K * L) ^ ((1 : ℝ) / 4)) ≥ L * K := mul_le_mul_of_nonneg_left hK4 hLpos.le
              have h3 : (K * L) ^ ((3 : ℝ) / 4) * (K * L) ^ ((1 : ℝ) / 4) ≤ (L * 8) * (K * L) ^ ((1 : ℝ) / 4) := by
                linarith only [hEq, h2]
              exact le_of_mul_le_mul_right h3 hK4pos
            have h2 : x ^ ((3 : ℝ) / 8) ≤ (K * L) ^ ((3 : ℝ) / 4) := by
              have := Real.rpow_le_rpow (by positivity) hKLge12 (by norm_num : (0 : ℝ) ≤ 3 / 4)
              rw [← Real.rpow_mul hxPos.le] at this
              simpa only [show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num] using this
            have h8le : (8 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := (by norm_num : (8 : ℝ) ≤ 8 ^ 4).trans h84
            calc
              x ^ ((3 : ℝ) / 8 - 1 / 10) = x ^ ((3 : ℝ) / 8) / x ^ ((1 : ℝ) / 10) := Real.rpow_sub hxPos _ _
              _ ≤ (K * L) ^ ((3 : ℝ) / 4) / 8 := div_le_div₀ (by positivity) h2 (by norm_num) h8le
              _ ≤ L := h1
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans hLlo
        have hMge : x ^ (ε₁ / 2) ≤ M := by
          have hMlo : x ^ ((3 : ℝ) / 7 - 1 / 10) ≤ M := by
            have h1 : c₁ * x / x ^ ((4 : ℝ) / 7) ≤ M := by
              rw [div_le_iff₀ (by positivity)]
              have hKL47 : K * L ≤ x ^ ((4 : ℝ) / 7) :=
                hKLhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
              calc c₁ * x ≤ (K * L) * M := by linarith only [hKLMlo]
                _ ≤ x ^ ((4 : ℝ) / 7) * M := mul_le_mul_of_nonneg_right hKL47 hMpos.le
                _ = M * x ^ ((4 : ℝ) / 7) := mul_comm _ _
            have h2 : x ^ ((3 : ℝ) / 7 - 1 / 10) ≤ c₁ * x / x ^ ((4 : ℝ) / 7) := by
              rw [le_div_iff₀ (by positivity), ← Real.rpow_add hxPos]
              have hEq : (3 : ℝ) / 7 - 1 / 10 + 4 / 7 = 1 - 1 / 10 := by norm_num
              rw [hEq, Real.rpow_sub hxPos, Real.rpow_one, div_le_iff₀ (by positivity)]
              have hc1x : (1 : ℝ) ≤ c₁ * x ^ ((1 : ℝ) / 10) := by
                have hle : 1 / c₁ ≤ x ^ ((1 : ℝ) / 10) := (by
                  rw [div_le_div_iff₀ hc1 hc1]; linarith only [hc1] : 1 / c₁ ≤ 2 / c₁).trans h2c1
                have := mul_le_mul_of_nonneg_left hle hc1.le
                rwa [mul_div_cancel₀ _ hc1.ne'] at this
              nlinarith only [hc1x, hxPos]
            exact h2.trans h1
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])).trans hMlo
        have hQKL' : Q * x ^ (ε₁ / 2) < K * L := by
          have h2lt : (2 : ℝ) * x ^ (ε₁ / 2) < x ^ (2 * ε₁) := by
            have h1 : (2 : ℝ) * x ^ (ε₁ / 2) ≤ x ^ (ε₁ / 2) * x ^ (ε₁ / 2) := mul_le_mul_of_nonneg_right h2eps (by positivity)
            rw [← Real.rpow_add hxPos] at h1
            exact h1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Pos]))
          calc
            Q * x ^ (ε₁ / 2) ≤ (2 * (Q₁ * Q₂)) * x ^ (ε₁ / 2) := mul_le_mul_of_nonneg_right (by linarith only [hQle]) (by positivity)
            _ = (2 * x ^ (ε₁ / 2)) * (Q₁ * Q₂) := by ring
            _ < x ^ (2 * ε₁) * (Q₁ * Q₂) := mul_lt_mul_of_pos_right h2lt (by positivity)
            _ ≤ K * L := hQKL
        have hK3Q : K ^ 3 * Q < L * x ^ (1 - ε₁ / 2) := by

          suffices h : K ^ 4 * Q < (K * L) * x ^ (1 - ε₁ / 2) by
            have hEq : K ^ 4 * Q = K * (K ^ 3 * Q) := by ring
            have hEq2 : (K * L) * x ^ (1 - ε₁ / 2) = K * (L * x ^ (1 - ε₁ / 2)) := by ring
            rw [hEq, hEq2] at h; exact lt_of_mul_lt_mul_left h hKpos.le
          have hK4pow : K ^ 4 ≤ 8 ^ 4 * (K * L) := by
            have h1 := pow_le_pow_left₀ hKpos.le hK4 4
            rw [mul_pow, ← Real.rpow_natCast ((K * L) ^ _), ← Real.rpow_mul (by positivity)] at h1
            simpa only [show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] using h1
          have hFactor : 8 ^ 4 * Q < x ^ (1 - ε₁ / 2) := by
            calc
              8 ^ 4 * Q ≤ x ^ ((1 : ℝ) / 10) * (2 * (Q₁ * Q₂)) := mul_le_mul h84 (by linarith only [hQle]) hQpos'.le (by positivity)
              _ ≤ x ^ ((1 : ℝ) / 10) * (x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul ((by norm_num : (2 : ℝ) ≤ 4).trans h4_10) hQprod11 (by positivity) (by positivity)) (by positivity)
              _ = x ^ ((1 : ℝ) / 10 + 1 / 10 + 11 / 21) := by rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
              _ < x ^ (1 - ε₁ / 2) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
          calc
            K ^ 4 * Q ≤ (8 ^ 4 * (K * L)) * Q := mul_le_mul_of_nonneg_right hK4pow hQpos'.le
            _ = (K * L) * (8 ^ 4 * Q) := by ring
            _ < (K * L) * x ^ (1 - ε₁ / 2) := mul_lt_mul_of_pos_left hFactor (by positivity)
        have hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε₁ / 2) := by

          suffices h : K ^ 2 * Q ^ 2 < (K * L) * x ^ (1 - ε₁ / 2) by
            have hEq : K ^ 2 * Q ^ 2 = K * (K * Q ^ 2) := by ring
            have hEq2 : (K * L) * x ^ (1 - ε₁ / 2) = K * (L * x ^ (1 - ε₁ / 2)) := by ring
            rw [hEq, hEq2] at h; exact lt_of_mul_lt_mul_left h hKpos.le
          have hK2pow : K ^ 2 ≤ 64 * (K * L) ^ ((1 : ℝ) / 2) := by
            have h1 := pow_le_pow_left₀ hKpos.le hK4 2
            rw [mul_pow, ← Real.rpow_natCast ((K * L) ^ _), ← Real.rpow_mul (by positivity)] at h1
            simpa only [show (8 : ℝ) ^ 2 = 64 by norm_num, show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] using h1
          have hQ2bd : 64 * Q ^ 2 < x ^ ((1 : ℝ) / 4) * x ^ (1 - ε₁ / 2) := by
            have hQsq : Q ^ 2 ≤ 4 * x ^ ((22 : ℝ) / 21) := by
              have h1 := pow_le_pow_left₀ hQpos'.le (hQle.trans (by linarith only [hQprod11] : 2 * Q₁ * Q₂ ≤ 2 * x ^ ((11 : ℝ) / 21))) 2
              rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le] at h1
              simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, show (11 : ℝ) / 21 * ((2 : ℕ) : ℝ) = 22 / 21 by norm_num] using h1
            have h256 : (256 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := (by norm_num : (256 : ℝ) ≤ 8 ^ 4).trans h84
            calc
              64 * Q ^ 2 ≤ 64 * (4 * x ^ ((22 : ℝ) / 21)) := mul_le_mul_of_nonneg_left hQsq (by norm_num)
              _ = 256 * x ^ ((22 : ℝ) / 21) := by ring
              _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((22 : ℝ) / 21) := mul_le_mul_of_nonneg_right h256 (by positivity)
              _ = x ^ ((1 : ℝ) / 10 + 22 / 21) := (Real.rpow_add hxPos _ _).symm
              _ < x ^ ((1 : ℝ) / 4 + (1 - ε₁ / 2)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
              _ = x ^ ((1 : ℝ) / 4) * x ^ (1 - ε₁ / 2) := Real.rpow_add hxPos _ _
          have hRtKL : x ^ ((1 : ℝ) / 4) ≤ (K * L) ^ ((1 : ℝ) / 2) := by
            have := Real.rpow_le_rpow (by positivity) hKLge12 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [← Real.rpow_mul hxPos.le] at this
            simpa only [show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num] using this
          calc
            K ^ 2 * Q ^ 2 ≤ (64 * (K * L) ^ ((1 : ℝ) / 2)) * Q ^ 2 := mul_le_mul_of_nonneg_right hK2pow (sq_nonneg Q)
            _ = (K * L) ^ ((1 : ℝ) / 2) * (64 * Q ^ 2) := by ring
            _ < (K * L) ^ ((1 : ℝ) / 2) * (x ^ ((1 : ℝ) / 4) * x ^ (1 - ε₁ / 2)) :=
              mul_lt_mul_of_pos_left hQ2bd (by positivity)
            _ ≤ (K * L) ^ ((1 : ℝ) / 2) * ((K * L) ^ ((1 : ℝ) / 2) * x ^ (1 - ε₁ / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRtKL (by positivity)) (by positivity)
            _ = ((K * L) ^ ((1 : ℝ) / 2) * (K * L) ^ ((1 : ℝ) / 2)) * x ^ (1 - ε₁ / 2) := by ring
            _ = (K * L) * x ^ (1 - ε₁ / 2) := by rw [← Real.rpow_add (by positivity)]; norm_num

        let η' : ℕ → ℂ := fun k => if k ∈ I_K then η k else 0
        let β' : ℕ → ℂ := fun m => if m ∈ I_M then β m else 0
        have hDivη' : DivisorBounded B₀ η' := fun n hn => by
          dsimp [η']; split_ifs
          · exact hDivη n hn
          · simp only [norm_zero]; positivity
        have hDivβ' : DivisorBounded B₀ β' := fun n hn => by
          dsimp [β']; split_ifs
          · exact hDivβ n hn
          · simp only [norm_zero]; positivity
        have hEqSm : ∀ q : ℕ,
            (∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n) =
            ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
                η' k * β' m * apWeightC a q (k * m * ℓ) := fun q => by
          rw [← hSumEqTot q]
          have hSubK : I_K ⊆ dyadicIoc K := hSubI hK1 hK2
          have hSubM : I_M ⊆ dyadicIoc M := hSubI hM1' hM2
          rw [← Finset.sum_subset hSubK (fun k _ hkNot =>
            Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun ℓ _ => by
              simp only [η', hkNot, ↓reduceIte, zero_mul])]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_subset hSubM (fun m _ hmNot =>
            Finset.sum_eq_zero fun ℓ _ => by simp only [β', hmNot, ↓reduceIte, mul_zero, zero_mul])]
          exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun ℓ _ => by
            simp only [η', β', hk, hm, ↓reduceIte]
        simp_rw [hEqSm]
        have h1 := hSm x Q K L M hx16 hQ1' hQ34 hKLMlo hKLMhi hKe' hLge hMge hQKL' hK3Q hKQ2 η' β' hDivη' hDivβ' L₁ L₂ hL1' hL2
        exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity))

    have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (hQprod11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)))
      le_rfl hDivTot
    have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (by
        calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) :=
            mul_le_mul ((by norm_num : (2 : ℝ) ≤ 4).trans h4_10) hQprod11 (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))
      le_rfl hDivTot
    dsimp only [I_K, I_M, I_L] at hSumEqTot
    simp_rw [hSumEqTot]
    have hBridge := sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
      (C_single := max C_br C_sm) (C_div := C_div) hx16 hQ1 hQ2
      (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
      (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
      hDiv1 hDiv2
    exact hBridge.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hX0pos : 0 < X₀ := lt_of_lt_of_le (by norm_num) (le_max_left 16 x₁)
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hQleX : Q₁ * Q₂ ≤ x := hQprod11.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (11 : ℝ) / 21 ≤ 1 by norm_num))
    have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
    have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
    have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
      intro Q hQ hQle
      have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
        (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hQ]))
      linarith only [h1, hQle, hxLt]
    have hc2x : c₂ * x ≤ c₂ * X₀ := mul_le_mul_of_nonneg_left hxLt.le hc2pos.le
    have h2K : 2 * K ≤ 8 * c₂ * X₀ := by
      have h1 : K ≤ K * L := by nlinarith only [hKhalf, hL1]
      have h2 : K ≤ K * L * M := by nlinarith only [h1, hKhalf, hM1]
      linarith only [h2, hKLMhi, hc2x, hKhalf]
    have h2M : 2 * M ≤ 8 * c₂ * X₀ := by
      have h1 : M ≤ 2 * (K * L * M) := by
        have : (1 : ℝ) / 2 ≤ K * L := by nlinarith only [hKhalf, hL1]
        nlinarith only [this, hM1]
      linarith only [h1, hKLMhi, hc2x, hM1]
    have hFacBd : ∀ {f : ℕ → ℂ} {u : ℕ}, DivisorBounded B₀ f → 1 ≤ u → (u : ℝ) ≤ 8 * c₂ * X₀ →
        ‖f u‖ ≤ (8 * c₂ * X₀ + 1) ^ k₀ := fun {f u} hf hu1 huLe => by
      have hSub : u.divisors ⊆ Finset.Icc 1 u := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
          have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
          Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
      have hTau : (u.divisors.card : ℝ) ≤ 8 * c₂ * X₀ + 1 :=
        ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (u.divisors.card : ℝ) ≤ (u : ℝ))).trans
          (by linarith only [huLe])
      have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
      calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
        _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ (8 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀
    have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc M₁ M₂,
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
              η k * β m * apWeightC a (q₁ * q₂) (k * m * ℓ)‖ ≤
          16 * c₂ * x * ((8 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
      intro q₁ hq1 q₂ hq2
      have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
      have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
      have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
        have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
        have h1 := norm_apWeightC_le a (q₁ * q₂) r
        have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith only [h1, h2, h3]
      have hCardIcc : ∀ {R : ℝ} {U V : ℕ}, 0 ≤ R → 1 ≤ U → V ≤ ⌊2 * R⌋₊ → ((Finset.Icc U V).card : ℝ) ≤ 2 * R :=
        fun {R U V} hR hU hV => (Nat.cast_le.mpr ((Finset.card_le_card (Finset.Icc_subset_Icc hU hV)).trans_eq (by simp [Nat.card_Icc]))).trans
          (Nat.floor_le (by linarith only [hR]))
      have hCardL : (((Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))).card : ℝ) ≤ 2 * L :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (hCardIcc (by linarith only [hL1]) (by omega) hL2)
      calc
        _ ≤ ∑ _k ∈ Finset.Icc K₁ K₂, ∑ _m ∈ Finset.Icc M₁ M₂,
              ∑ _ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), (2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)))
          rw [norm_mul, norm_mul]
          have h1 := hFacBd hDivη (by have := (Finset.mem_Icc.mp hk).1; omega)
            (((Nat.cast_le.mpr ((Finset.mem_Icc.mp hk).2.trans hK2)).trans (Nat.floor_le (by linarith only [hKhalf]))).trans h2K)
          have h2 := hFacBd hDivβ (by have := (Finset.mem_Icc.mp hm).1; omega)
            (((Nat.cast_le.mpr ((Finset.mem_Icc.mp hm).2.trans hM2)).trans (Nat.floor_le (by linarith only [hM1]))).trans h2M)
          calc _ ≤ ((8 * c₂ * X₀ + 1) ^ k₀ * (8 * c₂ * X₀ + 1) ^ k₀) * 2 :=
                mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (hAp2 _) (norm_nonneg _) (by positivity)
            _ = 2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by rw [mul_comm _ 2, ← pow_add, ← two_mul]
        _ = ((Finset.Icc K₁ K₂).card : ℝ) * ((Finset.Icc M₁ M₂).card : ℝ) *
            (((Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))).card : ℝ) * (2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) := by
          simp [mul_assoc]
        _ ≤ (2 * K) * (2 * M) * (2 * L) * (2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (hCardIcc (by linarith only [hKhalf]) (by omega) hK2) (hCardIcc (by linarith only [hM1]) (by omega) hM2)
              (Nat.cast_nonneg _) (by linarith only [hKhalf])) hCardL (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 16 * (K * L * M) * (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by ring
        _ ≤ 16 * c₂ * x * (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by
          have hnn : 0 ≤ (8 * c₂ * X₀ + 1) ^ (2 * k₀) := by positivity
          nlinarith only [hKLMhi, hnn]
    have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (16 * c₂ * x * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) :=
      (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
          (by positivity))
    refine hSumLe.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 64 * c₂ * X₀ ^ 2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    calc
      (2 * X₀) * (2 * X₀) * (16 * c₂ * x * (8 * c₂ * X₀ + 1) ^ (2 * k₀)) * (Real.log x) ^ A
          = 64 * c₂ * X₀ ^ 2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * x * (Real.log x) ^ A := by ring
      _ ≤ 64 * c₂ * X₀ ^ 2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogPow (by positivity)
      _ = (64 * c₂ * X₀ ^ 2 * (8 * c₂ * X₀ + 1) ^ (2 * k₀) * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le







theorem q1q2_combined_box_le
    (hComb : LemmaTripleCombinedHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q₁ Q₂ R S M : ℝ) (k_R k_S : ℕ) (f_R f_S β : ℕ → ℂ),
        16 ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ k_R → k_R ≤ 2 → 1 ≤ k_S → k_S ≤ 2 →
        1 ≤ R → 1 ≤ S → 1 ≤ M →
        c₁ * x ≤ R * S * M → R * S * M ≤ c₂ * x →
        x ^ (2 * internalEps ε) * (Q₁ * Q₂) ≤ R * S →
        R * S ≤ x ^ ((4 : ℝ) / 7 - 2 * internalEps ε) →
        (4 * (R * S)) ^ ((1 : ℝ) / 4) ≤ R →
        (4 * (R * S)) ^ ((1 : ℝ) / 4) ≤ S →
        DivisorBounded B₀ f_R → DivisorBounded B₀ f_S → DivisorBounded B₀ β →
        RoughSupported (z0Param x) f_R → RoughSupported (z0Param x) f_S →
        (∀ i ∈ Finset.range k_R, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ i * R) f_R) →
        (∀ j ∈ Finset.range k_S, SiegelWalfiszAt B₀ C_SW ((2 : ℝ) ^ j * S) f_S) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k_R * R⌋₊,
              ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊(2 : ℝ) ^ k_S * S⌋₊,
                ∑ m ∈ dyadicIoc M,
                  f_R r * f_S s * β m * apWeightC a (q₁ * q₂) (r * s * m)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, hε1_100⟩ := internalEps_props hε
  let B_f : ℝ := 3 * B₀ + 2
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity

  obtain ⟨C_comb, hCcombPos, hTC⟩ := hComb a ha ε₁ A_up B₀ c₁ (4 * c₂) C_SW
    hε1Pos (hε1Le.trans (by norm_num)) hAupPos hB0 hc1 (by linarith)
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 32 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (4 : ℝ) ≤ x ^ ε₁ ∧ (2 : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 10) ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have h1 := (tendsto_rpow_atTop hε1Pos).eventually_ge_atTop (4 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (max (2 / c₁) 4)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, (le_max_left _ _).trans hx2, (le_max_right _ _).trans hx2⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 16 x₁
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := 2 * (4 * C_comb + C_div)
  let C_small : ℝ :=
    256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (3 * k₀)) * (Real.log X₀) ^ A + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp [C_big]; positivity) (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ R S M k_R k_S f_R f_S β hx16 hReg hQlo hkR1 hkR2 hkS1 hkS2 hR1 hS1 hM1
    hRSMlo hRSMhi hQRS hRShi hR4 hS4 hDivR hDivS hDivβ hRoughR hRoughS hSWR hSWS
  have hxPos : 0 < x := by linarith
  have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1 hc12
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21 - 200 * ε₁) := by
    have h := (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos, hε1_100]))
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨h4eps, h2c1, h4_10⟩ := hx₁ x ((le_max_right 16 x₁).trans hxBig)

    let I_R := Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k_R * R⌋₊
    let I_S := Finset.Ioc ⌊S⌋₊ ⌊(2 : ℝ) ^ k_S * S⌋₊
    let I_M := dyadicIoc M
    let J_RS := Finset.Icc 1 ⌊16 * (R * S)⌋₊
    let X : ℕ := ⌊32 * c₂ * x⌋₊
    let f_RS : ℕ → ℂ := restrictedConv I_R I_S f_R f_S
    let f_tot : ℕ → ℂ := restrictedConv J_RS I_M f_RS β
    have h2kR : (2 : ℝ) ^ k_R ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkR2).trans_eq (by norm_num)
    have h2kS : (2 : ℝ) ^ k_S ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkS2).trans_eq (by norm_num)
    have hJRS : ∀ r ∈ I_R, ∀ s ∈ I_S, r * s ∈ J_RS := fun r hr s hs => by
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
      have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
      have hrLe : (r : ℝ) ≤ 4 * R := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hr).2).trans (Nat.floor_le (by positivity))).trans
        (mul_le_mul_of_nonneg_right h2kR (by linarith))
      have hsLe : (s : ℝ) ≤ 4 * S := ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hs).2).trans (Nat.floor_le (by positivity))).trans
        (mul_le_mul_of_nonneg_right h2kS (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hs1, Nat.le_floor ?_⟩
      push_cast
      have h1 := mul_le_mul hrLe hsLe (Nat.cast_nonneg _) (by linarith)
      linarith only [h1, show (4 * R) * (4 * S) = 16 * (R * S) by ring]
    have hXmem : ∀ u ∈ J_RS, ∀ m ∈ I_M, u * m ∈ Finset.Icc 1 X := fun u hu m hm => by
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have huLe : (u : ℝ) ≤ 16 * (R * S) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      have hmLe : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hm1, Nat.le_floor ?_⟩
      push_cast
      have h1 := mul_le_mul huLe hmLe (Nat.cast_nonneg _) (by positivity)
      linarith only [h1, hRSMhi, show (16 * (R * S)) * (2 * M) = 32 * (R * S * M) by ring]
    have hSumEqTot : ∀ q : ℕ,
        (∑ r ∈ I_R, ∑ s ∈ I_S, ∑ m ∈ I_M, f_R r * f_S s * β m * apWeightC a q (r * s * m)) =
        ∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n := fun q => by
      have h1 : (∑ r ∈ I_R, ∑ s ∈ I_S, ∑ m ∈ I_M, f_R r * f_S s * β m * apWeightC a q (r * s * m)) =
          ∑ m ∈ I_M, ∑ r ∈ I_R, ∑ s ∈ I_S, f_R r * f_S s * (β m * apWeightC a q (r * s * m)) := by
        calc
          _ = ∑ r ∈ I_R, ∑ m ∈ I_M, ∑ s ∈ I_S, f_R r * f_S s * (β m * apWeightC a q (r * s * m)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => by ring
          _ = _ := Finset.sum_comm
      rw [h1]
      have h2 : ∀ m ∈ I_M, (∑ r ∈ I_R, ∑ s ∈ I_S, f_R r * f_S s * (β m * apWeightC a q (r * s * m))) =
          ∑ u ∈ J_RS, f_RS u * β m * apWeightC a q (u * m) := fun m _ =>
        (sum_mul_eq_sum_restrictedConv (w := fun u => β m * apWeightC a q (u * m)) hJRS).trans
          (Finset.sum_congr rfl fun u _ => by ring)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      exact sum_mul_eq_sum_restrictedConv (w := fun n => apWeightC a q n) hXmem
    have hDivTot : DivisorBounded B_f f_tot := by
      have h1R : ∀ r ∈ I_R, 1 ≤ r := fun r hr => by have := (Finset.mem_Ioc.mp hr).1; omega
      have h1S : ∀ s ∈ I_S, 1 ≤ s := fun s hs => by have := (Finset.mem_Ioc.mp hs).1; omega
      have h1M : ∀ m ∈ I_M, 1 ≤ m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
      have hRS := divisorBounded_restrictedConv (by linarith) (by linarith) h1R h1S hDivR hDivS
      have h := divisorBounded_restrictedConv (I₁ := J_RS) (by linarith) (by linarith) (fun u hu => (Finset.mem_Icc.mp hu).1) h1M hRS hDivβ
      simpa only [B_f, show B₀ + B₀ + 1 + B₀ + 1 = 3 * B₀ + 2 by ring] using h

    have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n‖) ≤
        4 * C_comb * x / (Real.log x) ^ A_up := by
      intro Q hQge hQle
      have hQlo' : x ^ ((1 : ℝ) / 2 - ε₁ / 2) ≤ Q := hQlo.trans hQge
      have hQhi' : Q ≤ x ^ ((11 : ℝ) / 21) := by
        calc
          Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
          _ ≤ x ^ ε₁ * x ^ ((11 : ℝ) / 21 - 200 * ε₁) :=
            mul_le_mul ((by norm_num : (2 : ℝ) ≤ 4).trans h4eps) hQprod11 (by positivity) (by positivity)
          _ = x ^ (ε₁ + (11 / 21 - 200 * ε₁)) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((11 : ℝ) / 21) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hSplit : ∀ q : ℕ,
          (∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n) =
          ∑ i ∈ Finset.range k_R, ∑ j ∈ Finset.range k_S,
            trilinearDisc a q ((2 : ℝ) ^ i * R) ((2 : ℝ) ^ j * S) M f_R f_S β := fun q => by
        rw [← hSumEqTot q]
        dsimp [I_R, I_S, I_M, trilinearDisc]
        rw [Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) k_R,
          Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) k_R)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Ioc_pow2_eq_biUnion_dyadicIoc (by linarith) k_S]
        have hIn : ∀ r ∈ dyadicIoc ((2 : ℝ) ^ i * R),
            (∑ s ∈ (Finset.range k_S).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * S)),
              ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a q (r * s * m)) =
            ∑ j ∈ Finset.range k_S, ∑ s ∈ dyadicIoc ((2 : ℝ) ^ j * S),
              ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a q (r * s * m) := fun _ _ =>
          Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by linarith) k_S)
        rw [Finset.sum_congr rfl hIn, Finset.sum_comm]
      have hEachIJ : ∀ i ∈ Finset.range k_R, ∀ j ∈ Finset.range k_S,
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ‖trilinearDisc a q ((2 : ℝ) ^ i * R) ((2 : ℝ) ^ j * S) M f_R f_S β‖) ≤
          C_comb * x / (Real.log x) ^ A_up := by
        intro i hi j hj
        have hiLt : i < k_R := Finset.mem_range.mp hi
        have hjLt : j < k_S := Finset.mem_range.mp hj
        let R' : ℝ := (2 : ℝ) ^ i * R
        let S' : ℝ := (2 : ℝ) ^ j * S
        have h2iGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
        have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have h2iLe2 : (2 : ℝ) ^ i ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i ≤ 1 by omega)).trans_eq (pow_one 2)
        have h2jLe2 : (2 : ℝ) ^ j ≤ 2 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ 1 by omega)).trans_eq (pow_one 2)
        have hRS'lo : R * S ≤ R' * S' := by
          dsimp [R', S']
          exact mul_le_mul (by nlinarith only [h2iGe1, hR1]) (by nlinarith only [h2jGe1, hS1]) (by linarith only [hS1]) (by positivity)
        have hRS'hi : R' * S' ≤ 4 * (R * S) := by
          have h24 : (2 : ℝ) ^ i * (2 : ℝ) ^ j ≤ 4 := by nlinarith only [h2iLe2, h2jLe2, h2iGe1, h2jGe1]
          calc R' * S' = ((2 : ℝ) ^ i * (2 : ℝ) ^ j) * (R * S) := by dsimp [R', S']; ring
            _ ≤ 4 * (R * S) := mul_le_mul_of_nonneg_right h24 (by nlinarith only [hR1, hS1])
        have hR'ge4 : (R' * S') ^ ((1 : ℝ) / 4) ≤ R' :=
          (Real.rpow_le_rpow (by positivity) hRS'hi (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
            (hR4.trans (by dsimp [R']; nlinarith only [h2iGe1, hR1]))
        have hS'ge4 : (R' * S') ^ ((1 : ℝ) / 4) ≤ S' :=
          (Real.rpow_le_rpow (by positivity) hRS'hi (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
            (hS4.trans (by dsimp [S']; nlinarith only [h2jGe1, hS1]))
        have hRSge12 : x ^ ((1 : ℝ) / 2) ≤ R' * S' := by
          have h1 : x ^ ((1 : ℝ) / 2) ≤ R * S := by
            calc x ^ ((1 : ℝ) / 2) ≤ x ^ (2 * ε₁ + (1 / 2 - ε₁ / 2)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = x ^ (2 * ε₁) * x ^ ((1 : ℝ) / 2 - ε₁ / 2) := Real.rpow_add hxPos _ _
              _ ≤ x ^ (2 * ε₁) * (Q₁ * Q₂) := mul_le_mul_of_nonneg_left hQlo (by positivity)
              _ ≤ R * S := hQRS
          exact h1.trans hRS'lo
        have hR'eps : x ^ ε₁ ≤ R' := by
          have h1 : x ^ ((1 : ℝ) / 8) ≤ (R' * S') ^ ((1 : ℝ) / 4) := by
            have := Real.rpow_le_rpow (by positivity) hRSge12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_mul hxPos.le] at this
            simpa only [show (1 : ℝ) / 2 * (1 / 4) = 1 / 8 by norm_num] using this
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans (h1.trans hR'ge4)
        have hS'eps : x ^ ε₁ ≤ S' := by
          have h1 : x ^ ((1 : ℝ) / 8) ≤ (R' * S') ^ ((1 : ℝ) / 4) := by
            have := Real.rpow_le_rpow (by positivity) hRSge12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_mul hxPos.le] at this
            simpa only [show (1 : ℝ) / 2 * (1 / 4) = 1 / 8 by norm_num] using this
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans (h1.trans hS'ge4)
        have hMeps : x ^ ε₁ ≤ M := by
          have hMlo : x ^ ((3 : ℝ) / 7 - 1 / 10) ≤ M := by
            have h1 : c₁ * x / x ^ ((4 : ℝ) / 7) ≤ M := by
              rw [div_le_iff₀ (by positivity)]
              have hRS47 : R * S ≤ x ^ ((4 : ℝ) / 7) :=
                hRShi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
              calc c₁ * x ≤ (R * S) * M := by linarith only [hRSMlo]
                _ ≤ x ^ ((4 : ℝ) / 7) * M := mul_le_mul_of_nonneg_right hRS47 (by linarith)
                _ = M * x ^ ((4 : ℝ) / 7) := mul_comm _ _
            have h2 : x ^ ((3 : ℝ) / 7 - 1 / 10) ≤ c₁ * x / x ^ ((4 : ℝ) / 7) := by
              rw [le_div_iff₀ (by positivity), ← Real.rpow_add hxPos]
              have hEq : (3 : ℝ) / 7 - 1 / 10 + 4 / 7 = 1 - 1 / 10 := by norm_num
              rw [hEq, Real.rpow_sub hxPos, Real.rpow_one, div_le_iff₀ (by positivity)]
              have hc1x : (1 : ℝ) ≤ c₁ * x ^ ((1 : ℝ) / 10) := by
                have hle : 1 / c₁ ≤ x ^ ((1 : ℝ) / 10) := (by rw [div_le_div_iff₀ hc1 hc1]; linarith : 1 / c₁ ≤ 2 / c₁).trans h2c1
                have := mul_le_mul_of_nonneg_left hle hc1.le; rwa [mul_div_cancel₀ _ hc1.ne'] at this
              nlinarith only [hc1x, hxPos]
            exact h2.trans h1
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])).trans hMlo
        have hQRS' : Q * x ^ ε₁ ≤ R' * S' := by
          calc
            Q * x ^ ε₁ ≤ (2 * (Q₁ * Q₂)) * x ^ ε₁ := mul_le_mul_of_nonneg_right (by linarith only [hQle]) (by positivity)
            _ = (2 * x ^ ε₁) * (Q₁ * Q₂) := by ring
            _ ≤ (x ^ ε₁ * x ^ ε₁) * (Q₁ * Q₂) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 4).trans h4eps) (by positivity)) (by positivity)
            _ = x ^ (2 * ε₁) * (Q₁ * Q₂) := by rw [← Real.rpow_add hxPos, ← two_mul]
            _ ≤ R * S := hQRS
            _ ≤ R' * S' := hRS'lo
        have hRS'47 : R' * S' ≤ x ^ ((4 : ℝ) / 7 - ε₁) := by
          calc
            R' * S' ≤ 4 * (R * S) := hRS'hi
            _ ≤ x ^ ε₁ * x ^ ((4 : ℝ) / 7 - 2 * ε₁) := mul_le_mul h4eps hRShi (by positivity) (by positivity)
            _ = x ^ ((4 : ℝ) / 7 - ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        have hRSM'lo : c₁ * x ≤ R' * S' * M := by nlinarith only [hRSMlo, hRS'lo, hM1]
        have hRSM'hi : R' * S' * M ≤ (4 * c₂) * x := by nlinarith only [hRSMhi, hRS'hi, hM1]

        by_cases hSleR : S' ≤ R'
        · have hK34 : R' ≤ (R' * S') ^ ((3 : ℝ) / 4) := by
            have hEq : (R' * S') ^ ((3 : ℝ) / 4) * (R' * S') ^ ((1 : ℝ) / 4) = R' * S' := by
              rw [← Real.rpow_add (by positivity)]; norm_num
            have h1 : R' * (R' * S') ^ ((1 : ℝ) / 4) ≤ R' * S' := mul_le_mul_of_nonneg_left hS'ge4 (by positivity)
            exact le_of_mul_le_mul_right (h1.trans_eq hEq.symm) (by positivity)
          exact hTC x Q R' S' M hx16 hRSM'lo hRSM'hi hR'eps hS'eps hMeps hQlo' hQhi' hQRS' hSleR
            (Or.inl ⟨hRS'47, hK34⟩) f_R f_S β hDivR hDivS hDivβ hRoughR hRoughS (hSWR i hi)
        · have hRleS : R' ≤ S' := le_of_not_ge hSleR
          have hSwapDisc : ∀ q : ℕ, trilinearDisc a q ((2 : ℝ) ^ i * R) ((2 : ℝ) ^ j * S) M f_R f_S β =
              trilinearDisc a q S' R' M f_S f_R β := fun q => by
            dsimp [trilinearDisc, R', S']
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
            rw [show r * s * m = s * r * m by ring]; ring
          simp_rw [hSwapDisc]
          have hK34 : S' ≤ (S' * R') ^ ((3 : ℝ) / 4) := by
            have hEq : (S' * R') ^ ((3 : ℝ) / 4) * (S' * R') ^ ((1 : ℝ) / 4) = S' * R' := by
              rw [← Real.rpow_add (by positivity)]; norm_num
            have h1 : S' * (S' * R') ^ ((1 : ℝ) / 4) ≤ S' * R' :=
              mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hR'ge4) (by positivity)
            exact le_of_mul_le_mul_right (h1.trans_eq hEq.symm) (by positivity)
          exact hTC x Q S' R' M hx16 (by linarith only [hRSM'lo, show S' * R' * M = R' * S' * M by ring])
            (by linarith only [hRSM'hi, show S' * R' * M = R' * S' * M by ring])
            hS'eps hR'eps hMeps hQlo' hQhi' (by linarith only [hQRS', show S' * R' = R' * S' by ring]) hRleS
            (Or.inl ⟨by linarith only [hRS'47, show S' * R' = R' * S' by ring], hK34⟩)
            f_S f_R β hDivS hDivR hDivβ hRoughS hRoughR (hSWS j hj)
      have hTriQ : ∀ q : ℕ, ‖∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n‖ ≤
          ∑ i ∈ Finset.range k_R, ∑ j ∈ Finset.range k_S,
            ‖trilinearDisc a q ((2 : ℝ) ^ i * R) ((2 : ℝ) ^ j * S) M f_R f_S β‖ := fun q => by
        rw [hSplit q]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      have hSwapQ :
          (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ∑ i ∈ Finset.range k_R, ∑ j ∈ Finset.range k_S,
              ‖trilinearDisc a q ((2 : ℝ) ^ i * R) ((2 : ℝ) ^ j * S) M f_R f_S β‖) =
          ∑ i ∈ Finset.range k_R, ∑ j ∈ Finset.range k_S,
            ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
              ‖trilinearDisc a q ((2 : ℝ) ^ i * R) ((2 : ℝ) ^ j * S) M f_R f_S β‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      calc
        _ ≤ ∑ i ∈ Finset.range k_R, ∑ j ∈ Finset.range k_S, (C_comb * x / (Real.log x) ^ A_up) :=
          ((Finset.sum_le_sum fun q _ => hTriQ q).trans_eq hSwapQ).trans
            (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hEachIJ i hi j hj)
        _ = (k_R : ℝ) * (k_S : ℝ) * (C_comb * x / (Real.log x) ^ A_up) := by simp [mul_assoc]
        _ ≤ 4 * (C_comb * x / (Real.log x) ^ A_up) := by
          have hk4 : (k_R : ℝ) * (k_S : ℝ) ≤ 4 := by
            have h1 : (k_R : ℝ) ≤ 2 := by exact_mod_cast hkR2
            have h2 : (k_S : ℝ) ≤ 2 := by exact_mod_cast hkS2
            nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) k_R, Nat.cast_nonneg (α := ℝ) k_S]
          exact mul_le_mul_of_nonneg_right hk4 (by positivity)
        _ = 4 * C_comb * x / (Real.log x) ^ A_up := by ring
    have hQprodPlain : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
      hQprod11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (hQprodPlain.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      le_rfl hDivTot
    have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (by
        calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) :=
            mul_le_mul ((by norm_num : (2 : ℝ) ≤ 4).trans h4_10) hQprodPlain (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      le_rfl hDivTot
    dsimp only [I_R, I_S, I_M] at hSumEqTot
    simp_rw [hSumEqTot]
    have hBridge := sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
      (C_single := 4 * C_comb) (C_div := C_div) hx16 hQ1 hQ2
      (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
      (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
      hDiv1 hDiv2
    exact hBridge.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hX0pos : 0 < X₀ := lt_of_lt_of_le (by norm_num) (le_max_left 16 x₁)
    have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hQleX : Q₁ * Q₂ ≤ x :=
      (hQprod11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (11 : ℝ) / 21 ≤ 1 by norm_num))
    have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
    have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
    have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
      intro Q hQ hQle
      have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
        (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith only [hQ]))
      linarith only [h1, hQle, hxLt]
    have h2kR : (2 : ℝ) ^ k_R ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkR2).trans_eq (by norm_num)
    have h2kS : (2 : ℝ) ^ k_S ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkS2).trans_eq (by norm_num)
    have hc2x : c₂ * x ≤ c₂ * X₀ := mul_le_mul_of_nonneg_left hxLt.le hc2pos.le
    have h4R : 4 * R ≤ 32 * c₂ * X₀ := by
      have h1 : R ≤ R * S := by nlinarith only [hR1, hS1]
      have h2 : R ≤ R * S * M := by nlinarith only [h1, hR1, hM1]
      linarith only [h2, hRSMhi, hc2x, hR1]
    have h4S : 4 * S ≤ 32 * c₂ * X₀ := by
      have h1 : S ≤ R * S := by nlinarith only [hR1, hS1]
      have h2 : S ≤ R * S * M := by nlinarith only [h1, hS1, hM1]
      linarith only [h2, hRSMhi, hc2x, hS1]
    have h2M : 2 * M ≤ 32 * c₂ * X₀ := by
      have h1 : (1 : ℝ) ≤ R * S := by nlinarith only [hR1, hS1]
      have h2 : M ≤ R * S * M := by nlinarith only [h1, hM1]
      linarith only [h2, hRSMhi, hc2x, hM1]
    have hFacBd : ∀ {f : ℕ → ℂ} {u : ℕ}, DivisorBounded B₀ f → 1 ≤ u → (u : ℝ) ≤ 32 * c₂ * X₀ →
        ‖f u‖ ≤ (32 * c₂ * X₀ + 1) ^ k₀ := fun {f u} hf hu1 huLe => by
      have hSub : u.divisors ⊆ Finset.Icc 1 u := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
          have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
          Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
      have hTau : (u.divisors.card : ℝ) ≤ 32 * c₂ * X₀ + 1 :=
        ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (u.divisors.card : ℝ) ≤ (u : ℝ))).trans
          (by linarith only [huLe])
      have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
      calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
        _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
        _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
        _ ≤ (32 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀
    have hEachQ : ∀ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k_R * R⌋₊, ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊(2 : ℝ) ^ k_S * S⌋₊,
            ∑ m ∈ dyadicIoc M, f_R r * f_S s * β m * apWeightC a (q₁ * q₂) (r * s * m)‖ ≤
          64 * c₂ * x * ((32 * c₂ * X₀ + 1) ^ (3 * k₀)) := by
      intro q₁ hq1 q₂ hq2
      have hq1_1 : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1; omega
      have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
      have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
        have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
        have h1 := norm_apWeightC_le a (q₁ * q₂) r
        have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith only [h1, h2, h3]
      have hCardIoc : ∀ {A_s B_s : ℝ}, 0 ≤ A_s → 0 ≤ B_s → ((Finset.Ioc ⌊A_s⌋₊ ⌊B_s⌋₊).card : ℝ) ≤ B_s := fun {A_s B_s} _ hBs => by
        have hSub : Finset.Ioc ⌊A_s⌋₊ ⌊B_s⌋₊ ⊆ Finset.Icc 1 ⌊B_s⌋₊ := fun u hu => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le hBs)
      calc
        _ ≤ ∑ _r ∈ Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k_R * R⌋₊, ∑ _s ∈ Finset.Ioc ⌊S⌋₊ ⌊(2 : ℝ) ^ k_S * S⌋₊,
              ∑ _m ∈ dyadicIoc M, (2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun s hs => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)))
          rw [norm_mul, norm_mul, norm_mul]
          have h1 := hFacBd hDivR (by have := (Finset.mem_Ioc.mp hr).1; omega)
            ((((Nat.cast_le.mpr (Finset.mem_Ioc.mp hr).2).trans (Nat.floor_le (by positivity))).trans
              (mul_le_mul_of_nonneg_right h2kR (by linarith only [hR1]))).trans h4R)
          have h2 := hFacBd hDivS (by have := (Finset.mem_Ioc.mp hs).1; omega)
            ((((Nat.cast_le.mpr (Finset.mem_Ioc.mp hs).2).trans (Nat.floor_le (by positivity))).trans
              (mul_le_mul_of_nonneg_right h2kS (by linarith only [hS1]))).trans h4S)
          have h3 := hFacBd hDivβ (by have := (Finset.mem_Ioc.mp hm).1; omega)
            (((Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith only [hM1]))).trans h2M)
          calc _ ≤ ((((32 * c₂ * X₀ + 1) ^ k₀ * (32 * c₂ * X₀ + 1) ^ k₀) * (32 * c₂ * X₀ + 1) ^ k₀)) * 2 :=
                mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity))
                  (hAp2 _) (norm_nonneg _) (by positivity)
            _ = 2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀) := by
                rw [mul_comm _ 2, ← pow_add, ← pow_add]; congr 2; omega
        _ = ((Finset.Ioc ⌊R⌋₊ ⌊(2 : ℝ) ^ k_R * R⌋₊).card : ℝ) * ((Finset.Ioc ⌊S⌋₊ ⌊(2 : ℝ) ^ k_S * S⌋₊).card : ℝ) *
            ((dyadicIoc M).card : ℝ) * (2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀)) := by simp [mul_assoc]
        _ ≤ (4 * R) * (4 * S) * (2 * M) * (2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul ((hCardIoc (by linarith only [hR1]) (by positivity)).trans (mul_le_mul_of_nonneg_right h2kR (by linarith only [hR1])))
              ((hCardIoc (by linarith only [hS1]) (by positivity)).trans (mul_le_mul_of_nonneg_right h2kS (by linarith only [hS1])))
              (Nat.cast_nonneg _) (by linarith only [hR1]))
              (hCardIoc (by linarith only [hM1]) (by linarith only [hM1])) (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 64 * (R * S * M) * (32 * c₂ * X₀ + 1) ^ (3 * k₀) := by ring
        _ ≤ 64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (3 * k₀) := by
          have hnn : 0 ≤ (32 * c₂ * X₀ + 1) ^ (3 * k₀) := by positivity
          nlinarith only [hRSMhi, hnn]
    have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
    have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (3 * k₀)) :=
      (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hCardQ Q₁ hQ1 hQ1leX) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
          (by positivity))
    refine hSumLe.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
    have hCsmLe : 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    calc
      (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (3 * k₀)) * (Real.log x) ^ A
          = 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀) * x * (Real.log x) ^ A := by ring
      _ ≤ 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀) * x * (Real.log X₀) ^ A :=
        mul_le_mul_of_nonneg_left hLogPow (by positivity)
      _ = (256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (3 * k₀) * (Real.log X₀) ^ A) * x := by ring
      _ ≤ max C_big C_small * x := mul_le_mul_of_nonneg_right hCsmLe hxPos.le







theorem vaughan_two_var_separated_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 6) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ U_sc L_sc M_sc C_box : ℝ) (L' U' : ℕ) (f_U f_L β : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ U_sc → x ^ ((1 : ℝ) / 10) ≤ L_sc → 1 ≤ M_sc →
        U_sc * L_sc * M_sc ≤ c₂ * x →
        1 ≤ L' → 0 ≤ C_box →
        (∀ u ∈ dyadicIoc U_sc, ∀ ℓ ∈ dyadicIoc L_sc, ∀ m ∈ dyadicIoc M_sc,
          ‖f_U u * f_L ℓ * β m‖ ≤ ((u * ℓ * m).divisors.card : ℝ) ^ B₀) →
        (∀ (U₁ U₂ L₁ L₂ M₁ M₂ : ℕ),
          ⌊U_sc⌋₊ < U₁ → U₂ ≤ ⌊2 * U_sc⌋₊ →
          ⌊L_sc⌋₊ < L₁ → L₂ ≤ ⌊2 * L_sc⌋₊ →
          ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc U₁ U₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
                f_U u * f_L ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
              if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a (q₁ * q₂) (u * ℓ * m) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 3) B₀ 60 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ U_sc L_sc M_sc C_box L' U' f_U f_L β hx hQ1 hQ2 hQ34 hU1 hL10 hM1 hProd hL'1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ L_sc := (Real.one_le_rpow (by linarith) (by norm_num)).trans hL10
  let N : Fin 3 → ℝ := ![U_sc, L_sc, M_sc]
  let cUp : MonomialConstraint 3 := ⟨![1, 1, 0], (U' : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 3 := ⟨![-1, -1, 0], ((L' : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 3) := [cUp, cLo]
  let α : (Fin 3 → ℕ) → ℂ := fun n => f_U (n 0) * f_L (n 1) * β (n 2)
  have hN1 : ∀ i : Fin 3, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 3, N i) ≤ c₂ * x := by
    simpa [N, Fin.prod_univ_three] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 60 := by
    have h1 : cUp.sepWidth ≤ 30 := by
      dsimp [MonomialConstraint.sepWidth, cUp]
      simp [Fin.sum_univ_three]
      norm_num
    have h2 : cLo.sepWidth ≤ 30 := by
      dsimp [MonomialConstraint.sepWidth, cLo]
      simp [Fin.sum_univ_three]
      norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ L_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hL10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    have h0 : n 0 ∈ dyadicIoc U_sc := Fintype.mem_piFinset.mp hn 0
    have h1 : n 1 ∈ dyadicIoc L_sc := Fintype.mem_piFinset.mp hn 1
    have h2 : n 2 ∈ dyadicIoc M_sc := Fintype.mem_piFinset.mp hn 2
    simpa [α, Fin.prod_univ_three] using hBd (n 0) h0 (n 1) h1 (n 2) h2

  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 ∈ Finset.Icc L' U' := by
    intro n hn
    have hn0pos : (0 : ℝ) < (n 0 : ℝ) := by
      have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have hn1pos : (0 : ℝ) < (n 1 : ℝ) := by
      have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 ≤ U' := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_one, Real.rpow_zero, mul_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L' ≤ n 0 * n 1 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos hn0pos hn1pos) (by exact_mod_cast hL'1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2]
        invFun := fun n => ((n 0, n 1), n 2)
        left_inv := fun ⟨⟨u, ℓ⟩, m⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc U_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if u * ℓ ∈ Finset.Icc L' U' then f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) else 0) =
        ∑ t ∈ (dyadicIoc U_sc ×ˢ dyadicIoc L_sc) ×ˢ dyadicIoc M_sc,
          if t.1.1 * t.1.2 ∈ Finset.Icc L' U' then f_U t.1.1 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
      obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_three, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    have hj0 : j 0 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 0)
    have hj1 : j 1 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 1)
    have hj2 : j 2 < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG 2)
    let lo : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 3, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ ℓ ∈ Finset.Icc (lo 1) (hi 1), ∑ m ∈ Finset.Icc (lo 2) (hi 2),
          f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m) := fun q => by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2]
          invFun := fun n => ((n 0, n 1), n 2)
          left_inv := fun ⟨⟨u, ℓ⟩, m⟩ => rfl
          right_inv := fun n => by ext i; fin_cases i <;> rfl }
      have hEqProd :
          (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ ℓ ∈ Finset.Icc (lo 1) (hi 1), ∑ m ∈ Finset.Icc (lo 2) (hi 2),
            f_U u * f_L ℓ * β m * apWeightC a q (u * ℓ * m)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            f_U t.1.1 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) := by
        rw [Finset.sum_product, Finset.sum_product]
      symm
      rw [hEqProd]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h12, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨hu, hℓ⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · intro t _
        simp [e, α, Fin.prod_univ_three]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
  have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc
      _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
      _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (3 * C_K) * (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (3 : ℝ) * (C_K : ℝ) = ((3 * C_K : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
  linarith only [hSumGood, show
    C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]





theorem vaughan_three_var_separated_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 8) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ D_sc K_sc L_sc M_sc C_box : ℝ) (L' U' : ℕ) (f_D f_K f_L β : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ D_sc → x ^ ((1 : ℝ) / 10) ≤ K_sc → 1 ≤ L_sc → 1 ≤ M_sc →
        D_sc * K_sc * L_sc * M_sc ≤ c₂ * x →
        1 ≤ L' → 0 ≤ C_box →
        (∀ d ∈ dyadicIoc D_sc, ∀ k ∈ dyadicIoc K_sc, ∀ ℓ ∈ dyadicIoc L_sc, ∀ m ∈ dyadicIoc M_sc,
          ‖f_D d * f_K k * f_L ℓ * β m‖ ≤ ((d * k * ℓ * m).divisors.card : ℝ) ^ B₀) →
        (∀ (D₁ D₂ K₁ K₂ L₁ L₂ M₁ M₂ : ℕ),
          ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
          ⌊K_sc⌋₊ < K₁ → K₂ ≤ ⌊2 * K_sc⌋₊ →
          ⌊L_sc⌋₊ < L₁ → L₂ ≤ ⌊2 * L_sc⌋₊ →
          ⌊M_sc⌋₊ < M₁ → M₂ ≤ ⌊2 * M_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ d ∈ Finset.Icc D₁ D₂, ∑ k ∈ Finset.Icc K₁ K₂, ∑ ℓ ∈ Finset.Icc L₁ L₂, ∑ m ∈ Finset.Icc M₁ M₂,
                f_D d * f_K k * f_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m)‖ ≤
            C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
              if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a (q₁ * q₂) (d * k * ℓ * m) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 4) B₀ 84 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ D_sc K_sc L_sc M_sc C_box L' U' f_D f_K f_L β hx hQ1 hQ2 hQ34 hD1 hK10 hL1 hM1 hProd hL'1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hK1 : 1 ≤ K_sc := (Real.one_le_rpow (by linarith) (by norm_num)).trans hK10
  let N : Fin 4 → ℝ := ![D_sc, K_sc, L_sc, M_sc]
  let cUp : MonomialConstraint 4 := ⟨![1, 1, 1, 0], (U' : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 4 := ⟨![-1, -1, -1, 0], ((L' : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 4) := [cUp, cLo]
  let α : (Fin 4 → ℕ) → ℂ := fun n => f_D (n 0) * f_K (n 1) * f_L (n 2) * β (n 3)
  have hN1 : ∀ i : Fin 4, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 4, N i) ≤ c₂ * x := by
    simpa [N, Fin.prod_univ_four] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 84 := by
    have h1 : cUp.sepWidth ≤ 42 := by
      dsimp [MonomialConstraint.sepWidth, cUp]; simp [Fin.sum_univ_four]; norm_num
    have h2 : cLo.sepWidth ≤ 42 := by
      dsimp [MonomialConstraint.sepWidth, cLo]; simp [Fin.sum_univ_four]; norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ K_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hK10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_four] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2) (n 3) (Fintype.mem_piFinset.mp hn 3)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 * n 2 ∈ Finset.Icc L' U' := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 * n 2 ≤ U' := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_one, Real.rpow_zero, mul_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L' ≤ n 0 * n 1 * n 2 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos (mul_pos h0pos h1pos) h2pos) (by exact_mod_cast hL'1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
        invFun := fun n => (((n 0, n 1), n 2), n 3)
        left_inv := fun ⟨⟨⟨d, k⟩, ℓ⟩, m⟩ => rfl
        right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ d ∈ dyadicIoc D_sc, ∑ k ∈ dyadicIoc K_sc, ∑ ℓ ∈ dyadicIoc L_sc, ∑ m ∈ dyadicIoc M_sc,
        if d * k * ℓ ∈ Finset.Icc L' U' then f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) else 0) =
        ∑ t ∈ ((dyadicIoc D_sc ×ˢ dyadicIoc K_sc) ×ˢ dyadicIoc L_sc) ×ˢ dyadicIoc M_sc,
          if t.1.1.1 * t.1.1.2 * t.1.2 ∈ Finset.Icc L' U'
          then f_D t.1.1.1 * f_K t.1.1.2 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
      obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
      obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩,
        Fintype.mem_piFinset.mp hn 3⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
        obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_four, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 4, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 4, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ d ∈ Finset.Icc (lo 0) (hi 0), ∑ k ∈ Finset.Icc (lo 1) (hi 1),
          ∑ ℓ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Icc (lo 3) (hi 3),
            f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m) := fun q => by
      let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
          invFun := fun n => (((n 0, n 1), n 2), n 3)
          left_inv := fun ⟨⟨⟨d, k⟩, ℓ⟩, m⟩ => rfl
          right_inv := fun n => by ext i; fin_cases i <;> rfl }
      have hEqProd :
          (∑ d ∈ Finset.Icc (lo 0) (hi 0), ∑ k ∈ Finset.Icc (lo 1) (hi 1),
            ∑ ℓ ∈ Finset.Icc (lo 2) (hi 2), ∑ m ∈ Finset.Icc (lo 3) (hi 3),
              f_D d * f_K k * f_L ℓ * β m * apWeightC a q (d * k * ℓ * m)) =
          ∑ t ∈ ((Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ Finset.Icc (lo 3) (hi 3),
            f_D t.1.1.1 * f_K t.1.1.2 * f_L t.1.2 * β t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) := by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
      symm
      rw [hEqProd]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h123, hm⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hℓ⟩ := Finset.mem_product.mp h123
        obtain ⟨hd, hk⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
        · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
      · intro t _; simp [e, α, Fin.prod_univ_four]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 3)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc
      _ ≤ (K : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc
      _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (4 : ℝ) * (C_K : ℝ) = ((4 * C_K : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  linarith only [hSumGood, show
    C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

end

end Conjectures.Goldbach.Maynard11over21
