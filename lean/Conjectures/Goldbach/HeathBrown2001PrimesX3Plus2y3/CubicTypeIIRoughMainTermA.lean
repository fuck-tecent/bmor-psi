import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIRoughWindow

/-!
# Type II Rough Main-Term Evaluation (`a`-Side Tiled Assembly)

Evaluates the `aIdealWeight` `z_*`-rough smooth-model sum over `[1, N]^2` by tiling into
`R × R` tiles (`R = ⌈L^24⌉₊`), handling the corner `v < X / (log X)^4` via a single box call,
and evaluating all interior tiles via `abstract_window_zStarModel_approx`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 1600000 in
/-- `a`-side tiled evaluation of the `zStarModelNormWeight`-weighted sum. -/
theorem roughMainTerm_aSide_eval
    {Y N r U_lo P_hi R : ℕ} {τ D B_tot C_sbd C_const C_surv C_H : ℝ}
    {A0 : Finset CubicInt}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) (hN16 : 16 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ))
    (hYz : Y < zStar D) (hideal_pos : 0 < idealMainTermConst Y)
    (hideal_le : idealMainTermConst Y ≤ sigma0 + 1)
    (hBtot_nn : 0 ≤ B_tot) (hCsbd_pos : 0 < C_sbd) (hCconst_pos : 0 < C_const)
    (hCsurv_pos : 0 < C_surv) (hCH_nn : 0 ≤ C_H)
    (hL_ge100 : 100 ≤ Real.log (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL_ge1 : 1 ≤ Real.log (N : ℝ)) (hlogL_nn : 0 ≤ Real.log (Real.log (N : ℝ)))
    (hτL_ge : 1000 ≤ τ * Real.log (N : ℝ))
    (hXpos : 0 < ((3 * N ^ 3 : ℕ) : ℝ))
    (hlogX_ge_L : Real.log (N : ℝ) ≤ Real.log ((3 * N ^ 3 : ℕ) : ℝ))
    (hlogX_le_4L : Real.log ((3 * N ^ 3 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ))
    (hlogX_pos : 0 < Real.log ((3 * N ^ 3 : ℕ) : ℝ))
    (hD16 : 16 ≤ D) (hlogD_ge_third : (1 / 3) * Real.log (N : ℝ) ≤ Real.log D)
    (hDlo : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D)
    (hDhi : D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ))
    (hA0 : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ))
    (hinv_surv : (1 : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) ≤ C_surv * (Real.log (N : ℝ)) ^ 16)
    (hR1 : 1 ≤ R) (hR_ge : (Real.log (N : ℝ)) ^ 24 ≤ (R : ℝ))
    (hR_le_2 : (R : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 24) (hR_le_N : R ≤ N)
    (hP_id_pos : 0 < ∏ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, (1 - idealTypeIDensity p))
    (hP_td_pos : 0 < ∏ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, (1 - typeIDensity p))
    (hratio_le2 : (∏ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, (1 - typeIDensity p)) /
      (∏ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, (1 - idealTypeIDensity p)) ≤ 2)
    (hMsub_spec : ∀ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D),
      1 ≤ m ∧ (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D ∧ Squarefree m ∧
      m.primeFactors.card ≤ r ∧ Nat.Coprime m (primorial Y) ∧
      ∀ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, ¬ p ∣ m)
    (hEρ_le : ∑ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D),
      |typeIDensity m - idealTypeIDensityMul m| ≤ 1 / (Real.log (N : ℝ)) ^ 20)
    (hMtot_bd : ∑ m ∈ primeProdSet r U_lo P_hi, idealTypeIDensityMul m ≤ B_tot)
    (hMsub_td_L2 : ∀ S_m ⊆ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D),
      ∑ m ∈ S_m, typeIDensity m ≤ (Real.log (N : ℝ)) ^ 2)
    (hHX_bd : 0 ≤ roughMainH A0 (primeProdSet r U_lo P_hi) D ((3 * N ^ 3 : ℕ) : ℝ) ∧
      roughMainH A0 (primeProdSet r U_lo P_hi) D ((3 * N ^ 3 : ℕ) : ℝ) ≤
        C_H * (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (Real.log (N : ℝ)) ^ 2)
    (hsbd_η : ∀ A : ℝ, 0 < A →
      ∑ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ (1 + 2000 / (Real.log (N : ℝ)) ^ 20) * A),
        idealTypeIDensityMul m ≤ C_sbd * (2001 / (Real.log (N : ℝ)) ^ 20))
    (hE_const : ∀ v : ℝ, ((3 * N ^ 3 : ℕ) : ℝ) / (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ 4 ≤ v →
      v ≤ ((3 * N ^ 3 : ℕ) : ℝ) →
      |roughMainH A0 (primeProdSet r U_lo P_hi) D v -
        roughMainH A0 (primeProdSet r U_lo P_hi) D ((3 * N ^ 3 : ℕ) : ℝ)| ≤
        C_const * (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) *
          ((Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3))
    (htile_sieve : ∀ (a₁ a₂ b₁ b₂ : ℕ), a₁ ≤ a₂ → a₂ ≤ N → b₁ ≤ b₂ → b₂ ≤ N →
      ∀ (M_s : Finset ℕ),
        (∀ m ∈ M_s, 1 ≤ m ∧ (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D ∧ Squarefree m ∧
          Nat.Coprime m (primorial Y) ∧
          ∀ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, ¬ p ∣ m) →
        (∑ m ∈ M_s, typeIDensity m) ≤ (Real.log (N : ℝ)) ^ 2 →
        ∑ m ∈ M_s,
          |harmanSiftSum (3 * N ^ 3 / m) (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (zStar D) -
            (coprimeLatticeDensity 1 * (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ)) *
              (∏ p ∈ primeSet Y, (1 - typeIDensity p))) * typeIDensity m *
              (∏ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, (1 - typeIDensity p))| ≤
          (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (100 : ℝ)) :
    let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let L : ℝ := Real.log (N : ℝ)
    let M_set := primeProdSet r U_lo P_hi
    let M_sub := M_set.filter (fun m : ℕ => (m : ℝ) ≤ X / D)
    let S_A0 : ℝ := ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)
    let P := (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime
    let ratio_P : ℝ := (∏ p ∈ P, (1 - typeIDensity p)) / (∏ p ∈ P, (1 - idealTypeIDensity p))
    |(∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d) -
      idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X| ≤
      ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) +
        50 * C_surv / τ) * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
  intro X L M_set M_sub S_A0 P ratio_P
  set SumA : ℝ := ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
    aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d
  set V_cut : ℝ := X / (Real.log X) ^ 4
  set η_win : ℝ := 2000 / L ^ 20
  have hη_pos : 0 < η_win := by positivity
  have hη_le12 : η_win ≤ 1 / 2 := by
    dsimp only [η_win]
    rw [div_le_div_iff₀ (pow_pos hLpos 20) (by norm_num)]
    have hL2 : (100 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge100 2
    have hL20 : L ^ 2 ≤ L ^ 20 := pow_le_pow_right₀ hL_ge1 (by norm_num)
    linarith
  have hratio_nn : 0 ≤ ratio_P := div_nonneg hP_td_pos.le hP_id_pos.le
  have hSA0_nn : 0 ≤ S_A0 := Finset.sum_nonneg fun _ _ => by positivity
  set Grid := Finset.range R ×ˢ Finset.range R
  set TileSum : ℕ × ℕ → ℝ := fun ij =>
    ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
      aTileWeight (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
        (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y (m * d) * zStarModelNormWeight A0 D d
  set TileArea : ℕ × ℕ → ℝ := fun ij =>
    ((tileEnd N R (ij.1 + 1) - tileEnd N R ij.1 : ℕ) : ℝ) *
    ((tileEnd N R (ij.2 + 1) - tileEnd N R ij.2 : ℕ) : ℝ)
  set TileVlo : ℕ × ℕ → ℝ := fun ij =>
    (tileEnd N R ij.1 : ℝ) ^ 3 + 2 * (tileEnd N R ij.2 : ℝ) ^ 3
  have hSumA_eq : SumA = ∑ ij ∈ Grid, TileSum ij := by
    dsimp only [SumA, TileSum, Grid]
    rw [Finset.sum_product]
    have h1 : ∀ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d =
        ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
          ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          aTileWeight (tileEnd N R i) (tileEnd N R (i + 1))
            (tileEnd N R j) (tileEnd N R (j + 1)) Y (m * d) * zStarModelNormWeight A0 D d := by
      intro m _
      have hrew : ∀ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d =
          ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
            aTileWeight (tileEnd N R i) (tileEnd N R (i + 1))
              (tileEnd N R j) (tileEnd N R (j + 1)) Y (m * d) * zStarModelNormWeight A0 D d := by
        intro d _
        rw [aIdealWeight_eq_sum_tiles N Y hR1 (m * d), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  set Grid_int := Grid.filter (fun ij => V_cut ≤ TileVlo ij)
  set Grid_cor := Grid.filter (fun ij => ¬ V_cut ≤ TileVlo ij)
  -- Corner tiles: every `(i, j) ∈ Grid_cor` has `a₂ ≤ N_c` and `b₂ ≤ N_c` where `N_c := min N ⌈3 * N / L^(4/3)⌉₊`.
  set N_c : ℕ := min N ⌈3 * (N : ℝ) / L ^ ((4 : ℝ) / 3)⌉₊
  have hNc_le_N : N_c ≤ N := min_le_left _ _
  have hNc_le_R : (N_c : ℝ) ≤ 4 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
    have h1 : (N_c : ℝ) ≤ (⌈3 * (N : ℝ) / L ^ ((4 : ℝ) / 3)⌉₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h2 : (⌈3 * (N : ℝ) / L ^ ((4 : ℝ) / 3)⌉₊ : ℝ) < 3 * (N : ℝ) / L ^ ((4 : ℝ) / 3) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
      rw [one_le_div (Real.rpow_pos_of_pos hLpos _)]
      have hL43 : L ^ ((4 : ℝ) / 3) ≤ L ^ 24 := by
        rw [← Real.rpow_natCast L 24]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      have hRN : (R : ℝ) ≤ (N : ℝ) := by exact_mod_cast hR_le_N
      linarith
    linarith [show 3 * (N : ℝ) / L ^ ((4 : ℝ) / 3) + (N : ℝ) / L ^ ((4 : ℝ) / 3) =
      4 * (N : ℝ) / L ^ ((4 : ℝ) / 3) by ring]
  have hX_eq : X = 3 * (N : ℝ) ^ 3 := by dsimp only [X]; push_cast; rfl
  have hcor_in_Nc : ∀ ij ∈ Grid_cor, tileEnd N R (ij.1 + 1) ≤ N_c ∧ tileEnd N R (ij.2 + 1) ≤ N_c := by
    intro ij hij
    have ⟨hijG, hlt⟩ := Finset.mem_filter.mp hij
    push Not at hlt
    have ⟨hiR, hjR⟩ := Finset.mem_product.mp hijG
    have hi_le : ij.1 + 1 ≤ R := Finset.mem_range.mp hiR
    have hj_le : ij.2 + 1 ≤ R := Finset.mem_range.mp hjR
    have hv2 : V_cut ≤ 3 * (N : ℝ) ^ 3 / L ^ 4 := by
      calc V_cut = X / (Real.log X) ^ 4 := rfl
        _ ≤ X / L ^ 4 := div_le_div_of_nonneg_left hXpos.le (pow_pos hLpos 4) (pow_le_pow_left₀ hLpos.le hlogX_ge_L 4)
        _ = 3 * (N : ℝ) ^ 3 / L ^ 4 := by rw [hX_eq]
    have ha1_lt : (tileEnd N R ij.1 : ℝ) ≤ 2 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
      have hcube : (tileEnd N R ij.1 : ℝ) ^ (3 : ℕ) ≤ 3 * (N : ℝ) ^ 3 / L ^ 4 := by
        have hv1 : (tileEnd N R ij.1 : ℝ) ^ 3 ≤ TileVlo ij := by
          dsimp only [TileVlo]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (tileEnd N R ij.2)) 3]
        linarith
      have h3 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h3
      have hrhs : (3 * (N : ℝ) ^ 3 / L ^ 4) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le,
          show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast L 4, ← Real.rpow_mul hLpos.le,
          show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (4 : ℝ) / 3 by norm_num]
        have h3p : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
          have h3le8 : (3 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
          have h := Real.rpow_le_rpow (by norm_num) h3le8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h
          exact h
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3p hNpos.le) (by positivity)
      exact le_trans h3 hrhs
    have hb1_lt : (tileEnd N R ij.2 : ℝ) ≤ 2 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
      have hcube : (tileEnd N R ij.2 : ℝ) ^ (3 : ℕ) ≤ 3 * (N : ℝ) ^ 3 / L ^ 4 := by
        have hv1 : (tileEnd N R ij.2 : ℝ) ^ 3 ≤ TileVlo ij := by
          dsimp only [TileVlo]
          linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (tileEnd N R ij.1)) 3,
            pow_nonneg (Nat.cast_nonneg (α := ℝ) (tileEnd N R ij.2)) 3]
        linarith
      have h3 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h3
      have hrhs : (3 * (N : ℝ) ^ 3 / L ^ 4) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le,
          show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast L 4, ← Real.rpow_mul hLpos.le,
          show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (4 : ℝ) / 3 by norm_num]
        have h3p : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
          have h3le8 : (3 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
          have h := Real.rpow_le_rpow (by norm_num) h3le8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h
          exact h
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3p hNpos.le) (by positivity)
      exact le_trans h3 hrhs
    have hstep_le : ((N / R + 1 : ℕ) : ℝ) ≤ (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
      have h1 : ((N / R : ℕ) : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hR1)]
        exact_mod_cast Nat.div_mul_le_self N R
      have h2 : (N : ℝ) / (R : ℝ) ≤ (N : ℝ) / L ^ 24 :=
        div_le_div_of_nonneg_left hNpos.le (pow_pos hLpos 24) hR_ge
      have h3 : (1 : ℝ) ≤ (N : ℝ) / (2 * L ^ ((4 : ℝ) / 3)) := by
        rw [one_le_div (by positivity)]
        have hL43 : 2 * L ^ ((4 : ℝ) / 3) ≤ L ^ 24 := by
          have hL2 : 2 * L ^ ((4 : ℝ) / 3) ≤ 2 * L ^ 2 := by
            have : L ^ ((4 : ℝ) / 3) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this; linarith
          have hL24 : 2 * L ^ 2 ≤ L ^ 24 := by
            have : L ^ 3 ≤ L ^ 24 := pow_le_pow_right₀ hL_ge1 (by norm_num)
            have : 2 * L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; nlinarith [sq_nonneg L]
            linarith
          linarith
        have hRN : (R : ℝ) ≤ (N : ℝ) := by exact_mod_cast hR_le_N
        linarith
      have h4 : (N : ℝ) / L ^ 24 ≤ (N : ℝ) / (2 * L ^ ((4 : ℝ) / 3)) := by
        refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
        have hL2 : L ^ ((4 : ℝ) / 3) ≤ L ^ 2 := by
          have : L ^ ((4 : ℝ) / 3) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
          rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        have hL24 : L ^ 3 ≤ L ^ 24 := pow_le_pow_right₀ hL_ge1 (by norm_num)
        have h2L2 : 2 * L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; nlinarith [sq_nonneg L]
        linarith
      rw [Nat.cast_add, Nat.cast_one]
      linarith [show (N : ℝ) / (2 * L ^ ((4 : ℝ) / 3)) + (N : ℝ) / (2 * L ^ ((4 : ℝ) / 3)) =
        (N : ℝ) / L ^ ((4 : ℝ) / 3) by ring]
    constructor
    · refine le_min (le_trans (tileEnd_mono N R hi_le) (le_of_eq (tileEnd_self N hR1))) ?_
      have hle : tileEnd N R (ij.1 + 1) ≤ tileEnd N R ij.1 + (N / R + 1) := by
        have := tileEnd_step_le N hR1 ij.1; omega
      have hR' : (tileEnd N R (ij.1 + 1) : ℝ) ≤ 3 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
        have h1 : (tileEnd N R (ij.1 + 1) : ℝ) ≤ (tileEnd N R ij.1 : ℝ) + ((N / R + 1 : ℕ) : ℝ) := by
          exact_mod_cast hle
        linarith [show 2 * (N : ℝ) / L ^ ((4 : ℝ) / 3) + (N : ℝ) / L ^ ((4 : ℝ) / 3) =
          3 * (N : ℝ) / L ^ ((4 : ℝ) / 3) by ring]
      exact_mod_cast le_trans hR' (Nat.le_ceil _)
    · refine le_min (le_trans (tileEnd_mono N R hj_le) (le_of_eq (tileEnd_self N hR1))) ?_
      have hle : tileEnd N R (ij.2 + 1) ≤ tileEnd N R ij.2 + (N / R + 1) := by
        have := tileEnd_step_le N hR1 ij.2; omega
      have hR' : (tileEnd N R (ij.2 + 1) : ℝ) ≤ 3 * (N : ℝ) / L ^ ((4 : ℝ) / 3) := by
        have h1 : (tileEnd N R (ij.2 + 1) : ℝ) ≤ (tileEnd N R ij.2 : ℝ) + ((N / R + 1 : ℕ) : ℝ) := by
          exact_mod_cast hle
        linarith [show 2 * (N : ℝ) / L ^ ((4 : ℝ) / 3) + (N : ℝ) / L ^ ((4 : ℝ) / 3) =
          3 * (N : ℝ) / L ^ ((4 : ℝ) / 3) by ring]
      exact_mod_cast le_trans hR' (Nat.le_ceil _)
  -- Area of corner tiles `≤ N_c^2 ≤ 16 * N^2 / L^(8/3)`.
  have hcor_area : ∑ ij ∈ Grid_cor, TileArea ij ≤ 16 * (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) := by
    have hcard_le : ∑ ij ∈ Grid_cor, TileArea ij ≤ (N_c : ℝ) ^ 2 := by
      have hnat : ∑ ij ∈ Grid_cor,
            (tileEnd N R (ij.1 + 1) - tileEnd N R ij.1) * (tileEnd N R (ij.2 + 1) - tileEnd N R ij.2) ≤ N_c ^ 2 := by
        have hdisj_box : Set.PairwiseDisjoint (↑Grid_cor : Set (ℕ × ℕ)) (fun ij =>
            Finset.Ioc (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1)) ×ˢ
            Finset.Ioc (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1))) := by
          intro ij1 _ ij2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have ⟨ha1, ha2⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp hp1).1
          have ⟨hb1, hb2⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp hp1).2
          have ⟨ha1', ha2'⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp hp2).1
          have ⟨hb1', hb2'⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp hp2).2
          have hi : ij1.1 = ij2.1 := by
            by_contra h
            rcases lt_or_gt_of_ne h with hlt | hgt
            · have := tileEnd_mono N R (show ij1.1 + 1 ≤ ij2.1 by omega); omega
            · have := tileEnd_mono N R (show ij2.1 + 1 ≤ ij1.1 by omega); omega
          have hj : ij1.2 = ij2.2 := by
            by_contra h
            rcases lt_or_gt_of_ne h with hlt | hgt
            · have := tileEnd_mono N R (show ij1.2 + 1 ≤ ij2.2 by omega); omega
            · have := tileEnd_mono N R (show ij2.2 + 1 ≤ ij1.2 by omega); omega
          exact hne (Prod.ext hi hj)
        have hsub_box : Grid_cor.biUnion (fun ij =>
            Finset.Ioc (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1)) ×ˢ
            Finset.Ioc (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1))) ⊆
            Finset.Ioc 0 N_c ×ˢ Finset.Ioc 0 N_c := by
          intro p hp
          obtain ⟨ij, hij, hpij⟩ := Finset.mem_biUnion.mp hp
          have ⟨ha_le, hb_le⟩ := hcor_in_Nc ij hij
          have ⟨ha1, ha2⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp hpij).1
          have ⟨hb1, hb2⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp hpij).2
          exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_trans ha2 ha_le⟩,
            Finset.mem_Ioc.mpr ⟨by omega, le_trans hb2 hb_le⟩⟩
        calc ∑ ij ∈ Grid_cor, (tileEnd N R (ij.1 + 1) - tileEnd N R ij.1) * (tileEnd N R (ij.2 + 1) - tileEnd N R ij.2)
            = ∑ ij ∈ Grid_cor, (Finset.Ioc (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1)) ×ˢ
                Finset.Ioc (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1))).card := by
              refine Finset.sum_congr rfl fun ij _ => ?_
              rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
          _ = (Grid_cor.biUnion (fun ij =>
                Finset.Ioc (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1)) ×ˢ
                Finset.Ioc (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)))).card :=
              (Finset.card_biUnion hdisj_box).symm
          _ ≤ (Finset.Ioc 0 N_c ×ˢ Finset.Ioc 0 N_c).card := Finset.card_le_card hsub_box
          _ = N_c ^ 2 := by rw [Finset.card_product, Nat.card_Ioc, Nat.sub_zero, sq]
      have hcast : ∑ ij ∈ Grid_cor, TileArea ij =
          ((∑ ij ∈ Grid_cor, (tileEnd N R (ij.1 + 1) - tileEnd N R ij.1) *
            (tileEnd N R (ij.2 + 1) - tileEnd N R ij.2) : ℕ) : ℝ) := by
        simp only [TileArea, Nat.cast_sum, Nat.cast_mul]
      rw [hcast]; exact_mod_cast hnat
    calc ∑ ij ∈ Grid_cor, TileArea ij ≤ (N_c : ℝ) ^ 2 := hcard_le
      _ ≤ (4 * (N : ℝ) / L ^ ((4 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNc_le_R 2
      _ = 16 * (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast (L ^ ((4 : ℝ) / 3)) 2, ← Real.rpow_mul hLpos.le,
            show ((4 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (8 : ℝ) / 3 by norm_num]
          ring
  -- Corner sum bound: dominated by single corner box `(0, N_c, 0, N_c)`!
  have hcor_sum : 0 ≤ ∑ ij ∈ Grid_cor, TileSum ij ∧
      ∑ ij ∈ Grid_cor, TileSum ij ≤
        ((sigma0 + 1) * (100 * (B_tot + 1) / τ) + 3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
    have hle_box : ∀ n : ℕ, ∑ ij ∈ Grid_cor,
        aTileWeight (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
          (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y n ≤
        aTileWeight 0 N_c 0 N_c Y n := by
      intro n
      unfold aTileWeight
      have hcast : ∑ ij ∈ Grid_cor,
          (((siftedCubicTile (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
            (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℝ) =
          ((∑ ij ∈ Grid_cor,
            ((siftedCubicTile (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
              (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℕ) : ℝ) := by
        simp only [Nat.cast_sum]
      rw [hcast]; norm_cast
      have hdisj : Set.PairwiseDisjoint (↑Grid_cor : Set (ℕ × ℕ)) (fun ij =>
          (siftedCubicTile (tileEnd N R ij.1) (tileEnd N R (ij.1 + 1))
            (tileEnd N R ij.2) (tileEnd N R (ij.2 + 1)) Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)) := by
        intro ij1 _ ij2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1
        have ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h1).1
        have ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h1).2
        have ⟨ha1', ha2'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h2).1
        have ⟨hb1', hb2'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp h2).2
        have hi : ij1.1 = ij2.1 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have := tileEnd_mono N R (show ij1.1 + 1 ≤ ij2.1 by omega); omega
          · have := tileEnd_mono N R (show ij2.1 + 1 ≤ ij1.1 by omega); omega
        have hj : ij1.2 = ij2.2 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have := tileEnd_mono N R (show ij1.2 + 1 ≤ ij2.2 by omega); omega
          · have := tileEnd_mono N R (show ij2.2 + 1 ≤ ij1.2 by omega); omega
        exact hne (Prod.ext hi hj)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨ij, hij, hpij⟩ := Finset.mem_biUnion.mp hp
      have ⟨ha_le, hb_le⟩ := hcor_in_Nc ij hij
      simp only [Finset.mem_filter, siftedCubicTile, Finset.mem_product, Finset.mem_Icc] at hpij ⊢
      exact ⟨⟨⟨⟨⟨by omega, le_trans hpij.1.1.1.1.2 ha_le⟩, ⟨by omega, le_trans hpij.1.1.1.2.2 hb_le⟩⟩,
        hpij.1.1.2⟩, hpij.1.2⟩, hpij.2⟩
    have hsum_le_box : ∑ ij ∈ Grid_cor, TileSum ij ≤
        ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        aTileWeight 0 N_c 0 N_c Y (m * d) * zStarModelNormWeight A0 D d := by
      dsimp only [TileSum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← Finset.sum_mul]
      have hd_lo : D < (d : ℝ) := (Finset.mem_filter.mp hd).2.1
      have hznn : 0 ≤ zStarModelNormWeight A0 D d := div_nonneg (convDensitySum_le_of_ge hτ0 hD16 hd_lo.le hA0).1
        (mul_pos gamma0_pos (idealSurvivalProd_pos _)).le
      exact mul_le_mul_of_nonneg_right (hle_box (m * d)) hznn
    have hsieve_cor := htile_sieve 0 N_c 0 N_c (Nat.zero_le _) hNc_le_N (Nat.zero_le _) hNc_le_N M_sub
      (fun m hm => let h := hMsub_spec m hm; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      (hMsub_td_L2 M_sub le_rfl)
    have hsieve_cor' : ∑ m ∈ M_sub,
        |harmanSiftSum (3 * N ^ 3 / m) (fun d => aTileWeight 0 N_c 0 N_c Y (m * d)) (zStar D) -
          (coprimeLatticeDensity 1 * (((N_c - 0 : ℕ) : ℝ) * ((N_c - 0 : ℕ) : ℝ)) *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - typeIDensity p))) *
          typeIDensity m| ≤ (N : ℝ) ^ 2 / L ^ (100 : ℝ) :=
      le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => by dsimp only [P]; congr 1; ring)) hsieve_cor
    have hcor_abs := abstract_sifted_zStarModel_le (N := N) (S_m := M_sub)
      (w := aTileWeight 0 N_c 0 N_c Y) (ρ := typeIDensity)
      (C_w := coprimeLatticeDensity 1 * (((N_c - 0 : ℕ) : ℝ) * ((N_c - 0 : ℕ) : ℝ)) *
        (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - typeIDensity p)))
      hτ0 hD16 hL_ge1 hlogD_ge_third hA0 rfl
      (fun n => aTileWeight_nonneg 0 N_c 0 N_c Y n) (by
        have h1 := coprimeLatticeDensity_one_pos.le
        have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
          Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
        have h3 := hP_td_pos.le
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) h2) h3) hinv_surv hsieve_cor'
    have hcor_nn : 0 ≤ ∑ ij ∈ Grid_cor, TileSum ij := Finset.sum_nonneg fun ij _ =>
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun d hd =>
        mul_nonneg (aTileWeight_nonneg _ _ _ _ _ _)
          (div_nonneg (convDensitySum_le_of_ge hτ0 hD16 (Finset.mem_filter.mp hd).2.1.le hA0).1
            (mul_pos gamma0_pos (idealSurvivalProd_pos _)).le)
    refine ⟨hcor_nn, le_trans hsum_le_box (le_trans hcor_abs.2 ?_)⟩
    have hMeff_cor : coprimeLatticeDensity 1 * (((N_c - 0 : ℕ) : ℝ) * ((N_c - 0 : ℕ) : ℝ)) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - typeIDensity p)) /
          (gamma0 * idealSurvivalProd (zStar D)) =
        idealMainTermConst Y * (N_c : ℝ) ^ 2 * ratio_P := by
      rw [Nat.sub_zero, ← sq, idealSurvivalProd_split hYz, ← idealMainTermConst_eq_ratio Y]
      dsimp only [ratio_P, P]
      have h1 : (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) ≠ 0 :=
        mul_ne_zero gamma0_pos.ne'
          (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).ne'
      field_simp [h1, hP_id_pos.ne']
    rw [hMeff_cor]
    have htd_sum : ∑ m ∈ M_sub, typeIDensity m ≤ B_tot + 1 := by
      have hpt : ∀ m ∈ M_sub, typeIDensity m ≤ idealTypeIDensityMul m + |typeIDensity m - idealTypeIDensityMul m| :=
        fun m _ => by linarith [le_abs_self (typeIDensity m - idealTypeIDensityMul m)]
      have h1 := Finset.sum_le_sum hpt; rw [Finset.sum_add_distrib] at h1
      have h2 : ∑ m ∈ M_sub, idealTypeIDensityMul m ≤ B_tot :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)) hMtot_bd
      have hinv1 : 1 / L ^ 20 ≤ 1 := by rw [div_le_one (pow_pos hLpos 20)]; exact one_le_pow₀ hL_ge1
      linarith
    have hNc2 : (N_c : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) := by
      calc (N_c : ℝ) ^ 2 ≤ (4 * (N : ℝ) / L ^ ((4 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNc_le_R 2
        _ = 16 * (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) := by
            rw [div_pow, mul_pow, ← Real.rpow_natCast (L ^ ((4 : ℝ) / 3)) 2, ← Real.rpow_mul hLpos.le,
              show ((4 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (8 : ℝ) / 3 by norm_num]; ring
    have hL113 : (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) / L ≤ (N : ℝ) ^ 2 / L ^ 3 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3) ?_
      calc L ^ (3 : ℕ) = L ^ (3 : ℝ) := (Real.rpow_natCast L 3).symm
        _ ≤ L ^ ((8 : ℝ) / 3 + 1) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        _ = L ^ ((8 : ℝ) / 3) * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
    have hL85_le : (N : ℝ) ^ 2 / L ^ (84 : ℝ) / L ≤ (N : ℝ) ^ 2 / L ^ 3 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3) ?_
      calc L ^ (3 : ℕ) = L ^ (3 : ℝ) := (Real.rpow_natCast L 3).symm
        _ ≤ L ^ ((84 : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        _ = L ^ (84 : ℝ) * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
    have hterm1 : (3 * S_A0 / (2 * τ * L)) * (idealMainTermConst Y * (N_c : ℝ) ^ 2 * ratio_P * ∑ m ∈ M_sub, typeIDensity m) ≤
        (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
      have htd_nn : 0 ≤ ∑ m ∈ M_sub, typeIDensity m := Finset.sum_nonneg fun m _ => typeIDensity_nonneg m
      have hsig_pos : 0 < sigma0 := sigma0_pos
      calc (3 * S_A0 / (2 * τ * L)) * (idealMainTermConst Y * (N_c : ℝ) ^ 2 * ratio_P * ∑ m ∈ M_sub, typeIDensity m)
          ≤ (3 * S_A0 / (2 * τ * L)) * ((sigma0 + 1) * (16 * (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3)) * 2 * (B_tot + 1)) := by
            gcongr
        _ = (sigma0 + 1) * (48 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) / L) := by ring
        _ ≤ (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
            have h48 : (sigma0 + 1) * (48 * (B_tot + 1) / τ) * S_A0 ≤ (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 := by
              have hnn : 0 ≤ (sigma0 + 1) * ((B_tot + 1) / τ) * S_A0 := by have := sigma0_pos; positivity
              linarith [show (sigma0 + 1) * (48 * (B_tot + 1) / τ) * S_A0 = 48 * ((sigma0 + 1) * ((B_tot + 1) / τ) * S_A0) by ring,
                show (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 = 100 * ((sigma0 + 1) * ((B_tot + 1) / τ) * S_A0) by ring]
            exact mul_le_mul h48 hL113 (by positivity) (by have := sigma0_pos; positivity)
    have hterm2 : (3 * S_A0 / (2 * τ * L)) * (C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) ≤
        (3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
      calc (3 * S_A0 / (2 * τ * L)) * (C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ)))
          = (3 * C_surv / (2 * τ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ (84 : ℝ) / L) := by ring
        _ ≤ (3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
            have hle : 3 * C_surv / (2 * τ) * S_A0 ≤ 3 * C_surv / τ * S_A0 := by
              have hnn : 0 ≤ C_surv / τ * S_A0 := by positivity
              linarith [show 3 * C_surv / (2 * τ) * S_A0 = (3 / 2) * (C_surv / τ * S_A0) by ring,
                show 3 * C_surv / τ * S_A0 = 3 * (C_surv / τ * S_A0) by ring]
            exact mul_le_mul hle hL85_le (by positivity) (by positivity)
    linarith [show ((sigma0 + 1) * (100 * (B_tot + 1) / τ) + 3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) =
      (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) +
      (3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) by ring]
  -- Interior tiles: apply `abstract_window_zStarModel_approx` + `hE_const` to each `ij ∈ Grid_int`.
  have hint_tile_bd : ∀ ij ∈ Grid_int,
      |TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X| ≤
        idealMainTermConst Y * TileArea ij * ratio_P *
          (C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
           (3 * S_A0 / (2 * τ * L)) *
             ((3 * η_win / (τ * L)) * (B_tot + 1 / L ^ 20) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20))) +
        (9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
    intro ij hij
    have ⟨hijG, hvlo_ge⟩ := Finset.mem_filter.mp hij
    have ⟨hiR, hjR⟩ := Finset.mem_product.mp hijG
    set a₁ := tileEnd N R ij.1; set a₂ := tileEnd N R (ij.1 + 1)
    set b₁ := tileEnd N R ij.2; set b₂ := tileEnd N R (ij.2 + 1)
    have ha12 : a₁ ≤ a₂ := tileEnd_mono N R (Nat.le_succ _)
    have hb12 : b₁ ≤ b₂ := tileEnd_mono N R (Nat.le_succ _)
    have haN : a₂ ≤ N := le_trans (tileEnd_mono N R (Finset.mem_range.mp hiR)) (le_of_eq (tileEnd_self N hR1))
    have hbN : b₂ ≤ N := le_trans (tileEnd_mono N R (Finset.mem_range.mp hjR)) (le_of_eq (tileEnd_self N hR1))
    set v_hi : ℝ := (a₂ : ℝ) ^ 3 + 2 * (b₂ : ℝ) ^ 3
    have hvlo_pos : 0 < TileVlo ij := lt_of_lt_of_le (by positivity) hvlo_ge
    have hv_le : TileVlo ij ≤ v_hi := by
      dsimp only [TileVlo, v_hi]
      have haR : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha12
      have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb12
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) a₁) 2, pow_nonneg (Nat.cast_nonneg (α := ℝ) b₁) 2,
        sq_nonneg ((a₂ : ℝ) - (a₁ : ℝ)), sq_nonneg ((b₂ : ℝ) - (b₁ : ℝ))]
    have hvhi_X : v_hi ≤ X := by
      rw [hX_eq]; dsimp only [v_hi]
      have haR : (a₂ : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast haN) 3
      have hbR : (b₂ : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbN) 3
      linarith
    have hvhi_le : v_hi ≤ (1 + η_win) * TileVlo ij := by
      have hstepA : (a₂ : ℝ) - (a₁ : ℝ) ≤ 2 * (N : ℝ) / L ^ 24 := by
        have h1 : (a₂ - a₁ : ℕ) ≤ N / R + 1 := tileEnd_step_le N hR1 ij.1
        have h2 : (a₂ : ℝ) - (a₁ : ℝ) ≤ ((N / R : ℕ) : ℝ) + 1 := by
          rw [← Nat.cast_sub ha12]; exact_mod_cast h1
        have h3 : ((N / R : ℕ) : ℝ) ≤ (N : ℝ) / L ^ 24 :=
          le_trans (by rw [le_div_iff₀ (by exact_mod_cast hR1)]; exact_mod_cast Nat.div_mul_le_self N R)
            (div_le_div_of_nonneg_left hNpos.le (pow_pos hLpos 24) hR_ge)
        have h4 : (1 : ℝ) ≤ (N : ℝ) / L ^ 24 := by
          rw [one_le_div (pow_pos hLpos 24)]; exact le_trans hR_ge (by exact_mod_cast hR_le_N)
        linarith [show (N : ℝ) / L ^ 24 + (N : ℝ) / L ^ 24 = 2 * (N : ℝ) / L ^ 24 by ring]
      have hstepB : (b₂ : ℝ) - (b₁ : ℝ) ≤ 2 * (N : ℝ) / L ^ 24 := by
        have h1 : (b₂ - b₁ : ℕ) ≤ N / R + 1 := tileEnd_step_le N hR1 ij.2
        have h2 : (b₂ : ℝ) - (b₁ : ℝ) ≤ ((N / R : ℕ) : ℝ) + 1 := by
          rw [← Nat.cast_sub hb12]; exact_mod_cast h1
        have h3 : ((N / R : ℕ) : ℝ) ≤ (N : ℝ) / L ^ 24 :=
          le_trans (by rw [le_div_iff₀ (by exact_mod_cast hR1)]; exact_mod_cast Nat.div_mul_le_self N R)
            (div_le_div_of_nonneg_left hNpos.le (pow_pos hLpos 24) hR_ge)
        have h4 : (1 : ℝ) ≤ (N : ℝ) / L ^ 24 := by
          rw [one_le_div (pow_pos hLpos 24)]; exact le_trans hR_ge (by exact_mod_cast hR_le_N)
        linarith [show (N : ℝ) / L ^ 24 + (N : ℝ) / L ^ 24 = 2 * (N : ℝ) / L ^ 24 by ring]
      have haR : (a₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
      have hbR : (b₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
      have ha1R : (a₁ : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast ha12) haR
      have hb1R : (b₁ : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hb12) hbR
      have hdiff_a : (a₂ : ℝ) ^ 3 - (a₁ : ℝ) ^ 3 ≤ 6 * (N : ℝ) ^ 3 / L ^ 24 := by
        have hfac : (a₂ : ℝ) ^ 3 - (a₁ : ℝ) ^ 3 = ((a₂ : ℝ) - (a₁ : ℝ)) * ((a₂ : ℝ) ^ 2 + (a₂ : ℝ) * (a₁ : ℝ) + (a₁ : ℝ) ^ 2) := by ring
        have hq : (a₂ : ℝ) ^ 2 + (a₂ : ℝ) * (a₁ : ℝ) + (a₁ : ℝ) ^ 2 ≤ 3 * (N : ℝ) ^ 2 := by nlinarith
        rw [hfac]
        calc ((a₂ : ℝ) - (a₁ : ℝ)) * ((a₂ : ℝ) ^ 2 + (a₂ : ℝ) * (a₁ : ℝ) + (a₁ : ℝ) ^ 2)
            ≤ (2 * (N : ℝ) / L ^ 24) * (3 * (N : ℝ) ^ 2) :=
              mul_le_mul hstepA hq (by positivity) (by positivity)
          _ = 6 * (N : ℝ) ^ 3 / L ^ 24 := by ring
      have hdiff_b : (b₂ : ℝ) ^ 3 - (b₁ : ℝ) ^ 3 ≤ 6 * (N : ℝ) ^ 3 / L ^ 24 := by
        have hfac : (b₂ : ℝ) ^ 3 - (b₁ : ℝ) ^ 3 = ((b₂ : ℝ) - (b₁ : ℝ)) * ((b₂ : ℝ) ^ 2 + (b₂ : ℝ) * (b₁ : ℝ) + (b₁ : ℝ) ^ 2) := by ring
        have hq : (b₂ : ℝ) ^ 2 + (b₂ : ℝ) * (b₁ : ℝ) + (b₁ : ℝ) ^ 2 ≤ 3 * (N : ℝ) ^ 2 := by nlinarith
        rw [hfac]
        calc ((b₂ : ℝ) - (b₁ : ℝ)) * ((b₂ : ℝ) ^ 2 + (b₂ : ℝ) * (b₁ : ℝ) + (b₁ : ℝ) ^ 2)
            ≤ (2 * (N : ℝ) / L ^ 24) * (3 * (N : ℝ) ^ 2) :=
              mul_le_mul hstepB hq (by positivity) (by positivity)
          _ = 6 * (N : ℝ) ^ 3 / L ^ 24 := by ring
      have hdiff_v : v_hi - TileVlo ij ≤ 6 * X / L ^ 24 := by
        rw [hX_eq]; dsimp only [v_hi, TileVlo]
        linarith [show 6 * (3 * (N : ℝ) ^ 3) / L ^ 24 = 6 * (N : ℝ) ^ 3 / L ^ 24 + 2 * (6 * (N : ℝ) ^ 3 / L ^ 24) by ring]
      have hX_le_v : X ≤ 256 * L ^ 4 * TileVlo ij := by
        have h1 : (Real.log X) ^ 4 ≤ 256 * L ^ 4 := by
          calc (Real.log X) ^ 4 ≤ (4 * L) ^ 4 := pow_le_pow_left₀ hlogX_pos.le hlogX_le_4L 4
            _ = 256 * L ^ 4 := by ring
        have h2 : X / (256 * L ^ 4) ≤ V_cut :=
          div_le_div_of_nonneg_left hXpos.le (by positivity) h1
        have h3 := (div_le_iff₀ (show 0 < 256 * L ^ 4 by positivity)).mp (le_trans h2 hvlo_ge)
        linarith
      have hmul : 6 * X / L ^ 24 ≤ η_win * TileVlo ij := by
        dsimp only [η_win]
        calc 6 * X / L ^ 24 ≤ 6 * (256 * L ^ 4 * TileVlo ij) / L ^ 24 :=
              div_le_div_of_nonneg_right (by linarith) (pow_nonneg hLpos.le 24)
          _ = (1536 / L ^ 20) * TileVlo ij := by field_simp [hLpos.ne']; ring
          _ ≤ (2000 / L ^ 20) * TileVlo ij :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hvlo_pos.le
      linarith
    have hwin := abstract_window_zStarModel_approx (N := N) (r := r) (U_lo := U_lo) (P_hi := P_hi)
      (w := aTileWeight a₁ a₂ b₁ b₂ Y) (ρ := typeIDensity)
      (C_w := coprimeLatticeDensity 1 * TileArea ij * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
        (∏ p ∈ P, (1 - typeIDensity p)))
      (B_tot := B_tot) (E_bd := C_sbd * (2001 / L ^ 20)) (E_ρ := 1 / L ^ 20)
      hτ0 hD16 hL_ge1 hlogD_ge_third (by linarith) hA0 rfl
      hvlo_pos hv_le hη_pos.le hη_le12 hvhi_le hvhi_X
      (fun n => aTileWeight_nonneg _ _ _ _ _ _)
      (fun n hne => aTileWeight_support_bounds hne)
      (by
        have h1 := coprimeLatticeDensity_one_pos.le
        have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
          Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
        have h3 := hP_td_pos.le
        have h4 : 0 ≤ TileArea ij := by dsimp only [TileArea]; positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 h4) h2) h3)
      typeIDensity_nonneg hCsurv_pos.le hinv_surv
      (fun S_m hSm => by
        have hs := htile_sieve a₁ a₂ b₁ b₂ ha12 haN hb12 hbN S_m
          (fun m hm => let h := hMsub_spec m (hSm hm); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
          (hMsub_td_L2 S_m hSm)
        refine le_trans (le_of_eq ?_) hs
        refine Finset.sum_congr rfl fun m _ => by dsimp only [TileArea, P]; congr 1; ring)
      hEρ_le hMtot_bd hsbd_η
    have hMeff_eq : coprimeLatticeDensity 1 * TileArea ij * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          (∏ p ∈ P, (1 - typeIDensity p)) / (gamma0 * idealSurvivalProd (zStar D)) =
        idealMainTermConst Y * TileArea ij * ratio_P := by
      rw [idealSurvivalProd_split hYz, ← idealMainTermConst_eq_ratio Y]
      dsimp only [ratio_P, P]
      have h1 : (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) ≠ 0 :=
        mul_ne_zero gamma0_pos.ne'
          (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).ne'
      field_simp [h1, hP_id_pos.ne']
    rw [hMeff_eq] at hwin
    have hcon := hE_const (TileVlo ij) hvlo_ge (le_trans hv_le hvhi_X)
    have hsplit_t : TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X =
        (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D (TileVlo ij)) +
        (idealMainTermConst Y * TileArea ij * ratio_P) *
          (roughMainH A0 M_set D (TileVlo ij) - roughMainH A0 M_set D X) := by ring
    rw [hsplit_t]
    have htri := abs_add_le
      (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D (TileVlo ij))
      ((idealMainTermConst Y * TileArea ij * ratio_P) *
        (roughMainH A0 M_set D (TileVlo ij) - roughMainH A0 M_set D X))
    have hcoef_nn : 0 ≤ idealMainTermConst Y * TileArea ij * ratio_P := by
      have h4 : 0 ≤ TileArea ij := by dsimp only [TileArea]; positivity
      positivity
    rw [abs_mul, abs_of_nonneg hcoef_nn] at htri
    have h2 := mul_le_mul_of_nonneg_left hcon hcoef_nn
    dsimp only [TileSum, a₁, a₂, b₁, b₂] at hwin ⊢
    linarith
  -- Assemble all tiles (interior + corner + area correction).
  have harea_int_le : ∑ ij ∈ Grid_int, TileArea ij ≤ (N : ℝ) ^ 2 := by
    have htot : ∑ ij ∈ Grid, TileArea ij = (N : ℝ) ^ 2 := by
      dsimp only [Grid, TileArea]; rw [Finset.sum_product]; exact sum_tile_areas N hR1
    rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by dsimp only [TileArea]; positivity
  have harea_diff : (N : ℝ) ^ 2 - ∑ ij ∈ Grid_int, TileArea ij = ∑ ij ∈ Grid_cor, TileArea ij := by
    have htot : ∑ ij ∈ Grid, TileArea ij = (N : ℝ) ^ 2 := by
      dsimp only [Grid, TileArea]; rw [Finset.sum_product]; exact sum_tile_areas N hR1
    have hsp := Finset.sum_filter_add_sum_filter_not Grid (fun ij => V_cut ≤ TileVlo ij) TileArea
    linarith
  have hSumA_split : SumA - idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X =
      (∑ ij ∈ Grid_int, (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X)) +
      (∑ ij ∈ Grid_cor, TileSum ij) -
      (idealMainTermConst Y * (∑ ij ∈ Grid_cor, TileArea ij) * ratio_P * roughMainH A0 M_set D X) := by
    have hsplit_g : ∑ ij ∈ Grid, TileSum ij = (∑ ij ∈ Grid_int, TileSum ij) + ∑ ij ∈ Grid_cor, TileSum ij :=
      (Finset.sum_filter_add_sum_filter_not Grid (fun ij => V_cut ≤ TileVlo ij) TileSum).symm
    have h1 : ∑ ij ∈ Grid_int, idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X =
        idealMainTermConst Y * (∑ ij ∈ Grid_int, TileArea ij) * ratio_P * roughMainH A0 M_set D X := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hSumA_eq, hsplit_g, Finset.sum_sub_distrib, h1, ← harea_diff]; ring
  rw [hSumA_split]
  have ht1 := abs_sub
    ((∑ ij ∈ Grid_int, (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X)) +
      (∑ ij ∈ Grid_cor, TileSum ij))
    (idealMainTermConst Y * (∑ ij ∈ Grid_cor, TileArea ij) * ratio_P * roughMainH A0 M_set D X)
  have ht2 := abs_add_le
    (∑ ij ∈ Grid_int, (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X))
    (∑ ij ∈ Grid_cor, TileSum ij)
  rw [abs_of_nonneg hcor_sum.1] at ht2
  -- Bound each of the 3 pieces by `(S_A0 + 1) * (N^2 * (log L + 1)^2 / L^3)`.
  have hlogL1_ge1 : 1 ≤ (Real.log L + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hL3_le : (N : ℝ) ^ 2 / L ^ 3 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 := by
    have h1 : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogL1_ge1 (sq_nonneg _)
    rw [mul_one] at h1; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hP1 : |∑ ij ∈ Grid_int, (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X)| ≤
      ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) *
        S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
    set E_per_area : ℝ := C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
      (3 * S_A0 / (2 * τ * L)) *
        ((3 * η_win / (τ * L)) * (B_tot + 1 / L ^ 20) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20))
    have hcard_int : (Grid_int.card : ℝ) ≤ 4 * L ^ 48 := by
      have h1 : Grid_int.card ≤ R ^ 2 := by
        calc Grid_int.card ≤ Grid.card := Finset.card_filter_le _ _
          _ = R ^ 2 := by dsimp only [Grid]; rw [Finset.card_product, Finset.card_range, sq]
      calc (Grid_int.card : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast h1
        _ ≤ (2 * L ^ 24) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_2 2
        _ = 4 * L ^ 48 := by ring
    have hrem_int : (Grid_int.card : ℝ) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) ≤
        (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
      have hL48_85 : L ^ 48 * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) ≤ (N : ℝ) ^ 2 / L ^ 3 := by
        have h48 : L ^ (48 : ℕ) = L ^ (48 : ℝ) := (Real.rpow_natCast L 48).symm
        have h85 : L ^ (85 : ℝ) = L ^ (48 : ℝ) * L ^ (37 : ℝ) := by
          rw [← Real.rpow_add hLpos]; congr 1; norm_num
        rw [h48, h85]
        have hrew : L ^ (48 : ℝ) * ((N : ℝ) ^ 2 / (L ^ (48 : ℝ) * L ^ (37 : ℝ))) = (N : ℝ) ^ 2 / L ^ (37 : ℝ) := by
          have h48ne : L ^ (48 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos 48).ne'
          rw [mul_div_assoc', mul_div_mul_left _ _ h48ne]
        rw [hrew]
        refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3) ?_
        rw [← Real.rpow_natCast L 3]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      calc (Grid_int.card : ℝ) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)))
          ≤ (4 * L ^ 48) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_int (by positivity)
        _ = (18 * C_surv / τ) * S_A0 * (L ^ 48 * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) := by ring
        _ ≤ (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
            have h18 : (18 * C_surv / τ) * S_A0 ≤ (40 * C_surv / τ) * S_A0 := by
              have hnn : 0 ≤ C_surv / τ * S_A0 := by positivity
              linarith [show (18 * C_surv / τ) * S_A0 = 18 * (C_surv / τ * S_A0) by ring,
                show (40 * C_surv / τ) * S_A0 = 40 * (C_surv / τ * S_A0) by ring]
            exact mul_le_mul h18 (le_trans hL48_85 hL3_le) (by positivity) (by positivity)
    have hEpa_le : E_per_area ≤
        (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
      have hL20_le1 : 1 / L ^ 20 ≤ 1 := by rw [div_le_one (pow_pos hLpos 20)]; exact one_le_pow₀ hL_ge1
      have hL20_le2 : 1 / L ^ 20 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hLpos) (pow_le_pow_right₀ hL_ge1 (by norm_num))
      have h1τ_le : 1 / τ ≤ 1 / τ ^ 2 := by
        have : τ ^ 2 ≤ τ := by rw [sq]; exact mul_le_of_le_one_right hτ0.le (by linarith)
        exact one_div_le_one_div_of_le (sq_pos_of_pos hτ0) this
      have hbr : (3 * η_win / (τ * L)) * (B_tot + 1 / L ^ 20) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20) ≤
          (10 ^ 4 * (B_tot + C_sbd + 1) / τ) * (1 / L ^ 2) := by
        have ha : (3 * η_win / (τ * L)) * (B_tot + 1 / L ^ 20) ≤ (6000 * (B_tot + 1) / τ) * (1 / L ^ 2) := by
          have h1 : 3 * η_win / (τ * L) = (6000 / τ) * (1 / L ^ 21) := by dsimp only [η_win]; ring
          have h2 : 1 / L ^ 21 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hLpos) (pow_le_pow_right₀ hL_ge1 (by norm_num))
          rw [h1]
          calc (6000 / τ) * (1 / L ^ 21) * (B_tot + 1 / L ^ 20)
              ≤ (6000 / τ) * (1 / L ^ 2) * (B_tot + 1) := by gcongr
            _ = (6000 * (B_tot + 1) / τ) * (1 / L ^ 2) := by ring
        have hb : 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20) ≤
            ((6003 * C_sbd + 2) / τ) * (1 / L ^ 2) := by
          have h1τ : (1 : ℝ) ≤ 1 / τ := by rw [le_div_iff₀ hτ0]; linarith
          calc 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20)
              = (6003 * C_sbd + 2) * (1 / L ^ 20) := by ring
            _ ≤ ((6003 * C_sbd + 2) * (1 / τ)) * (1 / L ^ 2) := by
                have h1 : 6003 * C_sbd + 2 ≤ (6003 * C_sbd + 2) * (1 / τ) := by
                  calc 6003 * C_sbd + 2 = (6003 * C_sbd + 2) * 1 := (mul_one _).symm
                    _ ≤ (6003 * C_sbd + 2) * (1 / τ) := mul_le_mul_of_nonneg_left h1τ (by positivity)
                exact mul_le_mul h1 hL20_le2 (by positivity) (by positivity)
            _ = ((6003 * C_sbd + 2) / τ) * (1 / L ^ 2) := by ring
        have hc : 6000 * (B_tot + 1) / τ + (6003 * C_sbd + 2) / τ ≤ 10 ^ 4 * (B_tot + C_sbd + 1) / τ := by
          have hnn1 : 0 ≤ (B_tot + 1) / τ := by positivity
          have hnn2 : 0 ≤ C_sbd / τ := by positivity
          have h1_le_B : 1 / τ ≤ (B_tot + 1) / τ := div_le_div_of_nonneg_right (by linarith) hτ0.le
          linarith [show 6000 * (B_tot + 1) / τ = 6000 * ((B_tot + 1) / τ) by ring,
            show (6003 * C_sbd + 2) / τ = 6003 * (C_sbd / τ) + 2 * (1 / τ) by ring,
            show 10 ^ 4 * (B_tot + C_sbd + 1) / τ = 10 ^ 4 * ((B_tot + 1) / τ) + 10 ^ 4 * (C_sbd / τ) by ring]
        have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 / L ^ 2 by positivity)
        linarith
      have hpart2 : (3 * S_A0 / (2 * τ * L)) *
            ((3 * η_win / (τ * L)) * (B_tot + 1 / L ^ 20) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20)) ≤
          (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
        calc (3 * S_A0 / (2 * τ * L)) *
              ((3 * η_win / (τ * L)) * (B_tot + 1 / L ^ 20) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * (1 / L ^ 20))
            ≤ (3 * S_A0 / (2 * τ * L)) * ((10 ^ 4 * (B_tot + C_sbd + 1) / τ) * (1 / L ^ 2)) :=
              mul_le_mul_of_nonneg_left hbr (by positivity)
          _ = (3 / 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * (1 / L ^ 3) := by ring
          _ ≤ (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
              have h32 : (3 / 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 ≤
                  (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 := by
                have hnn : 0 ≤ 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 * S_A0 := by positivity
                linarith [show (3 / 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 = (3 / 2) * (10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 * S_A0) by ring,
                  show (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 = 2 * (10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 * S_A0) by ring]
              exact mul_le_mul h32 (div_le_div_of_nonneg_right hlogL1_ge1 (by positivity)) (by positivity)
                (by positivity)
      dsimp only [E_per_area]
      linarith [show (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) =
        C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
        (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) by ring]
    calc |∑ ij ∈ Grid_int, (TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X)|
        ≤ ∑ ij ∈ Grid_int, |TileSum ij - idealMainTermConst Y * TileArea ij * ratio_P * roughMainH A0 M_set D X| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ij ∈ Grid_int, (idealMainTermConst Y * TileArea ij * ratio_P * E_per_area +
            (9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) := Finset.sum_le_sum hint_tile_bd
      _ = idealMainTermConst Y * (∑ ij ∈ Grid_int, TileArea ij) * ratio_P * E_per_area +
            (Grid_int.card : ℝ) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ ≤ (sigma0 + 1) * (N : ℝ) ^ 2 * 2 * ((C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) *
            S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3)) +
          (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
          have hA_area : idealMainTermConst Y * (∑ ij ∈ Grid_int, TileArea ij) * ratio_P ≤
              (sigma0 + 1) * (N : ℝ) ^ 2 * 2 := by
            have h1 := mul_le_mul hideal_le harea_int_le
              (Finset.sum_nonneg fun _ _ => by dsimp only [TileArea]; positivity) (by have := sigma0_pos; linarith)
            exact mul_le_mul h1 hratio_le2 hratio_nn (by have := sigma0_pos; positivity)
          have hEpa_nn : 0 ≤ E_per_area := by dsimp only [E_per_area]; positivity
          have h1 := mul_le_mul hA_area hEpa_le hEpa_nn (by have := sigma0_pos; positivity)
          linarith
      _ = ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) *
            S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by ring
  have hP3 : |idealMainTermConst Y * (∑ ij ∈ Grid_cor, TileArea ij) * ratio_P * roughMainH A0 M_set D X| ≤
      (sigma0 + 1) * (50 * C_H) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
    have hnn : 0 ≤ idealMainTermConst Y * (∑ ij ∈ Grid_cor, TileArea ij) * ratio_P * roughMainH A0 M_set D X :=
      mul_nonneg (mul_nonneg (mul_nonneg hideal_pos.le
        (Finset.sum_nonneg fun _ _ => by dsimp only [TileArea]; positivity)) hratio_nn) hHX_bd.1
    rw [abs_of_nonneg hnn]
    have hL143 : (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) / L ^ 2 ≤ (N : ℝ) ^ 2 / L ^ 3 := by
      rw [div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3) ?_
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos, ← Real.rpow_natCast L 3]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    calc idealMainTermConst Y * (∑ ij ∈ Grid_cor, TileArea ij) * ratio_P * roughMainH A0 M_set D X
        ≤ (sigma0 + 1) * (16 * (N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3)) * 2 * (C_H * S_A0 / L ^ 2) := by
          have h1 := mul_le_mul hideal_le hcor_area
            (Finset.sum_nonneg fun _ _ => by dsimp only [TileArea]; positivity) (by have := sigma0_pos; linarith)
          have h2 := mul_le_mul h1 hratio_le2 hratio_nn (by have := sigma0_pos; positivity)
          exact mul_le_mul h2 hHX_bd.2 hHX_bd.1 (by have := sigma0_pos; positivity)
      _ = (sigma0 + 1) * (32 * C_H) * S_A0 * ((N : ℝ) ^ 2 / L ^ ((8 : ℝ) / 3) / L ^ 2) := by ring
      _ ≤ (sigma0 + 1) * (50 * C_H) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
          have h32 : (sigma0 + 1) * (32 * C_H) * S_A0 ≤ (sigma0 + 1) * (50 * C_H) * S_A0 := by
            have hnn' : 0 ≤ (sigma0 + 1) * C_H * S_A0 := by
              have := sigma0_pos; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              positivity
            linarith [show (sigma0 + 1) * (32 * C_H) * S_A0 = 32 * ((sigma0 + 1) * C_H * S_A0) by ring,
              show (sigma0 + 1) * (50 * C_H) * S_A0 = 50 * ((sigma0 + 1) * C_H * S_A0) by ring]
          exact mul_le_mul h32 (le_trans hL143 hL3_le) (by positivity)
            (by have := sigma0_pos; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity)
  have hcor_le_all : ∑ ij ∈ Grid_cor, TileSum ij ≤
      ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
    have h1τ : 1 / τ ≤ 1 / τ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hτ0)
      (by rw [sq]; exact mul_le_of_le_one_right hτ0.le (by linarith))
    have h1 : (sigma0 + 1) * (100 * (B_tot + 1) / τ) + 3 * C_surv / τ ≤
        (sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ := by
      have hnn : 0 ≤ (sigma0 + 1) * (100 * (B_tot + 1)) := by have := sigma0_pos; positivity
      have hmul := mul_le_mul_of_nonneg_left h1τ hnn
      linarith [show (sigma0 + 1) * (100 * (B_tot + 1) / τ) = (sigma0 + 1) * (100 * (B_tot + 1)) * (1 / τ) by ring,
        show (sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) = (sigma0 + 1) * (100 * (B_tot + 1)) * (1 / τ ^ 2) by ring]
    exact le_trans hcor_sum.2 (mul_le_mul (mul_le_mul_of_nonneg_right h1 hSA0_nn) hL3_le (by positivity)
      (by have := sigma0_pos; positivity))
  have hSA0_le : S_A0 ≤ S_A0 + 1 := by linarith
  have hcomb_S : ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) * S_A0 +
      ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) * S_A0 +
      (sigma0 + 1) * (50 * C_H) * S_A0 ≤
      ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) + 50 * C_surv / τ) * (S_A0 + 1) := by
    have h1 : (sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ +
        ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) + (sigma0 + 1) * (50 * C_H) ≤
        (sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) + 50 * C_surv / τ := by
      have hnn1 : 0 ≤ (sigma0 + 1) * ((B_tot + 1) / τ ^ 2) := by have := sigma0_pos; positivity
      have hnn2 : 0 ≤ (sigma0 + 1) * (C_sbd / τ ^ 2) := by have := sigma0_pos; positivity
      have hnn3 : 0 ≤ C_surv / τ := by positivity
      have hdiff : ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) + 50 * C_surv / τ) -
          ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ +
            ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) + (sigma0 + 1) * (50 * C_H)) =
          9900 * ((sigma0 + 1) * ((B_tot + 1) / τ ^ 2)) + 10000 * ((sigma0 + 1) * (C_sbd / τ ^ 2)) + 7 * (C_surv / τ) := by ring
      linarith
    have h2 := mul_le_mul h1 hSA0_le hSA0_nn (by
      have := sigma0_pos; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity)
    linarith
  have hmul_S := mul_le_mul_of_nonneg_right hcomb_S (show 0 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 by positivity)
  linarith

end

end HeathBrown2001
