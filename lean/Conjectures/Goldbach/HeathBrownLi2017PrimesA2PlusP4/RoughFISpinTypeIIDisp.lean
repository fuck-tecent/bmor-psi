import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIDispCross
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTypeII

/-!
# Type II Dispersion Reduction to Weighted Model + Fixed-`z` Jacobi Cancellation

Proves:
1. `posOffdiagBoundTerm_instantiated_bound`: instantiates `posOffdiagBoundTerm` at
   `ε = δ / 200`, `z₀ = ⌊(log X)^30⌋₊`, `H = ⌊X^(δ/100)⌋₊`, `Q₀ = ⌊X^(δ/10)⌋₊` for all
   `M ≤ ⌊X^(1/2 - δ)⌋₊`.
2. `typeII_box_of_weighted_jacobi_and_model`: reduces `TypeIIBoxCancellationProp` to
   `WeightedModelApproxProp` and `WeightedFixedZJacobiProp`.
-/

open scoped BigOperators Classical
open Filter MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section PosOffdiagAndTypeIIReduction

/-- Instantiated upper bound on `posOffdiagBoundTerm` for ALL `M ≤ ⌊X^(1/2 - δ)⌋₊` and any
`δ ∈ (0, 1/1000]`. -/
lemma posOffdiagBoundTerm_instantiated_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let ε := δ / 200
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
      let Q₀ := Nat.floor ((X : ℝ) ^ (δ / 10))
      ∀ M : ℕ, 1 ≤ M → M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        posOffdiagBoundTerm ε X z₀ H M k Q₀ ≤
          12 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 := by
  obtain ⟨X_E, hXE_100, hXE⟩ := typeII_E_and_z0_pow_bounds
  obtain ⟨X_a, hXa_100, hXa⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 100000 30 (show 0 < δ / 200 by positivity)
  obtain ⟨X_b, hXb_100, hXb⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 1 30 (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨X_c, hXc_100, hXc⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 100000 6 (show 0 < δ / 1000 by positivity)
  obtain ⟨X_d, hXd_100, hXd⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 100000 20 (show (0 : ℝ) < 1 / 5 by norm_num)
  refine ⟨max X_E (max X_a (max X_b (max X_c X_d))), le_trans hXE_100 (le_max_left _ _), fun X hX => ?_⟩
  have hX_E : X_E ≤ X := le_trans (le_max_left _ _) hX
  have hX_a : X_a ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX_b : X_b ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hX_c : X_c ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)))
  have hX_d : X_d ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)))
  have hX100 : 100000 ≤ X := le_trans hXE_100 hX_E
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  obtain ⟨hz₀_ge3, _, hsqrt_z0, hz₀_half, hz₀_le, hz₀_2k, hE_le⟩ := hXE X hX_E
  dsimp only
  intro M hM1 hM_hi
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
  set Q₀ := Nat.floor ((X : ℝ) ^ (δ / 10))
  have hlog30 : 100000 * (Real.log (X : ℝ) + 1) ^ 30 ≤ (X : ℝ) ^ (δ / 200) := hXa X hX_a
  have hlog20 : 100000 * (Real.log (X : ℝ) + 1) ^ 20 ≤ (X : ℝ) ^ (δ / 200) := by
    have hp : (Real.log (X : ℝ) + 1) ^ 20 ≤ (Real.log (X : ℝ) + 1) ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hlog6 : 100 * (Real.log (X : ℝ) + 1) ^ 6 ≤ (X : ℝ) ^ (δ / 1000) := by
    have hc := hXc X hX_c; have hp : 0 ≤ (Real.log (X : ℝ) + 1) ^ 6 := by positivity
    linarith
  have hz₀_le_X : (z₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have hb := hXb X hX_b
    have h1 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ) + 1) ^ 30 := pow_le_pow_left₀ hlogX_nn (by linarith) 30
    linarith
  have hbig_δ : (100000 : ℝ) ≤ (X : ℝ) ^ (δ / 200) := by
    have hp1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 30 := one_le_pow₀ (by linarith)
    linarith only [hlog30, hp1]
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ (δ / 100) := Nat.floor_le (by positivity)
  have hH_ge : (X : ℝ) ^ (δ / 100) / 2 ≤ (H : ℝ) := by
    have h1 : (X : ℝ) ^ (δ / 100) - 1 < (H : ℝ) := by have := Nat.lt_floor_add_one ((X : ℝ) ^ (δ / 100)); linarith
    have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 100) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hQ₀_le : (Q₀ : ℝ) ≤ (X : ℝ) ^ (δ / 10) := Nat.floor_le (by positivity)
  have hQ₀_ge : (X : ℝ) ^ (δ / 10) / 2 ≤ (Q₀ : ℝ) := by
    have h1 : (X : ℝ) ^ (δ / 10) - 1 < (Q₀ : ℝ) := by have := Nat.lt_floor_add_one ((X : ℝ) ^ (δ / 10)); linarith
    have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 10) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hQ₀_le_X : Q₀ ≤ X := by
    have h1 : (Q₀ : ℝ) ≤ (X : ℝ) := hQ₀_le.trans ((Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith : δ / 10 ≤ 1)).trans (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := le_trans (by exact_mod_cast hM_hi) (Nat.floor_le (by positivity))
  have hQ4_le_X : 4 * M ≤ X := by
    have h1 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      have h2 := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have h3 : ((4 * M : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc ((4 * M : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by push_cast; linarith
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact_mod_cast h3
  have hL2 := offdiagL2Term_bound_of_atomic hδ hδ_le hX100 hz₀_le_X hz₀_2k hE_le
    hQ₀_le hQ₀_ge hQ₀_le_X hM_le hQ4_le_X hlog6
  have hpA := offdiagBound_t1245_of_atomic hδ hδ_le hX100 hsqrt_z0 hz₀_half hH_le hH_ge hM_le hQ4_le_X hlog30
  have hpB := offdiagBound_t3_of_atomic hδ hδ_le hX100 hz₀_ge3 hz₀_le_X hz₀_2k hE_le hQ₀_le hQ₀_ge hM_le (by omega) hlog20
  have hpC := offdiagBound_t6_of_atomic hδ hδ_le hX100 hH_le hQ4_le_X hL2 hlog20
  -- Extra term `T7 = M * H^2 * (log(4M) + 1)^3 * W * (W / z₀ + 1)`
  set W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hHW_le : (H : ℝ) * (W : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := boxP2_le_rpow_quarter hX100
    have hH_pos : (0 : ℝ) < (H : ℝ) := by
      have hpos : (0 : ℝ) < (X : ℝ) ^ (δ / 100) / 2 := by positivity
      linarith only [hH_ge, hpos]
    have hdiv_le : (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ hH_pos]; exact_mod_cast (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hW_cast : (W : ℝ) = (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) + 1 := by dsimp only [W]; push_cast; ring
    have hH_lt : (H : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (X : ℝ) ^ (δ / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ, hδ_le])
      linarith only [hH_le, h1, Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 4)]
    calc (H : ℝ) * (W : ℝ) = (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) + (H : ℝ) := by rw [hW_cast]; ring
      _ ≤ (H : ℝ) * ((boxP2 X : ℝ) / (H : ℝ)) + (H : ℝ) := by linarith only [mul_le_mul_of_nonneg_left hdiv_le hH_pos.le]
      _ = (boxP2 X : ℝ) + (H : ℝ) := by field_simp [hH_pos.ne']
      _ ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [hP2_le, hH_lt]
  have hT7 : (M : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) ≤
      2 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
    have hlog4 : Real.log ((4 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
      have h1 := log_natCast_add_one_le (by omega : 1 ≤ X) hQ4_le_X; linarith only [h1, hlogX_ge10]
    have hlog4_3 : (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 3 ≤ 8 * (Real.log (X : ℝ)) ^ 3 := by
      calc _ ≤ (2 * Real.log (X : ℝ)) ^ 3 := pow_le_pow_left₀ (log_natCast_add_one_nonneg _) hlog4 3
        _ = 8 * (Real.log (X : ℝ)) ^ 3 := by ring
    have hH2W : (H : ℝ) ^ 2 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) ≤
        18 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 30 + 3 * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100) := by
      have hid : (H : ℝ) ^ 2 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) =
          ((H : ℝ) * (W : ℝ)) ^ 2 / (z₀ : ℝ) + ((H : ℝ) * (W : ℝ)) * (H : ℝ) := by ring
      rw [hid]
      have h1 : ((H : ℝ) * (W : ℝ)) ^ 2 / (z₀ : ℝ) ≤ 18 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 30 := by
        have hsq : ((H : ℝ) * (W : ℝ)) ^ 2 ≤ 9 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
          calc ((H : ℝ) * (W : ℝ)) ^ 2 ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hHW_le 2
            _ = 9 * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
            _ = 9 * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        calc _ ≤ (9 * (X : ℝ) ^ ((1 : ℝ) / 2)) / ((Real.log (X : ℝ)) ^ 30 / 2) :=
              div_le_div₀ (by positivity) hsq (by positivity) hz₀_half
          _ = 18 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 30 := by ring
      have h2 : ((H : ℝ) * (W : ℝ)) * (H : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100) := by
        calc _ ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 4)) * (X : ℝ) ^ (δ / 100) := mul_le_mul hHW_le hH_le (Nat.cast_nonneg _) (by positivity)
          _ = 3 * ((X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ (δ / 100)) := by ring
          _ = 3 * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100) := by rw [← Real.rpow_add hX_pos]
      linarith only [h1, h2]
    have hpart1 : 8 * (Real.log (X : ℝ)) ^ 3 * (18 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 30) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 := by
      have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge10]
      have h144 : (144 : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 := by
        calc (144 : ℝ) ≤ (10 : ℝ) ^ 14 := by norm_num
          _ ≤ (Real.log (X : ℝ)) ^ 14 := pow_le_pow_left₀ (by norm_num) hlogX_ge10 14
      have heq : 8 * (Real.log (X : ℝ)) ^ 3 * (18 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 30) =
          (144 / (Real.log (X : ℝ)) ^ 14) * ((X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
        field_simp [hlog_pos.ne']; ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h144) (by positivity)).trans_eq (one_mul _)
    have hpart2 : 8 * (Real.log (X : ℝ)) ^ 3 * (3 * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100)) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 := by
      have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge10]
      rw [le_div_iff₀ (by positivity)]
      have hd := hXd X hX_d
      have hlog16 : 24 * (Real.log (X : ℝ)) ^ 16 ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
        have hp : (Real.log (X : ℝ)) ^ 16 ≤ (Real.log (X : ℝ) + 1) ^ 20 :=
          (pow_le_pow_left₀ hlogX_nn (by linarith only [hlogX_ge10]) 16).trans
            (pow_le_pow_right₀ (by linarith only [hlogX_ge10]) (by norm_num))
        have hnn : 0 ≤ (Real.log (X : ℝ) + 1) ^ 20 := by positivity
        linarith only [hd, hp, hnn]
      calc 8 * (Real.log (X : ℝ)) ^ 3 * (3 * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100)) * (Real.log (X : ℝ)) ^ 13
          = (24 * (Real.log (X : ℝ)) ^ 16) * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100) := by ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100) := mul_le_mul_of_nonneg_right hlog16 (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 5 + ((1 : ℝ) / 4 + δ / 100)) := by rw [← Real.rpow_add hX_pos]
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ, hδ_le])
    calc (M : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)
        = (M : ℝ) * ((Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 3 * ((H : ℝ) ^ 2 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1))) := by ring
      _ ≤ (M : ℝ) * ((8 * (Real.log (X : ℝ)) ^ 3) *
            (18 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 30 + 3 * (X : ℝ) ^ ((1 : ℝ) / 4 + δ / 100))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlog4_3 hH2W (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (M : ℝ) * (2 * ((X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); linarith only [hpart1, hpart2]
      _ = _ := by ring
  unfold posOffdiagBoundTerm offdiagBoundTerm
  dsimp only at hpA hpB hpC hT7 ⊢
  have hrew : 12 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 =
      12 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by ring
  linarith only [hpA, hpB, hpC, hT7, hrew]

private noncomputable def cBigConst : ℝ :=
  ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 10000 + (100000000000000000000 : ℝ)

private lemma cBigConst_pos : (0 : ℝ) < cBigConst := by
  unfold cBigConst; positivity

private lemma cBigConst_ge_1e20 : (100000000000000000000 : ℝ) ≤ cBigConst := by
  unfold cBigConst
  exact le_add_of_nonneg_left (by positivity)

private lemma two_rpow_201_lt_cBigConst : (2 : ℝ) ^ (201 : ℝ) < cBigConst := by
  have hle : (2 : ℝ) ^ (201 : ℝ) ≤ (2 : ℝ) ^ (300 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (200 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (300 : ℝ) := by positivity
  have h3 : (2 : ℝ) ^ (300 : ℝ) ≤ ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 10000 := by
    calc (2 : ℝ) ^ (300 : ℝ) = (2 : ℝ) ^ (300 : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 10000 :=
          mul_le_mul (le_add_of_nonneg_left h1) (by norm_num) zero_le_one (add_nonneg h1 h2)
  unfold cBigConst
  exact lt_add_of_le_of_pos (hle.trans h3) (by norm_num)

private lemma step1_const_le_cBigConst :
    (1 : ℝ) ^ 2 * (((2 ^ 200 : ℕ) : ℝ) + ((2 ^ 300 : ℕ) : ℝ)) * 4 * 4 ≤ cBigConst := by
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 200,
    ← Real.rpow_natCast (2 : ℝ) 300]
  have h200 : ((200 : ℕ) : ℝ) = (200 : ℝ) := by norm_num
  have h300 : ((300 : ℕ) : ℝ) = (300 : ℝ) := by norm_num
  rw [h200, h300]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ) := by positivity
  have h1 : (1 : ℝ) ^ 2 * ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 4 * 4 =
      ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 16 := by ring
  have h2 : ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 16 ≤
      ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 10000 := mul_le_mul_of_nonneg_left (by norm_num) hnn
  unfold cBigConst
  exact h1.le.trans (h2.trans (le_add_of_nonneg_right (by norm_num)))

private lemma diag_const_le_cBigConst :
    (1 : ℝ) ^ 2 * ((2 ^ 300 : ℕ) : ℝ) * 1000 ≤ cBigConst := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 300]
  have h300 : ((300 : ℕ) : ℝ) = (300 : ℝ) := by norm_num
  rw [h300]
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (200 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (300 : ℝ) := by positivity
  have h3 : (1 : ℝ) ^ 2 * (2 : ℝ) ^ (300 : ℝ) * 1000 = (2 : ℝ) ^ (300 : ℝ) * 1000 := by ring
  have h4 : (2 : ℝ) ^ (300 : ℝ) * 1000 ≤ ((2 : ℝ) ^ (200 : ℝ) + (2 : ℝ) ^ (300 : ℝ)) * 10000 :=
    mul_le_mul (le_add_of_nonneg_left h1) (by norm_num) (by norm_num) (add_nonneg h1 h2)
  unfold cBigConst
  exact h3.le.trans (h4.trans (le_add_of_nonneg_right (by norm_num)))

private lemma lt_floor_rpow_201 {X : ℕ} (hX_pos : (0 : ℝ) < (X : ℝ))
    (hX_big : cBigConst ≤ (X : ℝ) ^ ((1 : ℝ) / 200)) :
    X < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))) ^ 201 := by
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hz1_half : (X : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ (z₁ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 200))
    have hge := cBigConst_ge_1e20
    linarith only [hfl, hX_big, hge]
  have h2_201 : (2 : ℝ) ^ (201 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 200) :=
    lt_of_lt_of_le two_rpow_201_lt_cBigConst hX_big
  have hpowR : (X : ℝ) < (z₁ : ℝ) ^ (201 : ℝ) := by
    have h201 : ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) =
        ((X : ℝ) ^ ((1 : ℝ) / 200) / (2 : ℝ) ^ (201 : ℝ)) * (X : ℝ) := by
      calc ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ)
          = ((X : ℝ) ^ ((1 : ℝ) / 200)) ^ (201 : ℝ) / (2 : ℝ) ^ (201 : ℝ) :=
            Real.div_rpow (by positivity) (by norm_num) _
        _ = (X : ℝ) ^ (((1 : ℝ) / 200) * (201 : ℝ)) / (2 : ℝ) ^ (201 : ℝ) := by
            rw [← Real.rpow_mul hX_pos.le]
        _ = (X : ℝ) ^ ((1 : ℝ) / 200 + 1) / (2 : ℝ) ^ (201 : ℝ) := by congr 2; norm_num
        _ = ((X : ℝ) ^ ((1 : ℝ) / 200) * (X : ℝ)) / (2 : ℝ) ^ (201 : ℝ) := by
            rw [Real.rpow_add_one hX_pos.ne']
        _ = ((X : ℝ) ^ ((1 : ℝ) / 200) / (2 : ℝ) ^ (201 : ℝ)) * (X : ℝ) := by ring
    have hgt1 : 1 < (X : ℝ) ^ ((1 : ℝ) / 200) / (2 : ℝ) ^ (201 : ℝ) :=
      (one_lt_div (by positivity)).mpr h2_201
    calc (X : ℝ) < ((X : ℝ) ^ ((1 : ℝ) / 200) / (2 : ℝ) ^ (201 : ℝ)) * (X : ℝ) := lt_mul_of_one_lt_left hX_pos hgt1
      _ = ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) := h201.symm
      _ ≤ (z₁ : ℝ) ^ (201 : ℝ) := Real.rpow_le_rpow (by positivity) hz1_half (by norm_num)
  rw [show (201 : ℝ) = ((201 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow] at hpowR
  exact Nat.cast_lt.mp hpowR

set_option maxHeartbeats 800000 in
/-- **Master Dispersion Reduction for `TypeIIBoxCancellationProp`**:
combines `boxRoughCount_bilinear_sub_gaussPos_le`, Cauchy–Schwarz on `S_α - E_α`,
`gaussPos_diag_sum_le`, `offdiag_pos_mainTerm_error_bound`, `dispModelEAlpha_sq_sum_sub_main_le`,
`dispModelEAlpha_cross_sum_sub_main_le`, `offdiag_canonical_sub_dispMainTermAlpha_le`,
`WeightedModelApproxProp`, and `WeightedFixedZJacobiProp` to prove `TypeIIBoxCancellationProp`. -/
theorem typeII_box_of_weighted_jacobi_and_model
    (hModel : WeightedModelApproxProp)
    (hJac : WeightedFixedZJacobiProp) :
    TypeIIBoxCancellationProp := by
  intro δ hδ hδ_le
  obtain ⟨X_M, hXM_100, hM_approx⟩ := hModel δ hδ hδ_le
  obtain ⟨X_J, hXJ_100, hJ_cancel⟩ := hJac δ hδ hδ_le
  obtain ⟨C_off, hCoff_pos, hoff_err⟩ := offdiag_pos_mainTerm_error_bound (δ / 200) (by positivity)
  obtain ⟨X_off, hXoff_100, hpos_off⟩ := posOffdiagBoundTerm_instantiated_bound δ hδ hδ_le
  obtain ⟨X_E, hXE_100, hXE⟩ := typeII_E_and_z0_pow_bounds
  obtain ⟨C_g, hCg_pos, hcan_err⟩ := offdiag_canonical_sub_dispMainTermAlpha_le
  have hCbig_pos : 0 < cBigConst := cBigConst_pos
  have hCbig_ge_1e18 : (100000000000000000000 : ℝ) ≤ cBigConst := cBigConst_ge_1e20
  obtain ⟨X_p1, _, hp1⟩ := eventually_mul_log_add_one_pow_le_rpow cBigConst 220 (show 0 < δ / 200 by positivity)
  obtain ⟨X_p2, _, hp2⟩ := eventually_mul_log_add_one_pow_le_rpow cBigConst 220 (show (0 : ℝ) < 1 / 400 by norm_num)
  obtain ⟨R_log, hR_log⟩ := (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1000000 (100000 * (C_off + C_g + cBigConst + 1))))).exists_forall_of_atTop
  set X_R := max 100000 (Nat.ceil R_log)
  set X₀ := max (max (max X_M X_J) (max X_off X_E)) (max (max X_p1 X_p2) X_R)
  refine ⟨X₀, le_trans hXM_100 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun X hX => ?_⟩
  have hX_M : X_M ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hX_J : X_J ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hX_off : X_off ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hX_E : X_E ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hX_p1 : X_p1 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hX_p2 : X_p2 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hX_R : X_R ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX100 : 100000 ≤ X := le_trans hXM_100 hX_M
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_big : max 1000000 (100000 * (C_off + C_g + cBigConst + 1)) ≤ Real.log (X : ℝ) :=
    hR_log (X : ℝ) ((Nat.le_ceil R_log).trans (by exact_mod_cast (le_max_right 100000 _).trans hX_R))
  have hlogX_1e6 : (1000000 : ℝ) ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_big
  have hlogX_C : 100000 * (C_off + C_g + cBigConst + 1) ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_1e6]
  have hP1_pow := hp1 X hX_p1
  have hP2_pow := hp2 X hX_p2
  obtain ⟨hz₀_ge3, hz₀_le_P1, _, hz₀_half, hz₀_le, _, _⟩ := hXE X hX_E
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
  set k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
  set Q₀ := Nat.floor ((X : ℝ) ^ (δ / 10))
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hlog_add_le : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith only [hlogX_1e6]
  have hlog220_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 220 := one_le_pow₀ (by linarith only [hlogX_pos])
  have hX_d200_big : cBigConst ≤ (X : ℝ) ^ (δ / 200) := by
    have hmul : cBigConst * 1 ≤ cBigConst * (Real.log (X : ℝ) + 1) ^ 220 := mul_le_mul_of_nonneg_left hlog220_ge1 hCbig_pos.le
    exact (mul_one cBigConst).symm.le.trans (hmul.trans hP1_pow)
  have hX_d200_1e20 : (100000000000000000000 : ℝ) ≤ (X : ℝ) ^ (δ / 200) := hCbig_ge_1e18.trans hX_d200_big
  have hH_ge1 : 1 ≤ H := Nat.le_floor (by
    have h1 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ / 100 by linarith only [hδ])
    linarith only [h1, hX_d200_1e20])
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ (δ / 100) := Nat.floor_le (by positivity)
  have hH_ge : (X : ℝ) ^ (δ / 100) / 2 ≤ (H : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (δ / 100))
    have h1 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ / 100 by linarith only [hδ])
    linarith only [hfl, h1, hX_d200_1e20]
  have hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1) := by
    have hdiff := boxP2_sub_boxP1_ge_rpow_quarter_div_8 hX100
    have hgap : (32 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 100) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 4 - δ / 100 by linarith only [hδ, hδ_le])
      linarith only [h1, hX_d200_1e20]
    have hmul : 32 * (X : ℝ) ^ (δ / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      calc _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 100) * (X : ℝ) ^ (δ / 100) := mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    exact_mod_cast (show ((4 * H : ℕ) : ℝ) ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) by push_cast; linarith only [hdiff, hmul, hH_le])
  have hG₀_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 28 := Nat.floor_le (by positivity)
  have hG₀_ge : (Real.log (X : ℝ)) ^ 28 / 2 ≤ (G₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ 28)
    have h28 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 28 :=
      (by linarith only [hlogX_1e6] : (2 : ℝ) ≤ Real.log (X : ℝ)).trans
        (le_self_pow₀ (by linarith only [hlogX_1e6]) (by decide : (28 : ℕ) ≠ 0))
    linarith only [hfl, h28]
  have hG₀_ge1 : 1 ≤ G₀ := Nat.le_floor (
    (by linarith only [hlogX_1e6] : (1 : ℝ) ≤ Real.log (X : ℝ)).trans
      (le_self_pow₀ (by linarith only [hlogX_1e6]) (by decide : (28 : ℕ) ≠ 0)))
  have hG₀_lt_z₀ : G₀ < z₀ := by
    have h1 : (Real.log (X : ℝ)) ^ 28 < (Real.log (X : ℝ)) ^ 30 / 2 := by
      have hsq : (2 : ℝ) < (Real.log (X : ℝ)) ^ 2 := by
        have : (1000000 : ℝ) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hlogX_1e6 2
        linarith only [this]
      have hpow : (Real.log (X : ℝ)) ^ 30 = (Real.log (X : ℝ)) ^ 28 * (Real.log (X : ℝ)) ^ 2 := by ring
      have hp28 : 0 < (Real.log (X : ℝ)) ^ 28 := pow_pos hlogX_pos 28
      rw [hpow]; nlinarith only [hsq, hp28]
    exact_mod_cast (show (G₀ : ℝ) < (z₀ : ℝ) by linarith only [hG₀_le, h1, hz₀_half])
  have hQ₀_ge2 : 2 ≤ Q₀ := Nat.le_floor (by
    have h1 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ / 10 by linarith only [hδ])
    linarith only [h1, hX_d200_1e20])
  have hX_400_big : cBigConst ≤ (X : ℝ) ^ ((1 : ℝ) / 400) := by
    have hmul : cBigConst * 1 ≤ cBigConst * (Real.log (X : ℝ) + 1) ^ 220 := mul_le_mul_of_nonneg_left hlog220_ge1 hCbig_pos.le
    exact (mul_one cBigConst).symm.le.trans (hmul.trans hP2_pow)
  have hX_400_1e20 : (100000000000000000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 400) := hCbig_ge_1e18.trans hX_400_big
  have hz₁_ge3 : 3 ≤ z₁ := Nat.le_floor (by
    have h1 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show (1 : ℝ) / 400 ≤ (1 : ℝ) / 200 by norm_num)
    linarith only [h1, hX_400_1e20])
  have hX_lt_z₁ : X < z₁ ^ 201 :=
    lt_floor_rpow_201 hX_pos (hX_400_big.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
  intro M α β hM_lo hM_hi hα_spec hβ hβ_rough
  have hα_bd : ∀ m, |α m| ≤ 1 := typeIIAlphaSpec_abs_le_one hα_spec
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := (by exact_mod_cast hM_hi : (M : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have hM_ge : (X : ℝ) ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (M : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4 + δ))
    have h2 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lo
    have h3 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 4 + δ by linarith only [hδ])
    linarith only [h1, h2, h3, hX_d200_1e20]
  have hM_pos : 1 ≤ M := by
    have h3 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 4 + δ by linarith only [hδ])
    exact Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ (M : ℝ) by push_cast; linarith only [hM_ge, h3, hX_d200_1e20])
  have hM_le_X : M ≤ X :=
    Nat.cast_le.mp (hM_le.trans ((Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ] : (1 : ℝ) / 2 - δ ≤ 1)).trans (by rw [Real.rpow_one])))
  have hz₁_le_M : z₁ ≤ M := by
    have hz1_le : (z₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := Nat.floor_le (by positivity)
    have hgap : 2 * (X : ℝ) ^ ((1 : ℝ) / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) := by
      have h1 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ - (1 : ℝ) / 200) := by
        have h2 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 4 + δ - (1 : ℝ) / 200 by linarith only [hδ])
        linarith only [h2, hX_d200_1e20]
      calc 2 * (X : ℝ) ^ ((1 : ℝ) / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ - (1 : ℝ) / 200) * (X : ℝ) ^ ((1 : ℝ) / 200) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4 + δ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    exact Nat.cast_le.mp (show (z₁ : ℝ) ≤ (M : ℝ) by linarith only [hz1_le, hgap, hM_ge])
  have hQ₀_le_2M : Q₀ ≤ 2 * M := by
    have h1 : (Q₀ : ℝ) ≤ (X : ℝ) ^ (δ / 10) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (δ / 10) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ])
    exact Nat.cast_le.mp (show (Q₀ : ℝ) ≤ ((2 * M : ℕ) : ℝ) by push_cast; linarith only [h1, h2, hM_ge])
  set S_α : GaussianInt → ℝ := fun z => ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussPosWeight X z₀ w z
  set E_α : GaussianInt → ℝ := dispModelEAlpha X z₀ H M G₀ α
  -- Step 1: Bilinear-to-Gaussian error ≤ (1/4) * X^(3/4) / (log X)^6
  have hStep1 : |(∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * (boxRoughCount X z₀ (d * m) : ℝ) else 0) -
      (∑ z ∈ zBox X M, β z.norm.natAbs * S_α z)| ≤
      ((1 : ℝ) / 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
    have hb := boxRoughCount_bilinear_sub_gaussPos_le hX100 hz₀_ge3 hM_pos zero_le_one α β hα_bd hβ
      (typeIIAlphaSpec_card_div_le hα_spec hz₁_le_M hz₁_ge3 hX_lt_z₁)
      (typeIIAlphaSpec_card_gauss_le hα_spec hz₁_le_M hz₁_ge3 hX_lt_z₁)
    refine hb.trans ?_
    have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := boxK_le_rpow_half hX100
    have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := boxP2_le_rpow_quarter hX100
    have hKP2 : (boxK X : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      calc _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul hK_le hP2_le (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hC4 : (1 : ℝ) ^ 2 * (((2 ^ 200 : ℕ) : ℝ) + ((2 ^ 300 : ℕ) : ℝ)) * 4 * 4 ≤ (Real.log (X : ℝ)) ^ 24 := by
      have h2 : cBigConst ≤ Real.log (X : ℝ) := by
        have hnn : 0 ≤ C_off + C_g := by positivity
        linarith only [hlogX_C, hnn, hCbig_pos]
      exact (step1_const_le_cBigConst.trans h2).trans (le_self_pow₀ (by linarith only [hlogX_1e6]) (by norm_num : 24 ≠ 0))
    have hstep1_aux : ∀ A : ℝ, 0 ≤ A → (1 : ℝ) ^ 2 * A * 4 * 4 ≤ (Real.log (X : ℝ)) ^ 24 →
        (1 : ℝ) ^ 2 * A * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) ≤
        ((1 : ℝ) / 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := fun A hA_nn hA4 => by
      have h1 : (1 : ℝ) ^ 2 * A * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) ≤
          ((1 : ℝ) ^ 2 * A * 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) := by
        calc _ ≤ (1 : ℝ) ^ 2 * A * (2 * (X : ℝ) ^ ((3 : ℝ) / 4) / ((Real.log (X : ℝ)) ^ 30 / 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (by linarith only [hKP2]) (by positivity) hz₀_half) (by positivity)
          _ = _ := by ring
      refine h1.trans ?_
      have h2 : ((1 : ℝ) ^ 2 * A * 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) ≤
          ((Real.log (X : ℝ)) ^ 24 / (Real.log (X : ℝ)) ^ 24) * ((1 : ℝ) / 4 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)) := by
        have heq : ((1 : ℝ) ^ 2 * A * 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) =
            (((1 : ℝ) ^ 2 * A * 4 * 4) / (Real.log (X : ℝ)) ^ 24) *
            ((1 : ℝ) / 4 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)) := by
          field_simp [hlogX_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA4 (by positivity)) (by positivity)
      rwa [div_self (pow_ne_zero 24 hlogX_pos.ne'), one_mul] at h2
    exact hstep1_aux (((2 ^ 200 : ℕ) : ℝ) + ((2 ^ 300 : ℕ) : ℝ))
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC4
  -- Step 2: Weighted model approximation error ≤ (1/4) * X^(3/4) / (log X)^6
  have hStep2 : |(∑ z ∈ zBox X M, β z.norm.natAbs * E_α z) -
      (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0)| ≤
      ((1 : ℝ) / 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) :=
    hM_approx X hX_M M α β hM_lo hM_hi hα_spec hβ hβ_rough
  -- Step 3: Dispersion L² bound `∑ (S_α - E_α)^2 ≤ (1/36) * M * X^(1/2) / (log X)^12`
  set T_var : ℝ := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 12
  have hTvar_nn : 0 ≤ T_var := by positivity
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := boxP1_ge_rpow_quarter_div_8 hX100
  have hX_div_P1sq : (X : ℝ) / (boxP1 X : ℝ) ^ 2 ≤ 64 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) / 64 ≤ (boxP1 X : ℝ) ^ 2 := by
      calc (X : ℝ) ^ ((1 : ℝ) / 2) / 64 = ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ (2 : ℕ) := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ (boxP1 X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hP1_ge 2
    calc (X : ℝ) / (boxP1 X : ℝ) ^ 2 ≤ (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 64) :=
          div_le_div_of_nonneg_left hX_pos.le (by positivity) hsq
      _ = 64 * ((X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = 64 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
          congr 1
          calc (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 2)
              = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
            _ = (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 2) := (Real.rpow_sub hX_pos _ _).symm
            _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by congr 1; norm_num
  have hinv_P1sq : (1 : ℝ) / (boxP1 X : ℝ) ^ 2 ≤ 64 / (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := div_le_div_of_nonneg_right hX_div_P1sq hX_pos.le
    have hL : (X : ℝ) / (boxP1 X : ℝ) ^ 2 / (X : ℝ) = 1 / (boxP1 X : ℝ) ^ 2 := by field_simp [hX_pos.ne']
    have hR : 64 * (X : ℝ) ^ ((1 : ℝ) / 2) / (X : ℝ) = 64 / (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 2))]; linarith only [hsq]
    rwa [hL, hR] at h1
  set W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hHW2_le : (H : ℝ) * (W : ℝ) ^ 2 ≤ 18 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by
    have hHW_le : (H : ℝ) * (W : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hP2_le := boxP2_le_rpow_quarter hX100
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hdiv_le : (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (H : ℝ) := by
        rw [le_div_iff₀ hH_pos]; exact_mod_cast (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      have hW_cast : (W : ℝ) = (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) + 1 := by dsimp only [W]; push_cast; ring
      have hH_lt : (H : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 100 ≤ (1 : ℝ) / 4 by linarith only [hδ, hδ_le])
        have h2 := Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 4)
        linarith only [hH_le, h1, h2]
      calc (H : ℝ) * (W : ℝ) = (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) + (H : ℝ) := by rw [hW_cast]; ring
        _ ≤ (H : ℝ) * ((boxP2 X : ℝ) / (H : ℝ)) + (H : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hdiv_le hH_pos.le; linarith only [h1]
        _ = (boxP2 X : ℝ) + (H : ℝ) := by field_simp [hH_pos.ne']
        _ ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [hP2_le, hH_lt]
    have hH_ne : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
    calc (H : ℝ) * (W : ℝ) ^ 2 = ((H : ℝ) * (W : ℝ)) ^ 2 / (H : ℝ) := by field_simp [hH_ne]
      _ ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / ((X : ℝ) ^ (δ / 100) / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hHW_le 2) (by positivity) hH_ge
      _ = 18 * (((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) / (X : ℝ) ^ (δ / 100)) := by ring
      _ = 18 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, ← Real.rpow_sub hX_pos]; norm_num
  have hlog2M : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have h2MX : 2 * M ≤ X := by
      have h1 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
        have h2 := Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 2 + δ by linarith only [hδ])
        linarith only [h2, hX_d200_1e20]
      have h2 : ((2 * M : ℕ) : ℝ) ≤ (X : ℝ) := by
        calc ((2 * M : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by push_cast; linarith only [hM_le]
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos, show (1 : ℝ) / 2 + δ + ((1 : ℝ) / 2 - δ) = 1 by ring, Real.rpow_one]
      exact_mod_cast h2
    have h1 := log_natCast_add_one_le (by omega : 1 ≤ X) h2MX; linarith only [h1, hlog_add_le]
  have hlogG₀ : Real.log (G₀ : ℝ) + 1 ≤ 30 * Real.log (X : ℝ) := by
    have h1 : Real.log (G₀ : ℝ) ≤ 28 * Real.log (Real.log (X : ℝ)) := by
      calc Real.log (G₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 28) := Real.log_le_log (by exact_mod_cast hG₀_ge1) hG₀_le
        _ = 28 * Real.log (Real.log (X : ℝ)) := by rw [Real.log_pow]; ring
    have h2 : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := (Real.log_le_sub_one_of_pos hlogX_pos).trans (by linarith only)
    linarith only [h1, h2, hlogX_1e6]
  have hlog220 : ∀ (C : ℝ) (a : ℕ), 0 ≤ C → C ≤ cBigConst → a ≤ 220 →
      C * (Real.log (X : ℝ)) ^ a ≤ (X : ℝ) ^ (δ / 200) := fun C a _ hC ha => by
    calc C * (Real.log (X : ℝ)) ^ a ≤ cBigConst * (Real.log (X : ℝ) + 1) ^ 220 :=
          mul_le_mul hC ((pow_le_pow_left₀ hlogX_pos.le (by linarith only) a).trans
            (pow_le_pow_right₀ (by linarith only [hlogX_pos]) ha)) (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ (δ / 200) := hP1_pow
  have hle_1e100 : ∀ (C : ℝ), C ≤ (100000000000000000000 : ℝ) → C ≤ cBigConst := fun C hC =>
    hC.trans hCbig_ge_1e18
  -- Piece A: `|∑ S_α^2 - dispMainTermAlpha| ≤ (1 / 144) * T_var`
  have hPieceA : |(∑ z ∈ zBox X M, (S_α z) ^ 2) - dispMainTermAlpha X z₀ H M G₀ α| ≤ ((1 : ℝ) / 144) * T_var := by
    have hsq_split : (∑ z ∈ zBox X M, (S_α z) ^ 2) =
        (∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (α w.norm.natAbs) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2) +
        (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (α w₁.norm.natAbs * α w₂.norm.natAbs) * ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) := by
      have h1 : ∀ z ∈ zBox X M, (S_α z) ^ 2 =
          (∑ w ∈ primaryPrimitiveSet M, (α w.norm.natAbs) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2) +
          ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            (α w₁.norm.natAbs * α w₂.norm.natAbs) * (gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) := by
        intro z _; dsimp only [S_α]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
        have hsp := (Finset.sum_filter_add_sum_filter_not (primaryPrimitiveSet M) (fun w₂ => detIm w₁ w₂ = 0)
          (fun w₂ => α w₁.norm.natAbs * gaussPosWeight X z₀ w₁ z * (α w₂.norm.natAbs * gaussPosWeight X z₀ w₂ z))).symm
        rw [hsp]; congr 1
        · have hfilt : (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = 0) = {w₁} := by
            ext w₂; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hw₂, hd⟩ => ((detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₂).mp hd).symm,
                   fun h => h.symm ▸ ⟨hw₁, (detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₁).mpr rfl⟩⟩
          rw [hfilt, Finset.sum_singleton]; ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hA_diag : |∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (α w.norm.natAbs) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2| ≤
        ((1 : ℝ) / 500) * T_var := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hd := gaussPos_diag_sum_le hX100 hz₀_ge3 hM_pos zero_le_one (fun w => α w.norm.natAbs)
        (fun w => hα_bd _) (typeIIAlphaSpec_card_gauss_le hα_spec hz₁_le_M hz₁_ge3 hX_lt_z₁)
      have hMT : boxRoughMainTerm X z₀ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
        unfold boxRoughMainTerm
        have hR : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by
          have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := fun p hp => by
            unfold boxRoughs at hp; have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX100).1; omega, hI.2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
        calc (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul (boxK_le_rpow_half hX100) (hR.trans (boxP2_le_rpow_quarter hX100)) (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
      refine (hd.trans (mul_le_mul_of_nonneg_left hMT (by positivity))).trans ?_
      have hdiag_aux : ∀ B : ℝ, 0 ≤ B → (1 : ℝ) ^ 2 * B * 1000 ≤ cBigConst →
          (1 : ℝ) ^ 2 * B * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ ((1 : ℝ) / 500) * T_var := fun B hB_nn hB_le => by
        have hbd : (1 : ℝ) ^ 2 * B * (1000 : ℝ) * (Real.log (X : ℝ)) ^ 12 ≤ (X : ℝ) ^ δ := by
          have h1 := hlog220 ((1 : ℝ) ^ 2 * B * 1000) 12 (by positivity) hB_le (by norm_num)
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ]))
        dsimp only [T_var]
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        calc (1 : ℝ) ^ 2 * B * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 12
            = ((1 : ℝ) ^ 2 * B * 1000 * (Real.log (X : ℝ)) ^ 12) * ((1 : ℝ) / 1000 * (X : ℝ) ^ ((3 : ℝ) / 4)) := by ring
          _ ≤ (X : ℝ) ^ δ * ((1 : ℝ) / 1000 * (X : ℝ) ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_right hbd (by positivity)
          _ = (1 : ℝ) / 500 * (((X : ℝ) ^ ((1 : ℝ) / 4 + δ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
              have : (X : ℝ) ^ δ * (X : ℝ) ^ ((3 : ℝ) / 4) = (X : ℝ) ^ ((1 : ℝ) / 4 + δ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
              linarith only [this]
          _ ≤ (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ge (by positivity)) (by norm_num)
          _ = _ := by ring
      exact hdiag_aux ((2 ^ 300 : ℕ) : ℝ) (Nat.cast_nonneg _) diag_const_le_cBigConst
    have hA_off : |(∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (α w₁.norm.natAbs * α w₂.norm.natAbs) * ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
        (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (α w₁.norm.natAbs * α w₂.norm.natAbs) * canonicalPairMainTerm X z₀ H w₁ w₂)| ≤
        ((1 : ℝ) / 500) * T_var := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      have hα_prod : ∀ w₁ w₂ : GaussianInt, |α w₁.norm.natAbs * α w₂.norm.natAbs| ≤ 1 := fun w₁ w₂ => by
        rw [abs_mul]; exact (mul_le_mul (hα_bd _) (hα_bd _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have h1 : _ ≤ C_off * posOffdiagBoundTerm (δ / 200) X z₀ H M k Q₀ :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ _ => by
            rw [abs_mul]; exact (mul_le_mul (hα_prod w₁ w₂) le_rfl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))).trans
          (hoff_err X z₀ H M k Q₀ hX100 hz₀_ge3 hz₀_le_P1 hH_ge1 hH4 hM_pos hQ₀_ge2 hQ₀_le_2M)
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hpos_off X hX_off M hM_pos hM_hi) hCoff_pos.le
      refine h2.trans ?_
      have hrew : C_off * (12 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) =
          (12 * C_off / Real.log (X : ℝ)) * T_var := by
        dsimp only [T_var]; field_simp [hlogX_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlogX_pos).mpr (by linarith only [hlogX_C, hCoff_pos, hCg_pos, hCbig_pos])) hTvar_nn
    have hA_can : |(∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (α w₁.norm.natAbs * α w₂.norm.natAbs) * canonicalPairMainTerm X z₀ H w₁ w₂) -
        dispMainTermAlpha X z₀ H M G₀ α| ≤ ((1 : ℝ) / 500) * T_var := by
      have hcan := hcan_err (X := X) (z₀ := z₀) (H := H) (M := M) (G₀ := G₀) (α := α)
        (B_J := (M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 16))
        hX100 hH_ge1 hH4 hM_pos hG₀_ge1 hα_bd (by positivity)
        (fun g hg z hz1 hz2 => hJ_cancel X hX_J M α hM_lo hM_hi hα_spec g hg z hz1 hz2)
      dsimp only at hcan
      refine hcan.trans ?_
      have hc1 : 4 * C_g * (M : ℝ) * (boxP2 X : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) ≤
          ((1 : ℝ) / 1500) * T_var := by
        have hP2_2 : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          calc (boxP2 X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) (boxP2_le_rpow_quarter hX100) 2
            _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        have hG35 : (Real.log (X : ℝ)) ^ 15 ≤ (G₀ : ℝ) ^ ((3 : ℝ) / 5) := by
          have h1 : ((Real.log (X : ℝ)) ^ 15) ^ (5 : ℕ) ≤ (G₀ : ℝ) ^ (3 : ℕ) := by
            calc ((Real.log (X : ℝ)) ^ 15) ^ (5 : ℕ) = (Real.log (X : ℝ)) ^ 75 := by ring
              _ ≤ ((Real.log (X : ℝ)) ^ 28 / 2) ^ (3 : ℕ) := by
                  have heq : ((Real.log (X : ℝ)) ^ 28 / 2) ^ (3 : ℕ) = (Real.log (X : ℝ)) ^ 75 * ((Real.log (X : ℝ)) ^ 9 / 8) := by ring
                  rw [heq]
                  have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 9 / 8 := by
                    have h9 : (8 : ℝ) ≤ (Real.log (X : ℝ)) ^ 9 :=
                      (by linarith only [hlogX_1e6] : (8 : ℝ) ≤ Real.log (X : ℝ)).trans
                        (le_self_pow₀ (by linarith only [hlogX_1e6]) (by decide : (9 : ℕ) ≠ 0))
                    linarith only [h9]
                  exact le_mul_of_one_le_right (pow_nonneg hlogX_pos.le 75) hge1
              _ ≤ (G₀ : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hG₀_ge 3
          calc (Real.log (X : ℝ)) ^ 15
              = ((Real.log (X : ℝ)) ^ 15) ^ (((5 : ℕ) : ℝ) * ((1 : ℝ) / 5)) := by
                  rw [show ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 by norm_num, Real.rpow_one]
            _ = (((Real.log (X : ℝ)) ^ 15) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
                  rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
            _ ≤ ((G₀ : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
            _ = (G₀ : ℝ) ^ ((3 : ℝ) / 5) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; push_cast; norm_num
        have hlog2_2 : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
          calc _ ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (log_natCast_add_one_nonneg _) hlog2M 2
            _ = _ := by ring
        calc _ ≤ (4 * C_g * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (4 * (Real.log (X : ℝ)) ^ 2)) / (Real.log (X : ℝ)) ^ 15 :=
              div_le_div₀ (by positivity)
                (mul_le_mul (mul_le_mul_of_nonneg_left hP2_2 (by positivity)) hlog2_2 (by positivity) (by positivity))
                (by positivity) hG35
          _ = (16 * C_g / Real.log (X : ℝ)) * T_var := by dsimp only [T_var]; field_simp [hlogX_pos.ne']; ring
          _ ≤ ((1 : ℝ) / 1500) * T_var :=
              mul_le_mul_of_nonneg_right ((div_le_iff₀ hlogX_pos).mpr (by linarith only [hlogX_C, hCoff_pos, hCg_pos, hCbig_pos])) hTvar_nn
      have hc2 : 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 ≤ ((1 : ℝ) / 1500) * T_var := by
        have hlog4 : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
          calc _ ≤ (2 * Real.log (X : ℝ)) ^ 4 := pow_le_pow_left₀ (log_natCast_add_one_nonneg _) hlog2M 4
            _ = _ := by ring
        have hbd := (hlog220 (11520 * 18 * 16 * 1500) 16 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ / 100 by linarith only [hδ]))
        dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        calc 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 * (Real.log (X : ℝ)) ^ 12
            = (11520 * (M : ℝ)) * ((H : ℝ) * (W : ℝ) ^ 2) * ((Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 * (Real.log (X : ℝ)) ^ 12) := by ring
          _ ≤ (11520 * (M : ℝ)) * (18 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (16 * (Real.log (X : ℝ)) ^ 16) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hHW2_le (by positivity))
                (by
                  have h1 := mul_le_mul_of_nonneg_right hlog4 (pow_nonneg hlogX_pos.le 12)
                  have h2 : 16 * (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 12 = 16 * (Real.log (X : ℝ)) ^ 16 := by ring
                  linarith only [h1, h2]) (by positivity) (by positivity)
          _ = ((11520 * 18 * 16 * 1500) * (Real.log (X : ℝ)) ^ 16) * ((1 : ℝ) / 1500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) := by ring
          _ ≤ (X : ℝ) ^ (δ / 100) * ((1 : ℝ) / 1500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) :=
              mul_le_mul_of_nonneg_right hbd (by positivity)
          _ = (1 : ℝ) / 1500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
              have h1 : (X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_add hX_pos]; congr 1; ring
              calc _ = (1 : ℝ) / 1500 * ((M : ℝ) * ((X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100))) := by ring
                _ = _ := by rw [h1]
      have hc3 : 4 * ((X : ℝ) / (M : ℝ)) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          ((M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 16)) ≤ ((1 : ℝ) / 1500) * T_var := by
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        have hG_sq : (Real.log (G₀ : ℝ) + 1) ^ 2 ≤ 900 * (Real.log (X : ℝ)) ^ 2 := by
          calc _ ≤ (30 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (log_natCast_add_one_nonneg _) hlogG₀ 2
            _ = _ := by ring
        have hrew : 4 * ((X : ℝ) / (M : ℝ)) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
            ((M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 16)) =
            4 * (M : ℝ) * ((X : ℝ) / (boxP1 X : ℝ) ^ 2) * ((Real.log (G₀ : ℝ) + 1) ^ 2 / (Real.log (X : ℝ)) ^ 16) := by
          field_simp [hM_ne]
        rw [hrew]
        calc _ ≤ 4 * (M : ℝ) * (64 * (X : ℝ) ^ ((1 : ℝ) / 2)) * ((900 * (Real.log (X : ℝ)) ^ 2) / (Real.log (X : ℝ)) ^ 16) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX_div_P1sq (by positivity))
                (div_le_div_of_nonneg_right hG_sq (by positivity)) (by positivity) (by positivity)
          _ = (230400 / (Real.log (X : ℝ)) ^ 2) * T_var := by dsimp only [T_var]; field_simp [hlogX_pos.ne']; ring
          _ ≤ ((1 : ℝ) / 1500) * T_var := by
              refine mul_le_mul_of_nonneg_right ?_ hTvar_nn
              rw [div_le_iff₀ (by positivity)]
              have hsq : (1000000 : ℝ) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hlogX_1e6 2
              linarith only [hsq]
      linarith only [hc1, hc2, hc3]
    rw [hsq_split]
    set D_a := ∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (α w.norm.natAbs) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2
    set O_a := ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      (α w₁.norm.natAbs * α w₂.norm.natAbs) * ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z
    set C_a := ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      (α w₁.norm.natAbs * α w₂.norm.natAbs) * canonicalPairMainTerm X z₀ H w₁ w₂
    have hid : D_a + O_a - dispMainTermAlpha X z₀ H M G₀ α = D_a + ((O_a - C_a) + (C_a - dispMainTermAlpha X z₀ H M G₀ α)) := by ring
    rw [hid]
    have t1 := abs_add_le D_a ((O_a - C_a) + (C_a - dispMainTermAlpha X z₀ H M G₀ α))
    have t2 := abs_add_le (O_a - C_a) (C_a - dispMainTermAlpha X z₀ H M G₀ α)
    linarith only [t1, t2, hA_diag, hA_off, hA_can, hTvar_nn]
  -- Piece B: `|∑ E_α * S_α - dispMainTermAlpha| ≤ (1 / 144) * T_var`
  have hPieceB : |(∑ z ∈ zBox X M, E_α z * S_α z) - dispMainTermAlpha X z₀ H M G₀ α| ≤ ((1 : ℝ) / 144) * T_var := by
    have hcr := dispModelEAlpha_cross_sum_sub_main_le hX100 hz₀_ge3 hH_ge1 hH4 hM_pos hG₀_ge1 hG₀_lt_z₀ hα_bd
    dsimp only at hcr; refine hcr.trans ?_
    have hb1 : 432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) ≤ ((1 : ℝ) / 500) * T_var := by
      have hKM : (boxK X : ℝ) + (M : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hM2 : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := hM_le.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ]))
        have hK2 := boxK_le_rpow_half hX100
        linarith only [hM2, hK2]
      have hbd := (hlog220 (432 * 2 * 1000) 40 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 4 + δ by linarith only [hδ]))
      dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) * (Real.log (X : ℝ)) ^ 12
          ≤ 432 * (Real.log (X : ℝ)) ^ 28 * (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (X : ℝ)) ^ 12 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hG₀_le (by norm_num)) hKM (by positivity) (by positivity)) (by positivity)
        _ = (432 * 2 * 1000 * (Real.log (X : ℝ)) ^ 40) * ((1 : ℝ) / 1000 * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) * ((1 : ℝ) / 1000 * (X : ℝ) ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (1 : ℝ) / 500 * (((X : ℝ) ^ ((1 : ℝ) / 4 + δ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ge (by positivity)) (by norm_num)
    have hb2 : 23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) ≤
        ((1 : ℝ) / 500) * T_var := by
      have hbd := (hlog220 (23040 * 18 * 60 * 500) 14 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ / 100 by linarith only [hδ]))
      dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) * (Real.log (X : ℝ)) ^ 12
          = (23040 * (M : ℝ)) * ((H : ℝ) * (W : ℝ) ^ 2) *
            ((Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) * (Real.log (X : ℝ)) ^ 12) := by ring
        _ ≤ (23040 * (M : ℝ)) * (18 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (60 * (Real.log (X : ℝ)) ^ 14) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hHW2_le (by positivity)) ?_ (by positivity) (by positivity)
            have h1 := mul_le_mul hlog2M hlogG₀ (log_natCast_add_one_nonneg _) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogX_pos.le 12)
            have h3 : 2 * Real.log (X : ℝ) * (30 * Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ 12 = 60 * (Real.log (X : ℝ)) ^ 14 := by ring
            linarith only [h2, h3]
        _ = (23040 * 18 * 60 * 500 * (Real.log (X : ℝ)) ^ 14) * ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) := by ring
        _ ≤ (X : ℝ) ^ (δ / 100) * ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) :=
            mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
            have h1 : (X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
            calc _ = (1 : ℝ) / 500 * ((M : ℝ) * ((X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100))) := by ring
              _ = _ := by rw [h1]
    have hb3 : 23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 ≤ ((1 : ℝ) / 500) * T_var := by
      have hbd := (hlog220 (23328 * 500) 68 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ - δ / 100 by linarith only [hδ]))
      dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 12
          = 23328 * (M : ℝ) * ((M : ℝ) * (H : ℝ)) * ((G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 12) := by ring
        _ ≤ 23328 * (M : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ (δ / 100)) *
              (((Real.log (X : ℝ)) ^ 28) ^ 2 * (Real.log (X : ℝ)) ^ 12) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hM_le hH_le (Nat.cast_nonneg _) (by positivity)) (by positivity))
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hG₀_le 2) (by positivity)) (by positivity) (by positivity)
        _ = (23328 * 500 * (Real.log (X : ℝ)) ^ 68) * ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ + δ / 100)) := by
            rw [← Real.rpow_add hX_pos]; ring
        _ ≤ (X : ℝ) ^ (δ - δ / 100) * ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ + δ / 100)) :=
            mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
            have h1 : (X : ℝ) ^ (δ - δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ + δ / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
            calc _ = (1 : ℝ) / 500 * ((M : ℝ) * ((X : ℝ) ^ (δ - δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ + δ / 100))) := by ring
              _ = _ := by rw [h1]
    linarith only [hb1, hb2, hb3, hTvar_nn]
  -- Piece C: `|∑ E_α^2 - dispMainTermAlpha| ≤ (1 / 144) * T_var`
  have hPieceC : |(∑ z ∈ zBox X M, (E_α z) ^ 2) - dispMainTermAlpha X z₀ H M G₀ α| ≤ ((1 : ℝ) / 144) * T_var := by
    have hl2 := dispModelEAlpha_sq_sum_sub_main_le (z₀ := z₀) hX100 hH_ge1 hH4 hM_pos hM_le_X hG₀_ge1 hα_bd
    dsimp only at hl2; refine hl2.trans ?_
    have hc1 : 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 ≤ ((1 : ℝ) / 500) * T_var := by
      have hbd := (hlog220 (10368 * 64 * 1000) 68 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 4 + δ by linarith only [hδ]))
      dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 12
          = 10368 * (G₀ : ℝ) ^ 2 * ((X : ℝ) / (boxP1 X : ℝ) ^ 2) * (Real.log (X : ℝ)) ^ 12 := by ring
        _ ≤ 10368 * ((Real.log (X : ℝ)) ^ 28) ^ 2 * (64 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (X : ℝ)) ^ 12 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hG₀_le 2) (by norm_num)) hX_div_P1sq (by positivity) (by positivity)) (by positivity)
        _ = (10368 * 64 * 1000 * (Real.log (X : ℝ)) ^ 68) * ((1 : ℝ) / 1000 * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) * ((1 : ℝ) / 1000 * (X : ℝ) ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (1 : ℝ) / 500 * (((X : ℝ) ^ ((1 : ℝ) / 4 + δ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ge (by positivity)) (by norm_num)
    have hc2 : 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
        ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 ≤ ((1 : ℝ) / 500) * T_var := by
      have hsqrt_XM : Real.sqrt ((X : ℝ) / (M : ℝ)) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        calc (X : ℝ) / (M : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4 + δ) / 2) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hM_ge
          _ = 2 * ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4 + δ)) := by rw [Real.rpow_one]; ring
          _ = 2 * (X : ℝ) ^ ((3 : ℝ) / 4 - δ) := by rw [← Real.rpow_sub hX_pos]; congr 2; ring
          _ ≤ 4 * ((X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
              have h1 : ((3 : ℝ) / 8 - δ / 2) * ((2 : ℕ) : ℝ) = (3 : ℝ) / 4 - δ := by push_cast; ring
              have h2 := Real.rpow_pos_of_pos hX_pos ((3 : ℝ) / 4 - δ)
              rw [h1]; linarith only [h2]
          _ = (2 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2)) ^ 2 := by ring
      have hG6_le : (G₀ : ℝ) ^ 6 ≤ (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2) := by
        have h1 : (G₀ : ℝ) ^ 6 ≤ (Real.log (X : ℝ)) ^ 168 := by
          calc (G₀ : ℝ) ^ 6 ≤ ((Real.log (X : ℝ)) ^ 28) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hG₀_le 6
            _ = _ := by ring
        have h2 := hlog220 1 168 zero_le_one (hle_1e100 _ (by norm_num)) (by norm_num)
        exact (h1.trans (by linarith only [h2])).trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ, hδ_le]))
      have hG4_le : (G₀ : ℝ) ^ 4 ≤ (Real.log (X : ℝ)) ^ 112 := by
        calc (G₀ : ℝ) ^ 4 ≤ ((Real.log (X : ℝ)) ^ 28) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hG₀_le 4
          _ = _ := by ring
      have hbr : (G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6 ≤
          3 * (Real.log (X : ℝ)) ^ 112 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2) := by
        have h1 : (G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) ≤ 2 * (Real.log (X : ℝ)) ^ 112 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2) := by
          calc _ ≤ (Real.log (X : ℝ)) ^ 112 * (2 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2)) :=
                mul_le_mul hG4_le hsqrt_XM (Real.sqrt_nonneg _) (by positivity)
            _ = _ := by ring
        have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 112 := one_le_pow₀ (by linarith only [hlogX_1e6])
        have h3 : (G₀ : ℝ) ^ 6 ≤ (Real.log (X : ℝ)) ^ 112 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2) :=
          hG6_le.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hX_pos _).le h2)
        linarith only [h1, h3]
      have hbd := (hlog220 (200000000 * 64 * 3 * 500) 124 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ (1 : ℝ) / 8 + 3 * δ / 2 - 2 * δ / 100 by linarith only [hδ, hδ_le]))
      dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
            ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 12
          = 200000000 * (M : ℝ) * ((M : ℝ) * (H : ℝ) ^ 2 * (1 / (boxP1 X : ℝ) ^ 2)) *
            ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) * (Real.log (X : ℝ)) ^ 12 := by ring
        _ ≤ 200000000 * (M : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) * ((X : ℝ) ^ (δ / 100)) ^ (2 : ℕ) * (64 / (X : ℝ) ^ ((1 : ℝ) / 2))) *
              (3 * (Real.log (X : ℝ)) ^ 112 * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2)) * (Real.log (X : ℝ)) ^ 12 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) hbr (by positivity) (by positivity)) (by positivity)
            exact mul_le_mul (mul_le_mul hM_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2) (by positivity) (by positivity))
              hinv_P1sq (by positivity) (by positivity)
        _ = (200000000 * 64 * 3 * 500 * (Real.log (X : ℝ)) ^ 124) *
              ((1 : ℝ) / 500 * (M : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ (2 * δ / 100) / (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
            have : (δ / 100) * ((2 : ℕ) : ℝ) = 2 * δ / 100 := by push_cast; ring
            rw [this]; ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 8 + 3 * δ / 2 - 2 * δ / 100) *
              ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 8 - 3 * δ / 2 + 2 * δ / 100)) := by
            have hexp : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ (2 * δ / 100) / (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 8 - δ / 2) =
                (X : ℝ) ^ ((3 : ℝ) / 8 - 3 * δ / 2 + 2 * δ / 100) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
            rw [hexp]; exact mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
            have h1 : (X : ℝ) ^ ((1 : ℝ) / 8 + 3 * δ / 2 - 2 * δ / 100) * (X : ℝ) ^ ((3 : ℝ) / 8 - 3 * δ / 2 + 2 * δ / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
            calc _ = (1 : ℝ) / 500 * ((M : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 8 + 3 * δ / 2 - 2 * δ / 100) * (X : ℝ) ^ ((3 : ℝ) / 8 - 3 * δ / 2 + 2 * δ / 100))) := by ring
              _ = _ := by rw [h1]
    have hc3 : 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) ≤
        ((1 : ℝ) / 500) * T_var := by
      have hbd := (hlog220 (11520 * 18 * 60 * 500) 14 (by positivity) (hle_1e100 _ (by norm_num)) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show δ / 200 ≤ δ / 100 by linarith only [hδ]))
      dsimp only [T_var]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) * (Real.log (X : ℝ)) ^ 12
          = (11520 * (M : ℝ)) * ((H : ℝ) * (W : ℝ) ^ 2) *
            ((Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) * (Real.log (X : ℝ)) ^ 12) := by ring
        _ ≤ (11520 * (M : ℝ)) * (18 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (60 * (Real.log (X : ℝ)) ^ 14) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hHW2_le (by positivity)) ?_ (by positivity) (by positivity)
            have h1 := mul_le_mul hlog2M hlogG₀ (log_natCast_add_one_nonneg _) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogX_pos.le 12)
            have h3 : 2 * Real.log (X : ℝ) * (30 * Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ 12 = 60 * (Real.log (X : ℝ)) ^ 14 := by ring
            linarith only [h2, h3]
        _ = (11520 * 18 * 60 * 500 * (Real.log (X : ℝ)) ^ 14) * ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) := by ring
        _ ≤ (X : ℝ) ^ (δ / 100) * ((1 : ℝ) / 500 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) :=
            mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (1 : ℝ) / 500 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
            have h1 : (X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
            calc _ = (1 : ℝ) / 500 * ((M : ℝ) * ((X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100))) := by ring
              _ = _ := by rw [h1]
    linarith only [hc1, hc2, hc3, hTvar_nn]
  -- Combine Pieces A, B, C into variance bound + Cauchy-Schwarz
  have hVar : (∑ z ∈ zBox X M, (S_α z - E_α z) ^ 2) ≤ ((1 : ℝ) / 36) * T_var := by
    have hexp : (∑ z ∈ zBox X M, (S_α z - E_α z) ^ 2) =
        ((∑ z ∈ zBox X M, (S_α z) ^ 2) - dispMainTermAlpha X z₀ H M G₀ α) -
        2 * ((∑ z ∈ zBox X M, E_α z * S_α z) - dispMainTermAlpha X z₀ H M G₀ α) +
        ((∑ z ∈ zBox X M, (E_α z) ^ 2) - dispMainTermAlpha X z₀ H M G₀ α) := by
      have h1 : ∀ z, (S_α z - E_α z) ^ 2 = (S_α z) ^ 2 - 2 * (E_α z * S_α z) + (E_α z) ^ 2 := fun z => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hexp]
    have ha := (abs_le.mp hPieceA).2; have hb := (abs_le.mp hPieceB).1; have hc := (abs_le.mp hPieceC).2
    linarith only [ha, hb, hc]
  have hStep3 : |∑ z ∈ zBox X M, β z.norm.natAbs * (S_α z - E_α z)| ≤
      ((1 : ℝ) / 2) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
    have hcs_sq : (∑ z ∈ zBox X M, |β z.norm.natAbs * (S_α z - E_α z)|) ^ 2 ≤
        ((zBox X M).card : ℝ) * ∑ z ∈ zBox X M, (S_α z - E_α z) ^ 2 := by
      have h1 : (∑ z ∈ zBox X M, |β z.norm.natAbs * (S_α z - E_α z)|) ≤
          ∑ z ∈ zBox X M, 1 * |S_α z - E_α z| := Finset.sum_le_sum fun z _ => by
        rw [abs_mul, one_mul]; exact (mul_le_mul_of_nonneg_right (hβ _) (abs_nonneg _)).trans_eq (one_mul _)
      calc (∑ z ∈ zBox X M, |β z.norm.natAbs * (S_α z - E_α z)|) ^ 2
          ≤ (∑ z ∈ zBox X M, 1 * |S_α z - E_α z|) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2
        _ ≤ (∑ _z ∈ zBox X M, (1 : ℝ) ^ 2) * (∑ z ∈ zBox X M, |S_α z - E_α z| ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = ((zBox X M).card : ℝ) * ∑ z ∈ zBox X M, (S_α z - E_α z) ^ 2 := by simp [sq_abs]
    have hcardZ : ((zBox X M).card : ℝ) ≤ 9 * ((X : ℝ) / (M : ℝ)) := by
      have h1 : (zBox X M).card ≤ 9 * (X / M) := card_zBox_le (Nat.div_pos hM_le_X hM_pos)
      have h2 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h3 : ((zBox X M).card : ℝ) ≤ 9 * ((X / M : ℕ) : ℝ) := by exact_mod_cast h1
      linarith only [h2, h3]
    have hsq_bd : (∑ z ∈ zBox X M, |β z.norm.natAbs * (S_α z - E_α z)|) ^ 2 ≤
        (((1 : ℝ) / 2) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)) ^ 2 := by
      refine hcs_sq.trans ((mul_le_mul hcardZ hVar (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      dsimp only [T_var]
      have hX32 : (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) = ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ (2 : ℕ) := by
        calc (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)
            = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hX_pos _ _).symm
          _ = (X : ℝ) ^ (((3 : ℝ) / 4) * ((2 : ℕ) : ℝ)) := by congr 1; push_cast; norm_num
          _ = ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) := Real.rpow_mul hX_pos.le _ _
          _ = ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ (2 : ℕ) := Real.rpow_natCast _ _
      calc 9 * ((X : ℝ) / (M : ℝ)) * (1 / 36 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 12))
          = (1 / 4) * (((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) / (Real.log (X : ℝ)) ^ 12) := by
              field_simp [hM_ne, hlogX_pos.ne']; ring
        _ = (1 / 4) * ((((X : ℝ) ^ ((3 : ℝ) / 4)) ^ (2 : ℕ)) / (Real.log (X : ℝ)) ^ 12) := by rw [hX32]
        _ = (1 / 2 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)) ^ 2 := by ring
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq_bd)
  -- Final triangle inequality
  have hmain_id : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m)) else 0) =
      ((∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * (boxRoughCount X z₀ (d * m) : ℝ) else 0) -
       (∑ z ∈ zBox X M, β z.norm.natAbs * S_α z)) +
      (∑ z ∈ zBox X M, β z.norm.natAbs * (S_α z - E_α z)) +
      ((∑ z ∈ zBox X M, β z.norm.natAbs * E_α z) -
       (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0)) := by
    have h1 : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m)) else 0) =
        (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * (boxRoughCount X z₀ (d * m) : ℝ) else 0) -
        (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0) := by
      simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> ring
    have h2 : (∑ z ∈ zBox X M, β z.norm.natAbs * (S_α z - E_α z)) =
        (∑ z ∈ zBox X M, β z.norm.natAbs * S_α z) - (∑ z ∈ zBox X M, β z.norm.natAbs * E_α z) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2]; ring
  rw [hmain_id]
  have t1 := abs_add_le
    (((∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * (boxRoughCount X z₀ (d * m) : ℝ) else 0) -
      (∑ z ∈ zBox X M, β z.norm.natAbs * S_α z)) +
     (∑ z ∈ zBox X M, β z.norm.natAbs * (S_α z - E_α z)))
    ((∑ z ∈ zBox X M, β z.norm.natAbs * E_α z) -
     (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
      if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0))
  have t2 := abs_add_le
    ((∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
        if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * (boxRoughCount X z₀ (d * m) : ℝ) else 0) -
     (∑ z ∈ zBox X M, β z.norm.natAbs * S_α z))
    (∑ z ∈ zBox X M, β z.norm.natAbs * (S_α z - E_α z))
  linarith only [t1, t2, hStep1, hStep2, hStep3]

end PosOffdiagAndTypeIIReduction

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
