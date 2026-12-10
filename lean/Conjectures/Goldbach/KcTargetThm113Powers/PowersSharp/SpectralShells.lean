import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.ScaleInterpolation
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.MarkedEndpoints

open Finset KcThm26 KcThm26.MinRed
noncomputable section
namespace GoldbachPowers113.Endpoint

theorem dyadic_root_bounds {L ι θ₂ : ℝ} {D Y J k R : ℕ}
    (hL : 1 < L) (hγ : 0 < θ₂+ι) (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y)
    (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R)
    (hD_hi : D ≤ (4 * Y)^(2*J)) (hJ_le : (J:ℝ) ≤ L^ι)
    (hlog4Y : Real.log ((4*Y:ℕ):ℝ) ≤ 3*(k:ℝ)*L^θ₂)
    (h2R_gt : L^(θ₂+ι) < 2*(R:ℝ)) :
    let θ := 1/(2*(R:ℝ))
    ((D:ℝ)*Y)^θ ≤ Real.exp (9*(k:ℝ)) ∧ Real.log L*θ ≤ (θ₂+ι)⁻¹ := by
  intro θ
  have h2R_pos : 0 < 2*(R:ℝ) := by positivity
  have hLpos : 0 < L := by linarith
  have hDY_rpow : ((D : ℝ) * (Y : ℝ)) ^ θ ≤ Real.exp (9 * (k : ℝ)) := by
    have hDY_le : D * Y ≤ (4 * Y) ^ (2 * J + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hD_hi (by omega : Y ≤ 4 * Y)
    have hlogDY : Real.log ((D : ℝ) * (Y : ℝ)) ≤ 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have h1 : Real.log ((D : ℝ) * (Y : ℝ)) ≤ ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := by
        calc Real.log ((D : ℝ) * (Y : ℝ))
            ≤ Real.log (((4 * Y : ℕ) : ℝ) ^ (2 * J + 1)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hDY_le)
          _ = ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := Real.log_pow _ _
      have h2J1 : ((2 * J + 1 : ℕ) : ℝ) ≤ 3 * L ^ ι := by
        push_cast
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        linarith only [hJ_le, hJ1r]
      have h2 : ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul h2J1 hlog4Y (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
      have h3 : (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
        rw [Real.rpow_add hLpos]; ring
      linarith only [h1, h2, h3]
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    dsimp only [θ]
    rw [mul_one_div, div_le_iff₀ h2R_pos]
    have hk0 : (0 : ℝ) ≤ 9 * (k : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h2R_gt.le hk0
    linarith only [hlogDY, this]
  refine ⟨hDY_rpow,?_⟩
  dsimp only [θ]
  rw [mul_one_div,div_le_iff₀ h2R_pos]
  calc Real.log L ≤ L^(θ₂+ι)/(θ₂+ι) := Real.log_le_rpow_div hLpos.le hγ
    _ ≤ _ := by rw [div_eq_inv_mul]; gcongr

theorem normalized_trace {X F K K' R : ℝ} (hX : 0 < X) (T A : ℂ) (L : ℝ)
    (htrans : ‖T/(X:ℂ)-A‖ ≤ K*L^(-(2*R)*F))
    (havg : ‖A‖ ≤ 15*(K'*L^(-(2*R)*F))) :
    ‖T‖ ≤ (K+15*K')*X*L^(-(2*R)*F) := by
  have h := (norm_add_le (T/(X:ℂ)-A) A).trans (add_le_add htrans havg)
  rw [sub_add_cancel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX] at h
  have h' := (div_le_iff₀ hX).mp h
  exact h'.trans_eq (by ring)

theorem shellMass_sum_root {L d : ℝ} {N k m Y R : ℕ} {lam : ℕ → ℝ} (J : Finset ℕ)
    (hL : 0 < L) (hsize : (J.card:ℝ) ≤ L) (hlog : Real.log L*(1/(2*(R:ℝ))) ≤ d)
    (hY : 0 < Y) (hV : 0 < Vmass N k lam) (hR : 1 ≤ R)
    (hd : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j)) :
    (∑ j ∈ J, (shellMass N k m lam Y j)^(1-1/(2*(R:ℝ)))) ≤ 6 * Real.exp d := by
  apply (holder_shellMass J hY hV hR hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc (J.card:ℝ) ^ (1/(2*(R:ℝ))) ≤ L ^ (1/(2*(R:ℝ))) :=
         Real.rpow_le_rpow (by positivity) hsize (by positivity)
       _ ≤ _ := by rw [Real.rpow_def_of_pos hL]; exact Real.exp_le_exp.mpr hlog

end GoldbachPowers113.Endpoint
