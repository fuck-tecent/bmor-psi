import Conjectures.Goldbach.PcFixedShiftApDistribution.Holder

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H k u : ℕ} {U C : ℝ} {m : ℕ → ℕ} {a : ℤ}

theorem seven_bound (s : Scale b X D U) (hc : 0 < C) (he : X = b*b^H) (hk : 175*k ≤ H+1) :
    ((X:ℝ)^(8/625:ℝ))^4 * ((16 * (X:ℝ)^2 * logs X ^ 5)^3 * errAll X U C) ≤
      ((62+3*C) * X * logs X ^ 5 * saving b k)^7 := by
  have h1 := one_le_logs s.ten
  have hl := zero_le_one.trans h1
  have hg : (16:ℝ)^3 * (62+3*C) ≤ (62+3*C)^7 := by
    have hc' : 16 ≤ 62+3*C := by linarith
    have hc1 : 1 ≤ 62+3*C := by linarith
    calc
      _ ≤ (62+3*C)^3 * (62+3*C) := by gcongr
      _ = (62+3*C)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hc1 (by decide)
  have hL := pow_le_pow_right₀ h1 (by decide : 19 ≤ 35)
  have hs := save_pos s k
  have hu := s.pos
  calc
    _ = ((16:ℝ)^3 * (62+3*C)) * logs X ^ 19 * (X:ℝ)^6 *
        (((X:ℝ)^(8/625:ℝ))^4 * U^237) := by
      unfold errAll
      ring
    _ ≤ (62+3*C)^7 * logs X ^ 35 * (X:ℝ)^6 * (X * saving b k ^ 7) := by
      have hh := scale_margin s he hk
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hg hL (by positivity) (by positivity)) (by positivity)) hh
          (by positivity) (by positivity)
    _ = _ := by ring

theorem grid_le (s : Scale b X D U) (he : X = b*b^H) : b^H ≤ X := by
  rw [he]
  exact Nat.le_mul_of_pos_left _ s.bp

theorem length_le (s : Scale b X D U) (he : X = b*b^H) : (H:ℝ)+1 ≤ logs X := by
  have hb := s.bp
  have hh : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,show (100:ℝ) ≤ b by exact_mod_cast s.base]
  have h : (X:ℝ) = (b:ℝ)^(H+1) := by rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ']
  unfold logs
  rw [h,Real.log_pow]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) H]

namespace Packet
variable (P : Packet b D u a)

def clip (X : ℕ) (U C : ℝ) (j : ℕ) :=
  min ‖four X P.f ((j:ℝ)/X)‖ (errAll X U C)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem minor (s : Scale b X D U) (hc : 0 < C) (he : X = b*b^H)
    (hk : 175*k ≤ H+1) (hm : Valid b m H)
    (w : Finset ℕ) (hw : w ⊆ range (b^H)) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * P.clip X U C j ≤
      (62+3*C) * X * logs X ^ 5 * saving b k := by
  let F := fun j => A b m H (grid (b^H) j)
  let G := P.clip X U C
  have hf (j : ℕ) (_ : j ∈ w) : 0 ≤ F j := A_nn _ _ _ _
  have hg (j : ℕ) (_ : j ∈ w) : 0 ≤ G j := le_min (norm_nonneg _) (err_pos s hc).le
  have hh := holder_seven w F G hf hg (err_pos s hc).le (fun _ _ => min_le_right _ _)
  have h1 : ∑ j ∈ w, F j^(7/4:ℝ) ≤ (X:ℝ)^(8/625:ℝ) := by
    have h' : ∑ j ∈ w, F j^(7/4:ℝ) ≤ ∑ j ∈ range (b^H), F j^(7/4:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hw (fun j _ _ => Real.rpow_nonneg (A_nn _ _ _ _) _)
    exact (h'.trans (moment s.bp hm)).trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast grid_le s he) (by norm_num))
  have h2 : ∑ j ∈ w, G j ^ 2 ≤ 16 * (X:ℝ)^2 * logs X ^ 5 := by
    have hsub := hw.trans (range_mono (grid_le s he))
    refine le_trans ?_ (P.energy s)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun j hj => pow_le_pow_left₀ (hg j hj) (min_le_left _ _) _
  have hl := zero_le_one.trans (one_le_logs s.ten)
  have hs := save_pos s k
  apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity)
  refine hh.trans (le_trans ?_ (seven_bound s hc he hk))
  have hnn : 0 ≤ ∑ j ∈ w, F j^(7/4:ℝ) :=
    sum_nonneg fun j hj => Real.rpow_nonneg (hf j hj) _
  have hnn' := err_pos s hc
  exact mul_le_mul (pow_le_pow_left₀ hnn h1 _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) hnn'.le)
    (by positivity) (by positivity)

end Packet
end PCDist
