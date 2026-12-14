import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.VaughanBound
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.VaughanCount
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.PrimeMain
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Filter Classical KcSec10 KcShiftP71
noncomputable section

lemma vaughan_cleanup {H k : ℕ} {lam : ℕ → ℝ} {x l L C E G K S J W R : ℝ}
    (hL0 : 0 < L) (hL : 1 ≤ L) (hLL : 0 ≤ Real.log L)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hK : 0 ≤ K) (hS : 0 ≤ S) (hJ : 0 ≤ J) (hW : 0 ≤ W)
    (hN : (nScales H k lam:ℝ) ≤ S*Real.log L)
    (hJ' : ((Nat.log 2 H+1:ℕ):ℝ) ≤ J*L)
    (hR : R ≤ (12*K)*(nScales H k lam:ℝ)*((Nat.log 2 H+1:ℕ):ℝ)*Real.sqrt (x*l)*L^(1-C-E/2)*
          (W*L^(-(1:ℝ)/2))*Real.log L + ((Nat.log 2 H+1:ℕ):ℝ)^2*x*L^(1-C-(G+3))) :
    R ≤ (12*K*S*J*W)*Real.sqrt (x*l)*L^(3/2-C-E/2)*(Real.log L)^2 + J^2*x*L^(-G) := by
  refine hR.trans ?_
  have h1 : L * L^(1-C-E/2) * L^(-(1:ℝ)/2) = L^(3/2-C-E/2) := by
    rw [← Real.rpow_one L,Real.rpow_one,show L*L^(1-C-E/2) = L^(1:ℝ)*L^(1-C-E/2) by rw [Real.rpow_one],
      ← Real.rpow_add hL0,← Real.rpow_add hL0]
    congr 1 <;> ring
  have h2 : L^2*L^(1-C-(G+3)) ≤ L^(-G) := by
    rw [← Real.rpow_two,← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  apply add_le_add
  · calc
      _ ≤ (12*K)*(S*Real.log L)*(J*L)*Real.sqrt (x*l)*L^(1-C-E/2)*
          (W*L^(-(1:ℝ)/2))*Real.log L := by gcongr
      _ = _ := by rw [← h1]; ring
  · calc
      _ ≤ (J*L)^2*x*L^(1-C-(G+3)) := by gcongr
      _ = (J^2*x)*(L^2*L^(1-C-(G+3))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma weight_log_bound {H : ℕ} (hH : 1 ≤ H) (hL : Real.log 5 ≤ Real.log (H:ℝ)) :
    0 ≤ Real.log (5*(H:ℝ)) ∧ Real.log (5*(H:ℝ)) ≤ 2*Real.log (H:ℝ) := by
  have e : (1:ℝ) ≤ H := by exact_mod_cast hH
  rw [Real.log_mul (by norm_num) (by linarith)]
  exact ⟨by linarith [Real.log_nonneg e,Real.log_nonneg (show (1:ℝ)≤5 by norm_num)],by linarith⟩

lemma scaled_error {x l L C E G K D : ℝ} (hx : 0 ≤ x) (hL0 : 0 < L) (hL : 1 ≤ L)
    (hK : 0 ≤ K) (hD : 0 ≤ D) :
    L*(K*Real.sqrt (x*l)*L^(3/2-C-E/2)*(Real.log L)^2+D*x*L^(-G)) ≤
      K*Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2+D*x*L^(2-G) := by
  have he (e : ℝ) : L*L^e=L^(1+e) := by
    rw [show L*L^e=L^(1:ℝ)*L^e by rw [Real.rpow_one],← Real.rpow_add hL0]
  rw [mul_add]
  apply add_le_add
  · calc
      _ = K*Real.sqrt (x*l)*(L*L^(3/2-C-E/2))*(Real.log L)^2 := by ring
      _ ≤ _ := (le_of_eq (by rw [he,show 1+(3/2-C-E/2)=5/2-C-E/2 by ring]))
  · calc
      _ = (D*x)*(L*L^(-G)) := by ring
      _ ≤ _ := by
        rw [he]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (mul_nonneg hD hx)

end
end KcShift95.Bilinear
