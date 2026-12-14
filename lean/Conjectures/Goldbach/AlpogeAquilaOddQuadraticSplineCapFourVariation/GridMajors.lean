import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OuterGrid
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.HatRule
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Curvature
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Physical
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridChecks
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineNodes

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

theorem rpow_from_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : ℕ) (hn : 0 < n)
    (h : x^m ≤ y^n) : x^((m:ℝ)/n) ≤ y := by
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy hn.ne').mp
  rw [← Real.rpow_natCast (x^((m:ℝ)/n)) n,← Real.rpow_mul hx,div_mul_cancel₀ _ hn',Real.rpow_natCast]
  exact h

theorem op_bound {h : ℝ} (hh : 0 ≤ h) (h5 : h ≤ 5) : Real.sqrt (4+Fit.localError (Fit.eps*h)) ≤ 203/100 := by
  let c := Fit.eps*h
  have h₀ : 0 ≤ c := mul_nonneg Fit.eps_pos.le hh
  have h₁ : c ≤ 1/1000 := by dsimp only [c,Fit.eps]; linarith
  have hv := pow_le_pow_left₀ h₀ h₁ 3
  have hr : c^(3/4:ℝ) ≤ 57/10000 := by
    apply rpow_from_power h₀ (by norm_num) 3 4 (by decide)
    exact hv.trans (by norm_num)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num,?_⟩
  change 4+(1/500+20*c^(3/4:ℝ)) ≤ (203/100:ℝ)^2
  linarith only [hr]

def midUQ (j : ℚ) := let d := 2*j+1; 1/d+1/(3*d^3)+1/(10*j*d^4)
def midVQ (j : ℚ) := let d := 2*j+1; 1/(3*d^2)+1/(5*d^4)

def hatSumQ (n : ℕ) (V : ℕ → ℚ) := V 1+∑ i ∈ Finset.range n,
  ((midUQ (i+1)+midVQ (i+1))*V (i+1)+(midUQ (i+1)-midVQ (i+1))*V (i+2))

def hatLossQ (n : ℕ) := (1/4+(∑ i ∈ Finset.range n, 1/((i:ℚ)+1))/12)/((n:ℚ)+1)^2

theorem hatSumQ_cast (n : ℕ) (V : ℕ → ℚ) : (hatSumQ n V : ℝ) = hatSum n (fun j ↦ (V j : ℝ)) := by
  simp only [hatSum,hatSumQ,hatLeft,hatRight,midUQ,midVQ,midU,midV]
  push_cast
  rfl

theorem hatLossQ_cast (n : ℕ) : (hatLossQ n : ℝ) = hatLoss n := by
  unfold hatLossQ hatLoss
  push_cast
  rfl

def rxTerm (j : ℕ) : ℝ := 1+((j:ℝ)/32)^2+(1+(j:ℝ)/32)^2

def rxTermQ (j : ℕ) : ℚ := 1+((j:ℚ)/32)^2+(1+(j:ℚ)/32)^2

theorem hatLoss_cap : hatLoss 31 ≤ 23/40000 := by
  rw [← hatLossQ_cast]
  have hv : (hatLossQ 31:ℝ) ≤ ((23/40000:ℚ):ℝ) := Rat.cast_le.mpr (by decide +kernel)
  simpa only [Rat.cast_div,Rat.cast_ofNat] using hv

theorem rx_cap : hatSum 31 rxTerm ≤ 12 := by
  have hh : (fun j ↦ (rxTermQ j:ℝ)) = rxTerm := by funext j; dsimp [rxTermQ,rxTerm]; push_cast; rfl
  rw [← hh,← hatSumQ_cast]
  exact_mod_cast (by decide +kernel : hatSumQ 31 rxTermQ ≤ 12)

theorem B2_cap : ‖Fit.B2vec‖ ≤ (128/125:ℝ) := Fit.B2vec_bound.trans (by norm_num)

theorem outerLeft_nonneg {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) : 0 ≤ outerLeft k r := by
  have h := outer_unit (F := fun v ↦ 1-v) (A := 1) (B := 0) hk hr zero_le_one le_rfl
    (fun _ hv ↦ sub_nonneg.mpr hv.2) (fun _ _ ↦ by simp)
  simp only [mul_one,mul_zero,add_zero] at h
  apply le_trans _ h
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv
  exact mul_nonneg (Real.rpow_nonneg (by linarith [mul_nonneg hr hv.1]) _) (sub_nonneg.mpr hv.2)

theorem outerRight_nonneg {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) : 0 ≤ outerRight k r := by
  have h := outer_unit (F := fun v ↦ v) (A := 0) (B := 1) hk hr le_rfl zero_le_one
    (fun _ hv ↦ hv.1) (fun _ _ ↦ by simp)
  simp only [mul_one,mul_zero,zero_add] at h
  apply le_trans _ h
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv
  exact mul_nonneg (Real.rpow_nonneg (by linarith [mul_nonneg hr hv.1]) _) hv.1

end Mesh
end AquilaSpline

end
end

section

noncomputable section

namespace AquilaSpline
namespace Mesh

theorem powQ_pos (k : ℕ) : 0 ≤ (powerQ k:ℝ) := by
  unfold powerQ
  push_cast
  positivity

theorem short_power (k : ℕ) (hk : k < 192) : (gridReal k)^(7/12:ℝ) ≤ (powerQ k:ℝ) := by
  have hv := power_check ⟨k,by omega⟩
  change (if k < 192 then gridQ k^7 else (1/gridQ k)^17) ≤ powerQ k^12 at hv
  rw [ite_eq_left hk] at hv
  apply rpow_from_power (le_trans (by norm_num) (grid_real_bounds k (by omega)).1) (powQ_pos _) 7 12 (by decide)
  change (gridQ k:ℝ)^7 ≤ (powerQ k:ℝ)^12
  exact_mod_cast hv

theorem neg_power {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hp : (1/x)^17 ≤ y^12) :
    x^(-(17/12):ℝ) ≤ y := by
  have H := rpow_from_power (div_nonneg zero_le_one hx.le) hy 17 12 (by decide) hp
  simpa only [Nat.cast_ofNat,one_div,Real.inv_rpow hx.le,Real.rpow_neg hx.le] using H

theorem long_power (k : ℕ) (hk : 192 ≤ k) (hK : k < 456) :
    (gridReal k)^(-(17/12):ℝ) ≤ (powerQ k:ℝ) := by
  have hv := power_check ⟨k,hK⟩
  change (if k < 192 then gridQ k^7 else (1/gridQ k)^17) ≤ powerQ k^12 at hv
  rw [ite_eq_right (by omega)] at hv
  apply neg_power (lt_of_lt_of_le (by norm_num) (grid_real_bounds k hK.le).1) (powQ_pos _)
  change (1/(gridQ k:ℝ))^17 ≤ (powerQ k:ℝ)^12
  exact_mod_cast hv

theorem five_power : (5:ℝ)^(-(17/12):ℝ) ≤ (fiveQ:ℝ) := by
  apply neg_power (by norm_num) (by norm_num [fiveQ,powerFive,powerUnit])
  have hh : (((1/5:ℚ)^17:ℚ):ℝ) ≤ ((fiveQ^12:ℚ):ℝ) := Rat.cast_le.mpr power_five_check
  simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hh

theorem tail_power : (1/4096:ℝ)^(7/12:ℝ) ≤ 1/128 := by
  apply rpow_from_power (by norm_num) (by norm_num) 7 12 (by decide)
  norm_num

theorem total_loss (l h : ℝ) (hh : 0 ≤ h) (h5 : h ≤ 5) :
    Fit.innerLoss 31 h + Fit.outerLoss 31 l h ≤
    (203/100)*h^2*(2*(128/125))*(23/40000)+(203/100)*(128/125)*(h-l)^2*12/8 := by
  have hop : Fit.nodeOp h ≤ 203/100 := op_bound hh h5
  have hcurv := B2_cap
  have hx := hatLoss_cap
  have hj := rx_cap
  have hhat := hatLoss_nonneg 31
  have hmin : min (2*‖Fit.B2vec‖) (Fit.variationNumber*Real.sqrt h) ≤ 2*(128/125) :=
    (min_le_left ..).trans (by gcongr)
  have hmin0 : 0 ≤ min (2*‖Fit.B2vec‖) (Fit.variationNumber*Real.sqrt h) := by
    have hv : 0 ≤ Fit.variationNumber := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    positivity
  have hj0 : 0 ≤ hatSum 31 rxTerm := hatSum_nonneg _ (fun _ ↦ by unfold rxTerm; positivity)
  apply add_le_add
  · unfold Fit.innerLoss
    gcongr
  · have heq : (fun j ↦ 1+(Fit.nodeFrac 31 j)^2+(1+Fit.nodeFrac 31 j)^2) = rxTerm := by
      funext j
      norm_num [Fit.nodeFrac,rxTerm]
    unfold Fit.outerLoss
    rw [heq]
    rw [show (203/100:ℝ)*(128/125)*(h-l)^2*12/8=(203/100)*(128/125)*(h-l)^2/8*12 by ring]
    gcongr

theorem err_cast (l h : ℚ) : (errQ l h:ℝ) =
    (203/100)*(h:ℝ)^2*(2*(128/125))*(23/40000)+(203/100)*(128/125)*((h:ℝ)-(l:ℝ))^2*12/8 := by
  unfold errQ
  push_cast
  rfl

theorem leftWeight_cast (r : ℚ) : (leftWeightQ r:ℝ) = outerLeft (5/3) r := by
  unfold leftWeightQ outerLeft
  push_cast
  rfl

theorem rightWeight_cast (r : ℚ) : (rightWeightQ r:ℝ) = outerRight (5/3) r := by
  unfold rightWeightQ outerRight
  push_cast
  rfl

end Mesh
end AquilaSpline

end
end
