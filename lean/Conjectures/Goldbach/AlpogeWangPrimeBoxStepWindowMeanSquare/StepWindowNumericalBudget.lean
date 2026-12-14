import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowModelProfile
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowTotientRatio
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSparseMasks

open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace StepWindowNumericalBudget

open StepWindowModelProfile StepWindowTotientRatio StepWindowWindowTiling StepWindowSparseMasks

set_option maxHeartbeats 2400000 in
def ell (X : ℕ) : ℝ := 1+Real.log (2*(X : ℝ))

set_option maxHeartbeats 2400000 in
def totientBudget : ℝ := 1+(Real.log (2 : ℝ))⁻¹

set_option maxHeartbeats 2400000 in
def modelBud1 (k : ℕ) : ℝ := (Real.log (2 : ℝ))⁻¹*(1+3/Real.log (2 : ℝ))^k

set_option maxHeartbeats 2400000 in
def modelBud2 (k : ℕ) : ℝ := (2*(16/(Real.log (2 : ℝ))^2)+2000/(Real.log (2 : ℝ)))*
  (1+3/Real.log (2 : ℝ))^k

set_option maxHeartbeats 2400000 in
theorem ell_one (X : ℕ) (hX : 2 ≤ X) : 1 ≤ ell X := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

set_option maxHeartbeats 2400000 in
theorem log_le_ell (X : ℕ) (hX : 2 ≤ X) : Real.log (X : ℝ) ≤ ell X := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h := Real.log_le_log (by linarith : (0:ℝ)<X) (by linarith : (X:ℝ)≤2*X)
  dsimp [ell]; linarith

set_option maxHeartbeats 2400000 in
theorem totient_le (d X : ℕ) (hX : 2 ≤ X) (hd : 0 < d) (hdX : d ≤ X) :
    (d : ℝ)/(d.totient : ℝ) ≤ totientBudget*ell X := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog : Real.log (d : ℝ) ≤ ell X :=
    (Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdX)).trans (log_le_ell X hX)
  calc
    _ ≤ 1+Real.log (d : ℝ)/Real.log 2 := n_div_totient_le d hd
    _ ≤ ell X+ell X/Real.log 2 := add_le_add (ell_one X hX) (div_le_div_of_nonneg_right hlog hl2.le)
    _ = _ := by dsimp [totientBudget]; ring

set_option maxHeartbeats 2400000 in
theorem profile_le (k X : ℕ) (hX : 2 ≤ X) :
    valBudget k X ≤ modelBud1 k*(ell X)^k ∧
    2*stepBudget k X+2000*valBudget k X ≤ modelBud2 k*(ell X)^k := by
  have hlo : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let L := ell X
  have hL : 1 ≤ L := ell_one X hX
  have hL0 : 0 ≤ L := by linarith
  have hlg := log_le_ell X hX
  let J := 1+3/Real.log (2 : ℝ)
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hQ : logSize X ≤ J*L := by
    unfold logSize
    apply max_le (one_le_mul_of_one_le_of_one_le hJ hL)
    calc
      _ ≤ (3*L)/Real.log 2 := div_le_div_of_nonneg_right (by linarith) hlo.le
      _ ≤ _ := by
        dsimp [J]
        have he : (1+3/Real.log (2:ℝ))*L = L+(3*L)/Real.log 2 := by ring
        rw [he]
        exact le_add_of_nonneg_left hL0
  have hp : (logSize X)^k ≤ J^k*L^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ((zero_le_one : (0:ℝ)≤1).trans (le_max_left ..)) hQ k
  refine ⟨(mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hlo.le)).trans_eq (by dsimp [modelBud1,J]; ring),?_⟩
  dsimp only [valBudget,stepBudget,modelBud2]
  calc
    _ = (2*(16/(Real.log (2 : ℝ))^2)+2000/(Real.log (2 : ℝ)))*(logSize X)^k := by ring
    _ ≤ (2*(16/(Real.log (2 : ℝ))^2)+2000/(Real.log (2 : ℝ)))*(J^k*L^k) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by dsimp [J]; ring

set_option maxHeartbeats 2400000 in
theorem absorb_short (k : ℕ) (X Z d H φ C T r L S₁ S₂ V : ℝ)
    (hX : 0 ≤ X) (hZ : 0 < Z) (hd : 0 < d) (hH : 1 ≤ H) (hφ : 0 < φ)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hr : 0 ≤ r) (hL : 1 ≤ L) (hV : 0 ≤ V)
    (hdH : d*H ≤ X) (hratio : d/φ ≤ r*L) (hTV : V ≤ T*L^(k+1))
    (hS₁ : S₁ ≤ 2*X/Z) (hS₂ : S₂ ≤ 15*X/Z) :
    8*(C*X*L^(8*(k+1)+2)*(d*H) +
      (C*X*L^(8*(k+1)+2)*(d*H)^2/Z)/φ)/d +
      8*d^2*H*V^2/φ + 4*H^2*S₁*L^2 + 2*H^2*S₂*L^2 ≤
      (8*C*(1+r)+8*r*T^2+38)*X*L^(8*(k+1)+3)*(H+H^2/Z) := by
  let b := 8*(k+1)+2
  let Q := L^(b+1)
  let R := H^2/Z
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hL2 : L^2 ≤ Q := pow_le_pow_right₀ hL (by dsimp [b]; omega)
  have hn1 : L^b ≤ Q := pow_le_pow_right₀ hL (by omega)
  have hn2 : L^b*L = Q := (pow_succ L b).symm
  have hmix :
      8*(C*X*L^b*(d*H)+(C*X*L^b*(d*H)^2/Z)/φ)/d ≤
      8*C*(1+r)*X*Q*(H+R) := by
    have hrew : 8*(C*X*L^b*(d*H)+(C*X*L^b*(d*H)^2/Z)/φ)/d =
        8*C*X*(L^b*H+L^b*(d/φ)*R) := by dsimp [R]; field_simp [hd.ne'] <;> ring
    rw [hrew]
    have e1 := mul_le_mul_of_nonneg_right hn1 hH0
    have e2 : L^b*(d/φ)*R ≤ Q*r*R := by
      calc
        _ ≤ L^b*(r*L)*R := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (by positivity)) hR0
        _ = _ := by rw [← hn2]; ring
    refine (mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)).trans ?_
    have p1 : 0 ≤ X*Q*R*C := by positivity
    have p2 : 0 ≤ X*Q*H*C*r := by positivity
    nlinarith only [p1,p2]
  have hvar : 8*d^2*H*V^2/φ ≤ 8*r*T^2*X*Q*(H+R) := by
    have hpow : L^((k+1)*2+1) ≤ Q := pow_le_pow_right₀ hL (by dsimp [b]; omega)
    have hq := pow_le_pow_left₀ hV hTV 2
    calc
      _ = 8*(d*H)*(d/φ)*V^2 := by ring
      _ ≤ 8*X*(r*L)*(T*L^(k+1))^2 := by
        gcongr
      _ = 8*r*T^2*X*L^((k+1)*2+1) := by rw [mul_pow,← pow_mul,pow_add L ((k+1)*2) 1,pow_one]; ring
      _ ≤ (8*r*T^2*X)*Q := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        rw [mul_assoc (8*r*T^2) X Q]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hsq : 4*H^2*S₁*L^2 ≤ 8*X*Q*R := by
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS₁ (by positivity)) (sq_nonneg L))).trans ?_
    calc
      _ ≤ (4*H^2*(2*X/Z))*Q := mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = _ := by dsimp [R]; ring
  have hnu : 2*H^2*S₂*L^2 ≤ 30*X*Q*R := by
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS₂ (by positivity)) (sq_nonneg L))).trans ?_
    calc
      _ ≤ (2*H^2*(15*X/Z))*Q := mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = _ := by dsimp [R]; ring
  change _ ≤ (8*C*(1+r)+8*r*T^2+38)*X*Q*(H+R)
  refine (add_le_add (add_le_add (add_le_add hmix hvar) hsq) hnu).trans ?_
  have hp : 0 ≤ X*Q*H := by positivity
  nlinarith only [hp]

set_option maxHeartbeats 2400000 in
theorem residual_point (d : ℕ) (v ρ : ℤ →₀ ℂ) (n : ℤ) (A B : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hv : ‖v n‖ ≤ A) (hρ : ‖ρ n‖ ≤ B) :
    ‖weightedResidual d v ρ n‖ ≤ A+((d : ℝ)/(d.totient : ℝ))*B := by
  classical
  unfold weightedResidual
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.filter_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp [hv,hA]
  · rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs <;> simp [hρ,hB]

end StepWindowNumericalBudget
end
