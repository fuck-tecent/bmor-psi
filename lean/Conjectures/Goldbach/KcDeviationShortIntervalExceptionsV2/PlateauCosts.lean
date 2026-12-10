import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.ScaleCover

open Real
namespace ShortIntervalExceptions
noncomputable section

def rankCost (v : ℝ) := 10^56*(1+v)
def logCost (v : ℝ) := rankCost v*(1+Real.log (1+v))

/-- A common envelope for the multiplicative losses after extracting a line.
The rank only uses the linear factor of that envelope. -/
theorem plateau_costs {K d : ℝ} (hK : 1 ≤ K) (hd : 1 ≤ d)
    (r : ℕ) (hk : let k := (2:ℝ)^1030*K^160
      d ≤ 10^44*Real.log (2*k) ∧ (r:ℝ) ≤ 400*10^44*Real.log (2*k)) :
    let k := (2:ℝ)^1030*K^160
    let F := 4*k*Real.exp (60*d*Real.log d)
    (r:ℝ) ≤ rankCost (Real.log K) ∧
      Real.log ((2:ℝ)^120*K^15*F) ≤ logCost (Real.log K) ∧
      Real.log ((2:ℝ)^126*K^16*F*4^r*(256*K*Real.exp (21*d*Real.log d))) ≤ logCost (Real.log K) := by
  let k := (2:ℝ)^1030*K^160
  let v := Real.log K
  let Z := 1+v
  let Y := Z*(1+Real.log Z)
  have hkp : 0<K := by linarith
  have hv : 0 ≤ v := Real.log_nonneg hK
  have hz : 1 ≤ Z := by dsimp [Z]; linarith
  have hzp : 0<Z := by linarith
  have hzy : Z ≤ Y := by
    dsimp [Y]; nlinarith [mul_nonneg hzp.le (Real.log_nonneg hz)]
  have h1y : 1 ≤ Y := hz.trans hzy
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h256 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256)
  have hvz : v ≤ Z := by dsimp [Z]; linarith
  have ek : Real.log k = 1030*Real.log 2 + 160*v := by
    dsimp [k,v]; rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]; push_cast; rfl
  have hklog : Real.log (2*k) ≤ 1200*Z := by
    rw [Real.log_mul (by norm_num) (by dsimp [k]; positivity),ek]
    dsimp [Z]; linarith
  have hd' : d ≤ 10^48*Z := hk.1.trans (by linarith only [hklog,hzp])
  have hr : (r:ℝ) ≤ 10^51*Z := hk.2.trans (by linarith only [hklog,hzp])
  have hlog := Real.log_le_log (by linarith : 0<d) hd'
  rw [Real.log_mul (by norm_num) hzp.ne',Real.log_pow] at hlog
  norm_num at hlog
  have hlog' : Real.log d ≤ 500*(1+Real.log Z) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),Real.log_nonneg hz]
  have hdl := mul_le_mul hd' hlog' (Real.log_nonneg hd) (by positivity)
  have hprod : d*Real.log d ≤ (500*10^48)*Y := by dsimp [Y]; linarith only [hdl]
  have hR : (r:ℝ) ≤ rankCost v := by change _ ≤ 10^56*Z; linarith only [hr,hzp]
  have hW : logCost v = 10^56*Y := by dsimp [logCost,rankCost,Y,Z]; ring
  have hrlog := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  refine ⟨hR,?_,?_⟩ <;> change Real.log _ ≤ logCost v <;> rw [hW]
  all_goals
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_exp,Real.log_pow]
    push_cast
    dsimp only [k,v] at ek hvz
    linarith only [hprod,hzy,h1y,h2,h4,h256,hrlog,hr,hvz,ek]

end
end ShortIntervalExceptions
