import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Threshold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace RatiosThreshold

noncomputable def sideExponent (L : ℝ) := Real.sqrt 2 / Real.cosh (36*Real.pi*L)

theorem log26_ge_two : 2 ≤ Real.log 26 := by
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<26)).2
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
    mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]

theorem side_exponent_bounds {L : ℝ} (hL : Real.log 26 ≤ L) :
    0 ≤ sideExponent L ∧ sideExponent L ≤ sideExponent (Real.log 26) ∧
    sideExponent L*L ≤ 1/2916 := by
  have htwo := log26_ge_two.trans hL
  have hpos : 0 < L := by linarith
  have zpos : 0 < Real.log 26 := by linarith [log26_ge_two]
  have growth : Real.cosh (36*Real.pi*Real.log 26) ≤ Real.cosh (36*Real.pi*L) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
    gcongr
  refine ⟨by unfold sideExponent; positivity,?_,?_⟩
  · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (Real.cosh_pos _) growth
  · have sq := Real.pow_div_factorial_le_exp (36*Real.pi*L) (by positivity) 2
    norm_num at sq
    have hlarge : 108*L ≤ 36*Real.pi*L := by
      nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hpos.le]
    have sqcomp := mul_self_le_mul_self (by positivity : 0 ≤ 108*L) hlarge
    have low : 2916*L^2 ≤ Real.cosh (36*Real.pi*L) := by
      rw [Real.cosh_eq]; nlinarith [Real.exp_pos (-(36*Real.pi*L))]
    have rt : Real.sqrt 2 ≤ L := by
      linarith [show Real.sqrt 2 ≤ 2 by norm_num [Real.sqrt_le_iff]]
    unfold sideExponent
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.cosh_pos _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr rt) hpos.le]

theorem ratio_loss {q S C₀ d B p k : ℝ} (hq : 13 ≤ q) (hS : C₀ ≤ S)
    (hc : 0 < C₀) (hd : 0 ≤ d) (hB : 0 ≤ B) (hp : 0 ≤ p) (hk : 0 ≤ k) :
    let L := Real.log (2*q)
    let y := 1+100*L
    let A := C₀*q^d*y^B
    let U := S*q^p*y^k
    (max 1 (U/A))^(sideExponent L) ≤
      (S/C₀)^(sideExponent (Real.log 26))*Real.exp ((p+100*k)/2916) := by
  intro L y A U
  have qpos : 0 < q := by linarith
  have Sq : 0 < S := hc.trans_le hS
  have hL : Real.log 26 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have Lpos : 0 < L := by linarith [log26_ge_two]
  have ypos : 0 < y := by dsimp [y]; positivity
  have y1 : 1 ≤ y := by dsimp [y]; linarith
  have q1 : 1 ≤ q := by linarith
  have C1 : 1 ≤ S/C₀ := (one_le_div hc).2 hS
  have Ap : 0 < A := by dsimp [A]; positivity
  have A_lower : C₀ ≤ A := by
    dsimp [A]
    calc
      _ ≤ C₀*q^d := le_mul_of_one_le_right hc.le (Real.one_le_rpow q1 hd)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow y1 hB)
  have logq : Real.log q ≤ L := Real.log_le_log qpos (by linarith)
  have logy : Real.log y ≤ 100*L := by simpa [y] using Real.log_le_sub_one_of_pos ypos
  obtain ⟨he,hem,heL⟩ := side_exponent_bounds hL
  have top : max 1 (U/A) ≤ (S/C₀)*(q^p*y^k) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le C1
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow q1 hp) (Real.one_le_rpow y1 hk))
    · calc
        _ ≤ U/C₀ := div_le_div_of_nonneg_left (by dsimp [U]; positivity) hc A_lower
        _ = _ := by dsimp [U]; ring
  calc
    _ ≤ ((S/C₀)*(q^p*y^k))^(sideExponent L) :=
      Real.rpow_le_rpow (le_trans zero_le_one (le_max_left ..)) top he
    _ = (S/C₀)^(sideExponent L)*Real.exp ((Real.log q*p+Real.log y*k)*sideExponent L) := by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_def_of_pos (mul_pos
        (Real.rpow_pos_of_pos qpos p) (Real.rpow_pos_of_pos ypos k)),
        Real.log_mul (Real.rpow_pos_of_pos qpos p).ne' (Real.rpow_pos_of_pos ypos k).ne',
        Real.log_rpow qpos,Real.log_rpow ypos]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le C1 hem) _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right logq hp) (mul_le_mul_of_nonneg_right logy hk)) he
      have h₂ := mul_le_mul_of_nonneg_left heL (show 0 ≤ p+100*k by positivity)
      linarith only [h₁,h₂]

theorem collect_powers {C S q y : ℝ} (hc : 0 < C) (hS : 0 < S)
    (hq : 0 < q) (hy : 0 < y) (d B p k θ κ : ℝ) :
    (C*q^d*y^B)^(1-θ) * (S*q^p*y^k)^θ * (S/C)^κ =
      C^(1-θ-κ)*S^(θ+κ)*q^((1-θ)*d+θ*p)*y^((1-θ)*B+θ*k) := by
  repeat rw [Real.mul_rpow (by positivity) (by positivity)]
  rw [Real.div_rpow hS.le hc.le]
  simp only [← Real.rpow_mul hq.le, ← Real.rpow_mul hy.le,
    Real.rpow_sub hc, Real.rpow_add hS, Real.rpow_add hq, Real.rpow_add hy]
  rw [mul_comm d (1-θ), mul_comm B (1-θ), mul_comm p θ, mul_comm k θ]
  ring

theorem interpolant_bound {q S C₀ d B p k θ : ℝ} (hq : 13 ≤ q)
    (hS : C₀ ≤ S) (hc : 0 < C₀) (hd : 0 ≤ d) (hB : 0 ≤ B) (hp : 0 ≤ p) (hk : 0 ≤ k) :
    let L := Real.log (2*q)
    let y := 1+100*L
    let κ := sideExponent (Real.log 26)
    let A := C₀*q^d*y^B
    let U := S*q^p*y^k
    A^(1-θ)*U^θ*(max 1 (U/A))^(sideExponent L) ≤
      Real.exp ((p+100*k)/2916)*C₀^(1-θ-κ)*S^(θ+κ)*
        q^((1-θ)*d+θ*p)*y^((1-θ)*B+θ*k) := by
  intro L y κ A U
  have qpos : 0 < q := by linarith
  have Lpos : 0 ≤ L := Real.log_nonneg (by linarith)
  have ypos : 0 < y := by dsimp [y]; positivity
  have spos := hc.trans_le hS
  have Ap : 0 < A := by dsimp [A]; positivity
  have Up : 0 < U := by dsimp [U]; positivity
  have h := ratio_loss hq hS hc hd hB hp hk
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A^(1-θ)*U^θ)
  have cp := collect_powers hc spos qpos ypos d B p k θ κ
  change A^(1-θ)*U^θ*(S/C₀)^κ = _ at cp
  calc
    _ ≤ _ := h'
    _ = Real.exp ((p+100*k)/2916)*(A^(1-θ)*U^θ*(S/C₀)^κ) := by ring
    _ = _ := by rw [cp]; ring

end RatiosThreshold
