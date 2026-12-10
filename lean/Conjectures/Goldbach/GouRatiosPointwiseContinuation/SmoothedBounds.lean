import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.RatioBounds
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.LaplaceDecay
open scoped Topology
open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityCircle GouLaplaceDecay
namespace GouSmoothedBounds
noncomputable section

def scaled (N:ℝ) (v:ℝ) : ℂ := rate v/(N:ℂ)

theorem scaled_re {N:ℝ} (hN:0<N) (v:ℝ) : (scaled N v).re=20/N := by
  simp [scaled,Complex.div_ofReal_re,rate_re]

theorem rate_upper {v:ℝ} (hv:|v| ≤ 2*Real.pi) : ‖rate v‖ ≤ 28 := by
  calc
    _ ≤ ‖(20:ℂ)‖+‖(v:ℂ)*I‖ := norm_sub_le _ _
    _ = 20+|v| := by simp
    _ ≤ 28 := by linarith [Real.pi_lt_four]

theorem scaled_geometry {N v:ℝ} (hN:32 ≤ N) (hv:|v| ≤ 2*Real.pi) :
    0<(scaled N v).re ∧ ‖scaled N v‖ ≤ 1 ∧ 1/N ≤ ‖scaled N v‖ ∧
    ‖scaled N v‖/(scaled N v).re ≤ 2 := by
  have hp:0<N:=by linarith
  have hn:‖scaled N v‖=‖rate v‖/N:=by rw [scaled,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [scaled_re hp,hn]
  have hr:=rate_norm v
  have hu:=rate_upper hv
  refine ⟨by positivity,(div_le_one hp).mpr (by linarith),?_,?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hp.le
  · apply (div_le_iff₀ (by positivity : 0<20/N)).mpr
    apply (div_le_iff₀ hp).mpr
    field_simp
    linarith

theorem primitive_scaled_bound (hGRH:GouRatioBounds.GRH) : ∃ B:ℝ,0<B ∧
    ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀ N v:ℝ,32 ≤ N → |v| ≤ 2*Real.pi →
      ‖smoothedTwist χ (scaled N v)-(if χ=1 then (scaled N v)⁻¹ else 0)‖ ≤
        B*N^(1/2:ℝ)*(Real.log (4*(q:ℝ))+2) := by
  obtain ⟨C,hC,hb⟩:=primitive_smoothedTwist_bound
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ hp N v hN hv
  obtain ⟨hz,hz1,hzlo,hT⟩:=scaled_geometry hN hv
  have hn:0<N:=by linarith
  have hqn:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
  have hzz:0<‖scaled N v‖:=hz.trans_le (Complex.re_le_norm _)
  have hpow:‖scaled N v‖^(-(1/2):ℝ) ≤ N^(1/2:ℝ):=by
    have hh:=Real.rpow_le_rpow_of_nonpos (by positivity : 0<1/N) hzlo (by norm_num : -(1/2:ℝ) ≤ 0)
    simp only [one_div] at hh
    rw [Real.inv_rpow hn.le] at hh
    rw [Real.rpow_neg hn.le,inv_inv] at hh
    simpa only [one_div] using hh
  have hlog:Real.log ((q:ℝ)*(2+‖scaled N v‖/(scaled N v).re))+2 ≤ Real.log (4*(q:ℝ))+2:=by
    apply add_le_add <;> try rfl
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlog0:0 ≤ Real.log (4*(q:ℝ))+2:=by
    have hq1:1 ≤ (q:ℝ):=by exact_mod_cast (NeZero.one_le:1 ≤ q)
    have hh:=Real.log_nonneg (show 1 ≤ 4*(q:ℝ) by linarith)
    linarith
  have hlogL:0 ≤ Real.log ((q:ℝ)*(2+‖scaled N v‖/(scaled N v).re))+2:=by
    have hq1:1 ≤ (q:ℝ):=by exact_mod_cast (NeZero.one_le:1 ≤ q)
    have ht0:0 ≤ ‖scaled N v‖/(scaled N v).re:=by positivity
    have hl:=Real.log_nonneg (show 1 ≤ (q:ℝ)*(2+‖scaled N v‖/(scaled N v).re) by nlinarith)
    linarith
  have hh:=hb q χ hp (hGRH q χ) (scaled N v) hz hz1
  apply hh.trans
  calc
    _ ≤ C*(N^(1/2:ℝ)*2)*(Real.log (4*(q:ℝ))+2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hpow hT (by positivity) (by positivity)) hC.le) hlog hlogL (mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hn.le _) (by norm_num)))
    _ = _ := by ring

theorem changeLevel_bound {q d:ℕ} [NeZero q] [NeZero d] (hd:d∣q)
    (χ:DirichletCharacter ℂ d) {N:ℝ} (hN:32 ≤ N) (v:ℝ) :
    ‖smoothedTwist (χ.changeLevel hd) (scaled N v)-smoothedTwist χ (scaled N v)‖ ≤
      (Real.log q/Real.log 2)*(Real.log (N/20)+1) := by
  let w:ℕ→ℂ:=fun n=>(ArithmeticFunction.vonMangoldt n:ℂ)*Complex.exp (-(scaled N v*n))
  have hx:1 ≤ N/20:=by linarith
  have hw (n:ℕ):‖w n‖=‖mangoldtWeight (N/20) n‖:=by
    rw [damped_norm]
    dsimp [w]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_exp]
    congr 2
    simp only [Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,scaled_re (by linarith : 0<N)]
    ring
  have hh:=sequenceTwist_changeLevel hd χ hx w hw
  have he (r:ℕ) [NeZero r] (ψ:DirichletCharacter ℂ r):sequenceTwist ψ w=smoothedTwist ψ (scaled N v):=by
    simp only [sequenceTwist,smoothedTwist,w,mul_assoc]
  rw [he,he] at hh
  exact hh.trans (badMass_bound q hx)

end
end GouSmoothedBounds
