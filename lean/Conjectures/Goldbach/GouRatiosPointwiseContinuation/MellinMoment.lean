import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinProduct
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouSmoothedBounds GouLaplaceDecay GouMellinSelector GouAveraging GouMellinLaplace GouMellinProduct
namespace GouMellinMoment
noncomputable section

def individual {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N η:ℝ) (k:ℝ×ℝ):ℂ:=
  (N:ℂ)^(point η k.1+point η k.2)*GouDoubleMellin.doubleMellin (point η k.1) (point η k.2)*
  logDeriv χ.LFunction (point η k.1)*logDeriv χ⁻¹.LFunction (point η k.2)

def centeredPairs (q:ℕ) [NeZero q] (N:ℝ) (p:ℝ×ℝ):ℂ:=
  ∑χ∈GouParityRecovery.prim q,χ (-1)*centered χ N p*centered χ⁻¹ N p

def moment (q:ℕ) [NeZero q] (N η:ℝ) (k:ℝ×ℝ):ℂ:=
  (N:ℂ)^(point η k.1+point η k.2)*GouDoubleMellin.doubleMellin (point η k.1) (point η k.2)*
  GouLogDerivative.logRatioSum q (point η k.1) (point η k.2)

theorem individual_integrable (hGRH:GouRatioBounds.GRH) {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hp:χ.IsPrimitive) {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η≤1/16):
    Integrable (individual χ N η) := by
  have hh:=((product_integrable hGRH χ hp hN hη hη1).integral_prod_right).const_mul (Complex.exp 20/4)
  apply hh.congr
  exact Eventually.of_forall fun k=>inner_average χ hN hη k

theorem moment_eq_sum (q:ℕ) [NeZero q] (N η:ℝ) (k:ℝ×ℝ):
    moment q N η k=∑χ∈GouParityRecovery.prim q,χ (-1)*individual χ N η k := by
  unfold moment GouLogDerivative.logRatioSum individual logDeriv
  simp only [Pi.div_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  ring

theorem moment_integrable (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η≤1/16):Integrable (moment q N η) := by
  change Integrable (fun k=>moment q N η k)
  simp_rw [moment_eq_sum]
  apply integrable_finsetSum
  intro χ hχ
  exact (individual_integrable hGRH χ (Finset.mem_filter.mp hχ).2 hN hη hη1).const_mul _

theorem centered_continuous {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) {N:ℝ} (hN:32≤N):
    Continuous (centered χ N) := by
  unfold centered
  apply Continuous.sub
  · exact (continuous_smoothed q χ hN).comp (by unfold freq; fun_prop)
  · split_ifs
    · apply Continuous.inv₀
      · unfold scaled rate freq; fun_prop
      · intro p he
        have hh:=scaled_re (show 0<N by linarith) (freq p)
        rw [he] at hh
        norm_num at hh
        have : 0<(20:ℝ)/N:=by positivity
        linarith
    · exact continuous_const

theorem average_centeredPairs (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    {N η:ℝ} (hN:32≤N) (hη:0<η) (hη1:η≤1/16):
    GouAveraging.average (centeredPairs q N)=(((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,moment q N η k := by
  have hN0:0<N:=by linarith
  have hci (χ:DirichletCharacter ℂ q):Integrable (fun p=>phase p*(χ (-1)*centered χ N p*centered χ⁻¹ N p)) box:=by
    apply continuous_box_integrable
    exact (show Continuous phase by unfold phase freq; fun_prop).mul
      (((centered_continuous χ hN).const_mul _).mul (centered_continuous χ⁻¹ hN))
  unfold GouAveraging.average centeredPairs
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun χ _=>hci χ),Finset.mul_sum]
  simp_rw [moment_eq_sum]
  rw [integral_finsetSum (GouParityRecovery.prim q) (fun χ hχ=>(individual_integrable hGRH χ (Finset.mem_filter.mp hχ).2 hN0 hη hη1).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [integral_const_mul]
  have he:(∫p,phase p*(χ (-1)*centered χ N p*centered χ⁻¹ N p)∂box)=
      χ (-1)*(∫p,phase p*(centered χ N p*centered χ⁻¹ N p)∂box):=by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun p=>by ring
  rw [he,mul_left_comm]
  have hh:=averaged_centered_product hGRH χ (Finset.mem_filter.mp hχ).2 hN0 hη hη1
  change GouAveraging.average (fun p=>centered χ N p*centered χ⁻¹ N p)=_ at hh
  rw [show Complex.exp 20/4*(∫p,phase p*(centered χ N p*centered χ⁻¹ N p)∂box)=(((1/(2*Real.pi):ℝ):ℂ))^2*∫k:ℝ×ℝ,individual χ N η k from hh]
  ring

end
end GouMellinMoment
