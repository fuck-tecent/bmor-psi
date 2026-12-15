import Conjectures.Goldbach.Anon16Fermat5p29.Part2Arch
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Hecke
import Conjectures.Goldbach.Anon16Fermat5p29.Part2CompletedFE
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Positive

noncomputable section
namespace Fermat529.HalfPlane
open NumberField Complex Filter Set Completed
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical

variable {K : Type} [Field K] [NumberField K]

lemma log_poly (ψ : CFT.Hecke K) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    logDeriv (poly ψ) z = if ψ = 1 then 1/z + 1/(z-1) else 0 := by
  unfold poly
  by_cases h : ψ = 1
  · simp only [ite_eq_left h]
    rw [logDeriv_fun_mul (f := fun s : ℂ => s) (g := fun s => s-1)
      z h₀ (sub_ne_zero.mpr h₁) (by fun_prop) (by fun_prop)]
    simp [logDeriv_apply]
  · simp [h]

lemma log_Z (ψ : CFT.Hecke K) (hp : ∀ w, ψ.parityBit w = 0)
    {x : ℝ} (hx : 1 < x) :
    logDeriv (Thesis.Z ψ.standard ψ) (x:ℂ) =
      logDeriv (ψ.L ∅) (x:ℂ) + ↑(∑ w : InfinitePlace K, archTerm w x) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hx' : 1 < (x:ℂ).re := hx
  have ha : 0 < (x:ℂ).re := zero_lt_one.trans hx'
  have he : ψ.L ∅ =ᶠ[𝓝 (x:ℂ)] ψ.invArch * Thesis.Z ψ.standard ψ := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt ha] with s hs
    exact ψ.L_eq_arch_mul_Z (ψ.invArch_ne hs)
  have hn := ψ.L_ne_zero ∅ hx'
  rw [he.eq_of_nhds,Pi.mul_apply] at hn
  have hz := ψ.test_standard.Z_analytic ψ (x:ℂ) (fun _ =>
    ⟨by exact_mod_cast (zero_lt_one.trans hx).ne',by exact_mod_cast hx.ne'⟩)
  rw [(logDeriv_congr_nhds he).eq_of_nhds,logDeriv_mul _ (ψ.invArch_ne ha)
    (right_ne_zero_of_mul hn) (ψ.analyticAt_invArch _).differentiableAt hz.differentiableAt,
    invArch_log ψ hp (zero_lt_one.trans hx)]
  ring

def adjust (ψ : CFT.Hecke K) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  logDeriv H z + (if ψ = 1 then 0 else 1/z) + 1/10

lemma right_adjust (ψ : CFT.Hecke K) {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (hs : ∀ z, ‖H (1-z)‖ = ‖H z‖)
    (hb : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ))))
    (hn : ∀ z : ℂ, 1/2 < z.re → H z ≠ 0) : Right (adjust ψ H) := by
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hder : DifferentiableAt ℂ (logDeriv H) z :=
    (hd.deriv z).div (hd z) (hn z hz)
  have hpos := logDeriv_nonneg hd hs hb hn hz
  have hinv : 0 < (1/z).re := by
    rw [one_div,inv_re]
    exact div_pos (by linarith) (normSq_pos.mpr hz0)
  unfold adjust
  constructor
  · by_cases h : ψ = 1 <;> simp only [h,ite_true,ite_false] <;> fun_prop (disch := assumption)
  · split <;> simp only [add_re,zero_re,div_ofNat_re,one_re] <;> linarith

set_option maxHeartbeats 800000 in
lemma adjust_value (ψ : CFT.Hecke K) (hp : ∀ w, ψ.parityBit w = 0)
    {H : ℂ → ℂ} (he : ∀ z : ℂ, (ψ = 1 → z ≠ 0 ∧ z ≠ 1) →
      H z = (if ψ = 1 then z * (z-1) else 1) *
        (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (z/2)) * Thesis.Z ψ.standard ψ z)
    {x : ℝ} (hx : 1 < x) :
    adjust ψ H x = ↑(commonArch K x) + (if ψ = 1 then 1/((x:ℂ)-1) else 0) +
      logDeriv (ψ.L ∅) (x:ℂ) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hx' : 1 < (x:ℂ).re := hx
  have hz : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
  have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  have heq : H =ᶠ[𝓝 (x:ℂ)] poly ψ * disc K * Thesis.Z ψ.standard ψ := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hx'] with z h
    exact he z fun _ => ⟨by rintro rfl; norm_num at h,by rintro rfl; norm_num at h⟩
  have hpoly : poly ψ (x:ℂ) ≠ 0 := by
    unfold poly
    split
    · exact mul_ne_zero hz (sub_ne_zero.mpr h1)
    · exact one_ne_zero
  have hd : 0 < |(discr K:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hdisc : disc K (x:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hd.ne'))
  have hZ := ψ.L_ne_zero ∅ hx'
  rw [ψ.L_eq_arch_mul_Z (ψ.invArch_ne (zero_lt_one.trans hx'))] at hZ
  have hld : logDeriv (disc K) (x:ℂ) = (Real.log |(discr K:ℝ)|:ℂ) * (1/2) :=
    power_log hd ((hasDerivAt_id' (x:ℂ)).div_const 2)
  have hda := ψ.test_standard.Z_analytic ψ (x:ℂ) (fun _ => ⟨hz,h1⟩)
  unfold adjust
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_mul _ (show (poly ψ * disc K) (x:ℂ) ≠ 0 from mul_ne_zero hpoly hdisc)
      (right_ne_zero_of_mul hZ) ((poly_entire ψ).mul disc_entire _) hda.differentiableAt,
    logDeriv_mul _ hpoly hdisc (poly_entire ψ _) (disc_entire _),
    log_poly ψ hz h1, hld, log_Z ψ hp hx, commonArch]
  push_cast
  split <;> ring

end Fermat529.HalfPlane
end
