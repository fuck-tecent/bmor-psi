import Conjectures.TriangleLogSaving.Am114.ZeroTrim
namespace MEdge
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped ComplexConjugate
noncomputable section

theorem sq_expand {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ n ∈ S, f n‖^2 = ∑ m ∈ S, ∑ n ∈ S, (f m * conj (f n)).re := by
  calc
    _ = ((∑ n ∈ S, f n)*conj (∑ n ∈ S, f n)).re := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    _ = _ := by rw [map_sum,Finset.sum_mul_sum]; simp_rw [Complex.re_sum]

theorem wave_cross (a b s : ℝ) :
    wave a s * conj (wave b s) = wave (a-b) s := by
  unfold wave
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add]
  congr 1; push_cast; ring

theorem scaled_cross (r t a b s : ℝ) :
    ((r:ℂ)*wave a s*conj ((t:ℂ)*wave b s)).re = r*t*Real.cos ((a-b)*s) := by
  rw [map_mul,Complex.conj_ofReal,show (r:ℂ)*wave a s*((t:ℂ)*conj (wave b s)) =
    ((r*t:ℝ):ℂ)*(wave a s*conj (wave b s)) by push_cast;ring,
    wave_cross, Complex.re_ofReal_mul, wave, Complex.exp_ofReal_mul_I_re]

def pulse (y s : ℝ) := 2/(1+(y-s)^2)
def chord (L y z : ℝ) := 4/(4+(y-z)^2)*Real.cos ((y-z)*L)

theorem core_cross (L y z s : ℝ) :
    (core L s y * conj (core L s z)).re =
      Real.cos ((y-z)*L)*(pulse y s*pulse z s) := by
  have hc (t : ℝ) : core L s t = (pulse t s:ℂ)*wave (t-s) L := by
    unfold core pulse wave jet cz
    push_cast
    congr 2
    ring
  rw [hc,hc,scaled_cross,sub_sub_sub_cancel_right,mul_comm]

theorem pulse_prod_int (y z : ℝ) : Integrable (fun s => pulse y s*pulse z s) := by
  apply ((integrable_cauchy_shift y).const_mul 16).mono'
    (by unfold pulse; fun_prop)
  filter_upwards [] with s
  unfold pulse
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤
    2/(1+(y-s)^2)*(2/(1+(z-s)^2))),show (y-s)^2 = (s-y)^2 by ring]
  field_simp
  nlinarith [sq_nonneg (s-y),sq_nonneg (z-s),
    mul_nonneg (sq_nonneg (z-s)) (sq_nonneg (s-y))]

theorem pulse_prod (y z : ℝ) :
    (∫ s : ℝ, pulse y s*pulse z s) = 2*Real.pi*(4/(4+(y-z)^2)) := by
  let f (s : ℝ) := (4/(4+(s-2*y)^2))*(4/(4+(s-2*z)^2))
  have he : (fun s : ℝ => pulse y s*pulse z s) = fun s => 4*f (2*s) := by
    ext s
    unfold pulse f
    field_simp
    ring
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f 2,smul_eq_mul]
  unfold f
  rw [integral_cauchy_prod,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  field_simp
  ring

theorem core_cross_int (L y z : ℝ) : Integrable
    (fun s : ℝ => (core L s y * conj (core L s z)).re) := by
  simp_rw [core_cross]
  exact (pulse_prod_int y z).const_mul _

theorem core_cross_integral (L y z : ℝ) :
    (∫ s : ℝ, (core L s y * conj (core L s z)).re) = 2*Real.pi*chord L y z := by
  simp_rw [core_cross]
  rw [integral_const_mul,pulse_prod,chord]
  ring

theorem cut_cont (Z : ZetaZeroEnumeration) (L T : ℝ) :
    Continuous (fun s => cut Z L T s) := by
  unfold cut core jet cz
  fun_prop (disch := intro; positivity)

theorem cut_sq_int (Z : ZetaZeroEnumeration) (L T : ℝ) :
    Integrable (fun s => ‖cut Z L T s‖^2) := by
  simp_rw [cut,sq_expand]
  exact integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => core_cross_int _ _ _))

def pair (Γ : Finset ℝ) (x : ℝ) :=
  ∑ y ∈ Γ, ∑ z ∈ Γ, (ord y:ℝ)*ord z*(4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)

theorem cut_integral (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {T : ℝ} {Γ : Finset ℝ} (hΓ : ∀ y, y ∈ Γ ↔ y ∈ Ioc 0 T ∧ 0 < ord y) (x : ℝ) :
    (∫ s : ℝ, ‖cut Z (Real.log x) T s‖^2) = 2*Real.pi*pair Γ x := by
  simp_rw [cut,sq_expand]
  have e2 (y : ℝ) : (∫ s : ℝ, ∑ n ∈ posNum Z T,
      (core (Real.log x) s y * conj (core (Real.log x) s (Z.zero n).im)).re) =
      ∑ z ∈ Γ, ord z • (2*Real.pi*chord (Real.log x) y z) := by
    rw [integral_finsetSum _ (fun n _ => core_cross_int _ _ _)]
    simp_rw [core_cross_integral]
    exact posNum_sum_eq_full Z rh hΓ (fun z => 2*Real.pi*chord (Real.log x) y z)
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => core_cross_int _ _ _))]
  simp_rw [e2]
  rw [posNum_sum_eq_full Z rh hΓ
    (fun y => ∑ z ∈ Γ, ord z • (2*Real.pi*chord (Real.log x) y z)),pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.smul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [nsmul_eq_mul,chord]
  ring

end
end MEdge
