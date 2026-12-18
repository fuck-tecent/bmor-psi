import Conjectures.TriangleLogSaving.Am114.Smooth
namespace MEdge
open Finset Real MeasureTheory
noncomputable section

theorem sm_mono (x : ℝ) {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ t in a..b, ‖primes x t‖^2) ≤ (∫ t in c..d, ‖primes x t‖^2) := by
  exact intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (((primes_cont x).norm.pow 2).intervalIntegrable _ _)

theorem sm_sandwich (x T R : ℝ) (hr : 0 ≤ R) (ht : R ≤ T) :
    (∫ u in (0:ℝ)..R, sm x 0 (T-R) u) ≤ R*mean x T ∧
      R*mean x T ≤ (∫ u in (0:ℝ)..R, sm x (-R) T u) := by
  have he : R*mean x T = ∫ _ in (0:ℝ)..R, (∫ t in (0:ℝ)..T, ‖primes x t‖^2) := by
    rw [intervalIntegral.integral_const, sub_zero,smul_eq_mul,mean,
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (hr.trans ht)]
  rw [he]
  constructor
  · apply intervalIntegral.integral_mono_on hr ((sm_cont x _ _).intervalIntegrable _ _)
      intervalIntegrable_const
    intro u hu
    rw [sm_eq]
    exact sm_mono x (by linarith [hu.1]) (by linarith) (by linarith [hu.2])
  · apply intervalIntegral.integral_mono_on hr intervalIntegrable_const
      ((sm_cont x _ _).intervalIntegrable _ _)
    intro u hu
    rw [sm_eq]
    exact sm_mono x (by linarith [hu.2]) (by linarith) (by linarith [hu.1])

theorem mean_estimate {r:ℝ} (hr:0<r) (hr1:r<1) :
    ∃ C:ℝ,0<C ∧ ∀ T x : ℝ, 3≤T → T≤x → |mean x T-T*diag x| ≤ r*T*diag x + C*x := by
  obtain ⟨B,hB,hb⟩ := expense_bound
  refine ⟨8*B/r,by positivity,?_⟩
  intro T x hT hTx
  have ht : 0 < T := by linarith
  have hR : r*T ≤ T := mul_le_of_le_one_left ht.le hr1.le
  obtain ⟨hl,hu⟩ := sm_sandwich x T (r*T) (by positivity) hR
  have he := mul_le_mul_of_nonneg_left (hb T x hT hTx) (by positivity : 0 ≤ 8*T)
  have h1 := (abs_le.mp ((sm_bound (a:=0) (b:=T-r*T) x ht hr hr1
    (by linarith) (by linarith [mul_pos hr ht])).trans he)).1
  have h2 := (abs_le.mp ((sm_bound (a:=-(r*T)) (b:=T) x ht hr hr1
    (by linarith [mul_pos hr ht]) (by linarith)).trans he)).2
  have heq : r*T*(8*B/r*x) = 8*T*(B*x) := by field_simp
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hr ht)
    linarith only [h1,hl,heq]
  · apply le_of_mul_le_mul_left _ (mul_pos hr ht)
    linarith only [h2,hu,heq]

end
end MEdge
