import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.KcShiftLem42DirichletMeanValue

/- Derive the discrete mean value estimate by centering the dyadic logarithmic frequencies,
   then applying Gallagher sampling and the verified continuous Dirichlet mean value theorem. -/

open MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux
namespace MontgomerySampling
lemma sampling (f f' : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (T : ℝ) (hT : 0 ≤ T) (R : ℕ) (t : Fin R → ℝ)
    (ht : ∀ r, 0 ≤ t r ∧ t r ≤ T)
    (hsep : ∀ r s, r ≠ s → 1 ≤ |t r-t s|) :
    (∑ r, ‖f (t r)‖^2) ≤
      (3/2:ℝ)*(∫ x in (-1/2:ℝ)..(T+1/2), ‖f x‖^2) +
      (1/2:ℝ)*(∫ x in (-1/2:ℝ)..(T+1/2), ‖f' x‖^2) := by
  classical
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let X := Finset.univ.image t
  have hinj : Function.Injective t := by
    intro r s hrs
    by_contra h
    have := hsep r s h
    rw [hrs,sub_self,abs_zero] at this
    linarith
  have hsepX : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (1:ℝ) ≤ |u-v| := by
    intro u hu v hv huv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    exact hsep r s (fun h => huv (congrArg t h))
  have hbd : ∀ u ∈ X, (-1/2:ℝ)+1/2 ≤ u ∧ u ≤ (T+1/2)-1/2 := by
    intro u hu
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    constructor <;> linarith [(ht r).1,(ht r).2]
  have hab : (-1/2:ℝ) ≤ T+1/2 := by linarith
  have hsum1 := sum_windows_le (fun x => ‖f x‖^2) (hfc.norm.pow 2) (fun _ => sq_nonneg _) 1
    (by norm_num) X (-1/2) (T+1/2) hsepX hbd hab
  have hsum2 := sum_windows_le (fun x => ‖f x‖*‖f' x‖) (hfc.norm.mul hc.norm)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) 1 (by norm_num) X (-1/2) (T+1/2) hsepX hbd hab
  have hstep : ∀ x ∈ X, ‖f x‖^2 ≤ (∫ y in (x-1/2)..(x+1/2), ‖f y‖^2) +
      ∫ y in (x-1/2)..(x+1/2), ‖f y‖*‖f' y‖ := by
    intro x _
    simpa using gallagher_midpoint hf hc x (1/2) (by norm_num)
  have hyoung : (∫ x in (-1/2:ℝ)..(T+1/2), ‖f x‖*‖f' x‖) ≤
      (1/2:ℝ)*(∫ x in (-1/2:ℝ)..(T+1/2), ‖f x‖^2)+
      (1/2:ℝ)*(∫ x in (-1/2:ℝ)..(T+1/2), ‖f' x‖^2) := by
    calc
      _ ≤ ∫ x in (-1/2:ℝ)..(T+1/2), (1/2:ℝ)*‖f x‖^2+(1/2:ℝ)*‖f' x‖^2 := by
        apply intervalIntegral.integral_mono_on hab
          ((hfc.norm.mul hc.norm).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro x _
        dsimp only [Pi.mul_apply]
        nlinarith [sq_nonneg (‖f x‖-‖f' x‖)]
      _ = _ := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have heq : (∑ r, ‖f (t r)‖^2) = ∑ x ∈ X, ‖f x‖^2 := by
    dsimp [X]
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => hinj h
  rw [heq]
  have htotal := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at htotal
  linarith
end MontgomerySampling

namespace MontgomeryPhases
noncomputable def E (v t : ℝ) : ℂ := Complex.exp (Complex.I*(v:ℂ)*(t:ℂ))
lemma norm_E (v t : ℝ) : ‖E v t‖ = 1 := by
  unfold E
  rw [show Complex.I*(v:ℂ)*(t:ℂ) = ((v*t:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
lemma E_add (v w t : ℝ) : E (v+w) t = E v t*E w t := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma E_deriv (v t : ℝ) : HasDerivAt (E v) (E v t*(Complex.I*(v:ℂ))) t := by
  have h := Complex.ofRealCLM.hasDerivAt (x := t)
  have h' : HasDerivAt (fun x : ℝ => Complex.I*(v:ℂ)*(x:ℂ)) (Complex.I*(v:ℂ)) t := by
    simpa using h.const_mul (Complex.I*(v:ℂ))
  exact h'.cexp
lemma cpow_E (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n:ℂ)^(Complex.I*(t:ℂ)) = E (Real.log (n:ℝ)) t := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp.le]
  unfold E
  congr 1
  ring
lemma cpow_neg_E (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n:ℂ)^(-(Complex.I*(t:ℂ))) = starRingEnd ℂ (E (Real.log (n:ℝ)) t) := by
  rw [show -(Complex.I*(t:ℂ)) = Complex.I*((-t:ℝ):ℂ) by push_cast; ring, cpow_E n hn]
  unfold E
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring
lemma centered_norm (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ Finset.Ioc N (2*N), a n*E (Real.log (n:ℝ)-Real.log (N:ℝ)) t‖ =
    ‖∑ n ∈ Finset.Ioc N (2*N), a n*E (Real.log (n:ℝ)) t‖ := by
  have hsum : (∑ n ∈ Finset.Ioc N (2*N), a n*E (Real.log (n:ℝ)-Real.log (N:ℝ)) t) =
      (∑ n ∈ Finset.Ioc N (2*N), a n*E (Real.log (n:ℝ)) t)*E (-Real.log (N:ℝ)) t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [sub_eq_add_neg, E_add]
    ring
  rw [hsum,norm_mul,norm_E,mul_one]
lemma log_center_bound (N n : ℕ) (hN : 1 ≤ N) (hn : n ∈ Finset.Ioc N (2*N)) :
    |Real.log (n:ℝ)-Real.log (N:ℝ)| ≤ 1 := by
  obtain ⟨hn1,hn2⟩ := Finset.mem_Ioc.mp hn
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle : (N:ℝ) ≤ n := by exact_mod_cast hn1.le
  have hle2 : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hn2
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hNp hle)), ← Real.log_div hnp.ne' hNp.ne']
  have hr : (n:ℝ)/(N:ℝ) ≤ 2 := (div_le_iff₀ hNp).mpr hle2
  exact (Real.log_le_log (by positivity) hr).trans (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith)
end MontgomeryPhases

open MeasureTheory MontgomeryPhases
namespace MontgomeryMean
noncomputable def centered (N : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc N (2*N), a n*E (Real.log (n:ℝ)-Real.log (N:ℝ)) x
noncomputable def derivCoeff (N : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n*(Complex.I*((Real.log (n:ℝ)-Real.log (N:ℝ):ℝ):ℂ))
lemma deriv_centered (N : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (centered N a) (centered N (derivCoeff N a) x) x := by
  unfold centered derivCoeff
  convert HasDerivAt.fun_sum (fun n (_ : n ∈ Finset.Ioc N (2*N)) =>
    (E_deriv (Real.log (n:ℝ)-Real.log (N:ℝ)) x).const_mul (a n)) using 1
  apply Finset.sum_congr rfl
  intro n _
  ring
lemma continuous_centered (N : ℕ) (a : ℕ → ℂ) : Continuous (centered N a) := by
  unfold centered E
  fun_prop
lemma deriv_energy (N : ℕ) (a : ℕ → ℂ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc N (2*N), ‖derivCoeff N a n‖^2) ≤
    ∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2 := by
  apply Finset.sum_le_sum
  intro n hn
  have hb := log_center_bound N n hN hn
  have hnorm : ‖derivCoeff N a n‖ ≤ ‖a n‖ := by
    unfold derivCoeff
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) hb
  nlinarith [norm_nonneg (a n),norm_nonneg (derivCoeff N a n)]
lemma mean_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (T : ℝ) (a : ℕ → ℂ),
    1 ≤ N → 1 ≤ T →
    (∫ x in (-1/2:ℝ)..(T+1/2), ‖centered N a x‖^2) ≤
      C*(T+(N:ℝ))*(∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2) := by
  classical
  obtain ⟨C,hC,hmean⟩ := Conjectures.Goldbach.KcShiftLem42DirichletMeanValue
  refine ⟨2+2*C, by linarith, ?_⟩
  intro N T a hN hT
  let b : ℕ → ℂ := fun n => if n ∈ Finset.Ioc N (2*N) then a n else 0
  have hNN : (1:ℝ) ≤ (2*N:ℕ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
  have h := hmean (-1/2) (T+1) (2*N:ℕ) (by linarith) hNN b
  rw [Nat.floor_natCast] at h
  have hset : (Finset.Icc 1 (2*N)).filter (fun n => n ∈ Finset.Ioc N (2*N)) = Finset.Ioc N (2*N) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hsum (x : ℝ) : (∑ n ∈ Finset.Icc 1 (2*N), b n*(n:ℂ)^(Complex.I*(x:ℂ))) =
      ∑ n ∈ Finset.Ioc N (2*N), a n*E (Real.log (n:ℝ)) x := by
    simp only [b,ite_mul,zero_mul,← Finset.sum_filter,hset]
    apply Finset.sum_congr rfl
    intro n hn
    rw [cpow_E n (by have := (Finset.mem_Ioc.mp hn).1; omega)]
  have henergy : (∑ n ∈ Finset.Icc 1 (2*N), ‖b n‖^2) = ∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2 := by
    simp only [b,apply_ite (fun z : ℂ => ‖z‖),norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),← Finset.sum_filter,hset]
  rw [henergy] at h
  simp_rw [hsum,← centered_norm N a] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : (-1/2:ℝ) ≤ -1/2+(T+1))] at h
  have he : (-1/2:ℝ)+(T+1) = T+1/2 := by ring
  rw [he] at h
  change (∫ x in (-1/2:ℝ)..(T+1/2), ‖centered N a x‖^2) ≤ _ at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  push_cast
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith
end MontgomeryMean

open MontgomeryPhases MontgomeryMean

theorem Conjectures.Goldbach.Montgomery1971DiscreteDirichletMeanValue : (letI := Classical.propDecidable;
∃ (C : ℝ), 0 < C ∧
  ∀ (N R : ℕ) (T : ℝ) (t : Fin R → ℝ) (a : ℕ → ℂ),
    1 ≤ N → 1 ≤ T →
    (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
    (∀ r s : Fin R, r ≠ s → 1 ≤ |t r - t s|) →
    (∑ r : Fin R,
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * ((n : ℂ) ^ (-(Complex.I * (t r : ℂ))))‖ ^ 2) ≤
      C * (T + (N : ℝ)) * (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2)) := by
  classical
  obtain ⟨C,hC,hmean⟩ := mean_bound
  refine ⟨2*C, by linarith, ?_⟩
  intro N R T t a hN hT ht hsep
  let b : ℕ → ℂ := fun n => starRingEnd ℂ (a n)
  let G := ∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : (∑ n ∈ Finset.Ioc N (2*N), ‖b n‖^2) = G := by simp [b,G]
  have hnorm (x : ℝ) :
      ‖∑ n ∈ Finset.Ioc N (2*N), a n*(n:ℂ)^(-(Complex.I*(x:ℂ)))‖ = ‖centered N b x‖ := by
    rw [centered,centered_norm]
    have heq : (∑ n ∈ Finset.Ioc N (2*N), a n*(n:ℂ)^(-(Complex.I*(x:ℂ)))) =
        starRingEnd ℂ (∑ n ∈ Finset.Ioc N (2*N), b n*E (Real.log (n:ℝ)) x) := by
      simp only [map_sum,map_mul,b,starRingEnd_self_apply]
      apply Finset.sum_congr rfl
      intro n hn
      rw [cpow_neg_E n (by have := (Finset.mem_Ioc.mp hn).1; omega)]
    rw [heq]
    exact Complex.norm_conj _
  simp_rw [hnorm]
  have hs := MontgomerySampling.sampling (centered N b) (centered N (derivCoeff N b))
    (deriv_centered N b) (continuous_centered N _) T (by linarith) R t ht hsep
  have h1 := hmean N T b hN hT
  have h2 := hmean N T (derivCoeff N b) hN hT
  have he := deriv_energy N b hN
  rw [hE] at h1 he
  have hCT : 0 ≤ C*(T+(N:ℝ)) := by positivity
  have h2' := h2.trans (mul_le_mul_of_nonneg_left he hCT)
  calc
    _ ≤ _ := hs
    _ ≤ (3/2:ℝ)*(C*(T+(N:ℝ))*G)+(1/2:ℝ)*(C*(T+(N:ℝ))*G) := by gcongr
    _ = _ := by dsimp [G]; ring

