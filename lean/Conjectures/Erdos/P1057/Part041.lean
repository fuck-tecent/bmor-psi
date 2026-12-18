import Conjectures.Erdos.P1057.Part040

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset MeasureTheory
open scoped NNReal
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_local_kernel_error_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ),
      (∀ n ∈ S, 0 < n) → ∀ Y H : ℝ, 0 < Y → 1 ≤ H → H ≤ Y/8 →
      (∫ v in Set.Icc (Y/2) (3*Y),
        ‖∑ n ∈ S, a n * (localMellinKernelSchwartz (((n:ℝ)-v)/H) -
          localMellinKernelSchwartz (v*Real.log ((n:ℝ)/v)/H))‖^2) / H^2 ≤
          C * (H/Y)^2 * (∑ n ∈ S, ‖a n‖^2) := by
  obtain ⟨K, hK⟩ := local_mellin_kernel_lipschitz
  refine ⟨5120*(K:ℝ)^2+1, by positivity, ?_⟩
  intro S a hS Y H hY hH hsmall
  apply (normalized_local_kernel_error_bound S a hK local_mellin_kernel_unit_support hS hY hH hsmall).trans
  gcongr
  linarith
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_polynomial_continuous (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (localMellinPolynomial S a) := by
  unfold localMellinPolynomial
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_polynomial_norm_le (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖localMellinPolynomial S a t‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  unfold localMellinPolynomial
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_weighted_energy_integrable (S : Finset ℕ) (a : ℕ → ℂ)
    {h j : ℝ} (hh : 0 < h) (hj : 1 < j) :
    Integrable (fun t : ℝ => (1+|h*t|)^(-j) * ‖localMellinPolynomial S a t‖^2) := by
  have hi : Integrable (fun t : ℝ => (1+|t|)^(-j)) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := j) (by simpa using hj))
  have hs := hi.comp_mul_left' hh.ne'
  apply (hs.mul_const ((∑ n ∈ S, ‖a n‖)^2)).mono'
  · have hc : Continuous (fun t : ℝ => (1+|h*t|)^(-j) * ‖localMellinPolynomial S a t‖^2) := by
      have hp := local_mellin_polynomial_continuous S a
      have hb : Continuous (fun t : ℝ => 1+|h*t|) := by fun_prop
      exact (hb.rpow_const (fun t => Or.inl (by positivity))).mul (hp.norm.pow 2)
    exact hc.aestronglyMeasurable
  · filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (local_mellin_polynomial_norm_le S a t) 2)
      (Real.rpow_nonneg (by positivity) _)
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Set Real
open scoped FourierTransform ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localMellinAmplitudeCutoff : SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun u : ℝ => ((typeIISmoothRho 2 u*exp (-u) : ℝ) : ℂ)) from by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-3 : ℝ) 3))
    intro u hu
    have hz : typeIISmoothRho 2 u = 0 := by
      apply typeII_smooth_rho_eq_zero
      intro h
      apply hu
      constructor <;> linarith [h.1,h.2]
    simp [hz]).toSchwartzMap (by
      have hρ := typeII_smooth_rho_contDiff 2
      have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      fun_prop)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_first (j : ℕ) (v u : ℝ) :
    SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v) u =
      exponentialProfileFirst localMellinAmplitudeCutoff (𝓕 localMellinKernelSchwartz) v u *
        (((1+v^2)^((j : ℝ)/4) : ℝ) : ℂ) := by
  exact ((exponential_profile_hasDerivAt localMellinAmplitudeCutoff
    (𝓕 localMellinKernelSchwartz) v u).mul_const _).deriv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_second (j : ℕ) (v u : ℝ) :
    SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v)) u =
      exponentialProfileSecond localMellinAmplitudeCutoff (𝓕 localMellinKernelSchwartz) v u *
        (((1+v^2)^((j : ℝ)/4) : ℝ) : ℂ) := by
  have he : (SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v) : ℝ → ℂ) =
      fun x => exponentialProfileFirst localMellinAmplitudeCutoff (𝓕 localMellinKernelSchwartz) v x *
        (((1+v^2)^((j : ℝ)/4) : ℝ) : ℂ) := funext (local_mellin_amplitude_first j v)
  change deriv _ u = _
  rw [he]
  exact ((exponential_profile_first_hasDerivAt localMellinAmplitudeCutoff
    (𝓕 localMellinKernelSchwartz) v u).mul_const _).deriv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_derivatives_zero (j : ℕ) (v u : ℝ)
    (hu : u ∉ Icc (-3 : ℝ) 3) :
    SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v) u = 0 ∧
    SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v)) u = 0 := by
  have hs : tsupport (localMellinAmplitudeSchwartz j v) ⊆ Icc (-3 : ℝ) 3 := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    exact hx (local_mellin_amplitude_zero j v x hn)
  have hs₁ := (SchwartzMap.tsupport_derivCLM_subset ℂ (localMellinAmplitudeSchwartz j v)).trans hs
  have hs₂ := (SchwartzMap.tsupport_derivCLM_subset ℂ
    (SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v))).trans hs₁
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hu (hs₁ h)),
    image_eq_zero_of_notMem_tsupport (fun h => hu (hs₂ h))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_uniform_derivatives (j : ℕ) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ v u : ℝ,
      ‖localMellinAmplitudeSchwartz j v u‖ ≤ C₀ ∧
      ‖SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v) u‖ ≤ C₁ ∧
      ‖SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (localMellinAmplitudeSchwartz j v)) u‖ ≤ C₂ := by
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,hbound⟩ := exponential_profile_weighted_bounds
    localMellinAmplitudeCutoff (𝓕 localMellinKernelSchwartz) j 3
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro v u
  by_cases hu : u ∈ Icc (-3 : ℝ) 3
  · have hb := hbound v u hu
    have hW : 0 ≤ (1+v^2)^((j : ℝ)/4) := by positivity
    constructor
    · change ‖exponentialProfile localMellinAmplitudeCutoff (𝓕 localMellinKernelSchwartz) v u *
        (((1+v^2)^((j : ℝ)/4) : ℝ) : ℂ)‖ ≤ _
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW,mul_comm] using hb.1
    · rw [local_mellin_amplitude_first,local_mellin_amplitude_second]
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW,mul_comm] using hb.2
  · have hz := local_mellin_amplitude_derivatives_zero j v u hu
    simpa only [show localMellinAmplitudeSchwartz j v u = 0 from local_mellin_amplitude_zero j v u hu,
      hz.1,hz.2,norm_zero] using And.intro hC₀ (And.intro hC₁ hC₂)
end Bounty
end
section
open scoped BigOperators
open MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_integer_interval_as_range (g : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) :
    ∑ n ∈ Icc a b, g n = ∑ n ∈ range (b-a+1).toNat, g (a+n) := by
  symm
  apply sum_bij (fun (n : ℕ) _ => a+(n : ℤ))
  · intro n hn
    rw [mem_range] at hn
    rw [mem_Icc]
    have hcast : ((b-a+1).toNat : ℤ) = b-a+1 := Int.toNat_of_nonneg (by omega)
    constructor <;> omega
  · intro n hn m hm he
    omega
  · intro z hz
    have hz' := mem_Icc.mp hz
    refine ⟨(z-a).toNat, ?_, ?_⟩
    · rw [mem_range]
      omega
    · omega
  · intro n hn
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_first_derivative_sum_bound (f : ℤ → ℝ) (a b k : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hband : ∀ n ∈ Icc a b, (k : ℝ)+δ ≤ f (n+1)-f n ∧
      f (n+1)-f n ≤ (k : ℝ)+1-δ)
    (hmono : MonotoneOn (fun n => f (n+1)-f n) (Set.Icc a b) ∨
      AntitoneOn (fun n => f (n+1)-f n) (Set.Icc a b)) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f n)‖ ≤ 2/δ := by
  by_cases hab : a ≤ b
  · rw [sum_integer_interval_as_range _ hab]
    have hm (n : ℕ) (hn : n < (b-a+1).toNat) : a+(n : ℤ) ∈ Icc a b := by
      rw [mem_Icc]
      have hcast : ((b-a+1).toNat : ℤ) = b-a+1 := Int.toNat_of_nonneg (by omega)
      constructor <;> omega
    apply first_derivative_range_sum_bound (fun n => f (a+(n : ℤ))) _ k hδ hδhalf
    · intro n hn
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using hband _ (hm n hn)
    · rcases hmono with hmon | hmon
      · left
        intro n hn m hm' hnm
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
          hmon (mem_Icc.mp (hm n hn)) (mem_Icc.mp (hm m hm')) (by omega)
      · right
        intro n hn m hm' hnm
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
          hmon (mem_Icc.mp (hm n hn)) (mem_Icc.mp (hm m hm')) (by omega)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab),sum_empty,norm_zero]
    positivity
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_second_derivative_sum_bound (f : ℕ → ℝ) {a b : ℕ} {lam A : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hsep : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, i ≤ j →
      lam*((j : ℝ)-i) ≤ (f (j+1)-f j)-(f (i+1)-f i) ∧
        (f (j+1)-f j)-(f (i+1)-f i) ≤ A*lam*((j : ℝ)-i)) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f n)‖ ≤
      6*(A*((b : ℝ)-a+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  have he := discrete_second_derivative_from_first (d := fun n => f (n+1)-f n)
    (z := fun n => realUnitPhase (f n)) (C := 2) hab hlam hA (by norm_num) hsep
    (fun n _ => (real_unit_phase_norm _).le)
  norm_num only [show (2 : ℝ)+4=6 by norm_num] at he
  apply he
  intro δ hδ hδhalf l r k hl hr hlr hband
  apply nat_first_derivative_sum_bound f l r k hδ hδhalf hband
  intro i hi j hj hij
  have hi' : i ∈ Icc a b := mem_Icc.mpr ⟨hl.trans hi.1,hi.2.trans hr⟩
  have hj' : j ∈ Icc a b := mem_Icc.mpr ⟨hl.trans hj.1,hj.2.trans hr⟩
  have h := (hsep i hi' j hj' hij).1
  have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem second_derivative_sum_bound {f f' f'' : ℝ → ℝ} {a b : ℕ} {lam A : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) (b+1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) (b+1), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Set.Icc (a : ℝ) (b+1), lam ≤ f'' x ∧ f'' x ≤ A*lam) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f n)‖ ≤
      6*(A*((b : ℝ)-a+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  apply nat_second_derivative_sum_bound (fun n => f n) hab hlam hA
  intro i hi j hj hij
  have hi' : (i : ℝ) ∈ Set.Icc (a : ℝ) b := by
    constructor
    · exact_mod_cast (mem_Icc.mp hi).1
    · exact_mod_cast (mem_Icc.mp hi).2
  have hj' : (j : ℝ) ∈ Set.Icc (a : ℝ) b := by
    constructor
    · exact_mod_cast (mem_Icc.mp hj).1
    · exact_mod_cast (mem_Icc.mp hj).2
  simpa only [Nat.cast_add,Nat.cast_one] using
    second_derivative_increment_bounds hf hf' hb hi' hj' (by exact_mod_cast hij)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_real_unit_phase_neg (S : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ n ∈ S, realUnitPhase (-f n)‖ = ‖∑ n ∈ S, realUnitPhase (f n)‖ := by
  have he (x : ℝ) : realUnitPhase (-x) = (starRingEnd ℂ) (realUnitPhase x) := by
    unfold realUnitPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  simp_rw [he]
  rw [← map_sum]
  exact Complex.norm_conj _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem second_derivative_sum_bound_negative {f f' f'' : ℝ → ℝ} {a b : ℕ} {lam A : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) (b+1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) (b+1), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Set.Icc (a : ℝ) (b+1), -A*lam ≤ f'' x ∧ f'' x ≤ -lam) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f n)‖ ≤
      6*(A*((b : ℝ)-a+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  have h := second_derivative_sum_bound hab hlam hA
    (fun x hx => (hf x hx).neg) (fun x hx => (hf' x hx).neg)
    (show ∀ x ∈ Set.Icc (a : ℝ) (b+1), lam ≤ -f'' x ∧ -f'' x ≤ A*lam from by
      intro x hx
      have hb' := hb x hx
      constructor <;> linarith)
  simpa only [Pi.neg_apply,norm_sum_real_unit_phase_neg] using h
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_support_range (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (U : ℝ) (hU : ∀ p ∈ P, (p : ℝ) ≤ U)
    (j N : ℕ) (hN : U ^ j ≤ (N : ℝ)) :
    ∀ n ∈ primePolynomialSupport P j, 1 ≤ n ∧ n ≤ N := by
  intro n hn
  exact ⟨prime_polynomial_support_pos P hP j n hn,
    Nat.cast_le.mp ((prime_polynomial_support_real_le P U hU j n hn).trans hN)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_mean_square_factor_nonneg (N : ℕ) (hN : 1 ≤ N)
    (a b : ℝ) (hab : a ≤ b) :
    0 ≤ (b - a) + 4 * (N : ℝ) * (1 + Real.log N) := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  exact add_nonneg (sub_nonneg.mpr hab)
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg zero_le_one hlog))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_power_mean_square (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (w : P → ℂ)
    (U : ℝ) (hU : ∀ p ∈ P, (p : ℝ) ≤ U) (j N : ℕ)
    (hN : 1 ≤ N) (hUN : U ^ j ≤ (N : ℝ)) (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b,
      ‖(∑ p : P, w p * Complex.exp (((Real.log (p.val : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ j‖ ^ 2) ≤
      ((b - a) + 4 * (N : ℝ) * (1 + Real.log N)) *
        (j.factorial : ℝ) * (∑ p : P, ‖w p‖ ^ 2) ^ j := by
  have hexp : (fun t : ℝ =>
      ‖(∑ p : P, w p * Complex.exp (((Real.log (p.val : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ j‖ ^ 2) =
      (fun t : ℝ => ‖∑ n ∈ primePolynomialSupport P j, primePolynomialCoefficient P w j n *
        Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2) := by
    funext t
    rw [prime_polynomial_power_exp_log P hP w j t]
  rw [hexp]
  have hm := dirichlet_polynomial_mean_square (primePolynomialSupport P j)
    (primePolynomialCoefficient P w j) N a b hab (prime_polynomial_support_range P hP U hU j N hUN)
  have hc := mul_le_mul_of_nonneg_left (prime_polynomial_coefficients_sq_le_factorial P hP w j)
    (prime_polynomial_mean_square_factor_nonneg N hN a b hab)
  exact hm.trans (by simpa only [mul_assoc] using hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_power_hasDerivAt (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (w : P → ℂ) (j : ℕ) (t : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        (∑ p : P, w p * Complex.exp (((Real.log (p.val : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ j)
      (∑ n ∈ primePolynomialSupport P j,
        (primePolynomialCoefficient P w j n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)) t := by
  have hexp : (fun t : ℝ =>
      (∑ p : P, w p * Complex.exp (((Real.log (p.val : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ j) =
      (fun t : ℝ => ∑ n ∈ primePolynomialSupport P j, primePolynomialCoefficient P w j n *
        Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)) :=
    funext (prime_polynomial_power_exp_log P hP w j)
  rw [hexp]
  exact dirichlet_polynomial_hasDerivAt _ _ t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_polynomial_power_derivative_mean_square (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (w : P → ℂ)
    (U : ℝ) (hU : ∀ p ∈ P, (p : ℝ) ≤ U) (j N : ℕ)
    (hN : 1 ≤ N) (hUN : U ^ j ≤ (N : ℝ)) (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, ‖∑ n ∈ primePolynomialSupport P j,
      (primePolynomialCoefficient P w j n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ((b - a) + 4 * (N : ℝ) * (1 + Real.log N)) * (Real.log N) ^ 2 *
        (j.factorial : ℝ) * (∑ p : P, ‖w p‖ ^ 2) ^ j := by
  have hs := prime_polynomial_support_range P hP U hU j N hUN
  have hm := dirichlet_polynomial_mean_square (primePolynomialSupport P j)
    (fun n => primePolynomialCoefficient P w j n * ((Real.log (n : ℝ) : ℂ) * Complex.I))
    N a b hab hs
  have he := (dirichlet_derivative_coefficient_energy (primePolynomialSupport P j)
    (primePolynomialCoefficient P w j) N hs).trans
    (mul_le_mul_of_nonneg_left (prime_polynomial_coefficients_sq_le_factorial P hP w j)
      (sq_nonneg _))
  exact hm.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left he (prime_polynomial_mean_square_factor_nonneg N hN a b hab))
end Bounty
end
section
open scoped BigOperators
open Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_dirichlet_unit_interval_suprema (indices : Finset ℤ)
    (support : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) {a b U E : ℝ}
    (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hleft : ∀ j ∈ indices, a ≤ (j : ℝ))
    (hright : ∀ j ∈ indices, (j : ℝ) + 1 ≤ b) (hwidth : b - a ≤ N)
    (hkernel : ∀ z : ℝ, |z| ≤ N →
      ‖∑ n ∈ support, Complex.exp ((Real.log (n : ℝ) * z : ℝ) * Complex.I)‖ ≤
        U / (1 + |z|) + E) :
    (∑ j ∈ indices, unitIntervalEnergySup
      (fun t => ∑ n ∈ support, c n * Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)) j) ≤
      (3 * U * (1 + 2 * (1 + Real.log N)) + (indices.card : ℝ) * E) *
        ∑ n ∈ support, ‖c n‖ ^ 2 := by
  classical
  let F : ℝ → ℂ := fun t => ∑ n ∈ support,
    c n * Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)
  have hF : Continuous F := by dsimp [F]; fun_prop
  choose point hpoint hvalue using exists_unit_interval_energy_max F hF
  have hspan (i : ℤ) (hi : i ∈ indices) (j : ℤ) (hj : j ∈ indices) :
      |point i - point j| ≤ N := by
    have hi0 := (hpoint i).1
    have hi1 := (hpoint i).2
    have hj0 := (hpoint j).1
    have hj1 := (hpoint j).2
    exact abs_le.mpr ⟨by linarith [hleft i hi, hright j hj],
      by linarith [hright i hi, hleft j hj]⟩
  have hclass (r : Fin 3) :
      (∑ j ∈ indices.filter (fun j => unitIntervalResidue j = r), unitIntervalEnergySup F j) ≤
      (U * (1 + 2 * (1 + Real.log N)) +
        ((indices.filter (fun j => unitIntervalResidue j = r)).card : ℝ) * E) *
        ∑ n ∈ support, ‖c n‖ ^ 2 := by
    simp_rw [hvalue]
    exact sparse_dirichlet_polynomial_energy _ point support c N hU hE
      (fun i hi j hj hij => unit_interval_residue_separated (hpoint i) (hpoint j)
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij)
      (fun i hi j hj => hspan i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      hkernel
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) => hclass r)
  have hcard : (∑ r : Fin 3, ((indices.filter (fun j => unitIntervalResidue j = r)).card : ℝ)) =
      (indices.card : ℝ) := by exact_mod_cast unit_interval_residue_card_sum indices
  have hfiber : (∑ r : Fin 3, ∑ j ∈ indices.filter (fun j => unitIntervalResidue j = r),
      unitIntervalEnergySup F j) = ∑ j ∈ indices, unitIntervalEnergySup F j :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hfiber, ← Finset.sum_mul, Finset.sum_add_distrib] at hsum
  simp_rw [← Finset.sum_mul] at hsum
  rw [hcard] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_assoc] using hsum
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_logarithmic_phase_hasDerivAt
    (q a u x : ℝ) (hq : 0 < q) (hx : 0 < x+a/q) :
    HasDerivAt (fun y => u * Real.log (q*y+a))
      (logarithmicDerivativeChain u (a/q) 1 x) x := by
  have heq : q*x+a = q*(x+a/q) := by field_simp
  have hpos : 0 < q*x+a := by rw [heq]; positivity
  have h := ((((hasDerivAt_id x).const_mul q).add_const a).log (ne_of_gt hpos)).const_mul u
  simp only [logarithmicDerivativeChain, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, Nat.zero_add, pow_one]
  simp only [id_eq, mul_one] at h
  apply h.congr_deriv
  rw [heq]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_affine_logarithmic_phase_derivatives
    (hs : List ℝ) (q a u x : ℝ) (hq : 0 < q)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (hx : 0 < x+a/q) :
    HasDerivAt (mixedForwardDifference hs (fun y => u * Real.log (q*y+a)))
      (mixedForwardDifference hs (logarithmicDerivativeChain u (a/q) 1) x) x ∧
    HasDerivAt (mixedForwardDifference hs (logarithmicDerivativeChain u (a/q) 1))
      (mixedForwardDifference hs (logarithmicDerivativeChain u (a/q) 2) x) x := by
  constructor
  · apply mixed_forward_difference_hasDerivAt hs _ _ (-(a/q)) hhs
    · intro y hy
      exact affine_logarithmic_phase_hasDerivAt q a u y hq (by linarith)
    · linarith
  · exact mixed_logarithmic_difference_hasDerivAt hs u (a/q) 1 x hhs hx
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_phase_iterated_van_der_corput
    (A B H : ℤ) (m : ℕ) (T : ℝ) (φ : ℝ → ℝ)
    (hAB : A ≤ B) (hH : 1 ≤ H) (hHN : H ≤ B-A+1) (hT : 0 ≤ T)
    (hterminal : ∀ hs : List ℤ, hs.length = m →
      (∀ h ∈ hs, 1 ≤ h ∧ h < H) →
      ∀ a b : ℤ, A ≤ a → b ≤ B →
      ‖∑ n ∈ Icc a b, Complex.exp
        ((mixedForwardDifference (hs.map (fun h : ℤ => (h:ℝ))) φ (n:ℝ):ℂ)*Complex.I)‖ ≤
        ((B-A+1:ℤ):ℝ)*T) :
    ∀ a b : ℤ, A ≤ a → b ≤ B →
      ‖∑ n ∈ Icc a b, Complex.exp ((φ (n:ℝ):ℂ)*Complex.I)‖ ≤
        ((B-A+1:ℤ):ℝ)*vanDerCorputScalarBound (H:ℝ) T m := by
  induction m generalizing φ with
  | zero =>
    intro a b ha hb
    simpa only [List.length_nil, List.map_nil, mixedForwardDifference,
      vanDerCorputScalarBound] using hterminal [] rfl (by simp) a b ha hb
  | succ m ih =>
    intro a b ha hb
    let N : ℝ := ((B-A+1:ℤ):ℝ)
    let V : ℝ := vanDerCorputScalarBound (H:ℝ) T m
    have hN : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < B-A+1)
    have hHr : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hV : 0 ≤ V := van_der_corput_scalar_bound_nonneg _ _ hT _
    have hdiff (h : ℤ) (hh : h ∈ Icc (1:ℤ) (H-1)) :
        ‖∑ n ∈ Icc a (b-h), Complex.exp
          (((φ ((n:ℝ)+(h:ℝ))-φ (n:ℝ)):ℂ)*Complex.I)‖ ≤ N*V := by
      simp only [← Complex.ofReal_sub]
      apply ih (φ := fun x => φ (x+(h:ℝ))-φ x)
      · intro hs hlen hshifts c d hc hd
        have hlen' : (hs++[h]).length = m+1 := by simp [hlen]
        have hshifts' : ∀ k ∈ hs++[h], 1 ≤ k ∧ k < H := by
          intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · exact hshifts k hk
          · have heq : k = h := by simpa using hk
            subst k
            have hh' := mem_Icc.mp hh
            omega
        have he := hterminal (hs++[h]) hlen' hshifts' c d hc hd
        simpa only [List.map_append, List.map_cons, List.map_nil,
          mixed_forward_difference_append, mixedForwardDifference] using he
      · exact ha
      · have hh' := mem_Icc.mp hh
        omega
    have hsumbound :
        (∑ h ∈ Icc (1:ℤ) (H-1), ‖∑ n ∈ Icc a (b-h), Complex.exp
          (((φ ((n:ℝ)+(h:ℝ))-φ (n:ℝ)):ℂ)*Complex.I)‖) ≤ (H:ℝ)*(N*V) := by
      calc
        _ ≤ ∑ _h ∈ Icc (1:ℤ) (H-1), N*V := sum_le_sum hdiff
        _ = ((H:ℝ)-1)*(N*V) := by
          rw [sum_const, nsmul_eq_mul]
          congr 1
          have hc := Int.card_Icc_of_le (a := 1) (b := H-1) (by omega)
          have heq : H-1+1-1 = H-1 := by ring
          rw [heq] at hc
          exact_mod_cast hc
        _ ≤ (H:ℝ)*(N*V) := by nlinarith
    have hvdc := integer_phase_van_der_corput_subinterval A B a b H φ hAB ha hb hH hHN
    have hsq : ‖∑ n ∈ Icc a b, Complex.exp ((φ (n:ℝ):ℂ)*Complex.I)‖^2 ≤
        N^2*(2/(H:ℝ)+4*V) := by
      calc
        _ ≤ 2*N^2/(H:ℝ)+(4*N/(H:ℝ))*((H:ℝ)*(N*V)) :=
          hvdc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumbound (by positivity)))
        _ = _ := by field_simp
    have hbase : 0 ≤ 2/(H:ℝ)+4*V := by positivity
    have hsqrt : (N*Real.sqrt (2/(H:ℝ)+4*V))^2 = N^2*(2/(H:ℝ)+4*V) := by
      rw [mul_pow, Real.sq_sqrt hbase]
    have hnonneg : 0 ≤ N*Real.sqrt (2/(H:ℝ)+4*V) := by positivity
    change _ ≤ N*Real.sqrt (2/(H:ℝ)+4*V)
    nlinarith [norm_nonneg (∑ n ∈ Icc a b, Complex.exp ((φ (n:ℝ):ℂ)*Complex.I))]
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (L : PhysicalMarkLists P J ell)
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (p : PhysicalPrime P)
include G sharedInstance1 P J ell C L hprime hdis p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_dvd_shared_factor  :
    p.2.val ∣ physicalSharedFactor C L ↔ p ∈ physicalSharedPrimes C L := by
  classical
  have hp := hprime p.1 _ p.2.property
  constructor
  · intro hd
    obtain ⟨a, _, ha⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have he : p.2.val = (L a.1 (Sum.inl a.2.val)).val :=
      ((Nat.dvd_prime (hprime a.1 _ (L a.1 (Sum.inl a.2.val)).property)).mp ha).resolve_left hp.ne_one
    have htag : p = ⟨a.1, L a.1 (Sum.inl a.2.val)⟩ :=
      physical_prime_value_injective hdis he
    rw [htag, mem_physical_shared_primes]
    exact ⟨Sum.inl a.2.val,
      (physical_mem_shared_slots_iff _ _).mpr ⟨a.2.val, (mem_sdiff.mp a.2.property).2, rfl⟩, rfl⟩
  · intro hm
    obtain ⟨s, hs, he⟩ := (mem_physical_shared_primes C L p).mp hm
    obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff _ _).mp hs
    rw [← he]
    exact dvd_prod_of_mem (fun a : PhysicalSharedIndex C => (L a.1 (Sum.inl a.2.val)).val)
      (mem_univ ⟨p.1, ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_dvd_shared_mul  (w : ℤ) :
    (p.2.val : ℤ) ∣ (physicalSharedFactor C L : ℤ) * w ↔
      p ∈ physicalSharedPrimes C L ∨ (p.2.val : ℤ) ∣ w := by
  rw [(Nat.prime_iff_prime_int.mp (hprime p.1 _ p.2.property)).dvd_mul,
    Int.natCast_dvd_natCast, physical_prime_dvd_shared_factor C L hprime hdis]
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def endpointFourConvolution (δ α β γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, δ d * endpointTripleConvolution α β γ (n / d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_sum_eq_divisor_convolution (S : Finset ℕ) (δ f : ℕ → ℂ)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ S, if p ∣ n then δ p * f (n / p) else 0) =
      ∑ p ∈ n.divisors, (if p ∈ S then δ p else 0) * f (n / p) := by
  classical
  have hs : S.filter (fun p => p ∣ n) = n.divisors.filter (fun p => p ∈ S) := by
    ext p
    constructor
    · intro h
      obtain ⟨hp, hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hp⟩
    · intro h
      obtain ⟨hd, hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hp, (Nat.mem_divisors.mp hd).1⟩
  rw [← sum_filter, hs, sum_filter]
  simp only [ite_mul, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_peel_weighted_triple_convolution (S Q : Finset ℕ) (δ W α β γ : ℕ → ℂ)
    (hW : ∀ a d : ℕ, d ≠ 0 → Disjoint d.primeFactors Q → W (a * d) = W a)
    (hα : ∀ d, ¬ Disjoint d.primeFactors Q → α d = 0)
    (hβ : ∀ d, ¬ Disjoint d.primeFactors Q → β d = 0)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ S, if p ∣ n then δ p *
      (W (n / p) * invariantTripleEndpoint Q α β γ (n / p)) else 0) =
      endpointFourConvolution (fun p => if p ∈ S then δ p else 0) α β
        (fun r => W r * γ (primePoolFreePart Q r)) n := by
  classical
  unfold endpointFourConvolution
  rw [← prime_sum_eq_divisor_convolution S δ _ hn]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∣ n
  · rw [if_pos hp, if_pos hp]
    congr 1
    apply weighted_invariant_triple_convolution Q W α β γ hW hα hβ
    intro hz
    have he := Nat.mul_div_cancel' hp
    rw [hz, mul_zero] at he
    exact hn he.symm
  · rw [if_neg hp, if_neg hp]
end Bounty
end
section
open Finset Set MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_times_measurable (s : Finset ℕ) (coeff : s → ℂ)
    (η R : ℝ) : MeasurableSet (primeExceptionalTimes s coeff η R) := by
  have hp : Continuous (primeReciprocalPolynomial s coeff) := by
    unfold primeReciprocalPolynomial
    fun_prop
  exact (isClosed_le continuous_abs continuous_const).measurableSet.inter
    (isOpen_lt continuous_const hp.norm).measurableSet
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_times_covered (s : Finset ℕ) (coeff : s → ℂ)
    (η R : ℝ) :
    ∀ t ∈ primeExceptionalTimes s coeff η R,
      ∃ j ∈ primeExceptionalIntervals s coeff η R,
        t ∈ Icc (j : ℝ) ((j : ℝ) + 1) := by
  intro t ht
  have hunit : t ∈ Icc ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ) + 1) :=
    ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  refine ⟨⌊t⌋, ?_, hunit⟩
  exact (mem_primeExceptionalIntervals s coeff η R ⌊t⌋).mpr ⟨t, hunit, ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_integral_le_unit_suprema (s : Finset ℕ) (coeff : s → ℂ)
    (η R : ℝ) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in primeExceptionalTimes s coeff η R, ‖F t‖ ^ 2) ≤
      ∑ j ∈ primeExceptionalIntervals s coeff η R, unitIntervalEnergySup F j :=
  exceptional_integral_le_unit_suprema (primeExceptionalIntervals s coeff η R)
    (primeExceptionalTimes s coeff η R) (prime_exceptional_times_measurable s coeff η R)
    F hF (prime_exceptional_times_covered s coeff η R)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_reciprocal_polynomial_norm_le (s : Finset ℕ) (coeff : s → ℂ)
    {P B : ℝ} (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hband : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hcoeff : ∀ p : s, ‖coeff p‖ ≤ B) (t : ℝ) :
    ‖primeReciprocalPolynomial s coeff t‖ ≤ 2 * B := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  unfold primeReciprocalPolynomial
  calc
    _ ≤ ∑ p : s, ‖(coeff p / (p.val : ℂ)) *
        Complex.exp (((Real.log (p.val : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ _p : s, B / P := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_natCast]
      exact div_le_div₀ hB (hcoeff p) hP0 (hband p.val p.property).1
    _ = (s.card : ℝ) * (B / P) := by simp
    _ ≤ (2 * P) * (B / P) :=
      mul_le_mul_of_nonneg_right (nat_dyadic_card_le s P hP hband) (div_nonneg hB hP0.le)
    _ = 2 * B := by field_simp
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_reciprocal_polynomial_eq_harmonic_sum
    (s : Finset ℕ) (δ : ℕ → ℂ) (u : ℝ) :
    primeReciprocalPolynomial s (fun p => δ p.val) u =
      ∑ p ∈ s, δ p*harmonicMellinWeight u p := by
  unfold primeReciprocalPolynomial
  rw [← sum_coe_sort s (fun p => δ p*harmonicMellinWeight u p)]
  apply sum_congr rfl
  intro p _
  unfold harmonicMellinWeight
  have he : ((Real.log (p.val : ℝ)*u : ℝ) : ℂ)*Complex.I =
      Complex.I*((u*Real.log (p.val : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_small_prime_factor_data {c : ℝ} (hc : 0 < c) :
    ∃ Bcoeff : ℝ, 1 ≤ Bcoeff ∧ ∀ᶠ L : ℝ in atTop,
      ∀ g ∈ candidateSmallPIndices c L, ∀ (s : Finset ℕ) (P : ℝ),
      s ⊆ candidatePBand (c*L) g → s.Nonempty →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      (∀ p ∈ s, p.Prime) ∧
      Real.exp (L^(1/10 : ℝ))/2 ≤ P ∧ P ≤ Real.exp (L^(1/5 : ℝ)) ∧
      ∀ θ : ℕ → ℂ, (∀ p ∈ s, ‖θ p‖ ≤ 1) →
        ∀ p : s, ‖(1 / (((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*θ p.val‖ ≤ Bcoeff := by
  obtain ⟨v,V,hv,_,hgroups⟩ := eventually_candidate_P_groups
    (α := (1/10 : ℝ)) (β := (1/5 : ℝ)) hc (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max 1 (1/v),le_max_left _ _,?_⟩
  filter_upwards [hgroups] with L hg
  intro g hgin s P hs hne hband
  have hdata := hg.2.2.2 g hgin
  obtain ⟨p,hp⟩ := hne
  have hpdata := hdata.2.2 p (hs hp)
  have hpband := hband p hp
  refine ⟨(fun p hp => (hdata.2.2 p (hs hp)).1),by linarith [hpdata.2.1],
    hpband.1.trans hpdata.2.2,?_⟩
  intro θ hθ p
  have hmass := hdata.1
  have hmasspos : 0 < ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ) := hv.trans_le hmass
  rw [norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmasspos]
  calc
    _ ≤ 1/v*1 := mul_le_mul (one_div_le_one_div_of_le hv hmass) (hθ p.val p.property)
      (norm_nonneg _) (by positivity)
    _ ≤ max 1 (1/v) := by simpa only [mul_one] using le_max_right 1 (1/v)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_scaled_position_sum {s : ℤ} (hs : s ≠ 0)
    (Z positions : Finset ℤ) (hcover : ∀ z ∈ Z, s * z ∈ positions) (F : ℤ → ℂ) :
    (∑ n ∈ positions, if s ∣ n ∧ n / s ∈ Z then F (n / s) else 0) =
      ∑ z ∈ Z, F z := by
  have hsub : Z.image (fun z => s * z) ⊆ positions := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
    exact hcover z hz
  have ho : ∀ n ∈ positions, n ∉ Z.image (fun z => s * z) →
      (if s ∣ n ∧ n / s ∈ Z then F (n / s) else 0) = 0 := by
    intro n _ hn
    apply if_neg
    rintro ⟨hd, hz⟩
    exact hn (mem_image.mpr ⟨n / s, hz, Int.mul_ediv_cancel' hd⟩)
  rw [← sum_subset hsub ho]
  rw [sum_image]
  · apply sum_congr rfl
    intro z hz
    have he : s * z / s = z := by exact Int.mul_ediv_cancel_left z hs
    rw [he, if_pos ⟨dvd_mul_right s z, hz⟩]
  · intro a _ b _ hab
    exact mul_left_cancel₀ hs hab
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutSlotMap {J ell : ℕ} (C : Finset (Fin J)) :
    ↥(univ \ C) ⊕ Fin (ell + C.card) → PhysicalSlots J ell :=
  Sum.elim (fun j => Sum.inl j.val) (fun j => (physicalGroupUnsharedIndex C j).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_slot_map_bijective {J ell : ℕ} (C : Finset (Fin J)) :
    Function.Bijective (physicalCutSlotMap (ell := ell) C) := by
  constructor
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hab))
      | inr b =>
        have hs : Sum.inl a.val ∈ physicalSharedSlots (ell := ell) C :=
          (physical_mem_shared_slots_iff C _).mpr ⟨a.val, (mem_sdiff.mp a.property).2, rfl⟩
        have hn := (physicalGroupUnsharedIndex (ell := ell) C b).property
        change Sum.inl a.val = (physicalGroupUnsharedIndex C b).val at hab
        rw [hab] at hs
        exact False.elim ((mem_compl.mp hn) hs)
    | inr a =>
      cases b with
      | inl b =>
        have hs : Sum.inl b.val ∈ physicalSharedSlots (ell := ell) C :=
          (physical_mem_shared_slots_iff C _).mpr ⟨b.val, (mem_sdiff.mp b.property).2, rfl⟩
        have hn := (physicalGroupUnsharedIndex (ell := ell) C a).property
        change (physicalGroupUnsharedIndex C a).val = Sum.inl b.val at hab
        rw [← hab] at hs
        exact False.elim ((mem_compl.mp hn) hs)
      | inr b =>
        exact congrArg Sum.inr ((physicalGroupUnsharedIndex C).injective (Subtype.ext hab))
  · intro s
    by_cases hs : s ∈ physicalSharedSlots (ell := ell) C
    · obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff C s).mp hs
      exact ⟨Sum.inl ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩, rfl⟩
    · have hu : s ∈ physicalUnsharedSlots (ell := ell) C := mem_compl.mpr hs
      refine ⟨Sum.inr ((physicalGroupUnsharedIndex C).symm ⟨s, hu⟩), ?_⟩
      exact congrArg Subtype.val ((physicalGroupUnsharedIndex C).apply_symm_apply ⟨s, hu⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutSlotEquiv {J ell : ℕ} (C : Finset (Fin J)) :
    ↥(univ \ C) ⊕ Fin (ell + C.card) ≃ PhysicalSlots J ell :=
  Equiv.ofBijective (physicalCutSlotMap C) (physical_cut_slot_map_bijective C)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_avoids_shared_unshared_iff
    {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (L : PhysicalMarkLists P J ell) :
    physicalAuxAvoids C aux L ↔
      (∀ g (j : C g) (s : ↥(univ \ C g)), aux g j ≠ L g (Sum.inl s.val)) ∧
      (∀ g (j : C g) (u : Fin (ell + (C g).card)),
        aux g j ≠ physicalGroupUnsharedEmbedding C L g u) := by
  constructor
  · intro h
    exact ⟨fun g j s => h g j (Sum.inl s.val),
      fun g j u => h g j (physicalGroupUnsharedIndex (C g) u).val⟩
  · rintro ⟨hs, hu⟩ g j s
    by_cases hmem : s ∈ physicalUnsharedSlots (C g)
    · intro he
      exact hu g j ((physicalGroupUnsharedIndex (C g)).symm ⟨s, hmem⟩)
        (he.trans (physical_unshared_coordinate_embedding C L g s hmem).symm)
    · have hshared : s ∈ physicalSharedSlots (C g) := by
        simpa only [physicalUnsharedSlots, mem_compl, not_not] using hmem
      obtain ⟨v, hv, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hshared
      exact hs g j ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_weight_natAbs
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (L : PhysicalMarkLists P J ell) (q : ℝ) (n : ℤ) :
    physicalVertexWeight L q (n.natAbs : ℤ) = physicalVertexWeight L q n := by
  classical
  simp only [physicalVertexWeight, physicalOmega, physicalDivisorPool, Int.dvd_natAbs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_weight_scaled_natAbs
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (L : PhysicalMarkLists P J ell) (q : ℝ) (s : ℕ) (n : ℤ) :
    physicalVertexWeight L q ((s : ℤ) * (n.natAbs : ℤ)) =
      physicalVertexWeight L q ((s : ℤ) * n) := by
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] using
    physical_vertex_weight_natAbs L q ((s : ℤ) * n)
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
include G sharedInstance1 P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_weight_mul
    (L : PhysicalMarkLists P J ell) (r : PhysicalResidues P) (a b : ℝ) :
    physicalResidueVertexWeight L a r * physicalResidueVertexWeight L b r =
      physicalResidueVertexWeight L (a * b) r := by
  unfold physicalResidueVertexWeight
  split_ifs <;> simp only [mul_pow, prod_mul_distrib, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_endpoint_square
    (L : PhysicalMarkLists P J ell) (r : PhysicalResidues P) {q : ℝ} (hq : 0 ≤ q) :
    physicalResidueVertexWeight L (Real.sqrt q) r ^ 2 = physicalResidueVertexWeight L q r := by
  rw [pow_two, physical_residue_vertex_weight_mul, Real.mul_self_sqrt hq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_endpoint_schedule_product
    (L : ℕ → PhysicalMarkLists P J ell) (r : ℕ → PhysicalResidues P)
    {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    (∏ j ∈ range (N + 1), physicalResidueVertexWeight (L j) (Real.sqrt q) (r j) *
      physicalResidueVertexWeight (L (j + 1)) (Real.sqrt q) (r (j + 1))) =
    ∏ j ∈ range (N + 2), physicalResidueVertexWeight (L j)
      (physicalEndpointSchedule q (N + 1) j) (r j) := by
  rw [adjacent_endpoint_product, range_product_endpoints]
  simp only [physical_residue_endpoint_square _ _ hq]
  have h0 : physicalEndpointSchedule q (N + 1) 0 = Real.sqrt q := by simp [physicalEndpointSchedule]
  have ht : physicalEndpointSchedule q (N + 1) (N + 1) = Real.sqrt q := by simp [physicalEndpointSchedule]
  rw [h0, ht]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hjN := mem_range.mp hj
  have hne0 : j + 1 ≠ 0 := by omega
  have hnet : j + 1 ≠ N + 1 := by omega
  simp only [physicalEndpointSchedule, hne0, hnet, or_self, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_permuted_endpoint_product
    (L : ℕ → PhysicalMarkLists P J ell) (r : ℕ → PhysicalResidues P)
    (σ τ : ℕ → PhysicalPermutations G J ell) {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    (∏ j ∈ range (N + 1),
      physicalResidueVertexWeight (physicalPermuteLabels (σ j) (L j)) (Real.sqrt q) (r j) *
      physicalResidueVertexWeight (physicalPermuteLabels (τ j) (L (j + 1))) (Real.sqrt q) (r (j + 1))) =
    ∏ j ∈ range (N + 2), physicalResidueVertexWeight (L j)
      (physicalEndpointSchedule q (N + 1) j) (r j) := by
  simp only [physical_small_vertex_permutation]
  exact physical_residue_endpoint_schedule_product L r hq N
end
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_shared_error_polynomial_decay {c v A B : ℝ} (hc : 0 < c) (hv : 0 < v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (E F D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G] (J : ℕ) (C : G → Finset (Fin J)) (V : G → ℝ)
      (T H Pmin : ℝ),
      (∀ g, v ≤ V g) → (J * Fintype.card G : ℕ) ≤ A * Real.log L →
      0 ≤ T → T ≤ B * L^F → 0 ≤ H → H ≤ L ^ E → Real.exp (L ^ c) ≤ Pmin →
      (∑ g : G, (J - (C g).card : ℕ) * T / (V g * Pmin)) *
        (H + H / (1 / 2 : ℝ) ^ (2 * ∑ g : G, (J - (C g).card))) ≤ L ^ (-D) := by
  let e : ℝ := A * Real.log 4
  let C0 : ℝ := A * B / v
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  filter_upwards [eventually_polynomial_div_exp_power hc (2*C0) (1+F+E+e) D,
    eventually_ge_atTop (1 : ℝ)] with L hdec hL
  intro G _ J C V T H Pmin hV hJ hT hTL hH hHL hPmin
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < Pmin := (Real.exp_pos _).trans_le hPmin
  have hJL : ((J * Fintype.card G : ℕ) : ℝ) ≤ A * L :=
    hJ.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) hA)
  have hδ : (∑ g : G, (J - (C g).card : ℕ) * T / (V g * Pmin)) ≤
      C0 * L^(1+F) / Real.exp (L^c) := by
    calc
      _ ≤ (Fintype.card G : ℝ) * J * T / (v * Pmin) :=
        physical_shared_error_uniform_bound C V hv hP0 hT hV
      _ ≤ (A*L) * (B*L^F) / (v * Real.exp (L^c)) := by
        have hjn : (Fintype.card G : ℝ) * J ≤ A*L := by
          simpa only [Nat.cast_mul, mul_comm] using hJL
        apply div_le_div₀ (by positivity)
          (mul_le_mul hjn hTL hT (by positivity))
          (mul_pos hv (Real.exp_pos _))
          (mul_le_mul_of_nonneg_left hPmin hv.le)
      _ = _ := by
        rw [Real.rpow_add hL0, Real.rpow_one]
        dsimp only [C0]
        field_simp
  have hother : H + H / (1 / 2 : ℝ) ^ (2 * ∑ g : G, (J - (C g).card)) ≤
      2 * L^E * L^e := by
    calc
      _ ≤ 2 * H * (4 : ℝ) ^ (J * Fintype.card G) := physical_shared_half_overlap_bound C hH
      _ ≤ 2 * L^E * L^e :=
        mul_le_mul (mul_le_mul_of_nonneg_left hHL (by norm_num))
          (by simpa only [Nat.mul_one, Nat.cast_one, mul_one] using
            (four_pow_length_le_rpow (n := 1) hL0 hJ)) (by positivity) (by positivity)
  calc
    _ ≤ (C0 * L^(1+F) / Real.exp (L^c)) * (2 * L^E * L^e) :=
      mul_le_mul hδ hother (by positivity) (by positivity)
    _ = (2*C0) * L^(1+F+E+e) / Real.exp (L^c) := by
      simp only [Real.rpow_add hL0]
      ring
    _ ≤ _ := hdec
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedPrimeRestriction {G : Type*} [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (A B T : Finset (RepeatedBigFlatIndex G J ell)) (hT : T ⊆ A ∪ B)
    (S : Finset G) (hS : ∀ i ∈ T, i.1 ∈ S)
    (u : GroupMarkedLists (fun g : S => P g.val)
      (fun g : S => ell + (repeatedBigAuxCut A B g.val).card)) : ∀ i : T, P i.val.1 :=
  fun i => u ⟨i.val.1, hS i.val i.property⟩
    ((physicalGroupUnsharedIndex (repeatedBigAuxCut A B i.val.1)).symm
      ⟨i.val.2, repeated_big_aux_union_unshared A B i.val (hT i.property)⟩)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_map
    {I K L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (update : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (tag : I → K) (ks : List I) (l : L) (x : X)
    (p : FiniteEventPath (fun i => E (tag i)) (fun i => target (tag i)) ks x) :
    deterministicLedgerPhase (fun i => E (tag i)) (fun i => target (tag i))
        (fun i => update (tag i)) (fun i => phase (tag i)) ks l x p =
      deterministicLedgerPhase E target update phase (ks.map tag) l x
        (finiteEventPathMapEquiv E target tag ks x p) := by
  induction ks generalizing l x with
  | nil => rfl
  | cons i ks ih =>
    rcases p with ⟨e, p⟩
    exact congrArg (phase (tag i) l x e * ·)
      (ih (update (tag i) l x e) (target (tag i) x e) p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_schedule_product
    {L X : Type*} (E : ℕ → X → Type*) (target : ∀ i x, E i x → X)
    (update : ∀ i, L → (x : X) → E i x → L)
    (phase : ∀ i, L → (x : X) → E i x → ℂ)
    (m : ℕ) (x : X) (p : FiniteEventPath E target (List.range m) x)
    (l : Fin (m + 1) → L)
    (hstep : ∀ i : Fin m, update i.val (l i.castSucc)
      (finiteScheduleOccurrence E target m x p i).1
      (finiteScheduleOccurrence E target m x p i).2 = l i.succ) :
    deterministicLedgerPhase E target update phase (List.range m) (l 0) x p =
      ∏ i : Fin m, phase i.val (l i.castSucc)
        (finiteScheduleOccurrence E target m x p i).1
        (finiteScheduleOccurrence E target m x p i).2 := by
  let lf : Fin ((List.range m).length + 1) → L :=
    fun i => l ⟨i.val, by simpa only [List.length_range] using i.isLt⟩
  have hs (i : Fin (List.range m).length) :
      update ((List.range m).get i) (lf i.castSucc)
        (finiteEventPathOccurrence E target (List.range m) x p i).1
        (finiteEventPathOccurrence E target (List.range m) x p i).2 = lf i.succ := by
    let j : Fin m := ⟨i.val, by simpa only [List.length_range] using i.isLt⟩
    exact (finite_schedule_occurrence_apply E target
      (fun t y e => update t (lf i.castSucc) y e) m x p j).symm.trans (hstep j)
  have h := deterministic_ledger_phase_eq_product E target update phase (List.range m) x p lf hs
  change deterministicLedgerPhase E target update phase (List.range m) (lf 0) x p = _
  rw [h]
  let F : Fin m → ℂ := fun i => phase i.val (l i.castSucc)
    (finiteScheduleOccurrence E target m x p i).1 (finiteScheduleOccurrence E target m x p i).2
  change _ = ∏ i : Fin m, F i
  rw [← (finCongr (show (List.range m).length = m from List.length_range)).prod_comp F]
  apply prod_congr rfl
  intro i _
  exact (finite_schedule_occurrence_apply E target
    (fun t y e => phase t (lf i.castSucc) y e) m x p
      ((finCongr (show (List.range m).length = m from List.length_range)) i)).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_norm
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1) (x : ℝ) :
    ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB x‖ ≤ 1 := by
  unfold physicalAuxFourierMultiplier
  calc
    _ ≤ ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        ‖(physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
          bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
          bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
          fourier (-(k * (∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)))
            (x : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        physicalAuxMass V (repeatedBigAuxCut A B) aux := by
      apply sum_le_sum
      intro aux _
      have hμ := physical_aux_mass_nonneg V (repeatedBigAuxCut A B)
        (fun g => (hV g).le) aux
      have hf (n : ℤ) : ‖fourier n (x : AddCircle (1 : ℝ))‖ = 1 := by
        rw [fourier_apply, Circle.norm_coe]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ, hf,
        mul_one]
      calc
        _ ≤ physicalAuxMass V (repeatedBigAuxCut A B) aux * 1 * 1 := by
          gcongr
          · exact hA _
          · exact hB _
        _ = _ := by ring
    _ = 1 := physical_aux_mass_sum V (repeatedBigAuxCut A B) hV hMass
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_product_test_energy_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ)
    (hV : ∀ i, 0 < V i) (hMass : ∀ i, ∑ p ∈ P i, 1 / (p : ℝ) = V i)
    (b : (∀ i, P i) → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) :
    (∑ x, finiteProductWeight (physicalLabelLaw V) x * ‖b x‖^2) ≤ 1 := by
  calc
    _ ≤ ∑ x, finiteProductWeight (physicalLabelLaw V) x := by
      apply sum_le_sum
      intro x _
      have hw : 0 ≤ finiteProductWeight (physicalLabelLaw V) x :=
        prod_nonneg (fun i _ => physical_label_law_nonneg V (fun i => (hV i).le) i (x i))
      have he : ‖b x‖^2 ≤ 1 := by nlinarith [norm_nonneg (b x), hb x]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he hw
    _ = 1 := finite_product_weight_sum_one _
      (fun i => physical_label_law_sum V i (hV i) (hMass i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_dyadic_bound
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1)
    (U W : ℕ) (hUpos : 0 < U) (hWpos : 0 < W)
    (hArange : ∀ a, bA a ≠ 0 → U ≤ ∏ i : A, (a i).val ∧ (∏ i : A, (a i).val) < 2*U)
    (hBrange : ∀ b, bB b ≠ 0 → W ≤ ∏ i : B, (b i).val ∧ (∏ i : B, (b i).val) < 2*W)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAtomA : ∀ m : ℕ,
      (∑ a ∈ univ.filter (fun a : (∀ i : A, P i.val.1) => (∏ i : A, (a i).val) = m),
        finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a) ≤ C/(m : ℝ))
    (hAtomB : ∀ m : ℕ,
      (∑ b ∈ univ.filter (fun b : (∀ i : B, P i.val.1) => (∏ i : B, (b i).val) = m),
        finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b) ≤ D/(m : ℝ))
    (θ : ℝ) {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1/(r : ℝ)^2) (hθ : (-k : ℝ)*θ = u/r+β) :
    ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖^2 ≤
      6*C*D*(1+Real.log r)*
        (1/(r : ℝ)+1/(U : ℝ)+1/(W : ℝ)+(r : ℝ)/((U : ℝ)*W)) := by
  rw [physical_aux_fourier_split]
  have hAn (a : ∀ i : A, P i.val.1) :
      0 ≤ finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a :=
    prod_nonneg (fun i _ => physical_label_law_nonneg V (fun g => (hV g).le) i.val.1 (a i))
  have hBn (b : ∀ i : B, P i.val.1) :
      0 ≤ finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b :=
    prod_nonneg (fun i _ => physical_label_law_nonneg V (fun g => (hV g).le) i.val.1 (b i))
  have heA := physical_product_test_energy_le (fun i : A => P i.val.1)
    (fun i : A => V i.val.1) (fun i => hV i.val.1) (fun i => hMass i.val.1) bA hA
  have heB := physical_product_test_energy_le (fun i : B => P i.val.1)
    (fun i : B => V i.val.1) (fun i => hV i.val.1) (fun i => hMass i.val.1) bB hB
  have hb := supported_product_fourier_dyadic_bound
    (fun a : (∀ i : A, P i.val.1) => ∏ i : A, (a i).val)
    (fun b : (∀ i : B, P i.val.1) => ∏ i : B, (b i).val)
    U W hUpos hWpos _ _ hAn hBn bA bB hArange hBrange hC hD hAtomA hAtomB k θ hr hcop hβ hθ
  apply hb.trans
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have heAn : 0 ≤ ∑ a, finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a * ‖bA a‖^2 :=
    sum_nonneg (fun a _ => mul_nonneg (hAn a) (sq_nonneg _))
  have heBn : 0 ≤ ∑ b, finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b * ‖bB b‖^2 :=
    sum_nonneg (fun b _ => mul_nonneg (hBn b) (sq_nonneg _))
  calc
    _ ≤ (6*C*D*(1+Real.log r)*
        (1/(r : ℝ)+1/(U : ℝ)+1/(W : ℝ)+(r : ℝ)/((U : ℝ)*W)))*1*1 := by
      gcongr
      · exact heA
      · exact heB
    _ = _ := by ring
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_major_arc_count (Q N : ℕ) :
    ((Icc 1 Q).card : ℝ) * ((Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) =
      (Q : ℝ)*(2*(N : ℝ)+1) := by
  have hQ : (Icc 1 Q).card = Q := by rw [Nat.card_Icc]; omega
  have hN : (Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by rw [Int.card_Icc]; omega
  rw [hQ,hN]
  push_cast
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_major_energy_uniform_bound (S : Finset ℤ) (f : ℤ → ℂ)
    {k : ℤ} {L q U V E : ℝ} (hk : k ≠ 0) (hU : 0 < U) (hV : 0 < V)
    (hscale : L^q ≤ U*V)
    (hE : ∀ r ∈ Icc 1 ⌊L^q⌋₊,
      ∀ u ∈ Icc (-((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ))
        ((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ),
      (∫ x in Set.Icc
        (-(u : ℝ)/((k : ℝ)*r)-L^q/(|(k : ℝ)| *(U*V)))
        (-(u : ℝ)/((k : ℝ)*r)+L^q/(|(k : ℝ)| *(U*V))),
        ‖finiteFourierSum S f x‖^2) ≤ E) :
    (∫ x in productMajorArcSet k L q U V ∩ Set.Ioc 0 1,
      ‖finiteFourierSum S f x‖^2) ≤
      (⌊L^q⌋₊ : ℝ)*(2*((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℝ)+1)*E := by
  apply (product_major_energy_cover S f hk hU hV hscale).trans
  calc
    _ ≤ ∑ r ∈ Icc 1 ⌊L^q⌋₊,
      ∑ u ∈ Icc (-((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ))
        ((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ), E := by
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro u hu
      exact hE r hr u hu
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [← mul_assoc, rational_major_arc_count]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_major_center_positive_denominator {k : ℤ} (hk : k ≠ 0)
    (u : ℤ) {r : ℕ} (hr : 0 < r) :
    -(u : ℝ)/((k : ℝ)*r) =
      ((-(k.sign*u) : ℤ) : ℝ)/((k.natAbs*r : ℕ) : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha : (k.natAbs : ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_ne_zero.mpr hk)
  have he : (k : ℝ)*(k.sign : ℝ) = (k.natAbs : ℝ) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.mul_sign_self k)
  push_cast
  field_simp
  nlinarith only [congrArg (fun x : ℝ => (u : ℝ)*x) he]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_test_norm_le_one {X : Type*} (π : X → ℕ) (f : X → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (j : ℕ) (x : X) :
    ‖finiteDyadicTest π j f x‖ ≤ 1 := by
  unfold finiteDyadicTest
  split_ifs
  · exact hf x
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_card_le_three_mul {X : Type*} [Fintype X]
    (π : X → ℕ) (hπ : ∀ x, 0 < π x) {L : ℝ} (hL : 1 ≤ L)
    (hlog : ∀ x, Real.log (π x) ≤ L) :
    ((finiteDyadicIndices π).card : ℝ) ≤ 3*L := by
  have hb := finite_dyadic_indices_card_le π hπ (zero_le_one.trans hL) hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv : L/Real.log 2 ≤ 2*L := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<2))).mpr
    nlinarith
  linarith
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {J ell : ℕ}
  (P : G → Finset ℕ)
  (V : G → ℝ)
  (A B : Finset (RepeatedBigFlatIndex G J ell))
  (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
  (hAB : Disjoint A B)
  (k : ℤ)
  (bA : (∀ i : A, P i.val.1) → ℂ)
  (bB : (∀ i : B, P i.val.1) → ℂ)
include G sharedInstance1 sharedInstance2 J ell P V A B hU hAB k bA bB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_dyadic_sum
    (θ : ℝ) :
    (∑ i ∈ finiteDyadicIndices (fun a : (∀ i : A, P i.val.1) => ∏ j, (a j).val),
      ∑ j ∈ finiteDyadicIndices (fun b : (∀ i : B, P i.val.1) => ∏ j, (b j).val),
        physicalAuxFourierMultiplier P V A B hU hAB k
          (finiteDyadicTest (fun a => ∏ j, (a j).val) i bA)
          (finiteDyadicTest (fun b => ∏ j, (b j).val) j bB) θ) =
      physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ := by
  simp_rw [physical_aux_fourier_split]
  exact finite_dyadic_pairing_sum _ _ _ _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_zero_left
    (hA : ∀ a, bA a = 0) (θ : ℝ) :
    physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ = 0 := by
  simp only [physicalAuxFourierMultiplier, hA, mul_zero, zero_mul, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_zero_right
    (hB : ∀ b, bB b = 0) (θ : ℝ) :
    physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ = 0 := by
  simp only [physicalAuxFourierMultiplier, hB, mul_zero, zero_mul, sum_const_zero]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_mellin_multiplier_split
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (f : (∀ i : A, P i.val.1) → ℂ) (g : (∀ i : B, P i.val.1) → ℂ)
    (hposA : ∀ x : (∀ i : A, P i.val.1), 0 < ∏ i, (x i).val)
    (hposB : ∀ y : (∀ i : B, P i.val.1), 0 < ∏ i, (y i).val) (ζ θ : ℝ) :
    physicalAuxFourierMultiplier P V A B hU hAB k
      (fun x => f x*physicalPhase ζ (∏ i, (x i).val))
      (fun y => g y*physicalPhase ζ (∏ i, (y i).val)) θ =
    ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
        (f (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
          g (repeatedBigAuxSplitEquiv P A B hU hAB aux).2) *
        physicalPhase ζ (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
        fourier (-(k * (physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)))
          (θ : AddCircle (1 : ℝ)) := by
  unfold physicalAuxFourierMultiplier
  apply sum_congr rfl
  intro aux _
  have he := repeatedBigAuxSplitEquiv_symm_label_prod P A B hU hAB
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at he
  change physicalFreeFactor (repeatedBigAuxCut A B) aux = _ at he
  change _ = _ * _ * physicalPhase ζ (physicalFreeFactor (repeatedBigAuxCut A B) aux) * _
  rw [he, physical_phase_mul ζ (hposA _) (hposB _)]
  simp only [physicalFreeFactor] at he ⊢
  rw [he]
  ring
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_gcd_character_family_energy_le (r Q : ℕ)
    (c : (d : ℕ) → AddChar (Additive (ZMod (r/d))ˣ) ℂ → ℂ)
    (P : (d : ℕ) → AddChar (Additive (ZMod (r/d))ˣ) ℂ → ℝ → ℂ)
    (a b B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ d ∈ r.divisors, ∀ ψ, ContinuousOn (P d ψ) (Set.Icc a b))
    (henergy : ∀ d ∈ r.divisors, ∀ ψ, (∫ t in Set.Icc a b, ‖P d ψ t‖^2) ≤ B)
    (hmass : (∑ d ∈ r.divisors, ∑ ψ, ‖c d ψ‖) ≤ (Q : ℝ)*Real.sqrt (Q : ℝ)) :
    (∫ t in Set.Icc a b, ‖∑ d ∈ r.divisors, ∑ ψ, c d ψ * P d ψ t‖^2) ≤
      (Q : ℝ)^3 * B := by
  have h := dependent_weighted_family_energy_le r.divisors c P a b B hP henergy
  calc
    _ ≤ (∑ d ∈ r.divisors, ∑ ψ, ‖c d ψ‖)^2 * B := h
    _ ≤ ((Q : ℝ)*Real.sqrt (Q : ℝ))^2 * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmass 2) hB
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]; ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_polynomial_cost {L B C R : ℝ} {Q : ℕ}
    (hL : 3 ≤ L) (hB : 0 ≤ B) (hQ : (Q : ℝ) ≤ L^R) :
    (L / L^(-B) + 2) * (Q * Q : ℕ) / L^(-C) ≤ L^(B+C+2*R+2) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hp : 1 ≤ L^(B+1) := Real.one_le_rpow hL1 (by linarith)
  have he : L / L^(-B) = L^(B+1) := by
    calc
      _ = L^(1 : ℝ) / L^(-B) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hL0]; congr 1; ring
  have hc : L / L^(-B) + 2 ≤ L^(B+2) := by
    rw [he]
    have he' : L^(B+2) = L^(B+1)*L := by
      calc
        _ = L^((B+1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hL0, Real.rpow_one]
    rw [he']
    nlinarith
  have hqq : ((Q*Q : ℕ) : ℝ) ≤ L^R*L^R := by
    rw [Nat.cast_mul]
    exact mul_le_mul hQ hQ (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hL0 R).le
  calc
    _ ≤ L^(B+2) * (L^R*L^R) / L^(-C) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hc hqq (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hL0 _).le)
        (Real.rpow_pos_of_pos hL0 _).le
    _ = _ := by
      rw [Real.rpow_neg hL0.le, div_inv_eq_mul,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_retained_cell_polynomial_cost {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) {Q : ℕ} {L B C R : ℝ}
    (hL : 3 ≤ L) (hB : 0 ≤ B) (hQ : (Q : ℝ) ≤ L^R)
    (hrange : ∀ x : (∀ i, P i),
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L) :
    (∑ d ∈ primeProductRetainedCells P V (L^(-B)) (L^(-C)),
      ∑ _χ : BoundedPrimitiveCharacter Q,
        ‖((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
          (fun z => upperLogCell (L^(-B)) (Real.log (∏ i, (z i).val : ℕ))) d : ℝ) : ℂ)‖) ≤
      L^(B+C+2*R+2) := by
  have hL0 : 0 < L := by linarith
  exact (prime_retained_cell_expansion_cost P V Q
    (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _) hL0.le hrange).trans
      (prime_cell_polynomial_cost hL hB hQ)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourBoxKernelSum (D A B C : Finset ℕ)
    (δ α β γ H : ℕ → ℂ) : ℂ :=
  ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
    (δ d*α a*β b*γ c)*H (d*a*b*c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rationalFourBoxKernelSum (r : ℕ) (k : ℤ)
    (D A B C : Finset ℕ) (δ α β γ H : ℕ → ℂ) : ℂ :=
  fourBoxKernelSum D A B C δ α β γ (fun n => H n *
    Complex.exp (Complex.I*(2*Real.pi*((k : ℝ)/r*(n : ℝ)) : ℝ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_four_box_kernel_sum (D A B C : Finset ℕ)
    (δ α β γ : ℕ → ℂ) (H : ℝ → ℕ → ℂ)
    (hH : ∀ n, Continuous (fun t => H t n)) :
    Continuous (fun t => fourBoxKernelSum D A B C δ α β γ (H t)) := by
  unfold fourBoxKernelSum
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_box_cubic_cost {L A R : ℝ} (hL : 0 < L) {r : ℕ}
    (hr : (r : ℝ) ≤ L^R) :
    (r : ℝ)^3*L^(-(A+3*R)) ≤ L^(-A) := by
  calc
    _ ≤ (L^R)^3*L^(-(A+3*R)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg r) hr 3)
        (Real.rpow_nonneg hL.le _)
    _ = L^(-A) := by
      rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
      congr 1
      ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_zero_product_window_eq (c L : ℝ) {a R : ℕ} (ha : a ≠ 0) :
    (candidateQBand (c*L) 0).filter (fun p => p*R ∈ arithmeticProductWindow a (Real.exp L)) =
      (primeBand (Real.exp (c*L)) (Real.exp ((6/5 : ℝ)*(c*L)))).filter
        (fun p : ℕ => Real.exp L < ((a*R : ℕ) : ℝ)*(p : ℝ) ∧
          ((a*R : ℕ) : ℝ)*(p : ℝ) ≤ 16*Real.exp L) := by
  ext p
  simp only [candidateQBand, dyadicPrimeBand, pow_zero, div_one, one_mul, mem_filter,
    mem_arithmeticProductWindow_iff ha]
  have he : a*(p*R) = (a*R)*p := by ac_rfl
  rw [he, Nat.cast_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_prime_cancellation
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
      ∀ (a R : ℕ), a ≠ 0 → R ≠ 0 →
        ‖∑ p ∈ ((candidateQBand (c*L) 0).filter
          (fun p => p*R ∈ arithmeticProductWindow a (Real.exp L))).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          ((16*Real.exp L) / ((a*R : ℕ) : ℝ)) * L^(-B) := by
  filter_upwards [eventually_prime_band_coprime_relative_power_bound hZ hc B] with L hL
  intro f hf hfL χ hχ m hm hmL a R ha hR
  rw [candidate_Q_zero_product_window_eq c L ha]
  exact hL f hf hfL χ hχ (Real.exp ((6/5 : ℝ)*(c*L))) ((a*R : ℕ) : ℝ)
    (Real.exp L) (16*Real.exp L) (Real.exp_pos _).le
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hR)))
    (Real.exp_pos L).le (by positivity) m hm hmL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_character_cancellation
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
      ∀ (r jStar : ℕ) (hr : 0 < r), 0 < jStar →
      ∀ a : ℕ, a ≠ 0 →
        ‖∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
          (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ ≤
          ((16*Real.exp L) / (a : ℝ)) * L^(-B) * candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_Q_prime_cancellation hZ hc B,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro f hf hfL χ hχ m hm hmL r jStar hr hj a ha
  apply candidate_Q_character_bound_of_prime_bound c L r jStar hr hj
    (arithmeticProductWindow a (Real.exp L)) χ m ((16*Real.exp L)/(a : ℝ)) (L^(-B))
    (by positivity) (Real.rpow_nonneg hL0 _)
  intro y
  have hb := hL f hf hfL χ hχ m hm hmL a
    (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y) ha
    (candidate_Q_rest_product_nonzero c L r jStar hr y)
  simpa only [Nat.cast_mul, div_mul_eq_div_div] using hb
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PhysicalMarkRowEncoding (tag : Option (I ⊕ K))
    (before after : Fin N → Finset (Fin J)) : Prop :=
  match tag with
  | none => True
  | some (.inl _) => before = after
  | some (.inr j) => before = C j ∧ after = C j
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J : Type uJ} {K : Type uK} {G : Type uG} {P : G → Type uP}
  [Fintype G] [DecidableEq G]
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_product_window_block_power_saving {a eta theta H C : ℝ}
    (ha : 0 < a) (heta : 0 < eta) (htheta : theta < 1/2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ P U R : ℝ,
      Real.exp (a*L) ≤ P → Real.exp (a*L) ≤ U → U ≤ 32*Real.exp L →
      P*U ≤ C*Real.exp L → Real.exp (eta*L) ≤ R → R ≤ Real.exp (theta*L) →
      ∀ (Q S T : Finset ℕ),
        (∀ q ∈ Q, R/2 ≤ (q : ℝ)) → (∀ q ∈ Q, (q : ℝ) ≤ R) →
        (∀ m ∈ S, 0 < m) → (∀ n ∈ T, 0 < n) →
        (∀ m ∈ S, (m : ℝ) ≤ P) → (∀ n ∈ T, (n : ℝ) ≤ U) →
        ∀ α β : ℕ → ℂ,
          (∀ m ∈ S, ‖α m‖ ≤ Real.exp (H*Real.sqrt L)) →
          (∀ n ∈ T, ‖β n‖ ≤ Real.exp (H*Real.sqrt L)) →
          ∀ A Z : ℝ, 0 ≤ A → 0 ≤ Z →
            (∑ q ∈ Q, 1/(q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
              ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n : ℕ =>
                A < (m : ℝ)*(n : ℝ) ∧ (m : ℝ)*(n : ℝ) ≤ Z),
                α m * β n * χ ((m*n : ℕ) : ZMod q)‖) ≤
              Real.exp L * L^(-B) := by
  have hdecay := eventually_large_sieve_subexponential_energy_bound ha heta htheta
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) 3 B
  filter_upwards [hdecay, eventually_window_dyadic_prefix_cost,
    eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (4*(6 + 8*Real.pi))]
      with L hdecayL hcostL hL hprefL
  intro P U R hP hU hUHi hPU hRLo hRHi Q S T hQD hQR hSpos hTpos hS hT α β hα hβ A Z hA hZ
  have hP0 : 0 ≤ P := (Real.exp_pos _).le.trans hP
  have hU0 : 0 ≤ U := (Real.exp_pos _).le.trans hU
  have hU1 : 1 ≤ U := (Real.one_le_exp_iff.mpr (mul_nonneg ha.le hL)).trans hU
  have hR1 : 1 ≤ R := (Real.one_le_exp_iff.mpr (mul_nonneg heta.le hL)).trans hRLo
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let K := ⌊U⌋₊.log2 + 1
  obtain ⟨hprefix, hcol⟩ := finite_nat_dyadic_prefix hU1 T hT
  have hK : (K + 1 : ℝ) ≤ L^2 := by
    simpa only [K, Nat.cast_add, Nat.cast_one] using hcostL U hU1 hUHi
  have hEa := positive_nat_finset_exponential_energy_le S α hP0 hSpos hS hα
  have hEb := positive_nat_finset_exponential_energy_le T β hU0 hTpos hT hβ
  have hEb' : (∑ n ∈ T, ‖β n‖^2) ≤ (2*U)*Real.exp ((2*H)*Real.sqrt L) := by
    exact hEb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  have hV : Real.exp (a*L) ≤ 2*U := hU.trans (by linarith)
  have hPV : P*(2*U) ≤ (2*C)*Real.exp L := by nlinarith
  have hnumeric := hdecayL P (2*U) R (∑ m ∈ S, ‖α m‖^2) (∑ n ∈ T, ‖β n‖^2)
    hP hV hPV hRLo hRHi (sum_nonneg (fun _ _ => sq_nonneg _)) hEa hEb'
  have hwindow := multiplicative_large_sieve_product_window_real Q
    (show 0 < R/2 by positivity) hR1 hQD hQR hA hZ K S T hSpos hprefix α β
    hP0 (by positivity : 0 ≤ 2*U) hS hcol
  calc
    _ ≤ 2*(K + 1 : ℝ)*((6 + 8*Real.pi)/(R/2)) *
        Real.sqrt ((P + R^2)*(2*U + R^2)*(∑ m ∈ S, ‖α m‖^2)*∑ n ∈ T, ‖β n‖^2) := hwindow
    _ ≤ (L^3/R) *
        Real.sqrt ((P + R^2)*(2*U + R^2)*(∑ m ∈ S, ‖α m‖^2)*∑ n ∈ T, ‖β n‖^2) :=
      mul_le_mul_of_nonneg_right (window_dyadic_prefactor_le K hR0 hK hprefL) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hnumeric
      exact hnumeric
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_observed_permutation_row
    (before after : Fin N → Finset (Fin J))
    (F : PhysicalMarkObservation P ell C →
      FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) :
    physicalFullObservedRow C k ω β retention ρ V before after none F s =
    ∑ τ : FullActiveSlotPermutations (fun _ : Fin N => J + ell),
      (fullActivePermutationWeight (fun _ : Fin N => J + ell) τ : ℂ) *
        F (.inl ((physicalTransitionPermutationEquiv before after).symm τ))
          (s.1, fullActivePermutation τ s.2) := by
  unfold physicalFullObservedRow fullMixedObservedRow
  refine Eq.trans ?_ (Equiv.sum_comp
    (Equiv.ulift : ULift.{0} (FullActiveSlotPermutations (fun _ : Fin N => J + ell)) ≃ _)
    (fun τ => (fullActivePermutationWeight (fun _ : Fin N => J + ell) τ : ℂ) *
      F (.inl ((physicalTransitionPermutationEquiv before after).symm τ))
        (s.1, fullActivePermutation τ s.2)))
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    simp only [fullMixedLedgerPhase, mul_one]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_observed_ghost_row
    (before after : Fin N → Finset (Fin J)) (j : I)
    (F : PhysicalMarkObservation P ell C →
      FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) :
    physicalFullObservedRow C k ω β retention ρ V before after (some (.inl j)) F s =
      physicalFullLedgerRow C k ω β retention ρ V (some (.inl j)) (F (.inr none)) s := by
  unfold physicalFullObservedRow fullMixedObservedRow physicalFullLedgerRow
    fullMixedLedgerRow finiteLocalPhasedRow
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    rfl
end Physical
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRemainderCharacterVector (c L q : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (h p n : ℕ) : (f : ℕ) → DirichletCharacter ℂ f → ℂ := by
  classical
  exact fun f χ =>
    if Real.exp L < (p * n : ℕ) ∧ (p * n : ℕ) ≤ 16 * Real.exp L then
      (if p.Coprime h then (1 : ℂ) else 0) *
        (if n.Coprime h then
          (candidateRemainderCoefficient c L q r jStar hr n : ℂ) else 0) *
        χ ((p * n : ℕ) : ZMod f)
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_large_mass_le_dyadic_blocks {c L : ℝ} (hcL : 0 ≤ c * L)
    (q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : 0 < jStar) (N R : ℕ)
    {X H B : ℝ} (hX : 1 ≤ X) (hNX : (N : ℝ) ≤ X) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hcount : ∀ h ∈ (Icc 1 N).filter Squarefree,
      ((dyadicNatIndices (Icc (max 2 (R + 1)) (N / h))).card : ℝ) ≤ H)
    (hblock : ∀ h ∈ (Icc 1 N).filter Squarefree,
      ∀ k ∈ dyadicNatIndices (Icc (max 2 (R + 1)) (N / h)),
      ∀ i ∈ dyadicNatIndices (candidateQBand (c * L) 0),
      ∀ j ∈ dyadicNatIndices (Icc 1 ⌊16 * Real.exp L⌋₊),
      primitiveCharacterBlockNorm (dyadicNatBucket (Icc (max 2 (R + 1)) (N / h)) k)
        (∑ p ∈ dyadicNatBucket (candidateQBand (c * L) 0) i,
          ∑ n ∈ dyadicNatBucket (Icc 1 ⌊16 * Real.exp L⌋₊) j,
            candidateRemainderCharacterVector c L q r jStar hr h p n) ≤ B) :
    candidateLargePrimitiveTypeIMass c L q r jStar N R ≤
      ((2 * primeEulerProductUpperConstant) * Real.log (2 * X)) * H *
        (dyadicNatIndices (candidateQBand (c * L) 0)).card *
        (dyadicNatIndices (Icc 1 ⌊16 * Real.exp L⌋₊)).card * B := by
  classical
  let CS : ℝ := (dyadicNatIndices (candidateQBand (c * L) 0)).card
  let CT : ℝ := (dyadicNatIndices (Icc 1 ⌊16 * Real.exp L⌋₊)).card
  have hY : 0 ≤ H * CS * CT * B := by dsimp [CS, CT]; positivity
  have hbound : ∀ h ∈ (Icc 1 N).filter Squarefree,
      (∑ f ∈ Icc (max 2 (R + 1)) (N / h),
        complementaryConductorNormTerm f h (arithmeticProductWindow 1 (Real.exp L))
          (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
            (f.totient : ℝ)) ≤ H * CS * CT * B := by
    intro h hh
    let Q := Icc (max 2 (R + 1)) (N / h)
    let F := candidateRemainderCharacterVector c L q r jStar hr h
    have hcomp := complementary_conductor_sum_le_character_blockNorm Q h
      (arithmeticProductWindow 1 (Real.exp L))
      (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u)
      (∑ p ∈ candidateQBand (c * L) 0, ∑ n ∈ Icc 1 ⌊16 * Real.exp L⌋₊, F p n)
      (by
        intro f hf χ
        simpa only [Finset.sum_apply, F, candidateRemainderCharacterVector] using
          candidate_prime_remainder_character_positive_cutoff hcL q r jStar hr hj χ h)
    have hdyad := primitiveCharacterBlockNorm_le_dyadic_blocks Q
      (candidateQBand (c * L) 0) (Icc 1 ⌊16 * Real.exp L⌋₊) F (hblock h hh)
    apply hcomp.trans (hdyad.trans _)
    change ((dyadicNatIndices Q).card : ℝ) * CS * CT * B ≤ H * CS * CT * B
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcount h hh) (by dsimp [CS]; positivity))
        (by dsimp [CT]; positivity)) hB
  have h := candidate_large_mass_le_uniform_complementary c L q r jStar N R hX hNX hY hbound
  convert h using 1
  dsimp [CS, CT]
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_active_value_three_partition {I M : Type*} [DecidableEq I] [CommMonoid M]
    (v : I → M) (active A B : Finset I) (hA : A ⊆ active) (hB : B ⊆ active)
    (hAB : Disjoint A B) :
    (∏ i ∈ active, v i) = (∏ i : ↥(active \ (A ∪ B)), v i.1) *
      (∏ i : A, v i.1) * ∏ i : B, v i.1 := by
  rw [prod_coe_sort (active \ (A ∪ B)) v, prod_coe_sort A v, prod_coe_sort B v,
    ← prod_sdiff (union_subset hA hB), prod_union hAB, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_active_product_restrict {I M : Type*} [DecidableEq I] [CommMonoid M]
    {X : I → Type*} (v : ∀ i, X i → M) (active A B : Finset I)
    (hA : A ⊆ active) (hB : B ⊆ active) (hAB : Disjoint A B) (x : ∀ i, X i) :
    (∏ i ∈ active, v i (x i)) =
      (∏ i : ↥(active \ (A ∪ B)),
        v i.1 (finiteCoordinateRestrict (active \ (A ∪ B)) x i)) *
      (∏ i : A, v i.1 (finiteCoordinateRestrict A x i)) *
      ∏ i : B, v i.1 (finiteCoordinateRestrict B x i) :=
  finite_active_value_three_partition (fun i => v i (x i)) active A B hA hB hAB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_active_phase_three_partition {I : Type*} [DecidableEq I]
    (P : I → Finset ℕ) (active A B : Finset I)
    (hA : A ⊆ active) (hB : B ⊆ active) (hAB : Disjoint A B)
    (ζ Θ : ℝ) (x : ∀ i, P i) :
    primeActivePhase P active ζ Θ x = primeTuplePhase ζ Θ
      ((∏ i : ↥(active \ (A ∪ B)), (finiteCoordinateRestrict (active \ (A ∪ B)) x i).val) *
        (∏ i : A, (finiteCoordinateRestrict A x i).val) *
        ∏ i : B, (finiteCoordinateRestrict B x i).val) := by
  unfold primeActivePhase
  congr 1
  exact finite_active_product_restrict (fun _ p => p.val) active A B hA hB hAB x
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMarkRawReadout {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (s : PhysicalBoundedMarkState P J ell B) :
    GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) :=
  fun g => (s.2.1 g, boundedOrderedTupleToFinite (s.2.2 g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_local_length_le_total {N : ℕ} {P : Fin N → Type*}
    {R : (g : Fin N) → P g → Type*} (s : GlobalBirthJointState R) (g : Fin N) :
    (s g).2.1 ≤ globalBirthJointLength s :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (s i).2.1) (Finset.mem_univ g)
section
variable
  {N J ell B : ℕ}
  {P : Fin N → Finset ℕ}
  (R : PhysicalMarkLists P J ell)
include N J ell B P R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_extension_readout
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val))
    (hs : ∀ g, (s g).2.1 ≤ B) :
    physicalMarkRawExtension (B := B) (F ∘ physicalMarkRawReadout) R s = F s := by
  unfold physicalMarkRawExtension
  rw [dif_pos hs]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_readout_cutoff
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ) :
    globalBirthJointRawCutoff B (physicalMarkRawExtension (B := B) (F ∘ physicalMarkRawReadout) R) =
      globalBirthJointRawCutoff B F := by
  funext s
  unfold globalBirthJointRawCutoff
  by_cases hs : globalBirthJointLength s ≤ B
  · rw [if_pos hs, if_pos hs, physical_mark_raw_extension_readout]
    exact fun g => (global_birth_joint_local_length_le_total s g).trans hs
  · rw [if_neg hs, if_neg hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_tensor_readout
    (row : (g : Fin N) → (GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ) →
      GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ) :
    jointRawTensorCutoff B row (physicalMarkRawExtension (B := B) (F ∘ physicalMarkRawReadout) R) =
      jointRawTensorCutoff B row F := by
  unfold jointRawTensorCutoff
  rw [physical_mark_raw_readout_cutoff]
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pair_sieve_residue_density (m : ℕ) [NeZero m]
    (P : Finset ℕ) (rough banned : ℕ → Bool)
    (hP : ∀ p ∈ P, p.Prime) (hPm : ∀ p ∈ P, ¬p ∣ m) :
    ((natPairSieveResidues m (natPairBaseResidues m) P
      (fun p => natPairBadResidues p (rough p) (banned p))).card : ℝ) /
        ((m : ℝ) * ∏ p ∈ P, (p : ℝ))^2 =
      ((m.totient : ℝ)/(m : ℝ)^2) * ∏ p ∈ P, pairSieveDensity p (rough p) (banned p) := by
  have hprod : (∏ p ∈ P, (natPairBadResidues p (rough p) (banned p)).card : ℝ) /
      (∏ p ∈ P, (p : ℝ))^2 = ∏ p ∈ P, pairSieveDensity p (rough p) (banned p) := by
    rw [← prod_pow, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    exact @nat_pair_bad_residue_density p ⟨hP p hp⟩ (rough p) (banned p)
  rw [actual_pair_sieve_residue_card m P rough banned hP hPm, Nat.cast_mul, Nat.cast_prod,
    mul_pow, mul_div_mul_comm, hprod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_base_mod_iff (m : ℕ) (hm : 0 < m) (x y : ℕ) :
    (x % m, y % m) ∈ natPairBaseResidues m ↔ (x*y) % m = 1 % m := by
  simp only [natPairBaseResidues, mem_filter, Finset.product_eq_sprod, mem_product, mem_range,
    Nat.mod_lt _ hm, and_self, true_and, ← Nat.mul_mod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_bad_mod_iff (p : ℕ) (hp : 0 < p) (rough banned : Bool) (x y : ℕ) :
    (x % p, y % p) ∈ natPairBadResidues p rough banned ↔
      (rough = true ∧ (x*y) % p = 0) ∨ (banned = true ∧ (x*y) % p = 1 % p) := by
  simp only [natPairBadResidues, mem_filter, Finset.product_eq_sprod, mem_product, mem_range,
    Nat.mod_lt _ hp, and_self, true_and, ← Nat.mul_mod]
end Bounty
end
section
open Filter Finset
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_groups_euler_lower {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ)
    (hdisj : (groups : Set G).PairwiseDisjoint P)
    (hP : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (mass : G → ℝ)
    (hpos : ∀ g ∈ groups, 0 < mass g)
    (hmass : ∀ g ∈ groups, (∑ p ∈ P g, 1/(p : ℝ)) = mass g) :
    (∏ p ∈ groups.biUnion P, (1 + q/((p : ℝ)-1))) ≤
      ∑' n : Nat.factoredNumbers (groups.biUnion P), oneMarkedGroupTerm groups P q mass n.val := by
  rw [(one_marked_groups_summable_and_sum groups P hdisj hP q mass).2, prod_biUnion hdisj]
  apply Finset.prod_le_prod₀
  · intro g hg
    apply prod_nonneg
    intro p hp
    have hpR : (1 : ℝ) < p := Nat.one_lt_cast.mpr (hP g hg p hp).one_lt
    positivity
  · intro g hg
    rw [one_marked_harmonic_mass_eq_normalized]
    exact normalized_one_marked_harmonic_lower (P g) (hP g hg) hq0 hq1 (hpos g hg) (hmass g hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_unmarked_euler_lower {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      (∏ p ∈ (candidatePIndices c L).biUnion (candidatePBand (c*L)), (1 + q/((p : ℝ)-1))) ≤
        candidateOneMarkedHarmonicMass c L q := by
  obtain ⟨v, V, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool] with L hp
  rcases hp with ⟨_, _, _, _, hpair, hdata⟩
  exact one_marked_groups_euler_lower (candidatePIndices c L) (candidatePBand (c*L))
    (fun i _ j _ hij => hpair hij) (fun j hj p hp => ((hdata j hj).2.2 p hp).1)
    hq0 hq1 _ (fun j hj => hv.trans_le (hdata j hj).1) (fun _ _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_mask_inverse_bound {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ,
      P ⊆ (candidatePIndices c L).biUnion (candidatePBand (c*L)) →
      (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
        ∏ p ∈ S, (1 - 1/(p : ℝ))⁻¹) ≤ candidateOneMarkedHarmonicMass c L q := by
  obtain ⟨v, V, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_candidate_unmarked_euler_lower hc hq0 hq1] with L hp he
  rcases hp with ⟨_, _, _, _, _, hdata⟩
  have hprime : ∀ p ∈ (candidatePIndices c L).biUnion (candidatePBand (c*L)), p.Prime := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
    exact ((hdata j hj).2.2 p hpj).1
  intro P hP
  rw [bernoulli_mask_inverse_avoidance P q (fun p hp => (hprime p (hP hp)).two_le)]
  apply le_trans _ he
  apply prod_le_prod_of_subset_of_one_le₀ hP
  · intro p hp
    have hpR : (1 : ℝ) < p := Nat.one_lt_cast.mpr (hprime p (hP hp)).one_lt
    positivity
  · intro p hp _
    have hpR : (1 : ℝ) < p := Nat.one_lt_cast.mpr (hprime p hp).one_lt
    exact le_add_of_nonneg_right (div_nonneg hq0 (by linarith))
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_memory_state_injective
    {G : Type*} {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J)) :
    Function.Injective (fun s : PhysicalMarkLists P J ell ×
      ((g : G) → BoundedOrderedTuple (Z g) B) => physicalFullMemoryState C s.1 s.2) := by
  intro s t h
  apply (physicalFullStateEquiv C).injective
  exact Subtype.ext h
section Bounded
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bounded_mark_encode_injective :
    Function.Injective (physicalBoundedMarkEncode (P := P) (ell := ell) (B := B) C) := by
  intro s t h
  have hm : (s.1, s.2.2) = (t.1, t.2.2) :=
    physical_full_memory_state_injective C (congrArg Prod.snd h)
  have hmarks := congrArg Prod.fst hm
  have hmemory := congrArg Prod.snd hm
  have hledger := congrArg Prod.fst h
  exact Prod.ext hmarks (Prod.ext hledger hmemory)
end Bounded
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem masked_pair_euler_bound (m : ℕ) (hm : m ≠ 0) (W z : ℝ)
    (hW : 0 ≤ W) (hWz : W ≤ z) (A : Finset ℕ) (hA : ∀ p ∈ A, 2 ≤ p) :
    (∏ p ∈ maskedPairRoughPrimes m W z, (1 - 1/(p : ℝ)))^2 *
      (∏ p ∈ maskedPairBannedPrimes m z A, (1 - 1/(p : ℝ))) ≤
      8 * (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
        (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
        (∏ p ∈ m.primeFactors, (1 - 1/(p : ℝ))⁻¹)^3 *
        (∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹) := by
  have hz := hW.trans hWz
  have hR := masked_pair_rough_omission m hm W z hW hWz
  have hB := masked_pair_banned_omission m hm z hz A hA
  have hR0 : 0 ≤ ∏ p ∈ maskedPairRoughPrimes m W z, (1 - 1/(p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    exact (avoidance_factor_bounds
      ((mem_masked_pair_primes hz).mp (mem_filter.mp hp).1).1.two_le).1.le
  have hB0 : 0 ≤ ∏ p ∈ maskedPairBannedPrimes m z A, (1 - 1/(p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    exact (avoidance_factor_bounds
      ((mem_masked_pair_primes hz).mp (mem_sdiff.mp hp).1).1.two_le).1.le
  have h := mul_le_mul (pow_le_pow_left₀ hR0 hR 2) hB hB0 (sq_nonneg _)
  exact h.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem masked_pair_euler_uniform_bound {L : ℝ} (hL : 1 ≤ L)
    (m : ℕ) (hm : m ≠ 0) (hmL : (m : ℝ) ≤ Real.exp L)
    (hmin : ∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ))
    (W z : ℝ) (hW : 0 ≤ W) (hWz : W ≤ z)
    (A : Finset ℕ) (hA : ∀ p ∈ A, 2 ≤ p) :
    (∏ p ∈ maskedPairRoughPrimes m W z, (1 - 1/(p : ℝ)))^2 *
      (∏ p ∈ maskedPairBannedPrimes m z A, (1 - 1/(p : ℝ))) ≤
      (8 * Real.exp 12) * (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
        (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
        (∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹) := by
  have hz := hW.trans hWz
  have hV : 0 ≤ ∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ)) := prod_nonneg (fun p hp =>
    (avoidance_factor_bounds ((mem_primeBand_iff le_rfl hz p).mp hp).1.two_le).1.le)
  have hI : 0 ≤ ∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹ :=
    prod_nonneg (fun p hp => inv_nonneg.mpr (avoidance_factor_bounds (hA p hp)).1.le)
  have hb := masked_pair_euler_bound m hm W z hW hWz A hA
  have hc := mul_le_mul_of_nonneg_left (large_prime_modulus_inverse_cube_bound hL m hm hmL hmin)
    (show 0 ≤ 8 * (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
      (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
      (∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹) by positivity)
  apply hb.trans
  convert hc using 1 <;> ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimeRow
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (ζ Θ : ℝ) (source target : RepeatedBigLists P J ell) : ℂ :=
  ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
    repeatedBigUnbannedKernel V (fun _ _ => 1) (repeatedBigAuxCut A B) ζ
      (repeatedBigPrimeCoefficient P V A B hU hAB Q h (keptA A) (keptB B))
      aux source target * physicalReturnPhase Θ (repeatedBigD (repeatedBigAuxCut A B) source aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pairing_eq
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (ζ Θ : ℝ) (f g : RepeatedBigLists P J ell → ℂ) :
    cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigPrimeRow P V A B hU hAB Q h keptA keptB ζ Θ) f g =
    cleanKernelPairing
      (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
      (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
        (fun i => V i.1) (repeatedBigFlatActive J ell) Q h keptA keptB ζ Θ A B)
      (fun x => f ((repeatedBigFlatEquiv P J ell).symm x))
      (fun x => g ((repeatedBigFlatEquiv P J ell).symm x)) := by
  rw [← repeated_big_clean_kernel_pairing_flat]
  congr 1
  funext x y
  exact (repeated_big_prime_unbanned_kernel_eq P V A B hU hAB Q h keptA keptB ζ Θ
    ((repeatedBigFlatEquiv P J ell).symm x) ((repeatedBigFlatEquiv P J ell).symm y)).trans
      (by simp only [Equiv.apply_symm_apply])
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_micro_assignment_primeFactors_range {c δ : ℝ}
    (hc : 0 < c) (hsmall : (6/5 : ℝ)*c ≤ δ) :
    ∀ᶠ L : ℝ in atTop, ∀ r jStar J : ℕ,
      ∀ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        ∀ p ∈ (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x).primeFactors,
          L^20 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (δ*L) := by
  have hδ : 0 < δ := (by positivity : 0 < (6/5 : ℝ)*c).trans_le hsmall
  filter_upwards [eventually_candidateQIndices_geometry hc,
    eventually_candidate_P_pool_prime_range hc hδ, eventually_rpow_le_exp_sqrt 20,
    eventually_gt_atTop (0 : ℝ)] with L hQ hP hrough hL
  have hr : L^20 ≤ Real.exp (Real.sqrt L) := by
    change L ^ ((20 : ℕ) : ℝ) ≤ _ at hrough
    rw [Real.rpow_natCast] at hrough
    exact hrough
  have hregular : ∀ j ∈ candidateQIndices c L, L^20 ≤ Real.exp (c*L/(2 : ℝ)^j) := by
    intro j hj
    have hpow : L^20 = Real.exp (20*Real.log L) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hL]
      norm_num
    rw [hpow]
    exact Real.exp_le_exp.mpr (hQ.2 j hj).1
  intro r jStar J x
  refine ordered_slot_product_primeFactors_inherit (candidateMicroAssignmentChoices c L r jStar J) ?_
    (fun p => L^20 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (δ*L)) ?_ x
  · intro i n hn
    cases i with
    | inl slot =>
      exact candidate_Q_slot_nonzero c L r jStar
        (⟨slot.1.val, (mem_filter.mp slot.1.property).1⟩, slot.2) hn
    | inr g => exact (mem_filter.mp hn).2.ne_zero
  · intro i n hn p hp
    cases i with
    | inl slot =>
      exact candidate_Q_slot_primeFactors_range (mul_nonneg hc.le hL.le) hr
        (mul_le_mul_of_nonneg_right hsmall hL.le) hregular
        (⟨slot.1.val, (mem_filter.mp slot.1.property).1⟩, slot.2) hn p hp
    | inr g =>
      have hnprime : n.Prime := (mem_filter.mp hn).2
      have hpn : p = n := ((Nat.dvd_prime hnprime).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left
        (Nat.mem_primeFactors.mp hp).1.ne_one
      subst p
      exact hP n (mem_biUnion.mpr ⟨g.val, g.property, hn⟩)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigPrimeTailSlots (J ell : ℕ) : Finset (PhysicalSlots J ell) :=
  univ.map Function.Embedding.inr
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
include G sharedInstance1 sharedInstance2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigPrimeTailSlots_compl
    (J ell : ℕ) : (repeatedBigFlatActive (G := G) J ell)ᶜ =
      univ.sigma (fun _ : G => repeatedBigPrimeTailSlots J ell) := by
  ext ⟨g, j | j⟩ <;> simp [repeatedBigFlatActive, repeatedBigPrimeTailSlots]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigFlatShared_empty
    (J ell : ℕ) : repeatedBigFlatShared (G := G) (ell := ell) (fun _ => (∅ : Finset (Fin J))) =
      repeatedBigFlatActive J ell := by
  ext ⟨g, j | j⟩ <;> simp [repeatedBigFlatShared, repeatedBigFlatActive, physicalSharedSlots]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_raw_D
    {P : G → Finset ℕ} {J ell : ℕ} (source : RepeatedBigLists P J ell)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J)))) :
    repeatedBigD (fun _ => ∅) source aux =
      ∏ i ∈ repeatedBigFlatActive J ell, (repeatedBigFlatEquiv P J ell source i).val := by
  have hs := repeated_big_shared_label_product_flat (fun _ : G => (∅ : Finset (Fin J))) source
  rw [repeatedBigFlatShared_empty] at hs
  calc
    _ = ∏ i : repeatedBigFlatActive J ell, (repeatedBigFlatEquiv P J ell source i.val).val := by
      simpa [repeatedBigD] using hs
    _ = _ := prod_coe_sort (repeatedBigFlatActive J ell)
      (fun i => (repeatedBigFlatEquiv P J ell source i).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_raw_kernel_eq
    (P : G → Finset ℕ) {J ell : ℕ} (V : G → ℝ) (ζ Θ : ℝ)
    (source target : RepeatedBigLists P J ell) :
    (∑ aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))),
      repeatedBigUnbannedKernel V (fun _ _ => 1) (fun _ => ∅) ζ (fun _ _ _ => 1)
        aux source target * physicalReturnPhase Θ (repeatedBigD (fun _ => ∅) source aux)) =
      if finiteSharedCompatible (repeatedBigFlatActive J ell)
          (repeatedBigFlatEquiv P J ell source) (repeatedBigFlatEquiv P J ell target) then
        (finiteFreshMass (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1)
          (repeatedBigFlatActive J ell) (repeatedBigFlatEquiv P J ell target) : ℂ) *
        primeActivePhase (fun i : RepeatedBigFlatIndex G J ell => P i.1)
          (repeatedBigFlatActive J ell) ζ Θ (repeatedBigFlatEquiv P J ell source)
      else 0 := by
  have hc := repeated_big_shared_compatible_flat (fun _ : G => (∅ : Finset (Fin J))) source target
  rw [repeatedBigFlatShared_empty] at hc
  simp only [repeatedBigUnbannedKernel, hc, physicalAuxMass,
    mul_one, repeated_big_prime_raw_D, repeated_big_target_mass_flat,
    repeatedBigFlatShared_empty]
  split_ifs
  · simp only [primeActivePhase, primeTuplePhase, mul_assoc]
    simp
  · simp
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_raw_fresh_pairing_tail_average {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ)
    (hmass : ∀ i, ∑ v : P i, physicalLabelLaw V i v = 1)
    (active : Finset I) (hμ : ∀ i ∈ active, ∀ v : P i, physicalLabelLaw V i v ≠ 0)
    (ζ Θ : ℝ) (f g : (∀ i, P i) → ℂ) :
    cleanKernelPairing (finiteProductWeight (physicalLabelLaw V))
        (fun x y => if finiteSharedCompatible active x y then
          (finiteFreshMass (physicalLabelLaw V) active y : ℂ) * primeActivePhase P active ζ Θ x
          else 0) f g =
      cleanRawPairing (finiteProductWeight (physicalLabelLaw V)) (primeActivePhase P active ζ Θ)
        (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList f)
        (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList g) := by
  let F := fun (A B : Finset I) (c : ∀ i : ↥(active \ (A ∪ B)), P i.val)
      (_ : ∀ i : A, P i.val) (_ : ∀ i : B, P i.val) =>
    primeTuplePhase ζ Θ (∏ i : ↥(active \ (A ∪ B)), (c i).val)
  have hK : finiteAsymmetricComparisonKernel (physicalLabelLaw V) active F ∅ ∅ =
      fun x y => if finiteSharedCompatible active x y then
        (finiteFreshMass (physicalLabelLaw V) active y : ℂ) * primeActivePhase P active ζ Θ x
        else 0 := by
    funext x y
    unfold finiteAsymmetricComparisonKernel finiteAsymmetricKernel F
    simp only [finiteCoordinateRestrict, primeActivePhase]
    have hp := prod_coe_sort (active \ ((∅ : Finset I) ∪ ∅)) (fun i => (x i).val)
    rw [hp]
    simp only [union_self, sdiff_empty]
  have hp := finite_asymmetric_comparison_pairing_tail_projection
    (physicalLabelLaw V) hmass active ∅ ∅ (empty_subset _) (empty_subset _)
    (by simpa only [union_self, sdiff_empty] using hμ) F f g
  rw [hK] at hp
  exact hp.trans (finite_shared_raw_pairing_tail_average
    (physicalLabelLaw V) hmass active (primeActivePhase P active ζ Θ) f g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_raw_pairing {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) {J ell : ℕ} (V : G → ℝ)
    (hmass : ∀ g, ∑ v : P g, physicalLabelLaw V g v = 1)
    (hμ : ∀ g (v : P g), physicalLabelLaw V g v ≠ 0)
    (ζ Θ : ℝ) (f g : RepeatedBigLists P J ell → ℂ) :
    cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
        (fun source target => ∑ aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))),
          repeatedBigUnbannedKernel V (fun _ _ => 1) (fun _ => ∅) ζ (fun _ _ _ => 1)
            aux source target * physicalReturnPhase Θ (repeatedBigD (fun _ => ∅) source aux)) f g =
      cleanRawPairing (finiteProductWeight
          (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
        (primeActivePhase (fun i : RepeatedBigFlatIndex G J ell => P i.1)
          (repeatedBigFlatActive J ell) ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) f)
        (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) g) := by
  rw [clean_kernel_pairing_equiv (repeatedBigFlatEquiv P J ell)]
  simp only [repeated_big_prime_raw_kernel_eq, repeated_big_active_mass_flat,
    Equiv.apply_symm_apply]
  have hp := prime_raw_fresh_pairing_tail_average
    (fun i : RepeatedBigFlatIndex G J ell => P i.1) (fun i => V i.1)
    (fun i => hmass i.1) (repeatedBigFlatActive J ell) (fun i _ v => hμ i.1 v)
    ζ Θ (finiteGroupFlattenFunction f) (finiteGroupFlattenFunction g)
  rw [repeatedBigPrimeTailSlots_compl] at hp
  exact hp
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerGroupImage
    (s : FullMixedLedgerState n (M := M) B) (g : Fin N) : Finset ((h : Fin N) × P h) :=
  (s.1 g).image (Sigma.mk g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_group_image_update
    (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
    (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (tag : Option (J ⊕ K))
    (s : FullMixedLedgerState n (M := M) B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s.2)
    (hs : FullMixedLedgerCovers n B s)
    (hw : fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2 e ≠ 0)
    (g : Fin N) :
    fullMixedLedgerGroupImage n B (fullMixedLedgerTarget n S B A Δ D tag s e) g =
      fullMixedLedgerGroupImage n B s g ∪ fullMixedEventGroupBirthImage n S B A Δ D tag s.2 e g := by
  cases tag with
  | none =>
    simp only [fullMixedLedgerGroupImage, fullMixedLedgerTarget, finiteLedgerEventTarget,
      fullMixedLedgerUpdate, fullMixedEventGroupBirthImage, fullMixedBirthCapacity]
    simp
  | some tag =>
    cases tag with
    | inl j =>
      rw [full_mixed_ghost_group_birth_image]
      change (s.1 g ∪ univ.image (fun i => ((e.down g).2.2 i).1)).image (Sigma.mk g) = _
      rw [image_union, image_image]
      ext z
      simp only [fullMixedLedgerGroupImage, mem_union, mem_image, Function.comp_apply]
    | inr k =>
      rw [full_mixed_edge_group_birth_image]
      have hl := full_edge_ledger_local_weight_ne_zero n (S k) B (A k) (Δ k) (D k)
        (ω k) μ ρ V s.2 e hw g
      have hu := bounded_edge_ledger_union_of_nonzero (n g)
        (Δ k (productActiveMemorySplit (S k) B s.2).1 e.1 g)
        (D k (productActiveMemorySplit (S k) B s.2).1 e.1 g)
        (S k g)ᶜ.card B (s.1 g) (μ g) ρ (V g)
        ((productActiveMemorySplit (S k) B s.2).2 g) (e.2 g) (hs g).2 hl
      unfold fullMixedLedgerGroupImage
      change (fullEdgeLedgerUpdate n (S k) B (A k) (Δ k) (D k) s.1 s.2 e g).image
        (Sigma.mk g) = _
      unfold fullEdgeLedgerUpdate fullActiveEdgeEventTarget
      simp only [Equiv.apply_symm_apply]
      change (s.1 g ∪ univ.image (unrestrictedBoundedEventTarget (n g)
        (Δ k (productActiveMemorySplit (S k) B s.2).1 e.1 g)
        (D k (productActiveMemorySplit (S k) B s.2).1 e.1 g)
        (S k g)ᶜ.card B ((productActiveMemorySplit (S k) B s.2).2 g) (e.2 g)).1).image
          (Sigma.mk g) = _
      rw [hu, image_union, image_image]
      ext z
      simp only [ mem_union, mem_image, Function.comp_apply]
end Full
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMicroAssignmentMajorant (c L q : ℝ) (r jStar J : ℕ)
    (z : ℝ) (u : ℕ) : ℝ :=
  ∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
    primeAssignmentTerm ((candidatePIndices c L).biUnion (candidatePBand (c*L))) q z
      (candidateMicroAssignmentNormalization c L r J) u
      (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_coefficient_le_micro_assignment {c L q z : ℝ}
    (hcL : 0 ≤ c*L) (hq : 0 ≤ q)
    (hpool : ∀ p ∈ (candidatePIndices c L).biUnion (candidatePBand (c*L)),
      (p : ℝ) ≤ Real.exp (Real.sqrt L)) (r jStar J : ℕ) (hJ : J ≤ jStar)
    (hz : ∀ j ∈ candidateMacroQIndices c L J, ∀ p ∈ candidateQBand (c*L) j, z < (p : ℝ))
    (u : ℕ) : candidateCoefficient c L q r jStar u ≤
      candidateMicroAssignmentMajorant c L q r jStar J z u := by
  classical
  let P : candidatePIndices c L → Finset ℕ := fun g => candidatePBand (c*L) g.val
  have hprime : ∀ g p, p ∈ P g → p.Prime := fun _ _ hp => (mem_filter.mp hp).2
  have hdisj : Pairwise (fun g h => Disjoint (P g) (P h)) := by
    intro g h hne
    exact pairwise_disjoint_dyadicPrimeBand hcL (by norm_num) (by norm_num)
      (fun he => hne (Subtype.ext he))
  have hUnion : univ.biUnion P = (candidatePIndices c L).biUnion (candidatePBand (c*L)) := by
    ext p
    simp [P]
  have hW : 0 ≤ markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
      (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (u : ℤ) :=
    marked_divisor_weight_nonneg _ _ hq _ _ (fun _ _ => sum_nonneg (fun _ _ => by positivity)) _
  unfold candidateCoefficient
  refine (mul_le_mul_of_nonneg_right
    (candidate_Q_free_weight_le_micro_majorant hcL r jStar J hJ hz _ u) hW).trans ?_
  rw [one_marked_weight_unmarked_sum _ _ q _ hdisj u]
  unfold candidateMicroQFreeMajorant candidateMicroAssignmentMajorant
  rw [candidateMicroAssignmentChoices, ordered_slot_sum_test_sum, sum_mul]
  simp_rw [mul_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  have hfree : Disjoint
      (orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x).primeFactors (univ.biUnion P) := by
    rw [hUnion]
    exact candidate_micro_Q_product_free hcL hpool r jStar J x
  have h := free_mark_assignment_term P hprime hdisj y
    (candidate_micro_Q_product_pos c L r jStar J x).ne' hfree hq
    (by positivity : 0 ≤ (r.factorial : ℝ)^(candidateMicroQIndices c L J).card)
    (show 0 ≤ ∏ g ∈ candidatePIndices c L, ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ) from
      prod_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))) z u
  rw [hUnion] at h
  by_cases hd : orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x ∣ u ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z →
        p ∉ (candidatePIndices c L).biUnion (candidatePBand (c*L)) →
          p ∣ u → p ∣ orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x
  · simpa only [primeAssignmentCondition, hd, if_true, candidateMicroAssignmentNormalization, P] using h
  · simpa only [primeAssignmentCondition, hd, if_false, candidateMicroAssignmentNormalization, P] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_coefficient_le_micro_assignment {c q θ : ℝ}
    (hc : 0 < c) (hq : 0 ≤ q) (r J : ℕ) (hθ : θ < 2*c/(2 : ℝ)^J) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J ≤ jStar → ∀ u : ℕ,
      candidateCoefficient c L q r jStar u ≤
        candidateMicroAssignmentMajorant c L q r jStar J (Real.exp (θ*L)) u := by
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_gt_atTop (0 : ℝ)] with L hpool hL
  intro jStar hj u
  exact candidate_coefficient_le_micro_assignment (mul_nonneg hc.le hL.le) hq hpool r jStar J hj
    (candidate_macro_Q_band_above hc.le hL J hθ) u
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_modulus_error_sum {I : Type*} [Fintype I]
    (w D : I → ℝ) (hw : ∀ i, 0 ≤ w i) {A B C M H : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hD : ∀ i, D i ≤ M) (hrec : (∑ i, w i / D i) = H)
    (hmass : (∑ i, w i) ≤ M*H) :
    (∑ i, w i * (A / D i + B*D i + C)) ≤ (A + B*M^2 + C*M)*H := by
  have herr : (∑ i, w i * (B*D i+C)) ≤ (B*M+C)*(M*H) := by
    calc
      _ ≤ ∑ i, w i * (B*M+C) := sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hD i) hB) le_rfl) (hw i))
      _ = (B*M+C)*(∑ i, w i) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have heq : (∑ i, w i * (A / D i + B*D i+C)) =
      A*(∑ i, w i/D i) + ∑ i, w i*(B*D i+C) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq, hrec]
  calc
    _ ≤ A*H + (B*M+C)*(M*H) := add_le_add le_rfl herr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_assignment_error_sum (c L : ℝ) (r jStar J : ℕ)
    {A B C M : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hN : 0 ≤ candidateMicroAssignmentNormalization c L r J)
    (hD : ∀ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
      (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) ≤ M)
    (hrec : (∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
      (1 / candidateMicroAssignmentNormalization c L r J) /
        (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) =
          candidateMicroQHarmonicMass c L r jStar J)
    (hmass : (∑ _x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
      1 / candidateMicroAssignmentNormalization c L r J) ≤
        M*candidateMicroQHarmonicMass c L r jStar J) :
    (∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
      (1 / candidateMicroAssignmentNormalization c L r J) *
        (A / (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) +
          B*(orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) + C)) ≤
      (A+B*M^2+C*M)*candidateMicroQHarmonicMass c L r jStar J := by
  classical
  exact weighted_modulus_error_sum _ _ (fun _ => by positivity) hB hC hM hD hrec hmass
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedBirthResidualPhase : (tag : Option (J ⊕ K)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullPermutationMixedEvent n S B A Δ D tag x → ℂ
  | none, _, _ => 1
  | some (.inl _), _, _ => 1
  | some (.inr k), x, e => edgePhase k (fun _ => ∅) x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, DecidableEq (P g)] in
theorem full_mixed_local_freshness_factor
    (hedge : ∀ k H x e,
      edgePhase k H x e =
        (if FullMixedLocalBirthAvoids (J := J) n S B A Δ D H (some (.inr k)) x e ∧
            FullMixedLocalBirthDistinct (J := J) n S B A Δ D (some (.inr k)) x e then 1 else 0) *
          edgePhase k (fun _ => ∅) x e)
    (tag : Option (J ⊕ K)) (s : FullMixedLedgerState n (M := M) B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s.2) :
    fullMixedLedgerPhase n S B A Δ D edgePhase tag s e =
      (if FullMixedLocalBirthAvoids n S B A Δ D s.1 tag s.2 e ∧
          FullMixedLocalBirthDistinct n S B A Δ D tag s.2 e then 1 else 0) *
        fullMixedBirthResidualPhase n S B A Δ D edgePhase tag s.2 e := by
  cases tag with
  | none =>
    have ha : FullMixedLocalBirthAvoids n S B A Δ D s.1 none s.2 e := by
      intro a
      exact Fin.elim0 a.2
    have hd : FullMixedLocalBirthDistinct n S B A Δ D none s.2 e := by
      intro a
      exact Fin.elim0 a.2
    simp only [fullMixedLedgerPhase, fullMixedBirthResidualPhase, if_pos (And.intro ha hd), mul_one]
  | some tag =>
    cases tag with
    | inl j =>
      change fullMixedGhostFreshnessPhase n S B A Δ D j (fun g => (s.1 g, s.2 g)) e = _
      rw [full_mixed_ghost_freshness_phase_birth_mask n S B A Δ D j s.1 s.2 e]
      simp only [fullMixedBirthResidualPhase, mul_one]
    | inr k => exact hedge k s.1 s.2 e
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Paths
variable {J K G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end Paths
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_power_four_le_avoidance_square {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, 1 ≤ W → W ≤ Real.exp (θ*L) →
      L^(-(4 : ℝ)) ≤ (∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)))^2 := by
  let C := (2*primeEulerProductUpperConstant)*(1+θ)
  have hC : 0 < C := by dsimp [C]; positivity [primeEulerProductUpperConstant_pos]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 2),
    eventually_ge_atTop C] with L hL hlog hCL
  intro W hW hWup
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP : ∀ p ∈ primeBand 0 W, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hV := finite_prime_avoidance_product_lower (primeBand 0 W) hP hW
    (fun p hp => ((mem_primeBand_iff le_rfl (zero_le_one.trans hW) p).mp hp).2.2)
  have hden : 0 < (2*primeEulerProductUpperConstant)*Real.log (2*W) := by
    apply mul_pos (by positivity [primeEulerProductUpperConstant_pos])
    apply Real.log_pos
    linarith
  have hlogW : Real.log W ≤ θ*L := by
    simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans_le hW) hWup
  have hd : (2*primeEulerProductUpperConstant)*Real.log (2*W) ≤ L^2 := by
    have hlogprod : Real.log (2*W) ≤ (1+θ)*L := by
      rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hW).ne']
      nlinarith
    calc
      _ ≤ (2*primeEulerProductUpperConstant)*((1+θ)*L) :=
        mul_le_mul_of_nonneg_left hlogprod (by positivity [primeEulerProductUpperConstant_pos])
      _ = C*L := by dsimp [C]; ring
      _ ≤ L*L := mul_le_mul_of_nonneg_right hCL hL0.le
      _ = L^2 := by ring
  have hsmall : 1/L^2 ≤ ∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)) :=
    (div_le_div_of_nonneg_left zero_le_one hden hd).trans hV
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 1/L^2) hsmall 2
  have heq : L^(-(4 : ℝ)) = (1/L^2)^2 := by
    rw [Real.rpow_neg hL0.le]
    norm_num [Real.rpow_natCast]
    ring
  rw [heq]
  exact hsquare
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
end
