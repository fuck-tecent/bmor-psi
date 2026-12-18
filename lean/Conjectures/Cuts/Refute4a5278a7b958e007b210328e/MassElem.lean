import Mathlib
/- The phase antiderivative and Fourier expansion are adapted from the public
   Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
   files Phases.lean and Weighted.lean at 540fa4e9b2134.  The original sources
   are lixiang90's SeparatedMeanValues and WeightedMeanValues (Apache-2.0).
   We use only elementary absolute summation for the cross terms. -/
/- Adapted from lixiang90, AnalyticNumberTheory/SieveMethods/SeparatedMeanValues.lean,
   blob f4d3af13, frequency_mean_square_of_hilbert, Apache-2.0. -/
open Complex Real Finset MeasureTheory
open scoped Classical
namespace Shift18MV74

private noncomputable def phase (x t : ℝ) : ℂ := Complex.exp (I*(x:ℂ)*t)

private theorem phase_pair (x y t : ℝ) :
    phase x t*star (phase y t) = phase (x-y) t := by
  simp only [phase,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
  congr 1; push_cast; ring

private theorem phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := by simp [phase,Complex.norm_exp]

private theorem phase_deriv (x t : ℝ) : HasDerivAt (phase x) (phase x t*(I*(x:ℂ))) t := by
  change HasDerivAt (fun u : ℝ => Complex.exp (I*(x:ℂ)*u)) _ t
  simpa [phase] using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (I*(x:ℂ)) |>.cexp

/-- A bound for the Hilbert form of every phase twist bounds the integral's
deviation from its diagonal by twice that constant. -/
theorem frequency_mean_square_of_hilbert {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    (hx : Set.InjOn x (S : Set ι)) {M : ℝ}
    (hform : ∀ u : ι → ℂ, (∀ i∈S, ‖u i‖=‖c i‖) →
      ‖∑ i∈S, ∑ j∈S, if i=j then (0:ℂ) else u i*star (u j)/((x i-x j:ℝ):ℂ)‖≤M) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ i ∈ S, c i*Complex.exp (I*(x i:ℂ)*t)‖^2)-
      (b-a)*(∑ i ∈ S, ‖c i‖^2)| ≤ 2*M := by
  classical
  let v (i : ι) (t : ℝ) := c i*phase (x i) t
  let A (i j : ι) (t : ℝ) := v i t*star (v j t)
  let D := ∑ i ∈ S, ‖c i‖^2
  let B (t : ℝ) := ∑ i ∈ S, ∑ j ∈ S, if i=j then (0:ℂ) else A i j t/((x i-x j:ℝ):ℂ)
  let F (t : ℝ) := ∑ i ∈ S, ∑ j ∈ S, if i=j then (t:ℂ)*(‖c i‖^2:ℝ) else -I*(A i j t/((x i-x j:ℝ):ℂ))
  have hA (i j : ι) (t : ℝ) : A i j t = c i*star (c j)*phase (x i-x j) t := by
    simp only [A,v,star_mul,← phase_pair]
    ring
  have hn (z : ℂ) : z*star z = ((‖z‖^2:ℝ):ℂ) := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hdiag (i : ι) (t : ℝ) : A i i t = ((‖c i‖^2:ℝ):ℂ) := by
    rw [hA,sub_self]; simp only [phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]; exact hn _
  have hterm (i) (hi : i∈S) (j) (hj : j∈S) (t : ℝ) :
      HasDerivAt (fun u : ℝ => if i=j then (u:ℂ)*(‖c i‖^2:ℝ) else -I*(A i j u/((x i-x j:ℝ):ℂ))) (A i j t) t := by
    by_cases he : i=j
    · subst j; simp only [ite_true,hdiag]; convert (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const ((‖c i‖^2:ℝ):ℂ) using 1 <;> push_cast <;> simp
    · have hd : x i-x j ≠ 0 := fun H => he (hx hi hj (sub_eq_zero.mp H))
      have hd' : ((x i-x j:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
      simp only [he,ite_false,hA]
      convert ((((phase_deriv (x i-x j) t).const_mul (c i*star (c j))).div_const ((x i-x j:ℝ):ℂ)).const_mul (-I)) using 1
      field_simp
      ring_nf
      simp [Complex.I_sq]
  have hnorm (t : ℝ) : ((‖∑ i ∈ S, v i t‖^2:ℝ):ℂ) = ∑ i ∈ S, ∑ j ∈ S, A i j t := by
    rw [← hn,star_sum,Finset.sum_mul]
    exact sum_congr rfl fun i _ => Finset.mul_sum ..
  have hderiv (t : ℝ) : HasDerivAt F ((‖∑ i ∈ S, v i t‖^2:ℝ):ℂ) t := by
    rw [hnorm]; exact HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun j hj => hterm i hi j hj t
  have hc : Continuous (fun t : ℝ => ((‖∑ i ∈ S, v i t‖^2:ℝ):ℂ)) := by
    dsimp only [v,phase]; fun_prop
  have hin := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun t _ => hderiv t) (hc.intervalIntegrable ..)
  rw [intervalIntegral.integral_ofReal] at hin
  have hF (t : ℝ) : F t = (t:ℂ)*(D:ℂ)-I*B t := by
    have hi (i j : ι) : (if i=j then (t:ℂ)*(‖c i‖^2:ℝ) else -I*(A i j t/((x i-x j:ℝ):ℂ))) =
        (if i=j then (t:ℂ)*(‖c i‖^2:ℝ) else 0)- I*(if i=j then 0 else A i j t/((x i-x j:ℝ):ℂ)) := by
      split_ifs <;> ring
    simp only [F,B,D,hi,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq,Complex.ofReal_sum]
    congr 1
    exact (sum_congr rfl (fun i hi => ite_eq_left hi)).trans (Finset.mul_sum ..).symm
  have hB (t : ℝ) : ‖B t‖ ≤ M := hform (fun i => v i t) (fun i _ => by simp [v,phase_norm])
  let J := ∫ t in a..b, ‖∑ i ∈ S, v i t‖^2
  have he : ((J-(b-a)*D:ℝ):ℂ) = -I*(B b-B a) := by
    push_cast
    change (J:ℂ) = _ at hin
    rw [hin,hF,hF]; ring
  change |J-(b-a)*D| ≤ _
  rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,norm_neg,Complex.norm_I,one_mul]
  linarith only [norm_sub_le (B b) (B a),hB b,hB a]

noncomputable section

def dirichletPoly (a : ℕ → ℂ) (N : ℕ) (s : ℂ) := ∑ n ∈ Icc 1 N, a n * (n:ℂ)^(-s)

private def fee (m n : ℕ) := (n:ℝ)⁻¹ + ((m-n:ℕ):ℝ)⁻¹

private theorem fee_nonneg (m n : ℕ) : 0 ≤ fee m n := by
  unfold fee
  positivity

private theorem fee_sum {K : ℕ} (hl : 1 ≤ Real.log K) (m : ℕ) (hm : m ∈ Icc 1 K) :
    ∑ n ∈ Icc 1 K, fee m n ≤ 4 * Real.log K := by
  have hH : (∑ n ∈ Icc 1 K, (n:ℝ)⁻¹) ≤ 2 * Real.log K := by
    have hr := harmonic_le_one_add_log K
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hr
    simp only [Rat.cast_inv, Rat.cast_natCast] at hr
    linarith
  simp only [fee, Finset.sum_add_distrib]
  let J := (Icc 1 K).filter (fun n => n < m)
  have hs : (∑ n ∈ Icc 1 K, ((m-n:ℕ):ℝ)⁻¹) = ∑ n ∈ J, ((m-n:ℕ):ℝ)⁻¹ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have hmn : m ≤ n := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hn, h'⟩))
    simp [Nat.sub_eq_zero_of_le hmn]
  have hr : J.image (m - ·) ⊆ Icc 1 K := by
    intro d hd
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
    have := (mem_filter.mp hn).2
    have := (mem_Icc.mp hm).2
    rw [mem_Icc]
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d:ℝ)⁻¹) hr
    (fun d _ _ => by positivity)
  rw [sum_image] at ht
  · rw [hs]
    linarith
  · intro n hn r hr he
    have := (mem_filter.mp hn).2
    have := (mem_filter.mp hr).2
    dsimp at he
    omega

private theorem one_side {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    {u v : ℂ} (hu : ‖u‖^2 ≤ Real.exp 4 * (m:ℝ)⁻¹)
    (hv : ‖v‖^2 ≤ Real.exp 4 * (n:ℝ)⁻¹) :
    ‖u‖ * ‖v‖ / |Real.log m - Real.log n| ≤ Real.exp 4 * fee m n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnm' : (n:ℝ) < m := by exact_mod_cast hnm
  have hm' : (0:ℝ) < m := hn'.trans hnm'
  have hd := Real.log_lt_log hn' hnm'
  have hb := Real.log_le_sub_one_of_pos (div_pos hn' hm')
  rw [Real.log_div hn'.ne' hm'.ne'] at hb
  have he : 1 - (n:ℝ) / m ≤ Real.log m - Real.log n := by linarith
  rw [abs_of_pos (sub_pos.mpr hd), div_le_iff₀ (sub_pos.mpr hd)]
  calc
    _ ≤ Real.exp 4 * (n:ℝ)⁻¹ := by
      have hh := hu.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hn' hnm'.le) (Real.exp_pos _).le)
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    _ = Real.exp 4 * fee m n * (1 - (n:ℝ) / m) := by
      rw [fee, Nat.cast_sub hnm.le]
      have h : (m:ℝ) - n ≠ 0 := (sub_pos.mpr hnm').ne'
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (Real.exp_pos _).le (fee_nonneg m n))

private theorem double_fee {K : ℕ} (hl : 1 ≤ Real.log K) :
    (∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, fee m n) ≤ (K:ℝ) * (4*Real.log K) := by
  have h := sum_le_sum (s := Icc 1 K) (fun m hm => fee_sum hl m hm)
  simpa [Nat.card_Icc, nsmul_eq_mul] using h

private theorem cross_terms {K : ℕ} (hl : 1 ≤ Real.log K) (u : ℕ → ℂ)
    (hu : ∀ n ∈ Icc 1 K, ‖u n‖^2 ≤ Real.exp 4 * (n:ℝ)⁻¹) :
    ‖∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, if m = n then (0:ℂ)
      else u m * star (u n) / ((-Real.log m - -Real.log n:ℝ):ℂ)‖ ≤
      8 * Real.exp 4 * K * Real.log K := by
  calc
    _ ≤ ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, Real.exp 4 * (fee m n + fee n m) := by
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun m hm => ?_)
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun n hn => ?_)
      by_cases h : m = n
      · rw [ite_eq_left h, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (add_nonneg (fee_nonneg _ _) (fee_nonneg _ _))
      rw [ite_eq_right h, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        neg_sub_neg, mul_add]
      rcases lt_or_gt_of_ne h with h|h
      · rw [mul_comm ‖u m‖]
        exact (one_side (mem_Icc.mp hm).1 h (hu n hn) (hu m hm)).trans
          (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (fee_nonneg _ _)))
      · rw [abs_sub_comm]
        exact (one_side (mem_Icc.mp hn).1 h (hu m hm) (hu n hn)).trans
          (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (fee_nonneg _ _)))
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      have h := double_fee hl
      have h' := double_fee hl
      rw [Finset.sum_comm] at h'
      linarith only [mul_le_mul_of_nonneg_left (add_le_add h h') (Real.exp_pos 4).le]


theorem elementary_mean (a : ℕ → ℂ) (N : ℕ) (σ A : ℝ) (hl : 1 ≤ Real.log N)
    (hcoef : ∀ n ∈ Icc 1 N, ‖a n‖^2 * (n:ℝ)^(-2*σ) ≤ Real.exp 4 * (n:ℝ)⁻¹) :
    (∫ t in A..(A+N), ‖dirichletPoly a N ((σ:ℂ)+(t:ℂ)*I)‖^2) ≤
      18 * Real.exp 4 * N * Real.log N := by
  let S := Icc 1 N
  let x := fun n : ℕ => -Real.log n
  let c := fun n : ℕ => a n*(((n:ℝ)^(-σ):ℝ):ℂ)
  have hx : Set.InjOn x (S : Set ℕ) := by
    intro m hm n hn he
    have hp : (0:ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
    have hq : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    exact_mod_cast Real.log_injOn_pos hp hq (neg_injective he)
  have hn (n : ℕ) : ‖c n‖^2=‖a n‖^2*(n:ℝ)^(-2*σ) := by
    dsimp only [c];rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ←Real.rpow_natCast ((n:ℝ)^(-σ)) 2,←Real.rpow_mul (Nat.cast_nonneg _)];congr 2;push_cast;ring
  have hv (t : ℝ) : dirichletPoly a N ((σ:ℂ)+(t:ℂ)*I)=∑n∈S,c n*Complex.exp (I*(x n:ℂ)*t) := by
    apply sum_congr rfl
    intro n hn'
    have hp : 0<(n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn').1
    dsimp only [x,c]
    rw [mul_assoc]
    congr 1
    rw [←Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),←Complex.ofReal_log hp.le,
      Real.rpow_def_of_pos hp,Complex.ofReal_exp,←Complex.exp_add]
    congr 1;push_cast;ring

  have hc (n : ℕ) (h : n ∈ S) : ‖c n‖^2 ≤ Real.exp 4 * (n:ℝ)⁻¹ :=
    (hn n).trans_le (hcoef n h)
  have h := frequency_mean_square_of_hilbert S x c hx
    (fun u hu => cross_terms hl u (fun n h => by rw [hu n h]; exact hc n h)) A (A + N)
  have hD : (∑ n ∈ S, ‖c n‖^2) ≤ Real.exp 4 * (2 * Real.log N) := by
    refine (sum_le_sum hc).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hr := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hr
    simp only [Rat.cast_inv, Rat.cast_natCast] at hr
    dsimp only [S]
    linarith
  simp only [← hv, add_sub_cancel_left] at h
  linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)]

end
end Shift18MV74
