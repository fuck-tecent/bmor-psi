import Conjectures.Cuts.Refute20a9f61063251284452456cd.GoodDefs

/-! Elementary smoothed Dirichlet means. Two interval integrals give an
absolutely summable inverse-square kernel for the frequency differences. -/

noncomputable section
namespace Shift20
open MeasureTheory Finset Complex
open scoped Classical

private def osc (x t : ℝ) : ℂ := Complex.exp (I*(x:ℂ)*t)

private theorem osc_norm (x t : ℝ) : ‖osc x t‖ = 1 := by
  simp [osc, Complex.norm_exp]

private theorem osc_pair (x y t : ℝ) :
    osc x t*star (osc y t) = osc (x-y) t := by
  simp only [osc,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem osc_add (x u v : ℝ) : osc x (u+v) = osc x u * osc x v := by
  simp [osc,mul_add,Complex.exp_add]

private def oscInt (l x : ℝ) : ℂ := ∫ t in Set.Icc (-l) l, osc x t

set_option maxHeartbeats 600000 in
private theorem osc_bound {x l : ℝ} (hx : x ≠ 0) (hl : 0 < l) :
    ‖oscInt l x‖ ≤ 2 / |x| := by
  have hd (t : ℝ) : HasDerivAt (osc x) (osc x t * (I*(x:ℂ))) t := by
    change HasDerivAt (fun u : ℝ => Complex.exp (I*(x:ℂ)*u)) _ t
    simpa [osc] using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (I*(x:ℂ)) |>.cexp
  have hc : Continuous (fun t : ℝ => osc x t * (I*(x:ℂ))) := by
    exact (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).mul continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-l) (b:=l)
    (fun t _ => hd t) (hc.intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le (by linarith : -l ≤ l),← integral_Icc_eq_integral_Ioc,
    integral_mul_const] at hi
  have h := norm_sub_le (osc x l) (osc x (-l))
  rw [← hi, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    osc_norm, osc_norm, show (1:ℝ)+1=2 by norm_num] at h
  exact (le_div_iff₀ (abs_pos.mpr hx)).mpr h

private theorem osc_zero (l : ℝ) (hl : 0 < l) : oscInt l 0 = ((2*l:ℝ):ℂ) := by
  have h : 0 ≤ l - -l := by linarith
  simp only [oscInt,osc,ofReal_zero,mul_zero,zero_mul,exp_zero,setIntegral_const,Real.volume_real_Icc,max_eq_left h,Complex.real_smul]
  ring

private def freq (n : ℕ) : ℝ := -Real.log n
private def amp (d : ℕ → ℂ) (n : ℕ) : ℂ := d n * (((n:ℝ)^(-(1:ℝ)/2):ℝ):ℂ)

private theorem amp_sq (d : ℕ → ℂ) (n : ℕ) : ‖amp d n‖^2 = ‖d n‖^2 / (n:ℝ) := by
  rw [amp,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (-(1:ℝ)/2)*(↑(2:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one,div_eq_mul_inv]

private theorem poly_osc (K : ℕ) (d : ℕ → ℂ) (t : ℝ) :
    poly K d t = ∑ n ∈ Icc 1 K, amp d n * osc (freq n) t := by
  apply sum_congr rfl
  intro n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  dsimp only [amp,osc,freq]
  rw [mul_assoc]
  congr 1
  rw [←Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),←Complex.ofReal_log hp.le,
      Real.rpow_def_of_pos hp,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem poly_cont (K : ℕ) (d : ℕ → ℂ) : Continuous (poly K d) := by
  rw [funext (poly_osc K d)]
  unfold osc
  fun_prop

private theorem smooth_identity (K : ℕ) (d : ℕ → ℂ) (u l : ℝ) :
    ((∫ x in Set.Icc (-l) l, ∫ y in Set.Icc (-l) l, ‖poly K d (u+x+y)‖^2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, (amp d m * star (amp d n) * osc (freq m - freq n) u) *
          oscInt l (freq m - freq n) ^ 2 := by
  let P (m n : ℕ) := amp d m * star (amp d n) * osc (freq m - freq n) u
  have he (x y : ℝ) :
      ((‖poly K d (u+x+y)‖^2 : ℝ):ℂ) =
        ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K,
          P m n * osc (freq m - freq n) x * osc (freq m - freq n) y := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,←Complex.star_def,poly_osc,star_sum,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [P,star_mul]
    rw [show amp d m * osc (freq m) (u+x+y) * (star (osc (freq n) (u+x+y)) * star (amp d n))
      = amp d m * star (amp d n) * (osc (freq m) (u+x+y) * star (osc (freq n) (u+x+y))) by ring]
    rw [osc_pair,osc_add,osc_add]
    ring
  have haux (b : ℕ → ℕ → ℂ) :
      (∫ y in Set.Icc (-l) l, ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K,
          b m n * osc (freq m - freq n) y) =
        ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, b m n * oscInt l (freq m - freq n) := by
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro m _
      rw [integral_finsetSum]
      · simp only [oscInt,integral_const_mul]
      · intro n _
        exact (show Continuous (fun y => b m n * osc (freq m - freq n) y) by
          unfold osc; fun_prop).integrableOn_Icc
    · intro m _
      exact (show Continuous (fun y => ∑ n ∈ Icc 1 K, b m n * osc (freq m - freq n) y) by
        unfold osc; fun_prop).integrableOn_Icc
  have haux' (x : ℝ) :
      ((∫ y in Set.Icc (-l) l, ‖poly K d (u+x+y)‖^2:ℝ):ℂ) =
        ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, (P m n * oscInt l (freq m - freq n)) * osc (freq m - freq n) x := by
    rw [← integral_complex_ofReal]
    simp only [he]
    rw [haux (fun m n => P m n * osc (freq m - freq n) x)]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
  rw [←integral_complex_ofReal]
  simp only [haux']
  rw [haux (fun m n => P m n * oscInt l (freq m - freq n))]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by dsimp [P]; ring

private def gap (m n : ℕ) := (((m - n : ℕ) : ℝ)⁻¹)^2

private theorem sum_sqrec (K : ℕ) :
    (∑ d ∈ Icc 1 K, ((d:ℝ)⁻¹)^2) ≤ 2 := by
  have hs : Icc 1 K = Ico 1 (K+1) := by ext; simp
  rw [hs, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  let f := fun i : ℕ => 2 / ((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range K, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      simp only [f,Nat.cast_add,Nat.cast_one]
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    _ = f 0 - f K := by
      rw [← neg_sub (f K),← sum_range_sub f,← sum_neg_distrib]
      simp
    _ ≤ 2 := by
      have hp : 0 ≤ f K := by dsimp [f]; positivity
      simpa [f] using sub_le_self (2:ℝ) hp

private theorem gap_row (K m : ℕ) (hm : m ∈ Icc 1 K) :
    (∑ n ∈ Icc 1 K, gap m n) ≤ 2 := by
  let J := (Icc 1 K).filter (fun n => n < m)
  have hs : (∑ n ∈ Icc 1 K, gap m n) = ∑ n ∈ J, gap m n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have hmn : m ≤ n := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hn, h'⟩))
    simp [gap,Nat.sub_eq_zero_of_le hmn]
  have hr : J.image (m - ·) ⊆ Icc 1 K := by
    intro d hd
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
    have := (mem_filter.mp hn).2
    have := (mem_Icc.mp hm).2
    rw [mem_Icc]
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => ((d:ℝ)⁻¹)^2) hr
    (fun d _ _ => by positivity)
  rw [sum_image] at ht
  · rw [hs]
    exact ht.trans (sum_sqrec K)
  · intro n hn r hrr he
    have := (mem_filter.mp hn).2
    have := (mem_filter.mp hrr).2
    dsimp at he
    omega

private theorem gap_col (K n : ℕ) :
    (∑ m ∈ Icc 1 K, gap m n) ≤ 2 := by
  let J := (Icc 1 K).filter (fun m => n < m)
  have hs : (∑ m ∈ Icc 1 K, gap m n) = ∑ m ∈ J, gap m n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm h
    have hmn : m ≤ n := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hm, h'⟩))
    simp [gap,Nat.sub_eq_zero_of_le hmn]
  have hr : J.image (· - n) ⊆ Icc 1 K := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hd
    have := (mem_filter.mp hm).2
    have := (mem_Icc.mp (mem_filter.mp hm).1).2
    rw [mem_Icc]
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => ((d:ℝ)⁻¹)^2) hr
    (fun d _ _ => by positivity)
  rw [sum_image] at ht
  · rw [hs]
    exact ht.trans (sum_sqrec K)
  · intro m hm r hrr he
    have := (mem_filter.mp hm).2
    have := (mem_filter.mp hrr).2
    dsimp at he
    omega

private theorem off_diag {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) {l : ℝ} (_hl : 0 < l) :
    (2 / |freq m - freq n|)^2 ≤ 4 * (m:ℝ)^2 * gap m n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnm' : (n:ℝ) < m := by exact_mod_cast hnm
  have hm' : (0:ℝ) < m := hn'.trans hnm'
  have hd := Real.log_lt_log hn' hnm'
  have hb := Real.log_le_sub_one_of_pos (div_pos hn' hm')
  rw [Real.log_div hn'.ne' hm'.ne'] at hb
  have he : ((m:ℝ)-n)/m ≤ Real.log m - Real.log n := by
    rw [sub_div,div_self hm'.ne']
    linarith
  have hk : 0 < (m:ℝ)-n := by linarith
  rw [freq,freq,neg_sub_neg,abs_sub_comm,abs_of_pos (sub_pos.mpr hd),gap,Nat.cast_sub hnm.le]
  calc
    _ ≤ (2 / (((m:ℝ)-n)/m))^2 := by gcongr
    _ = _ := by rw [div_div_eq_mul_div,div_eq_mul_inv]; ring

private theorem smooth_est (K : ℕ) (d : ℕ → ℂ) (u l : ℝ) (hl : 0 < l)
    (C : ℕ → ℕ → ℝ) (hc : ∀ m n, 0 ≤ C m n)
    (hh : ∀ m ∈ Icc 1 K, ∀ n ∈ Icc 1 K, n < m →
           ‖amp d m‖*‖amp d n‖*(4 * (m:ℝ)^2 * gap m n) ≤ C m n) :
    |(∫ x in Set.Icc (-l) l, ∫ y in Set.Icc (-l) l, ‖poly K d (u+x+y)‖^2) -
        (2*l)^2 * (∑ n ∈ Icc 1 K, ‖d n‖^2/(n:ℝ))| ≤
      2 * ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, C m n := by
  have he (m n : ℕ) (hm : m ∈ Icc 1 K) (hn : n ∈ Icc 1 K) (h : m ≠ n) :
      ‖amp d m‖ * ‖amp d n‖ * ‖oscInt l (freq m - freq n)‖^2 ≤ C m n + C n m := by
    have hi : freq m - freq n ≠ 0 := by
      have hp : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp hm).1
      have hq : (0:ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      intro he
      have hpq := Real.log_injOn_pos hp hq (neg_injective (sub_eq_zero.mp he))
      exact h (Nat.cast_injective hpq)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (osc_bound hi hl) 2)
      (by positivity : 0 ≤ ‖amp d m‖*‖amp d n‖)).trans ?_
    rcases lt_or_gt_of_ne h with hj|hj
    · rw [mul_comm ‖amp d m‖,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (off_diag (mem_Icc.mp hm).1 hj hl) (by positivity)).trans
        ((hh n hn m hm hj).trans (le_add_of_nonneg_left (hc m n)))
    · exact (mul_le_mul_of_nonneg_left (off_diag (mem_Icc.mp hn).1 hj hl) (by positivity)).trans
        ((hh m hm n hn hj).trans (le_add_of_nonneg_right (hc n m)))
  have hdiag :
      (((2*l)^2 * (∑ n ∈ Icc 1 K, ‖d n‖^2/(n:ℝ)):ℝ):ℂ) =
      ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, if m = n then
        (amp d m * star (amp d n) * osc (freq m - freq n) u) *
        oscInt l (freq m - freq n)^2 else 0 := by
    rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_ite_eq,ite_eq_left hn,sub_self,osc_zero l hl,←amp_sq,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow (2*l)]
    simp only [osc,ofReal_zero,mul_zero,zero_mul,exp_zero]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,smooth_identity,hdiag]
  simp only [←sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, (C m n + C n m) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      by_cases h : m = n
      · rw [ite_eq_left h,sub_self,norm_zero]
        exact add_nonneg (hc m n) (hc n m)
      · rw [ite_eq_right h,sub_zero,norm_mul,norm_mul,norm_mul,norm_star,osc_norm,mul_one,norm_pow]
        exact he m n hm hn h
    _ = _ := by
      simp only [sum_add_distrib]
      rw [Finset.sum_comm (s:=Icc 1 K) (t:=Icc 1 K) (f:=fun m n => C n m), two_mul]

/-- A uniform mean-square asymptotic over a convolution of two intervals. -/
theorem smooth_mean (K : ℕ) (d : ℕ → ℂ) (M u l : ℝ) (hl : 0 < l)
    (hd : ∀ n ∈ Finset.Icc 1 K, ‖d n‖ ≤ M) :
    |(∫ x in Set.Icc (-l) l, ∫ y in Set.Icc (-l) l, ‖poly K d (u+x+y)‖^2) -
        (2*l)^2 * (∑ n ∈ Icc 1 K, ‖d n‖^2/(n:ℝ))| ≤ 100*M^2*(K:ℝ)^2 := by
  let C := fun m n => 8 * M^2 * (1+(K:ℝ)*gap m n)
  have hc (m n : ℕ) : 0 ≤ C m n := by dsimp [C,gap]; positivity
  refine (smooth_est K d u l hl C hc ?_).trans ?_
  · intro m hm n hn hnm
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hn' : (0:ℝ) < n := by linarith
    have hnm' : (n:ℝ) < m := by exact_mod_cast hnm
    have hm' : (m:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hm).2
    have hk : (n:ℝ) ≤ K := le_trans hnm'.le hm'
    have hd' (i : ℕ) (hi : i ∈ Icc 1 K) (hni : n ≤ i) :
        ‖amp d i‖^2 ≤ M^2/(n:ℝ) := by
      rw [amp_sq]
      have hi' : (n:ℝ) ≤ i := by exact_mod_cast hni
      gcongr
      exact hd _ hi
    have hUV : ‖amp d m‖*‖amp d n‖ ≤ M^2/(n:ℝ) := by
      nlinarith only [sq_nonneg (‖amp d m‖-‖amp d n‖),hd' m hm hnm.le,hd' n hn le_rfl]
    have hgap : 0 ≤ gap m n := sq_nonneg _
    have hmg : (m:ℝ)^2*gap m n ≤ 2 * ((n:ℝ)+(n:ℝ)*K*gap m n) := by
      have hdg : ((m:ℝ)-n)^2*gap m n = 1 := by
        rw [gap,Nat.cast_sub hnm.le,←mul_pow,mul_inv_cancel₀ (sub_ne_zero.mpr hnm'.ne'),one_pow]
      have hng := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hn'.le) hgap
      nlinarith only [hdg,hng,hp,mul_nonneg (sq_nonneg ((m:ℝ)-2*n)) hgap]
    calc
      _ ≤ M^2/(n:ℝ)*(4*((m:ℝ)^2*gap m n)) := by rw [←mul_assoc (4:ℝ)]; gcongr
      _ ≤ M^2/(n:ℝ)*(4*(2*((n:ℝ)+(n:ℝ)*K*gap m n))) := by gcongr
      _ = _ := by dsimp only [C]; field_simp; ring
  · have hrow (m) (hm : m ∈ Icc 1 K) : (∑ n ∈ Icc 1 K, C m n) ≤ 8 * M^2 * (3*K) := by
      simp only [C,← mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul]
      simp only [Nat.add_sub_cancel,mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left (gap_row K m hm) (Nat.cast_nonneg K)]
    have ht := sum_le_sum hrow
    simp [Nat.card_Icc,nsmul_eq_mul] at ht
    nlinarith only [ht,mul_nonneg (sq_nonneg M) (sq_nonneg (K:ℝ))]

private theorem smooth_major (K : ℕ) (d : ℕ → ℂ) (u : ℝ) (hK : 0 < K) :
    (∫ x in Set.Icc (-(K:ℝ)) K, ∫ y in Set.Icc (-(K:ℝ)) K, ‖poly K d (u+x+y)‖^2) ≤
    20 * (K:ℝ)^2 * ∑ n ∈ Icc 1 K, ‖d n‖^2/(n:ℝ) := by
  let D := fun n => ‖amp d n‖^2
  let C := fun m n => 2 * (K:ℝ)^2 * (D m*gap m n + D n*gap m n)
  have hc (m n : ℕ) : 0 ≤ C m n := by dsimp [C,D,gap]; positivity
  have hh : ∀ m ∈ Icc 1 K, ∀ n ∈ Icc 1 K, n < m →
           ‖amp d m‖*‖amp d n‖*(4 * (m:ℝ)^2 * gap m n) ≤ C m n := by
    intro m hm n _ _
    have hk : (m:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hm).2
    have hgap : 0 ≤ gap m n := sq_nonneg _
    calc
      _ ≤ ‖amp d m‖*‖amp d n‖*(4 * (K:ℝ)^2 * gap m n) := by gcongr
      _ ≤ _ := by
        dsimp only [C,D]
        nlinarith only [mul_nonneg (sq_nonneg (‖amp d m‖-‖amp d n‖))
          (mul_nonneg (sq_nonneg (K:ℝ)) hgap)]
  have hs := (abs_le.mp (smooth_est K d u _ (Nat.cast_pos.mpr hK) C hc hh)).2
  have hr : (∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, D m*gap m n) ≤
      (∑ m ∈ Icc 1 K, D m) * 2 := by
    rw [sum_mul]
    refine sum_le_sum fun m hm => ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (gap_row K m hm) (sq_nonneg _)
  have ht : (∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K, D n*gap m n) ≤
      (∑ n ∈ Icc 1 K, D n) * 2 := by
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun n _ => ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (gap_col K n) (sq_nonneg _)
  have hD : (∑ n ∈ Icc 1 K, D n) = ∑ n ∈ Icc 1 K, ‖d n‖^2/(n:ℝ) := by simp only [D,amp_sq]
  rw [hD] at hr ht
  simp only [C, ← mul_sum, sum_add_distrib] at hs
  simp only [← mul_sum] at hr
  linarith only [hs, mul_le_mul_of_nonneg_left (add_le_add hr ht) (sq_nonneg (K:ℝ))]

theorem smooth_covers (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (u l a b : ℝ) (hl : 0 < l) (ha : u-l/2 ≤ a) (hb : b ≤ u+l/2) :
    l * (∫ t in Set.Icc a b, f t) ≤
       ∫ x in Set.Icc (-l) l, ∫ y in Set.Icc (-l) l, f (u+x+y) := by
  let H := fun x => ∫ y in Set.Icc (-l) l, f (u+x+y)
  have hh : Continuous H := by
    have hh' : Continuous (Function.uncurry (fun (x y : ℝ) => f (u+x+y))) := by
      unfold Function.uncurry
      exact hf.comp ((continuous_const.add continuous_fst).add continuous_snd)
    exact continuous_parametric_integral_of_continuous hh' isCompact_Icc
  have hH (x : ℝ) : 0 ≤ H x := integral_nonneg fun _ => hp _
  have hU (x : ℝ) : H x = ∫ t in Set.Icc (u+x+ -l) (u+x+l), f t := by
    dsimp only [H]
    rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (by linarith : -l ≤ l),
      intervalIntegral.integral_comp_add_left f (u+x),intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ _ in Set.Icc (-l/2) (l/2), (∫ t in Set.Icc a b, f t) := by
      rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
      ring
    _ ≤ ∫ x in Set.Icc (-l/2) (l/2), H x := by
      refine setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
        hh.integrableOn_Icc measurableSet_Icc ?_
      intro x hx
      rw [hU]
      refine setIntegral_mono_set hf.integrableOn_Icc (ae_of_all _ hp)
        (ae_of_all _ (Set.Icc_subset_Icc ?_ ?_)) <;> linarith [hx.1,hx.2]
    _ ≤ _ := by
      exact setIntegral_mono_set hh.integrableOn_Icc (ae_of_all _ hH)
        (ae_of_all _ (Set.Icc_subset_Icc (by linarith) (by linarith)))

theorem poly_mean_interval (K : ℕ) (d : ℕ → ℂ) (u : ℝ) (hK : 0 < K) :
    (∫ y in Set.Icc u (u+K), ‖poly K d y‖^2) ≤
      200*(K:ℝ) * (∑ n ∈ Finset.Icc 1 K, ‖d n‖^2/(n:ℝ)) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hm := smooth_covers (fun y => ‖poly K d y‖^2) ((poly_cont K d).norm.pow 2)
    (fun _ => sq_nonneg _) (u+K/2) K u (u+K) hk (by linarith) (by linarith)
  have hc := smooth_major K d (u+K/2) hK
  have hn : 0 ≤ ∑ n ∈ Icc 1 K, ‖d n‖^2/(n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hk
  linarith only [hm,hc,mul_nonneg (sq_nonneg (K:ℝ)) hn]

theorem poly_mean : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 100 ≤ K → ∀ c : ℕ → ℂ,
    (∫ y in box K, ‖poly K c y‖^2) ≤ C*K * ∑ n ∈ Finset.Icc 1 K, ‖c n‖^2/(n:ℝ) := by
  refine ⟨200, by norm_num, fun K hK c => ?_⟩
  refine le_trans ?_ (poly_mean_interval K c (-625/100*K) (by omega))
  exact setIntegral_mono_set ((poly_cont K c).norm.pow 2).integrableOn_Icc
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (Set.Icc_subset_Icc le_rfl
      (by linarith [Nat.cast_nonneg (α:=ℝ) K])))

end Shift20
