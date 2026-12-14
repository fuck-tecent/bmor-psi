import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Logs


open Finset Filter
open scoped Topology

theorem robinGammaLimit : Tendsto (fun M : ℕ =>
    (∑ k ∈ Icc 1 M,(1:ℝ)/k) - Real.log M) atTop (𝓝 Real.eulerMascheroniConstant) := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    Real.tendsto_harmonic_sub_log

private theorem log_step (x : ℝ) (hx : 0<x) :
    Real.log ((x+1)/x) ≤ (1/x+1/(x+1))/2 := by
  let z := 1/(2*x+1)
  have hz : 0≤z := by dsimp [z];positivity
  have h1 : z<1 := by dsimp [z];rw [div_lt_one (by positivity)];linarith
  have h := Real.log_div_le_sum_range_add hz h1 0
  simp only [range_zero,sum_empty,mul_zero,zero_add,pow_one] at h
  have hratio : (1+z)/(1-z)=(x+1)/x := by dsimp [z];field_simp;ring
  rw [hratio] at h
  have he : 2*(z/(1-z^2))=(1/x+1/(x+1))/2 := by
    have hd : 0 < 1-z^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
    field_simp [hd.ne',hx.ne',show x+1≠0 by positivity]
    dsimp [z]
    field_simp
    ring
  linarith only [h,he]

private lemma gamma_lower (k : ℕ) (hk : 0<k) :
    (harmonic k:ℝ)-Real.log k-1/(2*k) ≤ Real.eulerMascheroniConstant := by
  let v (j : ℕ) := (harmonic (j+1):ℝ)-Real.log (j+1:ℕ)-1/(2*(j+1:ℕ))
  have mono : Monotone v := by
    apply monotone_nat_of_le_succ
    intro j
    let x : ℝ := (j:ℝ)+1
    have hx : 0<x := by dsimp [x];positivity
    have hh := log_step x hx
    rw [Real.log_div (by positivity) hx.ne'] at hh
    have hsplit : 1/(2*x)=1/x/2 := by rw [div_div, mul_comm]
    have hsplit' : 1/(2*(x+1))=1/(x+1)/2 := by rw [div_div, mul_comm]
    dsimp only [v]
    rw [harmonic_succ (j+1)]
    push_cast
    change _ ≤ (harmonic (j+1):ℝ)+(x+1)⁻¹-Real.log (x+1)-1/(2*(x+1))
    change (harmonic (j+1):ℝ)-Real.log x-1/(2*x) ≤ _
    rw [hsplit,hsplit',←one_div]
    linarith only [hh]
  have ht : Tendsto v atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h₁ := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have hz : Tendsto (fun n : ℕ => 1/(2*((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
      have z := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
      simpa [Function.comp_def, Nat.cast_add,div_eq_mul_inv,mul_comm] using z.comp (tendsto_add_atTop_nat 1)
    simpa [v,Function.comp_def] using h₁.sub hz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact mono.ge_of_tendsto ht j

private lemma exp_gamma_lower : (178099:ℝ)/100000 ≤ Real.exp Real.eulerMascheroniConstant := by
  have h := gamma_lower 64 (by decide)
  have hlo : (harmonic 64:ℝ) ≥ (474389:ℝ)/100000 := by
    have hv : harmonic 64 ≥ (474389:ℚ)/100000 := by norm_num [harmonic,Finset.sum_range_succ]
    have hc := (Rat.cast_le (K:=ℝ)).2 hv
    push_cast at hc
    exact hc
  have h₂ : Real.log 2 ≤ (6931473:ℝ)/10000000 := by
    apply (Rat.log_le_logSeriesUpper (q:=2) (by decide) 10).trans
    have hv : Rat.logSeriesUpper 2 10 ≤ (6931473:ℚ)/10000000 := by norm_num [Rat.logSeriesUpper,Rat.logSeriesLower,Finset.sum_range_succ]
    have hc := (Rat.cast_le (K:=ℝ)).2 hv
    push_cast at hc
    exact hc
  have h₆₄ : Real.log 64 = 6*Real.log 2 := by rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow];norm_num
  have hg : (57718:ℝ)/100000 ≤ Real.eulerMascheroniConstant := by
    norm_num only [Nat.cast_ofNat] at h
    rw [h₆₄] at h
    linarith only [h,h₂,hlo]
  apply le_trans _ (Real.exp_le_exp.mpr hg)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (x:=(57718:ℝ)/100000) (by norm_num) 9)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

private def fastSigma (n : ℕ) : ℕ :=
  let l := n.primeFactorsList
  ∏ p ∈ l.toFinset, ∑ i ∈ range (l.count p+1), p^i

private theorem fastSigma_spec {n : ℕ} (hn : n≠0) :
    ∑ d ∈ n.divisors, d = fastSigma n := by
  rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp [fastSigma,Nat.primeFactorsList_count_eq]

private def intervalRatio (a len num den : ℕ) : Bool :=
  (List.range' a len).all fun n => fastSigma n * den ≤ num * n

private theorem intervalRatio_bound {a len num den n : ℕ} (h : intervalRatio a len num den = true)
    (hlo : a ≤ n) (hhi : n < a+len) : fastSigma n*den ≤ num*n := by
  simpa using List.all_eq_true.mp h n (List.mem_range'.mpr ⟨n-a,by omega,by simp;omega⟩)


private def scaledLog (q : ℚ) (k : ℕ) : ℚ :=
  k*Rat.logSeriesLower 2 10 + Rat.logSeriesLower (q/2^k) 10

private lemma scaledLog_le {q : ℚ} {k : ℕ} (hr : 1≤q/2^k) :
    (scaledLog q k:ℝ) ≤ Real.log q := by
  have h2 := Rat.logSeriesLower_le_log (q:=2) (by decide) 10
  have hh := Rat.logSeriesLower_le_log hr 10
  have hq : 0<q := by
    have hhq := (le_div_iff₀ (show (0:ℚ)<2^k by positivity)).mp hr
    linarith only [hhq,show (0:ℚ)<2^k by positivity]
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  push_cast at hh h2
  rw [Real.log_div hqR.ne' (by positivity),Real.log_pow] at hh
  unfold scaledLog
  push_cast
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]

private lemma loglog_lower {m n i j : ℕ} {b y : ℚ}
    (hm : 0 < m) (hmn : m≤n) (hb : 0<b)
    (h₁ : 1≤(m:ℚ)/2^i) (h₂ : b ≤ scaledLog m i)
    (h₃ : 1≤b/2^j) (h₄ : y ≤ scaledLog b j) :
    (y:ℝ)≤Real.log (Real.log n) := by
  have hx := (Rat.cast_le (K:=ℝ)).mpr h₂
  have hy := (Rat.cast_le (K:=ℝ)).mpr h₄
  have h := hx.trans (scaledLog_le h₁)
  push_cast at h
  have hln : Real.log m ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
  exact (hy.trans (scaledLog_le h₃)).trans (Real.log_le_log (by exact_mod_cast hb) (h.trans hln))

private lemma envelope_mono {y z : ℝ} (hy : 0<y) (hz : y≤z)
    (hc : 6483/10000 ≤ (178099/100000)*y^2) :
    (178099/100000)*y + (6483/10000)/y ≤ (178099/100000)*z+(6483/10000)/z := by
  have hz' : 0<z := hy.trans_le hz
  have hprod : 6483/10000 ≤ (178099/100000)*(z*y) := by
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hz) hy.le]
  field_simp [hy.ne',hz'.ne']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hprod)]

private lemma assemble_bound {n : ℕ} {y A : ℚ} (hy : 0<y)
    (hlog : (y:ℝ)≤Real.log (Real.log n))
    (hc : 6483/10000 ≤ (178099/100000)*y^2)
    (hfloor : A≤(178099/100000)*y+(6483/10000)/y)
    (hs : (∑ d ∈ n.divisors, (d:ℝ)) ≤ (A:ℝ)*n) :
    ∑ d ∈ n.divisors, (d:ℝ) ≤ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) +
      ((6483:ℝ)/10000)*n/Real.log (Real.log n) := by
  let z := Real.log (Real.log n)
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hcm := (Rat.cast_le (K:=ℝ)).mpr hc
  have hf := (Rat.cast_le (K:=ℝ)).mpr hfloor
  push_cast at hcm hf
  have hh := hf.trans (envelope_mono hy' hlog hcm)
  have hz : 0≤z := hy'.le.trans hlog
  have hd : (A:ℝ)≤Real.exp Real.eulerMascheroniConstant*z+(6483/10000)/z :=
    hh.trans (add_le_add (mul_le_mul_of_nonneg_right exp_gamma_lower hz) (le_refl _))
  have hend := hs.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n))
  change _ ≤ _ * _ * z + _ * _ / z
  convert hend using 1
  ring

private def RobinAt (n : ℕ) : Prop :=
  (∑ d ∈ n.divisors, (d:ℝ)) ≤ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) +
    ((6483:ℝ)/10000)*n/Real.log (Real.log n)

private lemma ratio_spec {a b n : ℕ} (hn : 0<n) (hb : 0<b)
    (h : fastSigma n*b ≤ a*n) :
    (∑ d ∈ n.divisors, (d:ℝ)) ≤ (((a:ℚ)/b:ℚ):ℝ)*n := by
  rw [←fastSigma_spec hn.ne'] at h
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hb)]
  rw [← Nat.cast_sum]
  exact_mod_cast h

private lemma small_bound {n : ℕ} (hz : 0<Real.log (Real.log n))
    (hs : (∑ d ∈ n.divisors, (d:ℝ)) ≤ 2*n) : RobinAt n := by
  let z := Real.log (Real.log n)
  have h : 2 ≤ (178099/100000:ℝ)*z+(6483/10000)/z := by
    have he : (178099/100000:ℝ)*z+(6483/10000)/z = ((178099/100000:ℝ)*z^2+6483/10000)/z := by
      field_simp
    rw [he,le_div_iff₀ (show 0<z from hz)]
    nlinarith only [sq_nonneg (178099*z-100000)]
  have hh := h.trans (add_le_add (mul_le_mul_of_nonneg_right exp_gamma_lower hz.le) (le_refl _))
  have hend := hs.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n))
  dsimp only [RobinAt]
  change _ ≤ _ * _ * z + _ * _ / z
  convert hend using 1
  ring

private lemma logFrom3 {n : ℕ} (hn : 3 ≤ n) :
    (((94047/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=3) (i:=1) (j:=0) (b:=(274653/250000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom3 : intervalRatio 3 9 2 1 = true := by decide +kernel

private lemma boundFrom3 {n : ℕ} (hlo : 3 ≤ n) (hhi : n < 12) : RobinAt n := by
  have hx : fastSigma n * 1 ≤ 2*n := by
    exact intervalRatio_bound ratioFrom3 (by omega) (by omega)
  apply small_bound ((show (0:ℝ)<((94047/1000000):ℚ) by norm_num).trans_le (logFrom3 hlo))
  simpa using ratio_spec (by omega : 0<n) (by decide : 0<1) hx

private lemma logFrom12 {n : ℕ} (hn : 12 ≤ n) :
    (((455117/500000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=12) (i:=3) (j:=1) (b:=(1242453/500000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom12 : intervalRatio 12 12 7 3 = true := by decide +kernel

private lemma boundFrom12 {n : ℕ} (hlo : 12 ≤ n) (hhi : n < 24) : RobinAt n := by
  have hx : fastSigma n * 3 ≤ 7*n := by
    exact intervalRatio_bound ratioFrom12 (by omega) (by omega)
  exact assemble_bound (y:=(455117/500000)) (A:=(7/3)) (by norm_num) (logFrom12 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<3) hx)

private lemma logFrom24 {n : ℕ} (hn : 24 ≤ n) :
    (((289067/250000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=24) (i:=4) (j:=1) (b:=(3178053/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom24 : intervalRatio 24 12 5 2 = true := by decide +kernel

private lemma boundFrom24 {n : ℕ} (hlo : 24 ≤ n) (hhi : n < 36) : RobinAt n := by
  have hx : fastSigma n * 2 ≤ 5*n := by
    exact intervalRatio_bound ratioFrom24 (by omega) (by omega)
  exact assemble_bound (y:=(289067/250000)) (A:=(5/2)) (by norm_num) (logFrom24 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<2) hx)

private lemma logFrom36 {n : ℕ} (hn : 36 ≤ n) :
    (((159543/125000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=36) (i:=5) (j:=1) (b:=(1791759/500000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom36 : intervalRatio 36 12 91 36 = true := by decide +kernel

private lemma boundFrom36 {n : ℕ} (hlo : 36 ≤ n) (hhi : n < 48) : RobinAt n := by
  have hx : fastSigma n * 36 ≤ 91*n := by
    exact intervalRatio_bound ratioFrom36 (by omega) (by omega)
  exact assemble_bound (y:=(159543/125000)) (A:=(91/36)) (by norm_num) (logFrom36 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<36) hx)

private lemma logFrom48 {n : ℕ} (hn : 48 ≤ n) :
    (((338391/250000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=48) (i:=5) (j:=1) (b:=(3871201/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom48 : intervalRatio 48 12 31 12 = true := by decide +kernel

private lemma boundFrom48 {n : ℕ} (hlo : 48 ≤ n) (hhi : n < 60) : RobinAt n := by
  have hx : fastSigma n * 12 ≤ 31*n := by
    exact intervalRatio_bound ratioFrom48 (by omega) (by omega)
  exact assemble_bound (y:=(338391/250000)) (A:=(31/12)) (by norm_num) (logFrom48 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<12) hx)

private lemma logFrom60 {n : ℕ} (hn : 60 ≤ n) :
    (((704803/500000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=60) (i:=5) (j:=2) (b:=(511793/125000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom60 : intervalRatio 60 48 14 5 = true := by decide +kernel

private lemma ratioFrom108 : intervalRatio 108 12 14 5 = true := by decide +kernel

private lemma boundFrom60 {n : ℕ} (hlo : 60 ≤ n) (hhi : n < 120) : RobinAt n := by
  have hx : fastSigma n * 5 ≤ 14*n := by
    by_cases hx : n < 108
    · exact intervalRatio_bound ratioFrom60 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom108 (by omega) (by omega)
  exact assemble_bound (y:=(704803/500000)) (A:=(14/5)) (by norm_num) (logFrom60 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<5) hx)

private lemma logFrom120 {n : ℕ} (hn : 120 ≤ n) :
    (((783003/500000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=120) (i:=6) (j:=2) (b:=(4787491/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom120 : intervalRatio 120 48 3 1 = true := by decide +kernel

private lemma ratioFrom168 : intervalRatio 168 12 3 1 = true := by decide +kernel

private lemma boundFrom120 {n : ℕ} (hlo : 120 ≤ n) (hhi : n < 180) : RobinAt n := by
  have hx : fastSigma n * 1 ≤ 3*n := by
    by_cases hx : n < 168
    · exact intervalRatio_bound ratioFrom120 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom168 (by omega) (by omega)
  exact assemble_bound (y:=(783003/500000)) (A:=(3/1)) (by norm_num) (logFrom120 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<1) hx)

private lemma logFrom180 {n : ℕ} (hn : 180 ≤ n) :
    (((1647303/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=180) (i:=7) (j:=2) (b:=(1298239/250000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom180 : intervalRatio 180 48 91 30 = true := by decide +kernel

private lemma ratioFrom228 : intervalRatio 228 12 91 30 = true := by decide +kernel

private lemma boundFrom180 {n : ℕ} (hlo : 180 ≤ n) (hhi : n < 240) : RobinAt n := by
  have hx : fastSigma n * 30 ≤ 91*n := by
    by_cases hx : n < 228
    · exact intervalRatio_bound ratioFrom180 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom228 (by omega) (by omega)
  exact assemble_bound (y:=(1647303/1000000)) (A:=(91/30)) (by norm_num) (logFrom180 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<30) hx)

private lemma logFrom240 {n : ℕ} (hn : 240 ≤ n) :
    (((1701221/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=240) (i:=7) (j:=2) (b:=(2740319/500000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom240 : intervalRatio 240 48 31 10 = true := by decide +kernel

private lemma ratioFrom288 : intervalRatio 288 48 31 10 = true := by decide +kernel

private lemma ratioFrom336 : intervalRatio 336 24 31 10 = true := by decide +kernel

private lemma boundFrom240 {n : ℕ} (hlo : 240 ≤ n) (hhi : n < 360) : RobinAt n := by
  have hx : fastSigma n * 10 ≤ 31*n := by
    by_cases hx : n < 288
    · exact intervalRatio_bound ratioFrom240 (by omega) (by omega)
    by_cases hx : n < 336
    · exact intervalRatio_bound ratioFrom288 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom336 (by omega) (by omega)
  exact assemble_bound (y:=(1701221/1000000)) (A:=(31/10)) (by norm_num) (logFrom240 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<10) hx)

private lemma logFrom360 {n : ℕ} (hn : 360 ≤ n) :
    (((886297/500000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=360) (i:=8) (j:=2) (b:=(735763/125000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom360 : intervalRatio 360 48 13 4 = true := by decide +kernel

private lemma ratioFrom408 : intervalRatio 408 48 13 4 = true := by decide +kernel

private lemma ratioFrom456 : intervalRatio 456 48 13 4 = true := by decide +kernel

private lemma ratioFrom504 : intervalRatio 504 48 13 4 = true := by decide +kernel

private lemma ratioFrom552 : intervalRatio 552 48 13 4 = true := by decide +kernel

private lemma ratioFrom600 : intervalRatio 600 48 13 4 = true := by decide +kernel

private lemma ratioFrom648 : intervalRatio 648 48 13 4 = true := by decide +kernel

private lemma ratioFrom696 : intervalRatio 696 24 13 4 = true := by decide +kernel

private lemma boundFrom360 {n : ℕ} (hlo : 360 ≤ n) (hhi : n < 720) : RobinAt n := by
  have hx : fastSigma n * 4 ≤ 13*n := by
    by_cases hx : n < 408
    · exact intervalRatio_bound ratioFrom360 (by omega) (by omega)
    by_cases hx : n < 456
    · exact intervalRatio_bound ratioFrom408 (by omega) (by omega)
    by_cases hx : n < 504
    · exact intervalRatio_bound ratioFrom456 (by omega) (by omega)
    by_cases hx : n < 552
    · exact intervalRatio_bound ratioFrom504 (by omega) (by omega)
    by_cases hx : n < 600
    · exact intervalRatio_bound ratioFrom552 (by omega) (by omega)
    by_cases hx : n < 648
    · exact intervalRatio_bound ratioFrom600 (by omega) (by omega)
    by_cases hx : n < 696
    · exact intervalRatio_bound ratioFrom648 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom696 (by omega) (by omega)
  exact assemble_bound (y:=(886297/500000)) (A:=(13/4)) (by norm_num) (logFrom360 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<4) hx)

private lemma logFrom720 {n : ℕ} (hn : 720 ≤ n) :
    (((23549/12500):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=720) (i:=9) (j:=2) (b:=(6579251/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom720 : intervalRatio 720 48 403 120 = true := by decide +kernel

private lemma ratioFrom768 : intervalRatio 768 48 403 120 = true := by decide +kernel

private lemma ratioFrom816 : intervalRatio 816 24 403 120 = true := by decide +kernel

private lemma boundFrom720 {n : ℕ} (hlo : 720 ≤ n) (hhi : n < 840) : RobinAt n := by
  have hx : fastSigma n * 120 ≤ 403*n := by
    by_cases hx : n < 768
    · exact intervalRatio_bound ratioFrom720 (by omega) (by omega)
    by_cases hx : n < 816
    · exact intervalRatio_bound ratioFrom768 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom816 (by omega) (by omega)
  exact assemble_bound (y:=(23549/12500)) (A:=(403/120)) (by norm_num) (logFrom720 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<120) hx)

private lemma logFrom840 {n : ℕ} (hn : 840 ≤ n) :
    (((47677/25000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=840) (i:=9) (j:=2) (b:=(6733401/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom840 : intervalRatio 840 48 24 7 = true := by decide +kernel

private lemma ratioFrom888 : intervalRatio 888 48 24 7 = true := by decide +kernel

private lemma ratioFrom936 : intervalRatio 936 48 24 7 = true := by decide +kernel

private lemma ratioFrom984 : intervalRatio 984 48 24 7 = true := by decide +kernel

private lemma ratioFrom1032 : intervalRatio 1032 48 24 7 = true := by decide +kernel

private lemma ratioFrom1080 : intervalRatio 1080 48 24 7 = true := by decide +kernel

private lemma ratioFrom1128 : intervalRatio 1128 48 24 7 = true := by decide +kernel

private lemma ratioFrom1176 : intervalRatio 1176 48 24 7 = true := by decide +kernel

private lemma ratioFrom1224 : intervalRatio 1224 36 24 7 = true := by decide +kernel

private lemma boundFrom840 {n : ℕ} (hlo : 840 ≤ n) (hhi : n < 1260) : RobinAt n := by
  have hx : fastSigma n * 7 ≤ 24*n := by
    by_cases hx : n < 888
    · exact intervalRatio_bound ratioFrom840 (by omega) (by omega)
    by_cases hx : n < 936
    · exact intervalRatio_bound ratioFrom888 (by omega) (by omega)
    by_cases hx : n < 984
    · exact intervalRatio_bound ratioFrom936 (by omega) (by omega)
    by_cases hx : n < 1032
    · exact intervalRatio_bound ratioFrom984 (by omega) (by omega)
    by_cases hx : n < 1080
    · exact intervalRatio_bound ratioFrom1032 (by omega) (by omega)
    by_cases hx : n < 1128
    · exact intervalRatio_bound ratioFrom1080 (by omega) (by omega)
    by_cases hx : n < 1176
    · exact intervalRatio_bound ratioFrom1128 (by omega) (by omega)
    by_cases hx : n < 1224
    · exact intervalRatio_bound ratioFrom1176 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom1224 (by omega) (by omega)
  exact assemble_bound (y:=(47677/25000)) (A:=(24/7)) (by norm_num) (logFrom840 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<7) hx)

private lemma logFrom1260 {n : ℕ} (hn : 1260 ≤ n) :
    (((1965553/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=1260) (i:=10) (j:=2) (b:=(3569433/500000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom1260 : intervalRatio 1260 48 52 15 = true := by decide +kernel

private lemma ratioFrom1308 : intervalRatio 1308 48 52 15 = true := by decide +kernel

private lemma ratioFrom1356 : intervalRatio 1356 48 52 15 = true := by decide +kernel

private lemma ratioFrom1404 : intervalRatio 1404 48 52 15 = true := by decide +kernel

private lemma ratioFrom1452 : intervalRatio 1452 48 52 15 = true := by decide +kernel

private lemma ratioFrom1500 : intervalRatio 1500 48 52 15 = true := by decide +kernel

private lemma ratioFrom1548 : intervalRatio 1548 48 52 15 = true := by decide +kernel

private lemma ratioFrom1596 : intervalRatio 1596 48 52 15 = true := by decide +kernel

private lemma ratioFrom1644 : intervalRatio 1644 36 52 15 = true := by decide +kernel

private lemma boundFrom1260 {n : ℕ} (hlo : 1260 ≤ n) (hhi : n < 1680) : RobinAt n := by
  have hx : fastSigma n * 15 ≤ 52*n := by
    by_cases hx : n < 1308
    · exact intervalRatio_bound ratioFrom1260 (by omega) (by omega)
    by_cases hx : n < 1356
    · exact intervalRatio_bound ratioFrom1308 (by omega) (by omega)
    by_cases hx : n < 1404
    · exact intervalRatio_bound ratioFrom1356 (by omega) (by omega)
    by_cases hx : n < 1452
    · exact intervalRatio_bound ratioFrom1404 (by omega) (by omega)
    by_cases hx : n < 1500
    · exact intervalRatio_bound ratioFrom1452 (by omega) (by omega)
    by_cases hx : n < 1548
    · exact intervalRatio_bound ratioFrom1500 (by omega) (by omega)
    by_cases hx : n < 1596
    · exact intervalRatio_bound ratioFrom1548 (by omega) (by omega)
    by_cases hx : n < 1644
    · exact intervalRatio_bound ratioFrom1596 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom1644 (by omega) (by omega)
  exact assemble_bound (y:=(1965553/1000000)) (A:=(52/15)) (by norm_num) (logFrom1260 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<15) hx)

private lemma logFrom1680 {n : ℕ} (hn : 1680 ≤ n) :
    (((2005061/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=1680) (i:=10) (j:=2) (b:=(7426549/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom1680 : intervalRatio 1680 48 124 35 = true := by decide +kernel

private lemma ratioFrom1728 : intervalRatio 1728 48 124 35 = true := by decide +kernel

private lemma ratioFrom1776 : intervalRatio 1776 48 124 35 = true := by decide +kernel

private lemma ratioFrom1824 : intervalRatio 1824 48 124 35 = true := by decide +kernel

private lemma ratioFrom1872 : intervalRatio 1872 48 124 35 = true := by decide +kernel

private lemma ratioFrom1920 : intervalRatio 1920 48 124 35 = true := by decide +kernel

private lemma ratioFrom1968 : intervalRatio 1968 48 124 35 = true := by decide +kernel

private lemma ratioFrom2016 : intervalRatio 2016 48 124 35 = true := by decide +kernel

private lemma ratioFrom2064 : intervalRatio 2064 48 124 35 = true := by decide +kernel

private lemma ratioFrom2112 : intervalRatio 2112 48 124 35 = true := by decide +kernel

private lemma ratioFrom2160 : intervalRatio 2160 48 124 35 = true := by decide +kernel

private lemma ratioFrom2208 : intervalRatio 2208 48 124 35 = true := by decide +kernel

private lemma ratioFrom2256 : intervalRatio 2256 48 124 35 = true := by decide +kernel

private lemma ratioFrom2304 : intervalRatio 2304 48 124 35 = true := by decide +kernel

private lemma ratioFrom2352 : intervalRatio 2352 48 124 35 = true := by decide +kernel

private lemma ratioFrom2400 : intervalRatio 2400 48 124 35 = true := by decide +kernel

private lemma ratioFrom2448 : intervalRatio 2448 48 124 35 = true := by decide +kernel

private lemma ratioFrom2496 : intervalRatio 2496 24 124 35 = true := by decide +kernel

private lemma boundFrom1680 {n : ℕ} (hlo : 1680 ≤ n) (hhi : n < 2520) : RobinAt n := by
  have hx : fastSigma n * 35 ≤ 124*n := by
    by_cases hx : n < 1728
    · exact intervalRatio_bound ratioFrom1680 (by omega) (by omega)
    by_cases hx : n < 1776
    · exact intervalRatio_bound ratioFrom1728 (by omega) (by omega)
    by_cases hx : n < 1824
    · exact intervalRatio_bound ratioFrom1776 (by omega) (by omega)
    by_cases hx : n < 1872
    · exact intervalRatio_bound ratioFrom1824 (by omega) (by omega)
    by_cases hx : n < 1920
    · exact intervalRatio_bound ratioFrom1872 (by omega) (by omega)
    by_cases hx : n < 1968
    · exact intervalRatio_bound ratioFrom1920 (by omega) (by omega)
    by_cases hx : n < 2016
    · exact intervalRatio_bound ratioFrom1968 (by omega) (by omega)
    by_cases hx : n < 2064
    · exact intervalRatio_bound ratioFrom2016 (by omega) (by omega)
    by_cases hx : n < 2112
    · exact intervalRatio_bound ratioFrom2064 (by omega) (by omega)
    by_cases hx : n < 2160
    · exact intervalRatio_bound ratioFrom2112 (by omega) (by omega)
    by_cases hx : n < 2208
    · exact intervalRatio_bound ratioFrom2160 (by omega) (by omega)
    by_cases hx : n < 2256
    · exact intervalRatio_bound ratioFrom2208 (by omega) (by omega)
    by_cases hx : n < 2304
    · exact intervalRatio_bound ratioFrom2256 (by omega) (by omega)
    by_cases hx : n < 2352
    · exact intervalRatio_bound ratioFrom2304 (by omega) (by omega)
    by_cases hx : n < 2400
    · exact intervalRatio_bound ratioFrom2352 (by omega) (by omega)
    by_cases hx : n < 2448
    · exact intervalRatio_bound ratioFrom2400 (by omega) (by omega)
    by_cases hx : n < 2496
    · exact intervalRatio_bound ratioFrom2448 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom2496 (by omega) (by omega)
  exact assemble_bound (y:=(2005061/1000000)) (A:=(124/35)) (by norm_num) (logFrom1680 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<35) hx)

private lemma logFrom2520 {n : ℕ} (hn : 2520 ≤ n) :
    (((2058219/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=2520) (i:=11) (j:=2) (b:=(3916007/500000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom2520 : intervalRatio 2520 48 26 7 = true := by decide +kernel

private lemma ratioFrom2568 : intervalRatio 2568 48 26 7 = true := by decide +kernel

private lemma ratioFrom2616 : intervalRatio 2616 48 26 7 = true := by decide +kernel

private lemma ratioFrom2664 : intervalRatio 2664 48 26 7 = true := by decide +kernel

private lemma ratioFrom2712 : intervalRatio 2712 48 26 7 = true := by decide +kernel

private lemma ratioFrom2760 : intervalRatio 2760 48 26 7 = true := by decide +kernel

private lemma ratioFrom2808 : intervalRatio 2808 48 26 7 = true := by decide +kernel

private lemma ratioFrom2856 : intervalRatio 2856 48 26 7 = true := by decide +kernel

private lemma ratioFrom2904 : intervalRatio 2904 48 26 7 = true := by decide +kernel

private lemma ratioFrom2952 : intervalRatio 2952 48 26 7 = true := by decide +kernel

private lemma ratioFrom3000 : intervalRatio 3000 48 26 7 = true := by decide +kernel

private lemma ratioFrom3048 : intervalRatio 3048 48 26 7 = true := by decide +kernel

private lemma ratioFrom3096 : intervalRatio 3096 48 26 7 = true := by decide +kernel

private lemma ratioFrom3144 : intervalRatio 3144 48 26 7 = true := by decide +kernel

private lemma ratioFrom3192 : intervalRatio 3192 48 26 7 = true := by decide +kernel

private lemma ratioFrom3240 : intervalRatio 3240 48 26 7 = true := by decide +kernel

private lemma ratioFrom3288 : intervalRatio 3288 48 26 7 = true := by decide +kernel

private lemma ratioFrom3336 : intervalRatio 3336 48 26 7 = true := by decide +kernel

private lemma ratioFrom3384 : intervalRatio 3384 48 26 7 = true := by decide +kernel

private lemma ratioFrom3432 : intervalRatio 3432 48 26 7 = true := by decide +kernel

private lemma ratioFrom3480 : intervalRatio 3480 48 26 7 = true := by decide +kernel

private lemma ratioFrom3528 : intervalRatio 3528 48 26 7 = true := by decide +kernel

private lemma ratioFrom3576 : intervalRatio 3576 48 26 7 = true := by decide +kernel

private lemma ratioFrom3624 : intervalRatio 3624 48 26 7 = true := by decide +kernel

private lemma ratioFrom3672 : intervalRatio 3672 48 26 7 = true := by decide +kernel

private lemma ratioFrom3720 : intervalRatio 3720 48 26 7 = true := by decide +kernel

private lemma ratioFrom3768 : intervalRatio 3768 48 26 7 = true := by decide +kernel

private lemma ratioFrom3816 : intervalRatio 3816 48 26 7 = true := by decide +kernel

private lemma ratioFrom3864 : intervalRatio 3864 48 26 7 = true := by decide +kernel

private lemma ratioFrom3912 : intervalRatio 3912 48 26 7 = true := by decide +kernel

private lemma ratioFrom3960 : intervalRatio 3960 48 26 7 = true := by decide +kernel

private lemma ratioFrom4008 : intervalRatio 4008 48 26 7 = true := by decide +kernel

private lemma ratioFrom4056 : intervalRatio 4056 48 26 7 = true := by decide +kernel

private lemma ratioFrom4104 : intervalRatio 4104 48 26 7 = true := by decide +kernel

private lemma ratioFrom4152 : intervalRatio 4152 48 26 7 = true := by decide +kernel

private lemma ratioFrom4200 : intervalRatio 4200 48 26 7 = true := by decide +kernel

private lemma ratioFrom4248 : intervalRatio 4248 48 26 7 = true := by decide +kernel

private lemma ratioFrom4296 : intervalRatio 4296 48 26 7 = true := by decide +kernel

private lemma ratioFrom4344 : intervalRatio 4344 48 26 7 = true := by decide +kernel

private lemma ratioFrom4392 : intervalRatio 4392 48 26 7 = true := by decide +kernel

private lemma ratioFrom4440 : intervalRatio 4440 48 26 7 = true := by decide +kernel

private lemma ratioFrom4488 : intervalRatio 4488 48 26 7 = true := by decide +kernel

private lemma ratioFrom4536 : intervalRatio 4536 48 26 7 = true := by decide +kernel

private lemma ratioFrom4584 : intervalRatio 4584 48 26 7 = true := by decide +kernel

private lemma ratioFrom4632 : intervalRatio 4632 48 26 7 = true := by decide +kernel

private lemma ratioFrom4680 : intervalRatio 4680 48 26 7 = true := by decide +kernel

private lemma ratioFrom4728 : intervalRatio 4728 48 26 7 = true := by decide +kernel

private lemma ratioFrom4776 : intervalRatio 4776 48 26 7 = true := by decide +kernel

private lemma ratioFrom4824 : intervalRatio 4824 48 26 7 = true := by decide +kernel

private lemma ratioFrom4872 : intervalRatio 4872 48 26 7 = true := by decide +kernel

private lemma ratioFrom4920 : intervalRatio 4920 48 26 7 = true := by decide +kernel

private lemma ratioFrom4968 : intervalRatio 4968 48 26 7 = true := by decide +kernel

private lemma ratioFrom5016 : intervalRatio 5016 24 26 7 = true := by decide +kernel

private lemma boundFrom2520 {n : ℕ} (hlo : 2520 ≤ n) (hhi : n < 5040) : RobinAt n := by
  have hx : fastSigma n * 7 ≤ 26*n := by
    by_cases hx : n < 2568
    · exact intervalRatio_bound ratioFrom2520 (by omega) (by omega)
    by_cases hx : n < 2616
    · exact intervalRatio_bound ratioFrom2568 (by omega) (by omega)
    by_cases hx : n < 2664
    · exact intervalRatio_bound ratioFrom2616 (by omega) (by omega)
    by_cases hx : n < 2712
    · exact intervalRatio_bound ratioFrom2664 (by omega) (by omega)
    by_cases hx : n < 2760
    · exact intervalRatio_bound ratioFrom2712 (by omega) (by omega)
    by_cases hx : n < 2808
    · exact intervalRatio_bound ratioFrom2760 (by omega) (by omega)
    by_cases hx : n < 2856
    · exact intervalRatio_bound ratioFrom2808 (by omega) (by omega)
    by_cases hx : n < 2904
    · exact intervalRatio_bound ratioFrom2856 (by omega) (by omega)
    by_cases hx : n < 2952
    · exact intervalRatio_bound ratioFrom2904 (by omega) (by omega)
    by_cases hx : n < 3000
    · exact intervalRatio_bound ratioFrom2952 (by omega) (by omega)
    by_cases hx : n < 3048
    · exact intervalRatio_bound ratioFrom3000 (by omega) (by omega)
    by_cases hx : n < 3096
    · exact intervalRatio_bound ratioFrom3048 (by omega) (by omega)
    by_cases hx : n < 3144
    · exact intervalRatio_bound ratioFrom3096 (by omega) (by omega)
    by_cases hx : n < 3192
    · exact intervalRatio_bound ratioFrom3144 (by omega) (by omega)
    by_cases hx : n < 3240
    · exact intervalRatio_bound ratioFrom3192 (by omega) (by omega)
    by_cases hx : n < 3288
    · exact intervalRatio_bound ratioFrom3240 (by omega) (by omega)
    by_cases hx : n < 3336
    · exact intervalRatio_bound ratioFrom3288 (by omega) (by omega)
    by_cases hx : n < 3384
    · exact intervalRatio_bound ratioFrom3336 (by omega) (by omega)
    by_cases hx : n < 3432
    · exact intervalRatio_bound ratioFrom3384 (by omega) (by omega)
    by_cases hx : n < 3480
    · exact intervalRatio_bound ratioFrom3432 (by omega) (by omega)
    by_cases hx : n < 3528
    · exact intervalRatio_bound ratioFrom3480 (by omega) (by omega)
    by_cases hx : n < 3576
    · exact intervalRatio_bound ratioFrom3528 (by omega) (by omega)
    by_cases hx : n < 3624
    · exact intervalRatio_bound ratioFrom3576 (by omega) (by omega)
    by_cases hx : n < 3672
    · exact intervalRatio_bound ratioFrom3624 (by omega) (by omega)
    by_cases hx : n < 3720
    · exact intervalRatio_bound ratioFrom3672 (by omega) (by omega)
    by_cases hx : n < 3768
    · exact intervalRatio_bound ratioFrom3720 (by omega) (by omega)
    by_cases hx : n < 3816
    · exact intervalRatio_bound ratioFrom3768 (by omega) (by omega)
    by_cases hx : n < 3864
    · exact intervalRatio_bound ratioFrom3816 (by omega) (by omega)
    by_cases hx : n < 3912
    · exact intervalRatio_bound ratioFrom3864 (by omega) (by omega)
    by_cases hx : n < 3960
    · exact intervalRatio_bound ratioFrom3912 (by omega) (by omega)
    by_cases hx : n < 4008
    · exact intervalRatio_bound ratioFrom3960 (by omega) (by omega)
    by_cases hx : n < 4056
    · exact intervalRatio_bound ratioFrom4008 (by omega) (by omega)
    by_cases hx : n < 4104
    · exact intervalRatio_bound ratioFrom4056 (by omega) (by omega)
    by_cases hx : n < 4152
    · exact intervalRatio_bound ratioFrom4104 (by omega) (by omega)
    by_cases hx : n < 4200
    · exact intervalRatio_bound ratioFrom4152 (by omega) (by omega)
    by_cases hx : n < 4248
    · exact intervalRatio_bound ratioFrom4200 (by omega) (by omega)
    by_cases hx : n < 4296
    · exact intervalRatio_bound ratioFrom4248 (by omega) (by omega)
    by_cases hx : n < 4344
    · exact intervalRatio_bound ratioFrom4296 (by omega) (by omega)
    by_cases hx : n < 4392
    · exact intervalRatio_bound ratioFrom4344 (by omega) (by omega)
    by_cases hx : n < 4440
    · exact intervalRatio_bound ratioFrom4392 (by omega) (by omega)
    by_cases hx : n < 4488
    · exact intervalRatio_bound ratioFrom4440 (by omega) (by omega)
    by_cases hx : n < 4536
    · exact intervalRatio_bound ratioFrom4488 (by omega) (by omega)
    by_cases hx : n < 4584
    · exact intervalRatio_bound ratioFrom4536 (by omega) (by omega)
    by_cases hx : n < 4632
    · exact intervalRatio_bound ratioFrom4584 (by omega) (by omega)
    by_cases hx : n < 4680
    · exact intervalRatio_bound ratioFrom4632 (by omega) (by omega)
    by_cases hx : n < 4728
    · exact intervalRatio_bound ratioFrom4680 (by omega) (by omega)
    by_cases hx : n < 4776
    · exact intervalRatio_bound ratioFrom4728 (by omega) (by omega)
    by_cases hx : n < 4824
    · exact intervalRatio_bound ratioFrom4776 (by omega) (by omega)
    by_cases hx : n < 4872
    · exact intervalRatio_bound ratioFrom4824 (by omega) (by omega)
    by_cases hx : n < 4920
    · exact intervalRatio_bound ratioFrom4872 (by omega) (by omega)
    by_cases hx : n < 4968
    · exact intervalRatio_bound ratioFrom4920 (by omega) (by omega)
    by_cases hx : n < 5016
    · exact intervalRatio_bound ratioFrom4968 (by omega) (by omega)
    exact intervalRatio_bound ratioFrom5016 (by omega) (by omega)
  exact assemble_bound (y:=(2058219/1000000)) (A:=(26/7)) (by norm_num) (logFrom2520 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<7) hx)

private lemma logFrom5040 {n : ℕ} (hn : 5040 ≤ n) :
    (((2143021/1000000):ℚ):ℝ) ≤ Real.log (Real.log n) :=
  loglog_lower (m:=5040) (i:=12) (j:=3) (b:=(8525161/1000000)) (by decide) hn
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)

private lemma ratioFrom5040 : intervalRatio 5040 1 403 105 = true := by decide +kernel

private lemma boundFrom5040 {n : ℕ} (hlo : 5040 ≤ n) (hhi : n < 5041) : RobinAt n := by
  have hx : fastSigma n * 105 ≤ 403*n := by
    exact intervalRatio_bound ratioFrom5040 (by omega) (by omega)
  exact assemble_bound (y:=(2143021/1000000)) (A:=(403/105)) (by norm_num) (logFrom5040 hlo)
    (by norm_num) (by norm_num) (ratio_spec (by omega) (by decide : 0<105) hx)
private lemma robin_finite_bound (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 5040) : RobinAt n := by
  by_cases h12 : n < 12
  · exact boundFrom3 (by omega) (by omega)
  by_cases h24 : n < 24
  · exact boundFrom12 (by omega) (by omega)
  by_cases h36 : n < 36
  · exact boundFrom24 (by omega) (by omega)
  by_cases h48 : n < 48
  · exact boundFrom36 (by omega) (by omega)
  by_cases h60 : n < 60
  · exact boundFrom48 (by omega) (by omega)
  by_cases h120 : n < 120
  · exact boundFrom60 (by omega) (by omega)
  by_cases h180 : n < 180
  · exact boundFrom120 (by omega) (by omega)
  by_cases h240 : n < 240
  · exact boundFrom180 (by omega) (by omega)
  by_cases h360 : n < 360
  · exact boundFrom240 (by omega) (by omega)
  by_cases h720 : n < 720
  · exact boundFrom360 (by omega) (by omega)
  by_cases h840 : n < 840
  · exact boundFrom720 (by omega) (by omega)
  by_cases h1260 : n < 1260
  · exact boundFrom840 (by omega) (by omega)
  by_cases h1680 : n < 1680
  · exact boundFrom1260 (by omega) (by omega)
  by_cases h2520 : n < 2520
  · exact boundFrom1680 (by omega) (by omega)
  by_cases h5040 : n < 5040
  · exact boundFrom2520 (by omega) (by omega)
  exact boundFrom5040 (by omega) (by omega)

theorem robinFiniteRange (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5040) :
    (∑ d ∈ n.divisors, (d:ℝ)) ≤ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) +
    ((6483:ℝ)/10000)*n/Real.log (Real.log n) :=
  robin_finite_bound n hn hn'

private abbrev FrozenRobinStatement : Prop :=
letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ n : ℕ, 3 ≤ n →
    Finset.sum (Nat.divisors n) (fun d : ℕ => (d : ℝ)) ≤
      Real.exp γ * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
      ((6483 : ℝ) / 10000) * (n : ℝ) / Real.log (Real.log (n : ℝ))
theorem robinReductionOfLargeRange (h : ∀ n : ℕ, 5040 < n →
    (∑ d ∈ n.divisors, (d:ℝ)) ≤ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    FrozenRobinStatement := by
  refine ⟨Real.eulerMascheroniConstant,robinGammaLimit,?_⟩
  intro n hn
  by_cases hsmall : n≤5040
  · exact robinFiniteRange n hn hsmall
  · have hz := logFrom3 hn
    have hp : 0 < Real.log (Real.log n) :=
      (show (0:ℝ)<((94047/1000000):ℚ) by norm_num).trans_le hz
    exact (h n (by omega)).trans (le_add_of_nonneg_right (by positivity))
