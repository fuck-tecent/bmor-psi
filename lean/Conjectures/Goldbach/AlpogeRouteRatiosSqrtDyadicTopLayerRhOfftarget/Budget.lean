import Mathlib
open Real Finset ArithmeticFunction
namespace DyadicTopRH
theorem psi_error (x:ℝ) (hx:2000000000000000000≤x) :
    sqrt x*(log x)^2/(8*Real.pi) ≤ x/100 := by
  let u := x^(1/8:ℝ)
  have hx0 : 0≤x := by linarith
  have hu : 100≤u := by
    dsimp only [u];rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0:ℝ)≤100) hx0 (by norm_num : (0:ℝ)<8)).mpr
    norm_num;linarith only [hx]
  have hu4 : u^4=sqrt x := by
    dsimp only [u];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul hx0,sqrt_eq_rpow];norm_num
  have hlog := Real.log_le_rpow_div hx0 (by norm_num : (0:ℝ)<1/8)
  change log x ≤ u/(1/8) at hlog
  have hl0 : 0≤log x := log_nonneg (by linarith)
  have hu2 : 10000≤u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤u+100 by linarith)]
  have hs : (log x)^2 ≤ sqrt x/100 := calc
    _ ≤ (8*u)^2 := pow_le_pow_left₀ hl0 (by linarith) 2
    _ ≤ _ := by rw [←hu4];nlinarith only [mul_nonneg (sub_nonneg.mpr hu2) (sq_nonneg u),sq_nonneg u]
  have hp : 1≤8*Real.pi := by linarith [Real.pi_gt_three]
  calc
    _ ≤ sqrt x*(log x)^2 := div_le_self (by positivity) hp
    _ ≤ sqrt x*(sqrt x/100) := mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)
    _ = x/100 := by rw [←mul_div_assoc,Real.mul_self_sqrt hx0]

theorem pair_bound (hpsi : ∀ x:ℝ, (73.2:ℝ)≤x →
    |(∑ n∈Icc 1 ⌊x⌋₊,vonMangoldt n)-x| ≤ sqrt x*(log x)^2/(8*Real.pi))
    (N d k:ℕ) (hN:4000000000000000000≤N) (hd:2*d=N) (hk:0<k) (hlog:log (N:ℝ)≤49) :
    (∑ n∈range (k*d+1),vonMangoldt n*vonMangoldt (k*d-n)) ≤
      50*max 1 ((k:ℝ)/2)*((k*d:ℕ):ℝ) := by
  let s := k*d
  let x := (s:ℝ)
  let r := (k:ℝ)/2
  have hds : d ≤ s := by dsimp only [s];nlinarith [Nat.mul_le_mul_right d (show 1≤k by omega)]
  have hx : 2000000000000000000≤x := by dsimp only [x];exact_mod_cast (show 2000000000000000000 ≤ s by omega)
  have hp := ((le_abs_self _).trans (hpsi x (by linarith))).trans (psi_error x hx)
  have hset : range (s+1) = insert 0 (Icc 1 s) := by ext n; simp;omega
  have H : (∑ n∈range (s+1),vonMangoldt n) ≤ (101/100)*x := by
    simp only [x,Nat.floor_natCast] at hp
    rw [hset,sum_insert (by simp),ArithmeticFunction.map_zero,zero_add]
    dsimp only [x];linarith only [hp]
  have h1 : ∀ n∈range (s+1),vonMangoldt (s-n)≤log x := by
    intro n hn
    by_cases hsn:s-n=0
    · simp [hsn,log_nonneg (show 1≤x by linarith)]
    · exact vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hsn) (by dsimp only [x];exact_mod_cast Nat.sub_le s n))
  have h2 : log x≤49*max 1 r := by
    have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hr : 0<r := by dsimp [r];positivity
    have hxr : x=(N:ℝ)*r := by
      have h : 2*(d:ℝ)=N := by exact_mod_cast hd
      dsimp only [x,s,r];push_cast;rw [←h];ring
    rw [hxr,log_mul hNr.ne' hr.ne']
    have := Real.log_le_sub_one_of_pos hr
    rcases le_total 1 r with h|h
    · rw [max_eq_right h];linarith
    · rw [max_eq_left h];linarith
  change (∑ n∈range (s+1),vonMangoldt n*vonMangoldt (s-n)) ≤ 50*max 1 r*x
  calc
    _ ≤ ∑ n∈range (s+1),vonMangoldt n*log x := by apply sum_le_sum;intro n hn;exact mul_le_mul_of_nonneg_left (h1 n hn) vonMangoldt_nonneg
    _ = (∑ n∈range (s+1),vonMangoldt n)*log x := by rw [sum_mul]
    _ ≤ ((101/100)*x)*(49*max 1 r) := mul_le_mul H h2 (log_nonneg (by linarith)) (by linarith)
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ max 1 r by positivity) (show 0≤x by linarith)]
end DyadicTopRH