import Conjectures.TriangleLogSaving.Mbr19.Spectral
namespace MBar
open Real MeasureTheory MBarLog Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def freq (X n m : ℕ) := (X:ℝ)*(log n-log m)
def term (X n m : ℕ) := (coeff n m:ℂ)*F (freq X n m)
def low (X : ℕ) := Icc 1 (4*X)
def targets (X : ℕ) := Ioc X (2*X)
def aSum (X n : ℕ) := (sqrt X:ℂ)*∑ m ∈ (low X).erase n, term X n m

theorem target_bounds {X n : ℕ} (hn : n ∈ targets X) :
    (X:ℝ) ≤ n ∧ (n:ℝ) ≤ 2*X := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩

theorem low_mem {X n : ℕ} (hn : n ∈ targets X) : n ∈ low X := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem low_subset {X n : ℕ} (hx : 4 ≤ X) (hn : n ∈ targets X) :
    low X ⊆ band n := by
  intro m hm
  have h := (mem_Icc.mp hm).2
  exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, Nat.le_floor (by
    exact_mod_cast (show m ≤ n^2 from h.trans (by nlinarith [(mem_Ioc.mp hn).1])))⟩

theorem F_scale {X : ℝ} (hx : 0 < X) (a : ℝ) :
    (∫ t in X..2*X, (w (t/X):ℂ)*wave a t) = (X:ℂ)*F (X*a) := by
  let f := fun t => (w (t/X):ℂ)*wave a t
  have h := intervalIntegral.integral_comp_mul_left (a:=1) (b:=2) f hx.ne'
  have hh (u : ℝ) : f (X*u) = (w u:ℂ)*wave (X*a) u := by
    unfold f
    rw [mul_div_cancel_left₀ _ hx.ne',wave,wave,show a*(X*u)=(X*a)*u by ring]
  simp_rw [hh] at h
  rw [mul_one,mul_comm X 2,Complex.real_smul,Complex.ofReal_inv] at h
  unfold F transform
  rw [h,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hx.ne'),one_mul]

theorem pavg_expansion {X : ℕ} (hx : 0 < X) (n : ℕ) :
    pavg X n = (X:ℂ)*∑ m ∈ band n, term X n m := by
  have he (m : ℕ) (s : ℝ) :
      kernel X n s*((coeff n m:ℂ)*wave (log m) (-s)) =
      (coeff n m:ℂ)*((w (s/X):ℂ)*wave (log n-log m) s) := by
    have hw : wave (log n) s*wave (log m) (-s) = wave (log n-log m) s := by
      unfold wave
      rw [←Complex.exp_add]
      push_cast; congr 1;ring
    rw [kernel,←hw]
    ring
  have hi (m : ℕ) : Continuous (fun s =>
      (coeff n m:ℂ)*((w (s/X):ℂ)*wave (log n-log m) s)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp
      (w_cont.comp (continuous_id.div_const (X:ℝ)))).mul (wave_cont _))
  unfold pavg primes
  simp_rw [mul_sum,he]
  rw [intervalIntegral.integral_finsetSum (fun m _ => (hi m).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro m _
  rw [intervalIntegral.integral_const_mul, F_scale (by positivity : (0:ℝ)<X),term,freq]
  push_cast
  ring

theorem log_pair_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b-a ≤ b*(log b-log a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at h
  linarith

theorem far_est {X n m : ℕ} (hx : 4 ≤ X) (hn : n ∈ targets X)
    (hm : m ∈ band n \ low X) : ‖F (freq X n m)‖ ≤ 1440/(X:ℝ)^2 := by
  have h4 : (4:ℝ)*X < m := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hm
    have ha := (mem_Icc.mp h).1
    exact_mod_cast (show 4*X < m from lt_of_not_ge (fun hle => h' (mem_Icc.mpr ⟨ha,hle⟩)))
  have hm0 : 0 < (m:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem hn)).1
  have hl := log_pair_lower hn0 hm0
  have hl' : 1/2 ≤ Real.log m-log n := by
    apply le_of_mul_le_mul_left _ hm0
    linarith [(target_bounds hn).2]
  have hfreq : (X:ℝ)/2 ≤ -freq X n m := by
    unfold freq
    linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) X)]
  rw [le_div_iff₀ (by positivity)]
  have hsq : ((X:ℝ)/2)^2 ≤ (freq X n m)^2 := by
    rw [←neg_sq (freq X n m)];gcongr
  linarith [F_decay (freq X n m),mul_le_mul_of_nonneg_left hsq (norm_nonneg (F (freq X n m)))]

theorem far_tail {X n : ℕ} (hx : 4 ≤ X) (hn : n ∈ targets X) :
    ‖(X:ℂ)*∑ m ∈ band n \ low X, term X n m‖ ≤ 414720*sqrt X := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem hn)).1
  have hxp : 0 < (X:ℝ) := by positivity
  have h1 (m : ℕ) (hm : m ∈ band n \ low X) :
      ‖term X n m‖ ≤ coeff n m*(1440/(X:ℝ)^2) := by
    rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (far_est hx hn hm) (coeff_nonneg _ _)
  have h2 : (∑ m ∈ band n \ low X, coeff n m) ≤ 144*sqrt n :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset) (fun _ _ _ => coeff_nonneg _ _)).trans
      (coeff_mass hn1)
  have h3 : sqrt n ≤ 2*sqrt X := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [(target_bounds hn).2,Real.sq_sqrt hxp.le]⟩
  rw [norm_mul, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum h1)) hxp.le).trans
  rw [←sum_mul]
  apply le_trans (b:=(X:ℝ)*(144*(2*sqrt X)*(1440/(X:ℝ)^2)))
  · gcongr
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  · have hxx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    field_simp
    linarith

end
end MBar

namespace MBar
open Real MeasureTheory MBarLog Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def remTerm (rh : RiemannHypothesis) (X n : ℕ) :=
  zsum rh X n + (((X:ℝ)*Λ n/(2*π*sqrt n):ℝ):ℂ)

def normalized (rh : RiemannHypothesis) (X n : ℕ) :=
  -((2*π:ℝ):ℂ)*remTerm rh X n/(sqrt X:ℂ)

theorem diag_err {X n : ℕ} (hx : 4 ≤ X) (hn : n ∈ targets X) :
    ‖(((X:ℝ)*Λ n/sqrt n:ℝ):ℂ) - (X:ℂ)*term X n n‖ ≤ 3 := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem hn)).1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hv : Λ n ≤ 3*sqrt n := ArithmeticFunction.vonMangoldt_le_log.trans
    (by linarith [(root_power hn1).2])
  have he : (((X:ℝ)*Λ n/sqrt n:ℝ):ℂ) - (X:ℂ)*term X n n =
      (((X:ℝ)/n*(Λ n/sqrt n):ℝ):ℂ) := by
    rw [term,coeff_eq (low_subset hx hn (low_mem hn)) hn0,freq,sub_self,mul_zero,F_0,
      drift,sub_self,abs_zero,neg_zero,Real.exp_zero]
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.sqrt_nonneg _)))]
  exact (mul_le_mul ((div_le_one hn0).mpr (target_bounds hn).1)
    ((div_le_iff₀ (by positivity : 0 < sqrt n)).mpr hv)
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sqrt_nonneg _)) zero_le_one).trans_eq
      (by norm_num)

theorem pavg_split {X n : ℕ} (hx : 4 ≤ X) (hn : n ∈ targets X) :
    pavg X n = (X:ℂ)*(∑ m ∈ band n \ low X, term X n m) +
      ((sqrt X:ℂ)*aSum X n + (X:ℂ)*term X n n) := by
  rw [pavg_expansion (by omega : 0 < X),←Finset.sum_sdiff (low_subset hx hn),
    ←Finset.sum_erase_add _ _ (low_mem hn),aSum,←mul_assoc (sqrt X:ℂ),
    ←Complex.ofReal_mul,←sq,Real.sq_sqrt (by positivity : 0 ≤ (X:ℝ))]
  push_cast
  ring

theorem residual_close (rh : RiemannHypothesis) :
    ∃ K:ℝ, 0<K ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ n ∈ targets X,
      ‖normalized rh X n - aSum X n‖ ≤ K := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨A,hA,ha⟩ := pavg_close Z rh
  obtain ⟨B,hB,hb⟩ := zavg_close Z rh
  refine ⟨A+B+414723,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4:ℕ),
    tendsto_natCast_atTop_atTop.eventually eventually_big] with X hx hX
  intro n hn
  have hX0 : (0:ℝ) < X := by positivity
  have h1 := ha X n hX (target_bounds hn).1 (target_bounds hn).2
  have h2 := hb X n hX
  have h3 := far_tail hx hn
  have h4 := diag_err hx hn
  have h5 : 1 ≤ sqrt X := by simpa using Real.sqrt_le_sqrt hX.1
  have hterm : ((2*π:ℝ):ℂ)*remTerm rh X n = ((2*π:ℝ):ℂ)*zsum rh X n +
      (((X:ℝ)*Λ n/sqrt n:ℝ):ℂ) := by
    rw [remTerm,mul_add,←Complex.ofReal_mul]
    congr 2;field_simp
  have htot := norm_add_le (pavg X n+zavg Z X n - (zavg Z X n-((2*π:ℝ):ℂ)*zsum rh X n))
    ((((X:ℝ)*Λ n/sqrt n:ℝ):ℂ) - (X:ℂ)*term X n n -
      (X:ℂ)*(∑ m ∈ band n \ low X, term X n m))
  have he := htot.trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h1 h2)) ((norm_sub_le _ _).trans (add_le_add h4 h3)))
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hX0)
  rw [show ‖normalized rh X n-aSum X n‖*sqrt X =
    ‖pavg X n+zavg Z X n-(zavg Z X n-((2*π:ℝ):ℂ)*zsum rh X n)+
      ((((X:ℝ)*Λ n/sqrt n:ℝ):ℂ)-(X:ℂ)*term X n n-(X:ℂ)*(∑ m ∈ band n \ low X, term X n m))‖
    by
      have hnz : (sqrt X:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX0).ne'
      conv_lhs => arg 2;rw [←show ‖(sqrt X:ℂ)‖=sqrt X by simp]
      rw [←norm_mul,←norm_neg,sub_mul,normalized,div_mul_cancel₀ _ hnz,neg_mul,hterm,pavg_split hx hn]
      congr 1
      ring]
  exact he.trans (by linarith)

end
end MBar

namespace MBar
open Real MBarLog Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def q (k : ℤ) := 5760/(k:ℝ)^2
def offsets (X : ℕ) := Icc (-(2*X:ℤ)) (4*X:ℤ)
def atShift (n : ℕ) (k : ℤ) := ((n:ℤ)+k).toNat
def good (X n : ℕ) (k : ℤ) := k ≠ 0 ∧ atShift n k ∈ low X
def hits (X : ℕ) (k : ℤ) := by
  classical
  exact (targets X).filter (fun n => good X n k)
def tile (X n : ℕ) (k : ℤ) : ℂ := by
  classical
  exact if good X n k then (sqrt X:ℂ)*term X n (atShift n k) else 0

theorem q_nn (k : ℤ) : 0 ≤ q k := by unfold q; positivity
theorem q_summable : Summable q := by
  have hh := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left 5760
  unfold q
  simpa only [←mul_div_assoc,mul_one] using hh

theorem qq_summable : Summable (fun p : ℤ × ℤ => q p.1*q p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (q_nn p.1) (q_nn p.2))]
  refine ⟨fun k => q_summable.mul_left (q k),?_⟩
  simp_rw [tsum_mul_left]
  exact q_summable.mul_right _

theorem shift_eq {n : ℕ} {k : ℤ} (h : 1 ≤ atShift n k) :
    (atShift n k:ℤ) = n + k := by
  unfold atShift at *
  omega

theorem hits_mem {X n : ℕ} {k : ℤ} :
    n ∈ hits X k ↔ n ∈ targets X ∧ good X n k := by
  classical
  exact mem_filter

theorem good_bounds {X n : ℕ} {k : ℤ} (hn : n ∈ targets X) (hk : good X n k) :
    k ∈ offsets X := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  obtain ⟨h3,h4⟩ := mem_Icc.mp hk.2
  have he := shift_eq h3
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem tile_zero {X n : ℕ} {k : ℤ} (h : ¬good X n k) : tile X n k = 0 := by
  simp [tile,h]

theorem tile_out {X n : ℕ} {k : ℤ} (hn : n ∈ targets X) (hk : k ∉ offsets X) :
    tile X n k = 0 := tile_zero (fun h => hk (good_bounds hn h))

theorem aSum_offsets {X n : ℕ} (hn : n ∈ targets X) :
    aSum X n = ∑ k ∈ offsets X, tile X n k := by
  classical
  rw [aSum,mul_sum]
  have he : (∑ k ∈ offsets X, tile X n k) =
      ∑ k ∈ (offsets X).filter (good X n), (sqrt X:ℂ)*term X n (atShift n k) := by
    simp only [sum_filter,tile]
  rw [he]
  symm
  refine Finset.sum_bij (fun k _ => atShift n k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨_,hk0,hkm⟩ := mem_filter.mp hk
    have heq := shift_eq (mem_Icc.mp hkm).1
    exact mem_erase.mpr ⟨by omega,hkm⟩
  · intro k hk l hl heq
    have h1 := shift_eq (mem_Icc.mp (mem_filter.mp hk).2.2).1
    have h2 := shift_eq (mem_Icc.mp (mem_filter.mp hl).2.2).1
    omega
  · intro m hm
    obtain ⟨hmn,hml⟩ := mem_erase.mp hm
    have heq : atShift n (m-n:ℤ) = m := by unfold atShift;omega
    have hgood : good X n (m-n:ℤ) := ⟨by omega,by rwa [heq]⟩
    exact ⟨_,mem_filter.mpr ⟨good_bounds hn hgood,hgood⟩,heq⟩

theorem freq_lower {X n : ℕ} {k : ℤ} (hn : n ∈ targets X) (hk : good X n k) :
    |(k:ℝ)| ≤ 4*|freq X n (atShift n k)| := by
  let m := atShift n k
  have h1 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem hn)).1
  have h2 : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.mp hk.2).1
  have he : (m:ℝ) = n + (k:ℝ) := by exact_mod_cast shift_eq (mem_Icc.mp hk.2).1
  have hn4 : (n:ℝ) ≤ 4*X := by exact_mod_cast (mem_Icc.mp (low_mem hn)).2
  have hm4 : (m:ℝ) ≤ 4*X := by exact_mod_cast (mem_Icc.mp hk.2).2
  change |(k:ℝ)| ≤ 4*|(X:ℝ)*(log n-log m)|
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),←mul_assoc,abs_le]
  constructor
  · have h := log_pair_lower h2 h1
    rw [neg_le]
    exact le_trans (by linarith : -(k:ℝ) ≤ n*(log n-log m))
      ((mul_le_mul_of_nonneg_left (le_abs_self _) h1.le).trans
        (mul_le_mul_of_nonneg_right hn4 (abs_nonneg _)))
  · have h := log_pair_lower h1 h2
    rw [←abs_neg,neg_sub]
    exact le_trans (by linarith : (k:ℝ) ≤ m*(log m-log n))
      ((mul_le_mul_of_nonneg_left (le_abs_self _) h2.le).trans
        (mul_le_mul_of_nonneg_right hm4 (abs_nonneg _)))

theorem tile_bound {X n : ℕ} {k : ℤ} (hx : 4 ≤ X) (hn : n ∈ targets X) :
    ‖tile X n k‖ ≤ q k * Λ (atShift n k) := by
  classical
  have hvm := ArithmeticFunction.vonMangoldt_nonneg (n:=atShift n k)
  by_cases hk : good X n k
  · have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem hn)).1
    let m := atShift n k
    have hF : ‖F (freq X n m)‖ ≤ q k := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (freq_lower hn hk) 2
      rw [sq_abs,mul_pow,sq_abs] at hsq
      rw [q,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg (F (freq X n m))),
        F_decay (freq X n m)]
    have hc : sqrt X*coeff n m ≤ Λ m := by
      calc
        _ ≤ coeff n m*sqrt n := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (target_bounds hn).1)
            (coeff_nonneg _ _)
        _ ≤ PairBudget.aWeight n m := coeff_amp hn0 (low_subset hx hn hk.2)
        _ ≤ Λ m := mul_le_of_le_one_right hvm (PairBudget.amp_unit hn0 m)
    simp only [tile,hk,ite_true,term,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (coeff_nonneg _ _)]
    rw [←mul_assoc,mul_comm (q k)]
    exact mul_le_mul hc hF (norm_nonneg _) hvm
  · rw [tile_zero hk,norm_zero]
    exact mul_nonneg (q_nn _) hvm

end
end MBar

namespace MBar

open MBarLog Real Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

def den (X : ℕ) := (X:ℝ)*log X
def cross (X n : ℕ) (k l : ℤ) := (tile X n k * conj (tile X n l)).re
def corr (X : ℕ) (k l : ℤ) := (∑ n ∈ targets X, cross X n k l)/den X

theorem den_pos {X : ℕ} (hx : 4 ≤ X) : 0 < den X :=
  mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))

theorem shifted_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {X : ℕ} (S : Finset ℕ)
    (k : ℤ) (hs : ∀ n ∈ S, atShift n k ∈ low X) :
    (∑ n ∈ S, f (atShift n k)) ≤ ∑ m ∈ low X, f m := by
  have hi : Set.InjOn (fun n => atShift n k) S := by
    intro m hm n hn he
    have h1 := shift_eq (mem_Icc.mp (hs m hm)).1
    have h2 := shift_eq (mem_Icc.mp (hs n hn)).1
    change atShift m k=atShift n k at he
    omega
  have hh : S.image (fun n => atShift n k) ⊆ low X := by
    intro m hm; obtain ⟨n,hn,rfl⟩ := mem_image.mp hm; exact hs n hn
  rw [←sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => hf i)

theorem cross_abs {X n : ℕ} (hx : 4 ≤ X) (hn : n ∈ targets X) (k l : ℤ) :
    |cross X n k l| ≤ q k*q l * (Λ (atShift n k)*Λ (atShift n l)) := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj,mul_mul_mul_comm]
  exact mul_le_mul (tile_bound hx hn) (tile_bound hx hn) (norm_nonneg _)
    (mul_nonneg (q_nn _) ArithmeticFunction.vonMangoldt_nonneg)

theorem corr_abs {X : ℕ} (hx : 4 ≤ X) (k l : ℤ) :
    |corr X k l| ≤ q k*q l * (∑ n ∈ hits X k ∩ hits X l,
      Λ (atShift n k)*Λ (atShift n l))/den X := by
  classical
  have hs : hits X k ∩ hits X l ⊆ targets X := by
    intro n hn
    exact (hits_mem.mp (mem_inter.mp hn).1).1
  have he : (∑ n ∈ targets X, cross X n k l) =
      ∑ n ∈ hits X k ∩ hits X l, cross X n k l := by
    symm
    apply sum_subset hs
    intro n hn hnn
    by_cases h : good X n k
    · have h' : ¬good X n l :=
        fun hh => hnn (mem_inter.mpr ⟨hits_mem.mpr ⟨hn,h⟩,hits_mem.mpr ⟨hn,hh⟩⟩)
      simp [cross,tile_zero h']
    · simp [cross,tile_zero h]
  rw [corr,he,abs_div,abs_of_pos (den_pos hx),mul_sum]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun n hn => cross_abs hx (hs hn) k l))) (den_pos hx).le

theorem corr_uniform {X : ℕ} (hx : 4 ≤ X) (k l : ℤ) :
    |corr X k l| ≤ 128*(q k*q l) := by
  let S := hits X k ∩ hits X l
  have hxl : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have h4 : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hm : (∑ m ∈ low X, (Λ m)^2) ≤ 64*den X := by
    have h := mass_crude (show 1 ≤ ((4*X:ℕ):ℝ) by exact_mod_cast (show 1 ≤ 4*X by omega))
    rw [mass,Nat.floor_natCast] at h
    push_cast at h
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    apply h.trans
    unfold den
    linarith [mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) h4) (Nat.cast_nonneg (α:=ℝ) X)]
  have hv (i : ℤ) (h : S ⊆ hits X i) :
      (∑ n ∈ S, (Λ (atShift n i))^2) ≤ 64*den X :=
    (shifted_sum_le (fun m => (Λ m)^2) (fun _ => sq_nonneg _) S i
      (fun _ hn => (hits_mem.mp (h hn)).2.2)).trans hm
  have hh : (∑ n ∈ S, Λ (atShift n k)*Λ (atShift n l)) ≤ 128*den X := by
    apply le_trans (b:=∑ n ∈ S, ((Λ (atShift n k))^2+(Λ (atShift n l))^2))
    · apply sum_le_sum
      intro n _
      nlinarith [sq_nonneg (Λ (atShift n k)-Λ (atShift n l)),
        sq_nonneg (Λ (atShift n k)),sq_nonneg (Λ (atShift n l))]
    · rw [sum_add_distrib]
      linarith [hv k inter_subset_left,hv l inter_subset_right]
  apply (corr_abs hx k l).trans
  rw [div_le_iff₀ (den_pos hx)]
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (q_nn k) (q_nn l))).trans_eq (by ring)

theorem shift_estimate {k l : ℤ} (hkl : k < l) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ X:ℕ in atTop, (∑ n ∈ hits X k ∩ hits X l,
      Λ (atShift n k)*Λ (atShift n l)) ≤ C*X := by
  let H := (l-k).toNat
  have hH : 1 ≤ H := by unfold H;omega
  obtain ⟨C,hC,hc⟩ := PairBudget.shift
  refine ⟨C*4*H,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop H] with X hx
  let S := hits X k ∩ hits X l
  let f (h m : ℕ) := Λ m * Λ (m+h)
  have hf (h m : ℕ) : 0 ≤ f h m := mul_nonneg
    ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have htk (n : ℕ) (hn : n ∈ S) := (hits_mem.mp (mem_inter.mp hn).1).2.2
  have he (n : ℕ) (hn : n ∈ S) : Λ (atShift n k)*Λ (atShift n l) = f H (atShift n k) := by
    have h1 := shift_eq (mem_Icc.mp (htk n hn)).1
    have h2 := shift_eq (mem_Icc.mp (hits_mem.mp (mem_inter.mp hn).2).2.2).1
    rw [show atShift n l = atShift n k + H by unfold H;omega]
  rw [sum_congr rfl he]
  apply (shifted_sum_le _ (hf H) S k htk).trans
  apply (single_le_sum (f:=fun h => ∑ m ∈ low X, f h m)
    (fun i _ => sum_nonneg (fun m _ => hf _ _)) (mem_Icc.mpr ⟨hH,le_refl H⟩)).trans
  apply (hc (4*X) H hH (by omega)).trans_eq
  push_cast; ring

theorem corr_off_lt {k l : ℤ} (hkl : k < l) :
    Tendsto (fun X => corr X k l) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := shift_estimate hkl
  have hm : Tendsto (fun X:ℕ => q k*q l*C/log X) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  apply squeeze_zero_norm' _ hm
  filter_upwards [h,eventually_ge_atTop 4] with X hx h4
  rw [Real.norm_eq_abs]
  apply (corr_abs h4 k l).trans
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (mul_nonneg (q_nn k) (q_nn l))) (den_pos h4).le).trans_eq
  have hX : (0:ℝ) < X := by positivity
  unfold den
  field_simp

theorem corr_off {k l : ℤ} (hkl : k ≠ l) :
    Tendsto (fun X => corr X k l) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hkl with h|h
  · exact corr_off_lt h
  apply (corr_off_lt h).congr
  intro X
  unfold corr cross
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  congr 1
  apply sum_congr rfl
  intro _ _
  ring

end
end MBar

namespace MBar
open MBarLog Real Filter Topology Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def seg (X : ℕ) (a b : ℝ) := Ioc ⌊(X:ℝ)*a⌋₊ ⌊(X:ℝ)*b⌋₊
def amt (X : ℕ) (k : ℤ) (a b : ℝ) :=
  (∑ n ∈ seg X a b, (Λ (atShift n k))^2)/den X

theorem seg_ends (X : ℕ) : seg X 1 2 = targets X := by
  rw [seg,mul_one, Nat.floor_natCast,
    show (X:ℝ)*2=((2*X:ℕ):ℝ) by push_cast;ring,Nat.floor_natCast]
  rfl

theorem seg_mem {X n : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    n ∈ seg X a b ↔ (X:ℝ)*a < n ∧ (n:ℝ) ≤ X*b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [seg,mem_Ioc,Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]

theorem seg_sum (X : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∑ n ∈ seg X a c, f n) =
    (∑ n ∈ seg X a b, f n)+(∑ n ∈ seg X b c, f n) := by
  have h1 := Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℝ) X))
  have h2 := Nat.floor_mono (mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg (α:=ℝ) X))
  have he : seg X a c = seg X a b ∪ seg X b c := by
    ext n; simp only [seg,mem_Ioc,mem_union];omega
  have hd : Disjoint (seg X a b) (seg X b c) := by
    exact Finset.disjoint_left.mpr (fun _ hn hm =>
      (mem_Ioc.mp hm).1.not_ge (mem_Ioc.mp hn).2)
  rw [he,sum_union hd]

theorem mass_sub {a b : ℝ} (hab : a ≤ b) :
    mass b-mass a = ∑ m ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ m)^2 := by
  have h := Nat.floor_mono hab
  have he : Icc 1 ⌊b⌋₊ = Ioc ⌊a⌋₊ ⌊b⌋₊ ∪ Icc 1 ⌊a⌋₊ := by
    ext n; simp only [mem_Icc,mem_Ioc,mem_union];omega
  have hd : Disjoint (Ioc ⌊a⌋₊ ⌊b⌋₊) (Icc 1 ⌊a⌋₊) :=
    Finset.disjoint_left.mpr (fun _ hn hm => (mem_Ioc.mp hn).1.not_ge (mem_Icc.mp hm).2)
  rw [mass,mass,he,sum_union hd,add_sub_cancel_right]

theorem amt_id {k : ℤ} {X : ℕ} (hx : k.natAbs ≤ X) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    amt X k a b = (mass ((X:ℝ)*b+k)-mass ((X:ℝ)*a+k))/den X := by
  have hxa := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) X) ha
  have hx1 : (0:ℝ) ≤ X*a+k := by
    have hh : -(X:ℝ) ≤ k := by exact_mod_cast (show -(X:ℤ) ≤ k by omega)
    linarith
  have hxab := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℝ) X)
  have hx2 : (0:ℝ) ≤ X*b+k := by linarith
  have hmem (m : ℕ) :
      m ∈ Ioc ⌊(X:ℝ)*a+k⌋₊ ⌊(X:ℝ)*b+k⌋₊ ↔ (X:ℝ)*a+k < m ∧ (m:ℝ) ≤ X*b+k := by
    rw [mem_Ioc,Nat.floor_lt hx1,Nat.le_floor_iff hx2]
  have hcast (n : ℕ) (hn : n ∈ seg X a b) :
      (atShift n k:ℤ) = n+k := by
    have hlt : X < n := by exact_mod_cast hxa.trans_lt ((seg_mem ha hab).mp hn).1
    unfold atShift;omega
  rw [amt,mass_sub (add_le_add_left hxab (k:ℝ))]
  refine congrArg (fun y:ℝ => y/den X) (sum_bij (fun n _ => atShift n k) ?_ ?_ ?_
    (fun _ _ => rfl))
  · intro n hn
    have he : (atShift n k:ℝ) = n+k := by exact_mod_cast hcast n hn
    rw [hmem,he]
    obtain ⟨h,h'⟩ := (seg_mem ha hab).mp hn
    exact ⟨by linarith,by linarith⟩
  · intro i hi j hj he
    have h1 := hcast i hi;have h2 := hcast j hj;omega
  · intro m hm
    obtain ⟨h,h'⟩ := (hmem m).mp hm
    have hmk : k < (m:ℤ) := by
      have hm' : (k:ℝ) < m := by linarith [Nat.cast_nonneg (α:=ℝ) X]
      exact_mod_cast hm'
    let n := ((m:ℤ)-k).toNat
    have he : (n:ℝ) = m-k := by
      exact_mod_cast (show (n:ℤ)=m-k by unfold n;omega)
    exact ⟨n,(seg_mem ha hab).mpr ⟨by linarith,by linarith⟩,by unfold n atShift;omega⟩

theorem mass_translate (k : ℤ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => mass ((X:ℝ)*a+k)/den X) atTop (𝓝 a) := by
  let v (X : ℕ) := a+(k:ℝ)/X
  have hX : Tendsto (fun X:ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto v atTop (𝓝 a) := by
    simpa [v] using (hX.const_div_atTop (k:ℝ)).const_add a
  have ht : Tendsto (fun X:ℕ => (X:ℝ)*a+k) atTop atTop :=
    by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(hX.atTop_mul_const ha).eventually (eventually_ge_atTop (b-k))] with X hx
      change b-(k:ℝ) ≤ (X:ℝ)*a at hx
      linarith
  have hl := (hv.log ha.ne').div_atTop (Real.tendsto_log_atTop.comp hX)
  have hh := ((mass_limit.comp ht).mul hv).mul (hl.const_add 1)
  rw [add_zero,mul_one,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hX.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop 1),hv.eventually (lt_mem_nhds ha)] with X h1 h2 h3
  change 1 < (X:ℝ) at h1
  change 1 < (X:ℝ)*a+k at h2
  have hp : 0 < (X:ℝ) := by linarith
  have hvx : (X:ℝ)*a+k = X*v X := by unfold v;field_simp
  have hx' := Real.log_pos h1
  have hy' := Real.log_pos h2
  change mass ((X:ℝ)*a+k)/(((X:ℝ)*a+k)*log ((X:ℝ)*a+k))*v X*
    (1+log (v X)/log X) = _
  unfold den
  field_simp
  rw [hvx,Real.log_mul hp.ne' h3.ne']
  ring

theorem amt_limit (k : ℤ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Tendsto (fun X:ℕ => amt X k a b) atTop (𝓝 (b-a)) := by
  apply ((mass_translate k (by linarith : 0 < b)).sub
    (mass_translate k (by linarith : 0 < a))).congr'
  filter_upwards [eventually_ge_atTop k.natAbs] with X hx
  rw [amt_id hx ha hab,sub_div]

end
end MBar

namespace MBar

open MBarLog Real Filter Topology Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def av (X : ℕ) (k : ℤ) (g : ℝ → ℝ) (a b : ℝ) :=
  (∑ n ∈ seg X a b, (Λ (atShift n k))^2*g (n/X))/den X

theorem av_add (X : ℕ) (k : ℤ) (g : ℝ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    av X k g a c = av X k g a b+av X k g b c := by
  unfold av;rw [seg_sum X hab hbc, add_div]

theorem amt_add (X : ℕ) (k : ℤ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    amt X k a c = amt X k a b+amt X k b c := by
  unfold amt;rw [seg_sum X hab hbc, add_div]

theorem av_short (k : ℤ) {g : ℝ → ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (ha : 1 ≤ a) (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (ho : ∀ t ∈ Set.Icc a b, |g t-g a| ≤ ε) :
    ∀ᶠ X:ℕ in atTop, |av X k g a b-(∫ t in a..b, g t)| ≤
      ε*(amt X k a b+2*(b-a)) := by
  rcases hab.eq_or_lt with rfl|h
  · simp [av,amt,seg]
  have hc := (amt_limit k ha hab).mul_const (g a)
  filter_upwards [Metric.tendsto_nhds.mp hc (ε*(b-a)) (mul_pos hε (sub_pos.mpr h)),
    eventually_ge_atTop (4:ℕ)] with X he hx
  rw [Real.dist_eq] at he
  have hp : 0 < (X:ℝ) := by positivity
  have hd := den_pos hx
  have h1 : |av X k g a b - amt X k a b*g a| ≤ ε*amt X k a b := by
    rw [av,amt,div_mul_eq_mul_div,←sub_div,abs_div,abs_of_pos hd,
      ←mul_div_assoc,sum_mul,←sum_sub_distrib,mul_sum]
    apply div_le_div_of_nonneg_right _ hd.le
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n hn
    obtain ⟨h1,h2⟩ := (seg_mem ha hab).mp hn
    have hv : (n:ℝ)/X ∈ Set.Icc a b := ⟨(le_div_iff₀ hp).mpr (by linarith),
      (div_le_iff₀ hp).mpr (by linarith)⟩
    rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm ε]
    exact mul_le_mul_of_nonneg_left (ho _ hv) (sq_nonneg _)
  have h2 : |(∫ t in a..b, g t)-(b-a)*g a| ≤ ε*(b-a) := by
    have hi := hg.intervalIntegrable_of_Icc (μ:=volume) hab
    rw [←smul_eq_mul,←intervalIntegral.integral_const,
      ←intervalIntegral.integral_sub hi intervalIntegrable_const,←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε) ?_).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    · intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact ho _ ⟨ht.1.le,ht.2⟩
  apply (abs_sub_le _ (amt X k a b*g a) _).trans
  apply (add_le_add h1 (abs_sub_le _ ((b-a)*g a) _)).trans
  rw [abs_sub_comm ((b-a)*g a) (∫ t in a..b, g t)]
  linarith

theorem av_long (k : ℤ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (1:ℝ) 2))
    {ε δ : ℝ} (hε : 0 < ε)
    (ho : ∀ u ∈ Set.Icc (1:ℝ) 2, ∀ v ∈ Set.Icc (1:ℝ) 2, dist u v ≤ δ →
       dist (g u) (g v) ≤ ε) (j : ℕ) :
    ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 → b-a ≤ 2^j*δ →
      ∀ᶠ X:ℕ in atTop, |av X k g a b-(∫ t in a..b, g t)| ≤
        ε*(amt X k a b+2*(b-a)) := by
  induction j with
  | zero =>
    intro a b ha hab hb hs
    rw [pow_zero,one_mul] at hs
    apply av_short k hε ha hab (hg.mono (Set.Icc_subset_Icc ha hb))
    intro t ht
    rw [←Real.dist_eq]
    have h : dist t a ≤ δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    exact ho t ⟨ha.trans ht.1,ht.2.trans hb⟩ a ⟨ha,hab.trans hb⟩ h
  | succ j ih =>
    intro a b ha hab hb hs
    let m := (a+b)/2
    have ham : a ≤ m := by unfold m;linarith
    have hmb : m ≤ b := by unfold m;linarith
    rw [pow_succ] at hs
    filter_upwards [ih a m ha ham (hmb.trans hb) (by unfold m; linarith),
      ih m b (ha.trans ham) hmb hb (by unfold m;linarith)] with X h1 h2
    have h3 := (hg.mono (Set.Icc_subset_Icc ha (hmb.trans hb))).intervalIntegrable_of_Icc (μ:=volume) ham
    have h4 := (hg.mono (Set.Icc_subset_Icc (ha.trans ham) hb)).intervalIntegrable_of_Icc (μ:=volume) hmb
    rw [av_add X k g ham hmb,amt_add X k ham hmb,
      ←intervalIntegral.integral_add_adjacent_intervals h3 h4,add_sub_add_comm]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem av_limit (k : ℤ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (1:ℝ) 2)) :
    Tendsto (fun X:ℕ => av X k g 1 2) atTop (𝓝 (∫ t in (1:ℝ)..2, g t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/5 := by positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) _ hp
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  have hh := av_long k hg hp h j 1 2 le_rfl (by norm_num) le_rfl
    (by linarith [(div_lt_iff₀ hδ).mp hj])
  filter_upwards [hh,(amt_limit k le_rfl (by norm_num : (1:ℝ)≤2)).eventually
    (gt_mem_nhds (by norm_num : (2:ℝ)-1 < 2))] with X h1 h2
  rw [Real.dist_eq]
  apply lt_of_le_of_lt h1
  nlinarith

end
end MBar

namespace MBar
open Real MBarLog Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

def ratio (X n : ℕ) := (n:ℝ)/X
def shape (X n : ℕ) (k : ℤ) :=
  ((wing (log n) (log (atShift n k))/sqrt (ratio X (atShift n k)):ℝ):ℂ) *
    F (freq X n (atShift n k))

def profile (k : ℤ) (u : ℝ) := ((1/sqrt u:ℝ):ℂ)*F (-(k:ℝ)/u)
def g (k : ℤ) (u : ℝ) : ℝ := ‖profile k u‖^2

theorem g_cont (k : ℤ) : ContinuousOn (g k) (Set.Icc (1:ℝ) 2) := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : 0 < x := by linarith [hx.1]
  intro u hu
  have hp := h u hu
  unfold g profile
  apply ContinuousAt.continuousWithinAt
  have hq := F_cont
  fun_prop (disch := positivity)

theorem good_eventually {k : ℤ} (hk : k ≠ 0) {X n : ℕ} (hx : k.natAbs ≤ X)
    (hn : n ∈ targets X) : good X n k := by
  obtain ⟨h,h'⟩ := mem_Ioc.mp hn
  exact ⟨hk,mem_Icc.mpr (by unfold atShift;omega)⟩

theorem tile_shape {X n : ℕ} {k : ℤ} (_hx : 0 < X) (hk : good X n k) :
    tile X n k = (Λ (atShift n k):ℂ)*shape X n k := by
  simp only [tile,hk,ite_true,term,coeff,shape,ratio,Real.sqrt_div (Nat.cast_nonneg _)]
  push_cast
  rw [div_div_eq_mul_div]; ring

theorem cross_shape {X n : ℕ} {k : ℤ} (hx : 0 < X) (hk : good X n k) :
    cross X n k k = Λ (atShift n k)^2*‖shape X n k‖^2 := by
  rw [cross,tile_shape hx hk,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem ratio_mem {X n : ℕ} (hx : 0 < X) (hn : n ∈ targets X) :
    ratio X n ∈ Set.Icc (1:ℝ) 2 := scaled (by positivity) (target_bounds hn)

theorem freq_sandwich {X n : ℕ} {k : ℤ} (hx : 0 < X) (hn : n ∈ targets X)
    (hg : good X n k) :
    -(k:ℝ)/ratio X n ≤ freq X n (atShift n k) ∧
      freq X n (atShift n k) ≤ -(k:ℝ)/ratio X (atShift n k) := by
  let m := atShift n k
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem hn)).1
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.mp hg.2).1
  have he : (m:ℝ) = n+(k:ℝ) := by exact_mod_cast shift_eq (mem_Icc.mp hg.2).1
  change -(k:ℝ)/((n:ℝ)/X) ≤ (X:ℝ)*(log n-log m) ∧
    (X:ℝ)*(log n-log m) ≤ -(k:ℝ)/((m:ℝ)/X)
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),
    mul_right_comm (X:ℝ) _ ((m:ℝ)/X),mul_right_comm (X:ℝ) _ ((n:ℝ)/X),
    mul_div_cancel₀ _ (by positivity : (X:ℝ)≠0),mul_div_cancel₀ _ (by positivity : (X:ℝ)≠0)]
  constructor <;> linarith [log_pair_lower hn0 hm0,log_pair_lower hm0 hn0]

theorem shape_seq {k : ℤ} (hk : k ≠ 0) {X n : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (hn : ∀ j, n j ∈ targets (X j)) {u : ℝ} (hu : 0 < u)
    (h : Tendsto (fun j => ratio (X j) (n j)) atTop (𝓝 u)) :
    Tendsto (fun j => shape (X j) (n j) k) atTop (𝓝 (profile k u)) := by
  let m (j : ℕ) := atShift (n j) k
  have ht : Tendsto (fun j => (X j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hn' : Tendsto (fun j => (n j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (target_bounds (hn i)).1) ht
  have hh : ∀ᶠ j in atTop, 0 < X j ∧ good (X j) (n j) k := by
    filter_upwards [hX.eventually (eventually_gt_atTop k.natAbs)] with i hi
    exact ⟨by omega,good_eventually hk hi.le (hn i)⟩
  have hm : Tendsto (fun j => ratio (X j) (m j)) atTop (𝓝 u) := by
    have hv := h.add (ht.const_div_atTop (k:ℝ))
    rw [add_zero] at hv
    apply hv.congr'
    filter_upwards [hh] with i hi
    have he : (m i:ℝ) = n i+(k:ℝ) := by
      exact_mod_cast shift_eq (mem_Icc.mp hi.2.2).1
    rw [ratio,ratio,he,add_div]
  have hf : Tendsto (fun j => freq (X j) (n j) (m j)) atTop (𝓝 (-(k:ℝ)/u)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds.div h hu.ne') (tendsto_const_nhds.div hm hu.ne')
    · filter_upwards [hh] with j hj; exact (freq_sandwich hj.1 (hn j) hj.2).1
    · filter_upwards [hh] with j hj; exact (freq_sandwich hj.1 (hn j) hj.2).2
  have hw : Tendsto (fun j => wing (log (n j)) (log (m j))) atTop (𝓝 1) := by
    have hl := Real.continuous_exp.continuousAt.tendsto.comp ((hm.log hu.ne').sub (h.log hu.ne')).abs.neg
    have hv := (show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds).max (hl.sub (hn'.const_div_atTop 1))
    change Tendsto (fun j => max 0 (exp (-|log (ratio (X j) (m j))-
      log (ratio (X j) (n j))|) - 1/(n j:ℝ))) atTop
      (𝓝 (max 0 (exp (-|log u-log u|)-0))) at hv
    norm_num at hv
    apply hv.congr'
    filter_upwards [hh] with i hi
    have hn0 : 0 < (n i:ℝ) := by exact_mod_cast (mem_Icc.mp (low_mem (hn i))).1
    have hm0 : 0 < (m i:ℝ) := by exact_mod_cast (mem_Icc.mp hi.2.2).1
    have hx0 : (X i:ℝ) ≠ 0 := by exact_mod_cast hi.1.ne'
    rw [wing,ratio,ratio,Real.log_div hm0.ne' hx0,Real.log_div hn0.ne' hx0,
      sub_sub_sub_cancel_right,Real.exp_neg (log (n i)),Real.exp_log hn0]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hw.div hm.sqrt (Real.sqrt_pos.mpr hu).ne')).mul (F_cont.continuousAt.tendsto.comp hf)

theorem approx_uniform {k : ℤ} (hk : k ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      |‖shape X n k‖^2-g k (ratio X n)| ≤ ε := by
  rw [eventually_atTop]
  by_contra! h
  choose X hX n hn he' using h
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_id
  have hpos (j : ℕ) : 0 < X j := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hn j);omega
  obtain ⟨u,hu,φ,hφ,hs⟩ := isCompact_Icc.tendsto_subseq
    (fun i => ratio_mem (hpos i) (hn i))
  have hv := shape_seq (X:=X ∘ φ) (n:=n ∘ φ) hk (ht.comp hφ.tendsto_atTop)
    (fun i => hn (φ i)) (by linarith [hu.1] : 0 < u) hs
  have hg := (g_cont k u hu).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall
      (fun i => ratio_mem (hpos (φ i)) (hn (φ i)))⟩)
  have hw := ((hv.norm.pow 2).sub hg).abs
  rw [show ‖profile k u‖^2-g k u = 0 from sub_self _,abs_zero] at hw
  obtain ⟨j,hj⟩ := (hw.eventually (gt_mem_nhds he)).exists
  exact (he' (φ j)).not_ge hj.le

end
end MBar

namespace MBar
open MBarLog Real Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

def moment (X : ℕ) (f : ℕ → ℂ) :=
  (∑ n ∈ targets X, ‖f n‖^2)/den X
def diagLimit (k : ℤ) := ∫ u in (1:ℝ)..2, g k u
def blockLimit (p : ℤ × ℤ) := if p.1 = p.2 ∧ p.1 ≠ 0 then diagLimit p.1 else 0
def totalLimit := ∑' p : ℤ × ℤ, blockLimit p

theorem corr_diag {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun X : ℕ => corr X k k) atTop (𝓝 (diagLimit k)) := by
  have herr : Tendsto (fun X : ℕ => corr X k k - av X k (g k) 1 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [approx_uniform hk (show 0 < ε/4 by positivity),
      eventually_ge_atTop k.natAbs,eventually_ge_atTop (4:ℕ),
      (amt_limit k le_rfl (by norm_num : (1:ℝ) ≤ 2)).eventually
        (gt_mem_nhds (by norm_num : (2:ℝ)-1 < 2))] with X ha hx h4 hm
    rw [Real.dist_eq,sub_zero,corr,av,seg_ends,←sub_div,abs_div,abs_of_pos (den_pos h4)]
    apply lt_of_le_of_lt (b:=ε/4*amt X k 1 2)
    · rw [amt,seg_ends,←mul_div_assoc,mul_sum,←sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ (den_pos h4).le
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro n hn
      rw [cross_shape (by omega : 0<X) (good_eventually hk hx hn),
        ←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (ε/4)]
      exact mul_le_mul_of_nonneg_left (ha n hn) (sq_nonneg _)
    · nlinarith
  have hh := herr.add (av_limit k (g_cont k))
  rw [zero_add] at hh
  exact hh.congr (fun X => sub_add_cancel _ _)

theorem corr_limit (p : ℤ × ℤ) :
    Tendsto (fun X : ℕ => corr X p.1 p.2) atTop (𝓝 (blockLimit p)) := by
  rcases p with ⟨k,l⟩
  simp only [blockLimit]
  by_cases h : k = l
  · subst l
    by_cases hk : k = 0
    · subst k; simp [corr,cross,tile,good]
    · simpa [hk] using corr_diag hk
  · simpa [h] using corr_off h

theorem moment_eq (X : ℕ) :
    moment X (aSum X) = ∑' p : ℤ × ℤ, corr X p.1 p.2 := by
  let S := (offsets X) ×ˢ (offsets X)
  have hz (p : ℤ × ℤ) (hp : p ∉ S) : corr X p.1 p.2 = 0 := by
    unfold corr
    rw [sum_eq_zero,zero_div]
    intro n hn
    by_cases h : p.1 ∈ offsets X
    · have h2 : p.2 ∉ offsets X := fun hh => hp (mem_product.mpr ⟨h,hh⟩)
      simp [cross,tile_out hn h2]
    · simp [cross,tile_out hn h]
  have he (n : ℕ) (hn : n ∈ targets X) :
      ‖aSum X n‖^2 = ∑ p ∈ S, cross X n p.1 p.2 := by
    rw [aSum_offsets hn,sq_expand,sum_product]
    rfl
  rw [tsum_eq_sum hz,moment,sum_congr rfl he,sum_comm]
  simp only [corr,sum_div]

theorem block_majorant :
    Summable (fun p : ℤ × ℤ => (128:ℝ)*(q p.1*q p.2)) := qq_summable.mul_left _

theorem arithmetic_limit : Tendsto (fun X : ℕ => moment X (aSum X)) atTop (𝓝 totalLimit) := by
  simp_rw [moment_eq]
  apply tendsto_tsum_of_dominated_convergence block_majorant corr_limit
  filter_upwards [eventually_ge_atTop (4:ℕ)] with X hx p
  rw [Real.norm_eq_abs]
  exact corr_uniform hx _ _

theorem diag_nonneg (k : ℤ) : 0 ≤ diagLimit k :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)

theorem block_nn (p : ℤ × ℤ) : 0 ≤ blockLimit p := by
  unfold blockLimit
  split
  · exact diag_nonneg _
  · exact le_rfl

theorem one_lower : 1/8 ≤ diagLimit 1 := by
  have h1 : (1:ℝ)/8 = ∫ _ in (1:ℝ)..2, (1:ℝ)/8 := by
    rw [intervalIntegral.integral_const,smul_eq_mul];ring
  rw [h1]
  apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
    ((g_cont 1).intervalIntegrable_of_Icc (by norm_num))
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hh : |-((1:ℤ):ℝ)/u| ≤ 1 := by
    rw [abs_div,abs_neg,Int.cast_one,abs_one,abs_of_pos hu0,div_le_iff₀ hu0,one_mul]
    exact hu.1
  rw [g,profile,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    div_pow,Real.sq_sqrt hu0.le,one_pow]
  have hf := F_lower hh
  apply le_trans (b:=1/(2:ℝ)*(1/2)^2)
  · norm_num
  · gcongr
    exact hu.2

theorem total_pos : 0 < totalLimit := by
  have hsum : Summable blockLimit := by
    apply Summable.of_nonneg_of_le block_nn _ block_majorant
    intro p
    apply le_of_tendsto (corr_limit p)
    filter_upwards [eventually_ge_atTop (4:ℕ)] with X hX
    exact (le_abs_self _).trans (corr_uniform hX _ _)
  have hh := hsum.le_tsum (1,1) (fun p _ => block_nn p)
  apply lt_of_lt_of_le _ hh
  norm_num [blockLimit]
  linarith [one_lower]

end
end MBar

namespace MBar
open MBarLog Real Finset Filter Topology
noncomputable section

theorem moment_error {r K : ℝ} (hr : 0 < r) {X : ℕ} (hx : 4 ≤ X)
    {f : ℕ → ℂ} (hf : ∀ n ∈ targets X, ‖f n-aSum X n‖ ≤ K) :
    |moment X f-moment X (aSum X)| ≤
      r*moment X (aSum X)+(1+1/r)*K^2/log X := by
  have hp := den_pos hx
  have he : (targets X).card = X := by rw [targets,Nat.card_Ioc];omega
  have h1 (n : ℕ) (hn : n ∈ targets X) :
      |‖f n‖^2-‖aSum X n‖^2| ≤ r*‖aSum X n‖^2+(1+1/r)*K^2 := by
    have hh := energy_step (-(aSum X n)) (f n) hr
    rw [norm_neg,neg_add_eq_sub] at hh
    exact hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2)
        (by positivity)))
  unfold moment
  rw [←sub_div,abs_div,abs_of_pos hp,←sum_sub_distrib]
  apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum h1)) hp.le).trans_eq
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,he,add_div,mul_div_assoc]
  refine congrArg (fun y:ℝ => r*((∑ n ∈ targets X, ‖aSum X n‖^2)/den X)+y) ?_
  unfold den
  have hX : 0 < (X:ℝ) := by positivity
  field_simp

theorem normalized_limit (rh : RiemannHypothesis) :
    Tendsto (fun X => moment X (normalized rh X)) atTop (𝓝 totalLimit) := by
  obtain ⟨K,hK,h⟩ := residual_close rh
  rw [Metric.tendsto_nhds]
  intro ε he
  let r := ε/(4*totalLimit)
  have hp := total_pos
  have hr : 0 < r := by unfold r;positivity
  have ht : Tendsto (fun X:ℕ => (1+1/r)*K^2/log X) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have ha := (arithmetic_limit.const_mul r).add ht
  have hε : r*totalLimit+0 < ε/2 := by unfold r;field_simp;linarith
  filter_upwards [h,eventually_ge_atTop (4:ℕ),ha.eventually (gt_mem_nhds hε),
    Metric.tendsto_nhds.mp arithmetic_limit (ε/2) (by positivity)] with X hf hx h1 h2
  rw [Real.dist_eq] at h2 ⊢
  apply (abs_sub_le _ (moment X (aSum X)) _).trans_lt
  linarith [moment_error hr hx hf]

def lim := totalLimit/(2*π)^2
def score (rh : RiemannHypothesis) (X : ℕ) :=
  (∑ n ∈ targets X, ‖remTerm rh X n‖^2)/((X:ℝ)^2*log X)

theorem lim_pos : 0 < lim := by unfold lim;exact div_pos total_pos (by positivity)

theorem score_limit (rh : RiemannHypothesis) : Tendsto (score rh) atTop (𝓝 lim) := by
  apply ((normalized_limit rh).div_const ((2*π)^2)).congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with X hx
  have hx0 : 0 < (X:ℝ) := by positivity
  have he (n : ℕ) : ‖normalized rh X n‖^2 = ((2*π)^2/(X:ℝ))*‖remTerm rh X n‖^2 := by
    rw [normalized,norm_div,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,div_pow,mul_pow,sq_abs,sq_abs,Real.sq_sqrt hx0.le]
    ring
  simp only [moment,score,he,←mul_sum,den]
  field_simp

end
end MBar
