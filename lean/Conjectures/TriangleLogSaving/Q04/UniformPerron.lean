import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerron
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaTranslatedPartialFractions
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
namespace CutAvg
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def abscissa (N : ℕ) := 1 + 1/Real.log N

def midway (x : ℕ) : ℝ := (∑ k ∈ Icc 1 x, Λ k) - Λ x/2

def vertical (N x : ℕ) : ℂ :=
  AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral (fun n => (Λ n:ℂ))
    (x:ℝ) (abscissa N) ((N:ℝ))

def budget (N : ℕ) := (Real.log N)^2

end
end CutAvg

namespace CutAvg
open MeasureTheory
open AnalyticNumberTheory.RiemannZeta
noncomputable section

def point (y : ℝ) : ℂ := 1/2+Complex.I*y

def ord (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (point y)

def L (c t : ℝ) : ℂ := (c:ℂ)+(t:ℂ)*Complex.I

def H (x c t : ℝ) : ℂ := (x:ℂ)^(L c t) / L c t

def J (x c T : ℝ) (w : ℂ) : ℂ :=
  (1/(2*Real.pi:ℂ)) * ∫ t in (-T)..T, (x:ℂ)^(L c t)/(L c t - w)

def K (x c T : ℝ) (w : ℂ) := J x c T w / w

def cut (x T : ℝ) (w : ℂ) : ℂ :=
  if |w.im| ≤ T then (x:ℂ)^w/w else 0

def spec (x : ℝ) (Γ : Finset ℝ) :=
  ∑ y ∈ Γ, (ord y:ℂ)*(x:ℂ)^(point y)/point y

def errWeight (T y : ℝ) := 1/((1+abs y)*(1+abs (T - abs y)))

theorem logN {N : ℕ} (hN : 4 ≤ N) : 1 ≤ Real.log N :=
  (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ N by omega)))

theorem logx {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x :=
  (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) hx)

theorem abs_pos {N : ℕ} (hN : 4 ≤ N) : 1 < abscissa N := by
  have hh := logN hN
  unfold abscissa
  exact lt_add_of_pos_right _ (by positivity)

theorem power_le {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    (x:ℝ)^abscissa N ≤ 3*N := by
  have h₀ : (0:ℝ) < x := by positivity
  have h₁ : (0:ℝ) < N := by positivity
  have hh : 0 < Real.log N := zero_lt_one.trans_le (logN hN)
  have hl : Real.log x ≤ Real.log N := Real.log_le_log h₀ (by exact_mod_cast hxN)
  have hx' : Real.log x * (1 / Real.log N) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_one hh]
    exact hl
  rw [abscissa, Real.rpow_add h₀,Real.rpow_one,Real.rpow_def_of_pos h₀]
  rw [mul_comm]
  exact mul_le_mul ((Real.exp_le_exp.mpr hx').trans Real.exp_one_lt_three.le)
    (by exact_mod_cast hxN) h₀.le (by norm_num)

@[simp] theorem L_re (c t : ℝ) : (L c t).re = c := by simp [L,Complex.mul_re]
@[simp] theorem L_im (c t : ℝ) : (L c t).im = t := by simp [L,Complex.mul_im]
theorem L_nonzero {c : ℝ} (hc : 0 < c) (t : ℝ) : L c t ≠ 0 :=
  fun h => hc.ne' (by rw [←L_re c t,h,Complex.zero_re])

theorem L_lower (c : ℝ) (t : ℝ) : c ≤ ‖L c t‖ :=
  (le_abs_self c).trans (by simpa only [L_re] using Complex.abs_re_le_norm (L c t))

theorem norm_cpower {x : ℝ} (hx : 0 < x) (c t : ℝ) : ‖(x:ℂ)^L c t‖ = x^c := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,L_re]

theorem power_cont {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Continuous (fun t => (x:ℂ)^L c t) := by
  simp only [L,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
  fun_prop

theorem H_cont {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : Continuous (H x c) :=
  (power_cont hx c).div (show Continuous (L c) by unfold L; fun_prop) (L_nonzero hc)

theorem strip_re {w : ℂ} (rh : RiemannHypothesis) (hw : w ∈ CriticalStripZeros) :
    w.re = 1/2 := riemannHypothesisProp_iff_criticalStripZeros.mp
      (riemannHypothesisProp_iff_mathlib.mpr rh) w hw

end
end CutAvg

namespace CutAvg
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def z (n : ℕ) := Λ n - 1

def S (N : ℕ) := ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b

def row (N a b : ℕ) := if a+b ≤ N then z a*z b else 0

theorem row_symm (N a b : ℕ) : row N a b = row N b a := by
  rw [row,row,Nat.add_comm,mul_comm]

theorem row_sum (N a : ℕ) : (∑ b ∈ Icc 1 N, row N a b) =
    ∑ b ∈ Icc 1 (N-a), z a*z b := by
  unfold row
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  simp only [mem_filter,mem_Icc]
  omega

theorem z_mass (x : ℕ) :
    (∑ n ∈ Icc 1 x, z n) = midway x - x + Λ x/2 := by
  unfold z midway
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  ring

end
end CutAvg

namespace CutAvg
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def e (u : ℝ) := Complex.exp (Complex.I*u)

theorem point_pow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (x:ℂ)^point y = (Real.sqrt x:ℂ)*e (y*Real.log x) := by
  rw [point,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hx.le,e]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (Complex.I*y),
    ←Complex.ofReal_log hx.le]
  congr 2
  ring

end
end CutAvg

namespace CutAvg
open Finset MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem log_ge_one {N : ℕ} (hN : 4≤N) : 1≤Real.log (N:ℝ) := by
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤N by exact_mod_cast hN)
  rw [Real.log_four_eq] at h₂
  linarith

theorem log_pos_N {N : ℕ} (hN : 4≤N) : 0<Real.log (N:ℝ) :=
  zero_lt_one.trans_le (log_ge_one hN)

theorem c_gt_one {N : ℕ} (hN : 4≤N) : 1<abscissa N :=
  lt_add_of_pos_right _ (one_div_pos.mpr (log_pos_N hN))

theorem c_le_two {N : ℕ} (hN : 4≤N) : abscissa N≤2 := by
  have h : 1 / Real.log N ≤ (1:ℝ) := (div_le_iff₀ (log_pos_N hN)).mpr (by simpa only [one_mul] using log_ge_one hN)
  unfold abscissa
  linarith

theorem rpow_tsum_le {d : ℝ} (hd : 0<d) :
    (∑' k : ℕ, (k:ℝ)^(-1-d)) ≤ 1+d⁻¹ := by
  let s : ℝ := -1-d
  have hs : s<(-1:ℝ) := by dsimp [s];linarith
  have hsu : Summable (fun k : ℕ => (k:ℝ)^s) := Real.summable_nat_rpow.mpr hs
  have hanti : AntitoneOn (fun x : ℝ => x^s) (Ici (1:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have ht := hanti.tsum_comp_add_le_integral (N:=1)
    (integrableOn_Ioi_rpow_of_lt hs zero_lt_one) (fun _ hx => Real.rpow_nonneg (zero_lt_one.trans hx).le _)
  have hi : (∫ x in Ioi (1:ℝ), x^s) = d⁻¹ := by
    rw [integral_Ioi_rpow_of_lt hs zero_lt_one,Real.one_rpow]
    dsimp [s]
    rw [show -1-d+1 = -d by ring,div_neg]
    ring
  change (∑' k : ℕ, ((k+2:ℕ):ℝ)^s) ≤ (∫ x in Ioi (1:ℝ), x^s) at ht
  rw [hi] at ht
  have hs0 : (0:ℝ)^s=0 := Real.zero_rpow (by linarith)
  have ha := hsu.sum_add_tsum_nat_add 2
  rw [sum_range_succ,sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,
    zero_add,hs0,Real.one_rpow,zero_add] at ha
  change (∑' k : ℕ, (k:ℝ)^s) ≤ _
  rw [←ha]
  exact add_le_add le_rfl ht

theorem term_summable {N : ℕ} (hN : 4≤N) :
    LSeriesSummable (fun n : ℕ => (Λ n:ℂ)) (abscissa N:ℂ) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa only [Complex.ofReal_re] using c_gt_one hN)

theorem tail_mass {N : ℕ} (hN : 4≤N) :
    (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n:ℂ)) (abscissa N:ℂ) n‖) ≤ 6*(Real.log N)^2 := by
  let d := 1/(2*Real.log N)
  have hd : 0<d := by dsimp [d];positivity [log_pos_N hN]
  have hL : 0<Real.log N := log_pos_N hN
  have hdInv : d⁻¹ = 2*Real.log N := by dsimp only [d]; rw [one_div,inv_inv]
  have hc : abscissa N = d+(1+d) := by unfold abscissa d; ring
  have hsu : Summable (fun n : ℕ => (n:ℝ)^(-1-d)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hb : ∀ n : ℕ, ‖LSeries.term (fun k => (Λ k:ℂ)) (abscissa N:ℂ) n‖ ≤
      d⁻¹ * (n:ℝ)^(-1-d) := by
    intro n
    by_cases hn : n=0
    · rw [hn,LSeries.term_zero,norm_zero]
      positivity
    have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnR d)
    rw [Real.log_rpow hnR] at hlog
    have hΛ : Λ n ≤ (n:ℝ)^d/d := (le_div_iff₀ hd).mpr (by
      have ht := mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log (n:=n)) hd.le
      nlinarith only [hlog,ht])
    rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.ofReal_re]
    refine (div_le_div_of_nonneg_right hΛ (by positivity)).trans_eq ?_
    rw [hc,Real.rpow_add hnR,show -1-d=-(1+d) by ring,Real.rpow_neg hnR.le]
    field_simp
  have ht := (term_summable hN).norm.tsum_le_tsum hb (hsu.mul_left d⁻¹)
  rw [tsum_mul_left] at ht
  have hu := mul_le_mul_of_nonneg_left (rpow_tsum_le hd) (inv_nonneg.mpr hd.le)
  refine (ht.trans hu).trans ?_
  rw [hdInv]
  nlinarith only [mul_le_mul_of_nonneg_right (log_ge_one hN) hL.le]

theorem c_power_le {N x : ℕ} (hN : 4≤N) (hx : x≤N) :
    (x:ℝ)^(abscissa N) ≤ 3*(N:ℝ) := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hxR : (x:ℝ) ≤ N := by exact_mod_cast hx
  refine (Real.rpow_le_rpow (by positivity) hxR (show 0≤abscissa N by
    linarith [c_gt_one hN])).trans ?_
  rw [abscissa,Real.rpow_add hNp,Real.rpow_one,Real.rpow_def_of_pos hNp]
  have he : Real.log N * (1/Real.log N)=1 := by field_simp [ne_of_gt (log_pos_N hN)]
  rw [he]
  calc
    _ ≤ (N:ℝ)*3 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hNp.le
    _ = _ := mul_comm _ _

theorem log_two_half : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]

theorem off_bound {N x : ℕ} (hN : 4≤N) (hx : x≤N) :
    ((x:ℝ)^(abscissa N)/(Real.pi*(N:ℝ)*Real.log 2)) *
      (∑' n : ℕ, ‖LSeries.term (fun k => (Λ k:ℂ)) (abscissa N:ℂ) n‖) ≤ 36*budget N := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hden : 0<Real.pi*(N:ℝ)*Real.log 2 := by positivity
  have hf : (x:ℝ)^(abscissa N)/(Real.pi*(N:ℝ)*Real.log 2) ≤ 6 := by
    rw [div_le_iff₀ hden]
    have hM := c_power_le hN hx
    have hP : 1≤Real.pi := by linarith [Real.pi_gt_three]
    have hPL : (1/2:ℝ) ≤ Real.pi*Real.log 2 := by
      nlinarith only [mul_le_mul hP log_two_half (show (0:ℝ)≤1/2 by norm_num) Real.pi_pos.le]
    have hD := mul_le_mul_of_nonneg_right hPL hNp.le
    nlinarith only [hM,hD]
  have ht := mul_le_mul hf (tail_mass hN) (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
  refine ht.trans_eq ?_
  unfold budget
  ring

end
end CutAvg

namespace CutAvg
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem log_twice_le {N : ℕ} (hN : 4≤N) : Real.log (2*(N:ℝ)) ≤ 2*Real.log N := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤N by
    exact_mod_cast (show 2≤N by omega))
  rw [Real.log_mul (by norm_num) hNp.ne']
  linarith

theorem log_ratio_lower {x y : ℝ} (hx : 0<x) (hy : 0<y) (hyx : y≤2*x) :
    |x-y|/(2*x) ≤ |Real.log (x/y)| := by
  by_cases h : x≤y
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (Real.log_nonpos (div_nonneg hx.le hy.le) ((div_le_one hy).mpr h))]
    have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have he : x/y-1= -((y-x)/y) := by field_simp;ring
    rw [he] at ht
    rw [show -(x-y)=y-x by ring]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hy hyx).trans (by linarith)
  · have h' : y≤x := (lt_of_not_ge h).le
    rw [abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa only [one_mul] using h')))]
    have ht := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have he : y/x-1=(y-x)/x := by field_simp
    have hlog : Real.log (y/x) = -Real.log (x/y) := by rw [Real.log_div hy.ne' hx.ne',Real.log_div hx.ne' hy.ne'];ring
    rw [he,hlog] at ht
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h') hx (by linarith)).trans ?_
    rw [←neg_sub,neg_div]
    linarith

def separation (x n : ℕ) : ℕ := ((x:ℤ)-n).natAbs

theorem separation_cast (x n : ℕ) : (separation x n:ℝ)=|(x:ℝ)-n| := by
  unfold separation
  rw [←Int.cast_natCast,←Int.abs_eq_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem separation_pos {x n : ℕ} (h : n≠x) : 0<separation x n := by
  apply Int.natAbs_pos.mpr
  intro hh
  exact h (by omega)

theorem separation_le {x N n : ℕ} (hx : x≤N) (hn : n≤2*x) : separation x n≤2*N := by
  have h₁ : (x:ℝ)≤N := by exact_mod_cast hx
  have h₂ : (n:ℝ)≤2*(x:ℝ) := by exact_mod_cast hn
  have h₃ : 0≤(n:ℝ) := by positivity
  have h₄ : 0≤(x:ℝ) := by positivity
  have hh : (separation x n:ℝ)≤2*(N:ℝ) := by
    rw [separation_cast]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast hh

theorem distance_map_inj (x : ℕ) :
    Function.Injective (fun n : ℕ => (separation x n, (decide (n≤x):Bool))) := by
  intro n m h
  have he := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  rcases Int.natAbs_eq_natAbs_iff.mp he with hd|hd
  · omega
  · by_cases hn : n≤x <;> by_cases hm : m≤x <;> simp [hn,hm] at hs <;> omega

theorem shifted_harmonic {N x : ℕ} (hN : 4≤N) (hx : x≤N) :
    (∑ n ∈ (Icc 1 (2*x)).filter (fun n => n≠x), (separation x n:ℝ)⁻¹) ≤ 6*Real.log N := by
  let g : ℕ × Bool → ℝ := fun q => (q.1:ℝ)⁻¹
  let T := Icc 1 (2*N) ×ˢ (univ : Finset Bool)
  let S := (Icc 1 (2*x)).filter (fun n => n≠x)
  let f : ℕ → ℕ×Bool := fun n => (separation x n,decide (n≤x))
  have hi : (∑ n ∈ S, (separation x n:ℝ)⁻¹) ≤ ∑ q ∈ T, g q := by
    refine sum_le_sum_of_injOn f (distance_map_inj x).injOn ?_ (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
    intro q hq
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨separation_pos hb,separation_le hx (mem_Icc.mp ha).2⟩,mem_univ _⟩
  refine hi.trans ?_
  have he : (∑ q ∈ T, g q) = 2 * ∑ k ∈ Icc (1:ℕ) (2*N), (k:ℝ)⁻¹ := by
    simp only [T,g,sum_product,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    rw [←mul_sum]
  rw [he]
  have hH := harmonic_le_one_add_log (2*N)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] at hH
  linarith [log_ge_one hN,log_twice_le hN]

def bandTerm (N x n : ℕ) : ℝ :=
  if (x:ℝ)/2≤(n:ℝ) ∧ (n:ℝ)≠x then
    ‖(Λ n:ℂ)‖ * (((x:ℝ)/n)^(abscissa N)/(Real.pi*(N:ℝ)*|Real.log ((x:ℝ)/n)|))
  else 0

theorem band_term_le {N x n : ℕ} (hN : 4≤N) (hx : 2≤x) (hxN : x≤N)
    (hn : n∈Icc 1 (2*x)) (hnx : n≠x) : bandTerm N x n ≤
      (16*Real.log N) * (separation x n:ℝ)⁻¹ := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hx' : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hn2 : (n:ℝ)≤2*(x:ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
  have hnx' : (n:ℝ)≠(x:ℝ) := by exact_mod_cast hnx
  have hxN' : (x:ℝ)≤N := by exact_mod_cast hxN
  have hL := log_pos_N hN
  have hΛ : ‖(Λ n:ℂ)‖ ≤ 2*Real.log N := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log hn' (hn2.trans (by linarith))).trans (log_twice_le hN))
  have hsep : 0<(separation x n:ℝ) := by exact_mod_cast (separation_pos hnx)
  unfold bandTerm
  split_ifs with h
  · have hr : (x:ℝ)/n≤2 := (div_le_iff₀ hn').mpr (by linarith [h.1])
    have hpow : ((x:ℝ)/n)^(abscissa N) ≤ 4 := by
      refine (Real.rpow_le_rpow (by positivity) hr (show 0≤abscissa N by linarith [c_gt_one hN])).trans ?_
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (c_le_two hN)
      exact h.trans_eq (by rw [Real.rpow_two];norm_num)
    let B := |Real.log ((x:ℝ)/n)|
    have hb : (separation x n:ℝ)/(2*(x:ℝ)) ≤ B := by
      rw [separation_cast]
      exact log_ratio_lower hx' hn' hn2
    have hb0 : 0<B := (div_pos hsep (by positivity)).trans_le hb
    have hP : 1≤Real.pi := by linarith [Real.pi_gt_three]
    have hbd : ((x:ℝ)/n)^(abscissa N)/(Real.pi*(N:ℝ)*B) ≤ 8/(separation x n:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h₁ : (separation x n:ℝ)≤2*(N:ℝ)*B := by
        have h' := (div_le_iff₀ (show 0<2*(x:ℝ) by positivity)).mp hb
        have h'' := mul_le_mul_of_nonneg_right hxN' hb0.le
        nlinarith only [h',h'']
      have h₂ : (separation x n:ℝ) ≤ 2*(Real.pi*(N:ℝ)*B) := by
        have h₁' := h₁
        have hπ' := mul_le_mul_of_nonneg_right hP (show 0≤(N:ℝ)*B by positivity)
        nlinarith only [h₁',hπ']
      have h₃ := mul_le_mul_of_nonneg_right hpow
        (show 0≤(separation x n:ℝ) by positivity)
      nlinarith only [h₂,h₃]
    change ‖(Λ n:ℂ)‖ * (((x:ℝ)/n)^(abscissa N)/(Real.pi*(N:ℝ)*B)) ≤ _
    refine (mul_le_mul hΛ hbd (by positivity) (by positivity)).trans_eq ?_
    field_simp ; ring
  · positivity

theorem band_bound {N x : ℕ} (hN : 4≤N) (hx : 2≤x) (hxN : x≤N) :
    (∑ n ∈ Icc 1 (2*x), bandTerm N x n) ≤ 96*budget N := by
  have hL := log_pos_N hN
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*x), if n≠x then (16*Real.log N) * (separation x n:ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases he : n=x
      · subst n
        simp [bandTerm]
      · rw [ite_eq_left he]
        exact band_term_le hN hx hxN hn he
    _ = (16*Real.log N)*∑ n ∈ (Icc 1 (2*x)).filter (fun n => n≠x), (separation x n:ℝ)⁻¹ := by
      rw [←sum_filter, mul_sum]
    _ ≤ (16*Real.log N)*(6*Real.log N) :=
      mul_le_mul_of_nonneg_left (shifted_harmonic hN hxN) (by positivity)
    _ = _ := by unfold budget; ring

end
end CutAvg

namespace CutAvg
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem midpoint_sum {x : ℕ} (hx : 1≤x) :
    (∑ n ∈ Icc 1 x, if (n:ℝ)=(x:ℝ) then (1/2:ℂ)*(Λ n:ℂ) else (Λ n:ℂ)) =
      (midway x:ℂ) := by
  have he (n : ℕ) : (if (n:ℝ)=(x:ℝ) then (1/2:ℂ)*(Λ n:ℂ) else (Λ n:ℂ)) =
      (Λ n:ℂ) - if n=x then (Λ n:ℂ)/2 else 0 := by
    by_cases hn : n=x
    · subst n
      simp only [ite_true]
      ring
    · have hn' : (n:ℝ)≠(x:ℝ) := by exact_mod_cast hn
      simp only [ite_eq_right hn',ite_eq_right hn,sub_zero]
  simp_rw [he]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_Icc.mpr ⟨hx,le_rfl⟩)]
  simp [midway]

theorem hit_bound {N x : ℕ} (hN : 4≤N) (hx : 2≤x) (hxN : x≤N) :
    (∑ n ∈ Icc 1 (2*x), if (n:ℝ)=(x:ℝ) then
        ‖(Λ n:ℂ)‖ * (abscissa N/(Real.pi*(N:ℝ))) else 0) ≤ 2*budget N := by
  have hM : x∈Icc 1 (2*x) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hx' : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hL := log_pos_N hN
  have hP : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have hterm : abscissa N/(Real.pi*(N:ℝ)) ≤ 2/(N:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right (c_le_two hN) hN'.le
    have h₂ := mul_le_mul_of_nonneg_right hP hN'.le
    nlinarith only [h₁,h₂]
  have hΛ : ‖(Λ x:ℂ)‖ ≤ Real.log N := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hx' (by exact_mod_cast hxN))
  simp only [Nat.cast_inj,sum_ite_eq',ite_eq_left hM]
  refine (mul_le_mul hΛ hterm (by positivity [c_gt_one hN]) hL.le).trans ?_
  calc
    _ = (2*Real.log N)/(N:ℝ) := by ring
    _ ≤ 2*Real.log N := div_le_self (by positivity) hN₁
    _ ≤ _ := by
      unfold budget
      nlinarith [mul_le_mul_of_nonneg_right (log_ge_one hN) hL.le]

theorem perron : ∃ C : ℝ, 0 < C ∧ ∀ N x : ℕ, 4 ≤ N → 2 ≤ x → x ≤ N →
    ‖vertical N x - (midway x:ℂ)‖ ≤ C*budget N := by
  refine ⟨134,by norm_num,?_⟩
  intro N x hN hx hxN
  have hx' : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hP := AnalyticNumberTheory.DirichletSeries.perron_truncated_sum_with_half
    hx' (show 0<abscissa N by linarith [c_gt_one hN]) hN' (term_summable hN)
  have hX : ⌊(x:ℝ)⌋₊=x := Nat.floor_natCast x
  have hX2 : ⌊2*(x:ℝ)⌋₊=2*x := by exact_mod_cast Nat.floor_natCast (2*x)
  dsimp only at hP
  rw [hX,hX2,midpoint_sum (by omega : 1≤x)] at hP
  apply hP.trans
  change ((x:ℝ)^(abscissa N)/(Real.pi*(N:ℝ)*Real.log 2)) *
      (∑' n : ℕ, ‖LSeries.term (fun k => (Λ k:ℂ)) (abscissa N:ℂ) n‖) +
      (∑ n ∈ Icc 1 (2*x), bandTerm N x n) +
      (∑ n ∈ Icc 1 (2*x), if (n:ℝ)=(x:ℝ) then
        ‖(Λ n:ℂ)‖ * (abscissa N/(Real.pi*(N:ℝ))) else 0) ≤ _
  linarith only [off_bound hN hxN,band_bound hN hx hxN,hit_bound hN hx hxN]

end
end CutAvg

namespace CutAvg
open Finset
noncomputable section

def massWeight (T : ℕ) (k : ℕ) : ℝ := Real.log ((k:ℝ)+2)*errWeight (T:ℝ) (k:ℝ)

theorem massWeight_nonneg (T k : ℕ) : 0≤massWeight T k := by
  unfold massWeight errWeight
  exact mul_nonneg (Real.log_nonneg (by linarith [show (0:ℝ)≤k by positivity])) (by positivity)

theorem log_small_height {N : ℕ} (hN : 4≤N) {v : ℝ} (hv : 0<v)
    (hvN : v≤4*(N:ℝ)) : Real.log v≤4*Real.log N := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlog := Real.log_le_log hv hvN
  rw [Real.log_mul (by norm_num) hNp.ne',Real.log_four_eq] at hlog
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤N by
    exact_mod_cast (show 2≤N by omega))
  linarith [logN hN]

theorem errWeight_split {T k : ℕ} (hT : 0<T) :
    errWeight (T:ℝ) (k:ℝ) ≤
      ((1+(k:ℝ))⁻¹+(1+|(T:ℝ)-k|)⁻¹)/(T:ℝ) := by
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  let A : ℝ := 1+(k:ℝ)
  let B : ℝ := 1+|(T:ℝ)-k|
  have ha : 0<A := by dsimp [A];positivity
  have hb : 0<B := by dsimp [B];positivity
  have he : (T:ℝ)≤A+B := by dsimp [A,B];linarith [le_abs_self ((T:ℝ)-k)]
  unfold errWeight
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤k)]
  change 1/(A*B) ≤ (A⁻¹+B⁻¹)/(T:ℝ)
  have hsum : A⁻¹+B⁻¹=(A+B)/(A*B) := by field_simp;ring
  rw [hsum,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right he (mul_nonneg ha.le hb.le)]

def recH (m : ℕ) : ℝ := ∑ k ∈ range (m+1), (1+(k:ℝ))⁻¹

theorem recH_le (m : ℕ) : recH m ≤ 1+Real.log ((m:ℝ)+1) := by
  have h := harmonic_le_one_add_log (m+1)
  simpa only [recH,harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,
    Nat.cast_one,add_comm] using h

theorem harmonic_shift (T : ℕ) :
    (∑ k ∈ range (2*T+1), (1+|(T:ℝ)-k|)⁻¹) ≤ 2*recH T := by
  let g : ℕ → ℝ := fun k => (1+|(T:ℝ)-k|)⁻¹
  change (∑ k ∈ range (2*T+1), g k) ≤ _
  have hL : (∑ k ∈ range (T+1), g k) = recH T := by
    rw [←sum_range_reflect]
    unfold recH
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    change (1+|(T:ℝ)-((T+1-1-k:ℕ):ℝ)|)⁻¹ = _
    rw [Nat.add_sub_cancel,Nat.cast_sub (by omega : k≤T),sub_sub_cancel,
      abs_of_nonneg (by positivity : (0:ℝ)≤k)]
  have hR : (∑ k ∈ range T, g (T+1+k)) ≤ recH T := by
    unfold recH
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity))
    intro k hk
    dsimp only [g]
    push_cast
    rw [abs_of_nonpos (by linarith : (T:ℝ)-((T:ℝ)+1+k)≤0),inv_eq_one_div,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [show 2*T+1=(T+1)+T by omega,sum_range_add,hL]
  linarith only [hR]

theorem harmonic_near {N : ℕ} (hN : 4≤N) :
    (∑ k ∈ range (2*N+1), massWeight (N) k) ≤ 60*(Real.log N)^2/(N:ℝ) := by
  let T := N
  let R := Real.log N
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hT : 0<T := by dsimp only [T]; positivity
  have hTR : 0<(T:ℝ) := by exact_mod_cast hT
  have hR : 1≤R := logN hN
  have hTL : 4≤(T:ℝ) := by dsimp only [T]; exact_mod_cast hN
  have hLog {k : ℕ} (hk : k≤2*T+1) : Real.log ((k:ℝ)+2)≤4*R := by
    apply log_small_height hN (by positivity)
    have hk' : (k:ℝ)≤2*(T:ℝ)+1 := by exact_mod_cast hk
    change (k:ℝ)+2 ≤ 4*(T:ℝ)
    linarith
  have hRec1 : recH (2*T)≤5*R := by
    have hlog := hLog (k:=2*T-1) (by omega)
    rw [Nat.cast_sub (by omega : 1≤2*T),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hlog
    have h := recH_le (2*T)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    rw [show 2*(T:ℝ)-1+2=2*(T:ℝ)+1 by ring] at hlog
    linarith only [h,hlog,hR]
  have hRec2 : recH T≤5*R := by
    refine (sum_le_sum_of_subset_of_nonneg (s:=range (T+1)) (t:=range (2*T+1))
      (f:=fun k : ℕ => (1+(k:ℝ))⁻¹) (range_mono (by omega)) (fun _ _ _ => by positivity)).trans hRec1
  have hp : (∑ k ∈ range (2*T+1), massWeight T k) ≤
      (4*R/(T:ℝ)) * ∑ k ∈ range (2*T+1), ((1+(k:ℝ))⁻¹+(1+|(T:ℝ)-k|)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hl := hLog ((mem_range.mp hk).le.trans (by omega : 2*T+1≤2*T+1))
    have hb := errWeight_split (k:=k) hT
    unfold massWeight
    refine (mul_le_mul hl hb (by unfold errWeight; positivity) (by linarith)).trans_eq ?_
    ring
  have hs : (∑ k ∈ range (2*T+1), ((1+(k:ℝ))⁻¹+(1+|(T:ℝ)-k|)⁻¹)) ≤ 15*R := by
    rw [sum_add_distrib]
    exact (add_le_add hRec1 ((harmonic_shift T).trans
      (mul_le_mul_of_nonneg_left hRec2 (by norm_num)))).trans_eq (by ring)
  have he := hp.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0≤4*R/(T:ℝ)))
  exact he.trans_eq (by dsimp only [R,T];ring)

def taper (k : ℕ) : ℝ := (1+Real.log ((k:ℝ)+2))/((k:ℝ)+1)

theorem taper_nonneg (k : ℕ) : 0≤taper k := by
  unfold taper
  exact div_nonneg (by linarith [Real.log_nonneg (show (1:ℝ)≤(k:ℝ)+2 by linarith [show (0:ℝ)≤k by positivity])]) (by positivity)

theorem taper_diff (k : ℕ) :
    Real.log ((k:ℝ)+2)/(2*((k:ℝ)+1)^2) ≤ taper k-taper (k+1) := by
  let x := (k:ℝ)
  have hx : 0≤x := by dsimp [x];positivity
  have hlog : Real.log (x+3) ≤ Real.log (x+2)+1/(x+2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0<x+3) (by linarith : 0<x+2))
    rw [Real.log_div (by linarith : x+3≠0) (by linarith : x+2≠0)] at h
    rw [show (x+3)/(x+2)-1=1/(x+2) by field_simp;ring] at h
    linarith
  have hlow : Real.log (x+2) / ((x+1)*(x+2)) ≤ taper k-taper (k+1) := by
    unfold taper
    push_cast
    change Real.log (x+2)/((x+1)*(x+2)) ≤
      (1+Real.log (x+2))/(x+1)-(1+Real.log (x+1+2))/(x+1+1)
    rw [show x+1+2=x+3 by ring,show x+1+1=x+2 by ring]
    have hp₁ : 0<x+1 := by linarith
    have hp₂ : 0<x+2 := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hlog hp₁.le
    have h₂ : (x+1)*(1/(x+2)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hp₂).mpr (by linarith)
    rw [mul_add] at h₁
    have h₃ : (x+1)*Real.log (x+3) ≤ (x+1)*Real.log (x+2)+1 :=
      h₁.trans (add_le_add le_rfl h₂)
    field_simp
    nlinarith only [h₃]
  apply (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity : 0<(x+1)*(x+2)) ?_).trans hlow
  nlinarith only [hx,sq_nonneg x]

theorem taper_decreasing (k : ℕ) : 0≤taper k-taper (k+1) :=
  (div_nonneg (Real.log_nonneg (by linarith [show (0:ℝ)≤k by positivity] : (1:ℝ)≤(k:ℝ)+2)) (by positivity)).trans (taper_diff k)

theorem tail_comparison {T k : ℕ} (hk : 2*T<k) :
    massWeight T k ≤ 4*(taper k-taper (k+1)) := by
  have hkR : 2*(T:ℝ)<k := by exact_mod_cast hk
  have hk0 : 0≤(k:ℝ) := by positivity
  have hlog : 0≤Real.log ((k:ℝ)+2) := Real.log_nonneg (by linarith)
  have hden : (((k:ℝ)+1)^2)/2 ≤ (1+(k:ℝ))*(1+|(T:ℝ)-k|) := by
    rw [abs_of_nonpos (by linarith)]
    have ht := mul_le_mul_of_nonneg_left
      (show ((k:ℝ)+1)/2 ≤ 1-((T:ℝ)-k) by linarith) (by positivity : 0≤1+(k:ℝ))
    nlinarith only [ht]
  have hle : errWeight (T:ℝ) (k:ℝ) ≤ 2/((k:ℝ)+1)^2 := by
    unfold errWeight
    rw [abs_of_nonneg hk0,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hden]
  refine (mul_le_mul_of_nonneg_left hle hlog).trans ?_
  have h := mul_le_mul_of_nonneg_left (taper_diff k) (by norm_num : (0:ℝ)≤4)
  linarith only [h,show Real.log ((k:ℝ)+2)*(2/((k:ℝ)+1)^2) =
    4*(Real.log ((k:ℝ)+2)/(2*((k:ℝ)+1)^2)) by field_simp;ring]

theorem taper_tel (a b : ℕ) (h : a≤b) :
    (∑ k ∈ Ico a b, (taper k-taper (k+1)))=taper a-taper b := by
  rw [sum_Ico_eq_sum_range]
  let n := b-a
  have hn : n+a=b := Nat.sub_add_cancel h
  rw [←hn]
  simp only [Nat.add_sub_cancel]
  have ht : ∀ n : ℕ, (∑ i ∈ range n, (taper (a+i)-taper (a+i+1)))=taper a-taper (a+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];ring
  conv_rhs => rw [Nat.add_comm n a]
  exact ht n

theorem mass_partial_bound {N : ℕ} (hN : 4≤N) (S : Finset ℕ) :
    (∑ k ∈ S, massWeight (N) k) ≤ 80*(Real.log N)^2/(N:ℝ) := by
  let T := N
  let a := 2*T+1
  let B := max a (S.sup id+1)
  have hB : a≤B := le_max_left _ _
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hT : 0<(T:ℝ) := by dsimp [T];positivity
  have hTR : 4≤(T:ℝ) := by dsimp only [T];exact_mod_cast hN
  have hR : 1≤Real.log N := logN hN
  have hTail : (∑ k ∈ S.filter (fun k => 2*T<k), massWeight T k) ≤ 4*taper a := by
    have hSub : S.filter (fun k => 2*T<k) ⊆ Ico a B := by
      intro k hk
      obtain ⟨hS,hk'⟩ := mem_filter.mp hk
      have hm : k≤S.sup id := le_sup (f:=id) hS
      exact mem_Ico.mpr ⟨by dsimp only [a];omega,
        ((Nat.lt_succ_of_le hm).trans_le (le_max_right a _))⟩
    refine (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => massWeight_nonneg _ _)).trans ?_
    refine (sum_le_sum (fun k hk => tail_comparison
      (show 2*T<k from (mem_Ico.mp hk).1))).trans ?_
    rw [←mul_sum,taper_tel a B hB]
    linarith [taper_nonneg B]
  have hA : taper a ≤ 5*(Real.log N)/(T:ℝ) := by
    unfold taper
    have hlog : Real.log ((a:ℝ)+2)≤4*Real.log N := by
      apply log_small_height hN (by positivity)
      dsimp only [a]
      push_cast
      change 2*(T:ℝ)+1+2≤4*(T:ℝ)
      linarith
    refine (div_le_div_of_nonneg_right (show 1+Real.log ((a:ℝ)+2)≤5*Real.log N by linarith)
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hT ?_)
    dsimp only [a]
    push_cast
    linarith
  have htail' : (∑ k ∈ S.filter (fun k => 2*T<k), massWeight T k) ≤
      20*(Real.log N)^2/(N:ℝ) := by
    apply (hTail.trans (mul_le_mul_of_nonneg_left hA (by norm_num))).trans
    have hL : Real.log N≤(Real.log N)^2 := by nlinarith [mul_le_mul_of_nonneg_right hR (by linarith : 0≤Real.log N)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤20)) hT.le
    have he : (T:ℝ)=(N:ℝ) := by simp [T]
    rw [he] at h ⊢
    exact (show 4*(5*Real.log N/(N:ℝ))=20*Real.log N/(N:ℝ) by ring).le.trans h
  have hNear : (∑ k ∈ S.filter (fun k => ¬2*T<k), massWeight T k) ≤
      60*(Real.log N)^2/(N:ℝ) := by
    have hS : S.filter (fun k => ¬2*T<k) ⊆ range (2*T+1) := by
      intro k h
      exact mem_range.mpr (by have := (mem_filter.mp h).2; omega)
    exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => massWeight_nonneg _ _)).trans (harmonic_near hN)
  change (∑ k ∈ S, massWeight T k) ≤ _
  rw [←sum_filter_add_sum_filter_not (p:=fun k => 2*T<k)]
  exact (add_le_add htail' hNear).trans_eq (by ring)

end
end CutAvg

namespace CutAvg
open Finset
open AnalyticNumberTheory.RiemannZeta
noncomputable section

def zeroBucket (y : ℝ) : ℕ := ⌊|y|⌋₊

def lorentz (t y : ℝ) : ℝ := 1/(1+(t-y)^2)

theorem bucket_le (y : ℝ) : (zeroBucket y:ℝ)≤|y| := Nat.floor_le (abs_nonneg y)

theorem bucket_lt (y : ℝ) : |y|<(zeroBucket y:ℝ)+1 := Nat.lt_floor_add_one _

theorem bucket_bound (T y : ℝ) :
    errWeight T y ≤ 2*errWeight T (zeroBucket y:ℝ) := by
  let k := (zeroBucket y:ℝ)
  have hk : 0≤k := by dsimp [k];positivity
  have hLo : k≤|y| := bucket_le y
  have hHi : |y|<k+1 := bucket_lt y
  have hDiff : abs (abs y-k) ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hTri : |T-k| ≤ abs (T-abs y)+1 := by
    rw [show T-k=(T-|y|)+(|y|-k) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hDiff)
  have hA : 1+k≤1+|y| := by linarith
  have hB : 1+|T-k|≤2*(1+abs (T-abs y)) := by
    linarith only [hTri,abs_nonneg (T-|y|)]
  have hC := mul_le_mul hA hB (show 0≤1+|T-k| by positivity) (show 0≤1+|y| by positivity)
  change errWeight T y ≤ 2*errWeight T k
  unfold errWeight
  rw [abs_of_nonneg hk,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hC]

theorem bucket_lorentz (y : ℝ) :
    (1/2:ℝ) ≤ lorentz (zeroBucket y:ℝ) y + lorentz (-(zeroBucket y:ℝ)) y := by
  let k := (zeroBucket y:ℝ)
  have hLo : k≤|y| := bucket_le y
  have hHi : |y|<k+1 := bucket_lt y
  have hs : (|y|-k)^2≤1 := by
    nlinarith only [mul_le_mul (show |y|-k≤1 by linarith) (show |y|-k≤1 by linarith)
      (sub_nonneg.mpr hLo) (show (0:ℝ)≤1 by norm_num)]
  change (1/2:ℝ) ≤ lorentz k y+lorentz (-k) y
  by_cases hy : 0≤y
  · have hl : (1/2:ℝ)≤lorentz k y := by
      unfold lorentz
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      rw [abs_of_nonneg hy] at hs
      nlinarith only [hs]
    exact hl.trans (le_add_of_nonneg_right (by unfold lorentz;positivity))
  · have hl : (1/2:ℝ)≤lorentz (-k) y := by
      unfold lorentz
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      rw [abs_of_nonpos (le_of_not_ge hy)] at hs
      nlinarith only [hs]
    exact hl.trans (le_add_of_nonneg_left (by unfold lorentz;positivity))

theorem bucket_pointwise (T y : ℝ) :
    errWeight T y ≤ 4*errWeight T (zeroBucket y:ℝ) *
      (lorentz (zeroBucket y:ℝ) y+lorentz (-(zeroBucket y:ℝ)) y) := by
  refine (bucket_bound T y).trans ?_
  have hl := mul_le_mul_of_nonneg_left (bucket_lorentz y)
    (show 0≤4*errWeight T (zeroBucket y:ℝ) by unfold errWeight;positivity)
  nlinarith only [hl]

theorem density (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      Summable (fun n => errWeight ((N:ℝ)) (Z.zero n).im) ∧
      (∑' n, errWeight ((N:ℝ)) (Z.zero n).im) ≤ C*(Real.log N)^2/(N:ℝ) := by
  obtain ⟨C,hC,hZ⟩ := tsum_hadamard_zeros_inv_one_add_sq_le
    Z.mem_strip Z.count_fiber Z.finite_norm_le
  refine ⟨640*C,by positivity,fun N hN => ?_⟩
  let T : ℝ := (N:ℝ)
  let w := fun n : ℕ => errWeight T (Z.zero n).im
  let b := fun n : ℕ => zeroBucket (Z.zero n).im
  have hf : 0≤w := fun _ => by dsimp [w,errWeight];positivity
  have hF (s : Finset ℕ) : (∑ n ∈ s, w n) ≤ 640*C*(Real.log N)^2/(N:ℝ) := by
    let I := s.image b
    have hs : (∑ n ∈ s, w n) = ∑ k ∈ I, ∑ n ∈ s.filter (fun n => b n=k), w n := by
      rw [sum_fiberwise_of_maps_to]
      intro n hn
      exact mem_image_of_mem _ hn
    have hB (k : ℕ) : (∑ n ∈ s.filter (fun n => b n=k), w n) ≤ 8*C*massWeight (N) k := by
      let u := s.filter (fun n => b n=k)
      have h₁ := (hZ (k:ℝ)).1.sum_le_tsum u (fun _ _ => by positivity)
      have h₂ := (hZ (-(k:ℝ))).1.sum_le_tsum u (fun _ _ => by positivity)
      have h₃ := h₁.trans (hZ (k:ℝ)).2
      have h₄ := h₂.trans (hZ (-(k:ℝ))).2
      rw [abs_of_nonneg (by positivity : 0≤(k:ℝ))] at h₃
      rw [abs_neg,abs_of_nonneg (by positivity : 0≤(k:ℝ))] at h₄
      have hℓ : (∑ i ∈ u, (lorentz (k:ℝ) (Z.zero i).im+lorentz (-(k:ℝ)) (Z.zero i).im)) ≤
          2*C*Real.log ((k:ℝ)+2) := by
        rw [sum_add_distrib]
        exact (add_le_add h₃ h₄).trans_eq (by ring)
      calc
        _ ≤ ∑ i ∈ u, 4*errWeight T (k:ℝ) *
            (lorentz (k:ℝ) (Z.zero i).im+lorentz (-(k:ℝ)) (Z.zero i).im) := by
          apply sum_le_sum
          intro i hi
          have he := (mem_filter.mp hi).2
          have h := bucket_pointwise T (Z.zero i).im
          change zeroBucket (Z.zero i).im=k at he
          simpa only [w,he] using h
        _ ≤ 4*errWeight T (k:ℝ)*(2*C*Real.log ((k:ℝ)+2)) := by
          rw [←mul_sum]
          exact mul_le_mul_of_nonneg_left hℓ (by unfold errWeight;positivity)
        _ = _ := by unfold massWeight;dsimp only [T];ring
    rw [hs]
    calc
      _ ≤ ∑ k ∈ I, 8*C*massWeight (N) k := sum_le_sum (fun k _ => hB k)
      _ = (8*C) * ∑ k ∈ I, massWeight (N) k := by rw [mul_sum]
      _ ≤ (8*C)*(80*(Real.log N)^2/(N:ℝ)) :=
        mul_le_mul_of_nonneg_left (mass_partial_bound hN I) (by positivity)
      _ = _ := by ring
  have hSu := summable_of_sum_le hf hF
  exact ⟨hSu, hSu.tsum_le_of_sum_le hF⟩

end
end CutAvg
