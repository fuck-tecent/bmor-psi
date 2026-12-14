import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.RidgeGrid

/-!
Sub1. One Weyl shift on the square-root Gram kernel eliminates the slice loss.
For differences up to 2 T^208 and shifts 1 <= d < ceil(T^46), the shifted
second derivative is between L and 128L, L=u*d/(32*a^2*sqrt(a)).
When the unshifted second derivative would lose, we have
a sqrt(L) <= T^108 and 1/sqrt(L) <= 32 T^108. The original Gram constant
8192 works on the entire grid, with no interval partition and the same cliff.
Thus |ridge X| < X^(23/416)(1+log(4X)); outside intervals of radius 2H
around these representatives the actual two bounds hold, leaving at most
5 X^(77/208)(1+log(4X)) integers in [X,2X]. The universal estimate on the
residual representatives remains a separate pointwise problem.
-/

/- SqrtShift -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def sqrtSlope (u t : ℝ) := u/(2*Real.sqrt t)
def sqrtCurve (u t : ℝ) := -u/(4*t*Real.sqrt t)
def shiftCurve (u d t : ℝ) := sqrtCurve u (t+d)-sqrtCurve u t
def shiftFloor (u d a : ℝ) := u*d/(32*a^2*Real.sqrt a)

theorem shift_sandwich {u d t : ℝ} (hu : 0 < u) (hd : 0 < d) (ht : 0 < t) :
    u*d/(4*t*(t+d)*Real.sqrt t) ≤ shiftCurve u d t ∧
    shiftCurve u d t ≤ u*d/(2*t*(t+d)*Real.sqrt t) := by
  let x := Real.sqrt t
  let y := Real.sqrt (t+d)
  have hx : 0 < x := Real.sqrt_pos.mpr ht
  have hy : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hx2 : x^2=t := Real.sq_sqrt ht.le
  have hy2 : y^2=t+d := Real.sq_sqrt (by positivity)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have h1 : 0 ≤ t*(y-x) := mul_nonneg ht.le (sub_nonneg.mpr hxy)
  have h2 : t*(y-x) ≤ d*y := by
    have h : (y-x)*(y+x)=d := by linarith only [hx2,hy2]
    have h3 : t ≤ (y+x)*y := by linarith only [hy2,hd,mul_pos hx hy]
    calc
      _ ≤ (y+x)*y*(y-x) := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hxy)
      _ = _ := by rw [←h];ring
  have he : shiftCurve u d t * (4*t*(t+d)*x*y) = u*(d*y + t*(y-x)) := by
    change (-u/(4*(t+d)*y) - -u/(4*t*x)) * (4*t*(t+d)*x*y) = _
    field_simp
    ring
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*t*(t+d)*x*y)
    rw [he]
    change u*d/(4*t*(t+d)*x)*(4*t*(t+d)*x*y) ≤ _
    rw [←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith only [mul_nonneg hu.le h1]
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*t*(t+d)*x*y)
    rw [he]
    change _ ≤ u*d/(2*t*(t+d)*x)*(4*t*(t+d)*x*y)
    have he' : u*d/(2*t*(t+d)*x)*(4*t*(t+d)*x*y) = 2*u*d*y := by field_simp;ring
    rw [he']
    linarith only [mul_le_mul_of_nonneg_left h2 hu.le]

theorem shift_comparable {u d a t : ℝ} (hu : 0 < u) (hd : 0 < d) (ha : 0 < a)
    (ht : a/2 ≤ t) (hb : t+d ≤ 2*a) :
    shiftFloor u d a ≤ |shiftCurve u d t| ∧ |shiftCurve u d t| ≤ 128*shiftFloor u d a := by
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 2*a := by linarith
  have ht2 : a/2 ≤ t+d := by linarith
  have hl : Real.sqrt a/2 ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt ha.le]
    linarith
  have hh : Real.sqrt t ≤ 2*Real.sqrt a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt ha.le]
    linarith
  obtain ⟨h1,h2⟩ := shift_sandwich hu hd ht0
  rw [abs_of_nonneg (le_trans (by positivity) h1)]
  unfold shiftFloor
  constructor
  · refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) h1
    calc
      _ ≤ 4*(2*a)*(2*a)*(2*Real.sqrt a) := by gcongr
      _ = _ := by ring
  · refine h2.trans ?_
    rw [show 128*(u*d/(32*a^2*Real.sqrt a)) = u*d/(2*(a/2)*(a/2)*(Real.sqrt a/2))
      by field_simp;ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

theorem sqrt_shift_vdc2 {a b d : ℕ} {u : ℝ} (hu : 0 < u) (ha : 2 ≤ a)
    (hb : b ≤ 2*a) (hd : 1 ≤ d) :
    let L := shiftFloor u d a
    ‖∑ k ∈ (Icc a b).filter (fun k => k+d ≤ b),
        e (u*Real.sqrt ((k+d:ℕ):ℝ))*star (e (u*Real.sqrt k))‖ ≤
      2580*(2*(a:ℝ)*Real.sqrt L+(Real.sqrt L)⁻¹) := by
  intro L
  have ha0 : (0:ℝ)<a := by positivity
  have hd0 : (0:ℝ)<d := by positivity
  have hL : 0<L := by unfold L shiftFloor;positivity
  by_cases hab : a+d ≤ b
  swap
  · rw [show (Icc a b).filter (fun k => k+d ≤ b) = ∅ by
      ext i;simp only [mem_filter,mem_Icc,notMem_empty,iff_false];omega]
    rw [sum_empty,norm_zero];positivity
  let f := fun t : ℝ => u*Real.sqrt (t+d)-u*Real.sqrt t
  let g := fun t : ℝ => sqrtSlope u (t+d)-sqrtSlope u t
  let I := Set.Icc ((a-1:ℕ):ℝ) ((b-d:ℕ):ℝ)
  have ht (t : ℝ) (h : t ∈ I) : (a:ℝ)/2 ≤ t ∧ t+d ≤ 2*a := by
    obtain ⟨h1,h2⟩ := h
    rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at h1
    rw [Nat.cast_sub (by omega : d ≤ b)] at h2
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b:ℝ) ≤ 2*a := by exact_mod_cast hb
    constructor <;> linarith
  have ht0 (t : ℝ) (h : t ∈ I) : 0 < t := by linarith [(ht t h).1]
  have hf (t : ℝ) (h : t ∈ I) : HasDerivAt f (g t) t := by
    have hp := ht0 t h
    have h1 : HasDerivAt (fun x : ℝ => u*Real.sqrt (x+d)) (sqrtSlope u (t+d)) t := by
      have hh := (root_d1 (u:=u) (t:=t+d) (by positivity)).comp t
        ((hasDerivAt_id' t).add_const (d:ℝ))
      simpa only [mul_one,Function.comp_def,sqrtSlope] using hh
    exact h1.fun_sub (root_d1 hp)
  have hg (t : ℝ) (h : t ∈ I) : HasDerivAt g (shiftCurve u d t) t := by
    have hp := ht0 t h
    have h1 : HasDerivAt (fun x : ℝ => sqrtSlope u (x+d)) (sqrtCurve u (t+d)) t := by
      have hh := (root_d2 (u:=u) (t:=t+d) (by positivity)).comp t
        ((hasDerivAt_id' t).add_const (d:ℝ))
      simpa only [mul_one,Function.comp_def,sqrtSlope,sqrtCurve] using hh
    exact h1.fun_sub (root_d2 hp)
  have hc : ContinuousOn (shiftCurve u d) I := by
    unfold shiftCurve sqrtCurve
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.div (g:=fun t:ℝ => 4*(t+d)*Real.sqrt (t+d)) (by fun_prop)
        (fun t h => by have := ht0 t h;positivity)
    exact continuousOn_const.div (g:=fun t:ℝ => 4*t*Real.sqrt t) (by fun_prop)
      (fun t h => by have := ht0 t h;positivity)
  have hbd (t : ℝ) (h : t ∈ I) := shift_comparable hu hd0 ha0 (ht t h).1 (ht t h).2
  have H := vanDerCorput_second_deriv (a:=a-1) (b:=b-d) (by omega) hL
    (by norm_num : (1:ℝ) ≤ 128) hf hg hc hbd
  rw [Real.rpow_neg hL.le,←Real.sqrt_eq_rpow] at H
  have he : (∑ k ∈ (Icc a b).filter (fun k => k+d ≤ b),
      e (u*Real.sqrt ((k+d:ℕ):ℝ))*star (e (u*Real.sqrt k))) =
      ∑ k ∈ Ioc (a-1) (b-d), e (f k) := by
    refine sum_congr (by ext i;simp only [mem_Ioc,mem_filter,mem_Icc];omega) (fun k _ => ?_)
    rw [e_neg,←e_add,Nat.cast_add]
    unfold f;rw [sub_eq_add_neg]
  rw [he]
  have hlen : ((b-d:ℕ):ℝ)-((a-1:ℕ):ℝ) ≤ 2*a := (sub_le_self _ (by positivity)).trans
    (by exact_mod_cast (Nat.sub_le b d).trans hb)
  refine H.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg L)]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ShiftScale2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


set_option maxRecDepth 3000 in
theorem shiftScaled {u d a T : ℝ} (ht : 1 ≤ T) (ha : 0 < a)
    (ha1 : T^108 ≤ 4*a) (ha2 : a ≤ 16*T^154) (hu : 16*Real.sqrt a*(T^54)^2 ≤ u)
    (hu' : u ≤ 2*T^208) (hd : 1 ≤ d) (hd' : d ≤ T^46) :
    let L := shiftFloor u d a
    a*Real.sqrt L ≤ T^108 ∧ (Real.sqrt L)⁻¹ ≤ 32*T^108 := by
  intro L
  let B := Real.sqrt a
  have ht0 := zero_lt_one.trans_le ht
  have hd0 := zero_lt_one.trans_le hd
  have hb : 0 < B := Real.sqrt_pos.mpr ha
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hL : 0 < L := by unfold L shiftFloor;positivity
  have hble : T^54 ≤ 2*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,show B^2=a from Real.sq_sqrt ha.le]
    exact (show (T^54)^2=T^108 by ring).le.trans (ha1.trans_eq (by ring))
  have hlow : u*d ≤ 32*B*(T^108)^2 := by
    calc
      _ ≤ 2*T^208*T^46 := mul_le_mul hu' hd' hd0.le (by positivity)
      _ = 2*T^254 := by ring
      _ ≤ 2*T^270 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht (by decide : 254 ≤ 270)) (by norm_num)
      _ = 2*T^54*(T^108)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hhigh : 32*a^2*B ≤ (32*T^108)^2*(u*d) := by
    calc
      _ ≤ 32*(16*T^154)^2*B := by gcongr
      _ = 8192*T^308*B := by ring
      _ ≤ 8192*T^324*B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 308 ≤ 324)) (by norm_num)) hb.le
      _ ≤ (32*T^108)^2*(16*B*(T^54)^2) := by
        rw [show (32*T^108)^2*(16*B*(T^54)^2)=16384*T^324*B by ring]
        gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hu.trans (le_mul_of_one_le_right hu0.le hd)) (sq_nonneg _)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hL.le]
    have he : a^2*L = u*d/(32*B) := by unfold B L shiftFloor;field_simp
    rw [he,div_le_iff₀ (by positivity),mul_comm ((T^108)^2)]
    exact hlow
  · apply le_of_sq_le_sq _ (by positivity)
    rw [inv_pow,Real.sq_sqrt hL.le,inv_le_iff_one_le_mul₀ hL]
    unfold L shiftFloor
    rw [←mul_div_assoc,one_le_div (by positivity)]
    exact hhigh

set_option maxRecDepth 3000 in
theorem rootKernel_shift {a b : ℕ} {u T : ℝ} (ht : 1 ≤ T) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*a)
    (ha1 : T^108 ≤ 4*(a:ℝ)) (ha2 : (a:ℝ) ≤ 16*T^154)
    (hu : 16*Real.sqrt a*(T^54)^2 ≤ u) (hu' : u ≤ 2*T^208) :
    ‖rootKernel a b u‖ ≤ 600*Real.sqrt a*T^54 := by
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : (0:ℝ)<a := by positivity
  have hu0 : 0<u := lt_of_lt_of_le (by positivity) hu
  by_cases ht' : (a:ℝ) ≤ 16*T^108
  · have h : Real.sqrt a ≤ 4*T^54 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,ht'.trans_eq (by ring)⟩
    refine (rootKernel_trivial (by omega) hb u).trans ?_
    have h1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (a:ℝ))
    rw [←pow_two,Real.sq_sqrt ha0.le] at h1
    linarith only [h1,ha0]
  let R := ⌈T^46⌉₊
  have hr : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hra : R ≤ a := Nat.ceil_le.mpr ((pow_le_pow_right₀ ht (by decide : 46 ≤ 108)).trans
    (by linarith only [ht',ha0]))
  have hr' : T^46 ≤ (R:ℝ) := Nat.le_ceil _
  have hr0 : (0:ℝ)<R := by positivity
  let z := fun k:ℕ => e (u*Real.sqrt k)
  have hw := weyl_differencing_Icc z (fun _ => (norm_e _).le) hab hr
  have hs : (∑ d ∈ Icc 1 (R-1), ‖∑ k ∈ (Icc a b).filter (fun k => k+d ≤ b),
      z (k+d)*star (z k)‖) ≤ (R:ℝ)*(87720*T^108) := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 (R-1), (87720*T^108) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
        have hd' : (d:ℝ) ≤ T^46 := (Nat.lt_ceil.mp (by omega : d<R)).le
        have h := shiftScaled ht ha0 ha1 ha2 hu hu' (by exact_mod_cast hd1 : (1:ℝ) ≤ d) hd'
        exact (sqrt_shift_vdc2 hu0 ha hb hd1).trans (by linarith only [h.1,h.2])
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show (Icc 1 (R-1)).card ≤ R by rw [Nat.card_Icc];omega)) (by positivity)
  have h1 : ((b-a+R:ℕ):ℝ)/R ≤ 2*a/R :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show b-a+R ≤ 2*a by omega)) hr0.le
  have h2 : ((b-a+1:ℕ):ℝ) ≤ 2*a := by exact_mod_cast (show b-a+1 ≤ 2*a by omega)
  have h3 : (a:ℝ) ≤ 16*(R:ℝ)*T^108 := ha2.trans (by
    rw [show 16*T^154 = 16*T^46*T^108 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine (hw.trans (mul_le_mul h1 (add_le_add h2
    (mul_le_mul_of_nonneg_left hs (by norm_num))) (by positivity) (by positivity))).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt ha0.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ hr0]
  linarith only [mul_le_mul_of_nonneg_left h3 ha0.le,
    show 0 ≤ (a:ℝ)*R*T^108 by positivity]

theorem rootKernel_global {a b : ℕ} {u T : ℝ} (ht : 1 ≤ T) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*a)
    (ha1 : T^108 ≤ 4*(a:ℝ)) (ha2 : (a:ℝ) ≤ 16*T^154)
    (hu : Real.sqrt a ≤ u) (hu' : u ≤ 2*T^208) :
    ‖rootKernel a b u‖ ≤ 6120*Real.sqrt a*T^54 := by
  have ht0 := zero_lt_one.trans_le ht
  have hu0 : 0<u := lt_of_lt_of_le (by positivity) hu
  rcases le_total u (16*Real.sqrt a*(T^54)^2) with h|h
  · exact rootKernel_high ha hab hb hu0 hu (by positivity) h
  exact (rootKernel_shift ht ha hab hb ha1 ha2 h hu').trans
    (by gcongr;norm_num)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- GlobalSlice -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

set_option maxRecDepth 2000 in
theorem global_pair (s : Sector) {X a b i j : ℕ} {J : Finset ℕ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : J ⊆ hotGrid X) (hi : i ∈ J) (hj : j ∈ J) :
    ‖rootKernel a b (rootCoord s (gridN X i)-rootCoord s (gridN X j))‖ ≤
      8192*Real.sqrt a*(rootScale X^54 + rootScale X^77*inverseGap i j) := by
  let T := rootScale X
  let B := Real.sqrt a
  let u := |rootCoord s (gridN X i)-rootCoord s (gridN X j)|
  have h1 : 1 ≤ T := (scale_props hX).1
  have hT : 0<T := zero_lt_one.trans_le h1
  have ha0 : (0:ℝ)<a := by positivity
  have hB : 0<B := Real.sqrt_pos.mpr ha0
  have hB2 : B^2 = a := Real.sq_sqrt ha0.le
  have hBmax : B ≤ 4*T^77 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hs.2.trans_eq ?_⟩
    unfold T;ring
  have hBmin : T^54 ≤ 2*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hB2]
    change (T^54) ^ (2:ℕ) ≤ _
    exact (show (T^54)^2 = rootScale X^108 by unfold T;ring).le.trans
      (hs.1.trans_eq (by ring))
  change _ ≤ 8192*B*(T^54+T^77*inverseGap i j)
  by_cases he : i=j
  · rw [inverseGap,ite_eq_left he,mul_one]
    refine (rootKernel_trivial ha hb _).trans ?_
    rw [← hB2]
    linarith only [mul_le_mul_of_nonneg_left hBmax hB.le,
      show 0 ≤ B*T^54 by positivity,show 0 ≤ B*T^77 by positivity]
  have hdiff : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  obtain ⟨hd,_⟩ := scale_coord_diff s hX (hJ hi) (hJ hj)
  have hd' : |(i:ℝ)-j| ≤ 16*T^77*u := hd
  have hu : 0 < u := by
    have hh : 0 < 16*T^77*u := hdiff.trans_le hd'
    exact pos_of_mul_pos_right (a:=16*T^77) hh (by positivity)
  have hc (v : ℕ) (hv : v ∈ J) :
      0 ≤ rootCoord s (gridN X v) ∧ rootCoord s (gridN X v) ≤ 2*T^208 := by
    have hd1 := (den_bounds s).1
    have hd0 : 0 < den s := by linarith
    unfold rootCoord
    exact ⟨by positivity,(div_le_self (by positivity) (Real.one_le_sqrt.mpr hd1)).trans
      (scale_grid hX (hJ hv)).2.1⟩
  have hu' : u ≤ 2*T^208 := by
    unfold u
    rw [abs_le]
    constructor <;> linarith only [(hc _ hi).1,(hc _ hi).2,(hc _ hj).1,(hc _ hj).2]
  rw [rootKernel_abs]
  change ‖rootKernel a b u‖ ≤ _
  have hg := inverseGap_nn i j
  by_cases hlu : u ≤ B
  · refine (rootKernel_low ha hab hb hu hlu).trans ?_
    rw [inverseGap,ite_eq_right he]
    have hfrac : 8*B/u ≤ 128*B*(T^77*(1/|(i:ℝ)-j|)) := by
      rw [mul_one_div,←mul_div_assoc,div_le_div_iff₀ hu hdiff]
      linarith only [mul_le_mul_of_nonneg_left hd' hB.le]
    change 8*B/u ≤ _
    refine hfrac.trans ?_
    linarith only [show 0 ≤ B*T^54 by positivity,
      show 0 ≤ B*(T^77*(1/|(i:ℝ)-j|)) by positivity]
  by_cases ha2 : 2 ≤ a
  · refine (rootKernel_global h1 ha2 hab hb hs.1 hs.2 (le_of_not_ge hlu) hu').trans ?_
    change 6120*B*T^54 ≤ _
    linarith only [show 0 ≤ B*T^54 by positivity,show 0 ≤ B*T^77*inverseGap i j by positivity]
  refine (rootKernel_trivial ha hb u).trans ?_
  have heq : a=1 := by omega
  have hB1 : B = 1 := by unfold B;simp [heq]
  rw [heq,Nat.cast_one,hB1]
  linarith only [one_le_pow₀ h1 (n:=54),show 0 ≤ T^77*inverseGap i j by positivity]

theorem global_budget (s : Sector) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : J ⊆ hotGrid X) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) :
    PrefixBudget (Icc a b) J (gridWave s X w) (8192*Real.sqrt a*gramCost X J.card) := by
  intro S hS
  have hT := (scale_props hX).1
  rw [norm_square_expand]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ S, 8192*Real.sqrt a*gramCost X J.card := by
      refine sum_le_sum fun i hi => ?_
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ S, 8192*Real.sqrt a*(rootScale X^54+
            rootScale X^77*inverseGap i j) := by
          refine sum_le_sum fun j hj => ?_
          rw [grid_product,norm_mul,norm_mul,norm_star]
          have h : ‖w i‖*‖w j‖ ≤ 1 :=
            (mul_le_mul (hw i (hS hi)) (hw j (hS hj)) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)
          exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
            (global_pair s hX ha hab hb hs hJ (hS hi) (hS hj))
        _ ≤ _ := by
          rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hgap := inverseGap_row hX (hJ (hS hi)) (hS.trans hJ)
          unfold gramCost
          rw [mul_comm (S.card:ℝ),show 3*rootScale X^77*logShelf X =
            rootScale X^77*(3*logShelf X) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hS)
            (by positivity)) (mul_le_mul_of_nonneg_left hgap (by positivity))
    _ = _ := by simp [nsmul_eq_mul]

theorem global_peaks (s : Sector) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : J ⊆ hotGrid X) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) :
    (∑ k ∈ Icc a b, peak J (gridWave s X w k)^2) ≤
      ((gramHeight X:ℝ)+1)^2 * (J.card*(8192*Real.sqrt a*gramCost X J.card)) := by
  have hc : J ⊆ Ico 0 (0+2^(gramHeight X)) := by
    intro i hi
    rw [zero_add]
    exact mem_Ico.mpr ⟨Nat.zero_le _,((gridN_in hX (hJ hi)).2.2.2.2).trans_lt
      (Nat.lt_pow_succ_log_self (by norm_num : 1<2) (4*X))⟩
  have hg := gramCost_nonneg hX J.card
  exact binary_peak (by positivity) hc (global_budget s hX ha hab hb hs hJ hw)

def globalDense (X : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ hotGrid X ∧ rootScale X^23*logShelf X ≤ J.card

theorem global_dense_cost {X : ℕ} {J : Finset ℕ} (hX : 16 ≤ X) (hJ : globalDense X J) :
    gramCost X J.card ≤ 4*rootScale X^54*J.card := by
  have ht := (scale_props hX).1
  have h := mul_le_mul_of_nonneg_left hJ.2 (by positivity : 0 ≤ 3*rootScale X^54)
  unfold gramCost
  linarith only [h]

theorem global_dense_peak_sum (s : Sector) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : globalDense X J) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) :
    (∑ k ∈ Icc a b, neg34 k*peak J (gridWave s X w k)) ≤
      256*((gramHeight X:ℝ)+1)*rootScale X^27*J.card := by
  have ht := (scale_props hX).1
  have hg := gramCost_nonneg hX J.card
  have hsa : 0 < Real.sqrt a := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ neg34 (fun k => peak J (gridWave s X w k))).trans ?_
  have h := global_peaks s hX ha hab hb hs hJ.1 hw
  have hp := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (global_dense_cost hX hJ) (by positivity)) (by positivity)) (by positivity))
  refine (mul_le_mul (neg34_sq_bound ha hb) hp (sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)).trans_eq ?_
  field_simp
  ring

set_option maxRecDepth 3000 in
theorem global_dense_bin (s : Sector) (A B : ℕ) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    {D : ℝ} (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hb' : b ≤ endK X)
    (hJ : globalDense X J) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) (hD : tauMajorant (8*X) D) :
    (∑ k ∈ Icc a b, ‖dualAtom s X A B J w k‖) ≤ gramFactor X J.card D := by
  have ht := (scale_props hX).1
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hpos (i : ℕ) (hi : i ∈ J) : 0 < gridN X i :=
    lt_of_lt_of_le (by norm_num) (gridN_in hX (hJ.1 hi)).1
  have hhi : (a:ℝ) ≤ 16*rootScale X^154 :=
    (Nat.cast_le.mpr (hab.trans hb')).trans (endK_bounds hX).1
  by_cases h : rootScale X^108 ≤ 4*(a:ℝ)
  swap
  · have hz (k : ℕ) (hk : k ∈ Icc a b) : ‖dualAtom s X A B J w k‖ = 0 := by
      have h0 (i : ℕ) (hi : i ∈ J) : k ∉ rootRange (gridN X i) := by
        intro hk'
        have h1 := (rootRange_bound hX (hJ.1 hi) hk').2
        have h2 : (k:ℝ) ≤ 2*a := by exact_mod_cast (mem_Icc.mp hk).2.trans hb
        exact h (by linarith only [h1,h2])
      have h3 : (∑ i ∈ J, fieldCoeff s (gridN X i) A B k * gridWave s X w k i) = 0 :=
        sum_eq_zero fun i hi => by rw [fieldCoeff_off s _ _ (h0 i hi),zero_mul]
      rw [dualAtom,h3,mul_zero,norm_zero]
    rw [sum_eq_zero hz]
    unfold gramFactor;positivity
  calc
    _ ≤ ∑ k ∈ Icc a b, (2*D)*(neg34 k*peak J (gridWave s X w k)) := by
      refine sum_le_sum fun k hk => ?_
      have hk0 : k ≤ 2*(8*X) := by
        have h1 := (mem_Icc.mp hk).2.trans (hb'.trans (endK_bounds hX).2)
        omega
      have hp : 0 ≤ peak J (gridWave s X w k) := norm_nonneg _
      have hm := (field_peak s A B k J (gridN X) hpos (gridN_mono X) (gridWave s X w k)).trans
        (mul_le_mul_of_nonneg_right (hD.2 k hk0) (by positivity))
      rw [dualAtom,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (neg34_nn k)]
      exact (mul_le_mul_of_nonneg_left hm (neg34_nn k)).trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (global_dense_peak_sum s hX ha hab hb ⟨h,hhi⟩ hJ hw) (by positivity)).trans_eq ?_
      unfold gramFactor;ring

theorem global_dense_field (s : Sector) (A B : ℕ) {X : ℕ} {J : Finset ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hJ : globalDense X J) (hD : tauMajorant (8*X) D) :
    (∑ i ∈ J, ‖fieldWave s (gridN X i) A B‖) ≤ oneFieldCost X D*J.card := by
  let f := fun k => ‖dualAtom s X A B J (fieldSigner s X A B) k‖
  let C := gramFactor X J.card D
  have ht := (scale_props hX).1
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hc : 0 ≤ C := by unfold C gramFactor;positivity
  have hbin (i b : ℕ) (he : b = endK X/2^i) (hb : 1 ≤ b) :
      |∑ k ∈ Icc (b/2+1) b, f k| ≤ C := by
    have hb' : b ≤ endK X := he.le.trans (Nat.div_le_self _ _)
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    exact global_dense_bin s A B hX (by omega) (by omega) (by omega) hb' hJ
      (fun i hi => fieldSigner_norm s A B hX (hJ.1 hi)) hD
  have hsum := canonical_blocks f hc (endK X) (endK X) ⟨0,by simp⟩ hbin
  have hL : (Nat.log 2 (endK X):ℝ)+1 ≤ layerCount X := add_le_add
    (by exact_mod_cast Nat.log_mono_right (b:=2) (endK_bounds hX).2) le_rfl
  have h1 := ((le_abs_self _).trans hsum).trans (mul_le_mul_of_nonneg_left hL hc)
  refine ((field_linear_sum s A B hX hJ.1).trans (mul_le_mul_of_nonneg_left h1
    (by unfold phaseCeiling;positivity))).trans_eq ?_
  unfold phaseCeiling C gramFactor oneFieldCost
  rw [←(scale_props hX).2.2.1]
  ring


theorem global_dense_panel (s : Sector) {X : ℕ} {J : Finset ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hJ : globalDense X J) (hD : tauMajorant (8*X) D) :
    (∑ i ∈ J, |fixedPanel s X (gridN X i)|) ≤ layerCount X*oneFieldCost X D*J.card := by
  have hc : ((commonBlocks X).card:ℝ) ≤ layerCount X := by
    have ht : (4*X).sqrt ≤ 16*X := (Nat.sqrt_le_self _).trans (by omega)
    unfold commonBlocks layerCount
    exact_mod_cast (skeleton_card _).trans (Nat.add_le_add_right (Nat.log_mono_right ht) 1)
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hf : 0 ≤ oneFieldCost X D := by unfold oneFieldCost layerCount U;positivity
  calc
    _ ≤ ∑ i ∈ J, ∑ b ∈ commonBlocks X, ‖fieldWave s (gridN X i) (b/2+1) b‖ := by
      refine sum_le_sum fun i _ => ?_
      unfold fixedPanel panel
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => Complex.abs_im_le_norm _)
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum (fun b _ => global_dense_field s (b/2+1) b hX hJ hD)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem global_dense_both {X : ℕ} {J : Finset ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hJ : globalDense X J) (hD : tauMajorant (8*X) D) :
    (∑ i ∈ J, bothFields X (gridN X i)) ≤ cliff X D * J.card := by
  let W := fun (s : Sector) i => |fixedPanel s X (gridN X i)|
  have hdom (i : ℕ) : bothFields X (gridN X i) ≤
      4*(W 1 i + W 3 i + W 4 i + W 2 i)+2*W 0 i := by
    have h0 := abs_nonneg (fixedPanel 0 X (gridN X i))
    have h1 := le_abs_self (fixedPanel 1 X (gridN X i))
    have h1' := neg_le_abs (fixedPanel 1 X (gridN X i))
    have h3 := le_abs_self (fixedPanel 3 X (gridN X i))
    have h3' := neg_le_abs (fixedPanel 3 X (gridN X i))
    have h2 := le_abs_self (fixedPanel 2 X (gridN X i))
    have h2' := neg_le_abs (fixedPanel 2 X (gridN X i))
    have h4 := le_abs_self (fixedPanel 4 X (gridN X i))
    have h4' := neg_le_abs (fixedPanel 4 X (gridN X i))
    unfold bothFields circleField divisorField W
    apply max_le
    · rw [abs_le];constructor <;> linarith
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  refine (sum_le_sum (fun i (_:i∈J) => hdom i)).trans ?_
  simp only [sum_add_distrib,←mul_sum]
  unfold W cliff
  linarith only [global_dense_panel 0 hX hJ hD,global_dense_panel 1 hX hJ hD,global_dense_panel 2 hX hJ hD,
    global_dense_panel 3 hX hJ hD,global_dense_panel 4 hX hJ hD]

theorem global_ridge {X : ℕ} {J : Finset ℕ} (hX : 16 ≤ X)
    (hJ : J ⊆ ridge X) (h : J ⊆ hotGrid X) :
    (J.card:ℝ) < rootScale X^23*logShelf X := by
  by_contra! hc
  have hh : globalDense X J := ⟨h,hc⟩
  have ht := (scale_props hX).1
  have hl := logShelf_ge hX
  have hj : 0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) hc
  have hn : J.Nonempty := card_pos.mp (by exact_mod_cast hj)
  have hlt : (∑ _i ∈ J, cliff X (shelfDivisor X)) < ∑ i ∈ J, bothFields X (gridN X i) :=
    sum_lt_sum_of_nonempty hn fun i hi => (mem_filter.mp (hJ hi)).2
  rw [sum_const,nsmul_eq_mul,mul_comm] at hlt
  exact (not_lt.mpr (global_dense_both hX hh (shelfDivisor_spec X))) hlt



theorem ridge_count_global {X : ℕ} (hX : 16 ≤ X) :
    ((ridge X).card:ℝ) < (X:ℝ)^((23:ℝ)/416)*(1+Real.log (4*X)) := by
  have h := global_ridge hX (Subset.refl (ridge X)) (filter_subset _ _)
  rw [rootScale_pow] at h
  simpa only [Nat.cast_ofNat,logShelf] using h

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Spill2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def spill (X : ℕ) :=
  (ridge X).biUnion fun i => Icc (gridN X i-2*mesh X) (gridN X i+2*mesh X)

theorem spill_card {X : ℕ} (hX : 16 ≤ X) :
    ((spill X).card:ℝ) ≤ 5*(X:ℝ)^((77:ℝ)/208)*(1+Real.log (4*X)) := by
  have h : (spill X).card ≤ (ridge X).card*(5*mesh X) := by
    unfold spill
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ ridge X, 5*mesh X := by
        refine sum_le_sum fun i hi => ?_
        rw [Nat.card_Icc]
        have hm := (mesh_bounds hX).1
        omega
      _ = _ := by simp
  have hn : ((spill X).card:ℝ) ≤ ((ridge X).card:ℝ)*(5*mesh X) := by exact_mod_cast h
  have ht := ridge_count_global hX
  have hs := (mesh_bounds hX).2.2.1
  have hl : 0 ≤ 1+Real.log (4*X) := le_trans zero_le_one (logShelf_ge hX)
  refine (hn.trans (mul_le_mul ht.le (mul_le_mul_of_nonneg_left hs
    (by norm_num)) (by positivity) (by positivity))).trans_eq ?_
  have hx : (0:ℝ)<X := by positivity
  have he : (X:ℝ)^((77:ℝ)/208) = (X:ℝ)^((23:ℝ)/416)*U X := by
    unfold U
    rw [←Real.rpow_add hx]
    norm_num
  rw [he];ring

theorem local_endpoint {N X M : ℕ} {B : ℝ} (hM : 2 ≤ M) (hlo : X ≤ 2*M) (hhi : M ≤ 4*X)
    (hnear : M ≤ N + 2*mesh X) (hnear' : N ≤ M + 2*mesh X)
    (h : ∀ i ∈ hotGrid X, i ∉ ridge X → bothErrors (gridN X i) ≤ B)
    (hg : N ∉ spill X) (hs : sampledAt X M) : bothErrors M ≤ max B (threshold (4*X)) := by
  rcases hs with hc|⟨i,hi,rfl⟩
  · exact ((cold_bound hM hlo hhi hc).trans (threshold_mono (by omega) hhi)).trans
      (le_max_right _ _)
  have h0 : i ∉ ridge X := fun u => hg (mem_biUnion.mpr
    ⟨i,u,mem_Icc.mpr ⟨by unfold gridN;omega,hnear'⟩⟩)
  exact (h i (mem_filter.mpr ⟨hi,hlo,hhi⟩) h0).trans (le_max_left _ _)

theorem off_spill {X N : ℕ} {B : ℝ} (hX : 16 ≤ X) (hlo : X ≤ N) (hhi : N ≤ 2*X)
    (hg : N ∉ spill X)
    (h : ∀ i ∈ hotGrid X, i ∉ ridge X → bothErrors (gridN X i) ≤ B) :
    bothErrors N ≤ max B (threshold (4*X)) + threshold (4*X) := by
  obtain ⟨a,b,⟨ha,hXa,haN,hda,hsa⟩,⟨hNb,hbX,hdb,hsb⟩⟩ := sample_bracket hX hlo hhi
  have hA := local_endpoint ha hXa (by omega : a ≤ 4*X) (by omega) hda h hg hsa
  have hB := local_endpoint (by omega : 2 ≤ b) (by omega : X ≤ 2*b) hbX hdb (by omega) h hg hsb
  exact (interpolate hX ha haN hNb hbX hda hdb hA hB).trans
    (add_le_add le_rfl (drift_le_threshold hX))

theorem outside_spill {ε : ℝ} (he : 0 < ε) :
    ∃ G : ℝ, 0 < G ∧ ∀ X : ℕ, 16 ≤ X → ∀ N : ℕ, X ≤ N → N ≤ 2*X →
      N ∉ spill X → bothErrors N ≤ G*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  obtain ⟨C,hC,hc⟩ := cliff_subpower he
  obtain ⟨B,hB,hb⟩ := field_error_eps he
  obtain ⟨D,hD,hd⟩ := threshold_le_eps he
  let t := ((131:ℝ)/416)+ε
  have ht : 0 < t := by unfold t;positivity
  refine ⟨(B+C+2*D)*4^t,by positivity,fun X hX N hlo hhi hg => ?_⟩
  let Z := (4*(X:ℝ))^t
  have hz : 0 < Z := by unfold Z;positivity
  have hT : threshold (4*X) ≤ D*Z := by
    simpa only [Z,t,Nat.cast_mul,Nat.cast_ofNat] using hd (4*X) (by omega)
  have h (i : ℕ) (hi : i ∈ hotGrid X) (hn : i ∉ ridge X) :
      bothErrors (gridN X i) ≤ (B+C)*Z := by
    have hw : bothFields X (gridN X i) ≤ cliff X (shelfDivisor X) :=
      le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨_,ha,hb',_⟩ := gridN_in hX hi
    have h1 := (abs_le.mp (hb X (gridN X i) hX ha hb')).2
    have h2 := hw.trans (hc X hX i hi)
    have h3 : (gridN X i:ℝ)^t ≤ Z := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hb') ht.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ B+C))
    unfold t
    linarith only [h1,h2]
  have h0 : max ((B+C)*Z) (threshold (4*X)) ≤ (B+C+D)*Z :=
    max_le (by linarith only [mul_pos hD hz]) (by linarith only [hT,mul_pos (add_pos hB hC) hz])
  refine ((off_spill hX hlo hhi hg h).trans (add_le_add h0 hT)).trans ?_
  have hz' : Z ≤ (4*(N:ℝ))^t := Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by norm_num)) ht.le
  calc
    _ = (B+C+2*D)*Z := by ring
    _ ≤ (B+C+2*D)*(4*(N:ℝ))^t := mul_le_mul_of_nonneg_left hz' (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)];unfold t;ring

theorem dyadic_simultaneous {ε : ℝ} (he : 0 < ε) :
    ∃ G : ℝ, 0 < G ∧ ∀ X : ℕ, 16 ≤ X →
      (((Icc X (2*X)).filter fun N:ℕ => G*(N:ℝ)^(((131:ℝ)/416)+ε) < bothErrors N).card:ℝ) ≤
        5*(X:ℝ)^((77:ℝ)/208)*(1+Real.log (4*X)) := by
  obtain ⟨G,hG,h⟩ := outside_spill he
  refine ⟨G,hG,fun X hX => (Nat.cast_le.mpr (card_le_card ?_)).trans (spill_card hX)⟩
  intro N hN
  obtain ⟨hN,hb⟩ := mem_filter.mp hN
  obtain ⟨h1,h2⟩ := mem_Icc.mp hN
  by_contra hn
  exact hb.not_ge (h X hX N h1 h2 hn)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
