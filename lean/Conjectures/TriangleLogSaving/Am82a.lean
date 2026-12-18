import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finset.Functor

/-
A discrete stationary phase proof. Put H = sqrt K, R = sqrt H and
a = sqrt(frac(1/2 - 2p)). Up to an integral phase on natural arguments,
the derivative of the phase at distance x from the top of the block is
(x + p)^2 / (K - x) - a^2. Its resonance is near q = floor(a H).

Use a full quadratic sum of even period 2k, where k = ceil(H/(4a)).
Its squared norm is exactly 2k by cyclic correlation and orthogonality.
On matching arcs of radius ceil(B R) around q and k, respectively, the
phase difference, after removal of a constant, is O_B(1/R). On both
exteriors a monotone increment and a telescoping cotangent bound give
O(R/(δ B)) cancellation. This avoids limits of oscillatory integrals.
The endpoint weights and the denominator are estimated separately.
First choose B large in terms of δ and the error, then take K large.

The two real-valued index sums in the statement are identified explicitly
with sums over natural indices using injectivity of the natural cast.
-/

noncomputable section
namespace TopBlock
open Real Finset
open scoped ComplexConjugate

def wave (t : ℝ) := Complex.exp (↑(2*π*t) * Complex.I)
lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  unfold wave
  rw [mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add]
  simp [← Complex.exp_conj,map_ofNat]

lemma wave_nat (n : ℕ) : wave n = 1 := by
  unfold wave
  rw [show ↑(2*π*(n:ℝ)) * Complex.I = (n:ℂ) * (2*π*Complex.I) by push_cast; ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

lemma wave_zero : wave 0 = 1 := by simpa using wave_nat 0

lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_cts : Continuous wave := by unfold wave; fun_prop

def cotan (x : ℝ) := cos (π*x) / sin (π*x)
def scale (x : ℝ) : ℂ := 1/2 + (cotan x:ℂ) * Complex.I / 2

lemma sin_low {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    2/R ≤ sin (π*x) := by
  have aux (z : ℝ) (hz : 1/R ≤ z) (hl : z ≤ 1/2) : 2/R ≤ sin (π*z) := by
    have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
    have ht := Real.mul_le_sin (show 0 ≤ π*z by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hl pi_pos.le])
    rw [show (2:ℝ) / π * (π*z) = 2*z by field_simp] at ht
    rw [show (2:ℝ)/R = 2*(1/R) by ring]
    linarith
  rcases le_total x (1/2) with h|h
  · exact aux x hx h
  · have h' := aux (1-x) (by linarith) (by linarith)
    rwa [mul_sub,mul_one,Real.sin_pi_sub] at h'

lemma cotan_bound {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    |cotan x| ≤ R := by
  have hs := sin_low hR hx hy
  have hp : 0 < sin (π*x) := lt_of_lt_of_le (by positivity) hs
  rw [cotan,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [div_le_iff₀ hR] at hs
  linarith [abs_cos_le_one (π*x)]

lemma cotan_down {R x y : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (h : x ≤ y) (hy : y ≤ 1-1/R) :
    cotan y ≤ cotan x := by
  have h0 : 0 < 2/R := by positivity
  rw [cotan,cotan,div_le_div_iff₀ (h0.trans_le (sin_low hR (hx.trans h) hy))
    (h0.trans_le (sin_low hR hx (h.trans hy)))]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy1 : y ≤ 1 := by linarith [show 0 < 1/R by positivity]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ π*y-π*x from sub_nonneg.mpr (mul_le_mul_of_nonneg_left h pi_pos.le))
    (by nlinarith only [mul_le_mul_of_nonneg_left hy1 pi_pos.le,mul_nonneg pi_pos.le hx0.le])
  rw [Real.sin_sub] at hs
  linarith

lemma scale_id {x : ℝ} (hx : sin (π*x) ≠ 0) : scale x * (1-wave x) = 1 := by
  have hc : (sin (π*x) : ℂ)^2 + (cos (π*x) : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π*x)
  have hs : (sin (π*x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [scale,cotan,Complex.ofReal_div,wave,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,show 2*π*x = 2*(π*x) by ring,Real.sin_two_mul,Real.cos_two_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  field_simp
  linear_combination (2*(cos (π*x):ℂ)*Complex.I) * (-hc) -
    2 * (cos (π*x):ℂ)^2 * (sin (π*x):ℂ) * Complex.I_sq

lemma scale_bound {R x : ℝ} (hR : 1 ≤ R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    ‖scale x‖ ≤ R := by
  have hb := cotan_bound (by linarith : 0 < R) hx hy
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

lemma scale_change {x y : ℝ} (h : cotan y ≤ cotan x) :
    ‖scale y - scale x‖ = (cotan x - cotan y)/2 := by
  rw [show scale y - scale x = -((↑(cotan x - cotan y):ℂ)*Complex.I/2) by
    unfold scale; push_cast; ring, norm_neg,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
  norm_num

lemma step_sum (a b : ℕ) (h : a < b) (u v : ℕ → ℂ) :
    ∑ i ∈ Ico a b, u i * (v i - v (i+1)) =
      u a*v a - u (b-1)*v b + ∑ i ∈ Ico a (b-1), (u (i+1)-u i)*v (i+1) := by
  have hab : a ≤ b-1 := by omega
  have hm := sum_Ico_sub (fun i => u i * v i) hab
  have he (i : ℕ) : u i * (v i - v (i+1)) =
      (u (i+1)-u i)*v (i+1) - (u (i+1)*v (i+1) - u i*v i) := by ring
  have hp := sum_Ico_succ_top hab (fun i => u i*(v i - v (i+1)))
  rw [show b-1+1=b by omega] at hp
  rw [hp,sum_congr rfl (fun i _ => he i),sum_sub_distrib,hm]
  ring

lemma arc_sum {a b : ℕ} (hab : a ≤ b) {R : ℝ} (hR : 1 ≤ R) (y : ℕ → ℂ) (v : ℕ → ℝ)
    (hn : ∀ d, ‖y d‖ = 1)
    (hv : ∀ i ∈ Ico a b, 1/R ≤ v i ∧ v i ≤ 1-1/R ∧ y (i+1) = y i * wave (v i))
    (hm : ∀ i ∈ Ico a (b-1), v i ≤ v (i+1)) : ‖∑ i ∈ Ico a b, y i‖ ≤ 3*R := by
  rcases hab.eq_or_lt with hab|hab
  · rw [hab,Ico_self,sum_empty,norm_zero]; linarith
  have ha := hv a (mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hb := hv (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have hr : 0 < R := by linarith
  have he : (∑ i ∈ Ico a b, y i) =
      ∑ i ∈ Ico a b, scale (v i)*(y i - y (i+1)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hv i hi
    have hs := scale_id (x := v i) (ne_of_gt (lt_of_lt_of_le (by positivity) (sin_low hr h1 h2)))
    rw [h3,← mul_one_sub,mul_left_comm,hs,mul_one]
  rw [he,step_sum a b hab (fun i => scale (v i)) y]
  apply (norm_add_le _ _).trans
  have hA := scale_bound hR ha.1 ha.2.1
  have hB := scale_bound hR hb.1 hb.2.1
  have hE := norm_sub_le (scale (v a)*y a) (scale (v (b-1))*y b)
  rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one] at hE
  have hF : ‖∑ i ∈ Ico a (b-1), (scale (v (i+1))-scale (v i))*y (i+1)‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    have hchange : ∀ i ∈ Ico a (b-1), ‖(scale (v (i+1))-scale (v i))*y (i+1)‖ =
        (cotan (v i) - cotan (v (i+1)))/2 := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      rw [norm_mul, hn, mul_one, scale_change (cotan_down hr
        (hv i (mem_Ico.mpr ⟨hl,by omega⟩)).1 (hm i hi)
        (hv (i+1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2.1)]
    rw [sum_congr rfl hchange, ← sum_div,
      show (∑ i ∈ Ico a (b-1), (cotan (v i)-cotan (v (i+1)))) =
        cotan (v a)-cotan (v (b-1)) by
        have hh := sum_Ico_sub (fun i => cotan (v i)) (show a ≤ b-1 by omega)
        rw [sum_sub_distrib] at hh ⊢; linarith]
    linarith [(abs_le.mp (cotan_bound hr ha.1 ha.2.1)).2,
      (abs_le.mp (cotan_bound hr hb.1 hb.2.1)).1]
  linarith only [hE,hA,hB,hF]

def width (K : ℕ) := ⌈Real.sqrt K⌉₊
def lg (K d : ℕ) : ℝ := log K - log ((K:ℝ)-d)
structure Big (K : ℕ) (H R : ℝ) : Prop where
  h : 64 ≤ H
  r : 8 ≤ R
  k : H^2 = (K:ℝ)
  t : R^2 = H

variable {K d i j : ℕ} {H R s x y : ℝ}

lemma big_of (K : ℕ) (hk : 4096 ≤ K) : Big K (√K) (√(√K)) := by
  have hk' : (4096:ℝ) ≤ K := by exact_mod_cast hk
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)
  have hr := Real.sq_sqrt (Real.sqrt_nonneg (K:ℝ))
  have he : 64 ≤ √(K:ℝ) := by nlinarith [Real.sqrt_nonneg (K:ℝ)]
  exact ⟨he,by nlinarith [Real.sqrt_nonneg (√(K:ℝ))],hh,hr⟩

lemma Big.hp (h : Big K H R) : 0 < H := by linarith [h.h]
lemma Big.rp (h : Big K H R) : 0 < R := by linarith [h.r]
lemma Big.kp (h : Big K H R) : 0 < (K:ℝ) := by rw [← h.k]; exact pow_pos h.hp _
lemma Big.sqrtK (h : Big K H R) : √(K:ℝ) = H := by rw [← h.k,Real.sqrt_sq h.hp.le]
lemma Big.lt (h : Big K H R) (hd : d < width K) : (d:ℝ) < H := by
  rwa [← h.sqrtK,← Nat.lt_ceil]
lemma Big.width_lower (h : Big K H R) : H ≤ (width K:ℝ) := by
  rw [← h.sqrtK]; exact Nat.le_ceil _
lemma Big.width_upper (h : Big K H R) : (width K:ℝ) ≤ 2*H := by
  have hu : (width K:ℝ) < √K+1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (K:ℝ))
  linarith [h.h,h.sqrtK]
lemma Big.width_pos (h : Big K H R) : 0 < width K := by
  exact_mod_cast h.hp.trans_le h.width_lower
lemma Big.klarge (h : Big K H R) : 2*(H+1) < (K:ℝ) := by
  nlinarith [h.h,h.k]
lemma Big.denom (h : Big K H R) (hd : d < width K) : 0 < (K:ℝ)-d := by
  linarith [h.klarge,h.lt hd,h.hp]

def mass (K i : ℕ) : ℝ := 1/√((K:ℝ)-i)
def denom (K : ℕ) : ℝ := ∑ i ∈ range (width K), (mass K i)^2
lemma mass_nn (K i : ℕ) : 0 ≤ mass K i := by unfold mass; positivity

lemma Big.mass_lower (h : Big K H R) (hi : i < width K) : 1/H ≤ mass K i := by
  apply one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (h.denom hi))
  exact (Real.sqrt_le_sqrt (show (K:ℝ)-i ≤ K by simp)).trans_eq h.sqrtK

lemma Big.mass_upper (h : Big K H R) (hi : i < width K) : mass K i ≤ 2/H := by
  have hp := Real.sqrt_pos_of_pos (h.denom hi)
  rw [mass,div_le_div_iff₀ hp h.hp]
  have ha : H/2 ≤ √((K:ℝ)-i) := by
    rw [Real.le_sqrt' (by linarith [h.hp])]
    nlinarith [h.k,h.lt hi,h.klarge]
  linarith

lemma Big.denom_lb (h : Big K H R) : 1/H ≤ TopBlock.denom K := by
  unfold TopBlock.denom
  apply le_trans (b := ∑ _ ∈ range (width K), (1/H)^2)
  · rw [sum_const,card_range,nsmul_eq_mul,div_pow,one_pow,mul_one_div,
      div_le_div_iff₀ h.hp (pow_pos h.hp _)]
    nlinarith [mul_le_mul_of_nonneg_right h.width_lower h.hp.le]
  · exact sum_le_sum (fun _ hi => pow_le_pow_left₀
      (div_nonneg zero_le_one h.hp.le) (h.mass_lower (mem_range.mp hi)) _)

def osc (K : ℕ) (p : ℝ) (i : ℕ) := wave (((K:ℝ)+p)^2 * lg K i)
def amp (K : ℕ) (p : ℝ) := ∑ i ∈ range (width K), (mass K i:ℂ)*osc K p i

open MeasureTheory
open scoped Classical

def top (K : ℕ) := (Finset.Icc 1 K).filter (fun n : ℕ => (K:ℝ)-Real.sqrt K < n)
def tone (K n : ℕ) (p : ℝ) :=
  Complex.exp (Complex.I*Complex.ofReal (2*π*((K:ℝ)+p)^2*log ((K:ℝ)/n))) / (Real.sqrt n:ℂ)
def energy (K : ℕ) (p : ℝ) :=
  ‖∑ n ∈ top K, tone K n p‖^2 / (∑ n ∈ top K, 1/(n:ℝ))

lemma Big.index_lt (h : Big K H R) (hd : d < width K) : d < K := by
  exact_mod_cast (show (d:ℝ) < K by linarith [h.lt hd,h.klarge,h.hp])

lemma Big.reindex (h : Big K H R) {M : Type*} [AddCommMonoid M]
    {f g : ℕ → M} (he : ∀ i < width K, f i = g (K-i)) :
    ∑ i ∈ range (width K), f i = ∑ n ∈ top K, g n := by
  apply sum_bij' (fun i _ => K-i) (fun n _ => K-n)
  · intro i hi
    have hd := mem_range.mp hi
    have hu := h.index_lt hd
    rw [top,mem_filter,mem_Icc,Nat.cast_sub hu.le]
    exact ⟨⟨by omega,by omega⟩,by linarith [h.lt hd,h.sqrtK]⟩
  · intro n hn
    rw [top,mem_filter,mem_Icc] at hn
    rw [mem_range,width,Nat.lt_ceil,Nat.cast_sub hn.1.2]
    linarith [hn.2]
  · intro i hi
    exact Nat.sub_sub_self (h.index_lt (mem_range.mp hi)).le
  · intro n hn
    exact Nat.sub_sub_self (mem_Icc.mp (mem_filter.mp hn).1).2
  · exact fun i hi => he i (mem_range.mp hi)

lemma Big.den_eq (h : Big K H R) :
    TopBlock.denom K = ∑ n ∈ top K, 1/(n:ℝ) := by
  apply h.reindex
  intro i hi
  rw [mass,Nat.cast_sub (h.index_lt hi).le,div_pow,one_pow,Real.sq_sqrt (h.denom hi).le]

lemma Big.amp_eq (h : Big K H R) (p : ℝ) :
    amp K p = ∑ n ∈ top K, tone K n p := by
  apply h.reindex
  intro i hi
  rw [tone,Nat.cast_sub (h.index_lt hi).le,mass,Complex.ofReal_div,Complex.ofReal_one,osc,wave,
    Real.log_div h.kp.ne' (h.denom hi).ne',lg,mul_comm Complex.I,
    show 2*π*((K:ℝ)+p)^2*(log K-log ((K:ℝ)-i)) =
      2*π*(((K:ℝ)+p)^2*(log K-log ((K:ℝ)-i))) by ring]
  ring

def realTop (K : ℕ) := (Finset.Icc 1 K).filter (fun n => (K:ℝ)-Real.sqrt K < n)
def realEnergy (K : ℕ) (p : ℝ) :=
  ‖∑ n ∈ realTop K,
    Complex.exp (Complex.I * Complex.ofReal (2*π*((K:ℝ)+p)^2*log ((K:ℝ)/n))) /
      (Real.sqrt n:ℂ)‖^2 / (∑ n ∈ realTop K, 1/(n:ℝ))

lemma realTop_eq (K : ℕ) : realTop K = (top K).image (fun n : ℕ => (n:ℝ)) := by
  unfold realTop top
  simp only [Finset.bind_def,Finset.pure_def,Finset.sup_eq_biUnion,
    Finset.biUnion_singleton,Finset.filter_image]

lemma realEnergy_eq (K : ℕ) : realEnergy K = energy K := by
  funext p
  have hu : Set.InjOn (fun n : ℕ => (n:ℝ)) (top K : Set ℕ) := Nat.cast_injective.injOn
  rw [realEnergy,realTop_eq,sum_image hu,sum_image hu]
  rfl

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset
open scoped ComplexConjugate

def quad (k : ℕ) (x : ℝ) := (x-k)^2/(4*k)
def chirp (k d : ℕ) := wave (quad k d)
def complete (k : ℕ) := ∑ d ∈ range (2*k), chirp k d

lemma wave_int (n : ℤ) : wave n = 1 := by
  unfold wave
  rw [show ↑(2*π*(n:ℝ)) * Complex.I = (n:ℂ) * (2*π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

lemma wave_times (x : ℝ) (n : ℕ) : wave (x*n) = wave x ^ n := by
  induction n with
  | zero => simp [wave_zero]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,wave_add,ih,pow_succ]

lemma wave_lip (x y : ℝ) : ‖wave x - wave y‖ ≤ 8*|x-y| := by
  have he : wave x - wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [he,norm_mul,wave_norm,mul_one,wave,mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

lemma wave_ne {n m : ℕ} (hn : 0 < n) (h : n < m) : wave ((n:ℝ)/m) ≠ 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (hn.trans h)
  have ha : 1/(m:ℝ) ≤ (n:ℝ)/m := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) hp.le
  have hb : (n:ℝ)/m ≤ 1-1/(m:ℝ) := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hp,one_mul]
    exact_mod_cast h
  have hh := scale_id (x := (n:ℝ)/m)
    (ne_of_gt ((show (0:ℝ) < 2/m by positivity).trans_le (sin_low hp ha hb)))
  intro he
  rw [he,sub_self,mul_zero] at hh
  exact zero_ne_one hh

lemma orth {n m : ℕ} (hn : 0 < n) (h : n < m) :
    ∑ i ∈ range m, wave ((n:ℝ)/m)^i = 0 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (hn.trans h)
  have hh := geom_sum_mul (wave ((n:ℝ)/m)) m
  rw [← wave_times,div_mul_cancel₀ _ hp.ne',wave_nat,sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (wave_ne hn h))

variable {k i j : ℕ}

lemma chirp_period (hk : 0 < k) (i : ℕ) : chirp k (i+2*k) = chirp k i := by
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hu : quad k (↑(i+2*k:ℕ)) = quad k i + i := by
    unfold quad
    push_cast
    field_simp
    ring
  rw [chirp,hu,wave_add,wave_nat,mul_one,chirp]

lemma sum_shift (hk : 0 < k) (i : ℕ) :
    ∑ j ∈ range (2*k), chirp k (i+j) = complete k := by
  induction i with
  | zero => simp [complete]
  | succ i ih =>
    have h := sum_range_sub (fun j => chirp k (i+j)) (2*k)
    rw [sum_sub_distrib,chirp_period hk,add_zero,ih] at h
    simpa only [Nat.succ_eq_add_one,add_assoc,add_comm 1,sub_self] using
      (sub_eq_zero.mp (h.trans (sub_self _)))

lemma autocorr_term (hk : 0 < k) (i j : ℕ) :
    chirp k (i+j)*conj (chirp k i) =
      wave ((j:ℝ)^2/(4*k)-j/2)*wave ((j:ℝ)/((2*k:ℕ):ℝ))^i := by
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [chirp,chirp,← wave_sub,← wave_times,← wave_add]
  congr 1
  unfold quad
  push_cast
  field_simp
  ring

lemma autocorr (hk : 0 < k) (hj : j < 2*k) :
    ∑ i ∈ range (2*k), chirp k (i+j)*conj (chirp k i) =
      if j = 0 then ((2*k:ℕ):ℂ) else 0 := by
  by_cases h : j = 0
  · subst j
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,chirp,wave_norm]
  · simp only [autocorr_term hk,← mul_sum,orth (Nat.pos_of_ne_zero h) hj,mul_zero,ite_eq_right h]

lemma complete_sq (hk : 0 < k) : ‖complete k‖^2 = 2*(k:ℝ) := by
  have he : complete k*conj (complete k) = ((2*k:ℕ):ℂ) := by
    conv => lhs; rhs; rw [complete,map_sum]
    rw [mul_sum]
    trans ∑ i ∈ range (2*k), ∑ j ∈ range (2*k), chirp k (i+j)*conj (chirp k i)
    · apply sum_congr rfl
      intro i _
      rw [← sum_mul,sum_shift hk]
    · rw [sum_comm,sum_congr rfl (fun j hj => autocorr hk (mem_range.mp hj)),
        sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset

def frac (p : ℝ) := Int.fract (1/2-2*p)
def lengthScale (δ B R : ℝ) := 4*R/(δ*B)

structure Stage (K : ℕ) (H R p δ a B : ℝ) (q k L : ℕ) : Prop where
  big : Big K H R
  par : p ∈ Set.Icc (0:ℝ) 1
  dp : 0 < δ
  du : δ < 1/2
  a0 : 0 ≤ a
  a2 : a^2 = frac p
  al : δ ≤ a^2
  au : a^2 ≤ 1-δ
  b1 : 1 ≤ B
  large : 128*B ≤ δ*R
  ql : (q:ℝ) ≤ a*H
  qu : a*H < q+1
  kl : H/(4*a) ≤ k
  ku : (k:ℝ) < H/(4*a)+1
  ll : B*R ≤ L
  lu : (L:ℝ) < B*R+1

variable {K q k L : ℕ} {H R p δ a B : ℝ}
variable (h : Stage K H R p δ a B q k L)

include h

lemma Stage.ap : 0 < a := by nlinarith only [h.a0,h.al,h.dp]
lemma Stage.a1 : a ≤ 1 := by nlinarith only [h.au,h.dp]
lemma Stage.da : δ ≤ a := by nlinarith [h.al,h.a0,h.a1]
lemma Stage.ad : a ≤ 1-δ/2 := by nlinarith only [h.au,sq_nonneg (1-a)]
lemma Stage.bp : 0 < B := one_pos.trans_le h.b1
lemma Stage.br : 8 ≤ B*R := h.big.r.trans (le_mul_of_one_le_left h.big.rp.le h.b1)
lemma Stage.rb : 128*B ≤ R := h.large.trans
  (mul_le_of_le_one_left h.big.rp.le (by linarith [h.du]))
lemma Stage.dh : 128*(B*R) ≤ δ*H := by
  rw [← h.big.t]
  nlinarith only [mul_le_mul_of_nonneg_right h.large h.big.rp.le]
lemma Stage.bd : 128 ≤ δ*(B*R) := by
  have he := le_mul_of_one_le_left (mul_nonneg h.dp.le h.big.rp.le) h.b1
  nlinarith only [he,h.large,h.b1]

lemma Stage.left : L ≤ q := by
  have ht := mul_le_mul_of_nonneg_right h.da h.big.hp.le
  exact_mod_cast (show (L:ℝ) ≤ q by linarith only [h.dh,h.br,h.lu,h.qu,ht])

lemma Stage.right_real : (q:ℝ)+L ≤ H := by
  have ht := mul_le_mul_of_nonneg_right h.ad h.big.hp.le
  linarith only [h.dh,h.br,h.lu,h.ql,ht]

lemma Stage.right : q+L ≤ width K := by
  exact_mod_cast h.right_real.trans h.big.width_lower

lemma Stage.hl : H ≤ 4*a*k := by
  have ht := (div_le_iff₀ (mul_pos (by norm_num) h.ap)).mp h.kl
  linarith only [ht]

lemma Stage.hu : 4*a*k ≤ H+4 := by
  have ht := (lt_div_iff₀ (mul_pos (by norm_num) h.ap)).mp
    (show (k:ℝ)-1 < H/(4*a) by linarith only [h.ku])
  linarith only [ht,h.a1]

lemma Stage.h4 : H ≤ 4*k := by
  nlinarith only [h.hl,mul_le_mul_of_nonneg_right h.a1 (Nat.cast_nonneg (α := ℝ) k)]

lemma Stage.kp : 0 < (k:ℝ) := by linarith only [h.big.hp,h.h4]
lemma Stage.kn : 0 < k := by exact_mod_cast h.kp
lemma Stage.cut : L ≤ k := by
  have ht := mul_le_of_le_one_left h.big.hp.le (show δ ≤ 1 by linarith [h.du])
  exact_mod_cast (show (L:ℝ) ≤ k by linarith only [h.dh,h.br,h.lu,h.h4,ht])

lemma Stage.kd : 2*k*δ ≤ H := by
  nlinarith only [h.hu,h.big.h,mul_le_mul_of_nonneg_left h.da h.kp.le]

lemma Stage.scale_eq : 1/lengthScale δ B R = (δ*(B*R)/4)/H := by
  have hr := h.big.rp
  have hb := h.bp
  have hd := h.dp
  unfold lengthScale
  rw [← h.big.t]
  field_simp

lemma Stage.scale_one : 1 ≤ lengthScale δ B R := by
  have hd := h.dp
  have hb := h.bp
  rw [lengthScale,le_div_iff₀ (by positivity)]
  nlinarith only [h.rb,h.b1,mul_le_of_le_one_left hb.le
    (show δ ≤ 1 by linarith [h.du])]

lemma Stage.scale_gap : 1/lengthScale δ B R ≤ δ/2 := by
  rw [h.scale_eq,div_le_iff₀ h.big.hp]
  have hx := mul_le_of_le_one_left (show 0 ≤ B*R by linarith [h.br])
    (show δ ≤ 1 by linarith [h.du])
  linarith only [h.dh,hx,h.br]

lemma Stage.scale_half : 1/lengthScale δ B R ≤ 1/2 := by
  linarith only [h.scale_gap,h.du]

lemma Stage.scale_quad : 1/lengthScale δ B R ≤ (L:ℝ)/(2*k) := by
  have hk := h.kp
  rw [h.scale_eq,div_le_div_iff₀ h.big.hp (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h.kd (show 0 ≤ B*R by linarith [h.br]),
    mul_le_mul_of_nonneg_right h.ll h.big.hp.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) h.big.hp.le]

end TopBlock
end

noncomputable section
namespace TopBlock
open Finset Real

def edge (F : ℝ → ℝ) (u : ℝ) (i : ℕ) := F (i+1)-F i+u
def middle (F : ℝ → ℝ) (q L : ℕ) :=
  ∑ i ∈ Ico (q-L) (q+L), wave (F i)
def segment (F : ℝ → ℝ) (n : ℕ) := ∑ i ∈ range n, wave (F i)

variable {F D : ℝ → ℝ} {u T : ℝ} {m n i q L : ℕ}

lemma edge_pick (hd : ∀ x ∈ Set.Icc (m:ℝ) n, HasDerivAt F (D x) x)
    (hi : i ∈ Ico m n) (u : ℝ) :
    ∃ x ∈ Set.Ioo (i:ℝ) (i+1), edge F u i = D x+u := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  have hc : Set.Icc (i:ℝ) (i+1) ⊆ Set.Icc (m:ℝ) n :=
    Set.Icc_subset_Icc (by exact_mod_cast ha) (by exact_mod_cast hb)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F D
    (show (i:ℝ) < i+1 by linarith)
    (fun x hx => (hd x (hc hx)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hc (Set.Ioo_subset_Icc_self hx)))
  exact ⟨x,hx,by rw [edge,he,show (i:ℝ)+1-i=1 by ring,div_one]⟩

lemma subarc (hmn : m ≤ n) (ht : 1 ≤ T) (hu : wave u = 1)
    (hd : ∀ x ∈ Set.Icc (m:ℝ) n, HasDerivAt F (D x) x)
    (hD : MonotoneOn D (Set.Icc (m:ℝ) n))
    (hb : ∀ x ∈ Set.Icc (m:ℝ) n, 1/T ≤ D x+u ∧ D x+u ≤ 1-1/T) :
    ‖∑ i ∈ Ico m n, wave (F i)‖ ≤ 3*T := by
  apply arc_sum hmn ht _ (edge F u) (fun _ => wave_norm _)
  · intro i hi
    obtain ⟨x,hx,he⟩ := edge_pick hd hi u
    obtain ⟨ha,hc⟩ := mem_Ico.mp hi
    have hh := hb x ⟨le_trans (by exact_mod_cast ha : (m:ℝ) ≤ i) hx.1.le,
      hx.2.le.trans (by exact_mod_cast hc)⟩
    refine ⟨he ▸ hh.1,he ▸ hh.2,?_⟩
    rw [edge,wave_add _ u,hu,mul_one,← wave_add,add_sub_cancel,Nat.cast_succ]
  · intro i hi
    obtain ⟨ha,hc⟩ := mem_Ico.mp hi
    obtain ⟨x,hx,he⟩ := edge_pick (i := i) hd (mem_Ico.mpr ⟨ha,by omega⟩) u
    obtain ⟨y,hy,hf⟩ := edge_pick (i := i+1) hd (mem_Ico.mpr ⟨by omega,by omega⟩) u
    push_cast at hy
    have hxy := hx.2.le.trans hy.1.le
    have hm : (m:ℝ) ≤ x := (show (m:ℝ) ≤ i by exact_mod_cast ha).trans hx.1.le
    have hn : y ≤ (n:ℝ) := hy.2.le.trans
      (by exact_mod_cast (show i+1+1 ≤ n by omega))
    rw [he,hf]
    exact add_le_add_left (hD ⟨hm,hxy.trans hn⟩ ⟨hm.trans hxy,hn⟩ hxy) _

lemma exterior (hl : L ≤ q) (hr : q+L ≤ n) (ht : 1 ≤ T)
    (hd : ∀ x ∈ Set.Icc (0:ℝ) n, HasDerivAt F (D x) x)
    (hD : MonotoneOn D (Set.Icc (0:ℝ) n))
    (hb : ∀ x ∈ Set.Icc (0:ℝ) n,
      (x ≤ (q:ℝ)-L → 1/T ≤ D x+1 ∧ D x+1 ≤ 1-1/T) ∧
      ((q:ℝ)+L ≤ x → 1/T ≤ D x ∧ D x ≤ 1-1/T)) :
    ‖segment F n - middle F q L‖ ≤ 6*T := by
  have h1 : Set.Icc (↑(0:ℕ):ℝ) ↑(q-L:ℕ) ⊆ Set.Icc (0:ℝ) n :=
    Set.Icc_subset_Icc (by simp) (by exact_mod_cast (show q-L ≤ n by omega))
  have h2 : Set.Icc (↑(q+L:ℕ):ℝ) n ⊆ Set.Icc (0:ℝ) n :=
    Set.Icc_subset_Icc (by positivity) le_rfl
  have hl' := subarc (Nat.zero_le (q-L)) ht (by simpa using wave_nat 1 : wave 1 = 1)
    (fun x hx => hd x (h1 hx)) (hD.mono h1)
    (fun x hx => (hb x (h1 hx)).1 (by simpa [Nat.cast_sub hl] using hx.2))
  have hr' := subarc hr ht wave_zero (fun x hx => hd x (h2 hx)) (hD.mono h2)
    (fun x hx => by simpa using (hb x (h2 hx)).2 (by simpa using hx.1))
  have he : segment F n - middle F q L =
      (∑ i ∈ Ico 0 (q-L), wave (F i)) + ∑ i ∈ Ico (q+L) n, wave (F i) := by
    unfold segment middle
    rw [sum_Ico_eq_sub _ (by omega : q-L ≤ q+L),sum_Ico_eq_sub _ (Nat.zero_le _),
      sum_Ico_eq_sub _ hr,range_zero,sum_empty]
    ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hl' hr').trans (le_of_eq (by ring)))

variable {K k : ℕ} {H R p δ a B : ℝ}

lemma Stage.quad_tail (h : Stage K H R p δ a B q k L) :
    ‖complete k - middle (quad k) k L‖ ≤ 6*lengthScale δ B R := by
  have hk := h.kp
  have ht : 0 < 2*(k:ℝ) := by positivity
  have hc := h.cut
  let D := fun x : ℝ => (x-k)/(2*k)
  apply exterior (F := quad k) (D := D) (n := 2*k) hc (by omega) h.scale_one
  · intro x _
    have hu := (((hasDerivAt_id' x).sub_const (k:ℝ)).pow 2).div_const (4*k:ℝ)
    convert hu using 1
    · rfl
    unfold D
    norm_num
    field_simp
    ring
  · exact fun _ _ _ _ he => div_le_div_of_nonneg_right (sub_le_sub he le_rfl) ht.le
  · intro x hx
    push_cast at hx
    have hu := h.scale_quad
    have hb := h.scale_half
    have hd : -(1/2:ℝ) ≤ D x ∧ D x ≤ 1/2 := by
      unfold D
      rw [le_div_iff₀ ht,div_le_iff₀ ht]
      constructor <;> linarith [hx.1,hx.2]
    constructor
    · intro hx'
      have hs : D x ≤ -(L:ℝ)/(2*k) :=
        div_le_div_of_nonneg_right (by linarith) ht.le
      rw [neg_div] at hs
      constructor <;> linarith [hd.1]
    · intro hx'
      have hs : (L:ℝ)/(2*k) ≤ D x :=
        div_le_div_of_nonneg_right (by linarith) ht.le
      constructor <;> linarith [hd.2]

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset

def phase (K : ℕ) (p x : ℝ) :=
  ((K:ℝ)+p)^2 * (log K - log ((K:ℝ)-x)) -
  (((K:ℝ)+1/2+2*p+frac p)*x + x*(x-1)/2)

def velocity (K : ℕ) (p x : ℝ) :=
  (x+p)^2/((K:ℝ)-x)-frac p

lemma trim_wave (K : ℕ) (p : ℝ) (d : ℕ) :
    wave ((((K:ℝ)+1/2+2*p+frac p)*d + d*((d:ℝ)-1)/2)) = 1 := by
  have hu : wave ((K:ℝ)+1/2+2*p+frac p) = 1 := by
    have he : (K:ℝ)+1/2+2*p+frac p =
        (((K:ℤ)+1-⌊(1/2-2*p:ℝ)⌋:ℤ):ℝ) := by
      push_cast
      unfold frac Int.fract
      ring
    rw [he,wave_int]
  induction d with
  | zero => simp [wave_zero]
  | succ d ih =>
    rw [Nat.cast_succ,
      show ((K:ℝ)+1/2+2*p+frac p)*(d+1) + (d+1)*((d:ℝ)+1-1)/2 =
        ((K:ℝ)+1/2+2*p+frac p)*d + d*((d:ℝ)-1)/2 + ((K:ℝ)+1/2+2*p+frac p) + d by ring,
      wave_add,wave_add,ih,hu,wave_nat,mul_one,mul_one]

lemma osc_phase (K : ℕ) (p : ℝ) (d : ℕ) :
    osc K p d = wave (phase K p d) := by
  rw [phase,wave_sub,trim_wave,map_one,mul_one]
  rfl

variable {K q k L : ℕ} {H R p δ a B x y : ℝ}

lemma phase_deriv (p : ℝ) (hx : x < (K:ℝ)) :
    HasDerivAt (phase K p) (velocity K p x) x := by
  have hd := hasDerivAt_id' x
  have hn := (sub_pos.mpr hx).ne'
  have hf := ((((hd.const_sub (K:ℝ)).log hn).const_sub (log K)).const_mul
    (((K:ℝ)+p)^2)).sub ((hd.const_mul ((K:ℝ)+1/2+2*p+frac p)).add
    ((hd.mul (hd.sub_const 1)).div_const 2))
  convert hf using 1
  · rfl
  unfold velocity
  field_simp
  ring

lemma Big.width_sharp (h : Big K H R) : (width K:ℝ) ≤ H+1 := by
  have he : (width K:ℝ) < √K+1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (K:ℝ))
  linarith [h.sqrtK]

lemma Big.less (h : Big K H R) (hx : x ≤ H+1) : x < (K:ℝ) := by
  linarith only [h.klarge,h.hp,hx]

variable (h : Stage K H R p δ a B q k L)
include h

lemma Stage.mono : MonotoneOn (velocity K p) (Set.Icc 0 (width K:ℝ)) := by
  intro x hx y hy hxy
  have hyk := h.big.less (hy.2.trans h.big.width_sharp)
  have hh : 0 ≤ x+p := add_nonneg hx.1 h.par.1
  have ht := pow_le_pow_left₀ hh (add_le_add_left hxy p) 2
  apply sub_le_sub _ le_rfl
  exact (div_le_div_of_nonneg_right ht (sub_nonneg.mpr (hxy.trans hyk.le))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hyk)
      (sub_le_sub le_rfl hxy))

lemma Stage.approx (hx : 0 ≤ x) (hy : x ≤ H+1) :
    0 ≤ velocity K p x - ((x/H)^2-a^2) ∧
      velocity K p x - ((x/H)^2-a^2) ≤ 16/H := by
  have hp := h.big.hp
  have hk := h.big.kp
  have hd := sub_pos.mpr (h.big.less hy)
  have hr : (x/H)^2 ≤ 4 := by
    have hu : x/H ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [h.big.h])
    nlinarith only [hu,div_nonneg hx hp.le]
  have he : velocity K p x - ((x/H)^2-a^2) =
      (2*x*p+p^2+(x/H)^2*x)/((K:ℝ)-x) := by
    rw [velocity,h.a2,sub_sub_sub_cancel_right]
    rw [eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne',div_pow,h.big.k]
    field_simp
    ring
  rw [he]
  have hp0 := h.par.1
  refine ⟨by positivity,?_⟩
  have hnum : 2*x*p+p^2+(x/H)^2*x ≤ 8*H := by
    nlinarith only [hy,h.big.h,mul_le_mul_of_nonneg_right hr hx,
      mul_le_mul_of_nonneg_left h.par.2 hx, pow_le_pow_left₀ hp0 h.par.2 2]
  rw [div_le_div_iff₀ hd hp]
  nlinarith only [mul_le_mul_of_nonneg_right hnum hp.le,h.big.klarge,hy,h.big.k]

lemma Stage.velocity_dist (hx : 0 ≤ x) (hy : x ≤ H+1) :
    (x-a*H)*(x/H+a) ≤ H*velocity K p x ∧
    H*velocity K p x ≤ (x-a*H)*(x/H+a)+16 := by
  have hp := h.big.hp
  have he : (x-a*H)*(x/H+a) = H*((x/H)^2-a^2) := by field_simp; ring
  rw [he]
  obtain ⟨hl,hu⟩ := h.approx hx hy
  rw [le_div_iff₀ hp] at hu
  exact ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp hl) hp.le,by linarith only [hu]⟩

lemma Stage.borders (hx : 0 ≤ x) (hy : x ≤ H+1) :
    1/lengthScale δ B R ≤ velocity K p x+1 ∧ velocity K p x ≤ 1-1/lengthScale δ B R := by
  have hp := h.big.hp
  obtain ⟨hl,hu⟩ := h.approx hx hy
  have he : (x/H)^2 ≤ 1+3/H := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hp),
      show (1+3/H)*H^2 = H^2+3*H by field_simp]
    nlinarith only [pow_le_pow_left₀ hx hy 2,h.big.h]
  have hh : 19/H ≤ δ/2 := by
    rw [div_le_iff₀ hp]
    linarith only [h.dh,h.br]
  have hs := h.scale_gap
  constructor
  · linarith only [hs,hl,h.au,h.dp,sq_nonneg (x/H)]
  · linarith only [hs,hu,h.al,he,hh,show 19/H = 16/H+3/H by ring]

lemma Stage.outer (hx : x ∈ Set.Icc 0 (width K:ℝ)) :
    (x ≤ (q:ℝ)-L → 1/lengthScale δ B R ≤ velocity K p x+1 ∧
      velocity K p x+1 ≤ 1-1/lengthScale δ B R) ∧
    ((q:ℝ)+L ≤ x → 1/lengthScale δ B R ≤ velocity K p x ∧
      velocity K p x ≤ 1-1/lengthScale δ B R) := by
  have hp := h.big.hp
  have hy := hx.2.trans h.big.width_sharp
  obtain ⟨hl,hu⟩ := h.borders hx.1 hy
  obtain ⟨hs,ht⟩ := h.velocity_dist hx.1 hy
  have he : δ ≤ x/H+a := h.da.trans (le_add_of_nonneg_left (div_nonneg hx.1 hp.le))
  have hw : 1/lengthScale δ B R*H = δ*(B*R)/4 := by
    rw [h.scale_eq,div_mul_cancel₀ _ hp.ne']
  constructor
  · intro hm
    refine ⟨hl,?_⟩
    have hd : B*R ≤ a*H-x := by linarith only [h.ql,h.ll,hm]
    have hc := mul_le_mul hd he h.dp.le (by linarith only [hd,h.br])
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc,hw,ht,h.bd]
  · intro hm
    refine ⟨?_,hu⟩
    have hd : B*R-1 ≤ x-a*H := by linarith only [h.qu,h.ll,hm]
    have hc := mul_le_mul hd he h.dp.le (by linarith only [hd,h.br])
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc,hw,hs,h.bd,h.du]

lemma Stage.true_tail :
    ‖segment (phase K p) (width K) - middle (phase K p) q L‖ ≤ 6*lengthScale δ B R :=
  exterior h.left h.right h.scale_one
    (fun _ hx => phase_deriv p (h.big.less (hx.2.trans h.big.width_sharp))) h.mono
    (fun _ hx => h.outer hx)

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset

def band (q L : ℕ) := Set.Icc ((q:ℝ)-L) ((q:ℝ)+L)
def cost (B : ℝ) := 40+(B+2)^2
def deltaF (K : ℕ) (p : ℝ) (q k : ℕ) (x : ℝ) := phase K p x-(x-q)^2/(4*k)
def deltaD (K : ℕ) (p : ℝ) (q k : ℕ) (x : ℝ) := velocity K p x-(x-q)/(2*k)

lemma cost_pos (B : ℝ) : 0 < cost B := by unfold cost; positivity

variable {K q k L : ℕ} {H R p δ a B x y : ℝ}

lemma delta_deriv (p : ℝ) (q k : ℕ) (hx : x < (K:ℝ)) (hk : (k:ℝ) ≠ 0) :
    HasDerivAt (deltaF K p q k) (deltaD K p q k x) x := by
  have hu := (((hasDerivAt_id' x).sub_const (q:ℝ)).pow 2).div_const (4*k:ℝ)
  convert (phase_deriv p hx).sub hu using 1
  · rfl
  unfold deltaD
  norm_num
  field_simp
  ring

variable (h : Stage K H R p δ a B q k L)
include h

lemma Stage.band_info (hx : x ∈ band q L) :
    0 ≤ x ∧ x ≤ H ∧ |x-q| ≤ L ∧ |x-a*H| ≤ (B+2)*R := by
  have hl : (L:ℝ) ≤ q := by exact_mod_cast h.left
  have hr := h.right_real
  have hu := h.lu
  have hx1 := hx.1
  have hx2 := hx.2
  refine ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith only [h.qu,h.ql,hx1,hx2,hu,h.big.r]

lemma Stage.curve : 0 ≤ 2*a-H/(2*k) ∧ 2*a-H/(2*k) ≤ 8/H := by
  have hp := h.big.hp
  have hk := h.kp
  have he : 2*a-H/(2*k) = (4*a*k-H)/(2*k) := by field_simp; ring
  rw [he]
  constructor
  · exact div_nonneg (sub_nonneg.mpr h.hl) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith only [mul_le_mul_of_nonneg_right h.hu hp.le,h.h4]

lemma Stage.mismatch (hx : x ∈ band q L) :
    |(x-a*H)*(x/H+a) - H*((x-q)/(2*k))| ≤ (B+2)^2 + 2 + 8 := by
  obtain ⟨_,_,hl,ht⟩ := h.band_info hx
  have hp := h.big.hp
  have hr := h.big.rp
  have hb := h.bp
  have hk := h.kp
  have he : (x-a*H)*(x/H+a) - H*((x-q)/(2*k)) =
      (x-a*H)^2/H + 2*a*(q-a*H) + (2*a-H/(2*k))*(x-q) := by
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_of_nonneg (by positivity : 0 ≤ (x-a*H)^2/H),div_le_iff₀ hp,← h.big.t]
      have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs,mul_pow] at hs
      rw [h.big.t]
      exact hs.trans_eq (by rw [h.big.t])
    · rw [abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) h.ap)]
      have h1 : |(q:ℝ)-a*H| ≤ 1 := abs_le.mpr ⟨by linarith [h.qu],by linarith [h.ql]⟩
      nlinarith only [mul_le_mul_of_nonneg_left h1 h.a0,h.a1]
  · rw [abs_mul,abs_of_nonneg h.curve.1]
    have hm : |x-q| ≤ H := hl.trans (by linarith only [h.right_real,Nat.cast_nonneg (α := ℝ) q])
    exact (mul_le_mul h.curve.2 hm (abs_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hp.ne')

lemma Stage.delta_bound (hx : x ∈ band q L) :
    |deltaD K p q k x| ≤ cost B/H := by
  have hp := h.big.hp
  obtain ⟨h1,h2,_⟩ := h.band_info hx
  obtain ⟨hl,hu⟩ := h.velocity_dist h1 (by linarith)
  obtain ⟨he,hf⟩ := abs_le.mp (h.mismatch hx)
  rw [deltaD,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul]
  unfold cost
  rw [abs_le]
  constructor <;> linarith only [hl,hu,he,hf]

lemma Stage.phase_local (hx : x ∈ band q L) :
    |phase K p x - (phase K p q+(x-q)^2/(4*k))| ≤ cost B*(B+1)/R := by
  have hp := h.big.hp
  have hr := h.big.rp
  have h1 : (q:ℝ) ∈ band q L := by
    have hl := Nat.cast_nonneg (α := ℝ) L
    exact ⟨by linarith,by linarith⟩
  have hc : Convex ℝ (band q L) := convex_Icc _ _
  have hd : ∀ z ∈ band q L, HasDerivWithinAt (deltaF K p q k)
      (deltaD K p q k z) (band q L) z := by
    intro z hz
    obtain ⟨_,hm,_⟩ := h.band_info hz
    exact (delta_deriv p q k (h.big.less (by linarith)) h.kp.ne').hasDerivWithinAt
  have ht := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun z hz => by rw [Real.norm_eq_abs]; exact h.delta_bound hz) h1 hx
  simp only [Real.norm_eq_abs,deltaF,sub_self,show (0:ℝ)^2 = 0 by norm_num,
    zero_div,sub_zero] at ht
  rw [show phase K p x - (phase K p q+(x-q)^2/(4*k)) =
    phase K p x-(x-q)^2/(4*k)-phase K p q by ring]
  apply ht.trans
  have hu : |x-q| ≤ (B+1)*R := (h.band_info hx).2.2.1.trans
    (by linarith only [h.lu,h.big.r])
  apply (mul_le_mul_of_nonneg_left hu (div_nonneg (cost_pos B).le hp.le)).trans
  exact le_of_eq (by rw [← h.big.t]; field_simp)

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset

def den (K : ℕ) (H : ℝ) := H^2 * denom K
def whole (K : ℕ) (p H : ℝ) := (H:ℂ) * amp K p

variable {K i : ℕ} {H R p : ℝ}

lemma Big.m_scaled (h : Big K H R) (hi : i < width K) :
    1 ≤ H*mass K i ∧ (H*mass K i)^2 ≤ 1+2/H := by
  have hp := h.hp
  have hh := h.denom hi
  constructor
  · rw [mul_comm,← div_le_iff₀ hp]
    exact h.mass_lower hi
  · rw [mul_pow,h.k,mass,div_pow,one_pow,Real.sq_sqrt hh.le,mul_one_div,
      div_le_iff₀ hh,add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',
      le_div_iff₀ hp]
    nlinarith only [h.lt hi,h.k,h.h,mul_lt_mul_of_pos_right (h.lt hi) hp]

lemma Big.den_lower (h : Big K H R) : H ≤ den K H := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h.denom_lb (sq_nonneg _))
  have hp := h.hp
  exact le_of_eq (by field_simp)

lemma Big.den_upper (h : Big K H R) : den K H ≤ H + 5 := by
  rw [den,TopBlock.denom,mul_sum]
  apply le_trans (b := ∑ _ ∈ range (width K), (1+2/H))
  · refine sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact (h.m_scaled (mem_range.mp hi)).2
  rw [sum_const,card_range,nsmul_eq_mul,mul_add,mul_one,← mul_div_assoc]
  have ht : (width K:ℝ)*2/H ≤ 4 := by
    rw [div_le_iff₀ h.hp]
    linarith only [h.width_upper]
  linarith only [h.width_sharp,ht]

lemma Big.whole_error (h : Big K H R) (p : ℝ) :
    ‖whole K p H - segment (phase K p) (width K)‖ ≤ 4 := by
  rw [whole,amp,segment,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ range (width K), 2/H)
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := h.m_scaled (mem_range.mp hi)
    rw [← osc_phase,← mul_assoc,← sub_one_mul,norm_mul,osc,wave_norm,mul_one,
      ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith only [hl,hu]
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ h.hp]
  linarith only [h.width_upper]

lemma Big.energy_whole (h : Big K H R) (p : ℝ) : energy K p = ‖whole K p H‖^2/den K H := by
  have hp := h.hp
  rw [energy,← h.amp_eq,← h.den_eq,whole,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,mul_pow,den,mul_div_mul_left _ _ (sq_pos_of_pos hp).ne']

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset

def bill (B : ℝ) := 16*cost B*(B+1)^2 + 4

lemma middle_eq (F : ℝ → ℝ) {q L : ℕ} (h : L ≤ q) :
    middle F q L = ∑ i ∈ range (2*L), wave (F (↑(q-L+i:ℕ))) := by
  rw [middle,sum_Ico_eq_sum_range,show q+L-(q-L)=2*L by omega]

variable {K q k L i : ℕ} {H R p δ a B : ℝ}
variable (h : Stage K H R p δ a B q k L)
include h

lemma Stage.align_one (hi : i < 2*L) :
    ‖wave (phase K p (↑(q-L+i:ℕ))) -
      wave (phase K p q)*wave (quad k (↑(k-L+i:ℕ)))‖ ≤ 8*(cost B*(B+1)/R) := by
  have he : (↑(q-L+i:ℕ):ℝ) ∈ band q L := by
    rw [band,Set.mem_Icc,Nat.cast_add,Nat.cast_sub h.left]
    have ht : (i:ℝ) < 2*L := by exact_mod_cast hi
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hu : (↑(q-L+i:ℕ):ℝ)-q = (↑(k-L+i:ℕ):ℝ)-k := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub h.left,Nat.cast_sub h.cut]
    ring
  rw [← wave_add,quad,← hu]
  exact (wave_lip _ _).trans (mul_le_mul_of_nonneg_left (h.phase_local he) (by norm_num))

lemma Stage.align :
    ‖middle (phase K p) q L - wave (phase K p q)*middle (quad k) k L‖ ≤
      16*cost B*(B+1)^2 := by
  have hr := h.big.rp
  have hb := h.bp
  have hc := cost_pos B
  rw [middle_eq _ h.left,middle_eq _ h.cut,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun _ hi => h.align_one (mem_range.mp hi))).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right (show 2*(L:ℝ) ≤ 2*((B+1)*R)
    by linarith only [h.lu,h.big.r]) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma Stage.raw_error :
    |‖whole K p H‖ - ‖complete k‖| ≤ 12*lengthScale δ B R + bill B := by
  have h0 := (abs_norm_sub_norm_le _ _).trans (h.big.whole_error p)
  have h1 := (abs_norm_sub_norm_le _ _).trans h.true_tail
  have h2 := (abs_norm_sub_norm_le _ _).trans h.align
  rw [norm_mul,wave_norm,one_mul] at h2
  have h3 := (abs_norm_sub_norm_le _ _).trans h.quad_tail
  rw [abs_le] at h0 h1 h2 h3 ⊢
  unfold bill
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

lemma Stage.reference : ‖complete k‖ ≤ R/δ := by
  have hk := complete_sq h.kn
  have hd := h.dp
  have hh := h.big.hp
  have hr := h.big.rp
  have hl : (2:ℝ)*k*δ^2 ≤ H := by
    have hd2 : δ^2 ≤ δ := by nlinarith only [h.dp,h.du]
    exact (mul_le_mul_of_nonneg_left hd2 (by positivity)).trans h.kd
  rw [le_div_iff₀ hd]
  apply le_of_sq_le_sq _ hr.le
  rw [mul_pow,hk,h.big.t]
  exact hl

lemma Stage.reference_error : |2*(k:ℝ) - den K H*(1/(2*a))| ≤ 5/δ := by
  have ha := h.ap
  have hd := h.dp
  have he : 2*(k:ℝ) - den K H*(1/(2*a)) = (4*a*k-den K H)/(2*a) := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*a)]
  have ht : |4*a*k-den K H| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith only [h.big.den_lower,h.big.den_upper,h.hl,h.hu]
  exact (div_le_div_of_nonneg_right ht (by positivity)).trans
    (div_le_div_of_nonneg_left (by norm_num) hd (by linarith only [h.da,h.ap]))

end TopBlock
end

noncomputable section
namespace TopBlock
open Real Finset

variable {K q k L : ℕ} {H R p δ a B η ε : ℝ}

lemma Stage.precise (h : Stage K H R p δ a B q k L)
    (hb : 96 ≤ δ*η*B) (hr : 2*bill B ≤ η*R) :
    |‖whole K p H‖ - ‖complete k‖| ≤ η*R := by
  have hd := h.dp
  have hu := h.bp
  have he : 12*lengthScale δ B R ≤ η*R/2 := by
    rw [lengthScale,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb h.big.rp.le]
  exact h.raw_error.trans (by linarith only [he,hr])

lemma Stage.squares (h : Stage K H R p δ a B q k L)
    (_he : 0 < ε) (_hη : 0 < η) (h1 : η ≤ 1) (hε : 6*η ≤ ε*δ)
    (hb : 96 ≤ δ*η*B) (hr : 2*bill B ≤ η*R) :
    |‖whole K p H‖^2 - 2*k| ≤ ε/2 * H := by
  have hp := h.big.rp
  have hd := h.dp
  have ht := h.precise hb hr
  have hu : ‖whole K p H‖+‖complete k‖ ≤ 3*R/δ := by
    have hl : η*R ≤ R/δ := by
      apply (mul_le_of_le_one_left hp.le h1).trans
      exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hp.le (by linarith [h.du]))
    linarith only [h.reference,(abs_le.mp ht).2,hl,show 3*R/δ = 3*(R/δ) by ring]
  rw [← complete_sq h.kn,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul hu ht (abs_nonneg _) (by positivity)).trans
  rw [← h.big.t]
  field_simp
  linarith only [hε]

lemma Stage.final_bound (h : Stage K H R p δ a B q k L)
    (he : 0 < ε) (hη : 0 < η) (h1 : η ≤ 1) (hε : 6*η ≤ ε*δ)
    (hb : 96 ≤ δ*η*B) (hr : 2*bill B ≤ η*R) (hh : 10 ≤ ε*δ*H) :
    |realEnergy K p - 1/(2*Real.sqrt (frac p))| ≤ ε := by
  have hp := h.big.hp
  have hd := h.dp
  have hh' : 5/δ ≤ ε/2*H := by rw [div_le_iff₀ hd]; linarith only [hh]
  have hD := hp.trans_le h.big.den_lower
  rw [realEnergy_eq,h.big.energy_whole,← h.a2,Real.sqrt_sq h.a0,
    div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD]
  have ht := h.squares he hη h1 hε hb hr
  have hu := h.reference_error.trans hh'
  rw [abs_le] at ht hu ⊢
  constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,mul_le_mul_of_nonneg_left h.big.den_lower he.le]

lemma pick_stage (h : Big K H R) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < δ) (hu : δ < 1/2) (hl : δ ≤ frac p) (ht : frac p ≤ 1-δ)
    (hb : 1 ≤ B) (hr : 128*B ≤ δ*R) :
    ∃ a q k L, Stage K H R p δ a B q k L := by
  let a := Real.sqrt (frac p)
  have ha : 0 < a := Real.sqrt_pos_of_pos (hd.trans_le hl)
  have hs : a^2 = frac p := Real.sq_sqrt (hd.le.trans hl)
  have hh := h.hp
  have hg := h.rp
  refine ⟨a,⌊a*H⌋₊,⌈H/(4*a)⌉₊,⌈B*R⌉₊,h,hp,hd,hu,ha.le,hs,hs.symm ▸ hl,hs.symm ▸ ht,
    hb,hr,Nat.floor_le (by positivity),Nat.lt_floor_add_one _,Nat.le_ceil _,
    Nat.ceil_lt_add_one (by positivity),Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity)⟩

lemma sufficient (hd : 0 < δ) (he : 0 < ε) :
    ∃ η B V : ℝ, 0 < η ∧ η ≤ 1 ∧ 6*η ≤ ε*δ ∧ 1 ≤ B ∧ 96 ≤ δ*η*B ∧
      1 ≤ V ∧ 128*B ≤ δ*V ∧ 2*bill B ≤ η*V ∧ 10 ≤ ε*δ*V := by
  let η := min 1 (ε*δ/6)
  have hη : 0 < η := lt_min one_pos (by positivity)
  let B := max 1 (96/(δ*η))
  let V := max 1 (max (128*B/δ) (max (2*bill B/η) (10/(ε*δ))))
  have hh : max (128*B/δ) (max (2*bill B/η) (10/(ε*δ))) ≤ V := le_max_right _ _
  have hg : max (2*bill B/η) (10/(ε*δ)) ≤ V := (le_max_right _ _).trans hh
  refine ⟨η,B,V,hη,min_le_left _ _,?_,le_max_left _ _,?_,le_max_left _ _,?_,?_,?_⟩
  · linarith only [show η ≤ ε*δ/6 from min_le_right _ _]
  · rw [mul_comm (δ*η)]
    exact (div_le_iff₀ (by positivity : 0 < δ*η)).mp (le_max_right _ _)
  · rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp ((le_max_left _ _).trans hh)
  · rw [mul_comm η]
    exact (div_le_iff₀ hη).mp ((le_max_left _ _).trans hg)
  · rw [mul_comm (ε*δ)]
    exact (div_le_iff₀ (mul_pos he hd)).mp ((le_max_right _ _).trans hg)

lemma solution (δ ε : ℝ) (hd : 0 < δ) (hu : δ < 1/2) (he : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ K : ℕ, N ≤ K → ∀ p ∈ Set.Icc (0:ℝ) 1,
      δ ≤ frac p → frac p ≤ 1-δ → |realEnergy K p - 1/(2*Real.sqrt (frac p))| ≤ ε := by
  obtain ⟨η,B,V,hη,h1,hε,hb,h96,hv,h128,h2,h10⟩ := sufficient hd he
  refine ⟨max 4096 ⌈(V^2)^2⌉₊,by omega,?_⟩
  intro K hK p hp hl ht
  obtain ⟨hk,hm⟩ := max_le_iff.mp hK
  have h := big_of K hk
  have hx : (V^2)^2 ≤ (K:ℝ) := Nat.ceil_le.mp hm
  have hy := Real.le_sqrt_of_sq_le hx
  have hz := Real.le_sqrt_of_sq_le hy
  obtain ⟨a,q,k,L,hg⟩ := pick_stage h hp hd hu hl ht hb
    (h128.trans (mul_le_mul_of_nonneg_left hz hd.le))
  exact hg.final_bound he hη h1 hε h96 (h2.trans (mul_le_mul_of_nonneg_left hz hη.le))
    (h10.trans (mul_le_mul_of_nonneg_left (show V ≤ √(K:ℝ) by nlinarith only [hv,hy])
      (mul_pos he hd).le))

end TopBlock
end

theorem Conjectures.TriangleLogSaving.Am82a : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let I := fun K : ℕ => (Finset.Icc 1 K).filter (fun n => (K:ℝ)-Real.sqrt K < n)
let C := fun (K : ℕ) (p : ℝ) =>
 let t := 2*Real.pi*((K:ℝ)+p)^2
 let A := ∑ n ∈ I K, e (t*Real.log ((K:ℝ)/n)) / (Real.sqrt n:ℂ)
 ‖A‖^2 / (∑ n ∈ I K, 1/(n:ℝ))
let α := fun p : ℝ => Int.fract (1/2-2*p)

∀ δ ε : ℝ, 0 < δ → δ < 1/2 → 0 < ε → ∃ N : ℕ, 2 ≤ N ∧
 ∀ K : ℕ, N ≤ K → ∀ p ∈ Set.Icc (0:ℝ) 1, δ ≤ α p → α p ≤ 1-δ →
 |C K p - 1/(2*Real.sqrt (α p))| ≤ ε
) := by
  exact TopBlock.solution

