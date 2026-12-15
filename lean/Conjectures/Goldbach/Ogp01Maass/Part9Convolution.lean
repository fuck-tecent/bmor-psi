import Conjectures.Goldbach.Ogp01Maass.ShortMass
import Conjectures.Goldbach.Ogp01Maass.Part4Pairs

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace MaassReduction

def linePairs (I : Finset ℕ) (h : ℤ) (p r k : ℕ) :=
  (I ×ˢ I).filter (fun uv => 0 < (uv.1:ℤ) + h ∧ (uv.1:ℤ) + h ≤ (p:ℤ) * k ∧
    0 < (uv.2:ℤ) + h ∧ (r:ℤ) * uv.1 - (p:ℤ) * uv.2 = ((p:ℤ)-r)*h)

def width (X : ℝ) := ⌊X / ceilingZ X ^ 12⌋₊

def taper (l u d n : ℕ) : ℝ :=
  Real.smoothTransition (((n:ℝ)-l)/d) * Real.smoothTransition (((u:ℝ)-n)/d)

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

def fullLine (X : ℝ) (p r : ℕ) (b : ℤ) :=
  ((Icc 1 ⌊2*X⌋₊) ×ˢ (Icc 1 ⌊2*X⌋₊)).filter (fun uv =>
    (r:ℤ)*uv.1 - (p:ℤ)*uv.2 = b)

def smoothWeight (X : ℝ) (l u : ℕ) (uv : ℕ × ℕ) : ℂ :=
  ((taper l u (width X) uv.1 * Real.smoothTransition (2 - (uv.2:ℝ) / X) : ℝ) : ℂ)

-- Use the corrected positive exponent on the two dilations.
-- With z = ceilingZ X the derivative parameter is O(z^12). Taking
-- U = V = 2zX and epsilon = 1/100 gives O(z^16 X^(23/25)).
def ConvolutionInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
  Form χ f a →
    ∀ᶠ X : ℝ in atTop, ∀ p r : ℕ, p ∈ pool X → r ∈ pool X → p ≠ r →
      ∀ b : ℤ, b ≠ 0 → ∀ l u : ℕ, 1 ≤ l → l ≤ u → (u:ℝ) ≤ X →
      ‖∑ uv ∈ fullLine X p r b, smoothWeight X l u uv * (a uv.1 * conj (a uv.2))‖ ≤
        X / (4 * ceilingZ X ^ 4)

lemma scales : ∀ᶠ X : ℝ in atTop, 0 < width X ∧ 32 ≤ ceilingZ X := by
  have hy := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hy.eventually_ge_atTop 4, eventually_gt_atTop 1,
    hy.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 32)]
    with X hY hx hg
  let y := Real.log (Real.log X)
  change 4 ≤ y at hY
  change 32 ≤ Real.exp y / y^2 at hg
  rw [show Real.exp y = Real.log X from Real.exp_log (Real.log_pos hx)] at hg
  constructor
  · apply Nat.floor_pos.mpr
    rw [ceilingZ, le_div_iff₀ (pow_pos (Real.exp_pos _) _),one_mul]
    change Real.exp (Real.log X / y^2) ^ 12 ≤ X
    rw [← Real.exp_nat_mul, ← Real.log_le_log_iff (Real.exp_pos _) (by linarith), Real.log_exp,
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.log_pos hx).le
  · exact hg.trans (le_trans (by linarith) (Real.add_one_le_exp _))

namespace Harcos

open scoped ContDiff Topology

-- A pair of these one-variable bounds gives the mixed derivative
-- hypothesis by multiplication, with constants depending only on the orders.
def Test (D : ℕ → ℝ) (M U : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∀ i : ℕ, ∀ x : ℝ, 0 < x →
    (1+x/U) * (x^i * |iteratedDeriv i w x|) ≤ D i * M^i

def ramp (a b x : ℝ) := Real.smoothTransition (b + a*x)

lemma ramp_smooth (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

lemma transition_bound : ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
    ∀ n x, |iteratedDeriv n Real.smoothTransition x| ≤ C n := by
  have hb (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |iteratedDeriv n Real.smoothTransition x| ≤ c := by
    have hc : Continuous (iteratedDeriv n Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv n (by simp)
    obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0:ℝ) 1) hc.continuousOn
    refine ⟨max 1 c, by positivity, fun x => ?_⟩
    by_cases h : x ∈ Set.Icc (0:ℝ) 1
    · exact (show |iteratedDeriv n Real.smoothTransition x| ≤ c by
        simpa only [Real.norm_eq_abs] using hc' x h).trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    rcases lt_or_ge x 0 with hx | hx
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
        (gt_mem_nhds hx).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
      simp
    · have hx' : 1 < x := lt_of_not_ge (fun h' => h ⟨hx,h'⟩)
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
        (lt_mem_nhds hx').mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
      rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
      split <;> norm_num
  choose C hC h using hb
  exact ⟨C,hC,h⟩

lemma ramp_bound {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
    (h : ∀ n x, |iteratedDeriv n Real.smoothTransition x| ≤ C n)
    {a x M : ℝ} (hx : 0 ≤ x) (ha : x * |a| ≤ M) (b : ℝ) (n : ℕ) :
    x^n * |iteratedDeriv n (ramp a b) x| ≤ C n * M^n := by
  have hc : ContDiff ℝ n (fun y => Real.smoothTransition (b + y)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  change x^n * |iteratedDeriv n (fun t => (fun y => Real.smoothTransition (b+y)) (a*t)) x| ≤ _
  rw [iteratedDeriv_comp_const_mul hc, iteratedDeriv_comp_const_add, abs_mul, abs_pow,
    ← mul_assoc, ← mul_pow, mul_comm]
  exact mul_le_mul (h n _) (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (hC n)

def productBound (C : ℕ → ℝ) (n : ℕ) :=
  2 * ∑ i ∈ range (n+1), (n.choose i:ℝ) * C i * C (n-i)

set_option maxHeartbeats 600000 in
lemma ramp_product {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
    (h : ∀ n x, |iteratedDeriv n Real.smoothTransition x| ≤ C n)
    {M U R a b c d : ℝ} (hM : 0 ≤ M) (hU : 0 < U) (hR : R ≤ U)
    (ha : R * |a| ≤ M) (hc : R * |c| ≤ M)
    (hs : ∀ x, R < x → ramp a b x * ramp c d x = 0) :
    Test (productBound C) M U (ramp a b * ramp c d) := by
  refine ⟨(ramp_smooth a b).mul (ramp_smooth c d), ?_⟩
  intro n x hx
  have ht : 0 ≤ productBound C n := by
    unfold productBound
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hC _))
  by_cases hr : x ≤ R
  · have h1 : 1 + x/U ≤ 2 := by linarith [(div_le_one hU).mpr (hr.trans hR)]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [productBound, mul_assoc, iteratedDeriv_mul
      ((ramp_smooth a b).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
      ((ramp_smooth c d).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have he (z : ℝ) : z^n = z^i * z^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hin]
    have h₁ := ramp_bound hC h hx.le
      ((mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans ha) b i
    have h₂ := ramp_bound hC h hx.le
      ((mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans hc) d (n-i)
    rw [abs_mul,abs_mul, Nat.abs_cast,he x,he M]
    convert mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
      (mul_nonneg (hC _) (by positivity))) (Nat.cast_nonneg (α := ℝ) (n.choose i)) using 1 <;> ring
  · have he : ramp a b * ramp c d =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (lt_mem_nhds (lt_of_not_ge hr)).mono fun y hy => hs y hy
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    simpa using (mul_nonneg ht (pow_nonneg hM n))

def left (r l u d : ℝ) :=
  ramp (1/(r*d)) (-(l/d)) * ramp (-(1/(r*d))) (u/d)

def right (p X : ℝ) :=
  ramp 0 1 * ramp (-(1/(p*X))) 2

lemma left_eval {r : ℝ} (hr : 0 < r) (l u d t : ℝ) (hd : 0 < d) :
    left r l u d (r*t) =
      Real.smoothTransition ((t-l)/d) * Real.smoothTransition ((u-t)/d) := by
  simp only [left,Pi.mul_apply,ramp]
  rw [show -(l/d) + 1/(r*d)*(r*t) = (t-l)/d by
        field_simp; ring,
      show u/d + -(1/(r*d))*(r*t) = (u-t)/d by
        field_simp; ring]

lemma right_eval {p X : ℝ} (hp : 0 < p) (hX : 0 < X) (t : ℝ) :
    right p X (p*t) = Real.smoothTransition (2-t/X) := by
  simp only [right,Pi.mul_apply,ramp,zero_mul,add_zero,Real.smoothTransition.one,one_mul]
  rw [show 2 + -(1/(p*X))*(p*t) = 2-t/X by field_simp; ring]

lemma width_cost {X : ℝ} (hd : 0 < width X) :
    X / (width X : ℝ) ≤ 2 * ceilingZ X ^ 12 := by
  have hz : 0 < ceilingZ X := Real.exp_pos _
  have hd' : (1:ℝ) ≤ width X := by exact_mod_cast hd
  have ht : X / ceilingZ X ^ 12 < (width X:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := (div_le_iff₀ (by positivity : 0 < ceilingZ X ^ 12)).mp
    (ht.le.trans (show (width X:ℝ)+1 ≤ 2*width X by linarith))
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma weight_tests : ∃ D : ℕ → ℝ, ∀ X : ℝ, 0 < X → 0 < width X → 1 ≤ ceilingZ X →
    ∀ p r : ℕ, p ∈ pool X → r ∈ pool X → ∀ l u : ℕ, (u:ℝ) ≤ X →
    let M := 2 * ceilingZ X ^ 12
    let U := 2 * ceilingZ X * X
    Test D M U (left r l u (width X)) ∧ Test D M U (right p X) := by
  obtain ⟨C,hC,h⟩ := transition_bound
  refine ⟨productBound C, ?_⟩
  intro X hX hd hz p r hp hr l u hu
  dsimp only
  obtain ⟨hp',_,hpz⟩ := pool_mem hp
  obtain ⟨hr',_,hrz⟩ := pool_mem hr
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr'.pos
  have hd0 : (0:ℝ) < width X := by positivity
  have hz0 := zero_lt_one.trans_le hz
  have ht : (r:ℝ)*X*|1/((r:ℝ)*width X)| ≤ 2 * ceilingZ X ^ 12 := by
    rw [abs_of_pos (by positivity),show (r:ℝ)*X*(1/(r*width X:ℝ)) = X/width X by field_simp]
    exact width_cost hd
  constructor
  · refine ramp_product hC h (by positivity) (by positivity) ?_ ht (by rw [abs_neg]; exact ht) ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) hX.le
    · intro x hx
      have hx' := (lt_div_iff₀' hr0).mpr hx
      have he := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu.trans hx'.le)) hd0.le)
      rw [show x = (r:ℝ)*(x/r) from (mul_div_cancel₀ _ hr0.ne').symm]
      change left r l u (width X) _ = 0
      rw [left_eval hr0 _ _ _ _ hd0,he,mul_zero]
  · refine ramp_product hC h (R := (p:ℝ)*(2*X)) (by positivity) (by positivity) ?_ ?_ ?_ ?_
    · rw [mul_left_comm,← mul_assoc]
      gcongr
    · rw [abs_zero,mul_zero]; positivity
    · rw [abs_neg,abs_of_pos (by positivity),show (p:ℝ)*(2*X)*(1/(p*X:ℝ)) = 2 by field_simp]
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hz)
    · intro x hx
      have hx' := (lt_div_iff₀' hp0).mpr hx
      rw [show x = (p:ℝ)*(x/p) from (mul_div_cancel₀ _ hp0.ne').symm]
      change right p X _ = 0
      rw [right_eval hp0 hX]
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hX).mpr hx'.le))

-- Harcos, Theorem 1, with the positive dilation exponent in the 2023 erratum.
def price (M A U V : ℝ) : ℝ :=
  M^(11/10:ℝ) * A^(1/10:ℝ) * (U+V)^(1/10:ℝ) * (U*V)^(2/5+1/100:ℝ)

set_option maxHeartbeats 500000 in
lemma price_bound {X z p r : ℝ} (hx : 0 < X) (hz : 1 ≤ z)
    (hp : 0 < p) (hr : 0 < r) (hpz : p ≤ z) (hrz : r ≤ z) :
    price (2*z^12) (r*p) (2*z*X) (2*z*X) ≤ 2^3 * z^16 * X^(23/25:ℝ) := by
  have hz' := zero_lt_one.trans_le hz
  calc
    _ ≤ price (2*z^12) (z*z) (2*z*X) (2*z*X) := by
      unfold price
      gcongr
    _ ≤ _ := by
      unfold price
      rw [← Real.log_le_log_iff (by positivity) (by positivity), ← two_mul]
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_pow]
      push_cast
      linarith only [Real.log_nonneg hz, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

lemma absorb (C : ℝ) (hC : 0 < C) : ∀ᶠ X : ℝ in atTop,
    C * (ceilingZ X ^ 16 * X ^ (23/25:ℝ)) ≤ X / (4 * ceilingZ X ^ 4) := by
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop
    (25 * Real.log (4*C)),(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 25]
    with X hx hl hy
  change 25 ≤ Real.log (Real.log X) at hy
  have hx0 := zero_lt_one.trans hx
  have hz : 0 < ceilingZ X := Real.exp_pos _
  have hlog : 500 * Real.log (ceilingZ X) ≤ Real.log X := by
    rw [ceilingZ,Real.log_exp,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hy]) (Real.log_pos hx).le
  rw [le_div_iff₀ (by positivity),← Real.log_le_log_iff (by positivity) hx0]
  rw [Real.log_mul (by norm_num) hC.ne'] at hl
  simp (disch := positivity) only [Real.log_mul,Real.log_rpow,Real.log_pow]
  push_cast
  linarith only [hlog,hl]

lemma uniform_price (C : ℝ) (hC : 0 < C) : ∀ᶠ X : ℝ in atTop, ∀ p r : ℕ,
    p ∈ pool X → r ∈ pool X →
    C * price (2*ceilingZ X^12) (r*p) (2*ceilingZ X*X) (2*ceilingZ X*X)
      ≤ X / (4 * ceilingZ X ^ 4) := by
  filter_upwards [absorb (C*2^3) (by positivity),eventually_gt_atTop 0] with X h hx p r hp hr
  obtain ⟨hp',_,hpz⟩ := pool_mem hp
  obtain ⟨hr',_,hrz⟩ := pool_mem hr
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr'.pos
  have hz := (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_le).trans hpz
  exact (mul_le_mul_of_nonneg_left (price_bound hx hz hp0 hr0 hpz hrz) hC.le).trans
    (by simpa only [mul_assoc] using h)

lemma conj_iterated (g : ℝ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun t => conj (g t)) = fun t => conj (iteratedDeriv n g t) := by
  change iteratedDeriv n (fun t => star (g t)) = fun t => star (iteratedDeriv n g t)
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih,deriv.star',iteratedDeriv_succ]

lemma dual (H : Form χ f a) : Form (star χ) (fun z => conj (f z)) (fun n => conj (a n)) := by
  obtain ⟨hm,he⟩ := MaassMode.conjugate H.modular H.eigen
  refine ⟨H.level,?_,Complex.conjCLE.contDiff.comp_contDiffOn H.smooth,?_,hm,he⟩
  · obtain ⟨z,hz,h⟩ := H.nonzero
    exact ⟨z,hz,by simpa using h⟩
  · obtain ⟨t,ht⟩ := H.laplace
    refine ⟨t, fun z hz => ?_⟩
    rw [conj_iterated,conj_iterated]
    simpa only [map_neg,map_mul,map_add,map_pow,Complex.conj_ofReal] using
      congrArg (conj : ℂ → ℂ) (ht z hz)

open MaassMode in
def Normalized (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  (∃ z : ℂ, 0 < z.im ∧ mode (horizontal f z) 1 ≠ 0) ∧
  ∀ n : ℕ, 0 < n → ∀ z : ℂ, 0 < z.im →
    Real.sqrt n * mode (horizontal f z) n = a n * mode (horizontal f (n*z)) 1

open MaassMode in
lemma coefficients (H : Form χ f a)
    (hf : ∃ z : ℂ, 0 < z.im ∧ mode (horizontal f z) 1 ≠ 0) :
    Normalized f a := by
  refine ⟨hf, fun n hn z hz => ?_⟩
  have hzn : 0 < ((n:ℂ)*z).im := by simp; positivity
  have he := normalization N χ f a H.smooth.continuousOn H.modular H.eigen n hn _ hzn
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : ((Real.sqrt n:ℝ):ℂ) ^ 2 = n := by
    exact_mod_cast Real.sq_sqrt hn'.le
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)] at he
  apply mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 hn').ne' : ((Real.sqrt n:ℝ):ℂ) ≠ 0)
  rw [← mul_assoc,← sq,hs,← he,mul_assoc]

-- The prime dilations are eventually prime to the fixed level, even
-- for simultaneous eigenvectors lying in the oldspace.
def Dilation (N : ℕ) (M U : ℝ) (T p : ℕ) : Prop :=
  p.Prime ∧ N < p ∧ p.Coprime N ∧ (p:ℝ) ≤ M ∧ (p:ℝ)*T ≤ U

lemma admissible (N : ℕ) (hN : 0 < N) : ∀ᶠ X : ℝ in atTop, ∀ p ∈ pool X,
    Dilation N (2*ceilingZ X^12) (2*ceilingZ X*X) ⌊2*X⌋₊ p := by
  have hlim : Tendsto floorW atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [hlim.eventually_ge_atTop N,eventually_gt_atTop 0] with X hw hx p hp
  obtain ⟨pp,h,hz⟩ := pool_mem hp
  have hNp : N < p := Nat.cast_lt.mp (hw.trans_lt h)
  have hz1 := (show (1:ℝ) ≤ p by exact_mod_cast pp.one_le).trans hz
  refine ⟨pp,hNp,pp.coprime_iff_not_dvd.mpr (fun he => hNp.not_ge (Nat.le_of_dvd hN he)),?_,?_⟩
  · have ht : ceilingZ X ≤ ceilingZ X^12 := le_self_pow₀ hz1 (by decide)
    linarith
  · rw [mul_comm 2 (ceilingZ X),mul_assoc (ceilingZ X)]
    exact mul_le_mul hz (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (Real.exp_pos _).le

lemma scale_large (k : ℕ) : ∀ᶠ X : ℝ in atTop,
    X ≤ 2 * ceilingZ X * X ∧ (2 * ceilingZ X ^ 12)^k ≤ 2 * ceilingZ X * X := by
  have hy := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hy.eventually_ge_atTop ((13:ℝ)*k+1), eventually_gt_atTop 1, scales]
    with X h hk hz
  change 13 * (k:ℝ) + 1 ≤ Real.log (Real.log X)^2 at h
  have hz2 : 2 ≤ ceilingZ X := by linarith [hz.2]
  have hz0 : 0 < ceilingZ X := by linarith
  have hx : X ≤ 2 * ceilingZ X * X :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨hx,le_trans ?_ hx⟩
  have hl : 2 * ceilingZ X ^ 12 ≤ ceilingZ X ^ 13 := by
    rw [pow_succ' _ 12]
    gcongr
  refine (pow_le_pow_left₀ (by positivity) hl k).trans ?_
  rw [← pow_mul,ceilingZ,← Real.exp_nat_mul,
    ← Real.log_le_log_iff (Real.exp_pos _) (by linarith),Real.log_exp,
    ← mul_div_assoc,div_le_iff₀ (by linarith),mul_comm]
  exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (Real.log_pos hk).le

lemma shift_range {p r : ℕ} {X U : ℝ} {b : ℤ}
    (hp : (p:ℝ)*⌊2*X⌋₊ ≤ U) (hr : (r:ℝ)*⌊2*X⌋₊ ≤ U)
    (hs : (fullLine X p r b).Nonempty) : |(b:ℝ)| ≤ U := by
  obtain ⟨⟨i,j⟩,h⟩ := hs
  obtain ⟨h,e⟩ := mem_filter.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  have hi' := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (mem_Icc.mp hi).2) (Nat.cast_nonneg (α := ℝ) r)).trans hr
  have hj' := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (mem_Icc.mp hj).2) (Nat.cast_nonneg (α := ℝ) p)).trans hp
  dsimp only at e hi' hj'
  rw [← e]
  push_cast
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hi',
    (sub_le_self _ (by positivity)).trans hj'⟩

-- The analytic statement uses positive shifts only. Its order constants D
-- are fixed before the implied constant, independently of the two test functions.
def Positive : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
    Form χ f a → Normalized f a → MaassMode.LinearSecond a →
    ∀ D : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ U : ℝ in atTop,
    ∀ M : ℝ, 1 ≤ M → M^k ≤ U → ∀ T p r : ℕ,
    Dilation N M U T p → Dilation N M U T r → p.Coprime r →
    ∀ b : ℤ, 0 < b → (b:ℝ) ≤ U →
    ∀ W G : ℝ → ℝ, Test D M U W → Test D M U G →
    (∀ n : ℕ, T < n → W (r*n) = 0) → (∀ n : ℕ, T < n → G (p*n) = 0) →
    ‖∑ uv ∈ ((Icc 1 T) ×ˢ (Icc 1 T)).filter (fun uv => (r:ℤ)*uv.1 - (p:ℤ)*uv.2 = b),
      ((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))‖ ≤
      C * price M (r*p) U U

def weighted (X : ℝ) (p r : ℕ) (b : ℤ) (W G : ℝ → ℝ) (a : ℕ → ℂ) :=
  ∑ uv ∈ fullLine X p r b,
    ((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))

lemma swap (X : ℝ) (p r : ℕ) (b : ℤ) (W G : ℝ → ℝ) (a : ℕ → ℂ) :
    weighted X r p (-b) G W a = conj (weighted X p r b W G a) := by
  unfold weighted
  rw [map_sum]
  refine sum_bij (fun uv _ => uv.swap) ?_ ?_ ?_ ?_
  · intro uv huv
    obtain ⟨h,he⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,by rw [Prod.fst_swap,Prod.snd_swap,← neg_sub,he,neg_neg]⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · intro uv huv
    obtain ⟨h,he⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp h
    exact ⟨uv.swap,mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,by
      rw [Prod.fst_swap,Prod.snd_swap,← neg_sub,he]⟩,Prod.swap_swap uv⟩
  · intro uv _
    simp only [Prod.fst_swap,Prod.snd_swap,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    rw [mul_comm (W _),mul_comm (conj _)]

def ShiftBound (a : ℕ → ℂ) : Prop :=
    ∀ᶠ X : ℝ in atTop, ∀ p r : ℕ, p ∈ pool X → r ∈ pool X → p ≠ r →
      ∀ b : ℤ, b ≠ 0 → ∀ l u : ℕ, 1 ≤ l → l ≤ u → (u:ℝ) ≤ X →
      ‖∑ uv ∈ fullLine X p r b, smoothWeight X l u uv * (a uv.1 * conj (a uv.2))‖ ≤
        X / (4 * ceilingZ X ^ 4)

lemma transfer_conj (h : ShiftBound (fun n => conj (a n))) : ShiftBound a := by
  unfold ShiftBound at *
  filter_upwards [h] with X hh p r hp hr hne b hb l u hl hlu hu
  specialize hh p r hp hr hne b hb l u hl hlu hu
  rw [← Complex.norm_conj] at hh
  simpa only [map_sum,map_mul,smoothWeight,Complex.conj_ofReal,starRingEnd_self_apply] using hh

set_option maxHeartbeats 800000 in
lemma from_normalized (hs : Positive) (H : Form χ f a) (hn : Normalized f a) :
    ShiftBound a := by
  obtain ⟨D,hD⟩ := weight_tests
  have ha := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  obtain ⟨C,hC,k,h⟩ := hs H hn ha D
  have hu : Tendsto (fun X => 2*ceilingZ X*X) atTop atTop :=
    tendsto_atTop_mono' _ ((scale_large k).mono fun _ hh => hh.1) tendsto_id
  unfold ShiftBound
  filter_upwards [uniform_price C hC,scales,eventually_gt_atTop 1,hu.eventually h,
      admissible N H.level,scale_large k]
    with X hcost hsc hx hh hDilation hk p r hp hr hne b hb l u _ _ hu
  obtain ⟨hd,hz⟩ := hsc
  have hx0 := zero_lt_one.trans hx
  have hz1 : 1 ≤ ceilingZ X := by linarith
  have hd' : (0:ℝ) < width X := by positivity
  have pp := (pool_mem hp).1
  have pr := (pool_mem hr).1
  have hp' : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast pr.pos
  have hcop := (Nat.coprime_primes pp pr).mpr hne
  let M := 2 * ceilingZ X ^ 12
  let U := 2 * ceilingZ X * X
  let W := left r l u (width X)
  let G := right p X
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hz1)
  have dp := hDilation p hp
  have dr := hDilation r hr
  by_cases hline : (fullLine X p r b).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hline,sum_empty,norm_zero]
    positivity
  have hbU := shift_range dp.2.2.2.2 dr.2.2.2.2 hline
  specialize hh M hM hk.2 ⌊2*X⌋₊
  obtain ⟨hw,hg⟩ := hD X hx0 hd hz1 p r hp hr l u hu
  have hw0 (i : ℕ) (hi : ⌊2*X⌋₊ < i) : W (r*i) = 0 := by
    have hi' : 2*X < i := Nat.lt_of_floor_lt hi
    unfold W
    rw [left_eval hr' _ _ _ _ hd',Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show (u:ℝ)-i ≤ 0 by linarith) hd'.le),mul_zero]
  have hg0 (i : ℕ) (hi : ⌊2*X⌋₊ < i) : G (p*i) = 0 := by
    have hi' : 2*X < i := Nat.lt_of_floor_lt hi
    unfold G
    rw [right_eval hp' hx0]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hx0).mpr hi'.le))
  have he : (∑ uv ∈ fullLine X p r b,
       smoothWeight X l u uv * (a uv.1 * conj (a uv.2))) = weighted X p r b W G a := by
    refine sum_congr rfl fun uv _ => ?_
    unfold W G
    rw [left_eval hr' _ _ _ _ hd',right_eval hp' hx0]
    rfl
  rw [he]
  rcases lt_or_gt_of_ne hb with hn | hn
  · rw [← Complex.norm_conj,← swap]
    have hneg : ((-b:ℤ):ℝ) ≤ U := by
      rw [Int.cast_neg]
      exact (neg_le_abs _).trans hbU
    exact (hh r p dr dp hcop.symm (-b) (neg_pos.mpr hn)
      hneg G W hg hw hg0 hw0).trans (hcost r p hr hp)
  · exact (hh p r dp dr hcop b hn (abs_le.mp hbU).2 W G hw hg hw0 hg0).trans
      (hcost p r hp hr)

open MaassMode in
theorem reduction (hs : Positive) : ConvolutionInput := by
  intro N χ f a H
  by_cases h : ∃ z, 0 < z.im ∧ mode (horizontal f z) 1 ≠ 0
  · exact from_normalized hs H (coefficients H h)
  apply transfer_conj
  apply from_normalized hs (dual H)
  apply coefficients (dual H)
  push Not at h
  by_contra! hw
  exact first H.level H.modular H.nonzero H.smooth.continuousOn H.eigen h hw

end Harcos

lemma line_mono {p r i j s t : ℕ} {b : ℤ} (hp : 0 < p) (_hr : 0 < r)
    (he : (r:ℤ)*i - (p:ℤ)*j = b) (he' : (r:ℤ)*s - (p:ℤ)*t = b) (hi : i ≤ s) :
    j ≤ t := by
  have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) (Int.natCast_nonneg r)
  exact Int.ofNat_le.mp ((mul_le_mul_iff_right₀ (by positivity : (0:ℤ) < p)).mp
    (show (p:ℤ)*j ≤ (p:ℤ)*t by omega))

set_option maxHeartbeats 800000 in
theorem smooth_line (conv : ConvolutionInput) (H : Form χ f a) :
    ∀ᶠ X : ℝ in atTop, ∀ (h : ℤ) (I : Finset ℕ) (p r k : ℕ),
    ((p:ℤ)-r)*h ≠ 0 → |(h:ℝ)| ≤ X →
    (∀ n ∈ I, 1 ≤ n ∧ (n:ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    p ∈ pool X → r ∈ pool X → p ≠ r → k ≤ ⌊2*X⌋₊ →
    ∀ l u : ℕ, IsLeast (↑((linePairs I h p r k).image Prod.fst) : Set ℕ) l →
      IsGreatest (↑((linePairs I h p r k).image Prod.fst) : Set ℕ) u →
    ‖∑ uv ∈ linePairs I h p r k,
      (taper l u (width X) uv.1 : ℂ) * (a uv.1 * conj (a uv.2))‖ ≤
      X / (4 * ceilingZ X ^ 4) := by
  filter_upwards [conv H, eventually_gt_atTop 1]
    with X hs hx h I p r k hn _ hi ho hp hr hne _ l u hl hu
  have hx0 := zero_lt_one.trans hx
  have hp0 := (pool_mem hp).1.pos
  have hr0 := (pool_mem hr).1.pos
  obtain ⟨⟨i,j⟩,hl',e⟩ := mem_image.mp hl.1
  obtain ⟨⟨s,t⟩,hu',e'⟩ := mem_image.mp hu.1
  change i = l at e
  change s = u at e'
  subst i s
  have hlu : l ≤ u := hl.2 hu.1
  obtain ⟨hij,hlp,_,hjp,he⟩ := mem_filter.mp hl'
  obtain ⟨hst,_,huk,_,he'⟩ := mem_filter.mp hu'
  obtain ⟨hli,hji⟩ := mem_product.mp hij
  obtain ⟨hui,hti⟩ := mem_product.mp hst
  dsimp only at hlp hjp he huk he' hli hji hui hti
  have hsub : linePairs I h p r k ⊆ fullLine X p r (((p:ℤ)-r)*h) := by
    intro uv huv
    obtain ⟨hmem,_,_,_,heq⟩ := mem_filter.mp huv
    have sub (n) (hn : n ∈ I) : n ∈ Icc 1 ⌊2*X⌋₊ :=
      mem_Icc.mpr ⟨(hi n hn).1,Nat.le_floor (by linarith [(hi n hn).2])⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _ (mem_product.mp hmem).1,
      sub _ (mem_product.mp hmem).2⟩,heq⟩
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_))
    (hs p r hp hr hne _ hn l u (hi l hli).1 hlu (hi u hui).2)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun uv huv => ?_
    have hv := (hi uv.2 (mem_product.mp (mem_filter.mp huv).1).2).2
    have ht : 1 ≤ 2 - (uv.2:ℝ) / X := by linarith [(div_le_one hx0).mpr hv]
    rw [smoothWeight,Real.smoothTransition.one_of_one_le ht,mul_one]
  · rintro ⟨x,y⟩ hxy hout
    have heq := (mem_filter.mp hxy).2
    dsimp only at heq
    have hw : taper l u (width X) x = 0 := by
      by_cases hlo : l ≤ x
      · by_cases hup : x ≤ u
        · have hj := line_mono hp0 hr0 he heq hlo
          have ht := line_mono hp0 hr0 heq he' hup
          have hi' : x ∈ I := ho.out hli hui ⟨hlo,hup⟩
          have hj' : y ∈ I := ho.out hji hti ⟨hj,ht⟩
          exfalso
          apply hout
          refine mem_filter.mpr ⟨mem_product.mpr ⟨hi',hj'⟩,?_,?_,?_,heq⟩ <;> dsimp only <;> omega
        · have hux : (u:ℝ) ≤ x := Nat.cast_le.mpr (le_of_not_ge hup)
          rw [taper,Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hux) (Nat.cast_nonneg (width X))),mul_zero]
      · have hxl : (x:ℝ) ≤ l := Nat.cast_le.mpr (le_of_not_ge hlo)
        rw [taper,Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl) (Nat.cast_nonneg (width X))),zero_mul]
    simp [smoothWeight,hw]

lemma projection_inj {I : Finset ℕ} {h : ℤ} {p r k : ℕ} (hp : 0 < p) (hr : 0 < r) :
    Set.InjOn Prod.fst (linePairs I h p r k : Set (ℕ × ℕ)) ∧
    Set.InjOn Prod.snd (linePairs I h p r k : Set (ℕ × ℕ)) := by
  constructor
  · rintro ⟨i,j⟩ hij ⟨s,t⟩ hst e
    change i = s at e
    subst s
    have ha := (mem_filter.mp hij).2.2.2.2
    have hb := (mem_filter.mp hst).2.2.2.2
    dsimp only at ha hb
    have ht : (p:ℤ)*j = (p:ℤ)*t := by omega
    have := mul_left_cancel₀ (by positivity : (p:ℤ) ≠ 0) ht
    simp [Int.ofNat_inj.mp this]
  · rintro ⟨i,j⟩ hij ⟨s,t⟩ hst e
    change j = t at e
    subst t
    have ha := (mem_filter.mp hij).2.2.2.2
    have hb := (mem_filter.mp hst).2.2.2.2
    dsimp only at ha hb
    have ht : (r:ℤ)*i = (r:ℤ)*s := by omega
    have := mul_left_cancel₀ (by positivity : (r:ℤ) ≠ 0) ht
    simp [Int.ofNat_inj.mp this]

lemma taper_range (l u d n : ℕ) : 0 ≤ taper l u d n ∧ taper l u d n ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

lemma boundary_subset {S : Finset (ℕ × ℕ)} {l u d : ℕ}
    (hl : IsLeast (↑(S.image Prod.fst) : Set ℕ) l)
    (hu : IsGreatest (↑(S.image Prod.fst) : Set ℕ) u) (hd : 0 < d) :
    (S.filter (fun uv => taper l u d uv.1 ≠ 1)).image Prod.fst ⊆
      Ico l (l+d) ∪ Icc (u+1-d) u := by
    intro n hn
    obtain ⟨uv,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,ht⟩ := mem_filter.mp hv
    have hmem : uv.1 ∈ S.image Prod.fst := mem_image_of_mem _ hs
    have hlo := hl.2 hmem
    have hup := hu.2 hmem
    simp only [mem_union,mem_Ico,mem_Icc]
    by_contra! he
    have h₁ : l + d ≤ uv.1 := by omega
    have h₂ : uv.1 + d ≤ u := by omega
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    apply ht
    unfold taper
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · rw [le_div_iff₀ hd',one_mul,le_sub_iff_add_le',← Nat.cast_add]
      exact_mod_cast h₂
    · rw [le_div_iff₀ hd',one_mul,le_sub_iff_add_le',← Nat.cast_add]
      exact_mod_cast h₁

lemma edge_scale (k : ℕ) (A K : ℝ) : ∀ᶠ X : ℝ in atTop,
    (ceilingZ X^12)^(k+3) ≤ X^(1/4:ℝ) ∧ 32 * K * A ≤ ceilingZ X^4 := by
  have hy := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1, scales, hy.eventually_ge_atTop (48*((k:ℝ)+3)),
    hy.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop (32*K*A))]
    with X hx hz ht hb
  let y := Real.log (Real.log X)
  change 48*((k:ℝ)+3) ≤ y at ht
  change 32*K*A ≤ Real.exp y / y^2 at hb
  have hy1 : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy2 := ht.trans (le_self_pow₀ hy1 (by decide : 2 ≠ 0))
  have hx0 := zero_lt_one.trans hx
  constructor
  · rw [← pow_mul,ceilingZ,← Real.exp_nat_mul,Real.rpow_def_of_pos hx0,Real.exp_le_exp,
      ← mul_div_assoc,div_le_iff₀ (by positivity : 0 < y^2)]
    push_cast
    change 12*((k:ℝ)+3)*Real.log X ≤ Real.log X * (1/4) * y^2
    linarith only [mul_le_mul_of_nonneg_left hy2 (Real.log_pos hx).le]
  · rw [show Real.exp y = Real.log X from Real.exp_log (Real.log_pos hx)] at hb
    have hz1 : 1 ≤ ceilingZ X := by linarith [hz.2]
    exact (hb.trans (le_trans (by linarith) (Real.add_one_le_exp _))).trans
      (le_self_pow₀ hz1 (by decide))

lemma short_edges (hs : Rankin.ShortMass a) (ha : MaassMode.LinearSecond a) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset (ℕ × ℕ), ∀ l u : ℕ,
    Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) → Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) →
    (∀ v ∈ S, 1 ≤ v.1 ∧ (v.1:ℝ) ≤ X) → (∀ v ∈ S, 1 ≤ v.2 ∧ (v.2:ℝ) ≤ X) →
    S.image Prod.fst ⊆ Ico l (l+width X) ∪ Icc (u+1-width X) u →
    ∑ uv ∈ S, ‖a uv.1‖ * ‖a uv.2‖ ≤ X / (4 * ceilingZ X ^ 4) := by
  obtain ⟨A,hA,hlin⟩ := ha
  obtain ⟨K,hK,k,hk⟩ := hs
  filter_upwards [eventually_gt_atTop 1,scales,edge_scale k A K]
    with X hx hz he S l u hf hg h1 h2 ht
  let z := ceilingZ X
  have hz1 : 1 ≤ z := by unfold z; linarith [hz.2]
  have hz0 := zero_lt_one.trans_le hz1
  have hx0 := zero_lt_one.trans hx
  have hM : 2 ≤ z^12 := (show 2 ≤ z by unfold z; linarith [hz.2]).trans (le_self_pow₀ hz1 (by decide))
  let T := S.image Prod.fst
  let L := T ∩ Ico l (l+width X)
  let U := T ∩ Icc (u+1-width X) u
  have hsmall (R : Finset ℕ) (hr : R ⊆ T) (hd : ∀ n ∈ R, ∀ m ∈ R, n ≤ m + width X) :
      ∑ n ∈ R, ‖a n‖^2 ≤ K * (X / z^12) := by
    refine hk X (z^12) hx.le hM he.1 R ?_ ?_
    · intro n hn
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hr hn)
      exact h1 v hv
    · intro n hn m hm
      have h : (n:ℝ) ≤ (m:ℝ)+width X := by exact_mod_cast hd n hn m hm
      exact (sub_le_iff_le_add'.mpr h).trans (Nat.floor_le (by positivity : 0 ≤ X/z^12))
  have hL := hsmall L (inter_subset_left) (by
    intro n hn m hm
    obtain ⟨_,hu⟩ := mem_Ico.mp (mem_inter.mp hn).2
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_inter.mp hm).2
    omega)
  have hU := hsmall U (inter_subset_left) (by
    intro n hn m hm
    obtain ⟨_,hu⟩ := mem_Icc.mp (mem_inter.mp hn).2
    obtain ⟨hl,_⟩ := mem_Icc.mp (mem_inter.mp hm).2
    omega)
  have hf' : ∑ v ∈ S, ‖a v.1‖^2 ≤ 2 * K * (X/z^12) := by
    rw [← sum_image (f := fun n => ‖a n‖^2) hf]
    have hh : T = L ∪ U := by
      rw [show L ∪ U = _ from (inter_union_distrib_left T _ _).symm]
      exact (inter_eq_left.mpr ht).symm
    change ∑ n ∈ T, ‖a n‖^2 ≤ _
    rw [hh]
    have h0 : 0 ≤ ∑ n ∈ L ∩ U, ‖a n‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    have heq : (∑ n ∈ L ∪ U, ‖a n‖^2) + (∑ n ∈ L ∩ U, ‖a n‖^2) =
        (∑ n ∈ L, ‖a n‖^2) + ∑ n ∈ U, ‖a n‖^2 := sum_union_inter
    linarith only [heq,h0,hL,hU]
  have hg' : ∑ v ∈ S, ‖a v.2‖^2 ≤ A * X := by
    rw [← sum_image (f := fun n => ‖a n‖^2) hg]
    refine hlin X hx0.le _ ?_
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact h2 v hv
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ X/(4*z^4))
  refine (sum_mul_sq_le_sq_mul_sq S (fun v => ‖a v.1‖) (fun v => ‖a v.2‖)).trans
    ((mul_le_mul hf' hg' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  field_simp
  linarith only [show 32*K*A ≤ z^4 from he.2]

set_option maxHeartbeats 800000 in
theorem sharp_estimate (conv : ConvolutionInput) (H : Form χ f a)
    (mass : Rankin.ShortMass a) :
    ∀ᶠ X : ℝ in atTop, ∀ (h : ℤ) (I : Finset ℕ), 0 < |h| → |(h:ℝ)| ≤ X →
    (∀ n ∈ I, 1 ≤ n ∧ (n:ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    Sharp X (pool X) (row (support I h) (shifted a h)) := by
  filter_upwards [eventually_gt_atTop 1, scales, short_edges mass
    (MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen), smooth_line conv H]
    with X hx hsc hedges hs h I hh hX hi ho p hp r hr k hk
  obtain ⟨hne,hr⟩ := mem_erase.mp hr
  have pp := (pool_mem hp).1
  have pr := (pool_mem hr).1
  rw [pair_eq_convolution I a h pp pr hne.symm k]
  let S := linePairs I h p r k
  let A := fun uv : ℕ × ℕ => a uv.1 * conj (a uv.2)
  change ‖∑ uv ∈ S, A uv‖ ≤ _
  have hx0 := zero_lt_one.trans hx
  by_cases hem : S.Nonempty
  · let V := S.image Prod.fst
    have hv : V.Nonempty := hem.image _
    let l := V.min' hv
    let u := V.max' hv
    have hl : IsLeast (V : Set ℕ) l := ⟨min'_mem V hv,fun _ h => min'_le V _ h⟩
    have hu : IsGreatest (V : Set ℕ) u := ⟨max'_mem V hv,fun _ h => le_max' V _ h⟩
    have hne' : ((p:ℤ)-r)*h ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) (abs_pos.mp hh)
    let w := fun uv : ℕ × ℕ => taper l u (width X) uv.1
    let T := S.filter (fun uv => w uv ≠ 1)
    have hT : T ⊆ S := filter_subset _ _
    obtain ⟨hf,hg⟩ := projection_inj (I := I) (h := h) (k := k) pp.pos pr.pos
    have hcost := hedges T l u (hf.mono hT) (hg.mono hT)
      (fun uv ht => hi _ (mem_product.mp (mem_filter.mp (hT ht)).1).1)
      (fun uv ht => hi _ (mem_product.mp (mem_filter.mp (hT ht)).1).2)
      (boundary_subset hl hu hsc.1)
    have he : ‖(∑ uv ∈ S, A uv) - ∑ uv ∈ S, (w uv : ℂ) * A uv‖ ≤
        X / (4 * ceilingZ X ^ 4) := by
      rw [← sum_sub_distrib, ← sum_subset hT]
      · refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hcost)
        intro uv _
        rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (taper_range _ _ _ _).2)]
        unfold A
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (taper_range _ _ _ _).1)
      · intro uv hmem hn
        have hw : w uv = 1 := by_contra fun h => hn (mem_filter.mpr ⟨hmem,h⟩)
        simp [hw]
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add he
      (hs h I p r k hne' hX hi ho hp hr hne.symm hk l u hl hu)).trans_eq (by ring))
  · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty,norm_zero]
    positivity

end MaassReduction
end
