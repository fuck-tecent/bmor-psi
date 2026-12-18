import Conjectures.TriangleLogSaving.Am110a
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Analytic.Order


/-
Deterministic passage from microscopic zero pair counts to logarithmic samples.

Represent the Lorentzian pair sum as the convolution of the square of
an exponential sum and a decaying exponential. This gives positivity.
For the discrete logarithmic sample, use the two explicit expressions
for the exponential weight according as n is below or above exp(x)/c.
The sum of the first expressions is bounded by counting integers. The
sum of the second ones is bounded by a telescoping reciprocal-square
majorant. These two estimates are uniform in the sampling shift.

An exponential majorant centered at log(cY) now converts the whole
discrete sum to one integral. Its Fourier coefficients decay quadratically
at scale 1/(2+log Y). Group ordinates into intervals of this width; their
local square masses are controlled by the microscopic pair count. The
sequence of interaction bounds between these intervals is summable.
-/

noncomputable section
namespace LogPair
open MeasureTheory Set Complex

def osc (d x : ℝ) : ℂ := exp (↑(d*x)*I)
def pulse (a s x : ℝ) : ℝ := Real.exp (-a*|x-s|)
def lor (a d : ℝ) : ℝ := 2*a/(a^2+d^2)

lemma osc_add (d x y : ℝ) : osc d (x+y) = osc d x*osc d y := by
  rw [osc,osc,osc,← exp_add]
  congr 1
  push_cast
  ring

lemma cps_nn (a s x : ℝ) : 0 ≤ pulse a s x := (Real.exp_pos _).le

lemma lor_id (a d : ℝ) (ha : 0 < a) :
    1/((a:ℂ)+(d:ℂ)*I) - 1/(-(a:ℂ)+(d:ℂ)*I) = ↑(lor a d) := by
  have h1 : ((a:ℂ)+(d:ℂ)*I) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    exact ha.ne' hr
  have h2 : (-(a:ℂ)+(d:ℂ)*I) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    exact ha.ne' hr
  have h0 : 0 < a^2+d^2 := by positivity
  rw [lor]
  push_cast
  have he : (a:ℂ)^2+(d:ℂ)^2 ≠ 0 := by exact_mod_cast h0.ne'
  field_simp
  linear_combination (-2*(a:ℂ)*(d:ℂ)^2) * Complex.I_sq

lemma laplace_base (a d : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => (pulse a 0 x:ℂ)*osc d x) ∧
      (∫ x : ℝ, (pulse a 0 x:ℂ)*osc d x) = (lor a d:ℂ) := by
  let f := fun x : ℝ => (pulse a 0 x:ℂ)*osc d x
  let A := (a:ℂ)+(d:ℂ)*I
  let B := -(a:ℂ)+(d:ℂ)*I
  have hA : 0 < A.re := by simpa [A] using ha
  have hB : B.re < 0 := by simpa [B] using ha
  have h1 : EqOn f (fun x : ℝ => exp (A*x)) (Iic 0) := by
    intro x hx
    unfold f A pulse osc
    rw [sub_zero,abs_of_nonpos hx,ofReal_exp,← exp_add]
    congr 1
    push_cast
    ring
  have h2 : EqOn f (fun x : ℝ => exp (B*x)) (Ioi 0) := by
    intro x hx
    unfold f B pulse osc
    rw [sub_zero,abs_of_nonneg hx.le,ofReal_exp,← exp_add]
    congr 1
    push_cast
    ring
  have hf1 := (integrableOn_exp_mul_complex_Iic hA 0).congr_fun h1.symm measurableSet_Iic
  have hf2 := (integrableOn_exp_mul_complex_Ioi hB 0).congr_fun h2.symm measurableSet_Ioi
  have hf : Integrable f := by simpa using hf1.union hf2
  refine ⟨hf,?_⟩
  change (∫ x, f x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hf1 hf2, setIntegral_congr_fun measurableSet_Iic h1,
    setIntegral_congr_fun measurableSet_Ioi h2, integral_exp_mul_complex_Iic hA,
    integral_exp_mul_complex_Ioi hB]
  simp only [ofReal_zero,mul_zero,exp_zero,neg_div]
  rw [← sub_eq_add_neg]
  exact lor_id a d ha

lemma laplace_osc (a d s : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => (pulse a s x:ℂ)*osc d x) ∧
      (∫ x : ℝ, (pulse a s x:ℂ)*osc d x) = (lor a d:ℂ)*osc d s := by
  obtain ⟨h1,h2⟩ := laplace_base a d ha
  have he : ∀ x : ℝ, (pulse a s (x+s):ℂ)*osc d (x+s) =
      ((pulse a 0 x:ℂ)*osc d x)*osc d s := by
    intro x
    rw [pulse,pulse,add_sub_cancel_right,sub_zero,osc_add,mul_assoc]
  constructor
  · have hh : Integrable (fun x : ℝ => (pulse a s (x+s):ℂ)*osc d (x+s)) := by
      simpa only [he] using h1.mul_const (osc d s)
    simpa only [sub_add_cancel] using hh.comp_sub_right s
  rw [← integral_add_right_eq_self (fun x : ℝ => (pulse a s x:ℂ)*osc d x) s]
  simp only [he,integral_mul_const,h2]

lemma laplace_cos (a d s : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => pulse a s x*Real.cos (d*x)) ∧
      (∫ x : ℝ, pulse a s x*Real.cos (d*x)) = lor a d*Real.cos (d*s) := by
  obtain ⟨h1,h2⟩ := laplace_osc a d s ha
  have he (x : ℝ) : ((pulse a s x:ℂ)*osc d x).re = pulse a s x*Real.cos (d*x) := by
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,osc,Complex.exp_ofReal_mul_I_re]
  have hi : Integrable (fun x => ((pulse a s x:ℂ)*osc d x).re) := h1.re
  refine ⟨by simpa only [he] using hi,?_⟩
  simp_rw [← he]
  change (∫ x : ℝ, RCLike.re ((pulse a s x:ℂ)*osc d x)) = _
  rw [integral_re h1,h2]
  change ((lor a d:ℂ)*osc d s).re = _
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,osc,
    Complex.exp_ofReal_mul_I_re]

end LogPair
end

noncomputable section
namespace LogPair
open Complex Finset MeasureTheory
open scoped ComplexConjugate

variable {Γ S : Finset ℝ} {m : ℝ → ℝ} {u v s a : ℝ}

def W (Γ : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ y ∈ Γ, (m y:ℂ)*osc y x

def H (Γ : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) := ‖W Γ m x‖^2

def P (Γ : Finset ℝ) (m : ℝ → ℝ) (α x : ℝ) :=
  ∑ y ∈ Γ, ∑ z ∈ Γ, m y*m z*lor α (y-z)*Real.cos ((y-z)*x)

lemma osc_conj (y v : ℝ) : conj (osc y v) = osc (-y) v := by
  rw [osc,osc,← exp_conj,map_mul,conj_ofReal,conj_I]
  congr 1
  push_cast
  ring

lemma osc_sub (y z v : ℝ) : osc y v*osc (-z) v = osc (y-z) v := by
  rw [osc,osc,osc,← exp_add]
  congr 1
  push_cast
  ring

lemma H_terms (Γ : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) :
    H Γ m x = ∑ y ∈ Γ, ∑ z ∈ Γ, m y*m z*Real.cos ((y-z)*x) := by
  rw [H,Complex.sq_norm,← Complex.ofReal_re (normSq _),← Complex.mul_conj,W,map_sum]
  simp_rw [map_mul,conj_ofReal,osc_conj,sum_mul,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [show (m y:ℂ)*osc y x*((m z:ℂ)*osc (-z) x) =
      ((m y*m z:ℝ):ℂ)*(osc y x*osc (-z) x) by push_cast; ring,
    osc_sub,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,osc,exp_ofReal_mul_I_re]

lemma H_nn (Γ : Finset ℝ) (m : ℝ → ℝ) (v : ℝ) : 0 ≤ H Γ m v := sq_nonneg _

lemma H_integrable {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Integrable (fun x => pulse α s x*H Γ m x) := by
  simp_rw [H_terms,mul_sum,mul_left_comm (pulse α s _)]
  apply integrable_finsetSum
  intro y hy
  apply integrable_finsetSum
  intro z hz
  exact (laplace_cos α (y-z) s hα).1.const_mul _

lemma H_laplace {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (∫ x : ℝ, pulse α s x*H Γ m x) = P Γ m α s := by
  have hi (y z : ℝ) : Integrable (fun x => m y*m z*(pulse α s x*Real.cos ((y-z)*x))) :=
    (laplace_cos α (y-z) s hα).1.const_mul _
  have houter (y : ℝ) (_ : y ∈ Γ) : Integrable
      (fun x => ∑ z ∈ Γ, m y*m z*(pulse α s x*Real.cos ((y-z)*x))) :=
    integrable_finsetSum _ (fun z _ => hi y z)
  simp_rw [H_terms,mul_sum,mul_left_comm (pulse α s _)]
  rw [integral_finsetSum Γ houter,P]
  refine sum_congr rfl fun y hy => ?_
  rw [integral_finsetSum Γ (fun z _ => hi y z)]
  refine sum_congr rfl fun z hz => ?_
  rw [integral_const_mul,(laplace_cos α (y-z) s hα).2]
  ring

lemma P_nn {α : ℝ} (hα : 0 < α) (s : ℝ) : 0 ≤ P Γ m α s := by
  rw [← H_laplace hα]
  exact integral_nonneg fun x => mul_nonneg (cps_nn _ _ _) (H_nn _ _ _)

def mass (Γ : Finset ℝ) (m : ℝ → ℝ) := ∑ y ∈ Γ, m y

def Q (Γ : Finset ℝ) (m : ℝ → ℝ) (L : ℝ) :=
  ∑ y ∈ Γ, ∑ z ∈ Γ, m y*m z/(1+(L*(y-z))^2)

lemma lor_scale (L d : ℝ) (hL : 0 < L) :
    lor (1/L) d = 2*L/(1+(L*d)^2) := by
  have hd : 0 < (1/L)^2 + d^2 := by positivity
  have he : 0 < 1+(L*d)^2 := by positivity
  rw [lor]
  field_simp

lemma P_scale {L : ℝ} (hL : 0 < L) (s : ℝ) (hm : ∀ y ∈ Γ, 0 ≤ m y) :
    P Γ m (1/L) s ≤ 2*L*Q Γ m L := by
  rw [P,Q,mul_sum]
  apply sum_le_sum
  intro y hy
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [lor_scale L _ hL]
  have hn : 0 ≤ m y*m z*(2*L/(1+(L*(y-z))^2)) := by
    have := hm y hy
    have := hm z hz
    positivity
  apply (mul_le_of_le_one_right hn (Real.cos_le_one _)).trans
  exact le_of_eq (by ring)

end LogPair
end

noncomputable section
namespace LogPair
open Finset MeasureTheory

variable {Y c x T L : ℝ}

def I (Y : ℝ) := Icc ⌈Y⌉₊ ⌊Y^2⌋₊

def grid (c : ℝ) (n : ℕ) := Real.log (c*n)

def center (c Y : ℝ) := Real.log (c*Y)

def width (Y : ℝ) := 2+Real.log Y

lemma tail_bound {k N : ℕ} (hk : 0 < k) (hKN : k ≤ N) :
    ∑ n ∈ Ioc k N, 1/(n:ℝ)^2 ≤ 1/(k:ℝ)-1/(N:ℝ) := by
  induction N,hKN using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    have hp : 0 < (N:ℝ) := by exact_mod_cast hk.trans_le h
    rw [sum_Ioc_succ_top h,Nat.cast_add,Nat.cast_one]
    have ht : 1/((N:ℝ)+1)^2 ≤ 1/(N:ℝ)-1/((N:ℝ)+1) := by
      have hp' : (0:ℝ) < (N:ℝ)+1 := by linarith
      rw [show 1/(N:ℝ)-1/((N:ℝ)+1)=1/((N:ℝ)*((N:ℝ)+1)) by field_simp; ring]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma pulse_one (hc : 0 < c) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    let X := Real.exp x/c
    pulse 1 (grid c n) x/(n:ℝ) = if (n:ℝ) ≤ X then 1/X else X/(n:ℝ)^2 := by
  dsimp only
  let X := Real.exp x/c
  have hp : 0 < X := div_pos (Real.exp_pos _) hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : x-grid c n = Real.log X-Real.log n := by
    rw [grid,Real.log_mul hc.ne' hn'.ne']; unfold X
    rw [Real.log_div (Real.exp_pos x).ne' hc.ne',Real.log_exp]
    ring
  change pulse 1 (grid c n) x/(n:ℝ) = if (n:ℝ) ≤ X then 1/X else X/(n:ℝ)^2
  rw [pulse,he,neg_mul,one_mul]
  by_cases h : (n:ℝ) ≤ X
  · rw [ite_eq_left h,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn' h)),
      neg_sub,← Real.log_div hn'.ne' hp.ne',Real.exp_log (by positivity)]
    field_simp
  · have ht := (not_le.mp h).le
    rw [ite_eq_right h,abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hp ht)),neg_neg,
      ← Real.log_div hp.ne' hn'.ne',Real.exp_log (by positivity),div_div,sq]

lemma count_low {S : Finset ℕ} {X : ℝ} (hx : 0 < X) (hs : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S with ((n:ℕ):ℝ) ≤ X, 1/X ≤ 1 := by
  have hsub : (S.filter fun n : ℕ => (n:ℝ) ≤ X) ⊆ Icc 1 ⌊X⌋₊ := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(by have := hs n ha; omega : 1 ≤ n),Nat.le_floor hb⟩
  have hh := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have he : ((S.filter fun n : ℕ => (n:ℝ) ≤ X).card:ℝ) ≤ X :=
    ((Nat.cast_le (α:=ℝ)).mpr hh).trans (Nat.floor_le hx.le)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_one hx).mpr he

lemma count_high {S : Finset ℕ} {X : ℝ} (hx : 0 < X) (hs : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S with X < ((n:ℕ):ℝ), X/(n:ℝ)^2 ≤ 2 := by
  let k := max 1 ⌊X⌋₊
  let N := max k (S.sup id)
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn : k ≤ N := le_max_left _ _
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hk.trans_le hn
  have hsub : (S.filter fun n : ℕ => X < (n:ℝ)) ⊆ Ioc k N := by
    intro n hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    have h2 := hs n ha
    exact mem_Ioc.mpr ⟨max_lt (by omega) ((Nat.floor_lt hx.le).mpr hb),
      (Finset.le_sup (f:=id) ha).trans (le_max_right _ _)⟩
  have hX : X ≤ 2*(k:ℝ) := by
    have hh := Nat.lt_floor_add_one X
    have h1 : (⌊X⌋₊:ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
    have h2 : (1:ℝ) ≤ k := by exact_mod_cast (le_max_left 1 ⌊X⌋₊)
    linarith
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => by positivity)) hx.le).trans ?_
  apply (mul_le_mul_of_nonneg_left (by simpa only [one_div] using tail_bound hk hn) hx.le).trans
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hx.le).trans
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  exact hX

lemma pulse_sum {S : Finset ℕ} (hc : 0 < c) (hs : ∀ n ∈ S, 2 ≤ n) (x : ℝ) :
    ∑ n ∈ S, pulse 1 (grid c n) x/(n:ℝ) ≤ 3 := by
  let X := Real.exp x/c
  have hx : 0 < X := div_pos (Real.exp_pos _) hc
  calc
    _ = ∑ n ∈ S, if (n:ℝ) ≤ X then 1/X else X/(n:ℝ)^2 :=
      sum_congr rfl fun n hn => pulse_one hc (by have := hs n hn; omega) x
    _ = (∑ n ∈ S with ((n:ℕ):ℝ) ≤ X, 1/X)+(∑ n ∈ S with X < ((n:ℕ):ℝ), X/(n:ℝ)^2) := by
      rw [sum_filter,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      by_cases h : (n:ℝ) ≤ X
      · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
      · rw [ite_eq_right h,ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add]
    _ ≤ 3 := (add_le_add (count_low hx hs) (count_high hx hs)).trans (by norm_num)

lemma I_range {n : ℕ} (hy : 2 ≤ Y) (hn : n ∈ I Y) :
    2 ≤ n ∧ Y ≤ (n:ℝ) ∧ (n:ℝ) ≤ Y^2 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have h1 : Y ≤ (n:ℝ) := (Nat.ceil_le).mp ha
  exact ⟨by exact_mod_cast hy.trans h1,h1,(Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))⟩

lemma width_pos (hy : 2 ≤ Y) : 0 < width Y := by
  unfold width
  linarith [Real.log_nonneg (show 1 ≤ Y by linarith)]

lemma grid_near (hy : 2 ≤ Y) (hc : 0 < c) {n : ℕ} (hn : n ∈ I Y) :
    |grid c n-center c Y| ≤ width Y := by
  obtain ⟨_,h1,h2⟩ := I_range hy hn
  have hy' : 0 < Y := by linarith
  have hn' := hy'.trans_le h1
  rw [grid,center,Real.log_mul hc.ne' hn'.ne',Real.log_mul hc.ne' hy'.ne']
  rw [show Real.log c+Real.log n-(Real.log c+Real.log Y)=Real.log n-Real.log Y by ring,
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy' h1)),width]
  have h := Real.log_le_log hn' h2
  rw [Real.log_pow] at h
  norm_num at h
  linarith

lemma pulse_split {L a b : ℝ} (hL : 1 ≤ L) (he : |a-b| ≤ L) (x : ℝ) :
    pulse 2 a x ≤ Real.exp 1*pulse (1/L) b x*pulse 1 a x := by
  rw [pulse,pulse,pulse,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp : 0 < L := zero_lt_one.trans_le hL
  have h : |x-b|/L ≤ |x-a|+1 := (div_le_iff₀ hp).mpr (by
    have hh := (abs_sub_le x a b).trans
      (add_le_add (le_mul_of_one_le_left (abs_nonneg (x-a)) hL) he)
    convert hh using 1; ring)
  simp only [neg_mul,one_mul,one_div_mul_eq_div]
  linarith

lemma grid_pulse (hy : 2 ≤ Y) (hc : 0 < c) (x : ℝ) :
    ∑ n ∈ I Y, pulse 2 (grid c n) x/(n:ℝ) ≤
      3*Real.exp 1*pulse (1/width Y) (center c Y) x := by
  have hL : 1 ≤ width Y := by
    unfold width
    linarith [Real.log_nonneg (show 1 ≤ Y by linarith)]
  calc
    _ ≤ ∑ n ∈ I Y, (Real.exp 1*pulse (1/width Y) (center c Y) x)*
         (pulse 1 (grid c n) x/(n:ℝ)) := by
      exact sum_le_sum fun n hn => by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (pulse_split hL (grid_near hy hc hn) x) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,show 3*Real.exp 1*pulse (1/width Y) (center c Y) x =
          (Real.exp 1*pulse (1/width Y) (center c Y) x)*3 by ring]
      exact mul_le_mul_of_nonneg_left (pulse_sum hc (fun n hn => (I_range hy hn).1) x)
        (mul_nonneg (Real.exp_pos _).le (cps_nn _ _ _))

end LogPair
end

noncomputable section
namespace LogPair
open Finset

variable {Γ : Finset ℝ} {m : ℝ → ℝ} {L y z : ℝ}

def bin (L y : ℝ) : ℤ := ⌊L*y⌋
def bags (Γ : Finset ℝ) (L : ℝ) := Γ.image (bin L)
def bag (Γ : Finset ℝ) (m : ℝ → ℝ) (L : ℝ) (i : ℤ) := ∑ y ∈ Γ with bin L y = i, m y
def energy (Γ : Finset ℝ) (m : ℝ → ℝ) (L : ℝ) :=
  ∑ i ∈ bags Γ L, (bag Γ m L i)^2

def near (Γ : Finset ℝ) (m : ℝ → ℝ) (D : ℝ) :=
  ∑ y ∈ Γ, ∑ z ∈ Γ, if |y-z| ≤ D then m y*m z else 0

def J (k : ℤ) : ℝ := 1/(1+(k:ℝ)^2)
def Jtotal : ℝ := ∑' k : ℤ, J k

lemma J_nn (k : ℤ) : 0 ≤ J k := by unfold J; positivity

lemma J_flip (k : ℤ) : J (-k) = J k := by simp [J]

lemma J_sum : Summable J := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [J_flip,and_self]
  have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))
  apply (summable_nat_add_iff 1).mp
  refine ((summable_nat_add_iff 1).mpr h).of_nonneg_of_le (fun k => J_nn _) (fun k => ?_)
  rw [J,Int.cast_natCast]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma Jtotal_nn : 0 ≤ Jtotal := tsum_nonneg J_nn

lemma row (S : Finset ℤ) (i : ℤ) : ∑ j ∈ S, J (i-j) ≤ Jtotal := by
  rw [← sum_image (f:=J) (g:=fun j => i-j) (by intro a ha b hb h; exact sub_right_inj.mp h)]
  exact J_sum.sum_le_tsum _ (fun k _ => J_nn k)

lemma bin_surj (Γ : Finset ℝ) (L : ℝ) (y : ℝ) (hy : y ∈ Γ) : bin L y ∈ bags Γ L :=
  mem_image_of_mem _ hy

lemma bin_diff (hL : 0 < L) :
    |(bin L y:ℝ)-(bin L z:ℝ)| ≤ L*|y-z|+1 := by
  have hx := Int.floor_le (L*y)
  have hy := Int.lt_floor_add_one (L*y)
  have hz := Int.floor_le (L*z)
  have hw := Int.lt_floor_add_one (L*z)
  change _ ≤ _
  rw [abs_le]
  unfold bin
  constructor <;>
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (y-z)) hL.le,
      mul_le_mul_of_nonneg_left (neg_abs_le (y-z)) hL.le]

lemma floor_close (hL : 0 < L) (he : bin L y = bin L z) : |y-z| ≤ 1/L := by
  have hx := Int.floor_le (L*y)
  have hy := Int.lt_floor_add_one (L*y)
  have hz := Int.floor_le (L*z)
  have hw := Int.lt_floor_add_one (L*z)
  unfold bin at he
  rw [he] at hx hy
  rw [le_div_iff₀ hL,← abs_of_pos hL,← abs_mul,abs_le]
  constructor <;> linarith

lemma J_comp (hL : 0 < L) :
    1/(1+(L*(y-z))^2) ≤ 4*J (bin L y-bin L z) := by
  have h := bin_diff (y:=y) (z:=z) hL
  have hp : 0 ≤ L*|y-z| := by positivity
  have hs := mul_le_mul h h (abs_nonneg _) (by positivity)
  rw [← sq,← sq,sq_abs] at hs
  have hb : (L*(y-z))^2 = (L*|y-z|)^2 := by rw [mul_pow,mul_pow,sq_abs]
  rw [J,Int.cast_sub,← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hs, hb, sq_nonneg (L*|y-z|-1), hp]

lemma bin_energy (hL : 0 < L) (hm : ∀ y ∈ Γ, 0 ≤ m y) :
    energy Γ m L ≤ near Γ m (1/L) := by
  have he : energy Γ m L = ∑ y ∈ Γ, m y*bag Γ m L (bin L y) := by
    unfold energy
    simp_rw [sq]
    calc
      _ = ∑ i ∈ bags Γ L, ∑ y ∈ Γ with bin L y = i, m y*bag Γ m L (bin L y) := by
        refine sum_congr rfl fun i hi => ?_
        rw [show bag Γ m L i*bag Γ m L i = (∑ y ∈ Γ with bin L y = i, m y)*bag Γ m L i by rfl,
          sum_mul]
        exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
      _ = _ := sum_fiberwise_of_maps_to (bin_surj Γ L) _
  rw [he,near]
  refine sum_le_sum fun y hy => ?_
  rw [bag,mul_sum,sum_filter]
  refine sum_le_sum fun z hz => ?_
  by_cases h : bin L z = bin L y
  · rw [ite_eq_left h,ite_eq_left (floor_close hL h.symm)]
  · rw [ite_eq_right h]
    split_ifs <;> positivity [hm y hy,hm z hz]

def binQ (Γ : Finset ℝ) (m : ℝ → ℝ) (L : ℝ) :=
  ∑ i ∈ bags Γ L, ∑ j ∈ bags Γ L, bag Γ m L i*bag Γ m L j*J (i-j)

lemma binQ_expand :
    binQ Γ m L = ∑ y ∈ Γ, ∑ z ∈ Γ, m y*m z*J (bin L y-bin L z) := by
  unfold binQ
  calc
    _ = ∑ i ∈ bags Γ L, ∑ y ∈ Γ with bin L y = i, ∑ j ∈ bags Γ L,
        m y*bag Γ m L j*J (bin L y-j) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [show bag Γ m L i*bag Γ m L j*J (i-j) =
          (∑ y ∈ Γ with bin L y = i, m y)*bag Γ m L j*J (i-j) by rfl,sum_mul,sum_mul]
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ = ∑ y ∈ Γ, ∑ j ∈ bags Γ L, m y*bag Γ m L j*J (bin L y-j) :=
      sum_fiberwise_of_maps_to (bin_surj Γ L) _
    _ = _ := by
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_fiberwise_of_maps_to (bin_surj Γ L) (fun z => m y*m z*J (bin L y-bin L z))]
      refine sum_congr rfl fun j hj => ?_
      rw [bag,mul_sum,sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

lemma Q_bin (hL : 0 < L) (hm : ∀ y ∈ Γ, 0 ≤ m y) : Q Γ m L ≤ 4*binQ Γ m L := by
  rw [Q,binQ_expand,mul_sum]
  apply sum_le_sum
  intro y hy
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  have he := mul_le_mul_of_nonneg_left (J_comp (y:=y) (z:=z) hL) (mul_nonneg (hm y hy) (hm z hz))
  exact le_trans (le_of_eq (by ring)) (he.trans (le_of_eq (by ring)))

lemma binQ_upper : binQ Γ m L ≤ Jtotal*energy Γ m L := by
  let S := bags Γ L
  let v := bag Γ m L
  have hone : ∑ i ∈ S, ∑ j ∈ S, v i^2*J (i-j) ≤ Jtotal*energy Γ m L := by
    rw [energy,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum,mul_comm Jtotal]
    exact mul_le_mul_of_nonneg_left (row S i) (sq_nonneg _)
  have htwo : (∑ i ∈ S, ∑ j ∈ S, v j^2*J (i-j)) = ∑ i ∈ S, ∑ j ∈ S, v i^2*J (i-j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [← J_flip (i-j),neg_sub]
  have h : 2*binQ Γ m L ≤
      (∑ i ∈ S, ∑ j ∈ S, v i^2*J (i-j))+(∑ i ∈ S, ∑ j ∈ S, v j^2*J (i-j)) := by
    unfold binQ
    change 2*(∑ i ∈ S, ∑ j ∈ S, v i*v j*J (i-j)) ≤ _
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hh : 2*v i*v j ≤ v i^2+v j^2 := by nlinarith [sq_nonneg (v i-v j)]
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hh (J_nn (i-j))
  rw [htwo] at h
  linarith

lemma Q_near (hL : 0 < L) (hm : ∀ y ∈ Γ, 0 ≤ m y) :
    Q Γ m L ≤ 4*Jtotal*near Γ m (1/L) := by
  apply (Q_bin hL hm).trans
  exact (mul_le_mul_of_nonneg_left (binQ_upper.trans
    (mul_le_mul_of_nonneg_left (bin_energy hL hm) Jtotal_nn)) (by norm_num)).trans
    (le_of_eq (by ring))

end LogPair
end

noncomputable section
namespace LogPair
open Finset MeasureTheory
open scoped Classical

variable {Γ : Finset ℝ} {m : ℝ → ℝ} {Y c T : ℝ}

def sample (Γ : Finset ℝ) (m : ℝ → ℝ) (Y c : ℝ) :=
  ∑ n ∈ I Y, |P Γ m 2 (grid c n)|/(n:ℝ)

lemma sample_abs (hy : 2 ≤ Y) (hc : 0 < c) (hm : ∀ y ∈ Γ, 0 ≤ m y) :
    sample Γ m Y c ≤ 6*Real.exp 1*width Y*Q Γ m (width Y) := by
  have hL := width_pos hy
  have he (n : ℕ) (_ : n ∈ I Y) :
      Integrable (fun x => (pulse 2 (grid c n) x/(n:ℝ))*H Γ m x) := by
    convert (H_integrable (Γ:=Γ) (m:=m) (by norm_num : 0 < (2:ℝ)) (grid c n)).div_const
      (n:ℝ) using 1
    ext x
    ring
  have hf : Integrable (fun x => ∑ n ∈ I Y, (pulse 2 (grid c n) x/(n:ℝ))*H Γ m x) :=
    integrable_finsetSum _ he
  have hL' : 0 < 1/width Y := one_div_pos.mpr hL
  have hh : Integrable (fun x : ℝ =>
      (3*Real.exp 1*pulse (1/width Y) (center c Y) x)*H Γ m x) := by
    simpa only [mul_assoc] using (H_integrable (Γ:=Γ) (m:=m) hL' (center c Y)).const_mul
      (3*Real.exp 1)
  have hl (x : ℝ) : (∑ n ∈ I Y, (pulse 2 (grid c n) x/(n:ℝ))*H Γ m x) ≤
      (3*Real.exp 1*pulse (1/width Y) (center c Y) x)*H Γ m x := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (grid_pulse hy hc x) (H_nn _ _ _)
  calc
    _ = ∫ x : ℝ, ∑ n ∈ I Y, (pulse 2 (grid c n) x/(n:ℝ))*H Γ m x := by
      rw [sample,integral_finsetSum _ he]
      refine sum_congr rfl fun n hn => ?_
      rw [abs_of_nonneg (P_nn (by norm_num : 0 < (2:ℝ)) _),← H_laplace (by norm_num : 0 < (2:ℝ))]
      simp_rw [div_mul_eq_mul_div]
      rw [integral_div]
    _ ≤ ∫ x : ℝ, (3*Real.exp 1*pulse (1/width Y) (center c Y) x)*H Γ m x :=
      integral_mono hf hh hl
    _ = 3*Real.exp 1*P Γ m (1/width Y) (center c Y) := by
      simp_rw [mul_assoc]
      rw [integral_const_mul,integral_const_mul,H_laplace hL']
    _ ≤ _ := (mul_le_mul_of_nonneg_left (P_scale hL _ hm) (by positivity)).trans
      (le_of_eq (by ring))

lemma log2p : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma width_upper (hy : 2 ≤ Y) : width Y ≤ (1+2/Real.log 2)*Real.log Y := by
  have hl := Real.log_le_log (by norm_num) hy
  have he := (mul_le_mul_of_nonneg_left hl (by positivity [log2p] : 0 ≤ 2/Real.log 2))
  rw [div_mul_cancel₀ _ log2p.ne'] at he
  unfold width
  linarith

lemma width_large (hy : 2 ≤ Y) : 2 ≤ width Y := by
  unfold width
  linarith [Real.log_nonneg (show 1 ≤ Y by linarith)]

lemma logRatio (hy : 2 ≤ Y) (hT : 2 ≤ T) (ht : T ≤ 16*Y^4) : (1/width Y)*Real.log T ≤ 8 := by
  have hY : 0 < Y := by linarith
  have ht' : 0 < T := by linarith
  have hw := width_pos hy
  rw [one_div_mul_eq_div,div_le_iff₀ hw]
  have hh := Real.log_le_log ht' ht
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at hh
  norm_num at hh
  unfold width
  linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hy]

lemma near_mass (hm : ∀ y ∈ Γ, 0 ≤ m y) (D : ℝ) : near Γ m D ≤ (mass Γ m)^2 := by
  rw [near,mass,sq,sum_mul]
  refine sum_le_sum fun y hy => ?_
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hm y hy) (hm z hz)

def mulZ (y : ℝ) : ℝ := analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)

def Full (Γ : Finset ℝ) (I : Set ℝ) := ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < mulZ y

lemma mulZ_nn (y : ℝ) : 0 ≤ mulZ y := by unfold mulZ; positivity

lemma full_sub {Γ : Finset ℝ} {I J : Set ℝ} [DecidablePred (· ∈ J)] (h : Full Γ I) (hJI : J ⊆ I) :
    Full (Γ.filter fun y => y ∈ J) J := by
  intro y
  rw [mem_filter,h]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hJI h.1,h.2⟩,h.1⟩⟩

lemma small_scale (Γ : Finset ℝ) (hΓ : Full Γ (Set.Ioc 0 20)) (hT : T < 20) :
    ∃ S : Finset ℝ, Full S (Set.Ioc 0 T) ∧
      ∀ D : ℝ, near S mulZ D ≤ mass Γ mulZ*mass S mulZ := by
  let S := Γ.filter fun y => y ∈ Set.Ioc 0 T
  refine ⟨S,full_sub hΓ (Set.Ioc_subset_Ioc le_rfl hT.le),?_⟩
  intro D
  have h₁ : mass S mulZ ≤ mass Γ mulZ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => mulZ_nn y)
  have h₂ : 0 ≤ mass S mulZ := sum_nonneg fun y _ => mulZ_nn y
  exact (near_mass (fun y _ => mulZ_nn y) D).trans
    ((le_of_eq (sq _)).trans (mul_le_mul_of_nonneg_right h₁ h₂))

def input : Prop :=
  RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
   ∃ Γ : Finset ℝ, Full Γ (Set.Ioc 0 T) ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
    near Γ mulZ D ≤ C*(1+D*Real.log T)*mass Γ mulZ

lemma transfer (h : input) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 2 ≤ Y → 2 ≤ T → T ≤ 16*Y^4 →
      ∃ Γ : Finset ℝ, Full Γ (Set.Ioc 0 T) ∧ ∀ c : ℝ, 0 < c →
        sample Γ mulZ Y c ≤ C*mass Γ mulZ*Real.log Y := by
  obtain ⟨C,hC,h⟩ := h rh
  obtain ⟨Γ20,hΓ20,_⟩ := h 20 le_rfl
  let B := 9*C+mass Γ20 mulZ
  have hm20 : 0 ≤ mass Γ20 mulZ := sum_nonneg fun y _ => mulZ_nn y
  have hB : 0 < B := by unfold B; positivity
  let cost := 24*Real.exp 1*(1+2/Real.log 2)*(Jtotal+1)*B
  have hcost : 0 < cost := by unfold cost; positivity [Jtotal_nn,log2p]
  refine ⟨cost,hcost,?_⟩
  intro Y T hy ht ht'
  have hL := width_pos hy
  have hD : 1/width Y ≤ 2 := (div_le_iff₀ hL).mpr (by linarith [width_large hy])
  have hx : 0 ≤ Real.log Y := log2p.le.trans (Real.log_le_log (by norm_num) hy)
  have hnear : ∃ Γ : Finset ℝ, Full Γ (Set.Ioc 0 T) ∧
      near Γ mulZ (1/width Y) ≤ B*mass Γ mulZ := by
    by_cases hT : 20 ≤ T
    · obtain ⟨Γ,hΓ,hg⟩ := h T hT
      refine ⟨Γ,hΓ,(hg (1/width Y) (by positivity) hD).trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun y _ => mulZ_nn y)
      unfold B
      nlinarith [mul_le_mul_of_nonneg_left (logRatio hy ht ht') hC.le]
    · obtain ⟨Γ,hΓ,hg⟩ := small_scale Γ20 hΓ20 (lt_of_not_ge hT)
      exact ⟨Γ,hΓ,(hg _).trans (mul_le_mul_of_nonneg_right (by unfold B; linarith)
        (sum_nonneg fun y _ => mulZ_nn y))⟩
  obtain ⟨Γ,hΓ,hbound⟩ := hnear
  have hm : 0 ≤ mass Γ mulZ := sum_nonneg fun y _ => mulZ_nn y
  refine ⟨Γ,hΓ,fun c hc => ?_⟩
  calc
    _ ≤ 6*Real.exp 1*width Y*Q Γ mulZ (width Y) := sample_abs hy hc (fun y _ => mulZ_nn y)
    _ ≤ 6*Real.exp 1*width Y*(4*Jtotal*(B*mass Γ mulZ)) :=
      mul_le_mul_of_nonneg_left ((Q_near hL (fun y _ => mulZ_nn y)).trans
        (mul_le_mul_of_nonneg_left hbound (by positivity [Jtotal_nn]))) (by positivity)
    _ = (width Y) * (24*Real.exp 1*Jtotal*(B*mass Γ mulZ)) := by ring
    _ ≤ ((1+2/Real.log 2)*Real.log Y) * (24*Real.exp 1*(Jtotal+1)*(B*mass Γ mulZ)) :=
      mul_le_mul (width_upper hy) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (by positivity))
        (mul_nonneg hB.le hm))
        (by positivity [Jtotal_nn]) (by positivity [log2p])
    _ = _ := by unfold cost; ring

end LogPair
end

noncomputable section
namespace LogPair
open Finset

lemma fitInput (h : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
(∑ y ∈ Γ, ∑ z ∈ Γ, if |y-z| ≤ D then (m y:ℝ)*m z else 0) ≤
 C*(1+D*Real.log T)*(∑ y ∈ Γ, (m y:ℝ))
)) : input := by
  unfold input
  intro rh
  obtain ⟨C,hC,h⟩ := h rh
  refine ⟨C,hC,fun T hT => ?_⟩
  obtain ⟨Γ,hΓ,hbound⟩ := h T hT
  refine ⟨Γ,fun y => ?_,?_⟩
  · have hy := hΓ y
    simpa only [mulZ,Nat.cast_pos] using hy
  · intro D hD hD'
    exact hbound D hD hD'

theorem consequence (h : input) : (
  open MeasureTheory in
  open scoped Classical in
  RiemannHypothesis →
  let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
  let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

  let P : Finset ℝ → ℝ → ℝ := fun Γ x => ∑ y ∈ Γ, ∑ z ∈ Γ,
   (m y:ℝ)*m z * (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)

  ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 2 ≤ Y → 2 ≤ T → T ≤ 16*Y^4 →
   ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧ ∀ c : ℝ, 0 < c → c ≤ 2 →
   (∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊Y^2⌋₊, |P Γ (c*n)|/(n:ℝ)) ≤
   C*(∑ y ∈ Γ, (m y:ℝ))*Real.log Y
) := by
  dsimp only
  intro rh
  obtain ⟨C,hC,h⟩ := transfer h rh
  refine ⟨C,hC,?_⟩
  intro Y T hy ht ht'
  obtain ⟨Γ,hΓ,h⟩ := h Y T hy ht ht'
  refine ⟨Γ,fun y => ?_,?_⟩
  · simpa only [Full,mulZ,Nat.cast_pos] using hΓ y
  · intro c hc _
    have hh := h c hc
    simpa only [sample,mass,P,I,grid,lor,mulZ,show (2:ℝ)*2=4 by norm_num,
      show (2:ℝ)^2=4 by norm_num] using hh

end LogPair
end

theorem Conjectures.TriangleLogSaving.Am110b : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

let P : Finset ℝ → ℝ → ℝ := fun Γ x => ∑ y ∈ Γ, ∑ z ∈ Γ,
 (m y:ℝ)*m z * (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)

∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 2 ≤ Y → 2 ≤ T → T ≤ 16*Y^4 →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧ ∀ c : ℝ, 0 < c → c ≤ 2 →
 (∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊Y^2⌋₊, |P Γ (c*n)|/(n:ℝ)) ≤
 C*(∑ y ∈ Γ, (m y:ℝ))*Real.log Y
) := by
  exact LogPair.consequence (LogPair.fitInput Conjectures.TriangleLogSaving.Am110a)
