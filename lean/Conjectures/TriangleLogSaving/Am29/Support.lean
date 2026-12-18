import Conjectures.TriangleLogSaving.Q04.CutSolution
import Conjectures.TriangleLogSaving.Am112.AmShift
import Conjectures.TriangleLogSaving.Am110a
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-
Auxiliary logarithmic kernel from our AM110b lane; dyadic telescope and sampling from our Q03 lane.
The imported unconditional shift sieve is the registered AM112 proof; centered Cramer energy is in Q04.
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

namespace LogPair
noncomputable section

def mulZ (y : ℝ) : ℝ := analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)

theorem mulZ_nn (y : ℝ) : 0≤mulZ y := by unfold mulZ; positivity

end
end LogPair

namespace StepVariance
open MeasureTheory
theorem pos_int {f : ℝ → ℂ} (hf : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact fun t ht => (hf t ((lt_min ha hb).trans_le ht.1)).continuousWithinAt

theorem sq_int {f : ℝ → ℂ} (hf : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => ‖f t‖^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact fun t ht => ((hf t ((lt_min ha hb).trans_le ht.1)).norm.pow 2).continuousWithinAt

end StepVariance

namespace StepVariance
open CutAvg MeasureTheory Finset
noncomputable section

def regular (f : ℝ → ℂ) := ∀ t : ℝ, 0 < t → ContinuousAt f t
def smooth (F V : ℝ → ℂ) := ∀ t : ℝ, 0 < t → HasDerivAt F (V t) t
def sqArea (f : ℝ → ℂ) (a b : ℝ) := ∫ x in a..b, ‖f x‖^2

theorem area_mono {f : ℝ → ℂ} (hf : regular f)
    {a b c d : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    sqArea f a b ≤ sqArea f c d :=
  intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall (fun x => sq_nonneg (‖f x‖)))
    (sq_int hf hc (hc.trans_le (hca.trans (hab.trans hbd))))

theorem area_pos (f : ℝ → ℂ) {a b : ℝ} (h : a ≤ b) :
    0 ≤ sqArea f a b := intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)

theorem norm_int_sq {V : ℝ → ℂ} (hv : regular V) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ t in a..b, V t‖ ^ 2 ≤ (b-a)*sqArea V a b := by
  rcases hab.eq_or_lt with he|h
  · simp [he]
  let m := ∫ t in a..b, ‖V t‖
  have hw := (pos_int hv ha (ha.trans h)).norm
  have hs := sq_int hv ha (ha.trans h)
  have hh := intervalIntegral.integral_mono_on hab (hw.const_mul (2*(b-a)*m))
    ((hs.const_mul ((b-a)^2)).add (intervalIntegrable_const (c:=m^2)))
    (fun t _ => show 2*(b-a)*m*‖V t‖ ≤ (b-a)^2*‖V t‖^2+m^2 by
      linarith only [sq_nonneg ((b-a)*‖V t‖-m)])
  rw [intervalIntegral.integral_add (hs.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hh
  have hz : m^2 ≤ (b-a)*sqArea V a b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    unfold m sqArea at *
    linarith only [hh]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans hz

theorem variation_sq {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖F b-F a‖^2 ≤ (b-a)*sqArea V a b := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (f':=V) (a:=a) (b:=b)
    (fun t ht => hf t ((lt_min ha (ha.trans_le hab)).trans_le ht.1))
    (pos_int hv ha (ha.trans_le hab))
  rw [←he]
  exact norm_int_sq hv ha hab

theorem square_le_two (a b : ℂ) : ‖a‖^2 ≤ 2*‖b‖^2+2*‖b-a‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2).trans
  rw [norm_sub_rev]
  linarith only [sq_nonneg (‖b‖-‖b-a‖)]

theorem sample_sq {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {a : ℝ} (ha : 0 < a) :
    ‖F a‖^2 ≤ 2*sqArea F a (a+1)+2*sqArea V a (a+1) := by
  have h : a ≤ a+1 := by linarith
  have hk : regular F := fun t ht => (hf t ht).continuousAt
  have he (b : ℝ) (hb : b ∈ Set.Icc a (a+1)) : ‖F a‖^2 ≤ 2*‖F b‖^2 + 2*sqArea V a (a+1) := by
    have hx := (variation_sq hf hv ha hb.1).trans
      (mul_le_of_le_one_left (area_pos V hb.1) (by linarith [hb.2]))
    linarith only [hx.trans (area_mono hv ha le_rfl hb.1 hb.2),square_le_two (F a) (F b)]
  have hs := sq_int hk ha (ha.trans_le h)
  have hi := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c:=‖F a‖^2))
    ((hs.const_mul 2).add (intervalIntegrable_const (c:=2*sqArea V a (a+1)))) he
  rw [intervalIntegral.integral_add (hs.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul,add_sub_cancel_left,one_mul,one_mul] at hi
  exact hi

theorem sample_sum {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {M : ℕ} (hM : 0 < M) {s : Finset ℕ} (hs : s ⊆ Ico M (4*M)) :
    (∑ j ∈ s, ‖F j‖^2) ≤ 2*sqArea F M (4*M)+2*sqArea V M (4*M) := by
  have hi (f : ℝ → ℂ) (hf' : regular f) :
      (∑ j ∈ Ico M (4*M), sqArea f j (j+1)) = sqArea f M (4*M) := by
    have he := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n : ℕ => (n:ℝ))
      (f:=fun t => ‖f t‖^2) (by omega : M ≤ 4*M) (fun i hi => sq_int hf'
        (by exact_mod_cast hM.trans_le hi.1) (by positivity))
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,sqArea] using he
  apply (sum_le_sum_of_subset_of_nonneg hs (f:=fun j : ℕ => ‖F j‖^2)
    (fun _ _ _ => sq_nonneg _)).trans
  apply (sum_le_sum (s:=Ico M (4*M)) (fun j hj => sample_sq hf hv
    (by exact_mod_cast hM.trans_le (mem_Ico.mp hj).1 : 0 < (j:ℝ)))).trans_eq
  rw [sum_add_distrib,←mul_sum,←mul_sum,hi F (fun t ht => (hf t ht).continuousAt),hi V hv]

theorem shift_sum {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {M h : ℕ} (hM : 0 < M) (hh : h ≤ M) :
    (∑ j ∈ Ico M (2*M), ‖F (j+h)-F j‖^2) ≤ (h:ℝ)^2*sqArea V M (4*M) := by
  have hstep (j : ℕ) (hj : j ∈ Ico M (2*M)) :
      ‖F (j+h)-F j‖^2 ≤ h*∑ i ∈ range h, sqArea V (j+i) (j+i+1) := by
    have hjp : 0 < (j:ℝ) := by exact_mod_cast hM.trans_le (mem_Ico.mp hj).1
    have he := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i : ℕ => (j:ℝ)+i)
      (f:=fun t => ‖V t‖^2) (n:=h) (fun i _ => sq_int hv (by positivity) (by positivity))
    have hw : (∑ i ∈ range h, sqArea V (j+i) (j+i+1)) = sqArea V j (j+h) := by
      simpa only [Nat.cast_add_one,←add_assoc,Nat.cast_zero,add_zero,sqArea] using he
    rw [hw]
    simpa only [add_sub_cancel_left] using variation_sq hf hv hjp
      (by simp : (j:ℝ) ≤ j+h)
  have hinner (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ Ico M (2*M), sqArea V (j+i) (j+i+1)) ≤ sqArea V M (4*M) := by
    have he := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a:=fun j : ℕ => (j:ℝ)+i) (f:=fun t => ‖V t‖^2) (by omega : M ≤ 2*M)
      (fun j hj => sq_int hv (by have hp := hM.trans_le hj.1; positivity)
        (by positivity))
    have h₁ : (∑ j ∈ Ico M (2*M), sqArea V (j+i) (j+i+1)) =
        sqArea V (M+i) (2*M+i) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_right_comm _ (1:ℝ) (i:ℝ),Nat.cast_mul,Nat.cast_ofNat,
        sqArea] using he
    rw [h₁]
    exact area_mono hv (by positivity) (by simp)
      (by linarith [Nat.cast_nonneg (α:=ℝ) M])
      (by exact_mod_cast (show 2*M+i ≤ 4*M by have := mem_range.mp hi;omega))
  apply (sum_le_sum hstep).trans
  rw [←mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hinner) (Nat.cast_nonneg _)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
end StepVariance

namespace StepVariance
open CutAvg Finset
noncomputable section
def D (h x : ℕ) := E x - E (x-h)
def mirror (N h : ℕ) := ∑ x ∈ Ico 1 N, D h x * D h (N-x)
theorem E_zero : E 0 = 0 := by simp [E]

theorem mirror_square (N h : ℕ) :
    |mirror N h| ≤ ∑ x ∈ Ico 1 N, D h x ^ 2 := by
  have he : (∑ j ∈ Ico 1 N, D h (N-j)^2) = ∑ j ∈ Ico 1 N, D h j ^ 2 := by
    refine sum_bij' (fun j _ => N-j) (fun j _ => N-j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro j hj;simp only [mem_Ico] at hj ⊢;omega
  have hp (j : ℕ) : |D h j * D h (N-j)| ≤ (D h j^2+D h (N-j)^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (D h j-D h (N-j)),sq_nonneg (D h j+D h (N-j))]
  unfold mirror
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hp j))).trans
  rw [←sum_div,sum_add_distrib,he]
  linarith

end
end StepVariance

namespace StepVariance
open CutAvg Finset
noncomputable section

def avg (n h : ℕ) := (∑ j ∈ range h, S (n-j))/(h:ℝ)
def layer (n h : ℕ) := avg n h - avg n (2*h)

theorem shift_conv (N a b : ℕ) :
    (∑ x ∈ Ico 1 N, E (x-a) * E (N-x-b)) = R (N-a-b) := by
  have hs : Ico (1+a) (N-b) ⊆ Ico 1 N := Ico_subset_Ico (by omega) (by omega)
  have hh (x : ℕ) (_ : x ∈ Ico 1 N) (hx : x ∉ Ico (1+a) (N-b)) :
      E (x-a)*E (N-x-b) = 0 := by
    rw [mem_Ico] at hx
    rcases (by omega : x ≤ a ∨ N-x ≤ b) with ha|hb
    · rw [Nat.sub_eq_zero_of_le ha,E_zero,zero_mul]
    · rw [Nat.sub_eq_zero_of_le hb,E_zero,mul_zero]
  rw [←sum_subset hs hh,R]
  refine sum_bij' (fun x _ => x-a) (fun j _ => j+a) ?_ ?_ ?_ ?_ ?_
  all_goals intro j hj;simp only [mem_Ico] at hj ⊢
  all_goals first | omega | rw [show N-j-b=N-a-b-(j-a) by omega]

theorem mirror_id (n h : ℕ) :
    mirror n h = R n-R (n-h)-R (n-h)+R (n-2*h) := by
  have hb (a b : ℕ) := shift_conv n a b
  have h₁ := hb 0 0
  have h₂ := hb 0 h
  have h₃ := hb h 0
  simp only [Nat.sub_zero] at h₁ h₂ h₃
  unfold mirror D
  simp_rw [sub_mul,mul_sub,sum_sub_distrib]
  rw [h₁,h₂,h₃,hb h h,Nat.sub_sub,←two_mul]
  ring

theorem sum_R (n : ℕ) :
    R n = ∑ x ∈ Icc 1 n, E x * E (n-x) := by
  apply sum_subset
  · intro x hx
    simp only [mem_Icc,mem_Ico] at hx ⊢
    omega
  · intro x hx hy
    simp only [mem_Icc,mem_Ico] at hx hy
    rw [show n-x=0 by omega,E_zero,mul_zero]

theorem R_step (n : ℕ) : R n - R (n-1) = S n := by
  cases n with
  | zero => simp [S]
  | succ n =>
    rw [show n+1-1=n by omega,R,show Ico 1 (n+1) = Icc 1 n by
      ext i;simp only [mem_Icc,mem_Ico];omega,sum_R n,←sum_sub_distrib]
    have he : S (n+1) = ∑ a ∈ Icc 1 n, z a * E (n+1-a) := by
      unfold S
      rw [sum_Icc_succ_top (by omega),Nat.sub_self,Icc_eq_empty_of_lt (by omega : (0:ℕ)<1),sum_empty,add_zero]
      apply sum_congr rfl
      intro a _
      rw [←mul_sum,E]
    rw [he]
    refine sum_bij' (fun x _ => n+1-x) (fun x _ => n+1-x) ?_ ?_ ?_ ?_ ?_
    all_goals intro x hx;simp only [mem_Icc] at hx ⊢
    all_goals try omega
    rw [show n+1-(n+1-x)=x by omega,←mul_sub,mul_comm (z _),
      show n+1-x=n-x+1 by omega]
    have ht : E (n-x+1)-E (n-x)=z (n-x+1) := by
      rw [E,E,sum_Icc_succ_top (by omega),add_sub_cancel_left]
    rw [ht]

theorem avg_id (n h : ℕ) : avg n h = (R n-R (n-h))/(h:ℝ) := by
  have ht := sum_range_sub' (fun j => R (n-j)) h
  simp only [Nat.sub_zero,←Nat.sub_sub,R_step] at ht
  rw [avg,ht]

theorem layer_id (n h : ℕ) (hh : 0 < h) :
    layer n h = mirror n h / (2*(h:ℝ)) := by
  rw [layer,avg_id,avg_id,mirror_id,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem telescope (n k : ℕ) :
    (∑ i ∈ range k, layer n (2^i)) = S n - avg n (2^k) := by
  have hu : avg n 1 = S n := by simp [avg]
  simpa only [layer,pow_succ',pow_zero,hu] using sum_range_sub' (fun i => avg n (2^i)) k

end
end StepVariance

namespace LogMoment
open Finset
noncomputable section

def win (f : ℕ→ℝ) (h x : ℕ) : ℝ := ∑ i∈Icc 1 h, f (x+i)

def corr (f : ℕ→ℝ) (N d : ℕ) : ℝ := ∑ x ∈ Icc 1 (2*N), f x*f (x+d)

theorem corr_nonneg {f : ℕ→ℝ} (hf : ∀ x, 0≤f x) (N d : ℕ) : 0≤corr f N d :=
  sum_nonneg (fun x _ => mul_nonneg (hf x) (hf (x+d)))

theorem shifted_product_le {f : ℕ→ℝ} (hf : ∀ x, 0≤f x) {N a b : ℕ}
    (ha : a≤b) (hb : b≤N) :
    (∑ x∈Icc 1 N, f (x+a)*f (x+b)) ≤ corr f N (b-a) := by
  let s := Icc 1 N
  have hsub : (s.image (fun x => x+a))⊆Icc 1 (2*N) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hy
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h : (∑ x∈Icc 1 N, f (x+a)*f (x+b)) =
      ∑ x∈s.image (fun x => x+a), f x*f (x+(b-a)) := by
    rw [sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
    apply sum_congr rfl
    intro x _
    rw [Nat.add_assoc,Nat.add_sub_of_le ha]
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => mul_nonneg (hf x) (hf _))

theorem gap_sum_le {g : ℕ→ℝ} (hg : ∀ x, 0≤g x) {a h : ℕ} (ha : a≤h) :
    (∑ b∈Icc 1 h, g (max a b-min a b)) ≤ g 0+2*∑ d∈Icc 1 h, g d := by
  let S := Icc 1 h
  let A := S.filter (fun b => b≤a)
  let B := S.filter (fun b => ¬b≤a)
  have hsplit : (∑ b∈S, g (max a b-min a b)) =
      (∑ b∈A, g (max a b-min a b))+(∑ b∈B, g (max a b-min a b)) := by
    rw [←sum_filter_add_sum_filter_not (s:=S) (p:=fun b => b≤a)]
  have hA : (∑ b∈A, g (max a b-min a b))≤∑ d∈insert 0 S, g d := by
    have hA' : A.image (fun b => a-b) ⊆ insert 0 S := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      by_cases h₀ : a-b=0
      · exact mem_insert.mpr (Or.inl h₀)
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans ha⟩)
    calc
      _ = ∑ b∈A, g (a-b) := by
        apply sum_congr rfl
        intro b hb
        have hba := (mem_filter.mp hb).2
        rw [max_eq_left hba,min_eq_right hba]
      _ = ∑ d∈A.image (fun b => a-b), g d := by
        rw [sum_image]
        intro x hx y hy he
        have h₁ := (mem_filter.mp hx).2
        have h₂ := (mem_filter.mp hy).2
        change a-x=a-y at he
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA' (fun x _ _ => hg x)
  have hB : (∑ b∈B, g (max a b-min a b))≤∑ d∈S, g d := by
    have hB' : B.image (fun b => b-a) ⊆ S := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans (mem_Icc.mp hb₁).2⟩
    calc
      _ = ∑ b∈B, g (b-a) := by
        apply sum_congr rfl
        intro b hb
        have hba := le_of_lt (lt_of_not_ge (mem_filter.mp hb).2)
        rw [max_eq_right hba,min_eq_left hba]
      _ = ∑ d∈B.image (fun b => b-a), g d := by
        rw [sum_image]
        intro x hx y hy he
        have h₁ := (mem_filter.mp hx).2
        have h₂ := (mem_filter.mp hy).2
        change x-a=y-a at he
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB' (fun x _ _ => hg x)
  have hn : 0∉S := by simp [S]
  rw [sum_insert hn] at hA
  change (∑ b∈S, g (max a b-min a b)) ≤ _
  rw [hsplit]
  linarith only [hA,hB]

theorem win_energy {f : ℕ→ℝ} (hf : ∀ x, 0≤f x) {N h : ℕ} (hh : h≤N) :
    (∑ x∈Icc 1 N, (win f h x)^2) ≤
      (h:ℝ)*(corr f N 0+2*∑ d∈Icc 1 h, corr f N d) := by
  let S := Icc 1 h
  have hr : ∀ a∈S, ∀ b∈S,
      (∑ x∈Icc 1 N, f (x+a)*f (x+b))≤corr f N (max a b-min a b) := by
    intro a ha b hb
    by_cases h : a≤b
    · rw [max_eq_right h,min_eq_left h]
      exact shifted_product_le hf h ((mem_Icc.mp hb).2.trans hh)
    · have hh' := le_of_lt (lt_of_not_ge h)
      rw [max_eq_left hh',min_eq_right hh']
      simp_rw [mul_comm (f (_+a))]
      exact shifted_product_le hf hh' ((mem_Icc.mp ha).2.trans hh)
  unfold win
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm (s:=Icc 1 N)]
  calc
    _ = ∑ a∈S, ∑ b∈S, ∑ x∈Icc 1 N, f (x+a)*f (x+b) := by
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ ≤ ∑ a∈S, ∑ b∈S, corr f N (max a b-min a b) :=
      sum_le_sum (fun a ha => sum_le_sum (fun b hb => hr a ha b hb))
    _ ≤ ∑ a∈S, (corr f N 0+2*∑ d∈Icc 1 h, corr f N d) :=
      sum_le_sum (fun a ha => gap_sum_le (corr_nonneg hf N) (mem_Icc.mp ha).2)
    _ = _ := by simp only [S,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

end
end LogMoment

namespace LogMoment
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def centeredWin := win (fun a : ℕ => Λ a-1)

theorem centered_eq (h x : ℕ) : centeredWin h x=win (fun a : ℕ => Λ a) h x-h := by
  simp only [centeredWin,win,sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul,mul_one]

theorem diagonal_bound {N : ℕ} (hN : 4≤N) :
    corr (fun a : ℕ => Λ a) N 0≤28*(N:ℝ)*Real.log N := by
  let s := Icc 1 (2*N)
  have hn : (0:ℝ)<N := by positivity
  have h₂ : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  have hlog : Real.log (2*(N:ℝ))≤2*Real.log N := by
    rw [Real.log_mul (by norm_num) hn.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) h₂]
  have hsum : (∑ x∈s, Λ x)≤14*(N:ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x:=2*(N:ℝ)) (by positivity)
    rw [Chebyshev.psi_eq_sum_Icc,←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_mul,Nat.floor_natCast] at h
    push_cast at h
    have hsub : s⊆Icc 0 (2*N) := Icc_subset_Icc (by norm_num) le_rfl
    have hs := (sum_le_sum_of_subset_of_nonneg (f:=fun x => Λ x) hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans h
    have h4 : Real.log 4≤3 := by have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num);linarith
    exact hs.trans (by nlinarith only [mul_le_mul_of_nonneg_right h4 hn.le])
  simp only [corr,Nat.add_zero]
  change (∑ x∈s, Λ x*Λ x)≤_
  calc
    _ ≤ ∑ x∈s, (2*Real.log N)*Λ x := by
      apply sum_le_sum
      intro x hx
      have hx₁ : (0:ℝ)<x := by exact_mod_cast (mem_Icc.mp hx).1
      have hx₂ : (x:ℝ)≤2*(N:ℝ) := by exact_mod_cast (mem_Icc.mp hx).2
      exact mul_le_mul_of_nonneg_right
        (ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hx₁ hx₂).trans hlog))
        ArithmeticFunction.vonMangoldt_nonneg
    _ = (2*Real.log N)*(∑ x∈s, Λ x) := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsum
        (show 0≤2*Real.log N from mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
      exact h.trans_eq (by ring)

theorem short_window_energy :
    ∃ C : ℝ, 0<C ∧ ∀ N h : ℕ, 4≤N → 1≤h → h≤N →
      (∑ x∈Icc 1 N, (centeredWin h x)^2) ≤ C*(N:ℝ)*h*(Real.log N+h) := by
  obtain ⟨D,hD,hShift⟩ := PairBudget.shift
  refine ⟨58+8*D,by positivity,?_⟩
  intro N h hN hh₁ hh
  let L := Real.log N
  have hLp : 0≤L := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have h₀ := hShift (2*N) h hh₁ (hh.trans (by omega))
  push_cast at h₀
  change (∑ d∈Icc 1 h, corr (fun a : ℕ => Λ a) N d)≤D*(2*(N:ℝ))*h at h₀
  have h₁ := win_energy (f:=fun a : ℕ => Λ a) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) hh
  have h₂ := diagonal_bound hN
  have h₃ : (∑ x∈Icc 1 N, (win (fun a : ℕ => Λ a) h x)^2) ≤
      (h:ℝ)*(28*(N:ℝ)*L+4*D*(N:ℝ)*h) := by
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [h₀,h₂]
  calc
    _ ≤ ∑ x∈Icc 1 N, 2*((win (fun a : ℕ => Λ a) h x)^2+(h:ℝ)^2) := by
      apply sum_le_sum
      intro x _
      rw [centered_eq]
      nlinarith only [sq_nonneg (win (fun a : ℕ => Λ a) h x+(h:ℝ))]
    _ = 2*((∑ x∈Icc 1 N, (win (fun a : ℕ => Λ a) h x)^2)+(N:ℝ)*(h:ℝ)^2) := by
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    _ ≤ _ := by
      have h₄ : 0≤8*D*(N:ℝ)*h*L := by positivity
      have h₅ : 0≤56*(N:ℝ)*(h:ℝ)^2 := by positivity
      have h₆ : 0≤2*(N:ℝ)*h*L := by positivity
      change _≤(58+8*D)*(N:ℝ)*h*(L+h)
      nlinarith only [h₃,h₄,h₅,h₆]

theorem dyadic_sum (m : ℕ) :
    (∑ i∈range m, (2:ℝ)^i)+1=2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih]

theorem short_window_dyadic :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 4≤N → ∀ I : Finset ℕ,
      (∀ i∈I, 2^i≤N ∧ (2:ℝ)^i≤(Real.log N)^2) →
      (∑ i∈I, (∑ x∈Icc 1 N, (centeredWin (2^i) x)^2)/(2:ℝ)^i) ≤
      C*N*(Real.log N)^2 := by
  obtain ⟨C,hC,h⟩ := short_window_energy
  refine ⟨5*C,by positivity,?_⟩
  intro N hN I hI
  let L := Real.log N
  have hn : (0:ℝ)<N := by positivity
  have hL : 1≤L :=
    (Real.le_log_iff_exp_le hn).mpr (Real.exp_one_lt_three.le.trans
      (by exact_mod_cast (show 3≤N by omega)))
  have hh (i : ℕ) (hi : i∈I) : (i:ℝ)≤2*L := by
    have h₀ : (2:ℝ)^i≤N := by exact_mod_cast (hI i hi).1
    have h₁ := Real.log_le_log (by positivity : (0:ℝ)<2^i) h₀
    rw [Real.log_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2≤Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) i)
    linarith only [h₁,h₂]
  have hCard : (I.card:ℝ)≤3*L := by
    have hSub : I⊆range (⌊2*L⌋₊+1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hh i hi)))
    have hC₁ := card_le_card hSub
    rw [card_range] at hC₁
    have hC₂ : (I.card:ℝ)≤(⌊2*L⌋₊:ℝ)+1 := by exact_mod_cast hC₁
    have hF := Nat.floor_le (show 0≤2*L by positivity)
    linarith only [hC₂,hF,hL]
  have hTot : (∑ i∈I, (2:ℝ)^i)≤2*L^2 := by
    by_cases hi : I.Nonempty
    · let m := I.max' hi
      have hMax : m∈I := max'_mem _ _
      have hSub : I⊆range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
      have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun i => (2:ℝ)^i) hSub
        (fun i _ _ => by positivity)
      have h₂ := dyadic_sum (m+1)
      rw [pow_succ] at h₂
      have h₃ := (hI m hMax).2
      linarith only [h₁,h₂,h₃]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hi,sum_empty]
      positivity
  calc
    _ ≤ ∑ i∈I, C*(N:ℝ)*(L+(2:ℝ)^i) := by
      apply sum_le_sum
      intro i hi
      apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^i)).mpr
      have hB := h N (2^i) hN (one_le_pow₀ (by norm_num)) (hI i hi).1
      push_cast at hB
      exact hB.trans_eq (by dsimp [L];ring)
    _ = C*(N:ℝ)*((I.card:ℝ)*L+∑ i∈I, (2:ℝ)^i) := by
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hG := mul_le_mul_of_nonneg_right hCard (show 0≤L by linarith)
      have hS : (I.card:ℝ)*L+∑ i∈I, (2:ℝ)^i≤5*L^2 := by nlinarith only [hG,hTot]
      have hP := mul_le_mul_of_nonneg_left hS (show 0≤C*(N:ℝ) by positivity)
      exact hP.trans_eq (by dsimp [L];ring)

end
end LogMoment

namespace LogMoment
open Finset
noncomputable section

theorem sqrt_bridge {X : ℕ} (hX : 16≤X) :
    ∃ Y : ℕ, 4≤Y ∧ Y<X ∧ X≤Y^2 ∧ Real.log Y≤(3:ℝ)/4*Real.log X := by
  let s := Nat.sqrt X
  let Y := s+1
  have hs : 4≤s := (Nat.le_sqrt').mpr (by norm_num; exact hX)
  have hsX : s^2≤X := Nat.sqrt_le' X
  have hXY : X<Y^2 := Nat.lt_succ_sqrt' X
  have hy₂ : Y^2≤4*X := by
    change (s+1)^2≤4*X
    have h₁ := Nat.mul_le_mul (show s+1≤2*s by omega) (show s+1≤2*s by omega)
    nlinarith only [h₁,hsX]
  have hy : Y<X := by
    have hF := Nat.mul_le_mul hs hs
    change s+1<X
    nlinarith only [hs,hsX,hF]
  have hy₄ : Y^4≤X^3 := by
    have ha := Nat.mul_le_mul hy₂ hy₂
    have hb := Nat.mul_le_mul_right (X^2) hX
    nlinarith only [ha,hb]
  have hy₀ : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by dsimp [Y];omega)
  have hY4 : (Y:ℝ)^4≤(X:ℝ)^3 := by exact_mod_cast hy₄
  have hL := Real.log_le_log (pow_pos hy₀ _) hY4
  rw [Real.log_pow,Real.log_pow] at hL
  refine ⟨Y,by dsimp [Y];omega,hy,hXY.le,?_⟩
  norm_num at hL
  linarith only [hL]

theorem positive_log_blocks (f : ℕ→ℝ) (hf : ∀ n, 0≤f n) {C : ℝ} (hC : 0<C)
    (h : ∀ Y : ℕ, 4≤Y → (∑ n∈Icc Y (Y^2), f n)≤C*Real.log Y) :
    ∃ B : ℝ, 0<B ∧ ∀ X : ℕ, 2≤X → (∑ n∈Icc 2 X, f n)≤B*Real.log X := by
  let A := ∑ n∈Icc 2 16, f n
  let B := 2*A+3*C
  have hA : 0≤A := sum_nonneg (fun n _ => hf n)
  have hB : 0<B := by dsimp [B];linarith
  refine ⟨B,hB,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx
    have hx₀ : (0:ℝ)<X := by positivity
    have hx₂ : (2:ℝ)≤X := by exact_mod_cast hx
    have hL : (1:ℝ)/2≤Real.log X := by
      linarith only [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) hx₂]
    by_cases hx₁ : X≤16
    · have hsub : Icc 2 X ⊆ Icc 2 16 := Icc_subset_Icc le_rfl hx₁
      apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)).trans
      change A≤B*Real.log X
      have hP := mul_le_mul_of_nonneg_left hL hB.le
      dsimp only [B] at *
      linarith
    obtain ⟨Y,hY,hy,hYX,hlog⟩ := sqrt_bridge (show 16≤X by omega)
    let S := Icc 2 X
    let S₁ := S.filter (fun n => n≤Y)
    let S₂ := S.filter (fun n => ¬n≤Y)
    have hs₁ : S₁⊆Icc 2 Y := by
      intro n hn
      obtain ⟨hS,hY⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp hS).1,hY⟩
    have hs₂ : S₂⊆Icc Y (Y^2) := by
      intro n hn
      obtain ⟨hS,hY⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp hS).2.trans hYX⟩
    have h₁ := (sum_le_sum_of_subset_of_nonneg hs₁ (fun i _ _ => hf i)).trans (ih Y hy (by omega))
    have h₂ := (sum_le_sum_of_subset_of_nonneg hs₂ (fun i _ _ => hf i)).trans (h Y hY)
    change (∑ n∈S, f n)≤_
    rw [←sum_filter_add_sum_filter_not (s:=S) (p:=fun n => n≤Y)]
    change (∑ n∈S₁, f n)+(∑ n∈S₂, f n)≤_
    have hG := mul_le_mul_of_nonneg_left hlog (show 0≤B+C by positivity)
    have hB₁ : 3*C≤B := by dsimp [B];linarith
    have hG' := mul_le_mul_of_nonneg_right hB₁ (show 0≤Real.log X by linarith)
    nlinarith only [h₁,h₂,hG,hG']

end
end LogMoment

namespace LogMoment
open Finset
noncomputable section

def indexGap (i j : ℕ) : ℕ := max i j-min i j

theorem gap_geo (s : Finset ℕ) (j : ℕ) {a : ℝ} (ha : 0≤a) (ha₁ : a<1) :
    (∑ i∈s, a^indexGap i j) ≤ 2/(1-a) := by
  let L := s.filter (fun i => i≤j)
  let R := s.filter (fun i => ¬i≤j)
  have hs : (∑ i∈s, a^indexGap i j)=(∑ i∈L, a^indexGap i j)+(∑ i∈R, a^indexGap i j) := by
    rw [←sum_filter_add_sum_filter_not (s:=s) (p:=fun i => i≤j)]
  have hA := summable_geometric_of_lt_one ha ha₁
  have hp (s : Finset ℕ) : (∑ i∈s, a^i)≤1/(1-a) := by
    have hS := hA.sum_le_tsum s (fun i _ => pow_nonneg ha i)
    rw [tsum_geometric_of_lt_one ha ha₁] at hS
    simpa only [one_div] using hS
  have hL : (∑ i∈L, a^indexGap i j)≤1/(1-a) := by
    calc
      _ = ∑ i∈L, a^(j-i) := by
        apply sum_congr rfl
        intro i hi
        have h := (mem_filter.mp hi).2
        rw [indexGap,max_eq_right h,min_eq_left h]
      _ = ∑ i∈L.image (fun i => j-i), a^i := by
        rw [sum_image]
        intro x hx y hy he
        have h₁ := (mem_filter.mp hx).2
        have h₂ := (mem_filter.mp hy).2
        change j-x=j-y at he
        omega
      _ ≤ _ := hp _
  have hR : (∑ i∈R, a^indexGap i j)≤1/(1-a) := by
    calc
      _ = ∑ i∈R, a^(i-j) := by
        apply sum_congr rfl
        intro i hi
        have h := (lt_of_not_ge (mem_filter.mp hi).2).le
        rw [indexGap,max_eq_left h,min_eq_right h]
      _ = ∑ i∈R.image (fun i => i-j), a^i := by
        rw [sum_image]
        intro x hx y hy he
        have h₁ := (mem_filter.mp hx).2
        have h₂ := (mem_filter.mp hy).2
        change x-j=y-j at he
        omega
      _ ≤ _ := hp _
  rw [hs]
  exact (add_le_add hL hR).trans_eq (by ring)

theorem gap_geo_shift (s : Finset ℕ) (j k : ℕ) {a : ℝ} (ha : 0≤a) (ha₁ : a<1) :
    (∑ i∈s, a^indexGap (i+k) j) ≤ 2/(1-a) := by
  rw [←sum_image (f:=fun i => a^indexGap i j) (fun _ _ _ _ h => Nat.add_right_cancel h)]
  exact gap_geo _ _ ha ha₁

def gWeight (i k j : ℕ) : ℝ := (3/4:ℝ)^indexGap (i+k) j

theorem gWeight_pos (i k j : ℕ) : 0<gWeight i k j := by unfold gWeight;positivity

theorem gWeight_sum (s : Finset ℕ) (i j : ℕ) : (∑ k∈s, gWeight i k j)≤8 := by
  simp only [gWeight,add_comm i]
  exact (gap_geo_shift s j i (by norm_num : (0:ℝ)≤3/4) (by norm_num)).trans_eq (by norm_num)

theorem atten_sum (s : Finset ℕ) (k j : ℕ) : (∑ i∈s, (2/3:ℝ)^indexGap (i+k) j)≤6 :=
  (gap_geo_shift s j k (by norm_num : (0:ℝ)≤2/3) (by norm_num)).trans_eq (by norm_num)

theorem pow_ratio_inv {a b : ℕ} (h : a≤b) : (2:ℝ)^a / 2^b = (1/2:ℝ)^(b-a) := by
  rw [show b=a+(b-a) by omega,pow_add]
  rw [one_div,inv_pow]
  field_simp
  rw [Nat.add_sub_cancel_left]

theorem gWeight_damp (i k j : ℕ) :
    min ((2:ℝ)^i*2^k/2^j) ((2:ℝ)^j/(2^i*2^k)) / gWeight i k j =
      (2/3:ℝ)^indexGap (i+k) j := by
  rw [←pow_add]
  have hA : (0:ℝ)<2^(i+k) := by positivity
  have hB : (0:ℝ)<2^j := by positivity
  have h (a b : ℕ) (h : a≤b) : (2:ℝ)^a/2^b ≤ (2:ℝ)^b/2^a := by
    have hpow : (2:ℝ)^a≤2^b := pow_le_pow_right₀ (by norm_num) h
    have hsq := mul_le_mul hpow hpow (show 0≤(2:ℝ)^a by positivity) (show 0≤(2:ℝ)^b by positivity)
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hsq
  by_cases ha : i+k≤j
  · rw [min_eq_left (h _ _ ha),pow_ratio_inv ha,gWeight,indexGap,max_eq_right ha,min_eq_left ha,
      ←div_pow]
    norm_num
  · have hb : j ≤ i+k := le_of_not_ge ha
    rw [min_eq_right (h _ _ hb),pow_ratio_inv hb,gWeight,indexGap,max_eq_left hb,min_eq_right hb,
      ←div_pow]
    norm_num

theorem weighted_cauchy (s : Finset ℕ) (z : ℕ→ℂ) (w : ℕ→ℝ)
    (hw : ∀ k∈s, 0<w k) :
    ‖∑ k∈s, z k‖^2 ≤ (∑ k∈s, w k)*(∑ k∈s, ‖z k‖^2/w k) := by
  let a := fun k => Real.sqrt (w k)
  let b := fun k => ‖z k‖ / Real.sqrt (w k)
  have ha (k) (hk : k∈s) : a k*b k=‖z k‖ := by
    dsimp [a,b]
    have hn := (Real.sqrt_pos.mpr (hw k hk)).ne'
    field_simp
  have hb (k) (hk : k∈s) : a k^2=w k := Real.sq_sqrt (hw k hk).le
  have hc (k) (hk : k∈s) : b k^2=‖z k‖^2/w k := by dsimp [b]; rw [div_pow,Real.sq_sqrt (hw k hk).le]
  have h := sum_mul_sq_le_sq_mul_sq s a b
  rw [sum_congr rfl ha,sum_congr rfl hb,sum_congr rfl hc] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

theorem weighted_dyadic_cauchy (s : Finset ℕ) (z : ℕ→ℂ) (i j : ℕ) :
    ‖∑ k∈s, z k‖^2 ≤ 8*(∑ k∈s, ‖z k‖^2/gWeight i k j) := by
  exact (weighted_cauchy s z _ (fun k _ => gWeight_pos i k j)).trans
    (mul_le_mul_of_nonneg_right (gWeight_sum s i j) (sum_nonneg (fun k _ => by positivity [gWeight_pos i k j])))

end
end LogMoment

namespace LogMoment
open Finset StepVariance
noncomputable section

theorem div_shift_image {s : Finset ℕ} {h : ℕ} (hs : ∀ x∈s, h≤x) (f : ℕ→ℝ) :
    (∑ x∈s, f (x-h)) = ∑ j∈s.image (fun x => x-h), f j := by
  rw [sum_image]
  intro x hx y hy he
  have h₁ := hs x hx
  have h₂ := hs y hy
  change x-h=y-h at he
  omega

theorem backward_samp {F V : ℝ→ℂ} (hf : smooth F V) (hv : regular V)
    {M h : ℕ} (hM : 0<M) (hh : h≤M) :
    (∑ x ∈ Ico (2*M) (4*M), ‖F x-F (x-h:ℕ)‖^2) ≤
      8*(sqArea F M (4*M)+sqArea V M (4*M)) := by
  let S := Ico (2*M) (4*M)
  have hS : S⊆Ico M (4*M) := by
    intro x hx
    have h := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega,h.2⟩
  have hRev : (S.image (fun x => x-h))⊆Ico M (4*M) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h := mem_Ico.mp hu
    exact mem_Ico.mpr ⟨by omega,lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩
  have hI : ∀ x∈S, h≤x := by
    intro x hx
    have h := (mem_Ico.mp hx).1
    omega
  have h₁ := sample_sum hf hv hM hS
  have h₂ := sample_sum hf hv hM hRev
  have h₂' : (∑ x∈S, ‖F (x-h:ℕ)‖^2)≤2*sqArea F M (4*M)+2*sqArea V M (4*M) := by
    rw [div_shift_image hI (fun x : ℕ => ‖F x‖^2)]
    exact h₂
  change (∑ x∈S, ‖F x-F (x-h:ℕ)‖^2)≤_
  calc
    _ ≤ ∑ x∈S, 2*(‖F x‖^2+‖F (x-h:ℕ)‖^2) := by
      apply sum_le_sum
      intro x _
      have hnorm := norm_sub_le (F x) (F (x-h:ℕ))
      have hh := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith only [hh,sq_nonneg (‖F x‖-‖F (x-h:ℕ)‖)]
    _ = 2*((∑ x∈S, ‖F x‖^2)+(∑ x∈S, ‖F (x-h:ℕ)‖^2)) := by rw [←mul_sum,sum_add_distrib]
    _ ≤ _ := by linarith only [h₁,h₂']

theorem backward_diff {F V : ℝ→ℂ} (hf : smooth F V) (hv : regular V)
    {M h : ℕ} (hM : 0<M) (hh : h≤M) :
    (∑ x∈Ico (2*M) (4*M), ‖F x-F (x-h:ℕ)‖^2) ≤
      2*(h:ℝ)^2*sqArea V M (8*M) := by
  let S := Ico (2*M) (4*M)
  have hI : ∀ x∈S, h≤x := by
    intro x hx
    have h := (mem_Ico.mp hx).1
    omega
  have hRev : (S.image (fun x => x-h))⊆Ico M (4*M) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h := mem_Ico.mp hu
    exact mem_Ico.mpr ⟨by omega,lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩
  have hRep : (∑ x∈S, ‖F x-F (x-h:ℕ)‖^2) =
      ∑ x∈S.image (fun x => x-h), ‖F (x+h:ℕ)-F x‖^2 := by
    rw [←div_shift_image hI (fun x : ℕ => ‖F (x+h:ℕ)-F x‖^2)]
    apply sum_congr rfl
    intro x hx
    rw [Nat.sub_add_cancel (hI x hx)]
  have hA := shift_sum hf hv hM hh
  have hB := shift_sum hf hv (M:=2*M) (show 0<2*M by omega) (show h≤2*M by omega)
  have hF₁ : sqArea V M (4*M)≤sqArea V M (8*M) :=
    area_mono hv (by positivity) (by norm_num) (by linarith) (by linarith)
  have hF₂ : sqArea V (2*M) (4*(2*M))≤sqArea V M (8*M) :=
    area_mono hv (by positivity) (by linarith) (by linarith) (by linarith)
  change (∑ x∈S, ‖F x-F (x-h:ℕ)‖^2)≤_
  rw [hRep]
  refine (sum_le_sum_of_subset_of_nonneg hRev (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [←Ico_union_Ico_eq_Ico (show M≤2*M by omega) (show 2*M≤4*M by omega),
    sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
  have hA' : (∑ x∈Ico M (2*M), ‖F (x+h:ℕ)-F x‖^2)≤(h:ℝ)^2*sqArea V M (8*M) := by
    simp_rw [Nat.cast_add]
    exact hA.trans (mul_le_mul_of_nonneg_left hF₁ (by positivity))
  have hB' : (∑ x∈Ico (2*M) (4*M), ‖F (x+h:ℕ)-F x‖^2)≤(h:ℝ)^2*sqArea V M (8*M) := by
    simp_rw [Nat.cast_add]
    have hb := hB
    push_cast at hb
    rw [show 2*(2*M)=4*M by omega] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hF₂ (by positivity))
  linarith only [hA',hB']

end
end LogMoment

namespace LogMoment
open StepVariance CutAvg Finset
noncomputable section

def realEnergy (M h : ℕ) : ℝ :=
  ∑ x∈Ico (2*M) (4*M), (D h x)^2

theorem sum_telescope_Icc (f : ℕ→ℝ) (x h : ℕ) :
    (∑ i∈Icc 1 (x+h), f i)-(∑ i∈Icc 1 x, f i) = ∑ i∈Icc 1 h, f (x+i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show x+(h+1)=x+h+1 by omega,sum_Icc_succ_top (by omega : 1≤x+h+1),
      sum_Icc_succ_top (by omega : 1≤h+1),←ih]
    ring_nf

theorem D_centeredWin {x h : ℕ} (hx : h≤x) : D h x = centeredWin h (x-h) := by
  unfold D centeredWin win E z
  have hh := sum_telescope_Icc (fun n => ArithmeticFunction.vonMangoldt n-1) (x-h) h
  rwa [Nat.sub_add_cancel hx] at hh

theorem real_energy_short :
    ∃ C : ℝ, 0<C ∧ ∀ {M : ℕ}, 0<M → ∀ I : Finset ℕ,
      (∀ i∈I, 2^i≤M ∧ (2:ℝ)^i≤(Real.log (4*M))^2) →
      (∑ i∈I, realEnergy M (2^i)/((M:ℝ)*2^i)) ≤ C*(Real.log (4*M))^2 := by
  obtain ⟨C,hC,h⟩ := short_window_dyadic
  refine ⟨4*C,by positivity,?_⟩
  intro M hM I hI
  have hM' : (0:ℝ)<M := by positivity
  have hh := h (4*M) (by omega) I (fun i hi => ⟨(hI i hi).1.trans (by omega),
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (hI i hi).2⟩)
  push_cast at hh
  have point (i : ℕ) (hi : i∈I) : realEnergy M (2^i) ≤
      ∑ x∈Icc 1 (4*M), (centeredWin (2^i) x)^2 := by
    let s := Ico (2*M) (4*M)
    have hR : ∀ x∈s, 2^i≤x := fun x hx => (hI i hi).1.trans (by
      have hu := (mem_Ico.mp hx).1; omega)
    have hsub : s.image (fun x => x-2^i)⊆Icc 1 (4*M) := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have hMu := mem_Ico.mp hu
      have h₁ := (hI i hi).1
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans hMu.2.le⟩
    unfold realEnergy
    calc
      _ = ∑ x∈s, (centeredWin (2^i) (x-2^i))^2 :=
        sum_congr rfl (fun x hx => by rw [D_centeredWin (hR x hx)])
      _ = ∑ x∈s.image (fun x => x-2^i), (centeredWin (2^i) x)^2 :=
        div_shift_image hR (fun x => (centeredWin (2^i) x)^2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ i∈I, (∑ x∈Icc 1 (4*M), (centeredWin (2^i) x)^2)/((M:ℝ)*2^i) :=
      sum_le_sum (fun i hi => div_le_div_of_nonneg_right (point i hi) (by positivity))
    _ = (∑ i∈I, (∑ x∈Icc 1 (4*M), (centeredWin (2^i) x)^2)/(2:ℝ)^i)/M := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := (div_le_iff₀ hM').mpr (hh.trans_eq (by ring))

theorem energy_large_h {C : ℝ} (hC : ∀ N : ℕ, (∑ x∈Icc 1 N, (E x)^2)≤C*(N:ℝ)^2)
    (M h : ℕ) :
    realEnergy M h ≤ 64*C*(M:ℝ)^2 := by
  let S := Ico (2*M) (4*M)
  let P := S.filter (fun x => h≤x)
  have sSub : S⊆Icc 0 (4*M) := fun x hx => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ico.mp hx).2.le⟩
  have pSub : P.image (fun x => x-h)⊆Icc 0 (4*M) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.zero_le _,(Nat.sub_le _ _).trans ((mem_Ico.mp (mem_filter.mp hy).1).2.le)⟩
  have hBound (s : Finset ℕ) (hs : s⊆Icc 0 (4*M)) :
      (∑ x∈s, (E x)^2)≤C*(4*(M:ℝ))^2 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => sq_nonneg (E x))).trans ?_
    rw [show Icc 0 (4*M)=insert 0 (Icc 1 (4*M)) by ext x;simp only [mem_Icc,mem_insert];omega,
      sum_insert (by simp),E_zero,zero_pow (by norm_num),zero_add]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hC (4*M)
  have hShift : (∑ x∈S, (E (x-h))^2) ≤ C*(4*(M:ℝ))^2 := by
    rw [←sum_subset (filter_subset (fun x => h≤x) S) (f:=fun x => (E (x-h))^2)
      (fun x hx hn => by
        have ht : ¬h≤x := fun hh => hn (mem_filter.mpr ⟨hx,hh⟩)
        rw [Nat.sub_eq_zero_of_le (by omega),E_zero,zero_pow (by norm_num)])]
    rw [div_shift_image (fun x hx => (mem_filter.mp hx).2) (fun x => (E x)^2)]
    exact hBound _ pSub
  calc
    _ ≤ ∑ x∈S, 2*((E x)^2+(E (x-h))^2) := sum_le_sum
      (fun x _ => by unfold D; nlinarith only [sq_nonneg (E x+E (x-h))])
    _ = 2*((∑ x∈S, (E x)^2)+(∑ x∈S, (E (x-h))^2)) := by rw [←mul_sum,sum_add_distrib]
    _ ≤ _ := by linarith only [hBound S sSub,hShift]

theorem tail_dyadic {I : Finset ℕ} {a : ℝ} (ha : 0<a) (h : ∀ i∈I, a≤(2:ℝ)^i) :
    (∑ i∈I, 1/(2:ℝ)^i)≤2/a := by
  by_cases hI : I.Nonempty
  · let b := I.min' hI
    have hb : b∈I := min'_mem _ _
    have hi : ∀ i∈I, b ≤ i := fun i hi => min'_le _ _ hi
    have he (i : ℕ) (hi' : i∈I) : 1/(2:ℝ)^i = (1/(2:ℝ)^b)*(1/2:ℝ)^(i-b) := by
      rw [←pow_ratio_inv (hi i hi')]
      field_simp
    have hT := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).sum_le_tsum
      (I.image (fun i => i-b)) (fun n _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)] at hT
    norm_num at hT
    rw [sum_congr rfl he,←mul_sum,div_shift_image hi]
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha (h b hb)) (by norm_num)).trans_eq (by ring))
  · rw [not_nonempty_iff_eq_empty.mp hI,sum_empty]
    positivity

theorem real_energy_large :
    RiemannHypothesis → ∃ C : ℝ, 0<C ∧ ∀ {M : ℕ}, 0<M → ∀ I : Finset ℕ,
      (∀ i∈I, (M:ℝ)≤2^i) → (∑ i∈I, realEnergy M (2^i)/((M:ℝ)*2^i))≤C := by
  intro rh
  obtain ⟨C,hC,h⟩ := CutAvg.energy rh
  refine ⟨128*C,by positivity,?_⟩
  intro M hM I hI
  have hM' : (0:ℝ)<M := by positivity
  calc
    _ ≤ ∑ i∈I, (64*C*M)*(1/(2:ℝ)^i) := by
      apply sum_le_sum
      intro i _
      refine (div_le_div_of_nonneg_right (energy_large_h h M _) (by positivity)).trans_eq ?_
      field_simp
    _ = (64*C*M)*(∑ i∈I, 1/(2:ℝ)^i) := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (tail_dyadic hM' hI) (by positivity)).trans_eq
      (by field_simp; norm_num)

end
end LogMoment

namespace LogMoment
open StepVariance CutAvg Finset
noncomputable section

theorem inverse_square_tail (x N : ℕ) (hx : 1≤x) (hN : x≤N) :
    (∑ n∈Icc (x+1) N, 1/(n:ℝ)^2) ≤ 1/(x:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    clear ih
    have he (i : ℕ) (hi : i∈Icc (x+1) (n+1)) : 1/(i:ℝ)^2≤1/((i-1:ℕ):ℝ)-1/(i:ℝ) := by
      have h₁ : 2 ≤ i := by have q := (mem_Icc.mp hi).1;omega
      rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
      have h₂ : (2:ℝ) ≤ i := by exact_mod_cast h₁
      have hP : (0:ℝ) < i-1 := by linarith only [h₂]
      have hP' : (0:ℝ) < i := by positivity
      field_simp [hP.ne',hP'.ne']
      nlinarith
    refine (sum_le_sum he).trans ?_
    have hRep : (∑ i∈Icc (x+1) (n+1), (1/((i-1:ℕ):ℝ)-1/(i:ℝ))) =
        ∑ i∈Ico x (n+1), (1/(i:ℝ)-1/((i+1:ℕ):ℝ)) := by
      refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
      all_goals intro i hi;simp only [mem_Icc,mem_Ico] at hi ⊢
      all_goals try omega
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [hRep]
    have he' : (∑ i∈Ico x (n+1), (1/(i:ℝ)-1/((i+1:ℕ):ℝ))) =
        1/(x:ℝ)-1/((n+1:ℕ):ℝ) := by
      have h (a b : ℕ) (hab : a≤b) :
          (∑ i∈Ico a b, (1/(i:ℝ)-1/((i+1:ℕ):ℝ))) = 1/(a:ℝ)-1/(b:ℝ) := by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [sum_Ico_succ_top hk,ih]
          ring
      exact h x (n+1) (by omega)
    rw [he']
    linarith only [show 0≤1/((n+1:ℕ):ℝ) by positivity]

theorem inverse_fubini (f : ℕ→ℝ) (hf : ∀ x, 0≤f x) {Y N : ℕ} (_hY : 1≤Y) :
    (∑ n∈Icc Y N, (∑ x∈Ico 1 n, f x)/(n:ℝ)^2) ≤
    ∑ x∈Ico 1 N, f x/(x:ℝ) := by
  have hsplit (n : ℕ) (hn : n∈Icc Y N) :
      (∑ x∈Ico 1 n, f x)/(n:ℝ)^2 = ∑ x∈Ico 1 N,
        if x<n then f x/(n:ℝ)^2 else 0 := by
    rw [sum_div,←sum_filter]
    congr 1
    ext x
    simp only [mem_Ico,mem_filter]
    have q := (mem_Icc.mp hn).2
    omega
  rw [sum_congr rfl hsplit,sum_comm]
  apply sum_le_sum
  intro x hx
  have hx' := mem_Ico.mp hx
  have he : (Icc Y N).filter (fun n => x<n) ⊆ Icc (x+1) N := by
    intro n hn
    have q := mem_filter.mp hn
    exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp q.1).2⟩
  rw [←sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg he (fun n _ _ => div_nonneg (hf x) (sq_nonneg _))).trans ?_
  have hs := mul_le_mul_of_nonneg_left (inverse_square_tail x N hx'.1 hx'.2.le) (hf x)
  simpa only [mul_sum,mul_one_div] using hs

theorem dyadic_partition (f : ℕ→ℝ) (K : ℕ) :
    (∑ x∈Ico 2 (2^(K+1)), f x) = ∑ j∈range K, ∑ x∈Ico (2*2^j) (4*2^j), f x := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,←ih]
    have h₁ : 2≤(2:ℕ)^(k+1) := by
      rw [pow_succ']; have q : 1≤(2:ℕ)^k := one_le_pow₀ (by norm_num); omega
    have h₂ : (2:ℕ)^(k+1)≤2^(k+1+1) := by rw [pow_succ' 2 (k+1)];omega
    rw [←Ico_union_Ico_eq_Ico h₁ h₂,sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
    simp only [pow_succ',←Nat.mul_assoc]

end
end LogMoment
