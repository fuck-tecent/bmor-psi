import Mathlib
import Conjectures.Goldbach.BwHypergeomFourierDecay

namespace FourBox
open Finset MeasureTheory BW
open scoped ComplexConjugate
noncomputable section
abbrev U := Set.Icc (0:ℝ) 1
abbrev μ := volume.restrict U
abbrev ν := μ.prod μ

def cf (B : ℝ → ℂ) (d : ℤ) := ∫ x, B x * e (-((d:ℝ)*x)) ∂μ
def kernel {ι : Type} (S : Finset ι) (d : ι → ℤ) (x : ℝ) := ∑ i ∈ S, e ((d i:ℝ)*x)

lemma integ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) : Integrable f ν := by
  unfold ν μ
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma econj (x : ℝ) : conj (e x) = e (-x) := by
  simp [e, ← Complex.exp_conj,map_ofNat]

lemma square (B : ℝ → ℂ) (d : ℤ) :
    (‖cf B d‖ ^ 2 : ℝ) = (∫ z, B z.1 * conj (B z.2) * e ((d:ℝ)*(z.2-z.1)) ∂ν).re := by
  let f := fun x => B x * e (-((d:ℝ)*x))
  have he (z : ℝ × ℝ) : B z.1 * conj (B z.2) * e ((d:ℝ)*(z.2-z.1)) = f z.1 * conj (f z.2) := by
    dsimp [f]
    rw [map_mul, econj, neg_neg, show (d:ℝ)*(z.2-z.1) = -(d*z.1)+d*z.2 by ring,e_add]
    ring
  simp_rw [he]
  rw [integral_prod_mul f (fun x => conj (f x)),integral_conj,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

theorem energy {ι : Type} (S : Finset ι) (d : ι → ℤ) {B : ℝ → ℂ} (hB : Continuous B) :
    ∑ i ∈ S, ‖cf B (d i)‖ ^ 2 =
    (∫ z, B z.1 * conj (B z.2) * kernel S d (z.2-z.1) ∂ν).re := by
  simp_rw [square, kernel, Finset.mul_sum]
  rw [integral_finsetSum,Complex.re_sum]
  intro i _
  apply integ
  unfold e
  fun_prop

abbrev Quad (S : Finset ℕ) := (S ×ˢ S) ×ˢ (S ×ˢ S)
def shift (a : ℕ → ℤ) (q : (ℕ × ℕ) × (ℕ × ℕ)) :=
  a q.1.1 + a q.1.2 - (a q.2.1 + a q.2.2)
def W (n : ℕ) (a : ℕ → ℤ) (x : ℝ) := (n:ℂ)⁻¹ * kernel (Icc 1 n) a x

lemma fourth (S : Finset ℕ) (a : ℕ → ℤ) (x : ℝ) :
    kernel (Quad S) (shift a) x = ((‖kernel S a x‖ ^ 4 : ℝ) : ℂ) := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
    ← Complex.mul_conj, mul_pow]
  simp only [kernel,Quad,shift,sum_product,map_sum,sq,Finset.sum_mul_sum]
  simp only [Int.cast_neg, Int.cast_add, neg_mul, add_mul, sub_eq_add_neg,
    neg_add, e_add, econj]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]

lemma moment (n : ℕ) (a : ℕ → ℤ) {A : ℝ → ℝ} (hA : Continuous A) :
    (∫ z, A z.1 * A z.2 * ‖W n a (z.2-z.1)‖ ^ 4 ∂ν) =
    ((n:ℝ)⁻¹)^4 * ∑ q ∈ Quad (Icc 1 n), ‖cf (fun x => (A x : ℂ)) (shift a q)‖ ^ 2 := by
  rw [energy _ _ (by fun_prop)]
  simp only [fourth, Complex.conj_ofReal, ← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_re,W,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

lemma mass {A : ℝ → ℝ} (hA : ∀ x, 0 ≤ A x) :
    (∫ x, A x ∂μ) = ‖∫ x, (A x:ℂ) ∂μ‖ := by
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (integral_nonneg hA)]

lemma periodic (n : ℕ) (a : ℕ → ℤ) : Function.Periodic (W n a) 1 := by
  intro x
  simp [W,kernel,mul_add,e_add,e_int]

lemma arc (E : Set ℝ) (hE : MeasurableSet E) (hp : Function.Periodic (E.indicator (1 : ℝ → ℝ)) 1)
    (x : ℝ) :
    (∫ y, E.indicator (1 : ℝ → ℝ) (y-x) ∂μ) = volume.real (U ∩ E) := by
  have h : (∫ y, E.indicator (1 : ℝ → ℝ) (y-x) ∂μ) =
      ∫ y, E.indicator (1 : ℝ → ℝ) y ∂μ := by
    unfold μ U
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_comp_sub_right]
    convert hp.intervalIntegral_add_eq (-x) 0 using 1 <;> ring_nf
  rw [h, setIntegral_indicator hE]
  simp
end
end FourBox
