import Conjectures.Goldbach.BwSphereMeanSquare.Box.Core
namespace SpBox
open Finset MeasureTheory SpBW
open scoped ComplexConjugate
noncomputable section

def exc (n : ℕ) (a : ℕ → ℤ) (v : ℝ) := {x | 1 - v < ‖W n a x‖}

lemma contW (n : ℕ) (a : ℕ → ℤ) : Continuous (W n a) := by
  unfold W kernel e
  fun_prop

lemma wle (n : ℕ) (a : ℕ → ℤ) (x : ℝ) : ‖W n a x‖ ≤ 1 := by
  rw [W,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
  simp only [e_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
  cases n with
  | zero => simp
  | succ k => simp; rw [inv_mul_cancel₀ (by positivity)]

lemma exc_zero (n : ℕ) (a : ℕ → ℤ) : exc n a 0 = ∅ := by
  ext x
  simp [exc,not_lt.mpr (wle n a x)]

def err (A : ℝ → ℝ) (M : ℝ) (E : Set ℝ) (z : ℝ × ℝ) :=
  A z.1 * M * E.indicator (1 : ℝ → ℝ) (z.2-z.1)

lemma err_int {A : ℝ → ℝ} (hA : Continuous A) (M : ℝ) (n : ℕ) (a : ℕ → ℤ) (v : ℝ) :
    Integrable (err A M (exc n a v)) ν ∧
    (∫ z, err A M (exc n a v) z ∂ν) =
      (∫ x, A x ∂μ) * M * volume.real (U ∩ exc n a v) := by
  have hm : MeasurableSet (exc n a v) :=
    measurableSet_lt measurable_const (contW n a).norm.measurable
  have hp : Function.Periodic ((exc n a v).indicator (1 : ℝ → ℝ)) 1 := by
    intro x
    have h : x+1 ∈ exc n a v ↔ x ∈ exc n a v := by
      change 1-v < ‖W n a (x+1)‖ ↔ _
      rw [periodic n a x]
      rfl
    by_cases hx : x ∈ exc n a v
    · rw [Set.indicator_of_mem (h.mpr hx),Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt h.mp hx),Set.indicator_of_notMem hx]
  have hi : Integrable (err A M (exc n a v)) ν := by
    have hh : MeasurableSet ((fun z : ℝ × ℝ => z.2-z.1) ⁻¹' exc n a v) :=
      (continuous_snd.sub continuous_fst).measurable hm
    convert (integ (f:=fun z => A z.1 * M) (by fun_prop)).indicator hh using 1
    ext z
    unfold err
    by_cases hz : z.2-z.1 ∈ exc n a v
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ (fun z : ℝ × ℝ => z.2-z.1) ⁻¹' exc n a v from hz),Pi.one_apply,mul_one]
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show z ∉ (fun z : ℝ × ℝ => z.2-z.1) ⁻¹' exc n a v from hz),mul_zero]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [err,integral_const_mul,arc _ hm hp,integral_mul_const]

def avgWeight (A : ℝ → ℝ) (n : ℕ) (a : ℕ → ℤ) (z : ℝ × ℝ) :=
  A z.1 * A z.2 * (‖W n a (z.2-z.1)‖ ^ 4 + ((n:ℝ)^2)⁻¹)

lemma weight_int {A : ℝ → ℝ} (hA : Continuous A) (n : ℕ) (a : ℕ → ℤ) :
    Integrable (avgWeight A n a) ν ∧
    (∫ z, avgWeight A n a z ∂ν) =
    ((n:ℝ)⁻¹)^4 * ∑ q ∈ Quad (Icc 1 n), ‖cf (fun x => (A x : ℂ)) (shift a q)‖ ^ 2 +
    ((∫ x, A x ∂μ) ^ 2) * ((n:ℝ)^2)⁻¹ := by
  have hw := contW n a
  constructor
  · apply integ
    unfold avgWeight
    fun_prop
  simp only [avgWeight,mul_add]
  rw [integral_add (integ (by fun_prop)) (integ (by fun_prop)),moment _ _ hA,
    integral_mul_const,integral_prod_mul A A, sq (∫ x, A x ∂μ)]

lemma normalized_le {ι : Type} (S : Finset ι) (d : ι → ℤ) (x : ℝ) :
    (S.card:ℝ)⁻¹ * ‖kernel S d x‖ ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (S.card:ℝ)⁻¹)).trans
  simp only [e_norm,sum_const,nsmul_eq_mul,mul_one]
  by_cases h : S.card = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (by exact_mod_cast h)]

set_option maxHeartbeats 800000 in
theorem split_bound {ι : Type} (S : Finset ι) (d : ι → ℤ)
    {A : ℝ → ℝ} {B : ℝ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (hAB : ∀ x, ‖B x‖ ≤ A x) {M : ℝ} (hM : ∀ x, ‖B x‖ ≤ M)
    (n : ℕ) (a : ℕ → ℤ) (v T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ x, x ∉ exc n a v →
      (S.card:ℝ)⁻¹ * ‖kernel S d x‖ ≤ T * (‖W n a x‖^4 + ((n:ℝ)^2)⁻¹)) :
    (S.card:ℝ)⁻¹ * ∑ i ∈ S, ‖cf B (d i)‖^2 ≤
    T * (∫ z, avgWeight A n a z ∂ν) + (∫ x, A x ∂μ) * M * volume.real (U ∩ exc n a v) := by
  have ha (x : ℝ) := (norm_nonneg _).trans (hAB x)
  obtain ⟨hi,he⟩ := err_int hA M n a v
  have hw := (weight_int hA n a).1
  rw [energy S d hB, ← he, ← integral_const_mul, ← integral_add (hw.const_mul T) hi]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : 0 ≤ (S.card:ℝ)⁻¹)).trans
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ (S.card:ℝ)⁻¹)).trans
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((hw.const_mul T).add hi) ?_
  · filter_upwards with z
    exact mul_nonneg (by positivity) (norm_nonneg _)
  filter_upwards with z
  simp only [norm_mul,RCLike.norm_conj,avgWeight,err]
  have h1 := ha z.1
  have h2 := ha z.2
  rw [show (S.card:ℝ)⁻¹ * (‖B z.1‖ * ‖B z.2‖ * ‖kernel S d (z.2-z.1)‖) =
    ‖B z.1‖ * ‖B z.2‖ * ((S.card:ℝ)⁻¹ * ‖kernel S d (z.2-z.1)‖) by ring]
  by_cases h : z.2-z.1 ∈ exc n a v
  · rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (normalized_le S d _)).trans
      (mul_le_mul (hAB _) (hM _) (norm_nonneg _) h1)
  · rw [Set.indicator_of_notMem h,mul_zero,add_zero,mul_left_comm T]
    exact mul_le_mul (mul_le_mul (hAB _) (hAB _) (norm_nonneg _) h1)
      (hd _ h) (by positivity) (by positivity)
end
end SpBox
