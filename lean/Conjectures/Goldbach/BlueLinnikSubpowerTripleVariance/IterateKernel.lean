import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.JointCubic

/- CovShift -/
section

/-! Fourier multipliers of an average of conditional translations.
The choice of a label is shared by two independently sampled shifts. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}

structure Waves [AddCommGroup G] (F : G → ι → ℂ) : Prop where
  unit : ∀ t i, ‖F t i‖ = 1
  add : ∀ t u i, F (t + u) i = F t i * F u i
  sub : ∀ t u i, F (t - u) i = F t i * conj (F u i)

variable [Fintype A] [Fintype B] (F : G → ι → ℂ) (h : A → B → G)

def sym (i : ι) (a : A) : ℂ := 𝔼 b, F (h a b) i

def density (i : ι) : ℝ := 𝔼 a, ‖sym F h i a‖ ^ 2

def sample (i : ι) (j : A × B) : ℂ :=
  F (h j.1 j.2) i * conj (sym F h i j.1)

theorem density_complex (i : ι) :
    (density F h i : ℂ) = 𝔼 a, sym F h i a * conj (sym F h i a) := by
  simp only [density, Complex.ofReal_expect, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sample_mean : CovMean (sample F h) (density F h) := by
  intro i
  rw [← Fintype.expect_eq_sum_div_card, ← univ_product_univ, expect_product, density_complex]
  refine expect_congr rfl fun a _ => ?_
  exact (expect_mul univ (fun b => F (h a b) i) (conj (sym F h i a))).symm

variable [AddCommGroup G]

theorem sample_second (hw : Waves F) [Nonempty B] :
    CovSecond (sample F h) (density F h) := by
  intro i
  rw [kernel, ← Fintype.expect_eq_sum_div_card, ← univ_product_univ, expect_product,
    density_complex]
  refine expect_congr rfl fun a _ => ?_
  have ha (b : B) :
      sample F h i (a,b) * conj (sample F h i (a,b)) = sym F h i a * conj (sym F h i a) := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, sample, norm_mul,
      hw.unit, one_mul, RCLike.norm_conj]
  simp only [ha, Fintype.expect_const]

theorem density_range [Nonempty A] [Nonempty B] (hw : Waves F) (i : ι) :
    density F h i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨expect_nonneg fun _ _ => sq_nonneg _, expect_le univ_nonempty fun a _ => ?_⟩
  have hz : ‖sym F h i a‖ ≤ 1 := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    exact expect_le univ_nonempty fun b _ => (hw.unit (h a b) i).le
  exact pow_le_one₀ (norm_nonneg _) hz

def back (a : A) (W : G → ℝ) (t : G) : ℝ := 𝔼 b, W (t - h a b)

def nextCoeff (a : A) (r : ι → ℂ) (i : ι) : ℂ := r i * conj (sym F h i a)

def synth [Fintype ι] (r : ι → ℂ) (t : G) : ℂ := ∑ i, r i * F t i

omit [Fintype A] in
theorem next_synth [Fintype ι] (hw : Waves F) (a : A) (r : ι → ℂ) (t : G) :
    synth F (nextCoeff F h a r) t = 𝔼 b, synth F r (t - h a b) := by
  simp only [synth, nextCoeff, expect_sum_comm, hw.sub, sym]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum, ← mul_sum]
  ring

end
end GBLin.CP

end

/- CovIter -/
section

/-! An iteration of the covariance map averages both the input and the
weight over the same conditional family of translations. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


variable [AddCommGroup G] [Fintype G] [Fintype ι] [Fintype A] [Fintype B]
variable (F : G → ι → ℂ) (h : A → B → G)

omit [Fintype A] [Fintype G] [Fintype ι] in
theorem sample_shift (hw : Waves F) (r : ι → ℂ) (a : A) (b : B) (t : G) (i : ι) :
    (r i * sample F h i (a,b)) * F t i = nextCoeff F h a r i * F (t + h a b) i := by
  simp only [sample, nextCoeff, hw.add]
  ring

omit [Fintype A] [Fintype ι] in
theorem back_eval (a : A) (W : G → ℝ) (f : G → ℂ) :
    (𝔼 b, ∑ t, (W t : ℂ) * f (t + h a b)) =
      ∑ t, (back h a W t : ℂ) * f t := by
  simp only [back, Complex.ofReal_expect, expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun b _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight (h a b)) _ _ (fun t => by
    simp only [Equiv.coe_addRight, add_sub_cancel_right])

def iterateForm (r : ι → ℂ) (W : G → ℝ) (l : ℕ) : ℂ :=
  evalSum F r (fun i j => kernel (sample F h) i j ^ l) W

omit [AddCommGroup G] in
theorem iterate_zero (r : ι → ℂ) (W : G → ℝ) :
    iterateForm F h r W 0 = ∑ t, (W t : ℂ) * ↑(‖synth F r t‖ ^ 2) := by
  simp only [iterateForm, evalSum, pow_zero, mul_one, ← mul_sum, ← sum_mul, ← map_sum,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, synth]

theorem iterate_succ (hw : Waves F) (r : ι → ℂ) (W : G → ℝ) (l : ℕ) :
    iterateForm F h r W (l+1) = 𝔼 a, iterateForm F h (nextCoeff F h a r) (back h a W) l := by
  let K := fun i j => kernel (sample F h) i j ^ l
  calc
    _ = 𝔼 u : A × B, evalSum F (fun i => r i * sample F h i u) K W := by
      have hk (i j : ι) : kernel (sample F h) i j ^ (l+1) =
          𝔼 u, (sample F h i u * conj (sample F h j u)) * K i j := by
        rw [← expect_mul, pow_succ', Fintype.expect_eq_sum_div_card]
        rfl
      simp only [iterateForm, evalSum, hk, mul_expect, expect_sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_expect, expect_sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [expect_sum_comm]
      refine sum_congr rfl fun j _ => expect_congr rfl fun u _ => ?_
      simp only [map_mul]
      ring
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      refine expect_congr rfl fun a _ => ?_
      simp only [evalSum, sample_shift F h hw, iterateForm]
      exact back_eval h a W (fun t => ∑ i, ∑ j,
        (nextCoeff F h a r i * F t i) * conj (nextCoeff F h a r j * F t j) * K i j)

def diagStep (r : ι → ℂ) (i : ι) : ℂ :=
  r i * (density F h i : ℂ)

omit [AddCommGroup G] [Fintype G] in
theorem step_avg (r : ι → ℂ) (t : G) :
    synth F (diagStep F h r) t =
      𝔼 u : A × B, synth F (fun i => r i * sample F h i u) t := by
  simp only [synth, diagStep, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← expect_mul, ← mul_expect, Fintype.expect_eq_sum_div_card, sample_mean]

theorem lin_step (hw : Waves F) (r : ι → ℂ) (W : G → ℝ) :
    linearTest W (synth F (diagStep F h r)) =
      𝔼 a, linearTest (back h a W) (synth F (nextCoeff F h a r)) := by
  have hconj (u : A × B → ℂ) : conj (𝔼 x, u x) = 𝔼 x, conj (u x) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]
  simp only [linearTest, step_avg, hconj, mul_expect]
  rw [← expect_sum_comm, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun a _ => ?_
  simp only [synth, sample_shift F h hw]
  exact back_eval h a W (fun t => conj (synth F (nextCoeff F h a r) t))

omit [Fintype A] [Fintype G] [AddCommGroup G] [Fintype ι] in
theorem next_comm (r : ι → ℂ) (a b : A) :
    nextCoeff F h a (nextCoeff F h b r) = nextCoeff F h b (nextCoeff F h a r) := by
  funext i
  exact mul_right_comm _ _ _

omit [Fintype G] [AddCommGroup G] [Fintype ι] in
theorem next_step (r : ι → ℂ) (a : A) :
    nextCoeff F h a (diagStep F h r) = diagStep F h (nextCoeff F h a r) := by
  funext i
  exact mul_right_comm _ _ _

end
end GBLin.CP

end
