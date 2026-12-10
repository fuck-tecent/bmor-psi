import Mathlib
open Complex MeasureTheory Set
namespace WindowPolar
theorem assemble {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ × ℝ → ℂ) (A : ι → ℝ → ℂ) (f : ℝ × ℝ → ℂ) (B : ℝ → ℝ)
    (D k : ℝ)
    (hp : ∀ i ∈ s, Integrable (F i) ∧ IntegrableOn (A i) (Icc (-1) 1) ∧
      (∫ p, F i p)/(D:ℂ) = (k:ℂ)*(∫ θ in Icc (-1) 1, A i θ))
    (hf : ∀ p, f p = ∑ i ∈ s, c i * F i p)
    (hB : ∀ θ, B θ = 4*(∑ i ∈ s, c i * A i θ).re) :
    Integrable f ∧ IntegrableOn B (Icc (-1) 1) ∧
      (∫ p, f p).re / D = (k/4)*(∫ θ in Icc (-1) 1, B θ) := by
  let U (θ : ℝ) := ∑ i ∈ s, c i*A i θ
  have hu : IntegrableOn U (Icc (-1) 1) :=
    integrable_finsetSum s (fun i hi => (hp i hi).2.1.const_mul _)
  have hb : B = fun θ => 4*(U θ).re := funext hB
  rw [show f = _ from funext hf,hb]
  refine ⟨integrable_finsetSum s (fun i hi => (hp i hi).1.const_mul _),hu.re.const_mul _,?_⟩
  have he : (∫ p, ∑ i ∈ s, c i * F i p)/(D:ℂ) = (k:ℂ)*(∫ θ in Icc (-1) 1,U θ) := by
    rw [integral_finsetSum s (fun i hi => (hp i hi).1.const_mul _),Finset.sum_div]
    unfold U
    rw [integral_finsetSum s (fun i hi => (hp i hi).2.1.const_mul _),Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [integral_const_mul,integral_const_mul,mul_div_assoc,(hp i hi).2.2]; ring
  have h := congrArg Complex.re he
  rw [Complex.div_ofReal_re,Complex.re_ofReal_mul] at h
  have hr : (∫ a in Icc (-1) 1, (U a).re) = (∫ a in Icc (-1) 1, U a).re := integral_re hu
  rw [integral_const_mul,hr]
  linarith
end WindowPolar
