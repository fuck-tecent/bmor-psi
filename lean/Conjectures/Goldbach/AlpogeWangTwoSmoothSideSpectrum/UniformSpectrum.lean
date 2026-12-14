import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.FareyHigh
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangWeighted

/- UniformSpectrum -/
section SourceUniformSpectrum

namespace WangWide
open Finset GoldbachT12 MeasureTheory
noncomputable section

def eqWeight (A : Finset ℤ) : ℤ →₀ ℝ :=
  Finsupp.onFinset A (fun n => if n ∈ A then (A.card:ℝ)⁻¹ else 0)
    (fun n hh => by by_contra h; simp [h] at hh)

theorem eqWeight_apply (A : Finset ℤ) (n : ℤ) :
    eqWeight A n = if n ∈ A then (A.card:ℝ)⁻¹ else 0 := Finsupp.onFinset_apply

theorem support_eqWeight {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) :
    (eqWeight A).support = A := by
  ext n
  rw [Finsupp.mem_support_iff, eqWeight_apply]
  by_cases h : n ∈ A <;> simp [h, ha.ne']

def prob {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) : ProbabilityWeight where
  coeff := eqWeight A
  nonneg := fun n => by rw [eqWeight_apply]; split <;> positivity
  mass_one := by
    rw [support_eqWeight ha]
    calc
      _ = ∑ _n ∈ A, (A.card:ℝ)⁻¹ :=
        sum_congr rfl fun n hn => by rw [eqWeight_apply, ite_eq_left hn]
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ ha.ne']

theorem prob_mass {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) :
    (prob ha).squareMass = (A.card:ℝ)⁻¹ := by
  change (∑ n ∈ (eqWeight A).support, (eqWeight A n)^2) = _
  rw [support_eqWeight ha]
  calc
    _ = ∑ _n ∈ A, ((A.card:ℝ)⁻¹)^2 :=
      sum_congr rfl fun n hn => by rw [eqWeight_apply, ite_eq_left hn]
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem prob_fourier {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) (α : Torus) :
    (prob ha).fourier α =
      (((A.card:ℝ)⁻¹ : ℝ) : ℂ) * ∑ n ∈ A, fourier n α := by
  unfold ProbabilityWeight.fourier
  change (∑ n ∈ (eqWeight A).support, (eqWeight A n : ℂ) * phase n α) = _
  rw [support_eqWeight ha, mul_sum]
  exact sum_congr rfl fun n hn => by rw [eqWeight_apply, ite_eq_left hn]; rfl

theorem level_iff {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) (η : ℝ) (α : Torus) :
    α ∈ S (prob ha) η ↔ η * (A.card:ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ := by
  change η ≤ ‖(prob ha).fourier α‖ ↔ _
  rw [prob_fourier, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      inv_mul_eq_div, le_div_iff₀ ha]

theorem difference_divisors {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) {X : ℕ}
    (hAX : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)) {D : ℝ}
    (hdiv : ∀ m ∈ Icc 1 X, (m.divisors.card:ℝ) ≤ D) :
    ∀ n ∈ (prob ha).coeff.support, ∀ j ∈ (prob ha).coeff.support,
    n ≠ j → ((n-j).natAbs.divisors.card:ℝ) ≤ D := by
  change ∀ n ∈ (eqWeight A).support, ∀ j ∈ (eqWeight A).support, _
  rw [support_eqWeight ha]
  intro n hn j hj hne
  have hx := hAX n hn
  have hy := hAX j hj
  exact hdiv _ (mem_Icc.mpr (by omega))

theorem finite_envelope {X : ℕ} (hx : 1 ≤ X) (ch : WideFareyChart X)
    {A : Finset ℤ} (ha : 0 < (A.card:ℝ)) (hAX : ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ))
    {η ρ D P K : ℝ} (hη : 0 < η) (hd : 0 ≤ D)
    (hdiv : ∀ m ∈ Icc 1 X, (m.divisors.card:ℝ) ≤ D)
    (F : Torus → ℂ) (hf : Continuous F)
    (hbound : ∀ α, (X:ℝ)^ρ ≤ ch.toFareyChart.height α →
      ‖F α‖ ≤ K*(P+(X:ℝ)/ch.toFareyChart.height α)) :
    (∫ α in {α | η*(A.card:ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧ (X:ℝ)^ρ ≤ ch.toFareyChart.height α},
        ‖F α‖^2 ∂haar) ≤
      2*K^2 * (P^2*((η^2)⁻¹*(A.card:ℝ)⁻¹) +
        16*(Nat.log 2 (3*X)+1:ℝ)^2*(η^2)⁻¹*X*((A.card:ℝ)⁻¹+D/(X:ℝ)^ρ)) := by
  have hmem : MemLp F 2 haar := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := Endpoint.typeI_squareIntegral_of_envelope (ρ := ρ) hx ch (prob ha)
    hη hd (difference_divisors ha hAX hdiv) hmem (fun α hα => hbound α hα.2)
  have hu : S' (prob ha) η ρ ch.toFareyChart =
      {α | η*(A.card:ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧ (X:ℝ)^ρ ≤ ch.toFareyChart.height α} := by
    ext α
    exact and_congr_left' (level_iff ha η α)
  rw [prob_mass, hu] at h
  exact h

end
end WangWide

end SourceUniformSpectrum
