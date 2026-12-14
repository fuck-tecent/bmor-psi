import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasSingles

/-! Linear discrepancy bounds and multiplicative extension. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


variable {T M : ℕ} {A B C : ℝ} {f g : ℕ → ℝ}

def Price (T : ℕ) (A : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ φ : (ℕ → ℝ) →ₗ[ℝ] ℂ, ∀ C : ℝ, 0 ≤ C →
    (∀ h, Single T h → ‖φ h‖ ≤ C) → ‖φ f‖ ≤ A*C

theorem Single.price (h : Single T f) : Price T 1 f := by
  intro φ C _ hb
  rw [one_mul]
  exact hb _ h

theorem Price.mono (hf : Price T A f) (h : A ≤ B) : Price T B f :=
  fun φ C hc hφ => (hf φ C hc hφ).trans (mul_le_mul_of_nonneg_right h hc)

theorem Price.scale (hf : Price T A f) (a : ℝ) : Price T (|a| * A) (fun l => a*f l) := by
  intro φ C hc hφ
  change ‖φ (a • f)‖ ≤ _
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf φ C hc hφ) (abs_nonneg _)

theorem Price.mul (hf : Price T A f) (hg : Price T B g) (hb : 0 ≤ B) :
    Price T (A*B) (fun l => f l * g l) := by
  intro φ C hc hφ
  rw [mul_assoc]
  refine hf (φ.comp (LinearMap.mulRight ℝ g)) (B*C) (mul_nonneg hb hc) ?_
  intro h hh
  exact hg (φ.comp (LinearMap.mulLeft ℝ h)) C hc (fun k hk => hφ _ (hh.mul hk))

theorem Price.sum {ι : Type*} {s : Finset ι} {F : ι → ℕ → ℝ}
    (hs : (s.card:ℝ) ≤ B) (ha : 0 ≤ A) (hf : ∀ i ∈ s, Price T A (F i)) :
    Price T (B*A) (fun l => ∑ i ∈ s, F i l) := by
  intro φ C hc hφ
  rw [← sum_fn s F,map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => hf i hi φ C hc hφ).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_assoc B]
  exact mul_le_mul_of_nonneg_right hs (mul_nonneg ha hc)

def form (M T : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℂ where
  toFun := center M T
  map_add' f g := by
    simp only [center, Pi.add_apply, Complex.ofReal_add, mul_add, sum_add_distrib, add_div]
    ring
  map_smul' r f := by
    simp only [center, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul, mul_left_comm _ (r:ℂ), ← mul_sum, mul_div_assoc]
    push_cast
    ring

theorem price_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M T : ℕ}, 0 < M → 0 < T → ∀ {B : ℝ} {f : ℕ → ℝ},
    Price T B f → ‖center M T f‖ ≤ B*C := by
  obtain ⟨C,hc,h⟩ := single_bound
  exact ⟨C,hc,fun {_ _} hm ht {_ _} hf => hf (form _ _) C hc (fun _ h' => h hm ht h')⟩

end Bias

end TDAP.Complete
end
