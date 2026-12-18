import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Psi

/-! Remove proper powers uniformly, including after restriction to a class. -/
open NumberField CMGold MaynardFiniteRay MaynardClassOrbit MaynardHeckeBoundary Finset Filter
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

def thetaSet (X : ℕ) (P : Idl → Prop) := ((idealBall K X).filter P).filter Prime

theorem vm_rest (P : Idl → Prop) (X : ℕ) (hx : 1 ≤ X) :
    (∑ I ∈ (idealBall K X).filter P with ¬ Prime I, vm I) ≤
      4 * (X:ℝ)^(1/2:ℝ) * Real.log X := by
  have h := nonprime_norm_mass K (X:ℝ)
  rw [Nat.floor_natCast,QuadraticAlgebra.finrank_eq_two,Nat.cast_ofNat] at h
  refine le_trans ?_ (h.trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun I _ _ => vm_nonneg I)
    intro I hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,fun hn => hb (prime_of_norm hn)⟩
  rw [← Real.sqrt_eq_rpow]
  linarith [Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ X by exact_mod_cast hx)]

theorem theta_diff {f : Idl → ℂ} (hf : ∀ I, ‖f I‖ ≤ 1)
    (P : Idl → Prop) (X : ℕ) (hx : 1 ≤ X) :
    ‖(∑ I ∈ (idealBall K X).filter P, (vm I:ℂ)*f I) -
      ∑ I ∈ thetaSet X P, (Real.log (I.absNorm:ℝ):ℂ)*f I‖ ≤
      4 * (X:ℝ)^(1/2:ℝ) * Real.log X := by
  let S := (idealBall K X).filter P
  have he : (∑ I ∈ thetaSet X P, (Real.log (I.absNorm:ℝ):ℂ)*f I) =
      ∑ I ∈ S with Prime I, (vm I:ℂ)*f I := by
    exact sum_congr rfl (fun I hi => by rw [vm_prime (mem_filter.mp hi).2])
  rw [he,← sum_filter_add_sum_filter_not S Prime (fun I => (vm I:ℂ)*f I),add_sub_cancel_left]
  refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans (vm_rest P X hx))
  intro I _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (vm_nonneg I)]
  exact mul_le_of_le_one_right (vm_nonneg _) (hf I)

theorem simple_theta_diff (P : Idl → Prop) (X : ℕ) (hx : 1 ≤ X) :
    |(∑ I ∈ (idealBall K X).filter P, vm I) -
      ∑ I ∈ thetaSet X P, Real.log (I.absNorm:ℝ)| ≤
      4 * (X:ℝ)^(1/2:ℝ) * Real.log X := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_sum]
  simpa only [mul_one] using theta_diff (f:=fun _ => 1) (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le) P X hx

theorem ray_class_psi (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : Idl, d ≠ 0 → (d.absNorm:ℝ) ≤ (X:ℝ)^A →
      ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ → ∀ C : Cl,
        ‖∑ I ∈ idealBall K X with idealClass I = C, (vm I:ℂ)*ξ I‖ ≤ (X:ℝ)^(1/2+ε) := by
  filter_upwards [ray_psi A hε] with X h
  intro d hd hdX χ hχ ξ hξ C
  exact uniform_class_projection C (fun ψ => h d hd hdX χ hχ _ (hξ.twist ψ))

theorem ray_class_theta (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : Idl, d ≠ 0 → (d.absNorm:ℝ) ≤ (X:ℝ)^A →
      ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ → ∀ C : Cl,
        ‖∑ I ∈ thetaSet X (fun I => idealClass I = C), (Real.log (I.absNorm:ℝ):ℂ)*ξ I‖ ≤
          2 * (X:ℝ)^(1/2+ε) := by
  filter_upwards [ray_class_psi A hε, eventually_ge_atTop 1,
    ss_absorb (a:=1/2) (b:=1/2+ε) 4 1 (by linarith)] with X h hx ht
  intro d hd hdX χ hχ ξ hξ C
  rw [pow_one] at ht
  rw [two_mul]
  apply (norm_le_norm_sub_add _ (∑ I ∈ idealBall K X with idealClass I = C, (vm I:ℂ)*ξ I)).trans
  rw [norm_sub_rev]
  exact add_le_add ((theta_diff (hξ.norm_le hd) _ _ hx).trans ht) (h d hd hdX χ hχ ξ hξ C)

end Disc35
end
