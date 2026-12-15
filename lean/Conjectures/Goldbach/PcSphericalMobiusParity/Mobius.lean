import Conjectures.Goldbach.PcSphericalMobiusParity.Correlation
import Conjectures.Goldbach.PcErhPrimeMobiusFourier

open Finset Real ArithmeticFunction Filter
noncomputable section
namespace SpherePC

def mu (b x : ℕ) : ℝ := if x.Coprime b then (moebius x : ℤ) else 0

theorem mu_small (b x : ℕ) : |mu b x| ≤ 1 := by
  unfold mu
  split
  · exact_mod_cast (abs_moebius_le_one (n := x))
  · norm_num

theorem log_loss {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∃ H : ℕ, ∀ X : ℕ, H ≤ X →
      C * (X:ℝ)^(-(244/1000:ℝ)) * log (X:ℝ)^r ≤ (X:ℝ)^(-(243/1000:ℝ)) := by
  obtain ⟨t,ht⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ) < 1/1000)).def
      (inv_pos.mpr hC))
  obtain ⟨H,hH⟩ := exists_nat_gt (max t 1)
  refine ⟨H,fun X hX => ?_⟩
  have hx := hH.le.trans (Nat.cast_le.mpr hX)
  have hx' : 1 ≤ (X:ℝ) := (le_max_right _ _).trans hx
  have h := ht X ((le_max_left _ _).trans hx)
  have hp : 0 < (X:ℝ) := by linarith
  simp only [norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hx') r),
    abs_of_nonneg (rpow_nonneg hp.le (1/1000:ℝ))] at h
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hC).mp h)
    (rpow_nonneg hp.le _)).trans_eq ?_
  rw [← rpow_add hp]
  norm_num

theorem mu_flat (grh : SingleN2sSelberg.GRHProp) (b : ℕ) (hb : 100 ≤ b) :
    ∃ H : ℕ, ∀ h ≥ H, Flat (b^h) (mu b) := by
  obtain ⟨C,r,H,hC,_,_,hf⟩ := Conjectures.Goldbach.PcErhPrimeMobiusFourier grh b hb
  obtain ⟨T,ht⟩ := log_loss hC r
  refine ⟨max H T,fun h hh => ⟨fun x _ => mu_small b x,?_⟩⟩
  intro j _
  let X := b^h
  have hx : T ≤ X := calc
    T ≤ h := by omega
    _ ≤ 2^h := h.lt_two_pow_self.le
    _ ≤ b^h := Nat.pow_le_pow_left (by omega) h
  have hu : (fun x => (mu b x:ℂ)) = (fun x => if x.Coprime b then ((moebius x:ℤ):ℂ) else 0) := by
    funext x
    simp only [mu]
    split <;> simp
  have hF := hf h (by omega) (fun x => (mu b x:ℂ))
    (Or.inr (Or.inr (Or.inr (Or.inl hu)))) ((j:ℝ)/X)
  have he (x : ℕ) : (j:ℝ) * x / X = x * ((j:ℝ)/X) := by ring
  change ‖(X:ℂ)⁻¹ * ∑ x ∈ range X, (mu b x:ℂ) * eFn ((j:ℝ)*x/X)‖ ≤ _
  simp only [he]
  exact hF.trans (ht X hx)

end SpherePC
