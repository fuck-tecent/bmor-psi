import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base003
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson038
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

-- Fixed-residue adaptation of OuterScales.
noncomputable section
open Finset Filter Real TwinSwitch.Disp
open DistributionSwitch (baseModulus)
open scoped Classical
namespace Pascal.Outer

theorem q_le_n {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (g : Scales η P X M N Q R S) : Q ≤ N := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr g.Npos
  have hb : (X:ℝ)^(log N/log X) = (N:ℝ) :=
    rpow_logb (zero_lt_one.trans hX) hX.ne' hN
  refine Nat.cast_le.mp (g.Qle.trans ?_)
  exact (rpow_le_rpow_of_exponent_le hX.le (sub_le_self _ (by positivity))).trans_eq hb

theorem scale_separation {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (hl : log X ^ P ≤ (X:ℝ)^(η/10^6))
    (g : Scales η P X M N Q R S) :
    (Q:ℝ)*R*S*(X:ℝ)^(10*(η/10^6)) ≤ M := by
  have hx := zero_lt_one.trans hX
  have hp : 0 < log X := log_pos hX
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr g.Npos
  have hQ := g.Qle
  have hR := g.Rle
  have hS := g.Sle
  have hu := g.upper
  apply le_of_mul_le_mul_right _ hN
  refine le_trans ((le_div_iff₀ (pow_pos hp P)).mpr ?_) g.close
  calc
    _ ≤ (X:ℝ)^(log N/log X-η/4)*(X:ℝ)^(3/8-log N/log X)*(X:ℝ)^(1/4-η/2)*
        (X:ℝ)^(10*(η/10^6))*(X:ℝ)^(3/8:ℝ)*(X:ℝ)^(η/10^6) := by gcongr
    _ ≤ _ := by
      simp only [← rpow_add hx]
      exact (rpow_le_rpow_of_exponent_le hX.le (by linarith : _ ≤ (1:ℝ))).trans_eq (rpow_one _)

theorem truncation_lower {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (h₂ : 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6))
    (g : Scales η P X M N Q R S) :
    1 ≤ Poisson.truncationRadius M Q R S X (η/10^6) := by
  have hx := zero_lt_one.trans hX
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr g.Mpos
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr g.Qpos
  have hhi := g.high
  push_cast at hhi
  have he : (X:ℝ) = ((X:ℝ)^(1/2-η/10^8))^2 * (X:ℝ)^(2*(η/10^8)) := by
    rw [← rpow_mul_natCast hx.le,← rpow_add hx,
      show (1/2-η/10^8)*(↑(2:ℕ):ℝ)+2*(η/10^8) = 1 by push_cast;ring,rpow_one]
  rw [Poisson.truncationRadius,le_div_iff₀ hm,one_mul]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (X:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left M (q_le_n hη hX g)).trans g.product
    _ = _ := he
    _ ≤ (8*(Q:ℝ)*R*S)^2 * (X:ℝ)^(2*(η/10^8)) := by gcongr
    _ = (32*(Q:ℝ)*((R:ℝ)*S)^2)*(2*(X:ℝ)^(2*(η/10^8)))*Q := by ring
    _ ≤ _ := by gcongr

theorem choose_frequency {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (h₂ : 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6))
    (h₃ : 32*(X:ℝ)^(η/10^6) ≤ dispY X (η/100))
    (g : Scales η P X M N Q R S) :
    ∃ j : ℕ, 32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^(η/10^6) ≤ ((2^j:ℕ):ℝ)*M ∧
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M := by
  obtain ⟨_,hlo,hhi⟩ := Poisson.truncation_choice g.Mpos (truncation_lower hη hX h₂ g)
  refine ⟨Nat.log 2 ⌊Poisson.truncationRadius M Q R S X (η/10^6)⌋₊ + 1,hlo,hhi.trans ?_⟩
  unfold Poisson.truncationRadius
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  calc
    _ = 2*(32*(X:ℝ)^(η/10^6))*baseModulus Q R S := by unfold baseModulus; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num))
      (by unfold baseModulus; positivity)

theorem eventual_cut_room (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) ∧ 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6) ∧
      32*(X:ℝ)^(η/10^6) ≤ dispY X (η/100) ∧
      4*(X:ℝ)^(η/10^8) ≤ (X:ℝ)^(η/10^6) := by
  have grow (a b c : ℝ) (hab : a < b) :
      ∀ᶠ X : ℕ in atTop, c*(X:ℝ)^a ≤ (X:ℝ)^b := by
    filter_upwards [eventually_gt_atTop (0:ℕ),
      ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c]
      with X hX h
    exact (mul_le_mul_of_nonneg_right (show c ≤ (X:ℝ)^(b-a) from h)
      (by positivity : 0 ≤ (X:ℝ)^a)).trans_eq (by rw [← rpow_add (Nat.cast_pos.mpr hX),sub_add_cancel])
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 1),
    grow (2*(η/10^8)) (η/10^6) 2 (by linarith),grow (η/10^6) ((η/100)/100) 32 (by linarith),
    grow (η/10^8) (η/10^6) 4 (by linarith)] with X h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Pascal.Outer
end
