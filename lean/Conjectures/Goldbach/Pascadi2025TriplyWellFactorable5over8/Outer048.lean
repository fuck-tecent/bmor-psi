import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer037
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer039
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson042
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough047

-- Fixed-residue adaptation of OuterDyadic.
noncomputable section
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open DistributionSwitch (baseModulus cutoffWeight)
open scoped Classical
namespace Pascal.Outer

lemma dyadic_combine {X M N Q : ℕ} {η : ℝ} (hη : 0 < η)
    (hX : 1 < (X:ℝ)) (hQ : 0 < Q)
    (h₄ : 4*(X:ℝ)^(η/10^8) ≤ (X:ℝ)^(η/10^6)) :
    2*(M:ℝ)*((N:ℝ)^2/(Q*(X:ℝ)^(η/4000))) + 2*(M:ℝ)*N^2/(Q*(X:ℝ)^(η/10^6)) ≤
      (M:ℝ)*N^2/(Q*(X:ℝ)^(η/10^8)) := by
  have hx := zero_lt_one.trans hX
  have hn : (X:ℝ)^(η/10^6) ≤ (X:ℝ)^(η/4000) :=
    rpow_le_rpow_of_exponent_le hX.le (by linarith)
  calc
    _ ≤ 2*(M:ℝ)*((N:ℝ)^2/(Q*(X:ℝ)^(η/10^6))) + 2*(M:ℝ)*N^2/(Q*(X:ℝ)^(η/10^6)) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) (by positivity)) _
    _ = 4*((M:ℝ)*N^2)/(Q*(X:ℝ)^(η/10^6)) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₄
        (by positivity : 0 ≤ (M:ℝ)*N^2*Q)]

theorem high_of_wordRaw {a P : ℕ} {η : ℝ} (hη : 0 < η)
    (hw : ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S K j : ℕ}, Scales η P X M N Q R S →
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ {ρ σ : ℕ → ℂ} {F : ℕ → ℝ},
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) → ShortWeight X N K F →
      ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤
        (N:ℝ)^2/(Q*(X:ℝ)^(η/4000))) :
    Rough.HighDyadic a η (η/10^8) (η/10^8) P := by
  refine ⟨1,?_⟩
  intro K hK
  have hd : 0 < η/10^6 := by positivity
  filter_upwards [hw,eventual_cut_room η hη,log_le_power P (η/10^6) hd,
    Poisson.oriented_sum_reduction 1 K a (η/10^6) hd,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (2:ℝ))]
      with X hword hroom hlog hpoisson hL
  change 2 < log X at hL
  rw [Real.rpow_natCast] at hlog
  obtain ⟨hx,h₂,h₃,h₄⟩ := hroom
  intro M N i j k Q R S n hM hN hlo hhi hmn hclose hQ hR hS hhigh hbulk U hU _ ρ σ F
    hρ hσ β hβ _ hF
  have g : Scales η P X M N Q R S :=
    ⟨hM,hN,Nat.two_pow_pos i,Nat.two_pow_pos j,Nat.two_pow_pos k,hlo,hhi,hmn,hclose,
      hQ,hR,hS,hhigh,hbulk⟩
  obtain ⟨l,hcut,hcap⟩ := choose_frequency hη hx h₂ h₃ g
  have hp := hpoisson M N Q R S (2^l) (bulkT R S) β F U g.Qpos
    (q_le_n hη hx g) g.Rpos g.Spos g.product (scale_separation hη hx hlog g)
    hcut Subset.rfl hβ hF hU
  have odd_of_factor {D : ℕ} {f : ℕ → ℝ} (hf : Rough.ColumnFactor a D f) :
      ∀ r ∈ Icc D (2*D), (f r:ℂ) ≠ 0 → Odd r := by
    intro r _ hr
    exact (hf.2 r (fun he => hr (by rw [he,Complex.ofReal_zero]))).2.1
  have norm_of_factor {D : ℕ} {f : ℕ → ℝ} (hf : Rough.ColumnFactor a D f) :
      ∀ r ∈ Icc D (2*D), ‖(f r:ℂ)‖ ≤ 1 := fun r _ => by simpa using hf.1 r
  have hodd := odd_of_shortWeight hF (hL.trans_le (le_self_pow₀ (by linarith : 1 ≤ log X)
    (by omega : K ≠ 0)))
  have hs := orientedRaw_norm_le hN g.Qpos (odd_of_factor hρ) (odd_of_factor hσ) hodd hU a M (2^l)
    (hword g hcap (norm_of_factor hρ) (norm_of_factor hσ) (odd_of_factor hσ) hF)
  exact hp.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _).trans
    (dyadic_combine hη hx g.Qpos h₄))

end Pascal.Outer
end
