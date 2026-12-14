import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitTotal

/-! Expressing a transformed weight as a compact integral of admissible tests. The auxiliary integration variable is held fixed throughout the spectral bound. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold MeasureTheory

variable {S r P a b z ξ v : ℝ} {η : ℂ}

def sample (S r a b z : ℝ) (η : ℂ) (ξ v : ℝ) :=
  η * slice S r a b ξ v * expo (-z*ξ*invp v)

def hat (S r a b z : ℝ) (η : ℂ) (v : ℝ) :=
  η * 𝓕 (slice S r a b v) (z / v)

theorem sample_cont (S r a b z : ℝ) (η : ℂ) (v : ℝ) :
    Continuous (fun ξ : ℝ => sample S r a b z η ξ v) := by
  simp_rw [sample,slice_comm S r a b _ v]
  exact (continuous_const.mul (slice_smooth S r a b v).continuous).mul
    (expo_continuous.comp ((continuous_const.mul continuous_id).mul continuous_const))

theorem sample_hat (hs : 0 < S) (hr : r ≤ 2) (a b z : ℝ) (η : ℂ) (v : ℝ) :
    (∫ ξ in Set.Icc (1/2:ℝ) 3, sample S r a b z η ξ v) = hat S r a b z η v := by
  have h (ξ : ℝ) (hξ : ξ ∉ Set.Icc (1/2:ℝ) 3) : sample S r a b z η ξ v = 0 := by
    have hv : slice S r a b v ξ = 0 := by
      by_contra hn
      exact hξ (slice_support hs hr a b v hn)
    rw [sample,slice_comm S r a b ξ,hv,mul_zero,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h,hat,
    Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [sample, smul_eq_mul,slice_comm S r a b ξ v]
  by_cases h₀ : slice S r a b v ξ = 0
  · simp [h₀]
  have hv := slice_support hs hr a b ξ (show v ∈ Function.support (slice S r a b ξ) by
    simpa only [Function.mem_support,slice_comm S r a b ξ v] using h₀)
  rw [invp_eq hv,expo]
  have hh : 2 * (Real.pi:ℂ) * Complex.I * ↑(-z*ξ*v⁻¹) =
      ↑(-2*Real.pi*ξ*(z / v)) * Complex.I := by push_cast; ring
  rw [hh]; ring

theorem sample_bound :
    ∃ D : ℝ, ∀ {S r P a b z : ℝ} {η : ℂ}, 1 ≤ S → S ≤ P → r ≤ 2 →
      2*|a| ≤ P → 2*|b| ≤ P → 3*|z| ≤ P → ‖η‖ ≤ 1 →
      ∀ ξ ∈ Set.Icc (1/2:ℝ) 3, Test D P (sample S r a b z η ξ) := by
  obtain ⟨A,hA⟩ := slice_reg 4
  obtain ⟨E,hE⟩ := reg_exp 4
  obtain ⟨D,hD⟩ := reg_pull 4 hE
  refine ⟨2^4 * (2^4 * 1 * A) * D,?_⟩
  intro S r P a b z η hs hp hr ha hb hz hη ξ hξ
  have hP := hs.trans hp
  have h₀ : |-z*ξ| ≤ P := by
    rw [abs_mul,abs_neg,mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg z)) hz
    rw [abs_of_nonneg (by linarith [hξ.1] : 0 ≤ ξ)]
    exact hξ.2
  have h₁ := Reg.const (n:=4) η hη le_rfl hP
  have h₂ := hA (r:=r) hs hp (by rwa [mul_comm] : |a| * 2 ≤ P)
    (by rwa [mul_comm] : |b| * 2 ≤ P) hξ
  have h₃ := (h₁.mul h₂).mul (hD hP h₀)
  refine ⟨?_,h₃.smooth.of_le (by simp),h₃.bound⟩
  intro v hv
  apply slice_support (zero_lt_one.trans_le hs) hr a b ξ
  exact fun h => hv (by simp [sample,h])

theorem sample_test :
    ∀ᶠ x : ℕ in atTop, ∀ {S r a b z : ℝ} {η : ℂ},
    1 ≤ S → S ≤ W x ^ 50 → r ≤ 2 → 2*|a| ≤ W x ^ 50 →
    2*|b| ≤ W x ^ 50 → 3*|z| ≤ W x ^ 50 → ‖η‖ ≤ 1 →
    ∀ ξ ∈ Set.Icc (1/2:ℝ) 3, Test (W x ^ 100) (W x ^ 50) (sample S r a b z η ξ) := by
  obtain ⟨D,hD⟩ := sample_bound
  filter_upwards [tall.eventually_ge_atTop D,tall.eventually_ge_atTop 1] with x hd hw
  intro S r a b z η hs hp hr ha hb hz hη ξ hξ
  have h := hD hs hp hr ha hb hz hη ξ hξ
  exact ⟨h.supp,h.reg,fun v i hi => (h.deriv v i hi).trans (mul_le_mul_of_nonneg_right
    (hd.trans (le_self_pow₀ hw (by decide : 100 ≠ 0))) (by positivity))⟩

end TDAP.Complete
end
