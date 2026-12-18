import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuShortMajor

open Filter Finset
open scoped Classical
noncomputable section
namespace BG53

/-- Major arc input with shift one, instantiated at the common box scale. -/
def MajorInput (H k : ℕ) (A0 : ℝ) : Prop :=
  let L := Real.log (H : ℝ)
  ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → M*N ≤ H →
    (H:ℝ)^((1:ℝ)/50) ≤ (M:ℝ) → (H:ℝ)^((1:ℝ)/50) ≤ (N:ℝ) →
    ∀ P : GoldbachQuasiRh.PrimePoolData k,
    (∀ i, ∃ j₀, P.pool i = ChowlaPoolTypeI.poolH (1/2) H j₀) →
    (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/(p:ℝ)) →
    (∀ i, (1/8:ℝ) ≤ P.V i) →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime 1 ∧ Real.exp (L^((1/2:ℝ)/8)) < (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (L^((1/2:ℝ)-(1/2:ℝ)/8))) →
    ∀ b : ℕ → ℝ, (∀ n ∈ Ioc N (2*N), |b n| ≤ L) →
    (H:ℝ)/L^((100:ℝ)+5) ≤ ((M*N:ℕ):ℝ) →
    ∀ j : ℤ, ‖ChowlaMajor.majSum P 1 M N ⌊Real.exp (L^((1/2:ℝ)-(1/2:ℝ)/16))⌋₊
      j A0 L (fun n => (b n : ℂ))‖ ≤ (H:ℝ)*(2:ℝ)^j*L^(-(100:ℝ))

theorem majorInput53 (hGRH : GoldbachQuasiRh.q7f (1/2)) (k : ℕ) (hk : 1 ≤ k)
    (A0 : ℝ) (hA0 : 1 ≤ A0) : ∀ᶠ H in atTop, MajorInput H k A0 := by
  obtain ⟨H₀, h₀, hs⟩ := CU.major_arc_short hGRH (ε := 1/2) (C_beta := 1)
    (A_maj := 100) (by norm_num) (by norm_num) hA0 (by norm_num) (by norm_num) hk
  filter_upwards [eventually_ge_atTop H₀] with H hH
  change ∀ M N : ℕ, _
  intro M N hM hN hMN hMp hNp P hpools hVeq hVlo hpool b hb hbig j
  have hH1 : 1 ≤ H := by omega
  have hL : 0 ≤ Real.log (H:ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
  have hxlo : (H:ℝ)*Real.exp (-(Real.log (H:ℝ)^((3:ℝ)/5))) ≤ (H:ℝ) := by
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hL _)))
  exact hs H H 1 M N P (fun n => (b n : ℂ)) j hH (one_dvd _) (by decide) hH1
    le_rfl hxlo hM hN hMN hbig (Nat.mul_pos (by omega) (by omega)) hMp hNp
    hpools hVeq hVlo hpool (by
      intro n hn
      simpa only [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one] using hb n hn)
    (fun _ _ _ => Nat.coprime_one_right _)

end BG53
