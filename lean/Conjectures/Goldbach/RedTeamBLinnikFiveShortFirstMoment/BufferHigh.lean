import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHighSpectrum
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHighModel

/-! Uniform mean and high frequencies on a buffered family of reduced classes.
The auxiliary squarefree modulus comes from GBLin.Fiber.extra_wheel in
BlueLinnikSubpowerTripleVariance.CubicEnergy, after the spectral accuracy
has been fixed. -/
noncomputable section
namespace Five.Line
open Finset Filter GBLin GBLin.Fiber
open scoped BigOperators

private theorem averaged_small {C x A R l n : ℝ} (hC : 0 < C)
    (hx : 0 ≤ x) (hA : 1 ≤ A) (hn : 0 < n) (hl : 0 ≤ l) (hs : l ≤ A*n)
    (hr : A*R*10^14 ≤ l) (hcx : C*A^2*x ≤ 1/10^14) :
    1/10^14 + C*x*l^2/n^2 + R/n ≤ min 0.000001 (0.000001^2) / 4 := by
  have hA' : 0 < A := by linarith only [hA]
  have h₁ : R/n ≤ 1/10^14 := by
    have h₂ : R * 10^14 ≤ n := by
      apply le_of_mul_le_mul_left _ hA'
      rw [← mul_assoc]
      exact hr.trans hs
    rw [div_le_div_iff₀ hn (by norm_num : (0:ℝ) < 10^14), one_mul]
    exact h₂
  have h₂ : C*x*l^2/n^2 ≤ 1/10^14 := by
    apply le_trans _ hcx
    rw [div_le_iff₀ (by positivity : 0 < n^2)]
    calc
      _ ≤ C*x*(A*n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hs 2) (by positivity)
      _ = _ := by ring
  linarith only [h₁, h₂, show (0.000001:ℝ)^2 ≤ min 0.000001 (0.000001^2) from
    le_min (by norm_num) le_rfl]

theorem buffer_high : ∃ C : ℝ, 0 < C ∧ ∀ (P M d : ℕ) [NeZero d], 2 ≤ P → 0 < M →
    (∀ p : ℕ, p.Prime → p ≤ P → p ∣ M) →
    ∀ A : ℝ, 1 ≤ A → C*A^2*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 →
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
      shiftDiv d m M → aligned d m M T →
      ∀ (I : Finset ℕ) (r : ℕ → ℕ) (v : ℕ → ZMod T), Family M T (d*m) I r v →
      ((d*m:ℕ):ℝ) ≤ A*I.card →
      |(𝔼 t, buffer M T I r v t) - 1| ≤ 0.000001 ∧
      (∑ j ∈ (univ.erase (0:ZMod T)).filter
        (fun j => 0.5221 < CP.density phase (shifts T M d m) j),
        amp (buffer M T I r v) j ^ 2) ≤ 0.00001 := by

  obtain ⟨C,hC,hbound⟩ := model_avg_bound
  refine ⟨C,hC,?_⟩
  intro P M d _ hP hM hall A hA hcx
  obtain ⟨Y,_,hhigh⟩ := site_avg_high M d hM (by norm_num : (0:ℝ)<0.000001)
  obtain ⟨E,hE,hs,hc,hw⟩ := extra_wheel M Y hM
  have hbig (p : ℕ) (hp : p ∈ E.primeFactors) : P < p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_contra! hle
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hpr,Nat.dvd_of_mem_primeFactors hp,hall p hpr hle⟩ hc
  have hg : Tendsto (fun T : ℕ => M*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id
  have hsize : ∀ᶠ L : ℕ in atTop, A*((E:ℝ)+1)^2*10^14 ≤ (L:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hhigh E hE hc hw,
    hbound P M E hP hM hc hs hbig (by norm_num : (0:ℝ) < 1/10^14),
    hg.eventually (Pressure.Minor.seq_growth hsize)] with T hh hb hl
  intro _ m _ hd hal I r v hf hcnt
  have hn : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hf.nonempty
  have hs₁ := hl (d*m) (Nat.mul_pos (NeZero.pos d) (NeZero.pos m)) hal.1
  have hs₂ := averaged_small hC (by positivity : 0 ≤ (P:ℝ)^(-(1:ℝ)/8)) hA
    hn (Nat.cast_nonneg (d*m)) hcnt hs₁ hcx
  have hmodel := (hb _ hal.2 I r v hf).trans hs₂
  obtain ⟨h₁,h₂⟩ := hh m hd hal I r v hf.nonempty
    (fun i hi => ⟨hf.rpos i hi,hf.rlt i hi,hf.unit i hi⟩) hmodel
  exact ⟨h₁,h₂.trans (by norm_num)⟩

end Five.Line
