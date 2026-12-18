import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmallKernelMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogRootKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPrimitivePoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogFourierEnvelope

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticInverseBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem eventual_kernel_scale_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ K : ℝ,
      K ≤ T ^ (9999999 / 10000000 : ℝ) → K ≤ ε * T := by
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 1 - 9999999 / 10000000 by norm_num)).eventually_ge_atTop
    (1 / ε)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with T hpow hT K hK
  have hTpos : 0 < T := by linarith
  have hh := mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg hTpos.le (9999999 / 10000000 : ℝ))
  rw [← Real.rpow_add hTpos,
    show (1 - 9999999 / 10000000 : ℝ) + 9999999 / 10000000 = 1 by norm_num,
    Real.rpow_one] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hε.le
  have he : ε * (1 / ε * T ^ (9999999 / 10000000 : ℝ)) =
      T ^ (9999999 / 10000000 : ℝ) := by field_simp
  rw [he] at hh'
  exact hK.trans hh'

theorem eventual_quadratic_inverse_cost (A m ε : ℝ) (hA : 0 ≤ A)
    (hm : 0 ≤ m) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ K : ℝ,
      K ≤ T ^ (9999999 / 10000000 : ℝ) →
      A * (1 + T) * Real.exp (m * K) ≤ Real.exp (ε * T) := by
  have hc : 0 < ε / (2 * (m + 1)) := by positivity
  have hp₀ := ((isLittleO_pow_exp_pos_mul_atTop 0 (show 0 < ε / 2 by positivity)).const_mul_left A)
  have hp₁ := ((isLittleO_pow_exp_pos_mul_atTop 1 (show 0 < ε / 2 by positivity)).const_mul_left A)
  have hp := (hp₀.add hp₁).bound zero_lt_one
  filter_upwards [eventual_kernel_scale_sublinear _ hc, hp,
    eventually_ge_atTop (0 : ℝ)] with T hKbound hpoly hT K hK
  have hpoly' : A * (1 + T) ≤ Real.exp (ε / 2 * T) := by
    simp only [pow_zero, pow_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ A + A * T),
      abs_of_pos (Real.exp_pos _), one_mul] at hpoly
    nlinarith only [hpoly]
  have hmk : m * K ≤ ε / 2 * T := by
    have hh := mul_le_mul_of_nonneg_left (hKbound K hK) hm
    have hc' : m * (ε / (2 * (m + 1))) ≤ ε / 2 := by
      have hratio : m / (m + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        _ = (ε / 2) * (m / (m + 1)) := by field_simp
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = _ := mul_one _
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hc' hT])
  calc
    _ ≤ Real.exp (ε / 2 * T) * Real.exp (ε / 2 * T) := by
      exact mul_le_mul hpoly' (Real.exp_le_exp.mpr hmk) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventual_quadratic_inverse_factor (B J : ℝ) (hB : 3 ≤ B) (hJ : 1 ≤ J) :
    ∀ᶠ T : ℝ in atTop, ∀ K Y : ℝ,
      K ≤ T ^ (9999999 / 10000000 : ℝ) →
      Real.exp (4 * T) ≤ Y → Y ≤ Real.exp (7 * T) →
      1024 * J ^ 4 * (1 + 2 * Real.log ((B + 1) * Y)) * Real.exp (4 * K) ≤
        Real.exp (T / 100) := by
  let A := 1024 * J ^ 4 * (15 + 2 * Real.log (B + 1))
  have hlogB : 0 ≤ Real.log (B + 1) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  filter_upwards [eventual_quadratic_inverse_cost A 4 (1 / 100) hA (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with T hcost hT K Y hK hYlo hYhi
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le hYlo
  have hlogY : Real.log Y ≤ 7 * T := (Real.log_le_iff_le_exp hYpos).mpr hYhi
  rw [Real.log_mul (by linarith : B + 1 ≠ 0) hYpos.ne']
  have hh : 1 + 2 * (Real.log (B + 1) + Real.log Y) ≤
      (15 + 2 * Real.log (B + 1)) * (1 + T) := by nlinarith
  calc
    _ ≤ (1024 * J ^ 4 * ((15 + 2 * Real.log (B + 1)) * (1 + T))) * Real.exp (4 * K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (Real.exp_nonneg _)
    _ = A * (1 + T) * Real.exp (4 * K) := by dsimp [A]; ring
    _ ≤ _ := by simpa only [one_div_mul_eq_div] using hcost K hK

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticInverseRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_inverse_ranges (T K B J Y R c : ℝ)
    (hT : 1 ≤ T) (hK : 0 ≤ K) (hB : 3 ≤ B) (hJ : 1 ≤ J)
    (hY : Real.exp (4 * T) ≤ Y) (hR : 0 < R) (hc : 0 < c)
    (hcupper : c ≤ Real.exp (3 * T / 25)) (hscale : Y ^ 2 = R / c)
    (hfactor : 1024 * J ^ 4 * (1 + 2 * Real.log ((B + 1) * Y)) * Real.exp (4 * K) ≤
      Real.exp (T / 100)) :
    let δ := Real.exp (-K) / J
    (512 * (1 + 2 * Real.log ((B + 1) * Y)) ≤ δ ^ 3 * Y) ∧
    (1024 * c / δ ^ 2 ≤ Real.exp (13 * T / 100)) ∧
    (1024 * (1 + 2 * Real.log ((B + 1) * Y)) / (δ ^ 4 * Y ^ 2) ≤
      Real.exp (13 * T / 100) / R) := by
  let E := J * Real.exp K
  let L := 1 + 2 * Real.log ((B + 1) * Y)
  have hE : 1 ≤ E := by
    dsimp [E]
    have he : 1 ≤ Real.exp K := Real.one_le_exp_iff.mpr hK
    nlinarith
  have hEpos : 0 < E := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_exp_iff.mpr (by linarith)).trans hY
  have hYpos : 0 < Y := by linarith
  have hL : 1 ≤ L := by
    have hh : 0 ≤ Real.log ((B + 1) * Y) := Real.log_nonneg (by nlinarith)
    dsimp [L]
    linarith
  have hδ : Real.exp (-K) / J = E⁻¹ := by
    dsimp [E]
    rw [Real.exp_neg, mul_inv_rev]
    ring
  have hf : 1024 * E ^ 4 * L ≤ Real.exp (T / 100) := by
    simpa only [E, L, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      mul_assoc, mul_left_comm, mul_comm] using hfactor
  have h23 : E ^ 2 ≤ E ^ 4 := pow_le_pow_right₀ hE (by omega)
  have h34 : E ^ 3 ≤ E ^ 4 := pow_le_pow_right₀ hE (by omega)
  have hsecond : 1024 * E ^ 2 ≤ Real.exp (T / 100) := by
    apply le_trans _ hf
    nlinarith [mul_le_mul_of_nonneg_left h23 (by norm_num : (0 : ℝ) ≤ 1024),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ 1024 * E ^ 4 by positivity)]
  have hthird : 512 * L * E ^ 3 ≤ Real.exp (T / 100) := by
    apply le_trans _ hf
    have hh := mul_le_mul_of_nonneg_left h34 (show 0 ≤ 512 * L by positivity)
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ E ^ 4 by positivity)]
  have hcprod : c * Real.exp (T / 100) ≤ Real.exp (13 * T / 100) := by
    calc
      _ ≤ Real.exp (3 * T / 25) * Real.exp (T / 100) :=
        mul_le_mul_of_nonneg_right hcupper (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  dsimp only
  rw [hδ]
  refine ⟨?_, ?_, ?_⟩
  · change 512 * L ≤ E⁻¹ ^ 3 * Y
    rw [inv_pow, mul_comm (E ^ 3)⁻¹ Y, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hEpos _)).mpr
    exact hthird.trans ((Real.exp_le_exp.mpr (by linarith)).trans hY)
  · rw [inv_pow, div_inv_eq_mul]
    calc
      1024 * c * E ^ 2 = c * (1024 * E ^ 2) := by ring
      _ ≤ c * Real.exp (T / 100) := mul_le_mul_of_nonneg_left hsecond hc.le
      _ ≤ _ := hcprod
  · have heq : 1024 * L / (E⁻¹ ^ 4 * Y ^ 2) = (1024 * E ^ 4 * L) * c / R := by
      rw [hscale]
      field_simp
    change 1024 * L / (E⁻¹ ^ 4 * Y ^ 2) ≤ _
    rw [heq]
    apply div_le_div_of_nonneg_right _ hR.le
    calc
      _ ≤ Real.exp (T / 100) * c := mul_le_mul_of_nonneg_right hf hc.le
      _ ≤ _ := by simpa only [mul_comm] using hcprod

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRootDivisor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

noncomputable def quadraticRootDivisor (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (N d : ℕ) (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ) *
        ρ (X * Real.sqrt ((s : ℝ) * t))

noncomputable def quadraticRootGaussDivisor (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (N d : ℕ) (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * quadraticGaussMultiplier (s * t) *
      (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ) * ρ (X * Real.sqrt ((s : ℝ) * t))

 theorem quadratic_root_divisor_eq (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    {N : ℕ} (hN : 0 < N) (d : ℕ) (a b : ℕ → ℂ) (m : ℤ)
    (ha : ∀ n < N, a n = 0) (hb : ∀ n < N, b n = 0) :
    quadraticRootDivisor ρ X N d a b m =
      quadraticLogWeightedDivisor (quadraticLogRootKernel ρ X N) (2 * N) (2 * N) d a b m := by
  unfold quadraticRootDivisor quadraticLogWeightedDivisor
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hsa : a s = 0
  · simp [hsa]
  by_cases htb : b t = 0
  · simp [htb]
  have hslo : N ≤ s := by
    by_contra hh
    exact hsa (ha s (by omega))
  have htlo : N ≤ t := by
    by_contra hh
    exact htb (hb t (by omega))
  have hshi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have hthi := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  rw [quadratic_log_root_kernel_identity ρ X hN hslo hshi htlo hthi]

 theorem quadratic_root_gauss_divisor_eq (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    {N : ℕ} (hN : 0 < N) (d : ℕ) (a b : ℕ → ℂ) (m : ℤ)
    (ha : ∀ n < N, a n = 0) (hb : ∀ n < N, b n = 0) :
    quadraticRootGaussDivisor ρ X N d a b m =
      quadraticLogWeightedGaussDivisor (quadraticLogRootKernel ρ X N) (2 * N) (2 * N) d a b m := by
  unfold quadraticRootGaussDivisor quadraticLogWeightedGaussDivisor
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hsa : a s = 0
  · simp [hsa]
  by_cases htb : b t = 0
  · simp [htb]
  have hslo : N ≤ s := by
    by_contra hh
    exact hsa (ha s (by omega))
  have htlo : N ≤ t := by
    by_contra hh
    exact htb (hb t (by omega))
  have hshi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have hthi := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  rw [quadratic_log_root_kernel_identity ρ X hN hslo hshi htlo hthi]

 theorem quadratic_varying_root_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N D : ℕ) (X : ℕ → ℕ → ℝ) (Y : ℝ), 0 < N → 0 < Y →
      (∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M, Y ≤ X d m) →
      ∀ (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, a n = 0) → (∀ n < N, b n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) a) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) b) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticRootDivisor ρ (X d m) N d a b m‖) ≤
          C * min 1 (1 / (Y * N) ^ A) *
            ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_root_kernel_envelope ρ A
  let J := ∫ u : ℝ, quadraticFourierEnvelope u
  have hJ : 0 ≤ J := integral_nonneg quadraticFourierEnvelope_nonneg
  refine ⟨C * J, by positivity, ?_⟩
  intro M N D X Y hN hY hYX a b K₁ K₂ T hT ha hb hK₁ hK₂ h₁ h₂ hcost
  let Z := min 1 (1 / (Y * N) ^ A)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let f : ℕ → ℕ → 𝓢(ℝ, ℂ) := fun d m => quadraticLogRootKernel ρ (X d m) N
  let ω := fun u : ℝ => (C * Z) * quadraticFourierEnvelope u
  have hω : Integrable ω := quadraticFourierEnvelope_integrable.const_mul _
  have hω₀ : ∀ u, 0 ≤ ω u := fun u => mul_nonneg (mul_nonneg hC hZ)
    (quadraticFourierEnvelope_nonneg u)
  have hf : ∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M,
      ∀ u : ℝ, ‖𝓕 (f d m) u‖ ≤ ω u := by
    intro d hd m hm u
    exact hc N hN (X d m) Y hY (hYX d hd m hm) u
  have hcomp := quadratic_varying_weighted_bilinear_bound f ω hω hω₀
    M (2 * N) (2 * N) D a b K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hf hcost
  have he : (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticRootDivisor ρ (X d m) N d a b m‖) =
      ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedDivisor (f d m) (2 * N) (2 * N) d a b m‖ := by
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro m _
    rw [quadratic_root_divisor_eq ρ (X d m) hN d a b m ha hb]
  rw [he]
  calc
    _ ≤ (∫ u : ℝ, ω u) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
      simpa only [pow_two, Nat.cast_add, Nat.cast_one] using hcomp
    _ = _ := by
      dsimp only [ω, J]
      rw [integral_const_mul]
      ring

 theorem quadratic_varying_root_gauss_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N D : ℕ) (X : ℕ → ℕ → ℝ) (Y : ℝ), 0 < N → 0 < Y →
      (∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M, Y ≤ X d m) →
      ∀ (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, a n = 0) → (∀ n < N, b n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) a) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) b) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticRootGaussDivisor ρ (X d m) N d a b m‖) ≤
          C * min 1 (1 / (Y * N) ^ A) *
            ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_root_kernel_envelope ρ A
  let J := ∫ u : ℝ, quadraticFourierEnvelope u
  have hJ : 0 ≤ J := integral_nonneg quadraticFourierEnvelope_nonneg
  refine ⟨3 * C * J, by positivity, ?_⟩
  intro M N D X Y hN hY hYX a b K₁ K₂ T hT ha hb hK₁ hK₂ h₁ h₂ hcost
  let Z := min 1 (1 / (Y * N) ^ A)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let f : ℕ → ℕ → 𝓢(ℝ, ℂ) := fun d m => quadraticLogRootKernel ρ (X d m) N
  let ω := fun u : ℝ => (C * Z) * quadraticFourierEnvelope u
  have hω : Integrable ω := quadraticFourierEnvelope_integrable.const_mul _
  have hω₀ : ∀ u, 0 ≤ ω u := fun u => mul_nonneg (mul_nonneg hC hZ)
    (quadraticFourierEnvelope_nonneg u)
  have hf : ∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M,
      ∀ u : ℝ, ‖𝓕 (f d m) u‖ ≤ ω u := by
    intro d hd m hm u
    exact hc N hN (X d m) Y hY (hYX d hd m hm) u
  have hcomp := quadratic_varying_weighted_gauss_bound f ω hω hω₀
    M (2 * N) (2 * N) D a b K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hf hcost
  have he : (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticRootGaussDivisor ρ (X d m) N d a b m‖) =
      ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedGaussDivisor (f d m) (2 * N) (2 * N) d a b m‖ := by
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro m _
    rw [quadratic_root_gauss_divisor_eq ρ (X d m) hN d a b m ha hb]
  rw [he]
  calc
    _ ≤ 3 * (∫ u : ℝ, ω u) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
      simpa only [pow_two, Nat.cast_add, Nat.cast_one] using hcomp
    _ = _ := by
      dsimp only [ω, J]
      rw [integral_const_mul]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUniformRootDivisor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_positive_root_gauss_bound (ρ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N D : ℕ) (X : ℕ → ℕ → ℝ), 0 < N →
      (∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M, 0 < X d m) →
      ∀ (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, a n = 0) → (∀ n < N, b n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) a) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) b) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticRootGaussDivisor ρ (X d m) N d a b m‖) ≤
          C * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_varying_root_gauss_bound ρ 0
  refine ⟨C, hC, ?_⟩
  intro M N D X hN hX a b K₁ K₂ T hT ha hb hK₁ hK₂ h₁ h₂ hcost
  let F := (Finset.Ioc D (2 * D)).product (oddSquarefreeRange M)
  by_cases hF : F.Nonempty
  · obtain ⟨z, hz, hmin⟩ := F.exists_min_image (fun z => X z.1 z.2) hF
    obtain ⟨hzd, hzm⟩ := Finset.mem_product.mp hz
    have hY : 0 < X z.1 z.2 := hX z.1 hzd z.2 hzm
    have hYX : ∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M,
        X z.1 z.2 ≤ X d m := by
      intro d hd m hm
      exact hmin (d, m) (Finset.mem_product.mpr ⟨hd, hm⟩)
    simpa only [pow_zero, div_one, min_self, mul_one] using
      hc M N D X (X z.1 z.2) hN hY hYX a b K₁ K₂ T hT ha hb hK₁ hK₂ h₁ h₂ hcost
  · have hf : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    have hz : (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticRootGaussDivisor ρ (X d m) N d a b m‖) = 0 := by
      calc
        _ = ∑ z ∈ F, ‖quadraticRootGaussDivisor ρ (X z.1 z.2) N z.1 a b z.2‖ := by
          dsimp only [F]
          rw [Finset.product_eq_sprod, Finset.sum_product]
        _ = 0 := by rw [hf, Finset.sum_empty]
    rw [hz]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUniformGauss.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_gauss_uniform_bound (M N₁ N₂ D : ℕ)
    (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticGaussDivisorBilinear N₁ N₂ d a b m‖) ≤
      3 *
        (((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T) := by
  have hc₁ : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ (quadraticGaussLeft a)) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ (quadraticGaussRight b)) ≤ T := by
    simpa only [quadraticDivisorMoment_gaussLeft, quadraticDivisorMoment_gaussRight] using hcost
  have hc₂ : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁
        (quadraticThreeClass (quadraticGaussLeft a))) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂
          (quadraticThreeClass (quadraticGaussRight b))) ≤ T := by
    intro i hi j hj hlo hhi
    apply le_trans _ (hc₁ i hi j hj hlo hhi)
    gcongr
    · have := hK₁ i hi
      positivity
    · exact quadraticDivisorMoment_threeClass _ _
    · have := hK₂ j hj
      positivity
    · exact quadraticDivisorMoment_threeClass _ _
  have hb₁ := quadratic_bilinear_uniform_bound M N₁ N₂ D
    (quadraticGaussLeft a) (quadraticGaussRight b) K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hc₁
  have hb₂ := quadratic_bilinear_uniform_bound M N₁ N₂ D
    (quadraticThreeClass (quadraticGaussLeft a))
    (quadraticThreeClass (quadraticGaussRight b)) K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hc₂
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        (‖quadraticDivisorBilinear N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m‖ +
        2 * ‖quadraticDivisorBilinear N₁ N₂ d
          (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro m _
      rw [quadratic_gauss_divisor_bilinear_split]
      exact (norm_sub_le _ _).trans (by norm_num [norm_mul])
    _ = (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticDivisorBilinear N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m‖) +
        2 * (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
          ‖quadraticDivisorBilinear N₁ N₂ d
          (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [hb₁, hb₂]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitDivisor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_unit_divisor_bound (M N₁ N₂ : ℕ) (K₁ K₂ : ℝ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂)
    (a b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticDivisorBilinear N₁ N₂ 1 a b m‖) ≤
      Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ b) := by
  have hshape : ∀ s ∈ ({1} : Finset ℕ), Squarefree s ∧ Odd s := by
    intro s hs
    have he : s = 1 := Finset.mem_singleton.mp hs
    subst s
    norm_num
  have hcut₁ : ∀ s ∈ ({1} : Finset ℕ), QuadraticSieveBound M (N₁ / s) K₁ := by
    intro s hs
    simpa only [Finset.mem_singleton.mp hs, Nat.div_one] using h₁
  have hcut₂ : ∀ s ∈ ({1} : Finset ℕ), QuadraticSieveBound M (N₂ / s) K₂ := by
    intro s hs
    simpa only [Finset.mem_singleton.mp hs, Nat.div_one] using h₂
  have h := quadratic_divisor_family_bound M N₁ N₂ {1} {1} K₁ K₂
    hK₁ hK₂ hshape hshape hcut₁ hcut₂ a b
  have he (m : ℤ) : quadraticDivisorBilinear N₁ N₂ 1 a b m =
      quadraticCoprimeBilinear N₁ N₂ a b m := by
    simp only [quadraticDivisorBilinear, quadraticCoprimeBilinear, one_dvd, and_true]
  simpa only [he, Finset.sum_singleton, one_dvd, ite_true,
    Finset.card_singleton, Nat.cast_one, mul_one] using h

theorem quadratic_gauss_unit_divisor_bound (M N₁ N₂ : ℕ) (K₁ K₂ : ℝ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂)
    (a b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticGaussDivisorBilinear N₁ N₂ 1 a b m‖) ≤
      3 * (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ b)) := by
  have hleft := quadratic_unit_divisor_bound M N₁ N₂ K₁ K₂ hK₁ hK₂ h₁ h₂
    (quadraticGaussLeft a) (quadraticGaussRight b)
  simp only [quadraticDivisorMoment_gaussLeft, quadraticDivisorMoment_gaussRight] at hleft
  have hright := quadratic_unit_divisor_bound M N₁ N₂ K₁ K₂ hK₁ hK₂ h₁ h₂
    (quadraticThreeClass (quadraticGaussLeft a)) (quadraticThreeClass (quadraticGaussRight b))
  have hright' : (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticThreeClass (quadraticGaussLeft a))
        (quadraticThreeClass (quadraticGaussRight b)) m‖) ≤
      Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ b) := by
    apply hright.trans
    apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [quadraticDivisorMoment_gaussLeft] using
        quadraticDivisorMoment_threeClass N₁ (quadraticGaussLeft a)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [quadraticDivisorMoment_gaussRight] using
        quadraticDivisorMoment_threeClass N₂ (quadraticGaussRight b)
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M,
        (‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticGaussLeft a) (quadraticGaussRight b) m‖ +
        2 * ‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      apply Finset.sum_le_sum
      intro m _
      rw [quadratic_gauss_divisor_bilinear_split]
      exact (norm_sub_le _ _).trans (by norm_num [norm_mul])
    _ = (∑ m ∈ oddSquarefreeRange M,
        ‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticGaussLeft a) (quadraticGaussRight b) m‖) +
        2 * ∑ m ∈ oddSquarefreeRange M,
          ‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticThreeClass (quadraticGaussLeft a))
            (quadraticThreeClass (quadraticGaussRight b)) m‖ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitSmoothBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_unit_weighted_bound (f : 𝓢(ℝ, ℂ)) (M N₁ N₂ : ℕ)
    (v w : ℕ → ℂ) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticLogWeightedDivisor f N₁ N₂ 1 v w m‖) ≤
      (∫ u : ℝ, ‖𝓕 f u‖) *
        (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)) := by
  let G (m : ℕ) (u : ℝ) := ‖𝓕 f u‖ *
    ‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticLogModulate u v) (quadraticLogModulate (-u) w) m‖
  let T := Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
    Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)
  have hI (m : ℕ) : Integrable (G m) := by
    simpa only [G, norm_mul] using (quadratic_log_integrand_integrable f N₁ N₂ 1 v w m).norm
  have hsum : Integrable (fun u : ℝ => ∑ m ∈ oddSquarefreeRange M, G m u) :=
    integrable_finsetSum _ (fun m _ => hI m)
  have hb (u : ℝ) : (∑ m ∈ oddSquarefreeRange M, G m u) ≤ ‖𝓕 f u‖ * T := by
    simp only [G, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [T, quadraticDivisorMoment_logModulate] using
      quadratic_unit_divisor_bound M N₁ N₂ K₁ K₂ hK₁ hK₂ h₁ h₂
        (quadraticLogModulate u v) (quadraticLogModulate (-u) w)
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M, ∫ u : ℝ, G m u :=
      Finset.sum_le_sum (fun m _ => quadratic_log_weighted_norm f N₁ N₂ 1 v w m)
    _ = ∫ u : ℝ, ∑ m ∈ oddSquarefreeRange M, G m u :=
      (integral_finsetSum _ (fun m _ => hI m)).symm
    _ ≤ ∫ u : ℝ, ‖𝓕 f u‖ * T :=
      integral_mono hsum ((𝓕 f : 𝓢(ℝ, ℂ)).integrable.norm.mul_const T) hb
    _ = _ := integral_mul_const T _

theorem quadratic_unit_weighted_gauss_bound (f : 𝓢(ℝ, ℂ)) (M N₁ N₂ : ℕ)
    (v w : ℕ → ℂ) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticLogWeightedGaussDivisor f N₁ N₂ 1 v w m‖) ≤
      3 * (∫ u : ℝ, ‖𝓕 f u‖) *
        (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)) := by
  have hleft := quadratic_unit_weighted_bound f M N₁ N₂
    (quadraticGaussLeft v) (quadraticGaussRight w) K₁ K₂ hK₁ hK₂ h₁ h₂
  simp only [quadraticDivisorMoment_gaussLeft, quadraticDivisorMoment_gaussRight] at hleft
  have hright := quadratic_unit_weighted_bound f M N₁ N₂
    (quadraticThreeClass (quadraticGaussLeft v))
    (quadraticThreeClass (quadraticGaussRight w)) K₁ K₂ hK₁ hK₂ h₁ h₂
  have hright' : (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedDivisor f N₁ N₂ 1
        (quadraticThreeClass (quadraticGaussLeft v))
        (quadraticThreeClass (quadraticGaussRight w)) m‖) ≤
      (∫ u : ℝ, ‖𝓕 f u‖) *
        (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)) := by
    apply hright.trans
    apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => norm_nonneg _)
    apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [quadraticDivisorMoment_gaussLeft] using
        quadraticDivisorMoment_threeClass N₁ (quadraticGaussLeft v)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [quadraticDivisorMoment_gaussRight] using
        quadraticDivisorMoment_threeClass N₂ (quadraticGaussRight w)
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M,
        (‖quadraticLogWeightedDivisor f N₁ N₂ 1 (quadraticGaussLeft v) (quadraticGaussRight w) m‖ +
        2 * ‖quadraticLogWeightedDivisor f N₁ N₂ 1
          (quadraticThreeClass (quadraticGaussLeft v))
          (quadraticThreeClass (quadraticGaussRight w)) m‖) := by
      apply Finset.sum_le_sum
      intro m _
      rw [quadratic_log_weighted_gauss_split]
      exact (norm_sub_le _ _).trans (by norm_num [norm_mul])
    _ = (∑ m ∈ oddSquarefreeRange M,
        ‖quadraticLogWeightedDivisor f N₁ N₂ 1 (quadraticGaussLeft v) (quadraticGaussRight w) m‖) +
        2 * ∑ m ∈ oddSquarefreeRange M, ‖quadraticLogWeightedDivisor f N₁ N₂ 1
          (quadraticThreeClass (quadraticGaussLeft v))
          (quadraticThreeClass (quadraticGaussRight w)) m‖ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [hleft, hright']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticVaryingUnit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_unit_varying_weighted_bound (f : ℕ → 𝓢(ℝ, ℂ))
    (ω : ℝ → ℝ) (hω : Integrable ω) (hω₀ : ∀ u, 0 ≤ ω u) (M N₁ N₂ : ℕ)
    (v w : ℕ → ℂ) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂)
    (hf : ∀ m ∈ oddSquarefreeRange M, ∀ u : ℝ, ‖𝓕 (f m) u‖ ≤ ω u) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticLogWeightedDivisor (f m) N₁ N₂ 1 v w m‖) ≤
      (∫ u : ℝ, ω u) *
        (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)) := by
  let G (m : ℕ) (u : ℝ) := ‖𝓕 (f m) u‖ *
    ‖quadraticDivisorBilinear N₁ N₂ 1 (quadraticLogModulate u v) (quadraticLogModulate (-u) w) m‖
  let T := Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
    Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)
  have hI (m : ℕ) : Integrable (G m) := by
    simpa only [G, norm_mul] using (quadratic_log_integrand_integrable (f m) N₁ N₂ 1 v w m).norm
  have hsum : Integrable (fun u : ℝ => ∑ m ∈ oddSquarefreeRange M, G m u) :=
    integrable_finsetSum _ (fun m _ => hI m)
  have hb (u : ℝ) : (∑ m ∈ oddSquarefreeRange M, G m u) ≤ ω u * T := by
    calc
      _ ≤ ∑ m ∈ oddSquarefreeRange M, ω u *
          ‖quadraticDivisorBilinear N₁ N₂ 1
            (quadraticLogModulate u v) (quadraticLogModulate (-u) w) m‖ := by
        apply Finset.sum_le_sum
        intro m hm
        exact mul_le_mul_of_nonneg_right (hf m hm u) (norm_nonneg _)
      _ = ω u * ∑ m ∈ oddSquarefreeRange M,
          ‖quadraticDivisorBilinear N₁ N₂ 1
            (quadraticLogModulate u v) (quadraticLogModulate (-u) w) m‖ := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hω₀ u)
        simpa only [T, quadraticDivisorMoment_logModulate] using
          quadratic_unit_divisor_bound M N₁ N₂ K₁ K₂ hK₁ hK₂ h₁ h₂
            (quadraticLogModulate u v) (quadraticLogModulate (-u) w)
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M, ∫ u : ℝ, G m u :=
      Finset.sum_le_sum (fun m _ => quadratic_log_weighted_norm (f m) N₁ N₂ 1 v w m)
    _ = ∫ u : ℝ, ∑ m ∈ oddSquarefreeRange M, G m u :=
      (integral_finsetSum _ (fun m _ => hI m)).symm
    _ ≤ ∫ u : ℝ, ω u * T := integral_mono hsum (hω.mul_const T) hb
    _ = _ := integral_mul_const T _

theorem quadratic_unit_varying_weighted_gauss_bound (f : ℕ → 𝓢(ℝ, ℂ))
    (ω : ℝ → ℝ) (hω : Integrable ω) (hω₀ : ∀ u, 0 ≤ ω u) (M N₁ N₂ : ℕ)
    (v w : ℕ → ℂ) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂)
    (hf : ∀ m ∈ oddSquarefreeRange M, ∀ u : ℝ, ‖𝓕 (f m) u‖ ≤ ω u) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticLogWeightedGaussDivisor (f m) N₁ N₂ 1 v w m‖) ≤
      3 * (∫ u : ℝ, ω u) *
        (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)) := by
  have hleft := quadratic_unit_varying_weighted_bound f ω hω hω₀ M N₁ N₂
    (quadraticGaussLeft v) (quadraticGaussRight w) K₁ K₂ hK₁ hK₂ h₁ h₂ hf
  simp only [quadraticDivisorMoment_gaussLeft, quadraticDivisorMoment_gaussRight] at hleft
  have hright := quadratic_unit_varying_weighted_bound f ω hω hω₀ M N₁ N₂
    (quadraticThreeClass (quadraticGaussLeft v))
    (quadraticThreeClass (quadraticGaussRight w)) K₁ K₂ hK₁ hK₂ h₁ h₂ hf
  have hright' : (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedDivisor (f m) N₁ N₂ 1
        (quadraticThreeClass (quadraticGaussLeft v))
        (quadraticThreeClass (quadraticGaussRight w)) m‖) ≤
      (∫ u : ℝ, ω u) *
        (Real.sqrt (2 * K₁ * quadraticDivisorMoment N₁ v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment N₂ w)) := by
    apply hright.trans
    apply mul_le_mul_of_nonneg_left _ (integral_nonneg hω₀)
    apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [quadraticDivisorMoment_gaussLeft] using
        quadraticDivisorMoment_threeClass N₁ (quadraticGaussLeft v)
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [quadraticDivisorMoment_gaussRight] using
        quadraticDivisorMoment_threeClass N₂ (quadraticGaussRight w)
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M,
        (‖quadraticLogWeightedDivisor (f m) N₁ N₂ 1 (quadraticGaussLeft v) (quadraticGaussRight w) m‖ +
        2 * ‖quadraticLogWeightedDivisor (f m) N₁ N₂ 1
          (quadraticThreeClass (quadraticGaussLeft v))
          (quadraticThreeClass (quadraticGaussRight w)) m‖) := by
      apply Finset.sum_le_sum
      intro m _
      rw [quadratic_log_weighted_gauss_split]
      exact (norm_sub_le _ _).trans (by norm_num [norm_mul])
    _ = (∑ m ∈ oddSquarefreeRange M,
        ‖quadraticLogWeightedDivisor (f m) N₁ N₂ 1 (quadraticGaussLeft v) (quadraticGaussRight w) m‖) +
        2 * ∑ m ∈ oddSquarefreeRange M, ‖quadraticLogWeightedDivisor (f m) N₁ N₂ 1
          (quadraticThreeClass (quadraticGaussLeft v))
          (quadraticThreeClass (quadraticGaussRight w)) m‖ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [hleft, hright']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitRoot.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_unit_positive_root_gauss_bound (ρ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N : ℕ) (X : ℕ → ℝ), 0 < N →
      (∀ m ∈ oddSquarefreeRange M, 0 < X m) →
      ∀ (v w : ℕ → ℂ) (K₁ K₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      QuadraticSieveBound M (2 * N) K₁ → QuadraticSieveBound M (2 * N) K₂ →
      (∑ m ∈ oddSquarefreeRange M, ‖quadraticRootGaussDivisor ρ (X m) N 1 v w m‖) ≤
        C * (Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) w)) := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_root_kernel_envelope ρ 0
  let J := ∫ u : ℝ, quadraticFourierEnvelope u
  have hJ : 0 ≤ J := integral_nonneg quadraticFourierEnvelope_nonneg
  refine ⟨3 * C * J, by positivity, ?_⟩
  intro M N X hN hX v w K₁ K₂ hK₁ hK₂ hv hw h₁ h₂
  let f := fun m => quadraticLogRootKernel ρ (X m) N
  let ω := fun u : ℝ => C * quadraticFourierEnvelope u
  have hω : Integrable ω := quadraticFourierEnvelope_integrable.const_mul C
  have hω₀ : ∀ u, 0 ≤ ω u := fun u => mul_nonneg hC (quadraticFourierEnvelope_nonneg u)
  have hf : ∀ m ∈ oddSquarefreeRange M, ∀ u : ℝ, ‖𝓕 (f m) u‖ ≤ ω u := by
    intro m hm u
    simpa only [pow_zero, div_one, min_self, mul_one] using
      hc N hN (X m) (X m) (hX m hm) le_rfl u
  have hbound := quadratic_unit_varying_weighted_gauss_bound f ω hω hω₀
    M (2 * N) (2 * N) v w K₁ K₂ hK₁ hK₂ h₁ h₂ hf
  have he : (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticRootGaussDivisor ρ (X m) N 1 v w m‖) =
      ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticLogWeightedGaussDivisor (f m) (2 * N) (2 * N) 1 v w m‖ := by
    apply Finset.sum_congr rfl
    intro m _
    rw [quadratic_root_gauss_divisor_eq ρ (X m) hN 1 v w m hv hw]
  rw [he]
  convert hbound using 1
  dsimp only [ω, J]
  rw [integral_const_mul]
  ring

end Ostmann

end OAI

end
