import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGrowthMatrixCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRoundedCorrectionGeometry
import Mathlib.Data.Nat.Factorization.Induction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.BernoulliRegular.QuadraticEndpoint
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogFourierEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticUnitRoot
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticBilinearTwist
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFrequencyAggregation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGrowthBandBalance.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticGrowthBandBudget (F Y N D E : ℝ) : ℝ :=
  8 * F * Real.sqrt D * (Y + Real.sqrt (Y * N) + N / Real.sqrt D) * E

theorem quadratic_growth_band_budget_nonneg {F Y N D E : ℝ}
    (hF : 0 ≤ F) (hY : 0 ≤ Y) (hN : 0 ≤ N) (_hD : 0 ≤ D) (hE : 0 ≤ E) :
    0 ≤ quadraticGrowthBandBudget F Y N D E := by
  unfold quadraticGrowthBandBudget
  positivity


theorem quadratic_first_growth_band_balance {M N B D F Y E : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B) (hD : 1 ≤ D)
    (hF : 0 ≤ F) (hY : 0 ≤ Y) (hE : 0 ≤ E) :
    min (M / N) (Real.sqrt M / (Real.sqrt B * D)) *
        quadraticGrowthBandBudget F Y N D E ≤
      16 * F * (M + Real.sqrt M / Real.sqrt B * Y) * E := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hsM₀ : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hid : (M / N) * (N / (Real.sqrt M * Real.sqrt B * D)) =
      Real.sqrt M / (Real.sqrt B * D) := by
    field_simp
    nlinarith only [Real.sq_sqrt hM.le]
  have hmin : min (M / N) (Real.sqrt M / (Real.sqrt B * D)) =
      (M / N) * min 1 (N / (Real.sqrt M * Real.sqrt B * D)) := by
    rw [mul_min_of_nonneg _ _ (div_nonneg hM.le hN.le), mul_one, hid]
  have hb := quadratic_comparison_envelope hM hN hB hD hY
  rw [hmin]
  unfold quadraticGrowthBandBudget
  calc
    _ = (8 * F * E) *
        ((M / N * Real.sqrt D * min 1 (N / (Real.sqrt M * Real.sqrt B * D))) *
          (Y + Real.sqrt (Y * N) + N / Real.sqrt D)) := by ring
    _ ≤ (8 * F * E) * (2 * (M + Real.sqrt M / Real.sqrt B * Y)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem quadratic_second_growth_band_balance {M N B D F Y E A : ℝ}
    (hM : 0 < M) (hN : 0 ≤ N) (hB : 0 < B) (hD : 1 ≤ D)
    (hF : 0 ≤ F) (hY : 0 ≤ Y) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hcut : Real.sqrt M / (Real.sqrt B * D) ≤ A) :
    (Real.sqrt M / (Real.sqrt B * D)) * quadraticGrowthBandBudget F Y N D E ≤
      16 * F * (Real.sqrt M / Real.sqrt B * Y + A * N) * E := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hsD₀ : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD₀).ne'
  have hid : Real.sqrt M / (Real.sqrt B * D) * Real.sqrt D =
      Real.sqrt M / (Real.sqrt B * Real.sqrt D) := by
    field_simp
    nlinarith only [Real.sq_sqrt hD₀.le]
  have hb := quadratic_small_kernel_envelope hM hN hB hD hY hA hcut
  unfold quadraticGrowthBandBudget
  calc
    _ = (8 * F * E) * ((Real.sqrt M / (Real.sqrt B * D) * Real.sqrt D) *
        (Y + Real.sqrt (Y * N) + N / Real.sqrt D)) := by ring
    _ = (8 * F * E) * ((Real.sqrt M / (Real.sqrt B * Real.sqrt D)) *
        (Y + Real.sqrt (Y * N) + N / Real.sqrt D)) := by rw [hid]
    _ ≤ (8 * F * E) * (2 * (Real.sqrt M / Real.sqrt B * Y + A * N)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDoubledBandBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_first_doubled_band_balance {M N B D F Y E : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B) (hD : 1 ≤ D)
    (hF : 0 ≤ F) (hY : 0 ≤ Y) (hE : 0 ≤ E) :
    min (M / N) (Real.sqrt M / (Real.sqrt B * D)) *
        quadraticGrowthBandBudget F Y (2 * N) D E ≤
      16 * F * (2 * M + Real.sqrt (2 * M) / Real.sqrt B * Y) * E := by
  have heq : M / N = (2 * M) / (2 * N) := by ring
  have hsq : Real.sqrt M ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt (by linarith)
  have hmin : min (M / N) (Real.sqrt M / (Real.sqrt B * D)) ≤
      min ((2 * M) / (2 * N)) (Real.sqrt (2 * M) / (Real.sqrt B * D)) := by
    rw [heq]
    exact min_le_min le_rfl (div_le_div_of_nonneg_right hsq (by positivity))
  exact (mul_le_mul_of_nonneg_right hmin
    (quadratic_growth_band_budget_nonneg hF hY (by positivity) (by positivity) hE)).trans
    (quadratic_first_growth_band_balance (by positivity) (by positivity) hB hD hF hY hE)

theorem quadratic_first_low_budget {M N J F Y E : ℝ} {e B D : ℕ}
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (hB : 0 < B) (hD : 0 < D)
    (hJ : 1 ≤ J) (hF : 0 ≤ F) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hcut : (D : ℝ) ≤ 2 * quadraticCorrectionBase M N e B * J) :
    (M / ((e : ℝ) * N)) * quadraticGrowthBandBudget F Y (2 * N) D E ≤
      32 * J * F * (2 * (M / e) + Real.sqrt (2 * (M / e)) / Real.sqrt B * Y) * E := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hα : M / ((e : ℝ) * N) = (M / e) / N := by ring
  have hβ : Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) =
      Real.sqrt (M / e) / (Real.sqrt B * D) := by
    rw [Real.sqrt_div hM.le]
    ring
  have hw := quadratic_low_weight_balance hM hN he hB hD hJ hcut
  rw [hα, hβ] at hw
  have hb := quadratic_first_doubled_band_balance (div_pos hM heR) hN hBR hDR hF hY hE
  have ht : 0 ≤ quadraticGrowthBandBudget F Y (2 * N) D E :=
    quadratic_growth_band_budget_nonneg hF hY (by positivity) (by positivity) hE
  rw [hα]
  calc
    _ ≤ (2 * J * min ((M / e) / N) (Real.sqrt (M / e) / (Real.sqrt B * D))) *
        quadraticGrowthBandBudget F Y (2 * N) D E := mul_le_mul_of_nonneg_right hw ht
    _ = (2 * J) * (min ((M / e) / N) (Real.sqrt (M / e) / (Real.sqrt B * D)) *
        quadraticGrowthBandBudget F Y (2 * N) D E) := by ring
    _ ≤ (2 * J) * (16 * F * (2 * (M / e) + Real.sqrt (2 * (M / e)) / Real.sqrt B * Y) * E) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem quadratic_first_high_budget {M N J F Y E : ℝ} {e B D : ℕ}
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (hB : 0 < B) (hD : 0 < D)
    (hJ : 1 ≤ J) (hF : 0 ≤ F) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hcut : quadraticCorrectionBase M N e B / (8 * J) ≤ (D : ℝ)) :
    (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D)) *
        quadraticGrowthBandBudget F Y (2 * N) D E ≤
      128 * J * F * (2 * (M / e) + Real.sqrt (2 * (M / e)) / Real.sqrt B * Y) * E := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hα : M / ((e : ℝ) * N) = (M / e) / N := by ring
  have hβ : Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) =
      Real.sqrt (M / e) / (Real.sqrt B * D) := by
    rw [Real.sqrt_div hM.le]
    ring
  have hw := quadratic_high_weight_balance hM hN he hB hD hJ hcut
  rw [hα, hβ] at hw
  have hb := quadratic_first_doubled_band_balance (div_pos hM heR) hN hBR hDR hF hY hE
  have ht : 0 ≤ quadraticGrowthBandBudget F Y (2 * N) D E :=
    quadratic_growth_band_budget_nonneg hF hY (by positivity) (by positivity) hE
  rw [hβ]
  calc
    _ ≤ (8 * J * min ((M / e) / N) (Real.sqrt (M / e) / (Real.sqrt B * D))) *
        quadraticGrowthBandBudget F Y (2 * N) D E := mul_le_mul_of_nonneg_right hw ht
    _ = (8 * J) * (min ((M / e) / N) (Real.sqrt (M / e) / (Real.sqrt B * D)) *
        quadraticGrowthBandBudget F Y (2 * N) D E) := by ring
    _ ≤ (8 * J) * (16 * F * (2 * (M / e) + Real.sqrt (2 * (M / e)) / Real.sqrt B * Y) * E) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGaussSign.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem quadraticGaussMultiplier_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    quadraticGaussMultiplier p = if p % 4 = 1 then 1 else Complex.I := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by intro hh; subst p; norm_num at ho
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  rw [quadraticGaussMultiplier, dite_eq_right hp.ne_zero, jacobiGaussPhase,
    jacobiComplex, jacobiCharacterInt_prime,
    BernoulliRegular.gaussSum_quadraticChar_stdAddChar p hp₂]
  split_ifs <;> simp [hs]

theorem quadraticGaussMultiplier_one : quadraticGaussMultiplier 1 = 1 := by
  simp [quadraticGaussMultiplier, jacobiGaussPhase, gaussSum, jacobiComplex,
    jacobiCharacterInt, jacobiResidue]
  change (ZMod.stdAddChar (N := 1)) (default : ZMod 1) = 1
  rw [Subsingleton.elim (default : ZMod 1) 0]
  exact (ZMod.stdAddChar (N := 1)).map_zero_eq_one

theorem quadraticGaussMultiplier_odd_squarefree {n : ℕ} (hn : Squarefree n) (ho : Odd n) :
    quadraticGaussMultiplier n = if n % 4 = 1 then 1 else Complex.I := by
  induction n using induction_on_primes with
  | zero => exact (hn.ne_zero rfl).elim
  | one => simpa using quadraticGaussMultiplier_one
  | prime_mul p n hp ih =>
    obtain ⟨hop, hon⟩ := Nat.odd_mul.mp ho
    have hpn : p.Coprime n := Nat.coprime_of_squarefree_mul hn
    rw [quadraticGaussMultiplier_mul hpn hn.of_mul_left hn.of_mul_right hop hon,
      quadraticGaussMultiplier_prime hp hop, ih hn.of_mul_right hon]
    have hpmod := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hop)
    have hnmod := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hon)
    rcases hpmod with hpmod | hpmod <;> rcases hnmod with hnmod | hnmod <;>
      simp [Nat.mul_mod, hpmod, hnmod]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGrowthDivisorBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticGrowthCutoff (C ε ξ : ℝ) (B N i : ℕ) : ℝ :=
  C * ((B : ℝ) * N) ^ ε * ((B : ℝ) ^ ξ + (N : ℝ) / (2 ^ i : ℕ))

noncomputable def quadraticGrowthDivisorBudget (C ε ξ : ℝ) (B N D : ℕ)
    (v w : ℕ → ℂ) : ℝ :=
  quadraticGrowthBandBudget (C * ((B : ℝ) * N) ^ ε) ((B : ℝ) ^ ξ) N D
    (Real.sqrt (quadraticDivisorMoment N v) * Real.sqrt (quadraticDivisorMoment N w))

theorem quadratic_growth_cutoff_bounds {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N : ℕ, 0 < B → 0 < N →
      ∀ i ≤ Nat.log 2 N,
        QuadraticSieveBound B (N / 2 ^ i) (quadraticGrowthCutoff C ε ξ B N i) := by
  obtain ⟨C, hC, hc⟩ := quadratic_growth_shortened_transpose h ε hε
  refine ⟨C, hC, ?_⟩
  intro B N hB hN i hi
  apply hc B N (2 ^ i) hB (by exact one_le_pow₀ (by norm_num))
  exact (Nat.pow_le_pow_right (by norm_num) hi).trans
    (Nat.pow_log_le_self 2 hN.ne')

theorem quadratic_growth_cutoff_nonneg {C ε ξ : ℝ} (hC : 0 ≤ C) (B N i : ℕ) :
    0 ≤ quadraticGrowthCutoff C ε ξ B N i := by
  unfold quadraticGrowthCutoff
  positivity

theorem quadratic_growth_divisor_budget_nonneg {C ε ξ : ℝ} (hC : 0 ≤ C)
    (B N D : ℕ) (v w : ℕ → ℂ) :
    0 ≤ quadraticGrowthDivisorBudget C ε ξ B N D v w := by
  unfold quadraticGrowthDivisorBudget
  exact quadratic_growth_band_budget_nonneg (by positivity) (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)

theorem quadratic_growth_cutoff_cost {C ε ξ : ℝ} (hC : 0 ≤ C)
    {B N D : ℕ} (hD : 0 < D) (v w : ℕ → ℂ)
    {i j : ℕ} (hP : 2 ^ i * 2 ^ j ≤ 2 * D) :
    Real.sqrt (2 * quadraticGrowthCutoff C ε ξ B N i * (2 ^ i : ℕ) *
        quadraticDivisorMoment N v) *
      Real.sqrt (2 * quadraticGrowthCutoff C ε ξ B N j * (2 ^ j : ℕ) *
        quadraticDivisorMoment N w) ≤
      quadraticGrowthDivisorBudget C ε ξ B N D v w := by
  apply quadratic_growth_band_root_bound (by positivity) (by positivity) (Nat.cast_nonneg N)
    (by exact_mod_cast (show 1 ≤ (2 : ℕ) ^ i from one_le_pow₀ (by norm_num)))
    (by exact_mod_cast (show 1 ≤ (2 : ℕ) ^ j from one_le_pow₀ (by norm_num)))
    (by exact_mod_cast hD) (by exact_mod_cast hP)
    (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

theorem quadratic_growth_divisor_bands {ξ ε : ℝ}
    (h : QuadraticSieveGrowth ξ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N D : ℕ, 0 < B → 0 < N → 0 < D →
      ∀ v w : ℕ → ℂ,
        (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange B,
          ‖quadraticGaussDivisorBilinear N N d v w b‖) ≤
          3 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 *
            quadraticGrowthDivisorBudget C ε ξ B N D v w) := by
  obtain ⟨C, hC, hc⟩ := quadratic_growth_cutoff_bounds h hε
  refine ⟨C, hC, ?_⟩
  intro B N D hB hN hD v w
  have hh := quadratic_gauss_uniform_bound B N N D v w
    (quadraticGrowthCutoff C ε ξ B N) (quadraticGrowthCutoff C ε ξ B N)
    (quadraticGrowthDivisorBudget C ε ξ B N D v w)
    (quadratic_growth_divisor_budget_nonneg hC.le B N D v w)
    (fun i _ => quadratic_growth_cutoff_nonneg hC.le B N i)
    (fun i _ => quadratic_growth_cutoff_nonneg hC.le B N i)
    (hc B N hB hN) (hc B N hB hN)
    (fun _ _ _ _ _ hP => quadratic_growth_cutoff_cost hC.le hD v w hP)
  simpa only [pow_two, Nat.cast_add, Nat.cast_one] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGrowthCorrectionBands.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticLowCorrectionBand (B N D : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then (ArithmeticFunction.moebius d : ℂ) *
      quadraticGaussDivisorBilinear (2 * N) (2 * N) d
        (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0

noncomputable def quadraticHighCorrectionBand (B N D : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then
      (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w b else 0

noncomputable def quadraticCorrectionGrowthScale (C ε ξ M : ℝ) (e B N : ℕ)
    (v w : ℕ → ℂ) : ℝ :=
  (C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε) *
    (2 * (M / e) + Real.sqrt (2 * (M / e)) / Real.sqrt B * ((2 * B : ℕ) : ℝ) ^ ξ) *
      (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (quadraticDivisorMoment (2 * N) w))

theorem quadratic_low_band_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {e B N D : ℕ} (hM : 0 < M) (he : 0 < e) (hB : 0 < B) (hN : 0 < N) (hD : 0 < D)
    (hJ : 1 ≤ J) (hcut : (D : ℝ) ≤ 2 * quadraticCorrectionBase M N e B * J)
    (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((M / e : ℝ) : ℂ) * quadraticLowCorrectionBand B N D P v w‖ ≤
      96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
        quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
  classical
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) D v w
  have hT : 0 ≤ T := quadratic_growth_divisor_budget_nonneg hC _ _ _ _ _
  have hl := quadratic_variable_low_band_bound B N D hN P v w hv hw
    (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N))
    (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N)) T hT
    (fun i _ => quadratic_growth_cutoff_nonneg hC _ _ i)
    (fun i _ => quadratic_growth_cutoff_nonneg hC _ _ i) hmat hmat
    (fun _ _ _ _ _ hp => quadratic_growth_cutoff_cost hC hD v w hp)
  change ‖quadraticLowCorrectionBand B N D P v w‖ ≤ _ at hl
  have hb := quadratic_first_low_budget hM (show (0 : ℝ) < N by exact_mod_cast hN)
    he hB hD hJ
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) hcut
  have hb' : (M / ((e : ℝ) * N)) * T ≤
      32 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hM (by exact_mod_cast he))]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = (3 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2) * (M / ((e : ℝ) * N) * T) := by ring
    _ ≤ (3 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2) *
        (32 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticHighBandGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_high_band_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {e B N D : ℕ} (hM : 0 < M) (he : 0 < e) (hB : 0 < B) (hN : 0 < N) (hD : 0 < D)
    (hJ : 1 ≤ J) (hcut : quadraticCorrectionBase M N e B / (8 * J) ≤ (D : ℝ))
    (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionBand B N D P v w‖ ≤
      384 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
        quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
  classical
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) D v w
  have hT : 0 ≤ T := quadratic_growth_divisor_budget_nonneg hC _ _ _ _ _
  have hl := quadratic_variable_high_band_bound B N D hB hD P v w
    (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N))
    (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N)) T hT
    (fun i _ => quadratic_growth_cutoff_nonneg hC _ _ i)
    (fun i _ => quadratic_growth_cutoff_nonneg hC _ _ i) hmat hmat
    (fun _ _ _ _ _ hp => quadratic_growth_cutoff_cost hC hD v w hp)
  change ‖quadraticHighCorrectionBand B N D P v w‖ ≤ _ at hl
  have hb := quadratic_first_high_budget hM (show (0 : ℝ) < N by exact_mod_cast hN)
    he hB hD hJ
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) hcut
  have hb' : (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D)) * T ≤
      128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = (3 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2) *
        (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) * T) := by ring
    _ ≤ (3 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2) *
        (128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMiddleBandGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

noncomputable def quadraticMiddleCorrectionBand (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e B N D L : ℕ) (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then
      (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
        quadraticMiddleWindow ρ a ha M e N d v w b L else 0

theorem quadratic_middle_band_growth (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ C ε ξ M J : ℝ, 0 ≤ C →
      ∀ e B N D L : ℕ, 0 < M → 0 < e → 0 < B → 0 < N → 0 < D → 1 ≤ J →
      quadraticCorrectionBase M N e B / (8 * J) ≤ (D : ℝ) →
      ∀ P : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) →
      ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
          quadraticMiddleCorrectionBand ρ a ha M e B N D L P v w‖ ≤
        128 * J * (2 * L + 1) * Cρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
  classical
  obtain ⟨Cρ, hCρ, hcρ⟩ := quadratic_variable_middle_band_bound ρ a ha
  refine ⟨Cρ, hCρ, ?_⟩
  intro C ε ξ M J hC e B N D L hM he hB hN hD hJ hcut P v w hv hw hmat
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) D v w
  have hT : 0 ≤ T := quadratic_growth_divisor_budget_nonneg hC _ _ _ _ _
  have hl := hcρ M e B N D hM he hB hN hD L P v w
    (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N))
    (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N)) T hT hv hw
    (fun i _ => quadratic_growth_cutoff_nonneg hC _ _ i)
    (fun i _ => quadratic_growth_cutoff_nonneg hC _ _ i) hmat hmat
    (fun _ _ _ _ _ hp => quadratic_growth_cutoff_cost hC hD v w hp)
  change ‖quadraticMiddleCorrectionBand ρ a ha M e B N D L P v w‖ ≤ _ at hl
  have hb := quadratic_first_high_budget hM (show (0 : ℝ) < N by exact_mod_cast hN)
    he hB hD hJ
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) hcut
  have hb' : (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D)) * T ≤
      128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = ((2 * L + 1) * Cρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2) *
        (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) * T) := by ring
    _ ≤ ((2 * L + 1) * Cρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2) *
        (128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitCorrectionGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticLowCorrectionUnit (B N : ℕ) (P : ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
    quadraticGaussDivisorBilinear (2 * N) (2 * N) 1
      (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0

noncomputable def quadraticHighCorrectionUnit (B N : ℕ) (P : ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
    (1 / (Real.sqrt b : ℂ)) * quadraticGaussDivisorBilinear (2 * N) (2 * N) 1 v w b else 0

theorem quadratic_growth_unit_cost {C ε ξ : ℝ} (hC : 0 ≤ C)
    (B N : ℕ) (v w : ℕ → ℂ) :
    Real.sqrt (2 * quadraticGrowthCutoff C ε ξ B N 0 * quadraticDivisorMoment N v) *
      Real.sqrt (2 * quadraticGrowthCutoff C ε ξ B N 0 * quadraticDivisorMoment N w) ≤
        quadraticGrowthDivisorBudget C ε ξ B N 1 v w := by
  simpa only [pow_zero, Nat.cast_one, mul_one] using
    quadratic_growth_cutoff_cost hC (show 0 < (1 : ℕ) by decide) v w
      (i := 0) (j := 0) (by norm_num)

theorem quadratic_low_unit_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {e B N : ℕ} (hM : 0 < M) (he : 0 < e) (hB : 0 < B) (hN : 0 < N)
    (hJ : 1 ≤ J) (hcut : 1 ≤ 2 * quadraticCorrectionBase M N e B * J)
    (P : ℕ → Prop) (v w : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (hmat : QuadraticSieveBound (2 * B) (2 * N)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0)) :
    ‖((M / e : ℝ) : ℂ) * quadraticLowCorrectionUnit B N P v w‖ ≤
      96 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
  classical
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) 1 v w
  let K := quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0
  have hK : 0 ≤ K := quadratic_growth_cutoff_nonneg hC _ _ _
  have hroot := quadratic_growth_unit_cost (ε := ε) (ξ := ξ) hC (2 * B) (2 * N) v w
  have hl : ‖quadraticLowCorrectionUnit B N P v w‖ ≤ 3 * T / N := by
    have hf := quadratic_filtered_unit_bound B P (fun _ => 1)
      (fun b => quadraticGaussDivisorBilinear (2 * N) (2 * N) 1
        (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b)
      (A := 1) (by norm_num) (by intros; norm_num)
    have hu := quadratic_unit_sqrt_gauss_bound (2 * B) N hN v w hv hw K K hK hK hmat hmat
    apply (show ‖quadraticLowCorrectionUnit B N P v w‖ ≤ _ by simpa [quadraticLowCorrectionUnit] using hf).trans
    apply hu.trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 3)) (Nat.cast_nonneg N)
  have hb := quadratic_first_low_budget hM (show (0 : ℝ) < N by exact_mod_cast hN)
    he hB (show 0 < (1 : ℕ) by decide) hJ
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) (by simpa using hcut)
  have hb' : (M / ((e : ℝ) * N)) * T ≤
      32 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hM (by exact_mod_cast he))]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = 3 * (M / ((e : ℝ) * N) * T) := by ring
    _ ≤ 3 * (32 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w) :=
      mul_le_mul_of_nonneg_left hb' (by norm_num)
    _ = _ := by ring

theorem quadratic_high_unit_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {e B N : ℕ} (hM : 0 < M) (he : 0 < e) (hB : 0 < B) (hN : 0 < N)
    (hJ : 1 ≤ J) (hcut : quadraticCorrectionBase M N e B / (8 * J) ≤ 1)
    (P : ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : QuadraticSieveBound (2 * B) (2 * N)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0)) :
    ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionUnit B N P v w‖ ≤
      384 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
  classical
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) 1 v w
  let K := quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0
  have hK : 0 ≤ K := quadratic_growth_cutoff_nonneg hC _ _ _
  have hroot := quadratic_growth_unit_cost (ε := ε) (ξ := ξ) hC (2 * B) (2 * N) v w
  have hl : ‖quadraticHighCorrectionUnit B N P v w‖ ≤ 3 * T / Real.sqrt B := by
    have hf := quadratic_filtered_unit_root_weight B 1 hB (by decide) P
      (fun b => quadraticGaussDivisorBilinear (2 * N) (2 * N) 1 v w b)
    have hu := (quadratic_gauss_unit_divisor_bound (2 * B) (2 * N) (2 * N)
      K K hK hK hmat hmat v w).trans
      (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 3))
    have hf' : ‖quadraticHighCorrectionUnit B N P v w‖ ≤
        (1 / Real.sqrt B) * ∑ b ∈ oddSquarefreeRange (2 * B),
          ‖quadraticGaussDivisorBilinear (2 * N) (2 * N) 1 v w b‖ := by
      simpa [quadraticHighCorrectionUnit] using hf
    exact hf'.trans (by simpa [T, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 / Real.sqrt (B : ℝ) by positivity))
  have hb := quadratic_first_high_budget hM (show (0 : ℝ) < N by exact_mod_cast hN)
    he hB (show 0 < (1 : ℕ) by decide) hJ
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) (by simpa using hcut)
  have hb' : (Real.sqrt M / (Real.sqrt e * Real.sqrt B)) * T ≤
      128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = 3 * (Real.sqrt M / (Real.sqrt e * Real.sqrt B) * T) := by ring
    _ ≤ 3 * (128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w) :=
      mul_le_mul_of_nonneg_left hb' (by norm_num)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitMiddleGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

noncomputable def quadraticMiddleCorrectionUnit (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e B N L : ℕ) (P : ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
    (1 / (Real.sqrt b : ℂ)) * quadraticMiddleWindow ρ a ha M e N 1 v w b L else 0

theorem quadratic_middle_unit_growth (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ C ε ξ M J : ℝ, 0 ≤ C →
      ∀ e B N L : ℕ, 0 < M → 0 < e → 0 < B → 0 < N → 1 ≤ J →
      quadraticCorrectionBase M N e B / (8 * J) ≤ 1 →
      ∀ P : ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      QuadraticSieveBound (2 * B) (2 * N) (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0) →
      ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
          quadraticMiddleCorrectionUnit ρ a ha M e B N L P v w‖ ≤
        128 * J * (2 * L + 1) * Cρ * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
  classical
  obtain ⟨Cρ, hCρ, hcρ⟩ := quadratic_unit_middle_window_bound ρ a ha
  refine ⟨Cρ, hCρ, ?_⟩
  intro C ε ξ M J hC e B N L hM he hB hN hJ hcut P v w hv hw hmat
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) 1 v w
  let K := quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0
  have hK : 0 ≤ K := quadratic_growth_cutoff_nonneg hC _ _ _
  have hroot := quadratic_growth_unit_cost (ε := ε) (ξ := ξ) hC (2 * B) (2 * N) v w
  have hl : ‖quadraticMiddleCorrectionUnit ρ a ha M e B N L P v w‖ ≤
      ((2 * L + 1) * Cρ * T) / Real.sqrt B := by
    have hf := quadratic_filtered_unit_root_weight B 1 hB (by decide) P
      (fun b => quadraticMiddleWindow ρ a ha M e N 1 v w b L)
    have hu := (hcρ M e (2 * B) N hM he hN L v w K K hK hK hv hw hmat hmat).trans
      (mul_le_mul_of_nonneg_left hroot (show 0 ≤ (2 * L + 1 : ℝ) * Cρ by positivity))
    have hf' : ‖quadraticMiddleCorrectionUnit ρ a ha M e B N L P v w‖ ≤
        (1 / Real.sqrt B) * ∑ b ∈ oddSquarefreeRange (2 * B),
          ‖quadraticMiddleWindow ρ a ha M e N 1 v w b L‖ := by
      simpa [quadraticMiddleCorrectionUnit] using hf
    exact hf'.trans (by simpa [T, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 / Real.sqrt (B : ℝ) by positivity))
  have hb := quadratic_first_high_budget hM (show (0 : ℝ) < N by exact_mod_cast hN)
    he hB (show 0 < (1 : ℕ) by decide) hJ
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) (by simpa using hcut)
  have hb' : (Real.sqrt M / (Real.sqrt e * Real.sqrt B)) * T ≤
      128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = ((2 * L + 1) * Cρ) * (Real.sqrt M / (Real.sqrt e * Real.sqrt B) * T) := by ring
    _ ≤ ((2 * L + 1) * Cρ) * (128 * J * quadraticCorrectionGrowthScale C ε ξ M e B N v w) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWholeMiddleGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

noncomputable def quadraticMiddleCorrectionTotal (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e B N Q L : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
      quadraticMiddleWindow ρ a ha M e N d v w b L else 0

theorem quadratic_whole_middle_growth (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ Cu Cb : ℝ, 0 ≤ Cu ∧ 0 ≤ Cb ∧ ∀ C ε ξ M J : ℝ, 0 ≤ C →
      ∀ e B N Q L : ℕ, 0 < M → 0 < e → 0 < B → 0 < N → 1 ≤ Q → 1 ≤ J →
      ∀ P : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ d ∈ Finset.Icc 1 Q, ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P d b →
        quadraticCorrectionBase M N e B / (4 * J) ≤ (d : ℝ)) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) →
      ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
          quadraticMiddleCorrectionTotal ρ a ha M e B N Q L P v w‖ ≤
        (128 * J * (2 * L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w) *
            (Cu + ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Cb) := by
  classical
  obtain ⟨Cu, hCu, hcU⟩ := quadratic_middle_unit_growth ρ a ha
  obtain ⟨Cb, hCb, hcB⟩ := quadratic_middle_band_growth ρ a ha
  refine ⟨Cu, Cb, hCu, hCb, ?_⟩
  intro C ε ξ M J hC e B N Q L hM he hB hN hQ hJ P v w hv hw hP hmat
  let S := quadraticCorrectionGrowthScale C ε ξ M e B N v w
  let U := 128 * J * (2 * L + 1) * Cu * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * S
  let V := 128 * J * (2 * L + 1) * Cb * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * S
  let F := fun d => ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
    ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P d b then
      (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
        quadraticMiddleWindow ρ a ha M e N d v w b L else 0
  have hS : 0 ≤ S := by dsimp [S, quadraticCorrectionGrowthScale]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlog : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  have hunit : ‖F 1‖ ≤ U := by
    by_cases hc : quadraticCorrectionBase M N e B / (8 * J) ≤ 1
    · have hu := hcU C ε ξ M J hC e B N L hM he hB hN hJ hc (P 1) v w hv hw
        (by simpa only [pow_zero, Nat.div_one] using hmat 0 (Nat.zero_le _))
      have heq : F 1 = ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticMiddleCorrectionUnit ρ a ha M e B N L (P 1) v w := by
        simp [F, quadraticMiddleCorrectionUnit]
      rw [heq]
      apply hu.trans
      change 128 * J * (2 * L + 1) * Cu * S ≤ U
      dsimp [U]
      nlinarith [mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ 128 * J * (2 * L + 1) * Cu * S by positivity)]
    · have hz : F 1 = 0 := by
        dsimp [F]
        have hh : (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
            (((ArithmeticFunction.moebius 1 : ℂ) / 1) / (Real.sqrt b : ℂ)) *
              quadraticMiddleWindow ρ a ha M e N 1 v w b L else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hn : ¬ (B ≤ b ∧ P 1 b) := by
            intro h
            apply hc
            have hh := hP 1 (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩) b hb h.1 h.2
            have hid : quadraticCorrectionBase M N e B / (8 * J) =
                (quadraticCorrectionBase M N e B / (4 * J)) / 2 := by ring
            rw [hid]
            norm_num only [Nat.cast_one] at hh
            linarith
          simp only [hn, ite_false]
        simp only [Nat.cast_one]
        rw [hh, mul_zero]
      rw [hz, norm_zero]
      exact hU
  have hblock (j : ℕ) (_hj : j < Nat.log 2 Q + 1) :
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0‖ ≤ V := by
    let D := 2 ^ j
    let P' := fun d b => d ≤ Q ∧ P d b
    have heq : (∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0) =
        ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticMiddleCorrectionBand ρ a ha M e B N D L P' v w := by
      simp only [quadraticMiddleCorrectionBand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F, P']
      by_cases hd : d ≤ Q
      · simp only [hd, ite_true, true_and, Finset.mul_sum]
      · simp only [hd, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero]
    change ‖∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0‖ ≤ V
    rw [heq]
    by_cases hc : quadraticCorrectionBase M N e B / (8 * J) ≤ (D : ℝ)
    · exact hcB C ε ξ M J hC e B N D L hM he hB hN
        (by dsimp [D]; positivity) hJ hc P' v w hv hw hmat
    · have hz : quadraticMiddleCorrectionBand ρ a ha M e B N D L P' v w = 0 := by
        unfold quadraticMiddleCorrectionBand
        apply Finset.sum_eq_zero
        intro d hd
        apply Finset.sum_eq_zero
        intro b hb
        have hn : ¬ (B ≤ b ∧ P' d b) := by
          intro h
          have hdp := (Finset.mem_Ioc.mp hd).1
          have hbound := hP d (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le D).trans_lt hdp), h.2.1⟩) b hb h.1 h.2.2
          apply hc
          have hhi : (d : ℝ) ≤ 2 * D := by exact_mod_cast (Finset.mem_Ioc.mp hd).2
          calc
            _ = (quadraticCorrectionBase M N e B / (4 * J)) / 2 := by ring
            _ ≤ (d : ℝ) / 2 := div_le_div_of_nonneg_right hbound (by norm_num)
            _ ≤ D := by linarith
        simp only [hn, ite_false]
      rw [hz, mul_zero, norm_zero]
      exact hV
  have hb := quadratic_correction_divisor_bound hQ F U (fun _ => V) hunit hblock
  have heq : (∑ d ∈ Finset.Icc 1 Q, F d) =
      ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticMiddleCorrectionTotal ρ a ha M e B N Q L P v w := by
    simp only [F, quadraticMiddleCorrectionTotal, Finset.mul_sum]
  rw [heq] at hb
  apply hb.trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [U, V, S]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWholeHighGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticHighCorrectionTotal (B N Q : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
      quadraticGaussDivisorBilinear (2 * N) (2 * N) d
        v w b else 0

theorem quadratic_whole_high_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {e B N Q : ℕ} (hM : 0 < M) (he : 0 < e) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hP : ∀ d ∈ Finset.Icc 1 Q, ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P d b →
      quadraticCorrectionBase M N e B / (4 * J) ≤ (d : ℝ))
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionTotal B N Q P v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (384 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w) := by
  classical
  let S := quadraticCorrectionGrowthScale C ε ξ M e B N v w
  let V := 384 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * S
  let F := fun d => ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
    ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P d b then
      (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d
          v w b else 0
  have hS : 0 ≤ S := by dsimp [S, quadraticCorrectionGrowthScale]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlog : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  have hunit : ‖F 1‖ ≤ V := by
    by_cases hc : quadraticCorrectionBase M N e B / (8 * J) ≤ 1
    · have hu := quadratic_high_unit_growth hC hM he hB hN hJ hc (P 1) v w
        (by simpa only [pow_zero, Nat.div_one] using hmat 0 (Nat.zero_le _))
      have heq : F 1 = ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionUnit B N (P 1) v w := by
        simp [F, quadraticHighCorrectionUnit]
      rw [heq]
      apply hu.trans
      change 384 * J * S ≤ V
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 384 * J * S by positivity)]
    · have hz : F 1 = 0 := by
        dsimp [F]
        have hh : (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
            (((ArithmeticFunction.moebius 1 : ℂ) / 1) / (Real.sqrt b : ℂ)) *
              quadraticGaussDivisorBilinear (2 * N) (2 * N) 1
                v w b else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hn : ¬ (B ≤ b ∧ P 1 b) := by
            intro h
            apply hc
            have hh := hP 1 (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩) b hb h.1 h.2
            have hid : quadraticCorrectionBase M N e B / (8 * J) =
                (quadraticCorrectionBase M N e B / (4 * J)) / 2 := by ring
            rw [hid]
            norm_num only [Nat.cast_one] at hh
            linarith
          simp only [hn, ite_false]
        simp only [Nat.cast_one]
        rw [hh, mul_zero]
      rw [hz, norm_zero]
      exact hV
  have hblock (j : ℕ) (_hj : j < Nat.log 2 Q + 1) :
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0‖ ≤ V := by
    let D := 2 ^ j
    let P' := fun d b => d ≤ Q ∧ P d b
    have heq : (∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0) =
        ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionBand B N D P' v w := by
      simp only [quadraticHighCorrectionBand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F, P']
      by_cases hd : d ≤ Q
      · simp only [hd, ite_true, true_and, Finset.mul_sum]
      · simp only [hd, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero]
    change ‖∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0‖ ≤ V
    rw [heq]
    by_cases hc : quadraticCorrectionBase M N e B / (8 * J) ≤ (D : ℝ)
    · exact quadratic_high_band_growth hC hM he hB hN (by dsimp [D]; positivity)
        hJ hc P' v w hmat
    · have hz : quadraticHighCorrectionBand B N D P' v w = 0 := by
        unfold quadraticHighCorrectionBand
        apply Finset.sum_eq_zero
        intro d hd
        apply Finset.sum_eq_zero
        intro b hb
        have hn : ¬ (B ≤ b ∧ P' d b) := by
          intro h
          have hdp := (Finset.mem_Ioc.mp hd).1
          have hbound := hP d (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le D).trans_lt hdp), h.2.1⟩) b hb h.1 h.2.2
          apply hc
          have hhi : (d : ℝ) ≤ 2 * D := by exact_mod_cast (Finset.mem_Ioc.mp hd).2
          calc
            _ = (quadraticCorrectionBase M N e B / (4 * J)) / 2 := by ring
            _ ≤ (d : ℝ) / 2 := div_le_div_of_nonneg_right hbound (by norm_num)
            _ ≤ D := by linarith
        simp only [hn, ite_false]
      rw [hz, mul_zero, norm_zero]
      exact hV
  have hb := quadratic_correction_divisor_bound hQ F V (fun _ => V) hunit hblock
  have heq : (∑ d ∈ Finset.Icc 1 Q, F d) =
      ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionTotal B N Q P v w := by
    simp only [F, quadraticHighCorrectionTotal, Finset.mul_sum]
  rw [heq] at hb
  apply hb.trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [V, S]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWholeLowGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticLowCorrectionTotal (B N Q : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then (ArithmeticFunction.moebius d : ℂ) *
      quadraticGaussDivisorBilinear (2 * N) (2 * N) d
        (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0

theorem quadratic_whole_low_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {e B N Q : ℕ} (hM : 0 < M) (he : 0 < e) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (hP : ∀ d ∈ Finset.Icc 1 Q, ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P d b →
      (d : ℝ) ≤ 2 * quadraticCorrectionBase M N e B * J)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((M / e : ℝ) : ℂ) * quadraticLowCorrectionTotal B N Q P v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w) := by
  classical
  let S := quadraticCorrectionGrowthScale C ε ξ M e B N v w
  let V := 96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * S
  let F := fun d => ((M / e : ℝ) : ℂ) *
    ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P d b then
      (ArithmeticFunction.moebius d : ℂ) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d
          (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0
  have hS : 0 ≤ S := by dsimp [S, quadraticCorrectionGrowthScale]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlog : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  have hunit : ‖F 1‖ ≤ V := by
    by_cases hc : 1 ≤ 2 * quadraticCorrectionBase M N e B * J
    · have hu := quadratic_low_unit_growth hC hM he hB hN hJ hc (P 1) v w hv hw
        (by simpa only [pow_zero, Nat.div_one] using hmat 0 (Nat.zero_le _))
      have heq : F 1 = ((M / e : ℝ) : ℂ) * quadraticLowCorrectionUnit B N (P 1) v w := by
        simp [F, quadraticLowCorrectionUnit]
      rw [heq]
      apply hu.trans
      change 96 * J * S ≤ V
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 96 * J * S by positivity)]
    · have hz : F 1 = 0 := by
        dsimp [F]
        have hh : (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
            (ArithmeticFunction.moebius 1 : ℂ) *
              quadraticGaussDivisorBilinear (2 * N) (2 * N) 1
                (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hn : ¬ (B ≤ b ∧ P 1 b) := by
            intro h
            apply hc
            simpa only [Nat.cast_one] using
              hP 1 (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩) b hb h.1 h.2
          simp only [hn, ite_false]
        rw [hh, mul_zero]
      rw [hz, norm_zero]
      exact hV
  have hblock (j : ℕ) (_hj : j < Nat.log 2 Q + 1) :
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0‖ ≤ V := by
    let D := 2 ^ j
    let P' := fun d b => d ≤ Q ∧ P d b
    have heq : (∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0) =
        ((M / e : ℝ) : ℂ) * quadraticLowCorrectionBand B N D P' v w := by
      simp only [quadraticLowCorrectionBand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F, P']
      by_cases hd : d ≤ Q
      · simp only [hd, ite_true, true_and, Finset.mul_sum]
      · simp only [hd, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero]
    change ‖∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0‖ ≤ V
    rw [heq]
    by_cases hc : (D : ℝ) ≤ 2 * quadraticCorrectionBase M N e B * J
    · exact quadratic_low_band_growth hC hM he hB hN (by dsimp [D]; positivity)
        hJ hc P' v w hv hw hmat
    · have hz : quadraticLowCorrectionBand B N D P' v w = 0 := by
        unfold quadraticLowCorrectionBand
        apply Finset.sum_eq_zero
        intro d hd
        apply Finset.sum_eq_zero
        intro b hb
        have hn : ¬ (B ≤ b ∧ P' d b) := by
          intro h
          have hdp := (Finset.mem_Ioc.mp hd).1
          have hbound := hP d (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le D).trans_lt hdp), h.2.1⟩) b hb h.1 h.2.2
          exact hc ((by exact_mod_cast hdp.le : (D : ℝ) ≤ d).trans hbound)
        simp only [hn, ite_false]
      rw [hz, mul_zero, norm_zero]
      exact hV
  have hb := quadratic_correction_divisor_bound hQ F V (fun _ => V) hunit hblock
  have heq : (∑ d ∈ Finset.Icc 1 Q, F d) =
      ((M / e : ℝ) : ℂ) * quadraticLowCorrectionTotal B N Q P v w := by
    simp only [F, quadraticLowCorrectionTotal, Finset.mul_sum]
  rw [heq] at hb
  apply hb.trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [V, S]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOriginalCutoffGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_second_lower_le_upper {X J : ℝ} (hX : 0 ≤ X) (hJ : 1 ≤ J) :
    quadraticSecondLower X J ≤ quadraticSecondUpper X J := by
  have hlo : quadraticSecondLower X J ≤ X := by
    unfold quadraticSecondLower
    exact div_le_self hX (by linarith)
  have hhi : X ≤ quadraticSecondUpper X J := by
    unfold quadraticSecondUpper
    nlinarith [mul_le_mul_of_nonneg_left hJ hX]
  exact hlo.trans hhi

theorem quadratic_original_low_cut {M H N J : ℝ} {e B b d : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hHN : H ≤ N) (he : 0 < e) (hB : 0 < B) (hJ : 1 ≤ J)
    (hb : B ≤ b) (hb' : b ≤ 2 * B)
    (hcut : (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J) :
    (d : ℝ) ≤ 2 * quadraticCorrectionBase M N e B * J := by
  have hhi := (quadratic_correction_cutoff_band hM hH he hB hJ hb hb').2.2.2
  have hmono := quadratic_correction_base_mono hM hH hHN he hB
  exact (hcut.trans hhi).trans (by gcongr)

theorem quadratic_original_lower_cut {M H N J : ℝ} {e B b d : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ 2 * H)
    (he : 0 < e) (hB : 0 < B) (hJ : 1 ≤ J) (hb : B ≤ b) (hb' : b ≤ 2 * B)
    (hcut : quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ)) :
    quadraticCorrectionBase M N e B / (4 * (2 * J)) ≤ (d : ℝ) := by
  have hlo := (quadratic_correction_cutoff_band hM hH he hB hJ hb hb').1
  have hdouble := quadratic_correction_base_double hM hH hN hNH he hB
  calc
    _ ≤ (2 * quadraticCorrectionBase M H e B) / (4 * (2 * J)) := by gcongr
    _ = quadraticCorrectionBase M H e B / (4 * J) := by ring
    _ ≤ quadraticSecondLower (quadraticCorrectionBase M H e b) J := hlo
    _ ≤ d := hcut.le

theorem quadratic_whole_original_low_growth {C ε ξ M H J : ℝ} (hC : 0 ≤ C)
    {e B N Q : ℕ} (hM : 0 < M) (hH : 0 < H) (hHN : H ≤ N)
    (he : 0 < e) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q) (hJ : 1 ≤ J)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((M / e : ℝ) : ℂ) * quadraticLowCorrectionTotal B N Q
        (fun d b => R d b ∧ (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J) v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w) := by
  apply quadratic_whole_low_growth hC hM he hB hN hQ hJ _ v w hv hw _ hmat
  intro d _ b hb hbB hp
  exact quadratic_original_low_cut hM hH hHN he hB hJ hbB
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2 hp.2

theorem quadratic_whole_original_high_growth {C ε ξ M H J : ℝ} (hC : 0 ≤ C)
    {e B N Q : ℕ} (hM : 0 < M) (hH : 0 < H) (hNH : (N : ℝ) ≤ 2 * H)
    (he : 0 < e) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q) (hJ : 1 ≤ J)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticHighCorrectionTotal B N Q
        (fun d b => R d b ∧ quadraticSecondUpper (quadraticCorrectionBase M H e b) J < (d : ℝ)) v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (384 * (2 * J) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w) := by
  apply quadratic_whole_high_growth hC hM he hB hN hQ (by linarith : 1 ≤ 2 * J) _ v w _ hmat
  intro d _ b hb hbB hp
  have hX : 0 ≤ quadraticCorrectionBase M H e b := Real.sqrt_nonneg _
  apply quadratic_original_lower_cut hM hH (by exact_mod_cast hN) hNH he hB hJ hbB
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
  exact (quadratic_second_lower_le_upper hX hJ).trans_lt hp.2

end Ostmann

end OAI

end
