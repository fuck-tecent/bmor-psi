import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFirstTailNormalization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdMainGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRowNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPairTailGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_pair_product_bound {N D : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ quadraticGcdPairs N D) :
    0 < D ∧ D ≤ N ∧ D ^ 2 * quadraticPairKernel z.1 z.2 ≤ N ^ 2 := by
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have hsR := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  have htR := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  refine ⟨hg ▸ Nat.gcd_pos_of_pos_left _ hsR.1,
    hg ▸ (Nat.gcd_le_left _ hsR.1).trans hsR.2, ?_⟩
  rw [← hg, quadraticPairKernel_factor, pow_two]
  exact Nat.mul_le_mul hsR.2 htR.2

theorem quadratic_pair_tail_scales {N D e : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ quadraticGcdPairs N D) (he : e ∈ (2 * D).divisors) :
    0 < e ∧ e * quadraticPairKernel z.1 z.2 ≤ 2 * N ^ 2 ∧
      quadraticPairKernel z.1 z.2 ≤ N ^ 2 := by
  obtain ⟨hD, _, hp⟩ := quadratic_pair_product_bound hz
  have hepos := Nat.pos_of_mem_divisors he
  have heD := Nat.le_of_dvd (show 0 < 2 * D by omega) (Nat.dvd_of_mem_divisors he)
  have hDsq : D ≤ D ^ 2 := by nlinarith
  have hq : quadraticPairKernel z.1 z.2 ≤ D ^ 2 * quadraticPairKernel z.1 z.2 :=
    Nat.le_mul_of_pos_left _ (pow_pos hD 2)
  refine ⟨hepos, ?_, hq.trans hp⟩
  calc
    _ ≤ (2 * D) * quadraticPairKernel z.1 z.2 := Nat.mul_le_mul_right _ heD
    _ ≤ 2 * (D ^ 2 * quadraticPairKernel z.1 z.2) := by nlinarith [Nat.mul_le_mul_right (quadraticPairKernel z.1 z.2) hDsq]
    _ ≤ 2 * N ^ 2 := Nat.mul_le_mul_left 2 hp

theorem quadratic_pair_normalized_tail_scale {N D e : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ quadraticGcdPairs N D) (he : e ∈ (2 * D).divisors) :
    (e : ℝ) * quadraticPairKernel z.1 z.2 * Real.sqrt (quadraticPairKernel z.1 z.2) ≤
      2 * (N : ℝ) ^ 3 := by
  obtain ⟨_, heq, hq⟩ := quadratic_pair_tail_scales hz he
  have heqR : (e : ℝ) * quadraticPairKernel z.1 z.2 ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast heq
  have hqR : (quadraticPairKernel z.1 z.2 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hq
  have hs : Real.sqrt (quadraticPairKernel z.1 z.2) ≤ (N : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (quadraticPairKernel z.1 z.2)),
      Real.sqrt_nonneg (quadraticPairKernel z.1 z.2), Nat.cast_nonneg (α := ℝ) N]
  calc
    _ ≤ (2 * (N : ℝ) ^ 2) * N := mul_le_mul heqR hs (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem quadratic_pair_first_cutoff {N D e K : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ quadraticGcdPairs N D) (he : e ∈ (2 * D).divisors)
    {M J : ℝ} (hJ : 0 ≤ J)
    (hcut : 2 * (N : ℝ) ^ 2 * J ≤ M * ((K : ℝ) + 1)) :
    J ≤ (M / ((e : ℝ) * quadraticPairKernel z.1 z.2)) * ((K : ℝ) + 1) := by
  obtain ⟨hepos, heq, _⟩ := quadratic_pair_tail_scales hz he
  have hz' := (Finset.mem_filter.mp hz).1
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
  have hqpos := Nat.pos_of_ne_zero (quadraticPairKernel_squarefree
    (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2).ne_zero
  have hden : 0 < (e : ℝ) * quadraticPairKernel z.1 z.2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  apply le_trans _ hcut
  have hh : (e : ℝ) * quadraticPairKernel z.1 z.2 ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast heq
  nlinarith [mul_le_mul_of_nonneg_left hh hJ]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstKernelError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform

noncomputable def quadraticFirstKernelFinite (M D q K : ℕ) : ℂ :=
  quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
    (ArithmeticFunction.moebius e : ℂ) *
      (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        quadraticFirstFiniteFrequency quadraticSieveWeight M e q K

theorem quadratic_first_kernel_error (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N D K : ℕ, 0 < M → ∀ J : ℝ, 1 ≤ J →
      2 * (N : ℝ) ^ 2 * J ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ z ∈ quadraticGcdPairs N D, z.1 ≠ z.2 →
      ‖quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
        quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K‖ ≤
      4 * C * (N : ℝ) ^ 4 / ((M : ℝ) * J ^ A) := by
  obtain ⟨C, hC, hc⟩ := quadratic_first_tail_normalized quadraticSieveWeight A
  refine ⟨C, hC, ?_⟩
  intro M N D K hM J hJ hcut z hz hne
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hD, hDN, _⟩ := quadratic_pair_product_bound hz
  obtain ⟨hz', _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
  have hsf := quadraticPairKernel_squarefree (Finset.mem_filter.mp hs).2.2
    (Finset.mem_filter.mp ht).2.2
  have ho := quadraticPairKernel_odd (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1
  have hq : 1 < quadraticPairKernel z.1 z.2 := by
    have hn := mt (quadraticPairKernel_eq_one_iff (Finset.mem_filter.mp hs).2.2
      (Finset.mem_filter.mp ht).2.2).mp hne
    have hp := Nat.pos_of_ne_zero hsf.ne_zero
    omega
  let q := quadraticPairKernel z.1 z.2
  let R (e : ℕ) : ℂ := (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
    ((∑' h : ℤ, (jacobiSym ((e : ℤ) * h) q : ℂ) *
      𝓕 quadraticSieveWeight ((h : ℝ) * M / ((e : ℝ) * q))) -
        quadraticFirstFiniteFrequency quadraticSieveWeight M e q K)
  have hid : quadraticFirstKernelTransform M D q - quadraticFirstKernelFinite M D q K =
      quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors, (ArithmeticFunction.moebius e : ℂ) * R e := by
    unfold quadraticFirstKernelTransform quadraticFirstKernelFinite
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    dsimp [R]
    ring
  have hT : 0 ≤ C * (2 * (N : ℝ) ^ 3 / M) / J ^ A := by positivity
  have hp (e : ℕ) (he : e ∈ (2 * D).divisors) :
      ‖(ArithmeticFunction.moebius e : ℂ) * R e‖ ≤ C * (2 * (N : ℝ) ^ 3 / M) / J ^ A := by
    have hepos := Nat.pos_of_mem_divisors he
    have hcc := quadratic_pair_first_cutoff hz he (by positivity : 0 ≤ J) hcut
    have hh := hc M J hMR hJ e q K hepos hq hcc
    have hn : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    rw [norm_mul]
    apply (mul_le_mul hn hh (norm_nonneg _) zero_le_one).trans
    simp only [one_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ hMR.le
    exact quadratic_pair_normalized_tail_scale hz he
  change ‖quadraticFirstKernelTransform M D q - quadraticFirstKernelFinite M D q K‖ ≤ _
  rw [hid, norm_mul, quadraticGaussMultiplier_norm hsf ho, one_mul]
  calc
    _ ≤ ∑ e ∈ (2 * D).divisors, C * (2 * (N : ℝ) ^ 3 / M) / J ^ A :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
    _ = (((2 * D).divisors.card : ℕ) : ℝ) * (C * (2 * (N : ℝ) ^ 3 / M) / J ^ A) := by simp
    _ ≤ (2 * N : ℝ) * (C * (2 * (N : ℝ) ^ 3 / M) / J ^ A) := by
      apply mul_le_mul_of_nonneg_right _ hT
      exact_mod_cast (Nat.card_divisors_le_self (2 * D)).trans (Nat.mul_le_mul_left 2 hDN)
    _ = _ := by ring

noncomputable def quadraticFirstOffDiagonalError (M N K : ℕ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else
    quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
      quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K)

theorem quadratic_first_off_diagonal_error (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N K : ℕ, 0 < M → ∀ J : ℝ, 1 ≤ J →
      2 * (N : ℝ) ^ 2 * J ≤ (M : ℝ) * ((K : ℝ) + 1) → ∀ v : ℕ → ℂ,
      ‖quadraticFirstOffDiagonalError M N K v‖ ≤
        C * (N : ℝ) ^ 5 / ((M : ℝ) * J ^ A) * quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_first_kernel_error A
  refine ⟨4 * C, by positivity, ?_⟩
  intro M N K hM J hJ hcut v
  have hh := quadratic_gcd_remainder_bound N v
    (fun D z => if z.1 = z.2 then 0 else
      quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
        quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K)
    (T := 4 * C * (N : ℝ) ^ 4 / ((M : ℝ) * J ^ A)) (by positivity) (by
      intro D hD z hz
      by_cases he : z.1 = z.2
      · rw [ite_eq_left he, norm_zero]
        positivity
      · rw [ite_eq_right he]
        exact hc M N D K hM J hJ hcut z hz he)
  change ‖quadraticFirstOffDiagonalError M N K v‖ ≤ _ at hh
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondSignedCore.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

def quadraticPoissonSigns : Finset ℤ := {1, -1, 2, -2}

theorem quadraticPoissonSigns_abs {a : ℤ} (ha : a ∈ quadraticPoissonSigns) :
    1 ≤ |(a : ℝ)| := by
  simp only [quadraticPoissonSigns, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num

noncomputable def quadraticSignedSecondCore (ρ : 𝓢(ℝ, ℂ)) (M H J : ℝ)
    (e q K : ℕ) : ℂ :=
  ∑ a : quadraticPoissonSigns, ∑ b ∈ oddSquarefreeRange K,
    ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
      quadraticSecondDyadicCore ρ (a : ℤ) (quadraticPoissonSigns_abs a.property) M b H J e q b

theorem quadratic_second_signed_uniform (ρ : 𝓢(ℝ, ℂ))
    (hρ : ∀ t < 1 / 2, ρ t = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : quadraticPoissonSigns, ∀ M H J : ℝ,
      0 < M → 0 < H → 1 ≤ J → ∀ e q b : ℕ, 0 < e → q ≠ 1 → 0 < b →
      H ^ 2 ≤ q → (q : ℝ) ≤ 4 * H ^ 2 →
      ‖((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        quadraticSecondDyadicError ρ (a : ℤ) (quadraticPoissonSigns_abs a.property)
          M b H J e q b‖ ≤ C * Real.sqrt M / J ^ A := by
  have hs (a : quadraticPoissonSigns) :=
    quadratic_second_error_normalized ρ (a : ℤ) (quadraticPoissonSigns_abs a.property) hρ A
  choose c hc hbound using hs
  let C := (∑ a : quadraticPoissonSigns, c a) + 1
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun a _ => (hc a).le)) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro a M H J hM hH hJ e q b he hq hb hqlo hqhi
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hca : c a ≤ C := by
    have hh := Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_univ a)
    change c a ≤ (∑ a : quadraticPoissonSigns, c a) + 1
    linarith
  have hd : 1 ≤ Real.sqrt e * Real.sqrt b :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr he₁) (Real.one_le_sqrt.mpr hb₁)
  apply (hbound a M b H J hM hbR hH hJ e q b he hq le_rfl (by linarith) hqlo hqhi).trans
  calc
    _ = (c a * (Real.sqrt M / (Real.sqrt e * Real.sqrt b))) / J ^ A := by ring
    _ ≤ c a * Real.sqrt M / J ^ A := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hd) (hc a).le
    _ ≤ _ := by gcongr

theorem quadratic_signed_second_error (ρ : 𝓢(ℝ, ℂ))
    (hρ : ∀ t < 1 / 2, ρ t = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M H J : ℝ, 0 < M → 0 < H → 1 ≤ J →
      ∀ e q K : ℕ, 0 < e → q ≠ 1 → H ^ 2 ≤ q → (q : ℝ) ≤ 4 * H ^ 2 →
      ‖((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        (quadraticFirstFiniteFrequency ρ M e q K - quadraticSignedSecondCore ρ M H J e q K)‖ ≤
          C * Real.sqrt M * K / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_second_signed_uniform ρ hρ A
  refine ⟨4 * C, by positivity, ?_⟩
  intro M H J hM hH hJ e q K he hq hqlo hqhi
  have hf : quadraticFirstFiniteFrequency ρ M e q K =
      ∑ a : quadraticPoissonSigns, ∑ b ∈ oddSquarefreeRange K,
        ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
          ∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
            𝓕 ρ ((a : ℤ) * b * (c : ℝ) ^ 2 / ((e : ℝ) * q / M)) := by
    exact (Finset.sum_coe_sort quadraticPoissonSigns _).symm
  have hid : ((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
      (quadraticFirstFiniteFrequency ρ M e q K - quadraticSignedSecondCore ρ M H J e q K) =
      ∑ a : quadraticPoissonSigns, ∑ b ∈ oddSquarefreeRange K,
        ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
          (((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
            quadraticSecondDyadicError ρ (a : ℤ) (quadraticPoissonSigns_abs a.property)
              M b H J e q b) := by
    rw [hf]
    unfold quadraticSignedSecondCore
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b _
    unfold quadraticSecondDyadicError
    ring
  rw [hid]
  have hp (a : quadraticPoissonSigns) (b : ℕ) (hb : b ∈ oddSquarefreeRange K) :
      ‖((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
          (((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
            quadraticSecondDyadicError ρ (a : ℤ) (quadraticPoissonSigns_abs a.property)
              M b H J e q b)‖ ≤ C * Real.sqrt M / J ^ A := by
    have hJac (n : ℤ) : ‖(jacobiSym n q : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy n q with h | h | h <;> rw [h] <;> norm_num
    have hj : ‖(jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul (hJac _) (hJac _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [norm_mul]
    exact (mul_le_mul hj (hc a M H J hM hH hJ e q b he hq
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1 hqlo hqhi)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc
    _ ≤ ∑ a : quadraticPoissonSigns, ∑ b ∈ oddSquarefreeRange K, C * Real.sqrt M / J ^ A := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (hp a))
    _ = 4 * ((oddSquarefreeRange K).card : ℝ) * (C * Real.sqrt M / J ^ A) := by
      norm_num [quadraticPoissonSigns]
      ring
    _ ≤ 4 * (K : ℝ) * (C * Real.sqrt M / J ^ A) := by
      gcongr
      exact_mod_cast oddSquarefreeRange_card_le K
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstSecondKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

noncomputable def quadraticFirstSecondKernel (M D q K : ℕ) (H J : ℝ) : ℂ :=
  quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
    (ArithmeticFunction.moebius e : ℂ) *
      (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        quadraticSignedSecondCore quadraticSieveWeight M H J e q K

theorem quadratic_first_second_kernel_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M D q K : ℕ, 0 < M → Squarefree q → Odd q → q ≠ 1 →
      ∀ H J : ℝ, 0 < H → 1 ≤ J → H ^ 2 ≤ q → (q : ℝ) ≤ 4 * H ^ 2 →
      ‖quadraticFirstKernelFinite M D q K - quadraticFirstSecondKernel M D q K H J‖ ≤
        C * Real.sqrt M * D * K / J ^ A := by
  have hw : ∀ t < 1 / 2, quadraticSieveWeight t = 0 :=
    fun t ht => quadraticSieveWeight_eq_zero (Or.inl ht.le)
  obtain ⟨C, hC, hc⟩ := quadratic_signed_second_error quadraticSieveWeight hw A
  refine ⟨2 * C, by positivity, ?_⟩
  intro M D q K hM hsf ho hq H J hH hJ hlo hhi
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hid : quadraticFirstKernelFinite M D q K - quadraticFirstSecondKernel M D q K H J =
      quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
        (ArithmeticFunction.moebius e : ℂ) *
          ((((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
            (quadraticFirstFiniteFrequency quadraticSieveWeight M e q K -
              quadraticSignedSecondCore quadraticSieveWeight M H J e q K)) := by
    unfold quadraticFirstKernelFinite quadraticFirstSecondKernel
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hid, norm_mul, quadraticGaussMultiplier_norm hsf ho, one_mul]
  have hp (e : ℕ) (he : e ∈ (2 * D).divisors) :
      ‖(ArithmeticFunction.moebius e : ℂ) *
          ((((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
            (quadraticFirstFiniteFrequency quadraticSieveWeight M e q K -
              quadraticSignedSecondCore quadraticSieveWeight M H J e q K))‖ ≤
        C * Real.sqrt M * K / J ^ A := by
    have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    rw [norm_mul]
    exact (mul_le_mul hμ (hc M H J hMR hH hJ e q K
      (Nat.pos_of_mem_divisors he) hq hlo hhi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc
    _ ≤ ∑ e ∈ (2 * D).divisors, C * Real.sqrt M * K / J ^ A :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
    _ = (((2 * D).divisors.card : ℕ) : ℝ) * (C * Real.sqrt M * K / J ^ A) := by simp
    _ ≤ (2 * D : ℝ) * (C * Real.sqrt M * K / J ^ A) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.card_divisors_le_self (2 * D)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstSecondMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticSecondCorrection (q : ℕ) (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) (X U V : ℝ) (L : ℕ) : ℂ :=
  (-𝓕 ρ 0 * (∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
      (ArithmeticFunction.moebius d : ℂ)) -
    ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
      ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) *
      (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ)) +
    ∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha)) (X / d) L) / 2

theorem quadratic_second_core_split (q : ℕ) (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) (X U V : ℝ) (L : ℕ) :
    quadraticSecondPoissonCore q ρ a ha X U V L =
      ((X : ℂ) * q.totient / q) *
        ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
          ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2 +
      quadraticSecondCorrection q ρ a ha X U V L := by
  unfold quadraticSecondPoissonCore quadraticSecondCorrection
  ring

noncomputable def quadraticSecondDyadicCorrection (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) (M H J : ℝ) (e q b : ℕ) : ℂ :=
  let X₀ := Real.sqrt ((e : ℝ) * H ^ 2 / (M * b))
  quadraticSecondCorrection q ρ a ha (quadraticSecondScale M e q b)
    (quadraticSecondLower X₀ J) (quadraticSecondUpper X₀ J) (quadraticSecondWindow J)

theorem quadratic_second_dyadic_core_split (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) (M H J : ℝ) (e q b : ℕ) :
    quadraticSecondDyadicCore ρ a ha M b H J e q b =
      ((quadraticSecondScale M e q b : ℂ) * q.totient / q) *
        ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
          ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2 +
      quadraticSecondDyadicCorrection ρ a ha M H J e q b :=
  quadratic_second_core_split q ρ a ha _ _ _ _

noncomputable def quadraticFirstSecondMainKernel (M D q K : ℕ) : ℂ :=
  quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
    (ArithmeticFunction.moebius e : ℂ) *
      (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        ∑ a : quadraticPoissonSigns, ∑ b ∈ oddSquarefreeRange K,
          ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
          (((quadraticSecondScale M e q b : ℂ) * q.totient / q) *
            ((quadraticFresnelPhase (a : ℤ) / (Real.sqrt |((a : ℤ) : ℝ)| : ℂ)) *
              ∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) / 2)

noncomputable def quadraticFirstSecondCorrections (M D q K : ℕ) (H J : ℝ) : ℂ :=
  quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
    (ArithmeticFunction.moebius e : ℂ) *
      (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        ∑ a : quadraticPoissonSigns, ∑ b ∈ oddSquarefreeRange K,
          ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
            quadraticSecondDyadicCorrection quadraticSieveWeight (a : ℤ)
              (quadraticPoissonSigns_abs a.property) M H J e q b

theorem quadratic_first_second_kernel_split (M D q K : ℕ) (H J : ℝ) :
    quadraticFirstSecondKernel M D q K H J =
      quadraticFirstSecondMainKernel M D q K + quadraticFirstSecondCorrections M D q K H J := by
  unfold quadraticFirstSecondKernel quadraticFirstSecondMainKernel quadraticFirstSecondCorrections
    quadraticSignedSecondCore
  simp_rw [quadratic_second_dyadic_core_split, mul_add, Finset.sum_add_distrib]
  simp only [mul_add, Finset.sum_add_distrib]

theorem quadratic_first_second_main_kernel (M D q K : ℕ) :
    quadraticFirstSecondMainKernel M D q K =
      ((∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) / 2) *
      ((q.totient : ℂ) / q) * ∑ b ∈ oddSquarefreeRange K,
        (jacobiSym b q : ℂ) * quadraticDualMainCoefficient M D q b := by
  have hs (f : ℤ → ℂ) : (∑ a : quadraticPoissonSigns, f a) =
      ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), f a := Finset.sum_coe_sort quadraticPoissonSigns f
  have hr (F : ℕ → quadraticPoissonSigns → ℕ → ℂ) :
      (∑ e ∈ (2 * D).divisors, ∑ a : quadraticPoissonSigns,
        ∑ b ∈ oddSquarefreeRange K, F e a b) =
      ∑ b ∈ oddSquarefreeRange K, ∑ e ∈ (2 * D).divisors,
        ∑ a : quadraticPoissonSigns, F e a b := by
    calc
      _ = ∑ e ∈ (2 * D).divisors, ∑ b ∈ oddSquarefreeRange K,
          ∑ a : quadraticPoissonSigns, F e a b := by
        apply Finset.sum_congr rfl
        intro e _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold quadraticFirstSecondMainKernel quadraticDualMainCoefficient
  simp_rw [← hs]
  simp only [Finset.mul_sum]
  rw [hr]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_scaled_divisor_sum (S : Finset ℕ) (X : ℝ) (F : ℕ → ℂ) :
    (∑ d ∈ S, (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) * F d) =
      (X : ℂ) * ∑ d ∈ S, ((ArithmeticFunction.moebius d : ℂ) / d) * F d := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  ring

theorem quadratic_second_correction_normalized (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    {M : ℝ} {e q b : ℕ} (hM : 0 < M) (he : 0 < e) (hq : 0 < q) (hb : 0 < b)
    (U V : ℝ) (L : ℕ) :
    (((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ)) *
      quadraticSecondCorrection q ρ a ha (quadraticSecondScale M e q b) U V L =
    -(((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ)) / 2 * 𝓕 ρ 0 *
      (∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V), (ArithmeticFunction.moebius d : ℂ)) -
    (((Real.sqrt M / (Real.sqrt e * Real.sqrt b) : ℝ) : ℂ)) / 2 *
      ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
        ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) *
      (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)), (ArithmeticFunction.moebius d : ℂ) / d) +
    (((Real.sqrt M / (Real.sqrt e * Real.sqrt b) : ℝ) : ℂ)) / 2 *
      (∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
        ((ArithmeticFunction.moebius d : ℂ) / d) *
          quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha))
            (quadraticSecondScale M e q b / d) L) := by
  let X := quadraticSecondScale M e q b
  let α : ℂ := ((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ)
  let β : ℂ := ((Real.sqrt M / (Real.sqrt e * Real.sqrt b) : ℝ) : ℂ)
  have hn : α * (X : ℂ) = β := by
    dsimp [α, β, X]
    rw [← Complex.ofReal_mul, quadratic_second_main_normalizer hM he hq hb]
  have hh : (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ)) =
      (X : ℂ) * ∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℂ) / d := by
    simpa only [mul_one] using quadratic_scaled_divisor_sum
      (q.divisors.filter (fun d : ℕ => V < (d : ℝ))) X (fun _ => 1)
  have hm := quadratic_scaled_divisor_sum
    (q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V)) X
    (fun d => quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha)) (X / d) L)
  change α * quadraticSecondCorrection q ρ a ha X U V L = _
  unfold quadraticSecondCorrection
  rw [hh, hm]
  calc
    _ = -α / 2 * 𝓕 ρ 0 *
        (∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V), (ArithmeticFunction.moebius d : ℂ)) -
      (α * (X : ℂ)) / 2 *
        ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) * ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) *
        (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)), (ArithmeticFunction.moebius d : ℂ) / d) +
      (α * (X : ℂ)) / 2 *
        (∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
          ((ArithmeticFunction.moebius d : ℂ) / d) *
            quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha)) (X / d) L) := by ring
    _ = _ := by rw [hn]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMomentPowerSaving.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_moment_error_power_choice {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ A : ℕ, ∀ X : ℝ, 1 ≤ X → X ^ 5 / (X ^ δ) ^ A ≤ 1 / X ^ P := by
  obtain ⟨A, hA⟩ := exists_nat_ge (((P : ℝ) + 5) / δ)
  refine ⟨A, ?_⟩
  intro X hX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hexp : (P : ℝ) + 5 ≤ δ * A := by
    have hh := (div_le_iff₀ hδ).mp hA
    nlinarith
  have hp : X ^ (P + 5) ≤ (X ^ δ) ^ A := by
    calc
      _ = X ^ ((P : ℝ) + 5) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ X ^ (δ * A) := Real.rpow_le_rpow_of_exponent_le hX hexp
      _ = _ := by rw [Real.rpow_mul hX₀.le, Real.rpow_natCast]
  calc
    _ ≤ X ^ 5 / X ^ (P + 5) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hX₀ _) hp
    _ = _ := by rw [pow_add]; field_simp

theorem quadratic_first_error_arbitrary_power {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N K : ℕ, 1 ≤ M → 1 ≤ N →
      2 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ δ) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ, ‖quadraticFirstOffDiagonalError M N K v‖ ≤
        C / (((M : ℝ) * N) ^ P) * quadraticSieveEnergy N v := by
  obtain ⟨A, hA⟩ := quadratic_moment_error_power_choice hδ P
  obtain ⟨C, hC, hc⟩ := quadratic_first_off_diagonal_error A
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hcut v
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMN : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le hMR hNR
  have hJ : 1 ≤ ((M : ℝ) * N) ^ δ := Real.one_le_rpow hMN hδ.le
  have hcost : (N : ℝ) ^ 5 / M ≤ ((M : ℝ) * N) ^ 5 := by
    apply (div_le_self (by positivity) hMR).trans
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hMR) (show (0 : ℝ) ≤ N by positivity)]
  have he := hA ((M : ℝ) * N) hMN
  have hEn : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ C * (N : ℝ) ^ 5 / ((M : ℝ) * (((M : ℝ) * N) ^ δ) ^ A) *
        quadraticSieveEnergy N v := hc M N K (by omega) _ hJ hcut v
    _ = C * ((N : ℝ) ^ 5 / M / (((M : ℝ) * N) ^ δ) ^ A) * quadraticSieveEnergy N v := by ring
    _ ≤ C * (((M : ℝ) * N) ^ 5 / (((M : ℝ) * N) ^ δ) ^ A) * quadraticSieveEnergy N v := by gcongr
    _ ≤ C * (1 / (((M : ℝ) * N) ^ P)) * quadraticSieveEnergy N v := by gcongr
    _ = _ := by ring

theorem quadratic_small_error_arbitrary_power {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 1 ≤ M → 1 ≤ N →
      (K : ℝ) ≤ ((M : ℝ) * N) ^ 3 → ∀ v : ℕ → ℂ,
      ‖(quadraticSmallEnergy M N K v : ℂ) -
        quadraticSmallMomentCore M N K (((M : ℝ) * N) ^ δ) v‖ ≤
        C / (((M : ℝ) * N) ^ P) * quadraticSieveEnergy N v := by
  obtain ⟨A, hA⟩ := quadratic_moment_error_power_choice hδ P
  obtain ⟨C, hC, hc⟩ := quadratic_small_moment_error A
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hK v
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMN : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le hMR hNR
  have hJ : 1 ≤ ((M : ℝ) * N) ^ δ := Real.one_le_rpow hMN hδ.le
  have hcost : Real.sqrt M * K * N ≤ ((M : ℝ) * N) ^ 5 := by
    calc
      _ ≤ (M : ℝ) * (((M : ℝ) * N) ^ 3) * N := by
        gcongr
        exact Real.sqrt_le_self_iff.mpr (Or.inr hMR)
      _ = ((M : ℝ) * N) ^ 4 := by ring
      _ ≤ ((M : ℝ) * N) ^ 5 := pow_le_pow_right₀ hMN (by omega)
  have he := hA ((M : ℝ) * N) hMN
  have hEn : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (C * Real.sqrt M * K / (((M : ℝ) * N) ^ δ) ^ A) * N *
        quadraticSieveEnergy N v := hc M N K (by omega) _ hJ v
    _ = C * ((Real.sqrt M * K * N) / (((M : ℝ) * N) ^ δ) ^ A) * quadraticSieveEnergy N v := by ring
    _ ≤ C * (((M : ℝ) * N) ^ 5 / (((M : ℝ) * N) ^ δ) ^ A) * quadraticSieveEnergy N v := by gcongr
    _ ≤ C * (1 / (((M : ℝ) * N) ^ P)) * quadraticSieveEnergy N v := by gcongr
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOffDiagonalError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_small_pair_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M K D q : ℕ, 0 < M → 0 < D → 0 < q →
      ∀ J : ℝ, 1 ≤ J →
      ‖quadraticSmallPairSum M K D q - quadraticSmallPairCore M K D q J‖ ≤
        C * Real.sqrt M * K / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_dyadic_uniform A
  refine ⟨C, hC, ?_⟩
  intro M K D q hM hD hq J hJ
  have hmod : 0 < 2 * (q * D) := by positivity
  have : NeZero (2 * (q * D)) := ⟨hmod.ne'⟩
  have hmod₁ : 2 * (q * D) ≠ 1 := by omega
  let T : ℝ := C * Real.sqrt M / J ^ A
  have hT : 0 ≤ T := by dsimp [T]; positivity
  unfold quadraticSmallPairSum quadraticSmallPairCore
  rw [← Finset.sum_sub_distrib]
  have hp (b : ℕ) (hb : b ∈ (oddSquarefreeRange K).filter (D.Coprime ·)) :
      ‖(jacobiSym b q : ℂ) *
          (∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (q * D)))
            (c : ZMod (2 * (q * D))) * quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)) -
        (jacobiSym b q : ℂ) * quadraticSmallDyadicCore quadraticSieveWeight M b J (2 * (q * D)) b‖ ≤ T := by
    have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
    have hh := hc M J (by exact_mod_cast hM) hJ _ hmod₁ b hb₀
    have hJac : ‖(jacobiSym b q : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (b : ℤ) q with h | h | h <;> rw [h] <;> norm_num
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul hJac hh (norm_nonneg _) zero_le_one).trans_eq (one_mul T)
  calc
    _ ≤ ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·), T :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
    _ = (((oddSquarefreeRange K).filter (D.Coprime ·)).card : ℝ) * T := by simp
    _ ≤ (K : ℝ) * T := by
      apply mul_le_mul_of_nonneg_right _ hT
      exact_mod_cast (Finset.card_filter_le _ _).trans (oddSquarefreeRange_card_le K)
    _ = _ := by dsimp [T]; ring

noncomputable def quadraticSmallOffDiagonalError (M N K : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else
    quadraticSmallPairSum M K D (quadraticPairKernel z.1 z.2) -
      quadraticSmallPairCore M K D (quadraticPairKernel z.1 z.2) J)

theorem quadratic_small_off_diagonal_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 0 < M → ∀ J : ℝ, 1 ≤ J → ∀ v : ℕ → ℂ,
      ‖quadraticSmallOffDiagonalError M N K J v‖ ≤
        (C * Real.sqrt M * K / J ^ A) * N * quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_pair_error A
  refine ⟨C, hC, ?_⟩
  intro M N K hM J hJ v
  apply quadratic_gcd_remainder_bound N v _ (by positivity)
  intro D hD z hz
  by_cases he : z.1 = z.2
  · rw [ite_eq_left he, norm_zero]
    positivity
  · rw [ite_eq_right he]
    have hz' := (Finset.mem_filter.mp hz).1
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
    have hq : 0 < quadraticPairKernel z.1 z.2 :=
      Nat.pos_of_ne_zero (quadraticPairKernel_squarefree
        (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2).ne_zero
    exact hc M K D _ hM (Finset.mem_Icc.mp hD).1 hq J hJ

noncomputable def quadraticRoughOffDiagonalCore (M N K : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else
    quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K -
      quadraticSmallPairCore M K D (quadraticPairKernel z.1 z.2) J)

theorem quadratic_rough_off_diagonal_error_identity {M : ℕ} (hM : 0 < M)
    (N K : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticRoughOffDiagonal M N K v - quadraticRoughOffDiagonalCore M N K J v =
      quadraticFirstOffDiagonalError M N K v - quadraticSmallOffDiagonalError M N K J v := by
  rw [quadratic_rough_off_diagonal_transform hM]
  unfold quadraticRoughOffDiagonalCore quadraticFirstOffDiagonalError
    quadraticSmallOffDiagonalError quadraticGcdRemainder
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1 = z.2
  · simp only [hz, ite_true, mul_zero, sub_self]
  · simp only [hz, ite_false]
    ring

theorem quadratic_small_off_diagonal_arbitrary_power {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 1 ≤ M → 1 ≤ N →
      (K : ℝ) ≤ ((M : ℝ) * N) ^ 3 → ∀ v : ℕ → ℂ,
      ‖quadraticSmallOffDiagonalError M N K (((M : ℝ) * N) ^ δ) v‖ ≤
        C / (((M : ℝ) * N) ^ P) * quadraticSieveEnergy N v := by
  obtain ⟨A, hA⟩ := quadratic_moment_error_power_choice hδ P
  obtain ⟨C, hC, hc⟩ := quadratic_small_off_diagonal_error A
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hK v
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMN : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le hMR hNR
  have hJ : 1 ≤ ((M : ℝ) * N) ^ δ := Real.one_le_rpow hMN hδ.le
  have hcost : Real.sqrt M * K * N ≤ ((M : ℝ) * N) ^ 5 := by
    calc
      _ ≤ (M : ℝ) * (((M : ℝ) * N) ^ 3) * N := by
        gcongr
        exact Real.sqrt_le_self_iff.mpr (Or.inr hMR)
      _ = ((M : ℝ) * N) ^ 4 := by ring
      _ ≤ ((M : ℝ) * N) ^ 5 := pow_le_pow_right₀ hMN (by omega)
  have he := hA ((M : ℝ) * N) hMN
  have hEn : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (C * Real.sqrt M * K / (((M : ℝ) * N) ^ δ) ^ A) * N *
        quadraticSieveEnergy N v := hc M N K (by omega) _ hJ v
    _ = C * ((Real.sqrt M * K * N) / (((M : ℝ) * N) ^ δ) ^ A) * quadraticSieveEnergy N v := by ring
    _ ≤ C * (((M : ℝ) * N) ^ 5 / (((M : ℝ) * N) ^ δ) ^ A) * quadraticSieveEnergy N v := by gcongr
    _ ≤ C * (1 / (((M : ℝ) * N) ^ P)) * quadraticSieveEnergy N v := by gcongr
    _ = _ := by ring

theorem quadratic_rough_off_diagonal_arbitrary_power {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 1 ≤ M → 1 ≤ N →
      (K : ℝ) ≤ ((M : ℝ) * N) ^ 3 →
      2 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ δ) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ,
      ‖quadraticRoughOffDiagonal M N K v -
        quadraticRoughOffDiagonalCore M N K (((M : ℝ) * N) ^ δ) v‖ ≤
        C / (((M : ℝ) * N) ^ P) * quadraticSieveEnergy N v := by
  obtain ⟨C₁, hC₁, h₁⟩ := quadratic_first_error_arbitrary_power hδ P
  obtain ⟨C₂, hC₂, h₂⟩ := quadratic_small_off_diagonal_arbitrary_power hδ P
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro M N K hM hN hK hcut v
  rw [quadratic_rough_off_diagonal_error_identity (by omega)]
  calc
    _ ≤ ‖quadraticFirstOffDiagonalError M N K v‖ +
        ‖quadraticSmallOffDiagonalError M N K (((M : ℝ) * N) ^ δ) v‖ := norm_sub_le _ _
    _ ≤ C₁ / (((M : ℝ) * N) ^ P) * quadraticSieveEnergy N v +
        C₂ / (((M : ℝ) * N) ^ P) * quadraticSieveEnergy N v :=
      (add_le_add) (h₁ M N K hM hN hcut v) (h₂ M N K hM hN hK v)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughCoreBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_rough_core_bound {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 1 ≤ M → 1 ≤ N →
      (K : ℝ) ≤ ((M : ℝ) * N) ^ 3 →
      2 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ δ) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ,
      quadraticRoughEnergy M N K v ≤
        (3 * M + C / (((M : ℝ) * N) ^ P)) * quadraticSieveEnergy N v +
          ‖quadraticRoughOffDiagonalCore M N K (((M : ℝ) * N) ^ δ) v‖ := by
  obtain ⟨C, hC, hc⟩ := quadratic_rough_off_diagonal_arbitrary_power hδ P
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hK hcut v
  have he := hc M N K hM hN hK hcut v
  have ht := norm_add_le (quadraticRoughOffDiagonal M N K v -
    quadraticRoughOffDiagonalCore M N K (((M : ℝ) * N) ^ δ) v)
    (quadraticRoughOffDiagonalCore M N K (((M : ℝ) * N) ^ δ) v)
  rw [sub_add_cancel] at ht
  have hd := quadratic_rough_energy_off_diagonal M N K v
  nlinarith

theorem quadratic_dyadic_core_bound {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 1 ≤ M → 1 ≤ N → K < M →
      (K : ℝ) ≤ ((M : ℝ) * N) ^ 3 →
      2 * (N : ℝ) ^ 2 * (((M : ℝ) * N) ^ δ) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ,
      (∑ m ∈ (oddSquarefreeRange (2 * M)).filter (M ≤ ·),
        ‖quadraticTransposeSum N v m‖ ^ 2) ≤
        (3 * M + C / (((M : ℝ) * N) ^ P)) * quadraticSieveEnergy N v +
          ‖quadraticRoughOffDiagonalCore M N K (((M : ℝ) * N) ^ δ) v‖ := by
  obtain ⟨C, hC, hc⟩ := quadratic_rough_core_bound hδ P
  exact ⟨C, hC, fun M N K hM hN hKM hK hcut v =>
    (quadratic_rough_dyadic_domination (by omega) hKM v).trans (hc M N K hM hN hK hcut v)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMomentMainComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticSmallPairMain (M D q K : ℕ) : ℂ :=
  ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
    (quadraticSmallScale M b : ℂ) * (((2 * (q * D)).totient : ℂ) / (2 * (q * D) : ℕ)) *
      (∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) * (jacobiSym b q : ℂ)

noncomputable def quadraticPairMainDifference (M D q K : ℕ) : ℂ :=
  quadraticFirstSecondMainKernel M D q K - quadraticSmallPairMain M D q K

theorem quadratic_small_pair_core_main (M D q K : ℕ) (J : ℝ) :
    quadraticSmallPairCore M K D q J = quadraticSmallPairMain M D q K +
      ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
        (jacobiSym b q : ℂ) * quadraticSmallPairCorrection M J (2 * (q * D)) b := by
  unfold quadraticSmallPairCore quadraticSmallPairMain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [quadratic_small_pair_core]
  ring

theorem quadratic_pair_main_difference_sum (M N D K : ℕ) (v : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs N D,
      v z.1 * conj (v z.2) * quadraticPairMainDifference M D (quadraticPairKernel z.1 z.2) K) =
      quadraticTransformedFirstMain M N D K quadraticSieveWeight v -
        quadraticSmallTransformedMain M N D K quadraticSieveWeight v := by
  unfold quadraticPairMainDifference
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp_rw [quadratic_first_second_main_kernel]
    unfold quadraticTransformedFirstMain
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring

theorem quadraticGcdPairs_empty_of_not_squarefree (N D : ℕ) (hD : ¬ Squarefree D) :
    quadraticGcdPairs N D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  have hs := (Finset.mem_product.mp hz).1
  have hsf := (Finset.mem_filter.mp hs).2.2
  apply hD
  rw [← hg]
  exact hsf.squarefree_of_dvd (Nat.gcd_dvd_left z.1 z.2)

noncomputable def quadraticMomentMainDifference (M N K : ℕ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder N v (fun D z => quadraticPairMainDifference M D (quadraticPairKernel z.1 z.2) K)

noncomputable def quadraticMainComparisonCost (ε : ℝ) (N D K : ℕ) (T : ℝ) : ℝ :=
  ((K * D ^ 2 : ℕ) : ℝ) ^ ε * (N : ℝ) ^ ε * (D : ℝ) ^ ε / Real.sqrt K * T

theorem quadratic_moment_main_comparison (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 0 < M → 0 < K →
      ∀ T : ℕ → ℝ, (∀ D ∈ Finset.Icc 1 N, 0 ≤ T D) →
      (∀ D ∈ Finset.Icc 1 N, Squarefree D → Odd D → QuadraticSieveBound (K * D ^ 2) N (T D)) →
      ∀ v : ℕ → ℂ,
      ‖quadraticMomentMainDifference M N K v‖ ≤
        C * Real.sqrt M * (∑ D ∈ Finset.Icc 1 N, quadraticMainComparisonCost ε N D K (T D)) *
          quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_transformed_main_comparison quadraticSieveWeight ε hε
  refine ⟨C, hC, ?_⟩
  intro M N K hM hK T hT hbound v
  have hEn : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp (D : ℕ) (hD : D ∈ Finset.Icc 1 N) :
      ‖∑ z ∈ quadraticGcdPairs N D,
        v z.1 * conj (v z.2) * quadraticPairMainDifference M D (quadraticPairKernel z.1 z.2) K‖ ≤
      C * Real.sqrt M * quadraticMainComparisonCost ε N D K (T D) * quadraticSieveEnergy N v := by
    have hTD := hT D hD
    by_cases hsf : Squarefree D
    · by_cases ho : Odd D
      · rw [quadratic_pair_main_difference_sum]
        convert hc M (by exact_mod_cast hM) N D K hsf ho hK (T D) (hT D hD)
          (hbound D hD hsf ho) v using 1
        unfold quadraticMainComparisonCost
        ring
      · rw [quadraticGcdPairs_empty_of_not_odd N D ho, Finset.sum_empty, norm_zero]
        unfold quadraticMainComparisonCost
        positivity
    · rw [quadraticGcdPairs_empty_of_not_squarefree N D hsf, Finset.sum_empty, norm_zero]
      unfold quadraticMainComparisonCost
      positivity
  unfold quadraticMomentMainDifference quadraticGcdRemainder
  calc
    _ ≤ ∑ D ∈ Finset.Icc 1 N,
        C * Real.sqrt M * quadraticMainComparisonCost ε N D K (T D) * quadraticSieveEnergy N v :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]

theorem quadratic_off_diagonal_main_comparison (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 0 < M → 0 < K →
      ∀ T : ℕ → ℝ, (∀ D ∈ Finset.Icc 1 N, 0 ≤ T D) →
      (∀ D ∈ Finset.Icc 1 N, Squarefree D → Odd D → QuadraticSieveBound (K * D ^ 2) N (T D)) →
      ∀ v : ℕ → ℂ,
      ‖quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else
        quadraticPairMainDifference M D (quadraticPairKernel z.1 z.2) K)‖ ≤
        C * Real.sqrt M * (∑ D ∈ Finset.Icc 1 N, quadraticMainComparisonCost ε N D K (T D)) *
          quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_moment_main_comparison ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro M N K hM hK T hT hbound v
  have hh := quadratic_off_diagonal_of_bound N
    (fun D z => quadraticPairMainDifference M D (quadraticPairKernel z.1 z.2) K)
    (fun w => hc M N K hM hK T hT hbound w) v
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughGcdDescent.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_divisor_coefficient_weight {N D : ℕ}
    (hD : Squarefree D) (ho : Odd D) (v : ℕ → ℂ) :
    (∑ n ∈ oddSquarefreeRange (N / D), (n.divisors.card : ℝ) *
      ‖quadraticDivisibilityCoeff D v n‖ ^ 2) ≤ quadraticDivisorWeight N D v := by
  unfold quadraticDivisorWeight quadraticDivisibilityCoeff
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, ← Finset.sum_filter]
  rw [sum_oddSquarefree_multiples D N hD ho]
  apply Finset.sum_le_sum
  intro n hn
  have hn₀ : n ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2.ne_zero
  have hmul₀ : D * n ≠ 0 := mul_ne_zero hD.ne_zero hn₀
  have hc : (n.divisors.card : ℝ) ≤ (D * n).divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hmul₀ (dvd_mul_left n D))
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem quadratic_rough_gcd_shorter {M N K D : ℕ} {T : ℝ}
    (hD : Squarefree D) (ho : Odd D) (hT : 0 ≤ T)
    (h : QuadraticRoughBound M (N / D) K T) (v : ℕ → ℂ) :
    ‖quadraticRoughGcdMoment M N K D v‖ ≤ T * quadraticDivisorWeight N D v := by
  apply (quadratic_rough_gcd_moment_divisors hD ho v).trans
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 (N / D), T * quadraticSieveEnergy (N / D)
        (fun n => if d ∣ n then quadraticDivisibilityCoeff D v n else 0) :=
      Finset.sum_le_sum (fun d _ => h _)
    _ = T * ∑ d ∈ Finset.Icc 1 (N / D), quadraticSieveEnergy (N / D)
        (fun n => if d ∣ n then quadraticDivisibilityCoeff D v n else 0) :=
      (Finset.mul_sum ..).symm
    _ ≤ T * ∑ n ∈ oddSquarefreeRange (N / D), (n.divisors.card : ℝ) *
        ‖quadraticDivisibilityCoeff D v n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (quadratic_divisibility_partial_energy _ _ _) hT
    _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_divisor_coefficient_weight hD ho v) hT

theorem quadratic_rough_energy_gcd (M N K : ℕ) (v : ℕ → ℂ) :
    (quadraticRoughEnergy M N K v : ℂ) =
      ∑ D ∈ Finset.Icc 1 N, quadraticRoughGcdMoment M N K D v := by
  unfold quadraticRoughEnergy quadraticRoughGcdMoment
  push_cast
  simp_rw [quadraticTranspose_norm_sq_gcd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [quadraticSieveWeight_apply, mul_assoc]

theorem quadratic_rough_gcd_moment_zero {M N K D : ℕ}
    (he : quadraticGcdPairs N D = ∅) (v : ℕ → ℂ) :
    quadraticRoughGcdMoment M N K D v = 0 := by
  simp [quadraticRoughGcdMoment, quadraticGcdKernelSum, he]


theorem quadratic_rough_gcd_descent {M N K D₀ : ℕ} {T : ℝ}
    (hD₀ : 0 < D₀) (hT : 0 ≤ T) (h : QuadraticRoughBound M (N / D₀) K T)
    (v : ℕ → ℂ) :
    quadraticRoughEnergy M N K v ≤
      (∑ D ∈ (Finset.Icc 1 N).filter (fun D => D ≤ D₀),
        ‖quadraticRoughGcdMoment M N K D v‖) + T * quadraticDivisorMoment N v := by
  have hn : quadraticRoughEnergy M N K v ≤
      ∑ D ∈ Finset.Icc 1 N, ‖quadraticRoughGcdMoment M N K D v‖ := by
    have he := congrArg Complex.re (quadratic_rough_energy_gcd M N K v)
    simp only [Complex.ofReal_re, Complex.re_sum] at he
    rw [he]
    exact Finset.sum_le_sum (fun D _ => Complex.re_le_norm _)
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun D => D ≤ D₀) (fun D => ‖quadraticRoughGcdMoment M N K D v‖)
  rw [← hs] at hn
  apply hn.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ D ∈ (Finset.Icc 1 N).filter (fun D => ¬ D ≤ D₀),
        T * quadraticDivisorWeight N D v := by
      apply Finset.sum_le_sum
      intro D hmem
      have hle : D₀ ≤ D := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hmem).2)
      by_cases hsf : Squarefree D
      · by_cases ho : Odd D
        · exact quadratic_rough_gcd_shorter hsf ho hT
            (h.mono_second (Nat.div_le_div_left hle hD₀)) v
        · rw [quadratic_rough_gcd_moment_zero (quadraticGcdPairs_empty_of_not_odd N D ho), norm_zero]
          exact mul_nonneg hT (quadraticDivisorWeight_nonneg N D v)
      · rw [quadratic_rough_gcd_moment_zero (quadraticGcdPairs_empty_of_not_squarefree N D hsf), norm_zero]
        exact mul_nonneg hT (quadraticDivisorWeight_nonneg N D v)
    _ = T * ∑ D ∈ (Finset.Icc 1 N).filter (fun D => ¬ D ≤ D₀), quadraticDivisorWeight N D v :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_divisor_weight_sum N _ v) hT

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondMomentError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_remainder_support_bound (N : ℕ) (v : ℕ → ℂ)
    (E : ℕ → ℕ × ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ D ∈ Finset.Icc 1 N, ∀ z ∈ quadraticGcdPairs N D,
      v z.1 ≠ 0 → v z.2 ≠ 0 → ‖E D z‖ ≤ T) :
    ‖quadraticGcdRemainder N v E‖ ≤ T * N * quadraticSieveEnergy N v := by
  let F (D : ℕ) (z : ℕ × ℕ) := if v z.1 = 0 ∨ v z.2 = 0 then 0 else E D z
  have he : quadraticGcdRemainder N v E = quadraticGcdRemainder N v F := by
    unfold quadraticGcdRemainder
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro z _
    dsimp [F]
    by_cases hz : v z.1 = 0 ∨ v z.2 = 0
    · rw [ite_eq_left hz]
      rcases hz with h | h <;> simp [h]
    · rw [ite_eq_right hz]
  rw [he]
  apply quadratic_gcd_remainder_bound N v F hT
  intro D hD z hz
  dsimp [F]
  split_ifs with h
  · simpa only [norm_zero] using hT
  · exact hE D hD z hz (fun hh => h (Or.inl hh)) (fun hh => h (Or.inr hh))

theorem quadratic_pair_dyadic_kernel {R D : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ quadraticGcdPairs (2 * R) D) (h₁ : R ≤ z.1) (h₂ : R ≤ z.2) :
    ((R : ℝ) / D) ^ 2 ≤ quadraticPairKernel z.1 z.2 ∧
      (quadraticPairKernel z.1 z.2 : ℝ) ≤ 4 * ((R : ℝ) / D) ^ 2 := by
  obtain ⟨hD, _, _⟩ := quadratic_pair_product_bound hz
  obtain ⟨hz', hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
  have hs' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have ht' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  have hp : (D : ℝ) ^ 2 * quadraticPairKernel z.1 z.2 = (z.1 : ℝ) * z.2 := by
    have hh := quadraticPairKernel_factor z.1 z.2
    rw [hg] at hh
    exact_mod_cast hh
  have hlo : (R : ℝ) ^ 2 ≤ (z.1 : ℝ) * z.2 := by
    have hh := Nat.mul_le_mul h₁ h₂
    have hhR : (R : ℝ) * R ≤ (z.1 : ℝ) * z.2 := by exact_mod_cast hh
    nlinarith
  have hhi : (z.1 : ℝ) * z.2 ≤ 4 * (R : ℝ) ^ 2 := by
    have hh := Nat.mul_le_mul hs' ht'
    have hh' : (z.1 : ℝ) * z.2 ≤ (2 * (R : ℝ)) * (2 * R) := by exact_mod_cast hh
    nlinarith
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  constructor
  · rw [div_pow]
    apply (div_le_iff₀ (pow_pos hDR 2)).mpr
    nlinarith
  · rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hDR 2)).mpr
    nlinarith

noncomputable def quadraticSecondMomentError (M R K : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder (2 * R) v (fun D z => if z.1 = z.2 then 0 else
    quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K -
      quadraticFirstSecondKernel M D (quadraticPairKernel z.1 z.2) K ((R : ℝ) / D) J)

theorem quadratic_second_moment_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R K : ℕ, 0 < M → 0 < R → ∀ J : ℝ, 1 ≤ J →
      ∀ v : ℕ → ℂ, (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      ‖quadraticSecondMomentError M R K J v‖ ≤
        C * Real.sqrt M * (R : ℝ) ^ 2 * K / J ^ A * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨C, hC, hc⟩ := quadratic_first_second_kernel_error A
  refine ⟨4 * C, by positivity, ?_⟩
  intro M R K hM hR J hJ v hsupp
  have hh : ‖quadraticSecondMomentError M R K J v‖ ≤
      (C * Real.sqrt M * (2 * R) * K / J ^ A) * (2 * R) * quadraticSieveEnergy (2 * R) v := by
    unfold quadraticSecondMomentError
    have hcast : ((2 * R : ℕ) : ℝ) = 2 * R := by push_cast; rfl
    rw [← hcast]
    apply quadratic_gcd_remainder_support_bound (2 * R) v _ (by positivity)
    intro D hD z hz hv₁ hv₂
    by_cases heq : z.1 = z.2
    · rw [ite_eq_left heq, norm_zero]
      positivity
    · rw [ite_eq_right heq]
      obtain ⟨hz', _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
      have hslo : R ≤ z.1 := by
        by_contra! hn
        exact hv₁ (hsupp z.1 hs hn)
      have htlo : R ≤ z.2 := by
        by_contra! hn
        exact hv₂ (hsupp z.2 ht hn)
      obtain ⟨hqlo, hqhi⟩ := quadratic_pair_dyadic_kernel hz hslo htlo
      have hDpos : 0 < D := (Finset.mem_Icc.mp hD).1
      have hDN : (D : ℝ) ≤ 2 * R := by exact_mod_cast (Finset.mem_Icc.mp hD).2
      have hsf := quadraticPairKernel_squarefree (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2
      have ho := quadraticPairKernel_odd (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1
      have hq : quadraticPairKernel z.1 z.2 ≠ 1 :=
        mt (quadraticPairKernel_eq_one_iff (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2).mp heq
      apply (hc M D _ K hM hsf ho hq ((R : ℝ) / D) J (by positivity) hJ hqlo hqhi).trans
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      gcongr
  convert hh using 1
  ring

theorem quadratic_polynomial_error_power_choice {δ : ℝ} (hδ : 0 < δ) (P Q : ℕ) :
    ∃ A : ℕ, ∀ X : ℝ, 1 ≤ X → X ^ Q / (X ^ δ) ^ A ≤ 1 / X ^ P := by
  obtain ⟨A, hA⟩ := exists_nat_ge (((P : ℝ) + Q) / δ)
  refine ⟨A, ?_⟩
  intro X hX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hexp : (P : ℝ) + Q ≤ δ * A := by
    have hh := (div_le_iff₀ hδ).mp hA
    nlinarith
  have hp : X ^ (P + Q) ≤ (X ^ δ) ^ A := by
    calc
      _ = X ^ ((P : ℝ) + Q) := by rw [← Real.rpow_natCast, Nat.cast_add]
      _ ≤ X ^ (δ * A) := Real.rpow_le_rpow_of_exponent_le hX hexp
      _ = _ := by rw [Real.rpow_mul hX₀.le, Real.rpow_natCast]
  calc
    _ ≤ X ^ Q / X ^ (P + Q) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hX₀ _) hp
    _ = _ := by rw [pow_add]; field_simp

theorem quadratic_second_moment_arbitrary_power {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R K : ℕ, 1 ≤ M → 1 ≤ R →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 → ∀ J : ℝ, ((M : ℝ) * R) ^ δ ≤ J → ∀ v : ℕ → ℂ,
      (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      ‖quadraticSecondMomentError M R K J v‖ ≤
        C / (((M : ℝ) * R) ^ P) * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨A, hA⟩ := quadratic_polynomial_error_power_choice hδ P 6
  obtain ⟨C, hC, hc⟩ := quadratic_second_moment_error A
  refine ⟨C, hC, ?_⟩
  intro M R K hM hR hK J hJlower v hsupp
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hMRR : 1 ≤ (M : ℝ) * R := one_le_mul_of_one_le_of_one_le hMR hRR
  have hJbase : 1 ≤ ((M : ℝ) * R) ^ δ := Real.one_le_rpow hMRR hδ.le
  have hJ : 1 ≤ J := hJbase.trans hJlower
  have hcost : Real.sqrt M * (R : ℝ) ^ 2 * K ≤ ((M : ℝ) * R) ^ 6 := by
    calc
      _ ≤ (M : ℝ) ^ 2 * (R : ℝ) ^ 2 * (((M : ℝ) * R) ^ 3) := by
        gcongr
        exact (Real.sqrt_le_self_iff.mpr (Or.inr hMR)).trans (by nlinarith)
      _ = ((M : ℝ) * R) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hMRR (by omega)
  have hp := hA ((M : ℝ) * R) hMRR
  have hEn : 0 ≤ quadraticSieveEnergy (2 * R) v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ C * Real.sqrt M * (R : ℝ) ^ 2 * K / J ^ A *
        quadraticSieveEnergy (2 * R) v := hc M R K (by omega) (by omega) J hJ v hsupp
    _ ≤ C * Real.sqrt M * (R : ℝ) ^ 2 * K / (((M : ℝ) * R) ^ δ) ^ A *
        quadraticSieveEnergy (2 * R) v := by gcongr
    _ = C * (Real.sqrt M * (R : ℝ) ^ 2 * K / (((M : ℝ) * R) ^ δ) ^ A) *
        quadraticSieveEnergy (2 * R) v := by ring
    _ ≤ C * (((M : ℝ) * R) ^ 6 / (((M : ℝ) * R) ^ δ) ^ A) * quadraticSieveEnergy (2 * R) v := by gcongr
    _ ≤ C * (1 / (((M : ℝ) * R) ^ P)) * quadraticSieveEnergy (2 * R) v := by gcongr
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughSecondAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticMomentCorrections (M R K : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder (2 * R) v (fun D z => if z.1 = z.2 then 0 else
    quadraticFirstSecondCorrections M D (quadraticPairKernel z.1 z.2) K ((R : ℝ) / D) J -
      ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
        (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
          quadraticSmallPairCorrection M J (2 * (quadraticPairKernel z.1 z.2 * D)) b)

noncomputable def quadraticOffDiagonalMain (M N K : ℕ) (v : ℕ → ℂ) : ℂ :=
  quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else
    quadraticPairMainDifference M D (quadraticPairKernel z.1 z.2) K)

theorem quadratic_rough_second_decomposition (M R K : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticRoughOffDiagonalCore M (2 * R) K J v =
      quadraticOffDiagonalMain M (2 * R) K v + quadraticMomentCorrections M R K J v +
        quadraticSecondMomentError M R K J v := by
  unfold quadraticRoughOffDiagonalCore quadraticOffDiagonalMain quadraticMomentCorrections
    quadraticSecondMomentError quadraticGcdRemainder
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1 = z.2
  · simp only [hz, ite_true, mul_zero, add_zero]
  · simp only [hz, ite_false]
    rw [quadratic_small_pair_core_main, quadratic_first_second_kernel_split]
    unfold quadraticPairMainDifference
    ring

theorem quadratic_rough_second_bound {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R K : ℕ, 1 ≤ M → 1 ≤ R →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 →
      2 * (2 * (R : ℝ)) ^ 2 * (((M : ℝ) * (2 * R)) ^ δ) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ, (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      quadraticRoughEnergy M (2 * R) K v ≤
        (3 * M + C / (((M : ℝ) * R) ^ P)) * quadraticSieveEnergy (2 * R) v +
          ‖quadraticOffDiagonalMain M (2 * R) K v‖ +
          ‖quadraticMomentCorrections M R K (((M : ℝ) * (2 * R)) ^ δ) v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := quadratic_rough_core_bound hδ P
  obtain ⟨C₂, hC₂, h₂⟩ := quadratic_second_moment_arbitrary_power hδ P
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro M R K hM hR hK hcut v hsupp
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hprod : (0 : ℝ) < (M : ℝ) * R := by positivity
  have hbase : (M : ℝ) * R ≤ (M : ℝ) * (2 * R) := by nlinarith [hprod]
  have hpow : ((M : ℝ) * R) ^ P ≤ ((M : ℝ) * (2 * R)) ^ P :=
    pow_le_pow_left₀ hprod.le hbase P
  have hK' : (K : ℝ) ≤ ((M : ℝ) * (2 * R)) ^ 3 :=
    hK.trans (pow_le_pow_left₀ hprod.le hbase 3)
  have hcut' : 2 * (((2 * R : ℕ) : ℝ)) ^ 2 * (((M : ℝ) * (2 * R : ℕ)) ^ δ) ≤
      (M : ℝ) * ((K : ℝ) + 1) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcut
  have hf := h₁ M (2 * R) K hM (by omega) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hK') hcut' v
  have hj : ((M : ℝ) * R) ^ δ ≤ ((M : ℝ) * (2 * R)) ^ δ :=
    Real.rpow_le_rpow hprod.le hbase hδ.le
  have hs := h₂ M R K hM hR hK _ hj v hsupp
  have hn : ‖quadraticRoughOffDiagonalCore M (2 * R) K (((M : ℝ) * (2 * R)) ^ δ) v‖ ≤
      ‖quadraticOffDiagonalMain M (2 * R) K v‖ +
      ‖quadraticMomentCorrections M R K (((M : ℝ) * (2 * R)) ^ δ) v‖ +
      ‖quadraticSecondMomentError M R K (((M : ℝ) * (2 * R)) ^ δ) v‖ := by
    rw [quadratic_rough_second_decomposition]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have he : 0 ≤ quadraticSieveEnergy (2 * R) v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdiv : C₁ / (((M : ℝ) * (2 * R)) ^ P) ≤ C₁ / (((M : ℝ) * R) ^ P) :=
    div_le_div_of_nonneg_left hC₁.le (pow_pos hprod P) hpow
  have hc := mul_le_mul_of_nonneg_right hdiv he
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hf
  have hsum : (C₁ + C₂) / (((M : ℝ) * R) ^ P) =
      C₁ / (((M : ℝ) * R) ^ P) + C₂ / (((M : ℝ) * R) ^ P) := by ring
  rw [hsum]
  nlinarith

theorem quadratic_rough_main_correction_bound {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (P : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ M R K : ℕ, 1 ≤ M → 1 ≤ R → 0 < K →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 →
      2 * (2 * (R : ℝ)) ^ 2 * (((M : ℝ) * (2 * R)) ^ δ) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ T : ℕ → ℝ, (∀ D ∈ Finset.Icc 1 (2 * R), 0 ≤ T D) →
      (∀ D ∈ Finset.Icc 1 (2 * R), Squarefree D → Odd D →
        QuadraticSieveBound (K * D ^ 2) (2 * R) (T D)) →
      ∀ v : ℕ → ℂ, (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      quadraticRoughEnergy M (2 * R) K v ≤
        (3 * M + C₁ / (((M : ℝ) * R) ^ P) + C₂ * Real.sqrt M *
          (∑ D ∈ Finset.Icc 1 (2 * R), quadraticMainComparisonCost ε (2 * R) D K (T D))) *
            quadraticSieveEnergy (2 * R) v +
          ‖quadraticMomentCorrections M R K (((M : ℝ) * (2 * R)) ^ δ) v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := quadratic_rough_second_bound hδ P
  obtain ⟨C₂, hC₂, h₂⟩ := quadratic_off_diagonal_main_comparison ε hε
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro M R K hM hR hK hK' hcut T hT hbound v hsupp
  have hf := h₁ M R K hM hR hK' hcut v hsupp
  have hm := h₂ M (2 * R) K (by omega) hK T hT hbound v
  change ‖quadraticOffDiagonalMain M (2 * R) K v‖ ≤ _ at hm
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallGcdTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_rough_gcd_pair_sum (M N K D : ℕ) (v : ℕ → ℂ) :
    quadraticRoughGcdMoment M N K D v =
      ∑ z ∈ quadraticGcdPairs N D, v z.1 * conj (v z.2) *
        ∑ m ∈ quadraticRoughKernelRange (3 * M) K,
          quadraticSieveWeight ((m : ℝ) / M) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ) := by
  unfold quadraticRoughGcdMoment quadraticGcdKernelSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro m _
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have hj := congrArg (fun x : ℤ => (x : ℂ))
    (jacobi_pair_kernel (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2 (m : ℤ))
  rw [hg] at hj
  push_cast at hj
  calc
    _ = (v z.1 * conj (v z.2)) * quadraticSieveWeight ((m : ℝ) / M) *
        ((jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ)) := by
      rw [hj]
      split_ifs <;> ring
    _ = _ := by ring

theorem quadratic_rough_gcd_transform {M : ℕ} (hM : 0 < M)
    (N K D : ℕ) (v : ℕ → ℂ) :
    quadraticRoughGcdMoment M N K D v =
      ∑ z ∈ quadraticGcdPairs N D, v z.1 * conj (v z.2) *
        (quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
          quadraticSmallPairSum M K D (quadraticPairKernel z.1 z.2)) := by
  rw [quadratic_rough_gcd_pair_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [quadratic_rough_pair_transform hM K hz]

theorem quadratic_small_gcd_ne_diagonal {R D : ℕ} (hDR : D < R)
    (v : ℕ → ℂ) (hsupp : ∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0)
    {z : ℕ × ℕ} (hz : z ∈ quadraticGcdPairs (2 * R) D) (hv : v z.1 ≠ 0) :
    z.1 ≠ z.2 := by
  intro heq
  have hg := (Finset.mem_filter.mp hz).2
  rw [heq, Nat.gcd_self] at hg
  have hs := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  apply hv
  apply hsupp z.1 hs
  omega

noncomputable def quadraticGcdMomentCorrections (M R K D : ℕ) (J : ℝ)
    (v : ℕ → ℂ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (v z.2) *
    (quadraticFirstSecondCorrections M D (quadraticPairKernel z.1 z.2) K ((R : ℝ) / D) J -
      ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
        (jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
          quadraticSmallPairCorrection M J (2 * (quadraticPairKernel z.1 z.2 * D)) b)

noncomputable def quadraticGcdMomentError (M R K D : ℕ) (J : ℝ) (v : ℕ → ℂ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (v z.2) *
    ((quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
      quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K) +
     (quadraticFirstKernelFinite M D (quadraticPairKernel z.1 z.2) K -
      quadraticFirstSecondKernel M D (quadraticPairKernel z.1 z.2) K ((R : ℝ) / D) J) -
     (quadraticSmallPairSum M K D (quadraticPairKernel z.1 z.2) -
      quadraticSmallPairCore M K D (quadraticPairKernel z.1 z.2) J))

theorem quadratic_small_gcd_moment_decomposition {M : ℕ} (hM : 0 < M)
    (R K D : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticRoughGcdMoment M (2 * R) K D v =
      (quadraticTransformedFirstMain M (2 * R) D K quadraticSieveWeight v -
        quadraticSmallTransformedMain M (2 * R) D K quadraticSieveWeight v) +
      quadraticGcdMomentCorrections M R K D J v + quadraticGcdMomentError M R K D J v := by
  rw [quadratic_rough_gcd_transform hM,
    ← quadratic_pair_main_difference_sum]
  unfold quadraticGcdMomentCorrections quadraticGcdMomentError
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [quadratic_first_second_kernel_split, quadratic_small_pair_core_main]
  unfold quadraticPairMainDifference
  ring

end Ostmann

end OAI

end
