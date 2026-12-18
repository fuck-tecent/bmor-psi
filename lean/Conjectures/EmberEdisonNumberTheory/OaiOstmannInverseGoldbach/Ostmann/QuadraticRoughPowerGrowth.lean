import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallGcdAssembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFirstCorrectionIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallTotalIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallGcdTransform
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRowNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticOriginalCutoffGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdMainGrowth

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstTotalGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_first_total_growth {ξ ε δ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M R D K : ℕ, 0 < M → 0 < R → Squarefree D → Odd D → D ≤ R → 0 < K →
      ∀ J : ℝ, 1 ≤ J → ∀ v : ℕ → ℂ, (∀ n < R, v n = 0) →
        ‖∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (v z.2) *
          quadraticFirstSecondCorrections M D (quadraticPairKernel z.1 z.2) K ((R : ℝ) / D) J‖ ≤
        A * (2 * D : ℝ) * quadraticCorrectionScalar 1 ε ξ M J (quadraticGcdBlockSize R D)
          ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J) *
            (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v := by
  classical
  have ha (a : quadraticPoissonSigns) := quadratic_gcd_second_growth h hξ hξ' hε hδ
    quadraticSieveWeight (a : ℤ) (quadraticPoissonSigns_abs a.property)
  choose A hA hbound using ha
  let C := 1 + ∑ a : quadraticPoissonSigns, A a
  have hC : 0 < C := by
    have := Finset.sum_nonneg (fun a (_ : a ∈ (Finset.univ : Finset quadraticPoissonSigns)) => (hA a).le)
    change 0 < 1 + (∑ a : quadraticPoissonSigns, A a)
    linarith only [this]
  refine ⟨C, hC, ?_⟩
  intro M R D K hM hR hD ho hDR hK J hJ v hv
  let T := quadraticCorrectionScalar 1 ε ξ M J (quadraticGcdBlockSize R D)
    ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J) *
      (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (mul_nonneg
      (quadraticCorrectionScalar_nonneg zero_le_one (by positivity) (by linarith) _ _ _ _)
      (Real.rpow_nonneg (by positivity) _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [quadratic_first_correction_identity]
  calc
    _ ≤ ∑ e ∈ (2 * D).divisors, ∑ a : quadraticPoissonSigns,
        ‖quadraticGcdSecondTotal quadraticSieveWeight (a : ℤ)
          (quadraticPoissonSigns_abs a.property) M ((R : ℝ) / D) J R D e K ((e : ℤ) * a) v v‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro e _
      rw [norm_mul]
      have he : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
        (by simpa only [one_mul] using norm_sum_le (Finset.univ : Finset quadraticPoissonSigns) _)
    _ ≤ ∑ e ∈ (2 * D).divisors, ∑ a : quadraticPoissonSigns, A a * T := by
      apply Finset.sum_le_sum
      intro e he
      apply Finset.sum_le_sum
      intro a _
      simpa only [T, mul_assoc] using hbound a M J (by exact_mod_cast hM) hJ
        R D e K hR hD ho hDR (Nat.pos_of_mem_divisors he) hK ((e : ℤ) * a) v hv
    _ = ((2 * D).divisors.card : ℝ) * ((∑ a : quadraticPoissonSigns, A a) * T) := by
      simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (2 * D : ℝ) * (C * T) := by
      apply mul_le_mul
      · exact_mod_cast Nat.card_divisors_le_self (2 * D)
      · apply mul_le_mul_of_nonneg_right _ hT
        change (∑ a : quadraticPoissonSigns, A a) ≤ 1 + (∑ a : quadraticPoissonSigns, A a)
        linarith
      · exact mul_nonneg (Finset.sum_nonneg fun a _ => (hA a).le) hT
      · positivity
    _ = _ := by dsimp [T]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdCorrectionAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_corrections_identity (M R K D : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticGcdMomentCorrections M R K D J v =
      (∑ e ∈ (2 * D).divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ a : quadraticPoissonSigns,
          quadraticGcdSecondTotal quadraticSieveWeight (a : ℤ)
            (quadraticPoissonSigns_abs a.property) M ((R : ℝ) / D) J R D e K ((e : ℤ) * a) v v) -
        quadraticGcdSmallTotal M J R D K v v := by
  unfold quadraticGcdMomentCorrections quadraticGcdSmallTotal
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [quadratic_first_correction_identity]

theorem quadratic_gcd_corrections_norm (M R K D : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    ‖quadraticGcdMomentCorrections M R K D J v‖ ≤
      (∑ e ∈ (2 * D).divisors, ∑ a : quadraticPoissonSigns,
        ‖quadraticGcdSecondTotal quadraticSieveWeight (a : ℤ)
          (quadraticPoissonSigns_abs a.property) M ((R : ℝ) / D) J R D e K ((e : ℤ) * a) v v‖) +
        ‖quadraticGcdSmallTotal M J R D K v v‖ := by
  rw [quadratic_gcd_corrections_identity]
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (le_refl _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [norm_mul]
  have he : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (by simpa only [one_mul] using norm_sum_le (Finset.univ : Finset quadraticPoissonSigns) _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallTotalGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_small_total_growth {ξ ε δ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M J : ℝ, 0 < M → 1 ≤ J →
      ∀ R D K : ℕ, 0 < R → Squarefree D → Odd D → 0 < K → ∀ v : ℕ → ℂ,
        ‖quadraticGcdSmallTotal M J R D K v v‖ ≤
          A * (2 * D : ℝ) * quadraticSmallCorrectionScalar 1 ε ξ M J (2 * D)
            (quadraticGcdBlockSize R D) ((2 * quadraticGcdBlockSize R D) ^ 2) K
              (quadraticSecondWindow J) * (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨A₀, hA₀, hc⟩ := quadratic_small_combination_growth
  obtain ⟨C, hC, hmat⟩ := quadratic_growth_cutoff_bounds h hε
  obtain ⟨A₁, hA₁, hmom⟩ := quadratic_gcd_block_divisor_moment δ hδ
  refine ⟨A₀ * C * A₁, by positivity, ?_⟩
  intro M J hM hJ R D K hR hD ho hK v
  have hD₀ : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  let N := quadraticGcdBlockSize R D
  let v' := quadraticGcdBlockCoeff R D v
  have hN : 0 < N := quadraticGcdBlockSize_pos hR hD₀
  have hQ : 1 ≤ (2 * N) ^ 2 := by nlinarith
  let S := quadraticSmallCorrectionScalar C ε ξ M J (2 * D) N ((2 * N) ^ 2) K (quadraticSecondWindow J)
  have hS : 0 ≤ S := quadraticSmallCorrectionScalar_nonneg hC.le hM.le (by linarith) _ _ _ _ _
  let T := A₀ * S * (A₁ * (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v)
  have hv : 0 ≤ quadraticSieveEnergy (2 * R) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (mul_nonneg hA₀.le hS)
      (mul_nonneg (mul_nonneg hA₁.le (Real.rpow_nonneg (by positivity) _)) hv)
  rw [quadratic_gcd_small_total_split hM J hD ho]
  calc
    _ ≤ ∑ e ∈ (2 * D).divisors, T := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro e he
      have he₀ := Nat.pos_of_mem_divisors he
      have heD := Nat.le_of_dvd (by omega : 0 < 2 * D) (Nat.dvd_of_mem_divisors he)
      have hb := hc C ε ξ M J hC.le hε.le hξ hξ' e N ((2 * N) ^ 2) K (quadraticSecondWindow J)
        hM he₀ hN hQ hK hJ (fun _ b => D.Coprime b) v'
        (fun B hB _ => hmat (2 * B) (2 * N) (by omega) (by omega))
      apply hb.trans
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hA₀.le
        exact quadraticSmallCorrectionScalar_mono hC.le (by linarith) heD
      · exact hmom R D hD ho v
      · exact Finset.sum_nonneg (fun _ _ => by positivity)
      · exact mul_nonneg hA₀.le hS
    _ = ((2 * D).divisors.card : ℝ) * T := by simp
    _ ≤ (2 * D : ℝ) * T := by
      apply mul_le_mul_of_nonneg_right _ hT
      exact_mod_cast Nat.card_divisors_le_self (2 * D)
    _ = _ := by
      dsimp only [T, S, N]
      rw [quadraticSmallCorrectionScalar_scale]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdCorrectionsGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_corrections_first_small (M R D K : ℕ) (J : ℝ) (v : ℕ → ℂ) :
    quadraticGcdMomentCorrections M R K D J v =
      (∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (v z.2) *
        quadraticFirstSecondCorrections M D (quadraticPairKernel z.1 z.2) K ((R : ℝ) / D) J) -
      quadraticGcdSmallTotal M J R D K v v := by
  unfold quadraticGcdMomentCorrections quadraticGcdSmallTotal
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem quadratic_gcd_corrections_growth {ξ ε δ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M R D K : ℕ, 0 < M → 0 < R → Squarefree D → Odd D → D ≤ R → 0 < K →
      ∀ J : ℝ, 1 ≤ J → ∀ v : ℕ → ℂ, (∀ n < R, v n = 0) →
        ‖quadraticGcdMomentCorrections M R K D J v‖ ≤
          A * (2 * D : ℝ) *
            (quadraticCorrectionScalar 1 ε ξ M J (quadraticGcdBlockSize R D)
                ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J) +
              quadraticSmallCorrectionScalar 1 ε ξ M J (2 * D) (quadraticGcdBlockSize R D)
                ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J)) *
                  (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨A₁, hA₁, hf⟩ := quadratic_first_total_growth h hξ hξ' hε hδ
  obtain ⟨A₂, hA₂, hs⟩ := quadratic_small_total_growth h hξ hξ' hε hδ
  refine ⟨A₁ + A₂, by positivity, ?_⟩
  intro M R D K hM hR hD ho hDR hK J hJ v hv
  have hfirst := hf M R D K hM hR hD ho hDR hK J hJ v hv
  have hsmall := hs M J (by exact_mod_cast hM) hJ R D K hR hD ho hK v
  let F := quadraticCorrectionScalar 1 ε ξ M J (quadraticGcdBlockSize R D)
    ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J)
  let S := quadraticSmallCorrectionScalar 1 ε ξ M J (2 * D) (quadraticGcdBlockSize R D)
    ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J)
  let P := (2 * D : ℝ) * (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v
  have hF : 0 ≤ F := quadraticCorrectionScalar_nonneg zero_le_one (by positivity) (by linarith) _ _ _ _
  have hS : 0 ≤ S := quadraticSmallCorrectionScalar_nonneg zero_le_one (by positivity) (by linarith) _ _ _ _ _
  have hP : 0 ≤ P := by
    dsimp [P]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [quadratic_gcd_corrections_first_small]
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ A₁ * F * P + A₂ * S * P := by
      apply add_le_add
      · convert hfirst using 1; dsimp [F, P]; ring
      · convert hsmall using 1; dsimp [S, P]; ring
    _ ≤ (A₁ + A₂) * (F + S) * P := by
      nlinarith only [mul_nonneg (mul_nonneg hA₁.le hS) hP,
        mul_nonneg (mul_nonneg hA₂.le hF) hP]
    _ = _ := by dsimp [F, S, P]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticCorrectionLogFactor (ε : ℝ) (N Q K L : ℕ) : ℝ :=
  (2 * L + 1) * ((Nat.log 2 K + 1 : ℕ) : ℝ) * ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
    ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * (4 * (K : ℝ) * N) ^ ε

theorem quadraticCorrectionLogFactor_nonneg (ε : ℝ) (N Q K L : ℕ) :
    0 ≤ quadraticCorrectionLogFactor ε N Q K L := by
  unfold quadraticCorrectionLogFactor
  positivity

theorem quadratic_correction_scalar_sum {M J ε ξ : ℝ} (hM : 0 ≤ M) (hJ : 1 ≤ J)
    {R D N Q K L : ℕ} (hD : 1 ≤ D) (hNR : N ≤ R) :
    (2 * D : ℝ) * (quadraticCorrectionScalar 1 ε ξ M J N Q K L +
      quadraticSmallCorrectionScalar 1 ε ξ M J (2 * D) N Q K L) ≤
      34 * (D : ℝ) ^ 2 * J * quadraticCorrectionLogFactor ε N Q K L *
        (M + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) := by
  let x := Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)
  let d := (D : ℝ) * J
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hjd : J ≤ d := by
    dsimp [d]
    nlinarith [show (1 : ℝ) ≤ D by exact_mod_cast hD]
  have hnr : (N : ℝ) ≤ R := by exact_mod_cast hNR
  have h₁ := mul_le_mul_of_nonneg_right hjd hM
  have h₂ := mul_le_mul_of_nonneg_right (show J + 1 ≤ 2 * d by linarith) hx
  have h₃ := mul_le_mul_of_nonneg_left hnr (show 0 ≤ 16 * d by positivity)
  have hs : J * (M + x) + (x + 16 * d * N) ≤ 17 * d * (M + R + x) := by
    nlinarith only [h₁, h₂, h₃, mul_nonneg hd hM,
      mul_nonneg hd (Nat.cast_nonneg R), mul_nonneg hd hx]
  have hG := quadraticCorrectionLogFactor_nonneg ε N Q K L
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg (show (0 : ℝ) ≤ 2 * D by positivity) hG)
  convert hh using 1 <;>
    dsimp [quadraticCorrectionScalar, quadraticSmallCorrectionScalar, quadraticCorrectionLogFactor, d, x] <;>
    push_cast <;> ring

theorem quadratic_second_window_upper {J : ℝ} (hJ : 1 ≤ J) :
    (quadraticSecondWindow J : ℝ) ≤ 17 * J ^ 2 ∧
      2 * (quadraticSecondWindow J : ℝ) + 1 ≤ 35 * J ^ 2 := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 16 * J ^ 2 by positivity)
  change (quadraticSecondWindow J : ℝ) < 16 * J ^ 2 + 1 at hc
  have hj : 1 ≤ J ^ 2 := by nlinarith
  constructor <;> nlinarith

theorem quadratic_correction_logfactor_bound {ε η J : ℝ} (hη : 0 < η) (hJ : 1 ≤ J)
    {N R K : ℕ} (hN : 0 < N) (hNR : N ≤ R) (hK : 0 < K) :
    quadraticCorrectionLogFactor ε N ((2 * N) ^ 2) K (quadraticSecondWindow J) ≤
      70 * (1 + (η * Real.log 2)⁻¹) ^ 4 * J ^ 2 *
        (K : ℝ) ^ η * ((2 * (R : ℝ)) ^ 2) ^ η * ((2 * (R : ℝ)) ^ η) ^ 2 *
          (4 * (K : ℝ) * N) ^ ε := by
  let A := 1 + (η * Real.log 2)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcountK := quadratic_dyadic_count_bound η hη K hK
  have hcountQ := quadratic_dyadic_count_bound η hη ((2 * N) ^ 2) (by nlinarith)
  have hcountN := quadratic_dyadic_count_bound η hη (2 * N) (by omega)
  have hNreal : (N : ℝ) ≤ R := by exact_mod_cast hNR
  have hpowN : (2 * (N : ℝ)) ^ η ≤ (2 * (R : ℝ)) ^ η :=
    Real.rpow_le_rpow (by positivity) (by linarith) hη.le
  have hpowQ : ((2 * (N : ℝ)) ^ 2) ^ η ≤ ((2 * (R : ℝ)) ^ 2) ^ η := by
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    nlinarith [sq_nonneg ((R : ℝ) - N)]
  have hlogN : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ A * (2 * (R : ℝ)) ^ η := by
    apply hcountN.trans
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hpowN hA
  have hlogQ : ((Nat.log 2 ((2 * N) ^ 2) + 2 : ℕ) : ℝ) ≤
      2 * A * ((2 * (R : ℝ)) ^ 2) ^ η := by
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hcountQ
    have hh := hcountQ.trans (mul_le_mul_of_nonneg_left hpowQ hA)
    have hbase : 1 ≤ ((Nat.log 2 ((2 * N) ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    push_cast at hbase hh ⊢
    nlinarith
  have hwin := (quadratic_second_window_upper hJ).2
  unfold quadraticCorrectionLogFactor
  calc
    _ ≤ (35 * J ^ 2) * (A * (K : ℝ) ^ η) *
        (2 * A * ((2 * (R : ℝ)) ^ 2) ^ η) * (A * (2 * (R : ℝ)) ^ η) ^ 2 *
          (4 * (K : ℝ) * N) ^ ε := by gcongr
    _ = _ := by dsimp [A]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionPowerCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_original_power_cost {η X R N K : ℝ} (hη : 0 ≤ η) (hX : 1 ≤ X)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hK : 0 ≤ K) (hRX : R ≤ X) (hNR : N ≤ R) (hKX : K ≤ X ^ 3) :
    (X ^ η) ^ 3 * K ^ η * ((2 * R) ^ 2) ^ η * ((2 * R) ^ η) ^ 2 *
      (4 * K * N) ^ η * (2 * R) ^ η ≤ 4 ^ (9 * η) * X ^ (36 * η) := by
  let Y := 4 * X ^ 4
  have hX₀ : 0 ≤ X := by linarith
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hX₁₄ : X ≤ X ^ 4 := by simpa using pow_le_pow_right₀ hX (by norm_num : 1 ≤ (4 : ℕ))
  have hX₂₄ : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hX₃₄ : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hXY : X ≤ Y := by dsimp [Y]; nlinarith [pow_nonneg hX₀ 4]
  have hKY : K ≤ Y := by dsimp [Y]; nlinarith [pow_nonneg hX₀ 4]
  have hRY : 2 * R ≤ Y := by dsimp [Y]; nlinarith [pow_nonneg hX₀ 4]
  have hR₂Y : (2 * R) ^ 2 ≤ Y := by
    have hs : R ^ 2 ≤ X ^ 2 := by gcongr
    dsimp [Y]
    nlinarith
  have hKNY : 4 * K * N ≤ Y := by
    calc
      _ ≤ 4 * X ^ 3 * X := by gcongr; exact hNR.trans hRX
      _ = Y := by dsimp [Y]; ring
  have hpX := Real.rpow_le_rpow hX₀ hXY hη
  have hpK := Real.rpow_le_rpow hK hKY hη
  have hpR := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * R) hRY hη
  have hpR₂ := Real.rpow_le_rpow (sq_nonneg (2 * R)) hR₂Y hη
  have hpKN := Real.rpow_le_rpow (by positivity : 0 ≤ 4 * K * N) hKNY hη
  calc
    _ ≤ (Y ^ η) ^ 3 * Y ^ η * Y ^ η * (Y ^ η) ^ 2 * Y ^ η * Y ^ η := by gcongr
    _ = (Y ^ η) ^ 9 := by ring
    _ = Y ^ (η * 9) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY]
      norm_num
    _ = 4 ^ (9 * η) * X ^ (36 * η) := by
      dsimp [Y]
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hX₀ 4)]
      congr 1
      · congr 1; ring
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀]
        congr 1
        ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdCorrectionPowerSaving.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_gcd_corrections_power_bound {ξ η : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R D K : ℕ, 0 < M → 0 < R → Squarefree D → Odd D → D ≤ R → 0 < K →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 → ∀ v : ℕ → ℂ, (∀ n < R, v n = 0) →
        ‖quadraticGcdMomentCorrections M R K D (((M : ℝ) * R) ^ η) v‖ ≤
          C * (D : ℝ) ^ 2 * ((M : ℝ) * R) ^ (36 * η) *
            ((M : ℝ) + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨A, hA, hc⟩ := quadratic_gcd_corrections_growth h hξ hξ' hη hη
  let B := 1 + (η * Real.log 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  let C := 2380 * A * B ^ 4 * 4 ^ (9 * η)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M R D K hM hR hD ho hDR hK hKX v hv
  let X := (M : ℝ) * R
  let J := X ^ η
  let N := quadraticGcdBlockSize R D
  let Q := (2 * N) ^ 2
  let L := quadraticSecondWindow J
  let V := (M : ℝ) + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)
  let E := quadraticSieveEnergy (2 * R) v
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hM₁ hR₁
  have hJ : 1 ≤ J := Real.one_le_rpow hX hη.le
  have hN : 0 < N := quadraticGcdBlockSize_pos hR (Nat.pos_of_ne_zero hD.ne_zero)
  have hNR : N ≤ R := quadraticGcdBlockSize_le (Nat.pos_of_ne_zero hD.ne_zero)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := hc M R D K hM hR hD ho hDR hK J hJ v hv
  have hscalar := quadratic_correction_scalar_sum (ε := η) (ξ := ξ)
    (show (0 : ℝ) ≤ M by positivity) hJ (show 1 ≤ D from Nat.pos_of_ne_zero hD.ne_zero) hNR
    (Q := Q) (K := K) (L := L)
  have hlog := quadratic_correction_logfactor_bound (ε := η) hη hJ hN hNR hK
  have hRX : (R : ℝ) ≤ X := by dsimp [X]; nlinarith
  have hpow := quadratic_original_power_cost hη.le hX (Nat.cast_nonneg R)
    (Nat.cast_nonneg N) (Nat.cast_nonneg K) hRX (by exact_mod_cast hNR) hKX
  calc
    _ ≤ A * (2 * D : ℝ) *
        (quadraticCorrectionScalar 1 η ξ M J N Q K L +
          quadraticSmallCorrectionScalar 1 η ξ M J (2 * D) N Q K L) * (2 * (R : ℝ)) ^ η * E := hb
    _ = A * ((2 * D : ℝ) *
        (quadraticCorrectionScalar 1 η ξ M J N Q K L +
          quadraticSmallCorrectionScalar 1 η ξ M J (2 * D) N Q K L)) * (2 * (R : ℝ)) ^ η * E := by ring
    _ ≤ A * (34 * (D : ℝ) ^ 2 * J * quadraticCorrectionLogFactor η N Q K L * V) *
        (2 * (R : ℝ)) ^ η * E := by gcongr
    _ ≤ A * (34 * (D : ℝ) ^ 2 * J *
        (70 * B ^ 4 * J ^ 2 * (K : ℝ) ^ η * ((2 * (R : ℝ)) ^ 2) ^ η *
          ((2 * (R : ℝ)) ^ η) ^ 2 * (4 * (K : ℝ) * N) ^ η) * V) *
        (2 * (R : ℝ)) ^ η * E := by gcongr
    _ = (2380 * A * B ^ 4 * (D : ℝ) ^ 2) *
        (J ^ 3 * (K : ℝ) ^ η * ((2 * (R : ℝ)) ^ 2) ^ η * ((2 * (R : ℝ)) ^ η) ^ 2 *
          (4 * (K : ℝ) * N) ^ η * (2 * (R : ℝ)) ^ η) * V * E := by ring
    _ ≤ (2380 * A * B ^ 4 * (D : ℝ) ^ 2) * (4 ^ (9 * η) * X ^ (36 * η)) * V * E := by gcongr
    _ = _ := by dsimp [C, X, V, E]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMainPowerCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_main_power_cost {η X R D K : ℝ} (hη : 0 ≤ η) (hX : 1 ≤ X)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hRX : R ≤ X) (hDR : D ≤ R) (hKX : K ≤ X ^ 3) :
    (K * D ^ 2 * (2 * R)) ^ (2 * η) * D ^ η ≤ 2 ^ (3 * η) * X ^ (36 * η) := by
  have hX₀ : 0 ≤ X := by linarith
  let Y := 2 * X ^ 6
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hb : K * D ^ 2 * (2 * R) ≤ Y := by
    calc
      _ ≤ X ^ 3 * X ^ 2 * (2 * X) := by gcongr; exact hDR.trans hRX
      _ = Y := by dsimp [Y]; ring
  have hDY : D ≤ Y := by
    have hh : X ≤ X ^ 6 := by simpa using pow_le_pow_right₀ hX (by norm_num : 1 ≤ (6 : ℕ))
    dsimp [Y]
    nlinarith [hDR.trans hRX, pow_nonneg hX₀ 6]
  calc
    _ ≤ Y ^ (2 * η) * Y ^ η := mul_le_mul
      (Real.rpow_le_rpow (by positivity) hb (by positivity))
      (Real.rpow_le_rpow hD hDY hη) (Real.rpow_nonneg hD η) (Real.rpow_nonneg hY.le _)
    _ = Y ^ (3 * η) := by rw [← Real.rpow_add hY]; congr 1; ring
    _ = 2 ^ (3 * η) * X ^ (18 * η) := by
      dsimp [Y]
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hX₀ 6)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀]
      congr 1
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)

theorem quadratic_main_scale {M R K ξ : ℝ} (hK : 0 < K) :
    Real.sqrt M / Real.sqrt K * (K ^ ξ + 2 * R) =
      Real.sqrt M * K ^ (ξ - 1 / 2) + 2 * (Real.sqrt M * R / Real.sqrt K) := by
  rw [Real.rpow_sub hK, ← Real.sqrt_eq_rpow]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallGcdGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_small_gcd_growth {ξ η : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R D K : ℕ, 0 < M → 0 < R → Squarefree D → Odd D → D < R → 0 < K →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 →
      2 * (2 * (R : ℝ)) ^ 2 * (((M : ℝ) * R) ^ η) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ, (∀ n < R, v n = 0) →
        ‖quadraticRoughGcdMoment M (2 * R) K D v‖ ≤
          C * ((M : ℝ) * R) ^ (36 * η) * (D : ℝ) ^ 4 *
            ((M : ℝ) + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) +
              Real.sqrt M * R / Real.sqrt K) * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hc⟩ := quadratic_small_gcd_comparison h hη hη 1
  obtain ⟨C₃, hC₃, hcorr⟩ := quadratic_gcd_corrections_power_bound h hξ hξ' hη
  let C := 2 * C₁ * 2 ^ (3 * η) + C₂ + C₃
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M R D K hM hR hD ho hDR hK hKX hcut v hv
  let X := (M : ℝ) * R
  let V := (M : ℝ) + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) +
    Real.sqrt M * R / Real.sqrt K
  let F := X ^ (36 * η) * (D : ℝ) ^ 4 * V
  let E := quadraticSieveEnergy (2 * R) v
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero hD.ne_zero
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hM₁ hR₁
  have hRX : (R : ℝ) ≤ X := by dsimp [X]; nlinarith
  have hV₁ : 1 ≤ V := by
    dsimp [V]
    have : 0 ≤ Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) := by positivity
    have : 0 ≤ Real.sqrt M * R / Real.sqrt K := by positivity
    linarith
  have hF₁ : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hX (by positivity)) (one_le_pow₀ hD₁)) hV₁
  have hb := hc M R K D hM hR hD ho hDR hK (X ^ η) le_rfl hcut hKX v
    (fun n _ hn => hv n hn)
  have hcoef := quadratic_main_power_cost hη.le hX (Nat.cast_nonneg R) (Nat.cast_nonneg D)
    (Nat.cast_nonneg K) hRX (by exact_mod_cast hDR.le) hKX
  have hexp := quadratic_gcd_main_exponent hξ' hK (Nat.pos_of_ne_zero hD.ne_zero)
    (2 * (R : ℝ)) (by positivity)
  have hscale : Real.sqrt M / Real.sqrt K * ((K : ℝ) ^ ξ + 2 * R) ≤ 2 * V := by
    rw [quadratic_main_scale (by exact_mod_cast hK)]
    dsimp [V]
    have : 0 ≤ Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) := by positivity
    linarith
  have hmain : C₁ * (((K * D ^ 2 : ℕ) : ℝ) * (2 * R)) ^ (2 * η) * (D : ℝ) ^ η *
      (Real.sqrt M / Real.sqrt K) * (((K * D ^ 2 : ℕ) : ℝ) ^ ξ + 2 * R) ≤
      (2 * C₁ * 2 ^ (3 * η)) * F := by
    calc
      _ = C₁ * ((((K * D ^ 2 : ℕ) : ℝ) * (2 * R)) ^ (2 * η) * (D : ℝ) ^ η) *
          ((Real.sqrt M / Real.sqrt K) * (((K * D ^ 2 : ℕ) : ℝ) ^ ξ + 2 * R)) := by ring
      _ ≤ C₁ * (2 ^ (3 * η) * X ^ (36 * η)) *
          ((Real.sqrt M / Real.sqrt K) * ((D : ℝ) ^ 4 * ((K : ℝ) ^ ξ + 2 * R))) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left _ hC₁.le
          simpa only [Nat.cast_mul, Nat.cast_pow] using hcoef
        · exact mul_le_mul_of_nonneg_left hexp (by positivity)
        · positivity
        · positivity
      _ = (C₁ * 2 ^ (3 * η) * X ^ (36 * η) * (D : ℝ) ^ 4) *
          ((Real.sqrt M / Real.sqrt K) * ((K : ℝ) ^ ξ + 2 * R)) := by ring
      _ ≤ (C₁ * 2 ^ (3 * η) * X ^ (36 * η) * (D : ℝ) ^ 4) * (2 * V) := by gcongr
      _ = _ := by dsimp [F]; ring
  have herr : C₂ / X ^ (1 : ℕ) ≤ C₂ * F := by
    rw [pow_one]
    exact (div_le_self hC₂.le hX).trans (le_mul_of_one_le_right hC₂.le hF₁)
  have hco := hcorr M R D K hM hR hD ho hDR.le hK hKX v hv
  have hcor : ‖quadraticGcdMomentCorrections M R K D (X ^ η) v‖ ≤ C₃ * F * E := by
    apply hco.trans
    calc
      _ = C₃ * X ^ (36 * η) * (D : ℝ) ^ 2 *
          ((M : ℝ) + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) * E := by ring
      _ ≤ C₃ * X ^ (36 * η) * (D : ℝ) ^ 4 * V * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD₁ (by norm_num : 2 ≤ (4 : ℕ))) (by positivity)
        · change (M : ℝ) + R + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) ≤ V
          dsimp [V]
          exact le_add_of_nonneg_right (by positivity)
        · positivity
        · positivity
      _ = C₃ * F * E := by dsimp [F]; ring
  have hmE := mul_le_mul_of_nonneg_right hmain hE
  have heE := mul_le_mul_of_nonneg_right herr hE
  calc
    _ ≤ (2 * C₁ * 2 ^ (3 * η) + C₂ + C₃) * F * E := by
      change ‖quadraticRoughGcdMoment M (2 * R) K D v‖ ≤
        (_ + C₂ / X ^ (1 : ℕ)) * E + ‖quadraticGcdMomentCorrections M R K D (X ^ η) v‖ at hb
      nlinarith only [hb, hmE, heE, hcor]
    _ = _ := by dsimp [C, F, X, V, E]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallGcdSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDescentScale (ξ : ℝ) (M N K : ℕ) : ℝ :=
  (M : ℝ) + N + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) +
    Real.sqrt M * N / Real.sqrt K

theorem quadraticDescentScale_nonneg (ξ : ℝ) (M N K : ℕ) :
    0 ≤ quadraticDescentScale ξ M N K := by
  unfold quadraticDescentScale
  positivity

theorem quadraticDescentScale_mono {ξ : ℝ} {M N R K : ℕ} (h : R ≤ N) :
    quadraticDescentScale ξ M R K ≤ quadraticDescentScale ξ M N K := by
  unfold quadraticDescentScale
  gcongr

theorem quadratic_small_gcd_sum_growth {ξ η : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N R K D₀ : ℕ,
      0 < M → 0 < R → R ≤ N → 0 < D₀ → D₀ < R → 0 < K → K ≤ M →
      2 * (2 * (N : ℝ)) ^ 2 * (((M : ℝ) * N) ^ η) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ v : ℕ → ℂ, (∀ n < R, v n = 0) →
        (∑ D ∈ (Finset.Icc 1 (2 * R)).filter (fun D => D ≤ D₀),
          ‖quadraticRoughGcdMoment M (2 * R) K D v‖) ≤
          C * ((M : ℝ) * N) ^ (36 * η) * (D₀ : ℝ) ^ 5 *
            quadraticDescentScale ξ M N K * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_gcd_growth h hξ hξ' hη
  refine ⟨C, hC, ?_⟩
  intro M N R K D₀ hM hR hRN hD₀ hDR hK hKM hcut v hv
  have hMR : 1 ≤ (M : ℝ) * R := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) (by exact_mod_cast hR)
  have hMX : (M : ℝ) ≤ (M : ℝ) * R := by
    nlinarith [show (1 : ℝ) ≤ R by exact_mod_cast hR]
  have hKX : (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 :=
    (show (K : ℝ) ≤ M by exact_mod_cast hKM).trans
      (hMX.trans (le_self_pow₀ hMR (by norm_num)))
  have hNR : (R : ℝ) ≤ N := by exact_mod_cast hRN
  have hpow : ((M : ℝ) * R) ^ (36 * η) ≤ ((M : ℝ) * N) ^ (36 * η) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact mul_le_mul_of_nonneg_left hNR (Nat.cast_nonneg M)
  have hcutR : 2 * (2 * (R : ℝ)) ^ 2 * (((M : ℝ) * R) ^ η) ≤
      (M : ℝ) * ((K : ℝ) + 1) := by
    apply le_trans _ hcut
    gcongr
  let A := C * ((M : ℝ) * N) ^ (36 * η) * (D₀ : ℝ) ^ 4 *
    quadraticDescentScale ξ M N K * quadraticSieveEnergy (2 * R) v
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (by positivity) (quadraticDescentScale_nonneg _ _ _ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hs : (Finset.Icc 1 (2 * R)).filter (fun D => D ≤ D₀) ⊆ Finset.Icc 1 D₀ := by
    intro D hD
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1,
      (Finset.mem_filter.mp hD).2⟩
  calc
    _ ≤ ∑ _D ∈ (Finset.Icc 1 (2 * R)).filter (fun D => D ≤ D₀), A := by
      apply Finset.sum_le_sum
      intro D hmem
      have hDle := (Finset.mem_filter.mp hmem).2
      by_cases hD : Squarefree D
      · by_cases ho : Odd D
        · apply (hc M R D K hM hR hD ho (hDle.trans_lt hDR) hK hKX hcutR v hv).trans
          change C * ((M : ℝ) * R) ^ (36 * η) * (D : ℝ) ^ 4 *
            quadraticDescentScale ξ M R K * quadraticSieveEnergy (2 * R) v ≤ A
          dsimp only [A]
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le)
              (pow_le_pow_left₀ (Nat.cast_nonneg D) (by exact_mod_cast hDle) 4)
              (by positivity) (by positivity))
            (quadraticDescentScale_mono hRN) (quadraticDescentScale_nonneg _ _ _ _)
            (by positivity)
        · rw [quadratic_rough_gcd_moment_zero (quadraticGcdPairs_empty_of_not_odd (2 * R) D ho),
            norm_zero]
          exact hA
      · rw [quadratic_rough_gcd_moment_zero (quadraticGcdPairs_empty_of_not_squarefree (2 * R) D hD),
          norm_zero]
        exact hA
    _ ≤ ∑ _D ∈ Finset.Icc 1 D₀, A :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hA)
    _ = _ := by simp [A]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughDescent.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_rough_descent {ξ η : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N₀ N K D₀ : ℕ,
      0 < M → 0 < N → N ≤ N₀ → 0 < D₀ → 0 < K → K ≤ M →
      2 * (2 * (N₀ : ℝ)) ^ 2 * (((M : ℝ) * N₀) ^ η) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      ∀ T : ℝ, 0 ≤ T → QuadraticRoughBound M (2 * N / D₀) K T →
        QuadraticRoughBound M N K
          ((Nat.log 2 N + 1 : ℕ) *
            (C * ((M : ℝ) * N₀) ^ (36 * η) * (D₀ : ℝ) ^ 5 *
              quadraticDescentScale ξ M N₀ K + C * (2 * (N₀ : ℝ)) ^ η * T)) := by
  obtain ⟨A, hA, ha⟩ := quadratic_small_gcd_sum_growth h hξ hξ' hη
  obtain ⟨B, hB, hb⟩ := quadratic_rough_gcd_descent_epsilon η hη
  let C := A + B + 6
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M N₀ N K D₀ hM hN hNN hD₀ hK hKM hcut T hT hshort v
  let F := ((M : ℝ) * N₀) ^ (36 * η) * (D₀ : ℝ) ^ 5 *
    quadraticDescentScale ξ M N₀ K
  let U := C * F + C * (2 * (N₀ : ℝ)) ^ η * T
  have hNN₀ : 0 < N₀ := lt_of_lt_of_le hN hNN
  have hX : 1 ≤ (M : ℝ) * N₀ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) (by exact_mod_cast hNN₀)
  have hD₁ : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  have hFp : 0 ≤ F := mul_nonneg (by positivity) (quadraticDescentScale_nonneg _ _ _ _)
  have hCF : A * F ≤ C * F := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hFp
  have hFM : (M : ℝ) * D₀ ≤ F := by
    have hp : 1 ≤ ((M : ℝ) * N₀) ^ (36 * η) := Real.one_le_rpow hX (by positivity)
    have hD : (D₀ : ℝ) ≤ (D₀ : ℝ) ^ 5 := le_self_pow₀ hD₁ (by norm_num)
    have hV : (M : ℝ) ≤ quadraticDescentScale ξ M N₀ K := by
      unfold quadraticDescentScale
      have : 0 ≤ Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) := by positivity
      have : 0 ≤ Real.sqrt M * N₀ / Real.sqrt K := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) N₀]
    calc
      _ = 1 * (D₀ : ℝ) * M := by ring
      _ ≤ ((M : ℝ) * N₀) ^ (36 * η) * (D₀ : ℝ) ^ 5 *
          quadraticDescentScale ξ M N₀ K := by gcongr
      _ = F := rfl
  have hblock (j : ℕ) (hj : j ∈ Finset.range (Nat.log 2 N + 1)) :
      quadraticRoughEnergy M (2 * 2 ^ j) K (quadraticDyadicCoeff N j v) ≤
        U * quadraticSieveEnergy (2 * 2 ^ j) (quadraticDyadicCoeff N j v) := by
    let R := 2 ^ j
    let w := quadraticDyadicCoeff N j v
    have hR : 0 < R := by dsimp [R]; positivity
    have hRN : R ≤ N := (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (by have := Finset.mem_range.mp hj; omega)).trans (Nat.pow_log_le_self 2 (by omega))
    have hRN₀ := hRN.trans hNN
    have hE : 0 ≤ quadraticSieveEnergy (2 * R) w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hsmall : R ≤ D₀
    · apply (quadratic_rough_bound_trivial M (2 * R) K w).trans
      apply mul_le_mul_of_nonneg_right _ hE
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      have hRreal : (R : ℝ) ≤ D₀ := by exact_mod_cast hsmall
      have hm : 3 * (M : ℝ) * (2 * R) ≤ 6 * F := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have h6 : 6 * F ≤ C * F := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hFp
      exact (hm.trans h6).trans (le_add_of_nonneg_right (by dsimp [C]; positivity))
    · have hshortR : QuadraticRoughBound M (2 * R / D₀) K T :=
        hshort.mono_second (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hRN))
      have hsum := ha M N₀ R K D₀ hM hR hRN₀ hD₀ (lt_of_not_ge hsmall) hK hKM
        hcut w (fun n hn => quadraticDyadicCoeff_below N j v hn)
      have hdesc := hb M (2 * R) K D₀ hD₀ T hT hshortR w
      have hpow : (2 * (R : ℝ)) ^ η ≤ (2 * (N₀ : ℝ)) ^ η := by
        apply Real.rpow_le_rpow (by positivity) _ hη.le
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hRN₀) (by norm_num)
      have htail : B * ((2 * R : ℕ) : ℝ) ^ η * T ≤ C * (2 * (N₀ : ℝ)) ^ η * T := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        gcongr
        dsimp [C]
        linarith
      have hsum' : (∑ D ∈ (Finset.Icc 1 (2 * R)).filter (fun D => D ≤ D₀),
          ‖quadraticRoughGcdMoment M (2 * R) K D w‖) ≤
          A * F * quadraticSieveEnergy (2 * R) w := by
        convert hsum using 1
        dsimp [F]
        ring
      have hs := mul_le_mul_of_nonneg_right hCF hE
      have ht := mul_le_mul_of_nonneg_right htail hE
      dsimp only [U]
      nlinarith only [hdesc, hsum', hs, ht]
  apply (quadratic_rough_energy_dyadic M N K v).trans
  calc
    _ ≤ (Nat.log 2 N + 1 : ℕ) * ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        U * quadraticSieveEnergy (2 * 2 ^ j) (quadraticDyadicCoeff N j v) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock) (Nat.cast_nonneg _)
    _ = (Nat.log 2 N + 1 : ℕ) * U * quadraticSieveEnergy N v := by
      rw [← Finset.mul_sum, quadratic_dyadic_coeff_energy_sum]
      ring
    _ = _ := by dsimp [U, F]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFiniteDescent.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

def quadraticDescentBudget (A B : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => A + B * quadraticDescentBudget A B r

theorem quadraticDescentBudget_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℕ) :
    0 ≤ quadraticDescentBudget A B r := by
  induction r with
  | zero => rfl
  | succ r ih => exact add_nonneg hA (mul_nonneg hB ih)

theorem quadraticDescentBudget_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (r : ℕ) :
    quadraticDescentBudget A B r ≤ (r : ℝ) * B ^ r * A := by
  induction r with
  | zero => simp [quadraticDescentBudget]
  | succ r ih =>
    have hBA : A ≤ B ^ (r + 1) * A := le_mul_of_one_le_left hA (one_le_pow₀ hB)
    calc
      _ ≤ A + B * ((r : ℝ) * B ^ r * A) :=
        (add_le_add) le_rfl (mul_le_mul_of_nonneg_left ih (le_trans zero_le_one hB))
      _ ≤ B ^ (r + 1) * A + B * ((r : ℝ) * B ^ r * A) := add_le_add hBA le_rfl
      _ = _ := by rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring

theorem quadratic_rough_zero (M K : ℕ) (T : ℝ) : QuadraticRoughBound M 0 K T := by
  intro v
  simp [quadraticRoughEnergy, quadraticTransposeSum, quadraticSieveEnergy, oddSquarefreeRange]

theorem quadratic_quotient_descent_cutoff {D n r : ℕ} (hD : 0 < D)
    (h : 2 ^ (r + 1) * n < D ^ (r + 1)) :
    2 ^ r * (2 * n / D) < D ^ r := by
  have hdiv : (2 * n / D) * D ≤ 2 * n := Nat.div_mul_le_self _ _
  have hmul := Nat.mul_le_mul_left (2 ^ r) hdiv
  have hstrict : (2 ^ r * (2 * n / D)) * D < D ^ r * D := by
    calc
      _ ≤ 2 ^ r * (2 * n) := by simpa only [mul_assoc] using hmul
      _ < D ^ r * D := by simpa only [pow_succ, mul_assoc] using h
  exact (Nat.mul_lt_mul_right hD).mp hstrict


theorem quadratic_rough_finite_descent {M N₀ K D : ℕ} {A B : ℝ}
    (hD : 2 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ n : ℕ, 0 < n → n ≤ N₀ → ∀ T : ℝ, 0 ≤ T →
      QuadraticRoughBound M (2 * n / D) K T → QuadraticRoughBound M n K (A + B * T))
    (r n : ℕ) (hn : n ≤ N₀) (hcut : 2 ^ r * n < D ^ r) :
    QuadraticRoughBound M n K (quadraticDescentBudget A B r) := by
  induction r generalizing n with
  | zero =>
    have : n = 0 := by simpa using hcut
    subst n
    exact quadratic_rough_zero M K _
  | succ r ih =>
    by_cases hn₀ : n = 0
    · subst n
      exact quadratic_rough_zero M K _
    have hsmall : 2 * n / D ≤ n := by
      calc
        _ ≤ 2 * n / 2 := Nat.div_le_div_left hD (by norm_num)
        _ = n := by omega
    have hnext := ih (2 * n / D) (hsmall.trans hn) (quadratic_quotient_descent_cutoff (by omega) hcut)
    exact hstep n (Nat.pos_of_ne_zero hn₀) hn _ (quadraticDescentBudget_nonneg hA hB r) hnext

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughIteration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_rough_iteration {ξ η : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M N K D r : ℕ,
      0 < M → 0 < N → 2 ≤ D → 0 < K → K ≤ M →
      2 ^ r * N < D ^ r →
      2 * (2 * (N : ℝ)) ^ 2 * (((M : ℝ) * N) ^ η) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      QuadraticRoughBound M N K
        ((r : ℝ) * (C * (Nat.log 2 N + 1 : ℕ) * (2 * (N : ℝ)) ^ η) ^ r *
          (C * (Nat.log 2 N + 1 : ℕ) * ((M : ℝ) * N) ^ (36 * η) *
            (D : ℝ) ^ 5 * quadraticDescentScale ξ M N K)) := by
  obtain ⟨C₀, hC₀, hc⟩ := quadratic_rough_descent h hξ hξ' hη
  let C := C₀ + 1
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro M N K D r hM hN hD hK hKM hpow hcut
  let L : ℝ := (Nat.log 2 N + 1 : ℕ)
  let F := ((M : ℝ) * N) ^ (36 * η) * (D : ℝ) ^ 5 * quadraticDescentScale ξ M N K
  let A := C * L * F
  let B := C * L * (2 * (N : ℝ)) ^ η
  have hC : 0 < C := by dsimp [C]; linarith
  have hL : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast Nat.le_add_left 1 (Nat.log 2 N)
  have hF : 0 ≤ F := mul_nonneg (by positivity) (quadraticDescentScale_nonneg _ _ _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (by dsimp [C]; linarith) hL
    · apply Real.one_le_rpow _ hη.le
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
  have hstep (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) (T : ℝ) (hT : 0 ≤ T)
      (hshort : QuadraticRoughBound M (2 * n / D) K T) :
      QuadraticRoughBound M n K (A + B * T) := by
    apply (hc M N n K D hM hn hnN (by omega) hK hKM hcut T hT hshort).mono_constant
    have hl : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ L := by
      dsimp [L]
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (b := 2) hnN) 1
    have hcn : C₀ ≤ C := by dsimp [C]; linarith
    calc
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * (C₀ * F + C₀ * (2 * (N : ℝ)) ^ η * T) := by
        dsimp [F]; ring
      _ ≤ L * (C * F + C * (2 * (N : ℝ)) ^ η * T) := by gcongr
      _ = A + B * T := by dsimp [A, B]; ring
  apply (quadratic_rough_finite_descent hD hA (by linarith : 0 ≤ B)
    hstep r N le_rfl hpow).mono_constant
  convert quadraticDescentBudget_bound hA hB r using 1
  dsimp [A, B, F, L]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDescentCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticDescentCutoff (N r : ℕ) : ℕ :=
  ⌈4 * (N : ℝ) ^ (1 / (r : ℝ))⌉₊

theorem quadratic_descent_root_power {N r : ℕ} (hr : 0 < r) :
    ((N : ℝ) ^ (1 / (r : ℝ))) ^ r = N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  have hr₀ : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  rw [one_div_mul_cancel hr₀, Real.rpow_one]

theorem quadratic_descent_cutoff_bounds {N r : ℕ} (hN : 0 < N) (hr : 0 < r) :
    4 ≤ quadraticDescentCutoff N r ∧
      (quadraticDescentCutoff N r : ℝ) ≤ 5 * (N : ℝ) ^ (1 / (r : ℝ)) ∧
      2 ^ r * N < quadraticDescentCutoff N r ^ r := by
  let Y := (N : ℝ) ^ (1 / (r : ℝ))
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hY : 1 ≤ Y := Real.one_le_rpow hN₁ (by positivity)
  have hlo : 4 * Y ≤ (quadraticDescentCutoff N r : ℝ) := Nat.le_ceil _
  have hhi : (quadraticDescentCutoff N r : ℝ) < 4 * Y + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hD : (4 : ℝ) ≤ quadraticDescentCutoff N r := by linarith
  refine ⟨by exact_mod_cast hD, by linarith, ?_⟩
  have hstrict : 2 * Y < (quadraticDescentCutoff N r : ℝ) := by linarith
  have hp := pow_lt_pow_left₀ hstrict (by positivity : (0 : ℝ) ≤ 2 * Y) (Nat.ne_of_gt hr)
  rw [mul_pow, quadratic_descent_root_power hr] at hp
  exact_mod_cast hp

theorem quadratic_descent_cutoff_fifth {N r : ℕ} (hN : 0 < N) (hr : 0 < r) :
    (quadraticDescentCutoff N r : ℝ) ^ 5 ≤ 5 ^ 5 * (N : ℝ) ^ (5 / (r : ℝ)) := by
  have hb := (quadratic_descent_cutoff_bounds hN hr).2.1
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 5).trans_eq
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticIterationPowerCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_iteration_power_cost {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    {M N r : ℕ} (hM : 0 < M) (hN : 0 < N) (hr : 0 < r) :
    (r : ℝ) * (C * (Nat.log 2 N + 1 : ℕ) * (2 * (N : ℝ)) ^ η) ^ r *
        (C * (Nat.log 2 N + 1 : ℕ) * ((M : ℝ) * N) ^ (36 * η) *
          (quadraticDescentCutoff N r : ℝ) ^ 5) ≤
      ((r : ℝ) * (C * (1 + (η * Real.log 2)⁻¹) * 2 ^ η) ^ r *
        (C * (1 + (η * Real.log 2)⁻¹) * 5 ^ 5)) *
        ((M : ℝ) * N) ^ ((2 * (r : ℝ) + 37) * η + 5 / (r : ℝ)) := by
  let X := (M : ℝ) * N
  let A := 1 + (η * Real.log 2)⁻¹
  have hX : 0 < X := by dsimp [X]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hNX : (N : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp [X]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hp : (N : ℝ) ^ η ≤ X ^ η := Real.rpow_le_rpow (Nat.cast_nonneg _) hNX hη.le
  have hl : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ A * X ^ η :=
    (quadratic_dyadic_count_bound η hη N hN).trans (mul_le_mul_of_nonneg_left hp hA.le)
  have htwo : (2 * (N : ℝ)) ^ η ≤ 2 ^ η * X ^ η := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hroot : (quadraticDescentCutoff N r : ℝ) ^ 5 ≤ 5 ^ 5 * X ^ (5 / (r : ℝ)) :=
    (quadratic_descent_cutoff_fifth hN hr).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by positivity)) (by positivity))
  have hfirst : C * (Nat.log 2 N + 1 : ℕ) * (2 * (N : ℝ)) ^ η ≤
      (C * A * 2 ^ η) * X ^ (2 * η) := by
    calc
      _ ≤ C * (A * X ^ η) * (2 ^ η * X ^ η) := by gcongr
      _ = _ := by
        rw [show 2 * η = η + η by ring, Real.rpow_add hX]
        ring
  have hsecond : C * (Nat.log 2 N + 1 : ℕ) * X ^ (36 * η) *
      (quadraticDescentCutoff N r : ℝ) ^ 5 ≤
      (C * A * 5 ^ 5) * X ^ (37 * η + 5 / (r : ℝ)) := by
    calc
      _ ≤ C * (A * X ^ η) * X ^ (36 * η) * (5 ^ 5 * X ^ (5 / (r : ℝ))) := by gcongr
      _ = _ := by
        rw [show 37 * η + 5 / (r : ℝ) = (η + 36 * η) + 5 / (r : ℝ) by ring,
          Real.rpow_add hX, Real.rpow_add hX]
        ring
  calc
    _ ≤ (r : ℝ) * ((C * A * 2 ^ η) * X ^ (2 * η)) ^ r *
        ((C * A * 5 ^ 5) * X ^ (37 * η + 5 / (r : ℝ))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hfirst r) (Nat.cast_nonneg r)
      · exact hsecond
      · positivity
      · positivity
    _ = _ := by
      rw [mul_pow]
      rw [← Real.rpow_natCast (X ^ (2 * η)) r, ← Real.rpow_mul hX.le]
      have he : X ^ ((2 * (r : ℝ) + 37) * η + 5 / (r : ℝ)) =
          X ^ ((2 * η) * r) * X ^ (37 * η + 5 / (r : ℝ)) := by
        rw [← Real.rpow_add hX]
        congr 1
        ring
      change _ = ((r : ℝ) * (C * A * 2 ^ η) ^ r * (C * A * 5 ^ 5)) *
        X ^ ((2 * (r : ℝ) + 37) * η + 5 / (r : ℝ))
      rw [he]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughPowerGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_rough_fixed_depth {ξ η : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hη : 0 < η) {r : ℕ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ,
      0 < M → 0 < N → 0 < K → K ≤ M →
      2 * (2 * (N : ℝ)) ^ 2 * (((M : ℝ) * N) ^ η) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      QuadraticRoughBound M N K
        (C * ((M : ℝ) * N) ^ ((2 * (r : ℝ) + 37) * η + 5 / (r : ℝ)) *
          quadraticDescentScale ξ M N K) := by
  obtain ⟨B, hB, hb⟩ := quadratic_rough_iteration h hξ hξ' hη
  let A := 1 + (η * Real.log 2)⁻¹
  let C := (r : ℝ) * (B * A * 2 ^ η) ^ r * (B * A * 5 ^ 5)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB₀ : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M N K hM hN hK hKM hcut
  obtain ⟨hD, _, hpow⟩ := quadratic_descent_cutoff_bounds hN hr
  apply (hb M N K (quadraticDescentCutoff N r) r hM hN (by omega) hK hKM hpow hcut).mono_constant
  have hp := mul_le_mul_of_nonneg_right (quadratic_iteration_power_cost hη hB₀ hM hN hr)
    (quadraticDescentScale_nonneg ξ M N K)
  convert hp using 1
  ring

theorem quadratic_rough_power_growth {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ,
      0 < M → 0 < N → 0 < K → K ≤ M →
      2 * (2 * (N : ℝ)) ^ 2 * (((M : ℝ) * N) ^ η) ≤ (M : ℝ) * ((K : ℝ) + 1) →
      QuadraticRoughBound M N K
        (C * ((M : ℝ) * N) ^ ε * quadraticDescentScale ξ M N K) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (10 / ε)
  have hr₀ : (0 : ℝ) < r := lt_trans (by positivity : (0 : ℝ) < 10 / ε) hr
  have hrn : 0 < r := by exact_mod_cast hr₀
  let η := ε / (2 * (2 * (r : ℝ) + 37))
  have hη : 0 < η := by dsimp [η]; positivity
  have hcost : (2 * (r : ℝ) + 37) * η + 5 / (r : ℝ) ≤ ε := by
    have heq : (2 * (r : ℝ) + 37) * η = ε / 2 := by
      dsimp [η]
      field_simp
    have hrε : 10 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr
    have hdiv : 5 / (r : ℝ) ≤ ε / 2 := (div_le_iff₀ hr₀).mpr (by nlinarith)
    linarith
  obtain ⟨C, hC, hc⟩ := quadratic_rough_fixed_depth h hξ hξ' hη hrn
  have hηε : η ≤ ε := by
    apply div_le_self hε.le
    nlinarith
  refine ⟨η, hη, hηε, C, hC, ?_⟩
  intro M N K hM hN hK hKM hcut
  apply (hc M N K hM hN hK hKM hcut).mono_constant
  have hX : 1 ≤ (M : ℝ) * N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) (by exact_mod_cast hN)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hcost) hC.le)
    (quadraticDescentScale_nonneg ξ M N K)

end Ostmann

end OAI

end
