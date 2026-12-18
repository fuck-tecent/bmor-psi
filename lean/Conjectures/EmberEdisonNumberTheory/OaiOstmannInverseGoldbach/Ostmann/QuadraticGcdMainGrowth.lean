import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BalancedHalfInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.EndpointBaseScale
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticOriginalCutoffGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticEulerAtTwo
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRoundedCorrectionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticExtraDivisors
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBiasSmallness.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

theorem eventual_small_prime_separation :
    ∀ᶠ T : ℝ in atTop, 2 * T ^ (1 / 10000000 : ℝ) < T := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 9999999 / 10000000 by norm_num)).eventually_ge_atTop 4,
    eventually_gt_atTop (0 : ℝ)] with T hpow hT
  have he : T ^ (1 / 10000000 : ℝ) * T ^ (9999999 / 10000000 : ℝ) = T := by
    rw [← Real.rpow_add hT]; norm_num
  have hh := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hT.le (1 / 10000000 : ℝ))
  rw [he] at hh
  nlinarith [Real.rpow_pos_of_pos hT (1 / 10000000 : ℝ)]

theorem eventual_translated_quadratic_bias_lt
    (hBonami : PublishedBonamiBound) (P₀ : PublishedProgressionInput)
    (H : PublishedRealZeroInput P₀) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C₀ : ℝ) (hM : MertensEstimate C₀)
    (cψ Bψ : ℝ) (hcψ : 0 < cψ) (hBψ : 3 ≤ Bψ) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, Bψ ^ 2 < |x| → 𝓕 ψ x = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδU : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℕ → ℤ,
      (∑ p ∈ logPrimeBand T, (Real.log (p : ℝ) / p) *
        |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|) < δ * T := by
  obtain ⟨a, Cpop, Lbig, ha, hCpop, hblocks⟩ :=
    exists_eventual_biased_prime_block hsize hA hB h N hN C₀ hM δ hδ hδU
  let C := max Cpop (𝓕 ψ 0).re
  have hC : 500 ≤ C := hCpop.trans (le_max_left _ _)
  obtain ⟨Lno, hno⟩ := eventual_dyadic_two_tail_contradiction hBonami P₀ H hSiegel sieve
    C₀ hM.lower cψ a (δ / 16) C Bψ hcψ ha (by positivity) hC hBψ ψ hreal hψ0 hψ1 hsupp
    (le_max_right _ _)
  obtain ⟨Vno, hVno⟩ := eventually_atTop.mp hno
  obtain ⟨Nsmall, Lsmall, hsmall⟩ := exists_selected_small_primes hsize hA hB h C₀ hM
  obtain ⟨_, _, htails⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨Ltails, hLtails⟩ := eventually_atTop.mp htails
  filter_upwards [hblocks, hsmall, eventual_endpoint_scale, eventual_small_prime_separation,
    eventually_ge_atTop (max 2 (max Lbig (max Lsmall (max Lno (max Ltails (2 * Vno))))))]
    with T hblock hsm hend hsep hT t
  by_contra hnot
  have hbias := le_of_not_gt hnot
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hmax : max Lbig (max Lsmall (max Lno (max Ltails (2 * Vno)))) ≤ T :=
    (le_max_right _ _).trans hT
  obtain ⟨hX1, hXL, hTL, hT32, hL2, hsc⟩ := hend
  let L := endpointLogScale T
  let X := endpointSize T
  have hXL' : (X : ℝ) = Real.exp L := hXL.symm
  have hLbig : Lbig ≤ L := (le_max_left _ _).trans (hmax.trans hTL)
  have hsmallmax : max Lsmall (max Lno (max Ltails (2 * Vno))) ≤ T :=
    (le_max_right _ _).trans hmax
  have hLsmall : Lsmall ≤ L := (le_max_left _ _).trans (hsmallmax.trans hTL)
  have hnomax : max Lno (max Ltails (2 * Vno)) ≤ T := (le_max_right _ _).trans hsmallmax
  have hLno : Lno ≤ L := (le_max_left _ _).trans (hnomax.trans hTL)
  have htailmax : max Ltails (2 * Vno) ≤ T := (le_max_right _ _).trans hnomax
  have hLtail : Ltails ≤ L := (le_max_left _ _).trans (htailmax.trans hTL)
  have hVcut : 2 * Vno ≤ T := (le_max_right _ _).trans htailmax
  obtain ⟨z, P, ε, hz, hPne, hPband, hrange, hpop, hsa, hsb, hpoint⟩ :=
    hblock L hLbig hL2 hT32 X hXL' t hbias
  have hlogs := primeBlock_log_bounds P z T hz hPne hPband hrange
  let V := Real.log (z : ℝ)
  obtain ⟨hTV, hVp, hLVlo, hLVhi⟩ := hsc V hlogs.1.le hlogs.2
  have hVlarge : Vno ≤ V := by linarith
  obtain ⟨Q, hQ, hK3, hKlo, hKhi, hQ2, hQprod, hD, hSD⟩ :=
    hsm L hLsmall hT32 hL2 X hXL' V hTV hlogs.2
  have hprime : ∀ p ∈ P, p.Prime ∧ Odd p := by
    intro p hp
    have hh := logPrimeBand_mem (hPband hp)
    refine ⟨hh.1, hh.1.odd_of_ne_two ?_⟩
    intro he
    rw [he] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have hlog2 : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    linarith [hh.2.1]
  have hsepQP : ∀ p ∈ Q, ∀ q ∈ P, p < q := by
    intro p hp q hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).1.pos
    have hlogsPQ : Real.log (p : ℝ) < Real.log (q : ℝ) :=
      (hQ p hp).2.2.trans_lt (hsep.trans (logPrimeBand_mem (hPband hq)).2.1)
    exact_mod_cast (Real.log_lt_log_iff hp0 (by exact_mod_cast (hprime q hq).1.pos)).mp hlogsPQ
  have hpopC : (z : ℝ) ≤ C * V * P.card := by
    apply hpop.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hVp.le) (Nat.cast_nonneg _)
  obtain ⟨_, _, hSbounds, hUbounds, hcross⟩ := hLtails L hLtail X hXL'
  have hSbounds' : ∀ x ∈ positiveSummandTail A (summandTailCutoff L) X,
      0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ Real.exp L := by simpa only [hXL'] using hSbounds
  have hUbounds' : ∀ y ∈ negativeSummandTail B (summandTailCutoff L) X,
      -Real.exp L ≤ (y : ℝ) ∧ (y : ℝ) ≤ 0 := by simpa only [hXL'] using hUbounds
  exact hVno V hVlarge L hLno hLVlo hLVhi z Q P hz rfl
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) hprime hrange hpopC hKlo hK3 hKhi hQ2 hQprod
    hsepQP (tailDensityMask A Nsmall) (positiveSummandTail A (summandTailCutoff L) X)
    (negativeSummandTail B (summandTailCutoff L) X) hSbounds' hUbounds' hsa hsb hD hSD
    ε (fun p => -ε p) t (fun p hp => (hpoint p hp).1)
    (fun p hp => by rcases (hpoint p hp).1 with hh | hh <;> simp [hh])
    (fun p hp => (hpoint p hp).2.2.2.1) (fun p hp => (hpoint p hp).2.2.2.2) hcross

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFresnelSigns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticFresnelSignSum (q : ℕ) : ℂ :=
  ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ),
    (jacobiSym a q : ℂ) * quadraticFresnelPhase a /
      (Real.sqrt |(a : ℝ)| : ℂ)

theorem quadratic_fresnel_sign_sum {q : ℕ} (hq : Squarefree q) (ho : Odd q) :
    quadraticGaussMultiplier q * quadraticFresnelSignSum q =
      2 * (1 + quadraticRootCharacter q 2) := by
  have hneg : jacobiSym (-2) q = jacobiSym (-1) q * jacobiSym 2 q := by
    rw [show (-2 : ℤ) = -1 * 2 by norm_num, jacobiSym.mul_left]
  rw [quadraticGaussMultiplier_odd_squarefree hq ho]
  by_cases hq₁ : q % 4 = 1
  · have hn : jacobiSym (-1) q = 1 := by
      rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four hq₁]
    simp [quadraticFresnelSignSum, quadraticFresnelPhase, hq₁, hn, hneg,
      quadraticRootCharacter]
    ring
  · have hq₃ : q % 4 = 3 := by
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with hh | hh
      · exact (hq₁ hh).elim
      · exact hh
    have hn : jacobiSym (-1) q = -1 := by
      rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hq₃]
    simp [quadraticFresnelSignSum, quadraticFresnelPhase, hq₁, hn, hneg,
      quadraticRootCharacter]
    ring_nf
    simp [Complex.I_sq]

theorem quadratic_root_two_square {q : ℕ} (ho : Odd q) :
    quadraticRootCharacter q 2 ^ 2 = (1 / 2 : ℂ) := by
  have hj : jacobiSym (2 : ℤ) q ^ 2 = 1 :=
    jacobiSym.sq_one (by exact ho.coprime_two_left)
  have hs : (Real.sqrt (2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [quadraticRootCharacter, div_pow]
  norm_num only [Nat.cast_ofNat]
  rw [← Int.cast_pow, hj, Int.cast_one, hs]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFresnelArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_fresnel_scaled_sign_sum (q e : ℕ) :
    (∑ a ∈ ({1, -1, 2, -2} : Finset ℤ),
      (jacobiSym ((e : ℤ) * a) q : ℂ) * quadraticFresnelPhase a /
        (Real.sqrt |(a : ℝ)| : ℂ)) =
      (jacobiSym (e : ℤ) q : ℂ) * quadraticFresnelSignSum q := by
  unfold quadraticFresnelSignSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [jacobiSym.mul_left, Int.cast_mul]
  ring

theorem quadratic_fresnel_arithmetic {q D : ℕ}
    (hq : Squarefree q) (ho : Odd q) (hD : Odd D) :
    quadraticGaussMultiplier q *
      (∑ e ∈ (2 * D).divisors,
        ((ArithmeticFunction.moebius e : ℂ) / (Real.sqrt (e : ℝ) : ℂ)) *
          ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ),
            (jacobiSym ((e : ℤ) * a) q : ℂ) * quadraticFresnelPhase a /
              (Real.sqrt |(a : ℝ)| : ℂ)) =
      ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℂ) *
        quadraticRootCharacter q d := by
  simp_rw [quadratic_fresnel_scaled_sign_sum]
  calc
    _ = quadraticGaussMultiplier q *
        ((∑ e ∈ (2 * D).divisors, (ArithmeticFunction.moebius e : ℂ) *
          quadraticRootCharacter q e) * quadraticFresnelSignSum q) := by
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      unfold quadraticRootCharacter
      ring
    _ = (quadraticGaussMultiplier q * quadraticFresnelSignSum q) *
        (1 - quadraticRootCharacter q 2) *
        (∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℂ) *
          quadraticRootCharacter q d) := by
      rw [quadratic_root_euler_two q D hD]
      ring
    _ = (2 - 2 * quadraticRootCharacter q 2 ^ 2) *
        (∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℂ) *
          quadraticRootCharacter q d) := by
      rw [quadratic_fresnel_sign_sum hq ho]
      ring
    _ = _ := by rw [quadratic_root_two_square ho]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap

theorem quadratic_second_main_normalizer {M : ℝ} {e q b : ℕ}
    (hM : 0 < M) (he : 0 < e) (hq : 0 < q) (hb : 0 < b) :
    M / ((e : ℝ) * Real.sqrt q) * quadraticSecondScale M e q b =
      Real.sqrt M / (Real.sqrt e * Real.sqrt b) := by
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hsM := Real.sq_sqrt hM.le
  have hse := Real.sq_sqrt heR.le
  have hsM₀ := (Real.sqrt_pos.mpr hM).ne'
  have hse₀ := (Real.sqrt_pos.mpr heR).ne'
  have hsq₀ := (Real.sqrt_pos.mpr hqR).ne'
  have hsb₀ := (Real.sqrt_pos.mpr hbR).ne'
  unfold quadraticSecondScale
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul heR.le, Real.sqrt_mul hM.le]
  field_simp
  ring_nf
  rw [hsM, hse]
  ring

theorem quadratic_second_main_coefficient {M : ℝ} {q D b : ℕ}
    (hM : 0 < M) (hq : Squarefree q) (ho : Odd q) (hD : Odd D) (hb : 0 < b) :
    quadraticGaussMultiplier q *
      (∑ e ∈ (2 * D).divisors, (ArithmeticFunction.moebius e : ℂ) *
        (((M / ((e : ℝ) * Real.sqrt q) * quadraticSecondScale M e q b) : ℝ) : ℂ) *
          ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ),
            (jacobiSym ((e : ℤ) * a) q : ℂ) * quadraticFresnelPhase a /
              (Real.sqrt |(a : ℝ)| : ℂ)) =
      (((Real.sqrt M / Real.sqrt b : ℝ) : ℂ)) *
        ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℂ) * quadraticRootCharacter q d := by
  have hq₀ : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  calc
    _ = (((Real.sqrt M / Real.sqrt b : ℝ) : ℂ)) *
        (quadraticGaussMultiplier q *
          (∑ e ∈ (2 * D).divisors,
            ((ArithmeticFunction.moebius e : ℂ) / (Real.sqrt (e : ℝ) : ℂ)) *
              ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ),
                (jacobiSym ((e : ℤ) * a) q : ℂ) * quadraticFresnelPhase a /
                  (Real.sqrt |(a : ℝ)| : ℂ))) := by
      conv_rhs => rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [quadratic_second_main_normalizer hM (Nat.pos_of_mem_divisors he) hq₀ hb]
      push_cast
      ring
    _ = _ := by rw [quadratic_fresnel_arithmetic hq ho hD]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticSecondDyadicError (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M B N J : ℝ) (e q b : ℕ) : ℂ :=
  (∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
    𝓕 ρ (a * b * (c : ℝ) ^ 2 / ((e : ℝ) * q / M))) -
      quadraticSecondDyadicCore ρ a ha M B N J e q b

theorem quadratic_second_error_normalized (ρ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (ha : 1 ≤ |a|) (hρ : ∀ t < 1 / 2, ρ t = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M B N J : ℝ,
      0 < M → 0 < B → 0 < N → 1 ≤ J →
      ∀ e q b : ℕ, 0 < e → q ≠ 1 → B ≤ b → (b : ℝ) ≤ 2 * B →
      N ^ 2 ≤ q → (q : ℝ) ≤ 4 * N ^ 2 →
      ‖((M / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        quadraticSecondDyadicError ρ a ha M B N J e q b‖ ≤
          C * Real.sqrt M / (Real.sqrt e * Real.sqrt B) / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_second_dyadic ρ a ha hρ A
  refine ⟨C, hC, ?_⟩
  intro M B N J hM hB hN hJ e q b he hq1 hb hb' hq hq'
  have hqR : 0 < (q : ℝ) := (sq_pos_of_pos hN).trans_le hq
  have hq₀ : 0 < q := by exact_mod_cast hqR
  have hb₀ : 0 < b := by exact_mod_cast (hB.trans_le hb)
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hJ₀ : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hm : 0 < M / ((e : ℝ) * Real.sqrt q) := by positivity
  have hh := hc M B N J hM hB hN hJ e q b he hq1 hb hb' hq hq'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  calc
    _ ≤ (M / ((e : ℝ) * Real.sqrt q)) *
        (C * quadraticSecondScale M e q b / J ^ A) :=
      mul_le_mul_of_nonneg_left hh hm.le
    _ = C * (M / ((e : ℝ) * Real.sqrt q) * quadraticSecondScale M e q b) / J ^ A := by ring
    _ = C * Real.sqrt M / (Real.sqrt e * Real.sqrt b) / J ^ A := by
      rw [quadratic_second_main_normalizer hM he hq₀ hb₀]
      ring
    _ ≤ _ := by
      gcongr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticTransformedMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate SchwartzMap

noncomputable def quadraticDualMainCoefficient (M : ℝ) (D q b : ℕ) : ℂ :=
  quadraticGaussMultiplier q *
    (∑ e ∈ (2 * D).divisors, (ArithmeticFunction.moebius e : ℂ) *
      (((M / ((e : ℝ) * Real.sqrt q) * quadraticSecondScale M e q b) : ℝ) : ℂ) *
        ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ),
          (jacobiSym ((e : ℤ) * a) q : ℂ) * quadraticFresnelPhase a /
            (Real.sqrt |(a : ℝ)| : ℂ))

noncomputable def quadraticTransformedFirstMain (M : ℝ) (N D K : ℕ)
    (ρ : 𝓢(ℝ, ℂ)) (b : ℕ → ℂ) : ℂ :=
  ((∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2) *
    ∑ z ∈ quadraticGcdPairs N D, b z.1 * conj (b z.2) *
      ((Nat.totient (quadraticPairKernel z.1 z.2) : ℂ) / quadraticPairKernel z.1 z.2) *
        ∑ v ∈ oddSquarefreeRange K, (jacobiSym (v : ℤ) (quadraticPairKernel z.1 z.2) : ℂ) *
          quadraticDualMainCoefficient M D (quadraticPairKernel z.1 z.2) v

theorem quadratic_transformed_first_main {M : ℝ} (hM : 0 < M)
    (N D K : ℕ) (hD : Odd D) (ρ : 𝓢(ℝ, ℂ)) (b : ℕ → ℂ) :
    quadraticTransformedFirstMain M N D K ρ b =
      ((Real.sqrt M : ℂ) / 2 * ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) *
        quadraticFirstMain N D K b := by
  unfold quadraticTransformedFirstMain quadraticFirstMain
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
  obtain ⟨_, ho₁, hs₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨_, ho₂, hs₂⟩ := Finset.mem_filter.mp h₂
  have hq := quadraticPairKernel_squarefree hs₁ hs₂
  have hqo := quadraticPairKernel_odd ho₁ ho₂
  have hv : (∑ v ∈ oddSquarefreeRange K,
      (jacobiSym (v : ℤ) (quadraticPairKernel z.1 z.2) : ℂ) *
        quadraticDualMainCoefficient M D (quadraticPairKernel z.1 z.2) v) =
      (Real.sqrt M : ℂ) *
        (∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℂ) *
          quadraticRootCharacter (quadraticPairKernel z.1 z.2) e) *
        ∑ v ∈ oddSquarefreeRange K, quadraticRootCharacter (quadraticPairKernel z.1 z.2) v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hv₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
    unfold quadraticDualMainCoefficient
    rw [quadratic_second_main_coefficient hM hq hqo hD hv₀]
    unfold quadraticRootCharacter
    push_cast
    ring
  rw [hv]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticTransformedComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap

theorem quadratic_transformed_main_comparison (ρ : 𝓢(ℝ, ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ N D K : ℕ,
      Squarefree D → Odd D → 0 < K → ∀ T : ℝ, 0 ≤ T →
      QuadraticSieveBound (K * D ^ 2) N T → ∀ v : ℕ → ℂ,
      ‖quadraticTransformedFirstMain M N D K ρ v -
        quadraticSmallTransformedMain M N D K ρ v‖ ≤
      C * Real.sqrt M * ((K * D ^ 2 : ℕ) : ℝ) ^ ε *
        (N : ℝ) ^ ε * (D : ℝ) ^ ε / Real.sqrt K * T * quadraticSieveEnergy N v := by
  obtain ⟨C₀, hC₀, hc⟩ := quadratic_original_main_comparison ε hε
  let I := ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)
  refine ⟨C₀ * (‖I‖ + 1), by positivity, ?_⟩
  intro M hM N D K hD hDo hK T hT h v
  rw [quadratic_transformed_first_main hM N D K hDo,
    quadratic_small_transformed_main hM N D K hDo, ← mul_sub, norm_mul]
  have hfactor : ‖(Real.sqrt M : ℂ) / 2 * I‖ ≤ Real.sqrt M * (‖I‖ + 1) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num only [Complex.norm_ofNat]
    nlinarith [Real.sqrt_nonneg M, norm_nonneg I]
  calc
    _ ≤ (Real.sqrt M * (‖I‖ + 1)) *
        (C₀ * ((K * D ^ 2 : ℕ) : ℝ) ^ ε * (N : ℝ) ^ ε * (D : ℝ) ^ ε /
          Real.sqrt K * T * quadraticSieveEnergy N v) :=
      mul_le_mul hfactor (hc N D K hD hDo hK T hT h v)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdMainGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_gcd_main_growth {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N D K : ℕ, 0 < M → 0 < N →
      Squarefree D → Odd D → 0 < K → ∀ v : ℕ → ℂ,
      ‖quadraticTransformedFirstMain M N D K quadraticSieveWeight v -
        quadraticSmallTransformedMain M N D K quadraticSieveWeight v‖ ≤
        C * (((K * D ^ 2 : ℕ) : ℝ) * N) ^ (2 * ε) * (D : ℝ) ^ ε *
          (Real.sqrt M / Real.sqrt K) * (((K * D ^ 2 : ℕ) : ℝ) ^ ξ + N) *
            quadraticSieveEnergy N v := by
  obtain ⟨C₁, hC₁, hc₁⟩ := quadratic_transformed_main_comparison quadraticSieveWeight ε hε
  obtain ⟨C₂, hC₂, hc₂⟩ := quadratic_growth_shortened_transpose h ε hε
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro M N D K hM hN hD ho hK v
  let P := K * D ^ 2
  have hP : 0 < P := Nat.mul_pos hK (pow_pos (Nat.pos_of_ne_zero hD.ne_zero) 2)
  have hb := hc₂ P N 1 hP (by omega) hN
  simp only [Nat.div_one, Nat.cast_one, div_one] at hb
  have hh := hc₁ M (by exact_mod_cast hM) N D K hD ho hK
    (C₂ * ((P : ℝ) * N) ^ ε * ((P : ℝ) ^ ξ + N)) (by positivity) hb v
  have he : ((P : ℝ) ^ ε * (N : ℝ) ^ ε) * ((P : ℝ) * N) ^ ε =
      ((P : ℝ) * N) ^ (2 * ε) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg P) (Nat.cast_nonneg N),
      ← Real.rpow_add (by positivity : 0 < (P : ℝ) * N)]
    congr 1
    ring
  apply hh.trans_eq
  change C₁ * Real.sqrt M * (P : ℝ) ^ ε * (N : ℝ) ^ ε * (D : ℝ) ^ ε /
    Real.sqrt K * (C₂ * ((P : ℝ) * N) ^ ε * ((P : ℝ) ^ ξ + N)) *
      quadraticSieveEnergy N v = _
  calc
    _ = (C₁ * C₂) * (((P : ℝ) ^ ε * (N : ℝ) ^ ε) * ((P : ℝ) * N) ^ ε) *
        (D : ℝ) ^ ε * (Real.sqrt M / Real.sqrt K) * ((P : ℝ) ^ ξ + N) *
          quadraticSieveEnergy N v := by ring
    _ = _ := by rw [he]


theorem quadratic_gcd_main_exponent {ξ : ℝ} (hξ : ξ ≤ 2)
    {K D : ℕ} (hK : 0 < K) (hD : 0 < D) (N : ℝ) (hN : 0 ≤ N) :
    (((K * D ^ 2 : ℕ) : ℝ) ^ ξ + N) ≤
      (D : ℝ) ^ 4 * ((K : ℝ) ^ ξ + N) := by
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpow : ((D : ℝ) ^ 2) ^ ξ ≤ (D : ℝ) ^ 4 := by
    calc
      _ ≤ ((D : ℝ) ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hDR) hξ
      _ = _ := by rw [Real.rpow_two]; ring
  have hDfour : (1 : ℝ) ≤ (D : ℝ) ^ 4 := one_le_pow₀ hDR
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg K) (by positivity)]
  have hp : 0 ≤ (K : ℝ) ^ ξ := by positivity
  have hh := mul_le_mul_of_nonneg_left hDpow hp
  have hn := mul_le_mul_of_nonneg_right hDfour hN
  nlinarith

end Ostmann

end OAI

end
