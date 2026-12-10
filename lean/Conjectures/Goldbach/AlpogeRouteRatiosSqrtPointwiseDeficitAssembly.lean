import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPointwiseDeficitAssembly.ActualTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPointwiseDeficitAssembly.Helpers
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityEndpoint
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ResidualIdentification
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal

/-!
Pointwise deficit assembly for the square-root weighted Ratios route.
Assembles the seven explicit error budgets from the verified square-root modules
under the explicit GRH hypothesis (no additional axioms; no dependency on `Main`).
-/

namespace SqrtPointwiseDeficitAssembly
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset
open SqrtPointwiseActualTail

private lemma integral_finset_sum' {α ι : Type*} [MeasureSpace α]
    (S : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ S, Integrable (f i)) :
    (∫ x : α, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x : α, f i x := by
  have hboth : Integrable (fun x : α => ∑ i ∈ S, f i x) ∧
      (∫ x : α, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x : α, f i x := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨?_, by simp⟩
      simpa using (integrable_zero α ℂ volume)
    | @insert a S ha ih =>
      have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a S)
      have hfS : ∀ i ∈ S, Integrable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      obtain ⟨hsumS, hintS⟩ := ih hfS
      have hfun : (fun x : α => ∑ i ∈ insert a S, f i x) = fun x => f a x + ∑ i ∈ S, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact ⟨hfa.add hsumS, by rw [integral_add hfa hsumS, Finset.sum_insert ha, hintS]⟩
  exact hboth.2

private def TqDef (N : ℕ) (q : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2

private def fInvDef (N : ℕ) (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
      GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)

private def fMainDef (N : ℕ) (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
      ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q (lineC η p.1) (lineC η p.2))

private def fReflDef (N : ℕ) (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
      GouWeightedDecay.deltaMain q (lineC η p.1) (lineC η p.2)

private def fDirDef (N : ℕ) (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
    (ΔC q * PC q (lineC η p.1 + lineC η p.2))

private def fResDef (N : ℕ) (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (N : ℂ) ^ (lineC η p.1 + lineC η p.2) *
      deriv (fun v : ℂ => deriv (fun u : ℂ =>
        WC (lineC η p.1) (lineC η p.2) *
          (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
              (lineC η p.1) (lineC η p.2) -
            ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
              GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
              (lineC η p.1) (lineC η p.2) -
            GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
              (lineC η p.1) (lineC η p.2))) 0) 0

private lemma step_principal (hGRH : GouRatioBounds.GRH) (N : ℕ) (hN : 4000000000000000000 ≤ N) :
    Summable (weightR N) ∧
    |(∑' p : ℕ × ℕ, weightR N p) -
      (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)| / ((N : ℝ) * (N.totient : ℝ)) ≤ 1 / 8 := by
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1 hz
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · have hlt : s.re < 1 := lt_of_not_ge h1
      have hL : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
        rwa [DirichletCharacter.LFunction_modOne_eq]
      have hhalf := hGRH 1 1 s (by linarith) hlt hL
      linarith
  have hPrinc := SqrtPrincipalEndpoint.conclusion (Conjectures.Goldbach.RhSchoenfeldPsi hRH) N hN
  have hPrinc_sum : Summable (weightR N) := by
    refine hPrinc.1.congr fun p => ?_
    unfold weightR wR sincR
    ring
  refine ⟨hPrinc_sum, ?_⟩
  have heq_tsum : (∑' p : ℕ × ℕ, weightR N p) =
      ∑' p : ℕ × ℕ, Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        wR (((p.1 : ℝ) + (p.2 : ℝ)) / N) :=
    tsum_congr fun p => by unfold weightR; ring
  have heq_int : (∫ u in Ioi (0 : ℝ), FF u) =
      (Real.pi / 8) * (∫ u in Ioi (0 : ℝ), u ^ 2 * wR u) := by
    have : (fun u : ℝ => FF u) = fun u => (Real.pi / 8) * (u ^ 2 * wR u) := by
      funext u; unfold FF; ring
    rw [this, integral_const_mul]
  have heq : (∑' p : ℕ × ℕ, weightR N p) - (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u) =
      (∑' p : ℕ × ℕ, Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        wR (((p.1 : ℝ) + (p.2 : ℝ)) / N)) -
      (Real.pi / 8) * (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), u ^ 2 * wR u) := by
    rw [heq_tsum, heq_int]
    ring
  rw [heq]
  exact hPrinc.2

private lemma step_pole (N : ℕ) (hN : 4000000000000000000 ≤ N) :
    |(∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
      (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)| / (N.totient : ℝ) ≤ 1 / 128 := by
  have hNpos : 0 < N := by omega
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have hPole := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic N (by omega)
  have hPole_match : ∀ h : ℕ,
      (if Even h then 2 * C0 * ∑ d ∈ (h / 2).divisors,
        (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) else 0) else 0) *
        FF ((h : ℝ) / (N : ℝ)) =
      (if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) := by
    intro h
    by_cases hh : h = 0
    · subst hh; simp [FF]
    · have hh0 : 0 < h := Nat.pos_of_ne_zero hh
      by_cases he : Even h
      · simp only [he, hh0, and_self, ite_true]
        rw [SS_arith_eq h hh0 he]
      · simp [he]
  have hts : (∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) =
      ∑' h : ℕ, (if Even h then 2 * C0 * ∑ d ∈ (h / 2).divisors,
        (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) else 0) else 0) *
        FF ((h : ℝ) / (N : ℝ)) :=
    tsum_congr fun h => (hPole_match h).symm
  rw [hts]
  have h2 := hPole.2
  dsimp only at h2
  have h2' : |(∑' h : ℕ, (if Even h then 2 * C0 * ∑ d ∈ (h / 2).divisors,
      (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) else 0) else 0) *
      FF ((h : ℝ) / (N : ℝ))) - (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)| ≤
      20 * Real.exp 20 * (1 + Real.log (N : ℝ)) := by
    simpa only [C0, FF, wR, sincR, mul_assoc] using h2
  exact (div_le_div_of_nonneg_right h2' hφ0.le).trans (pole_budget N hN)

private lemma step_induction (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (N : ℕ) (hN : 4000000000000000000 ≤ N) (hPrinc_sum : Summable (weightR N)) :
    ((∑ q ∈ N.divisors, TqDef N q).re) / ((N : ℝ) * (N.totient : ℝ)) ≤ massR N + 1 / 32 := by
  have hNpos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have hInd := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic N hN
  have hTq_sum : ∀ q ∈ N.divisors,
      Summable (fun p : ℕ × ℕ => (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2) := by
    intro q hq
    have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
    by_cases hq1 : q = 1
    · subst hq1
      simp_rw [coeff_one, mul_one]
      exact Complex.ofRealCLM.summable hPrinc_sum
    · by_cases hq2 : q = 2
      · subst hq2
        simp_rw [coeff_two, mul_zero]
        exact summable_zero
      · have hq3 : 3 ≤ q := by omega
        letI : NeZero q := ⟨hqpos.ne'⟩
        have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
          hGRH N q hN2 hq3 η hη hη1
        refine hM.2.1.congr fun p => ?_
        simp only [DeletedPrimeProjection.K, dite_eq_right hqpos.ne', weightR, wC, wR, sincR,
          Complex.ofReal_re]
  have hswap : (∑ q ∈ N.divisors, TqDef N q) =
      ∑' p : ℕ × ℕ, (weightR N p : ℂ) * (∑ q ∈ N.divisors, DeletedPrimeProjection.K q p.1 p.2) := by
    dsimp only [TqDef]
    rw [← Summable.tsum_finsetSum (fun q hq => hTq_sum q hq)]
    refine tsum_congr fun p => ?_
    rw [Finset.mul_sum]
  have hproj : ∀ p : ℕ × ℕ,
      (weightR N p : ℂ) * (∑ q ∈ N.divisors, DeletedPrimeProjection.K q p.1 p.2) =
        (((if (p.1 * p.2).Coprime N ∧ p.1 + p.2 = N then (N.totient : ℝ) * weightR N p else 0) +
          (N.totient : ℝ) *
            (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
              ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) *
                weightR N p) : ℝ) : ℂ) := by
    rintro ⟨m, n⟩
    dsimp only
    rw [DeletedPrimeProjection.assembled N hNpos m n]
    by_cases hcop : (m * n).Coprime N
    · have hc := congrArg (fun x : ℝ => (x : ℂ)) (coprime_term_eq N m n hNpos hcop)
      simp only [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_natCast,
        Complex.ofReal_zero] at hc
      rw [hc, ite_eq_left (Or.inl hcop), mul_zero, add_zero]
      by_cases hsum : m + n = N
      · rw [ite_eq_left hsum, ite_eq_left ⟨hcop, hsum⟩]
        push_cast; rfl
      · rw [ite_eq_right hsum, ite_eq_right (fun h : (m * n).Coprime N ∧ m + n = N => hsum h.2)]
        simp
    · by_cases hdvd : DeletedPrimeProjection.strip N (m * n) ∣ m + n
      · have hφ0C : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
        simp [hcop, hdvd]
        field_simp [hφ0C]
      · simp [hcop, hdvd]
  have hcop_lem := coprime_sum_le_mass N hNpos
  have hex_eq : (fun p : ℕ × ℕ =>
      if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
        ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p) =
      fun p : ℕ × ℕ =>
        if (p.1 * p.2).Coprime N ∨ ¬ (∏ d ∈ N.primeFactors.filter (fun d => ¬ d ∣ p.1 * p.2), d ^ N.factorization d) ∣ p.1 + p.2 then 0 else
          (((∏ d ∈ N.primeFactors.filter (fun d => ¬ d ∣ p.1 * p.2), d ^ N.factorization d).totient : ℝ) / (N.totient : ℝ)) *
            Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
            wR (((p.1 : ℝ) + (p.2 : ℝ)) / N) *
            ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 := by
    funext p
    unfold DeletedPrimeProjection.strip weightR
    split_ifs <;> ring
  have hex_sum : Summable (fun p : ℕ × ℕ =>
      (N.totient : ℝ) * (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
        ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p)) := by
    have hs := hInd.1.mul_left (N.totient : ℝ)
    refine hs.congr fun p => ?_
    dsimp only
    rw [congrFun hex_eq p]
    rfl
  have hre_eq : (∑ q ∈ N.divisors, TqDef N q).re =
      (∑' p : ℕ × ℕ, if (p.1 * p.2).Coprime N ∧ p.1 + p.2 = N then (N.totient : ℝ) * weightR N p else 0) +
      (N.totient : ℝ) * (∑' p : ℕ × ℕ,
        if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
          ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p) := by
    rw [hswap]
    simp_rw [hproj]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re, Summable.tsum_add hcop_lem.1 hex_sum, tsum_mul_left]
  rw [hre_eq, add_div]
  have h1 : (∑' p : ℕ × ℕ, if (p.1 * p.2).Coprime N ∧ p.1 + p.2 = N then (N.totient : ℝ) * weightR N p else 0) /
      ((N : ℝ) * (N.totient : ℝ)) ≤ massR N := by
    rw [div_le_iff₀ (mul_pos hNR0 hφ0)]
    linarith [hcop_lem.2]
  have h2 : ((N.totient : ℝ) * (∑' p : ℕ × ℕ,
      if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
        ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p)) /
      ((N : ℝ) * (N.totient : ℝ)) ≤ 1 / 32 := by
    rw [mul_comm (N : ℝ) (N.totient : ℝ), mul_div_mul_left _ _ hφ0.ne', hex_eq]
    exact hInd.2
  linarith

private lemma step_T_split (N : ℕ) (hNpos : 0 < N) :
    (∑ q ∈ N.divisors, TqDef N q) =
      ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) + ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), TqDef N q := by
  let D : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q)
  have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hNpos.ne'
  have hT1 : TqDef N 1 = ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) := by
    dsimp only [TqDef]
    simp_rw [coeff_one, mul_one]
    rw [Complex.ofReal_tsum]
  have hT2 : TqDef N 2 = 0 := by
    dsimp only [TqDef]
    simp_rw [coeff_two, mul_zero, tsum_zero]
  rw [← hT1, ← Finset.add_sum_erase _ _ h1mem]
  congr 1
  by_cases h2mem : 2 ∈ N.divisors.erase 1
  · rw [← Finset.add_sum_erase _ _ h2mem, hT2, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_erase, Finset.mem_filter, D]
    constructor
    · rintro ⟨hq2, hq1, hqN⟩
      have hq0 := Nat.pos_of_mem_divisors hqN
      exact ⟨hqN, by omega⟩
    · rintro ⟨hqN, hq3⟩
      exact ⟨by omega, by omega, hqN⟩
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_erase, Finset.mem_filter, D]
    constructor
    · rintro ⟨hq1, hqN⟩
      have hq0 := Nat.pos_of_mem_divisors hqN
      have hq2 : q ≠ 2 := fun h => h2mem (Finset.mem_erase.mpr ⟨by omega, h ▸ hqN⟩)
      exact ⟨hqN, by omega⟩
    · rintro ⟨hqN, hq3⟩
      exact ⟨by omega, hqN⟩

private lemma step_integrability_and_decomp (hGRH : GouRatioBounds.GRH)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (N : ℕ) (hN2 : 2 ≤ N) :
    let D := N.divisors.filter (fun q => 3 ≤ q)
    (∀ q ∈ D, Integrable (fMainDef N η q)) ∧
    (∀ q ∈ D, Integrable (fReflDef N η q)) ∧
    (∀ q ∈ D, Integrable (fDirDef N η q)) ∧
    (∀ q ∈ D, Integrable (fResDef N η q)) ∧
    (∑ q ∈ D, TqDef N q) =
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fMainDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fReflDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fDirDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fResDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  intro D
  have hNpos : 0 < N := by omega
  have hpt_decomp : ∀ q ∈ D, ∀ p : ℝ × ℝ,
      fInvDef N η q p = fMainDef N η q p + fReflDef N η q p + fDirDef N η q p + fResDef N η q p := by
    intro q hq p
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    simp only [fInvDef, fMainDef, fReflDef, fDirDef, fResDef, dite_eq_right hq0]
    rw [mixed_F_eq hGRH q hq3 hη hη1 (lineC η p.1) (lineC η p.2) (lineC_re η p.1) (lineC_re η p.2),
      GouBarnesKernel.parity_decomposition q (lineC η p.1) (lineC η p.2)]
    ring
  have hfInv_prop : ∀ q ∈ D,
      Integrable (fInvDef N η q) ∧
      (∫ p : ℝ × ℝ, fInvDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = TqDef N q := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
      hGRH N q hN2 hq3 η hη hη1
    have hfeq : (fun p : ℝ × ℝ =>
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) * (deriv χ.LFunction (lineC η p.1) / χ.LFunction (lineC η p.1)) *
              (deriv (star χ).LFunction (lineC η p.2) / (star χ).LFunction (lineC η p.2))) =
        fInvDef N η q := by
      funext p
      simp only [fInvDef, dite_eq_right hq0, GouLogDerivative.logRatioSum, GouParityRecovery.prim,
        MulChar.star_eq_inv]
    have hgeq : (fun p : ℕ × ℕ => (weightR N p : ℂ) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)) =
        fun p : ℕ × ℕ => (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2 := by
      funext p
      simp only [DeletedPrimeProjection.K, dite_eq_right hq0]
    have h1 : Integrable (fInvDef N η q) := by
      rw [← hfeq]
      exact hM.1.congr (Eventually.of_forall fun _ => rfl)
    have h2 : (∫ p : ℝ × ℝ, fInvDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = TqDef N q := by
      dsimp only [TqDef]
      rw [← hfeq, ← hgeq]
      have hts_eq : (∑' p : ℕ × ℕ, (weightR N p : ℂ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)) =
          ∑' p : ℕ × ℕ, ((Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
            (wC (((p.1 : ℝ) + (p.2 : ℝ)) / N)).re *
            ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 : ℝ) : ℂ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q) := by
        refine tsum_congr fun p => ?_
        simp only [weightR, wC, Complex.ofReal_re]
      rw [hts_eq]
      exact hM.2.2
    exact ⟨h1, h2⟩
  have hfMain_int : ∀ q ∈ D, Integrable (fMainDef N η q) := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hm := (main_term_barnes_reduction N q hN2 hq3 hη hη1).1
    refine hm.congr (Eventually.of_forall fun p => ?_)
    simp only [fMainDef, dite_eq_right hq0]
  have hfRefl_int : ∀ q ∈ D, Integrable (fReflDef N η q) := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hbase := integrable_reflected_combo q hq3 hη hη1
      (((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) / 2)
      (((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) / 2)
    refine (integrable_pow_mul (η := η) hNpos hbase).congr (Eventually.of_forall fun p => ?_)
    simp only [fReflDef, dite_eq_right hq0, GouWeightedDecay.deltaMain, GouWeightedDecay.sumX]
    ring
  have hfDir_int : ∀ q ∈ D, Integrable (fDirDef N η q) := by
    intro q _
    refine (integrable_pow_mul (η := η) hNpos (integrable_direct_q q hη hη1)).congr
      (Eventually.of_forall fun p => ?_)
    dsimp only [fDirDef]; ring
  have hfRes_int : ∀ q ∈ D, Integrable (fResDef N η q) := by
    intro q hq
    have heq : fResDef N η q = fun p => fInvDef N η q p - fMainDef N η q p - fReflDef N η q p - fDirDef N η q p := by
      funext p; linear_combination -(hpt_decomp q hq p)
    rw [heq]
    exact (((hfInv_prop q hq).1.sub (hfMain_int q hq)).sub (hfRefl_int q hq)).sub (hfDir_int q hq)
  refine ⟨hfMain_int, hfRefl_int, hfDir_int, hfRes_int, ?_⟩
  have hper : ∀ q ∈ D,
      (∫ p : ℝ × ℝ, fInvDef N η q p) =
        (∫ p : ℝ × ℝ, fMainDef N η q p) + (∫ p : ℝ × ℝ, fReflDef N η q p) +
        (∫ p : ℝ × ℝ, fDirDef N η q p) + (∫ p : ℝ × ℝ, fResDef N η q p) := by
    intro q hq
    have heq : fInvDef N η q = fun p => fMainDef N η q p + fReflDef N η q p + fDirDef N η q p + fResDef N η q p :=
      funext (hpt_decomp q hq)
    have h12 : Integrable (fun p : ℝ × ℝ => fMainDef N η q p + fReflDef N η q p) :=
      (hfMain_int q hq).add (hfRefl_int q hq)
    have h123 : Integrable (fun p : ℝ × ℝ => fMainDef N η q p + fReflDef N η q p + fDirDef N η q p) :=
      h12.add (hfDir_int q hq)
    rw [heq]
    dsimp only
    rw [integral_add h123 (hfRes_int q hq), integral_add h12 (hfDir_int q hq),
      integral_add (hfMain_int q hq) (hfRefl_int q hq)]
  calc
    (∑ q ∈ D, TqDef N q) = ∑ q ∈ D, (∫ p : ℝ × ℝ, fInvDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun q hq => (hfInv_prop q hq).2.symm
    _ = (∑ q ∈ D, ∫ p : ℝ × ℝ, fInvDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_div]
    _ = (∑ q ∈ D, ((∫ p : ℝ × ℝ, fMainDef N η q p) + (∫ p : ℝ × ℝ, fReflDef N η q p) +
          (∫ p : ℝ × ℝ, fDirDef N η q p) + (∫ p : ℝ × ℝ, fResDef N η q p))) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl hper]
    _ = _ := by
      simp only [Finset.sum_add_distrib, add_div]

private lemma step_main_eval {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (N : ℕ) (hN2 : 2 ≤ N) (hEven : Even N) :
    let D := N.divisors.filter (fun q => 3 ≤ q)
    (∑ q ∈ D, ∫ p : ℝ × ℝ, fMainDef N η q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      ((SS N * (Real.pi / 8) -
        (∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) /
          (N.totient : ℝ) : ℝ) : ℂ) := by
  intro D
  have hNpos : 0 < N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have hMC := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
    N hN2 hEven (2 * η) (by linarith) (by linarith)
  have hterm_int : ∀ q ∈ D, Integrable (fun y : ℝ =>
      (GouConductorProjection.count q : ℂ) *
        ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    exact (main_term_barnes_reduction N q hN2 hq3 hη hη1).2.1
  have hsum_barnes :
      (∑ q ∈ D, (∫ p : ℝ × ℝ, fMainDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) =
        (N : ℂ) * ((∫ y : ℝ,
          (∑ q ∈ D,
            (GouConductorProjection.count q : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
          ((2 * Real.pi : ℝ) : ℂ)) := by
    calc
      (∑ q ∈ D, (∫ p : ℝ × ℝ, fMainDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
          = ∑ q ∈ D, (N : ℂ) * ((∫ y : ℝ,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                ((Real.pi / 8 : ℝ) : ℂ) *
                mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
              ((2 * Real.pi : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
            have hq0 : q ≠ 0 := by omega
            letI : NeZero q := ⟨hq0⟩
            have hb := (main_term_barnes_reduction N q hN2 hq3 hη hη1).2.2
            rw [← hb]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            simp only [fMainDef, dite_eq_right hq0]
      _ = (N : ℂ) * ((∑ q ∈ D, ∫ y : ℝ,
            (GouConductorProjection.count q : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
            ((2 * Real.pi : ℝ) : ℂ)) := by
            rw [← Finset.mul_sum, Finset.sum_div]
      _ = _ := by
            rw [← integral_finset_sum' D _ hterm_int]
            congr 2
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp only [Finset.sum_mul]
  have hMC_int_eq :
      (∫ y : ℝ,
        (∑ q ∈ D,
          (GouConductorProjection.count q : ℂ) *
            ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          ((Real.pi / 8 : ℝ) : ℂ) *
          mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) =
      ∫ y : ℝ,
        (∑ q ∈ D,
          (GouConductorProjection.count q : ℂ) *
            ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            (((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
                (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) /
                  (1 - 1 / (p : ℂ)) ^ 2 else 1) *
              (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1))))) *
          ((Real.pi / 8 : ℝ) : ℂ) *
          mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) rfl
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    rw [K_main_eq_D q hq3]
  have hMC_tsum_eq :
      ((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0 : ℝ) : ℂ) =
        ∑' h : ℕ, if 0 < h ∧ Even h then
          (SS h : ℂ) * (((Real.pi / 8) * ((h : ℝ) / (N : ℝ)) ^ 2 * (wC ((h : ℝ) / (N : ℝ))).re : ℝ) : ℂ)
        else 0 := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun h => ?_
    split_ifs
    · simp only [FF, wC, Complex.ofReal_re, Complex.ofReal_mul]
    · simp
  have hMC_eq :
      (∫ y : ℝ,
        (∑ q ∈ D,
          (GouConductorProjection.count q : ℂ) *
            ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          ((Real.pi / 8 : ℝ) : ℂ) *
          mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
        ((2 * Real.pi : ℝ) : ℂ) +
      ((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0 : ℝ) : ℂ) =
      (((N.totient : ℝ) * SS N * (Real.pi / 8) : ℝ) : ℂ) := by
    rw [hMC_int_eq, hMC_tsum_eq]
    exact hMC.2.2
  have hdiv_step :
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fMainDef N η q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ((∑ q ∈ D, (∫ p : ℝ × ℝ, fMainDef N η q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))) /
          (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_div, div_div]
    congr 1; push_cast; ring
  rw [hdiv_step, hsum_barnes]
  have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
  have hsub := eq_sub_of_add_eq hMC_eq
  rw [hsub]
  push_cast
  field_simp [hNC, hφC]

private lemma step_refl_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (hfRefl_int : ∀ q ∈ N.divisors.filter (fun q => 3 ≤ q), Integrable (fReflDef N η q)) :
    let D := N.divisors.filter (fun q => 3 ≤ q)
    ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fReflDef N η q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 3 / 32 := by
  intro D
  have hNpos : 0 < N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have h2pi2_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hsum_int : (∑ q ∈ D, ∫ p : ℝ × ℝ, fReflDef N η q p) =
      ∫ p : ℝ × ℝ, (N : ℂ) * reflF N (2 * η) p := by
    rw [← integral_finset_sum' D _ hfRefl_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    exact sum_deltaMain_eq_reflF N hNpos hη hη1 p
  rw [hsum_int, integral_const_mul]
  have hcancel :
      ((N : ℂ) * ∫ p : ℝ × ℝ, reflF N (2 * η) p) /
        (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      (∫ p : ℝ × ℝ, reflF N (2 * η) p) /
        (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
    have hden2 : (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hφ0 h2pi2_pos).ne'
    push_cast at hden2 ⊢
    field_simp [hNC, hden2]
  rw [hcancel]
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityEndpoint
    N hN (2 * η) (by linarith) (by linarith)

private lemma step_dir_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (hfDir_int : ∀ q ∈ N.divisors.filter (fun q => 3 ≤ q), Integrable (fDirDef N η q)) :
    let D := N.divisors.filter (fun q => 3 ≤ q)
    ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fDirDef N η q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 2 ^ 18 := by
  intro D
  have hDP := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal N hN η hη hη1
  have hsum_int : (∑ q ∈ D, ∫ p : ℝ × ℝ, fDirDef N η q p) =
      ∫ p : ℝ × ℝ,
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
          (∑ q ∈ D, (ΔR q : ℂ) * PC q (lineC η p.1 + lineC η p.2)) := by
    rw [← integral_finset_sum' D _ hfDir_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [fDirDef, ΔR_cast, ← Finset.mul_sum]
  rw [hsum_int]
  have heq : (∫ p : ℝ × ℝ,
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
          (∑ q ∈ D, (ΔR q : ℂ) * PC q (lineC η p.1 + lineC η p.2))) /
        (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      -(((∑' n : ℕ, if ((∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n)) then 0 else
          ((n : ℝ) / (N : ℝ)) * wR (2 * (n : ℝ) / (N : ℝ)) *
            (ArithmeticFunction.vonMangoldt n) ^ 2) /
        ((N : ℝ) * (N.totient : ℝ)) : ℝ) : ℂ) := hDP.2.1
  have hloss_nn : 0 ≤ (∑' n : ℕ, if ((∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n)) then 0 else
      ((n : ℝ) / (N : ℝ)) * wR (2 * (n : ℝ) / (N : ℝ)) *
        (ArithmeticFunction.vonMangoldt n) ^ 2) / ((N : ℝ) * (N.totient : ℝ)) := hDP.2.2.1
  rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hloss_nn]
  exact hDP.2.2.2

private lemma step_res_bound (hGRH : GouRatioBounds.GRH)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hext : (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 + (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 ≤ 1 / 64)
    (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (hfRes_int : ∀ q ∈ N.divisors.filter (fun q => 3 ≤ q), Integrable (fResDef N η q))
    (hint : (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in {p | |p.1| ≤ HQ q ∧ |p.2| ≤ HQ q},
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
              WC (lineC η p.1) (lineC η p.2) *
                (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2) -
                  ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                    GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2) -
                  GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2))) 0) 0‖) ≤ 3 / 32) :
    let D := N.divisors.filter (fun q => 3 ≤ q)
    ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fResDef N η q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 3 / 32 + 1 / 64 := by
  intro D
  have hNpos : 0 < N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have h2pi2_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have h2pi2_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hDen_pos : (0 : ℝ) < (N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 := by positivity
  have hSE := shortened_exterior_of_GRH hGRH hη hη1 N hN
  have hDE := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior η hη hη1 N hN
  let boxQ : ℕ → Set (ℝ × ℝ) := fun q => {p : ℝ × ℝ | |p.1| ≤ HQ q ∧ |p.2| ≤ HQ q}
  let extQ : ℕ → Set (ℝ × ℝ) := fun q => {p : ℝ × ℝ | HQ q < |p.1| ∨ HQ q < |p.2|}
  have hcompl (q : ℕ) : (boxQ q)ᶜ = extQ q := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, boxQ, extQ, not_and_or, not_le]
  have hmeas_box (q : ℕ) : MeasurableSet (boxQ q) := by
    have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ HQ q} :=
      isClosed_le (continuous_abs.comp continuous_fst) continuous_const |>.measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ HQ q} :=
      isClosed_le (continuous_abs.comp continuous_snd) continuous_const |>.measurableSet
    exact h1.inter h2
  have hnorm_Npow (p : ℝ × ℝ) : ‖(N : ℂ) ^ (lineC η p.1 + lineC η p.2)‖ = (N : ℝ) ^ (1 + 2 * η) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
    congr 1; simp [lineC_re]; ring
  have hper_q : ∀ q ∈ D,
      ‖∫ p : ℝ × ℝ, fResDef N η q p‖ ≤
        (N : ℝ) ^ (1 + 2 * η) *
          ((if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in boxQ q,
                ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
                  WC (lineC η p.1) (lineC η p.2) *
                    (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                        GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2))) 0) 0‖) +
          (if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in extQ q,
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                    GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
          (∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    rw [← integral_add_compl (hmeas_box q) (hfRes_int q hq), hcompl q]
    have htri := norm_add_le (∫ p in boxQ q, fResDef N η q p) (∫ p in extQ q, fResDef N η q p)
    have hbox_le : ‖∫ p in boxQ q, fResDef N η q p‖ ≤
        (N : ℝ) ^ (1 + 2 * η) *
          (∫ p : ℝ × ℝ in boxQ q,
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
              WC (lineC η p.1) (lineC η p.2) *
                (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2) -
                  ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                    GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2) -
                  GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2))) 0) 0‖) := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hmeas_box q) fun p _ => ?_
      simp only [fResDef, dite_eq_right hq0, norm_mul, hnorm_Npow]
    have hext_le : ‖∫ p in extQ q, fResDef N η q p‖ ≤
        (N : ℝ) ^ (1 + 2 * η) *
          ((∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
            (∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) := by
      have hint_a : Integrable (fun p : ℝ × ℝ =>
          ‖WC (lineC η p.1) (lineC η p.2) *
            GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖) := by
        have ha := (actual_exterior_bound hGRH hη hη1 q hq3).1
        exact ha.norm.congr (Eventually.of_forall fun _ => rfl)
      have hint_r : Integrable (fun p : ℝ × ℝ =>
          ‖WC (lineC η p.1) (lineC η p.2) *
            GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
            GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) := by
        have hr := integrable_reflected_combo q hq3 hη hη1
          (GouMainAnalytic.Me q 0 : ℂ) (-(GouMainAnalytic.Me q 1 : ℂ))
        exact hr.norm.congr (Eventually.of_forall fun p => by
          dsimp only [GouMainParity.signedH]; congr 1; ring)
      have hint_d : Integrable (fun p : ℝ × ℝ =>
          ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) :=
        (integrable_direct_q q hη hη1).norm
      have hdom_ext : IntegrableOn (fun p : ℝ × ℝ =>
          (N : ℝ) ^ (1 + 2 * η) *
            ((‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖))
          (extQ q) :=
        (((hint_a.add hint_r).add hint_d).const_mul _).integrableOn
      have hpt_ext : ∀ p : ℝ × ℝ, ‖fResDef N η q p‖ ≤
          (N : ℝ) ^ (1 + 2 * η) *
            ((‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) := by
        intro p
        simp only [fResDef, dite_eq_right hq0]
        rw [norm_mul, hnorm_Npow,
          mixed_F_eq hGRH q hq3 hη hη1 (lineC η p.1) (lineC η p.2) (lineC_re η p.1) (lineC_re η p.2)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNR0.le _)
        have hrew : WC (lineC η p.1) (lineC η p.2) *
            (GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2) -
              ΔC q * PC q (lineC η p.1 + lineC η p.2) -
              GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)) =
            (WC (lineC η p.1) (lineC η p.2) *
              GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2) -
            WC (lineC η p.1) (lineC η p.2) *
              GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
              GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)) -
            WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2) := by ring
        rw [hrew]
        have hns1 := norm_sub_le
          (WC (lineC η p.1) (lineC η p.2) *
            GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2) -
          WC (lineC η p.1) (lineC η p.2) *
            GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
            GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2))
          (WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2))
        have hns2 := norm_sub_le
          (WC (lineC η p.1) (lineC η p.2) *
            GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2))
          (WC (lineC η p.1) (lineC η p.2) *
            GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
            GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2))
        linarith
      calc
        ‖∫ p in extQ q, fResDef N η q p‖ ≤ ∫ p in extQ q, ‖fResDef N η q p‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ p in extQ q, (N : ℝ) ^ (1 + 2 * η) *
              ((‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
                ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) :=
          integral_mono (hfRes_int q hq).norm.integrableOn hdom_ext hpt_ext
        _ = (N : ℝ) ^ (1 + 2 * η) *
              ((∫ p in extQ q,
                  ‖WC (lineC η p.1) (lineC η p.2) *
                    GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                  ‖WC (lineC η p.1) (lineC η p.2) *
                    GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                    GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
                (∫ p in extQ q,
                  ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) := by
          have hint_ar : Integrable (fun p : ℝ × ℝ =>
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) :=
            hint_a.add hint_r
          rw [integral_const_mul, integral_add hint_ar.integrableOn hint_d.integrableOn]
    rw [dite_eq_right hq0, dite_eq_right hq0]
    linarith
  have hSE_match :
      (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
        (∑ q ∈ D, if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) ≤
      (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
    have hsum_eq :
        (∑ q ∈ D, if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) =
        ∑ q ∈ D, if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in outsideC (30 * Real.log (2 * (q : ℝ)) + 60),
            ‖WC (lineC η p.1) (lineC η p.2) * Ssum q (lineC η p.1) (lineC η p.2)‖ +
            ‖WC (lineC η p.1) (lineC η p.2) *
              (((Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
                  χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ 0)).card : ℂ) *
                GouMainAnalytic.X q 0 (lineC η p.1) * GouMainAnalytic.X q 0 (lineC η p.2) -
              ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
                  χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ 1)).card : ℂ) *
                GouMainAnalytic.X q 1 (lineC η p.1) * GouMainAnalytic.X q 1 (lineC η p.2)) *
              (GouMainAnalytic.Z q (2 - lineC η p.1 - lineC η p.2) *
                GouMainAnalytic.Z q (lineC η p.1 + lineC η p.2) *
                GouEulerStrip.A q (1 - lineC η p.2) (1 - lineC η p.1) (lineC η p.1) (lineC η p.2) /
                (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2)‖ := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [dite_eq_right hq0]
        letI : NeZero q := ⟨hq0⟩
        have hm_ext : MeasurableSet (extQ q) := by rw [← hcompl q]; exact (hmeas_box q).compl
        refine setIntegral_congr_fun hm_ext fun p _ => ?_
        refine congrArg₂ (· + ·) rfl (congrArg norm ?_)
        rw [K_eq_kernel]
        simp only [GouMainParity.signedH, num_eq_Me]
    rw [hsum_eq]
    exact hSE
  have hDE_match :
      (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
        (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
          ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) ≤
      (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 := hDE
  have hpow_split : (N : ℝ) ^ (1 + 2 * η) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) =
      (1 / (2 * Real.pi) ^ 2) * ((N : ℝ) ^ (2 * η) / (N.totient : ℝ)) := by
    rw [Real.rpow_add hNR0, Real.rpow_one]
    field_simp [hNR0.ne', hφ0.ne', h2pi2_pos.ne']
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hDen_pos.le]
  calc
    ‖∑ q ∈ D, ∫ p : ℝ × ℝ, fResDef N η q p‖ / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2)
        ≤ (∑ q ∈ D, ‖∫ p : ℝ × ℝ, fResDef N η q p‖) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) hDen_pos.le
    _ ≤ (N : ℝ) ^ (1 + 2 * η) *
          ((∑ q ∈ D, if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in boxQ q,
                ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
                  WC (lineC η p.1) (lineC η p.2) *
                    (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                        GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2))) 0) 0‖) +
          (∑ q ∈ D, if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in extQ q,
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                    GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
          (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) /
          ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ hDen_pos.le
        have hs := Finset.sum_le_sum hper_q
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
        exact hs
    _ = (1 / (2 * Real.pi) ^ 2) *
          ((N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
            (∑ q ∈ D, if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in boxQ q,
                ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
                  WC (lineC η p.1) (lineC η p.2) *
                    (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                        GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2))) 0) 0‖) +
          (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
            (∑ q ∈ D, if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in extQ q,
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                    GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
          (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
            (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) := by
        rw [mul_div_right_comm, hpow_split]
        ring
    _ ≤ (1 / (2 * Real.pi) ^ 2) * (3 / 32 + 1 / 64) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hint, hSE_match, hDE_match, hext]
    _ ≤ 1 * (3 / 32 + 1 / 64) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_one_of_le₀ h2pi2_ge1 h2pi2_pos.le
    _ = 3 / 32 + 1 / 64 := one_mul _

lemma main_assembly
    (hGRH : GouRatioBounds.GRH)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hext : (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 + (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 ≤ 1 / 64)
    (N : ℕ) (hN : 4000000000000000000 ≤ N) (hEven : Even N)
    (hint : (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in {p | |p.1| ≤ HQ q ∧ |p.2| ≤ HQ q},
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
              WC (lineC η p.1) (lineC η p.2) *
                (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2) -
                  ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                    GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2) -
                  GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                    (lineC η p.1) (lineC η p.2))) 0) 0‖) ≤ 3 / 32) :
    SS N * (Real.pi / 8) - massR N ≤ 3 / 8 := by
  have hNpos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  let D : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q)
  obtain ⟨hPrinc_sum, hPrinc_err⟩ := step_principal hGRH N hN
  have hPole_err := step_pole N hN
  have hT_total := step_induction hGRH hη hη1 N hN hPrinc_sum
  have hT_split := step_T_split N hNpos
  obtain ⟨_, hfRefl_int, hfDir_int, hfRes_int, hsum_ident⟩ :=
    step_integrability_and_decomp hGRH hη hη1 N hN2
  have hMain_eval := step_main_eval hη hη1 N hN2 hEven
  have hRefl_bound := step_refl_bound hη hη1 N hN hfRefl_int
  have hDir_bound := step_dir_bound hη hη1 N hN hfDir_int
  have hRes_bound := step_res_bound hGRH hη hη1 hext N hN hfRes_int hint
  have hdiv_all :
      (∑ q ∈ N.divisors, TqDef N q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
        ((SS N * (Real.pi / 8) : ℝ) : ℂ) +
        ((((∑' p : ℕ × ℕ, weightR N p) - (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)) /
          ((N : ℝ) * (N.totient : ℝ)) : ℝ) : ℂ) -
        ((((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
          (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)) / (N.totient : ℝ) : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fReflDef N η q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fDirDef N η q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fResDef N η q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    rw [hT_split, hsum_ident]
    have hdiv_split (X : ℂ) :
        X / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
          X / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      rw [div_div]; congr 1; push_cast; ring
    simp only [add_div, hdiv_split, hMain_eval]
    push_cast
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
    have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
    field_simp [hNC, hφC]
    ring
  have hre_all := congrArg Complex.re hdiv_all
  have hre_lhs : ((∑ q ∈ N.divisors, TqDef N q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ)).re =
      ((∑ q ∈ N.divisors, TqDef N q).re) / ((N : ℝ) * (N.totient : ℝ)) := by
    rw [Complex.div_ofReal_re]
  rw [hre_lhs] at hre_all
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre_all
  have hE1 : |((∑' p : ℕ × ℕ, weightR N p) - (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)) /
      ((N : ℝ) * (N.totient : ℝ))| ≤ 1 / 8 := by
    rwa [abs_div, abs_of_pos (mul_pos hNR0 hφ0)]
  have hE2 : |((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
      (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)) / (N.totient : ℝ)| ≤ 1 / 128 := by
    rwa [abs_div, abs_of_pos hφ0]
  have hE3 : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fReflDef N η q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 3 / 32 :=
    (Complex.abs_re_le_norm _).trans hRefl_bound
  have hE4 : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fDirDef N η q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 2 ^ 18 :=
    (Complex.abs_re_le_norm _).trans hDir_bound
  have hE5 : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fResDef N η q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 3 / 32 + 1 / 64 :=
    (Complex.abs_re_le_norm _).trans hRes_bound
  have hE1' := abs_le.mp hE1
  have hE2' := abs_le.mp hE2
  have hE3' := abs_le.mp hE3
  have hE4' := abs_le.mp hE4
  have hE5' := abs_le.mp hE5
  linarith

private lemma Bq_eq_B (q : ℕ) (a b s t : ℂ) :
    GouMainAnalytic.Z q (s + t) *
      (if a + t = 1 then 0 else (GouMainAnalytic.Z q (a + t))⁻¹) *
      (if b + s = 1 then 0 else (GouMainAnalytic.Z q (b + s))⁻¹) *
      GouEulerStrip.A q a b s t = GouMainAnalytic.B q a b s t := by
  unfold GouMainAnalytic.B
  rw [← invq_eq_invZetaQ, ← invq_eq_invZetaQ]

private lemma signedR_eq_parityRatio (q : ℕ) [NeZero q] (a b s t : ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      χ (-1 : ZMod q) * (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))) =
    GouParityRecovery.parityRatio q a b s t := by
  simp only [GouParityRecovery.parityRatio, GouParityRecovery.prim, MulChar.star_eq_inv]

lemma F_match_pointwise (q : ℕ) [NeZero q] (s t u v : ℂ) :
    let a := s + u
    let b := t + v
    let Bq := fun a b s t : ℂ =>
      GouMainAnalytic.Z q (s + t) *
        (if a + t = 1 then 0 else (GouMainAnalytic.Z q (a + t))⁻¹) *
        (if b + s = 1 then 0 else (GouMainAnalytic.Z q (b + s))⁻¹) *
        GouEulerStrip.A q a b s t
    WC s t *
      ((∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))) -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) * GouMainAnalytic.Z q (a + b) * Bq a b s t -
        GouMainParity.signedH q a b * GouMainAnalytic.Z q (2 - a - b) * Bq (1 - b) (1 - a) s t) =
    WC s t *
      (GouParityRecovery.parityRatio q a b s t -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          GouDirectKernelBound.directPiece q a b s t -
        GouResidualIdentification.reflectedPiece q a b s t) := by
  intro a b Bq
  have hB1 : Bq a b s t = GouMainAnalytic.B q a b s t := Bq_eq_B q a b s t
  have hB2 : Bq (1 - b) (1 - a) s t = GouMainAnalytic.B q (1 - b) (1 - a) s t :=
    Bq_eq_B q (1 - b) (1 - a) s t
  rw [signedR_eq_parityRatio, hB1, hB2]
  unfold GouDirectKernelBound.directPiece GouResidualIdentification.reflectedPiece
  ring

end
end SqrtPointwiseDeficitAssembly

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPointwiseDeficitAssembly : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let C := fun (η : ℝ) (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (line η p.1) (line η p.2) u v) 0) 0‖
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      (2 : ℝ)^(-90 : ℝ)/η^2 + (2 : ℝ)^(-90 : ℝ)/η^3 ≤ 1/64 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          if hq : q = 0 then 0 else @C η q ⟨hq⟩) ≤ 3/32 →
      SS N*(Real.pi/8)-mass N ≤ 3/8) := by
  classical
  dsimp only
  intro hGRH η hη hη1 hext N hN hEven hint
  have hGRH' : GouRatioBounds.GRH := hGRH
  have hsum_eq :
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in {p | |p.1| ≤ SqrtPointwiseDeficitAssembly.HQ q ∧
              |p.2| ≤ SqrtPointwiseDeficitAssembly.HQ q},
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
              SqrtPointwiseActualTail.WC (SqrtPointwiseActualTail.lineC η p.1)
                  (SqrtPointwiseActualTail.lineC η p.2) *
                (GouParityRecovery.parityRatio q
                    (SqrtPointwiseActualTail.lineC η p.1 + u)
                    (SqrtPointwiseActualTail.lineC η p.2 + v)
                    (SqrtPointwiseActualTail.lineC η p.1)
                    (SqrtPointwiseActualTail.lineC η p.2) -
                  ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                    GouDirectKernelBound.directPiece q
                    (SqrtPointwiseActualTail.lineC η p.1 + u)
                    (SqrtPointwiseActualTail.lineC η p.2 + v)
                    (SqrtPointwiseActualTail.lineC η p.1)
                    (SqrtPointwiseActualTail.lineC η p.2) -
                  GouResidualIdentification.reflectedPiece q
                    (SqrtPointwiseActualTail.lineC η p.1 + u)
                    (SqrtPointwiseActualTail.lineC η p.2 + v)
                    (SqrtPointwiseActualTail.lineC η p.1)
                    (SqrtPointwiseActualTail.lineC η p.2))) 0) 0‖) =
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in {p | |p.1| ≤ 30 * Real.log (2 * (q : ℝ)) + 60 ∧
              |p.2| ≤ 30 * Real.log (2 * (q : ℝ)) + 60},
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
              SqrtPointwiseActualTail.WC (SqrtPointwiseActualTail.lineC η p.1)
                  (SqrtPointwiseActualTail.lineC η p.2) *
                ((∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                    χ (-1 : ZMod q) *
                      (χ.LFunction (SqrtPointwiseActualTail.lineC η p.1 + u) *
                        (star χ).LFunction (SqrtPointwiseActualTail.lineC η p.2 + v) /
                        (χ.LFunction (SqrtPointwiseActualTail.lineC η p.1) *
                          (star χ).LFunction (SqrtPointwiseActualTail.lineC η p.2)))) -
                  ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                    GouMainAnalytic.Z q ((SqrtPointwiseActualTail.lineC η p.1 + u) +
                      (SqrtPointwiseActualTail.lineC η p.2 + v)) *
                    (GouMainAnalytic.Z q (SqrtPointwiseActualTail.lineC η p.1 +
                        SqrtPointwiseActualTail.lineC η p.2) *
                      (if (SqrtPointwiseActualTail.lineC η p.1 + u) +
                          SqrtPointwiseActualTail.lineC η p.2 = 1 then 0 else
                        (GouMainAnalytic.Z q ((SqrtPointwiseActualTail.lineC η p.1 + u) +
                          SqrtPointwiseActualTail.lineC η p.2))⁻¹) *
                      (if (SqrtPointwiseActualTail.lineC η p.2 + v) +
                          SqrtPointwiseActualTail.lineC η p.1 = 1 then 0 else
                        (GouMainAnalytic.Z q ((SqrtPointwiseActualTail.lineC η p.2 + v) +
                          SqrtPointwiseActualTail.lineC η p.1))⁻¹) *
                      GouEulerStrip.A q (SqrtPointwiseActualTail.lineC η p.1 + u)
                        (SqrtPointwiseActualTail.lineC η p.2 + v)
                        (SqrtPointwiseActualTail.lineC η p.1)
                        (SqrtPointwiseActualTail.lineC η p.2)) -
                  GouMainParity.signedH q (SqrtPointwiseActualTail.lineC η p.1 + u)
                      (SqrtPointwiseActualTail.lineC η p.2 + v) *
                    GouMainAnalytic.Z q (2 - (SqrtPointwiseActualTail.lineC η p.1 + u) -
                      (SqrtPointwiseActualTail.lineC η p.2 + v)) *
                    (GouMainAnalytic.Z q (SqrtPointwiseActualTail.lineC η p.1 +
                        SqrtPointwiseActualTail.lineC η p.2) *
                      (if (1 - (SqrtPointwiseActualTail.lineC η p.2 + v)) +
                          SqrtPointwiseActualTail.lineC η p.2 = 1 then 0 else
                        (GouMainAnalytic.Z q ((1 - (SqrtPointwiseActualTail.lineC η p.2 + v)) +
                          SqrtPointwiseActualTail.lineC η p.2))⁻¹) *
                      (if (1 - (SqrtPointwiseActualTail.lineC η p.1 + u)) +
                          SqrtPointwiseActualTail.lineC η p.1 = 1 then 0 else
                        (GouMainAnalytic.Z q ((1 - (SqrtPointwiseActualTail.lineC η p.1 + u)) +
                          SqrtPointwiseActualTail.lineC η p.1))⁻¹) *
                      GouEulerStrip.A q (1 - (SqrtPointwiseActualTail.lineC η p.2 + v))
                        (1 - (SqrtPointwiseActualTail.lineC η p.1 + u))
                        (SqrtPointwiseActualTail.lineC η p.1)
                        (SqrtPointwiseActualTail.lineC η p.2)))) 0) 0‖) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp only [dite_eq_right hq0]
      letI : NeZero q := ⟨hq0⟩
      refine MeasureTheory.setIntegral_congr_fun ?_ fun p _ => ?_
      · have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ SqrtPointwiseDeficitAssembly.HQ q} :=
          isClosed_le (continuous_abs.comp continuous_fst) continuous_const |>.measurableSet
        have h2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ SqrtPointwiseDeficitAssembly.HQ q} :=
          isClosed_le (continuous_abs.comp continuous_snd) continuous_const |>.measurableSet
        exact h1.inter h2
      · exact congrArg norm
          (congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun v =>
            congrArg (fun g : ℂ → ℂ => deriv g 0) (funext fun u =>
              (SqrtPointwiseDeficitAssembly.F_match_pointwise q
                (SqrtPointwiseActualTail.lineC η p.1) (SqrtPointwiseActualTail.lineC η p.2) u v).symm)))
  have hint' :
      (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in {p | |p.1| ≤ SqrtPointwiseDeficitAssembly.HQ q ∧
                |p.2| ≤ SqrtPointwiseDeficitAssembly.HQ q},
              ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
                SqrtPointwiseActualTail.WC (SqrtPointwiseActualTail.lineC η p.1)
                    (SqrtPointwiseActualTail.lineC η p.2) *
                  (GouParityRecovery.parityRatio q
                      (SqrtPointwiseActualTail.lineC η p.1 + u)
                      (SqrtPointwiseActualTail.lineC η p.2 + v)
                      (SqrtPointwiseActualTail.lineC η p.1)
                      (SqrtPointwiseActualTail.lineC η p.2) -
                    ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                      GouDirectKernelBound.directPiece q
                      (SqrtPointwiseActualTail.lineC η p.1 + u)
                      (SqrtPointwiseActualTail.lineC η p.2 + v)
                      (SqrtPointwiseActualTail.lineC η p.1)
                      (SqrtPointwiseActualTail.lineC η p.2) -
                    GouResidualIdentification.reflectedPiece q
                      (SqrtPointwiseActualTail.lineC η p.1 + u)
                      (SqrtPointwiseActualTail.lineC η p.2 + v)
                      (SqrtPointwiseActualTail.lineC η p.1)
                      (SqrtPointwiseActualTail.lineC η p.2))) 0) 0‖) ≤ 3 / 32 := by
    rw [hsum_eq]
    exact hint
  exact SqrtPointwiseDeficitAssembly.main_assembly hGRH' η hη hη1 hext N hN hEven hint'
