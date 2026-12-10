import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.Core
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.Bridges
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.ActualTail24
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.SmallMain24
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.SmallDirect24
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.SmallReflected24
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
Pointwise deficit assembly with conductors 3 to 24 separated from the Ratios interior input.
Reuses the verified square-root route modules under the explicit GRH hypothesis (no extra axioms):
- Primitive Mellin inversion, direct parity exterior, principal endpoint (via RhSchoenfeldPsi),
  principal pole arithmetic, Mellin induction arithmetic, direct parity diagonal, reflected parity
  endpoint, main Barnes convolution, main contour projection, single-conductor main bound,
  finite primitive conductor actual budget assembly, shortened exterior assembly, and small-conductor
  main/parity budget scalar/shift infrastructure.
- Anchored log-derivative and actual tail bounds adapt `AlpogeRoutePostGrhAnchoredLogDerivative`
  and `AlpogeRouteRatiosSqrtMellinActualTail` to accept the explicit GRH hypothesis directly
  rather than depending on `Main`.
-/

namespace Cond25Assembly
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset

set_option maxHeartbeats 1500000 in
lemma main_assembly_cond25
    (hGRH : GouRatioBounds.GRH)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hext : (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 + (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 ≤ 1 / 64)
    (N : ℕ) (hN : 4000000000000000000 ≤ N) (hEven : Even N)
    (hint : (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
      (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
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
  have hGRH_anc : Cond25Anchored.GRH := hGRH
  have hNpos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have h2pi2_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have h2pi2_ge36 : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hDen_pos : (0 : ℝ) < (N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 := by positivity
  let D : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q)
  let Qs : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
  let Ql : Finset ℕ := N.divisors.filter (fun q => 25 ≤ q)
  have hQs_sub : Qs ⊆ D := by
    intro q hq
    obtain ⟨hqN, hq3, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqN, hq3⟩
  have hQl_sub : Ql ⊆ D := by
    intro q hq
    obtain ⟨hqN, hq25⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqN, by omega⟩
  have hdisj : Disjoint Qs Ql := by
    rw [Finset.disjoint_left]
    intro q hqs hql
    have h1 := (Finset.mem_filter.mp hqs).2.2
    have h2 := (Finset.mem_filter.mp hql).2
    omega
  have hunion : Qs ∪ Ql = D := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Qs, Ql, D]
    constructor
    · rintro (⟨hN', h3, _⟩ | ⟨hN', h25⟩)
      · exact ⟨hN', h3⟩
      · exact ⟨hN', by omega⟩
    · rintro ⟨hN', h3⟩
      by_cases h24 : q ≤ 24
      · exact Or.inl ⟨hN', h3, h24⟩
      · exact Or.inr ⟨hN', by omega⟩
  have hsplit_sum : ∀ {α : Type} [AddCommMonoid α] (f : ℕ → α),
      (∑ q ∈ D, f q) = (∑ q ∈ Qs, f q) + (∑ q ∈ Ql, f q) := by
    intro α _ f
    rw [← hunion, Finset.sum_union hdisj]

  -- 1. Principal endpoint (q = 1) using explicit GRH -> Schoenfeld -> SqrtPrincipalEndpoint.conclusion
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
  have hPrinc_err :
      |(∑' p : ℕ × ℕ, weightR N p) -
        (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)| / ((N : ℝ) * (N.totient : ℝ)) ≤ 1 / 8 := by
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
    have hmul : (N : ℝ) ^ 2 * ((Real.pi / 8) * (∫ u in Ioi (0 : ℝ), u ^ 2 * wR u)) =
        (Real.pi / 8) * (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), u ^ 2 * wR u) := by ring
    rw [heq_tsum, heq_int, hmul]
    exact hPrinc.2

  -- 2. Principal pole arithmetic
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
  have hPole_err :
      |(∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
        (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)| / (N.totient : ℝ) ≤ 1 / 128 := by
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

  -- 3. Induction excess + primitive projection (Bridge 1)
  have hInd := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic N hN
  let Tq : ℕ → ℂ := fun q => ∑' p : ℕ × ℕ, (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2
  have hTq_sum : ∀ q ∈ N.divisors, Summable (fun p : ℕ × ℕ => (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2) := by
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
        simp only [DeletedPrimeProjection.K, dif_neg hqpos.ne', weightR, wC, wR, sincR,
          Complex.ofReal_re]
  have hT_total :
      ((∑ q ∈ N.divisors, Tq q).re) / ((N : ℝ) * (N.totient : ℝ)) ≤ massR N + 1 / 32 := by
    have hswap : (∑ q ∈ N.divisors, Tq q) =
        ∑' p : ℕ × ℕ, (weightR N p : ℂ) * (∑ q ∈ N.divisors, DeletedPrimeProjection.K q p.1 p.2) := by
      dsimp only [Tq]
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
      intro p
      rw [DeletedPrimeProjection.assembled N hNpos p.1 p.2]
      have hlhs : (weightR N p : ℂ) *
          (if DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then
            ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℂ) else 0) =
          ((weightR N p *
            (if DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then
              ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) else 0) : ℝ) : ℂ) := by
        split_ifs <;> push_cast <;> ring
      rw [hlhs]
      congr 1
      by_cases hcop : (p.1 * p.2).Coprime N
      · have hc := coprime_term_eq N p.1 p.2 hNpos hcop
        rw [hc]
        have h1 : (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then (0 : ℝ) else
            ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p) = 0 :=
          ite_eq_left_iff.mpr (fun h => absurd (Or.inl hcop) h)
        rw [h1, mul_zero, add_zero]
        by_cases hsum : p.1 + p.2 = N
        · simp [hcop, hsum]
        · simp [hcop, hsum]
      · have h1 : (if (p.1 * p.2).Coprime N ∧ p.1 + p.2 = N then (N.totient : ℝ) * weightR N p else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h.1 hcop)
        rw [h1, zero_add]
        by_cases hdvd : DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2
        · simp [hcop, hdvd]
          field_simp [hφ0.ne']
        · simp [hcop, hdvd]
    have hcop_lem := coprime_sum_le_mass N hNpos
    have hex_sum : Summable (fun p : ℕ × ℕ =>
        (N.totient : ℝ) * (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
          ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p)) := by
      refine (hInd.1.mul_left (N.totient : ℝ)).congr fun p => ?_
      congr 1
      change (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then (0 : ℝ) else
          ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) *
            Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) * wR (((p.1 : ℝ) + (p.2 : ℝ)) / N) *
            ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) = _
      by_cases h : (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        unfold weightR
        ring
    have hre_eq : (∑ q ∈ N.divisors, Tq q).re =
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
      rw [mul_comm (N.totient : ℝ), mul_div_mul_right _ _ hφ0.ne']
      have hInd2 := hInd.2
      have hts_eq : (∑' p : ℕ × ℕ,
          if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then (0 : ℝ) else
            ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p) =
          (∑' p : ℕ × ℕ,
            if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then (0 : ℝ) else
              ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) *
                Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) * wR (((p.1 : ℝ) + (p.2 : ℝ)) / N) *
                ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) := by
        refine tsum_congr fun p => ?_
        by_cases h : (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; unfold weightR; ring
      rw [hts_eq]
      exact hInd2
    linarith

  -- Split ∑ q ∈ N.divisors, Tq q into q = 1 and q ∈ D (since q = 2 vanishes)
  have hT_split : (∑ q ∈ N.divisors, Tq q) = ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) + ∑ q ∈ D, Tq q := by
    have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hNpos.ne'
    have hT1 : Tq 1 = ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) := by
      dsimp only [Tq]
      simp_rw [coeff_one, mul_one]
      rw [Complex.ofReal_tsum]
    have hT2 : Tq 2 = 0 := by
      dsimp only [Tq]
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

  -- 4. Define the five integrands at height η for each q ∈ D
  let fInv : ℕ → ℝ × ℝ → ℂ := fun q p =>
    if hq : q = 0 then 0 else
      letI : NeZero q := ⟨hq⟩
      (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
        GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)
  let fMain : ℕ → ℝ × ℝ → ℂ := fun q p =>
    if hq : q = 0 then 0 else
      letI : NeZero q := ⟨hq⟩
      (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
        ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q (lineC η p.1) (lineC η p.2))
  let fRefl : ℕ → ℝ × ℝ → ℂ := fun q p =>
    if hq : q = 0 then 0 else
      letI : NeZero q := ⟨hq⟩
      (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
        GouWeightedDecay.deltaMain q (lineC η p.1) (lineC η p.2)
  let fDir : ℕ → ℝ × ℝ → ℂ := fun q p =>
    (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
      (ΔC q * PC q (lineC η p.1 + lineC η p.2))
  let fRes : ℕ → ℝ × ℝ → ℂ := fun q p =>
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

  have hpt_decomp : ∀ q ∈ D, ∀ p : ℝ × ℝ,
      fInv q p = fMain q p + fRefl q p + fDir q p + fRes q p := by
    intro q hq p
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    simp only [fInv, fMain, fRefl, fDir, fRes, dif_neg hq0]
    rw [mixed_F_eq hGRH q hq3 hη hη1 (lineC η p.1) (lineC η p.2) (lineC_re η p.1) (lineC_re η p.2),
      GouBarnesKernel.parity_decomposition q (lineC η p.1) (lineC η p.2)]
    ring

  have hfInv_prop : ∀ q ∈ D, Integrable (fInv q) ∧ (∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = Tq q := by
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
              (deriv (star χ).LFunction (lineC η p.2) / (star χ).LFunction (lineC η p.2))) = fInv q := by
      funext p
      simp only [fInv, dif_neg hq0, GouLogDerivative.logRatioSum, GouParityRecovery.prim,
        MulChar.star_eq_inv]
    have hgeq : (fun p : ℕ × ℕ => (weightR N p : ℂ) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)) =
        fun p : ℕ × ℕ => (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2 := by
      funext p
      simp only [DeletedPrimeProjection.K, dif_neg hq0]
    have h1 : Integrable (fInv q) := by
      rw [← hfeq]
      exact hM.1.congr (Eventually.of_forall fun p => by
        dsimp only [WC, wC, wR, sincR, lineC]; rfl)
    have h2 : (∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = Tq q := by
      dsimp only [Tq]
      rw [← hfeq, ← hgeq]
      have he := hM.2.2
      convert he using 2
      · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only [WC, wC, wR, sincR, lineC]; rfl
      · funext p
        dsimp only [weightR, wR, sincR]
        simp [Complex.ofReal_re]
    exact ⟨h1, h2⟩

  have hfMain_int : ∀ q ∈ D, Integrable (fMain q) := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hm := (main_term_barnes_reduction N q hN2 hq3 hη hη1).1
    refine hm.congr (Eventually.of_forall fun p => ?_)
    simp only [fMain, dif_neg hq0]

  have hfRefl_int : ∀ q ∈ D, Integrable (fRefl q) := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hbase := integrable_reflected_combo q hq3 hη hη1
      (((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) / 2)
      (((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) / 2)
    refine (integrable_pow_mul (η := η) hNpos hbase).congr (Eventually.of_forall fun p => ?_)
    simp only [fRefl, dif_neg hq0, GouWeightedDecay.deltaMain, GouWeightedDecay.sumX]
    ring

  have hfDir_int : ∀ q ∈ D, Integrable (fDir q) := by
    intro q _
    refine (integrable_pow_mul (η := η) hNpos (integrable_direct_q q hη hη1)).congr
      (Eventually.of_forall fun p => ?_)
    dsimp only [fDir]; ring

  have hfRes_int : ∀ q ∈ D, Integrable (fRes q) := by
    intro q hq
    have heq : fRes q = fun p => fInv q p - fMain q p - fRefl q p - fDir q p := by
      funext p; linear_combination -(hpt_decomp q hq p)
    rw [heq]
    exact (((hfInv_prop q hq).1.sub (hfMain_int q hq)).sub (hfRefl_int q hq)).sub (hfDir_int q hq)

  -- Split ∑ q ∈ D, Tq q into Qs (kept as Tq q) and Ql (decomposed at height η), then add/subtract Qs model/parity
  have hsum_ident :
      (∑ q ∈ D, Tq q) =
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fRefl q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fDir q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Qs, Tq q) +
        (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRes q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    have hper : ∀ q ∈ Ql,
        (∫ p : ℝ × ℝ, fInv q p) =
          (∫ p : ℝ × ℝ, fMain q p) + (∫ p : ℝ × ℝ, fRefl q p) +
          (∫ p : ℝ × ℝ, fDir q p) + (∫ p : ℝ × ℝ, fRes q p) := by
      intro q hql
      have hq := hQl_sub hql
      have heq : fInv q = fun p => fMain q p + fRefl q p + fDir q p + fRes q p :=
        funext (hpt_decomp q hq)
      have h12 : Integrable (fun p : ℝ × ℝ => fMain q p + fRefl q p) :=
        (hfMain_int q hq).add (hfRefl_int q hq)
      have h123 : Integrable (fun p : ℝ × ℝ => fMain q p + fRefl q p + fDir q p) :=
        h12.add (hfDir_int q hq)
      rw [heq]
      dsimp only
      rw [integral_add h123 (hfRes_int q hq), integral_add h12 (hfDir_int q hq),
        integral_add (hfMain_int q hq) (hfRefl_int q hq)]
    have hQl_eq :
        (∑ q ∈ Ql, Tq q) =
          (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
          (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRefl q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
          (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fDir q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
          (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRes q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      calc
        (∑ q ∈ Ql, Tq q) = ∑ q ∈ Ql, (∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun q hql => (hfInv_prop q (hQl_sub hql)).2.symm
        _ = (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_div]
        _ = (∑ q ∈ Ql, ((∫ p : ℝ × ℝ, fMain q p) + (∫ p : ℝ × ℝ, fRefl q p) +
              (∫ p : ℝ × ℝ, fDir q p) + (∫ p : ℝ × ℝ, fRes q p))) /
              (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_congr rfl hper]
        _ = _ := by
          simp only [Finset.sum_add_distrib, add_div]
    rw [hsplit_sum Tq, hQl_eq,
      hsplit_sum (fun q => ∫ p : ℝ × ℝ, fMain q p),
      hsplit_sum (fun q => ∫ p : ℝ × ℝ, fRefl q p),
      hsplit_sum (fun q => ∫ p : ℝ × ℝ, fDir q p)]
    simp only [add_div]
    ring

  -- 5. Evaluate full main term via MainBarnesConvolution + MainContourProjection
  have hMain_eval :
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ((SS N * (Real.pi / 8) -
          (∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) /
            (N.totient : ℝ) : ℝ) : ℂ) := by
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
        (∑ q ∈ D, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) =
          (N : ℂ) * ((∫ y : ℝ,
            (∑ q ∈ D,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
            ((2 * Real.pi : ℝ) : ℂ)) := by
      calc
        (∑ q ∈ D, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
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
              have hfeq : (fun p : ℝ × ℝ => fMain q p) = fun p : ℝ × ℝ =>
                  let s := lineC η p.1
                  let t := lineC η p.2
                  (N : ℂ) ^ (s + t) * WC s t * ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q s t) := by
                funext p; simp only [fMain, hq0, ↓reduceDIte]
              rw [hfeq]
              exact hb
        _ = (N : ℂ) * ((∑ q ∈ D, ∫ y : ℝ,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                ((Real.pi / 8 : ℝ) : ℂ) *
                mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
              ((2 * Real.pi : ℝ) : ℂ)) := by
              rw [← Finset.mul_sum, Finset.sum_div]
        _ = _ := by
              rw [← integral_finsetSum D hterm_int]
              refine congrArg (fun X : ℂ => (N : ℂ) * (X / ((2 * Real.pi : ℝ) : ℂ))) ?_
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only [Finset.sum_mul]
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
      have hm := hMC.2.2
      dsimp only at hm
      have hint_eq :
          (fun y : ℝ =>
            (∑ q ∈ D,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) =
          (fun y : ℝ =>
            (∑ q ∈ D,
              ((if hq : q = 0 then 0 else
                letI : NeZero q := ⟨hq⟩
                if q = 1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℕ) : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                (((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
                    (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) /
                      (1 - 1 / (p : ℂ)) ^ 2 else 1) *
                  (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1))))) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
        funext y
        refine congrArg (fun X : ℂ => X * ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) ?_
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
        rw [K_main_eq_D q hq3]
        rfl
      have hts_eq :
          ((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0 : ℝ) : ℂ) =
          (∑' h : ℕ, if 0 < h ∧ Even h then
            (SS h : ℂ) * (((Real.pi / 8) * ((h : ℝ) / (N : ℝ)) ^ 2 * (wC ((h : ℝ) / (N : ℝ))).re : ℝ) : ℂ) else 0) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun h => ?_
        by_cases hh : 0 < h ∧ Even h
        · simp [hh, FF, wC]
        · simp [hh]
      rw [hint_eq, hts_eq]
      exact hm
    have hdiv_step :
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
          ((∑ q ∈ D, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))) /
            (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_div, div_div]
      congr 1; push_cast; ring
    rw [hdiv_step, hsum_barnes]
    have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
    have hsub :
        (∫ y : ℝ,
          (∑ q ∈ D,
            (GouConductorProjection.count q : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
          ((2 * Real.pi : ℝ) : ℂ) =
        (((N.totient : ℝ) * SS N * (Real.pi / 8) : ℝ) : ℂ) -
          ((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0 : ℝ) : ℂ) :=
      eq_sub_of_add_eq hMC_eq
    rw [hsub]
    push_cast
    field_simp [hNC, hφC]

  -- 5b. Bound small-conductor main model (3 ≤ q ≤ 24) via Cond25SmallMain.small_main_budget_24
  have hSmallMain_bound :
      ‖(∑ q ∈ Qs, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 256 := by
    have hterm_int : ∀ q ∈ Qs, Integrable (fun y : ℝ =>
        (GouConductorProjection.count q : ℂ) *
          ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          ((Real.pi / 8 : ℝ) : ℂ) *
          mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      exact (main_term_barnes_reduction N q hN2 hq3 hη hη1).2.1
    have hsum_barnes :
        (∑ q ∈ Qs, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) =
          (N : ℂ) * ((∫ y : ℝ,
            (∑ q ∈ Qs,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
            ((2 * Real.pi : ℝ) : ℂ)) := by
      calc
        (∑ q ∈ Qs, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
            = ∑ q ∈ Qs, (N : ℂ) * ((∫ y : ℝ,
                (GouConductorProjection.count q : ℂ) *
                  ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  ((Real.pi / 8 : ℝ) : ℂ) *
                  mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
                ((2 * Real.pi : ℝ) : ℂ)) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
              have hq0 : q ≠ 0 := by omega
              letI : NeZero q := ⟨hq0⟩
              have hb := (main_term_barnes_reduction N q hN2 hq3 hη hη1).2.2
              have hfeq : (fun p : ℝ × ℝ => fMain q p) = fun p : ℝ × ℝ =>
                  let s := lineC η p.1
                  let t := lineC η p.2
                  (N : ℂ) ^ (s + t) * WC s t * ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q s t) := by
                funext p; simp only [fMain, hq0, ↓reduceDIte]
              rw [hfeq]
              exact hb
        _ = (N : ℂ) * ((∑ q ∈ Qs, ∫ y : ℝ,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                ((Real.pi / 8 : ℝ) : ℂ) *
                mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
              ((2 * Real.pi : ℝ) : ℂ)) := by
              rw [← Finset.mul_sum, Finset.sum_div]
        _ = _ := by
              rw [← integral_finsetSum Qs hterm_int]
              refine congrArg (fun X : ℂ => (N : ℂ) * (X / ((2 * Real.pi : ℝ) : ℂ))) ?_
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only [Finset.sum_mul]
    have hdiv_step :
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
          (∫ y : ℝ,
            (∑ q ∈ Qs,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
            (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      have h1 :
          (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
            ((∑ q ∈ Qs, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))) /
              (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) := by
        rw [← Finset.sum_div, div_div]
        congr 1; push_cast; ring
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
      have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
      have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      have hcancel (J : ℂ) :
          ((N : ℂ) * (J / ((2 * Real.pi : ℝ) : ℂ))) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
            J / (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast
        field_simp [hNC, hφC, h2piC]
      rw [h1, hsum_barnes, hcancel]
    rw [hdiv_step]
    have hSM := (Cond25SmallMain.small_main_budget_24 N hN (2 * η) (by linarith) (by linarith)).2
    dsimp only at hSM
    have hint_sm :
        (fun y : ℝ =>
          (∑ q ∈ Qs,
            (GouConductorProjection.count q : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) =
        (fun y : ℝ =>
          (∑ q ∈ Qs,
            ((if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              if q = 1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℕ) : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              (((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
                  (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) /
                    (1 - 1 / (p : ℂ)) ^ 2 else 1) *
                (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1))))) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
      funext y
      refine congrArg (fun X : ℂ => X * ((Real.pi / 8 : ℝ) : ℂ) *
          mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) ?_
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
      rw [K_main_eq_D q hq3]
      rfl
    rw [hint_sm]
    exact hSM

  -- 6. Bound full reflected parity via AlpogeRouteRatiosSqrtReflectedParityEndpoint
  have hRefl_bound :
      ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        3 / 32 := by
    have hsum_int : (∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) =
        ∫ p : ℝ × ℝ, (N : ℂ) * reflF N (2 * η) p := by
      rw [← integral_finsetSum D hfRefl_int]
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

  -- 6b. Bound small-conductor reflected parity (3 ≤ q ≤ 24) via Cond25SmallReflected.reflected_budget_24
  have hSmallRefl_bound :
      ‖(∑ q ∈ Qs, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 4096 := by
    have hsum_int : (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fRefl q p) =
        ∫ p : ℝ × ℝ, (N : ℂ) *
          Cond25SmallReflected.Kfn24 N
            (SmallCondParityReflected.lineFn (2 * η) p.1)
            (SmallCondParityReflected.lineFn (2 * η) p.2) := by
      rw [← integral_finsetSum Qs (fun q hq => hfRefl_int q (hQs_sub hq))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [fRefl]
      rw [sum_deltaMain_eq_refl_subset N hNpos hη hη1 Qs (fun q hq => (Finset.mem_filter.mp hq).2.1) p]
      refine congrArg ((N : ℂ) * ·) ?_
      have hline1 : lineC η p.1 = SmallCondParityReflected.lineFn (2 * η) p.1 := by
        rw [lineC_eq_half]; rfl
      have hline2 : lineC η p.2 = SmallCondParityReflected.lineFn (2 * η) p.2 := by
        rw [lineC_eq_half]; rfl
      rw [hline1, hline2]
      have hw_eq : wC = SmallCondParityReflected.wFn := by
        funext x
        unfold wC wR sincR SmallCondParityReflected.wFn SmallCondParityReflected.wR SmallCondParityReflected.sincR
        by_cases hx : x = 1 <;> simp [hx]
      have hS_eq : ∀ z : ℂ,
          (∑ q ∈ Qs, ΔC q * (q : ℂ) ^ (-z) * reflE q z) = Cond25SmallReflected.Sfn24 N z := by
        intro z
        unfold Cond25SmallReflected.Sfn24
        refine Finset.sum_congr rfl fun q _ => ?_
        have hd_eq : ΔC q = SmallCondParityReflected.deltaFn q := by
          unfold ΔC SmallCondParityReflected.deltaFn
          by_cases h2 : 2 ∣ q <;> simp [h2]
        have hE_eq : reflE q z = SmallCondParityReflected.Efn q z := by
          unfold reflE reflB reflA SmallCondParityReflected.Efn SmallCondParityReflected.Bfn
            SmallCondParityReflected.tailQ SmallCondParityReflected.Afn
          apply congrArg₂ (· * ·) rfl
          refine tprod_congr fun p_1 => ?_
          by_cases hp : Nat.Prime p_1 ∧ ¬ p_1 ∣ q <;> simp [hp]
        rw [hd_eq, hE_eq]
      unfold Cond25SmallReflected.Kfn24 SmallCondParityReflected.Gfn SmallCondParityReflected.Rfn reflG
      rw [hw_eq, hS_eq]
    rw [hsum_int, integral_const_mul]
    have hcancel :
        ((N : ℂ) * ∫ p : ℝ × ℝ,
          Cond25SmallReflected.Kfn24 N
            (SmallCondParityReflected.lineFn (2 * η) p.1)
            (SmallCondParityReflected.lineFn (2 * η) p.2)) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (∫ p : ℝ × ℝ,
          Cond25SmallReflected.Kfn24 N
            (SmallCondParityReflected.lineFn (2 * η) p.1)
            (SmallCondParityReflected.lineFn (2 * η) p.2)) /
          (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
      have hden2 : (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos hφ0 h2pi2_pos).ne'
      push_cast at hden2 ⊢
      field_simp [hNC, hden2]
    rw [hcancel]
    exact (Cond25SmallReflected.reflected_budget_24 N hN (2 * η) (by linarith) (by linarith)).2

  -- 7. Bound full direct parity diagonal via AlpogeRouteRatiosSqrtDirectParityDiagonal
  have hDir_bound :
      ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 2 ^ 18 := by
    have hDP := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal N hN η hη hη1
    have hsum_int : (∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) =
        ∫ p : ℝ × ℝ,
          (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
            (∑ q ∈ D, (ΔR q : ℂ) * PC q (lineC η p.1 + lineC η p.2)) := by
      rw [← integral_finsetSum D hfDir_int]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [fDir, ΔR_cast, ← Finset.mul_sum]
    rw [hsum_int]
    have heq : (∫ p : ℝ × ℝ,
          (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
            (∑ q ∈ D, (ΔR q : ℂ) * PC q (lineC η p.1 + lineC η p.2))) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        -(((∑' n : ℕ, if ((∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n)) then 0 else
            ((n : ℝ) / (N : ℝ)) * wR (2 * (n : ℝ) / (N : ℝ)) *
              (ArithmeticFunction.vonMangoldt n) ^ 2) /
          ((N : ℝ) * (N.totient : ℝ)) : ℝ) : ℂ) :=
      hDP.2.1
    have hnn : 0 ≤ (∑' n : ℕ, if ((∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n)) then 0 else
        ((n : ℝ) / (N : ℝ)) * wR (2 * (n : ℝ) / (N : ℝ)) *
          (ArithmeticFunction.vonMangoldt n) ^ 2) / ((N : ℝ) * (N.totient : ℝ)) :=
      hDP.2.2.1
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hDP.2.2.2

  -- 7b. Bound small-conductor direct parity (3 ≤ q ≤ 24) via Cond25SmallDirect.direct_budget_24
  have hSmallDir_bound :
      ‖(∑ q ∈ Qs, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 4096 := by
    have hsum_int : (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fDir q p) =
        ∫ p : ℝ × ℝ,
          (N : ℂ) ^ (Cond25SmallDirect.lineFn (2 * η / 2) p.1 + Cond25SmallDirect.lineFn (2 * η / 2) p.2) *
            Cond25SmallDirect.WFn (Cond25SmallDirect.lineFn (2 * η / 2) p.1)
              (Cond25SmallDirect.lineFn (2 * η / 2) p.2) *
            (∑ q ∈ Qs, Cond25SmallDirect.DeltaFn q *
              Cond25SmallDirect.PFn q (Cond25SmallDirect.lineFn (2 * η / 2) p.1 +
                Cond25SmallDirect.lineFn (2 * η / 2) p.2)) := by
      rw [← integral_finsetSum Qs (fun q hq => hfDir_int q (hQs_sub hq))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hline : ∀ y : ℝ, lineC η y = Cond25SmallDirect.lineFn (2 * η / 2) y := by
        intro y
        unfold lineC Cond25SmallDirect.lineFn
        congr 2; ring
      have hw : wC = fun x => (Cond25SmallDirect.wFn x : ℂ) := by
        funext x
        unfold wC wR sincR Cond25SmallDirect.wFn Cond25SmallDirect.sincFn
        by_cases hx : x = 1 <;> simp [hx]
      have hW : ∀ s t : ℂ, WC s t = Cond25SmallDirect.WFn s t := by
        intro s t; unfold WC Cond25SmallDirect.WFn; rw [hw]
      have hD : ∀ q : ℕ, ΔC q = Cond25SmallDirect.DeltaFn q := by
        intro q; unfold ΔC Cond25SmallDirect.DeltaFn; by_cases h2 : 2 ∣ q <;> simp [h2]
      have hP : ∀ q z, PC q z = Cond25SmallDirect.PFn q z := by
        intro q z; unfold PC Cond25SmallDirect.PFn
        refine tsum_congr fun n => ?_; by_cases hc : n.Coprime q <;> simp [hc]
      simp only [fDir, ← Finset.mul_sum, hline, hW, hD, hP]
    rw [hsum_int]
    exact (Cond25SmallDirect.direct_budget_24 N hN (2 * η) (by linarith) (by linarith)).2

  -- 7c. Bound finite actual sum (3 ≤ q ≤ 24) by moving to η₀ = 1/32 via FiniteActualBudget.assemble
  have hSmallAct_bound :
      ‖(∑ q ∈ Qs, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ)‖ ≤ 1 / 80 := by
    let η0 : ℝ := 1 / 32
    let fInv32 : ℕ → ℝ × ℝ → ℂ := fun q p =>
      if hq : q = 0 then 0 else
        letI : NeZero q := ⟨hq⟩
        (N : ℂ) ^ (lineC η0 p.1 + lineC η0 p.2) * WC (lineC η0 p.1) (lineC η0 p.2) *
          GouLogDerivative.logRatioSum q (lineC η0 p.1) (lineC η0 p.2)
    have hInv32 : ∀ q ∈ Qs,
        (∫ p : ℝ × ℝ, fInv32 q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = Tq q := by
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
        hGRH N q hN2 hq3 η0 (by norm_num [η0]) (by norm_num [η0])
      have hfeq : (fun p : ℝ × ℝ =>
          (N : ℂ) ^ (lineC η0 p.1 + lineC η0 p.2) * WC (lineC η0 p.1) (lineC η0 p.2) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              χ (-1 : ZMod q) * (deriv χ.LFunction (lineC η0 p.1) / χ.LFunction (lineC η0 p.1)) *
                (deriv (star χ).LFunction (lineC η0 p.2) / (star χ).LFunction (lineC η0 p.2))) = fInv32 q := by
        funext p
        simp only [fInv32, dif_neg hq0, GouLogDerivative.logRatioSum, GouParityRecovery.prim,
          MulChar.star_eq_inv]
      have hgeq : (fun p : ℕ × ℕ => (weightR N p : ℂ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)) =
          fun p : ℕ × ℕ => (weightR N p : ℂ) * DeletedPrimeProjection.K q p.1 p.2 := by
        funext p
        simp only [DeletedPrimeProjection.K, dif_neg hq0]
      dsimp only [Tq]
      rw [← hfeq, ← hgeq]
      have he := hM.2.2
      convert he using 2
      · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only [WC, wC, wR, sincR, lineC]; rfl
      · funext p
        dsimp only [weightR, wR, sincR]
        simp [Complex.ofReal_re]
    have hnorm_Npow32 (p : ℝ × ℝ) :
        ‖(N : ℂ) ^ (lineC η0 p.1 + lineC η0 p.2)‖ = (N : ℝ) ^ (1 + 2 * η0) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
      congr 1; simp [lineC_re]; ring
    have hsum_eq : (∑ q ∈ Qs, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fInv32 q p) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      have h1 : (∑ q ∈ Qs, Tq q) =
          (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fInv32 q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun q hq => (hInv32 q hq).symm
      rw [h1, div_div]
      congr 1; push_cast; ring
    rw [hsum_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hDen_pos.le]
    have hper32 : ∀ q ∈ Qs,
        ‖∫ p : ℝ × ℝ, fInv32 q p‖ ≤
          (N : ℝ) ^ (1 + 2 * η0) *
            (if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ,
                ‖WC (lineC η0 p.1) (lineC η0 p.2) *
                  GouLogDerivative.logRatioSum q (lineC η0 p.1) (lineC η0 p.2)‖) := by
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      rw [dif_neg hq0]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [fInv32, dif_neg hq0, mul_assoc, norm_mul, hnorm_Npow32]
    have hpow32 : (N : ℝ) ^ (1 + 2 * η0) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) =
        (N : ℝ) ^ (2 * η0) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
      rw [Real.rpow_add hNR0, Real.rpow_one]
      field_simp [hNR0.ne', hφ0.ne', h2pi2_pos.ne']
    have hfin_raw := Cond25ActualTail.finite_actual_budget_of_GRH hGRH_anc N hN
    dsimp only at hfin_raw
    have hfin_match :
        (N : ℝ) ^ (2 * η0) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
          (∑ q ∈ Qs, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ,
              ‖WC (lineC η0 p.1) (lineC η0 p.2) *
                GouLogDerivative.logRatioSum q (lineC η0 p.1) (lineC η0 p.2)‖) ≤ 1 / 80 := by
      have hsum_fin :
          (∑ q ∈ Qs, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ,
              ‖WC (lineC η0 p.1) (lineC η0 p.2) *
                GouLogDerivative.logRatioSum q (lineC η0 p.1) (lineC η0 p.2)‖) =
          (∑ q ∈ Qs, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ,
              ‖WC (lineC η0 p.1) (lineC η0 p.2) *
                (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                  χ (-1 : ZMod q) * (deriv χ.LFunction (lineC η0 p.1) / χ.LFunction (lineC η0 p.1)) *
                    (deriv (χ⁻¹).LFunction (lineC η0 p.2) / (χ⁻¹).LFunction (lineC η0 p.2)))‖) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq0 : q = 0
        · simp [hq0]
        · simp only [hq0, ↓reduceDIte]
          letI : NeZero q := ⟨hq0⟩
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [GouLogDerivative.logRatioSum, GouParityRecovery.prim]
      rw [hsum_fin]
      exact hfin_raw
    calc
      ‖∑ q ∈ Qs, ∫ p : ℝ × ℝ, fInv32 q p‖ / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2)
          ≤ (∑ q ∈ Qs, ‖∫ p : ℝ × ℝ, fInv32 q p‖) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hDen_pos.le
      _ ≤ ((N : ℝ) ^ (1 + 2 * η0) *
            (∑ q ∈ Qs, if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ,
                ‖WC (lineC η0 p.1) (lineC η0 p.2) *
                  GouLogDerivative.logRatioSum q (lineC η0 p.1) (lineC η0 p.2)‖)) /
            ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hDen_pos.le
          have hs := Finset.sum_le_sum hper32
          rwa [← Finset.mul_sum] at hs
      _ = (N : ℝ) ^ (2 * η0) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
            (∑ q ∈ Qs, if hq : q = 0 then 0 else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ,
                ‖WC (lineC η0 p.1) (lineC η0 p.2) *
                  GouLogDerivative.logRatioSum q (lineC η0 p.1) (lineC η0 p.2)‖) := by
          rw [mul_div_right_comm, hpow32]
      _ ≤ 1 / 80 := hfin_match

  -- 8. Bound large-conductor mixed residual (25 ≤ q): interior + GRH shortened exterior + direct exterior
  have hRes_bound :
      ‖(∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRes q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        (1 / 36) * (3 / 32 + 1 / 64) := by
    have hSE := Cond25ActualTail.shortened_exterior_of_GRH hGRH_anc η hη hη1 N hN
    dsimp only at hSE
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
    have hper_q : ∀ q ∈ Ql,
        ‖∫ p : ℝ × ℝ, fRes q p‖ ≤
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
      intro q hql
      have hq := hQl_sub hql
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      rw [← integral_add_compl (hmeas_box q) (hfRes_int q hq), hcompl q]
      have htri := norm_add_le (∫ p in boxQ q, fRes q p) (∫ p in extQ q, fRes q p)
      have hbox_le : ‖∫ p in boxQ q, fRes q p‖ ≤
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
        simp only [fRes, dif_neg hq0, norm_mul, hnorm_Npow]
      have hext_le : ‖∫ p in extQ q, fRes q p‖ ≤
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
          have ha := (Cond25ActualTail.actual_tail_of_GRH hGRH_anc η hη hη1 q hq3).1
          exact ha.norm.congr (Eventually.of_forall fun p => by
            simp only [GouLogDerivative.logRatioSum, GouParityRecovery.prim]; rfl)
        have hint_r : Integrable (fun p : ℝ × ℝ =>
            ‖WC (lineC η p.1) (lineC η p.2) *
              GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
              GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) := by
          have hr := integrable_reflected_combo q hq3 hη hη1
            (GouMainAnalytic.Me q 0 : ℂ) (-(GouMainAnalytic.Me q 1 : ℂ))
          exact hr.norm.congr (Eventually.of_forall fun p =>
            congrArg norm (by dsimp only [GouMainParity.signedH]; ring))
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
        have hpt_ext : ∀ p : ℝ × ℝ, ‖fRes q p‖ ≤
            (N : ℝ) ^ (1 + 2 * η) *
              ((‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
                ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) := by
          intro p
          dsimp only [fRes]
          rw [dif_neg hq0, norm_mul, hnorm_Npow]
          rw [mixed_F_eq hGRH q hq3 hη hη1 (lineC η p.1) (lineC η p.2) (lineC_re η p.1) (lineC_re η p.2)]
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
          have hns := norm_sub_le
            (WC (lineC η p.1) (lineC η p.2) *
              GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2))
            (WC (lineC η p.1) (lineC η p.2) *
              GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
              GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2))
          exact (norm_sub_le _ _).trans (by linarith)
        calc
          ‖∫ p in extQ q, fRes q p‖ ≤ ∫ p in extQ q, ‖fRes q p‖ :=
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
            have hint_ar : IntegrableOn (fun p : ℝ × ℝ =>
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                    GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                    GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) (extQ q) :=
              (hint_a.add hint_r).integrableOn
            rw [integral_const_mul, integral_add hint_ar hint_d.integrableOn]
      rw [dif_neg hq0, dif_neg hq0]
      linarith
    have hSE_match :
        (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
          (∑ q ∈ Ql, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) ≤
        (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
      have hsub_le :
          (∑ q ∈ Ql, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) ≤
          (∑ q ∈ D, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hQl_sub fun q _ _ => ?_
        split_ifs
        · exact le_rfl
        · exact setIntegral_nonneg (by rw [← hcompl q]; exact (hmeas_box q).compl) (fun _ _ => by positivity)
      refine (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans ?_
      have hSE_eq :
          (∑ q ∈ D, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) =
          (∑ q ∈ D, if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                    χ (-1 : ZMod q) * (deriv χ.LFunction (lineC η p.1) / χ.LFunction (lineC η p.1)) *
                      (deriv (χ⁻¹).LFunction (lineC η p.2) / (χ⁻¹).LFunction (lineC η p.2)))‖ +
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
                    (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2)‖) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq0 : q = 0
        · simp [hq0]
        · simp only [hq0, ↓reduceDIte]
          letI : NeZero q := ⟨hq0⟩
          have hm_ext : MeasurableSet (extQ q) := by rw [← hcompl q]; exact (hmeas_box q).compl
          refine setIntegral_congr_fun hm_ext fun p _ => ?_
          refine congrArg₂ (· + ·) ?_ ?_
          · exact congrArg norm (by simp only [GouLogDerivative.logRatioSum, GouParityRecovery.prim])
          · exact congrArg norm (by simp only [GouMainParity.signedH, num_eq_Me, K_eq_kernel])
      rw [hSE_eq]
      exact hSE
    have hDE_match :
        (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
          (∑ q ∈ Ql, ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) ≤
        (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 := by
      have hsub_le :
          (∑ q ∈ Ql, ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) ≤
          (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hQl_sub fun q _ _ =>
          setIntegral_nonneg (by rw [← hcompl q]; exact (hmeas_box q).compl) fun _ _ => norm_nonneg _
      refine (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans ?_
      exact hDE
    have hpow_split : (N : ℝ) ^ (1 + 2 * η) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) =
        (1 / (2 * Real.pi) ^ 2) * ((N : ℝ) ^ (2 * η) / (N.totient : ℝ)) := by
      rw [Real.rpow_add hNR0, Real.rpow_one]
      field_simp [hNR0.ne', hφ0.ne', h2pi2_pos.ne']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hDen_pos.le]
    calc
      ‖∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRes q p‖ / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2)
          ≤ (∑ q ∈ Ql, ‖∫ p : ℝ × ℝ, fRes q p‖) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hDen_pos.le
      _ ≤ (N : ℝ) ^ (1 + 2 * η) *
            ((∑ q ∈ Ql, if hq : q = 0 then 0 else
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
            (∑ q ∈ Ql, if hq : q = 0 then 0 else
                letI : NeZero q := ⟨hq⟩
                ∫ p : ℝ × ℝ in extQ q,
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                      GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
            (∑ q ∈ Ql, ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) /
            ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hDen_pos.le
          have hs := Finset.sum_le_sum hper_q
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
          exact hs
      _ = (1 / (2 * Real.pi) ^ 2) *
            ((N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
              (∑ q ∈ Ql, if hq : q = 0 then 0 else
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
              (∑ q ∈ Ql, if hq : q = 0 then 0 else
                letI : NeZero q := ⟨hq⟩
                ∫ p : ℝ × ℝ in extQ q,
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                      GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
            (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
              (∑ q ∈ Ql, ∫ p : ℝ × ℝ in extQ q,
                ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖)) := by
          rw [mul_div_right_comm, hpow_split]
          ring
      _ ≤ (1 / (2 * Real.pi) ^ 2) * (3 / 32 + 1 / 64) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hint, hSE_match, hDE_match, hext]
      _ ≤ (1 / 36) * (3 / 32 + 1 / 64) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact one_div_le_one_div_of_le (by norm_num) h2pi2_ge36

  -- 9. Combine all terms in ℝ
  have hdiv_all :
      (∑ q ∈ N.divisors, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
        ((SS N * (Real.pi / 8) : ℝ) : ℂ) +
        ((((∑' p : ℕ × ℕ, weightR N p) - (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)) /
          ((N : ℝ) * (N.totient : ℝ)) : ℝ) : ℂ) -
        ((((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
          (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)) / (N.totient : ℝ) : ℝ) : ℂ) -
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Qs, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Qs, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) +
        (∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRes q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    rw [hT_split, hsum_ident]
    have hdiv_split (X : ℂ) :
        X / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
          X / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      rw [div_div]; congr 1; push_cast; ring
    simp only [add_div, sub_div, hdiv_split, hMain_eval]
    push_cast
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
    have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
    field_simp [hNC, hφC]
    ring

  have hre_all := congrArg Complex.re hdiv_all
  have hre_lhs : ((∑ q ∈ N.divisors, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ)).re =
      ((∑ q ∈ N.divisors, Tq q).re) / ((N : ℝ) * (N.totient : ℝ)) := by
    rw [Complex.div_ofReal_re]
  rw [hre_lhs] at hre_all
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre_all
  have hE1 : |((∑' p : ℕ × ℕ, weightR N p) - (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)) /
      ((N : ℝ) * (N.totient : ℝ))| ≤ 1 / 8 := by
    rwa [abs_div, abs_of_pos (mul_pos hNR0 hφ0)]
  have hE2 : |((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
      (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)) / (N.totient : ℝ)| ≤ 1 / 128 := by
    rwa [abs_div, abs_of_pos hφ0]
  have hE3 : |((∑ q ∈ Qs, ∫ p : ℝ × ℝ, fMain q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 256 :=
    (Complex.abs_re_le_norm _).trans hSmallMain_bound
  have hE4 : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 3 / 32 :=
    (Complex.abs_re_le_norm _).trans hRefl_bound
  have hE5 : |((∑ q ∈ Qs, ∫ p : ℝ × ℝ, fRefl q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 4096 :=
    (Complex.abs_re_le_norm _).trans hSmallRefl_bound
  have hE6 : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 2 ^ 18 :=
    (Complex.abs_re_le_norm _).trans hDir_bound
  have hE7 : |((∑ q ∈ Qs, ∫ p : ℝ × ℝ, fDir q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 4096 :=
    (Complex.abs_re_le_norm _).trans hSmallDir_bound
  have hE8 : |((∑ q ∈ Qs, Tq q) /
      (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ)).re| ≤ 1 / 80 :=
    (Complex.abs_re_le_norm _).trans hSmallAct_bound
  have hE9 : |((∑ q ∈ Ql, ∫ p : ℝ × ℝ, fRes q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ (1 / 36) * (3 / 32 + 1 / 64) :=
    (Complex.abs_re_le_norm _).trans hRes_bound
  have hE1' := abs_le.mp hE1
  have hE2' := abs_le.mp hE2
  have hE3' := abs_le.mp hE3
  have hE4' := abs_le.mp hE4
  have hE5' := abs_le.mp hE5
  have hE6' := abs_le.mp hE6
  have hE7' := abs_le.mp hE7
  have hE8' := abs_le.mp hE8
  have hE9' := abs_le.mp hE9
  linarith

end
end Cond25Assembly

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly : (by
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
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then 0 else @C η q ⟨hq⟩) ≤ 3/32 →
      SS N*(Real.pi/8)-mass N ≤ 3/8) := by
  classical
  dsimp only
  intro hGRH η hη hη1 hext N hN hEven hint
  have hGRH' : GouRatioBounds.GRH := hGRH
  have hint' :
      (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then 0 else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in {p | |p.1| ≤ Cond25Assembly.HQ q ∧
                |p.2| ≤ Cond25Assembly.HQ q},
              ‖deriv (fun v : ℂ => deriv (fun u : ℂ =>
                Cond25Assembly.WC (Cond25Assembly.lineC η p.1)
                    (Cond25Assembly.lineC η p.2) *
                  (GouParityRecovery.parityRatio q
                      (Cond25Assembly.lineC η p.1 + u)
                      (Cond25Assembly.lineC η p.2 + v)
                      (Cond25Assembly.lineC η p.1)
                      (Cond25Assembly.lineC η p.2) -
                    ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                      GouDirectKernelBound.directPiece q
                      (Cond25Assembly.lineC η p.1 + u)
                      (Cond25Assembly.lineC η p.2 + v)
                      (Cond25Assembly.lineC η p.1)
                      (Cond25Assembly.lineC η p.2) -
                    GouResidualIdentification.reflectedPiece q
                      (Cond25Assembly.lineC η p.1 + u)
                      (Cond25Assembly.lineC η p.2 + v)
                      (Cond25Assembly.lineC η p.1)
                      (Cond25Assembly.lineC η p.2))) 0) 0‖) ≤ 3 / 32 := by
    convert hint using 2
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp only [dif_neg hq0]
      letI : NeZero q := ⟨hq0⟩
      refine MeasureTheory.setIntegral_congr_fun ?_ fun p _ => ?_
      · have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ Cond25Assembly.HQ q} :=
          isClosed_le (continuous_abs.comp continuous_fst) continuous_const |>.measurableSet
        have h2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ Cond25Assembly.HQ q} :=
          isClosed_le (continuous_abs.comp continuous_snd) continuous_const |>.measurableSet
        exact h1.inter h2
      · exact congrArg norm (congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun v =>
          congrArg (fun g : ℂ → ℂ => deriv g 0) (funext fun u => by
            have hB : ∀ a b s t : ℂ,
                GouMainAnalytic.B q a b s t =
                  (riemannZeta (s + t) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(s + t)))) *
                    (if a + t = 1 then 0 else (riemannZeta (a + t) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(a + t))))⁻¹) *
                    (if b + s = 1 then 0 else (riemannZeta (b + s) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(b + s))))⁻¹) *
                    GouEulerStrip.A q a b s t := by
              intro a b s t
              unfold GouMainAnalytic.B
              rw [← Cond25Assembly.invq_eq_invZetaQ,
                ← Cond25Assembly.invq_eq_invZetaQ]
              rfl
            have hPR : ∀ a b s t : ℂ,
                GouParityRecovery.parityRatio q a b s t =
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                    χ (-1 : ZMod q) * (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t)) := by
              intro a b s t
              simp only [GouParityRecovery.parityRatio, GouParityRecovery.prim, MulChar.star_eq_inv]
            unfold GouDirectKernelBound.directPiece GouResidualIdentification.reflectedPiece
              GouMainParity.signedH GouMainAnalytic.X GouMainAnalytic.Me GouMainAnalytic.P
              GouMainAnalytic.Z GouReciprocalKernel.finiteEuler
              Cond25Assembly.WC Cond25Assembly.wC
              Cond25Assembly.wR Cond25Assembly.sincR
              Cond25Assembly.lineC
            rw [hPR, hB, hB]
            simp only [GouMainAnalytic.Z, GouReciprocalKernel.finiteEuler,
              GouEulerStrip.A, GouEulerStrip.factor]
            ring)))
  exact Cond25Assembly.main_assembly_cond25 hGRH' η hη hη1 hext N hN hEven hint'
