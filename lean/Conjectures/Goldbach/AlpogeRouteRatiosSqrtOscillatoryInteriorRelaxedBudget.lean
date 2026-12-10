import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.GrhAnchoredLogDeriv
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.GrhActualBudgets
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.SmallMain
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.SmallDirect
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.SmallReflected
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.CoreBridge
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.MixedDeriv
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParitySmallBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ResidualIdentification
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal

/-!
Relaxed one-sided oscillatory interior budget (11/64) for the square-root weighted Ratios route, adapted from AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly using AlpogeRouteRatiosSqrtReflectedParitySmallBudget (1/120).
Separates conductors 3 ≤ q ≤ 24 (evaluated at η = 1/32 for actual terms and bounded
directly for model and parity terms) from conductors 25 ≤ q, keeping the double Mellin
phase inside the interior box integral and summing over conductors before taking the
negative real part. All GRH-conditional log-derivative and shortened-exterior bounds
are derived directly from the explicit GRH hypothesis parameter, reusing the assembly
modules from AlpogeRouteRatiosSqrtMellinShortenedExterior,
AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget,
AlpogeRouteRatiosSqrtSmallConductorMainBudget,
AlpogeRouteRatiosSqrtSmallConductorParityBudget, and GouRatiosPointwiseContinuation.
-/

namespace OscRelaxedAssembly
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset
open OneSidedOscBridge

private lemma wC_eq_inline :
    wC = fun x : ℝ => ((Real.exp (20 * (1 - x)) *
      (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ) := by
  funext x; rfl

private lemma wR_eq_inline :
    wR = fun u : ℝ => Real.exp (20 * (1 - u)) *
      (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2 := by
  funext u; rfl

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have hmain : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun a => ∑ i ∈ t, f i a) μ ∧ ∫ a, ∑ i ∈ t, f i a ∂μ = ∑ i ∈ t, ∫ a, f i a ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a t ha ih =>
      intro ht
      have hfa : Integrable (f a) μ := ht a (Finset.mem_insert_self a t)
      have hsub := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact (hfa.add hsub.1).congr (Eventually.of_forall fun _ => rfl)
      · simp_rw [Finset.sum_insert ha]
        rw [integral_add hfa hsub.1, hsub.2]
  exact (hmain s hf).2

private lemma sum_deltaMain_eq_Kfn24 (N : ℕ) (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (p : ℝ × ℝ) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24),
      if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) *
          WC (lineC η p.1) (lineC η p.2) * GouWeightedDecay.deltaMain q (lineC η p.1) (lineC η p.2)) =
    (N : ℂ) * OneSidedOscSmallReflected.Kfn24 N
      (SmallCondParityReflected.lineFn (2 * η) p.1)
      (SmallCondParityReflected.lineFn (2 * η) p.2) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set s : ℂ := lineC η p.1
  set t : ℂ := lineC η p.2
  set z : ℂ := s + t - 1
  have hline1 : SmallCondParityReflected.lineFn (2 * η) p.1 = s := by
    dsimp only [s, SmallCondParityReflected.lineFn]
    exact (lineC_eq_half η p.1).symm
  have hline2 : SmallCondParityReflected.lineFn (2 * η) p.2 = t := by
    dsimp only [t, SmallCondParityReflected.lineFn]
    exact (lineC_eq_half η p.2).symm
  have hw_eq : wC = SmallCondParityReflected.wFn := by
    funext x
    unfold wC wR sincR SmallCondParityReflected.wFn SmallCondParityReflected.wR
      SmallCondParityReflected.sincR
    by_cases hx : x = 1 <;> simp [hx]
  have hG_eq : reflG s t = SmallCondParityReflected.Gfn s t := by
    unfold reflG SmallCondParityReflected.Gfn SmallCondParityReflected.Rfn
    rw [hw_eq]
  have hE_eq : ∀ q : ℕ, reflE q z = SmallCondParityReflected.Efn q z := by
    intro q
    unfold reflE reflB reflA SmallCondParityReflected.Efn SmallCondParityReflected.Bfn
      SmallCondParityReflected.tailQ SmallCondParityReflected.Afn
    rfl
  have hD_eq : ∀ q : ℕ, ΔC q = SmallCondParityReflected.deltaFn q := by
    intro q
    unfold ΔC SmallCondParityReflected.deltaFn
    rfl
  have hpow : (N : ℂ) ^ (s + t) = (N : ℂ) * (N : ℂ) ^ z := by
    rw [show s + t = 1 + z by dsimp [z]; ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  rw [hline1, hline2]
  unfold OneSidedOscSmallReflected.Kfn24 OneSidedOscSmallReflected.Sfn24
  rw [← hG_eq]
  change _ = (N : ℂ) * ((N : ℂ) ^ z *
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24),
      SmallCondParityReflected.deltaFn q * (q : ℂ) ^ (-z) * SmallCondParityReflected.Efn q z) *
    reflG s t)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  rw [dif_neg hq0, mul_assoc, deltaMain_eq_refl q hη hη1 s t (lineC_re η p.1) (lineC_re η p.2),
    hpow, hD_eq q, hE_eq q]
  ring

set_option maxHeartbeats 2000000 in
lemma main_assembly
    (hGRH : GouRatioBounds.GRH)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hext : (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 + (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 ≤ 1 / 64)
    (N : ℕ) (hN : 4000000000000000000 ≤ N) (hEven : Even N)
    (hint : -(N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
      (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
        if hq : q = 0 then (0 : ℂ) else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in {p | |p.1| ≤ HQ q ∧ |p.2| ≤ HQ q},
            Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
              deriv (fun v : ℂ => deriv (fun u : ℂ =>
                WC (lineC η p.1) (lineC η p.2) *
                  (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                      (lineC η p.1) (lineC η p.2) -
                    ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                      GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                      (lineC η p.1) (lineC η p.2) -
                    GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                      (lineC η p.1) (lineC η p.2))) 0) 0).re ≤ 11 / 64) :
    SS N * (Real.pi / 8) - massR N ≤ 3 / 8 := by
  have hNpos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have h2pi2_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have h2pi2_ge36 : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hDen_pos : (0 : ℝ) < (N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 := by positivity
  let D : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q)
  let Dsmall : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
  let Dlarge : Finset ℕ := N.divisors.filter (fun q => 25 ≤ q)
  have hD_disj : Disjoint Dsmall Dlarge := by
    rw [Finset.disjoint_left]
    intro q hqs hql
    have h1 := (Finset.mem_filter.mp hqs).2.2
    have h2 := (Finset.mem_filter.mp hql).2
    omega
  have hD_union : Dsmall ∪ Dlarge = D := by
    ext q
    simp only [Dsmall, Dlarge, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, h3, _⟩ | ⟨hq, h25⟩)
      · exact ⟨hq, h3⟩
      · exact ⟨hq, by omega⟩
    · rintro ⟨hq, h3⟩
      by_cases hle : q ≤ 24
      · exact Or.inl ⟨hq, h3, hle⟩
      · exact Or.inr ⟨hq, by omega⟩
  have hD_split : ∀ g : ℕ → ℂ, (∑ q ∈ D, g q) = (∑ q ∈ Dsmall, g q) + (∑ q ∈ Dlarge, g q) := by
    intro g
    rw [← hD_union, Finset.sum_union hD_disj]
  have hDsmall_sub : Dsmall ⊆ D := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩
  have hDlarge_sub : Dlarge ⊆ D := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, by have := (Finset.mem_filter.mp hq).2; omega⟩

  -- 1. Principal endpoint (q = 1)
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
          (Real.exp (20 * (1 - ((p.1 : ℝ) + (p.2 : ℝ)) / N)) *
            (if ((p.1 : ℝ) + (p.2 : ℝ)) / N = 1 then 1 else
              Real.sin (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1)) /
                (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1))) ^ 2) :=
      tsum_congr fun p => by unfold weightR wR sincR; ring
    have heq_int : (∫ u in Ioi (0 : ℝ), FF u) =
        (Real.pi / 8) * (∫ u in Ioi (0 : ℝ), u ^ 2 *
          (Real.exp (20 * (1 - u)) *
            (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2)) := by
      have : (fun u : ℝ => FF u) = fun u => (Real.pi / 8) * (u ^ 2 *
          (Real.exp (20 * (1 - u)) *
            (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2)) := by
        funext u; unfold FF wR sincR; ring
      rw [this, integral_const_mul]
    rw [heq_tsum, heq_int]
    have h2 := hPrinc.2
    dsimp only at h2
    have heq_abs :
        |(∑' p : ℕ × ℕ, Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
            ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
            (Real.exp (20 * (1 - ((p.1 : ℝ) + (p.2 : ℝ)) / N)) *
              (if ((p.1 : ℝ) + (p.2 : ℝ)) / N = 1 then 1 else
                Real.sin (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1)) /
                  (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1))) ^ 2)) -
          (N : ℝ) ^ 2 * ((Real.pi / 8) * ∫ u in Ioi (0 : ℝ), u ^ 2 *
            (Real.exp (20 * (1 - u)) *
              (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2))| =
        |(∑' p : ℕ × ℕ, Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
            ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
            (Real.exp (20 * (1 - ((p.1 : ℝ) + (p.2 : ℝ)) / N)) *
              (if ((p.1 : ℝ) + (p.2 : ℝ)) / N = 1 then 1 else
                Real.sin (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1)) /
                  (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1))) ^ 2)) -
          Real.pi / 8 * (N : ℝ) ^ 2 * ∫ u in Ioi (0 : ℝ), u ^ 2 *
            (Real.exp (20 * (1 - u)) *
              (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2)| := by
      congr 1; ring
    rw [heq_abs]
    exact h2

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

  -- 3. Induction excess + primitive projection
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
        simp only [DeletedPrimeProjection.K, dite_eq_right hqpos.ne', weightR, wC, wR, sincR,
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
      by_cases hcop : (p.1 * p.2).Coprime N
      · have hc := congrArg (fun r : ℝ => (r : ℂ)) (coprime_term_eq N p.1 p.2 hNpos hcop)
        simp only [eq_true hcop, true_and, true_or, ite_true, mul_zero, add_zero]
        by_cases hdvd : DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2
        · simp only [hdvd, ite_true] at hc ⊢
          push_cast at hc ⊢
          exact hc
        · simp only [hdvd, ite_false] at hc ⊢
          push_cast at hc ⊢
          exact hc
      · simp only [eq_false hcop, false_and, ite_false, zero_add, false_or]
        by_cases hdvd : DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2
        · simp only [hdvd, not_true_eq_false, ite_true, ite_false]
          have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
          push_cast
          field_simp [hφC]
        · simp only [hdvd, not_false_eq_true, ite_false, ite_true, mul_zero, Complex.ofReal_zero]
    have hcop_lem := coprime_sum_le_mass N hNpos
    have hex_eq : ∀ p : ℕ × ℕ,
        (if (p.1 * p.2).Coprime N ∨ ¬ (∏ pr ∈ N.primeFactors.filter (fun pr => ¬ pr ∣ p.1 * p.2),
              pr ^ N.factorization pr) ∣ p.1 + p.2 then (0 : ℝ) else
          ((∏ pr ∈ N.primeFactors.filter (fun pr => ¬ pr ∣ p.1 * p.2),
              pr ^ N.factorization pr).totient : ℝ) / (N.totient : ℝ) *
            Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
            (Real.exp (20 * (1 - ((p.1 : ℝ) + (p.2 : ℝ)) / N)) *
              (if ((p.1 : ℝ) + (p.2 : ℝ)) / N = 1 then 1 else
                Real.sin (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1)) /
                  (Real.pi * (((p.1 : ℝ) + (p.2 : ℝ)) / N - 1))) ^ 2) *
            ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) =
        (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
          ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p) := by
      intro p
      change (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else _) = _
      by_cases hcond : (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2
      · simp only [hcond, ite_true]
      · simp only [hcond, ite_false]
        unfold DeletedPrimeProjection.strip weightR wR sincR
        ring
    have hex_sum : Summable (fun p : ℕ × ℕ =>
        (N.totient : ℝ) * (if (p.1 * p.2).Coprime N ∨ ¬ DeletedPrimeProjection.strip N (p.1 * p.2) ∣ p.1 + p.2 then 0 else
          ((DeletedPrimeProjection.strip N (p.1 * p.2)).totient : ℝ) / (N.totient : ℝ) * weightR N p)) := by
      refine (hInd.1.mul_left (N.totient : ℝ)).congr fun p => ?_
      dsimp only
      exact congrArg ((N.totient : ℝ) * ·) (hex_eq p)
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
      dsimp only at hInd2
      rw [← tsum_congr hex_eq]
      exact hInd2
    linarith

  -- Split ∑ q ∈ N.divisors, Tq q into q = 1, q ∈ Dsmall, and q ∈ Dlarge
  have hT_split : (∑ q ∈ N.divisors, Tq q) =
      ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) + (∑ q ∈ Dsmall, Tq q) + (∑ q ∈ Dlarge, Tq q) := by
    have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hNpos.ne'
    have hT1 : Tq 1 = ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) := by
      dsimp only [Tq]
      simp_rw [coeff_one, mul_one]
      rw [Complex.ofReal_tsum]
    have hT2 : Tq 2 = 0 := by
      dsimp only [Tq]
      simp_rw [coeff_two, mul_zero, tsum_zero]
    have hT_D : (∑ q ∈ N.divisors, Tq q) = ((∑' p : ℕ × ℕ, weightR N p : ℝ) : ℂ) + ∑ q ∈ D, Tq q := by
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
    rw [hT_D, hD_split Tq, add_assoc]

  -- 4. Bound finite actual conductors 3 ≤ q ≤ 24 at η₀ = 1/32
  have hSmallAct_bound :
      ‖(∑ q ∈ Dsmall, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ)‖ ≤ 1 / 80 := by
    let η₀ : ℝ := 1 / 32
    have hη₀ : 0 < η₀ := by norm_num [η₀]
    have hη₀1 : η₀ ≤ 1 / 16 := by norm_num [η₀]
    have hFinAct := OneSidedOscActualBudgets.finite_actual_budget_of_grh hGRH N hN
    have hnorm_Npow0 : ∀ p : ℝ × ℝ,
        ‖(N : ℂ) ^ (lineC η₀ p.1 + lineC η₀ p.2)‖ = (N : ℝ) ^ (1 + 2 * η₀) := by
      intro p
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
      congr 1; simp [lineC_re]; ring
    have hper_small : ∀ q ∈ Dsmall,
        ‖Tq q‖ ≤ ((N : ℝ) ^ (1 + 2 * η₀) / (2 * Real.pi) ^ 2) *
          (if hq : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ, ‖WC (lineC η₀ p.1) (lineC η₀ p.2) *
              GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖) := by
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
        hGRH N q hN2 hq3 η₀ hη₀ hη₀1
      have hTq_eq : Tq q = (∫ p : ℝ × ℝ,
          (N : ℂ) ^ (lineC η₀ p.1 + lineC η₀ p.2) * WC (lineC η₀ p.1) (lineC η₀ p.2) *
            GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
        dsimp only [Tq]
        symm
        have he := hM.2.2
        convert he using 2
        · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [GouLogDerivative.logRatioSum, GouParityRecovery.prim, MulChar.star_eq_inv,
            WC, wC_eq_inline, lineC]
        · funext p
          simp only [DeletedPrimeProjection.K, dite_eq_right hq0, weightR, wR, sincR, Complex.ofReal_re]
      rw [hTq_eq, dite_eq_right hq0, norm_div, Complex.norm_real, Real.norm_of_nonneg h2pi2_pos.le]
      have h1 : ‖∫ p : ℝ × ℝ, (N : ℂ) ^ (lineC η₀ p.1 + lineC η₀ p.2) *
            WC (lineC η₀ p.1) (lineC η₀ p.2) *
            GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖ ≤
          ∫ p : ℝ × ℝ, ‖(N : ℂ) ^ (lineC η₀ p.1 + lineC η₀ p.2) *
            WC (lineC η₀ p.1) (lineC η₀ p.2) *
            GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖ :=
        norm_integral_le_integral_norm _
      have h2 : (∫ p : ℝ × ℝ, ‖(N : ℂ) ^ (lineC η₀ p.1 + lineC η₀ p.2) *
            WC (lineC η₀ p.1) (lineC η₀ p.2) *
            GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖) =
          (N : ℝ) ^ (1 + 2 * η₀) *
            ∫ p : ℝ × ℝ, ‖WC (lineC η₀ p.1) (lineC η₀ p.2) *
              GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [mul_assoc, norm_mul, hnorm_Npow0 p]
      rw [h2] at h1
      calc ‖∫ p : ℝ × ℝ, (N : ℂ) ^ (lineC η₀ p.1 + lineC η₀ p.2) *
              WC (lineC η₀ p.1) (lineC η₀ p.2) *
              GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖ / (2 * Real.pi) ^ 2
          ≤ ((N : ℝ) ^ (1 + 2 * η₀) *
              ∫ p : ℝ × ℝ, ‖WC (lineC η₀ p.1) (lineC η₀ p.2) *
                GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖) / (2 * Real.pi) ^ 2 :=
            div_le_div_of_nonneg_right h1 h2pi2_pos.le
        _ = _ := by ring
    have hpow0 : ((N : ℝ) ^ (1 + 2 * η₀) / (2 * Real.pi) ^ 2) / ((N : ℝ) * (N.totient : ℝ)) =
        (N : ℝ) ^ (2 * η₀) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
      rw [Real.rpow_add hNR0, Real.rpow_one]
      field_simp [hNR0.ne', hφ0.ne', h2pi2_pos.ne']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hNR0 hφ0).le]
    calc ‖∑ q ∈ Dsmall, Tq q‖ / ((N : ℝ) * (N.totient : ℝ))
        ≤ (∑ q ∈ Dsmall, ‖Tq q‖) / ((N : ℝ) * (N.totient : ℝ)) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) (mul_pos hNR0 hφ0).le
      _ ≤ (∑ q ∈ Dsmall, ((N : ℝ) ^ (1 + 2 * η₀) / (2 * Real.pi) ^ 2) *
            (if hq : q = 0 then (0 : ℝ) else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ, ‖WC (lineC η₀ p.1) (lineC η₀ p.2) *
                GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖)) /
            ((N : ℝ) * (N.totient : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hper_small) (mul_pos hNR0 hφ0).le
      _ = (N : ℝ) ^ (2 * η₀) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
            (∑ q ∈ Dsmall, if hq : q = 0 then (0 : ℝ) else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ, ‖WC (lineC η₀ p.1) (lineC η₀ p.2) *
                GouLogDerivative.logRatioSum q (lineC η₀ p.1) (lineC η₀ p.2)‖) := by
          rw [← Finset.mul_sum, mul_div_right_comm, hpow0]
      _ ≤ 1 / 80 := by
          convert hFinAct using 2
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq0 : q = 0
          · simp [hq0]
          · simp only [dite_eq_right hq0]
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            simp only [WC, wC_eq_inline, lineC, η₀, GouLogDerivative.logRatioSum,
              GouParityRecovery.prim, MulChar.star_eq_inv]

  -- 5. Define the five integrands at caller η for each q ∈ D and prove pointwise identity + integrability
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
        simp only [WC, wC_eq_inline, lineC])
    have h2 : (∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = Tq q := by
      dsimp only [Tq]
      rw [← hfeq, ← hgeq]
      have he := hM.2.2
      convert he using 2
      · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [WC, wC_eq_inline, lineC]
      · funext p
        simp only [weightR, wR, sincR, Complex.ofReal_re]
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
    refine (integrable_pow_mul hNpos (η := η) hbase).congr (Eventually.of_forall fun p => ?_)
    simp only [fRefl, dite_eq_right hq0, GouWeightedDecay.deltaMain, GouWeightedDecay.sumX]
    ring

  have hfDir_int : ∀ q ∈ D, Integrable (fDir q) := by
    intro q _
    refine (integrable_pow_mul hNpos (η := η) (integrable_direct_q q hη hη1)).congr
      (Eventually.of_forall fun p => ?_)
    dsimp only [fDir]; ring

  have hfRes_int : ∀ q ∈ D, Integrable (fRes q) := by
    intro q hq
    have heq : fRes q = fun p => fInv q p - fMain q p - fRefl q p - fDir q p := by
      funext p; linear_combination -(hpt_decomp q hq p)
    rw [heq]
    exact (((hfInv_prop q hq).1.sub (hfMain_int q hq)).sub (hfRefl_int q hq)).sub (hfDir_int q hq)

  -- Integrate decomposition and sum over q ∈ Dlarge
  have hsum_ident_large :
      (∑ q ∈ Dlarge, Tq q) =
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ, fRefl q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ, fDir q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ, fRes q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    have hper : ∀ q ∈ Dlarge,
        (∫ p : ℝ × ℝ, fInv q p) =
          (∫ p : ℝ × ℝ, fMain q p) + (∫ p : ℝ × ℝ, fRefl q p) +
          (∫ p : ℝ × ℝ, fDir q p) + (∫ p : ℝ × ℝ, fRes q p) := by
      intro q hq
      have hqD := hDlarge_sub hq
      have heq : fInv q = fun p => fMain q p + fRefl q p + fDir q p + fRes q p :=
        funext (hpt_decomp q hqD)
      have h12 : Integrable (fun p => fMain q p + fRefl q p) := (hfMain_int q hqD).add (hfRefl_int q hqD)
      have h123 : Integrable (fun p => fMain q p + fRefl q p + fDir q p) := h12.add (hfDir_int q hqD)
      rw [heq]
      dsimp only
      rw [integral_add h123 (hfRes_int q hqD),
        integral_add h12 (hfDir_int q hqD),
        integral_add (hfMain_int q hqD) (hfRefl_int q hqD)]
    calc
      (∑ q ∈ Dlarge, Tq q) = ∑ q ∈ Dlarge, (∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun q hq => (hfInv_prop q (hDlarge_sub hq)).2.symm
      _ = (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ, fInv q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_div]
      _ = (∑ q ∈ Dlarge, ((∫ p : ℝ × ℝ, fMain q p) + (∫ p : ℝ × ℝ, fRefl q p) +
            (∫ p : ℝ × ℝ, fDir q p) + (∫ p : ℝ × ℝ, fRes q p))) /
            (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl hper]
      _ = _ := by
        simp only [Finset.sum_add_distrib, add_div]

  -- 6. Evaluate full D main term and bound small Dsmall main term
  have hMain_barnes_sum : ∀ S : Finset ℕ, S ⊆ D →
      (∑ q ∈ S, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (∫ y : ℝ,
          (∑ q ∈ S,
            (GouConductorProjection.count q : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
          (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    intro S hSD
    have hterm_int : ∀ q ∈ S, Integrable (fun y : ℝ =>
        (GouConductorProjection.count q : ℂ) *
          ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          ((Real.pi / 8 : ℝ) : ℂ) *
          mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp (hSD hq)).2
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      exact (main_term_barnes_reduction N q hN2 hq3 hη hη1).2.1
    have hsum_barnes :
        (∑ q ∈ S, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) =
          (N : ℂ) * ((∫ y : ℝ,
            (∑ q ∈ S,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
            ((2 * Real.pi : ℝ) : ℂ)) := by
      calc (∑ q ∈ S, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
          = ∑ q ∈ S, (N : ℂ) * ((∫ y : ℝ,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                ((Real.pi / 8 : ℝ) : ℂ) *
                mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
              ((2 * Real.pi : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq3 : 3 ≤ q := (Finset.mem_filter.mp (hSD hq)).2
            have hq0 : q ≠ 0 := by omega
            letI : NeZero q := ⟨hq0⟩
            have hb := (main_term_barnes_reduction N q hN2 hq3 hη hη1).2.2
            convert hb using 2
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            simp only [fMain, dite_eq_right hq0]
        _ = (N : ℂ) * ((∑ q ∈ S, ∫ y : ℝ,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                ((Real.pi / 8 : ℝ) : ℂ) *
                mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
              ((2 * Real.pi : ℝ) : ℂ)) := by
            rw [← Finset.mul_sum, Finset.sum_div]
        _ = _ := by
            rw [← integral_finset_sum_aux S hterm_int]
            congr 2
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp only [Finset.sum_mul]
    have hdiv_step :
        (∑ q ∈ S, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
          ((∑ q ∈ S, (∫ p : ℝ × ℝ, fMain q p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ))) /
            (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_div, div_div]
      congr 1; push_cast; ring
    rw [hdiv_step, hsum_barnes]
    set Ival : ℂ := ∫ y : ℝ,
      (∑ q ∈ S,
        (GouConductorProjection.count q : ℂ) *
          ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
    have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
    have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast
    field_simp [hNC, hφC, h2piC]

  have hMain_eval :
      (∑ q ∈ D, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ((SS N * (Real.pi / 8) -
          (∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) /
            (N.totient : ℝ) : ℝ) : ℂ) := by
    rw [hMain_barnes_sum D (Finset.Subset.refl D)]
    have hMC := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
      N hN2 hEven (2 * η) (by linarith) (by linarith)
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
      have hI_eq :
          (∫ y : ℝ,
            (∑ q ∈ D,
              (GouConductorProjection.count q : ℂ) *
                ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) =
          ∫ y : ℝ,
            (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
              ((if hq : q = 0 then 0 else
                  letI : NeZero q := ⟨hq⟩
                  if q = 1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℕ) : ℂ) *
                ((N : ℂ) / q) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                (((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
                    (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) /
                      (1 - 1 / (p : ℂ)) ^ 2 else 1) *
                  (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1))))) *
              ((Real.pi / 8 : ℝ) : ℂ) *
              mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
                (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
                ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        rw [wC_eq_inline]
        refine congrArg (fun S : ℂ => S * ((Real.pi / 8 : ℝ) : ℂ) * _) ?_
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
        rw [K_main_eq_D q hq3]
        rfl
      have hS_eq :
          ((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0 : ℝ) : ℂ) =
          ∑' h : ℕ, if 0 < h ∧ Even h then
            ((2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
              ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) : ℝ) : ℂ) *
            (((Real.pi / 8) * ((h : ℝ) / (N : ℝ)) ^ 2 *
              (((Real.exp (20 * (1 - (h : ℝ) / (N : ℝ))) *
                (if (h : ℝ) / (N : ℝ) = 1 then 1 else
                  Real.sin (Real.pi * ((h : ℝ) / (N : ℝ) - 1)) /
                    (Real.pi * ((h : ℝ) / (N : ℝ) - 1))) ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) else 0 := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun h => ?_
        by_cases hh : 0 < h ∧ Even h
        · simp only [hh, and_self, ite_true, SS, C0, FF, wR, sincR]
          simp only [Complex.ofReal_re]
          push_cast
          rfl
        · simp [hh]
      rw [hI_eq, hS_eq]
      exact hm
    have hsub := eq_sub_of_add_eq hMC_eq
    have hφC : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
    have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    set IvalD : ℂ := ∫ y : ℝ,
      (∑ q ∈ D,
        (GouConductorProjection.count q : ℂ) *
          ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)
    have hdiv :
        IvalD / (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (IvalD / ((2 * Real.pi : ℝ) : ℂ)) / (N.totient : ℂ) := by
      rw [div_div]; congr 1; push_cast; ring
    rw [hdiv, hsub]
    push_cast
    field_simp [hφC]

  have hSmallMain_bound :
      ‖(∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 512 := by
    rw [hMain_barnes_sum Dsmall hDsmall_sub]
    have hSM := (OneSidedOscSmallMain.small_main_budget_24 N hN (2 * η) (by linarith) (by linarith)).2
    dsimp only at hSM
    have hI_eq :
        (∫ y : ℝ,
          (∑ q ∈ Dsmall,
            (GouConductorProjection.count q : ℂ) *
              ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) =
        ∫ y : ℝ,
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24),
            ((if hq : q = 0 then 0 else
                letI : NeZero q := ⟨hq⟩
                if q = 1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℕ) : ℂ) *
              ((N : ℂ) / q) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              (((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
                  (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) /
                    (1 - 1 / (p : ℂ)) ^ 2 else 1) *
                (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1))))) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
              (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
              ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      rw [wC_eq_inline]
      refine congrArg (fun S : ℂ => S * ((Real.pi / 8 : ℝ) : ℂ) * _) ?_
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
      rw [K_main_eq_D q hq3]
      rfl
    rw [hI_eq]
    exact hSM

  -- 7. Bound reflected parity (full D and small Dsmall)
  have hRefl_bound :
      ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 120 := by
    have hsum_int : (∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) =
        ∫ p : ℝ × ℝ, (N : ℂ) * reflF N (2 * η) p := by
      rw [← integral_finset_sum_aux D hfRefl_int]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      exact sum_deltaMain_eq_reflF N hNpos hη hη1 p
    rw [hsum_int, integral_const_mul]
    have hcancel :
        ((N : ℂ) * ∫ p : ℝ × ℝ, reflF N (2 * η) p) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (∫ p : ℝ × ℝ, reflF N (2 * η) p) /
          (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      set Ir := ∫ p : ℝ × ℝ, reflF N (2 * η) p
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
      have hden2 : (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos hφ0 h2pi2_pos).ne'
      push_cast at hden2 ⊢
      field_simp [hNC, hden2]
    rw [hcancel]
    have hr := Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParitySmallBudget
      N hN (2 * η) (by linarith) (by linarith)
    dsimp only at hr
    have hIeq : (∫ p : ℝ × ℝ, reflF N (2 * η) p) =
        ∫ p : ℝ × ℝ,
          (N : ℂ) ^ ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
            (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
              ((ArithmeticFunction.moebius q : ℂ) +
                if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
              (q : ℂ) ^ (-((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
              ((∏ pr ∈ q.primeFactors,
                (1 - (pr : ℂ) ^ (-1 + ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                    ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) *
                (1 - (pr : ℂ) ^ (-1 - ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                    ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) /
                (1 - 1 / (pr : ℂ)) ^ 2) *
              (∏' pr : ℕ, if Nat.Prime pr ∧ ¬ pr ∣ q then
                1 - ((1 - (pr : ℂ) ^ (-((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) / ((pr : ℂ) - 1)) ^ 2 else 1))) *
            ((Real.pi : ℂ) *
              (Complex.Gamma ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I + 1 / 2) *
                Complex.Gamma ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I + 1 / 2) /
                (Complex.Gamma ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) *
                  Complex.Gamma ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
                  ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                    ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) *
              (riemannZeta ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
                riemannZeta (1 + ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) /
                ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
              ((Complex.sin ((Real.pi : ℂ) * ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)))⁻¹ +
                (Complex.sin ((Real.pi : ℂ) * ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))⁻¹) *
              mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
                (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
                ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + 2 * η) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1)) := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [reflF, reflS, reflG, reflE, reflA, reflB, ΔC, wC_eq_inline]
    rw [hIeq]
    exact hr

  have hSmallRefl_bound :
      ‖(∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 4096 := by
    have hsum_int : (∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fRefl q p) =
        ∫ p : ℝ × ℝ, (N : ℂ) * OneSidedOscSmallReflected.Kfn24 N
          (SmallCondParityReflected.lineFn (2 * η) p.1)
          (SmallCondParityReflected.lineFn (2 * η) p.2) := by
      rw [← integral_finset_sum_aux Dsmall (fun q hq => hfRefl_int q (hDsmall_sub hq))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      exact sum_deltaMain_eq_Kfn24 N hNpos hη hη1 p
    rw [hsum_int, integral_const_mul]
    have hcancel :
        ((N : ℂ) * ∫ p : ℝ × ℝ, OneSidedOscSmallReflected.Kfn24 N
            (SmallCondParityReflected.lineFn (2 * η) p.1)
            (SmallCondParityReflected.lineFn (2 * η) p.2)) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (∫ p : ℝ × ℝ, OneSidedOscSmallReflected.Kfn24 N
            (SmallCondParityReflected.lineFn (2 * η) p.1)
            (SmallCondParityReflected.lineFn (2 * η) p.2)) /
          (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      set Isr := ∫ p : ℝ × ℝ, OneSidedOscSmallReflected.Kfn24 N
        (SmallCondParityReflected.lineFn (2 * η) p.1)
        (SmallCondParityReflected.lineFn (2 * η) p.2)
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR0.ne'
      have hden2 : (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos hφ0 h2pi2_pos).ne'
      push_cast at hden2 ⊢
      field_simp [hNC, hden2]
    rw [hcancel]
    exact (OneSidedOscSmallReflected.small_reflected_budget_24 N hN (2 * η) (by linarith) (by linarith)).2

  -- 8. Bound direct parity diagonal (full D and small Dsmall)
  have hDir_bound :
      ‖(∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 2 ^ 18 := by
    have hDP := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal N hN η hη hη1
    have hsum_int : (∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) =
        ∫ p : ℝ × ℝ,
          (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * WC (lineC η p.1) (lineC η p.2) *
            (∑ q ∈ D, (ΔR q : ℂ) * PC q (lineC η p.1 + lineC η p.2)) := by
      rw [← integral_finset_sum_aux D hfDir_int]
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
          ((N : ℝ) * (N.totient : ℝ)) : ℝ) : ℂ) := by
      have h2 := hDP.2.1
      dsimp only at h2
      convert h2 using 2
      · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [WC, wC_eq_inline, lineC, ΔR, PC, D]
      · rw [wR_eq_inline]
    have hloss_nn : 0 ≤ (∑' n : ℕ, if ((∀ p ∈ N.primeFactors, 2 < p → p ∣ n) ∧ (4 ∣ N → 2 ∣ n)) then 0 else
        ((n : ℝ) / (N : ℝ)) * wR (2 * (n : ℝ) / (N : ℝ)) *
          (ArithmeticFunction.vonMangoldt n) ^ 2) / ((N : ℝ) * (N.totient : ℝ)) := hDP.2.2.1
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hloss_nn]
    exact hDP.2.2.2

  have hSmallDir_bound :
      ‖(∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤
        1 / 4096 := by
    have hSD := (OneSidedOscSmallDirect.direct_budget N hN (2 * η) (by linarith) (by linarith)).2
    have hsum_int : (∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fDir q p) =
        ∫ p : ℝ × ℝ,
          (N : ℂ) ^ (OneSidedOscSmallDirect.lineFn (2 * η / 2) p.1 +
              OneSidedOscSmallDirect.lineFn (2 * η / 2) p.2) *
            OneSidedOscSmallDirect.WFn (OneSidedOscSmallDirect.lineFn (2 * η / 2) p.1)
              (OneSidedOscSmallDirect.lineFn (2 * η / 2) p.2) *
            (∑ q ∈ Dsmall, OneSidedOscSmallDirect.DeltaFn q *
              OneSidedOscSmallDirect.PFn q
                (OneSidedOscSmallDirect.lineFn (2 * η / 2) p.1 +
                  OneSidedOscSmallDirect.lineFn (2 * η / 2) p.2)) := by
      rw [← integral_finset_sum_aux Dsmall (fun q hq => hfDir_int q (hDsmall_sub hq))]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hline_eq : ∀ y : ℝ, OneSidedOscSmallDirect.lineFn (2 * η / 2) y = lineC η y := by
        intro y
        unfold OneSidedOscSmallDirect.lineFn lineC
        congr 2; ring
      have hw_eq : (fun u : ℝ => (OneSidedOscSmallDirect.wFn u : ℂ)) = wC := by
        funext u
        unfold OneSidedOscSmallDirect.wFn OneSidedOscSmallDirect.sincFn wC wR sincR
        by_cases hu : u = 1 <;> simp [hu]
      have hW_eq : ∀ s t : ℂ, OneSidedOscSmallDirect.WFn s t = WC s t := by
        intro s t
        unfold OneSidedOscSmallDirect.WFn WC
        rw [hw_eq]
      have hD_eq : ∀ q : ℕ, OneSidedOscSmallDirect.DeltaFn q = ΔC q := fun _ => rfl
      have hP_eq : ∀ q : ℕ, ∀ z : ℂ, OneSidedOscSmallDirect.PFn q z = PC q z := fun _ _ => rfl
      simp only [fDir, hline_eq, hW_eq, hD_eq, hP_eq, ← Finset.mul_sum]
    rw [hsum_int]
    exact hSD

  -- 9. Split Dlarge residual into interior box (one-sided real part) + exterior (absolute bound)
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
  have hRes_split :
      (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ, fRes q p) =
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in boxQ q, fRes q p) +
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q, fRes q p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← hcompl q, integral_add_compl (hmeas_box q) (hfRes_int q (hDlarge_sub hq))]

  -- 9a. One-sided interior bound (using phase factorization and hypothesis hint)
  have hInt_re_bound :
      -(((∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in boxQ q, fRes q p) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re) ≤ 11 / 64 := by
    have hfactor : ∀ q ∈ Dlarge,
        (∫ p : ℝ × ℝ in boxQ q, fRes q p) =
          (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) *
            (if hq : q = 0 then (0 : ℂ) else
              letI : NeZero q := ⟨hq⟩
              ∫ p : ℝ × ℝ in boxQ q,
                Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
                  deriv (fun v : ℂ => deriv (fun u : ℂ =>
                    WC (lineC η p.1) (lineC η p.2) *
                      (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                          (lineC η p.1) (lineC η p.2) -
                        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                          GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                          (lineC η p.1) (lineC η p.2) -
                        GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                          (lineC η p.1) (lineC η p.2))) 0) 0) := by
      intro q hq
      have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      rw [dif_neg hq0, ← integral_const_mul]
      refine setIntegral_congr_fun (hmeas_box q) fun p _ => ?_
      simp only [fRes, dif_neg hq0, cpow_lineC_add_eq hNpos η p.1 p.2, mul_assoc]
    have hsum_eq :
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in boxQ q, fRes q p) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (((N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) : ℝ) : ℂ) *
          (∑ q ∈ Dlarge, if hq : q = 0 then (0 : ℂ) else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in boxQ q,
              Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
                deriv (fun v : ℂ => deriv (fun u : ℂ =>
                  WC (lineC η p.1) (lineC η p.2) *
                    (GouParityRecovery.parityRatio q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                        GouDirectKernelBound.directPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2) -
                      GouResidualIdentification.reflectedPiece q (lineC η p.1 + u) (lineC η p.2 + v)
                        (lineC η p.1) (lineC η p.2))) 0) 0) := by
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, mul_div_right_comm]
      congr 1
      rw [← Complex.ofReal_div]
      congr 1
      rw [Real.rpow_add hNR0, Real.rpow_one]
      field_simp [hNR0.ne', hφ0.ne', h2pi2_pos.ne']
    rw [hsum_eq, Complex.re_ofReal_mul, ← neg_mul, ← neg_div]
    exact hint

  -- 9b. Exterior residual bound (keeping 1 / (2π)² ≤ 1 / 36)
  have hExt_bound :
      ‖(∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q, fRes q p) /
        (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 2304 := by
    have hSE := OneSidedOscActualBudgets.shortened_exterior_of_grh hGRH η hη hη1 N hN
    have hDE := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior η hη hη1 N hN
    have hnorm_Npow (p : ℝ × ℝ) : ‖(N : ℂ) ^ (lineC η p.1 + lineC η p.2)‖ = (N : ℝ) ^ (1 + 2 * η) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
      congr 1; simp [lineC_re]; ring
    have hext_per_q : ∀ q ∈ Dlarge,
        ‖∫ p : ℝ × ℝ in extQ q, fRes q p‖ ≤
          (N : ℝ) ^ (1 + 2 * η) *
            ((if hq : q = 0 then (0 : ℝ) else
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
      have hqD := hDlarge_sub hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hqD).2
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      rw [dif_neg hq0]
      have hint_a : Integrable (fun p : ℝ × ℝ =>
          ‖WC (lineC η p.1) (lineC η p.2) *
            GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖) := by
        have ha := (OneSidedOscActualBudgets.actual_tail_of_grh hGRH η hη hη1 q hq3).1
        exact ha.norm.congr (Eventually.of_forall fun p => rfl)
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
      have hpt_ext : ∀ p : ℝ × ℝ, ‖fRes q p‖ ≤
          (N : ℝ) ^ (1 + 2 * η) *
            ((‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) := by
        intro p
        simp only [fRes, dite_eq_right hq0]
        rw [norm_mul, hnorm_Npow]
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
        have htri := norm_sub_le
          (WC (lineC η p.1) (lineC η p.2) *
            GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2))
          (WC (lineC η p.1) (lineC η p.2) *
            GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
            GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2))
        exact (norm_sub_le _ _).trans (by linarith [htri])
      calc ‖∫ p in extQ q, fRes q p‖
          ≤ ∫ p in extQ q, ‖fRes q p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p in extQ q, (N : ℝ) ^ (1 + 2 * η) *
              ((‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
                ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) :=
            integral_mono (hfRes_int q hqD).norm.integrableOn hdom_ext hpt_ext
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
              (hint_a.add hint_r).congr (Eventually.of_forall fun _ => rfl)
            rw [integral_const_mul, integral_add hint_ar.integrableOn hint_d.integrableOn]
    have hSE_match :
        (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
          (∑ q ∈ D, if hq : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
              ‖WC (lineC η p.1) (lineC η p.2) *
                  GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                  GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) ≤
        (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
      convert hSE using 2
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [dite_eq_right hq0]
        letI : NeZero q := ⟨hq0⟩
        refine setIntegral_congr_fun ((hmeas_box q).compl.congr (hcompl q)) fun p _ => ?_
        simp only [GouMainParity.signedH, ← num_eq_Me, ← K_eq_kernel, WC, wC_eq_inline, lineC,
          GouLogDerivative.logRatioSum, GouParityRecovery.prim, GouMainAnalytic.X,
          GouMainAnalytic.Z, GouReciprocalKernel.finiteEuler, GouEulerStrip.A, GouEulerStrip.factor]
    have hDE_match :
        (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
          (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) ≤
        (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 := by
      convert hDE using 2
      refine Finset.sum_congr rfl fun q _ => ?_
      refine setIntegral_congr_fun ((hmeas_box q).compl.congr (hcompl q)) fun p _ => ?_
      simp only [WC, wC_eq_inline, lineC, ΔC, PC]
    have hSE_sub :
        (∑ q ∈ Dlarge, if hq : q = 0 then (0 : ℝ) else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) ≤
        (∑ q ∈ D, if hq : q = 0 then (0 : ℝ) else
          letI : NeZero q := ⟨hq⟩
          ∫ p : ℝ × ℝ in extQ q,
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
            ‖WC (lineC η p.1) (lineC η p.2) *
                GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hDlarge_sub fun q _ _ => ?_
      split_ifs
      · exact le_rfl
      · exact integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hDE_sub :
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q,
          ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) ≤
        (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
          ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hDlarge_sub fun q _ _ =>
        integral_nonneg fun _ => norm_nonneg _
    have hpow_split : (N : ℝ) ^ (1 + 2 * η) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) =
        (1 / (2 * Real.pi) ^ 2) * ((N : ℝ) ^ (2 * η) / (N.totient : ℝ)) := by
      rw [Real.rpow_add hNR0, Real.rpow_one]
      field_simp [hNR0.ne', hφ0.ne', h2pi2_pos.ne']
    have hinv36 : 1 / (2 * Real.pi) ^ 2 ≤ 1 / 36 :=
      one_div_le_one_div_of_le (by norm_num) h2pi2_ge36
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hDen_pos.le]
    calc ‖∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q, fRes q p‖ / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2)
        ≤ (∑ q ∈ Dlarge, ‖∫ p : ℝ × ℝ in extQ q, fRes q p‖) / ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) hDen_pos.le
      _ ≤ ((N : ℝ) ^ (1 + 2 * η) *
            ((∑ q ∈ Dlarge, if hq : q = 0 then (0 : ℝ) else
                letI : NeZero q := ⟨hq⟩
                ∫ p : ℝ × ℝ in extQ q,
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                      GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
            (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖))) /
            ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hDen_pos.le
          have hs := Finset.sum_le_sum hext_per_q
          rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
          exact hs
      _ ≤ ((N : ℝ) ^ (1 + 2 * η) *
            ((∑ q ∈ D, if hq : q = 0 then (0 : ℝ) else
                letI : NeZero q := ⟨hq⟩
                ∫ p : ℝ × ℝ in extQ q,
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouLogDerivative.logRatioSum q (lineC η p.1) (lineC η p.2)‖ +
                  ‖WC (lineC η p.1) (lineC η p.2) *
                      GouMainParity.signedH q (lineC η p.1) (lineC η p.2) *
                      GouReflectedKernel.kernel q (lineC η p.1) (lineC η p.2)‖) +
            (∑ q ∈ D, ∫ p : ℝ × ℝ in extQ q,
              ‖WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)‖))) /
            ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hSE_sub hDE_sub) (Real.rpow_nonneg hNR0.le _))
            hDen_pos.le
      _ = (1 / (2 * Real.pi) ^ 2) *
            ((N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
              (∑ q ∈ D, if hq : q = 0 then (0 : ℝ) else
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
      _ ≤ (1 / (2 * Real.pi) ^ 2) * (1 / 64) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hSE_match, hDE_match, hext]
      _ ≤ (1 / 36) * (1 / 64) := mul_le_mul_of_nonneg_right hinv36 (by norm_num)
      _ = 1 / 2304 := by norm_num

  -- 10. Combine all terms in ℝ
  have hlarge_sub (g : ℕ → ℂ) :
      (∑ q ∈ Dlarge, g q) = (∑ q ∈ D, g q) - (∑ q ∈ Dsmall, g q) :=
    eq_sub_of_add_eq' (hD_split g).symm
  have hdiv_all :
      (∑ q ∈ N.divisors, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
        ((SS N * (Real.pi / 8) : ℝ) : ℂ) +
        ((((∑' p : ℕ × ℕ, weightR N p) - (N : ℝ) ^ 2 * (∫ u in Ioi (0 : ℝ), FF u)) /
          ((N : ℝ) * (N.totient : ℝ)) : ℝ) : ℂ) -
        ((((∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0) -
          (N : ℝ) * (∫ u in Ioi (0 : ℝ), FF u)) / (N.totient : ℝ) : ℝ) : ℂ) +
        (∑ q ∈ Dsmall, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) -
        (∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fMain q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fRefl q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) -
        (∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fDir q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q, fRes q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) +
        (∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in boxQ q, fRes q p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    rw [hT_split, hsum_ident_large, hRes_split,
      hlarge_sub (fun q => ∫ p : ℝ × ℝ, fMain q p),
      hlarge_sub (fun q => ∫ p : ℝ × ℝ, fRefl q p),
      hlarge_sub (fun q => ∫ p : ℝ × ℝ, fDir q p)]
    have hdiv_split (X : ℂ) :
        X / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) =
          X / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
      rw [div_div]; congr 1; push_cast; ring
    simp only [add_div, sub_div, hdiv_split, hMain_eval]
    set sTqSmall : ℂ := ∑ q ∈ Dsmall, Tq q
    set sMainSmall : ℂ := ∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fMain q p
    set sReflAll : ℂ := ∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p
    set sReflSmall : ℂ := ∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fRefl q p
    set sDirAll : ℂ := ∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p
    set sDirSmall : ℂ := ∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fDir q p
    set sResExt : ℂ := ∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q, fRes q p
    set sResBox : ℂ := ∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in boxQ q, fRes q p
    set sW : ℝ := ∑' p : ℕ × ℕ, weightR N p
    set sPole : ℝ := ∑' h : ℕ, if 0 < h ∧ Even h then SS h * FF ((h : ℝ) / (N : ℝ)) else 0
    set iFF : ℝ := ∫ u in Ioi (0 : ℝ), FF u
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
  have hE_sact : |((∑ q ∈ Dsmall, Tq q) / (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ)).re| ≤ 1 / 80 :=
    (Complex.abs_re_le_norm _).trans hSmallAct_bound
  have hE_smain : |((∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fMain q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 512 :=
    (Complex.abs_re_le_norm _).trans hSmallMain_bound
  have hE_refl : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fRefl q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 120 :=
    (Complex.abs_re_le_norm _).trans hRefl_bound
  have hE_srefl : |((∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fRefl q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 4096 :=
    (Complex.abs_re_le_norm _).trans hSmallRefl_bound
  have hE_dir : |((∑ q ∈ D, ∫ p : ℝ × ℝ, fDir q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 2 ^ 18 :=
    (Complex.abs_re_le_norm _).trans hDir_bound
  have hE_sdir : |((∑ q ∈ Dsmall, ∫ p : ℝ × ℝ, fDir q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 4096 :=
    (Complex.abs_re_le_norm _).trans hSmallDir_bound
  have hE_ext : |((∑ q ∈ Dlarge, ∫ p : ℝ × ℝ in extQ q, fRes q p) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)).re| ≤ 1 / 2304 :=
    (Complex.abs_re_le_norm _).trans hExt_bound
  have hE1' := abs_le.mp hE1
  have hE2' := abs_le.mp hE2
  have hE_sact' := abs_le.mp hE_sact
  have hE_smain' := abs_le.mp hE_smain
  have hE_refl' := abs_le.mp hE_refl
  have hE_srefl' := abs_le.mp hE_srefl
  have hE_dir' := abs_le.mp hE_dir
  have hE_sdir' := abs_le.mp hE_sdir
  have hE_ext' := abs_le.mp hE_ext
  linarith

end
end OscRelaxedAssembly

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtOscillatoryInteriorRelaxedBudget : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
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
    let C := fun (N : ℕ) (η : ℝ) (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        Complex.exp (((Real.log (N : ℝ) * (p.1+p.2) : ℝ) : ℂ)*Complex.I) *
          deriv (fun v : ℂ => deriv (fun u : ℂ => F q (line η p.1) (line η p.2) u v) 0) 0
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      (2 : ℝ)^(-90 : ℝ)/η^2 + (2 : ℝ)^(-90 : ℝ)/η^3 ≤ 1/64 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
      -(N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then 0 else @C N η q ⟨hq⟩).re ≤ 11/64 →
      SS N*(Real.pi/8)-mass N ≤ 3/8) := by
  classical
  intro ζq Aq Zq prim Me Xqe Hq invq Bq regularMain GRH sinc w W signedH signedR F C₀ SS line H C mass
    hGRH η hη hη1 hext N hN hEven hint
  have hGRH' : GouRatioBounds.GRH := hGRH
  have hw : w = OneSidedOscBridge.wC := funext fun _ => rfl
  have hW : W = OneSidedOscBridge.WC := funext fun s => funext fun t => by
    dsimp only [W, OneSidedOscBridge.WC]; rw [hw]
  have hline : line = OneSidedOscBridge.lineC := rfl
  have hH : H = OneSidedOscBridge.HQ := rfl
  have hζq : ζq = GouMainAnalytic.Z := rfl
  have hAq : Aq = GouEulerStrip.A := by
    funext q a b c d
    dsimp only [Aq, GouEulerStrip.A, GouEulerStrip.factor]
  have hMe : ∀ (q : ℕ) [NeZero q] (e : ℕ), Me q e = GouMainAnalytic.Me q e := fun _ _ _ => rfl
  have hXqe : Xqe = GouMainAnalytic.X := rfl
  have hsignedH : ∀ (q : ℕ) [NeZero q] (a b : ℂ), signedH q a b = GouMainParity.signedH q a b :=
    fun _ _ _ _ => rfl
  have hsignedR : ∀ (q : ℕ) [NeZero q] (a b s t : ℂ),
      signedR q a b s t = GouParityRecovery.parityRatio q a b s t := fun q _ a b s t => by
    dsimp only [signedR, prim]
    simp only [GouParityRecovery.parityRatio, GouParityRecovery.prim, MulChar.star_eq_inv]
  have hBq : ∀ (q : ℕ) (a b s t : ℂ), Bq q a b s t = GouMainAnalytic.B q a b s t :=
    fun q a b s t => by
      dsimp only [Bq, invq, GouMainAnalytic.B]
      rw [hζq, hAq, OneSidedOscBridge.invq_eq_invZetaQ, OneSidedOscBridge.invq_eq_invZetaQ]
  have hF : ∀ (q : ℕ) [NeZero q] (s t u v : ℂ),
      F q s t u v =
        OneSidedOscBridge.WC s t *
          (GouParityRecovery.parityRatio q (s + u) (t + v) s t -
            ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
              GouDirectKernelBound.directPiece q (s + u) (t + v) s t -
            GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) := by
    intro q _ s t u v
    dsimp only [F, GouDirectKernelBound.directPiece, GouResidualIdentification.reflectedPiece]
    rw [hW, hsignedR, hMe, hMe, hζq, hBq, hBq, hsignedH]
    ring
  have hC : ∀ (q : ℕ) [NeZero q],
      @C N η q _ =
        ∫ p : ℝ × ℝ in {p | |p.1| ≤ OneSidedOscBridge.HQ q ∧ |p.2| ≤ OneSidedOscBridge.HQ q},
          Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
            deriv (fun v : ℂ => deriv (fun u : ℂ =>
              OneSidedOscBridge.WC (OneSidedOscBridge.lineC η p.1)
                  (OneSidedOscBridge.lineC η p.2) *
                (GouParityRecovery.parityRatio q
                    (OneSidedOscBridge.lineC η p.1 + u)
                    (OneSidedOscBridge.lineC η p.2 + v)
                    (OneSidedOscBridge.lineC η p.1)
                    (OneSidedOscBridge.lineC η p.2) -
                  ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                    GouDirectKernelBound.directPiece q
                    (OneSidedOscBridge.lineC η p.1 + u)
                    (OneSidedOscBridge.lineC η p.2 + v)
                    (OneSidedOscBridge.lineC η p.1)
                    (OneSidedOscBridge.lineC η p.2) -
                  GouResidualIdentification.reflectedPiece q
                    (OneSidedOscBridge.lineC η p.1 + u)
                    (OneSidedOscBridge.lineC η p.2 + v)
                    (OneSidedOscBridge.lineC η p.1)
                    (OneSidedOscBridge.lineC η p.2))) 0) 0 := by
    intro q _
    dsimp only [C]
    rw [hH, hline]
    simp_rw [hF]
  have hint' :
      -(N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then (0 : ℂ) else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in {p | |p.1| ≤ OneSidedOscBridge.HQ q ∧
                |p.2| ≤ OneSidedOscBridge.HQ q},
              Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
                deriv (fun v : ℂ => deriv (fun u : ℂ =>
                  OneSidedOscBridge.WC (OneSidedOscBridge.lineC η p.1)
                      (OneSidedOscBridge.lineC η p.2) *
                    (GouParityRecovery.parityRatio q
                        (OneSidedOscBridge.lineC η p.1 + u)
                        (OneSidedOscBridge.lineC η p.2 + v)
                        (OneSidedOscBridge.lineC η p.1)
                        (OneSidedOscBridge.lineC η p.2) -
                      ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                        GouDirectKernelBound.directPiece q
                        (OneSidedOscBridge.lineC η p.1 + u)
                        (OneSidedOscBridge.lineC η p.2 + v)
                        (OneSidedOscBridge.lineC η p.1)
                        (OneSidedOscBridge.lineC η p.2) -
                      GouResidualIdentification.reflectedPiece q
                        (OneSidedOscBridge.lineC η p.1 + u)
                        (OneSidedOscBridge.lineC η p.2 + v)
                        (OneSidedOscBridge.lineC η p.1)
                        (OneSidedOscBridge.lineC η p.2))) 0) 0).re ≤ 11 / 64 := by
    have hsum_eq :
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then (0 : ℂ) else @C N η q ⟨hq⟩) =
        ∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then (0 : ℂ) else
            letI : NeZero q := ⟨hq⟩
            ∫ p : ℝ × ℝ in {p | |p.1| ≤ OneSidedOscBridge.HQ q ∧
                |p.2| ≤ OneSidedOscBridge.HQ q},
              Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) *
                deriv (fun v : ℂ => deriv (fun u : ℂ =>
                  OneSidedOscBridge.WC (OneSidedOscBridge.lineC η p.1)
                      (OneSidedOscBridge.lineC η p.2) *
                    (GouParityRecovery.parityRatio q
                        (OneSidedOscBridge.lineC η p.1 + u)
                        (OneSidedOscBridge.lineC η p.2 + v)
                        (OneSidedOscBridge.lineC η p.1)
                        (OneSidedOscBridge.lineC η p.2) -
                      ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
                        GouDirectKernelBound.directPiece q
                        (OneSidedOscBridge.lineC η p.1 + u)
                        (OneSidedOscBridge.lineC η p.2 + v)
                        (OneSidedOscBridge.lineC η p.1)
                        (OneSidedOscBridge.lineC η p.2) -
                      GouResidualIdentification.reflectedPiece q
                        (OneSidedOscBridge.lineC η p.1 + u)
                        (OneSidedOscBridge.lineC η p.2 + v)
                        (OneSidedOscBridge.lineC η p.1)
                        (OneSidedOscBridge.lineC η p.2))) 0) 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [dite_eq_right hq0]
        letI : NeZero q := ⟨hq0⟩
        exact hC q
    rwa [← hsum_eq]
  exact OscRelaxedAssembly.main_assembly hGRH' η hη hη1 hext N hN hEven hint'
