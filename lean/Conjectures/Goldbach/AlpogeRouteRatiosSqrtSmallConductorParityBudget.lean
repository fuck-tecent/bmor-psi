import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget.Direct
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget.ReflectedShift2
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1 - (p : ℂ) ^ (-1+z)) * (1 - (p : ℂ) ^ (-1-z)) / (1 - 1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let line := fun (d x : ℝ) => (((1+d)/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
    let G := fun s t : ℂ =>
      let z := s+t-1
      let R := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
        (Complex.Gamma s*Complex.Gamma t*(s+t))
      (Real.pi : ℂ) * R * (riemannZeta z*riemannZeta (1+z)/z) *
        ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹) *
        mellin w (s+t+1)
    let W := fun s t : ℂ => Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
      Complex.Gamma (s+t+1)*mellin w (s+t+1)
    let P : ℕ → ℂ → ℂ := fun q z => ∑' n : ℕ,
      if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)^2/(n : ℂ)^z else 0
    ∀ N : ℕ, 4000000000000000000 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12)
      let direct := fun p : ℝ × ℝ =>
        let s := line δ p.1
        let t := line δ p.2
        (N : ℂ)^(s+t)*W s t*(∑ q ∈ Q, Delta q*P q (s+t))
      let reflected := fun p : ℝ × ℝ =>
        let s := line δ p.1
        let t := line δ p.2
        let z := s+t-1
        (N : ℂ)^z*G s t*(∑ q ∈ Q, Delta q*(q : ℂ)^(-z)*E q z)
      MeasureTheory.Integrable direct ∧ MeasureTheory.Integrable reflected ∧
      ‖(∫ p : ℝ × ℝ, direct p)/(((N : ℝ)*(N.totient : ℝ)*(2*Real.pi)^2 : ℝ) : ℂ)‖ ≤ 1/4096 ∧
      ‖(∫ p : ℝ × ℝ, reflected p)/(((N.totient : ℝ)*(2*Real.pi)^2 : ℝ) : ℂ)‖ ≤ 1/4096) := by
  classical
  dsimp only
  intro N hN δ hδ0 hδ1
  have hdir_raw := SmallCondParityDirect.direct_budget N hN δ hδ0 hδ1
  dsimp only at hdir_raw
  have hline_dir : ∀ x : ℝ,
      (((1 + δ) / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I = SmallCondParityDirect.lineFn (δ / 2) x := by
    intro x
    unfold SmallCondParityDirect.lineFn
    congr 2
    ring
  have hdir_eq :
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ ((((1 + δ) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
            ((((1 + δ) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (Complex.Gamma ((((1 + δ) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I + 1 / 2) *
            Complex.Gamma ((((1 + δ) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I + 1 / 2) /
            Complex.Gamma ((((1 + δ) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + δ) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1) *
            mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
              (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
              ((((1 + δ) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + δ) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1)) *
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
            ((ArithmeticFunction.moebius q : ℂ) +
              if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
            ∑' n : ℕ, if n.Coprime q then
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 /
                (n : ℂ) ^ ((((1 + δ) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + δ) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) else 0)) =
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ (SmallCondParityDirect.lineFn (δ / 2) p.1 + SmallCondParityDirect.lineFn (δ / 2) p.2) *
          SmallCondParityDirect.WFn (SmallCondParityDirect.lineFn (δ / 2) p.1)
            (SmallCondParityDirect.lineFn (δ / 2) p.2) *
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
            SmallCondParityDirect.DeltaFn q *
            SmallCondParityDirect.PFn q (SmallCondParityDirect.lineFn (δ / 2) p.1 +
              SmallCondParityDirect.lineFn (δ / 2) p.2))) := by
    funext p
    simp_rw [hline_dir]
    have hw_eq : (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ)) =
        (fun x : ℝ => (SmallCondParityDirect.wFn x : ℂ)) := by
      funext x
      unfold SmallCondParityDirect.wFn SmallCondParityDirect.sincFn
      by_cases hx : x = 1 <;> simp [hx]
    have hsum_eq :
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          ∑' n : ℕ, if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 /
              (n : ℂ) ^ (SmallCondParityDirect.lineFn (δ / 2) p.1 +
                SmallCondParityDirect.lineFn (δ / 2) p.2) else 0) =
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
          SmallCondParityDirect.DeltaFn q *
          SmallCondParityDirect.PFn q (SmallCondParityDirect.lineFn (δ / 2) p.1 +
            SmallCondParityDirect.lineFn (δ / 2) p.2)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have hd : ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) =
          SmallCondParityDirect.DeltaFn q := by
        unfold SmallCondParityDirect.DeltaFn
        by_cases h2 : 2 ∣ q <;> simp [h2]
      have hP : (∑' n : ℕ, if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 /
              (n : ℂ) ^ (SmallCondParityDirect.lineFn (δ / 2) p.1 +
                SmallCondParityDirect.lineFn (δ / 2) p.2) else 0) =
          SmallCondParityDirect.PFn q (SmallCondParityDirect.lineFn (δ / 2) p.1 +
            SmallCondParityDirect.lineFn (δ / 2) p.2) := by
        unfold SmallCondParityDirect.PFn
        refine tsum_congr fun n => ?_
        by_cases hc : n.Coprime q <;> simp [hc]
      rw [hd, hP]
    simp only [SmallCondParityDirect.WFn, hw_eq, hsum_eq]
  have href_eq : ∀ d' : ℝ,
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
            ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
          ((Real.pi : ℂ) *
            (Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I + 1 / 2) *
              Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I + 1 / 2) /
              (Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) *
                Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                  ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) *
            (riemannZeta ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
              riemannZeta (1 + ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) /
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
            ((Complex.sin ((Real.pi : ℂ) *
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)))⁻¹ +
              (Complex.sin ((Real.pi : ℂ) *
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))⁻¹) *
            mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
              (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1)) *
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
            ((ArithmeticFunction.moebius q : ℂ) +
              if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
            (q : ℂ) ^ (-((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
            ((∏ p_1 ∈ q.primeFactors,
              (1 - (p_1 : ℂ) ^ (-1 + ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) *
              (1 - (p_1 : ℂ) ^ (-1 - ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) /
              (1 - 1 / (p_1 : ℂ)) ^ 2) *
            ∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
              1 - ((1 - (p_1 : ℂ) ^ (-((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) /
                ((p_1 : ℂ) - 1)) ^ 2 else 1))) =
      fun p : ℝ × ℝ =>
        SmallCondParityReflected.Kfn N
          (SmallCondParityReflected.lineFn d' p.1)
          (SmallCondParityReflected.lineFn d' p.2) := by
    intro d'
    funext p
    have hw_eq : (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ)) =
        SmallCondParityReflected.wFn := by
      funext x
      unfold SmallCondParityReflected.wFn SmallCondParityReflected.wR SmallCondParityReflected.sincR
      by_cases hx : x = 1 <;> simp [hx]
    have hS_eq : ∀ z : ℂ,
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-z) *
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + z)) * (1 - (p_1 : ℂ) ^ (-1 - z)) /
              (1 - 1 / (p_1 : ℂ)) ^ 2) *
          ∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-z)) / ((p_1 : ℂ) - 1)) ^ 2 else 1)) =
        SmallCondParityReflected.Sfn N z := by
      intro z
      unfold SmallCondParityReflected.Sfn
      refine Finset.sum_congr rfl fun q _ => ?_
      have hd_eq :
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) =
          SmallCondParityReflected.deltaFn q := by
        unfold SmallCondParityReflected.deltaFn
        by_cases h2 : 2 ∣ q <;> simp [h2]
      have hE_eq :
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + z)) * (1 - (p_1 : ℂ) ^ (-1 - z)) /
              (1 - 1 / (p_1 : ℂ)) ^ 2) *
          ∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-z)) / ((p_1 : ℂ) - 1)) ^ 2 else 1) =
          SmallCondParityReflected.Efn q z := by
        unfold SmallCondParityReflected.Efn SmallCondParityReflected.Bfn
          SmallCondParityReflected.tailQ SmallCondParityReflected.Afn
        apply congrArg₂ (· * ·) rfl
        refine tprod_congr fun p_1 => ?_
        by_cases hp : Nat.Prime p_1 ∧ ¬ p_1 ∣ q <;> simp [hp]
      rw [hd_eq, hE_eq]
    simp only [SmallCondParityReflected.Kfn, SmallCondParityReflected.Gfn,
      SmallCondParityReflected.Rfn, SmallCondParityReflected.lineFn, hw_eq, hS_eq]
    ring
  have hshift := SmallCondParityReflected.main_invariance N (by omega) δ hδ0 hδ1
  have hana := Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
  dsimp only at hana
  have hG_eq :
      (fun p : ℝ × ℝ =>
        SmallCondParityReflected.Gfn
          (SmallCondParityReflected.lineFn (1 / 96) p.1)
          (SmallCondParityReflected.lineFn (1 / 96) p.2)) =
      (fun p : ℝ × ℝ =>
        (Real.pi : ℂ) *
          (Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I + 1 / 2) *
            Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I + 1 / 2) /
            (Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) *
              Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) *
          (riemannZeta ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
            ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
            riemannZeta (1 + ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) /
            ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
          ((Complex.sin ((Real.pi : ℂ) *
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)))⁻¹ +
            (Complex.sin ((Real.pi : ℂ) *
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))⁻¹) *
          mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
            (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
            ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1)) := by
    funext p
    have hw_eq : (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ)) =
        SmallCondParityReflected.wFn := by
      funext x
      unfold SmallCondParityReflected.wFn SmallCondParityReflected.wR SmallCondParityReflected.sincR
      by_cases hx : x = 1 <;> simp [hx]
    simp only [SmallCondParityReflected.Gfn, SmallCondParityReflected.Rfn,
      SmallCondParityReflected.lineFn, hw_eq]
  have hG_int : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      SmallCondParityReflected.Gfn
        (SmallCondParityReflected.lineFn (1 / 96) p.1)
        (SmallCondParityReflected.lineFn (1 / 96) p.2)) := by
    rw [hG_eq]; exact hana.1
  have hG_bd : (∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Gfn
      (SmallCondParityReflected.lineFn (1 / 96) p.1)
      (SmallCondParityReflected.lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2 ≤ 570000000 := by
    simp_rw [congrFun hG_eq]
    exact hana.2
  have hK96_int : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      SmallCondParityReflected.Kfn N
        (SmallCondParityReflected.lineFn (1 / 96) p.1)
        (SmallCondParityReflected.lineFn (1 / 96) p.2)) :=
    (SmallCondParityReflected.main_invariance N (by omega) (1 / 96) (by norm_num) (by norm_num)).1
  have hK96_norm : ∀ p : ℝ × ℝ,
      ‖SmallCondParityReflected.Kfn N
        (SmallCondParityReflected.lineFn (1 / 96) p.1)
        (SmallCondParityReflected.lineFn (1 / 96) p.2)‖ ≤
      ((N : ℝ) ^ (1 / 96 : ℝ) * 80000) *
        ‖SmallCondParityReflected.Gfn
          (SmallCondParityReflected.lineFn (1 / 96) p.1)
          (SmallCondParityReflected.lineFn (1 / 96) p.2)‖ := by
    intro p
    unfold SmallCondParityReflected.Kfn
    set s := SmallCondParityReflected.lineFn (1 / 96) p.1
    set t := SmallCondParityReflected.lineFn (1 / 96) p.2
    set z := s + t - 1
    have hzre : z.re = 1 / 96 := by
      dsimp only [z, s, t, SmallCondParityReflected.lineFn]
      simp [Complex.mul_re]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNz : ‖(N : ℂ) ^ z‖ = (N : ℝ) ^ (1 / 96 : ℝ) := by
      have h := Complex.norm_cpow_eq_rpow_re_of_pos hNpos z
      simp only [Complex.ofReal_natCast, hzre] at h
      exact h
    have hSbd : ‖SmallCondParityReflected.Sfn N z‖ ≤ 80000 :=
      SmallCondParityReflected.norm_Sfn_small_at_96 N hzre
    rw [norm_mul, norm_mul, hNz]
    have h1 : (N : ℝ) ^ (1 / 96 : ℝ) * ‖SmallCondParityReflected.Sfn N z‖ ≤
        (N : ℝ) ^ (1 / 96 : ℝ) * 80000 :=
      mul_le_mul_of_nonneg_left hSbd (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have href_bd :
      ‖(∫ p : ℝ × ℝ, SmallCondParityReflected.Kfn N
          (SmallCondParityReflected.lineFn δ p.1)
          (SmallCondParityReflected.lineFn δ p.2)) /
        (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 4096 := by
    rw [hshift.2, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hφ_pos : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    rw [abs_of_pos (mul_pos hφ_pos h2pi_pos)]
    have h1 : ‖∫ p : ℝ × ℝ, SmallCondParityReflected.Kfn N
          (SmallCondParityReflected.lineFn (1 / 96) p.1)
          (SmallCondParityReflected.lineFn (1 / 96) p.2)‖ ≤
        ∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Kfn N
          (SmallCondParityReflected.lineFn (1 / 96) p.1)
          (SmallCondParityReflected.lineFn (1 / 96) p.2)‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have h2 : (∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Kfn N
          (SmallCondParityReflected.lineFn (1 / 96) p.1)
          (SmallCondParityReflected.lineFn (1 / 96) p.2)‖) ≤
        ((N : ℝ) ^ (1 / 96 : ℝ) * 80000) *
          ∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Gfn
            (SmallCondParityReflected.lineFn (1 / 96) p.1)
            (SmallCondParityReflected.lineFn (1 / 96) p.2)‖ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hK96_int.norm (hG_int.norm.const_mul _) hK96_norm
    have hdiv : ‖∫ p : ℝ × ℝ, SmallCondParityReflected.Kfn N
          (SmallCondParityReflected.lineFn (1 / 96) p.1)
          (SmallCondParityReflected.lineFn (1 / 96) p.2)‖ /
        ((N.totient : ℝ) * (2 * Real.pi) ^ 2) ≤
        ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 *
          ((∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Gfn
            (SmallCondParityReflected.lineFn (1 / 96) p.1)
            (SmallCondParityReflected.lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2)) /
          (N.totient : ℝ) := by
      have h3 := div_le_div_of_nonneg_right (h1.trans h2) (mul_pos hφ_pos h2pi_pos).le
      have hre : ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 *
          ∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Gfn
            (SmallCondParityReflected.lineFn (1 / 96) p.1)
            (SmallCondParityReflected.lineFn (1 / 96) p.2)‖) /
          ((N.totient : ℝ) * (2 * Real.pi) ^ 2) =
          ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 *
            ((∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Gfn
              (SmallCondParityReflected.lineFn (1 / 96) p.1)
              (SmallCondParityReflected.lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2)) /
            (N.totient : ℝ) := by ring
      linarith
    exact hdiv.trans (SmallCondParityReflected.reflected_scalar_bound N hN
      (SqrtPrincipalEndpoint.totient_bound (by omega))
      ((∫ p : ℝ × ℝ, ‖SmallCondParityReflected.Gfn
        (SmallCondParityReflected.lineFn (1 / 96) p.1)
        (SmallCondParityReflected.lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2)
      (div_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _) h2pi_pos.le)
      hG_bd)
  rw [hdir_eq, href_eq δ]
  exact ⟨hdir_raw.1, hshift.1, hdir_raw.2, href_bd⟩
