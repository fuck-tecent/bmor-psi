import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior.Box
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Assembly
import Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget

/- The conductor normalization uses ShortCutConductor.normalized_weight and
ShortCutConductor.inv_sq_sum from the verified ShortenedExterior submission 2948a199. -/
open Finset MeasureTheory

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let Δ : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let P : ℕ → ℂ → ℂ := fun q z => ∑' n : ℕ,
      if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)^2/(n : ℂ)^z else 0
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let exterior := fun (q : ℕ) (η : ℝ) =>
      ∫ p : ℝ × ℝ in {p | H q < |p.1| ∨ H q < |p.2|},
        let s := line η p.1
        let t := line η p.2
        ‖W s t*Δ q*P q (s+t)‖
    ∀ η : ℝ, 0 < η → η ≤ 1/16 → ∀ N : ℕ, 4000000000000000000 ≤ N →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), exterior q η) ≤ (2 : ℝ)^(-90 : ℝ)/η^3) := by
  classical
  intro sinc w W line Δ P H exterior η he he' N hN
  let D := N.divisors.filter fun q => 3 ≤ q
  let C := (2:ℝ)^(-94:ℝ)/η^3
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbox (q : ℕ) (hq : 3 ≤ q) : exterior q η ≤ (2:ℝ)^(-94:ℝ)/((q:ℝ)^2*η^3) := by
    have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
    have hlog : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
    have hT : 0 ≤ H q := by dsimp only [H]; linarith
    exact (SqrtDirectExterior.outside_est he he' q hT).trans (SqrtDirectExterior.small_tail hqr he)
  have hsum : (∑ q ∈ D, exterior q η) ≤ C*2 := by
    calc
      _ ≤ ∑ q ∈ D, C*((q:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro q hq
        simpa only [C,div_eq_mul_inv,mul_inv_rev,mul_assoc] using hbox q (mem_filter.mp hq).2
      _ = C*∑ q ∈ D, ((q:ℝ)^2)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ShortCutConductor.inv_sq_sum N (by omega)) hC
  have hb := Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget N (by omega) (1/2) (le_refl _)
  have hw := ShortCutConductor.normalized_weight N (by omega) η he' hb
  calc
    _ ≤ ((N:ℝ)^(2*η)/(N.totient:ℝ))*(C*2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ C*2 := mul_le_of_le_one_left (by positivity) hw
    _ = (2:ℝ)^(-93:ℝ)/η^3 := by
      dsimp only [C]
      rw [div_mul_eq_mul_div,← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)

