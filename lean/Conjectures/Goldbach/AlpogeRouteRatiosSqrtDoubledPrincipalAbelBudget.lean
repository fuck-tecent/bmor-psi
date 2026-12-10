import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorVariationMoments
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Budget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Weighted
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Boundary

/-!
Doubled principal character Abel error budget (1/1024) under the Riemann Hypothesis.
Reuses verified community modules on main:
- `Conjectures.Goldbach.RhSchoenfeldPsi`,
- `Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorVariationMoments`,
- `Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint` (`Conclusion`, `Budget`, `Weighted`, `Totient`, `Psi`, `Cumulative`),
- `Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget` (`Weighted`, `Boundary`).
-/

open MeasureTheory Set
open SqrtPrincipalEndpoint

namespace DoubledPrincipalAbel

private theorem rpow62_exp64_le_four {u : ℝ} (hu : 0 < u) :
    u ^ 62 * Real.exp (64 * (1 - u)) ≤ 4 := by
  have h1 : (32 / 31 : ℝ) * u ≤ Real.exp ((32 / 31 : ℝ) * u - 1) := by
    linarith [Real.add_one_le_exp ((32 / 31 : ℝ) * u - 1)]
  have h2 : (32 / 31 : ℝ) * u * Real.exp (1 - (32 / 31 : ℝ) * u) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1 - (32 / 31 : ℝ) * u))
    rw [← Real.exp_add,
      show ((32 / 31 : ℝ) * u - 1) + (1 - (32 / 31 : ℝ) * u) = 0 by ring,
      Real.exp_zero] at hmul
    exact hmul
  have h3 : (32 / 31 : ℝ) ^ 62 * u ^ 62 *
      Real.exp ((62 : ℕ) * (1 - (32 / 31 : ℝ) * u)) ≤ 1 := by
    have hp := pow_le_pow_left₀ (by positivity) h2 62
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, one_pow] at hp
    exact hp
  have hexp_eq : Real.exp (64 * (1 - u)) =
      Real.exp 2 * Real.exp ((62 : ℕ) * (1 - (32 / 31 : ℝ) * u)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hcoeff_exp : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) he1 2).trans (by norm_num)
  have hconst : (31 / 32 : ℝ) ^ 62 * Real.exp 2 ≤ 4 := by
    calc (31 / 32 : ℝ) ^ 62 * Real.exp 2
        ≤ (31 / 32 : ℝ) ^ 62 * 9 := mul_le_mul_of_nonneg_left hcoeff_exp (by positivity)
      _ ≤ 4 := by norm_num
  have hid : u ^ 62 * Real.exp (64 * (1 - u)) =
      ((31 / 32 : ℝ) ^ 62 * Real.exp 2) *
        ((32 / 31 : ℝ) ^ 62 * u ^ 62 * Real.exp ((62 : ℕ) * (1 - (32 / 31 : ℝ) * u))) := by
    rw [hexp_eq]
    ring
  rw [hid]
  calc ((31 / 32 : ℝ) ^ 62 * Real.exp 2) *
        ((32 / 31 : ℝ) ^ 62 * u ^ 62 * Real.exp ((62 : ℕ) * (1 - (32 / 31 : ℝ) * u)))
      ≤ ((31 / 32 : ℝ) ^ 62 * Real.exp 2) * 1 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (31 / 32 : ℝ) ^ 62 * Real.exp 2 := mul_one _
    _ ≤ 4 := hconst

private theorem w_abs_bound (u : ℝ) (hu : 0 < u) :
    |DoubleVar.w u| ≤ 4 * u ^ 2 * Real.exp (20 * (1 - u)) := by
  rw [abs_of_nonneg (by unfold DoubleVar.w; positivity)]
  have hsinc : (Real.sinc (2 * Real.pi * (u - 1))) ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (2 * Real.pi * (u - 1))) 2
    simpa only [sq_abs, one_pow] using h
  have hexp84 : Real.exp (84 * (1 - u)) =
      Real.exp (64 * (1 - u)) * Real.exp (20 * (1 - u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc DoubleVar.w u
      ≤ u ^ 64 * Real.exp (84 * (1 - u)) * 1 := by
        unfold DoubleVar.w
        exact mul_le_mul_of_nonneg_left hsinc (by positivity)
    _ = (u ^ 62 * Real.exp (64 * (1 - u))) * (u ^ 2 * Real.exp (20 * (1 - u))) := by
        rw [hexp84]
        ring
    _ ≤ 4 * (u ^ 2 * Real.exp (20 * (1 - u))) :=
        mul_le_mul_of_nonneg_right (rpow62_exp64_le_four hu) (by positivity)
    _ = 4 * u ^ 2 * Real.exp (20 * (1 - u)) := by ring

private theorem integrated_error (G v : ℝ → ℝ) (K N : ℝ)
    (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hG : ∀ u > 0, |G (N * u) - Real.pi / 24 * (N * u) ^ 3| ≤
      ((4 / 5) * K * N ^ (5 / 2 : ℝ)) * ((1 + u) ^ 2 * u ^ (5 / 2 : ℝ)) +
      ((9 / 8) * K ^ 2 * N ^ 2) * ((1 + u) ^ 4 * u ^ 2))
    (hiG : IntegrableOn (fun u => G (N * u) * (-v u)) (Ioi (0 : ℝ)))
    (hiv : IntegrableOn (fun u => u ^ 3 * (-v u)) (Ioi (0 : ℝ)))
    (hi1 : IntegrableOn (fun u => (1 + u) ^ 2 * u ^ (5 / 2 : ℝ) * |v u|) (Ioi (0 : ℝ)))
    (hi2 : IntegrableOn (fun u => (1 + u) ^ 4 * u ^ 2 * |v u|) (Ioi (0 : ℝ)))
    (hm1 : (∫ u in Ioi (0 : ℝ), (1 + u) ^ 2 * u ^ (5 / 2 : ℝ) * |v u|) ≤ 2100)
    (hm2 : (∫ u in Ioi (0 : ℝ), (1 + u) ^ 4 * u ^ 2 * |v u|) ≤ 3800) :
    |(∫ u in Ioi (0 : ℝ), G (N * u) * (-v u)) -
      (Real.pi / 24 * N ^ 3) * (∫ u in Ioi (0 : ℝ), u ^ 3 * (-v u))| ≤
      1680 * K * N ^ (5 / 2 : ℝ) + 4275 * K ^ 2 * N ^ 2 := by
  let A := (4 / 5) * K * N ^ (5 / 2 : ℝ)
  let B := (9 / 8) * K ^ 2 * N ^ 2
  let P := fun u : ℝ => (1 + u) ^ 2 * u ^ (5 / 2 : ℝ) * |v u|
  let Q := fun u : ℝ => (1 + u) ^ 4 * u ^ 2 * |v u|
  let E := fun u : ℝ => G (N * u) * (-v u) - (Real.pi / 24 * N ^ 3) * (u ^ 3 * (-v u))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : IntegrableOn E (Ioi (0 : ℝ)) := hiG.sub (hiv.const_mul (Real.pi / 24 * N ^ 3))
  have hPt : ∀ u ∈ Ioi (0 : ℝ), |E u| ≤ A * P u + B * Q u := by
    intro u hu
    have hu' : 0 < u := hu
    change |G (N * u) * (-v u) - (Real.pi / 24 * N ^ 3) * (u ^ 3 * (-v u))| ≤ A * P u + B * Q u
    rw [show G (N * u) * (-v u) - (Real.pi / 24 * N ^ 3) * (u ^ 3 * (-v u)) =
      (G (N * u) - Real.pi / 24 * (N * u) ^ 3) * (-v u) by ring, abs_mul, abs_neg]
    calc |G (N * u) - Real.pi / 24 * (N * u) ^ 3| * |v u|
        ≤ (A * ((1 + u) ^ 2 * u ^ (5 / 2 : ℝ)) + B * ((1 + u) ^ 4 * u ^ 2)) * |v u| :=
          mul_le_mul_of_nonneg_right (hG u hu') (abs_nonneg _)
      _ = A * P u + B * Q u := by dsimp [P, Q]; ring
  have hcompare := setIntegral_mono_on hE.abs
    ((hi1.const_mul A).add (hi2.const_mul B)) measurableSet_Ioi hPt
  calc |(∫ u in Ioi (0 : ℝ), G (N * u) * (-v u)) -
        (Real.pi / 24 * N ^ 3) * (∫ u in Ioi (0 : ℝ), u ^ 3 * (-v u))|
      = |∫ u in Ioi (0 : ℝ), E u| := by
        rw [show (∫ u in Ioi (0 : ℝ), E u) =
            (∫ u in Ioi (0 : ℝ), G (N * u) * (-v u)) -
            (Real.pi / 24 * N ^ 3) * (∫ u in Ioi (0 : ℝ), u ^ 3 * (-v u)) by
          unfold E
          rw [integral_sub hiG (hiv.const_mul (Real.pi / 24 * N ^ 3)), integral_const_mul]]
    _ ≤ ∫ u in Ioi (0 : ℝ), |E u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi (0 : ℝ), A * P u + B * Q u := hcompare
    _ = A * (∫ u in Ioi (0 : ℝ), P u) + B * (∫ u in Ioi (0 : ℝ), Q u) := by
        rw [integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul, integral_const_mul]
    _ ≤ A * 2100 + B * 3800 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hm1 hA) (mul_le_mul_of_nonneg_left hm2 hB)
    _ = 1680 * K * N ^ (5 / 2 : ℝ) + 4275 * K ^ 2 * N ^ 2 := by
        dsimp [A, B]
        ring

private theorem budget {x : ℝ} (hx : 4000000000000000000 ≤ x) :
    8 * x ^ (1 / 160 : ℝ) * (1680 * K x / Real.sqrt x + 4275 * (K x) ^ 2 / x) ≤ 1 / 1024 := by
  have hx' : 0 < x := by linarith
  have hK : 0 ≤ K x := by unfold K; positivity
  have h₁ : 0 ≤ K x / Real.sqrt x := by positivity
  have h₂ : 0 ≤ (K x) ^ 2 / x := by positivity
  have h := SqrtPrincipalEndpoint.budget hx
  have hcmp : 128 * (1680 * K x / Real.sqrt x + 4275 * (K x) ^ 2 / x) ≤
      256000 * K x / Real.sqrt x + 1160000 * (K x) ^ 2 / x := by
    simp only [mul_div_assoc]
    linarith only [h₁, h₂]
  have hh := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 8 * x ^ (1 / 160 : ℝ) by positivity)
  linarith only [show 128 * (8 * x ^ (1 / 160 : ℝ) *
      (1680 * K x / Real.sqrt x + 4275 * (K x) ^ 2 / x)) ≤ 1 / 8 from
    (by convert hh.trans h using 1 <;> ring)]

theorem conclusion (hS : ∀ x : ℝ, 73.2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
    Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi))
    (N : ℕ) (hN : 4000000000000000000 ≤ N) :
    let w := fun u : ℝ =>
      u ^ 64 * Real.exp (84 * (1 - u)) * (Real.sinc (2 * Real.pi * (u - 1))) ^ 2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi / 8) * (∫ u : ℝ in Set.Ioi (0 : ℝ), u ^ 2 * w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) * Λ p.1 * Λ p.2 *
        w (((p.1 : ℝ) + (p.2 : ℝ)) / N)
    Summable (count N) ∧
    abs ((∑' p : ℕ × ℕ, count N p) - (N : ℝ) ^ 2 * integralMain) /
      ((N : ℝ) * (N.totient : ℝ)) ≤ 1 / 1024 := by
  dsimp only
  let x : ℝ := N
  have hxB : 4000000000000000000 ≤ x := by dsimp only [x]; exact_mod_cast hN
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hn : 0 < N := by omega
  have hφ : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hD : Differentiable ℝ DoubleVar.w := DoubleVar.w_contDiff.differentiable (by norm_num)
  have hC : Continuous (deriv DoubleVar.w) := DoubleVar.w_contDiff.continuous_deriv_one
  let w_half : ℝ → ℝ := fun u => (1 / 2 : ℝ) * DoubleVar.w u
  have hDhalf : Differentiable ℝ w_half := hD.const_mul (1 / 2 : ℝ)
  have hdh : ∀ u : ℝ, deriv w_half u = (1 / 2 : ℝ) * deriv DoubleVar.w u := fun u =>
    deriv_const_mul (1 / 2 : ℝ) (hD u)
  have hChalf : Continuous (deriv w_half) := by
    have hfun : deriv w_half = fun u => (1 / 2 : ℝ) * deriv DoubleVar.w u := funext hdh
    rw [hfun]
    exact continuous_const.mul hC
  have hBhalf : ∀ u : ℝ, 0 < u →
      |deriv w_half u| ≤ Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64) := by
    intro u hu
    rw [hdh u, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb := DoubleVar.w_deriv_bound u hu
    have hpoly : (1 / 2 : ℝ) * (64 * u ^ 63 + 91 * u ^ 64) ≤ 64 * u ^ 63 + 88 * u ^ 64 := by
      have h1 : 0 ≤ u ^ 63 := by positivity
      have h2 : 0 ≤ u ^ 64 := by positivity
      linarith
    calc (1 / 2 : ℝ) * |deriv DoubleVar.w u|
        ≤ (1 / 2 : ℝ) * (Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 91 * u ^ 64)) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = Real.exp (84 * (1 - u)) * ((1 / 2 : ℝ) * (64 * u ^ 63 + 91 * u ^ 64)) := by ring
      _ ≤ Real.exp (84 * (1 - u)) * (64 * u ^ 63 + 88 * u ^ 64) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
  have hWhalf : ∀ u : ℝ, 0 < u →
      |w_half u| ≤ 4 * u ^ 2 * Real.exp (20 * (1 - u)) := by
    intro u hu
    dsimp only [w_half]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hw := w_abs_bound u hu
    have hnonneg : 0 ≤ 4 * u ^ 2 * Real.exp (20 * (1 - u)) := by positivity
    linarith
  have hIntDeriv : IntegrableOn (fun u => (x * u + 1) ^ 6 * |deriv DoubleVar.w u|) (Ioi 0) := by
    have h1 := (ConcentratedBudget.integrableOn_weighted_deriv x hChalf hBhalf).const_mul 2
    have heq : (fun u => 2 * ((x * u + 1) ^ 6 * |deriv w_half u|)) =
        (fun u => (x * u + 1) ^ 6 * |deriv DoubleVar.w u|) := by
      funext u
      rw [hdh u, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rwa [heq] at h1
  have hIntG : IntegrableOn (fun u => Weighted.G (x * u) * (-deriv DoubleVar.w u)) (Ioi 0) := by
    have h1 := (ConcentratedBudget.integrableOn_G_mul_neg_deriv hx hChalf hBhalf).const_mul 2
    have heq : (fun u => 2 * (Weighted.G (x * u) * (-deriv w_half u))) =
        (fun u => Weighted.G (x * u) * (-deriv DoubleVar.w u)) := by
      funext u
      rw [hdh u]
      ring
    rwa [heq] at h1
  have hDecay := AbelBoundary.w_tendsto DoubleVar.w w_abs_bound
  have hSum := Weighted.hasSum_weighted_of_integrable hx hD hC hDecay hIntDeriv
  let f := fun p : ℕ × ℕ =>
    Real.sqrt ((p.1 : ℝ) / x * ((p.2 : ℝ) / x)) *
      ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
      DoubleVar.w (((p.1 : ℝ) + (p.2 : ℝ)) / x)
  let I := ∫ u in Ioi (0 : ℝ), Weighted.G (x * u) * (-deriv DoubleVar.w u)
  let J := ∫ u in Ioi (0 : ℝ), u ^ 2 * DoubleVar.w u
  have hs : HasSum f (x⁻¹ * I) := by
    convert hSum.mul_left x⁻¹ using 1
    funext p
    have he : (p.1 : ℝ) / x * ((p.2 : ℝ) / x) = ((p.1 : ℝ) * (p.2 : ℝ)) / x ^ 2 := by ring
    dsimp only [f, Weighted.c]
    rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le, Real.sqrt_mul (by positivity)]
    ring
  change Summable f ∧ |(∑' p, f p) - x ^ 2 * ((Real.pi / 8) * J)| / (x * (N.totient : ℝ)) ≤ 1 / 1024
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hIhalf := ConcentratedBudget.Boundary.ideal w_half (deriv w_half)
    (fun u => (hDhalf u).hasDerivAt) hChalf hWhalf hBhalf
  have hI1 : IntegrableOn (fun u => u ^ 3 * (-deriv DoubleVar.w u)) (Ioi 0) := by
    have h1 := hIhalf.1.const_mul 2
    have heq : (fun u => 2 * (u ^ 3 * (-deriv w_half u))) =
        (fun u => u ^ 3 * (-deriv DoubleVar.w u)) := by
      funext u
      rw [hdh u]
      ring
    rwa [heq] at h1
  have hI2 : (∫ u in Ioi (0 : ℝ), u ^ 3 * (-deriv DoubleVar.w u)) = 3 * J := by
    have heq1 : (fun u => u ^ 3 * (-deriv DoubleVar.w u)) =
        (fun u => 2 * (u ^ 3 * (-deriv w_half u))) := by
      funext u
      rw [hdh u]
      ring
    have heq2 : (fun u => u ^ 2 * DoubleVar.w u) =
        (fun u => 2 * (u ^ 2 * w_half u)) := by
      funext u
      dsimp only [w_half]
      ring
    dsimp only [J]
    rw [heq1, heq2, integral_const_mul, integral_const_mul, hIhalf.2]
    ring
  have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorVariationMoments
  dsimp only at hM
  obtain ⟨_, _, hi₁, hi₂, hm₁, hm₂⟩ := hM
  have hk : 0 ≤ K x := by unfold K; positivity
  have hE := integrated_error Weighted.G (deriv DoubleVar.w) (K x) x hk hx1
    (fun u hu => scaled hx1 hu (fun y hy => psi_envelope hS hy))
    hIntG hI1 hi₁ hi₂ hm₁ hm₂
  rw [hI2] at hE
  change |I - Real.pi / 24 * x ^ 3 * (3 * J)| ≤ _ at hE
  have hroot : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hpow : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hφratio : x / N.totient ≤ 8 * x ^ (1 / 160 : ℝ) := totient_bound hn
  calc |x⁻¹ * I - x ^ 2 * (Real.pi / 8 * J)| / (x * (N.totient : ℝ))
      = |I - Real.pi / 24 * x ^ 3 * (3 * J)| / (x ^ 2 * (N.totient : ℝ)) := by
        rw [show x⁻¹ * I - x ^ 2 * (Real.pi / 8 * J) =
            (I - Real.pi / 24 * x ^ 3 * (3 * J)) / x by field_simp; ring,
          abs_div, abs_of_pos hx]
        ring
    _ ≤ (1680 * K x * x ^ (5 / 2 : ℝ) + 4275 * (K x) ^ 2 * x ^ 2) /
          (x ^ 2 * (N.totient : ℝ)) :=
        div_le_div_of_nonneg_right hE (by positivity)
    _ = (x / (N.totient : ℝ)) * (1680 * K x / Real.sqrt x + 4275 * (K x) ^ 2 / x) := by
        rw [hpow]
        have hdiv : x / Real.sqrt x = Real.sqrt x := by
          rw [div_eq_iff hroot.ne', Real.mul_self_sqrt hx.le]
        have hxx : x / x = 1 := div_self hx.ne'
        calc (1680 * K x * (x ^ 2 * Real.sqrt x) + 4275 * (K x) ^ 2 * x ^ 2) /
              (x ^ 2 * (N.totient : ℝ))
            = (x ^ 2 * (1680 * K x * Real.sqrt x + 4275 * (K x) ^ 2)) /
              (x ^ 2 * (N.totient : ℝ)) := by ring
          _ = (1680 * K x * Real.sqrt x + 4275 * (K x) ^ 2) / (N.totient : ℝ) :=
              mul_div_mul_left _ _ (pow_ne_zero 2 hx.ne')
          _ = (1680 * K x * (x / Real.sqrt x) + 4275 * (K x) ^ 2 * (x / x)) /
              (N.totient : ℝ) := by rw [hdiv, hxx, mul_one]
          _ = (x / (N.totient : ℝ)) * (1680 * K x / Real.sqrt x + 4275 * (K x) ^ 2 / x) := by
              ring
    _ ≤ 8 * x ^ (1 / 160 : ℝ) * (1680 * K x / Real.sqrt x + 4275 * (K x) ^ 2 / x) :=
        mul_le_mul_of_nonneg_right hφratio (by positivity)
    _ ≤ 1 / 1024 := budget hxB

end DoubledPrincipalAbel

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (count N) ∧
      abs ((∑' p : ℕ × ℕ, count N p)-(N : ℝ)^2*integralMain)/
        ((N : ℝ)*(N.totient : ℝ)) ≤ 1/1024) := by
  dsimp only
  intro hRH N hN
  exact DoubledPrincipalAbel.conclusion (Conjectures.Goldbach.RhSchoenfeldPsi hRH) N hN
