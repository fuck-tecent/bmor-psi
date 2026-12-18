import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LowZeta
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.RiemannZeta.AsymptoticsAndMeansPart1

open Filter Set
open scoped Topology

namespace Shift20

open Shift18

open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries

/-- The low-height truncation estimate on fixed proportional subintervals. -/
theorem zeta_approx (d B₀ : ℝ) (hd : 0 < d) (hB₀ : 0 < B₀)
    (hBπ : B₀ < 2 * Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (z : ℂ), 1 ≤ K → 1 ≤ z.re →
      d*K ≤ z.re → z.re ≤ B₀*K → |z.im| ≤ 1/8 →
      ‖F K z - Z z‖ ≤ C * (K:ℝ) ^ (-(3:ℝ)/8) := by
  obtain ⟨B, hB, bound⟩ := riemannZeta_approx_dirichletPoly_sub_bound
    (c := B₀) hB₀ hBπ
  refine ⟨1/d+B, by positivity, fun K z hK hreal hlow hhigh him ↦ ?_⟩
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hkpos : (0:ℝ) < K := by linarith
  have hzpos : 0 < z.re := by linarith
  let σ : ℝ := 1/2-z.im
  have hσ : 0 < σ := by dsimp [σ]; linarith [(abs_le.mp him).2]
  have hz : (1:ℂ)/2+Complex.I*z = (σ:ℂ)+(z.re:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [σ]; ring
  have hf : F K z = dirichletPoly (fun _ ↦ 1) K ((σ:ℂ)+(z.re:ℂ)*Complex.I) := by
    simp only [F, dirichletPoly, one_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hz]
    congr 1
    ring
  have hb := bound hK (σ := σ) (t := z.re) hσ
    (by rwa [abs_of_pos hzpos]) (by rwa [abs_of_pos hzpos])
  rw [abs_of_pos hzpos] at hb
  have hs : -σ ≤ -(3:ℝ)/8 := by dsimp [σ]; linarith [(abs_le.mp him).2]
  have hp : (K:ℝ)^(-σ) ≤ (K:ℝ)^(-(3:ℝ)/8) := Real.rpow_le_rpow_of_exponent_le hk hs
  have he : (K:ℝ)^(1-σ) = (K:ℝ)^(-σ) * K := by
    rw [show 1-σ = -σ+1 by ring, Real.rpow_add hkpos, Real.rpow_one]
  have hratio : (K:ℝ) / z.re ≤ 1/d := by
    apply (div_le_iff₀ hzpos).2
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using hlow)
  rw [Z, hf, hz, norm_sub_rev]
  calc
    _ ≤ (K:ℝ)^(1-σ)/z.re + B*(K:ℝ)^(-σ) := hb
    _ = (K:ℝ)^(-σ)*((K:ℝ)/z.re) + B*(K:ℝ)^(-σ) := by rw [he, mul_div_assoc]
    _ ≤ (K:ℝ)^(-(3:ℝ)/8)*(1/d) + B*(K:ℝ)^(-(3:ℝ)/8) := by gcongr
    _ = _ := by ring

theorem F_neg (K : ℕ) (z : ℂ) : F K (-star z) = star (F K z) := by
  unfold F
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn₁ : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hln : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
    exact (Complex.ofReal_log hn₀.le).symm
  rw [Complex.cpow_def_of_ne_zero hn₁, Complex.cpow_def_of_ne_zero hn₁, hln]
  rw [show (star (Complex.exp _):ℂ) = (starRingEnd ℂ) (Complex.exp _) by rfl]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_div₀, map_one, map_neg, map_mul, Complex.conj_I,
    Complex.conj_ofNat, Complex.conj_ofReal]
  rw [show (star z:ℂ) = (starRingEnd ℂ) z by rfl]
  ring

theorem Z_neg (z : ℂ) : Z (-star z) = star (Z z) := by
  unfold Z
  change riemannZeta (1/2 + Complex.I * (-(starRingEnd ℂ) z)) =
    (starRingEnd ℂ) (riemannZeta (1/2 + Complex.I * z))
  rw [← riemannZeta_conj]
  congr 1
  simp only [map_add, map_div₀, map_one, map_mul, Complex.conj_I, Complex.conj_ofNat]
  ring

theorem zeta_approx_neg (d B₀ : ℝ) (hd : 0 < d) (hB₀ : 0 < B₀)
    (hBπ : B₀ < 2 * Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (z : ℂ), 1 ≤ K → 1 ≤ -z.re →
      d*K ≤ -z.re → -z.re ≤ B₀*K → |z.im| ≤ 1/8 →
      ‖F K z - Z z‖ ≤ C * (K:ℝ) ^ (-(3:ℝ)/8) := by
  obtain ⟨C,hC,h⟩ := zeta_approx d B₀ hd hB₀ hBπ
  refine ⟨C,hC,?_⟩
  intro K z hK h₁ h₂ h₃ h₄
  simpa only [F_neg, Z_neg, ← star_sub, norm_star] using
    h K (-star z) hK (by simpa) (by simpa) (by simpa) (by change |(-(starRingEnd ℂ) z).im| ≤ _; simpa only [Complex.neg_im, Complex.conj_im, neg_neg] using h₄)

theorem zeta_approx_window (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop, ∀ y : ℝ,
      -(624/100:ℝ)*K ≤ y → y ≤ -(615/100:ℝ)*K →
      ∀ h : ℝ, |h| ≤ 7 → ‖F K ((y+h:ℝ):ℂ) - Z ((y+h:ℝ):ℂ)‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := zeta_approx_neg 6 (626/100) (by norm_num) (by norm_num)
    (by linarith [Real.pi_gt_d2])
  have hpow := (tendsto_rpow_atTop (y := (3:ℝ)/8) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1000:ℕ),
    hpow.eventually_ge_atTop (C/ε)] with K hk hlarge
  intro y hy₁ hy₂ v hv
  have hk' : (1000:ℝ) ≤ K := by exact_mod_cast hk
  have hsmall : C * (K:ℝ)^(-(3:ℝ)/8) ≤ ε := by
    change C/ε ≤ (K:ℝ)^((3:ℝ)/8) at hlarge
    rw [show -(3:ℝ)/8 = -((3:ℝ)/8) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).2
      (by simpa [mul_comm] using (div_le_iff₀ hε).1 hlarge)
  refine (h K ((y+v:ℝ):ℂ) (by omega) ?_ ?_ ?_ (by simp)).trans hsmall
  all_goals simp only [Complex.ofReal_re]
  all_goals linarith [(abs_le.mp hv).1, (abs_le.mp hv).2]


end Shift20
