import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Strip
import Conjectures.Goldbach.Ogp12SieveShift.SsAContour
import Conjectures.Goldbach.Ogp12SieveShift.SsATail

/-! The ideal von Mangoldt bound, adapted from Ogp12SieveShift.SsAPsi. -/
namespace Disc35
open scoped Classical Topology
open CMGold MaynardFiniteRay Conjectures.Goldbach.Ogp12SieveShift_aux Finset Filter
noncomputable section

theorem ss_absorb {a b : ℝ} (C : ℝ) (k : ℕ) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^a * (Real.log X)^k ≤ (X:ℝ)^b := by
  let D := |C| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (sub_pos.mpr hab)).bound
    (show 0 < 1 / D by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with X hx hx1
  have hp : (0:ℝ) < X := by exact_mod_cast hx1
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx1)
  simp only [Real.rpow_natCast, Real.norm_of_nonneg
    (pow_nonneg hl k), Real.norm_of_nonneg (Real.rpow_nonneg hp.le (b-a))] at hx
  calc
    _ ≤ D * (X:ℝ)^a * (Real.log X)^k := by
      have hc : C ≤ D := by dsimp [D]; linarith [le_abs_self C]
      gcongr
    _ ≤ D * (X:ℝ)^a * (1/D * (X:ℝ)^(b-a)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (X:ℝ)^a * (X:ℝ)^(b-a) := by field_simp
    _ = _ := by rw [← Real.rpow_add hp]; ring_nf

lemma ss_tall {X : ℝ} (hx : 8 ≤ X) :
    let Y := X + 1/2
    let T := 4 * Y^3
    Y^2 ≤ T ∧ 1 ≤ Real.log (1+T) ∧ Real.log (1+T) ≤ 6 * Real.log X ∧
      ∀ t : ℝ, |t| ≤ T → Real.log (X^2 * (|t| + 2)) ≤ 8 * Real.log X := by
  intro Y T
  have hp : 0 < X := by linarith
  have hy : 8 ≤ Y := by dsimp [Y]; linarith
  have hy' : Y ≤ 2 * X := by dsimp [Y]; linarith
  have hT : Y^2 ≤ T := by dsimp [T]; nlinarith [mul_nonneg (sq_nonneg Y) (show 0 ≤ Y-1 by linarith)]
  have ht : 2 ≤ T := by nlinarith
  have hT6 : T + 2 ≤ X^6 := by
    have h8 : (8:ℝ)^3 ≤ X^3 := by gcongr
    have hpow : Y^3 ≤ (2 * X)^3 := by gcongr
    calc
      T + 2 ≤ 4 * (2*X)^3 + 2 := by dsimp [T]; linarith
      _ ≤ 34 * X^3 := by linarith
      _ ≤ X^3 * X^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < 1+T)]
    linarith [Real.exp_one_lt_d9]
  · have h := Real.log_le_log (by linarith : 0 < 1+T) (by linarith : 1+T ≤ X^6)
    simpa [Real.log_pow] using h
  intro t ht'
  have hh : X^2 * (|t|+2) ≤ X^8 := by
    calc
      _ ≤ X^2 * X^6 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hh

lemma ss_psi_point {X : ℕ} (hx : (8:ℝ) ≤ X) {σ C : ℝ} (hs : 1/2 < σ) (hs' : σ ≤ 1)
    (hC : 0 < C) {d : Idl} (hd : d ≠ 0) {χ : MulChar (O ⧸ d) ℂ}
    (hχ : χ ≠ 1) {ξ : Idl →*₀ ℂ} (h : Realizes χ ξ)
    (hstrip : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
      ‖logD ξ s‖ ≤ C * Real.log ((X:ℝ)^2 * (|s.im| + 2))) :
    ‖∑ n ∈ Icc 1 X, qPrimeCoeff ξ n‖ ≤
      (960*C + |∑' n, perronCosts n|) * (X:ℝ)^σ * (Real.log X)^2 := by
  let Y := (X:ℝ)+1/2
  let T := 4 * Y^3
  have hX : 2 ≤ X := by exact_mod_cast (by linarith : (2:ℝ) ≤ X)
  have hx1 : (1:ℝ) ≤ X := by linarith
  have hy : 1 ≤ Y := by dsimp [Y]; linarith
  have hl : 1 ≤ Real.log X := by
    rw [← Real.exp_le_exp, Real.exp_log (by linarith : (0:ℝ) < X)]
    linarith [Real.exp_one_lt_d9]
  have hl' : 0 < Real.log X := by linarith
  obtain ⟨hT,hL,hu,hlog⟩ := ss_tall hx
  have ha := perronMean_tail hX (a:=qPrimeCoeff ξ) (fun n hn =>
    (norm_qPrimeCoeff_le (h.norm_le hd) n).trans (by
      rw [deg_eq,QuadraticAlgebra.finrank_eq_two,Nat.cast_ofNat]
      linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]))
    (logD_series (h.norm_le hd))
  have hbound := perronMean_bound hy hT hs (C:=C * (8 * Real.log X)) (by positivity)
    (fun s h₁ h₂ h₃ => (hstrip s h₁ h₂).trans (mul_le_mul_of_nonneg_left (hlog _ h₃) hC.le))
    (logD_diff hd hχ h) (by linarith) hL
  have hpow : Y^σ ≤ 2 * (X:ℝ)^σ := by
    calc
      _ ≤ (2 * (X:ℝ))^σ := Real.rpow_le_rpow (by linarith) (by dsimp [Y]; linarith) (by linarith)
      _ = (2:ℝ)^σ * (X:ℝ)^σ := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs').trans_eq
          (Real.rpow_one 2)) (by positivity)
  have hsub : ‖∑ n ∈ Icc 1 X, qPrimeCoeff ξ n‖ ≤
      ‖perronMean (logD ξ) Y T‖ + ∑' n, perronCosts n := by
    dsimp only at ha
    rw [norm_sub_rev] at ha
    exact (norm_le_norm_sub_add _ (perronMean (logD ξ) Y T)).trans
      (by rw [add_comm]; exact add_le_add le_rfl ha)
  refine hsub.trans ?_
  calc
    _ ≤ 10 * (C * (8 * Real.log X)) * (2 * (X:ℝ)^σ) * (6 * Real.log X) +
          |∑' n, perronCosts n| * (X:ℝ)^σ * (Real.log X)^2 := by
      apply add_le_add
      · refine hbound.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hu
          (by linarith) (by positivity)
      · refine (le_abs_self _).trans ?_
        exact (le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_rpow hx1 (show 0 ≤ σ by linarith))).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
    _ = _ := by ring

/-- All polynomial modulus ranges, with an arbitrarily small loss in the exponent. -/
theorem ray_psi (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : Idl, d ≠ 0 → (d.absNorm:ℝ) ≤ (X:ℝ)^A →
      ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
        ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ (X:ℝ)^(1/2+ε) := by
  let δ := min (1/8) (ε/4)
  have hp : 0 < δ := lt_min (by norm_num) (by positivity)
  have hu : δ ≤ 1/8 := min_le_left _ _
  have hb : δ ≤ ε/4 := min_le_right _ _
  obtain ⟨C,hC,h⟩ := ray_strip A hp (by linarith)
  filter_upwards [ss_absorb (a:=1/2+3*δ) (b:=1/2+ε) (960*C + |∑' n, perronCosts n|)
    2 (by linarith), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)), h]
    with X hsmall hx hx'
  intro d hd hdX χ hχ ξ hξ
  rw [sum_idealBall_eq_sum_norm]
  exact (ss_psi_point hx (σ:=1/2+3*δ) (by linarith) (by linarith) hC hd hχ hξ
    (hx' d hd hdX χ hχ ξ hξ)).trans hsmall

end
end Disc35
