import Conjectures.Goldbach.FareyHyperbolaRectangles

/- Adapted from HD8006.spectral_error in the imported official proof. -/
open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Estermann
theorem spectral_fixed_shift (ε : ℝ) (hε : 0 < ε)
    :
    ∃ C : ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q] (c:ℕ), 0 < c → ∀ (A l:ℤ) (J I:ℕ), I≤q →
      ‖(q:ℂ)⁻¹ * ∑ m ∈ univ.erase (0:ZMod q),
         intervalFourier q A J m * incompleteReciprocal q (-((m.val:ℤ)*(c:ℤ))) l I‖
       ≤ C*(q:ℝ)^(1/2+ε:ℝ) * Real.sqrt c := by
  classical
  obtain ⟨C, hC, hpay⟩ := divisors_completion_loss (ε := ε/2) (by linarith)
  refine ⟨2*C^2, by positivity, ?_⟩
  intro q inst c hc A l J I hI
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  let D := (q.divisors.card:ℝ)*(3+2*Real.log q)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let t := D * Real.sqrt (q : ℝ) * Real.sqrt c
  have ht : 0 ≤ t  := mul_nonneg (mul_nonneg hD (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hterm (m : ZMod q) :
      ‖incompleteReciprocal q (-((m.val:ℤ)*(c:ℤ))) l I‖ ≤
        Real.sqrt (q.gcd m.val : ℝ) * t := by
    let d := -((m.val:ℤ)*(c:ℤ))
    have hg : q.gcd d.natAbs ≤ q.gcd m.val * c := by
      simp only [d, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos q)) hc)
      rw [← Nat.gcd_mul_right q c m.val]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (dvd_mul_right q c)) (Nat.gcd_dvd_right ..)
    have h := incompleteReciprocal_norm_le_log d l I hI _
      (completeKloosterman_gcd_envelope d (fun a => completeKloosterman_weil_zmod q a d))
    have hs := Real.sqrt_le_sqrt (show ((q.gcd d.natAbs : ℕ) : ℝ) ≤
        (q.gcd m.val : ℝ) * c by exact_mod_cast hg)
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hs
    apply h.trans
    dsimp [t, D]
    calc
      _ ≤ (3 + 2 * Real.log q) * ((q.divisors.card : ℝ) *
            (Real.sqrt (q.gcd m.val : ℝ) * Real.sqrt c) * Real.sqrt q) := by gcongr
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (s:=univ.erase (0:ZMod q)) (fun m _ =>
    mul_le_mul_of_nonneg_left (hterm m) (norm_nonneg (intervalFourier q A J m)))
  simp_rw [← mul_assoc] at hsum
  rw [← Finset.sum_mul] at hsum
  have hmass : (∑ m ∈ univ.erase (0:ZMod q), ‖intervalFourier q A J m‖ * Real.sqrt (q.gcd m.val:ℝ)) ≤
      2*(q:ℝ)*D := by
    apply (FareyHD8006.sum_weighted_intervalFourier q
      (fun m => ‖intervalFourier q A J m‖) (intervalFourier_norm_le_reciprocals A J)).trans
    dsimp only [D]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have herr : ‖∑ m ∈ univ.erase (0:ZMod q),
       intervalFourier q A J m * incompleteReciprocal q (-((m.val:ℤ)*(c:ℤ))) l I‖ ≤
         (2*q*D)*t := by
    apply (norm_sum_le _ _).trans
    simp_rw [norm_mul]
    exact hsum.trans (mul_le_mul_of_nonneg_right hmass ht)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hq.le)).trans
  dsimp only [t]
  have he := hpay q (NeZero.pos q)
  change D ≤ C*(q:ℝ)^(ε/2) at he
  calc
    (q:ℝ)⁻¹ * (2*q*D * (D*Real.sqrt q*Real.sqrt c)) = 2 * D^2 * Real.sqrt q * Real.sqrt c := by field_simp
    _ ≤ 2*(C*(q:ℝ)^(ε/2))^2 * Real.sqrt q * Real.sqrt c := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hq]
      have hp : (q:ℝ)^(ε:ℝ) = ((q:ℝ)^(ε/2))^2 := by
        rw [← Real.rpow_mul_natCast hq.le]
        congr 1
        push_cast
        ring
      rw [hp]
      ring

end Estermann
