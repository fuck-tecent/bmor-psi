import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMTypeII
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMCoordinates
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMTorus

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.Minor

variable {K : Type} [Field K] [NumberField K]

theorem lift_frequency {d : ℕ} (hd : 0 < d) (t : Fr K) :
    ∃ u : Fr K, d • u = t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let v : Idx K → AddCircle (1 : ℝ) := fun i => ((liftFr t i / d : ℝ) : AddCircle (1 : ℝ))
  refine ⟨frOfBasis v, fr_ext fun i => ?_⟩
  rw [AddMonoidHom.nsmul_apply, frOfBasis_apply]
  dsimp only [v]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne', liftFr_coe]

theorem major_dilate {d Q X : ℕ} (hd : 0 < d) {u : Fr K}
    (hu : major Q (d * X) u) : major Q X (d • u) := by
  obtain ⟨r, hr, hrQ, hw⟩ := hu
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : addOrderOf (d • r) ∣ addOrderOf r := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  refine ⟨d • r, Nat.pos_of_dvd_of_pos hdiv hr, (Nat.le_of_dvd hr hdiv).trans hrQ, ?_⟩
  rw [← smul_sub d u r]
  calc
    _ ≤ (d : ℝ) * width (u - r) := width_nsmul_le _ _
    _ ≤ (d : ℝ) * ((Q : ℝ) / (↑(d * X : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hw hd'.le
    _ = _ := by rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hd'.ne']

theorem wave_dilate (d : ℕ) (u : Fr K) (x : 𝓞 K) :
    wave u ((d : 𝓞 K) * x) = wave (d • u) x := by
  rw [← nsmul_eq_mul, wave_nsmul, wave_nsmul_left]

theorem ht_dilate (d : ℕ) (x : 𝓞 K) :
    ht ((d : 𝓞 K) * x) = (d : ℝ) * ht x := by
  have e := ht_zsmul (d : ℤ) x
  rw [zsmul_eq_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at e
  exact e

theorem center_dilate (d X : ℕ) (c : ℤ) :
    center K c (d * X) = (d : 𝓞 K) * center K c X := by
  simp only [center, Nat.cast_mul]
  ring

theorem bump_dilate {d : ℕ} (hd : 0 < d) (c : ℤ) (X : ℕ) (x : 𝓞 K) :
    bump c (d * X) ((d : 𝓞 K) * x) = bump c X x := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [bump, bump, center_dilate, ← mul_sub, ht_dilate, Nat.cast_mul, mul_div_mul_left _ _ hd'.ne']

theorem box_dilate {d : ℕ} (hd : 0 < d) (c : ℤ) (X : ℕ) (x : 𝓞 K) :
    (d : 𝓞 K) * x ∈ box K c (d * X) ↔ x ∈ box K c X := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mem_box, mem_box, center_dilate, ← mul_sub, ht_dilate, Nat.cast_mul, mul_le_mul_iff_right₀ hd']

theorem scale_dilate (d A : ℕ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, scale A (d * X) ≤ scale (A + 1) X := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  filter_upwards [eventually_gt_atTop 0, log_ge (Real.log d), scale_large A (2 ^ A)] with X hX hlog hs
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hm : Real.log (↑(d * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd'.ne' hX'.ne']
    linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  calc
    _ ≤ Real.log (↑(d * X : ℕ) : ℝ) ^ A := scale_le _ _
    _ ≤ (2 * Real.log (X : ℝ)) ^ A := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hm _
    _ ≤ _ := by rw [mul_pow]; exact hs

theorem skip_dilate (K : Type) [Field K] [NumberField K] (d k B : ℕ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, (k : ℝ) * skipBound K (B+1) (d * X) ≤ skipBound K B X := by
  filter_upwards [eventually_gt_atTop 0, log_ge 1, log_ge ((k:ℝ) * (d:ℝ) ^ deg K)]
    with X hX hL hk
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hl := Real.log_le_log hX' (Nat.cast_le.mpr (Nat.le_mul_of_pos_left X hd))
  have hp : 0 < Real.log (X : ℝ) := by linarith
  calc
    _ ≤ (k:ℝ) * ((↑(d * X : ℕ) : ℝ) ^ deg K / Real.log (X:ℝ) ^ (B + 1)) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hp.le hl _)) (Nat.cast_nonneg _)
    _ = ((k:ℝ) * (d:ℝ) ^ deg K) * skipBound K (B+1) X := by
      rw [Nat.cast_mul, mul_pow, skipBound]; ring
    _ ≤ Real.log (X:ℝ) * skipBound K (B+1) X :=
      mul_le_mul_of_nonneg_right hk (skip_nonneg _ _ _)
    _ = _ := by simpa using skip_mul K B 1 hp

theorem typeII_dilate (K : Type) [Field K] [NumberField K] (c : ℤ) (d k B C : ℕ) (hd : 0 < d) :
    ∃ E A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ,
      scale E X ≤ M → scale E X ≤ Y → M * Y ≤ C * X →
      ∀ a b : 𝓞 K → ℂ,
      (∑ m ∈ cube K M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C →
      (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C →
      ∀ u : Fr K, ¬ major (scale A X) X (d • u) →
      (k : ℝ) * ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
        a m * b y * (bump c (d * X) (m * y) : ℂ) * wave u (m * y)‖ ≤ skipBound K B X := by
  obtain ⟨E,A,h⟩ := typeII_bound K c (B+1) C
  have ht : Tendsto (fun X : ℕ => d * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hd) tendsto_id
  refine ⟨E+1, A+1, ?_⟩
  filter_upwards [ht.eventually h, scale_dilate d E hd, scale_dilate d A hd,
    skip_dilate K d k B hd, eventually_gt_atTop 0] with X hX hE hA hskip hx
  intro M Y hm hy hp a b ha hb u hu
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hle := Nat.le_mul_of_pos_left X hd
  have hl := pow_le_pow_left₀ (Real.log_natCast_nonneg X)
    (Real.log_le_log hx' (Nat.cast_le.mpr hle)) C
  have hmj : ¬ major (scale A (d*X)) (d*X) u := fun h' => hu (major_mono hA (major_dilate hd h'))
  have bound := hX M Y (hE.trans hm) (hE.trans hy) (hp.trans (Nat.mul_le_mul_left C hle))
    a b (ha.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    (hb.trans (mul_le_mul_of_nonneg_left hl (by positivity))) u hmj
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans hskip

end CMGold.Minor
end
