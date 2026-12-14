import Conjectures.Goldbach.Ogp12ErdosDistinct.PolarTests

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset GaussianChen Filter ArithmeticFunction
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
noncomputable section

def twistedMu (f : GaussianInt → ℂ) (z : GaussianInt) := (moebius (gnorm z) : ℂ) * f z

lemma twistedMu_bound {u : ℕ} {f : GaussianInt → ℂ} (hf : PeriodicWeight u f) (z : GaussianInt) :
    ‖twistedMu f z‖ ≤ 1 := by
  rw [twistedMu, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hf.1 _)).trans ?_
  rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one

lemma angular_trans (f : GaussianInt → ℂ) (N : ℕ) (m : ℤ) :
    B2.Polar.trans (gBallPos N) (twistedMu f) gUnitDir m = ∑ z ∈ gBallPos N, muAngle m z * f z := by
  refine sum_congr rfl fun z hz => ?_
  rw [muAngle, twistedMu, gAngCharM_eq_zpow (mem_gBallPos.mp hz).1, mul_right_comm]

lemma polar_precision {X D : ℝ} (hx : 0 < X) (hl : 270 ≤ Real.log X)
    {E J : ℕ} (hd : 0 ≤ D) {Y n : ℕ} (hy : (Y : ℝ) ≤ X) (hd' : D * Real.sqrt X ≤ Real.log X ^ E)
    (hn : Real.log X ^ (E + (J + 1)) ≤ n) (hn' : (n : ℝ) ≤ Real.log X ^ (E + (J + 1) + 1)) :
    180 * Y * (D * Real.sqrt Y) / n + 45 * (n : ℝ) ^ 2 *
      (X / Real.log X ^ ((E + (J + 1) + 1) * 2 + E + (J + 1))) * (1 + D * Real.sqrt Y) ≤
      X / Real.log X ^ J := by
  have hl0 : 0 < Real.log X := by linarith
  have hdY := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) hd).trans hd'
  have h1 := one_le_pow₀ (by linarith : 1 ≤ Real.log X) (n := E)
  have h2 : 1 + D * Real.sqrt Y ≤ 2 * Real.log X ^ E := by linarith
  let P := E + (J + 1) + 1
  calc
    _ ≤ 180 * X * Real.log X ^ E / Real.log X ^ (E + (J + 1)) +
        45 * (Real.log X ^ P) ^ 2 * (X / Real.log X ^ (P * 2 + E + (J + 1))) * (2 * Real.log X ^ E) := by
      gcongr
    _ = 270 * (X / Real.log X ^ (J + 1)) := by
      rw [pow_add _ E, pow_add _ (P * 2 + E), pow_add _ (P * 2), pow_mul]
      field_simp; ring
    _ ≤ Real.log X * (X / Real.log X ^ (J + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem smooth_disk_saving (E J : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, (Y : ℝ) ≤ X → ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
    ∀ f, PeriodicWeight u f → ∀ D : ℝ, 0 ≤ D → D * Real.sqrt X ≤ Real.log X ^ E →
    ∀ F : ℂ → ℂ, Polar.Test F D → ‖∑ z ∈ gBallPos Y, twistedMu f z * F z‖ ≤ X / Real.log X ^ J := by
  let P := E + (J + 1) + 1
  let H := P * 2 + E + (J + 1)
  filter_upwards [eventually_gt_atTop 1, log_large 270, periodic_disk_saving (P + 1) H]
    with X hx hl hh
  intro Y hy u hu hu' f hf D hd hd' F hF
  have hl0 := Real.log_pos hx
  have hl1 : 1 ≤ Real.log X := by linarith
  have hx0 : 0 < X := by linarith
  let n := ⌈Real.log X ^ (E + (J + 1))⌉₊
  have hn : Real.log X ^ (E + (J + 1)) ≤ n := Nat.le_ceil _
  have hpos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : (n : ℝ) ≤ Real.log X ^ P := by
    unfold P; rw [pow_succ]
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log X ^ (E + (J + 1)))
    unfold n
    nlinarith only [hceil, one_le_pow₀ hl1 (n := E + (J + 1)),
      mul_le_mul_of_nonneg_left (by linarith : 2 ≤ Real.log X)
        (by positivity : 0 ≤ Real.log X ^ (E + (J + 1)))]
  have hu'' := hu'.trans (pow_le_pow_right₀ hl1 (by unfold P; omega : E ≤ P + 1))
  refine (Polar.polar_bound hpos hd (by positivity : 0 ≤ X / Real.log X ^ H) hF
    (twistedMu_bound hf) ?_).trans (polar_precision hx0 hl hd hy hd' hn hn')
  intro k hk m hm
  rw [angular_trans]
  apply hh k ((Nat.cast_le.mpr hk).trans hy) u hu hu'' m _ f hf
  have hm' : |(m : ℝ)| ≤ 4 * n := by
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    exact_mod_cast abs_le.mpr ⟨hm1, hm2⟩
  rw [pow_succ]
  exact hm'.trans (by rw [mul_comm]; gcongr; linarith)

theorem annulus_saving (E J : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ Y Z : ℕ, (Y : ℝ) ≤ X → ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
    ∀ f, PeriodicWeight u f → ∀ D : ℝ, 0 ≤ D → D * Real.sqrt X ≤ Real.log X ^ E →
    ∀ F : ℂ → ℂ, Polar.Test F D →
    ‖∑ z ∈ (gBallPos Y).filter (fun z => Z < gnorm z), twistedMu f z * F z‖ ≤ X / Real.log X ^ J := by
  filter_upwards [eventually_gt_atTop 1, log_large 2, smooth_disk_saving E (J + 1)] with X hx hl he
  intro Y Z hy u hu hu' f hf D hd hd' F hF
  have hlog := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  have hsub : gBallPos (min Y Z) ⊆ gBallPos Y := fun z hz =>
    mem_gBallPos.mpr ⟨(mem_gBallPos.mp hz).1, (mem_gBallPos.mp hz).2.trans (min_le_left _ _)⟩
  have hs : ((gBallPos Y).filter fun z => Z < gnorm z) = gBallPos Y \ gBallPos (min Y Z) := by
    ext z
    rw [Finset.mem_sdiff, mem_filter, mem_gBallPos, mem_gBallPos, le_min_iff]
    exact and_congr_right fun hz => ⟨fun h he => h.not_ge he.2.2,
      fun h => lt_of_not_ge fun hle => h ⟨hz.1, hz.2, hle⟩⟩
  rw [hs, sum_sdiff_eq_sub hsub]
  refine (norm_sub_le _ _).trans ((add_le_add (he Y hy u hu hu' f hf D hd hd' F hF)
    (he _ ((Nat.cast_le.mpr (min_le_left Y Z)).trans hy) u hu hu' f hf D hd hd' F hF)).trans ?_)
  rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
