import Conjectures.Goldbach.Ogp12ErdosDistinct.SmallHarmonics
import Conjectures.Goldbach.Ogp04BoxesMain.Polar

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset GaussianChen
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
noncomputable section

namespace Polar
open B2.Polar

def ray (z : ℂ) (k : ℕ) := (Real.sqrt k : ℂ) * z

lemma ray_norm {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) : ‖ray z (k + 1) - ray z k‖ =
    Real.sqrt (↑(k + 1 : ℕ)) - Real.sqrt k := by
  have hm : Real.sqrt k ≤ Real.sqrt (↑(k + 1 : ℕ)) := by gcongr; omega
  rw [ray, ray, ← sub_mul, norm_mul, hz, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm)]

lemma direction_unit {z : GaussianInt} (hz : z ≠ 0) : ‖gUnitDir z‖ = 1 := by
  simpa only [gAngCharM_eq_zpow hz, zpow_one] using norm_gAngCharM hz 1

lemma ray_distance {z : GaussianInt} (hz : z ≠ 0) (v : ℂ) :
    ‖(z : ℂ) - ray v (gnorm z)‖ = Real.sqrt (gnorm z) * ‖gUnitDir z - v‖ := by
  have hne : (‖(z : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr ((gaussianInt_toComplex_eq_zero_iff _).not.mpr hz))
  rw [ray, ← norm_toComplex_eq_sqrt_gnorm, gUnitDir_eq_div hz,
    show (z : ℂ) - ↑‖(z : ℂ)‖ * v = ↑‖(z : ℂ)‖ * ((z : ℂ) / ↑‖(z : ℂ)‖ - v) by
      rw [mul_sub, mul_div_cancel₀ _ hne], norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]

lemma radial_abel (a : GaussianInt → ℂ) (F : ℕ → ℂ) (Y : ℕ) :
    ∑ z ∈ gBallPos Y, a z * F (gnorm z) = (∑ z ∈ gBallPos Y, a z) * F Y -
      ∑ k ∈ range Y, (∑ z ∈ gBallPos k, a z) * (F (k + 1) - F k) := by
  have hsub (k : ℕ) (hk : k ∈ range Y) :
      gBallPos k = (gBallPos Y).filter (fun z => gnorm z ≤ k) := by
    ext z
    simp only [mem_filter, mem_gBallPos]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans (mem_range.mp hk).le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have he : (∑ k ∈ range Y, (∑ z ∈ gBallPos k, a z) * (F (k + 1) - F k)) =
      ∑ k ∈ range Y, ∑ z ∈ gBallPos Y, if gnorm z ≤ k then a z * (F (k + 1) - F k) else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [hsub k hk, sum_mul, sum_filter]
  rw [he, sum_comm, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hy := (mem_gBallPos.mp hz).2
  rw [← sum_filter, show (range Y).filter (fun k => gnorm z ≤ k) = Ico (gnorm z) Y by
    ext k; simp [and_comm], ← mul_sum, sum_Ico_eq_sub _ hy, sum_range_sub, sum_range_sub]
  ring

def Test (F : ℂ → ℂ) (D : ℝ) : Prop :=
  (∀ z, ‖F z‖ ≤ 1) ∧ ∀ z w, ‖F z - F w‖ ≤ D * ‖z - w‖

theorem radial_bound {D B : ℝ} (hb : 0 ≤ B) {F : ℂ → ℂ} (hf : Test F D)
    {z : ℂ} (hz : ‖z‖ = 1) {a : GaussianInt → ℂ} {Y : ℕ}
    (h : ∀ k ≤ Y, ‖∑ w ∈ gBallPos k, a w‖ ≤ B) :
    ‖∑ w ∈ gBallPos Y, a w * F (ray z (gnorm w))‖ ≤ B * (1 + D * Real.sqrt Y) := by
  rw [radial_abel a (fun k => F (ray z k))]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, mul_one, norm_mul]
  refine add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hf.1 _)).trans (h _ le_rfl)) ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range Y, B * (D * (Real.sqrt (↑(k + 1 : ℕ)) - Real.sqrt k)) := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul, ← ray_norm hz]
      exact mul_le_mul (h k (mem_range.mp hk).le) (hf.2 _ _) (norm_nonneg _) hb
    _ = _ := by rw [← mul_sum, ← mul_sum, sum_range_sub (fun k : ℕ => Real.sqrt k)]; simp

def kernel (n j : ℕ) (z : GaussianInt) : ℂ := ↑(K n (gUnitDir z) j / B2.Polar.mass n)

lemma error_point {n : ℕ} (hn : 0 < n) {D : ℝ} (hd : 0 ≤ D) {F : ℂ → ℂ} (hf : Test F D)
    {z : GaussianInt} (hz : z ≠ 0) :
    ‖F z - ∑ j ∈ range (dim n), kernel n j z * F (ray (node n j) (gnorm z))‖ ≤
      3 * D * Real.sqrt (gnorm z) / n := by
  have hu := direction_unit hz
  have hm := mass_pos hn
  have hs : ∑ j ∈ range (dim n), kernel n j z = 1 := by
    unfold kernel
    rw [← Complex.ofReal_sum, ← sum_div, K_mass n hu, div_self hm.ne', Complex.ofReal_one]
  calc
    _ = ‖∑ j ∈ range (dim n), kernel n j z * (F z - F (ray (node n j) (gnorm z)))‖ := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    _ ≤ ∑ j ∈ range (dim n), D * Real.sqrt (gnorm z) / B2.Polar.mass n *
        (K n (gUnitDir z) j * ‖gUnitDir z - node n j‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      have hk := K_nn n (gUnitDir z) j
      rw [norm_mul, kernel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hk hm.le)]
      refine (mul_le_mul_of_nonneg_left (hf.2 _ _) (by positivity : 0 ≤ K n (gUnitDir z) j / B2.Polar.mass n)).trans_eq ?_
      rw [ray_distance hz]; ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (K_error hn hu) (by positivity :
        0 ≤ D * Real.sqrt (gnorm z) / B2.Polar.mass n)).trans_eq ?_
      field_simp

lemma mode_count {n : ℕ} (hn : 1 ≤ n) : ((B2.Polar.modes n).card : ℝ) ≤ 9 * n := by
  have h : (B2.Polar.modes n).card ≤ 9 * n := by
    rw [B2.Polar.modes, Int.card_Icc]; omega
  exact_mod_cast h

lemma kernel_bound {n j : ℕ} (hn : 0 < n) (hj : j ∈ range (dim n)) {Y : ℕ}
    {a : GaussianInt → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ m ∈ B2.Polar.modes n, ‖trans (gBallPos Y) a gUnitDir m‖ ≤ B) :
    ‖∑ z ∈ gBallPos Y, a z * kernel n j z‖ ≤ 9 * n * B := by
  have hm := mass_pos hn
  have hd : 1 ≤ (dim n : ℝ) := Nat.one_le_cast.mpr (dim_pos n)
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have henergy := K_energy n (gBallPos Y) a gUnitDir fun z hz => direction_unit (mem_gBallPos.mp hz).1
  simp only [kernel, Complex.ofReal_div, ← mul_div_assoc, ← sum_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hm]
  rw [div_le_iff₀ hm]
  apply le_of_sq_le_sq _ (by positivity)
  refine (single_le_sum (f := fun i => ‖∑ z ∈ gBallPos Y, a z * (K n (gUnitDir z) i : ℂ)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hj).trans (henergy.trans ?_)
  calc
    _ ≤ (dim n : ℝ) * E n ^ 2 * (9 * n * B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_card_nsmul _ _ (B ^ 2) fun m hm => pow_le_pow_left₀ (norm_nonneg _) (h m hm) 2).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (mode_count hn) (sq_nonneg _)
    _ = (dim n : ℝ) * (9 * n) * (E n ^ 2 * B ^ 2) := by ring
    _ ≤ ((dim n : ℝ) * (9 * n)) ^ 2 * (E n ^ 2 * B ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : 1 ≤ (dim n : ℝ) * (9 * n) := one_le_mul_of_one_le_of_one_le hd (by linarith)
      nlinarith
    _ = _ := by unfold B2.Polar.mass; ring

theorem polar_bound {n Y : ℕ} (hn : 0 < n) {D B : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ B)
    {F : ℂ → ℂ} (hf : Test F D) {a : GaussianInt → ℂ} (ha : ∀ z, ‖a z‖ ≤ 1)
    (h : ∀ k ≤ Y, ∀ m ∈ B2.Polar.modes n, ‖trans (gBallPos k) a gUnitDir m‖ ≤ B) :
    ‖∑ z ∈ gBallPos Y, a z * F z‖ ≤ 180 * Y * (D * Real.sqrt Y) / n +
      45 * (n : ℝ) ^ 2 * B * (1 + D * Real.sqrt Y) := by
  let term (j : ℕ) (z : GaussianInt) := a z * kernel n j z * F (ray (node n j) (gnorm z))
  let approx := ∑ z ∈ gBallPos Y, ∑ j ∈ range (dim n), term j z
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine (norm_le_norm_sub_add _ approx).trans (add_le_add ?_ ?_)
  · unfold approx
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ gBallPos Y, 3 * D * Real.sqrt Y / n := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨hz, hy⟩ := mem_gBallPos.mp hz
        unfold term
        simp_rw [mul_assoc, ← mul_sum, ← mul_sub, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (ha z)).trans ((error_point hn hd hf hz).trans ?_)
        rw [← mul_assoc]
        gcongr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (disk_card_bound Y) (by positivity :
          0 ≤ 3 * D * Real.sqrt Y / n)).trans_eq (by ring)
  · unfold approx; rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    have hd' : (dim n : ℝ) ≤ 5 * n := by unfold dim; push_cast; linarith
    calc
      _ ≤ ∑ _j ∈ range (dim n), 9 * n * B * (1 + D * Real.sqrt Y) := by
        refine sum_le_sum fun j hj => ?_
        exact radial_bound (by positivity : 0 ≤ 9 * n * B) hf (node_unit n j)
          (a := fun z => a z * kernel n j z) (fun k hk => kernel_bound hn hj hb (h k hk))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_range]
        exact (mul_le_mul_of_nonneg_right hd' (by positivity :
          0 ≤ 9 * n * B * (1 + D * Real.sqrt Y))).trans_eq (by ring)

end Polar
end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
