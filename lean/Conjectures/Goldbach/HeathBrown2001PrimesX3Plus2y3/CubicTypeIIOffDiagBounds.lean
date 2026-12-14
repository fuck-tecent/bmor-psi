import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIVarianceBridge
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIOffDiagonal

/-!
# Module 8Q: Sharp Off-Diagonal Cylinder, Congruence, and Large-GCD Bounds (Heath-Brown Sections 11-12)

This module proves the quantitative off-diagonal tail bounds for primitive 3D Type II bilinear
orthogonality sums:
1. Elementary interval congruence-class count `card_Icc_cong_le`:
   at most `(b - a) / D + 1` integers in `[a, b]` lie in a fixed residue class modulo `D >= 1`.
2. Primitive Bézout congruence characterization `exists_mul_mod_of_vec3Dvd_cross3`:
   for primitive `b1 : Vec3Z` and `D >= 1`, `D | (b1 x b2)` implies `b2 = lam * b1 (mod D)`
   for some `lam in range D`.
3. Sharp cylinder-congruence bound `card_near_collinear_cong_le`:
   for primitive `b1` with `G0 <= vec3InfNorm b1`,
   `#{b2 in [-G, G]^3 : D | (b1 x b2) and ||b1 x b2||_inf <= H} <= D * (2G/D + 1) * (2H/(G0*D) + 1)^2`.
   When `H = B * D`, the factor `D` cancels identically inside the square!
4. Small-gcd off-diagonal tail `sum_small_gcd_offdiag_le` (Heath-Brown Section 11, `D <= D1`).
5. Large-gcd off-diagonal tail `sum_large_gcd_offdiag_le` (`D > D2`), splitting at `2 * G`
   and combining the congruence bound with the primitive shell-plane bound.
6. Sharp-diagonal band-split master inequality `typeII_prim_bilinear_band_split_le`,
   isolating the sole intermediate band `D1 < gcd3 (b1 x b2) <= D2`.
-/

namespace HeathBrown2001

noncomputable section

/-! ## Section 1: Interval Congruence-Class Count and Primitive Cross-Product Congruence -/

/-- The number of integers `x in [a, b]` satisfying `D | (x - r)` is at most `(b - a) / D + 1`. -/
lemma card_Icc_int_cong_le (a b r : ℤ) {D : ℕ} (hD : 1 ≤ D) (hab : a ≤ b) :
    (((Finset.Icc a b).filter (fun x : ℤ => (D : ℤ) ∣ x - r)).card : ℝ) ≤
      ((b - a : ℤ) : ℝ) / (D : ℝ) + 1 := by
  set S := (Finset.Icc a b).filter (fun x : ℤ => (D : ℤ) ∣ x - r)
  by_cases hS : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hS
    have hx0_mem := Finset.mem_filter.mp hx0
    have hx0_Icc := Finset.mem_Icc.mp hx0_mem.1
    set m : ℕ := ((b - a).toNat) / D
    have hD_pos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have hsub : S.image (fun x : ℤ => ((x - a).toNat) / D) ⊆ Finset.range (m + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hx_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      rw [Finset.mem_range]
      have hle : (x - a).toNat ≤ (b - a).toNat := by omega
      have hdiv : (x - a).toNat / D ≤ (b - a).toNat / D := Nat.div_le_div_right hle
      omega
    have hinj : Set.InjOn (fun x : ℤ => ((x - a).toNat) / D) (S : Set ℤ) := by
      intro x hx y hy hxy
      have hx_f := Finset.mem_filter.mp hx
      have hy_f := Finset.mem_filter.mp hy
      have hx_Icc := Finset.mem_Icc.mp hx_f.1
      have hy_Icc := Finset.mem_Icc.mp hy_f.1
      have hdvd : (D : ℤ) ∣ (x - y) := by
        have hdiff : x - y = (x - r) - (y - r) := by ring
        rw [hdiff]
        exact dvd_sub hx_f.2 hy_f.2
      obtain ⟨t, ht⟩ := hdvd
      -- Show |x - y| < D from identical quotients ((x - a).toNat / D = (y - a).toNat / D).
      have hqx : (x - a).toNat = D * ((x - a).toNat / D) + (x - a).toNat % D :=
        (Nat.div_add_mod _ _).symm
      have hqy : (y - a).toNat = D * ((y - a).toNat / D) + (y - a).toNat % D :=
        (Nat.div_add_mod _ _).symm
      have hrx : (x - a).toNat % D < D := Nat.mod_lt _ (by omega)
      have hry : (y - a).toNat % D < D := Nat.mod_lt _ (by omega)
      have hx_eq : x - a = ((x - a).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hy_eq : y - a = ((y - a).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hxy_nat : (x - a).toNat / D = (y - a).toNat / D := hxy
      have hqxZ : x - a = (D : ℤ) * (((x - a).toNat / D : ℕ) : ℤ) + (((x - a).toNat % D : ℕ) : ℤ) := by
        conv_lhs => rw [hx_eq, hqx]
        push_cast; rfl
      have hqyZ : y - a = (D : ℤ) * (((y - a).toNat / D : ℕ) : ℤ) + (((y - a).toNat % D : ℕ) : ℤ) := by
        conv_lhs => rw [hy_eq, hqy]
        push_cast; rfl
      have hdiffZ : x - y = (((x - a).toNat % D : ℕ) : ℤ) - (((y - a).toNat % D : ℕ) : ℤ) := by
        rw [← hxy_nat] at hqyZ; linarith
      have hlt : -(D : ℤ) < x - y ∧ x - y < (D : ℤ) := by
        rw [hdiffZ]; constructor <;> omega
      have ht0 : t = 0 := by nlinarith
      linarith [show x - y = 0 by rw [ht, ht0, mul_zero]]
    have hcard_nat : S.card ≤ m + 1 := by
      calc S.card = (S.image (fun x : ℤ => ((x - a).toNat) / D)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
        _ = m + 1 := Finset.card_range (m + 1)
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hm_le : (m : ℝ) ≤ ((b - a : ℤ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_posR]
      have hnat : m * D ≤ (b - a).toNat := Nat.div_mul_le_self _ _
      have hcast : ((m * D : ℕ) : ℝ) ≤ (((b - a).toNat : ℕ) : ℝ) := by exact_mod_cast hnat
      have htoNat : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
        have h0 : 0 ≤ b - a := by omega
        exact_mod_cast Int.toNat_of_nonneg h0
      rw [Nat.cast_mul, htoNat] at hcast
      exact hcast
    have hcardR : (S.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard_nat
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty, Nat.cast_zero]
    have hba : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ b - a by omega)
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    positivity

/-- Symmetric-interval specialization of `card_Icc_cong_le` on `[-G, G]`. -/
lemma card_Icc_neg_cong_le (G : ℕ) (r : ℤ) {D : ℕ} (hD : 1 ≤ D) :
    (((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter (fun x : ℤ => (D : ℤ) ∣ x - r)).card : ℝ) ≤
      2 * (G : ℝ) / (D : ℝ) + 1 := by
  have h := card_Icc_int_cong_le (-(G : ℤ)) (G : ℤ) r hD (by omega)
  have hsub : (((G : ℤ) - -(G : ℤ) : ℤ) : ℝ) = 2 * (G : ℝ) := by push_cast; ring
  rw [hsub] at h
  exact h

/-- Count of integers `y` satisfying `|c * y - s| <= H` and `D | (y - r)` when `|c| >= G0 >= 1`. -/
lemma card_linear_interval_cong_le (G : ℕ) (c s r : ℤ) {G0 H D : ℕ}
    (hG0 : 1 ≤ G0) (hc : G0 ≤ c.natAbs) (hD : 1 ≤ D) :
    (((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter
        (fun y : ℤ => (c * y - s).natAbs ≤ H ∧ (D : ℤ) ∣ y - r)).card : ℝ) ≤
      2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1 := by
  set S := (Finset.Icc (-(G : ℤ)) (G : ℤ)).filter
      (fun y : ℤ => (c * y - s).natAbs ≤ H ∧ (D : ℤ) ∣ y - r)
  by_cases hS : S.Nonempty
  · set ymin : ℤ := S.min' hS
    set ymax : ℤ := S.max' hS
    have hymin_mem : ymin ∈ S := Finset.min'_mem S hS
    have hymax_mem : ymax ∈ S := Finset.max'_mem S hS
    have hle_minmax : ymin ≤ ymax := Finset.min'_le S ymax hymax_mem
    have hsub : S ⊆ (Finset.Icc ymin ymax).filter (fun y : ℤ => (D : ℤ) ∣ y - r) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Finset.min'_le S y hy, Finset.le_max' S y hy⟩, (Finset.mem_filter.mp hy).2.2⟩
    have hcard1 : (S.card : ℝ) ≤ ((ymax - ymin : ℤ) : ℝ) / (D : ℝ) + 1 := by
      have hnat : S.card ≤ ((Finset.Icc ymin ymax).filter (fun y : ℤ => (D : ℤ) ∣ y - r)).card :=
        Finset.card_le_card hsub
      exact le_trans (by exact_mod_cast hnat) (card_Icc_int_cong_le ymin ymax r hD hle_minmax)
    -- Bound `(ymax - ymin) * |c| <= 2 * H`.
    have hmin_H : (c * ymin - s).natAbs ≤ H := (Finset.mem_filter.mp hymin_mem).2.1
    have hmax_H : (c * ymax - s).natAbs ≤ H := (Finset.mem_filter.mp hymax_mem).2.1
    have hdiff_H : (c * (ymax - ymin)).natAbs ≤ 2 * H := by
      have heq : c * (ymax - ymin) = (c * ymax - s) - (c * ymin - s) := by ring
      rw [heq]
      omega
    have hmul_nat : c.natAbs * (ymax - ymin).natAbs ≤ 2 * H := by
      rwa [Int.natAbs_mul] at hdiff_H
    have hG0_mul : G0 * (ymax - ymin).natAbs ≤ 2 * H :=
      le_trans (Nat.mul_le_mul_right _ hc) hmul_nat
    have hdiff_R : ((ymax - ymin : ℤ) : ℝ) ≤ 2 * (H : ℝ) / (G0 : ℝ) := by
      have hG0_pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
      rw [le_div_iff₀ hG0_pos]
      have hnn : 0 ≤ ymax - ymin := by omega
      have hcast : ((ymax - ymin : ℤ) : ℝ) = (((ymax - ymin).natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hnn)]
      rw [hcast, mul_comm]
      have hcast2 : ((G0 * (ymax - ymin).natAbs : ℕ) : ℝ) ≤ ((2 * H : ℕ) : ℝ) := by
        exact_mod_cast hG0_mul
      push_cast at hcast2
      exact hcast2
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hdiv : ((ymax - ymin : ℤ) : ℝ) / (D : ℝ) ≤ 2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) := by
      calc ((ymax - ymin : ℤ) : ℝ) / (D : ℝ)
          ≤ (2 * (H : ℝ) / (G0 : ℝ)) / (D : ℝ) := div_le_div_of_nonneg_right hdiff_R hD_pos.le
        _ = 2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) := by rw [div_div]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Primitive Bezout congruence characterization:
    if `isPrimitive3 b1` and `D >= 1` divides all coordinates of `cross3 b1 b2`,
    then there exists `lam in range D` such that `b2 = lam * b1 (mod D)` coordinatewise. -/
theorem exists_mul_mod_of_vec3Dvd_cross3 {b1 b2 : Vec3Z} {D : ℕ}
    (hb1 : isPrimitive3 b1) (hD : 1 ≤ D) (hdvd : vec3Dvd (D : ℤ) (cross3 b1 b2)) :
    ∃ lam ∈ Finset.range D,
      (D : ℤ) ∣ (b2.1 - (lam : ℤ) * b1.1) ∧
      (D : ℤ) ∣ (b2.2.1 - (lam : ℤ) * b1.2.1) ∧
      (D : ℤ) ∣ (b2.2.2 - (lam : ℤ) * b1.2.2) := by
  rcases b1 with ⟨a1, a2, a3⟩
  rcases b2 with ⟨x1, x2, x3⟩
  unfold vec3Dvd cross3 at hdvd
  dsimp only at hdvd
  -- Bezout identity: u1 * a1 + u2 * a2 + u3 * a3 = 1.
  have hbez : ∃ u1 u2 u3 : ℤ, u1 * a1 + u2 * a2 + u3 * a3 = 1 := by
    have hg : Nat.gcd a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) = 1 := hb1
    have h23 : (Nat.gcd a2.natAbs a3.natAbs : ℤ) =
        (a2.natAbs : ℤ) * Nat.gcdA a2.natAbs a3.natAbs +
        (a3.natAbs : ℤ) * Nat.gcdB a2.natAbs a3.natAbs :=
      Nat.gcd_eq_gcd_ab a2.natAbs a3.natAbs
    have h123 : (Nat.gcd a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) : ℤ) =
        (a1.natAbs : ℤ) * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) +
        (Nat.gcd a2.natAbs a3.natAbs : ℤ) * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) :=
      Nat.gcd_eq_gcd_ab a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)
    rw [hg, Nat.cast_one, h23] at h123
    have hsign : ∀ z : ℤ, ∃ s : ℤ, s * z = (z.natAbs : ℤ) := fun z => by
      by_cases hz : 0 ≤ z
      · exact ⟨1, by rw [one_mul, Int.natAbs_of_nonneg hz]⟩
      · exact ⟨-1, by rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (not_le.mp hz).le]⟩
    obtain ⟨s1, hs1⟩ := hsign a1
    obtain ⟨s2, hs2⟩ := hsign a2
    obtain ⟨s3, hs3⟩ := hsign a3
    refine ⟨s1 * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs),
      s2 * (Nat.gcdA a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)),
      s3 * (Nat.gcdB a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)), ?_⟩
    calc s1 * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) * a1 +
          s2 * (Nat.gcdA a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)) * a2 +
          s3 * (Nat.gcdB a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)) * a3
        = (s1 * a1) * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) +
          ((s2 * a2) * Nat.gcdA a2.natAbs a3.natAbs + (s3 * a3) * Nat.gcdB a2.natAbs a3.natAbs) *
            Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) := by ring
      _ = 1 := by rw [hs1, hs2, hs3, ← h123]
  obtain ⟨u1, u2, u3, hu⟩ := hbez
  set t : ℤ := u1 * x1 + u2 * x2 + u3 * x3
  set lam : ℕ := (t % (D : ℤ)).toNat
  have hD_pos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hmod_nn : 0 ≤ t % (D : ℤ) := Int.emod_nonneg t hD_pos.ne'
  have hmod_lt : t % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos t hD_pos
  have hlam_mem : lam ∈ Finset.range D := by
    rw [Finset.mem_range]; omega
  have hlam_cast : (lam : ℤ) = t % (D : ℤ) := Int.toNat_of_nonneg hmod_nn
  have ht_sub_lam : (D : ℤ) ∣ (t - (lam : ℤ)) := by
    rw [hlam_cast]
    refine ⟨t / (D : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod t (D : ℤ)
    linarith
  -- From `hdvd`: D | (a2 * x3 - a3 * x2), D | (a3 * x1 - a1 * x3), D | (a1 * x2 - a2 * x1).
  have h1 : (D : ℤ) ∣ (x1 - t * a1) := by
    have hid : x1 - t * a1 = u2 * (a2 * x1 - a1 * x2) + u3 * (a3 * x1 - a1 * x3) := by
      dsimp only [t]
      calc x1 - (u1 * x1 + u2 * x2 + u3 * x3) * a1
          = (u1 * a1 + u2 * a2 + u3 * a3) * x1 - (u1 * x1 + u2 * x2 + u3 * x3) * a1 := by
              rw [hu, one_mul]
        _ = u2 * (a2 * x1 - a1 * x2) + u3 * (a3 * x1 - a1 * x3) := by ring
    rw [hid]
    have h12 : (D : ℤ) ∣ (a2 * x1 - a1 * x2) := by
      have : a2 * x1 - a1 * x2 = -(a1 * x2 - a2 * x1) := by ring
      rw [this]; exact dvd_neg.mpr hdvd.2.2
    exact dvd_add (dvd_mul_of_dvd_right h12 u2) (dvd_mul_of_dvd_right hdvd.2.1 u3)
  have h2 : (D : ℤ) ∣ (x2 - t * a2) := by
    have hid : x2 - t * a2 = u1 * (a1 * x2 - a2 * x1) + u3 * (a3 * x2 - a2 * x3) := by
      dsimp only [t]
      calc x2 - (u1 * x1 + u2 * x2 + u3 * x3) * a2
          = (u1 * a1 + u2 * a2 + u3 * a3) * x2 - (u1 * x1 + u2 * x2 + u3 * x3) * a2 := by
              rw [hu, one_mul]
        _ = u1 * (a1 * x2 - a2 * x1) + u3 * (a3 * x2 - a2 * x3) := by ring
    rw [hid]
    have h23 : (D : ℤ) ∣ (a3 * x2 - a2 * x3) := by
      have : a3 * x2 - a2 * x3 = -(a2 * x3 - a3 * x2) := by ring
      rw [this]; exact dvd_neg.mpr hdvd.1
    exact dvd_add (dvd_mul_of_dvd_right hdvd.2.2 u1) (dvd_mul_of_dvd_right h23 u3)
  have h3 : (D : ℤ) ∣ (x3 - t * a3) := by
    have hid : x3 - t * a3 = u1 * (a1 * x3 - a3 * x1) + u2 * (a2 * x3 - a3 * x2) := by
      dsimp only [t]
      calc x3 - (u1 * x1 + u2 * x2 + u3 * x3) * a3
          = (u1 * a1 + u2 * a2 + u3 * a3) * x3 - (u1 * x1 + u2 * x2 + u3 * x3) * a3 := by
              rw [hu, one_mul]
        _ = u1 * (a1 * x3 - a3 * x1) + u2 * (a2 * x3 - a3 * x2) := by ring
    rw [hid]
    have h13 : (D : ℤ) ∣ (a1 * x3 - a3 * x1) := by
      have : a1 * x3 - a3 * x1 = -(a3 * x1 - a1 * x3) := by ring
      rw [this]; exact dvd_neg.mpr hdvd.2.1
    exact dvd_add (dvd_mul_of_dvd_right h13 u1) (dvd_mul_of_dvd_right hdvd.1 u2)
  refine ⟨lam, hlam_mem, ?_, ?_, ?_⟩
  · have heq : x1 - (lam : ℤ) * a1 = (x1 - t * a1) + (t - (lam : ℤ)) * a1 := by ring
    rw [heq]; exact dvd_add h1 (dvd_mul_of_dvd_left ht_sub_lam a1)
  · have heq : x2 - (lam : ℤ) * a2 = (x2 - t * a2) + (t - (lam : ℤ)) * a2 := by ring
    rw [heq]; exact dvd_add h2 (dvd_mul_of_dvd_left ht_sub_lam a2)
  · have heq : x3 - (lam : ℤ) * a3 = (x3 - t * a3) + (t - (lam : ℤ)) * a3 := by ring
    rw [heq]; exact dvd_add h3 (dvd_mul_of_dvd_left ht_sub_lam a3)

/-! ## Section 2: Sharp Cylinder-Congruence Bound -/

/-- Helper for `card_near_collinear_cong_le` when the first coordinate of `b1` is at least `G0`. -/
private lemma card_near_collinear_cong_first_le {V : Finset Vec3Z} {G G0 H D : ℕ}
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    {b1 : Vec3Z} (hb1_prim : isPrimitive3 b1)
    (hG0 : 1 ≤ G0) (hc1 : G0 ≤ b1.1.natAbs) (hD : 1 ≤ D) :
    ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
        vec3InfNorm (cross3 b1 b2) ≤ H)).card : ℝ) ≤
      (D : ℝ) * (2 * (G : ℝ) / (D : ℝ) + 1) *
        (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 := by
  let I := Finset.Icc (-(G : ℤ)) (G : ℤ)
  let S := V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧ vec3InfNorm (cross3 b1 b2) ≤ H)
  let F : ℕ → Finset Vec3Z := fun lam =>
    (I.filter (fun x => (D : ℤ) ∣ x - (lam : ℤ) * b1.1)).biUnion fun x =>
      (I.filter (fun y => (b1.1 * y - b1.2.1 * x).natAbs ≤ H ∧
          (D : ℤ) ∣ y - (lam : ℤ) * b1.2.1)).biUnion fun y =>
        (I.filter (fun z => (b1.1 * z - b1.2.2 * x).natAbs ≤ H ∧
            (D : ℤ) ∣ z - (lam : ℤ) * b1.2.2)).image fun z => (x, y, z)
  have hsub : S ⊆ (Finset.range D).biUnion F := by
    intro b2 hb2
    have hb2' := Finset.mem_filter.mp hb2
    have hbox := hV_box b2 hb2'.1
    have hinf := hb2'.2.2
    obtain ⟨lam, hlam, hd1, hd2, hd3⟩ := exists_mul_mod_of_vec3Dvd_cross3 hb1_prim hD hb2'.2.1
    rw [Finset.mem_biUnion]
    refine ⟨lam, hlam, ?_⟩
    dsimp only [F]
    rw [Finset.mem_biUnion]
    refine ⟨b2.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hd1⟩, ?_⟩
    · unfold vec3InfNorm at hbox; omega
    · rw [Finset.mem_biUnion]
      refine ⟨b2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_, hd2⟩, ?_⟩
      · unfold vec3InfNorm at hbox; omega
      · unfold vec3InfNorm cross3 at hinf
        dsimp only at hinf
        omega
      · rw [Finset.mem_image]
        refine ⟨b2.2.2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_, hd3⟩, by rcases b2 with ⟨_, _, _⟩; rfl⟩
        · unfold vec3InfNorm at hbox; omega
        · unfold vec3InfNorm cross3 at hinf
          dsimp only at hinf
          have habs : (b1.1 * b2.2.2 - b1.2.2 * b2.1).natAbs = (b1.2.2 * b2.1 - b1.1 * b2.2.2).natAbs := by
            omega
          omega
  have hF_card : ∀ lam ∈ Finset.range D,
      ((F lam).card : ℝ) ≤
        (2 * (G : ℝ) / (D : ℝ) + 1) * (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 := by
    intro lam _
    dsimp only [F]
    set Ix := I.filter (fun x => (D : ℤ) ∣ x - (lam : ℤ) * b1.1)
    have h1 : ((Ix.biUnion fun x =>
          (I.filter (fun y => (b1.1 * y - b1.2.1 * x).natAbs ≤ H ∧
              (D : ℤ) ∣ y - (lam : ℤ) * b1.2.1)).biUnion fun y =>
            (I.filter (fun z => (b1.1 * z - b1.2.2 * x).natAbs ≤ H ∧
                (D : ℤ) ∣ z - (lam : ℤ) * b1.2.2)).image fun z => (x, y, z)).card : ℝ) ≤
        ∑ x ∈ Ix,
          (((I.filter (fun y => (b1.1 * y - b1.2.1 * x).natAbs ≤ H ∧
              (D : ℤ) ∣ y - (lam : ℤ) * b1.2.1)).biUnion fun y =>
            (I.filter (fun z => (b1.1 * z - b1.2.2 * x).natAbs ≤ H ∧
                (D : ℤ) ∣ z - (lam : ℤ) * b1.2.2)).image fun z => (x, y, z)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ x ∈ Ix,
        (((I.filter (fun y => (b1.1 * y - b1.2.1 * x).natAbs ≤ H ∧
            (D : ℤ) ∣ y - (lam : ℤ) * b1.2.1)).biUnion fun y =>
          (I.filter (fun z => (b1.1 * z - b1.2.2 * x).natAbs ≤ H ∧
              (D : ℤ) ∣ z - (lam : ℤ) * b1.2.2)).image fun z => (x, y, z)).card : ℝ) ≤
        (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 := by
      intro x _
      set Iy := I.filter (fun y => (b1.1 * y - b1.2.1 * x).natAbs ≤ H ∧
          (D : ℤ) ∣ y - (lam : ℤ) * b1.2.1)
      set Iz := I.filter (fun z => (b1.1 * z - b1.2.2 * x).natAbs ≤ H ∧
          (D : ℤ) ∣ z - (lam : ℤ) * b1.2.2)
      have hbi : ((Iy.biUnion fun y => Iz.image fun z => (x, y, z)).card : ℝ) ≤
          ∑ y ∈ Iy, ((Iz.image fun z => (x, y, z)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have himg : ∀ y ∈ Iy, ((Iz.image fun z => (x, y, z)).card : ℝ) ≤ (Iz.card : ℝ) :=
        fun _ _ => by exact_mod_cast Finset.card_image_le
      have hprod : ((Iy.biUnion fun y => Iz.image fun z => (x, y, z)).card : ℝ) ≤
          (Iy.card : ℝ) * (Iz.card : ℝ) := by
        calc ((Iy.biUnion fun y => Iz.image fun z => (x, y, z)).card : ℝ)
            ≤ ∑ _y ∈ Iy, (Iz.card : ℝ) := hbi.trans (Finset.sum_le_sum himg)
          _ = (Iy.card : ℝ) * (Iz.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hIy : (Iy.card : ℝ) ≤ 2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1 :=
        card_linear_interval_cong_le G b1.1 (b1.2.1 * x) ((lam : ℤ) * b1.2.1) hG0 hc1 hD
      have hIz : (Iz.card : ℝ) ≤ 2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1 :=
        card_linear_interval_cong_le G b1.1 (b1.2.2 * x) ((lam : ℤ) * b1.2.2) hG0 hc1 hD
      rw [sq]
      exact hprod.trans (mul_le_mul hIy hIz (Nat.cast_nonneg _) (by positivity))
    have hIx : (Ix.card : ℝ) ≤ 2 * (G : ℝ) / (D : ℝ) + 1 :=
      card_Icc_neg_cong_le G ((lam : ℤ) * b1.1) hD
    calc ((Ix.biUnion fun x =>
            (I.filter (fun y => (b1.1 * y - b1.2.1 * x).natAbs ≤ H ∧
                (D : ℤ) ∣ y - (lam : ℤ) * b1.2.1)).biUnion fun y =>
              (I.filter (fun z => (b1.1 * z - b1.2.2 * x).natAbs ≤ H ∧
                  (D : ℤ) ∣ z - (lam : ℤ) * b1.2.2)).image fun z => (x, y, z)).card : ℝ)
        ≤ ∑ _x ∈ Ix, (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 :=
            h1.trans (Finset.sum_le_sum h2)
      _ = (Ix.card : ℝ) * (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (G : ℝ) / (D : ℝ) + 1) * (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hIx (sq_nonneg _)
  have hS_le : (S.card : ℝ) ≤ ∑ lam ∈ Finset.range D, ((F lam).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hnat
  calc (S.card : ℝ)
      ≤ ∑ _lam ∈ Finset.range D,
          (2 * (G : ℝ) / (D : ℝ) + 1) * (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 :=
          hS_le.trans (Finset.sum_le_sum hF_card)
    _ = (D : ℝ) * ((2 * (G : ℝ) / (D : ℝ) + 1) *
          (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (D : ℝ) * (2 * (G : ℝ) / (D : ℝ) + 1) *
          (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 := by ring

/-- **Sharp Cylinder-Congruence Bound (Heath-Brown Section 11)**:
    For any finite `V subset [-G, G]^3`, primitive `b1` with `G0 <= vec3InfNorm b1` (`G0 >= 1`),
    `D >= 1`, and `H >= 0`,
      `#{b2 in V : D | (b1 x b2) and ||b1 x b2||_inf <= H}`
        `<= D * (2*G / D + 1) * (2*H / (G0 * D) + 1)^2`. -/
theorem card_near_collinear_cong_le {V : Finset Vec3Z} {G G0 H D : ℕ}
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    {b1 : Vec3Z} (hb1_prim : isPrimitive3 b1)
    (hG0 : 1 ≤ G0) (hb1_norm : G0 ≤ vec3InfNorm b1) (hD : 1 ≤ D) :
    ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
        vec3InfNorm (cross3 b1 b2) ≤ H)).card : ℝ) ≤
      (D : ℝ) * (2 * (G : ℝ) / (D : ℝ) + 1) *
        (2 * (H : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 := by
  have hmax : G0 ≤ b1.1.natAbs ∨ G0 ≤ b1.2.1.natAbs ∨ G0 ≤ b1.2.2.natAbs := by
    unfold vec3InfNorm at hb1_norm; omega
  rcases hmax with h1 | h2 | h3
  · exact card_near_collinear_cong_first_le hV_box hb1_prim hG0 h1 hD
  · -- Coordinate swap (x, y, z) |-> (y, x, z).
    let sw : Vec3Z → Vec3Z := fun v => (v.2.1, v.1, v.2.2)
    have hsw_inj : Function.Injective sw := fun u v h => by
      rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
      simp only [sw, Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    have hsw_box : ∀ b ∈ V.image sw, vec3InfNorm b ≤ G := by
      intro b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      have h := hV_box u hu
      dsimp only [sw, vec3InfNorm] at h ⊢; omega
    have hsw_prim : isPrimitive3 (sw b1) := by
      dsimp only [isPrimitive3, sw]
      rw [← Nat.gcd_assoc, Nat.gcd_comm b1.2.1.natAbs b1.1.natAbs, Nat.gcd_assoc]
      exact hb1_prim
    have hcard_eq :
        (V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧ vec3InfNorm (cross3 b1 b2) ≤ H)).card =
        ((V.image sw).filter (fun b2 => vec3Dvd (D : ℤ) (cross3 (sw b1) b2) ∧
            vec3InfNorm (cross3 (sw b1) b2) ≤ H)).card := by
      refine Finset.card_bij (fun b2 _ => sw b2) ?_ (fun _ _ _ _ h => hsw_inj h) ?_
      · intro b2 hb2
        have hb2' := Finset.mem_filter.mp hb2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem sw hb2'.1, ?_, ?_⟩
        · have hd := hb2'.2.1
          dsimp only [vec3Dvd, cross3, sw] at hd ⊢
          refine ⟨?_, ?_, ?_⟩
          · have : b1.1 * b2.2.2 - b1.2.2 * b2.1 = -(b1.2.2 * b2.1 - b1.1 * b2.2.2) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.1
          · have : b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2 = -(b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.1
          · have : b1.2.1 * b2.1 - b1.1 * b2.2.1 = -(b1.1 * b2.2.1 - b1.2.1 * b2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.2
        · have hi := hb2'.2.2
          dsimp only [vec3InfNorm, cross3, sw] at hi ⊢
          have ha : (b1.1 * b2.2.2 - b1.2.2 * b2.1).natAbs = (b1.2.2 * b2.1 - b1.1 * b2.2.2).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hb : (b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2).natAbs = (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hc : (b1.2.1 * b2.1 - b1.1 * b2.2.1).natAbs = (b1.1 * b2.2.1 - b1.2.1 * b2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          omega
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hw'.1
        refine ⟨b2, Finset.mem_filter.mpr ⟨hb2, ?_, ?_⟩, rfl⟩
        · have hd := hw'.2.1
          dsimp only [vec3Dvd, cross3, sw] at hd ⊢
          refine ⟨?_, ?_, ?_⟩
          · have : b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1 = -(b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.1
          · have : b1.2.2 * b2.1 - b1.1 * b2.2.2 = -(b1.1 * b2.2.2 - b1.2.2 * b2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.1
          · have : b1.1 * b2.2.1 - b1.2.1 * b2.1 = -(b1.2.1 * b2.1 - b1.1 * b2.2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.2
        · have hi := hw'.2.2
          dsimp only [vec3InfNorm, cross3, sw] at hi ⊢
          have ha : (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1).natAbs = (b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hb : (b1.2.2 * b2.1 - b1.1 * b2.2.2).natAbs = (b1.1 * b2.2.2 - b1.2.2 * b2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hc : (b1.1 * b2.2.1 - b1.2.1 * b2.1).natAbs = (b1.2.1 * b2.1 - b1.1 * b2.2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          omega
    rw [hcard_eq]
    exact card_near_collinear_cong_first_le hsw_box hsw_prim hG0 h2 hD
  · -- Coordinate swap (x, y, z) |-> (z, y, x).
    let sw : Vec3Z → Vec3Z := fun v => (v.2.2, v.2.1, v.1)
    have hsw_inj : Function.Injective sw := fun u v h => by
      rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
      simp only [sw, Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
    have hsw_box : ∀ b ∈ V.image sw, vec3InfNorm b ≤ G := by
      intro b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      have h := hV_box u hu
      dsimp only [sw, vec3InfNorm] at h ⊢; omega
    have hsw_prim : isPrimitive3 (sw b1) := by
      dsimp only [isPrimitive3, sw]
      rw [Nat.gcd_comm b1.2.2.natAbs, Nat.gcd_comm b1.2.1.natAbs b1.1.natAbs, Nat.gcd_assoc]
      exact hb1_prim
    have hcard_eq :
        (V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧ vec3InfNorm (cross3 b1 b2) ≤ H)).card =
        ((V.image sw).filter (fun b2 => vec3Dvd (D : ℤ) (cross3 (sw b1) b2) ∧
            vec3InfNorm (cross3 (sw b1) b2) ≤ H)).card := by
      refine Finset.card_bij (fun b2 _ => sw b2) ?_ (fun _ _ _ _ h => hsw_inj h) ?_
      · intro b2 hb2
        have hb2' := Finset.mem_filter.mp hb2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem sw hb2'.1, ?_, ?_⟩
        · have hd := hb2'.2.1
          dsimp only [vec3Dvd, cross3, sw] at hd ⊢
          refine ⟨?_, ?_, ?_⟩
          · have : b1.2.1 * b2.1 - b1.1 * b2.2.1 = -(b1.1 * b2.2.1 - b1.2.1 * b2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.2
          · have : b1.1 * b2.2.2 - b1.2.2 * b2.1 = -(b1.2.2 * b2.1 - b1.1 * b2.2.2) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.1
          · have : b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2 = -(b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.1
        · have hi := hb2'.2.2
          dsimp only [vec3InfNorm, cross3, sw] at hi ⊢
          have ha : (b1.2.1 * b2.1 - b1.1 * b2.2.1).natAbs = (b1.1 * b2.2.1 - b1.2.1 * b2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hb : (b1.1 * b2.2.2 - b1.2.2 * b2.1).natAbs = (b1.2.2 * b2.1 - b1.1 * b2.2.2).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hc : (b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2).natAbs = (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          omega
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hw'.1
        refine ⟨b2, Finset.mem_filter.mpr ⟨hb2, ?_, ?_⟩, rfl⟩
        · have hd := hw'.2.1
          dsimp only [vec3Dvd, cross3, sw] at hd ⊢
          refine ⟨?_, ?_, ?_⟩
          · have : b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1 = -(b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.2
          · have : b1.2.2 * b2.1 - b1.1 * b2.2.2 = -(b1.1 * b2.2.2 - b1.2.2 * b2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.2.1
          · have : b1.1 * b2.2.1 - b1.2.1 * b2.1 = -(b1.2.1 * b2.1 - b1.1 * b2.2.1) := by ring
            rw [this]; exact dvd_neg.mpr hd.1
        · have hi := hw'.2.2
          dsimp only [vec3InfNorm, cross3, sw] at hi ⊢
          have ha : (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1).natAbs = (b1.2.2 * b2.2.1 - b1.2.1 * b2.2.2).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hb : (b1.2.2 * b2.1 - b1.1 * b2.2.2).natAbs = (b1.1 * b2.2.2 - b1.2.2 * b2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          have hc : (b1.1 * b2.2.1 - b1.2.1 * b2.1).natAbs = (b1.2.1 * b2.1 - b1.1 * b2.2.1).natAbs := by
            rw [← Int.natAbs_neg]; congr 1; ring
          omega
    rw [hcard_eq]
    exact card_near_collinear_cong_first_le hsw_box hsw_prim hG0 h3 hD

/-- When `H = B * D`, the factor `D` cancels identically inside the square! -/
lemma card_near_collinear_cong_BD_le {V : Finset Vec3Z} {G G0 B D : ℕ}
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    {b1 : Vec3Z} (hb1_prim : isPrimitive3 b1)
    (hG0 : 1 ≤ G0) (hb1_norm : G0 ≤ vec3InfNorm b1) (hD : 1 ≤ D) :
    ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
        vec3InfNorm (cross3 b1 b2) ≤ B * D)).card : ℝ) ≤
      (2 * (G : ℝ) + (D : ℝ)) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 := by
  have h := card_near_collinear_cong_le (H := B * D) hV_box hb1_prim hG0 hb1_norm hD
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have h1 : (D : ℝ) * (2 * (G : ℝ) / (D : ℝ) + 1) = 2 * (G : ℝ) + (D : ℝ) := by
    field_simp [hD_ne]
  have h2 : 2 * ((B * D : ℕ) : ℝ) / ((G0 : ℝ) * (D : ℝ)) = 2 * (B : ℝ) / (G0 : ℝ) := by
    push_cast
    field_simp [hD_ne]
  rw [h1, h2] at h
  exact h

/-! ## Section 3: Small-GCD Off-Diagonal Tail Bound (Heath-Brown Section 11) -/

/-- Symmetry of `cross3`: `cross3 b2 b1 = -cross3 b1 b2`, preserving nonzero, norm, and gcd3. -/
lemma cross3_swap_props (b1 b2 : Vec3Z) :
    (cross3 b1 b2 ≠ (0, 0, 0) ↔ cross3 b2 b1 ≠ (0, 0, 0)) ∧
    vec3InfNorm (cross3 b1 b2) = vec3InfNorm (cross3 b2 b1) ∧
    gcd3 (cross3 b1 b2) = gcd3 (cross3 b2 b1) := by
  rcases b1 with ⟨x1, y1, z1⟩
  rcases b2 with ⟨x2, y2, z2⟩
  unfold cross3 vec3InfNorm gcd3
  dsimp only
  have ha : (y1 * z2 - z1 * y2).natAbs = (y2 * z1 - z2 * y1).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have hb : (z1 * x2 - x1 * z2).natAbs = (z2 * x1 - x2 * z1).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have hc : (x1 * y2 - y1 * x2).natAbs = (x2 * y1 - y2 * x1).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  refine ⟨?_, by rw [ha, hb, hc], by rw [ha, hb, hc]⟩
  simp only [ne_eq, Prod.mk.injEq]
  constructor <;> intro h h0 <;> apply h <;> exact ⟨by linarith [h0.1], by linarith [h0.2.1], by linarith [h0.2.2]⟩

/-- Symmetric AM-GM reduction: for any symmetric predicate `P` on `Vec3Z x Vec3Z`,
    `sum_{b1 in V} sum_{b2 in V, P b1 b2} ||f b1|| * ||f b2|| <= sum_{b1 in V} #{b2 in V : P b1 b2} * ||f b1||^2`. -/
lemma sum_symm_pair_norm_le (V : Finset Vec3Z) (P : Vec3Z → Vec3Z → Prop) [DecidableRel P]
    (hPsymm : ∀ b1 b2, P b1 b2 ↔ P b2 b1) (f : Vec3Z → ℂ) :
    (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖) ≤
      ∑ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 := by
  have h1 : (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖) ≤
      ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => by
      nlinarith [sq_nonneg (‖f b1‖ - ‖f b2‖)]
  have h2 : (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2) =
      ∑ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 := by
    have hsplit : ∀ b1 ∈ V,
        ∑ b2 ∈ V.filter (fun b2 => P b1 b2), (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2 =
        (1 / 2 : ℝ) * (∑ _b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b2‖ ^ 2) := by
      intro b1 _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b2 _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hswap : (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b2‖ ^ 2) =
        ∑ b2 ∈ V, ∑ _b1 ∈ V.filter (fun b1 => P b2 b1), ‖f b2‖ ^ 2 := by
      have hA : (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b2‖ ^ 2) =
          ∑ b1 ∈ V, ∑ b2 ∈ V, if P b1 b2 then ‖f b2‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      rw [hA, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      by_cases hp : P b1 b2
      · rw [ite_eq_left hp, ite_eq_left ((hPsymm b1 b2).mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt (hPsymm b1 b2).mpr hp)]
    rw [hswap]
    have hconst : ∀ b1 ∈ V, (∑ _b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ ^ 2) =
        ((V.filter (fun b2 => P b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 :=
      fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hconst]
    ring
  linarith

/-- **Small-GCD Off-Diagonal Tail Bound (Heath-Brown Section 11)**:
    For primitive `V subset [-G, G]^3` with `G0 <= vec3InfNorm b` for all `b in V`,
    the off-diagonal sum over pairs with `1 <= gcd3 (b1 x b2) <= D1` and
    `vec3InfNorm (b1 x b2) <= B * gcd3 (b1 x b2)` satisfies:
      `sum <= (2*G*D1 + D1^2) * (2*B/G0 + 1)^2 * sum_{b in V} ||f b||^2`. -/
theorem sum_small_gcd_offdiag_le (V : Finset Vec3Z) {G G0 B D1 : ℕ}
    (hV_prim : ∀ b ∈ V, isPrimitive3 b)
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b) (f : Vec3Z → ℂ) :
    (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧
        vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
        gcd3 (cross3 b1 b2) ≤ D1),
      ‖f b1‖ * ‖f b2‖) ≤
      (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 *
        (∑ b ∈ V, ‖f b‖ ^ 2) := by
  let P : Vec3Z → Vec3Z → Prop := fun b1 b2 =>
    cross3 b1 b2 ≠ (0, 0, 0) ∧
    vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
    gcd3 (cross3 b1 b2) ≤ D1
  have hPsymm : ∀ b1 b2, P b1 b2 ↔ P b2 b1 := fun b1 b2 => by
    have hp := cross3_swap_props b1 b2
    dsimp only [P]
    rw [hp.1, hp.2.1, hp.2.2]
  have hsym := sum_symm_pair_norm_le V P hPsymm f
  have hcard : ∀ b1 ∈ V,
      ((V.filter (fun b2 => P b1 b2)).card : ℝ) ≤
        (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 := by
    intro b1 hb1
    have hsub : V.filter (fun b2 => P b1 b2) ⊆
        (Finset.Icc 1 D1).biUnion fun D =>
          V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * D) := by
      intro b2 hb2
      have hb2' := Finset.mem_filter.mp hb2
      have hne : cross3 b1 b2 ≠ (0, 0, 0) := hb2'.2.1
      have hpos : 1 ≤ gcd3 (cross3 b1 b2) := by
        by_contra h0
        have hgz : gcd3 (cross3 b1 b2) = 0 := by omega
        unfold gcd3 at hgz
        have h1 : (cross3 b1 b2).1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hgz).1
        have h23 := Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hgz).2
        apply hne
        rcases hc : cross3 b1 b2 with ⟨c1, c2, c3⟩
        rw [hc] at h1 h23
        dsimp only at h1 h23
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
      rw [Finset.mem_biUnion]
      refine ⟨gcd3 (cross3 b1 b2), Finset.mem_Icc.mpr ⟨hpos, hb2'.2.2.2⟩,
        Finset.mem_filter.mpr ⟨hb2'.1, gcd3_dvd_coords _, hb2'.2.2.1⟩⟩
    have hnat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcast : ((V.filter (fun b2 => P b1 b2)).card : ℝ) ≤
        ∑ D ∈ Finset.Icc 1 D1,
          ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * D)).card : ℝ) := by
      exact_mod_cast hnat
    have hterm : ∀ D ∈ Finset.Icc 1 D1,
        ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * D)).card : ℝ) ≤
        (2 * (G : ℝ) + (D : ℝ)) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 := fun D hD =>
      card_near_collinear_cong_BD_le hV_box (hV_prim b1 hb1) hG0 (hV_norm b1 hb1) (Finset.mem_Icc.mp hD).1
    have hsum_D : ∑ D ∈ Finset.Icc 1 D1, (2 * (G : ℝ) + (D : ℝ)) ≤
        2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2 := by
      calc ∑ D ∈ Finset.Icc 1 D1, (2 * (G : ℝ) + (D : ℝ))
          ≤ ∑ _D ∈ Finset.Icc 1 D1, (2 * (G : ℝ) + (D1 : ℝ)) :=
            Finset.sum_le_sum fun D hD => by
              have hle : (D : ℝ) ≤ (D1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hD).2
              linarith
        _ = (D1 : ℝ) * (2 * (G : ℝ) + (D1 : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = 2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2 := by ring
    calc ((V.filter (fun b2 => P b1 b2)).card : ℝ)
        ≤ ∑ D ∈ Finset.Icc 1 D1, (2 * (G : ℝ) + (D : ℝ)) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 :=
            hcast.trans (Finset.sum_le_sum hterm)
      _ = (∑ D ∈ Finset.Icc 1 D1, (2 * (G : ℝ) + (D : ℝ))) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 := by
            rw [Finset.sum_mul]
      _ ≤ (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_D (sq_nonneg _)
  calc (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖)
      ≤ ∑ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 := hsym
    _ ≤ ∑ b1 ∈ V, ((2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2) *
          ‖f b1‖ ^ 2 :=
          Finset.sum_le_sum fun b1 hb1 => mul_le_mul_of_nonneg_right (hcard b1 hb1) (sq_nonneg _)
    _ = (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 *
          (∑ b ∈ V, ‖f b‖ ^ 2) := by rw [← Finset.mul_sum]

/-! ## Section 4: Large-GCD Off-Diagonal Tail Bound -/

/-- For `b1, b2` with `vec3InfNorm b1 <= G` and `vec3InfNorm b2 <= G`,
    `vec3InfNorm (cross3 b1 b2) <= 2 * G^2`. -/
lemma vec3InfNorm_cross3_le_two_sq {b1 b2 : Vec3Z} {G : ℕ}
    (h1 : vec3InfNorm b1 ≤ G) (h2 : vec3InfNorm b2 ≤ G) :
    vec3InfNorm (cross3 b1 b2) ≤ 2 * G ^ 2 := by
  unfold vec3InfNorm at h1 h2 ⊢
  unfold cross3
  dsimp only
  have h1a : b1.1.natAbs ≤ G := by omega
  have h1b : b1.2.1.natAbs ≤ G := by omega
  have h1c : b1.2.2.natAbs ≤ G := by omega
  have h2a : b2.1.natAbs ≤ G := by omega
  have h2b : b2.2.1.natAbs ≤ G := by omega
  have h2c : b2.2.2.natAbs ≤ G := by omega
  have hdet : ∀ x y u v : ℤ, x.natAbs ≤ G → y.natAbs ≤ G → u.natAbs ≤ G → v.natAbs ≤ G →
      (x * v - y * u).natAbs ≤ 2 * G ^ 2 := fun x y u v hx hy hu hv => by
    have hxv : (x * v).natAbs ≤ G ^ 2 := by
      rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hx hv
    have hyu : (y * u).natAbs ≤ G ^ 2 := by
      rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hy hu
    omega
  have c1 := hdet b1.2.1 b1.2.2 b2.2.1 b2.2.2 h1b h1c h2b h2c
  have c2 := hdet b1.2.2 b1.1 b2.2.2 b2.1 h1c h1a h2c h2a
  have c3 := hdet b1.1 b1.2.1 b2.1 b2.2.1 h1a h1b h2a h2b
  omega

/-- Bridge between `vec3InfNorm`, `dot3`, `gcd3` and `infNorm3`, `t2Dot3`, `t2Gcd3` from
    `TypeIIOffDiagonal.lean`. -/
lemma infNorm3_eq_vec3InfNorm (v : Vec3Z) : infNorm3 v = vec3InfNorm v := rfl
lemma t2Dot3_eq_dot3 (u v : Vec3Z) : t2Dot3 u v = dot3 u v := rfl
lemma t2Gcd3_eq_gcd3 (v : Vec3Z) : t2Gcd3 v = gcd3 v := rfl
lemma t2Cross3_eq_cross3 (u v : Vec3Z) : t2Cross3 u v = cross3 u v := rfl

/-- Sharp orthogonal plane count on `U subset [-B, B]^3` for primitive `b` with `G0 <= vec3InfNorm b`. -/
lemma card_orthog_primitive_box_sharp (U : Finset Vec3Z) {B G0 : ℕ}
    (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    {b : Vec3Z} (hb_prim : isPrimitive3 b) (hG0 : 1 ≤ G0) (hb_norm : G0 ≤ vec3InfNorm b) :
    ((U.filter (fun a => dot3 a b = 0)).card : ℝ) ≤
      4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1 := by
  have hsub : U.filter (fun a => dot3 a b = 0) ⊆ (box3 B).filter (fun a => t2Dot3 a b = 0) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    rw [Finset.mem_filter, mem_box3_iff]
    have hbox := hU_box a ha'.1
    unfold vec3InfNorm at hbox
    exact ⟨⟨by omega, by omega, by omega⟩, ha'.2⟩
  have hcard : ((U.filter (fun a => dot3 a b = 0)).card : ℝ) ≤
      (((box3 B).filter (fun a => t2Dot3 a b = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hplane := card_orthog_primitive_box3_le B (p := b) hb_prim
  have hG0_pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
  have hnormR : (G0 : ℝ) ≤ (infNorm3 b : ℝ) := by
    rw [infNorm3_eq_vec3InfNorm]; exact_mod_cast hb_norm
  have hdiv : 4 * (B : ℝ) ^ 2 / (infNorm3 b : ℝ) ≤ 4 * (B : ℝ) ^ 2 / (G0 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hG0_pos hnormR
  linarith

/-- Subcase B of the large-gcd tail: pairs `(b1, b2)` in `V subset [-G, G]^3` with
    `cross3 b1 b2 != 0` and `max (2*G) D2 < gcd3 (cross3 b1 b2)`.
    For every such pair, `u = primVec (cross3 b1 b2)` satisfies `1 <= ||u||_inf <= L0 := min G (2*G^2 / D2)`. -/
theorem card_very_large_gcd_pairs_le (V : Finset Vec3Z) {G D2 : ℕ}
    (hG : 1 ≤ G) (hD2 : 1 ≤ D2) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) :
    (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
        cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
        max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ) ≤
      4374 * (G : ℝ) ^ 4 * (min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) := by
  set L0 : ℕ := min G (2 * G ^ 2 / D2)
  set Pset := (box3Punctured L0).filter (fun p => t2Gcd3 p = 1)
  have hsub : (V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
        cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
        max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2)) ⊆
      Pset.biUnion fun p =>
        ((box3 G).filter (fun b => t2Dot3 b p = 0)) ×ˢ
          ((box3 G).filter (fun b => t2Dot3 b p = 0)) := by
    intro pair hpair
    have hpair' := Finset.mem_filter.mp hpair
    have hmem := Finset.mem_product.mp hpair'.1
    have hne : t2Cross3 pair.1 pair.2 ≠ (0, 0, 0) := hpair'.2.1
    have hgt : max (2 * G) D2 < t2Gcd3 (t2Cross3 pair.1 pair.2) := hpair'.2.2
    set p0 := primVec (t2Cross3 pair.1 pair.2)
    have hp0_ne : p0 ≠ (0, 0, 0) := primVec_ne_zero hne
    have hp0_prim : t2Gcd3 p0 = 1 := gcd3_primVec_eq_one hne
    have hsmul := smul3_primVec (t2Cross3 pair.1 pair.2)
    have hnorm_prod : t2Gcd3 (t2Cross3 pair.1 pair.2) * infNorm3 p0 =
        infNorm3 (t2Cross3 pair.1 pair.2) := by
      have h := congrArg infNorm3 hsmul
      unfold infNorm3 at h ⊢
      unfold smul3 at h
      dsimp only at h ⊢
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
      rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
      exact h
    have hcross_le : infNorm3 (t2Cross3 pair.1 pair.2) ≤ 2 * G ^ 2 :=
      vec3InfNorm_cross3_le_two_sq (hV_box pair.1 hmem.1) (hV_box pair.2 hmem.2)
    have hp0_le_G : infNorm3 p0 ≤ G := by
      have h2G : 2 * G < t2Gcd3 (t2Cross3 pair.1 pair.2) := lt_of_le_of_lt (le_max_left _ _) hgt
      by_contra hbig
      push Not at hbig
      have h1 : (2 * G + 1) * (G + 1) ≤ t2Gcd3 (t2Cross3 pair.1 pair.2) * infNorm3 p0 :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hp0_le_div : infNorm3 p0 ≤ 2 * G ^ 2 / D2 := by
      have hD2lt : D2 < t2Gcd3 (t2Cross3 pair.1 pair.2) := lt_of_le_of_lt (le_max_right _ _) hgt
      have hmul : D2 * infNorm3 p0 ≤ 2 * G ^ 2 := by
        calc D2 * infNorm3 p0 ≤ t2Gcd3 (t2Cross3 pair.1 pair.2) * infNorm3 p0 :=
              Nat.mul_le_mul_right _ (by omega)
          _ = infNorm3 (t2Cross3 pair.1 pair.2) := hnorm_prod
          _ ≤ 2 * G ^ 2 := hcross_le
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hp0_le_L0 : infNorm3 p0 ≤ L0 := le_min hp0_le_G hp0_le_div
    have hp0_mem : p0 ∈ Pset := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨?_, hp0_ne⟩, hp0_prim⟩
      rw [mem_box3_iff]; unfold infNorm3 at hp0_le_L0; omega
    have hg_pos : 0 < t2Gcd3 (t2Cross3 pair.1 pair.2) := gcd3_pos_of_ne_zero hne
    have hgZ : (t2Gcd3 (t2Cross3 pair.1 pair.2) : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hdot_comm : ∀ a b : Vec3Z, t2Dot3 a b = t2Dot3 b a := fun a b => by unfold t2Dot3; ring
    have hdot_smul : ∀ (t : ℤ) (a b : Vec3Z), t2Dot3 (smul3 t a) b = t * t2Dot3 a b :=
      fun t a b => by unfold t2Dot3 smul3; ring
    have horth1 : t2Dot3 pair.1 p0 = 0 := by
      rw [hdot_comm]
      apply mul_left_cancel₀ hgZ
      rw [mul_zero, ← hdot_smul, hsmul]
      exact t2Dot3_t2Cross3_left pair.1 pair.2
    have horth2 : t2Dot3 pair.2 p0 = 0 := by
      rw [hdot_comm]
      apply mul_left_cancel₀ hgZ
      rw [mul_zero, ← hdot_smul, hsmul]
      exact t2Dot3_t2Cross3_right pair.1 pair.2
    have hbox1 : pair.1 ∈ box3 G := by
      have h := hV_box pair.1 hmem.1; rw [mem_box3_iff]; unfold vec3InfNorm at h; omega
    have hbox2 : pair.2 ∈ box3 G := by
      have h := hV_box pair.2 hmem.2; rw [mem_box3_iff]; unfold vec3InfNorm at h; omega
    rw [Finset.mem_biUnion]
    exact ⟨p0, hp0_mem, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hbox1, horth1⟩,
      Finset.mem_filter.mpr ⟨hbox2, horth2⟩⟩⟩
  have hcard1 :
      (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
          cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
          max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ) ≤
      ∑ p ∈ Pset, (((box3 G).filter (fun b => t2Dot3 b p = 0)).card : ℝ) ^ 2 := by
    have hnat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcast : (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
          cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
          max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ) ≤
        ∑ p ∈ Pset,
          ((((box3 G).filter (fun b => t2Dot3 b p = 0)) ×ˢ
            ((box3 G).filter (fun b => t2Dot3 b p = 0))).card : ℝ) := by
      exact_mod_cast hnat
    refine hcast.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finset.card_product, Nat.cast_mul, sq]
  have hper_p : ∀ p ∈ Pset,
      (((box3 G).filter (fun b => t2Dot3 b p = 0)).card : ℝ) ^ 2 ≤
        81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 := by
    intro p hp
    have hp_prim : t2Gcd3 p = 1 := (Finset.mem_filter.mp hp).2
    have hp_box := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hp_ne := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (infNorm3 p : ℝ) := by
      exact_mod_cast infNorm3_pos_of_ne_zero hp_ne
    have hp_le_G : (infNorm3 p : ℝ) ≤ (G : ℝ) := by
      have hcoords := mem_box3_iff.mp hp_box
      have hL0 : infNorm3 p ≤ L0 := by unfold infNorm3; omega
      have hle : infNorm3 p ≤ G := le_trans hL0 (min_le_left _ _)
      exact_mod_cast hle
    have hplane := card_orthog_primitive_box3_le G hp_prim
    have hGR : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    have h5G : 4 * (G : ℝ) + 1 ≤ 5 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      nlinarith
    have h9 : (((box3 G).filter (fun b => t2Dot3 b p = 0)).card : ℝ) ≤
        9 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) := by
      have hsum : 4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 5 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) =
          9 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) := by ring
      linarith
    calc (((box3 G).filter (fun b => t2Dot3 b p = 0)).card : ℝ) ^ 2
        ≤ (9 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h9 2
      _ = 81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 := by ring
  have hsum_shell : ∑ p ∈ box3Punctured L0, (81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2) ≤
      4374 * (G : ℝ) ^ 4 * (L0 : ℝ) := by
    rw [box3Punctured_eq_biUnion_shell3, Finset.sum_biUnion (shell3_pairwiseDisjoint L0)]
    calc ∑ L ∈ Finset.Icc 1 L0, ∑ p ∈ shell3 L, 81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2
        = ∑ L ∈ Finset.Icc 1 L0, ((shell3 L).card : ℝ) * (81 * (G : ℝ) ^ 4 / (L : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun L _ => ?_
          have hconst : ∑ p ∈ shell3 L, 81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 =
              ∑ _p ∈ shell3 L, 81 * (G : ℝ) ^ 4 / (L : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _L ∈ Finset.Icc 1 L0, 4374 * (G : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun L hL => ?_
          have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
          have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
          have hcardL : ((shell3 L).card : ℝ) ≤ 54 * (L : ℝ) ^ 2 := by
            exact_mod_cast shell3_card_le L hL1
          have hmul := mul_le_mul_of_nonneg_right hcardL
            (by positivity : (0 : ℝ) ≤ 81 * (G : ℝ) ^ 4 / (L : ℝ) ^ 2)
          have heq : 54 * (L : ℝ) ^ 2 * (81 * (G : ℝ) ^ 4 / (L : ℝ) ^ 2) = 4374 * (G : ℝ) ^ 4 := by
            field_simp [hL_pos.ne']; ring
          linarith
      _ = 4374 * (G : ℝ) ^ 4 * (L0 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hL0_le : (L0 : ℝ) ≤ min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) := by
    apply le_min
    · exact_mod_cast min_le_left G (2 * G ^ 2 / D2)
    · have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2
      rw [le_div_iff₀ hD2_pos]
      have hnat : L0 * D2 ≤ 2 * G ^ 2 :=
        le_trans (Nat.mul_le_mul_right D2 (min_le_right _ _)) (Nat.div_mul_le_self _ _)
      have hcast : ((L0 * D2 : ℕ) : ℝ) ≤ ((2 * G ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
  calc (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
          cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
          max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ)
      ≤ ∑ p ∈ Pset, 81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 :=
          hcard1.trans (Finset.sum_le_sum hper_p)
    _ ≤ ∑ p ∈ box3Punctured L0, 81 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 4374 * (G : ℝ) ^ 4 * (L0 : ℝ) := hsum_shell
    _ ≤ 4374 * (G : ℝ) ^ 4 * (min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hL0_le (by positivity)

/-- **Large-GCD Off-Diagonal Tail Bound**:
    For primitive `V subset [-G, G]^3` with `G0 <= vec3InfNorm b <= G` (`1 <= G0 <= G`),
    `1 <= D2`, and `||f b|| <= Mf` for all `b in V`, the off-diagonal sum over pairs with
    `cross3 b1 b2 != 0` and `D2 < gcd3 (cross3 b1 b2)` satisfies:
      `sum <= (256 * G^5 / (G0^2 * D2)) * sum_{b in V} ||f b||^2`
        `+ 4374 * Mf^2 * G^4 * min G (2 * G^2 / D2)`. -/
theorem sum_large_gcd_offdiag_le (V : Finset Vec3Z) {G G0 D2 : ℕ}
    (hV_prim : ∀ b ∈ V, isPrimitive3 b)
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G)
    (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hD2 : 1 ≤ D2)
    (f : Vec3Z → ℂ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ b ∈ V, ‖f b‖ ≤ Mf) :
    (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
      ‖f b1‖ * ‖f b2‖) ≤
      (512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
      4374 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) := by
  have hG : 1 ≤ G := le_trans hG0 hG0_le
  -- Split into (A) `D2 < gcd3 <= 2*G` and (B) `max (2*G) D2 < gcd3`.
  have hsplit :
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
        ‖f b1‖ * ‖f b2‖) ≤
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ 2 * G),
        ‖f b1‖ * ‖f b2‖) +
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ max (2 * G) D2 < gcd3 (cross3 b1 b2)),
        ‖f b1‖ * ‖f b2‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b1 _ => ?_
    let S0 := V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2))
    let S1 := V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2) ∧
        gcd3 (cross3 b1 b2) ≤ 2 * G)
    let S2 := V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ max (2 * G) D2 < gcd3 (cross3 b1 b2))
    have hsub : S0 ⊆ S1 ∪ S2 := by
      intro b2 hb2
      simp only [S0, S1, S2, Finset.mem_filter, Finset.mem_union] at hb2 ⊢
      by_cases hle : gcd3 (cross3 b1 b2) ≤ 2 * G
      · exact Or.inl ⟨hb2.1, hb2.2.1, hb2.2.2, hle⟩
      · exact Or.inr ⟨hb2.1, hb2.2.1, max_lt (by omega) hb2.2.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun b2 _ _ => mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2)))
    have hun := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun b2 => ‖f b1‖ * ‖f b2‖)
    have hinter : 0 ≤ ∑ b2 ∈ S1 ∩ S2, ‖f b1‖ * ‖f b2‖ :=
      Finset.sum_nonneg fun b2 _ => mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2))
    linarith
  -- Part A: `D2 < gcd3 <= 2*G`.
  have hPartA :
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ 2 * G),
        ‖f b1‖ * ‖f b2‖) ≤
      (512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) := by
    let PA : Vec3Z → Vec3Z → Prop := fun b1 b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ 2 * G
    have hPAsymm : ∀ b1 b2, PA b1 b2 ↔ PA b2 b1 := fun b1 b2 => by
      have hp := cross3_swap_props b1 b2
      dsimp only [PA]; rw [hp.1, hp.2.2]
    have hsym := sum_symm_pair_norm_le V PA hPAsymm f
    have hcardA : ∀ b1 ∈ V,
        ((V.filter (fun b2 => PA b1 b2)).card : ℝ) ≤
          512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ)) := by
      intro b1 hb1
      have hsub : V.filter (fun b2 => PA b1 b2) ⊆
          (Finset.Icc (D2 + 1) (2 * G)).biUnion fun D =>
            V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
                vec3InfNorm (cross3 b1 b2) ≤ 2 * G ^ 2) := by
        intro b2 hb2
        have hb2' := Finset.mem_filter.mp hb2
        rw [Finset.mem_biUnion]
        refine ⟨gcd3 (cross3 b1 b2), Finset.mem_Icc.mpr ⟨by omega, hb2'.2.2.2⟩,
          Finset.mem_filter.mpr ⟨hb2'.1, gcd3_dvd_coords _,
            vec3InfNorm_cross3_le_two_sq (hV_box b1 hb1) (hV_box b2 hb2'.1)⟩⟩
      have hnat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hcast : ((V.filter (fun b2 => PA b1 b2)).card : ℝ) ≤
          ∑ D ∈ Finset.Icc (D2 + 1) (2 * G),
            ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
                vec3InfNorm (cross3 b1 b2) ≤ 2 * G ^ 2)).card : ℝ) := by
        exact_mod_cast hnat
      have hterm : ∀ D ∈ Finset.Icc (D2 + 1) (2 * G),
          ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
              vec3InfNorm (cross3 b1 b2) ≤ 2 * G ^ 2)).card : ℝ) ≤
          256 * (G : ℝ) ^ 5 / (G0 : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2) := by
        intro D hD
        have hD1 : 1 ≤ D := by have := (Finset.mem_Icc.mp hD).1; omega
        have hD_le : D ≤ 2 * G := (Finset.mem_Icc.mp hD).2
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
        have hG0_pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
        have hG0_leR : (G0 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG0_le
        have hD_leR : (D : ℝ) ≤ 2 * (G : ℝ) := by exact_mod_cast hD_le
        have hbase := card_near_collinear_cong_le (H := 2 * G ^ 2) hV_box (hV_prim b1 hb1)
          hG0 (hV_norm b1 hb1) hD1
        have h1 : 2 * (G : ℝ) / (D : ℝ) + 1 ≤ 4 * (G : ℝ) / (D : ℝ) := by
          have : (1 : ℝ) ≤ 2 * (G : ℝ) / (D : ℝ) := (one_le_div hD_pos).mpr hD_leR
          have hadd : 2 * (G : ℝ) / (D : ℝ) + 2 * (G : ℝ) / (D : ℝ) = 4 * (G : ℝ) / (D : ℝ) := by ring
          linarith
        have h2 : 2 * ((2 * G ^ 2 : ℕ) : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1 ≤
            8 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ)) := by
          have hcastH : 2 * ((2 * G ^ 2 : ℕ) : ℝ) / ((G0 : ℝ) * (D : ℝ)) =
              4 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ)) := by push_cast; ring
          rw [hcastH]
          have : (1 : ℝ) ≤ 4 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ)) := by
            rw [one_le_div (mul_pos hG0_pos hD_pos)]
            nlinarith
          have hadd : 4 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ)) +
              4 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ)) = 8 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ)) := by ring
          linarith
        have h2sq : (2 * ((2 * G ^ 2 : ℕ) : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 ≤
            (8 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h1 hD_pos.le) h2sq
          (sq_nonneg _) (by positivity)
        have heq : (D : ℝ) * (4 * (G : ℝ) / (D : ℝ)) * (8 * (G : ℝ) ^ 2 / ((G0 : ℝ) * (D : ℝ))) ^ 2 =
            256 * (G : ℝ) ^ 5 / (G0 : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2) := by
          field_simp [hD_pos.ne', hG0_pos.ne']; ring
        linarith
      have htail : ∑ D ∈ Finset.Icc (D2 + 1) (2 * G), (1 : ℝ) / (D : ℝ) ^ 2 ≤ 2 / (D2 : ℝ) :=
        sum_inv_sq_tail_Icc_le hD2
      calc ((V.filter (fun b2 => PA b1 b2)).card : ℝ)
          ≤ ∑ D ∈ Finset.Icc (D2 + 1) (2 * G),
              256 * (G : ℝ) ^ 5 / (G0 : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2) :=
              hcast.trans (Finset.sum_le_sum hterm)
        _ = 256 * (G : ℝ) ^ 5 / (G0 : ℝ) ^ 2 *
              ∑ D ∈ Finset.Icc (D2 + 1) (2 * G), (1 : ℝ) / (D : ℝ) ^ 2 := by
              rw [← Finset.mul_sum]
        _ ≤ 256 * (G : ℝ) ^ 5 / (G0 : ℝ) ^ 2 * (2 / (D2 : ℝ)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ)) := by ring
    calc (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => PA b1 b2), ‖f b1‖ * ‖f b2‖)
        ≤ ∑ b1 ∈ V, ((V.filter (fun b2 => PA b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 := hsym
      _ ≤ ∑ b1 ∈ V, (512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * ‖f b1‖ ^ 2 :=
            Finset.sum_le_sum fun b1 hb1 => mul_le_mul_of_nonneg_right (hcardA b1 hb1) (sq_nonneg _)
      _ = (512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) := by
            rw [← Finset.mul_sum]
  -- Part B: `max (2*G) D2 < gcd3`.
  have hPartB :
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ max (2 * G) D2 < gcd3 (cross3 b1 b2)),
        ‖f b1‖ * ‖f b2‖) ≤
      4374 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) := by
    have hstep1 :
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ max (2 * G) D2 < gcd3 (cross3 b1 b2)),
          ‖f b1‖ * ‖f b2‖) ≤
        Mf ^ 2 * (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
            cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
            max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ) := by
      have hcard_eq :
          (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
              cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
              max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ) =
          ∑ b1 ∈ V, ∑ _b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ max (2 * G) D2 < gcd3 (cross3 b1 b2)), (1 : ℝ) := by
        have h1 : (((V ×ˢ V).filter (fun pair : Vec3Z × Vec3Z =>
              cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
              max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2))).card : ℝ) =
            ∑ pair ∈ V ×ˢ V,
              if cross3 pair.1 pair.2 ≠ (0, 0, 0) ∧
                  max (2 * G) D2 < gcd3 (cross3 pair.1 pair.2) then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1, Finset.sum_product]
        refine Finset.sum_congr rfl fun b1 _ => (Finset.sum_filter _ _).symm
      rw [hcard_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun b1 hb1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b2 hb2 => ?_
      rw [mul_one, sq]
      exact mul_le_mul (hf b1 hb1) (hf b2 (Finset.mem_filter.mp hb2).1) (norm_nonneg _) hMf
    have hcardB := card_very_large_gcd_pairs_le V hG hD2 hV_box
    have hmul := mul_le_mul_of_nonneg_left hcardB (sq_nonneg Mf)
    linarith [show Mf ^ 2 * (4374 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) =
        4374 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) by ring]
  linarith

/-! ## Section 5: Sharp-Diagonal Band-Split Master Inequality (Heath-Brown Sections 11-12) -/

/-- **Sharp-Diagonal Band-Split Master Inequality**:
    For primitive `U subset [-B, B]^3` and primitive `V subset [-G, G]^3` with `G0 <= vec3InfNorm b <= G`
    (`1 <= G0 <= G`) and `||f b|| <= Mf`, and any thresholds `1 <= D1 <= D2`,
    the squared Type II orthogonality sum is bounded by `(sum_{a in U} ||c a||^2)` times:
    - Sharp diagonal: `2 * (4*B^2/G0 + 4*B + 1) * sum ||f||^2`,
    - Small-gcd tail (`D <= D1`): `2 * (2*G*D1 + D1^2) * (2*B/G0 + 1)^2 * sum ||f||^2`,
    - Large-gcd tail (`D > D2`): `2 * (256*G^5/(G0^2*D2)) * sum ||f||^2 + 8748 * Mf^2 * G^4 * min G (2*G^2/D2)`,
    - Plus ONLY the intermediate band `D1 < gcd3 (b1 x b2) <= D2` (keeping sign cancellation in `f`!). -/
theorem typeII_prim_bilinear_band_split_le (U V : Finset Vec3Z) {B G G0 D1 D2 : ℕ}
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hD2 : 1 ≤ D2) (hD12 : D1 ≤ D2)
    (c f : Vec3Z → ℂ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ b ∈ V, ‖f b‖ ≤ Mf) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        ((2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
          2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
          1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
         8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) +
         (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
            f b1 * starRingEnd ℂ (f b2) *
              ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)).re) := by
  have hcs := typeII_ortho_cauchy_schwarz U V c f
  have hL2c : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Decompose `(b1, b2)` into: Diagonal (`cross3 = 0`), Small (`D <= D1`), Band (`D1 < D <= D2`), Large (`D2 < D`).
  set Dsum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  set Ssum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
      gcd3 (cross3 b1 b2) ≤ D1),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  set Bsum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
      D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  set Lsum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
      D2 < gcd3 (cross3 b1 b2)),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  have hfull_eq :
      (∑ b1 ∈ V, ∑ b2 ∈ V,
        f b1 * starRingEnd ℂ (f b2) *
          ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)) =
      Dsum + Ssum + Bsum + Lsum := by
    dsimp only [Dsum, Ssum, Bsum, Lsum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    let g : Vec3Z → ℂ := fun b2 =>
      f b1 * starRingEnd ℂ (f b2) *
        ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
    change ∑ b2 ∈ V, g b2 = _
    rw [← Finset.sum_filter_add_sum_filter_not V (fun b2 => cross3 b1 b2 = (0, 0, 0))]
    have hO : ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0)), g b2 =
        ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)), g b2 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro b2 hb2; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb2).1, (Finset.mem_filter.mp hb2).2.1⟩
      · intro b2 hb2
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hb2
        have hgt : B * gcd3 (cross3 b1 b2) < vec3InfNorm (cross3 b1 b2) := by
          by_contra hle; push Not at hle; exact hb2.2 ⟨hb2.1.1, hb2.1.2, hle⟩
        dsimp only [g]
        rw [card_primitive_ortho_pair_eq_zero_of_gt U B hU_prim hU_box hgt]; simp
    rw [hO]
    set O := V.filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2))
    have h1 := (Finset.sum_filter_add_sum_filter_not O (fun b2 => gcd3 (cross3 b1 b2) ≤ D1) (f := g)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (O.filter (fun b2 => ¬ gcd3 (cross3 b1 b2) ≤ D1))
      (fun b2 => gcd3 (cross3 b1 b2) ≤ D2) (f := g)).symm
    have hS_f : O.filter (fun b2 => gcd3 (cross3 b1 b2) ≤ D1) =
        V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧
          vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D1) := by
      ext b2; simp only [O, Finset.mem_filter]; tauto
    have hB_f : (O.filter (fun b2 => ¬ gcd3 (cross3 b1 b2) ≤ D1)).filter (fun b2 => gcd3 (cross3 b1 b2) ≤ D2) =
        V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧
          vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
          D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2) := by
      ext b2; simp only [O, Finset.mem_filter, not_le]; tauto
    have hL_f : (O.filter (fun b2 => ¬ gcd3 (cross3 b1 b2) ≤ D1)).filter (fun b2 => ¬ gcd3 (cross3 b1 b2) ≤ D2) =
        V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧
          vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧ D2 < gcd3 (cross3 b1 b2)) := by
      ext b2
      simp only [O, Finset.mem_filter, not_le]
      constructor
      · rintro ⟨⟨⟨hV, hne, hinf⟩, _⟩, h2⟩
        exact ⟨hV, hne, hinf, h2⟩
      · rintro ⟨hV, hne, hinf, h2⟩
        exact ⟨⟨⟨hV, hne, hinf⟩, lt_of_le_of_lt hD12 h2⟩, h2⟩
    rw [h1, h2, hS_f, hB_f, hL_f]
    ring
  -- Sharp Diagonal Bound.
  have hD_le : Dsum.re ≤ 2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) * (∑ b ∈ V, ‖f b‖ ^ 2) := by
    have hre := Complex.re_le_norm Dsum
    have hnorm : ‖Dsum‖ ≤
        (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) *
          ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b1‖ * ‖f b2‖ := by
      dsimp only [Dsum]
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 hb1 => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b2 _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      have hsub : (U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0) ⊆
          (U.filter fun a => dot3 a b1 = 0) :=
        fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
      have hcard : ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℝ) ≤
          4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1 :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (card_orthog_primitive_box_sharp U hU_box (hV_prim b1 hb1) hG0 (hV_norm b1 hb1))
      have hmul := mul_le_mul_of_nonneg_left hcard (mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2)))
      linarith
    have hcol : (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b1‖ * ‖f b2‖) ≤
        2 * ∑ b ∈ V, ‖f b‖ ^ 2 := by
      have hsym := sum_symm_pair_norm_le V (fun b1 b2 => cross3 b1 b2 = (0, 0, 0))
        (fun b1 b2 => by
          have hp := (cross3_swap_props b1 b2).1
          exact not_iff_not.mp hp) f
      have h2 : ∀ b1 ∈ V, ((V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0))).card : ℝ) ≤ 2 := by
        intro b1 hb1
        have hsub : V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)) ⊆ {b1, (-b1.1, -b1.2.1, -b1.2.2)} := by
          intro b2 hb2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact primitive_eq_or_neg_of_cross3_zero (hV_prim b1 hb1)
            (hV_prim b2 (Finset.mem_filter.mp hb2).1) (Finset.mem_filter.mp hb2).2
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
      calc (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b1‖ * ‖f b2‖)
          ≤ ∑ b1 ∈ V, ((V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0))).card : ℝ) * ‖f b1‖ ^ 2 := hsym
        _ ≤ ∑ b1 ∈ V, 2 * ‖f b1‖ ^ 2 :=
            Finset.sum_le_sum fun b1 hb1 => mul_le_mul_of_nonneg_right (h2 b1 hb1) (sq_nonneg _)
        _ = 2 * ∑ b ∈ V, ‖f b‖ ^ 2 := by rw [← Finset.mul_sum]
    have hM := mul_le_mul_of_nonneg_left hcol
      (by positivity : (0 : ℝ) ≤ 4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1)
    linarith
  -- Small-GCD Bound.
  have hS_le : Ssum.re ≤
      2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 *
        (∑ b ∈ V, ‖f b‖ ^ 2) := by
    have hre := Complex.re_le_norm Ssum
    have hnorm : ‖Ssum‖ ≤
        2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            gcd3 (cross3 b1 b2) ≤ D1), ‖f b1‖ * ‖f b2‖) := by
      dsimp only [Ssum]
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b2 hb2 => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      have hcard2 : ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℝ) ≤ 2 := by
        exact_mod_cast card_primitive_ortho_pair_le_two U hU_prim (Finset.mem_filter.mp hb2).2.1
      nlinarith [mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2))]
    have hsm := sum_small_gcd_offdiag_le (B := B) (D1 := D1) V hV_prim hV_box hG0 hV_norm f
    linarith
  -- Large-GCD Bound.
  have hL_le : Lsum.re ≤
      (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
      8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) := by
    have hre := Complex.re_le_norm Lsum
    have hnorm : ‖Lsum‖ ≤
        2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖) := by
      dsimp only [Lsum]
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 _ => ?_)
      rw [Finset.mul_sum]
      have hsub : V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧ D2 < gcd3 (cross3 b1 b2)) ⊆
          V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)) :=
        fun b2 hb2 => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hb2).1, (Finset.mem_filter.mp hb2).2.1, (Finset.mem_filter.mp hb2).2.2.2⟩
      calc ‖∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧ D2 < gcd3 (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2) *
              ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)‖
          ≤ ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧ D2 < gcd3 (cross3 b1 b2)),
            2 * (‖f b1‖ * ‖f b2‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b2 hb2 => ?_)
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
            have hcard2 : ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℝ) ≤ 2 := by
              exact_mod_cast card_primitive_ortho_pair_le_two U hU_prim (Finset.mem_filter.mp hb2).2.1
            nlinarith [mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2))]
        _ ≤ ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
            2 * (‖f b1‖ * ‖f b2‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hlg := sum_large_gcd_offdiag_le V hV_prim hV_box hG0 hG0_le hV_norm hD2 f hMf hf
    have h2eq : 2 * ((512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
          4374 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) =
        (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) := by ring
    linarith
  rw [hfull_eq, Complex.add_re, Complex.add_re, Complex.add_re] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (by linarith) hL2c)

end

end HeathBrown2001
