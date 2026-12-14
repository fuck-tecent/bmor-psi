import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Vaughan
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Spacing
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SliceBounds
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3MinorTypeI
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Spacing

/-!
# ZS3MinorArcs: Type II bound and the minor-arc theorem for Z[sqrt 3] (port of QGold5MinorArcs)

Namespace `ZS3Mitsui`. Reused from the template (field free, namespace `QGold5Mitsui`, brought in
by a selective `open` that does not propagate to other files): `e1`, `distToInt`, `majorUnion`,
`geomCap`, `geomCap_nonneg`. So `majorUnion` below is `QGold5Mitsui.majorUnion`; `circleQ`,
`circleDelta`, `primeExpSum`, `e2`, `vaughanTypeII`, `LargeNCond` are the ZS3 ones.

## PUBLIC DECLARATIONS (exact statements); all three have the template text with `ZS3` for `QGold`

* `lemma typeII_minor_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖vaughanTypeII z t1 t2‖ ≤
      (3 * 10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4`
  (`vaughanTypeII` is the ZS3Vaughan sum whose outer variable ranges over `qRepBall`, that is
  over `IsRep` elements of either norm sign).
* `theorem minor_arcs_sup_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖primeExpSum z t1 t2‖ ≤
      (4 * 10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4`
* `theorem minor_arcs_upper_bound :
    ∃ C_min : ℝ, 0 < C_min ∧ ∃ N_min : ℕ, 10000 ≤ N_min ∧
      ∀ z : ZS3, IsPrimary z → N_min ≤ qnorm z →
        ‖∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
          if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then 0
          else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z‖ ≤
        C_min * (qnorm z : ℝ) ^ 2 / Real.log (qnorm z : ℝ)`
  (unconditional, no parity hypothesis; the witness is `C_min = 4 * 10 ^ 12` and `N_min` comes
  from `exists_N_min_largeNCond`, as in the template).

The three private lemmas of the template (`typeII_9term_bound`, `typeII_dyadic_bound`,
`continuous_primeExpSum_right`) are ported as private lemmas; `typeII_dyadic_bound` has
`qRepBall` in place of `qPrimaryBall`. All numerical constants are those of the template.

Proof changes relative to the template: cofactors are counted through representatives
`etaZpow k * y` with `IsRep` and `k` in `[-3, 3]` (`unit_shift_of_mul_mem_primeBox`) inside
`Finset.Icc (-3) 3 ×ˢ qRepBall (qnorm z / A)`; the convexity of the condition `U < qnorm y`
along re-lines uses BOTH end points (`lt_qnorm_re_convex_of_mul_mem_primeBox`), since for a
divisor of negative norm the norm of the cofactor is concave along such a line;
`IsRep.coord_bounds` has the constant 2; the box half width is `sqrt (qnorm z) / 100`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (e1 distToInt majorUnion geomCap geomCap_nonneg)

/-! ### Section 3: Type II minor-arc bound via Cauchy-Schwarz and dyadic decomposition -/

private lemma typeII_9term_bound {z : ZS3}
    (hN : LargeNCond (qnorm z)) (mp : MinorParams z)
    {A : ℕ} (hA_posR : (0 : ℝ) < (A : ℝ))
    (hA_ge : (qnorm z : ℝ) ^ (1 / 3 : ℝ) / 4 ≤ (A : ℝ))
    (hsrA_ge : (qnorm z : ℝ) ^ (1 / 6 : ℝ) / 2 ≤ Real.sqrt (A : ℝ))
    (hsrA_le : Real.sqrt (A : ℝ) ≤ 2 * (qnorm z : ℝ) ^ (1 / 3 : ℝ))
    {H S : ℝ} (hHnn : 0 ≤ H) (hSnn : 0 ≤ S)
    (hH_le : H ≤ 10 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ))
    (hS_le : S ≤ 30 * Real.sqrt (A : ℝ)) :
    let N : ℝ := (qnorm z : ℝ)
    let L : ℝ := Real.log N
    let Q := circleQ z
    let T := minorT z
    let K := minorK z
    let Λ : ℝ := Real.log (K : ℝ) + 1
    N * L ^ 5 * H *
      (5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
       5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
       4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ) ≤ (3 * 10 ^ 6 : ℝ) * N ^ 2 / L ^ 10 := by
  set N : ℝ := (qnorm z : ℝ)
  set M : ℝ := Real.sqrt N
  set L : ℝ := Real.log N
  set Q := circleQ z
  set T := minorT z
  set K := minorK z
  set Λ : ℝ := Real.log (K : ℝ) + 1
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (by have := hN.hN_ge; omega : 0 < qnorm z)
  have hMpos : 0 < M := Real.sqrt_pos.mpr hNpos
  have hL100 : (100 : ℝ) ≤ L := hN.hL_ge
  have hLpos : 0 < L := by linarith
  have hsrA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_posR
  have hΛ_le : Λ ≤ 2 * L := mp.hlogK
  have hΛ_nn : 0 ≤ Λ := by
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast mp.hK_pos)
    dsimp [Λ]; linarith
  have hM2 : M * M = N := Real.mul_self_sqrt hNpos.le
  have hSH : S * H ≤ 300 * M := by
    have h1 := mul_le_mul hS_le hH_le hHnn (by positivity)
    have h2 : (30 * Real.sqrt (A : ℝ)) * (10 * M / Real.sqrt (A : ℝ)) = 300 * M := by
      field_simp [hsrA_pos.ne']; ring
    linarith only [h1, h2]
  have hS2H2 : S ^ 2 * H ^ 2 ≤ 90000 * N := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hSnn hHnn) hSH 2
    have h2 : (300 * M) ^ 2 = 90000 * (M * M) := by ring
    rw [mul_pow, h2, hM2] at h1; exact h1
  have hH2 : H ^ 2 ≤ 100 * N / (A : ℝ) := by
    have h1 := pow_le_pow_left₀ hHnn hH_le 2
    have h2 : (10 * M / Real.sqrt (A : ℝ)) ^ 2 = 100 * (M * M) / (Real.sqrt (A : ℝ) ^ 2) := by ring
    rw [h2, hM2, Real.sq_sqrt hA_posR.le] at h1; exact h1
  have hSH2 : S * H ^ 2 ≤ 3000 * N / Real.sqrt (A : ℝ) := by
    have h1 := mul_le_mul hSH hH_le hHnn (by positivity)
    have h2 : 300 * M * (10 * M / Real.sqrt (A : ℝ)) = 3000 * (M * M) / Real.sqrt (A : ℝ) := by ring
    rw [h2, hM2] at h1
    linarith only [h1, show S * H * H = S * H ^ 2 by ring]
  have hMN : N ^ (1 / 3 : ℝ) * M = N / N ^ (1 / 6 : ℝ) := by
    rw [eq_div_iff (by positivity : N ^ (1 / 6 : ℝ) ≠ 0)]
    dsimp [M]; rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have hL16 : L ^ 16 ≤ N ^ (1 / 6 : ℝ) := hN.log_pow_le_sqrt_rpow (by omega)
  have hL15 : L ^ 15 ≤ N ^ (1 / 6 : ℝ) := hN.log_pow_le_sqrt_rpow (by omega)
  have hL10 : L ^ 10 ≤ N ^ (1 / 6 : ℝ) := hN.log_pow_le_sqrt_rpow (by omega)
  have hL31 : L ^ 31 ≤ M := hN.log_pow_le_sqrt (by omega)
  have hL46 : L ^ 46 ≤ M := hN.log_pow_le_sqrt (by omega)
  have ht1 : N * L ^ 5 * H * (5 * S ^ 2 * H / (T : ℝ)) ≤ 900000 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (5 * S ^ 2 * H / (T : ℝ)) = 5 * N * L ^ 5 * (S ^ 2 * H ^ 2) / (T : ℝ) := by ring
    rw [heq]
    calc 5 * N * L ^ 5 * (S ^ 2 * H ^ 2) / (T : ℝ)
        ≤ 5 * N * L ^ 5 * (90000 * N) / (L ^ 15 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS2H2 (by positivity)) (by positivity) mp.hT_lo
      _ = 900000 * N ^ 2 / L ^ 10 := by field_simp [hLpos.ne']; ring
  have ht2 : N * L ^ 5 * H * (2 * S ^ 2 * Λ) ≤ 72000 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (2 * S ^ 2 * Λ) = 2 * N * L ^ 5 * Λ * S * (S * H) := by ring
    rw [heq]
    have hS_N : S ≤ 60 * N ^ (1 / 3 : ℝ) := hS_le.trans (by linarith)
    have h1 : 2 * N * L ^ 5 * Λ * S * (S * H) ≤
        2 * N * L ^ 5 * (2 * L) * (60 * N ^ (1 / 3 : ℝ)) * (300 * M) := by
      have ha : 2 * N * L ^ 5 * Λ ≤ 2 * N * L ^ 5 * (2 * L) :=
        mul_le_mul_of_nonneg_left hΛ_le (by positivity)
      have hb : S * (S * H) ≤ (60 * N ^ (1 / 3 : ℝ)) * (300 * M) :=
        mul_le_mul hS_N hSH (mul_nonneg hSnn hHnn) (by positivity)
      have hc := mul_le_mul ha hb (mul_nonneg hSnn (mul_nonneg hSnn hHnn)) (by positivity)
      linarith only [hc, show 2 * N * L ^ 5 * Λ * S * (S * H) = (2 * N * L ^ 5 * Λ) * (S * (S * H)) by ring,
        show 2 * N * L ^ 5 * (2 * L) * (60 * N ^ (1 / 3 : ℝ)) * (300 * M) =
          (2 * N * L ^ 5 * (2 * L)) * ((60 * N ^ (1 / 3 : ℝ)) * (300 * M)) by ring]
    have h2 : 2 * N * L ^ 5 * (2 * L) * (60 * N ^ (1 / 3 : ℝ)) * (300 * M) ≤ 72000 * N ^ 2 / L ^ 10 := by
      have hr : 2 * N * L ^ 5 * (2 * L) * (60 * N ^ (1 / 3 : ℝ)) * (300 * M) =
          72000 * N ^ 2 * L ^ 6 / N ^ (1 / 6 : ℝ) := by
        rw [show 2 * N * L ^ 5 * (2 * L) * (60 * N ^ (1 / 3 : ℝ)) * (300 * M) =
          72000 * N * L ^ 6 * (N ^ (1 / 3 : ℝ) * M) by ring, hMN]; ring
      rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : 72000 * N ^ 2 * L ^ 6 * L ^ 10 = 72000 * N ^ 2 * L ^ 16 := by ring
      rw [hl]; exact mul_le_mul_of_nonneg_left hL16 (by positivity)
    linarith only [h1, h2]
  have ht3 : N * L ^ 5 * H * (5 * S * H) ≤ 30000 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (5 * S * H) = 5 * N * L ^ 5 * (S * H ^ 2) := by ring
    rw [heq]
    calc 5 * N * L ^ 5 * (S * H ^ 2)
        ≤ 5 * N * L ^ 5 * (3000 * N / Real.sqrt (A : ℝ)) :=
          mul_le_mul_of_nonneg_left hSH2 (by positivity)
      _ = 15000 * N ^ 2 * L ^ 5 / Real.sqrt (A : ℝ) := by ring
      _ ≤ 15000 * N ^ 2 * L ^ 5 / (N ^ (1 / 6 : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsrA_ge
      _ = 30000 * N ^ 2 * L ^ 5 / N ^ (1 / 6 : ℝ) := by field_simp [(by positivity : N ^ (1 / 6 : ℝ) ≠ 0)]; ring
      _ ≤ 30000 * N ^ 2 / L ^ 10 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 30000 * N ^ 2 * L ^ 5 * L ^ 10 = 30000 * N ^ 2 * L ^ 15 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hL15 (by positivity)
  have ht4 : N * L ^ 5 * H * (2 * S * (K : ℝ) * Λ) ≤ 4800 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (2 * S * (K : ℝ) * Λ) = 2 * N * L ^ 5 * Λ * (S * H) * (K : ℝ) := by ring
    rw [heq]
    have h1 : 2 * N * L ^ 5 * Λ * (S * H) * (K : ℝ) ≤
        2 * N * L ^ 5 * (2 * L) * (300 * M) * (4 * M / L ^ 20) := by
      have ha : 2 * N * L ^ 5 * Λ * (S * H) ≤ 2 * N * L ^ 5 * (2 * L) * (300 * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by positivity)) hSH (mul_nonneg hSnn hHnn) (by positivity)
      exact mul_le_mul ha mp.hK_hi (Nat.cast_nonneg _) (by positivity)
    have h2 : 2 * N * L ^ 5 * (2 * L) * (300 * M) * (4 * M / L ^ 20) = 4800 * N ^ 2 / L ^ 14 := by
      have : 2 * N * L ^ 5 * (2 * L) * (300 * M) * (4 * M / L ^ 20) = 4800 * N * (M * M) * L ^ 6 / L ^ 20 := by ring
      rw [this, hM2]; field_simp [hLpos.ne']
    have h3 : 4800 * N ^ 2 / L ^ 14 ≤ 4800 * N ^ 2 / L ^ 10 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    linarith only [h1, h2, h3]
  have ht5 : N * L ^ 5 * H * (5 * S ^ 2 * H / (Q : ℝ)) ≤ 900000 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (5 * S ^ 2 * H / (Q : ℝ)) = 5 * N * L ^ 5 * (S ^ 2 * H ^ 2) / (Q : ℝ) := by ring
    rw [heq]
    calc 5 * N * L ^ 5 * (S ^ 2 * H ^ 2) / (Q : ℝ)
        ≤ 5 * N * L ^ 5 * (90000 * N) / (L ^ 20 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS2H2 (by positivity)) (by positivity) mp.hQ_lo
      _ = 900000 * N ^ 2 / L ^ 15 := by field_simp [hLpos.ne']; ring
      _ ≤ 900000 * N ^ 2 / L ^ 10 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
  have ht6 : N * L ^ 5 * H * (10 * S * H * (T : ℝ) / (Q : ℝ)) ≤ 120000 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (10 * S * H * (T : ℝ) / (Q : ℝ)) =
        10 * N * L ^ 5 * (S * H ^ 2) * (T : ℝ) / (Q : ℝ) := by ring
    rw [heq]
    have hnum : 10 * N * L ^ 5 * (S * H ^ 2) * (T : ℝ) ≤
        10 * N * L ^ 5 * (3000 * N / Real.sqrt (A : ℝ)) * L ^ 15 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSH2 (by positivity)) mp.hT_hi (Nat.cast_nonneg _) (by positivity)
    have hnum2 : 10 * N * L ^ 5 * (3000 * N / Real.sqrt (A : ℝ)) * L ^ 15 ≤
        60000 * N ^ 2 * L ^ 20 / N ^ (1 / 6 : ℝ) := by
      have hr : 10 * N * L ^ 5 * (3000 * N / Real.sqrt (A : ℝ)) * L ^ 15 =
          30000 * N ^ 2 * L ^ 20 / Real.sqrt (A : ℝ) := by ring
      rw [hr]
      calc 30000 * N ^ 2 * L ^ 20 / Real.sqrt (A : ℝ)
          ≤ 30000 * N ^ 2 * L ^ 20 / (N ^ (1 / 6 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsrA_ge
        _ = 60000 * N ^ 2 * L ^ 20 / N ^ (1 / 6 : ℝ) := by field_simp [(by positivity : N ^ (1 / 6 : ℝ) ≠ 0)]; ring
    calc 10 * N * L ^ 5 * (S * H ^ 2) * (T : ℝ) / (Q : ℝ)
        ≤ (60000 * N ^ 2 * L ^ 20 / N ^ (1 / 6 : ℝ)) / (L ^ 20 / 2) :=
          div_le_div₀ (by positivity) (hnum.trans hnum2) (by positivity) mp.hQ_lo
      _ = 120000 * N ^ 2 / N ^ (1 / 6 : ℝ) := by field_simp [hLpos.ne', (by positivity : N ^ (1 / 6 : ℝ) ≠ 0)]; ring
      _ ≤ 120000 * N ^ 2 / L ^ 10 := div_le_div_of_nonneg_left (by positivity) (by positivity) hL10
  have ht7 : N * L ^ 5 * H * (5 * H) ≤ 2000 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (5 * H) = 5 * N * L ^ 5 * H ^ 2 := by ring
    rw [heq]
    have hL15_13 : L ^ 15 ≤ N ^ (1 / 3 : ℝ) := hL15.trans (hN.rpow_le_rpow (by norm_num))
    calc 5 * N * L ^ 5 * H ^ 2
        ≤ 5 * N * L ^ 5 * (100 * N / (A : ℝ)) := mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = 500 * N ^ 2 * L ^ 5 / (A : ℝ) := by ring
      _ ≤ 500 * N ^ 2 * L ^ 5 / (N ^ (1 / 3 : ℝ) / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hA_ge
      _ = 2000 * N ^ 2 * L ^ 5 / N ^ (1 / 3 : ℝ) := by field_simp [(by positivity : N ^ (1 / 3 : ℝ) ≠ 0)]; ring
      _ ≤ 2000 * N ^ 2 / L ^ 10 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 2000 * N ^ 2 * L ^ 5 * L ^ 10 = 2000 * N ^ 2 * L ^ 15 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hL15_13 (by positivity)
  have ht8 : N * L ^ 5 * H * (4 * S * (T : ℝ) * Λ) ≤ 2400 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (4 * S * (T : ℝ) * Λ) = 4 * N * L ^ 5 * Λ * (S * H) * (T : ℝ) := by ring
    rw [heq]
    have h1 : 4 * N * L ^ 5 * Λ * (S * H) * (T : ℝ) ≤
        4 * N * L ^ 5 * (2 * L) * (300 * M) * L ^ 15 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by positivity)) hSH
        (mul_nonneg hSnn hHnn) (by positivity)) mp.hT_hi (Nat.cast_nonneg _) (by positivity)
    have h2 : 4 * N * L ^ 5 * (2 * L) * (300 * M) * L ^ 15 ≤ 2400 * N ^ 2 / L ^ 10 := by
      rw [le_div_iff₀ (by positivity)]
      have hl : 4 * N * L ^ 5 * (2 * L) * (300 * M) * L ^ 15 * L ^ 10 = 2400 * N * M * L ^ 31 := by ring
      have hr : 2400 * N ^ 2 = 2400 * N * M * M := by rw [← hM2]; ring
      rw [hl, hr]; exact mul_le_mul_of_nonneg_left hL31 (by positivity)
    linarith only [h1, h2]
  have ht9 : N * L ^ 5 * H * (2 * (T : ℝ) ^ 2 * Λ) ≤ 40 * N ^ 2 / L ^ 10 := by
    have heq : N * L ^ 5 * H * (2 * (T : ℝ) ^ 2 * Λ) = 2 * N * L ^ 5 * Λ * H * (T : ℝ) ^ 2 := by ring
    rw [heq]
    have hH_M : H ≤ 10 * M := by
      have h1 : 10 * M / Real.sqrt (A : ℝ) ≤ 10 * M := by
        rw [div_le_iff₀ hsrA_pos]
        have hsr1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
          have h2 : (2 : ℝ) ≤ N ^ (1 / 6 : ℝ) := by
            have h := hN.log_pow_le_sqrt_rpow (k := 1) (by omega)
            rw [pow_one] at h; linarith only [h, hL100]
          linarith only [hsrA_ge, h2]
        exact le_mul_of_one_le_right (by positivity) hsr1
      exact hH_le.trans h1
    have hT2 : (T : ℝ) ^ 2 ≤ L ^ 30 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg T) mp.hT_hi 2
      have h30 : (L ^ 15) ^ 2 = L ^ 30 := by ring
      linarith only [h, h30]
    have h1 : 2 * N * L ^ 5 * Λ * H * (T : ℝ) ^ 2 ≤ 2 * N * L ^ 5 * (2 * L) * (10 * M) * L ^ 30 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by positivity)) hH_M hHnn (by positivity))
        hT2 (by positivity) (by positivity)
    have h2 : 2 * N * L ^ 5 * (2 * L) * (10 * M) * L ^ 30 ≤ 40 * N ^ 2 / L ^ 10 := by
      rw [le_div_iff₀ (by positivity)]
      have hl : 2 * N * L ^ 5 * (2 * L) * (10 * M) * L ^ 30 * L ^ 10 = 40 * N * M * L ^ 46 := by ring
      have hr : 40 * N ^ 2 = 40 * N * M * M := by rw [← hM2]; ring
      rw [hl, hr]; exact mul_le_mul_of_nonneg_left hL46 (by positivity)
    linarith only [h1, h2]
  have hdist : N * L ^ 5 * H *
      (5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
       5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
       4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ) =
      N * L ^ 5 * H * (5 * S ^ 2 * H / (T : ℝ)) + N * L ^ 5 * H * (2 * S ^ 2 * Λ) +
      N * L ^ 5 * H * (5 * S * H) + N * L ^ 5 * H * (2 * S * (K : ℝ) * Λ) +
      N * L ^ 5 * H * (5 * S ^ 2 * H / (Q : ℝ)) + N * L ^ 5 * H * (10 * S * H * (T : ℝ) / (Q : ℝ)) +
      N * L ^ 5 * H * (5 * H) + N * L ^ 5 * H * (4 * S * (T : ℝ) * Λ) +
      N * L ^ 5 * H * (2 * (T : ℝ) ^ 2 * Λ) := by ring
  have hc : (2031240 : ℝ) ≤ (3 * 10 ^ 6 : ℝ) := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ N ^ 2 / L ^ 10)
  linarith only [hdist, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, hmul,
    show 900000 * N ^ 2 / L ^ 10 + 72000 * N ^ 2 / L ^ 10 + 30000 * N ^ 2 / L ^ 10 +
      4800 * N ^ 2 / L ^ 10 + 900000 * N ^ 2 / L ^ 10 + 120000 * N ^ 2 / L ^ 10 +
      2000 * N ^ 2 / L ^ 10 + 2400 * N ^ 2 / L ^ 10 + 40 * N ^ 2 / L ^ 10 =
      2031240 * (N ^ 2 / L ^ 10) by ring,
    show (3 * 10 ^ 6 : ℝ) * N ^ 2 / L ^ 10 = (3 * 10 ^ 6 : ℝ) * (N ^ 2 / L ^ 10) by ring]

private lemma typeII_dyadic_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z))
    {A : ℕ} (hA_lo : vaughanCutoff z / 2 < A) (hA_hi : A ≤ qnorm z / vaughanCutoff z) :
    ‖∑ m ∈ (qRepBall (qnorm z / vaughanCutoff z)).filter
        (fun m => vaughanCutoff z < qnorm m ∧ A ≤ qnorm m ∧ qnorm m < 2 * A),
      (qLambda m : ℂ) *
        ∑ y ∈ (divBox z m).filter (fun y => vaughanCutoff z < qnorm y),
          (vaughanCoeffA (vaughanCutoff z) y : ℂ) * e2 t1 t2 (m * y)‖ ≤
      (10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 5 := by
  have mp := build_minorParams hN
  have hN10k : 10000 ≤ qnorm z := by have := hN.hN_ge; omega
  set N : ℝ := (qnorm z : ℝ)
  set M : ℝ := Real.sqrt N
  set L : ℝ := Real.log N
  set Q := circleQ z
  set T := minorT z
  set K := minorK z
  set U := vaughanCutoff z
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (by have := hN.hN_ge; omega : 0 < qnorm z)
  have hMpos : 0 < M := Real.sqrt_pos.mpr hNpos
  have hL100 : (100 : ℝ) ≤ L := hN.hL_ge
  have hLpos : 0 < L := by linarith
  have hU_pos : 1 ≤ U := mp.hU_pos
  have hA_pos : 1 ≤ A := by omega
  have hA_posR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hsrA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_posR
  have hA_ge : N ^ (1 / 3 : ℝ) / 4 ≤ (A : ℝ) := by
    have h1 : (U : ℝ) / 2 ≤ (A : ℝ) := by
      have : U ≤ 2 * A := by omega
      have hR : (U : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast this
      linarith
    linarith [mp.hU_lo]
  have hA_le : (A : ℝ) ≤ 2 * N ^ (2 / 3 : ℝ) := by
    have h1 : (A : ℝ) ≤ N / (U : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hU_pos)]
      have hnat : A * U ≤ qnorm z :=
        (Nat.mul_le_mul_right U hA_hi).trans (Nat.div_mul_le_self (qnorm z) U)
      dsimp [N]; exact_mod_cast hnat
    have h2 : N / (U : ℝ) ≤ N / (N ^ (1 / 3 : ℝ) / 2) :=
      div_le_div_of_nonneg_left hNpos.le (by positivity) mp.hU_lo
    have h3 : N / (N ^ (1 / 3 : ℝ) / 2) = 2 * N ^ (2 / 3 : ℝ) := by
      rw [div_div_eq_mul_div, div_eq_iff (by positivity : N ^ (1 / 3 : ℝ) ≠ 0)]
      have : N ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = N := by
        rw [← Real.rpow_add hNpos]; norm_num
      linarith
    linarith
  have hsrA_ge : N ^ (1 / 6 : ℝ) / 2 ≤ Real.sqrt (A : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hA_ge
    rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow (N ^ (1 / 3 : ℝ)), ← Real.rpow_mul hNpos.le] at h1
    norm_num at h1; exact h1
  have hsrA_le : Real.sqrt (A : ℝ) ≤ 2 * N ^ (1 / 3 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hA_le
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N ^ (2 / 3 : ℝ)), ← Real.rpow_mul hNpos.le] at h1
    norm_num at h1
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc Real.sqrt (A : ℝ) ≤ Real.sqrt 2 * N ^ (1 / 3 : ℝ) := h1
      _ ≤ 2 * N ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hsq2 (by positivity)
  set M_A := (qRepBall (qnorm z / U)).filter (fun m => U < qnorm m ∧ A ≤ qnorm m ∧ qnorm m < 2 * A)
  set H0 : ℕ := ⌊3 * M / Real.sqrt (A : ℝ)⌋₊ + 1
  set H : ℝ := 2 * (H0 : ℝ) + 1
  have hH_le : H ≤ 10 * M / Real.sqrt (A : ℝ) := by
    have hfl : (⌊3 * M / Real.sqrt (A : ℝ)⌋₊ : ℝ) ≤ 3 * M / Real.sqrt (A : ℝ) :=
      Nat.floor_le (by positivity)
    have hMD : (1 : ℝ) ≤ M / Real.sqrt (A : ℝ) := by
      rw [one_le_div hsrA_pos]
      have hN16 : (2 : ℝ) ≤ N ^ (1 / 6 : ℝ) := by
        have := hN.log_pow_le_sqrt_rpow (k := 1) (by omega)
        simp at this; linarith
      have h1 : 2 * N ^ (1 / 3 : ℝ) ≤ M := by
        have hM16 : N ^ (1 / 6 : ℝ) * N ^ (1 / 3 : ℝ) = M := by
          dsimp [M]; rw [← Real.rpow_add hNpos, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        nlinarith [Real.rpow_nonneg hNpos.le (1 / 3 : ℝ)]
      linarith
    have hH0c : (H0 : ℝ) = (⌊3 * M / Real.sqrt (A : ℝ)⌋₊ : ℝ) + 1 := by dsimp [H0]; push_cast; ring
    dsimp [H]; linarith [show 3 * M / Real.sqrt (A : ℝ) = 3 * (M / Real.sqrt (A : ℝ)) by ring,
      show 10 * M / Real.sqrt (A : ℝ) = 10 * (M / Real.sqrt (A : ℝ)) by ring]
  set Y_A := (rectBox (-(H0 : ℤ)) (H0 : ℤ) (-(H0 : ℤ)) (H0 : ℤ)).filter
    (fun y => ∃ m ∈ M_A, m * y ∈ primeBox z ∧ U < qnorm y)
  have hswap :
      (∑ m ∈ M_A, (qLambda m : ℂ) *
        ∑ y ∈ (divBox z m).filter (fun y => U < qnorm y),
          (vaughanCoeffA U y : ℂ) * e2 t1 t2 (m * y)) =
      ∑ y ∈ Y_A, (vaughanCoeffA U y : ℂ) *
        ∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0 := by
    have h1 : ∀ m ∈ M_A,
        (qLambda m : ℂ) *
          (∑ y ∈ (divBox z m).filter (fun y => U < qnorm y),
            (vaughanCoeffA U y : ℂ) * e2 t1 t2 (m * y)) =
        ∑ y ∈ Y_A, if m * y ∈ primeBox z then
          (vaughanCoeffA U y : ℂ) * ((qLambda m : ℂ) * e2 t1 t2 (m * y)) else 0 := by
      intro m hm
      have hm_prim := (mem_qRepBall.mp (Finset.mem_filter.mp hm).1).1
      have hm_A := (Finset.mem_filter.mp hm).2.2.1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun y _ => by ring)
      ext y
      simp only [Finset.mem_filter, mem_divBox hm_prim.ne_zero, Y_A]
      constructor
      · rintro ⟨hmy, hyU⟩
        have hyRect := divBox_subset_rectBox hz hN10k hm_prim hA_pos hm_A ((mem_divBox hm_prim.ne_zero).mpr hmy)
        exact ⟨⟨hyRect, ⟨m, hm, hmy, hyU⟩⟩, hmy⟩
      · rintro ⟨⟨_, ⟨_, _, _, hyU⟩⟩, hmy⟩
        exact ⟨hmy, hyU⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hswap]
  set S_II := ∑ y ∈ Y_A, (vaughanCoeffA U y : ℂ) *
    ∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0
  have hCS : ‖S_II‖ ^ 2 ≤
      (∑ y ∈ Y_A, (vaughanCoeffA U y : ℝ) ^ 2) *
      (∑ y ∈ Y_A, ‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2) := by
    have htri : ‖S_II‖ ≤ ∑ y ∈ Y_A, |(vaughanCoeffA U y : ℝ)| *
        ‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ := by
      calc ‖S_II‖ ≤ ∑ y ∈ Y_A, ‖(vaughanCoeffA U y : ℂ) *
              ∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ :=
            norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun y _ => by rw [norm_mul, Complex.norm_intCast]
    have hsq1 : ‖S_II‖ ^ 2 ≤ (∑ y ∈ Y_A, |(vaughanCoeffA U y : ℝ)| *
        ‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Y_A
      (fun y => |(vaughanCoeffA U y : ℝ)|)
      (fun y => ‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖)
    simp only [sq_abs] at hcs
    exact hsq1.trans hcs
  -- Bound factor 1: ∑_{y ∈ Y_A} (vaughanCoeffA U y)^2 ≤ 2e14 * (N / A) * L^3
  have hfac1 : ∑ y ∈ Y_A, (vaughanCoeffA U y : ℝ) ^ 2 ≤ (2 * 10 ^ 14 : ℝ) * (N / (A : ℝ)) * L ^ 3 := by
    have hsubY : Y_A ⊆ ((Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A)).image
        (fun p => etaZpow (-p.1) * p.2) := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨m, hm, hmy, _⟩
      have hm_prim := (mem_qRepBall.mp (Finset.mem_filter.mp hm).1).1
      have hm_A := (Finset.mem_filter.mp hm).2.2.1
      rcases unit_shift_of_mul_mem_primeBox hz hN10k hm_prim hmy with ⟨k, ⟨hk1, hk2⟩, hk_prim⟩
      have hnorm_y : qnorm (etaZpow k * y) ≤ qnorm z / A := by
        rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_etaZpow k), one_mul]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < A)]
        have hmy_le := qnorm_le_of_mem_primeBox hz hN10k hmy
        rw [qnorm_mul] at hmy_le
        have : qnorm y * A ≤ qnorm m * qnorm y := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hm_A
        omega
      rw [Finset.mem_image]
      refine ⟨(k, etaZpow k * y), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩,
        mem_qRepBall.mpr ⟨hk_prim, hnorm_y⟩⟩, ?_⟩
      rw [← mul_assoc, ← etaZpow_add, neg_add_cancel, etaZpow_zero, one_mul]
    have hsum_img : ∑ y ∈ ((Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A)).image
        (fun p => etaZpow (-p.1) * p.2), (vaughanCoeffA U y : ℝ) ^ 2 ≤
        ∑ p ∈ (Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A),
          (vaughanCoeffA U (etaZpow (-p.1) * p.2) : ℝ) ^ 2 :=
      Finset.sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)
    have hass_term : ∀ p ∈ (Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A),
        (vaughanCoeffA U (etaZpow (-p.1) * p.2) : ℝ) ^ 2 ≤ ((qDivisors p.2).card : ℝ) ^ 2 := by
      intro p _
      have hass : Associated (etaZpow (-p.1) * p.2) p.2 :=
        ⟨(isUnit_etaZpow (-p.1)).unit⁻¹, by
          have h1 : ((isUnit_etaZpow (-p.1)).unit : ZS3) * ((isUnit_etaZpow (-p.1)).unit⁻¹ : ZS3ˣ) = 1 := by
            exact_mod_cast (isUnit_etaZpow (-p.1)).unit.mul_inv
          have hu : ((isUnit_etaZpow (-p.1)).unit : ZS3) = etaZpow (-p.1) := rfl
          calc etaZpow (-p.1) * p.2 * ((isUnit_etaZpow (-p.1)).unit⁻¹ : ZS3ˣ)
              = (((isUnit_etaZpow (-p.1)).unit : ZS3) * ((isUnit_etaZpow (-p.1)).unit⁻¹ : ZS3ˣ)) * p.2 := by
                  rw [hu]; ring
            _ = p.2 := by rw [h1, one_mul]⟩
      rw [vaughanCoeffA_of_associated U hass, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanCoeffA_le U p.2) 2
    have hcard7 : ((Finset.Icc (-3 : ℤ) 3).card : ℝ) = 7 := by rw [Int.card_Icc]; norm_num
    have hdiv_bd := sum_qDivisors_card_sq_le (qnorm z / A)
    have hNA_le : ((qnorm z / A : ℕ) : ℝ) ≤ N / (A : ℝ) := by
      rw [le_div_iff₀ hA_posR]; dsimp [N]; exact_mod_cast Nat.div_mul_le_self (qnorm z) A
    have hlog_nn : 0 ≤ Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) + 1 := by
      have := Real.log_nonneg (le_max_right ((qnorm z / A : ℕ) : ℝ) 1); linarith
    have hlog_NA : Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) + 1 ≤ 2 * L := by
      have hmax_le : max ((qnorm z / A : ℕ) : ℝ) 1 ≤ N := by
        refine max_le ?_ (by dsimp [N]; exact_mod_cast (by omega : 1 ≤ qnorm z))
        dsimp [N]; exact_mod_cast Nat.div_le_self (qnorm z) A
      have h1 : Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) ≤ L :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
      linarith
    have hlog3 : (Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) + 1) ^ 3 ≤ (2 * L) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_NA 3
    calc ∑ y ∈ Y_A, (vaughanCoeffA U y : ℝ) ^ 2
        ≤ ∑ y ∈ ((Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A)).image
            (fun p => etaZpow (-p.1) * p.2), (vaughanCoeffA U y : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubY (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ p ∈ (Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A),
            (vaughanCoeffA U (etaZpow (-p.1) * p.2) : ℝ) ^ 2 := hsum_img
      _ ≤ ∑ p ∈ (Finset.Icc (-3 : ℤ) 3) ×ˢ qRepBall (qnorm z / A), ((qDivisors p.2).card : ℝ) ^ 2 :=
          Finset.sum_le_sum hass_term
      _ = 7 * ∑ w ∈ qRepBall (qnorm z / A), ((qDivisors w).card : ℝ) ^ 2 := by
          rw [Finset.sum_product]
          have hconst : ∑ _k ∈ Finset.Icc (-3 : ℤ) 3,
              ∑ w ∈ qRepBall (qnorm z / A), ((qDivisors w).card : ℝ) ^ 2 =
              ((Finset.Icc (-3 : ℤ) 3).card : ℝ) *
                ∑ w ∈ qRepBall (qnorm z / A), ((qDivisors w).card : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [hconst, hcard7]
      _ ≤ 7 * ((3 * 10 ^ 12 : ℝ) * ((qnorm z / A : ℕ) : ℝ) *
            (Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left hdiv_bd (by norm_num)
      _ ≤ 7 * ((3 * 10 ^ 12 : ℝ) * (N / (A : ℝ)) * (2 * L) ^ 3) := by
          have h1 := mul_le_mul hNA_le hlog3 (pow_nonneg hlog_nn 3) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 * (3 * 10 ^ 12 : ℝ))
          linarith only [h2,
            show 7 * ((3 * 10 ^ 12 : ℝ) * ((qnorm z / A : ℕ) : ℝ) *
              (Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) + 1) ^ 3) =
              (7 * (3 * 10 ^ 12 : ℝ)) * (((qnorm z / A : ℕ) : ℝ) *
              (Real.log (max ((qnorm z / A : ℕ) : ℝ) 1) + 1) ^ 3) by ring,
            show 7 * ((3 * 10 ^ 12 : ℝ) * (N / (A : ℝ)) * (2 * L) ^ 3) =
              (7 * (3 * 10 ^ 12 : ℝ)) * ((N / (A : ℝ)) * (2 * L) ^ 3) by ring]
      _ ≤ (2 * 10 ^ 14 : ℝ) * (N / (A : ℝ)) * L ^ 3 := by
          have hc : (168 * 10 ^ 12 : ℝ) ≤ (2 * 10 ^ 14 : ℝ) := by norm_num
          have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (N / (A : ℝ)) * L ^ 3)
          linarith only [hmul,
            show 7 * ((3 * 10 ^ 12 : ℝ) * (N / (A : ℝ)) * (2 * L) ^ 3) =
              (168 * 10 ^ 12 : ℝ) * ((N / (A : ℝ)) * L ^ 3) by ring,
            show (2 * 10 ^ 14 : ℝ) * (N / (A : ℝ)) * L ^ 3 =
              (2 * 10 ^ 14 : ℝ) * ((N / (A : ℝ)) * L ^ 3) by ring]
  -- Bound factor 2: expand square in m1, m2 and apply slice convexity + minor_arc_box_geomCap_sum
  set B : ℕ := ⌊12 * Real.sqrt (A : ℝ)⌋₊ + 1
  set S : ℝ := 2 * (B : ℝ) + 1
  have hS_le : S ≤ 30 * Real.sqrt (A : ℝ) := by
    have hfl : (⌊12 * Real.sqrt (A : ℝ)⌋₊ : ℝ) ≤ 12 * Real.sqrt (A : ℝ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
      have : (2 : ℝ) ≤ N ^ (1 / 6 : ℝ) := by
        have := hN.log_pow_le_sqrt_rpow (k := 1) (by omega); simp at this; linarith
      linarith
    have hBc : (B : ℝ) = (⌊12 * Real.sqrt (A : ℝ)⌋₊ : ℝ) + 1 := by dsimp [B]; push_cast; ring
    dsimp [S]; linarith
  have hfac2 : (∑ y ∈ Y_A, ‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2) ≤
      578 * (A : ℝ) * L ^ 2 * H *
        ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) := by
    have hexp_C : ((∑ y ∈ Y_A, ‖∑ m ∈ M_A,
          if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2 : ℝ) : ℂ) =
        ∑ m1 ∈ M_A, ∑ m2 ∈ M_A, ((qLambda m1 * qLambda m2 : ℝ) : ℂ) *
          ∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
            e2 t1 t2 ((m1 - m2) * y) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ y ∈ Y_A,
          ((‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2 : ℝ) : ℂ) =
          ∑ m1 ∈ M_A, ∑ m2 ∈ M_A,
            if m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z then
              ((qLambda m1 * qLambda m2 : ℝ) : ℂ) * e2 t1 t2 ((m1 - m2) * y)
            else 0 := by
        intro y _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        by_cases h1 : m1 * y ∈ primeBox z <;> by_cases h2 : m2 * y ∈ primeBox z
        · simp only [h1, h2, and_self, ↓reduceIte]
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← e2_neg_freq]
          have hneg : e2 (-t1) (-t2) (m2 * y) = e2 t1 t2 (-(m2 * y)) := by
            unfold e2; congr 1; simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Int.cast_neg]; ring
          rw [hneg]
          have he : e2 t1 t2 (m1 * y) * e2 t1 t2 (-(m2 * y)) = e2 t1 t2 ((m1 - m2) * y) := by
            rw [← e2_add]; congr 1; ring
          push_cast; rw [← he]; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
    have hre_le : (∑ y ∈ Y_A, ‖∑ m ∈ M_A,
          if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2) ≤
        ∑ m1 ∈ M_A, ∑ m2 ∈ M_A, L ^ 2 *
          ‖∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
            e2 t1 t2 ((m1 - m2) * y)‖ := by
      have h1 : (∑ y ∈ Y_A, ‖∑ m ∈ M_A,
            if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2) =
          ‖((∑ y ∈ Y_A, ‖∑ m ∈ M_A,
            if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [h1, hexp_C]
      calc ‖∑ m1 ∈ M_A, ∑ m2 ∈ M_A, ((qLambda m1 * qLambda m2 : ℝ) : ℂ) *
              ∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
                e2 t1 t2 ((m1 - m2) * y)‖
          ≤ ∑ m1 ∈ M_A, ‖∑ m2 ∈ M_A, ((qLambda m1 * qLambda m2 : ℝ) : ℂ) *
              ∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
                e2 t1 t2 ((m1 - m2) * y)‖ := norm_sum_le _ _
        _ ≤ ∑ m1 ∈ M_A, ∑ m2 ∈ M_A, ‖((qLambda m1 * qLambda m2 : ℝ) : ℂ) *
              ∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
                e2 t1 t2 ((m1 - m2) * y)‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ m1 ∈ M_A, ∑ m2 ∈ M_A, L ^ 2 *
              ‖∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
                e2 t1 t2 ((m1 - m2) * y)‖ := by
            refine Finset.sum_le_sum fun m1 hm1 => Finset.sum_le_sum fun m2 hm2 => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (qLambda_nonneg _) (qLambda_nonneg _))]
            have hl1 : qLambda m1 ≤ L := by
              have hmp := (mem_qRepBall.mp (Finset.mem_filter.mp hm1).1)
              have hle : qnorm m1 ≤ qnorm z := hmp.2.trans (Nat.div_le_self _ _)
              exact (qLambda_le_log_qnorm hmp.1.ne_zero).trans
                (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff m1).mpr hmp.1.ne_zero)
                  (by dsimp [N]; exact_mod_cast hle))
            have hl2 : qLambda m2 ≤ L := by
              have hmp := (mem_qRepBall.mp (Finset.mem_filter.mp hm2).1)
              have hle : qnorm m2 ≤ qnorm z := hmp.2.trans (Nat.div_le_self _ _)
              exact (qLambda_le_log_qnorm hmp.1.ne_zero).trans
                (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff m2).mpr hmp.1.ne_zero)
                  (by dsimp [N]; exact_mod_cast hle))
            have hprod : qLambda m1 * qLambda m2 ≤ L ^ 2 := by
              rw [sq]; exact mul_le_mul hl1 hl2 (qLambda_nonneg _) hLpos.le
            exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    have hslice : ∀ m1 ∈ M_A, ∀ m2 ∈ M_A,
        ‖∑ y ∈ Y_A.filter (fun y => m1 * y ∈ primeBox z ∧ m2 * y ∈ primeBox z),
          e2 t1 t2 ((m1 - m2) * y)‖ ≤ H * geomCap H (freq1 t1 t2 (m1 - m2)) := by
      intro m1 hm1 m2 _
      have hm1_prim := (mem_qRepBall.mp (Finset.mem_filter.mp hm1).1).1
      have hm1_A := (Finset.mem_filter.mp hm1).2.2.1
      refine norm_sum_e2_mul_of_re_convex ?_ ?_ t1 t2 (m1 - m2)
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      · intro b a1 a3 a2 h1 h3 ha1 ha2
        rcases Finset.mem_filter.mp h1 with ⟨h1Y, h1m1, h1m2⟩
        rcases Finset.mem_filter.mp h3 with ⟨h3Y, h3m1, h3m2⟩
        have h2m1 := mul_mem_primeBox_re_convex h1m1 h3m1 ha1 ha2
        have h2m2 := mul_mem_primeBox_re_convex h1m2 h3m2 ha1 ha2
        have h1U : U < qnorm (⟨a1, b⟩ : ZS3) := by
          rcases (Finset.mem_filter.mp h1Y).2 with ⟨_, _, _, hU⟩; exact hU
        have h3U : U < qnorm (⟨a3, b⟩ : ZS3) := by
          rcases (Finset.mem_filter.mp h3Y).2 with ⟨_, _, _, hU⟩; exact hU
        have h2U : U < qnorm (⟨a2, b⟩ : ZS3) :=
          lt_qnorm_re_convex_of_mul_mem_primeBox hz hN10k hm1_prim h1m1 h3m1 ha1 ha2 h1U h3U
        have h2rect := divBox_subset_rectBox hz hN10k hm1_prim hA_pos hm1_A ((mem_divBox hm1_prim.ne_zero).mpr h2m1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2rect, ⟨m1, hm1, h2m1, h2U⟩⟩, h2m1, h2m2⟩
    have hdiff_box : ∀ m1 ∈ M_A,
        ∑ m2 ∈ M_A, geomCap H (freq1 t1 t2 (m1 - m2)) ≤
        ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) := by
      intro m1 hm1
      have hm1_prim := (mem_qRepBall.mp (Finset.mem_filter.mp hm1).1).1
      have hm1_lt := (Finset.mem_filter.mp hm1).2.2.2
      have hinj : Set.InjOn (fun m2 => m1 - m2) (M_A : Set ZS3) := fun x _ y _ h => by
        linear_combination -h
      rw [← Finset.sum_image (f := fun w => geomCap H (freq1 t1 t2 w)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => geomCap_nonneg (by positivity) _)
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨m2, hm2, rfl⟩
      have hm2_prim := (mem_qRepBall.mp (Finset.mem_filter.mp hm2).1).1
      have hm2_lt := (Finset.mem_filter.mp hm2).2.2.2
      obtain ⟨h1r, h1i⟩ := hm1_prim.coord_bounds
      obtain ⟨h2r, h2i⟩ := hm2_prim.coord_bounds
      have hsq2 : Real.sqrt 2 < 3 / 2 := by
        have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hsr1 : Real.sqrt (qnorm m1 : ℝ) ≤ 3 / 2 * Real.sqrt (A : ℝ) := by
        have h := Real.sqrt_le_sqrt (by exact_mod_cast hm1_lt.le : (qnorm m1 : ℝ) ≤ 2 * (A : ℝ))
        rw [Real.sqrt_mul (by norm_num)] at h; nlinarith
      have hsr2 : Real.sqrt (qnorm m2 : ℝ) ≤ 3 / 2 * Real.sqrt (A : ℝ) := by
        have h := Real.sqrt_le_sqrt (by exact_mod_cast hm2_lt.le : (qnorm m2 : ℝ) ≤ 2 * (A : ℝ))
        rw [Real.sqrt_mul (by norm_num)] at h; nlinarith
      have hBge : 12 * Real.sqrt (A : ℝ) ≤ (B : ℝ) := by
        dsimp [B]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hre_bd : |(m1 - m2).re| ≤ (B : ℤ) := by
        have h : |((m1 - m2).re : ℝ)| ≤ (B : ℝ) := by
          simp only [Zsqrtd.re_sub, Int.cast_sub]
          calc |(m1.re : ℝ) - (m2.re : ℝ)| ≤ |(m1.re : ℝ)| + |(m2.re : ℝ)| := abs_sub _ _
            _ ≤ 2 * Real.sqrt (qnorm m1 : ℝ) + 2 * Real.sqrt (qnorm m2 : ℝ) := add_le_add h1r h2r
            _ ≤ (B : ℝ) := by linarith
        exact_mod_cast h
      have him_bd : |(m1 - m2).im| ≤ (B : ℤ) := by
        have h : |((m1 - m2).im : ℝ)| ≤ (B : ℝ) := by
          simp only [Zsqrtd.im_sub, Int.cast_sub]
          calc |(m1.im : ℝ) - (m2.im : ℝ)| ≤ |(m1.im : ℝ)| + |(m2.im : ℝ)| := abs_sub _ _
            _ ≤ 2 * Real.sqrt (qnorm m1 : ℝ) + 2 * Real.sqrt (qnorm m2 : ℝ) := add_le_add h1i h2i
            _ ≤ (B : ℝ) := by linarith
        exact_mod_cast h
      rcases abs_le.mp hre_bd with ⟨hr1, hr2⟩
      rcases abs_le.mp him_bd with ⟨hi1, hi2⟩
      exact mem_rectBox.mpr ⟨hr1, hr2, hi1, hi2⟩
    have hMA_card : (M_A.card : ℝ) ≤ 578 * (A : ℝ) := by
      have hsub : M_A ⊆ qRepBall (2 * A) := fun m hm =>
        mem_qRepBall.mpr ⟨(mem_qRepBall.mp (Finset.mem_filter.mp hm).1).1,
          (Finset.mem_filter.mp hm).2.2.2.le⟩
      have h1 : (M_A.card : ℝ) ≤ ((qRepBall (2 * A)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := card_qRepBall_le_linear_all (2 * A)
      push_cast at h2; linarith
    calc (∑ y ∈ Y_A, ‖∑ m ∈ M_A, if m * y ∈ primeBox z then (qLambda m : ℂ) * e2 t1 t2 (m * y) else 0‖ ^ 2)
        ≤ ∑ m1 ∈ M_A, ∑ m2 ∈ M_A, L ^ 2 * (H * geomCap H (freq1 t1 t2 (m1 - m2))) :=
          hre_le.trans (Finset.sum_le_sum fun m1 hm1 => Finset.sum_le_sum fun m2 hm2 =>
            mul_le_mul_of_nonneg_left (hslice m1 hm1 m2 hm2) (sq_nonneg L))
      _ = L ^ 2 * H * ∑ m1 ∈ M_A, ∑ m2 ∈ M_A, geomCap H (freq1 t1 t2 (m1 - m2)) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ ≤ L ^ 2 * H * ∑ _m1 ∈ M_A,
            ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiff_box) (by positivity)
      _ = (M_A.card : ℝ) * L ^ 2 * H *
            ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 578 * (A : ℝ) * L ^ 2 * H *
            ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) := by
          have hnn : 0 ≤ L ^ 2 * H * ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ),
              geomCap H (freq1 t1 t2 w) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => geomCap_nonneg (by positivity) _)
          have h1 := mul_le_mul_of_nonneg_right hMA_card hnn
          linarith only [h1, show (M_A.card : ℝ) * (L ^ 2 * H * ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ),
              geomCap H (freq1 t1 t2 w)) = (M_A.card : ℝ) * L ^ 2 * H * ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ),
              geomCap H (freq1 t1 t2 w) by ring,
            show 578 * (A : ℝ) * (L ^ 2 * H * ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ),
              geomCap H (freq1 t1 t2 w)) = 578 * (A : ℝ) * L ^ 2 * H * ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ),
              geomCap H (freq1 t1 t2 w) by ring]
  -- Apply minor_arc_box_geomCap_sum and bound all 9 terms via typeII_9term_bound
  have hbox := minor_arc_box_geomCap_sum ht10 ht11 ht20 ht21 hminor
    mp.hQ_pos mp.hT_pos mp.hK_pos mp.hK_inv mp.h4T2K mp.hT2K (by positivity : 0 ≤ H) B
  have h9sum := typeII_9term_bound hN mp hA_posR hA_ge hsrA_ge hsrA_le
    (by positivity : 0 ≤ H) (by positivity : 0 ≤ S) hH_le hS_le
  have hsq_bd : ‖S_II‖ ^ 2 ≤ ((10 ^ 12 : ℝ) * N / L ^ 5) ^ 2 := by
    have h1 := hCS.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hcancel : (2 * 10 ^ 14 : ℝ) * (N / (A : ℝ)) * L ^ 3 * (578 * (A : ℝ) * L ^ 2 * H *
        ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w)) =
        (1156 * 10 ^ 14 : ℝ) * (N * L ^ 5 * H *
          ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w)) := by
      field_simp [hA_posR.ne']; ring
    have h2 : N * L ^ 5 * H *
        ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) ≤
        (3 * 10 ^ 6 : ℝ) * N ^ 2 / L ^ 10 :=
      (mul_le_mul_of_nonneg_left hbox (by positivity)).trans h9sum
    have h3 : (1156 * 10 ^ 14 : ℝ) * ((3 * 10 ^ 6 : ℝ) * N ^ 2 / L ^ 10) ≤
        ((10 ^ 12 : ℝ) * N / L ^ 5) ^ 2 := by
      have hc : (3468 * 10 ^ 20 : ℝ) ≤ (10 ^ 24 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ N ^ 2 / L ^ 10)
      linarith only [hmul,
        show (1156 * 10 ^ 14 : ℝ) * ((3 * 10 ^ 6 : ℝ) * N ^ 2 / L ^ 10) =
          (3468 * 10 ^ 20 : ℝ) * (N ^ 2 / L ^ 10) by ring,
        show ((10 ^ 12 : ℝ) * N / L ^ 5) ^ 2 =
          (10 ^ 24 : ℝ) * (N ^ 2 / L ^ 10) by ring]
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1156 * 10 ^ 14 : ℝ))
    linarith only [h1, hcancel, h4, h3]
  have hsr := Real.sqrt_le_sqrt hsq_bd
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr

lemma typeII_minor_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖vaughanTypeII z t1 t2‖ ≤ (3 * 10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 := by
  have mp := build_minorParams hN
  set N : ℝ := (qnorm z : ℝ)
  set L : ℝ := Real.log N
  set U := vaughanCutoff z
  have hLpos : 0 < L := by linarith [hN.hL_ge]
  set J_min : ℕ := Nat.log 2 U
  set J_max : ℕ := Nat.log 2 (qnorm z / U)
  set M_all := (qRepBall (qnorm z / U)).filter (fun m => U < qnorm m)
  let block : ℕ → Finset ZS3 := fun j =>
    (qRepBall (qnorm z / U)).filter (fun m => U < qnorm m ∧ 2 ^ j ≤ qnorm m ∧ qnorm m < 2 * 2 ^ j)
  have hpart : M_all = (Finset.Icc J_min J_max).biUnion block := by
    ext m
    simp only [M_all, block, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hmB, hmU⟩
      have hm_le := (mem_qRepBall.mp hmB).2
      refine ⟨Nat.log 2 (qnorm m), ⟨Nat.log_mono_right hmU.le, Nat.log_mono_right hm_le⟩,
        hmB, hmU, Nat.pow_log_le_self 2 (by omega), ?_⟩
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (qnorm m)
      rw [pow_succ'] at this; exact this
    · rintro ⟨_, _, hmB, hmU, _, _⟩
      exact ⟨hmB, hmU⟩
  have hdisj : (Finset.Icc J_min J_max : Set ℕ).PairwiseDisjoint block := by
    intro j1 _ j2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2.2
    have h2 := (Finset.mem_filter.mp hm2).2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j1 ≤ 2 ^ j2 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 * 2 ^ j2 ≤ 2 ^ j1 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hcard_J : ((Finset.Icc J_min J_max).card : ℝ) ≤ 3 * L := by
    have h1 : (Finset.Icc J_min J_max).card ≤ J_max + 1 := by rw [Nat.card_Icc]; omega
    have h2 : J_max ≤ Nat.log 2 (qnorm z) := Nat.log_mono_right (Nat.div_le_self _ _)
    have h3 : (Nat.log 2 (qnorm z) : ℝ) ≤ 2 * L := nat_log2_le_two_log (by have := hN.hN_ge; omega)
    have h4 : ((Finset.Icc J_min J_max).card : ℝ) ≤ (Nat.log 2 (qnorm z) : ℝ) + 1 := by
      exact_mod_cast (h1.trans (Nat.add_le_add_right h2 1))
    linarith [hN.hL_ge]
  unfold vaughanTypeII
  change ‖∑ m ∈ M_all, _‖ ≤ _
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ‖∑ j ∈ Finset.Icc J_min J_max, ∑ m ∈ block j, _‖
      ≤ ∑ j ∈ Finset.Icc J_min J_max, ‖∑ m ∈ block j, _‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc J_min J_max, ((10 ^ 12 : ℝ) * N / L ^ 5) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        have hAlo : U / 2 < 2 ^ j := by
          have h1 : U < 2 ^ (J_min + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) U
          have h2 : 2 ^ J_min ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
          rw [pow_succ'] at h1; omega
        have hAhi : 2 ^ j ≤ qnorm z / U := by
          have h1 : 2 ^ j ≤ 2 ^ J_max := Nat.pow_le_pow_right (by decide) hj2
          have hU_lt := (vaughanCutoff_bounds hN.hN_ge).2
          have hU_pos : 0 < U := by have := mp.hU_pos; omega
          have hNU : 1 ≤ qnorm z / U := Nat.div_pos (by omega : U ≤ qnorm z) hU_pos
          have h2 : 2 ^ J_max ≤ qnorm z / U := Nat.pow_log_le_self 2 (by omega)
          exact h1.trans h2
        exact typeII_dyadic_bound hz hN ht10 ht11 ht20 ht21 hminor hAlo hAhi
    _ = ((Finset.Icc J_min J_max).card : ℝ) * ((10 ^ 12 : ℝ) * N / L ^ 5) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * L) * ((10 ^ 12 : ℝ) * N / L ^ 5) := mul_le_mul_of_nonneg_right hcard_J (by positivity)
    _ = (3 * 10 ^ 12 : ℝ) * N / L ^ 4 := by field_simp [hLpos.ne']

/-! ### Section 4: Minor-arc sup bound and main integral theorem `minor_arcs_upper_bound` -/

theorem minor_arcs_sup_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖primeExpSum z t1 t2‖ ≤ (4 * 10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 := by
  rw [vaughan_decomposition_primeExpSum hz hN.hN_ge t1 t2]
  obtain ⟨hIa, hIb⟩ := typeIa_and_typeIb_minor_bound hz hN ht10 ht11 ht20 ht21 hminor
  have hII := typeII_minor_bound hz hN ht10 ht11 ht20 ht21 hminor
  have h1 : ‖vaughanTypeIa z t1 t2 - vaughanTypeIb z t1 t2 - vaughanTypeII z t1 t2‖ ≤
      ‖vaughanTypeIa z t1 t2‖ + ‖vaughanTypeIb z t1 t2‖ + ‖vaughanTypeII z t1 t2‖ := by
    have ha := norm_sub_le (vaughanTypeIa z t1 t2 - vaughanTypeIb z t1 t2) (vaughanTypeII z t1 t2)
    have hb := norm_sub_le (vaughanTypeIa z t1 t2) (vaughanTypeIb z t1 t2)
    linarith only [ha, hb]
  have hpos : 0 ≤ (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 := by
    have : 0 < Real.log (qnorm z : ℝ) := by linarith [hN.hL_ge]
    positivity
  have hcoeff : ((10 ^ 7 : ℝ) + (10 ^ 7 : ℝ) + (3 * 10 ^ 12 : ℝ)) ≤ (4 * 10 ^ 12 : ℝ) := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hcoeff hpos
  linarith only [h1, hIa, hIb, hII, hmul,
    show (10 ^ 7 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 +
      (10 ^ 7 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 +
      (3 * 10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 =
      ((10 ^ 7 : ℝ) + (10 ^ 7 : ℝ) + (3 * 10 ^ 12 : ℝ)) * ((qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4) by ring,
    show (4 * 10 ^ 12 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 =
      (4 * 10 ^ 12 : ℝ) * ((qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4) by ring]

private lemma continuous_primeExpSum_right (z : ZS3) (t1 : ℝ) :
    Continuous (fun t2 : ℝ => primeExpSum z t1 t2) := by
  have h := (continuous_primeExpSum z).comp
    ((continuous_const (y := t1) : Continuous fun _ : ℝ => t1).prodMk continuous_id)
  exact h

theorem minor_arcs_upper_bound :
    ∃ C_min : ℝ, 0 < C_min ∧ ∃ N_min : ℕ, 10000 ≤ N_min ∧
      ∀ z : ZS3, IsPrimary z → N_min ≤ qnorm z →
        ‖∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
          if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then 0
          else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z‖ ≤
        C_min * (qnorm z : ℝ) ^ 2 / Real.log (qnorm z : ℝ) := by
  rcases exists_N_min_largeNCond with ⟨N_min, hNmin10k, hLarge⟩
  refine ⟨(4 * 10 ^ 12 : ℝ), by norm_num, N_min, hNmin10k, fun z hz hNz => ?_⟩
  have hN := hLarge (qnorm z) hNz
  have hN10k : 10000 ≤ qnorm z := by have := hN.hN_ge; omega
  set N : ℝ := (qnorm z : ℝ)
  set L : ℝ := Real.log N
  set Csup : ℝ := (4 * 10 ^ 12 : ℝ) * N / L ^ 4
  have hLpos : 0 < L := by linarith [hN.hL_ge]
  have hCsup_nn : 0 ≤ Csup := by positivity
  have hpt : ∀ t1 ∈ Set.Icc (0 : ℝ) 1, ∀ t2 ∈ Set.Icc (0 : ℝ) 1,
      ‖if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then (0 : ℂ)
        else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z‖ ≤
      Csup * ‖primeExpSum z t1 t2‖ ^ 2 := by
    intro t1 ht1 t2 ht2
    split_ifs with hmem
    · rw [norm_zero]; exact mul_nonneg hCsup_nn (sq_nonneg _)
    · rw [norm_mul, norm_pow, norm_e2, mul_one, pow_succ']
      have hsup := minor_arcs_sup_bound hz hN ht1.1 ht1.2 ht2.1 ht2.2 hmem
      exact mul_le_mul_of_nonneg_right hsup (sq_nonneg _)
  have hint_inner : ∀ t1 : ℝ, IntervalIntegrable (fun t2 : ℝ => Csup * ‖primeExpSum z t1 t2‖ ^ 2) volume 0 1 := by
    intro t1
    exact ((continuous_const (y := Csup)).mul
      (((continuous_primeExpSum_right z t1).norm).pow 2)).intervalIntegrable 0 1
  have hint_outer : IntervalIntegrable (fun t1 : ℝ => ∫ t2 in (0 : ℝ)..1, Csup * ‖primeExpSum z t1 t2‖ ^ 2) volume 0 1 := by
    have hcomp : Continuous (fun p : ℝ × ℝ => Csup * ‖primeExpSum z p.1 p.2‖ ^ 2) :=
      (continuous_const (y := Csup)).mul (((continuous_primeExpSum z).norm).pow 2)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 1).intervalIntegrable 0 1
  have hinner_bd : ∀ t1 ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ t2 in (0 : ℝ)..1,
        if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then (0 : ℂ)
        else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z‖ ≤
      ∫ t2 in (0 : ℝ)..1, Csup * ‖primeExpSum z t1 t2‖ ^ 2 := by
    intro t1 ht1
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ (hint_inner t1)
    exact Filter.Eventually.of_forall fun t2 ht2 =>
      hpt t1 ht1 t2 ⟨ht2.1.le, ht2.2⟩
  have houter_bd :
      ‖∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
        if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then (0 : ℂ)
        else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z‖ ≤
      ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, Csup * ‖primeExpSum z t1 t2‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint_outer
    exact Filter.Eventually.of_forall fun t1 ht1 => hinner_bd t1 ⟨ht1.1.le, ht1.2⟩
  have hpull : (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, Csup * ‖primeExpSum z t1 t2‖ ^ 2) =
      Csup * ∑ x ∈ primeBox z, (qLambda x) ^ 2 := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [parseval_primeExpSum]
  have hparseval_bd : ∑ x ∈ primeBox z, (qLambda x) ^ 2 ≤ N * L ^ 2 := by
    have hterm : ∀ x ∈ primeBox z, (qLambda x) ^ 2 ≤ L ^ 2 := by
      intro x hx
      have htp := isTP_of_mem_primeBox hz hN10k hx
      have hle := qnorm_le_of_mem_primeBox hz hN10k hx
      have hlam : qLambda x ≤ L := (qLambda_le_log_qnorm htp.ne_zero).trans
        (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff x).mpr htp.ne_zero)
          (by dsimp [N]; exact_mod_cast hle))
      exact pow_le_pow_left₀ (qLambda_nonneg x) hlam 2
    have hcard : ((primeBox z).card : ℝ) ≤ N := by
      rw [card_primeBox]
      have hM100 : (100 : ℝ) ≤ Real.sqrt N := by
        have h1 := Real.sqrt_le_sqrt (by dsimp [N]; exact_mod_cast hN10k : (10000 : ℝ) ≤ N)
        rwa [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
      have hfl : (boxHalfWidth z : ℝ) ≤ Real.sqrt N / 100 := Nat.floor_le (by positivity)
      have h1 : (2 * (boxHalfWidth z : ℝ) + 1) ≤ Real.sqrt N := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      push_cast; exact h2
    calc ∑ x ∈ primeBox z, (qLambda x) ^ 2
        ≤ ∑ _x ∈ primeBox z, L ^ 2 := Finset.sum_le_sum hterm
      _ = ((primeBox z).card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * L ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg L)
  calc ‖∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
          if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then (0 : ℂ)
          else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z‖
      ≤ Csup * ∑ x ∈ primeBox z, (qLambda x) ^ 2 := hpull ▸ houter_bd
    _ ≤ Csup * (N * L ^ 2) := mul_le_mul_of_nonneg_left hparseval_bd hCsup_nn
    _ = (4 * 10 ^ 12 : ℝ) * N ^ 2 / L ^ 2 := by dsimp [Csup]; field_simp [hLpos.ne']
    _ ≤ (4 * 10 ^ 12 : ℝ) * N ^ 2 / L := by
        refine div_le_div_of_nonneg_left (by positivity) hLpos ?_
        have hL1 : (1 : ℝ) ≤ L := by linarith [hN.hL_ge]
        nlinarith

end ZS3Mitsui
