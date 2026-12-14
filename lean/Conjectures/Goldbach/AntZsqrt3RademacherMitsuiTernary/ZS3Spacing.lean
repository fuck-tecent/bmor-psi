import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Spacing

/-!
# ZS3Spacing: spacing lemmas for Z[sqrt 3] (port of QGold5Spacing)

Namespace `ZS3Mitsui`. Depends on Mathlib, ZS3Arithmetic and the template module QGold5Spacing
(which itself brings in QGold5Arithmetic, QGold5Torus, QGold5Shared). It does NOT depend on
ZS3Torus or ZS3Shared.

## REUSED TEMPLATE DECLARATIONS (use them directly from namespace `QGold5Mitsui`)

All public declarations of QGold5Spacing before its last lemma are field free (their statements
and proofs mention only reals, integers, naturals, `e1`, `distToInt`, `majorUnion`), checked
declaration by declaration. Downstream files should use the template versions, for example via
`open QGold5Mitsui (geomCap norm_sum_Icc_e1_le ...)`; none of them is restated here.

* Section 1 (distance to the nearest integer): `distToInt_le_abs_sub_int`, `distToInt_add_int`,
  `distToInt_sub_int`, `distToInt_neg`, `distToInt_triangle`, `distToInt_div_nat`,
  `norm_one_sub_e1_ge`.
* Section 2 (geometric sums, convexity, Abel summation): `geomCap`, `geomCap_nonneg`,
  `geomCap_le_self`, `geomCap_le_inv`, `geomCap_mono_H`, `norm_sum_Icc_e1_le`,
  `finset_int_eq_Icc_of_convex`, `norm_sum_Icc_abel_tv`, `sum_Ico_telescope`, `tv_unimodal_le`.
* Section 3: `sum_inv_Icc_le`, `dirichlet_approx_1d`.
* Section 4: `sum_geomCap_residue_block`, `vinogradov_1d_spacing`, `vinogradov_2d_crt_spacing`.
* Section 5: `mem_majorUnion_of_approx`, `minor_arc_dirichlet`.
* From the modules below QGold5Spacing (field free as well): `QGold5Mitsui.distToInt`,
  `distToInt_nonneg`, `distToInt_le_half`, `majorArc`, `majorCenters`, `majorUnion` (QGold5Shared)
  and `e1` with its lemmas (QGold5Torus).

Not reusable (private in the template, and not needed outside it): `int_dvd_sub_of_emod_eq`,
`tile_map_inj`, `vinogradov_2d_crt_block`. They are field free too.

The ONLY field dependent declaration of the template file is its last lemma
`small_modulus_freq_lower_bound`. The frequency maps `freq1`, `freq2` and the identity `e2_mul_eq`
do not live in QGold5Spacing (they are in QGold5SliceBounds), so they are not declared here.

## ZS3 DECLARATIONS OF THIS FILE

```
lemma small_modulus_freq_lower_bound {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ QGold5Mitsui.majorUnion Q δ)
    {k : ZS3} (hk : k ∈ qRepBall Q) :
    Real.sqrt (qnorm k : ℝ) * δ / 12 <
      max (QGold5Mitsui.distToInt (t1 * (k.re : ℝ) + t2 * (k.im : ℝ)))
          (QGold5Mitsui.distToInt (3 * t1 * (k.im : ℝ) + t2 * (k.re : ℝ)))
```

Differences from the template statement: `k : ZS3`, `k ∈ qRepBall Q` (all representatives, both
norm signs) in place of `k ∈ qPrimaryBall Q`, and the second frequency is
`3 * t1 * (k.im : ℝ) + t2 * (k.re : ℝ)` in place of `t1 * k.im + t2 * (k.re + k.im)`.
The constant 12 is unchanged. Since `qPrimaryBall Q ⊆ qRepBall Q`
(`qPrimaryBall_subset_qRepBall`), the lemma also covers primary `k`.

How the minor-arc files apply it: the lemma is stated with the two underlying real expressions,
so that it does not depend on ZS3Torus / ZS3SliceBounds. With the definitions prescribed by the
blueprint,
`freq1 t1 t2 w := t1 * (w.re : ℝ) + t2 * (w.im : ℝ)` and
`freq2 t1 t2 w := 3 * t1 * (w.im : ℝ) + t2 * (w.re : ℝ)`,
the right-hand side is definitionally
`max (distToInt (freq1 t1 t2 k)) (distToInt (freq2 t1 t2 k))`; a consumer obtains that form by
`have h := small_modulus_freq_lower_bound ht10 ht11 ht20 ht21 hminor hk` followed by
`unfold freq1 freq2` in its goal (or `dsimp only [freq1, freq2] at h0` on its own hypothesis, as
the template does in QGold5MinorTypeI), or simply by `exact h` up to definitional unfolding.
`distToInt` and `majorUnion` are the template ones (`QGold5Mitsui.distToInt`,
`QGold5Mitsui.majorUnion`), the same objects that ZS3Shared is to reuse.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Real
open QGold5Mitsui (distToInt distToInt_nonneg distToInt_le_abs_sub_int majorUnion
  mem_majorUnion_of_approx)

/-- Small-modulus frequency lower bound: for any representative `k` with `qnorm k ≤ Q` (either
norm sign), on the minor arcs `(t1, t2) ∉ majorUnion Q δ` the two dual frequencies
`t1 * k.re + t2 * k.im` and `3 * t1 * k.im + t2 * k.re` cannot both be close to `ℤ`. -/
lemma small_modulus_freq_lower_bound {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ majorUnion Q δ)
    {k : ZS3} (hk : k ∈ qRepBall Q) :
    Real.sqrt (qnorm k : ℝ) * δ / 12 <
      max (distToInt (t1 * (k.re : ℝ) + t2 * (k.im : ℝ)))
          (distToInt (3 * t1 * (k.im : ℝ) + t2 * (k.re : ℝ))) := by
  rcases mem_qRepBall.mp hk with ⟨hk_rep, hkQ⟩
  set θ1 : ℝ := t1 * (k.re : ℝ) + t2 * (k.im : ℝ) with hθ1
  set θ2 : ℝ := 3 * t1 * (k.im : ℝ) + t2 * (k.re : ℝ) with hθ2
  set η : ℝ := max (distToInt θ1) (distToInt θ2)
  set d : ℕ := qnorm k with hd_def
  have hd_pos : 1 ≤ d := (qnorm_pos_iff k).mpr hk_rep.ne_zero
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsr_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
  by_contra hle
  push Not at hle
  -- The determinant of the frequency map is `k.norm = ± d`.
  have hdef : (k.norm : ℝ) = (k.re : ℝ) ^ 2 - 3 * (k.im : ℝ) ^ 2 := by
    rw [zs3_norm_def]; push_cast; ring
  have hsign : (k.norm : ℝ) = (d : ℝ) ∨ (k.norm : ℝ) = -(d : ℝ) := by
    rcases Int.natAbs_eq k.norm with h | h
    · left
      have h' : k.norm = ((d : ℕ) : ℤ) := h
      rw [h']; push_cast; rfl
    · right
      have h' : k.norm = -((d : ℕ) : ℤ) := h
      rw [h']; push_cast; rfl
  set n1 : ℤ := round θ1
  set n2 : ℤ := round θ2
  have hε1 : |θ1 - (n1 : ℝ)| ≤ η := le_max_left (distToInt θ1) (distToInt θ2)
  have hε2 : |θ2 - (n2 : ℝ)| ≤ η := le_max_right (distToInt θ1) (distToInt θ2)
  obtain ⟨hre_bd, him_bd⟩ := hk_rep.coord_bounds
  rw [← hd_def] at hre_bd him_bd
  have hη_nn : 0 ≤ η := (distToInt_nonneg θ1).trans (le_max_left _ _)
  have hsη : 0 ≤ Real.sqrt (d : ℝ) * η := mul_nonneg hsr_pos.le hη_nn
  have hreη : |(k.re : ℝ)| * η ≤ 2 * Real.sqrt (d : ℝ) * η :=
    mul_le_mul_of_nonneg_right hre_bd hη_nn
  have himη : |(k.im : ℝ)| * η ≤ 2 * Real.sqrt (d : ℝ) * η :=
    mul_le_mul_of_nonneg_right him_bd hη_nn
  have hB1 : |(k.re : ℝ) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ))| ≤
      12 * Real.sqrt (d : ℝ) * η := by
    calc |(k.re : ℝ) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ))|
        ≤ |(k.re : ℝ) * (θ1 - (n1 : ℝ))| + |(k.im : ℝ) * (θ2 - (n2 : ℝ))| := abs_sub _ _
      _ = |(k.re : ℝ)| * |θ1 - (n1 : ℝ)| + |(k.im : ℝ)| * |θ2 - (n2 : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |(k.re : ℝ)| * η + |(k.im : ℝ)| * η := by
          have h1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg (k.re : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hε2 (abs_nonneg (k.im : ℝ))
          linarith
      _ ≤ 12 * Real.sqrt (d : ℝ) * η := by linarith
  have hB2 : |-(3 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))| ≤
      12 * Real.sqrt (d : ℝ) * η := by
    calc |-(3 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))|
        ≤ |-(3 * (k.im : ℝ)) * (θ1 - (n1 : ℝ))| + |(k.re : ℝ) * (θ2 - (n2 : ℝ))| :=
          abs_add_le _ _
      _ = 3 * |(k.im : ℝ)| * |θ1 - (n1 : ℝ)| + |(k.re : ℝ)| * |θ2 - (n2 : ℝ)| := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 * |(k.im : ℝ)| * η + |(k.re : ℝ)| * η := by
          have h1 := mul_le_mul_of_nonneg_left hε1
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (k.im : ℝ)))
          have h2 := mul_le_mul_of_nonneg_left hε2 (abs_nonneg (k.re : ℝ))
          linarith
      _ ≤ 12 * Real.sqrt (d : ℝ) * η := by linarith
  -- Matrix inversion, with numerators depending on the sign of the norm.
  have hex : ∃ a1 a2 : ℤ,
      |(d : ℝ) * t1 - (a1 : ℝ)| ≤ 12 * Real.sqrt (d : ℝ) * η ∧
      |(d : ℝ) * t2 - (a2 : ℝ)| ≤ 12 * Real.sqrt (d : ℝ) * η := by
    rcases hsign with hs | hs
    · have hdet : (k.re : ℝ) ^ 2 - 3 * (k.im : ℝ) ^ 2 = (d : ℝ) := by rw [← hdef, hs]
      refine ⟨k.re * n1 - k.im * n2, -(3 * k.im) * n1 + k.re * n2, ?_, ?_⟩
      · have hid : (d : ℝ) * t1 - ((k.re * n1 - k.im * n2 : ℤ) : ℝ) =
            (k.re : ℝ) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ)) := by
          push_cast
          linear_combination -(k.re : ℝ) * hθ1 + (k.im : ℝ) * hθ2 - t1 * hdet
        rw [hid]; exact hB1
      · have hid : (d : ℝ) * t2 - ((-(3 * k.im) * n1 + k.re * n2 : ℤ) : ℝ) =
            -(3 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ)) := by
          push_cast
          linear_combination 3 * (k.im : ℝ) * hθ1 - (k.re : ℝ) * hθ2 - t2 * hdet
        rw [hid]; exact hB2
    · have hdet : (k.re : ℝ) ^ 2 - 3 * (k.im : ℝ) ^ 2 = -(d : ℝ) := by rw [← hdef, hs]
      refine ⟨-(k.re * n1 - k.im * n2), -(-(3 * k.im) * n1 + k.re * n2), ?_, ?_⟩
      · have hid : (d : ℝ) * t1 - ((-(k.re * n1 - k.im * n2) : ℤ) : ℝ) =
            -((k.re : ℝ) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ))) := by
          push_cast
          linear_combination (k.re : ℝ) * hθ1 - (k.im : ℝ) * hθ2 + t1 * hdet
        rw [hid, abs_neg]; exact hB1
      · have hid : (d : ℝ) * t2 - ((-(-(3 * k.im) * n1 + k.re * n2) : ℤ) : ℝ) =
            -(-(3 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))) := by
          push_cast
          linear_combination -(3 * (k.im : ℝ)) * hθ1 + (k.re : ℝ) * hθ2 + t2 * hdet
        rw [hid, abs_neg]; exact hB2
  obtain ⟨a1, a2, habs1, habs2⟩ := hex
  have h12η : 12 * Real.sqrt (d : ℝ) * η / (d : ℝ) ≤ δ := by
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_posR.le
    rw [div_le_iff₀ hd_posR]
    nlinarith
  have hd1 : distToInt (t1 - (a1 : ℝ) / (d : ℝ)) ≤ δ := by
    calc distToInt (t1 - (a1 : ℝ) / (d : ℝ))
        ≤ |(t1 - (a1 : ℝ) / (d : ℝ)) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |((d : ℝ) * t1 - (a1 : ℝ)) / (d : ℝ)| := by
          simp only [Int.cast_zero, sub_zero]; congr 1; field_simp [hd_posR.ne']
      _ = |(d : ℝ) * t1 - (a1 : ℝ)| / (d : ℝ) := by rw [abs_div, abs_of_pos hd_posR]
      _ ≤ 12 * Real.sqrt (d : ℝ) * η / (d : ℝ) := div_le_div_of_nonneg_right habs1 hd_posR.le
      _ ≤ δ := h12η
  have hd2 : distToInt (t2 - (a2 : ℝ) / (d : ℝ)) ≤ δ := by
    calc distToInt (t2 - (a2 : ℝ) / (d : ℝ))
        ≤ |(t2 - (a2 : ℝ) / (d : ℝ)) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |((d : ℝ) * t2 - (a2 : ℝ)) / (d : ℝ)| := by
          simp only [Int.cast_zero, sub_zero]; congr 1; field_simp [hd_posR.ne']
      _ = |(d : ℝ) * t2 - (a2 : ℝ)| / (d : ℝ) := by rw [abs_div, abs_of_pos hd_posR]
      _ ≤ 12 * Real.sqrt (d : ℝ) * η / (d : ℝ) := div_le_div_of_nonneg_right habs2 hd_posR.le
      _ ≤ δ := h12η
  exact hminor (mem_majorUnion_of_approx ht10 ht11 ht20 ht21 hd_pos hkQ hd1 hd2)

end ZS3Mitsui
