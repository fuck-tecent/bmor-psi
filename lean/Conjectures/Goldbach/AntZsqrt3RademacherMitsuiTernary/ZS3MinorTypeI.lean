import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Vaughan
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Spacing
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SliceBounds
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Spacing

/-!
# ZS3MinorTypeI: minor-arc parameters and Type I bounds for Z[sqrt 3] (port of QGold5MinorTypeI)

Namespace `ZS3Mitsui`. Reused from the template (field free, namespace `QGold5Mitsui`, brought in
by a selective `open` that does not propagate to other files): `e1`, `distToInt`, `majorUnion`,
`geomCap`, `geomCap_nonneg`, `geomCap_le_inv`. So `majorUnion` and `geomCap` below are
`QGold5Mitsui.majorUnion` and `QGold5Mitsui.geomCap`; `circleQ`, `circleDelta`, `vaughanCutoff`,
`divBox`, `rectBox`, `e2`, `LargeNCond`, `vaughanTypeIa`, `vaughanTypeIb` are the ZS3 ones.

## PUBLIC DECLARATIONS (exact statements). [same] = template statement with `ZS3` for `QGold`.

* [same] `lemma nat_log2_le_two_log {X : ℕ} (hX : 1 ≤ X) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ)`
* [same] `noncomputable def minorT (z : ZS3) : ℕ := ⌊(Real.log (qnorm z : ℝ)) ^ 15⌋₊`
* [same] `noncomputable def minorK (z : ZS3) : ℕ :=
    ⌊Real.sqrt (qnorm z : ℝ) / (circleQ z : ℝ)⌋₊ + 1`
* [same] `structure MinorParams (z : ZS3) : Prop` with the sixteen fields of the template, verbatim:
  `hQ_pos : 1 ≤ circleQ z`, `hT_pos : 1 ≤ minorT z`, `hK_pos : 1 ≤ minorK z`,
  `hU_pos : 1 ≤ vaughanCutoff z`,
  `hQ_lo : (Real.log (qnorm z : ℝ)) ^ 20 / 2 ≤ (circleQ z : ℝ)`,
  `hQ_hi : (circleQ z : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ 20`,
  `hT_lo : (Real.log (qnorm z : ℝ)) ^ 15 / 2 ≤ (minorT z : ℝ)`,
  `hT_hi : (minorT z : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ 15`,
  `hK_inv : 1 / (minorK z : ℝ) ≤ circleDelta z`,
  `hK_hi : (minorK z : ℝ) ≤ 4 * Real.sqrt (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 20`,
  `h4T2K : 4 * minorT z ^ 2 ≤ minorK z`, `hT2K : minorT z ^ 2 ≤ minorK z`,
  `hlogK : Real.log (minorK z : ℝ) + 1 ≤ 2 * Real.log (qnorm z : ℝ)`,
  `hU_lo : (qnorm z : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (vaughanCutoff z : ℝ)`,
  `hU_hi : (vaughanCutoff z : ℝ) ≤ (qnorm z : ℝ) ^ (1 / 3 : ℝ)`,
  `hU2_le : vaughanCutoff z * vaughanCutoff z ≤ qnorm z`
* [same] `lemma build_minorParams {z : ZS3} (hN : LargeNCond (qnorm z)) : MinorParams z`
* [CHANGED: `hd : IsRep d` in place of `hd : IsPrimary d`; the divisor may have either norm sign]
  `lemma divBox_subset_rectBox {z d : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) {A : ℕ} (hA : 1 ≤ A) (hAd : A ≤ qnorm d) :
    divBox z d ⊆ rectBox
      (-((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ))
      ((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ)
      (-((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ))
      ((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ)`
* [same text; `vaughanTypeIa`, `vaughanTypeIb` are the ZS3Vaughan sums over `qRepBall`, that is
  over `IsRep` divisors of either norm sign]
  `lemma typeIa_and_typeIb_minor_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖vaughanTypeIa z t1 t2‖ ≤ (10 ^ 7 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 ∧
    ‖vaughanTypeIb z t1 t2‖ ≤ (10 ^ 7 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4`

The two private lemmas of the template (`typeI_small_term_bound`,
`typeI_dyadic_sum_geomCap_bound`) are ported as private lemmas with `qRepBall` in place of
`qPrimaryBall`. All numerical constants (60, 180, 3 * 10 ^ 6, 10 ^ 6, 9 * 10 ^ 6, 10 ^ 7) are
those of the template.

Proof changes relative to the template: the total positivity of all cofactors is replaced by
`divBox_isTP_or_isMixed` (one sign for the whole cofactor set of a fixed divisor); cofactors are
nonzero by `ne_zero_of_mul_mem_primeBox`; the second frequency is
`3 * t1 * (d.im : ℝ) + t2 * (d.re : ℝ)`; `IsRep.coord_bounds` has the constant 2.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (e1 distToInt majorUnion geomCap geomCap_nonneg geomCap_le_inv)

/-! ### Section 1: Derived parameter inequalities for `LargeNCond (qnorm z)` -/

lemma nat_log2_le_two_log {X : ℕ} (hX : 1 ≤ X) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h2pow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.mp hb).2
      norm_num at hup; linarith
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]

noncomputable def minorT (z : ZS3) : ℕ :=
  ⌊(Real.log (qnorm z : ℝ)) ^ 15⌋₊

noncomputable def minorK (z : ZS3) : ℕ :=
  ⌊Real.sqrt (qnorm z : ℝ) / (circleQ z : ℝ)⌋₊ + 1

structure MinorParams (z : ZS3) : Prop where
  hQ_pos : 1 ≤ circleQ z
  hT_pos : 1 ≤ minorT z
  hK_pos : 1 ≤ minorK z
  hU_pos : 1 ≤ vaughanCutoff z
  hQ_lo : (Real.log (qnorm z : ℝ)) ^ 20 / 2 ≤ (circleQ z : ℝ)
  hQ_hi : (circleQ z : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ 20
  hT_lo : (Real.log (qnorm z : ℝ)) ^ 15 / 2 ≤ (minorT z : ℝ)
  hT_hi : (minorT z : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ 15
  hK_inv : 1 / (minorK z : ℝ) ≤ circleDelta z
  hK_hi : (minorK z : ℝ) ≤ 4 * Real.sqrt (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 20
  h4T2K : 4 * minorT z ^ 2 ≤ minorK z
  hT2K : minorT z ^ 2 ≤ minorK z
  hlogK : Real.log (minorK z : ℝ) + 1 ≤ 2 * Real.log (qnorm z : ℝ)
  hU_lo : (qnorm z : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (vaughanCutoff z : ℝ)
  hU_hi : (vaughanCutoff z : ℝ) ≤ (qnorm z : ℝ) ^ (1 / 3 : ℝ)
  hU2_le : vaughanCutoff z * vaughanCutoff z ≤ qnorm z

lemma build_minorParams {z : ZS3} (hN : LargeNCond (qnorm z)) : MinorParams z := by
  set N : ℕ := qnorm z
  set M : ℝ := Real.sqrt (N : ℝ)
  set L : ℝ := Real.log (N : ℝ)
  have hN1m : 1000000 ≤ N := hN.hN_ge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : 0 < M := Real.sqrt_pos.mpr hNpos
  have hL100 : (100 : ℝ) ≤ L := hN.hL_ge
  have hLpos : 0 < L := by linarith
  have hQ_hi : (circleQ z : ℝ) ≤ L ^ 20 := Nat.floor_le (by positivity)
  have hQ_lo : L ^ 20 / 2 ≤ (circleQ z : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L ^ 20)
    have hbig : (2 : ℝ) ≤ L ^ 20 := by
      have : (100 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL100 20
      linarith [show (2 : ℝ) ≤ (100 : ℝ) ^ 20 by norm_num]
    have : L ^ 20 < (circleQ z : ℝ) + 1 := hlt
    linarith
  have hQ_pos : 1 ≤ circleQ z := by
    have : (1 : ℝ) ≤ (circleQ z : ℝ) := by
      have : (100 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL100 20
      linarith [show (2 : ℝ) ≤ (100 : ℝ) ^ 20 by norm_num]
    exact_mod_cast this
  have hT_hi : (minorT z : ℝ) ≤ L ^ 15 := Nat.floor_le (by positivity)
  have hT_lo : L ^ 15 / 2 ≤ (minorT z : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L ^ 15)
    have hbig : (2 : ℝ) ≤ L ^ 15 := by
      have : (100 : ℝ) ^ 15 ≤ L ^ 15 := pow_le_pow_left₀ (by norm_num) hL100 15
      linarith [show (2 : ℝ) ≤ (100 : ℝ) ^ 15 by norm_num]
    have : L ^ 15 < (minorT z : ℝ) + 1 := hlt
    linarith
  have hT_pos : 1 ≤ minorT z := by
    have : (1 : ℝ) ≤ (minorT z : ℝ) := by
      have : (100 : ℝ) ^ 15 ≤ L ^ 15 := pow_le_pow_left₀ (by norm_num) hL100 15
      linarith [show (2 : ℝ) ≤ (100 : ℝ) ^ 15 by norm_num]
    exact_mod_cast this
  have hQposR : (0 : ℝ) < (circleQ z : ℝ) := by exact_mod_cast hQ_pos
  have hMQ_ge : L ^ 31 ≤ M / (circleQ z : ℝ) := by
    rw [le_div_iff₀ hQposR]
    have h51 : L ^ 51 ≤ M := hN.log_pow_le_sqrt (by omega)
    have hmul : L ^ 31 * (circleQ z : ℝ) ≤ L ^ 31 * L ^ 20 :=
      mul_le_mul_of_nonneg_left hQ_hi (by positivity)
    have hpow : L ^ 31 * L ^ 20 = L ^ 51 := by ring
    linarith
  have hK_pos : 1 ≤ minorK z := by unfold minorK; omega
  have hK_ge_MQ : M / (circleQ z : ℝ) ≤ (minorK z : ℝ) := by
    unfold minorK; push_cast; exact (Nat.lt_floor_add_one (M / (circleQ z : ℝ))).le
  have hK_inv : 1 / (minorK z : ℝ) ≤ circleDelta z := by
    unfold circleDelta
    calc 1 / (minorK z : ℝ) ≤ 1 / (M / (circleQ z : ℝ)) :=
          one_div_le_one_div_of_le (div_pos hMpos hQposR) hK_ge_MQ
      _ = (circleQ z : ℝ) / M := by field_simp [hMpos.ne', hQposR.ne']
  have hK_le_2MQ : (minorK z : ℝ) ≤ 2 * M / (circleQ z : ℝ) := by
    have hfl : (⌊M / (circleQ z : ℝ)⌋₊ : ℝ) ≤ M / (circleQ z : ℝ) := Nat.floor_le (by positivity)
    have h1le : (1 : ℝ) ≤ M / (circleQ z : ℝ) := by
      have : (1 : ℝ) ≤ L ^ 31 := one_le_pow₀ (by linarith)
      linarith
    have : (minorK z : ℝ) = (⌊M / (circleQ z : ℝ)⌋₊ : ℝ) + 1 := by unfold minorK; push_cast; ring
    linarith [show 2 * M / (circleQ z : ℝ) = M / (circleQ z : ℝ) + M / (circleQ z : ℝ) by ring]
  have hK_hi : (minorK z : ℝ) ≤ 4 * M / L ^ 20 := by
    calc (minorK z : ℝ) ≤ 2 * M / (circleQ z : ℝ) := hK_le_2MQ
      _ ≤ 2 * M / (L ^ 20 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo
      _ = 4 * M / L ^ 20 := by field_simp [hLpos.ne']; ring
  have h4T2K : 4 * minorT z ^ 2 ≤ minorK z := by
    have h1 : (4 * (minorT z : ℝ) ^ 2) ≤ (minorK z : ℝ) := by
      have hT2 : (minorT z : ℝ) ^ 2 ≤ L ^ 30 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_hi 2
        have h30 : (L ^ 15) ^ 2 = L ^ 30 := by ring
        linarith
      have h4L : 4 * L ^ 30 ≤ L ^ 31 := by
        have : L ^ 31 = L * L ^ 30 := by ring
        nlinarith [pow_pos hLpos 30]
      linarith
    exact_mod_cast h1
  have hT2K : minorT z ^ 2 ≤ minorK z := by omega
  have hK_le_N : (minorK z : ℝ) ≤ (N : ℝ) := by
    have hMleN : M ≤ (N : ℝ) := by
      have hsq : M ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
    have h4L20 : (4 : ℝ) ≤ L ^ 20 := by
      have : (100 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL100 20
      linarith [show (4 : ℝ) ≤ (100 : ℝ) ^ 20 by norm_num]
    have hdiv : 4 * M / L ^ 20 ≤ M := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlogK : Real.log (minorK z : ℝ) + 1 ≤ 2 * L := by
    have h1 : Real.log (minorK z : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hK_pos) hK_le_N
    linarith
  have hU_hi : (vaughanCutoff z : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hU_ge100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (100 : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) := by
      norm_num; exact_mod_cast hN1m
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have hU_lo : (N : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (vaughanCutoff z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
    have : (N : ℝ) ^ (1 / 3 : ℝ) < (vaughanCutoff z : ℝ) + 1 := hlt
    linarith
  have hU_pos : 1 ≤ vaughanCutoff z := (vaughanCutoff_bounds hN1m).1
  have hU2_le : vaughanCutoff z * vaughanCutoff z ≤ N := by
    have h1 : ((vaughanCutoff z * vaughanCutoff z : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hsq : (vaughanCutoff z : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hU_hi 2
      have h23 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hleN : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) := by
        have := hN.rpow_le_rpow (a := 2 / 3) (b := 1) (by norm_num)
        rwa [Real.rpow_one] at this
      push_cast; nlinarith
    exact_mod_cast h1
  exact ⟨hQ_pos, hT_pos, hK_pos, hU_pos,
    hQ_lo, hQ_hi, hT_lo, hT_hi, hK_inv, hK_hi, h4T2K, hT2K, hlogK, hU_lo, hU_hi, hU2_le⟩

/-! ### Section 2: Type I minor-arc bounds (small moduli and dyadic large moduli) -/

lemma divBox_subset_rectBox {z d : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (hd : IsRep d) {A : ℕ} (hA : 1 ≤ A) (hAd : A ≤ qnorm d) :
    divBox z d ⊆ rectBox
      (-((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ))
      ((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ)
      (-((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ))
      ((⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℤ) := by
  intro y hy
  have hdy : d * y ∈ primeBox z := (mem_divBox hd.ne_zero).mp hy
  obtain ⟨hre, him⟩ := coord_bounds_of_mul_mem_primeBox hz hN hd hdy
  have hsrA : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hA)
  have hsr_le : Real.sqrt (A : ℝ) ≤ Real.sqrt (qnorm d : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hAd)
  have hrat : 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (qnorm d : ℝ) ≤
      3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsrA hsr_le
  set H0 : ℕ := ⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1
  have hH0 : 3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ) ≤ (H0 : ℝ) := by
    dsimp [H0]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hreH : |y.re| ≤ (H0 : ℤ) := by
    have : |(y.re : ℝ)| ≤ (H0 : ℝ) := hre.trans (hrat.trans hH0)
    exact_mod_cast this
  have himH : |y.im| ≤ (H0 : ℤ) := by
    have : |(y.im : ℝ)| ≤ (H0 : ℝ) := him.trans (hrat.trans hH0)
    exact_mod_cast this
  rcases abs_le.mp hreH with ⟨h1, h2⟩
  rcases abs_le.mp himH with ⟨h3, h4⟩
  exact mem_rectBox.mpr ⟨h1, h2, h3, h4⟩

private lemma typeI_small_term_bound {z d : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z))
    (hd : d ∈ qRepBall (circleQ z)) :
    ‖∑ y ∈ divBox z d, e2 t1 t2 (d * y)‖ ≤
      60 * (qnorm z : ℝ) / ((qnorm d : ℝ) * (circleQ z : ℝ)) ∧
    ‖∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖ ≤
      180 * Real.log (qnorm z : ℝ) * (qnorm z : ℝ) / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by
  have mp := build_minorParams hN
  rcases mem_qRepBall.mp hd with ⟨hd_prim, hdQ⟩
  have hN10k : 10000 ≤ qnorm z := by have := hN.hN_ge; omega
  set N : ℝ := (qnorm z : ℝ)
  set M : ℝ := Real.sqrt N
  set L : ℝ := Real.log N
  set D : ℝ := Real.sqrt (qnorm d : ℝ)
  have hd_pos : 1 ≤ qnorm d := (qnorm_pos_iff d).mpr hd_prim.ne_zero
  have hd_posR : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast hd_pos
  have hDpos : 0 < D := Real.sqrt_pos.mpr hd_posR
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < qnorm z)
  have hMpos : 0 < M := Real.sqrt_pos.mpr hNpos
  have hQpos : (0 : ℝ) < (circleQ z : ℝ) := by exact_mod_cast mp.hQ_pos
  have hδpos : 0 < circleDelta z := by unfold circleDelta; exact div_pos hQpos hMpos
  set H0 : ℕ := ⌊3 * M / D⌋₊ + 1
  have hMD_ge : (1 : ℝ) ≤ M / D := by
    rw [one_le_div hDpos]
    have hD_le : D ≤ L ^ 10 := by
      have h1 : (qnorm d : ℝ) ≤ L ^ 20 := (by exact_mod_cast hdQ : (qnorm d : ℝ) ≤ (circleQ z : ℝ)).trans mp.hQ_hi
      have h2 := Real.sqrt_le_sqrt h1
      rw [show L ^ 20 = (L ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h2
      exact h2
    have hL10_le : L ^ 10 ≤ M := hN.log_pow_le_sqrt (by omega)
    linarith
  have hH_le : 2 * (H0 : ℝ) + 1 ≤ 10 * M / D := by
    have hfl : (⌊3 * M / D⌋₊ : ℝ) ≤ 3 * M / D := Nat.floor_le (by positivity)
    have hH0_cast : (H0 : ℝ) = (⌊3 * M / D⌋₊ : ℝ) + 1 := by dsimp [H0]; push_cast; ring
    have : 10 * M / D = 6 * (M / D) + 4 * (M / D) := by ring
    linarith [show 3 * M / D = 3 * (M / D) by ring]
  have hsub := divBox_subset_rectBox hz hN10k hd_prim hd_pos le_rfl
  have hre_conv : ∀ b a1 a3 a2 : ℤ,
      (⟨a1, b⟩ : ZS3) ∈ divBox z d → (⟨a3, b⟩ : ZS3) ∈ divBox z d → a1 ≤ a2 → a2 ≤ a3 →
      (⟨a2, b⟩ : ZS3) ∈ divBox z d := by
    intro b a1 a3 a2 h1 h3 ha1 ha2
    rw [mem_divBox hd_prim.ne_zero] at h1 h3 ⊢
    exact mul_mem_primeBox_re_convex h1 h3 ha1 ha2
  have him_conv : ∀ a b1 b3 b2 : ℤ,
      (⟨a, b1⟩ : ZS3) ∈ divBox z d → (⟨a, b3⟩ : ZS3) ∈ divBox z d → b1 ≤ b2 → b2 ≤ b3 →
      (⟨a, b2⟩ : ZS3) ∈ divBox z d := by
    intro a b1 b3 b2 h1 h3 hb1 hb2
    rw [mem_divBox hd_prim.ne_zero] at h1 h3 ⊢
    exact mul_mem_primeBox_im_convex h1 h3 hb1 hb2
  have hsig_all := divBox_isTP_or_isMixed hz hN10k hd_prim
  have hlog_all : ∀ y ∈ divBox z d, Real.log (qnorm y : ℝ) ≤ L := by
    intro y hy
    have hy0 : y ≠ 0 := ne_zero_of_mul_mem_primeBox hz hN10k ((mem_divBox hd_prim.ne_zero).mp hy)
    have hle : qnorm y ≤ qnorm z := by
      have hdy := qnorm_le_of_mem_primeBox hz hN10k ((mem_divBox hd_prim.ne_zero).mp hy)
      rw [qnorm_mul] at hdy
      have : 1 * qnorm y ≤ qnorm d * qnorm y := Nat.mul_le_mul_right _ hd_pos
      omega
    exact Real.log_le_log (by exact_mod_cast (qnorm_pos_iff y).mpr hy0) (by dsimp [N]; exact_mod_cast hle)
  have hfreq_lb := small_modulus_freq_lower_bound ht10 ht11 ht20 ht21 hminor hd
  have hlb_pos : 0 < D * circleDelta z / 12 := by positivity
  have hcap_bound : ∀ θ : ℝ, D * circleDelta z / 12 < distToInt θ →
      (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) θ ≤
        60 * N / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by
    intro θ hθ
    have hθpos : 0 < distToInt θ := lt_trans hlb_pos hθ
    have hcap : geomCap (2 * (H0 : ℝ) + 1) θ ≤ 6 * M / (D * (circleQ z : ℝ)) := by
      calc geomCap (2 * (H0 : ℝ) + 1) θ
          ≤ 1 / (2 * distToInt θ) := geomCap_le_inv hθpos
        _ ≤ 1 / (2 * (D * circleDelta z / 12)) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 6 * M / (D * (circleQ z : ℝ)) := by
            unfold circleDelta
            field_simp [hDpos.ne', hQpos.ne', hMpos.ne']; ring
    have hD2 : D * D = (qnorm d : ℝ) := Real.mul_self_sqrt hd_posR.le
    have hM2 : M * M = N := Real.mul_self_sqrt hNpos.le
    calc (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) θ
        ≤ (10 * M / D) * (6 * M / (D * (circleQ z : ℝ))) :=
          mul_le_mul hH_le hcap (geomCap_nonneg (by positivity) _) (by positivity)
      _ = 60 * (M * M) / ((D * D) * (circleQ z : ℝ)) := by field_simp [hDpos.ne', hQpos.ne']; ring
      _ = 60 * N / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by rw [hM2, hD2]
  have hLnn : 0 ≤ L := by linarith [hN.hL_ge]
  rcases lt_max_iff.mp hfreq_lb with h1 | h2
  · have hb1 := (norm_sum_e2_mul_of_re_convex hsub hre_conv t1 t2 d).trans (hcap_bound _ h1)
    have hb2 : ‖∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖ ≤
        180 * L * N / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by
      have h0 := norm_sum_log_e2_mul_of_re_convex hLnn hsub hsig_all hlog_all hre_conv t1 t2 d
      have h := mul_le_mul_of_nonneg_left (hcap_bound _ h1) (by positivity : (0 : ℝ) ≤ 3 * L)
      dsimp only [freq1] at h0
      calc ‖∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖
          ≤ 3 * L * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (t1 * (d.re : ℝ) + t2 * (d.im : ℝ)) := h0
        _ = 3 * L * ((2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (t1 * (d.re : ℝ) + t2 * (d.im : ℝ))) := by ring
        _ ≤ 3 * L * (60 * N / ((qnorm d : ℝ) * (circleQ z : ℝ))) := h
        _ = 180 * L * N / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by ring
    exact ⟨hb1, hb2⟩
  · have hb1 := (norm_sum_e2_mul_of_im_convex hsub him_conv t1 t2 d).trans (hcap_bound _ h2)
    have hb2 : ‖∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖ ≤
        180 * L * N / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by
      have h0 := norm_sum_log_e2_mul_of_im_convex hLnn hsub hsig_all hlog_all him_conv t1 t2 d
      have h := mul_le_mul_of_nonneg_left (hcap_bound _ h2) (by positivity : (0 : ℝ) ≤ 3 * L)
      dsimp only [freq2] at h0
      calc ‖∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖
          ≤ 3 * L * (2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (3 * t1 * (d.im : ℝ) + t2 * (d.re : ℝ)) := h0
        _ = 3 * L * ((2 * (H0 : ℝ) + 1) * geomCap (2 * (H0 : ℝ) + 1) (3 * t1 * (d.im : ℝ) + t2 * (d.re : ℝ))) := by ring
        _ ≤ 3 * L * (60 * N / ((qnorm d : ℝ) * (circleQ z : ℝ))) := h
        _ = 180 * L * N / ((qnorm d : ℝ) * (circleQ z : ℝ)) := by ring
    exact ⟨hb1, hb2⟩

/-- Master dyadic Type I bound for `A ≤ qnorm d < 2 * A` with `Q / 2 < A ≤ U * U`. -/
private lemma typeI_dyadic_sum_geomCap_bound {z : ZS3} {t1 t2 : ℝ}
    (_hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z))
    {A : ℕ} (hA_lo : circleQ z / 2 < A) (hA_hi : A ≤ vaughanCutoff z * vaughanCutoff z) :
    let H0 : ℕ := ⌊3 * Real.sqrt (qnorm z : ℝ) / Real.sqrt (A : ℝ)⌋₊ + 1
    3 * Real.log (qnorm z : ℝ) * (2 * (H0 : ℝ) + 1) *
      (∑ d ∈ (qRepBall (vaughanCutoff z * vaughanCutoff z)).filter
          (fun d => A ≤ qnorm d ∧ qnorm d < 2 * A),
        geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 d)) ≤
      (3 * 10 ^ 6 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 5 := by
  have mp := build_minorParams hN
  set N : ℝ := (qnorm z : ℝ)
  set M : ℝ := Real.sqrt N
  set L : ℝ := Real.log N
  set Q := circleQ z
  set T := minorT z
  set K := minorK z
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (by have := hN.hN_ge; omega : 0 < qnorm z)
  have hMpos : 0 < M := Real.sqrt_pos.mpr hNpos
  have hL100 : (100 : ℝ) ≤ L := hN.hL_ge
  have hLpos : 0 < L := by linarith
  have hA_pos : 1 ≤ A := by omega
  have hA_posR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hsrA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_posR
  have hA_ge_L20 : L ^ 20 / 4 ≤ (A : ℝ) := by
    have h1 : (Q : ℝ) / 2 ≤ (A : ℝ) := by
      have hQ1 : Q ≤ 2 * A := by omega
      have hQ1R : (Q : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hQ1
      linarith
    linarith [mp.hQ_lo]
  have hsrA_ge : L ^ 10 / 2 ≤ Real.sqrt (A : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hA_ge_L20
    rw [show L ^ 20 / 4 = (L ^ 10 / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hA_le_N23 : (A : ℝ) ≤ N ^ (2 / 3 : ℝ) := by
    have h1 : (A : ℝ) ≤ (vaughanCutoff z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hA_hi
    have h2 : (vaughanCutoff z : ℝ) ^ 2 ≤ (N ^ (1 / 3 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) mp.hU_hi 2
    have h3 : (N ^ (1 / 3 : ℝ)) ^ 2 = N ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    linarith
  have hsrA_le : Real.sqrt (A : ℝ) ≤ N ^ (1 / 3 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hA_le_N23
    rw [Real.sqrt_eq_rpow (N ^ (2 / 3 : ℝ)), ← Real.rpow_mul hNpos.le] at h1
    norm_num at h1; exact h1
  have hM_div_srA_ge : N ^ (1 / 6 : ℝ) ≤ M / Real.sqrt (A : ℝ) := by
    rw [le_div_iff₀ hsrA_pos]
    have h1 : N ^ (1 / 6 : ℝ) * Real.sqrt (A : ℝ) ≤ N ^ (1 / 6 : ℝ) * N ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hsrA_le (by positivity)
    have h2 : N ^ (1 / 6 : ℝ) * N ^ (1 / 3 : ℝ) = M := by
      dsimp [M]; rw [← Real.rpow_add hNpos, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    linarith
  have hN16_ge : L ^ 40 ≤ N ^ (1 / 6 : ℝ) := hN.log_pow_le_sqrt_rpow (by omega)
  have hH0_le : 2 * ((⌊3 * M / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ 10 * M / Real.sqrt (A : ℝ) := by
    have hfl : (⌊3 * M / Real.sqrt (A : ℝ)⌋₊ : ℝ) ≤ 3 * M / Real.sqrt (A : ℝ) :=
      Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ M / Real.sqrt (A : ℝ) := by
      have : (1 : ℝ) ≤ L ^ 40 := one_le_pow₀ (by linarith)
      linarith
    push_cast; linarith [show 3 * M / Real.sqrt (A : ℝ) = 3 * (M / Real.sqrt (A : ℝ)) by ring,
      show 10 * M / Real.sqrt (A : ℝ) = 10 * (M / Real.sqrt (A : ℝ)) by ring]
  set H0 : ℕ := ⌊3 * M / Real.sqrt (A : ℝ)⌋₊ + 1
  set H : ℝ := 2 * (H0 : ℝ) + 1
  set B : ℕ := ⌊6 * Real.sqrt (A : ℝ)⌋₊ + 1
  set S : ℝ := 2 * (B : ℝ) + 1
  have hS_le : S ≤ 16 * Real.sqrt (A : ℝ) := by
    have hfl : (⌊6 * Real.sqrt (A : ℝ)⌋₊ : ℝ) ≤ 6 * Real.sqrt (A : ℝ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
      have : (2 : ℝ) ≤ L ^ 10 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hL100 10
        linarith [show (2 : ℝ) ≤ (100 : ℝ) ^ 10 by norm_num]
      linarith
    have hBcast : (B : ℝ) = (⌊6 * Real.sqrt (A : ℝ)⌋₊ : ℝ) + 1 := by dsimp [B]; push_cast; ring
    dsimp [S]; linarith
  have hsubB : (qRepBall (vaughanCutoff z * vaughanCutoff z)).filter
      (fun d => A ≤ qnorm d ∧ qnorm d < 2 * A) ⊆ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdB, _, hd2A⟩
    have hd_prim := (mem_qRepBall.mp hdB).1
    obtain ⟨hre, him⟩ := hd_prim.coord_bounds
    have hsr2 : Real.sqrt (qnorm d : ℝ) ≤ Real.sqrt 2 * Real.sqrt (A : ℝ) := by
      have h1 : (qnorm d : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hd2A.le
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul (by norm_num)] at h2
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have h6 : 4 * Real.sqrt (qnorm d : ℝ) ≤ (B : ℝ) := by
      have hfl : 6 * Real.sqrt (A : ℝ) ≤ (B : ℝ) := by
        dsimp [B]; push_cast; exact (Nat.lt_floor_add_one _).le
      nlinarith [Real.sqrt_nonneg (qnorm d : ℝ)]
    have h62 : 2 * Real.sqrt (qnorm d : ℝ) ≤ (B : ℝ) := by
      linarith [Real.sqrt_nonneg (qnorm d : ℝ)]
    have hreB : |d.re| ≤ (B : ℤ) := by exact_mod_cast (hre.trans h62)
    have himB : |d.im| ≤ (B : ℤ) := by exact_mod_cast (him.trans h62)
    rcases abs_le.mp hreB with ⟨h1, h2⟩
    rcases abs_le.mp himB with ⟨h3, h4⟩
    exact mem_rectBox.mpr ⟨h1, h2, h3, h4⟩
  have hbox_sub : ∑ d ∈ (qRepBall (vaughanCutoff z * vaughanCutoff z)).filter
      (fun d => A ≤ qnorm d ∧ qnorm d < 2 * A), geomCap H (freq1 t1 t2 d) ≤
      ∑ w ∈ rectBox (-(B : ℤ)) (B : ℤ) (-(B : ℤ)) (B : ℤ), geomCap H (freq1 t1 t2 w) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubB (fun _ _ _ => geomCap_nonneg (by positivity) _)
  have hbox := minor_arc_box_geomCap_sum ht10 ht11 ht20 ht21 hminor
    mp.hQ_pos mp.hT_pos mp.hK_pos mp.hK_inv mp.h4T2K mp.hT2K (by positivity : 0 ≤ H) B
  set Λ : ℝ := Real.log (K : ℝ) + 1
  have hΛ_le : Λ ≤ 2 * L := mp.hlogK
  have hΛ_nn : 0 ≤ Λ := by
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast mp.hK_pos)
    dsimp [Λ]; linarith
  have hHnn : 0 ≤ H := by positivity
  have hSnn : 0 ≤ S := by positivity
  have hM2 : M * M = N := Real.mul_self_sqrt hNpos.le
  have hSH : S * H ≤ 160 * M := by
    have h1 := mul_le_mul hS_le hH0_le hHnn (by positivity)
    have h2 : (16 * Real.sqrt (A : ℝ)) * (10 * M / Real.sqrt (A : ℝ)) = 160 * M := by
      field_simp [hsrA_pos.ne']; ring
    linarith only [h1, h2]
  have hS2H2 : S ^ 2 * H ^ 2 ≤ 25600 * N := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hSnn hHnn) hSH 2
    have h2 : (160 * M) ^ 2 = 25600 * (M * M) := by ring
    rw [mul_pow, h2, hM2] at h1; exact h1
  have hH2 : H ^ 2 ≤ 100 * N / (A : ℝ) := by
    have h1 := pow_le_pow_left₀ hHnn hH0_le 2
    have h2 : (10 * M / Real.sqrt (A : ℝ)) ^ 2 = 100 * (M * M) / (Real.sqrt (A : ℝ) ^ 2) := by ring
    rw [h2, hM2, Real.sq_sqrt hA_posR.le] at h1; exact h1
  have hSH2 : S * H ^ 2 ≤ 1600 * N / Real.sqrt (A : ℝ) := by
    have h1 := mul_le_mul hSH hH0_le hHnn (by positivity)
    have h2 : 160 * M * (10 * M / Real.sqrt (A : ℝ)) = 1600 * (M * M) / Real.sqrt (A : ℝ) := by ring
    rw [h2, hM2] at h1
    linarith only [h1, show S * H * H = S * H ^ 2 by ring]
  have ht1 : 3 * L * H * (5 * S ^ 2 * H / (T : ℝ)) ≤ 768000 * N / L ^ 5 := by
    have heq : 3 * L * H * (5 * S ^ 2 * H / (T : ℝ)) = 15 * L * (S ^ 2 * H ^ 2) / (T : ℝ) := by ring
    rw [heq]
    calc 15 * L * (S ^ 2 * H ^ 2) / (T : ℝ)
        ≤ 15 * L * (25600 * N) / (L ^ 15 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS2H2 (by positivity)) (by positivity) mp.hT_lo
      _ = 768000 * N / L ^ 14 := by field_simp [hLpos.ne']; ring
      _ ≤ 768000 * N / L ^ 5 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
  have ht2 : 3 * L * H * (2 * S ^ 2 * Λ) ≤ 30720 * N / L ^ 5 := by
    have heq : 3 * L * H * (2 * S ^ 2 * Λ) = 6 * L * Λ * S * (S * H) := by ring
    rw [heq]
    have h1 : 6 * L * Λ * S * (S * H) ≤ 6 * L * (2 * L) * (16 * N ^ (1 / 3 : ℝ)) * (160 * M) := by
      have hS_N : S ≤ 16 * N ^ (1 / 3 : ℝ) := hS_le.trans (by linarith)
      have ha : 6 * L * Λ ≤ 6 * L * (2 * L) := mul_le_mul_of_nonneg_left hΛ_le (by positivity)
      have hb : S * (S * H) ≤ (16 * N ^ (1 / 3 : ℝ)) * (160 * M) :=
        mul_le_mul hS_N hSH (mul_nonneg hSnn hHnn) (by positivity)
      have hc := mul_le_mul ha hb (mul_nonneg hSnn (mul_nonneg hSnn hHnn)) (by positivity)
      linarith only [hc, show 6 * L * Λ * S * (S * H) = (6 * L * Λ) * (S * (S * H)) by ring,
        show 6 * L * (2 * L) * (16 * N ^ (1 / 3 : ℝ)) * (160 * M) =
          (6 * L * (2 * L)) * ((16 * N ^ (1 / 3 : ℝ)) * (160 * M)) by ring]
    have hMN : N ^ (1 / 3 : ℝ) * M = N / N ^ (1 / 6 : ℝ) := by
      rw [eq_div_iff (by positivity : N ^ (1 / 6 : ℝ) ≠ 0)]
      dsimp [M]; rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      norm_num
    have hL7 : L ^ 7 ≤ N ^ (1 / 6 : ℝ) := hN.log_pow_le_sqrt_rpow (by omega)
    have h2 : 6 * L * (2 * L) * (16 * N ^ (1 / 3 : ℝ)) * (160 * M) ≤ 30720 * N / L ^ 5 := by
      have hr : 6 * L * (2 * L) * (16 * N ^ (1 / 3 : ℝ)) * (160 * M) =
          30720 * L ^ 2 * N / N ^ (1 / 6 : ℝ) := by
        rw [show 6 * L * (2 * L) * (16 * N ^ (1 / 3 : ℝ)) * (160 * M) =
          30720 * L ^ 2 * (N ^ (1 / 3 : ℝ) * M) by ring, hMN]; ring
      rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : 30720 * L ^ 2 * N * L ^ 5 = 30720 * N * L ^ 7 := by ring
      rw [hl]; exact mul_le_mul_of_nonneg_left hL7 (by positivity)
    linarith only [h1, h2]
  have ht3 : 3 * L * H * (5 * S * H) ≤ 48000 * N / L ^ 5 := by
    have heq : 3 * L * H * (5 * S * H) = 15 * L * (S * H ^ 2) := by ring
    rw [heq]
    calc 15 * L * (S * H ^ 2)
        ≤ 15 * L * (1600 * N / Real.sqrt (A : ℝ)) := mul_le_mul_of_nonneg_left hSH2 (by positivity)
      _ = 24000 * L * N / Real.sqrt (A : ℝ) := by ring
      _ ≤ 24000 * L * N / (L ^ 10 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsrA_ge
      _ = 48000 * N / L ^ 9 := by field_simp [hLpos.ne']; ring
      _ ≤ 48000 * N / L ^ 5 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
  have ht4 : 3 * L * H * (2 * S * (K : ℝ) * Λ) ≤ 7680 * N / L ^ 5 := by
    have heq : 3 * L * H * (2 * S * (K : ℝ) * Λ) = 6 * L * Λ * (S * H) * (K : ℝ) := by ring
    rw [heq]
    have h1 : 6 * L * Λ * (S * H) * (K : ℝ) ≤
        6 * L * (2 * L) * (160 * M) * (4 * M / L ^ 20) := by
      have ha : 6 * L * Λ * (S * H) ≤ 6 * L * (2 * L) * (160 * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by positivity)) hSH (mul_nonneg hSnn hHnn) (by positivity)
      exact mul_le_mul ha mp.hK_hi (Nat.cast_nonneg _) (by positivity)
    have h2 : 6 * L * (2 * L) * (160 * M) * (4 * M / L ^ 20) = 7680 * N / L ^ 18 := by
      have : 6 * L * (2 * L) * (160 * M) * (4 * M / L ^ 20) = 7680 * (M * M) * L ^ 2 / L ^ 20 := by ring
      rw [this, hM2]; field_simp [hLpos.ne']
    have h3 : 7680 * N / L ^ 18 ≤ 7680 * N / L ^ 5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    linarith only [h1, h2, h3]
  have ht5 : 3 * L * H * (5 * S ^ 2 * H / (Q : ℝ)) ≤ 768000 * N / L ^ 5 := by
    have heq : 3 * L * H * (5 * S ^ 2 * H / (Q : ℝ)) = 15 * L * (S ^ 2 * H ^ 2) / (Q : ℝ) := by ring
    rw [heq]
    calc 15 * L * (S ^ 2 * H ^ 2) / (Q : ℝ)
        ≤ 15 * L * (25600 * N) / (L ^ 20 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS2H2 (by positivity)) (by positivity) mp.hQ_lo
      _ = 768000 * N / L ^ 19 := by field_simp [hLpos.ne']; ring
      _ ≤ 768000 * N / L ^ 5 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
  have ht6 : 3 * L * H * (10 * S * H * (T : ℝ) / (Q : ℝ)) ≤ 192000 * N / L ^ 5 := by
    have heq : 3 * L * H * (10 * S * H * (T : ℝ) / (Q : ℝ)) = 30 * L * (S * H ^ 2) * (T : ℝ) / (Q : ℝ) := by ring
    rw [heq]
    have hnum : 30 * L * (S * H ^ 2) * (T : ℝ) ≤ 30 * L * (1600 * N / Real.sqrt (A : ℝ)) * L ^ 15 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSH2 (by positivity)) mp.hT_hi (Nat.cast_nonneg _) (by positivity)
    have hnum2 : 30 * L * (1600 * N / Real.sqrt (A : ℝ)) * L ^ 15 ≤ 96000 * N * L ^ 6 := by
      have : 30 * L * (1600 * N / Real.sqrt (A : ℝ)) * L ^ 15 = 48000 * N * L ^ 16 / Real.sqrt (A : ℝ) := by ring
      rw [this]
      calc 48000 * N * L ^ 16 / Real.sqrt (A : ℝ)
          ≤ 48000 * N * L ^ 16 / (L ^ 10 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsrA_ge
        _ = 96000 * N * L ^ 6 := by field_simp [hLpos.ne']; ring
    calc 30 * L * (S * H ^ 2) * (T : ℝ) / (Q : ℝ)
        ≤ 96000 * N * L ^ 6 / (L ^ 20 / 2) :=
          div_le_div₀ (by positivity) (hnum.trans hnum2) (by positivity) mp.hQ_lo
      _ = 192000 * N / L ^ 14 := by field_simp [hLpos.ne']; ring
      _ ≤ 192000 * N / L ^ 5 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
  have ht7 : 3 * L * H * (5 * H) ≤ 6000 * N / L ^ 5 := by
    have heq : 3 * L * H * (5 * H) = 15 * L * H ^ 2 := by ring
    rw [heq]
    calc 15 * L * H ^ 2 ≤ 15 * L * (100 * N / (A : ℝ)) := mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = 1500 * L * N / (A : ℝ) := by ring
      _ ≤ 1500 * L * N / (L ^ 20 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hA_ge_L20
      _ = 6000 * N / L ^ 19 := by field_simp [hLpos.ne']; ring
      _ ≤ 6000 * N / L ^ 5 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
  have ht8 : 3 * L * H * (4 * S * (T : ℝ) * Λ) ≤ 3840 * N / L ^ 5 := by
    have heq : 3 * L * H * (4 * S * (T : ℝ) * Λ) = 12 * L * Λ * (S * H) * (T : ℝ) := by ring
    rw [heq]
    have h1 : 12 * L * Λ * (S * H) * (T : ℝ) ≤ 12 * L * (2 * L) * (160 * M) * L ^ 15 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by positivity)) hSH
        (mul_nonneg hSnn hHnn) (by positivity)) mp.hT_hi (Nat.cast_nonneg _) (by positivity)
    have hL22 : L ^ 22 ≤ M := hN.log_pow_le_sqrt (by omega)
    have h2 : 12 * L * (2 * L) * (160 * M) * L ^ 15 ≤ 3840 * N / L ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      have hl : 12 * L * (2 * L) * (160 * M) * L ^ 15 * L ^ 5 = 3840 * M * L ^ 22 := by ring
      have hr : 3840 * N = 3840 * M * M := by rw [← hM2]; ring
      rw [hl, hr]; exact mul_le_mul_of_nonneg_left hL22 (by positivity)
    linarith only [h1, h2]
  have ht9 : 3 * L * H * (2 * (T : ℝ) ^ 2 * Λ) ≤ 120 * N / L ^ 5 := by
    have heq : 3 * L * H * (2 * (T : ℝ) ^ 2 * Λ) = 6 * L * Λ * H * (T : ℝ) ^ 2 := by ring
    rw [heq]
    have hH_M : H ≤ 10 * M := by
      have h1 : 10 * M / Real.sqrt (A : ℝ) ≤ 10 * M := by
        rw [div_le_iff₀ hsrA_pos]
        have hsr1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
          have : (2 : ℝ) ≤ L ^ 10 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hL100 10
            linarith only [this, show (2 : ℝ) ≤ (100 : ℝ) ^ 10 by norm_num]
          linarith only [hsrA_ge, this]
        exact le_mul_of_one_le_right (by positivity) hsr1
      exact hH0_le.trans h1
    have hT2 : (T : ℝ) ^ 2 ≤ L ^ 30 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg T) mp.hT_hi 2
      have h30 : (L ^ 15) ^ 2 = L ^ 30 := by ring
      linarith only [h, h30]
    have h1 : 6 * L * Λ * H * (T : ℝ) ^ 2 ≤ 6 * L * (2 * L) * (10 * M) * L ^ 30 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by positivity)) hH_M hHnn (by positivity))
        hT2 (by positivity) (by positivity)
    have hL37 : L ^ 37 ≤ M := hN.log_pow_le_sqrt (by omega)
    have h2 : 6 * L * (2 * L) * (10 * M) * L ^ 30 ≤ 120 * N / L ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      have hl : 6 * L * (2 * L) * (10 * M) * L ^ 30 * L ^ 5 = 120 * M * L ^ 37 := by ring
      have hr : 120 * N = 120 * M * M := by rw [← hM2]; ring
      rw [hl, hr]; exact mul_le_mul_of_nonneg_left hL37 (by positivity)
    linarith only [h1, h2]
  have hcomb : 3 * L * H *
      (5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
       5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
       4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ) ≤ (3 * 10 ^ 6 : ℝ) * N / L ^ 5 := by
    have hsum_eq : 768000 * N / L ^ 5 + 30720 * N / L ^ 5 + 48000 * N / L ^ 5 + 7680 * N / L ^ 5 +
        768000 * N / L ^ 5 + 192000 * N / L ^ 5 + 6000 * N / L ^ 5 + 3840 * N / L ^ 5 +
        120 * N / L ^ 5 ≤ (3 * 10 ^ 6 : ℝ) * N / L ^ 5 := by
      have h1 : (1824360 : ℝ) ≤ (3 * 10 ^ 6 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ N / L ^ 5)
      linarith only [hmul,
        show 768000 * N / L ^ 5 + 30720 * N / L ^ 5 + 48000 * N / L ^ 5 +
          7680 * N / L ^ 5 + 768000 * N / L ^ 5 + 192000 * N / L ^ 5 + 6000 * N / L ^ 5 +
          3840 * N / L ^ 5 + 120 * N / L ^ 5 = 1824360 * (N / L ^ 5) by ring,
        show (3 * 10 ^ 6 : ℝ) * N / L ^ 5 = (3 * 10 ^ 6 : ℝ) * (N / L ^ 5) by ring]
    have hdist : 3 * L * H *
        (5 * S ^ 2 * H / (T : ℝ) + 2 * S ^ 2 * Λ + 5 * S * H + 2 * S * (K : ℝ) * Λ +
         5 * S ^ 2 * H / (Q : ℝ) + 10 * S * H * (T : ℝ) / (Q : ℝ) + 5 * H +
         4 * S * (T : ℝ) * Λ + 2 * (T : ℝ) ^ 2 * Λ) =
        3 * L * H * (5 * S ^ 2 * H / (T : ℝ)) + 3 * L * H * (2 * S ^ 2 * Λ) +
        3 * L * H * (5 * S * H) + 3 * L * H * (2 * S * (K : ℝ) * Λ) +
        3 * L * H * (5 * S ^ 2 * H / (Q : ℝ)) + 3 * L * H * (10 * S * H * (T : ℝ) / (Q : ℝ)) +
        3 * L * H * (5 * H) + 3 * L * H * (4 * S * (T : ℝ) * Λ) +
        3 * L * H * (2 * (T : ℝ) ^ 2 * Λ) := by ring
    linarith only [hdist, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, hsum_eq]
  have hmul := mul_le_mul_of_nonneg_left (hbox_sub.trans hbox) (by positivity : 0 ≤ 3 * L * H)
  exact hmul.trans hcomb

lemma typeIa_and_typeIb_minor_bound {z : ZS3} {t1 t2 : ℝ}
    (hz : IsPrimary z) (hN : LargeNCond (qnorm z))
    (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1) (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1)
    (hminor : (t1, t2) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖vaughanTypeIa z t1 t2‖ ≤ (10 ^ 7 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 ∧
    ‖vaughanTypeIb z t1 t2‖ ≤ (10 ^ 7 : ℝ) * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ 4 := by
  have mp := build_minorParams hN
  have hN10k : 10000 ≤ qnorm z := by have := hN.hN_ge; omega
  set N : ℝ := (qnorm z : ℝ)
  set L : ℝ := Real.log N
  set Q := circleQ z
  set U := vaughanCutoff z
  have hL100 : (100 : ℝ) ≤ L := hN.hL_ge
  have hLpos : 0 < L := by linarith
  have hQpos : 1 ≤ Q := mp.hQ_pos
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hsmall_sum : ∑ d ∈ qRepBall Q,
      180 * L * N / ((qnorm d : ℝ) * (Q : ℝ)) ≤ (10 ^ 6 : ℝ) * N / L ^ 4 := by
    have hpull : ∑ d ∈ qRepBall Q, 180 * L * N / ((qnorm d : ℝ) * (Q : ℝ)) =
        (180 * L * N / (Q : ℝ)) * ∑ d ∈ qRepBall Q, (1 : ℝ) / (qnorm d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hpull]
    have hharm := sum_inv_qnorm_qRepBall Q
    have hmaxQ : max (Q : ℝ) 1 = (Q : ℝ) := max_eq_left (by exact_mod_cast hQpos)
    rw [hmaxQ] at hharm
    have hlogQ : Real.log (Q : ℝ) + 1 ≤ L := by
      have hQleN : (Q : ℝ) ≤ N ^ (1 / 6 : ℝ) :=
        mp.hQ_hi.trans (hN.log_pow_le_sqrt_rpow (by omega))
      have hlog1 : Real.log (Q : ℝ) ≤ (1 / 6 : ℝ) * L := by
        have h := Real.log_le_log hQposR hQleN
        rwa [Real.log_rpow (by dsimp [N]; exact_mod_cast (by omega : 0 < qnorm z))] at h
      linarith
    have h1 : (180 * L * N / (Q : ℝ)) * (∑ d ∈ qRepBall Q, (1 : ℝ) / (qnorm d : ℝ)) ≤
        (180 * L * N / (L ^ 20 / 2)) * (2000 * L) := by
      have ha : 180 * L * N / (Q : ℝ) ≤ 180 * L * N / (L ^ 20 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) mp.hQ_lo
      have hb : ∑ d ∈ qRepBall Q, (1 : ℝ) / (qnorm d : ℝ) ≤ 2000 * L := by linarith
      exact mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have h2 : (180 * L * N / (L ^ 20 / 2)) * (2000 * L) = 720000 * N / L ^ 18 := by
      field_simp [hLpos.ne']; ring
    have h3 : 720000 * N / L ^ 18 ≤ (10 ^ 6 : ℝ) * N / L ^ 4 := by
      have h14 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 720000 * N) (by positivity)
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : 4 ≤ 18))
      have hNnn : 0 ≤ N := by positivity
      have h4 : 720000 * N / L ^ 4 ≤ (10 ^ 6 : ℝ) * N / L ^ 4 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith only [h14, h4]
    linarith only [h1, h2, h3]
  set J_min : ℕ := Nat.log 2 Q
  set J_max : ℕ := Nat.log 2 (U * U)
  have hdyadic_cover : (qRepBall (U * U)).filter (fun d => Q < qnorm d) ⊆
      (Finset.Icc J_min J_max).biUnion (fun j =>
        (qRepBall (U * U)).filter (fun d => 2 ^ j ≤ qnorm d ∧ qnorm d < 2 * 2 ^ j)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdB, hdQ⟩
    rcases mem_qRepBall.mp hdB with ⟨_, hdU2⟩
    set j := Nat.log 2 (qnorm d)
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.log_mono_right hdQ.le, Nat.log_mono_right hdU2⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hdB, Nat.pow_log_le_self 2 (by omega), ?_⟩
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (qnorm d)
    rw [pow_succ'] at this; exact this
  have hcard_J : ((Finset.Icc J_min J_max).card : ℝ) ≤ 3 * L := by
    have h1 : (Finset.Icc J_min J_max).card ≤ J_max + 1 := by rw [Nat.card_Icc]; omega
    have h2 : J_max ≤ Nat.log 2 (qnorm z) := Nat.log_mono_right mp.hU2_le
    have h3 : (Nat.log 2 (qnorm z) : ℝ) ≤ 2 * L := nat_log2_le_two_log (by omega)
    have h4 : ((Finset.Icc J_min J_max).card : ℝ) ≤ (Nat.log 2 (qnorm z) : ℝ) + 1 := by
      exact_mod_cast (h1.trans (Nat.add_le_add_right h2 1))
    linarith
  have hlarge_generic : ∀ (S_ball : Finset ZS3) (f : ZS3 → ℂ),
      S_ball ⊆ qRepBall (U * U) →
      (∀ (A : ℕ), Q / 2 < A → A ≤ U * U →
        ∀ d ∈ S_ball, A ≤ qnorm d → qnorm d < 2 * A →
          ‖f d‖ ≤ 3 * L * (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) *
            geomCap (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) (freq1 t1 t2 d)) →
      (∑ d ∈ S_ball.filter (fun d => Q < qnorm d), ‖f d‖) ≤ (9 * 10 ^ 6 : ℝ) * N / L ^ 4 := by
    intro S_ball f hsubS hf_bd
    have hcov : S_ball.filter (fun d => Q < qnorm d) ⊆
        (Finset.Icc J_min J_max).biUnion (fun j =>
          (qRepBall (U * U)).filter (fun d => 2 ^ j ≤ qnorm d ∧ qnorm d < 2 * 2 ^ j)) :=
      (Finset.filter_subset_filter _ hsubS).trans hdyadic_cover
    have hnn_ite : ∀ d : ZS3, (0 : ℝ) ≤ if d ∈ S_ball then ‖f d‖ else 0 := fun d => by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hbi : ∀ (I : Finset ℕ) (g : ℕ → Finset ZS3),
        ∑ d ∈ I.biUnion g, (if d ∈ S_ball then ‖f d‖ else 0) ≤
        ∑ j ∈ I, ∑ d ∈ g j, (if d ∈ S_ball then ‖f d‖ else 0) := by
      intro I g
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : ∑ d ∈ g a ∪ s.biUnion g, (if d ∈ S_ball then ‖f d‖ else 0) =
            (∑ d ∈ g a, (if d ∈ S_ball then ‖f d‖ else 0)) +
            (∑ d ∈ (s.biUnion g) \ g a, (if d ∈ S_ball then ‖f d‖ else 0)) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
        rw [hu]
        have hsdiff := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset : (s.biUnion g) \ g a ⊆ s.biUnion g) (fun d _ _ => hnn_ite d)
        linarith
    have hstep1 : ∑ d ∈ S_ball.filter (fun d => Q < qnorm d), ‖f d‖ =
        ∑ d ∈ S_ball.filter (fun d => Q < qnorm d), (if d ∈ S_ball then ‖f d‖ else 0) :=
      Finset.sum_congr rfl fun d hd => by simp [(Finset.mem_filter.mp hd).1]
    rw [hstep1]
    calc ∑ d ∈ S_ball.filter (fun d => Q < qnorm d), (if d ∈ S_ball then ‖f d‖ else 0)
        ≤ ∑ d ∈ (Finset.Icc J_min J_max).biUnion (fun j =>
            (qRepBall (U * U)).filter (fun d => 2 ^ j ≤ qnorm d ∧ qnorm d < 2 * 2 ^ j)),
            (if d ∈ S_ball then ‖f d‖ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun d _ _ => hnn_ite d)
      _ ≤ ∑ j ∈ Finset.Icc J_min J_max,
            ∑ d ∈ (qRepBall (U * U)).filter (fun d => 2 ^ j ≤ qnorm d ∧ qnorm d < 2 * 2 ^ j),
              (if d ∈ S_ball then ‖f d‖ else 0) := hbi _ _
      _ ≤ ∑ _j ∈ Finset.Icc J_min J_max, ((3 * 10 ^ 6 : ℝ) * N / L ^ 5) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          have hA_lo : Q / 2 < 2 ^ j := by
            have h1 : Q < 2 ^ (J_min + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q
            have h2 : 2 ^ J_min ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
            rw [pow_succ'] at h1; omega
          have hA_hi : 2 ^ j ≤ U * U := by
            have h1 : 2 ^ j ≤ 2 ^ J_max := Nat.pow_le_pow_right (by decide) hj2
            have hU2_ne : U * U ≠ 0 := by have := mp.hU_pos; positivity
            have h2 : 2 ^ J_max ≤ U * U := Nat.pow_log_le_self 2 hU2_ne
            exact h1.trans h2
          set H0 : ℕ := ⌊3 * Real.sqrt N / Real.sqrt ((2 ^ j : ℕ) : ℝ)⌋₊ + 1
          have hterm : ∑ d ∈ (qRepBall (U * U)).filter (fun d => 2 ^ j ≤ qnorm d ∧ qnorm d < 2 * 2 ^ j),
              (if d ∈ S_ball then ‖f d‖ else 0) ≤
              3 * L * (2 * (H0 : ℝ) + 1) *
                ∑ d ∈ (qRepBall (U * U)).filter (fun d => 2 ^ j ≤ qnorm d ∧ qnorm d < 2 * 2 ^ j),
                  geomCap (2 * (H0 : ℝ) + 1) (freq1 t1 t2 d) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_filter.mp hd with ⟨_, hlo, hhi⟩
            split_ifs with hdS
            · exact hf_bd (2 ^ j) hA_lo hA_hi d hdS hlo hhi
            · exact mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
          exact hterm.trans (typeI_dyadic_sum_geomCap_bound hz hN ht10 ht11 ht20 ht21 hminor hA_lo hA_hi)
      _ = ((Finset.Icc J_min J_max).card : ℝ) * ((3 * 10 ^ 6 : ℝ) * N / L ^ 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * L) * ((3 * 10 ^ 6 : ℝ) * N / L ^ 5) :=
          mul_le_mul_of_nonneg_right hcard_J (by positivity)
      _ = (9 * 10 ^ 6 : ℝ) * N / L ^ 4 := by field_simp [hLpos.ne']; ring
  constructor
  · -- Type I_a
    unfold vaughanTypeIa
    have hsplit := Finset.sum_filter_add_sum_filter_not (qRepBall U) (fun d => qnorm d ≤ Q)
      (fun d => (qMu d : ℂ) * ∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y))
    rw [← hsplit]
    have hnot : (qRepBall U).filter (fun d => ¬ qnorm d ≤ Q) =
        (qRepBall U).filter (fun d => Q < qnorm d) := by ext d; simp [not_le]
    rw [hnot]
    have hsm : ‖∑ d ∈ (qRepBall U).filter (fun d => qnorm d ≤ Q),
        (qMu d : ℂ) * ∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖ ≤
        (10 ^ 6 : ℝ) * N / L ^ 4 := by
      calc _ ≤ ∑ d ∈ (qRepBall U).filter (fun d => qnorm d ≤ Q),
              ‖(qMu d : ℂ) * ∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ (qRepBall U).filter (fun d => qnorm d ≤ Q),
              180 * L * N / ((qnorm d : ℝ) * (Q : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_filter.mp hd with ⟨hdU, hdQ⟩
            have hdBallQ : d ∈ qRepBall Q :=
              mem_qRepBall.mpr ⟨(mem_qRepBall.mp hdU).1, hdQ⟩
            rw [norm_mul, Complex.norm_intCast]
            have hmu : |(qMu d : ℝ)| ≤ 1 := by exact_mod_cast qMu_abs_le_one d
            have h2 := (typeI_small_term_bound hz hN ht10 ht11 ht20 ht21 hminor hdBallQ).2
            nlinarith [norm_nonneg (∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y))]
        _ ≤ ∑ d ∈ qRepBall Q, 180 * L * N / ((qnorm d : ℝ) * (Q : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd => mem_qRepBall.mpr ⟨(mem_qRepBall.mp (Finset.mem_filter.mp hd).1).1,
                (Finset.mem_filter.mp hd).2⟩) (fun _ _ _ => by positivity)
        _ ≤ (10 ^ 6 : ℝ) * N / L ^ 4 := hsmall_sum
    have hlg : ‖∑ d ∈ (qRepBall U).filter (fun d => Q < qnorm d),
        (qMu d : ℂ) * ∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y)‖ ≤
        (9 * 10 ^ 6 : ℝ) * N / L ^ 4 := by
      refine (norm_sum_le _ _).trans (hlarge_generic (qRepBall U) _ ?_ ?_)
      · intro d hd; rcases mem_qRepBall.mp hd with ⟨hp, hle⟩
        exact mem_qRepBall.mpr ⟨hp, hle.trans (Nat.le_mul_self U)⟩
      · intro A hAlo _ d hdU hlo _
        have hd_prim := (mem_qRepBall.mp hdU).1
        rw [norm_mul, Complex.norm_intCast]
        have hmu : |(qMu d : ℝ)| ≤ 1 := by exact_mod_cast qMu_abs_le_one d
        have hsub := divBox_subset_rectBox hz hN10k hd_prim (by omega : 1 ≤ A) hlo
        have hre_conv : ∀ b a1 a3 a2 : ℤ,
            (⟨a1, b⟩ : ZS3) ∈ divBox z d → (⟨a3, b⟩ : ZS3) ∈ divBox z d → a1 ≤ a2 → a2 ≤ a3 →
            (⟨a2, b⟩ : ZS3) ∈ divBox z d := fun b a1 a3 a2 h1 h3 ha1 ha2 => by
          rw [mem_divBox hd_prim.ne_zero] at h1 h3 ⊢; exact mul_mem_primeBox_re_convex h1 h3 ha1 ha2
        have hsig_all := divBox_isTP_or_isMixed hz hN10k hd_prim
        have hlog_all : ∀ y ∈ divBox z d, Real.log (qnorm y : ℝ) ≤ L := fun y hy => by
          have hy0 : y ≠ 0 :=
            ne_zero_of_mul_mem_primeBox hz hN10k ((mem_divBox hd_prim.ne_zero).mp hy)
          have hle : qnorm y ≤ qnorm z := by
            have hdy := qnorm_le_of_mem_primeBox hz hN10k ((mem_divBox hd_prim.ne_zero).mp hy)
            rw [qnorm_mul] at hdy
            have := (qnorm_pos_iff d).mpr hd_prim.ne_zero; nlinarith
          exact Real.log_le_log (by exact_mod_cast (qnorm_pos_iff y).mpr hy0)
            (by dsimp [N]; exact_mod_cast hle)
        have hbd := norm_sum_log_e2_mul_of_re_convex (by positivity) hsub hsig_all hlog_all hre_conv t1 t2 d
        nlinarith [norm_nonneg (∑ y ∈ divBox z d, (Real.log (qnorm y : ℝ) : ℂ) * e2 t1 t2 (d * y))]
    calc ‖(∑ d ∈ (qRepBall U).filter (fun d => qnorm d ≤ Q), _) +
          (∑ d ∈ (qRepBall U).filter (fun d => Q < qnorm d), _)‖
        ≤ ‖∑ d ∈ (qRepBall U).filter (fun d => qnorm d ≤ Q), _‖ +
          ‖∑ d ∈ (qRepBall U).filter (fun d => Q < qnorm d), _‖ := norm_add_le _ _
      _ ≤ (10 ^ 6 : ℝ) * N / L ^ 4 + (9 * 10 ^ 6 : ℝ) * N / L ^ 4 := add_le_add hsm hlg
      _ = (10 ^ 7 : ℝ) * N / L ^ 4 := by ring
  · -- Type I_b
    unfold vaughanTypeIb
    have hsplit := Finset.sum_filter_add_sum_filter_not (qRepBall (U * U)) (fun k => qnorm k ≤ Q)
      (fun k => (vaughanCoeffB U U k : ℂ) * ∑ y ∈ divBox z k, e2 t1 t2 (k * y))
    rw [← hsplit]
    have hnot : (qRepBall (U * U)).filter (fun k => ¬ qnorm k ≤ Q) =
        (qRepBall (U * U)).filter (fun k => Q < qnorm k) := by ext k; simp [not_le]
    rw [hnot]
    have hsm : ‖∑ k ∈ (qRepBall (U * U)).filter (fun k => qnorm k ≤ Q),
        (vaughanCoeffB U U k : ℂ) * ∑ y ∈ divBox z k, e2 t1 t2 (k * y)‖ ≤
        (10 ^ 6 : ℝ) * N / L ^ 4 := by
      calc _ ≤ ∑ k ∈ (qRepBall (U * U)).filter (fun k => qnorm k ≤ Q),
              ‖(vaughanCoeffB U U k : ℂ) * ∑ y ∈ divBox z k, e2 t1 t2 (k * y)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ (qRepBall (U * U)).filter (fun k => qnorm k ≤ Q),
              180 * L * N / ((qnorm k : ℝ) * (Q : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rcases Finset.mem_filter.mp hk with ⟨hkU2, hkQ⟩
            have hk_prim := (mem_qRepBall.mp hkU2).1
            have hkBallQ : k ∈ qRepBall Q := mem_qRepBall.mpr ⟨hk_prim, hkQ⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hck : |vaughanCoeffB U U k| ≤ L :=
              (abs_vaughanCoeffB_le hk_prim.ne_zero).trans
                (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff k).mpr hk_prim.ne_zero)
                  (by dsimp [N]; exact_mod_cast (mem_qRepBall.mp hkU2).2.trans mp.hU2_le))
            have h1 := (typeI_small_term_bound hz hN ht10 ht11 ht20 ht21 hminor hkBallQ).1
            have hprod := mul_le_mul hck h1 (norm_nonneg _) hLpos.le
            have hle3 : L * (60 * N / ((qnorm k : ℝ) * (Q : ℝ))) ≤
                180 * L * N / ((qnorm k : ℝ) * (Q : ℝ)) := by
              have : 0 ≤ L * N / ((qnorm k : ℝ) * (Q : ℝ)) := by positivity
              linarith only [this,
                show L * (60 * N / ((qnorm k : ℝ) * (Q : ℝ))) = 60 * (L * N / ((qnorm k : ℝ) * (Q : ℝ))) by ring,
                show 180 * L * N / ((qnorm k : ℝ) * (Q : ℝ)) = 180 * (L * N / ((qnorm k : ℝ) * (Q : ℝ))) by ring]
            exact hprod.trans hle3
        _ ≤ ∑ k ∈ qRepBall Q, 180 * L * N / ((qnorm k : ℝ) * (Q : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => mem_qRepBall.mpr ⟨(mem_qRepBall.mp (Finset.mem_filter.mp hk).1).1,
                (Finset.mem_filter.mp hk).2⟩) (fun _ _ _ => by positivity)
        _ ≤ (10 ^ 6 : ℝ) * N / L ^ 4 := hsmall_sum
    have hlg : ‖∑ k ∈ (qRepBall (U * U)).filter (fun k => Q < qnorm k),
        (vaughanCoeffB U U k : ℂ) * ∑ y ∈ divBox z k, e2 t1 t2 (k * y)‖ ≤
        (9 * 10 ^ 6 : ℝ) * N / L ^ 4 := by
      refine (norm_sum_le _ _).trans (hlarge_generic (qRepBall (U * U)) _ Finset.Subset.rfl ?_)
      intro A hAlo _ k hkU2 hlo _
      have hk_prim := (mem_qRepBall.mp hkU2).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hck : |vaughanCoeffB U U k| ≤ L :=
        (abs_vaughanCoeffB_le hk_prim.ne_zero).trans
          (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff k).mpr hk_prim.ne_zero)
            (by dsimp [N]; exact_mod_cast (mem_qRepBall.mp hkU2).2.trans mp.hU2_le))
      have hsub := divBox_subset_rectBox hz hN10k hk_prim (by omega : 1 ≤ A) hlo
      have hre_conv : ∀ b a1 a3 a2 : ℤ,
          (⟨a1, b⟩ : ZS3) ∈ divBox z k → (⟨a3, b⟩ : ZS3) ∈ divBox z k → a1 ≤ a2 → a2 ≤ a3 →
          (⟨a2, b⟩ : ZS3) ∈ divBox z k := fun b a1 a3 a2 h1 h3 ha1 ha2 => by
        rw [mem_divBox hk_prim.ne_zero] at h1 h3 ⊢; exact mul_mem_primeBox_re_convex h1 h3 ha1 ha2
      have hbd := norm_sum_e2_mul_of_re_convex hsub hre_conv t1 t2 k
      have hprod := mul_le_mul hck hbd (norm_nonneg _) hLpos.le
      have h3 : L * ((2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) *
          geomCap (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) (freq1 t1 t2 k)) ≤
          3 * L * (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) *
            geomCap (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) (freq1 t1 t2 k) := by
        have hnn : 0 ≤ L * (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) *
            geomCap (2 * ((⌊3 * Real.sqrt N / Real.sqrt (A : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1) (freq1 t1 t2 k) :=
          mul_nonneg (by positivity) (geomCap_nonneg (by positivity) _)
        linarith
      exact hprod.trans h3
    calc ‖(∑ k ∈ (qRepBall (U * U)).filter (fun k => qnorm k ≤ Q), _) +
          (∑ k ∈ (qRepBall (U * U)).filter (fun k => Q < qnorm k), _)‖
        ≤ ‖∑ k ∈ (qRepBall (U * U)).filter (fun k => qnorm k ≤ Q), _‖ +
          ‖∑ k ∈ (qRepBall (U * U)).filter (fun k => Q < qnorm k), _‖ := norm_add_le _ _
      _ ≤ (10 ^ 6 : ℝ) * N / L ^ 4 + (9 * 10 ^ 6 : ℝ) * N / L ^ 4 := add_le_add hsm hlg
      _ = (10 ^ 7 : ℝ) * N / L ^ 4 := by ring


end ZS3Mitsui
