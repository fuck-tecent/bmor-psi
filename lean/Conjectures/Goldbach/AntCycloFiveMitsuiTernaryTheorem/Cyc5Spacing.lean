import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared

/-!
# 1D Dirichlet Approximation, Minor-Arc Dichotomy, and Vinogradov Spacing

Provides:
* Basic metric and arithmetic properties of `distToInt`
* 1D geometric series bound `min_geoBound` and `min_norm_sum_e1_Icc_le`
* 1D Dirichlet approximation theorem `min_dirichlet_1d`
* 4D-to-1D minor-arc dichotomy `min_minor_arc_dichotomy`
* 1D Vinogradov spacing bound `min_vinogradov_spacing`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Properties of `distToInt` -/

lemma min_distToInt_zero : distToInt 0 = 0 := by
  simp [distToInt]

lemma min_distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) :
    distToInt x ≤ |x - (n : ℝ)| := by
  unfold distToInt
  by_contra hlt
  push_neg at hlt
  have hhalf : distToInt x ≤ 1 / 2 := distToInt_le_half x
  unfold distToInt at hhalf
  have hlt_half : |x - (n : ℝ)| < 1 / 2 := hlt.trans_le hhalf
  have hdiff : |(round x : ℝ) - (n : ℝ)| < 1 := by
    calc |(round x : ℝ) - (n : ℝ)|
        = |(x - (n : ℝ)) - (x - (round x : ℝ))| := by ring_nf
      _ ≤ |x - (n : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  have hiz : |round x - n| < 1 := by exact_mod_cast hdiff
  have heq : round x = n := by
    have ⟨h1, h2⟩ := abs_lt.mp hiz
    omega
  rw [heq] at hlt
  exact lt_irrefl _ hlt

lemma min_distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using min_distToInt_le_abs_sub_int x 0

lemma min_distToInt_add_int (x : ℝ) (n : ℤ) : distToInt (x + (n : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (n : ℝ))
        ≤ |(x + (n : ℝ)) - ((round x + n : ℤ) : ℝ)| := min_distToInt_le_abs_sub_int _ _
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToInt x := rfl
  · calc distToInt x
        ≤ |x - ((round (x + (n : ℝ)) - n : ℤ) : ℝ)| := min_distToInt_le_abs_sub_int _ _
      _ = |(x + (n : ℝ)) - (round (x + (n : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToInt (x + (n : ℝ)) := rfl

lemma min_distToInt_sub_int (x : ℝ) (n : ℤ) : distToInt (x - (n : ℝ)) = distToInt x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, min_distToInt_add_int]

lemma min_distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x)
        ≤ |(-x) - ((-round x : ℤ) : ℝ)| := min_distToInt_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToInt x := by rw [abs_neg]; rfl
  · calc distToInt x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := min_distToInt_le_abs_sub_int _ _
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToInt (-x) := by rw [abs_neg]; rfl

lemma min_distToInt_add_le (x y : ℝ) :
    distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc distToInt (x + y)
      ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := min_distToInt_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = distToInt x + distToInt y := rfl

lemma min_distToInt_sub_le (x y : ℝ) :
    distToInt (x - y) ≤ distToInt x + distToInt y := by
  rw [sub_eq_add_neg]
  exact (min_distToInt_add_le x (-y)).trans_eq (by rw [min_distToInt_neg])

lemma min_distToInt_add_ge (x y : ℝ) :
    distToInt x - distToInt y ≤ distToInt (x + y) := by
  have h := min_distToInt_sub_le (x + y) y
  rw [add_sub_cancel_right] at h
  linarith

lemma min_distToInt_int_mul_le (n : ℤ) (x : ℝ) :
    distToInt ((n : ℝ) * x) ≤ |(n : ℝ)| * distToInt x := by
  calc distToInt ((n : ℝ) * x)
      ≤ |(n : ℝ) * x - ((n * round x : ℤ) : ℝ)| := min_distToInt_le_abs_sub_int _ _
    _ = |(n : ℝ) * (x - (round x : ℝ))| := by push_cast; ring_nf
    _ = |(n : ℝ)| * distToInt x := abs_mul _ _

lemma min_distToInt_nat_mul_le (n : ℕ) (x : ℝ) :
    distToInt ((n : ℝ) * x) ≤ (n : ℝ) * distToInt x := by
  have h := min_distToInt_int_mul_le (n : ℤ) x
  simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h

lemma min_continuous_distToInt : Continuous distToInt := by
  have hlip : LipschitzWith 1 distToInt := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have h1 : distToInt x - distToInt y ≤ |x - y| := by
      have := min_distToInt_add_le y (x - y)
      rw [add_sub_cancel] at this
      linarith [min_distToInt_le_abs (x - y)]
    have h2 : distToInt y - distToInt x ≤ |x - y| := by
      have := min_distToInt_add_le x (y - x)
      rw [add_sub_cancel] at this
      rw [← abs_neg (x - y), neg_sub]
      linarith [min_distToInt_le_abs (y - x)]
    exact abs_le.mpr ⟨by linarith, h1⟩
  exact hlip.continuous

lemma min_distToInt_rat_ge {a q : ℕ} (hq : 1 ≤ q) (hnd : ¬ q ∣ a) :
    (1 : ℝ) / (q : ℝ) ≤ distToInt ((a : ℝ) / (q : ℝ)) := by
  unfold distToInt
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hne : (a : ℤ) - (q : ℤ) * round ((a : ℝ) / (q : ℝ)) ≠ 0 := by
    intro h0
    have hd : (q : ℤ) ∣ (a : ℤ) := ⟨round ((a : ℝ) / (q : ℝ)), by omega⟩
    exact hnd (Int.ofNat_dvd.mp hd)
  have hge1 : (1 : ℝ) ≤ |((a : ℤ) - (q : ℤ) * round ((a : ℝ) / (q : ℝ)) : ℝ)| := by
    have hz : 1 ≤ |(a : ℤ) - (q : ℤ) * round ((a : ℝ) / (q : ℝ))| :=
      Int.one_le_abs hne
    exact_mod_cast hz
  rw [div_le_iff₀ hqpos]
  calc (1 : ℝ) ≤ |((a : ℤ) - (q : ℤ) * round ((a : ℝ) / (q : ℝ)) : ℝ)| := hge1
    _ = |((a : ℝ) / (q : ℝ) - (round ((a : ℝ) / (q : ℝ)) : ℝ)) * (q : ℝ)| := by
        congr 1; push_cast; field_simp
    _ = |(a : ℝ) / (q : ℝ) - (round ((a : ℝ) / (q : ℝ)) : ℝ)| * (q : ℝ) := by
        rw [abs_mul, abs_of_pos hqpos]

lemma min_distToInt_div_eq {s q : ℕ} (hs : s < q) :
    distToInt ((s : ℝ) / (q : ℝ)) = ((min s (q - s) : ℕ) : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases hle : 2 * s ≤ q
  · have hmin : min s (q - s) = s := Nat.min_eq_left (by omega)
    rw [hmin]
    apply le_antisymm
    · calc distToInt ((s : ℝ) / (q : ℝ))
          ≤ |(s : ℝ) / (q : ℝ)| := min_distToInt_le_abs _
        _ = (s : ℝ) / (q : ℝ) := abs_of_nonneg (by positivity)
    · unfold distToInt
      set m := round ((s : ℝ) / (q : ℝ))
      have hm01 : m = 0 ∨ m = 1 := by
        have hsq : 0 ≤ (s : ℝ) / (q : ℝ) ∧ (s : ℝ) / (q : ℝ) ≤ 1 / 2 :=
          ⟨by positivity, by
            rw [div_le_div_iff₀ hqpos (by norm_num)]
            have hleR : (2 : ℝ) * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
            linarith⟩
        have h1 : (0 : ℤ) ≤ m := by
          have : (-1 : ℝ) / 2 < (s : ℝ) / (q : ℝ) := by linarith
          have h := abs_sub_round ((s : ℝ) / (q : ℝ))
          have hmgt : (-1 : ℝ) < (m : ℝ) := by linarith [(abs_le.mp h).2]
          have : (-1 : ℤ) < m := by exact_mod_cast hmgt
          omega
        have h2 : m ≤ 1 := by
          have h := abs_sub_round ((s : ℝ) / (q : ℝ))
          have hmlt : (m : ℝ) ≤ 1 := by linarith [(abs_le.mp h).1]
          exact_mod_cast hmlt
        omega
      rcases hm01 with hm0 | hm1
      · rw [hm0, Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
      · rw [hm1, Int.cast_one]
        have hle1 : (s : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hs.le)
        rw [abs_of_nonpos (by linarith)]
        have hsq2 : 2 * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
        rw [div_le_iff₀ hqpos] at hle1 ⊢
        have hdiv : ((s : ℝ) / (q : ℝ)) * (q : ℝ) = (s : ℝ) := div_mul_cancel₀ _ hqpos.ne'
        nlinarith
  · have hmin : min s (q - s) = q - s := Nat.min_eq_right (by omega)
    rw [hmin]
    have hshift : (s : ℝ) / (q : ℝ) = 1 - ((q - s : ℕ) : ℝ) / (q : ℝ) := by
      have hcast : ((q - s : ℕ) : ℝ) = (q : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
      rw [hcast]; field_simp; ring
    have hlt2 : 2 * (q - s) ≤ q := by omega
    rw [hshift, sub_eq_add_neg, add_comm, ← Int.cast_one, min_distToInt_add_int, min_distToInt_neg]
    have hnonneg : 0 ≤ ((q - s : ℕ) : ℝ) / (q : ℝ) := by positivity
    apply le_antisymm
    · exact (min_distToInt_le_abs _).trans_eq (abs_of_nonneg hnonneg)
    · unfold distToInt
      set m := round (((q - s : ℕ) : ℝ) / (q : ℝ))
      have hle_half : ((q - s : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hqpos (by norm_num)]
        have : 2 * ((q - s : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlt2
        linarith
      have hm01 : m = 0 ∨ m = 1 := by
        have h := abs_sub_round (((q - s : ℕ) : ℝ) / (q : ℝ))
        have h1R : (-1 : ℝ) < (m : ℝ) := by linarith [(abs_le.mp h).2]
        have h2R : (m : ℝ) ≤ 1 := by linarith [(abs_le.mp h).1]
        have h1 : (-1 : ℤ) < m := by exact_mod_cast h1R
        have h2 : m ≤ 1 := by exact_mod_cast h2R
        omega
      rcases hm01 with hm0 | hm1
      · rw [hm0, Int.cast_zero, sub_zero, abs_of_nonneg hnonneg]
      · rw [hm1, Int.cast_one, abs_of_nonpos (by linarith)]
        linarith

/-! ### Section 2: 1D Geometric Series Bound -/

/-- Safe exponential-sum bound `min(H, 1 / (2 ‖u‖))` without division-by-zero pathology. -/
noncomputable def min_geoBound (H : ℝ) (u : ℝ) : ℝ :=
  if distToInt u = 0 then H else min H (1 / (2 * distToInt u))

lemma min_geoBound_nonneg {H : ℝ} (hH : 0 ≤ H) (u : ℝ) : 0 ≤ min_geoBound H u := by
  unfold min_geoBound
  split_ifs with h
  · exact hH
  · exact le_min hH (by positivity [distToInt_nonneg u])

lemma min_geoBound_le_left (H u : ℝ) : min_geoBound H u ≤ H := by
  unfold min_geoBound
  split_ifs
  · exact le_refl H
  · exact min_le_left _ _

lemma min_geoBound_le_inv {H u : ℝ} (hu : distToInt u ≠ 0) :
    min_geoBound H u ≤ 1 / (2 * distToInt u) := by
  unfold min_geoBound
  rw [if_neg hu]
  exact min_le_right _ _

lemma min_geoBound_le_of_dist_ge {H u d : ℝ} (hd : 0 < d) (hdu : d ≤ distToInt u) :
    min_geoBound H u ≤ 1 / (2 * d) := by
  have hu0 : distToInt u ≠ 0 := (hd.trans_le hdu).ne'
  exact (min_geoBound_le_inv hu0).trans (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma min_geoBound_mono {H1 H2 : ℝ} (hH : H1 ≤ H2) (u : ℝ) :
    min_geoBound H1 u ≤ min_geoBound H2 u := by
  unfold min_geoBound
  split_ifs
  · exact hH
  · exact min_le_min_right _ hH

lemma min_norm_e1_sub_one_ge (u : ℝ) :
    4 * distToInt u ≤ ‖e1 u - 1‖ := by
  let δ := u - (round u : ℝ)
  have hδ_eq : |δ| = distToInt u := rfl
  have hδ_le : |δ| ≤ 1 / 2 := distToInt_le_half u
  have he1_eq : e1 u = e1 δ := by
    have : u = δ + (round u : ℝ) := by simp [δ]
    rw [this, e1_add_int]
  rw [he1_eq]
  have hfact : e1 δ - 1 = e1 (δ / 2) * (e1 (δ / 2) - e1 (-(δ / 2))) := by
    rw [mul_sub, ← e1_add, ← e1_add]
    have h1 : δ / 2 + δ / 2 = δ := by ring
    have h2 : δ / 2 + -(δ / 2) = 0 := by ring
    rw [h1, h2, e1_zero]
  have hsin : e1 (δ / 2) - e1 (-(δ / 2)) = 2 * Complex.I * ((Real.sin (Real.pi * δ) : ℝ) : ℂ) := by
    unfold e1
    have h1 : ((2 * Real.pi * (δ / 2) : ℝ) : ℂ) * Complex.I = (Real.pi * δ : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((2 * Real.pi * -(δ / 2) : ℝ) : ℂ) * Complex.I = (-(Real.pi * δ : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp only [Complex.ofReal_sin, Complex.ofReal_mul]
    ring
  rw [hfact, norm_mul, norm_e1, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_abs : |Real.sin (Real.pi * δ)| = |Real.sin (Real.pi * distToInt u)| := by
    rw [← hδ_eq]
    by_cases hδ0 : 0 ≤ δ
    · rw [abs_of_nonneg hδ0]
    · rw [abs_of_neg (not_le.mp hδ0), mul_neg, Real.sin_neg, abs_neg]
  rw [hsin_abs]
  have hx_nonneg : 0 ≤ Real.pi * distToInt u := mul_nonneg Real.pi_pos.le (distToInt_nonneg u)
  have hx_le : Real.pi * distToInt u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, distToInt_le_half u]
  have hsin_ge : (2 / Real.pi) * (Real.pi * distToInt u) ≤ Real.sin (Real.pi * distToInt u) :=
    Real.mul_le_sin hx_nonneg hx_le
  have hcancel : (2 / Real.pi) * (Real.pi * distToInt u) = 2 * distToInt u := by
    field_simp [Real.pi_ne_zero]
  rw [hcancel] at hsin_ge
  have habs_ge : 2 * distToInt u ≤ |Real.sin (Real.pi * distToInt u)| :=
    hsin_ge.trans (le_abs_self _)
  linarith

/-- Standard 1D geometric series exponential sum bound over an integer interval `Icc L R`. -/
theorem min_norm_sum_e1_Icc_le (L R : ℤ) (u : ℝ) :
    ‖∑ k ∈ Finset.Icc L R, e1 ((k : ℝ) * u)‖ ≤
      min_geoBound ((Finset.Icc L R).card : ℝ) u := by
  have htriv : ‖∑ k ∈ Finset.Icc L R, e1 ((k : ℝ) * u)‖ ≤ ((Finset.Icc L R).card : ℝ) := by
    calc ‖∑ k ∈ Finset.Icc L R, e1 ((k : ℝ) * u)‖
        ≤ ∑ k ∈ Finset.Icc L R, ‖e1 ((k : ℝ) * u)‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.Icc L R, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e1 _
      _ = ((Finset.Icc L R).card : ℝ) := by simp
  unfold min_geoBound
  split_ifs with hu0
  · exact htriv
  · refine le_min htriv ?_
    by_cases hLR : R < L
    · have hemp : Finset.Icc L R = ∅ := Finset.Icc_eq_empty (not_le.mpr hLR)
      rw [hemp, Finset.sum_empty, norm_zero]
      exact div_nonneg zero_le_one (by linarith [distToInt_nonneg u])
    · push_neg at hLR
      let n : ℕ := (R + 1 - L).toNat
      have hn : (n : ℤ) = R + 1 - L := Int.toNat_of_nonneg (by omega)
      have hshift : ∑ k ∈ Finset.Icc L R, e1 ((k : ℝ) * u) =
          e1 ((L : ℝ) * u) * ∑ j ∈ Finset.range n, (e1 u) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij'
          (fun k _ => (k - L).toNat)
          (fun j _ => L + (j : ℤ))
          ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro j _; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hpow : ∀ m : ℕ, (e1 u) ^ m = e1 ((m : ℝ) * u) := by
            intro m
            induction m with
            | zero => simp [e1_zero]
            | succ m ih =>
              rw [pow_succ, ih, ← e1_add]
              congr 1; push_cast; ring
          rw [hpow, ← e1_add]
          congr 1
          have hsub : (((k - L).toNat : ℕ) : ℝ) = (k : ℝ) - (L : ℝ) := by
            have : ((k - L).toNat : ℤ) = k - L := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [hsub]; ring
      rw [hshift, norm_mul, norm_e1, one_mul]
      have hgeom := geom_sum_mul (e1 u) n
      have hnorm_prod : ‖∑ j ∈ Finset.range n, (e1 u) ^ j‖ * ‖e1 u - 1‖ ≤ 2 := by
        rw [← norm_mul, hgeom]
        calc ‖(e1 u) ^ n - 1‖ ≤ ‖(e1 u) ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖e1 u‖ ^ n + 1 := by rw [norm_pow, norm_one]
          _ = 2 := by rw [norm_e1, one_pow]; norm_num
      have hdpos : 0 < distToInt u := lt_of_le_of_ne (distToInt_nonneg u) (Ne.symm hu0)
      have hden : 4 * distToInt u ≤ ‖e1 u - 1‖ := min_norm_e1_sub_one_ge u
      have hden_pos : 0 < ‖e1 u - 1‖ := lt_of_lt_of_le (by positivity) hden
      rw [le_div_iff₀ (by positivity : 0 < 2 * distToInt u)]
      nlinarith [norm_nonneg (∑ j ∈ Finset.range n, (e1 u) ^ j)]

/-! ### Section 3: 1D Dirichlet Approximation and Minor-Arc Dichotomy -/

/-- 1D Dirichlet's approximation theorem via pigeonhole. -/
theorem min_dirichlet_1d (θ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ a q : ℕ, a < q ∧ 1 ≤ q ∧ q ≤ T ∧ Nat.gcd a q = 1 ∧
      distToInt (θ - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) * (T : ℝ)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let f : ℕ → ℕ := fun k => ⌊(T : ℝ) * Int.fract ((k : ℝ) * θ)⌋₊
  have hmaps : Set.MapsTo f (Finset.range (T + 1)) (Finset.range T) := by
    intro k _
    rw [Finset.mem_coe, Finset.mem_range]
    have hfr : Int.fract ((k : ℝ) * θ) < 1 := Int.fract_lt_one _
    have hlt : (T : ℝ) * Int.fract ((k : ℝ) * θ) < (T : ℝ) := by nlinarith
    exact (Nat.floor_lt (mul_nonneg hTpos.le (Int.fract_nonneg _))).mpr hlt
  have hcard : (Finset.range T).card < (Finset.range (T + 1)).card := by simp
  obtain ⟨k1, hk1, k2, hk2, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hk1 hk2
  have hpair : ∃ u v : ℕ, u < v ∧ v ≤ T ∧ f u = f v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, by omega, hfeq⟩
    · exact ⟨k2, k1, h, by omega, hfeq.symm⟩
  obtain ⟨u, v, huv, hvT, hfeq'⟩ := hpair
  let q0 : ℕ := v - u
  have hq0_ge : 1 ≤ q0 := by omega
  have hq0_le : q0 ≤ T := by omega
  let a0 : ℤ := ⌊(v : ℝ) * θ⌋ - ⌊(u : ℝ) * θ⌋
  have hdiff_lt : |(q0 : ℝ) * θ - (a0 : ℝ)| < 1 / (T : ℝ) := by
    have hident : (q0 : ℝ) * θ - (a0 : ℝ) =
        Int.fract ((v : ℝ) * θ) - Int.fract ((u : ℝ) * θ) := by
      simp only [q0, a0, Int.fract]
      have hcast : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub huv.le
      rw [hcast]; push_cast; ring
    rw [hident]
    have h1 := Nat.floor_le (mul_nonneg hTpos.le (Int.fract_nonneg ((u : ℝ) * θ)))
    have h2 := Nat.lt_floor_add_one ((T : ℝ) * Int.fract ((u : ℝ) * θ))
    have h3 := Nat.floor_le (mul_nonneg hTpos.le (Int.fract_nonneg ((v : ℝ) * θ)))
    have h4 := Nat.lt_floor_add_one ((T : ℝ) * Int.fract ((v : ℝ) * θ))
    have hfeqR : (f u : ℝ) = (f v : ℝ) := by exact_mod_cast hfeq'
    have hmul_lt : (T : ℝ) * |Int.fract ((v : ℝ) * θ) - Int.fract ((u : ℝ) * θ)| < 1 := by
      rw [← abs_of_pos hTpos, ← abs_mul, abs_lt]
      constructor <;> simp only [f] at hfeqR <;> nlinarith
    rw [lt_div_iff₀ hTpos, mul_comm]; exact hmul_lt
  let g : ℕ := Int.gcd a0 (q0 : ℤ)
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0
    have := Int.gcd_eq_zero_iff.mp h0
    have : q0 = 0 := by exact_mod_cast this.2
    omega)
  have hg_dvd_q0 : g ∣ q0 := by
    have h := Int.gcd_dvd_right a0 (q0 : ℤ)
    exact Int.ofNat_dvd.mp h
  have hg_dvd_a0 : (g : ℤ) ∣ a0 := Int.gcd_dvd_left a0 (q0 : ℤ)
  let q : ℕ := q0 / g
  let a1 : ℤ := a0 / (g : ℤ)
  have hq_ge : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q0) hg_pos
  have hq_le : q ≤ T := (Nat.div_le_self q0 g).trans hq0_le
  have hgcd1 : Int.gcd a1 (q : ℤ) = 1 := by
    have hmul_a : (g : ℤ) * a1 = a0 := Int.mul_ediv_cancel' hg_dvd_a0
    have hmul_q : (g : ℤ) * (q : ℤ) = (q0 : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_q0
    have hgcd_mul : Int.gcd ((g : ℤ) * a1) ((g : ℤ) * (q : ℤ)) = g * Int.gcd a1 (q : ℤ) := by
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    rw [hmul_a, hmul_q] at hgcd_mul
    change g = g * Int.gcd a1 (q : ℤ) at hgcd_mul
    nlinarith
  let a : ℕ := (a1 % (q : ℤ)).toNat
  have ha_mod_nonneg : 0 ≤ a1 % (q : ℤ) := Int.emod_nonneg a1 (by omega)
  have ha_mod_lt : a1 % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a1 (by omega)
  have ha_lt : a < q := by omega
  have ha_cast : (a : ℤ) = a1 % (q : ℤ) := Int.toNat_of_nonneg ha_mod_nonneg
  have hgcd_nat : Nat.gcd a q = 1 := by
    have h1 : Int.gcd (a1 % (q : ℤ)) (q : ℤ) = Int.gcd a1 (q : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod a1 (q : ℤ)
      apply Nat.dvd_antisymm
      · set d := Int.gcd (a1 % (q : ℤ)) (q : ℤ)
        refine Nat.dvd_gcd ?_ (Int.ofNat_dvd.mp (Int.gcd_dvd_right (a1 % (q : ℤ)) (q : ℤ)))
        have hd1 : (d : ℤ) ∣ a1 % (q : ℤ) := Int.gcd_dvd_left _ _
        have hd2 : (d : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right _ _
        have hd3 : (d : ℤ) ∣ a1 := by
          rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hd2 _) hd1
        exact Int.natCast_dvd.mp hd3
      · set d := Int.gcd a1 (q : ℤ)
        refine Nat.dvd_gcd ?_ (Int.ofNat_dvd.mp (Int.gcd_dvd_right a1 (q : ℤ)))
        have hd1 : (d : ℤ) ∣ a1 := Int.gcd_dvd_left _ _
        have hd2 : (d : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right _ _
        have hd3 : (d : ℤ) ∣ a1 % (q : ℤ) := by
          have : a1 % (q : ℤ) = a1 - (q : ℤ) * (a1 / (q : ℤ)) := by linarith
          rw [this]; exact dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
        exact Int.natCast_dvd.mp hd3
    rw [← ha_cast] at h1
    simpa [Int.gcd] using h1.trans hgcd1
  refine ⟨a, q, ha_lt, hq_ge, hq_le, hgcd_nat, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hq0_eq : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q0).symm
  have ha0_eq : (a0 : ℝ) = (g : ℝ) * (a1 : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_a0).symm
  have happrox : |θ - (a1 : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (T : ℝ)) := by
    have h1 : |(q : ℝ) * θ - (a1 : ℝ)| < 1 / (T : ℝ) := by
      have hmul : (g : ℝ) * |(q : ℝ) * θ - (a1 : ℝ)| = |(q0 : ℝ) * θ - (a0 : ℝ)| := by
        rw [← abs_of_pos hgpos, ← abs_mul, hq0_eq, ha0_eq]; ring_nf
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      nlinarith [abs_nonneg ((q : ℝ) * θ - (a1 : ℝ))]
    have heq : |θ - (a1 : ℝ) / (q : ℝ)| = |(q : ℝ) * θ - (a1 : ℝ)| / (q : ℝ) := by
      have hdiv_abs : |(q : ℝ) * θ - (a1 : ℝ)| / (q : ℝ) = |((q : ℝ) * θ - (a1 : ℝ)) / (q : ℝ)| := by
        rw [abs_div, abs_of_pos hqpos]
      rw [hdiv_abs]
      congr 1; field_simp
    rw [heq, div_le_iff₀ hqpos]
    calc |(q : ℝ) * θ - (a1 : ℝ)| ≤ 1 / (T : ℝ) := h1.le
      _ = 1 / ((q : ℝ) * (T : ℝ)) * (q : ℝ) := by field_simp
  have hshift : (a1 : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ) = ((a1 / (q : ℤ) : ℤ) : ℝ) := by
    have hdiv : (a1 : ℤ) = (q : ℤ) * (a1 / (q : ℤ)) + a1 % (q : ℤ) := (Int.mul_ediv_add_emod a1 q).symm
    have hdivR : (a1 : ℝ) = (q : ℝ) * ((a1 / (q : ℤ) : ℤ) : ℝ) + (a : ℝ) := by
      rw [← ha_cast] at hdiv; exact_mod_cast hdiv
    rw [hdivR]; field_simp; ring
  have hdist_eq : distToInt (θ - (a : ℝ) / (q : ℝ)) = distToInt (θ - (a1 : ℝ) / (q : ℝ)) := by
    have heq : θ - (a : ℝ) / (q : ℝ) = (θ - (a1 : ℝ) / (q : ℝ)) + ((a1 / (q : ℤ) : ℤ) : ℝ) := by
      linarith [hshift]
    rw [heq, min_distToInt_add_int]
  rw [hdist_eq]
  exact (min_distToInt_le_abs _).trans happrox

/-- Select the `j`-th coordinate of a 4-tuple `(t0, t1, t2, t3)`. -/
def min_coord4 (j : Fin 4) (t0 t1 t2 t3 : ℝ) : ℝ :=
  match j with
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3

/-- 1D denominator cutoff `Q1 = ⌊(log N)^30⌋₊`. -/
noncomputable def min_Q1 (z : Cyc5) : ℕ :=
  ⌊(Real.log (cyc5Norm z : ℝ)) ^ 30⌋₊

/-- 1D Dirichlet upper cutoff `T = ⌊N^(1/4) / Q1⌋₊`. -/
noncomputable def min_T (z : Cyc5) : ℕ :=
  ⌊(cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ)⌋₊

lemma min_Q1_pow_four_le_circleQ (z : Cyc5) :
    (min_Q1 z) ^ 4 ≤ circleQ z := by
  unfold min_Q1 circleQ
  refine Nat.le_floor ?_
  have hlog : 0 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 30 := by
    have : (30 : ℕ) = 2 * 15 := rfl
    rw [this, pow_mul]
    exact pow_nonneg (sq_nonneg _) 15
  have hfl : ((⌊(Real.log (cyc5Norm z : ℝ)) ^ 30⌋₊ : ℕ) : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 30 :=
    Nat.floor_le hlog
  calc (((⌊(Real.log (cyc5Norm z : ℝ)) ^ 30⌋₊ ^ 4 : ℕ) : ℝ))
      = ((⌊(Real.log (cyc5Norm z : ℝ)) ^ 30⌋₊ : ℕ) : ℝ) ^ 4 := by push_cast; rfl
    _ ≤ ((Real.log (cyc5Norm z : ℝ)) ^ 30) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 4
    _ = (Real.log (cyc5Norm z : ℝ)) ^ 120 := by rw [← pow_mul]

/-- 4D-to-1D Minor-Arc Dichotomy: every point outside `majorUnion (circleQ z) (circleDelta z)`
has at least one coordinate `t_j` admitting a reduced 1D Dirichlet approximation `a/q`
with `Q1 < q ≤ T` and `distToInt (t_j - a/q) ≤ 1 / (q * T)`. -/
theorem min_minor_arc_dichotomy {z : Cyc5}
    (hQ1 : 2 ≤ min_Q1 z)
    (hN_Q1 : 2 * (min_Q1 z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ))
    {t0 t1 t2 t3 : ℝ}
    (hmin : (t0, t1, t2, t3) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ∃ (j : Fin 4) (a q : ℕ), a < q ∧ min_Q1 z < q ∧ q ≤ min_T z ∧ Nat.gcd a q = 1 ∧
      distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
        1 / ((q : ℝ) * (min_T z : ℝ)) := by
  have hQ1pos : (0 : ℝ) < (min_Q1 z : ℝ) := by exact_mod_cast (by omega : 0 < min_Q1 z)
  have hT_ge1 : 1 ≤ min_T z := by
    unfold min_T
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hQ1pos]; linarith
  have hT_ge_half : (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (2 * (min_Q1 z : ℝ)) ≤ (min_T z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ))
    have hge2 : (2 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) := by
      rw [le_div_iff₀ hQ1pos]; linarith
    change (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) < (min_T z : ℝ) + 1 at hlt
    have hfl1 : (1 : ℝ) ≤ (min_T z : ℝ) := by exact_mod_cast hT_ge1
    have hdiv2 : (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (2 * (min_Q1 z : ℝ)) =
        ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ)) / 2 := by ring
    rw [hdiv2]; linarith
  obtain ⟨a0, q0, ha0, hq0_1, hq0_T, hg0, hd0⟩ := min_dirichlet_1d t0 hT_ge1
  obtain ⟨a1, q1, ha1, hq1_1, hq1_T, hg1, hd1⟩ := min_dirichlet_1d t1 hT_ge1
  obtain ⟨a2, q2, ha2, hq2_1, hq2_T, hg2, hd2⟩ := min_dirichlet_1d t2 hT_ge1
  obtain ⟨a3, q3, ha3, hq3_1, hq3_T, hg3, hd3⟩ := min_dirichlet_1d t3 hT_ge1
  by_cases h0 : min_Q1 z < q0
  · exact ⟨0, a0, q0, ha0, h0, hq0_T, hg0, hd0⟩
  by_cases h1 : min_Q1 z < q1
  · exact ⟨1, a1, q1, ha1, h1, hq1_T, hg1, hd1⟩
  by_cases h2 : min_Q1 z < q2
  · exact ⟨2, a2, q2, ha2, h2, hq2_T, hg2, hd2⟩
  by_cases h3 : min_Q1 z < q3
  · exact ⟨3, a3, q3, ha3, h3, hq3_T, hg3, hd3⟩
  -- Contradiction: all four q_i ≤ Q1 places (t0, t1, t2, t3) ∈ majorUnion!
  exfalso
  push_neg at h0 h1 h2 h3
  let Q := Nat.lcm (Nat.lcm (Nat.lcm q0 q1) q2) q3
  have hq0_Q : q0 ∣ Q := (Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have hq1_Q : q1 ∣ Q := (Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have hq2_Q : q2 ∣ Q := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hq3_Q : q3 ∣ Q := Nat.dvd_lcm_right _ _
  have hQ_pos : 1 ≤ Q := by
    have h01 : 0 < Nat.lcm q0 q1 := Nat.lcm_pos (by omega) (by omega)
    have h012 : 0 < Nat.lcm (Nat.lcm q0 q1) q2 := Nat.lcm_pos h01 (by omega)
    exact Nat.lcm_pos h012 (by omega)
  have hQ_le_prod : Q ≤ q0 * q1 * q2 * q3 := by
    have hlcm_le : ∀ x y : ℕ, 0 < x → 0 < y → Nat.lcm x y ≤ x * y := fun x y hx hy =>
      Nat.le_of_dvd (Nat.mul_pos hx hy) (Nat.lcm_dvd (dvd_mul_right x y) (dvd_mul_left y x))
    have h01 : Nat.lcm q0 q1 ≤ q0 * q1 := hlcm_le q0 q1 (by omega) (by omega)
    have h01_pos : 0 < Nat.lcm q0 q1 := Nat.lcm_pos (by omega) (by omega)
    have h012 : Nat.lcm (Nat.lcm q0 q1) q2 ≤ q0 * q1 * q2 :=
      (hlcm_le _ q2 h01_pos (by omega)).trans (Nat.mul_le_mul_right q2 h01)
    have h012_pos : 0 < Nat.lcm (Nat.lcm q0 q1) q2 := Nat.lcm_pos h01_pos (by omega)
    exact (hlcm_le _ q3 h012_pos (by omega)).trans (Nat.mul_le_mul_right q3 h012)
  have hQ_le_cQ : Q ≤ circleQ z := by
    have hprod : q0 * q1 * q2 * q3 ≤ (min_Q1 z) ^ 4 := by
      have : (min_Q1 z) ^ 4 = min_Q1 z * min_Q1 z * min_Q1 z * min_Q1 z := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
    exact hQ_le_prod.trans (hprod.trans (min_Q1_pow_four_le_circleQ z))
  let b0 := a0 * (Q / q0)
  let b1 := a1 * (Q / q1)
  let b2 := a2 * (Q / q2)
  let b3 := a3 * (Q / q3)
  let g := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd b0 b1) b2) b3) Q
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h => by
    have hQ0 := (Nat.gcd_eq_zero_iff.mp h).2; omega)
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_right _ _
  have hg_dvd_b3 : g ∣ b3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hg_dvd_b2 : g ∣ b2 := ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
  have hg_dvd_b1 : g ∣ b1 := (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
  have hg_dvd_b0 : g ∣ b0 := (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
  let q' := Q / g
  let c0 := b0 / g
  let c1 := b1 / g
  let c2 := b2 / g
  let c3 := b3 / g
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_Q) hg_pos
  have hq'_le : q' ≤ circleQ z := (Nat.div_le_self Q g).trans hQ_le_cQ
  have hrat : ∀ (ai qi bi ci : ℕ), 1 ≤ qi → qi ∣ Q → bi = ai * (Q / qi) → g ∣ bi → ci = bi / g →
      (ci : ℝ) / (q' : ℝ) = (ai : ℝ) / (qi : ℝ) := by
    intro ai qi bi ci hqi1 hqiQ hbi hgb hci
    have h1 : (g : ℝ) * (ci : ℝ) = (bi : ℝ) := by exact_mod_cast hci ▸ Nat.mul_div_cancel' hgb
    have h2 : (g : ℝ) * (q' : ℝ) = (Q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_Q
    have h3 : (qi : ℝ) * ((Q / qi : ℕ) : ℝ) = (Q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hqiQ
    have h4 : (bi : ℝ) = (ai : ℝ) * ((Q / qi : ℕ) : ℝ) := by exact_mod_cast hbi
    have hg0' : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hq'0 : (q' : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
    have hqi0 : (qi : ℝ) ≠ 0 := by exact_mod_cast (by omega : qi ≠ 0)
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
    rw [div_eq_div_iff hq'0 hqi0]
    have hmul : (g : ℝ) * ((ci : ℝ) * (qi : ℝ)) = (g : ℝ) * ((ai : ℝ) * (q' : ℝ)) := by
      calc (g : ℝ) * ((ci : ℝ) * (qi : ℝ)) = ((g : ℝ) * (ci : ℝ)) * (qi : ℝ) := by ring
        _ = (bi : ℝ) * (qi : ℝ) := by rw [h1]
        _ = (ai : ℝ) * ((qi : ℝ) * ((Q / qi : ℕ) : ℝ)) := by rw [h4]; ring
        _ = (ai : ℝ) * (Q : ℝ) := by rw [h3]
        _ = (g : ℝ) * ((ai : ℝ) * (q' : ℝ)) := by rw [← h2]; ring
    exact mul_left_cancel₀ hg0' hmul
  have hlt : ∀ (ai qi bi ci : ℕ), ai < qi → 1 ≤ qi → qi ∣ Q → bi = ai * (Q / qi) → g ∣ bi → ci = bi / g →
      ci < q' := by
    intro ai qi bi ci hai hqi1 hqiQ hbi hgb hci
    have h1 : bi < Q := by
      rw [hbi]
      have hpos : 0 < Q / qi := Nat.div_pos (Nat.le_of_dvd (by omega) hqiQ) (by omega)
      calc ai * (Q / qi) < qi * (Q / qi) := Nat.mul_lt_mul_of_pos_right hai hpos
        _ = Q := Nat.mul_div_cancel' hqiQ
    have hmul : g * ci < g * q' := by
      rw [hci, Nat.mul_div_cancel' hgb, Nat.mul_div_cancel' hg_dvd_Q]; exact h1
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hgcd_c : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd c0 c1) c2) c3) q' = 1 := by
    have hpull : g * Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd c0 c1) c2) c3) q' = g := by
      calc g * Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd c0 c1) c2) c3) q'
          = Nat.gcd (g * Nat.gcd (Nat.gcd (Nat.gcd c0 c1) c2) c3) (g * q') := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (Nat.gcd (g * Nat.gcd (Nat.gcd c0 c1) c2) (g * c3)) Q := by
            rw [Nat.mul_div_cancel' hg_dvd_Q, ← Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd (Nat.gcd (g * Nat.gcd c0 c1) (g * c2)) b3) Q := by
            rw [Nat.mul_div_cancel' hg_dvd_b3, ← Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (g * c0) (g * c1)) b2) b3) Q := by
            rw [Nat.mul_div_cancel' hg_dvd_b2, ← Nat.gcd_mul_left]
        _ = g := by
            rw [Nat.mul_div_cancel' hg_dvd_b0, Nat.mul_div_cancel' hg_dvd_b1]
    nlinarith
  have hinvT_le : 1 / (min_T z : ℝ) ≤ circleDelta z := by
    unfold circleDelta
    have h2Q1_le : 2 * (min_Q1 z : ℝ) ≤ (circleQ z : ℝ) := by
      have h4 : 2 * min_Q1 z ≤ (min_Q1 z) ^ 4 := by
        have hsq : 4 ≤ min_Q1 z * min_Q1 z := Nat.mul_le_mul hQ1 hQ1
        have hcu : 8 ≤ min_Q1 z * min_Q1 z * min_Q1 z := Nat.mul_le_mul hsq hQ1
        calc 2 * min_Q1 z ≤ 8 * min_Q1 z := by omega
          _ ≤ min_Q1 z * min_Q1 z * min_Q1 z * min_Q1 z := Nat.mul_le_mul_right _ hcu
          _ = (min_Q1 z) ^ 4 := by ring
      have hle : 2 * min_Q1 z ≤ circleQ z := h4.trans (min_Q1_pow_four_le_circleQ z)
      exact_mod_cast hle
    have hTpos : (0 : ℝ) < (min_T z : ℝ) := by exact_mod_cast hT_ge1
    have hN4pos : (0 : ℝ) < (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by linarith
    calc 1 / (min_T z : ℝ)
        ≤ 1 / ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (2 * (min_Q1 z : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hT_ge_half
      _ = 2 * (min_Q1 z : ℝ) / (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by field_simp
      _ ≤ (circleQ z : ℝ) / (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by gcongr
  have hstep : ∀ (ti : ℝ) (ai qi : ℕ), 1 ≤ qi →
      distToInt (ti - (ai : ℝ) / (qi : ℝ)) ≤ 1 / ((qi : ℝ) * (min_T z : ℝ)) →
      distToInt (ti - (ai : ℝ) / (qi : ℝ)) ≤ circleDelta z := by
    intro ti ai qi hqi hdi
    have hqi1 : (1 : ℝ) ≤ (qi : ℝ) := by exact_mod_cast hqi
    have hTpos : (0 : ℝ) < (min_T z : ℝ) := by exact_mod_cast hT_ge1
    exact hdi.trans ((one_div_le_one_div_of_le hTpos (by nlinarith)).trans hinvT_le)
  apply hmin
  unfold majorUnion
  refine Set.mem_iUnion₂.mpr ⟨q', Finset.mem_Icc.mpr ⟨hq'_pos, hq'_le⟩, ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨(c0, c1, c2, c3), ?_, ?_⟩
  · unfold majorCenters
    rw [Finset.mem_filter]
    refine ⟨?_, hgcd_c⟩
    rw [Finset.mem_image]
    refine ⟨(((c0, c1), c2), c3), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨hlt a0 q0 b0 c0 ha0 hq0_1 hq0_Q rfl hg_dvd_b0 rfl,
             hlt a1 q1 b1 c1 ha1 hq1_1 hq1_Q rfl hg_dvd_b1 rfl⟩,
             hlt a2 q2 b2 c2 ha2 hq2_1 hq2_Q rfl hg_dvd_b2 rfl⟩,
             hlt a3 q3 b3 c3 ha3 hq3_1 hq3_Q rfl hg_dvd_b3 rfl⟩
  · simp only [majorArc, Set.mem_setOf_eq]
    rw [hrat a0 q0 b0 c0 hq0_1 hq0_Q rfl hg_dvd_b0 rfl,
        hrat a1 q1 b1 c1 hq1_1 hq1_Q rfl hg_dvd_b1 rfl,
        hrat a2 q2 b2 c2 hq2_1 hq2_Q rfl hg_dvd_b2 rfl,
        hrat a3 q3 b3 c3 hq3_1 hq3_Q rfl hg_dvd_b3 rfl]
    exact ⟨hstep t0 a0 q0 hq0_1 hd0, hstep t1 a1 q1 hq1_1 hd1,
           hstep t2 a2 q2 hq2_1 hd2, hstep t3 a3 q3 hq3_1 hd3⟩

/-! ### Section 4: 1D Vinogradov Spacing Bound -/

lemma min_harmonic_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.log (2 * (q : ℝ)) := by
  have hrec : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hkppos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos hkppos)
          rw [Real.log_div hkpos.ne' hkppos.ne'] at hlog
          have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [hsub] at hlog
          linarith
        linarith [ih hk1]
  have h1 := hrec q hq
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at this
    exact this.le
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  rw [Real.log_mul two_ne_zero hqpos.ne']
  linarith

/-- Single-block 1D Vinogradov spacing bound over a complete residue block of length `q`. -/
lemma min_vinogradov_block (α θ : ℝ) {a q : ℕ} (hq : 1 ≤ q) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (θ - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) ^ 2))
    {H : ℝ} (hH : 0 ≤ H) :
    ∑ r ∈ Finset.range q, min_geoBound H (α + (r : ℝ) * θ) ≤
      5 * H + 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let δ := (θ - (a : ℝ) / (q : ℝ)) - (round (θ - (a : ℝ) / (q : ℝ)) : ℝ)
  have hδ_abs : |δ| ≤ 1 / ((q : ℝ) ^ 2) := happrox
  let k0 : ℤ := ⌊(q : ℝ) * α⌋
  let γ : ℝ := α - (k0 : ℝ) / (q : ℝ)
  have hγ_lo : 0 ≤ γ := by
    have hfl := Int.floor_le ((q : ℝ) * α)
    simp only [γ, k0]
    rw [sub_nonneg, div_le_iff₀ hqpos]; linarith
  have hγ_hi : γ < 1 / (q : ℝ) := by
    have hfl := Int.lt_floor_add_one ((q : ℝ) * α)
    simp only [γ, k0]
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hqpos]; linarith
  -- Residue map r ↦ ((k0 + r * a) mod q).toNat ∈ Finset.range q
  let res : ℕ → ℕ := fun r => ((k0 + (r : ℤ) * (a : ℤ)) % (q : ℤ)).toNat
  have hres_lt : ∀ r : ℕ, res r < q := by
    intro r
    have h1 := Int.emod_nonneg (k0 + (r : ℤ) * (a : ℤ)) (by omega : (q : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (k0 + (r : ℤ) * (a : ℤ)) (by omega : (0 : ℤ) < q)
    simp only [res]; omega
  have hres_inj : Set.InjOn res (Finset.range q) := by
    intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    have h1 := Int.emod_nonneg (k0 + (r1 : ℤ) * (a : ℤ)) (by omega : (q : ℤ) ≠ 0)
    have h2 := Int.emod_nonneg (k0 + (r2 : ℤ) * (a : ℤ)) (by omega : (q : ℤ) ≠ 0)
    have hmod : (k0 + (r1 : ℤ) * (a : ℤ)) % (q : ℤ) = (k0 + (r2 : ℤ) * (a : ℤ)) % (q : ℤ) := by
      have hc1 : (res r1 : ℤ) = (k0 + (r1 : ℤ) * (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg h1
      have hc2 : (res r2 : ℤ) = (k0 + (r2 : ℤ) * (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg h2
      rw [← hc1, ← hc2, heq]
    have hdvd : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * (a : ℤ) := by
      refine ⟨(k0 + (r1 : ℤ) * (a : ℤ)) / (q : ℤ) - (k0 + (r2 : ℤ) * (a : ℤ)) / (q : ℤ), ?_⟩
      have hd1 := Int.mul_ediv_add_emod (k0 + (r1 : ℤ) * (a : ℤ)) (q : ℤ)
      have hd2 := Int.mul_ediv_add_emod (k0 + (r2 : ℤ) * (a : ℤ)) (q : ℤ)
      linarith
    have hcop_z : IsCoprime (q : ℤ) (a : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd, Nat.gcd_comm] using hcop
    have hq_diff : (q : ℤ) ∣ (r1 : ℤ) - (r2 : ℤ) := hcop_z.dvd_of_dvd_mul_right hdvd
    obtain ⟨m, hm⟩ := hq_diff
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm
    omega
  -- Distance comparison for every r < q
  have hdist_r : ∀ r ∈ Finset.range q,
      distToInt ((res r : ℝ) / (q : ℝ)) - 2 / (q : ℝ) ≤ distToInt (α + (r : ℝ) * θ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    let m_r : ℤ := (r : ℤ) * round (θ - (a : ℝ) / (q : ℝ)) + (k0 + (r : ℤ) * (a : ℤ)) / (q : ℤ)
    have hshift : α + (r : ℝ) * θ =
        (res r : ℝ) / (q : ℝ) + (γ + (r : ℝ) * δ) + (m_r : ℝ) := by
      have hmod := (Int.mul_ediv_add_emod (k0 + (r : ℤ) * (a : ℤ)) (q : ℤ)).symm
      have hres_z : (res r : ℤ) = (k0 + (r : ℤ) * (a : ℤ)) % (q : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [← hres_z] at hmod
      have hmodR : (k0 : ℝ) + (r : ℝ) * (a : ℝ) =
          (q : ℝ) * (((k0 + (r : ℤ) * (a : ℤ)) / (q : ℤ) : ℤ) : ℝ) + (res r : ℝ) := by
        exact_mod_cast hmod
      have hθ : θ = (a : ℝ) / (q : ℝ) + δ + (round (θ - (a : ℝ) / (q : ℝ)) : ℝ) := by
        simp only [δ]; ring
      have hα : α = (k0 : ℝ) / (q : ℝ) + γ := by simp only [γ]; ring
      simp only [m_r, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have hdiv : ((k0 : ℝ) + (r : ℝ) * (a : ℝ)) / (q : ℝ) =
          (((k0 + (r : ℤ) * (a : ℤ)) / (q : ℤ) : ℤ) : ℝ) + (res r : ℝ) / (q : ℝ) := by
        have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
        rw [hmodR]; field_simp
      linarith [hα, hθ, hdiv, show (k0 : ℝ) / (q : ℝ) + (r : ℝ) * ((a : ℝ) / (q : ℝ)) =
          ((k0 : ℝ) + (r : ℝ) * (a : ℝ)) / (q : ℝ) by ring]
    rw [hshift, min_distToInt_add_int]
    have herr : |γ + (r : ℝ) * δ| ≤ 2 / (q : ℝ) := by
      have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.le
      have hrδ : |(r : ℝ) * δ| ≤ 1 / (q : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        calc (r : ℝ) * |δ| ≤ (q : ℝ) * (1 / ((q : ℝ) ^ 2)) :=
              mul_le_mul hr_le hδ_abs (abs_nonneg _) hqpos.le
          _ = 1 / (q : ℝ) := by field_simp
      calc |γ + (r : ℝ) * δ| ≤ |γ| + |(r : ℝ) * δ| := abs_add_le _ _
        _ ≤ 1 / (q : ℝ) + 1 / (q : ℝ) := by rw [abs_of_nonneg hγ_lo]; linarith
        _ = 2 / (q : ℝ) := by ring
    have hge := min_distToInt_add_ge ((res r : ℝ) / (q : ℝ)) (γ + (r : ℝ) * δ)
    have hle_abs := min_distToInt_le_abs (γ + (r : ℝ) * δ)
    linarith
  -- Bound each term by a function f(res r), then sum over Finset.range q via injection
  let f : ℕ → ℝ := fun s =>
    if min s (q - s) ≤ 2 then H else (q : ℝ) / (2 * ((min s (q - s) - 2 : ℕ) : ℝ))
  have hterm_le : ∀ r ∈ Finset.range q, min_geoBound H (α + (r : ℝ) * θ) ≤ f (res r) := by
    intro r hr
    simp only [f]
    split_ifs with hsm
    · exact min_geoBound_le_left _ _
    · push_neg at hsm
      have hge := hdist_r r hr
      rw [min_distToInt_div_eq (hres_lt r)] at hge
      have hsub : ((min (res r) (q - res r) - 2 : ℕ) : ℝ) = ((min (res r) (q - res r) : ℕ) : ℝ) - 2 :=
        Nat.cast_sub (by omega)
      have hd_pos : 0 < ((min (res r) (q - res r) - 2 : ℕ) : ℝ) / (q : ℝ) := by
        have : 1 ≤ min (res r) (q - res r) - 2 := by omega
        positivity
      have hge' : ((min (res r) (q - res r) - 2 : ℕ) : ℝ) / (q : ℝ) ≤ distToInt (α + (r : ℝ) * θ) := by
        rw [hsub, sub_div]; exact hge
      have hgb := min_geoBound_le_of_dist_ge (H := H) hd_pos hge'
      have heq : 1 / (2 * (((min (res r) (q - res r) - 2 : ℕ) : ℝ) / (q : ℝ))) =
          (q : ℝ) / (2 * ((min (res r) (q - res r) - 2 : ℕ) : ℝ)) := by
        field_simp
      exact hgb.trans_eq heq
  have hf_nonneg : ∀ s, 0 ≤ f s := fun s => by
    simp only [f]; split_ifs
    · exact hH
    · positivity
  have hsum_img : ∑ r ∈ Finset.range q, f (res r) ≤ ∑ s ∈ Finset.range q, f s := by
    rw [← Finset.sum_image hres_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => hf_nonneg s)
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨r, _, rfl⟩
    exact Finset.mem_range.mpr (hres_lt r)
  have hsplit : ∑ s ∈ Finset.range q, f s =
      ∑ s ∈ (Finset.range q).filter (fun s => min s (q - s) ≤ 2), f s +
      ∑ s ∈ (Finset.range q).filter (fun s => ¬ min s (q - s) ≤ 2), f s :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun s => min s (q - s) ≤ 2) f).symm
  have hsmall_card : ((Finset.range q).filter (fun s => min s (q - s) ≤ 2)).card ≤ 5 := by
    have hsub : (Finset.range q).filter (fun s => min s (q - s) ≤ 2) ⊆
        ({0, 1, 2, q - 2, q - 1} : Finset ℕ) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : s ≤ 2 ∨ q - s ≤ 2 := min_le_iff.mp hs.2
      omega
    exact (Finset.card_le_card hsub).trans (by
      calc ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 1 + ({1, 2, q - 2, q - 1} : Finset ℕ).card := by
            simpa [add_comm] using Finset.card_insert_le 0 {1, 2, q - 2, q - 1}
        _ ≤ 1 + (1 + ({2, q - 2, q - 1} : Finset ℕ).card) := by
            gcongr; simpa [add_comm] using Finset.card_insert_le 1 {2, q - 2, q - 1}
        _ ≤ 1 + (1 + (1 + ({q - 2, q - 1} : Finset ℕ).card)) := by
            gcongr; simpa [add_comm] using Finset.card_insert_le 2 {q - 2, q - 1}
        _ ≤ 1 + (1 + (1 + (1 + ({q - 1} : Finset ℕ).card))) := by
            gcongr; simpa [add_comm] using Finset.card_insert_le (q - 2) {q - 1}
        _ = 5 := by simp)
  have hsmall_sum : ∑ s ∈ (Finset.range q).filter (fun s => min s (q - s) ≤ 2), f s ≤ 5 * H := by
    have h1 : ∀ s ∈ (Finset.range q).filter (fun s => min s (q - s) ≤ 2), f s = H := by
      intro s hs; simp only [f, (Finset.mem_filter.mp hs).2, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall_card) hH
  have hlarge_sum : ∑ s ∈ (Finset.range q).filter (fun s => ¬ min s (q - s) ≤ 2), f s ≤
      2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
    let S := (Finset.range q).filter (fun s => ¬ min s (q - s) ≤ 2)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun s => 2 * s ≤ q)]
    have hleft : ∑ s ∈ S.filter (fun s => 2 * s ≤ q), f s ≤
        (q : ℝ) / 2 * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
      have heq : ∑ s ∈ S.filter (fun s => 2 * s ≤ q), f s =
          (q : ℝ) / 2 * ∑ s ∈ S.filter (fun s => 2 * s ≤ q), (1 : ℝ) / ((s - 2 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_filter] at hs
        have hs1 := Finset.mem_filter.mp hs.1
        have hmin : min s (q - s) = s := Nat.min_eq_left (by omega)
        simp only [f, ite_eq_right hs1.2, hmin]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun s : ℕ => s - 2) (S.filter (fun s => 2 * s ≤ q)) := by
        intro s1 hs1 s2 hs2 h
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).1).2
        have h1' : 3 ≤ s1 := by have := (lt_min_iff.mp (not_le.mp h1)).1; omega
        have h2' : 3 ≤ s2 := by have := (lt_min_iff.mp (not_le.mp h2)).1; omega
        dsimp only at h
        omega
      rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter] at hs
      have hs1 := Finset.mem_filter.mp hs.1
      rw [Finset.mem_range] at hs1
      rw [Finset.mem_Icc]
      have hs3 : 3 ≤ s := by have := (lt_min_iff.mp (not_le.mp hs1.2)).1; omega
      omega
    have hright : ∑ s ∈ S.filter (fun s => ¬ 2 * s ≤ q), f s ≤
        (q : ℝ) / 2 * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
      have heq : ∑ s ∈ S.filter (fun s => ¬ 2 * s ≤ q), f s =
          (q : ℝ) / 2 * ∑ s ∈ S.filter (fun s => ¬ 2 * s ≤ q), (1 : ℝ) / ((q - s - 2 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_filter] at hs
        have hs1 := Finset.mem_filter.mp hs.1
        have hmin : min s (q - s) = q - s := Nat.min_eq_right (by omega)
        simp only [f, ite_eq_right hs1.2, hmin]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun s : ℕ => q - s - 2) (S.filter (fun s => ¬ 2 * s ≤ q)) := by
        intro s1 hs1 s2 hs2 h
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).1
        have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).1
        have hr1 : s1 < q := Finset.mem_range.mp h1.1
        have hr2 : s2 < q := Finset.mem_range.mp h2.1
        have h1' : 3 ≤ q - s1 := by have := (lt_min_iff.mp (not_le.mp h1.2)).2; omega
        have h2' : 3 ≤ q - s2 := by have := (lt_min_iff.mp (not_le.mp h2.2)).2; omega
        dsimp only at h
        omega
      rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter] at hs
      have hs1 := Finset.mem_filter.mp hs.1
      rw [Finset.mem_range] at hs1
      rw [Finset.mem_Icc]
      have hqs3 : 3 ≤ q - s := by have := (lt_min_iff.mp (not_le.mp hs1.2)).2; omega
      omega
    have hharm := min_harmonic_le hq
    calc ∑ s ∈ S.filter (fun s => 2 * s ≤ q), f s + ∑ s ∈ S.filter (fun s => ¬ 2 * s ≤ q), f s
        ≤ (q : ℝ) / 2 * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) +
          (q : ℝ) / 2 * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := add_le_add hleft hright
      _ = (q : ℝ) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by ring
      _ ≤ (q : ℝ) * (2 * Real.log (2 * (q : ℝ))) := mul_le_mul_of_nonneg_left hharm hqpos.le
      _ = 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by ring
  calc ∑ r ∈ Finset.range q, min_geoBound H (α + (r : ℝ) * θ)
      ≤ ∑ r ∈ Finset.range q, f (res r) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ s ∈ Finset.range q, f s := hsum_img
    _ = ∑ s ∈ (Finset.range q).filter (fun s => min s (q - s) ≤ 2), f s +
        ∑ s ∈ (Finset.range q).filter (fun s => ¬ min s (q - s) ≤ 2), f s := hsplit
    _ ≤ 5 * H + 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := add_le_add hsmall_sum hlarge_sum

/-- General 1D Vinogradov spacing bound over any integer interval `Icc L0 R0`. -/
theorem min_vinogradov_spacing (α θ : ℝ) (L0 R0 : ℤ) {a q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (θ - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) ^ 2))
    {H : ℝ} (hH : 0 ≤ H) :
    ∑ k ∈ Finset.Icc L0 R0, min_geoBound H (α + (k : ℝ) * θ) ≤
      5 * ((((Finset.Icc L0 R0).card : ℝ) / (q : ℝ)) + 1) *
        (H + (q : ℝ) * Real.log (2 * (q : ℝ))) := by
  classical
  let L := (Finset.Icc L0 R0).card
  let B := L / q + 1
  have hcover : Finset.Icc L0 R0 ⊆
      (Finset.range B ×ˢ Finset.range q).image (fun p => L0 + (p.1 * q + p.2 : ℕ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let n : ℕ := (k - L0).toNat
    have hn_lt : n < L := by
      simp only [L, Int.card_Icc]; omega
    refine Finset.mem_image.mpr ⟨(n / q, n % q), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn_lt.le), Nat.mod_lt n (by omega)⟩
    · have hdiv := Nat.div_add_mod n q
      have hmul : n / q * q + n % q = n := by linarith
      rw [hmul]; omega
  have hle_sum : ∑ k ∈ Finset.Icc L0 R0, min_geoBound H (α + (k : ℝ) * θ) ≤
      ∑ b ∈ Finset.range B, ∑ r ∈ Finset.range q,
        min_geoBound H ((α + ((L0 + (b * q : ℕ) : ℤ) : ℝ) * θ) + (r : ℝ) * θ) := by
    calc ∑ k ∈ Finset.Icc L0 R0, min_geoBound H (α + (k : ℝ) * θ)
        ≤ ∑ k ∈ (Finset.range B ×ˢ Finset.range q).image (fun p => L0 + (p.1 * q + p.2 : ℕ)),
            min_geoBound H (α + (k : ℝ) * θ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => min_geoBound_nonneg hH _
      _ ≤ ∑ p ∈ Finset.range B ×ˢ Finset.range q,
            min_geoBound H (α + ((L0 + (p.1 * q + p.2 : ℕ) : ℤ) : ℝ) * θ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => min_geoBound_nonneg hH _
      _ = ∑ b ∈ Finset.range B, ∑ r ∈ Finset.range q,
            min_geoBound H ((α + ((L0 + (b * q : ℕ) : ℤ) : ℝ) * θ) + (r : ℝ) * θ) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
          congr 1; push_cast; ring
  have hlog_nonneg : 0 ≤ Real.log (2 * (q : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact Real.log_nonneg (by linarith)
  have hblock : ∀ b ∈ Finset.range B,
      ∑ r ∈ Finset.range q,
        min_geoBound H ((α + ((L0 + (b * q : ℕ) : ℤ) : ℝ) * θ) + (r : ℝ) * θ) ≤
      5 * (H + (q : ℝ) * Real.log (2 * (q : ℝ))) := by
    intro b _
    have hb := min_vinogradov_block (α + ((L0 + (b * q : ℕ) : ℤ) : ℝ) * θ) θ hq hcop happrox hH
    nlinarith [Nat.cast_nonneg (α := ℝ) q, hlog_nonneg]
  have hB_le : (B : ℝ) ≤ (L : ℝ) / (q : ℝ) + 1 := by
    simp only [B, Nat.cast_add, Nat.cast_one]
    have hdiv : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le
    linarith
  calc ∑ k ∈ Finset.Icc L0 R0, min_geoBound H (α + (k : ℝ) * θ)
      ≤ ∑ b ∈ Finset.range B, 5 * (H + (q : ℝ) * Real.log (2 * (q : ℝ))) :=
        hle_sum.trans (Finset.sum_le_sum hblock)
    _ = (B : ℝ) * (5 * (H + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℝ) / (q : ℝ) + 1) * (5 * (H + (q : ℝ) * Real.log (2 * (q : ℝ)))) :=
        mul_le_mul_of_nonneg_right hB_le (by positivity)
    _ = 5 * (((L : ℝ) / (q : ℝ)) + 1) * (H + (q : ℝ) * Real.log (2 * (q : ℝ))) := by ring

end Cyc5Mitsui
