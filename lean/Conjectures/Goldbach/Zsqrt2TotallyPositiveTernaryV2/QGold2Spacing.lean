import Mathlib
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Arithmetic
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Torus
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Shared

/- Adapted for the basis 1, 1 + √2 from the public Goldbach proof modules
   AntQgold5RademacherMitsuiObstructionFreeTernary/QGold5Spacing.lean (Apache-2.0). -/
namespace QGold2Mitsui

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Distance to the nearest integer (`distToInt`) -/

lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| := by
  by_cases h : |x - (k : ℝ)| < 1 / 2
  · have hround : round x = k := by
      have h1 : (k : ℝ) - 1 / 2 < x := by linarith [(abs_lt.mp h).1]
      have h2 : x < (k : ℝ) + 1 / 2 := by linarith [(abs_lt.mp h).2]
      rw [round_eq]
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    unfold distToInt
    rw [hround]
  · push Not at h
    exact (distToInt_le_half x).trans h

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (k : ℝ)) ≤ |(x + (k : ℝ)) - ((round x + k : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToInt x := rfl
  · calc distToInt x ≤ |x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |(x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToInt (x + (k : ℝ)) := rfl

lemma distToInt_sub_int (x : ℝ) (k : ℤ) : distToInt (x - (k : ℝ)) = distToInt x := by
  have := distToInt_add_int x (-k)
  simpa [sub_eq_add_neg] using this

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToInt x := by rw [abs_neg]; rfl
  · calc distToInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToInt (-x) := by rw [abs_neg]; rfl

lemma distToInt_triangle (x y : ℝ) : distToInt x ≤ distToInt (x + y) + |y| := by
  calc distToInt x ≤ |x - (round (x + y) : ℝ)| := distToInt_le_abs_sub_int _ _
    _ = |(x + y - (round (x + y) : ℝ)) - y| := by ring_nf
    _ ≤ |x + y - (round (x + y) : ℝ)| + |y| := abs_sub _ _
    _ = distToInt (x + y) + |y| := rfl

lemma distToInt_div_nat {s q : ℕ} (hq : 0 < q) (hs : s < q) :
    distToInt ((s : ℝ) / (q : ℝ)) = ((min s (q - s) : ℕ) : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs_le : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs.le
  by_cases h2 : 2 * s ≤ q
  · have hmin : min s (q - s) = s := min_eq_left (by omega)
    rw [hmin]
    have hle : (s : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (by omega : s * 2 ≤ 1 * q)
    apply le_antisymm
    · calc distToInt ((s : ℝ) / (q : ℝ)) ≤ |(s : ℝ) / (q : ℝ) - ((0 : ℤ) : ℝ)| :=
            distToInt_le_abs_sub_int _ 0
        _ = (s : ℝ) / (q : ℝ) := by simp [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hqpos.le)]
    · unfold distToInt
      set k := round ((s : ℝ) / (q : ℝ))
      by_cases hk : k = 0
      · rw [hk]; simp [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hqpos.le)]
      · rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          have h0 : 0 ≤ (s : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqpos.le
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          rw [abs_of_nonpos (by linarith)]; linarith
  · have hmin : min s (q - s) = q - s := min_eq_right (by omega)
    rw [hmin]
    have hgt : 1 / 2 < (s : ℝ) / (q : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hqpos]
      exact_mod_cast (by omega : 1 * q < s * 2)
    have hlt1 : (s : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hs)
    have hsub : ((q - s : ℕ) : ℝ) / (q : ℝ) = 1 - (s : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hs.le, sub_div, div_self hqpos.ne']
    rw [hsub]
    apply le_antisymm
    · calc distToInt ((s : ℝ) / (q : ℝ)) ≤ |(s : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ)| :=
            distToInt_le_abs_sub_int _ 1
        _ = 1 - (s : ℝ) / (q : ℝ) := by
            push_cast; rw [abs_of_nonpos (by linarith)]; ring
    · unfold distToInt
      set k := round ((s : ℝ) / (q : ℝ))
      by_cases hk : k = 1
      · rw [hk]; push_cast; rw [abs_of_nonpos (by linarith)]; linarith
      · rcases lt_or_gt_of_ne hk with hlt | hgt'
        · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
          rw [abs_of_nonpos (by linarith)]; linarith

lemma norm_one_sub_e1_ge (θ : ℝ) : 4 * distToInt θ ≤ ‖(1 : ℂ) - e1 θ‖ := by
  set r := θ - (round θ : ℝ)
  have heq : e1 θ = e1 r := by
    have h1 : θ = r + (round θ : ℝ) := by dsimp [r]; ring
    rw [h1, e1_add, e1_int, mul_one]
  rw [heq]
  have hr_abs : |r| = distToInt θ := rfl
  have hr_half : |r| ≤ 1 / 2 := distToInt_le_half θ
  have hnorm_sq : ‖(1 : ℂ) - e1 r‖ ^ 2 = (2 * Real.sin (Real.pi * |r|)) ^ 2 := by
    unfold e1
    rw [Complex.exp_mul_I]
    have h1 : (1 : ℂ) - (Complex.cos ((2 * Real.pi * r : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) =
        (((1 - Real.cos (2 * Real.pi * r) : ℝ) : ℂ) +
         ((-Real.sin (2 * Real.pi * r) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [h1, ← Complex.normSq_eq_norm_sq]
    have hre : ((((1 - Real.cos (2 * Real.pi * r) : ℝ) : ℂ) +
        ((-Real.sin (2 * Real.pi * r) : ℝ) : ℂ) * Complex.I)).re =
        1 - Real.cos (2 * Real.pi * r) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have him : ((((1 - Real.cos (2 * Real.pi * r) : ℝ) : ℂ) +
        ((-Real.sin (2 * Real.pi * r) : ℝ) : ℂ) * Complex.I)).im =
        -Real.sin (2 * Real.pi * r) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
      have h2 : 2 * Real.pi * r = 2 * (Real.pi * r) := by ring
      rw [h2, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (Real.pi * r)
      linarith
    have hsin2 : Real.sin (2 * Real.pi * r) ^ 2 + Real.cos (2 * Real.pi * r) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * Real.pi * r)
    have hsin_abs : Real.sin (Real.pi * |r|) ^ 2 = Real.sin (Real.pi * r) ^ 2 := by
      rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, mul_neg, Real.sin_neg, neg_sq]
    nlinarith
  have hpi_nn : 0 ≤ Real.pi * |r| := mul_nonneg Real.pi_pos.le (abs_nonneg r)
  have hpi_le : Real.pi * |r| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |r|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_nn (by linarith [Real.pi_pos])
  have hnorm_eq : ‖(1 : ℂ) - e1 r‖ = 2 * Real.sin (Real.pi * |r|) := by
    nlinarith [norm_nonneg ((1 : ℂ) - e1 r)]
  rw [hnorm_eq, ← hr_abs]
  have hjordan : 2 / Real.pi * (Real.pi * |r|) ≤ Real.sin (Real.pi * |r|) :=
    Real.mul_le_sin hpi_nn hpi_le
  have hcancel : 2 / Real.pi * (Real.pi * |r|) = 2 * |r| := by
    field_simp [Real.pi_ne_zero]
  linarith

/-! ### Section 2: Geometric sum bound, convexity on `ℤ`, and discrete Abel summation -/

noncomputable def geomCap (H θ : ℝ) : ℝ :=
  if distToInt θ = 0 then H else min H (1 / (2 * distToInt θ))

lemma geomCap_nonneg {H : ℝ} (hH : 0 ≤ H) (θ : ℝ) : 0 ≤ geomCap H θ := by
  unfold geomCap
  split_ifs with h
  · exact hH
  · refine le_min hH ?_
    have := distToInt_nonneg θ
    positivity

lemma geomCap_le_self (H θ : ℝ) : geomCap H θ ≤ H := by
  unfold geomCap
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma geomCap_le_inv {H θ : ℝ} (hpos : 0 < distToInt θ) :
    geomCap H θ ≤ 1 / (2 * distToInt θ) := by
  unfold geomCap
  rw [if_neg hpos.ne']
  exact min_le_right _ _

lemma geomCap_mono_H {H1 H2 : ℝ} (h : H1 ≤ H2) (θ : ℝ) : geomCap H1 θ ≤ geomCap H2 θ := by
  unfold geomCap
  split_ifs
  · exact h
  · exact min_le_min_right _ h

lemma norm_sum_Icc_e1_le (θ : ℝ) (L R : ℤ) {H : ℝ} (hH : ((Finset.Icc L R).card : ℝ) ≤ H) :
    ‖∑ n ∈ Finset.Icc L R, e1 (θ * (n : ℝ))‖ ≤ geomCap H θ := by
  have htriv : ‖∑ n ∈ Finset.Icc L R, e1 (θ * (n : ℝ))‖ ≤ H := by
    calc ‖∑ n ∈ Finset.Icc L R, e1 (θ * (n : ℝ))‖
        ≤ ∑ n ∈ Finset.Icc L R, ‖e1 (θ * (n : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Icc L R).card : ℝ) := by simp [norm_e1]
      _ ≤ H := hH
  unfold geomCap
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hdpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    by_cases hLR : L ≤ R
    · set K : ℕ := (R - L + 1).toNat
      have hK_eq : (K : ℤ) = R - L + 1 := by omega
      have hshift : ∑ n ∈ Finset.Icc L R, e1 (θ * (n : ℝ)) =
          e1 (θ * (L : ℝ)) * ∑ j ∈ Finset.range K, (e1 θ) ^ j := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun j _ => L + (j : ℤ)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]; omega
        · intro j1 _ j2 _ heq; omega
        · intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          refine ⟨(n - L).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hpow : ∀ n : ℕ, (e1 θ) ^ n = e1 (θ * (n : ℝ)) := by
            intro n
            induction n with
            | zero => simp [e1_zero]
            | succ m ih =>
              rw [pow_succ, ih, ← e1_add]
              congr 1; rw [Nat.cast_succ]; ring
          rw [hpow j, ← e1_add]
          congr 1; push_cast; ring
      have hden_ge : 4 * distToInt θ ≤ ‖(1 : ℂ) - e1 θ‖ := norm_one_sub_e1_ge θ
      have hden_ne : (1 : ℂ) - e1 θ ≠ 0 := by
        intro hz
        have : ‖(1 : ℂ) - e1 θ‖ = 0 := by rw [hz, norm_zero]
        linarith
      have hgeom : ((1 : ℂ) - e1 θ) * ∑ j ∈ Finset.range K, (e1 θ) ^ j = 1 - (e1 θ) ^ K := by
        have h := mul_geom_sum (e1 θ) K
        linear_combination -h
      have hnum : ‖(1 : ℂ) - (e1 θ) ^ K‖ ≤ 2 := by
        calc ‖(1 : ℂ) - (e1 θ) ^ K‖ ≤ ‖(1 : ℂ)‖ + ‖(e1 θ) ^ K‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_one, norm_pow, norm_e1, one_pow]
          _ = 2 := by norm_num
      have hsum_norm : ‖∑ j ∈ Finset.range K, (e1 θ) ^ j‖ ≤ 1 / (2 * distToInt θ) := by
        have hmul : ‖(1 : ℂ) - e1 θ‖ * ‖∑ j ∈ Finset.range K, (e1 θ) ^ j‖ ≤ 2 := by
          rw [← norm_mul, hgeom]; exact hnum
        rw [le_div_iff₀ (by positivity)]
        have h1 : (2 * distToInt θ) * ‖∑ j ∈ Finset.range K, (e1 θ) ^ j‖ * 2 ≤
            ‖(1 : ℂ) - e1 θ‖ * ‖∑ j ∈ Finset.range K, (e1 θ) ^ j‖ := by
          nlinarith [norm_nonneg (∑ j ∈ Finset.range K, (e1 θ) ^ j)]
        linarith
      rw [hshift, norm_mul, norm_e1, one_mul]
      exact hsum_norm
    · have hemp : Finset.Icc L R = ∅ := Finset.Icc_eq_empty hLR
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity

lemma finset_int_eq_Icc_of_convex (S : Finset ℤ)
    (hconv : ∀ a ∈ S, ∀ c ∈ S, ∀ b : ℤ, a ≤ b → b ≤ c → b ∈ S) :
    S = ∅ ∨ ∃ L R : ℤ, S = Finset.Icc L R := by
  by_cases hne : S.Nonempty
  · right
    refine ⟨S.min' hne, S.max' hne, ?_⟩
    ext b
    rw [Finset.mem_Icc]
    constructor
    · intro hb; exact ⟨Finset.min'_le S b hb, Finset.le_max' S b hb⟩
    · rintro ⟨h1, h2⟩
      exact hconv (S.min' hne) (Finset.min'_mem S hne) (S.max' hne) (Finset.max'_mem S hne) b h1 h2
  · left; exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Discrete Abel summation (summation by parts) in total-variation form on `Finset.Icc L R`. -/
lemma norm_sum_Icc_abel_tv (L R : ℤ) (hLR : L ≤ R) (f : ℤ → ℝ) (g : ℤ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hpart : ∀ m ∈ Finset.Icc L R, ‖∑ n ∈ Finset.Icc L m, g n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc L R, (f n : ℂ) * g n‖ ≤
      (|f R| + ∑ n ∈ Finset.Ico L R, |f (n + 1) - f n|) * B := by
  set S : ℤ → ℂ := fun m => ∑ n ∈ Finset.Icc L m, g n
  have hident : ∑ n ∈ Finset.Icc L R, (f n : ℂ) * g n =
      (f R : ℂ) * S R - ∑ n ∈ Finset.Ico L R, ((f (n + 1) - f n : ℝ) : ℂ) * S n := by
    set K : ℕ := (R - L).toNat
    have hR : R = L + (K : ℤ) := by omega
    rw [hR]
    clear hR hLR hpart
    induction K with
    | zero =>
      simp [S]
    | succ k ih =>
      have hIcc : Finset.Icc L (L + ((k + 1 : ℕ) : ℤ)) =
          insert (L + ((k + 1 : ℕ) : ℤ)) (Finset.Icc L (L + (k : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_Icc : L + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc L (L + (k : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hIco : Finset.Ico L (L + ((k + 1 : ℕ) : ℤ)) =
          insert (L + (k : ℤ)) (Finset.Ico L (L + (k : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_Ico : L + (k : ℤ) ∉ Finset.Ico L (L + (k : ℤ)) := by
        simp only [Finset.mem_Ico]; omega
      have hS_step : S (L + ((k + 1 : ℕ) : ℤ)) =
          S (L + (k : ℤ)) + g (L + ((k + 1 : ℕ) : ℤ)) := by
        change ∑ n ∈ Finset.Icc L (L + ((k + 1 : ℕ) : ℤ)), g n =
          (∑ n ∈ Finset.Icc L (L + (k : ℤ)), g n) + g (L + ((k + 1 : ℕ) : ℤ))
        rw [hIcc, Finset.sum_insert hnot_Icc, add_comm]
      rw [hIcc, Finset.sum_insert hnot_Icc, ih, hIco, Finset.sum_insert hnot_Ico, hS_step]
      have hstep : L + (k : ℤ) + 1 = L + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hstep]
      push_cast; ring
  rw [hident]
  have h1 : ‖(f R : ℂ) * S R‖ ≤ |f R| * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hpart R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩)) (abs_nonneg _)
  have h2 : ‖∑ n ∈ Finset.Ico L R, ((f (n + 1) - f n : ℝ) : ℂ) * S n‖ ≤
      (∑ n ∈ Finset.Ico L R, |f (n + 1) - f n|) * B := by
    calc ‖∑ n ∈ Finset.Ico L R, ((f (n + 1) - f n : ℝ) : ℂ) * S n‖
        ≤ ∑ n ∈ Finset.Ico L R, ‖((f (n + 1) - f n : ℝ) : ℂ) * S n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico L R, |f (n + 1) - f n| * B := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rcases Finset.mem_Ico.mp hn with ⟨h1n, h2n⟩
          exact mul_le_mul_of_nonneg_left (hpart n (Finset.mem_Icc.mpr ⟨h1n, h2n.le⟩)) (abs_nonneg _)
      _ = (∑ n ∈ Finset.Ico L R, |f (n + 1) - f n|) * B := by rw [Finset.sum_mul]
  calc ‖(f R : ℂ) * S R - ∑ n ∈ Finset.Ico L R, ((f (n + 1) - f n : ℝ) : ℂ) * S n‖
      ≤ ‖(f R : ℂ) * S R‖ + ‖∑ n ∈ Finset.Ico L R, ((f (n + 1) - f n : ℝ) : ℂ) * S n‖ :=
        norm_sub_le _ _
    _ ≤ |f R| * B + (∑ n ∈ Finset.Ico L R, |f (n + 1) - f n|) * B := add_le_add h1 h2
    _ = (|f R| + ∑ n ∈ Finset.Ico L R, |f (n + 1) - f n|) * B := by ring

lemma sum_Ico_telescope (L R : ℤ) (hLR : L ≤ R) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Ico L R, (f (n + 1) - f n) = f R - f L := by
  set K : ℕ := (R - L).toNat
  have hR : R = L + (K : ℤ) := by omega
  rw [hR]
  clear hR hLR
  induction K with
  | zero => simp
  | succ k ih =>
    have hIco : Finset.Ico L (L + ((k + 1 : ℕ) : ℤ)) =
        insert (L + (k : ℤ)) (Finset.Ico L (L + (k : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : L + (k : ℤ) ∉ Finset.Ico L (L + (k : ℤ)) := by
      simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert hnot, ih]
    have hstep : L + (k : ℤ) + 1 = L + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hstep]; ring

/-- Total variation bound for a nonnegative unimodal function on `Finset.Icc L R`. -/
lemma tv_unimodal_le {L R m0 : ℤ} (hLR : L ≤ R) {f : ℤ → ℝ} {M : ℝ}
    (h0 : ∀ n ∈ Finset.Icc L R, 0 ≤ f n)
    (hM : ∀ n ∈ Finset.Icc L R, f n ≤ M)
    (hinc : ∀ n ∈ Finset.Ico L R, n < m0 → f n ≤ f (n + 1))
    (hdec : ∀ n ∈ Finset.Ico L R, m0 ≤ n → f (n + 1) ≤ f n) :
    |f R| + ∑ n ∈ Finset.Ico L R, |f (n + 1) - f n| ≤ 3 * M := by
  have hMnn : 0 ≤ M := (h0 L (Finset.mem_Icc.mpr ⟨le_rfl, hLR⟩)).trans
    (hM L (Finset.mem_Icc.mpr ⟨le_rfl, hLR⟩))
  have hfR : |f R| ≤ M := by
    rw [abs_of_nonneg (h0 R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩))]
    exact hM R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩)
  by_cases hmL : m0 ≤ L
  · have hsum : ∑ n ∈ Finset.Ico L R, |f (n + 1) - f n| = f L - f R := by
      have hterm : ∀ n ∈ Finset.Ico L R, |f (n + 1) - f n| = -(f (n + 1) - f n) := by
        intro n hn
        have hle := hdec n hn (by have := (Finset.mem_Ico.mp hn).1; omega)
        rw [abs_of_nonpos (by linarith)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sum_Ico_telescope L R hLR f]
      ring
    rw [hsum]
    linarith [h0 R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩), hM L (Finset.mem_Icc.mpr ⟨le_rfl, hLR⟩)]
  · by_cases hRm : R ≤ m0
    · have hsum : ∑ n ∈ Finset.Ico L R, |f (n + 1) - f n| = f R - f L := by
        have hterm : ∀ n ∈ Finset.Ico L R, |f (n + 1) - f n| = f (n + 1) - f n := by
          intro n hn
          have hle := hinc n hn (by have := (Finset.mem_Ico.mp hn).2; omega)
          rw [abs_of_nonneg (by linarith)]
        rw [Finset.sum_congr rfl hterm, sum_Ico_telescope L R hLR f]
      rw [hsum]
      linarith [h0 L (Finset.mem_Icc.mpr ⟨le_rfl, hLR⟩), hM R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩)]
    · have hLm : L ≤ m0 := by omega
      have hmR : m0 ≤ R := by omega
      have hunion : Finset.Ico L R = Finset.Ico L m0 ∪ Finset.Ico m0 R := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico L m0) (Finset.Ico m0 R) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
      have h1 : ∑ n ∈ Finset.Ico L m0, |f (n + 1) - f n| = f m0 - f L := by
        have hterm : ∀ n ∈ Finset.Ico L m0, |f (n + 1) - f n| = f (n + 1) - f n := by
          intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨ha, hb⟩
          have hle := hinc n (Finset.mem_Ico.mpr ⟨ha, by omega⟩) hb
          rw [abs_of_nonneg (by linarith)]
        rw [Finset.sum_congr rfl hterm, sum_Ico_telescope L m0 hLm f]
      have h2 : ∑ n ∈ Finset.Ico m0 R, |f (n + 1) - f n| = f m0 - f R := by
        have hterm : ∀ n ∈ Finset.Ico m0 R, |f (n + 1) - f n| = -(f (n + 1) - f n) := by
          intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨ha, hb⟩
          have hle := hdec n (Finset.mem_Ico.mpr ⟨by omega, hb⟩) ha
          rw [abs_of_nonpos (by linarith)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sum_Ico_telescope m0 R hmR f]
        ring
      rw [h1, h2]
      have hfm0 := hM m0 (Finset.mem_Icc.mpr ⟨hLm, hmR⟩)
      have hfL := h0 L (Finset.mem_Icc.mpr ⟨le_rfl, hLR⟩)
      have hfR0 := h0 R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩)
      linarith

/-! ### Section 3: Harmonic sum bound and 1D Dirichlet approximation -/

lemma sum_inv_Icc_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) ≤ Real.log (q : ℝ) + 1 := by
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
      have him := ih hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hxpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos hxpos
        rw [Real.log_div (by positivity) hmpos.ne'] at hlog
        have hsimp : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hmpos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
          ring
        linarith
      linarith

lemma dirichlet_approx_1d (t : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ K ∧ Nat.Coprime a.natAbs q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let bin : Fin (K + 1) → Fin K := fun j =>
    ⟨⌊(K : ℝ) * Int.fract ((j.1 : ℝ) * t)⌋₊, by
      have hlt : (K : ℝ) * Int.fract ((j.1 : ℝ) * t) < (K : ℝ) := by
        have hfr := Int.fract_lt_one ((j.1 : ℝ) * t)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hKpos.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bin hcard with ⟨i, j, hij, hbin⟩
  have hex_ord : ∃ u v : Fin (K + 1), u.1 < v.1 ∧ bin u = bin v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hbin⟩
    · exact ⟨j, i, hgt, hbin.symm⟩
  rcases hex_ord with ⟨u, v, huv, hbeq⟩
  set q0 : ℕ := v.1 - u.1
  have hq0_pos : 1 ≤ q0 := by omega
  have hq0_le : q0 ≤ K := by have := v.2; omega
  set a0 : ℤ := ⌊(v.1 : ℝ) * t⌋ - ⌊(u.1 : ℝ) * t⌋
  have hdiff_fract : |Int.fract ((v.1 : ℝ) * t) - Int.fract ((u.1 : ℝ) * t)| ≤ 1 / (K : ℝ) := by
    have hfl_eq : ⌊(K : ℝ) * Int.fract ((u.1 : ℝ) * t)⌋₊ =
        ⌊(K : ℝ) * Int.fract ((v.1 : ℝ) * t)⌋₊ := congrArg Fin.val hbeq
    set b : ℕ := ⌊(K : ℝ) * Int.fract ((u.1 : ℝ) * t)⌋₊
    have hu1 : (b : ℝ) ≤ (K : ℝ) * Int.fract ((u.1 : ℝ) * t) :=
      Nat.floor_le (mul_nonneg hKpos.le (Int.fract_nonneg _))
    have hu2 : (K : ℝ) * Int.fract ((u.1 : ℝ) * t) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv1 : (b : ℝ) ≤ (K : ℝ) * Int.fract ((v.1 : ℝ) * t) := by
      rw [hfl_eq]; exact Nat.floor_le (mul_nonneg hKpos.le (Int.fract_nonneg _))
    have hv2 : (K : ℝ) * Int.fract ((v.1 : ℝ) * t) < (b : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have hKdiff : |(K : ℝ) * (Int.fract ((v.1 : ℝ) * t) - Int.fract ((u.1 : ℝ) * t))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hKpos] at hKdiff
    rw [le_div_iff₀ hKpos, mul_comm]; linarith
  have hq0t : (q0 : ℝ) * t - (a0 : ℝ) =
      Int.fract ((v.1 : ℝ) * t) - Int.fract ((u.1 : ℝ) * t) := by
    have hq0_cast : (q0 : ℝ) = (v.1 : ℝ) - (u.1 : ℝ) := by
      dsimp [q0]; rw [Nat.cast_sub huv.le]
    dsimp [a0]
    rw [hq0_cast, Int.fract, Int.fract]
    push_cast; ring
  have happrox0 : |t - (a0 : ℝ) / (q0 : ℝ)| ≤ 1 / ((q0 : ℝ) * (K : ℝ)) := by
    have hq0p : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_pos
    have h1 : |(q0 : ℝ) * t - (a0 : ℝ)| ≤ 1 / (K : ℝ) := by rwa [hq0t]
    have h2 : t - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * t - (a0 : ℝ)) / (q0 : ℝ) := by
      field_simp [hq0p.ne']
    rw [h2, abs_div, abs_of_pos hq0p, div_le_iff₀ hq0p]
    have h3 : 1 / ((q0 : ℝ) * (K : ℝ)) * (q0 : ℝ) = 1 / (K : ℝ) := by
      field_simp [hq0p.ne', hKpos.ne']
    linarith
  set g : ℕ := Nat.gcd a0.natAbs q0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_q0 : g ∣ q0 := Nat.gcd_dvd_right _ _
  have hg_a0 : (g : ℤ) ∣ a0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set q : ℕ := q0 / g
  set a : ℤ := a0 / (g : ℤ)
  have hq_mul : q * g = q0 := Nat.div_mul_cancel hg_q0
  have ha_mul : a * (g : ℤ) = a0 := Int.ediv_mul_cancel hg_a0
  have hq_pos : 1 ≤ q :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hq_mul; omega
  have hq_le : q ≤ K := (Nat.div_le_self q0 g).trans hq0_le
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_abs : a.natAbs = a0.natAbs / g := by
      have h1 : a.natAbs * g = a0.natAbs := by
        have := congrArg Int.natAbs ha_mul
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_div_of_mul_eq_left hg_pos.ne' h1
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a0 : ℝ) / (q0 : ℝ) := by
    have hg_r : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hq_r : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq0_r : (q0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : q0 ≠ 0)
    have h1 : (a : ℝ) * (g : ℝ) = (a0 : ℝ) := by exact_mod_cast ha_mul
    have h2 : (q : ℝ) * (g : ℝ) = (q0 : ℝ) := by exact_mod_cast hq_mul
    rw [div_eq_div_iff hq_r hq0_r]
    calc (a : ℝ) * (q0 : ℝ) = (a : ℝ) * ((q : ℝ) * (g : ℝ)) := by rw [← h2]
      _ = ((a : ℝ) * (g : ℝ)) * (q : ℝ) := by ring
      _ = (a0 : ℝ) * (q : ℝ) := by rw [h1]
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  rw [hfrac]
  have hle_den : (q : ℝ) * (K : ℝ) ≤ (q0 : ℝ) * (K : ℝ) := by
    have hqq0 : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast Nat.div_le_self q0 g
    exact mul_le_mul_of_nonneg_right hqq0 hKpos.le
  exact happrox0.trans (one_div_le_one_div_of_le (by positivity) hle_den)

/-! ### Section 4: Common residue-block bound, 1D and 2D Vinogradov spacing -/

/-- Master residue-block lemma: if `I` injects into `Finset.range q` via `s`, and each `θ i` is
within `3 / (2 q)` of `(s i) / q` modulo `ℤ`, then `∑ i ∈ I, geomCap H (θ i) ≤ 5 H + 2 q (log q + 1)`. -/
lemma sum_geomCap_residue_block {ι : Type*} (I : Finset ι) {q : ℕ} (hq : 1 ≤ q)
    {H : ℝ} (hH : 0 ≤ H) (s : ι → ℕ) (θ : ι → ℝ)
    (hs_lt : ∀ i ∈ I, s i < q)
    (hs_inj : ∀ i ∈ I, ∀ j ∈ I, s i = s j → i = j)
    (hclose : ∀ i ∈ I, ∃ k : ℤ, |θ i - ((s i : ℝ) / (q : ℝ) + (k : ℝ))| ≤ 3 / (2 * (q : ℝ))) :
    ∑ i ∈ I, geomCap H (θ i) ≤ 5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let d : ℕ → ℕ := fun r => min r (q - r)
  set I_small := I.filter (fun i => d (s i) ≤ 2)
  set I_big := I.filter (fun i => 3 ≤ d (s i))
  have hsplit : ∑ i ∈ I, geomCap H (θ i) =
      (∑ i ∈ I_small, geomCap H (θ i)) + (∑ i ∈ I_big, geomCap H (θ i)) := by
    have h := Finset.sum_filter_add_sum_filter_not I (fun i => d (s i) ≤ 2) (fun i => geomCap H (θ i))
    rw [← h]
    congr 2
    ext i; dsimp [I_big]; simp only [Finset.mem_filter, not_le]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  -- Bound I_small: at most 5 residues in range q have min r (q - r) ≤ 2
  have hsmall_card : I_small.card ≤ 5 := by
    let S5 : Finset ℕ := {0, 1, 2, q - 2, q - 1}
    have hsub : I_small.image s ⊆ S5 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiI, hd2⟩
      have hlt := hs_lt i hiI
      dsimp [d] at hd2
      simp only [S5, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard_eq : (I_small.image s).card = I_small.card :=
      Finset.card_image_of_injOn fun i hi j hj h =>
        hs_inj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h
    have hS5 : S5.card ≤ 5 := by
      dsimp [S5]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le 1 ({2, q - 2, q - 1} : Finset ℕ)
        have := Finset.card_insert_le 2 ({q - 2, q - 1} : Finset ℕ)
        have := Finset.card_insert_le (q - 2) ({q - 1} : Finset ℕ)
        simp only [Finset.card_singleton] at *
        omega)
    rw [← hcard_eq]
    exact (Finset.card_le_card hsub).trans hS5
  have hsmall : ∑ i ∈ I_small, geomCap H (θ i) ≤ 5 * H := by
    calc ∑ i ∈ I_small, geomCap H (θ i)
        ≤ ∑ _i ∈ I_small, H := Finset.sum_le_sum fun i _ => geomCap_le_self H (θ i)
      _ = (I_small.card : ℝ) * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall_card) hH
  -- Bound I_big: each i ∈ I_big has distToInt (θ i) ≥ d (s i) / (2 q), so geomCap ≤ q / d (s i)
  have hbig_term : ∀ i ∈ I_big, geomCap H (θ i) ≤ (q : ℝ) / ((d (s i) : ℕ) : ℝ) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hd3⟩
    rcases hclose i hiI with ⟨k, hk⟩
    have htri := distToInt_triangle ((s i : ℝ) / (q : ℝ)) (θ i - ((s i : ℝ) / (q : ℝ) + (k : ℝ)))
    have hadd : (s i : ℝ) / (q : ℝ) + (θ i - ((s i : ℝ) / (q : ℝ) + (k : ℝ))) = θ i - (k : ℝ) := by ring
    rw [hadd, distToInt_sub_int, distToInt_div_nat (by omega) (hs_lt i hiI)] at htri
    have hd_real : (3 : ℝ) ≤ (d (s i) : ℝ) := by exact_mod_cast hd3
    have hd_lb : (d (s i) : ℝ) / (2 * (q : ℝ)) ≤ distToInt (θ i) := by
      have h1 : (d (s i) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) ≤ distToInt (θ i) := by
        dsimp [d] at htri ⊢; linarith
      have h2 : (d (s i) : ℝ) / (2 * (q : ℝ)) ≤ (d (s i) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
        rw [show (d (s i) : ℝ) / (q : ℝ) = 2 * (d (s i) : ℝ) / (2 * (q : ℝ)) by
          field_simp [hqpos.ne'], ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
        linarith
      linarith
    have hd_pos : 0 < distToInt (θ i) := lt_of_lt_of_le (by positivity) hd_lb
    calc geomCap H (θ i) ≤ 1 / (2 * distToInt (θ i)) := geomCap_le_inv hd_pos
      _ ≤ 1 / (2 * ((d (s i) : ℝ) / (2 * (q : ℝ)))) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (q : ℝ) / (d (s i) : ℝ) := by
          field_simp [hqpos.ne', (by linarith : (d (s i) : ℝ) ≠ 0)]
  -- Split I_big into s i ≤ q / 2 (where d (s i) = s i) and s i > q / 2 (where d (s i) = q - s i)
  set I_lo := I_big.filter (fun i => 2 * s i ≤ q)
  set I_hi := I_big.filter (fun i => q < 2 * s i)
  have hbig_split : ∑ i ∈ I_big, geomCap H (θ i) =
      (∑ i ∈ I_lo, geomCap H (θ i)) + (∑ i ∈ I_hi, geomCap H (θ i)) := by
    have h := Finset.sum_filter_add_sum_filter_not I_big (fun i => 2 * s i ≤ q) (fun i => geomCap H (θ i))
    rw [← h]; congr 2; ext i; dsimp [I_hi]; simp only [Finset.mem_filter, not_le]
  have hlo : ∑ i ∈ I_lo, geomCap H (θ i) ≤ (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
    calc ∑ i ∈ I_lo, geomCap H (θ i)
        ≤ ∑ i ∈ I_lo, (q : ℝ) * ((1 : ℝ) / ((s i : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases Finset.mem_filter.mp hi with ⟨hiB, h2le⟩
          have hd_eq : d (s i) = s i := min_eq_left (by omega)
          have h := hbig_term i hiB
          rw [hd_eq] at h
          linarith [show (q : ℝ) * ((1 : ℝ) / (s i : ℝ)) = (q : ℝ) / (s i : ℝ) by ring]
      _ = (q : ℝ) * ∑ i ∈ I_lo, (1 : ℝ) / ((s i : ℕ) : ℝ) := by rw [← Finset.mul_sum]
      _ = (q : ℝ) * ∑ k ∈ I_lo.image s, (1 : ℝ) / (k : ℝ) := by
          congr 1; symm
          exact Finset.sum_image fun i hi j hj h =>
            hs_inj i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
              j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1 h
      _ ≤ (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hqpos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rcases Finset.mem_filter.mp hi with ⟨hiB, h2le⟩
          rcases Finset.mem_filter.mp hiB with ⟨hiI, hd3⟩
          have hlt := hs_lt i hiI
          dsimp [d] at hd3
          rw [Finset.mem_Icc]; omega
  have hhi : ∑ i ∈ I_hi, geomCap H (θ i) ≤ (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
    let s' : ι → ℕ := fun i => q - s i
    calc ∑ i ∈ I_hi, geomCap H (θ i)
        ≤ ∑ i ∈ I_hi, (q : ℝ) * ((1 : ℝ) / ((s' i : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases Finset.mem_filter.mp hi with ⟨hiB, h2gt⟩
          have hd_eq : d (s i) = q - s i := min_eq_right (by omega)
          have h := hbig_term i hiB
          rw [hd_eq] at h
          dsimp [s']
          linarith [show (q : ℝ) * ((1 : ℝ) / ((q - s i : ℕ) : ℝ)) = (q : ℝ) / ((q - s i : ℕ) : ℝ) by ring]
      _ = (q : ℝ) * ∑ i ∈ I_hi, (1 : ℝ) / ((s' i : ℕ) : ℝ) := by rw [← Finset.mul_sum]
      _ = (q : ℝ) * ∑ k ∈ I_hi.image s', (1 : ℝ) / (k : ℝ) := by
          congr 1; symm
          refine Finset.sum_image fun i hi j hj h => ?_
          have hiI := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
          have hjI := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
          have hli := hs_lt i hiI
          have hlj := hs_lt j hjI
          dsimp [s'] at h
          exact hs_inj i hiI j hjI (by omega)
      _ ≤ (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hqpos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rcases Finset.mem_filter.mp hi with ⟨hiB, h2gt⟩
          rcases Finset.mem_filter.mp hiB with ⟨hiI, hd3⟩
          have hlt := hs_lt i hiI
          dsimp [d, s'] at hd3 ⊢
          rw [Finset.mem_Icc]; omega
  have hharm := sum_inv_Icc_le hq
  have hbig : ∑ i ∈ I_big, geomCap H (θ i) ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    rw [hbig_split]
    nlinarith [hqpos]
  linarith

private lemma int_dvd_sub_of_emod_eq {x y q : ℤ} (h : x % q = y % q) : q ∣ x - y := by
  refine ⟨x / q - y / q, ?_⟩
  have h1 := Int.mul_ediv_add_emod x q
  have h2 := Int.mul_ediv_add_emod y q
  linarith

private lemma tile_map_inj (B qm : ℕ) (z0 : ℤ) (hqm : 1 ≤ qm) :
    Set.InjOn (fun p : ℕ × ℕ => z0 + (p.1 : ℤ) * (qm : ℤ) + (p.2 : ℤ))
      (((Finset.range B) ×ˢ (Finset.range qm) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p1 hp1 p2 hp2 heq
  rcases Finset.mem_product.mp hp1 with ⟨_, hr1⟩
  rcases Finset.mem_product.mp hp2 with ⟨_, hr2⟩
  rw [Finset.mem_range] at hr1 hr2
  have hnat : p1.1 * qm + p1.2 = p2.1 * qm + p2.2 := by
    have hZ : ((p1.1 * qm + p1.2 : ℕ) : ℤ) = ((p2.1 * qm + p2.2 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZ
  have hmod := congrArg (fun x : ℕ => x % qm) hnat
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
  have hp1_eq : p1.1 = p2.1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hqm)
      (by rw [hmod] at hnat; exact Nat.add_right_cancel hnat)
  exact Prod.ext hp1_eq hmod

/-- 1D Vinogradov spacing lemma for a shifted arithmetic progression of length `L_len`. -/
lemma vinogradov_1d_spacing {α : ℝ} {q : ℕ} {a : ℤ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {H : ℝ} (hH : 0 ≤ H) (n0 : ℤ) (L_len : ℕ) (β : ℝ) :
    ∑ n ∈ Finset.Ico n0 (n0 + (L_len : ℤ)), geomCap H (α * (n : ℝ) + β) ≤
      ((L_len : ℝ) / (q : ℝ) + 1) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set B_cnt : ℕ := L_len / q + 1
  -- Cover Ico n0 (n0 + L_len) by B_cnt blocks of length q
  have hcover : Finset.Ico n0 (n0 + (L_len : ℤ)) ⊆
      ((Finset.range B_cnt) ×ˢ (Finset.range q)).image
        (fun p => n0 + (p.1 : ℤ) * (q : ℤ) + (p.2 : ℤ)) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
    set idx : ℕ := (n - n0).toNat
    have hidx_eq : (idx : ℤ) = n - n0 := by dsimp [idx]; omega
    have hidx_lt : idx < L_len := by omega
    rw [Finset.mem_image]
    refine ⟨(idx / q, idx % q), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by dsimp [B_cnt]; have := Nat.div_le_div_right hidx_lt.le (c := q); omega,
        Nat.mod_lt idx (by omega)⟩
    · have hdm : ((idx / q : ℕ) : ℤ) * (q : ℤ) + ((idx % q : ℕ) : ℤ) = (idx : ℤ) := by
        have := Nat.div_add_mod idx q
        have h' : idx / q * q + idx % q = idx := by rw [mul_comm]; exact this
        exact_mod_cast h'
      linarith
  have hblock : ∀ j : ℕ,
      ∑ r ∈ Finset.range q, geomCap H (α * ((n0 + (j : ℤ) * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) + β) ≤
        5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    intro j
    set c : ℝ := α * ((n0 + (j : ℤ) * (q : ℤ) : ℤ) : ℝ) + β
    set m : ℤ := round ((q : ℝ) * c)
    let s : ℕ → ℕ := fun r => ((a * (r : ℤ) + m) % (q : ℤ)).toNat
    refine sum_geomCap_residue_block (Finset.range q) hq hH s
      (fun r => α * ((n0 + (j : ℤ) * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) + β) ?_ ?_ ?_
    · intro r _
      dsimp [s]
      have h0 : 0 ≤ (a * (r : ℤ) + m) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (a * (r : ℤ) + m) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_range] at hr1 hr2
      dsimp [s] at heq
      have h01 : 0 ≤ (a * (r1 : ℤ) + m) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have h02 : 0 ≤ (a * (r2 : ℤ) + m) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have hmod : (a * (r1 : ℤ) + m) % (q : ℤ) = (a * (r2 : ℤ) + m) % (q : ℤ) := by omega
      have hdvd : (q : ℤ) ∣ a * ((r1 : ℤ) - (r2 : ℤ)) := by
        have hsub := int_dvd_sub_of_emod_eq hmod
        have : (a * (r1 : ℤ) + m) - (a * (r2 : ℤ) + m) = a * ((r1 : ℤ) - (r2 : ℤ)) := by ring
        rwa [this] at hsub
      have hcopZ : IsCoprime (q : ℤ) a :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
      have hdvd2 : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd
      rcases hdvd2 with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      set k : ℤ := (a * (r : ℤ) + m) / (q : ℤ)
      refine ⟨k, ?_⟩
      have hdiv : (q : ℤ) * k + (s r : ℤ) = a * (r : ℤ) + m := by
        dsimp [k, s]
        have h0 : 0 ≤ (a * (r : ℤ) + m) % (q : ℤ) := Int.emod_nonneg _ (by omega)
        have h1 := Int.mul_ediv_add_emod (a * (r : ℤ) + m) (q : ℤ)
        have h2 : (((a * (r : ℤ) + m) % (q : ℤ)).toNat : ℤ) = (a * (r : ℤ) + m) % (q : ℤ) :=
          Int.toNat_of_nonneg h0
        linarith
      have hdivR : (s r : ℝ) / (q : ℝ) + (k : ℝ) = ((a : ℝ) * (r : ℝ) + (m : ℝ)) / (q : ℝ) := by
        have h1 : (q : ℝ) * (k : ℝ) + (s r : ℝ) = (a : ℝ) * (r : ℝ) + (m : ℝ) := by exact_mod_cast hdiv
        field_simp [hqpos.ne']; linarith
      have hdiff : (α * ((n0 + (j : ℤ) * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) + β) -
          ((s r : ℝ) / (q : ℝ) + (k : ℝ)) =
          (α - (a : ℝ) / (q : ℝ)) * (r : ℝ) + (c - (m : ℝ) / (q : ℝ)) := by
        rw [hdivR]; dsimp [c]; push_cast; field_simp [hqpos.ne']; ring
      rw [hdiff]
      have h1 : |(α - (a : ℝ) / (q : ℝ)) * (r : ℝ)| ≤ 1 / (q : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.le
        calc |α - (a : ℝ) / (q : ℝ)| * (r : ℝ)
            ≤ (1 / (q : ℝ) ^ 2) * (q : ℝ) :=
              mul_le_mul happrox hr_le (Nat.cast_nonneg (α := ℝ) r) (by positivity)
          _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']
      have h2 : |c - (m : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
        have hround : |(q : ℝ) * c - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hrew : c - (m : ℝ) / (q : ℝ) = ((q : ℝ) * c - (m : ℝ)) / (q : ℝ) := by
          field_simp [hqpos.ne']
        rw [hrew, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
        have : 1 / (2 * (q : ℝ)) * (q : ℝ) = 1 / 2 := by field_simp [hqpos.ne']
        linarith
      calc |(α - (a : ℝ) / (q : ℝ)) * (r : ℝ) + (c - (m : ℝ) / (q : ℝ))|
          ≤ |(α - (a : ℝ) / (q : ℝ)) * (r : ℝ)| + |c - (m : ℝ) / (q : ℝ)| := abs_add_le _ _
        _ ≤ 1 / (q : ℝ) + 1 / (2 * (q : ℝ)) := add_le_add h1 h2
        _ = 3 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
  have hB_le : (B_cnt : ℝ) ≤ (L_len : ℝ) / (q : ℝ) + 1 := by
    dsimp [B_cnt]
    have hdiv : ((L_len / q : ℕ) : ℝ) ≤ (L_len : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self L_len q
    push_cast; linarith
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  calc ∑ n ∈ Finset.Ico n0 (n0 + (L_len : ℤ)), geomCap H (α * (n : ℝ) + β)
      ≤ ∑ n ∈ ((Finset.range B_cnt) ×ˢ (Finset.range q)).image
          (fun p => n0 + (p.1 : ℤ) * (q : ℤ) + (p.2 : ℤ)),
          geomCap H (α * (n : ℝ) + β) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => geomCap_nonneg hH _)
    _ = ∑ p ∈ (Finset.range B_cnt) ×ˢ (Finset.range q),
          geomCap H (α * ((n0 + (p.1 : ℤ) * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) + β) :=
        Finset.sum_image (tile_map_inj B_cnt q n0 hq)
    _ = ∑ j ∈ Finset.range B_cnt, ∑ r ∈ Finset.range q,
          geomCap H (α * ((n0 + (j : ℤ) * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) + β) := Finset.sum_product ..
    _ ≤ ∑ _j ∈ Finset.range B_cnt, (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
        Finset.sum_le_sum fun j _ => hblock j
    _ = (B_cnt : ℝ) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((L_len : ℝ) / (q : ℝ) + 1) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hB_le (by positivity)

private lemma vinogradov_2d_crt_block {t1 t2 : ℝ} {q1 q2 K : ℕ} {a1 a2 : ℤ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hK : 1 ≤ K)
    (hcop1 : Nat.Coprime a1.natAbs q1) (hcop2 : Nat.Coprime a2.natAbs q2)
    (happrox1 : |t1 - (a1 : ℝ) / (q1 : ℝ)| ≤ 1 / ((q1 : ℝ) * (K : ℝ)))
    (happrox2 : |t2 - (a2 : ℝ) / (q2 : ℝ)| ≤ 1 / ((q2 : ℝ) * (K : ℝ)))
    (h4qK : 4 * Nat.lcm q1 q2 ≤ K)
    {H : ℝ} (hH : 0 ≤ H) (u0 v0 : ℤ) :
    ∑ r1 ∈ Finset.range q1, ∑ r2 ∈ Finset.range (q2 / Nat.gcd q1 q2),
      geomCap H (t1 * ((u0 + (r1 : ℤ) : ℤ) : ℝ) + t2 * ((v0 + (r2 : ℤ) : ℤ) : ℝ)) ≤
      5 * H + 2 * (Nat.lcm q1 q2 : ℝ) * (Real.log (Nat.lcm q1 q2 : ℝ) + 1) := by
  set g : ℕ := Nat.gcd q1 q2
  set q : ℕ := Nat.lcm q1 q2
  set q1' : ℕ := q1 / g
  set q2' : ℕ := q2 / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q2 (by omega)
  have hq1g : q1' * g = q1 := Nat.div_mul_cancel (Nat.gcd_dvd_left q1 q2)
  have hq2g : q2' * g = q2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q1 q2)
  have hq_prod : q1 * q2' = q := by
    have hmul := Nat.gcd_mul_lcm q1 q2
    have h1 : g * (q1 * q2') = g * q := by
      calc g * (q1 * q2') = q1 * (q2' * g) := by ring
        _ = q1 * q2 := by rw [hq2g]
        _ = g * q := hmul.symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hq_prod2 : q1' * q2 = q := by
    have hmul := Nat.gcd_mul_lcm q1 q2
    have h1 : g * (q1' * q2) = g * q := by
      calc g * (q1' * q2) = (q1' * g) * q2 := by ring
        _ = q1 * q2 := by rw [hq1g]
        _ = g * q := hmul.symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hq2'_pos : 1 ≤ q2' :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hq2g; omega
  have hq_pos : 1 ≤ q := by rw [← hq_prod]; exact Nat.mul_pos (by omega) (by omega)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq1posR : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2posR : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
  have hq2'posR : (0 : ℝ) < (q2' : ℝ) := by exact_mod_cast hq2'_pos
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcop_q1'q2' : Nat.Coprime q1' q2' := Nat.coprime_div_gcd_div_gcd hg_pos
  rw [← Finset.sum_product']
  set c : ℝ := t1 * (u0 : ℝ) + t2 * (v0 : ℝ)
  set m : ℤ := round ((q : ℝ) * c)
  let s : ℕ × ℕ → ℕ := fun p =>
    ((a1 * (q2' : ℤ) * (p.1 : ℤ) + a2 * (q1' : ℤ) * (p.2 : ℤ) + m) % (q : ℤ)).toNat
  refine sum_geomCap_residue_block ((Finset.range q1) ×ˢ (Finset.range q2')) hq_pos hH s
    (fun p => t1 * ((u0 + (p.1 : ℤ) : ℤ) : ℝ) + t2 * ((v0 + (p.2 : ℤ) : ℤ) : ℝ)) ?_ ?_ ?_
  · intro p _
    dsimp [s]
    have h0 := Int.emod_nonneg (a1 * (q2' : ℤ) * (p.1 : ℤ) + a2 * (q1' : ℤ) * (p.2 : ℤ) + m) (by omega : (q : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (a1 * (q2' : ℤ) * (p.1 : ℤ) + a2 * (q1' : ℤ) * (p.2 : ℤ) + m) (by omega : 0 < (q : ℤ))
    omega
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp2 with ⟨h21, h22⟩
    rw [Finset.mem_range] at h11 h12 h21 h22
    dsimp [s] at heq
    have h01 := Int.emod_nonneg (a1 * (q2' : ℤ) * (p1.1 : ℤ) + a2 * (q1' : ℤ) * (p1.2 : ℤ) + m) (by omega : (q : ℤ) ≠ 0)
    have h02 := Int.emod_nonneg (a1 * (q2' : ℤ) * (p2.1 : ℤ) + a2 * (q1' : ℤ) * (p2.2 : ℤ) + m) (by omega : (q : ℤ) ≠ 0)
    have hmod : (a1 * (q2' : ℤ) * (p1.1 : ℤ) + a2 * (q1' : ℤ) * (p1.2 : ℤ) + m) % (q : ℤ) =
        (a1 * (q2' : ℤ) * (p2.1 : ℤ) + a2 * (q1' : ℤ) * (p2.2 : ℤ) + m) % (q : ℤ) := by omega
    have hdvd_q : (q : ℤ) ∣
        a1 * (q2' : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) + a2 * (q1' : ℤ) * ((p1.2 : ℤ) - (p2.2 : ℤ)) := by
      have hsub := int_dvd_sub_of_emod_eq hmod
      have : (a1 * (q2' : ℤ) * (p1.1 : ℤ) + a2 * (q1' : ℤ) * (p1.2 : ℤ) + m) -
          (a1 * (q2' : ℤ) * (p2.1 : ℤ) + a2 * (q1' : ℤ) * (p2.2 : ℤ) + m) =
          a1 * (q2' : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) + a2 * (q1' : ℤ) * ((p1.2 : ℤ) - (p2.2 : ℤ)) := by ring
      rwa [this] at hsub
    have hq2'_dvd_q : (q2' : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast (⟨q1, by rw [mul_comm, hq_prod]⟩ : q2' ∣ q)
    have hq2'_dvd_term : (q2' : ℤ) ∣ a2 * (q1' : ℤ) * ((p1.2 : ℤ) - (p2.2 : ℤ)) := by
      have hsum := hq2'_dvd_q.trans hdvd_q
      have hfirst : (q2' : ℤ) ∣ a1 * (q2' : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) :=
        ⟨a1 * ((p1.1 : ℤ) - (p2.1 : ℤ)), by ring⟩
      exact (dvd_add_right hfirst).mp hsum
    have hcop_q2'_a2 : IsCoprime (q2' : ℤ) a2 :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop2.symm.coprime_dvd_left ⟨g, by rw [hq2g]⟩)
    have hcop_q2'_q1' : IsCoprime (q2' : ℤ) (q1' : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_q1'q2'.symm)
    have hq2'_dvd_diff2 : (q2' : ℤ) ∣ ((p1.2 : ℤ) - (p2.2 : ℤ)) :=
      (hcop_q2'_a2.mul_right hcop_q2'_q1').dvd_of_dvd_mul_left hq2'_dvd_term
    have hp2_eq : p1.2 = p2.2 := by
      rcases hq2'_dvd_diff2 with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    rw [hp2_eq, sub_self, mul_zero, add_zero] at hdvd_q
    have hq_eqZ : (q : ℤ) = (q1 : ℤ) * (q2' : ℤ) := by exact_mod_cast hq_prod.symm
    rw [hq_eqZ] at hdvd_q
    have hq1_dvd : (q1 : ℤ) ∣ a1 * ((p1.1 : ℤ) - (p2.1 : ℤ)) := by
      rcases hdvd_q with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      apply mul_right_cancel₀ (by omega : (q2' : ℤ) ≠ 0)
      linarith
    have hcop_q1_a1 : IsCoprime (q1 : ℤ) a1 :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop1.symm)
    have hq1_dvd_diff1 : (q1 : ℤ) ∣ ((p1.1 : ℤ) - (p2.1 : ℤ)) :=
      hcop_q1_a1.dvd_of_dvd_mul_left hq1_dvd
    have hp1_eq : p1.1 = p2.1 := by
      rcases hq1_dvd_diff1 with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    exact Prod.ext hp1_eq hp2_eq
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    set num : ℤ := a1 * (q2' : ℤ) * (p.1 : ℤ) + a2 * (q1' : ℤ) * (p.2 : ℤ) + m
    set k : ℤ := num / (q : ℤ)
    refine ⟨k, ?_⟩
    have hdiv : (q : ℤ) * k + (s p : ℤ) = num := by
      have h0 := Int.emod_nonneg num (by omega : (q : ℤ) ≠ 0)
      have h1 := Int.mul_ediv_add_emod num (q : ℤ)
      have h2 : (s p : ℤ) = num % (q : ℤ) := by
        dsimp [s]; exact Int.toNat_of_nonneg h0
      dsimp [k]; linarith
    have hfrac1 : (a1 : ℝ) * (q2' : ℝ) / (q : ℝ) = (a1 : ℝ) / (q1 : ℝ) := by
      have h1 : (q : ℝ) = (q1 : ℝ) * (q2' : ℝ) := by exact_mod_cast hq_prod.symm
      rw [h1]; field_simp [hq1posR.ne', hq2'posR.ne']
    have hfrac2 : (a2 : ℝ) * (q1' : ℝ) / (q : ℝ) = (a2 : ℝ) / (q2 : ℝ) := by
      have h1 : (q : ℝ) = (q1' : ℝ) * (q2 : ℝ) := by exact_mod_cast hq_prod2.symm
      have hq1'ne : (q1' : ℝ) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at h1; linarith
      rw [h1]; field_simp [hq2posR.ne', hq1'ne]
    have hdivR : (s p : ℝ) / (q : ℝ) + (k : ℝ) =
        (a1 : ℝ) / (q1 : ℝ) * (p.1 : ℝ) + (a2 : ℝ) / (q2 : ℝ) * (p.2 : ℝ) + (m : ℝ) / (q : ℝ) := by
      have h1 : (q : ℝ) * (k : ℝ) + (s p : ℝ) =
          (a1 : ℝ) * (q2' : ℝ) * (p.1 : ℝ) + (a2 : ℝ) * (q1' : ℝ) * (p.2 : ℝ) + (m : ℝ) := by
        exact_mod_cast hdiv
      calc (s p : ℝ) / (q : ℝ) + (k : ℝ)
          = ((q : ℝ) * (k : ℝ) + (s p : ℝ)) / (q : ℝ) := by field_simp [hqposR.ne']; ring
        _ = ((a1 : ℝ) * (q2' : ℝ) * (p.1 : ℝ) + (a2 : ℝ) * (q1' : ℝ) * (p.2 : ℝ) + (m : ℝ)) / (q : ℝ) := by rw [h1]
        _ = (a1 : ℝ) * (q2' : ℝ) / (q : ℝ) * (p.1 : ℝ) +
            (a2 : ℝ) * (q1' : ℝ) / (q : ℝ) * (p.2 : ℝ) + (m : ℝ) / (q : ℝ) := by ring
        _ = (a1 : ℝ) / (q1 : ℝ) * (p.1 : ℝ) + (a2 : ℝ) / (q2 : ℝ) * (p.2 : ℝ) + (m : ℝ) / (q : ℝ) := by
            rw [hfrac1, hfrac2]
    have hdiff : (t1 * ((u0 + (p.1 : ℤ) : ℤ) : ℝ) + t2 * ((v0 + (p.2 : ℤ) : ℤ) : ℝ)) -
        ((s p : ℝ) / (q : ℝ) + (k : ℝ)) =
        (t1 - (a1 : ℝ) / (q1 : ℝ)) * (p.1 : ℝ) +
        (t2 - (a2 : ℝ) / (q2 : ℝ)) * (p.2 : ℝ) + (c - (m : ℝ) / (q : ℝ)) := by
      rw [hdivR]; dsimp [c]; push_cast; ring
    rw [hdiff]
    have h1 : |(t1 - (a1 : ℝ) / (q1 : ℝ)) * (p.1 : ℝ)| ≤ 1 / (K : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1)]
      have hp1le : (p.1 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hp1.le
      calc |t1 - (a1 : ℝ) / (q1 : ℝ)| * (p.1 : ℝ)
          ≤ (1 / ((q1 : ℝ) * (K : ℝ))) * (q1 : ℝ) :=
            mul_le_mul happrox1 hp1le (Nat.cast_nonneg (α := ℝ) p.1) (by positivity)
        _ = 1 / (K : ℝ) := by field_simp [hq1posR.ne', hKposR.ne']
    have h2 : |(t2 - (a2 : ℝ) / (q2 : ℝ)) * (p.2 : ℝ)| ≤ 1 / (K : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.2)]
      have hp2le : (p.2 : ℝ) ≤ (q2 : ℝ) := by
        have : p.2 ≤ q2 := hp2.le.trans (Nat.div_le_self q2 g)
        exact_mod_cast this
      calc |t2 - (a2 : ℝ) / (q2 : ℝ)| * (p.2 : ℝ)
          ≤ (1 / ((q2 : ℝ) * (K : ℝ))) * (q2 : ℝ) :=
            mul_le_mul happrox2 hp2le (Nat.cast_nonneg (α := ℝ) p.2) (by positivity)
        _ = 1 / (K : ℝ) := by field_simp [hq2posR.ne', hKposR.ne']
    have h3 : |c - (m : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
      have hround : |(q : ℝ) * c - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hrew : c - (m : ℝ) / (q : ℝ) = ((q : ℝ) * c - (m : ℝ)) / (q : ℝ) := by
        field_simp [hqposR.ne']
      rw [hrew, abs_div, abs_of_pos hqposR, div_le_iff₀ hqposR]
      have : 1 / (2 * (q : ℝ)) * (q : ℝ) = 1 / 2 := by field_simp [hqposR.ne']
      linarith
    have h2K : 2 / (K : ℝ) ≤ 1 / (2 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hKposR (by positivity)]
      have : 4 * (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast h4qK
      linarith
    have htri1 := abs_add_le
      ((t1 - (a1 : ℝ) / (q1 : ℝ)) * (p.1 : ℝ) + (t2 - (a2 : ℝ) / (q2 : ℝ)) * (p.2 : ℝ))
      (c - (m : ℝ) / (q : ℝ))
    have htri2 := abs_add_le
      ((t1 - (a1 : ℝ) / (q1 : ℝ)) * (p.1 : ℝ)) ((t2 - (a2 : ℝ) / (q2 : ℝ)) * (p.2 : ℝ))
    have hsum_frac : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) ≤ 3 / (2 * (q : ℝ)) := by
      rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]; norm_num
    have h12 : 1 / (K : ℝ) + 1 / (K : ℝ) = 2 / (K : ℝ) := by ring
    linarith

/-- 2D CRT-rectangle Vinogradov spacing lemma for `q = Nat.lcm q1 q2` when `4 * q ≤ K`. -/
lemma vinogradov_2d_crt_spacing {t1 t2 : ℝ} {q1 q2 K : ℕ} {a1 a2 : ℤ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hK : 1 ≤ K)
    (hcop1 : Nat.Coprime a1.natAbs q1) (hcop2 : Nat.Coprime a2.natAbs q2)
    (happrox1 : |t1 - (a1 : ℝ) / (q1 : ℝ)| ≤ 1 / ((q1 : ℝ) * (K : ℝ)))
    (happrox2 : |t2 - (a2 : ℝ) / (q2 : ℝ)| ≤ 1 / ((q2 : ℝ) * (K : ℝ)))
    (h4qK : 4 * Nat.lcm q1 q2 ≤ K)
    {H : ℝ} (hH : 0 ≤ H) (m0 n0 : ℤ) (L1 L2 : ℕ) :
    ∑ w1 ∈ Finset.Ico m0 (m0 + (L1 : ℤ)), ∑ w2 ∈ Finset.Ico n0 (n0 + (L2 : ℤ)),
        geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) ≤
      ((L1 : ℝ) / (q1 : ℝ) + 1) * ((L2 : ℝ) / ((q2 / Nat.gcd q1 q2 : ℕ) : ℝ) + 1) *
        (5 * H + 2 * (Nat.lcm q1 q2 : ℝ) * (Real.log (Nat.lcm q1 q2 : ℝ) + 1)) := by
  set g : ℕ := Nat.gcd q1 q2
  set q : ℕ := Nat.lcm q1 q2
  set q2' : ℕ := q2 / g
  have hq2g : q2' * g = q2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q1 q2)
  have hq2'_pos : 1 ≤ q2' :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hq2g; omega
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hq1posR : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2'posR : (0 : ℝ) < (q2' : ℝ) := by exact_mod_cast hq2'_pos
  have hrect : ∀ u0 v0 : ℤ,
      ∑ r1 ∈ Finset.range q1, ∑ r2 ∈ Finset.range q2',
        geomCap H (t1 * ((u0 + (r1 : ℤ) : ℤ) : ℝ) + t2 * ((v0 + (r2 : ℤ) : ℤ) : ℝ)) ≤
        5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
    fun u0 v0 => vinogradov_2d_crt_block hq1 hq2 hK hcop1 hcop2 happrox1 happrox2 h4qK hH u0 v0
  -- Tile Ico m0 (m0 + L1) × Ico n0 (n0 + L2) by B1 × B2 rectangles of size q1 × q2'
  set B1 : ℕ := L1 / q1 + 1
  set B2 : ℕ := L2 / q2' + 1
  have hcover1 : Finset.Ico m0 (m0 + (L1 : ℤ)) ⊆
      ((Finset.range B1) ×ˢ (Finset.range q1)).image
        (fun p => m0 + (p.1 : ℤ) * (q1 : ℤ) + (p.2 : ℤ)) := by
    intro w1 hw1
    rcases Finset.mem_Ico.mp hw1 with ⟨ha, hb⟩
    set idx : ℕ := (w1 - m0).toNat
    have hidx_eq : (idx : ℤ) = w1 - m0 := by dsimp [idx]; omega
    have hidx : idx < L1 := by omega
    rw [Finset.mem_image]
    refine ⟨(idx / q1, idx % q1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr (Nat.mod_lt idx (by omega))⟩, ?_⟩
    · dsimp [B1]; have := Nat.div_le_div_right hidx.le (c := q1); omega
    · have hdm : ((idx / q1 : ℕ) : ℤ) * (q1 : ℤ) + ((idx % q1 : ℕ) : ℤ) = (idx : ℤ) := by
        have h' : idx / q1 * q1 + idx % q1 = idx := by rw [mul_comm]; exact Nat.div_add_mod idx q1
        exact_mod_cast h'
      linarith
  have hcover2 : Finset.Ico n0 (n0 + (L2 : ℤ)) ⊆
      ((Finset.range B2) ×ˢ (Finset.range q2')).image
        (fun p => n0 + (p.1 : ℤ) * (q2' : ℤ) + (p.2 : ℤ)) := by
    intro w2 hw2
    rcases Finset.mem_Ico.mp hw2 with ⟨ha, hb⟩
    set idx : ℕ := (w2 - n0).toNat
    have hidx_eq : (idx : ℤ) = w2 - n0 := by dsimp [idx]; omega
    have hidx : idx < L2 := by omega
    rw [Finset.mem_image]
    refine ⟨(idx / q2', idx % q2'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr (Nat.mod_lt idx (by omega))⟩, ?_⟩
    · dsimp [B2]; have := Nat.div_le_div_right hidx.le (c := q2'); omega
    · have hdm : ((idx / q2' : ℕ) : ℤ) * (q2' : ℤ) + ((idx % q2' : ℕ) : ℤ) = (idx : ℤ) := by
        have h' : idx / q2' * q2' + idx % q2' = idx := by rw [mul_comm]; exact Nat.div_add_mod idx q2'
        exact_mod_cast h'
      linarith
  have hinj1 := tile_map_inj
  have hB1_le : (B1 : ℝ) ≤ (L1 : ℝ) / (q1 : ℝ) + 1 := by
    dsimp [B1]
    have hdiv : ((L1 / q1 : ℕ) : ℝ) ≤ (L1 : ℝ) / (q1 : ℝ) := by
      rw [le_div_iff₀ hq1posR]; exact_mod_cast Nat.div_mul_le_self L1 q1
    push_cast; linarith
  have hB2_le : (B2 : ℝ) ≤ (L2 : ℝ) / (q2' : ℝ) + 1 := by
    dsimp [B2]
    have hdiv : ((L2 / q2' : ℕ) : ℝ) ≤ (L2 : ℝ) / (q2' : ℝ) := by
      rw [le_div_iff₀ hq2'posR]; exact_mod_cast Nat.div_mul_le_self L2 q2'
    push_cast; linarith
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
  calc ∑ w1 ∈ Finset.Ico m0 (m0 + (L1 : ℤ)), ∑ w2 ∈ Finset.Ico n0 (n0 + (L2 : ℤ)),
          geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ))
      ≤ ∑ w1 ∈ ((Finset.range B1) ×ˢ (Finset.range q1)).image
            (fun p => m0 + (p.1 : ℤ) * (q1 : ℤ) + (p.2 : ℤ)),
          ∑ w2 ∈ ((Finset.range B2) ×ˢ (Finset.range q2')).image
            (fun p => n0 + (p.1 : ℤ) * (q2' : ℤ) + (p.2 : ℤ)),
            geomCap H (t1 * (w1 : ℝ) + t2 * (w2 : ℝ)) := by
        refine (Finset.sum_le_sum fun w1 _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hcover2 (fun _ _ _ => geomCap_nonneg hH _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hcover1
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => geomCap_nonneg hH _)
    _ = ∑ j1 ∈ Finset.range B1, ∑ r1 ∈ Finset.range q1,
          ∑ j2 ∈ Finset.range B2, ∑ r2 ∈ Finset.range q2',
            geomCap H (t1 * ((m0 + (j1 : ℤ) * (q1 : ℤ) + (r1 : ℤ) : ℤ) : ℝ) +
              t2 * ((n0 + (j2 : ℤ) * (q2' : ℤ) + (r2 : ℤ) : ℤ) : ℝ)) := by
        rw [Finset.sum_image (hinj1 B1 q1 m0 hq1), Finset.sum_product]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.sum_image (hinj1 B2 q2' n0 hq2'_pos), Finset.sum_product]
    _ = ∑ j1 ∈ Finset.range B1, ∑ j2 ∈ Finset.range B2,
          ∑ r1 ∈ Finset.range q1, ∑ r2 ∈ Finset.range q2',
            geomCap H (t1 * (((m0 + (j1 : ℤ) * (q1 : ℤ)) + (r1 : ℤ) : ℤ) : ℝ) +
              t2 * (((n0 + (j2 : ℤ) * (q2' : ℤ)) + (r2 : ℤ) : ℤ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
    _ ≤ ∑ _j1 ∈ Finset.range B1, ∑ _j2 ∈ Finset.range B2,
          (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
        Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => hrect _ _
    _ = (B1 : ℝ) * (B2 : ℝ) * (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L1 : ℝ) / (q1 : ℝ) + 1) * ((L2 : ℝ) / (q2' : ℝ) + 1) *
          (5 * H + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        have hprod := mul_le_mul hB1_le hB2_le (Nat.cast_nonneg B2) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod (by positivity)

/-! ### Section 5: Minor-arc trichotomy and small-modulus inversion -/

/-- Any rational approximation with denominator `1 ≤ q ≤ Q` places `(t1, t2) ∈ [0, 1]^2`
inside `majorUnion Q δ`. -/
lemma mem_majorUnion_of_approx {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q q : ℕ} {δ : ℝ} {a1 a2 : ℤ}
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q)
    (h1 : distToInt (t1 - (a1 : ℝ) / (q : ℝ)) ≤ δ)
    (h2 : distToInt (t2 - (a2 : ℝ) / (q : ℝ)) ≤ δ) :
    (t1, t2) ∈ majorUnion Q δ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  set r1 : ℕ := (a1 % (q : ℤ)).toNat
  set r2 : ℕ := (a2 % (q : ℤ)).toNat
  have hr1_lt : r1 < q := by
    have h0 := Int.emod_nonneg a1 (by omega : (q : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos a1 (by omega : 0 < (q : ℤ))
    omega
  have hr2_lt : r2 < q := by
    have h0 := Int.emod_nonneg a2 (by omega : (q : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos a2 (by omega : 0 < (q : ℤ))
    omega
  have hr1_dist : distToInt (t1 - (r1 : ℝ) / (q : ℝ)) = distToInt (t1 - (a1 : ℝ) / (q : ℝ)) := by
    have hdiv : (a1 : ℝ) / (q : ℝ) = (r1 : ℝ) / (q : ℝ) + ((a1 / (q : ℤ) : ℤ) : ℝ) := by
      have h0 := Int.emod_nonneg a1 (by omega : (q : ℤ) ≠ 0)
      have heq : (q : ℤ) * (a1 / (q : ℤ)) + (r1 : ℤ) = a1 := by
        have := Int.mul_ediv_add_emod a1 (q : ℤ); omega
      have heqR : (q : ℝ) * ((a1 / (q : ℤ) : ℤ) : ℝ) + (r1 : ℝ) = (a1 : ℝ) := by exact_mod_cast heq
      field_simp [hqpos.ne']; linarith
    rw [hdiv, show t1 - ((r1 : ℝ) / (q : ℝ) + ((a1 / (q : ℤ) : ℤ) : ℝ)) =
      (t1 - (r1 : ℝ) / (q : ℝ)) - ((a1 / (q : ℤ) : ℤ) : ℝ) by ring, distToInt_sub_int]
  have hr2_dist : distToInt (t2 - (r2 : ℝ) / (q : ℝ)) = distToInt (t2 - (a2 : ℝ) / (q : ℝ)) := by
    have hdiv : (a2 : ℝ) / (q : ℝ) = (r2 : ℝ) / (q : ℝ) + ((a2 / (q : ℤ) : ℤ) : ℝ) := by
      have h0 := Int.emod_nonneg a2 (by omega : (q : ℤ) ≠ 0)
      have heq : (q : ℤ) * (a2 / (q : ℤ)) + (r2 : ℤ) = a2 := by
        have := Int.mul_ediv_add_emod a2 (q : ℤ); omega
      have heqR : (q : ℝ) * ((a2 / (q : ℤ) : ℤ) : ℝ) + (r2 : ℝ) = (a2 : ℝ) := by exact_mod_cast heq
      field_simp [hqpos.ne']; linarith
    rw [hdiv, show t2 - ((r2 : ℝ) / (q : ℝ) + ((a2 / (q : ℤ) : ℤ) : ℝ)) =
      (t2 - (r2 : ℝ) / (q : ℝ)) - ((a2 / (q : ℤ) : ℤ) : ℝ) by ring, distToInt_sub_int]
  set g : ℕ := Nat.gcd (Nat.gcd r1 r2) q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_r1 : g ∣ r1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left r1 r2)
  have hg_r2 : g ∣ r2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right r1 r2)
  have hg_q : g ∣ q := Nat.gcd_dvd_right _ _
  set q' : ℕ := q / g
  set r1' : ℕ := r1 / g
  set r2' : ℕ := r2 / g
  have hq'_mul : q' * g = q := Nat.div_mul_cancel hg_q
  have hr1'_mul : r1' * g = r1 := Nat.div_mul_cancel hg_r1
  have hr2'_mul : r2' * g = r2 := Nat.div_mul_cancel hg_r2
  have hq'_pos : 1 ≤ q' :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hq'_mul; omega
  have hq'_le : q' ≤ Q := (Nat.div_le_self q g).trans hqQ
  have hr1'_lt : r1' < q' := by nlinarith
  have hr2'_lt : r2' < q' := by nlinarith
  have hgcd1 : Nat.gcd (Nat.gcd r1' r2') q' = 1 := by
    set d := Nat.gcd (Nat.gcd r1' r2') q'
    have hd_r1 : d ∣ r1' := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left r1' r2')
    have hd_r2 : d ∣ r2' := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right r1' r2')
    have hd_q : d ∣ q' := Nat.gcd_dvd_right _ _
    have hdg_r1 : d * g ∣ r1 := by rw [← hr1'_mul]; exact mul_dvd_mul_right hd_r1 g
    have hdg_r2 : d * g ∣ r2 := by rw [← hr2'_mul]; exact mul_dvd_mul_right hd_r2 g
    have hdg_q : d * g ∣ q := by rw [← hq'_mul]; exact mul_dvd_mul_right hd_q g
    have hdg_g : d * g ∣ g := Nat.dvd_gcd (Nat.dvd_gcd hdg_r1 hdg_r2) hdg_q
    have hle : d * g ≤ g := Nat.le_of_dvd hg_pos hdg_g
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    nlinarith
  have hf1 : (r1' : ℝ) / (q' : ℝ) = (r1 : ℝ) / (q : ℝ) := by
    have hq'ne : (q' : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
    have h1 : (q' : ℝ) * (g : ℝ) = (q : ℝ) := by exact_mod_cast hq'_mul
    have h2 : (r1' : ℝ) * (g : ℝ) = (r1 : ℝ) := by exact_mod_cast hr1'_mul
    field_simp [hq'ne, hqpos.ne']; nlinarith
  have hf2 : (r2' : ℝ) / (q' : ℝ) = (r2 : ℝ) / (q : ℝ) := by
    have hq'ne : (q' : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
    have h1 : (q' : ℝ) * (g : ℝ) = (q : ℝ) := by exact_mod_cast hq'_mul
    have h2 : (r2' : ℝ) * (g : ℝ) = (r2 : ℝ) := by exact_mod_cast hr2'_mul
    field_simp [hq'ne, hqpos.ne']; nlinarith
  unfold majorUnion
  rw [Set.mem_iUnion₂]
  refine ⟨(q', r1', r2'), ?_, ?_⟩
  · unfold majorCenters
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨⟨hq'_pos, hq'_le⟩, ⟨by omega, by omega⟩⟩, hr1'_lt, hr2'_lt, hgcd1⟩
  · refine ⟨ht10, ht11, ht20, ht21, ?_, ?_⟩
    · rw [hf1, hr1_dist]; exact h1
    · rw [hf2, hr2_dist]; exact h2

/-- Minor-arc Dirichlet approximation: every `(t1, t2) ∈ [0, 1]^2 \ majorUnion Q δ` has
rational approximations with `1 ≤ q1, q2 ≤ K` and `Q < Nat.lcm q1 q2`. -/
lemma minor_arc_dirichlet {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q K : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ majorUnion Q δ) (hK : 1 ≤ K) (hKδ : 1 / (K : ℝ) ≤ δ) :
    ∃ (q1 q2 : ℕ) (a1 a2 : ℤ),
      1 ≤ q1 ∧ q1 ≤ K ∧ Nat.Coprime a1.natAbs q1 ∧
      |t1 - (a1 : ℝ) / (q1 : ℝ)| ≤ 1 / ((q1 : ℝ) * (K : ℝ)) ∧
      1 ≤ q2 ∧ q2 ≤ K ∧ Nat.Coprime a2.natAbs q2 ∧
      |t2 - (a2 : ℝ) / (q2 : ℝ)| ≤ 1 / ((q2 : ℝ) * (K : ℝ)) ∧
      Q < Nat.lcm q1 q2 := by
  rcases dirichlet_approx_1d t1 hK with ⟨q1, a1, hq1_1, hq1_K, hcop1, ha1⟩
  rcases dirichlet_approx_1d t2 hK with ⟨q2, a2, hq2_1, hq2_K, hcop2, ha2⟩
  refine ⟨q1, q2, a1, a2, hq1_1, hq1_K, hcop1, ha1, hq2_1, hq2_K, hcop2, ha2, ?_⟩
  by_contra hle
  push Not at hle
  set q := Nat.lcm q1 q2
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hd1 : q1 ∣ q := Nat.dvd_lcm_left q1 q2
  have hd2 : q2 ∣ q := Nat.dvd_lcm_right q1 q2
  set c1 : ℕ := q / q1
  set c2 : ℕ := q / q2
  set a1' : ℤ := a1 * (c1 : ℤ)
  set a2' : ℤ := a2 * (c2 : ℤ)
  have hf1 : (a1' : ℝ) / (q : ℝ) = (a1 : ℝ) / (q1 : ℝ) := by
    have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : q1 ≠ 0)
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have ha1' : (a1' : ℝ) = (a1 : ℝ) * (c1 : ℝ) := by
      dsimp [a1']; rw [Int.cast_mul, Int.cast_natCast]
    have h2 : (c1 : ℝ) * (q1 : ℝ) = (q : ℝ) := by
      dsimp [c1]; exact_mod_cast Nat.div_mul_cancel hd1
    rw [ha1', div_eq_div_iff hqR hq1R, mul_assoc, h2]
  have hf2 : (a2' : ℝ) / (q : ℝ) = (a2 : ℝ) / (q2 : ℝ) := by
    have hq2R : (q2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : q2 ≠ 0)
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have ha2' : (a2' : ℝ) = (a2 : ℝ) * (c2 : ℝ) := by
      dsimp [a2']; rw [Int.cast_mul, Int.cast_natCast]
    have h2 : (c2 : ℝ) * (q2 : ℝ) = (q : ℝ) := by
      dsimp [c2]; exact_mod_cast Nat.div_mul_cancel hd2
    rw [ha2', div_eq_div_iff hqR hq2R, mul_assoc, h2]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hq1R : (1 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq1_1
  have hq2R : (1 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hq2_1
  have hd1_le : distToInt (t1 - (a1' : ℝ) / (q : ℝ)) ≤ δ := by
    rw [hf1]
    calc distToInt (t1 - (a1 : ℝ) / (q1 : ℝ))
        ≤ |(t1 - (a1 : ℝ) / (q1 : ℝ)) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |t1 - (a1 : ℝ) / (q1 : ℝ)| := by simp
      _ ≤ 1 / ((q1 : ℝ) * (K : ℝ)) := ha1
      _ ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hKpos (by nlinarith)
      _ ≤ δ := hKδ
  have hd2_le : distToInt (t2 - (a2' : ℝ) / (q : ℝ)) ≤ δ := by
    rw [hf2]
    calc distToInt (t2 - (a2 : ℝ) / (q2 : ℝ))
        ≤ |(t2 - (a2 : ℝ) / (q2 : ℝ)) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |t2 - (a2 : ℝ) / (q2 : ℝ)| := by simp
      _ ≤ 1 / ((q2 : ℝ) * (K : ℝ)) := ha2
      _ ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hKpos (by nlinarith)
      _ ≤ δ := hKδ
  exact hminor (mem_majorUnion_of_approx ht10 ht11 ht20 ht21 hq_pos hle hd1_le hd2_le)

/-- Small-modulus frequency lower bound: for any primary `k` with `qnorm k ≤ Q`, on the minor arcs
`(t1, t2) ∉ majorUnion Q δ` the two dual frequencies `θ1 k` and `θ2 k` cannot both be close to `ℤ`. -/
lemma small_modulus_freq_lower_bound {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ majorUnion Q δ)
    {k : QGold} (hk : k ∈ qPrimaryBall Q) :
    Real.sqrt (qnorm k : ℝ) * δ / 12 <
      max (distToInt (t1 * (k.re : ℝ) + t2 * (k.im : ℝ)))
          (distToInt (t1 * (k.im : ℝ) + t2 * ((k.re + 2 * k.im : ℤ) : ℝ))) := by
  rcases mem_qPrimaryBall.mp hk with ⟨hk_prim, hkQ⟩
  set θ1 : ℝ := t1 * (k.re : ℝ) + t2 * (k.im : ℝ)
  set θ2 : ℝ := t1 * (k.im : ℝ) + t2 * ((k.re + 2 * k.im : ℤ) : ℝ)
  set η : ℝ := max (distToInt θ1) (distToInt θ2)
  set d : ℕ := qnorm k
  have hd_pos : 1 ≤ d := (qnorm_pos_iff k).mpr hk_prim.ne_zero
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsr_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
  by_contra hle
  push Not at hle
  -- Matrix inversion using det = k.norm = d
  have hnorm_eq : (k.norm : ℝ) = (d : ℝ) := by
    rw [← emb1_mul_emb2, ← hk_prim.isTP.norm_eq_qnorm]
  have hdet : (k.re : ℝ) * ((k.re : ℝ) + 2 * (k.im : ℝ)) - (k.im : ℝ) * (k.im : ℝ) = (d : ℝ) := by
    have hdef : (k.norm : ℝ) = (k.re : ℝ) ^ 2 + 2 * (k.re : ℝ) * (k.im : ℝ) - (k.im : ℝ) ^ 2 := by
      rw [QuadraticAlgebra.norm_def]; push_cast; ring
    linarith
  set n1 : ℤ := round θ1
  set n2 : ℤ := round θ2
  have hε1 : |θ1 - (n1 : ℝ)| ≤ η := le_max_left _ _
  have hε2 : |θ2 - (n2 : ℝ)| ≤ η := le_max_right _ _
  set a1 : ℤ := (k.re + 2 * k.im) * n1 - k.im * n2
  set a2 : ℤ := -k.im * n1 + k.re * n2
  obtain ⟨hre_bd, him_bd⟩ := hk_prim.coord_bounds
  have him3 : |(k.im : ℝ)| ≤ 5/2 * Real.sqrt (d : ℝ) := by
    obtain ⟨_, _, _, h1lt⟩ := hk_prim.emb_bounds
    have he : emb1 k ≤ 6 * Real.sqrt (d : ℝ) := by
      have hφ : phi ^ 2 < 6 := by rw [phi_sq]; unfold phi; linarith [sqrt8_lt_three]
      exact h1lt.le.trans (mul_le_mul_of_nonneg_right hφ.le hsr_pos.le)
    have hus : (5/2:ℝ) < Real.sqrt 8 := by nlinarith [sqrt8_sq,sqrt8_pos]
    rw [im_eq_emb_sub,abs_div,abs_of_pos sqrt8_pos,abs_of_nonneg (sub_nonneg.mpr hk_prim.2.1),
      div_le_iff₀ sqrt8_pos]
    nlinarith [hk_prim.emb2_pos]
  have hid1 : (d : ℝ) * t1 - (a1 : ℝ) =
      ((k.re : ℝ) + 2 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ)) := by
    dsimp [a1, θ1, θ2]; push_cast
    linear_combination -t1 * hdet
  have hid2 : (d : ℝ) * t2 - (a2 : ℝ) =
      -(k.im : ℝ) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ)) := by
    dsimp [a2, θ1, θ2]; push_cast
    linear_combination -t2 * hdet
  have hη_nn : 0 ≤ η := (distToInt_nonneg θ1).trans (le_max_left _ _)
  have habs1 : |(d : ℝ) * t1 - (a1 : ℝ)| ≤ 12 * Real.sqrt (d : ℝ) * η := by
    rw [hid1]
    calc |((k.re : ℝ) + 2 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ))|
        ≤ |((k.re : ℝ) + 2 * (k.im : ℝ)) * (θ1 - (n1 : ℝ))| + |(k.im : ℝ) * (θ2 - (n2 : ℝ))| :=
          abs_sub _ _
      _ = |(k.re : ℝ) + 2 * (k.im : ℝ)| * |θ1 - (n1 : ℝ)| + |(k.im : ℝ)| * |θ2 - (n2 : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (|(k.re : ℝ)| + |2 * (k.im : ℝ)|) * η + |(k.im : ℝ)| * η := by
          have h1 := mul_le_mul (abs_add_le (k.re : ℝ) (2 * (k.im : ℝ))) hε1 (abs_nonneg _)
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
          have h2 := mul_le_mul_of_nonneg_left hε2 (abs_nonneg (k.im : ℝ))
          linarith
      _ ≤ 12 * Real.sqrt (d : ℝ) * η := by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
          nlinarith [mul_nonneg hsr_pos.le hη_nn]
  have habs2 : |(d : ℝ) * t2 - (a2 : ℝ)| ≤ 12 * Real.sqrt (d : ℝ) * η := by
    rw [hid2]
    calc |-(k.im : ℝ) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))|
        ≤ |-(k.im : ℝ) * (θ1 - (n1 : ℝ))| + |(k.re : ℝ) * (θ2 - (n2 : ℝ))| := abs_add_le _ _
      _ = |(k.im : ℝ)| * |θ1 - (n1 : ℝ)| + |(k.re : ℝ)| * |θ2 - (n2 : ℝ)| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |(k.im : ℝ)| * η + |(k.re : ℝ)| * η := by
          have h1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg (k.im : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hε2 (abs_nonneg (k.re : ℝ))
          linarith
      _ ≤ 12 * Real.sqrt (d : ℝ) * η := by nlinarith [abs_nonneg (k.im : ℝ), abs_nonneg (k.re : ℝ)]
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

end QGold2Mitsui
