import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIISmoothComparisonFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPrimeGrossenFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIFejerProfileFI

/-!
# Type II Angular Fourier Comparison Bound (FI 1998 Stack A.4b / Stack B)

Combines the quarter-circle Fejér approximation and sector lattice count (`TypeIIFejerProfileFI`)
with prime-factored Gaussian Grössencharacter cancellation (`TypeIIPrimeGrossenFI`) to prove
`angular_comparison_bound_FI`: for `δ ∈ (0, 1/40]` and all sufficiently large `x`,
```
|∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
    (fiLocalSmoothInnerSum (1 / (Real.log x)^44) D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)|
  ≤ (1 / 2) * (x^(3/4) / (Real.log x)^20).
```
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Pointwise Angular Density Identity and Unit Collapse Bijection -/

private lemma gtoC_re (u : GaussianInt) : ((u : ℂ)).re = (u.re : ℝ) := by
  unfold GaussianInt.toComplex; simp

private lemma gtoC_im (u : GaussianInt) : ((u : ℂ)).im = (u.im : ℝ) := by
  unfold GaussianInt.toComplex; simp

private lemma norm_toComplex_eq_sqrt_norm (u : GaussianInt) :
    ‖(u : ℂ)‖ = Real.sqrt (u.norm : ℝ) := by
  have hsq : ‖(u : ℂ)‖ ^ 2 = (u.norm : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gnorm_eq, gtoC_re, gtoC_im]
    push_cast; ring
  have hnn : 0 ≤ (u.norm : ℝ) := by exact_mod_cast gnorm_nonneg u
  rw [← Real.sqrt_sq (norm_nonneg (u : ℂ)), hsq]

private lemma arg_mem_Ioo_of_re_im_pos {u : GaussianInt} (hre : 1 ≤ u.re) (him : 1 ≤ u.im) :
    0 < Complex.arg (u : ℂ) ∧ Complex.arg (u : ℂ) < Real.pi / 2 := by
  have hreR : (0 : ℝ) < ((u : ℂ)).re := by rw [gtoC_re]; exact_mod_cast (by omega : 0 < u.re)
  have himR : (0 : ℝ) < ((u : ℂ)).im := by rw [gtoC_im]; exact_mod_cast (by omega : 0 < u.im)
  have hu_ne : (u : ℂ) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hreR; linarith
  have hnorm_pos : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr hu_ne
  have hcos_pos : 0 < Real.cos (Complex.arg (u : ℂ)) := by
    rw [Complex.cos_arg hu_ne]; positivity
  have hsin_pos : 0 < Real.sin (Complex.arg (u : ℂ)) := by
    rw [Complex.sin_arg]; positivity
  have hmem := Complex.arg_mem_Ioc (u : ℂ)
  constructor
  · by_contra hle; push Not at hle
    have hsin_le : Real.sin (Complex.arg (u : ℂ)) ≤ 0 := by
      have h1 : Real.sin (-Complex.arg (u : ℂ)) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hmem.1])
      rw [Real.sin_neg] at h1; linarith
    linarith
  · by_contra hge; push Not at hge
    have hcos_le : Real.cos (Complex.arg (u : ℂ)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (hmem.2.trans (by linarith [Real.pi_pos]))
    linarith

private lemma local_sub_smooth_term_eq {δ_ang : ℝ} (hδ : 0 < δ_ang)
    (α : ℕ → ℝ) {w z : GaussianInt} (hcomp : IsCompPair w z) :
    (if δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ)
      then α z.norm.toNat / (2 * Real.sqrt ((w * z).im : ℝ))
      else 0) -
      α z.norm.toNat * (3 * fiIntegral / Real.pi) * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) =
      α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) - 3 * fiIntegral / Real.pi) := by
  rcases hcomp with ⟨_, hre1, him1, _⟩
  set u : GaussianInt := w * z
  set N : ℝ := (u.norm : ℝ)
  set θ : ℝ := Complex.arg (u : ℂ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    have : 1 ≤ u.norm := by rw [gnorm_eq]; nlinarith
    exact_mod_cast (by omega : 0 < u.norm)
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hnorm_u : ‖(u : ℂ)‖ = Real.sqrt N := norm_toComplex_eq_sqrt_norm u
  have hsin_eq : Real.sin θ = (u.im : ℝ) / Real.sqrt N := by
    dsimp only [θ]
    rw [Complex.sin_arg, gtoC_im, hnorm_u]
  have him_eq : (u.im : ℝ) = Real.sin θ * Real.sqrt N := by
    rw [hsin_eq, div_mul_cancel₀ _ hsqN_pos.ne']
  have hiff : δ_ang * Real.sqrt N ≤ (u.im : ℝ) ↔ δ_ang ≤ Real.sin θ := by
    rw [him_eq, mul_le_mul_iff_left₀ hsqN_pos]
  have hpow4 : (Real.sqrt (Real.sqrt N))⁻¹ = N ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  unfold sharpAngDensity
  by_cases hcond : δ_ang * Real.sqrt N ≤ (u.im : ℝ)
  · have hsin_ge : δ_ang ≤ Real.sin θ := hiff.mp hcond
    simp only [hcond, hsin_ge, ↓reduceIte]
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hδ hsin_ge
    have hsq_im : Real.sqrt (u.im : ℝ) = Real.sqrt (Real.sin θ) * Real.sqrt (Real.sqrt N) := by
      rw [him_eq, Real.sqrt_mul hsin_pos.le]
    have hterm : α z.norm.toNat / (2 * Real.sqrt (u.im : ℝ)) =
        α z.norm.toNat * N ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt (Real.sin θ))) := by
      rw [hsq_im, ← hpow4]
      have h1 : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsin_pos).ne'
      have h2 : Real.sqrt (Real.sqrt N) ≠ 0 := (Real.sqrt_pos.mpr hsqN_pos).ne'
      field_simp [h1, h2]
    rw [hterm]; ring
  · have hsin_lt : ¬ δ_ang ≤ Real.sin θ := fun h => hcond (hiff.mpr h)
    simp only [hcond, hsin_lt, ↓reduceIte]; ring

private lemma isPrimitive_mul_unit_iff {u : GaussianIntˣ} {z : GaussianInt} :
    IsPrimitive ((u : GaussianInt) * z) ↔ IsPrimitive z := by
  have hgcd : ∀ (v : GaussianIntˣ) (x : GaussianInt), Int.gcd ((v : GaussianInt) * x).re ((v : GaussianInt) * x).im =
      Int.gcd x.re x.im := by
    intro v x
    rcases gaussian_unit_cases v with hv | hv | hv | hv
    · rw [hv, one_mul]
    · rw [hv, neg_one_mul]
      change Int.gcd (-x.re) (-x.im) = Int.gcd x.re x.im
      simp [Int.gcd]
    · rw [hv]
      have hr : (⟨0, 1⟩ * x : GaussianInt).re = -x.im := by rw [gmul_re]; ring
      have hi : (⟨0, 1⟩ * x : GaussianInt).im = x.re := by rw [gmul_im]; ring
      rw [hr, hi, Int.gcd, Int.gcd, Int.natAbs_neg, Nat.gcd_comm]
    · rw [hv]
      have hr : (⟨0, -1⟩ * x : GaussianInt).re = x.im := by rw [gmul_re]; ring
      have hi : (⟨0, -1⟩ * x : GaussianInt).im = -x.re := by rw [gmul_im]; ring
      rw [hr, hi, Int.gcd, Int.gcd, Int.natAbs_neg, Nat.gcd_comm]
  unfold IsPrimitive
  rw [hgcd u z]

private lemma norm_unit_mul (u : GaussianIntˣ) (z : GaussianInt) :
    ((u : GaussianInt) * z).norm = z.norm := by
  rw [Zsqrtd.norm_mul]
  rcases gaussian_unit_cases u with hu | hu | hu | hu <;>
    (rw [hu, gnorm_eq]; norm_num)

private lemma exists_unit_firstQuad {x : GaussianInt} (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    ∃ v : GaussianIntˣ, 1 ≤ ((v : GaussianInt) * x).re ∧ 1 ≤ ((v : GaussianInt) * x).im := by
  let ui : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
  by_cases hr : 0 < x.re
  · by_cases hi : 0 < x.im
    · exact ⟨1, by simp; omega, by simp; omega⟩
    · refine ⟨ui, ?_, ?_⟩
      · have : ((ui : GaussianInt) * x).re = -x.im := by rw [gmul_re]; dsimp [ui]; ring
        omega
      · have : ((ui : GaussianInt) * x).im = x.re := by rw [gmul_im]; dsimp [ui]; ring
        omega
  · by_cases hi : 0 < x.im
    · refine ⟨ui⁻¹, ?_, ?_⟩
      · have : ((ui⁻¹ : GaussianIntˣ) * x : GaussianInt).re = x.im := by rw [gmul_re]; dsimp [ui]; ring
        omega
      · have : ((ui⁻¹ : GaussianIntˣ) * x : GaussianInt).im = -x.re := by rw [gmul_im]; dsimp [ui]; ring
        omega
    · refine ⟨-1, ?_, ?_⟩
      · rw [Units.val_neg, Units.val_one, neg_one_mul]; change 1 ≤ -x.re; omega
      · rw [Units.val_neg, Units.val_one, neg_one_mul]; change 1 ≤ -x.im; omega

private lemma unit_eq_one_of_firstQuad {v : GaussianIntˣ} {x : GaussianInt}
    (hx1 : 1 ≤ x.re) (hx2 : 1 ≤ x.im)
    (hvx1 : 1 ≤ ((v : GaussianInt) * x).re) (hvx2 : 1 ≤ ((v : GaussianInt) * x).im) :
    (v : GaussianInt) = 1 := by
  rcases gaussian_unit_cases v with hv | hv | hv | hv
  · exact hv
  · exfalso; rw [hv, neg_one_mul] at hvx1; change 1 ≤ -x.re at hvx1; omega
  · exfalso; rw [hv, gmul_re] at hvx1; dsimp at hvx1; omega
  · exfalso; rw [hv, gmul_im] at hvx2; dsimp at hvx2; omega

private lemma gAngCharM_four_unit (k : ℤ) (v : GaussianIntˣ) :
    gAngCharM (4 * k) (v : GaussianInt) = 1 := by
  have h1 : gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) (v : GaussianInt) = 1 :=
    gGrossenCharM_unit
      ((isCompatibleGrossenChar_mul_four_iff (1 : GaussianChen.GaussianChar 1) k).2 GaussianChen.isEvenChar_one)
      v.isUnit
  have hchar : GaussianChen.gCharEval (1 : GaussianChen.GaussianChar 1) (v : GaussianInt) = 1 := by
    unfold GaussianChen.gCharEval
    exact MulChar.one_apply (GaussianChen.isUnit_gModMk_iff.2 (isCoprime_one_right))
  unfold gGrossenCharM at h1
  rw [hchar, one_mul] at h1
  exact h1

/-- Exact unit-collapse bijection from `z ∈ gBoxAll D₀ D₁, IsCompPair w z` to
`z₀ ∈ gBoxPrimary D₀ D₁, IsPrimitive (w * z₀)` for every frequency `4 * k`. -/
private lemma sum_gBoxAll_isCompPair_exp_eq_primary {D₀ D₁ : ℕ} (hD₀ : 2 ≤ D₀)
    (α : ℕ → ℝ) {w : GaussianInt} (_hw_prim : IsPrimary w) (hw_odd : Odd w.norm) (hw_pos : 1 ≤ w.norm)
    (k : ℤ) :
    (∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp (4 * (k : ℂ) * Complex.I * (Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ))) =
      ((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM (4 * k) w) *
        ∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
          (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) z₀ := by
  rw [Finset.mul_sum]
  -- Map `z ↦ unique primary associate of z`
  have hex : ∀ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
      ∃ z₀ : GaussianInt, Associated z z₀ ∧ IsPrimary z₀ := fun z hz =>
    (exists_unique_primary_associate (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.1).exists
  let toPrim : GaussianInt → GaussianInt := fun z =>
    if h : Odd z.norm then Classical.choose (exists_unique_primary_associate h).exists else 0
  have htoPrim_spec : ∀ {z : GaussianInt} (hz : Odd z.norm),
      Associated z (toPrim z) ∧ IsPrimary (toPrim z) := by
    intro z hz
    simp only [toPrim, hz, ↓reduceDIte]
    exact Classical.choose_spec (exists_unique_primary_associate hz).exists
  refine Finset.sum_bij (fun z _ => toPrim z) ?_ ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_box, hcomp⟩
    rcases mem_gBoxAll_iff.mp hz_box with ⟨hz_prim, hz_odd, hz_lo, hz_hi⟩
    obtain ⟨⟨u, hu⟩, hprim0⟩ := htoPrim_spec hz_odd
    have hzu : toPrim z = (u : GaussianInt) * z := by rw [← hu, mul_comm]
    refine Finset.mem_filter.mpr ⟨mem_gBoxPrimary_iff.mpr ⟨hprim0, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hzu]; exact isPrimitive_mul_unit_iff.mpr hz_prim
    · rw [hzu, norm_unit_mul]; exact hz_odd
    · rw [hzu, norm_unit_mul]; exact hz_lo
    · rw [hzu, norm_unit_mul]; exact hz_hi
    · rw [hzu, show w * ((u : GaussianInt) * z) = (u : GaussianInt) * (w * z) by ring]
      exact isPrimitive_mul_unit_iff.mpr hcomp.1
  · intro z₁ hz₁ z₂ hz₂ heq
    rcases Finset.mem_filter.mp hz₁ with ⟨hb₁, hc₁⟩
    rcases Finset.mem_filter.mp hz₂ with ⟨hb₂, hc₂⟩
    have hass₁ := (htoPrim_spec (mem_gBoxAll_iff.mp hb₁).2.1).1
    have hass₂ := (htoPrim_spec (mem_gBoxAll_iff.mp hb₂).2.1).1
    rw [heq] at hass₁
    rcases hass₁.trans hass₂.symm with ⟨v, hv⟩
    have hv_eq : z₂ = (v : GaussianInt) * z₁ := by rw [← hv, mul_comm]
    have hmul_eq : w * z₂ = (v : GaussianInt) * (w * z₁) := by rw [hv_eq]; ring
    have hv1 : (v : GaussianInt) = 1 :=
      unit_eq_one_of_firstQuad hc₁.2.1 hc₁.2.2.1 (hmul_eq ▸ hc₂.2.1) (hmul_eq ▸ hc₂.2.2.1)
    rw [hv_eq, hv1, one_mul]
  · intro z₀ hz₀
    rcases Finset.mem_filter.mp hz₀ with ⟨hb₀, hprim_wz₀⟩
    rcases mem_gBoxPrimary_iff.mp hb₀ with ⟨hp₀, hpr₀, hodd₀, hlo₀, hhi₀⟩
    have hnorm_wz₀ : 2 ≤ (w * z₀).norm := by
      rw [Zsqrtd.norm_mul]
      have : (2 : ℤ) ≤ z₀.norm := le_trans (by exact_mod_cast hD₀) hlo₀
      nlinarith
    have hre_ne : (w * z₀).re ≠ 0 := by
      intro h0
      have hg : Int.gcd (w * z₀).re (w * z₀).im = 1 := hprim_wz₀
      rw [h0] at hg
      have him1 : (w * z₀).im.natAbs = 1 := by simpa [Int.gcd] using hg
      have him_sq : (w * z₀).im ^ 2 = 1 := by
        have h1 : ((w * z₀).im.natAbs : ℤ) ^ 2 = (w * z₀).im ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
        rw [← h1, him1]; norm_num
      have hnorm1 : (w * z₀).norm = 1 := by rw [gnorm_eq, h0, him_sq]; norm_num
      omega
    have him_ne : (w * z₀).im ≠ 0 := by
      intro h0
      have hg : Int.gcd (w * z₀).re (w * z₀).im = 1 := hprim_wz₀
      rw [h0] at hg
      have hre1 : (w * z₀).re.natAbs = 1 := by simpa [Int.gcd] using hg
      have hre_sq : (w * z₀).re ^ 2 = 1 := by
        have h1 : ((w * z₀).re.natAbs : ℤ) ^ 2 = (w * z₀).re ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
        rw [← h1, hre1]; norm_num
      have hnorm1 : (w * z₀).norm = 1 := by rw [gnorm_eq, h0, hre_sq]; norm_num
      omega
    obtain ⟨v, hv1, hv2⟩ := exists_unit_firstQuad hre_ne him_ne
    let z : GaussianInt := (v : GaussianInt) * z₀
    have hz_odd : Odd z.norm := by dsimp only [z]; rw [norm_unit_mul]; exact hodd₀
    have hwz_eq : w * z = (v : GaussianInt) * (w * z₀) := by dsimp only [z]; ring
    refine ⟨z, Finset.mem_filter.mpr ⟨mem_gBoxAll_iff.mpr ⟨?_, hz_odd, ?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [z]; exact isPrimitive_mul_unit_iff.mpr hpr₀
    · dsimp only [z]; rw [norm_unit_mul]; exact hlo₀
    · dsimp only [z]; rw [norm_unit_mul]; exact hhi₀
    · refine ⟨?_, hwz_eq ▸ hv1, hwz_eq ▸ hv2, ?_⟩
      · rw [hwz_eq]; exact isPrimitive_mul_unit_iff.mpr hprim_wz₀
      · rw [Zsqrtd.norm_mul]; exact hw_odd.mul hz_odd
    · have hass_z : Associated z z₀ := ⟨v⁻¹, by dsimp only [z]; rw [mul_comm, ← mul_assoc]; simp⟩
      have hspec := htoPrim_spec hz_odd
      exact eq_of_associated_primary hspec.2 hp₀ (hspec.1.symm.trans hass_z)
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hb, hcomp⟩
    rcases mem_gBoxAll_iff.mp hb with ⟨_, hz_odd, _, _⟩
    obtain ⟨⟨u, hu⟩, _⟩ := htoPrim_spec hz_odd
    have hzu : toPrim z = (u : GaussianInt) * z := by rw [← hu, mul_comm]
    have hnorm_z : (toPrim z).norm = z.norm := by rw [hzu, norm_unit_mul]
    have hwz_ne : (w * z : GaussianInt) ≠ 0 := by
      intro h0; have := hcomp.2.1; rw [h0] at this; norm_num at this
    have hwzc_ne : ((w * z : GaussianInt) : ℂ) ≠ 0 :=
      (gaussianInt_toComplex_eq_zero_iff (w * z)).not.mpr hwz_ne
    have hexp_eq : Complex.exp (4 * (k : ℂ) * Complex.I * (Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ)) =
        gAngCharM (4 * k) w * gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) (toPrim z) := by
      have h1 : Complex.exp (4 * (k : ℂ) * Complex.I * (Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ)) =
          gAngCharM (4 * k) (w * z) := by
        unfold gAngCharM
        rw [gComplexAngCharM_eq_exp_arg hwzc_ne]
        congr 1; push_cast; ring
      have h2 : gAngCharM (4 * k) (toPrim z) = gAngCharM (4 * k) z := by
        rw [hzu, gAngCharM_mul, gAngCharM_four_unit, one_mul]
      have h3 : gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) (toPrim z) =
          gAngCharM (4 * k) (toPrim z) := by
        unfold gGrossenCharM GaussianChen.gCharEval
        rw [MulChar.one_apply (GaussianChen.isUnit_gModMk_iff.2 isCoprime_one_right), one_mul]
      rw [h1, gAngCharM_mul, h3, h2]
    have hpow_mul : (((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4)) =
        ((w.norm : ℝ) ^ (-(1 : ℝ) / 4)) * ((z.norm : ℝ) ^ (-(1 : ℝ) / 4)) := by
      rw [Zsqrtd.norm_mul, Int.cast_mul, Real.mul_rpow (by exact_mod_cast gnorm_nonneg w)
        (by exact_mod_cast gnorm_nonneg z)]
    rw [hnorm_z, hexp_eq, hpow_mul, Complex.ofReal_mul]
    ring

/-! ### Section 2: Elementary Dyadic Scaling and Asymptotic Threshold Helpers -/

private lemma dyadic_box_scale_le' {x : ℝ} (hx : 0 ≤ x) {D₀ D₁ M₀ M₁ : ℕ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁ : D₁ ≤ 2 * D₀)
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁ : M₁ ≤ 2 * M₀)
    (hDM : D₁ * M₁ ≤ ⌊x⌋₊) :
    (M₁ : ℝ) * (D₁ : ℝ) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) ≤ 2 * x ^ ((3 : ℝ) / 4) := by
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (le_trans hD₀ hD₀₁)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (le_trans hM₀ hM₀₁)
  have hDM_pos : (0 : ℝ) < (D₁ : ℝ) * (M₁ : ℝ) := mul_pos hD₁_pos hM₁_pos
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    exact (by simpa [Nat.cast_mul] using h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
  have hratio : ((D₁ : ℝ) * (M₁ : ℝ)) / 4 ≤ (D₀ : ℝ) * (M₀ : ℝ) := by
    have h1 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁
    have h2 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁
    nlinarith
  have hrpow_le : ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) ≤
      (4 : ℝ) ^ ((1 : ℝ) / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hratio (by norm_num : (-(1 : ℝ) / 4) ≤ 0)
    rw [Real.div_rpow hDM_pos.le (by norm_num : (0 : ℝ) ≤ 4)] at h1
    have h4eq : (4 : ℝ) ^ (-(1 : ℝ) / 4) = ((4 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)]
    rw [h4eq, div_inv_eq_mul, mul_comm (((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4))] at h1
    exact h1
  have h4_le2 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
      _ = (2 : ℝ) ^ ((4 : ℝ) * ((1 : ℝ) / 4)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = 2 := by norm_num
  have hcomb : (M₁ : ℝ) * (D₁ : ℝ) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4) =
      ((D₁ : ℝ) * (M₁ : ℝ)) ^ ((3 : ℝ) / 4) := by
    have h1 : (M₁ : ℝ) * (D₁ : ℝ) = ((D₁ : ℝ) * (M₁ : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one, mul_comm]
    rw [h1, ← Real.rpow_add hDM_pos]; congr 1; ring
  calc (M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)
      ≤ (M₁ : ℝ) * (D₁ : ℝ) * ((4 : ℝ) ^ ((1 : ℝ) / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = (4 : ℝ) ^ ((1 : ℝ) / 4) * ((M₁ : ℝ) * (D₁ : ℝ) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
    _ = (4 : ℝ) ^ ((1 : ℝ) / 4) * ((D₁ : ℝ) * (M₁ : ℝ)) ^ ((3 : ℝ) / 4) := by rw [hcomb]
    _ ≤ 2 * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul h4_le2 (Real.rpow_le_rpow hDM_pos.le hDM_le_x (by norm_num)) (by positivity) (by norm_num)

private lemma dyadic_grossen_scale_le {x : ℝ} (hx : 0 ≤ x) {D₁ M₀ M₁ : ℕ}
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁ : M₁ ≤ 2 * M₀)
    (hDM : D₁ * M₁ ≤ ⌊x⌋₊) :
    (M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (le_trans hM₀ hM₀₁)
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    exact (by simpa [Nat.cast_mul] using h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
  have hratio : (M₁ : ℝ) / 2 ≤ (M₀ : ℝ) := by
    have : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁
    linarith
  have hrpow_le : (M₀ : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hratio (by norm_num : (-(1 : ℝ) / 4) ≤ 0)
    rw [Real.div_rpow hM₁_pos.le (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2eq : (2 : ℝ) ^ (-(1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)]
    rw [h2eq, div_inv_eq_mul, mul_comm ((M₁ : ℝ) ^ (-(1 : ℝ) / 4))] at h1
    exact h1
  have h2_le2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at h1
  have hcomb : (M₁ : ℝ) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4) = (M₁ : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 := (Real.rpow_add hM₁_pos (1 : ℝ) (-(1 : ℝ) / 4)).symm
    rw [Real.rpow_one] at h1
    rw [h1]; congr 1; ring
  calc (M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)
      ≤ (M₁ : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4)) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hM₁_pos.le) (by positivity)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (((D₁ : ℝ) * (M₁ : ℝ)) ^ ((3 : ℝ) / 4)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg D₁) hM₁_pos.le]
        calc _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (((M₁ : ℝ) * (M₁ : ℝ) ^ (-(1 : ℝ) / 4)) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by ring
          _ = _ := by rw [hcomb]; ring
    _ ≤ 2 * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul h2_le2 (Real.rpow_le_rpow (by positivity) hDM_le_x (by norm_num)) (by positivity) (by norm_num)

private lemma arcsin_two_mul_le {δ_ang : ℝ} (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16) :
    Real.arcsin (2 * δ_ang) ≤ 4 * δ_ang := by
  have h4δ_le : 4 * δ_ang ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_ge : 2 * δ_ang ≤ Real.sin (4 * δ_ang) := by
    have hj := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ 4 * δ_ang) h4δ_le
    have hpi : 2 * δ_ang ≤ 2 / Real.pi * (4 * δ_ang) := by
      have h1 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      rw [show 2 / Real.pi * (4 * δ_ang) = (8 / Real.pi) * δ_ang by ring]
      have h2 : (2 : ℝ) ≤ 8 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
      nlinarith
    exact hpi.trans hj
  calc Real.arcsin (2 * δ_ang)
      ≤ Real.arcsin (Real.sin (4 * δ_ang)) := Real.arcsin_le_arcsin hsin_ge
    _ = 4 * δ_ang := Real.arcsin_sin (by linarith [Real.pi_pos]) h4δ_le

/-! ### Section 3: Per-`w` Angular Decomposition Lemmas (Pieces A–D) -/

private lemma per_w_piece_A_le {x δ_ang : ℝ} {D₀ D₁ M₀ : ℕ} {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x) (hδ_eq : δ_ang = 1 / (Real.log x) ^ 44)
    (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22)
    (hD₁_ge1 : 1 ≤ D₁) (hD₁_ge_log88 : (Real.log x) ^ 88 ≤ (D₁ : ℝ))
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hw_ne : w ≠ 0)
    (hnorm_wz_le : ∀ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
      ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) :
    |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
           angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))| ≤
      (18 / (Real.log x) ^ 22) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
  let Sw : Finset GaussianInt := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  let S1 := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
    Real.arcsin δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
    Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.arcsin (2 * δ_ang))
  let S2 := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z ∧
    Real.pi / 2 - δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
    Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.pi / 2)
  have ha1_pos : 0 < Real.arcsin δ_ang := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hδ0 (by linarith)
  have hW1_pos : 0 < Real.arcsin (2 * δ_ang) - Real.arcsin δ_ang := by
    have hlt := Real.arcsin_lt_arcsin (by linarith) (by linarith : δ_ang < 2 * δ_ang) (by linarith)
    linarith
  have hW1_le4 : Real.arcsin (2 * δ_ang) - Real.arcsin δ_ang ≤ 4 * δ_ang := by
    have h1 := arcsin_two_mul_le hδ0 hδ16
    linarith
  have hW1_le_pi4 : Real.arcsin (2 * δ_ang) - Real.arcsin δ_ang ≤ Real.pi / 4 := by
    linarith [hW1_le4, hδ16, Real.pi_gt_three]
  have hcard1 : (S1.card : ℝ) ≤ 16 * δ_ang * (D₁ : ℝ) + 6 * Real.sqrt (D₁ : ℝ) + 2 := by
    have h := card_gBoxAll_sector_le (D₀ := D₀) hD₁_ge1 hw_ne ha1_pos
      (Real.arcsin_le_pi_div_two _) hW1_pos hW1_le_pi4
    have hmul : 4 * (Real.arcsin (2 * δ_ang) - Real.arcsin δ_ang) * (D₁ : ℝ) ≤ 16 * δ_ang * (D₁ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg D₁)
    change (S1.card : ℝ) ≤ _ at h
    linarith [h, hmul]
  have hcard2 : (S2.card : ℝ) ≤ 4 * δ_ang * (D₁ : ℝ) + 6 * Real.sqrt (D₁ : ℝ) + 2 := by
    have h := card_gBoxAll_sector_le (D₀ := D₀) hD₁_ge1 hw_ne
      (by linarith [Real.pi_gt_three, hδ16] : 0 < Real.pi / 2 - δ_ang) le_rfl
      (by linarith : 0 < Real.pi / 2 - (Real.pi / 2 - δ_ang))
      (by linarith [Real.pi_gt_three, hδ16] : Real.pi / 2 - (Real.pi / 2 - δ_ang) ≤ Real.pi / 4)
    rw [sub_sub_cancel] at h
    exact h
  have hcard_union : ((S1 ∪ S2).card : ℝ) ≤ 36 * δ_ang * (D₁ : ℝ) := by
    have hcu : ((S1 ∪ S2).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S1 S2
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (D₁ : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg D₁)]; exact_mod_cast hD₁_ge1
    have hsq_le_δD : Real.sqrt (D₁ : ℝ) ≤ δ_ang * (D₁ : ℝ) := by
      have h1 : (Real.log x) ^ 44 ≤ Real.sqrt (D₁ : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg D₁)]
        calc ((Real.log x) ^ 44) ^ 2 = (Real.log x) ^ 88 := by ring
          _ ≤ (D₁ : ℝ) := hD₁_ge_log88
      have h2 : (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg D₁)).symm
      rw [hδ_eq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc Real.sqrt (D₁ : ℝ) * (Real.log x) ^ 44
          ≤ Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (D₁ : ℝ) := h2.symm
    linarith [hcu, hcard1, hcard2, hsq_ge1, hsq_le_δD]
  have hterm_le : ∀ z ∈ Sw,
      |α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))| ≤
      if z ∈ S1 ∪ S2 then ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)) else 0 := by
    intro z hz
    have hzB := (Finset.mem_filter.mp hz).1
    have hcomp := (Finset.mem_filter.mp hz).2
    have harg := arg_mem_Ioo_of_re_im_pos hcomp.2.1 hcomp.2.2.1
    have hsh := abs_sharp_sub_angProfile_le hδ0 hδ16 harg.1 harg.2
    have hmem_iff : z ∈ S1 ∪ S2 ↔
        (Real.arcsin δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.arcsin (2 * δ_ang)) ∨
        (Real.pi / 2 - δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.pi / 2) := by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨hzB, hcomp, h⟩
        · exact Or.inr ⟨hzB, hcomp, h⟩
    have hwz_nn : 0 ≤ ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg _) _
    rw [abs_mul, abs_mul, abs_of_nonneg hwz_nn]
    split_ifs with hmem
    · have hm := hmem_iff.mp hmem
      simp only [hm, ↓reduceIte] at hsh
      calc |α z.norm.toNat| * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            |sharpAngDensity δ_ang _ - angProfile δ_ang _|
          ≤ 1 * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)) :=
            mul_le_mul (mul_le_mul (hα.bound _) (hnorm_wz_le z hz) hwz_nn zero_le_one)
              hsh (abs_nonneg _) (by positivity)
        _ = ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)) := by ring
    · have hnm : ¬ ((Real.arcsin δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.arcsin (2 * δ_ang)) ∨
        (Real.pi / 2 - δ_ang ≤ Complex.arg ((w * z : GaussianInt) : ℂ) ∧
          Complex.arg ((w * z : GaussianInt) : ℂ) ≤ Real.pi / 2)) := fun h => hmem (hmem_iff.mpr h)
      simp only [hnm, ↓reduceIte] at hsh
      have h0 : |sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
          angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ))| = 0 :=
        le_antisymm hsh (abs_nonneg _)
      rw [h0, mul_zero]
  have hsub_u : S1 ∪ S2 ⊆ Sw := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
  calc |∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
           angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))|
      ≤ ∑ z ∈ Sw, |α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
           angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Sw, if z ∈ S1 ∪ S2 then ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ((S1 ∪ S2).card : ℝ) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang))) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_u,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (36 * δ_ang * (D₁ : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang))) :=
        mul_le_mul_of_nonneg_right hcard_union (by positivity)
    _ = (18 * Real.sqrt δ_ang) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
        have hsq_ne : Real.sqrt δ_ang ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
        have hfrac : δ_ang / Real.sqrt δ_ang = Real.sqrt δ_ang := by
          rw [div_eq_iff hsq_ne, Real.mul_self_sqrt hδ0.le]
        calc (36 * δ_ang * (D₁ : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (1 / (2 * Real.sqrt δ_ang)))
            = (18 * (δ_ang / Real.sqrt δ_ang)) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
          _ = (18 * Real.sqrt δ_ang) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by rw [hfrac]
    _ = (18 / (Real.log x) ^ 22) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
        rw [hsqrt_δ]; ring

private lemma per_w_piece_BC_le {x δ_ang η : ℝ} {K D₀ D₁ M₀ : ℕ} {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x)
    (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22)
    (hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22)
    (hδ_neg_3half : δ_ang ^ (-(3 : ℝ) / 2) = (Real.log x) ^ 66)
    (hη_eq : η = 1 / (Real.log x) ^ 92) (hη0 : 0 < η) (hη_le : η ≤ Real.pi / 4)
    (hK1_ge : (Real.log x) ^ 140 ≤ ((K + 1 : ℕ) : ℝ))
    (hD₁_ge1 : 1 ≤ D₁)
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hnorm_wz_le : ∀ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
      ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) :
    let P_K : ℝ → ℝ := fun θ =>
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ_ang u * fejer4 K (θ - u)
    let avgP : ℝ := (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ_ang u
    |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
           P_K (Complex.arg ((w * z : GaussianInt) : ℂ)))| ≤
      (72 / (Real.log x) ^ 26) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) ∧
    |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (avgP - 3 * fiIntegral / Real.pi)| ≤
      (108 / (Real.log x) ^ 22) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by
  intro P_K avgP
  let Sw : Finset GaussianInt := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  have hSw_card : (Sw.card : ℝ) ≤ 9 * (D₁ : ℝ) := by
    have h1 : Sw.card ≤ (gDisk D₁).card := Finset.card_le_card fun z hz =>
      mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.2
    exact_mod_cast h1.trans (card_gDisk_le D₁ hD₁_ge1)
  constructor
  · have hconv_pt : ∀ θ : ℝ, |angProfile δ_ang θ - P_K θ| ≤ 8 / (Real.log x) ^ 26 := by
      intro θ
      rw [abs_sub_comm]
      have h := fejer4_conv_approx (h := angProfile δ_ang)
        (L := 4 * δ_ang ^ (-(3 : ℝ) / 2)) (M := δ_ang ^ (-(1 : ℝ) / 2))
        (by positivity) (by positivity)
        (angProfile_periodic δ_ang) (angProfile_abs_le hδ0 hδ16)
        (angProfile_lipschitz hδ0 hδ16) K hη0 hη_le θ
      have hterm1 : 4 * δ_ang ^ (-(3 : ℝ) / 2) * η = 4 / (Real.log x) ^ 26 := by
        rw [hδ_neg_3half, hη_eq]; field_simp [hL_pos.ne']
      have hterm2 : 4 * δ_ang ^ (-(1 : ℝ) / 2) / (((K + 1 : ℕ) : ℝ) * η) ≤ 4 / (Real.log x) ^ 26 := by
        rw [hδ_neg_half]
        have hden : (Real.log x) ^ 48 ≤ ((K + 1 : ℕ) : ℝ) * η := by
          rw [hη_eq]
          have hmul := mul_le_mul_of_nonneg_right hK1_ge (by positivity : (0 : ℝ) ≤ 1 / (Real.log x) ^ 92)
          have heq : (Real.log x) ^ 140 * (1 / (Real.log x) ^ 92) = (Real.log x) ^ 48 := by
            field_simp [hL_pos.ne']
          linarith [hmul, heq]
        calc 4 * (Real.log x) ^ 22 / (((K + 1 : ℕ) : ℝ) * η)
            ≤ 4 * (Real.log x) ^ 22 / (Real.log x) ^ 48 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 4 / (Real.log x) ^ 26 := by field_simp [hL_pos.ne']
      have h8 : 4 / (Real.log x) ^ 26 + 4 / (Real.log x) ^ 26 = 8 / (Real.log x) ^ 26 := by ring
      change |P_K θ - angProfile δ_ang θ| ≤ _ at h
      linarith [h, hterm1, hterm2, h8]
    calc _ ≤ ∑ z ∈ Sw, |α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            (angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
             P_K (Complex.arg ((w * z : GaussianInt) : ℂ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ Sw, (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 26)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hwz_nn : 0 ≤ ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg _) _
          rw [abs_mul, abs_mul, abs_of_nonneg hwz_nn]
          calc _ ≤ 1 * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 26) :=
                mul_le_mul (mul_le_mul (hα.bound _) (hnorm_wz_le z hz) hwz_nn zero_le_one)
                  (hconv_pt _) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (Sw.card : ℝ) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 26)) := by simp
      _ ≤ (9 * (D₁ : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (8 / (Real.log x) ^ 26)) :=
          mul_le_mul_of_nonneg_right hSw_card (by positivity)
      _ = (72 / (Real.log x) ^ 26) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
  · have havg_bd : |avgP - 3 * fiIntegral / Real.pi| ≤ 12 / (Real.log x) ^ 22 := by
      have h := abs_avg_angProfile_sub_three_fiIntegral_le hδ0 hδ16
      rw [hsqrt_δ] at h
      calc |avgP - 3 * fiIntegral / Real.pi| ≤ 12 * (1 / (Real.log x) ^ 22) := h
        _ = 12 / (Real.log x) ^ 22 := by ring
    calc _ ≤ ∑ z ∈ Sw, |α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
            (avgP - 3 * fiIntegral / Real.pi)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ Sw, (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (12 / (Real.log x) ^ 22)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hwz_nn : 0 ≤ ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_nonneg (by exact_mod_cast gnorm_nonneg _) _
          rw [abs_mul, abs_mul, abs_of_nonneg hwz_nn]
          calc _ ≤ 1 * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (12 / (Real.log x) ^ 22) :=
                mul_le_mul (mul_le_mul (hα.bound _) (hnorm_wz_le z hz) hwz_nn zero_le_one)
                  havg_bd (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (Sw.card : ℝ) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (12 / (Real.log x) ^ 22)) := by simp
      _ ≤ (9 * (D₁ : ℝ)) * (((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) * (12 / (Real.log x) ^ 22)) :=
          mul_le_mul_of_nonneg_right hSw_card (by positivity)
      _ = (108 / (Real.log x) ^ 22) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring

private lemma per_w_piece_D_le {x δ_ang C_gross : ℝ} {K D₀ D₁ M₀ : ℕ} {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x) (hL_ge200 : (200 : ℝ) ≤ Real.log x)
    (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22)
    (hK_le : (K : ℝ) ≤ (Real.log x) ^ 140)
    (hC_gross : 0 < C_gross)
    (hD₀_ge2 : 2 ≤ D₀) (hM₀ : 1 ≤ M₀)
    (hw_prim : IsPrimary w) (hw_odd : Odd w.norm) (hw_lo : (M₀ : ℤ) ≤ w.norm)
    (hgross : ∀ (k : ℤ), k ≠ 0 → |((4 * k : ℤ) : ℝ)| ≤ (Real.log x) ^ (142 : ℝ) →
      ‖∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
          (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) z₀‖ ≤
        C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (200 : ℝ)) :
    let P_K : ℝ → ℝ := fun θ =>
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ_ang u * fejer4 K (θ - u)
    let avgP : ℝ := (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ_ang u
    |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z),
        α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP)| ≤
      (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
  intro P_K avgP
  have hw_pos : 1 ≤ w.norm := le_trans (by exact_mod_cast hM₀) hw_lo
  let Sw : Finset GaussianInt := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hC_eq : ((∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP) : ℝ) : ℂ) =
      ∑ k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        fejerCoeff (angProfile δ_ang) K k *
          ((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM (4 * k) w) *
            ∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
              (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) z₀ := by
    rw [Complex.ofReal_sum]
    have hinner : ∀ z ∈ Sw,
        ((α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
          (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP) : ℝ) : ℂ) =
        ∑ k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
          fejerCoeff (angProfile δ_ang) K k *
            ((α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (4 * (k : ℂ) * Complex.I * (Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ))) := by
      intro z _
      have hpoly := fejer4_conv_eq_trig_poly (angProfile δ_ang) (angProfile_continuous hδ0 hδ16) K
        (Complex.arg ((w * z : GaussianInt) : ℂ))
      have hsub_poly : ((P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP : ℝ) : ℂ) =
          ∑ k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
            fejerCoeff (angProfile δ_ang) K k *
              Complex.exp (4 * (k : ℂ) * Complex.I * (Complex.arg ((w * z : GaussianInt) : ℂ) : ℂ)) := by
        rw [Complex.ofReal_sub]
        change ((2 / Real.pi * ∫ u in (0 : ℝ)..(Real.pi / 2),
            angProfile δ_ang u * fejer4 K (Complex.arg ((w * z : GaussianInt) : ℂ) - u) : ℝ) : ℂ) -
          (avgP : ℂ) = _
        rw [hpoly, ← Finset.add_sum_erase _ _ h0_mem, fejerCoeff_zero]
        simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        dsimp only [avgP]; ring
      rw [Complex.ofReal_mul, Complex.ofReal_mul, hsub_poly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_gBoxAll_isCompPair_exp_eq_primary hD₀_ge2 α hw_prim hw_odd hw_pos k]
    ring
  have hnorm_lhs : |∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP)| =
      ‖((∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hC_eq]
  have hw_rpow_le : (w.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ (M₀ : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < M₀)) (by exact_mod_cast hw_lo) (by norm_num)
  calc _ ≤ ∑ k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        ‖fejerCoeff (angProfile δ_ang) K k *
          ((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM (4 * k) w) *
            ∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
              (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) z₀‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        ((Real.log x) ^ 22 * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) *
          (C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (200 : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hk_mem : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := (Finset.mem_erase.mp hk).2
        have hfc : ‖fejerCoeff (angProfile δ_ang) K k‖ ≤ (Real.log x) ^ 22 := by
          rw [← hδ_neg_half]
          exact norm_fejerCoeff_le (by positivity) (angProfile_continuous hδ0 hδ16)
            (angProfile_abs_le hδ0 hδ16) K k
        have h4k_le : |((4 * k : ℤ) : ℝ)| ≤ (Real.log x) ^ (142 : ℝ) := by
          rcases Finset.mem_Icc.mp hk_mem with ⟨h1, h2⟩
          have hk_abs : |(k : ℝ)| ≤ (K : ℝ) := abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
          rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h4_le : (4 : ℝ) ≤ (Real.log x) ^ 2 := by
            calc (4 : ℝ) = 2 * 2 := by norm_num
              _ ≤ Real.log x * Real.log x :=
                mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
              _ = (Real.log x) ^ 2 := (sq _).symm
          have hrp : (Real.log x) ^ (142 : ℝ) = (Real.log x) ^ 2 * (Real.log x) ^ 140 := by
            rw [show (142 : ℝ) = ((142 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [hrp]
          exact mul_le_mul h4_le (hk_abs.trans hK_le) (abs_nonneg _) (by positivity)
        have hgr := hgross k hk_ne h4k_le
        have hwang : ‖((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM (4 * k) w)‖ ≤
            (M₀ : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_of_le_one_right (by positivity) (norm_gAngCharM_le_one _ w)).trans hw_rpow_le
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hfc hwang (norm_nonneg _) (by positivity))
          hgr (norm_nonneg _) (by positivity)
    _ = (((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card : ℝ) *
        ((Real.log x) ^ 22 * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) *
          (C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (200 : ℝ))) := by simp
    _ ≤ (2 * (Real.log x) ^ 140) *
        ((Real.log x) ^ 22 * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) *
          (C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (200 : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card = 2 * K := by
          rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]; omega
        have hcardR : (((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card : ℝ) = 2 * (K : ℝ) := by
          rw [hcard]; push_cast; ring
        linarith [hcardR, hK_le]
    _ = (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
        rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hL_pos.ne']

private lemma per_w_angular_diff_le {x δ_ang η C_gross : ℝ} {K D₀ D₁ M₀ : ℕ} {α : ℕ → ℝ} {w : GaussianInt}
    (hL_pos : 0 < Real.log x) (hL_ge200 : (200 : ℝ) ≤ Real.log x)
    (hδ_eq : δ_ang = 1 / (Real.log x) ^ 44) (hδ0 : 0 < δ_ang) (hδ16 : δ_ang ≤ 1 / 16)
    (hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22)
    (hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22)
    (hδ_neg_3half : δ_ang ^ (-(3 : ℝ) / 2) = (Real.log x) ^ 66)
    (hη_eq : η = 1 / (Real.log x) ^ 92) (hη0 : 0 < η) (hη_le : η ≤ Real.pi / 4)
    (hK_le : (K : ℝ) ≤ (Real.log x) ^ 140) (hK1_ge : (Real.log x) ^ 140 ≤ ((K + 1 : ℕ) : ℝ))
    (hC_gross : 0 < C_gross)
    (hD₀_ge2 : 2 ≤ D₀) (hD₁_ge1 : 1 ≤ D₁) (hD₁_ge_log88 : (Real.log x) ^ 88 ≤ (D₁ : ℝ))
    (hM₀ : 1 ≤ M₀)
    (hα : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α)
    (hw_prim : IsPrimary w) (hw_odd : Odd w.norm) (hw_lo : (M₀ : ℤ) ≤ w.norm)
    (hgross : ∀ (k : ℤ), k ≠ 0 → |((4 * k : ℤ) : ℝ)| ≤ (Real.log x) ^ (142 : ℝ) →
      ‖∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
          (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM (1 : GaussianChen.GaussianChar 1) (4 * k) z₀‖ ≤
        C_gross * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ (200 : ℝ)) :
    |fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w| ≤
      (18 / (Real.log x) ^ 22 + 72 / (Real.log x) ^ 26 + 108 / (Real.log x) ^ 22) *
        ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hw_pos : 1 ≤ w.norm := le_trans (by exact_mod_cast hM₀) hw_lo
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, gnorm_eq] at hw_pos; norm_num at hw_pos
  let Sw : Finset GaussianInt := (gBoxAll D₀ D₁).filter (fun z => IsCompPair w z)
  let P_K : ℝ → ℝ := fun θ =>
    (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ_ang u * fejer4 K (θ - u)
  let avgP : ℝ := (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), angProfile δ_ang u
  have hnorm_wz_le : ∀ z ∈ Sw,
      ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) := by
    intro z hz
    have hz_lo := (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.2.1
    have hprod_ge : (D₀ : ℝ) * (M₀ : ℝ) ≤ ((w * z).norm : ℝ) := by
      rw [Zsqrtd.norm_mul, Int.cast_mul]
      have h1 : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hz_lo
      have h2 : (M₀ : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast hw_lo
      calc (D₀ : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) * (D₀ : ℝ) := mul_comm _ _
        _ ≤ (w.norm : ℝ) * (z.norm : ℝ) :=
          mul_le_mul h2 h1 (Nat.cast_nonneg D₀) (le_trans (Nat.cast_nonneg M₀) h2)
    have hDM0_pos : (0 : ℝ) < (D₀ : ℝ) * (M₀ : ℝ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast (by omega : 0 < M₀))
    exact Real.rpow_le_rpow_of_nonpos hDM0_pos hprod_ge (by norm_num)
  have hdiff_eq : fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w =
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))) +
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         P_K (Complex.arg ((w * z : GaussianInt) : ℂ)))) +
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (avgP - 3 * fiIntegral / Real.pi)) +
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP)) := by
    unfold fiLocalSmoothInnerSum fiSmoothInnerSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [local_sub_smooth_term_eq hδ0 α (Finset.mem_filter.mp hz).2]; ring
  have hA_bd := per_w_piece_A_le hL_pos hδ_eq hδ0 hδ16 hsqrt_δ hD₁_ge1 hD₁_ge_log88 hα hw_ne hnorm_wz_le
  obtain ⟨hB_bd, hC_bd⟩ := per_w_piece_BC_le hL_pos hδ0 hδ16 hsqrt_δ hδ_neg_half hδ_neg_3half
    hη_eq hη0 hη_le hK1_ge hD₁_ge1 hα hnorm_wz_le
  have hD_bd := per_w_piece_D_le hL_pos hL_ge200 hδ0 hδ16 hδ_neg_half hK_le hC_gross hD₀_ge2 hM₀
    hw_prim hw_odd hw_lo hgross
  rw [hdiff_eq]
  have htri1 := abs_add_le
    ((∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))) +
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         P_K (Complex.arg ((w * z : GaussianInt) : ℂ)))) +
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (avgP - 3 * fiIntegral / Real.pi)))
    (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (P_K (Complex.arg ((w * z : GaussianInt) : ℂ)) - avgP))
  have htri2 := abs_add_le
    ((∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)))) +
      (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         P_K (Complex.arg ((w * z : GaussianInt) : ℂ)))))
    (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (avgP - 3 * fiIntegral / Real.pi))
  have htri3 := abs_add_le
    (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (sharpAngDensity δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ))))
    (∑ z ∈ Sw, α z.norm.toNat * ((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) *
        (angProfile δ_ang (Complex.arg ((w * z : GaussianInt) : ℂ)) -
         P_K (Complex.arg ((w * z : GaussianInt) : ℂ))))
  have hdist :
      (18 / (Real.log x) ^ 22 + 72 / (Real.log x) ^ 26 + 108 / (Real.log x) ^ 22) *
        ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) =
      (18 / (Real.log x) ^ 22) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (72 / (Real.log x) ^ 26) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
      (108 / (Real.log x) ^ 22) * ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) := by ring
  linarith [htri1, htri2, htri3, hA_bd, hB_bd, hC_bd, hD_bd, hdist]

/-! ### Section 4: Main Angular Comparison Theorem -/

/-- **Type II Angular Fourier Comparison Bound**:
replaces the angle-dependent local smooth inner sum `fiLocalSmoothInnerSum (1 / (log x)^44)` with
the radially-averaged smooth model `fiSmoothInnerSum` up to `(1 / 2) * x^(3/4) / (log x)^20`. -/
theorem angular_comparison_bound_FI :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_ang : ℝ, 16 ≤ X_ang ∧
        ∀ x : ℝ, X_ang ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            (∀ m, |β m| ≤ 1) →
            |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
                (fiLocalSmoothInnerSum (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                 fiSmoothInnerSum D₀ D₁ α w)| ≤
              (1 / 2) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
  intro δ hδ_pos _hδ_le
  obtain ⟨C_gross, hC_gross, hgross⟩ :=
    sum_primeFactored_gBoxPrimary_primitive_mul_grossenM_le 142 200 (by norm_num) (by norm_num)
  let L₀ : ℝ := max 200 (288 * C_gross + 1)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      L₀ ≤ Real.log x ∧
      (Real.log x) ^ 88 + 1 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, L₀ ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop L₀)
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 88 + 1 ≤ x ^ ((1 : ℝ) / 4) := by
      have ho := isLittleO_log_rpow_rpow_atTop (88 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 2),
        Filter.eventually_gt_atTop (16 : ℝ)] with x hx hx16
      have hx1 : 1 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hx
      have hx14_ge2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
        have h16 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h16]; exact Real.rpow_le_rpow (by norm_num) hx16.le (by norm_num)
      have hrp : (Real.log x) ^ (88 : ℕ) = (Real.log x) ^ (88 : ℝ) := (Real.rpow_natCast _ 88).symm
      rw [hrp]; linarith
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨X_raw, hX_raw⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X_raw, le_max_left _ _, fun x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 _hD₁_hi
    hM₀ hM₀₁ hM₁_2 hDM _hDM_lo hα hβ => ?_⟩
  obtain ⟨hx16, hL_ge, hlog88_le⟩ := hX_raw x (le_trans (le_max_right 16 X_raw) hx)
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL_ge200 : (200 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hC_bound : 288 * C_gross ≤ Real.log x := by
    have : 288 * C_gross + 1 ≤ Real.log x := (le_max_right _ _).trans hL_ge
    linarith
  have hD₀_ge_log88 : (Real.log x) ^ 88 ≤ (D₀ : ℝ) := by
    have hxpow : x ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have hfl : x ^ ((1 : ℝ) / 4 + δ) - 1 < (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))]
    have hD0_ge : (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_fl
    linarith
  have hD₀_ge2 : 2 ≤ D₀ := by
    have h1 : (2 : ℝ) ≤ (Real.log x) ^ 88 := by
      calc (2 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 88 := pow_le_pow_right₀ hL1 (by norm_num)
    exact_mod_cast h1.trans hD₀_ge_log88
  have hD₁_ge_log88 : (Real.log x) ^ 88 ≤ (D₁ : ℝ) :=
    hD₀_ge_log88.trans (by exact_mod_cast hD₀₁)
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  have hM₁_ge1 : 1 ≤ M₁ := by omega
  have hD₁_le_x : (D₁ : ℝ) ≤ x := by
    have h1 : D₁ ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right D₁ (by omega : 0 < M₁)) hDM
    exact (by exact_mod_cast h1 : (D₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  have hM₁_le_x : (M₁ : ℝ) ≤ x := by
    have h1 : M₁ ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left M₁ (by omega : 0 < D₁)) hDM
    exact (by exact_mod_cast h1 : (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  obtain ⟨δ_ang, hδ_eq⟩ : ∃ d : ℝ, d = 1 / (Real.log x) ^ 44 := ⟨_, rfl⟩
  obtain ⟨η, hη_eq⟩ : ∃ e : ℝ, e = 1 / (Real.log x) ^ 92 := ⟨_, rfl⟩
  obtain ⟨K, hK_eq⟩ : ∃ k : ℕ, k = ⌊(Real.log x) ^ 140⌋₊ := ⟨_, rfl⟩
  have hδ0 : 0 < δ_ang := by rw [hδ_eq]; positivity
  have hδ16 : δ_ang ≤ 1 / 16 := by
    rw [hδ_eq]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (16 : ℝ) ≤ Real.log x := by linarith
      _ = (Real.log x) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log x) ^ 44 := pow_le_pow_right₀ hL1 (by norm_num)
  have hη0 : 0 < η := by rw [hη_eq]; positivity
  have hη_le : η ≤ Real.pi / 4 := by
    rw [hη_eq]
    have h1 : 1 / (Real.log x) ^ 92 ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (2 : ℝ) ≤ Real.log x := by linarith
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 92 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith [Real.pi_gt_three]
  have hsqrt_δ : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
    rw [hδ_eq, Real.sqrt_div zero_le_one, Real.sqrt_one,
      show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hδ_neg_half : δ_ang ^ (-(1 : ℝ) / 2) = (Real.log x) ^ 22 := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le, ← Real.sqrt_eq_rpow,
      hsqrt_δ, one_div, inv_inv]
  have hδ_neg_3half : δ_ang ^ (-(3 : ℝ) / 2) = (Real.log x) ^ 66 := by
    rw [hδ_eq, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
      ← Real.rpow_neg hL_pos.le]
    have hexp : -(((44 : ℕ) : ℝ) * (-(3 : ℝ) / 2)) = ((66 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hK_le : (K : ℝ) ≤ (Real.log x) ^ 140 := by rw [hK_eq]; exact Nat.floor_le (by positivity)
  have hK1_ge : (Real.log x) ^ 140 ≤ ((K + 1 : ℕ) : ℝ) := by
    rw [hK_eq]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hscale_box : (M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) :=
    dyadic_box_scale_le' hx_pos.le (by omega) hD₀₁ hD₁_2 hM₀ hM₀₁ hM₁_2 hDM
  have hscale_gross : (M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) :=
    dyadic_grossen_scale_le hx_pos.le hM₀ hM₀₁ hM₁_2 hDM
  have h1_gnorm_le : (GaussianChen.gnorm (1 : GaussianInt) : ℝ) ≤ (Real.log x) ^ (142 : ℝ) := by
    have h1g : GaussianChen.gnorm (1 : GaussianInt) = 1 := by unfold GaussianChen.gnorm; simp
    rw [h1g, Nat.cast_one]
    exact Real.one_le_rpow hL1 (by norm_num)
  have hper_w : ∀ w ∈ gBoxPrimary M₀ M₁,
      |fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w| ≤
        (18 / (Real.log x) ^ 22 + 72 / (Real.log x) ^ 26 + 108 / (Real.log x) ^ 22) *
          ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
        (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
    intro w hw
    rcases mem_gBoxPrimary_iff.mp hw with ⟨hw_prim, _, hw_odd, hw_lo, hw_hi⟩
    have hw_pos : 1 ≤ w.norm := le_trans (by exact_mod_cast hM₀) hw_lo
    have hw_le_x : (w.norm : ℝ) ≤ x :=
      (by exact_mod_cast hw_hi : (w.norm : ℝ) ≤ (M₁ : ℝ)).trans hM₁_le_x
    exact per_w_angular_diff_le hL_pos hL_ge200 hδ_eq hδ0 hδ16 hsqrt_δ hδ_neg_half hδ_neg_3half
      hη_eq hη0 hη_le hK_le hK1_ge hC_gross hD₀_ge2 hD₁_ge1 hD₁_ge_log88 hM₀ hα
      hw_prim hw_odd hw_lo fun k hk_ne h4k_le => by
        have hgr := hgross x hx16 D₀ D₁ α hD₀_ge2 hD₀₁ hD₁_le_x hα w hw_pos hw_le_x
          (1 : GaussianInt) one_ne_zero h1_gnorm_le (1 : GaussianChen.GaussianChar 1) (4 * k)
          ((isCompatibleGrossenChar_mul_four_iff _ k).2 GaussianChen.isEvenChar_one)
          (Or.inr (by omega)) h4k_le (-(1 : ℝ) / 4) (by norm_num) (by norm_num)
        have hexp34 : (1 : ℝ) + -(1 : ℝ) / 4 = (3 : ℝ) / 4 := by ring
        rwa [hexp34] at hgr
  -- Sum over `w ∈ gBoxPrimary M₀ M₁` (`card ≤ 9 * M₁`) and conclude `≤ (1/2) * x^(3/4) / (log x)^20`
  have hcard_M : ((gBoxPrimary M₀ M₁).card : ℝ) ≤ 9 * (M₁ : ℝ) := by
    exact_mod_cast card_gBoxPrimary_le hM₁_ge1
  have hsum_bd : |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)| ≤
      (324 / (Real.log x) ^ 22 + 1296 / (Real.log x) ^ 26 + 1944 / (Real.log x) ^ 22 +
       36 * C_gross / (Real.log x) ^ 38) * x ^ ((3 : ℝ) / 4) := by
    calc _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
          |β w.norm.toNat * (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ gBoxPrimary M₀ M₁,
          ((18 / (Real.log x) ^ 22 + 72 / (Real.log x) ^ 26 + 108 / (Real.log x) ^ 22) *
            ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
          (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [abs_mul]
          calc |β w.norm.toNat| * |fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w|
              ≤ 1 * |fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w| :=
                mul_le_mul_of_nonneg_right (hβ _) (abs_nonneg _)
            _ = |fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w| := one_mul _
            _ ≤ _ := hper_w w hw
      _ = ((gBoxPrimary M₀ M₁).card : ℝ) *
          ((18 / (Real.log x) ^ 22 + 72 / (Real.log x) ^ 26 + 108 / (Real.log x) ^ 22) *
            ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
          (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (M₁ : ℝ)) *
          ((18 / (Real.log x) ^ 22 + 72 / (Real.log x) ^ 26 + 108 / (Real.log x) ^ 22) *
            ((D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
          (2 * C_gross / (Real.log x) ^ 38) * ((M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_right hcard_M (by positivity)
      _ = (162 / (Real.log x) ^ 22 + 648 / (Real.log x) ^ 26 + 972 / (Real.log x) ^ 22) *
            ((M₁ : ℝ) * (D₁ : ℝ) * ((D₀ : ℝ) * (M₀ : ℝ)) ^ (-(1 : ℝ) / 4)) +
          (18 * C_gross / (Real.log x) ^ 38) *
            ((M₁ : ℝ) * (M₀ : ℝ) ^ (-(1 : ℝ) / 4) * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ ≤ (162 / (Real.log x) ^ 22 + 648 / (Real.log x) ^ 26 + 972 / (Real.log x) ^ 22) *
            (2 * x ^ ((3 : ℝ) / 4)) +
          (18 * C_gross / (Real.log x) ^ 38) * (2 * x ^ ((3 : ℝ) / 4)) := by
          have h1 := mul_le_mul_of_nonneg_left hscale_box (by positivity :
            (0 : ℝ) ≤ 162 / (Real.log x) ^ 22 + 648 / (Real.log x) ^ 26 + 972 / (Real.log x) ^ 22)
          have h2 := mul_le_mul_of_nonneg_left hscale_gross (by positivity :
            (0 : ℝ) ≤ 18 * C_gross / (Real.log x) ^ 38)
          linarith
      _ = (324 / (Real.log x) ^ 22 + 1296 / (Real.log x) ^ 26 + 1944 / (Real.log x) ^ 22 +
           36 * C_gross / (Real.log x) ^ 38) * x ^ ((3 : ℝ) / 4) := by ring
  -- Verify that each of the 4 coefficients is `≤ (1/8) / (log x)^20`
  have hL2_40000 : (40000 : ℝ) ≤ (Real.log x) ^ 2 := by
    calc (40000 : ℝ) = 200 * 200 := by norm_num
      _ ≤ Real.log x * Real.log x :=
        mul_le_mul hL_ge200 hL_ge200 (by norm_num) (by linarith)
      _ = (Real.log x) ^ 2 := (sq _).symm
  have hcoef1 : 324 / (Real.log x) ^ 22 ≤ (1 / 8) / (Real.log x) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL2 : (324 * 8 : ℝ) ≤ (Real.log x) ^ 2 := by linarith
    calc 324 * (Real.log x) ^ 20 = (1 / 8) * ((324 * 8) * (Real.log x) ^ 20) := by ring
      _ ≤ (1 / 8) * ((Real.log x) ^ 2 * (Real.log x) ^ 20) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2 (by positivity)) (by norm_num)
      _ = 1 / 8 * (Real.log x) ^ 22 := by ring
  have hcoef2 : 1296 / (Real.log x) ^ 26 ≤ (1 / 8) / (Real.log x) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL6 : (1296 * 8 : ℝ) ≤ (Real.log x) ^ 6 := by
      have h6 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
      linarith
    calc 1296 * (Real.log x) ^ 20 = (1 / 8) * ((1296 * 8) * (Real.log x) ^ 20) := by ring
      _ ≤ (1 / 8) * ((Real.log x) ^ 6 * (Real.log x) ^ 20) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL6 (by positivity)) (by norm_num)
      _ = 1 / 8 * (Real.log x) ^ 26 := by ring
  have hcoef3 : 1944 / (Real.log x) ^ 22 ≤ (1 / 8) / (Real.log x) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL2 : (1944 * 8 : ℝ) ≤ (Real.log x) ^ 2 := by linarith
    calc 1944 * (Real.log x) ^ 20 = (1 / 8) * ((1944 * 8) * (Real.log x) ^ 20) := by ring
      _ ≤ (1 / 8) * ((Real.log x) ^ 2 * (Real.log x) ^ 20) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2 (by positivity)) (by norm_num)
      _ = 1 / 8 * (Real.log x) ^ 22 := by ring
  have hcoef4 : 36 * C_gross / (Real.log x) ^ 38 ≤ (1 / 8) / (Real.log x) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL18 : 288 * C_gross ≤ (Real.log x) ^ 18 := by
      calc 288 * C_gross ≤ Real.log x := hC_bound
        _ = (Real.log x) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log x) ^ 18 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 36 * C_gross * (Real.log x) ^ 20 = (1 / 8) * ((288 * C_gross) * (Real.log x) ^ 20) := by ring
      _ ≤ (1 / 8) * ((Real.log x) ^ 18 * (Real.log x) ^ 20) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL18 (by positivity)) (by norm_num)
      _ = 1 / 8 * (Real.log x) ^ 38 := by ring
  have hcoef_sum : 324 / (Real.log x) ^ 22 + 1296 / (Real.log x) ^ 26 + 1944 / (Real.log x) ^ 22 +
      36 * C_gross / (Real.log x) ^ 38 ≤ (1 / 2) / (Real.log x) ^ 20 := by
    have hhalf : (1 / 8) / (Real.log x) ^ 20 + (1 / 8) / (Real.log x) ^ 20 +
        (1 / 8) / (Real.log x) ^ 20 + (1 / 8) / (Real.log x) ^ 20 = (1 / 2) / (Real.log x) ^ 20 := by ring
    linarith [hcoef1, hcoef2, hcoef3, hcoef4, hhalf]
  rw [← hδ_eq]
  calc |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)|
      ≤ ((1 / 2) / (Real.log x) ^ 20) * x ^ ((3 : ℝ) / 4) :=
        hsum_bd.trans (mul_le_mul_of_nonneg_right hcoef_sum (by positivity))
    _ = (1 / 2) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
