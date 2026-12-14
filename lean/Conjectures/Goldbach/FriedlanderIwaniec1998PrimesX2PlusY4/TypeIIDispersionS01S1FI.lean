import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01CRTFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01CoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01S0FI

/-!
# Type II Dispersion Single-Subset S1 Main-Term Error Bound (FI 1998)

Exports `abs_subPairS1_sub_subMainS0_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-- Bézout line parameterization `wParamS1` for `(w * z₁).im = 4 ^ k * b₁ ^ 2`. -/
private noncomputable def wParamS1 (k : ℕ) (z₁ : GaussianInt) (r₁ s₁ : ℤ) (b₁ t : ℝ) : ℝ × ℝ :=
  ((4 ^ k : ℝ) * (max 0 b₁) ^ 2 * (r₁ : ℝ) + t * (z₁.re : ℝ),
   (4 ^ k : ℝ) * (max 0 b₁) ^ 2 * (s₁ : ℝ) - t * (z₁.im : ℝ))

/-- Center of the `t`-support interval along `(w * z₁).im = 4 ^ k * b₁ ^ 2`. -/
private noncomputable def tCenterS1 (k : ℕ) (z₁ : GaussianInt) (r₁ s₁ : ℤ) (b₁ : ℝ) : ℝ :=
  -((4 ^ k : ℝ) * (max 0 b₁) ^ 2 * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ)) / (z₁.norm : ℝ))

/-- Orthogonal-coordinate identity relating `wParamS1` to `φ`. -/
private lemma wParamS1_eq_φ {k : ℕ} {z₁ : GaussianInt} {r₁ s₁ : ℤ}
    (hz₁ : 0 < z₁.norm) (hdet : r₁ * z₁.im + s₁ * z₁.re = 1) (b₁ t : ℝ) :
    let N := (z₁.norm : ℝ)
    let y₁ := (4 ^ k : ℝ) * (max 0 b₁) ^ 2
    let s := t * N + y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ))
    wParamS1 k z₁ r₁ s₁ b₁ t =
      ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N,
       (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) := by
  intro N y₁ s
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast hz₁
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  have hdetR : (r₁ : ℝ) * (z₁.im : ℝ) + (s₁ : ℝ) * (z₁.re : ℝ) = 1 := by exact_mod_cast hdet
  ext <;> dsimp only [wParamS1, s]
  · field_simp [hN_pos.ne']
    linear_combination y₁ * (r₁ : ℝ) * hN_eq.symm + y₁ * (z₁.im : ℝ) * hdetR
  · field_simp [hN_pos.ne']
    linear_combination y₁ * (s₁ : ℝ) * hN_eq.symm + y₁ * (z₁.re : ℝ) * hdetR

/-- Compact support of `t ↦ smoothKernel ... (wParamS1 ... b₁ t)` in `[tCenter - t_rad, tCenter + t_rad]`. -/
private lemma supp_t_smoothKernelS1 (isHi : Bool) {η δ_ang : ℝ} {k M₀ M₁ : ℕ}
    (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) {z₁ z₂ : GaussianInt} {r₁ s₁ : ℤ}
    (hz₁ : 0 < z₁.norm) (hdet : r₁ * z₁.im + s₁ * z₁.re = 1) (b₁ t : ℝ)
    (ht : t < tCenterS1 k z₁ r₁ s₁ b₁ - Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)) ∨
          tCenterS1 k z₁ r₁ s₁ b₁ + Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)) < t) :
    smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ b₁ t) = 0 := by
  set N := (z₁.norm : ℝ)
  set t_rad := Real.sqrt (2 * (M₁ : ℝ) / N)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast hz₁
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  refine smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ ?_
  set y₁ := (4 ^ k : ℝ) * (max 0 b₁) ^ 2
  set s := t * N + y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ))
  have hnorm : (wParamS1 k z₁ r₁ s₁ b₁ t).1 ^ 2 + (wParamS1 k z₁ r₁ s₁ b₁ t).2 ^ 2 = (s ^ 2 + y₁ ^ 2) / N := by
    rw [wParamS1_eq_φ hz₁ hdet b₁ t]
    have hnum : (s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) ^ 2 +
        (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) ^ 2 =
        (s ^ 2 + y₁ ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
    rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; dsimp only [N]; field_simp [hN_pos.ne']
  rw [hnorm, lt_div_iff₀ hN_pos]
  have hs_eq : s = (t - tCenterS1 k z₁ r₁ s₁ b₁) * N := by
    dsimp only [s, tCenterS1]; field_simp [hN_pos.ne']; ring
  have ht_rad_pos : 0 < t_rad := Real.sqrt_pos.mpr (by positivity)
  have htd : t_rad < |t - tCenterS1 k z₁ r₁ s₁ b₁| := by
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have htd2 : t_rad ^ 2 < (t - tCenterS1 k z₁ r₁ s₁ b₁) ^ 2 := by
    rw [← sq_abs (t - tCenterS1 k z₁ r₁ s₁ b₁)]
    exact pow_lt_pow_left₀ htd (Real.sqrt_nonneg _) (by norm_num)
  rw [Real.sq_sqrt (by positivity)] at htd2
  have hs2 : 2 * (M₁ : ℝ) * N < s ^ 2 := by
    rw [hs_eq, mul_pow]
    have h1 := mul_lt_mul_of_pos_right htd2 (sq_pos_of_pos hN_pos)
    have h2 : 2 * (M₁ : ℝ) / N * N ^ 2 = 2 * (M₁ : ℝ) * N := by field_simp [hN_pos.ne']
    linarith
  linarith [sq_nonneg y₁]

/-- Exact integral in `t` along the Bézout line equals `smoothLineIntS1`. -/
private lemma integral_t_smoothKernelS1_eq (isHi : Bool) {η δ_ang : ℝ}
    (hδ : 0 < δ_ang) (hη : 0 < η) {k M₀ M₁ Q : ℕ}
    (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hQ_pos : 1 ≤ Q)
    {z₁ z₂ : GaussianInt} {r₁ s₁ : ℤ}
    (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) (hdet : r₁ * z₁.im + s₁ * z₁.re = 1) (b₁ : ℝ) :
    let t_rad := Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ))
    (∫ t in ((tCenterS1 k z₁ r₁ s₁ b₁ - t_rad) - (Q : ℝ))..((tCenterS1 k z₁ r₁ s₁ b₁ + t_rad) + (Q : ℝ)),
      smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ b₁ t) * (2 * (4 ^ k : ℝ) * max 0 b₁)) =
    smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁ := by
  intro t_rad
  set N := (z₁.norm : ℝ)
  set S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
  set A := tCenterS1 k z₁ r₁ s₁ b₁ - t_rad
  set B := tCenterS1 k z₁ r₁ s₁ b₁ + t_rad
  set y₁ := (4 ^ k : ℝ) * (max 0 b₁) ^ 2
  set c_sh := y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ))
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast hz₁
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hS_pos : 0 < S_max := Real.sqrt_pos.mpr (by positivity)
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  let g : ℝ → ℝ := fun s =>
    smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
      ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N, (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) *
      (2 * (4 ^ k : ℝ) * max 0 b₁)
  have hpt : ∀ t : ℝ, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ b₁ t) * (2 * (4 ^ k : ℝ) * max 0 b₁) =
      g (N * t + c_sh) := fun t => by
    dsimp only [g, c_sh]
    rw [wParamS1_eq_φ hz₁ hdet b₁ t, mul_comm N t]
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_mul_add (f := g) (a := A - (Q : ℝ)) (b := B + (Q : ℝ)) hN_pos.ne' c_sh]
  have hsq : N * Real.sqrt (2 * (M₁ : ℝ) / N) = Real.sqrt (2 * (M₁ : ℝ) * N) := by
    have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    calc N * Real.sqrt (2 * (M₁ : ℝ) / N)
        = Real.sqrt N * Real.sqrt N * (Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N) := by
            rw [Real.mul_self_sqrt hN_pos.le, Real.sqrt_div (by positivity)]
      _ = Real.sqrt (2 * (M₁ : ℝ)) * Real.sqrt N := by field_simp [hne]
      _ = Real.sqrt (2 * (M₁ : ℝ) * N) := (Real.sqrt_mul (by positivity) N).symm
  have hlo_eq : N * (A - (Q : ℝ)) + c_sh = -(S_max + N * (Q : ℝ)) := by
    dsimp only [A, tCenterS1, c_sh, t_rad, S_max]
    calc N * (-(y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ)) / N) - Real.sqrt (2 * (M₁ : ℝ) / N) - (Q : ℝ)) +
            y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ))
        = -(N * Real.sqrt (2 * (M₁ : ℝ) / N) + N * (Q : ℝ)) := by field_simp [hN_pos.ne']; ring
      _ = -(Real.sqrt (2 * (M₁ : ℝ) * N) + N * (Q : ℝ)) := by rw [hsq]
  have hhi_eq : N * (B + (Q : ℝ)) + c_sh = S_max + N * (Q : ℝ) := by
    dsimp only [B, tCenterS1, c_sh, t_rad, S_max]
    calc N * (-(y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ)) / N) + Real.sqrt (2 * (M₁ : ℝ) / N) + (Q : ℝ)) +
            y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ))
        = N * Real.sqrt (2 * (M₁ : ℝ) / N) + N * (Q : ℝ) := by field_simp [hN_pos.ne']; ring
      _ = Real.sqrt (2 * (M₁ : ℝ) * N) + N * (Q : ℝ) := by rw [hsq]
  rw [hlo_eq, hhi_eq, smul_eq_mul, inv_eq_one_div]
  unfold smoothLineIntS1
  congr 1
  have hg_zero : ∀ s : ℝ, S_max < |s| → g s = 0 := fun s hs => by
    dsimp only [g]
    have hzero : smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
        ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N, (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) = 0 := by
      refine smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ ?_
      have hnum : (s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) ^ 2 + (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) ^ 2 =
          (s ^ 2 + y₁ ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
      have hnum' : ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) ^ 2 +
          ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) ^ 2 = (s ^ 2 + y₁ ^ 2) / N := by
        rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; field_simp [hN_pos.ne']
      rw [hnum', lt_div_iff₀ hN_pos]
      have h1 : S_max ^ 2 < s ^ 2 := by rw [← sq_abs s]; exact pow_lt_pow_left₀ hs hS_pos.le (by norm_num)
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ) * N)] at h1
      linarith [sq_nonneg y₁]
    rw [hzero, zero_mul]
  have hg_cont : Continuous g :=
    ((smoothKernel_continuous isHi hη hδ (by omega) hM₀₁ hz₁ hz₂).comp
      ((((continuous_id.mul continuous_const).add continuous_const).div_const _).prodMk
        ((((continuous_id.neg).mul continuous_const).add continuous_const).div_const _))).mul continuous_const
  have hleft : (∫ s in (-(S_max + N * (Q : ℝ)))..(-S_max), g s) = 0 := by
    rw [intervalIntegral.integral_of_le (by nlinarith : -(S_max + N * (Q : ℝ)) ≤ -S_max)]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun s hs => hg_zero s ?_)
    rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
  have hright : (∫ s in S_max..(S_max + N * (Q : ℝ)), g s) = 0 := by
    rw [intervalIntegral.integral_of_le (by nlinarith : S_max ≤ S_max + N * (Q : ℝ))]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun s hs => hg_zero s ?_)
    rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(S_max + N * (Q : ℝ))) (-S_max))
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-S_max) S_max)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(S_max + N * (Q : ℝ))) S_max)
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) S_max (S_max + N * (Q : ℝ)))
  linarith

/-- Step 1 of `S₁`: Sandwich `subPairS1` between the `(b₁, t)` discrete sums of `smoothKernel false / true`. -/
private lemma subPairS1_sandwich_bt {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hD₀ : 1 ≤ D₀)
    {z₁ z₂ : GaussianInt} {r₁ s₁ : ℤ}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm)
    (hdet : r₁ * z₁.im + s₁ * z₁.re = 1)
    (h1_le : 1 ≤ δ_ang * Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ))) :
    let Q := fullModS0 P₀ k S z₁ z₂
    let N := (z₁.norm : ℝ)
    let S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
    let B_max := Real.sqrt (S_max / (4 ^ k : ℝ))
    let t_rad := Real.sqrt (2 * (M₁ : ℝ) / N)
    let bSet := (Finset.Icc (0 : ℤ) ⌈B_max⌉).filter (fun b₁ => Odd b₁.toNat ∧ 1 ≤ b₁)
    (∑ b₁ ∈ bSet,
      ∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
      ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
        if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
          smoothKernel false η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
            (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
        else 0) ≤ subPairS1 P₀ k δ_ang M₀ M₁ S z₁ z₂ ∧
    subPairS1 P₀ k δ_ang M₀ M₁ S z₁ z₂ ≤
    (∑ b₁ ∈ bSet,
      ∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
      ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
        if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
          smoothKernel true η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
            (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
        else 0) := by
  intro Q N S_max B_max t_rad bSet
  have hQ_pos : 1 ≤ Q := fullModS0_pos hS z₁ z₂
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hN_ge : (D₀ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hz₁_lo
  have hN_pos : 0 < N := lt_of_lt_of_le hD₀p hN_ge
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  have hS_pos : 0 < S_max := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B_max := Real.sqrt_pos.mpr (by positivity)
  have h4kB2 : (4 ^ k : ℝ) * B_max ^ 2 = S_max := by
    dsimp only [B_max]; rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hdetR : (r₁ : ℝ) * (z₁.im : ℝ) + (s₁ : ℝ) * (z₁.re : ℝ) = 1 := by exact_mod_cast hdet
  -- Bijection between `(b₁, t)` with `b₁ ∈ bSet`, `t ∈ Icc ⌊tCenterS1 k z₁ r₁ s₁ - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ + t_rad⌉`,
  -- and `w = ⟨4^k * b₁^2 * r₁ + t * z₁.re, 4^k * b₁^2 * s₁ - t * z₁.im⟩`!
  let wInt : ℤ → ℤ → GaussianInt := fun b₁ t =>
    ⟨(4 ^ k : ℤ) * b₁ ^ 2 * r₁ + t * z₁.re, (4 ^ k : ℤ) * b₁ ^ 2 * s₁ - t * z₁.im⟩
  have hwInt_im : ∀ b₁ t : ℤ, (wInt b₁ t * z₁).im = (4 ^ k : ℤ) * b₁ ^ 2 := fun b₁ t => by
    rw [gmul_im]; dsimp only [wInt]; linear_combination ((4 ^ k : ℤ) * b₁ ^ 2) * hdet
  have hwInt_t : ∀ b₁ t : ℤ, (wInt b₁ t).re * s₁ - (wInt b₁ t).im * r₁ = t := fun b₁ t => by
    dsimp only [wInt]; linear_combination t * hdet
  have hwInt_real : ∀ b₁ t : ℤ, 1 ≤ b₁ →
      (((wInt b₁ t).re : ℝ), ((wInt b₁ t).im : ℝ)) = wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ) := fun b₁ t hb1 => by
    dsimp only [wInt, wParamS1]
    have hb_nn : (0 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ b₁)
    rw [max_eq_right hb_nn]; ext <;> push_cast <;> rfl
  -- For any `b₁ ∈ bSet` and `t`, the inner sum over `uv` matching `b₁` collapses to `wInt b₁ t ∈ validWModQ`!
  have hcollapse_uv : ∀ (isHi : Bool) (b₁ : ℤ), b₁ ∈ bSet →
      (∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
          if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
            smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
              (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
          else 0) =
      ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
        let w := wInt b₁ t
        if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
          smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
            (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
        else 0 := by
    intro isHi b₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    set w := wInt b₁ t
    set r₀ : ℕ × ℕ := ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat)
    have hr1 : (r₀.1 : ℤ) = w.re % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
    have hr2 : (r₀.2 : ℤ) = w.im % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
    have hcond_r0 : ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((r₀.1 : ℤ) * z₁.im + (r₀.2 : ℤ) * z₁.re) % (Q : ℤ) := by
      rw [← hwInt_im b₁ t, gmul_im, hr1, hr2]
      have h1 : w.re % (Q : ℤ) ≡ w.re [ZMOD (Q : ℤ)] := Int.mod_modEq _ _
      have h2 : w.im % (Q : ℤ) ≡ w.im [ZMOD (Q : ℤ)] := Int.mod_modEq _ _
      exact ((h1.mul_right z₁.im).add (h2.mul_right z₁.re)).symm
    have hiff : ∀ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) ↔ uv = r₀ := by
      intro uv huv
      rcases Finset.mem_filter.mp huv with ⟨hval, hc_eq⟩
      have hlt : uv.1 < Q ∧ uv.2 < Q := by
        unfold validWModQ at hval
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hval).1 with ⟨h1, h2⟩
        exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
      constructor
      · intro ht_dvd
        have hc_dvd : (Q : ℤ) ∣ ((w.re - (uv.1 : ℤ)) * z₁.im + (w.im - (uv.2 : ℤ)) * z₁.re) := by
          have : (w.re - (uv.1 : ℤ)) * z₁.im + (w.im - (uv.2 : ℤ)) * z₁.re =
              (4 ^ k : ℤ) * b₁ ^ 2 - ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) := by
            rw [← hwInt_im b₁ t, gmul_im]; ring
          rw [this]; exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc_eq)
        have ht_dvd' : (Q : ℤ) ∣ ((w.re - (uv.1 : ℤ)) * s₁ - (w.im - (uv.2 : ℤ)) * r₁) := by
          have : (w.re - (uv.1 : ℤ)) * s₁ - (w.im - (uv.2 : ℤ)) * r₁ =
              t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁) := by rw [← hwInt_t b₁ t]; ring
          rwa [this]
        have hdu : (Q : ℤ) ∣ (w.re - (uv.1 : ℤ)) := by
          have : w.re - (uv.1 : ℤ) =
              r₁ * ((w.re - (uv.1 : ℤ)) * z₁.im + (w.im - (uv.2 : ℤ)) * z₁.re) +
              z₁.re * ((w.re - (uv.1 : ℤ)) * s₁ - (w.im - (uv.2 : ℤ)) * r₁) := by
            linear_combination (w.re - (uv.1 : ℤ)) * hdet.symm
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hc_dvd _) (dvd_mul_of_dvd_right ht_dvd' _)
        have hdv : (Q : ℤ) ∣ (w.im - (uv.2 : ℤ)) := by
          have : w.im - (uv.2 : ℤ) =
              s₁ * ((w.re - (uv.1 : ℤ)) * z₁.im + (w.im - (uv.2 : ℤ)) * z₁.re) -
              z₁.im * ((w.re - (uv.1 : ℤ)) * s₁ - (w.im - (uv.2 : ℤ)) * r₁) := by
            linear_combination (w.im - (uv.2 : ℤ)) * hdet.symm
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hc_dvd _) (dvd_mul_of_dvd_right ht_dvd' _)
        have he1 : w.re % (Q : ℤ) = (uv.1 : ℤ) := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdu)
          rwa [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt.1)] at this
        have he2 : w.im % (Q : ℤ) = (uv.2 : ℤ) := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdv)
          rwa [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt.2)] at this
        exact Prod.ext (by exact_mod_cast (by rw [hr1, he1] : (uv.1 : ℤ) = (r₀.1 : ℤ)))
          (by exact_mod_cast (by rw [hr2, he2] : (uv.2 : ℤ) = (r₀.2 : ℤ)))
      · rintro rfl
        have h1 : (Q : ℤ) ∣ (w.re - (r₀.1 : ℤ)) := by
          rw [hr1]; exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod w.re _).symm)
        have h2 : (Q : ℤ) ∣ (w.im - (r₀.2 : ℤ)) := by
          rw [hr2]; exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod w.im _).symm)
        have : t - ((r₀.1 : ℤ) * s₁ - (r₀.2 : ℤ) * r₁) = (w.re - (r₀.1 : ℤ)) * s₁ - (w.im - (r₀.2 : ℤ)) * r₁ := by
          rw [← hwInt_t b₁ t]; ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have hrew : (∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
          smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) * (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
        else 0) =
        ∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        if uv = r₀ then
          smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) * (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
        else 0 :=
      Finset.sum_congr rfl (fun uv huv => by simp only [hiff uv huv])
    rw [hrew, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, hcond_r0, and_true]; rfl
  -- Rewrite `subPairS1` as a sum over `b₁ ∈ bSet` and `t ∈ Icc ⌊tCenterS1 k z₁ r₁ s₁ - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ + t_rad⌉`!
  set btSet := bSet.sigma (fun b₁ => Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉)
  have hS1_eq : subPairS1 P₀ k δ_ang M₀ M₁ S z₁ z₂ =
      ∑ bt ∈ btSet,
        let w := wInt bt.1 bt.2
        if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ ∧
           ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
           (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
           (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
          radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
        else 0 := by
    unfold subPairS1
    rw [← Finset.sum_filter (s := btSet)]
    -- Filter out zero terms on LHS too: restrict to `IsFIPairKClean ∧ IsCompPairKClean`
    have hlhs_filt : (∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w),
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
          if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
            (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
          else 0) =
        ∑ w ∈ ((gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w)).filter
            (fun w => IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂),
          radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs <;> ring
    rw [hlhs_filt]
    symm
    refine Finset.sum_bij (fun bt _ => wInt bt.1 bt.2) ?_ ?_ ?_ ?_
    · intro bt hbt
      rcases Finset.mem_filter.mp hbt with ⟨hmem, hval, hlo, hhi, h1, h2⟩
      rcases Finset.mem_sigma.mp hmem with ⟨hb1_mem, _⟩
      rcases Finset.mem_filter.mp hb1_mem with ⟨_, hb_odd, hb1_ge⟩
      have hvalid := (mem_validWModQ_iff hS (by omega) (by omega) (wInt bt.1 bt.2)).mpr hval
      rw [Finset.mem_filter, Finset.mem_filter, mem_gDiskPrimary_iff]
      refine ⟨⟨⟨hvalid.1, hlo, hhi⟩, hvalid.2.1⟩, ?_, ?_⟩
      · refine ⟨h1.1, h1.2.2, ⟨bt.1.toNat, hb_odd, ?_⟩, hvalid.2.2.2.2.1⟩
        rw [hwInt_im, Int.toNat_of_nonneg (by omega)]
      · exact ⟨h2.1, h2.2.1, h2.2.2, hvalid.2.2.2.1, hvalid.2.2.2.2.2⟩
    · intro bt₁ hbt₁ bt₂ hbt₂ heq
      have hb1_ge : 1 ≤ bt₁.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hbt₁).1).1).2.2
      have hb2_ge : 1 ≤ bt₂.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hbt₂).1).1).2.2
      have ht_eq : bt₁.2 = bt₂.2 := by
        rw [← hwInt_t bt₁.1 bt₁.2, ← hwInt_t bt₂.1 bt₂.2, heq]
      have him_eq : (4 ^ k : ℤ) * bt₁.1 ^ 2 = (4 ^ k : ℤ) * bt₂.1 ^ 2 := by
        rw [← hwInt_im bt₁.1 bt₁.2, ← hwInt_im bt₂.1 bt₂.2, heq]
      have hb_sq : bt₁.1 ^ 2 = bt₂.1 ^ 2 := mul_left_cancel₀ (by positivity) him_eq
      have hb_eq : bt₁.1 = bt₂.1 := by nlinarith
      cases bt₁; cases bt₂; dsimp only at hb_eq ht_eq; subst hb_eq; subst ht_eq; rfl
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_mem, hfi1, hcomp2⟩
      rcases Finset.mem_filter.mp hw_mem with ⟨hw_disk, hbonf⟩
      rcases mem_gDiskPrimary_iff.mp hw_disk with ⟨hprim_w, hlo, hhi⟩
      rcases hfi1 with ⟨hre1, hang1, ⟨b₀, hb₀_odd, him1_eq⟩, hp1⟩
      rcases hcomp2 with ⟨hre2, him2, hang2, him2_mod, hp2⟩
      have hb₀_pos : 1 ≤ b₀ := hb₀_odd.pos
      have him1_ge : 1 ≤ (w * z₁).im := by
        rw [him1_eq]; have : (1 : ℤ) ≤ (4 ^ k : ℤ) := one_le_pow₀ (by norm_num); nlinarith
      have him1_mod : (w * z₁).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
        rw [him1_eq]
        have h8 := odd_sq_emod_eight hb₀_odd
        have : (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2 = (4 ^ k : ℤ) + (8 * (4 ^ k : ℤ)) * ((b₀ : ℤ) ^ 2 / 8) := by
          have hdiv := Int.mul_ediv_add_emod ((b₀ : ℤ) ^ 2) 8; rw [h8] at hdiv; linear_combination (4 ^ k : ℤ) * hdiv.symm
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)
          (by linarith [show (1 : ℤ) ≤ (4 ^ k : ℤ) from one_le_pow₀ (by norm_num)])]
      have hval := (mem_validWModQ_iff hS (by omega) (by omega) w).mp
        ⟨hprim_w, hbonf, him1_mod, him2_mod, hp1, hp2⟩
      set b₁ : ℤ := (b₀ : ℤ)
      set t : ℤ := w.re * s₁ - w.im * r₁
      have hw_eq : wInt b₁ t = w := by
        apply Zsqrtd.ext
        · dsimp only [wInt, t]; rw [← him1_eq, gmul_im]; linear_combination w.re * hdet
        · dsimp only [wInt, t]; rw [← him1_eq, gmul_im]; linear_combination w.im * hdet
      have hb₁_le : b₁ ≤ ⌈B_max⌉ := by
        have him1_le : ((4 ^ k : ℝ) * (b₁ : ℝ) ^ 2) ≤ S_max := by
          have h1 : (((w * z₁).im : ℝ)) ^ 2 ≤ ((w * z₁).norm : ℝ) := by
            rw [gnorm_eq]; push_cast; linarith [sq_nonneg ((w * z₁).re : ℝ)]
          have h2 : ((w * z₁).norm : ℝ) ≤ 2 * (M₁ : ℝ) * N := by
            rw [Zsqrtd.norm_mul, Int.cast_mul]
            have hwn : (w.norm : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hhi
            exact mul_le_mul_of_nonneg_right hwn hN_pos.le
          have h3 : (((w * z₁).im : ℝ)) ≤ S_max := by
            have hsq := Real.sqrt_le_sqrt (h1.trans h2)
            rwa [Real.sqrt_sq (by exact_mod_cast (by omega : (0 : ℤ) ≤ (w * z₁).im))] at hsq
          have h4 : ((w * z₁).im : ℝ) = (4 ^ k : ℝ) * (b₁ : ℝ) ^ 2 := by rw [him1_eq]; push_cast; rfl
          linarith
        have hb_leB : (b₁ : ℝ) ≤ B_max := by
          have h1 : (b₁ : ℝ) ^ 2 ≤ S_max / (4 ^ k : ℝ) := (le_div_iff₀' (by positivity)).mpr him1_le
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        exact Int.le_ceil_iff.mp (by exact_mod_cast (hb_leB.trans (Int.le_ceil B_max))) |> fun _ => by
          exact_mod_cast (hb_leB.trans (Int.le_ceil B_max))
      have ht_in : t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉ := by
        have hs_le : |((t : ℝ) - tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ))| ≤ t_rad := by
          have hw_re_im : wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ) = ((w.re : ℝ), (w.im : ℝ)) := by
            rw [← hw_eq, hwInt_real b₁ t (by dsimp only [b₁]; exact_mod_cast hb₀_pos)]
          set y₁ := (4 ^ k : ℝ) * (max 0 (b₁ : ℝ)) ^ 2
          set s := (t : ℝ) * N + y₁ * ((r₁ : ℝ) * (z₁.re : ℝ) - (s₁ : ℝ) * (z₁.im : ℝ))
          have hnorm : (s ^ 2 + y₁ ^ 2) / N ≤ 2 * (M₁ : ℝ) := by
            have h1 : (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)).1 ^ 2 + (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)).2 ^ 2 = (s ^ 2 + y₁ ^ 2) / N := by
              rw [wParamS1_eq_φ (by omega) hdet (b₁ : ℝ) (t : ℝ)]
              have hnum : (s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) ^ 2 +
                  (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) ^ 2 =
                  (s ^ 2 + y₁ ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
              rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; dsimp only [N]; field_simp [hN_pos.ne']
            rw [← h1, hw_re_im]
            have hwn : (w.norm : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hhi
            rw [gnorm_eq] at hwn; push_cast at hwn; linarith
          have hs2 : s ^ 2 ≤ 2 * (M₁ : ℝ) * N := by
            have := (div_le_iff₀ hN_pos).mp hnorm; linarith [sq_nonneg y₁]
          have hs_eq : s = ((t : ℝ) - tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ)) * N := by
            have hne : (z₁.norm : ℝ) ≠ 0 := hN_pos.ne'
            dsimp only [s, y₁, tCenterS1, N]
            rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ hne]
          rw [hs_eq, mul_pow] at hs2
          have htd2 : ((t : ℝ) - tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ)) ^ 2 ≤ 2 * (M₁ : ℝ) / N := by
            rw [le_div_iff₀ hN_pos]; nlinarith [show (0 : ℝ) < N by positivity]
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt htd2
        rcases abs_le.mp hs_le with ⟨hl, hr⟩
        rw [Finset.mem_Icc]
        exact ⟨Int.floor_le_iff.mpr (by linarith), by exact_mod_cast ((by linarith : (t : ℝ) ≤ tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad).trans (Int.le_ceil _))⟩
      refine ⟨⟨b₁, t⟩, ?_, hw_eq⟩
      rw [Finset.mem_filter, Finset.mem_sigma]
      have hb1_ge1 : (1 : ℤ) ≤ b₁ := by dsimp only [b₁]; exact_mod_cast hb₀_pos
      refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, hb₁_le⟩, by simpa [b₁] using hb₀_odd, hb1_ge1⟩, ht_in⟩, ?_⟩
      rw [hw_eq]
      exact ⟨hval, hlo, hhi, ⟨hre1, him1_ge, hang1⟩, ⟨hre2, him2, hang2⟩⟩
    · intro bt _; rfl
  have hsum_sigma : ∀ isHi : Bool,
      (∑ b₁ ∈ bSet,
        ∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
          if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
            smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) * (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
          else 0) =
      ∑ bt ∈ btSet,
        let w := wInt bt.1 bt.2
        if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
          smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (bt.1 : ℝ) (bt.2 : ℝ)) * (2 * (4 ^ k : ℝ) * max 0 (bt.1 : ℝ))
        else 0 := fun isHi => by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl (fun b₁ hb₁ => hcollapse_uv isHi b₁ hb₁)
  rw [hsum_sigma false, hsum_sigma true, hS1_eq]
  -- Pointwise comparison on `bt ∈ btSet` using `smoothKernel_sandwich` and `(2 * 4^k * b₁) / √(4^k * b₁^2) = 2 * 2^k`!
  have hpt : ∀ bt ∈ btSet,
      let w := wInt bt.1 bt.2
      (if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
        smoothKernel false η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (bt.1 : ℝ) (bt.2 : ℝ)) * (2 * (4 ^ k : ℝ) * max 0 (bt.1 : ℝ))
      else 0) ≤
      (if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ ∧
          ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
          (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
          (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
      else 0) ∧
      (if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ ∧
          ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
          (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
          (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
      else 0) ≤
      (if ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
        smoothKernel true η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (bt.1 : ℝ) (bt.2 : ℝ)) * (2 * (4 ^ k : ℝ) * max 0 (bt.1 : ℝ))
      else 0) := by
    intro bt hbt
    set w := wInt bt.1 bt.2
    have hb1_ge : 1 ≤ bt.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hbt).1).2.2
    have hb_posR : (0 : ℝ) < (bt.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < bt.1)
    have hmax_b : max 0 (bt.1 : ℝ) = (bt.1 : ℝ) := max_eq_right hb_posR.le
    rw [← hwInt_real bt.1 bt.2 hb1_ge, hmax_b]
    by_cases hval : ((w.re % (Q : ℤ)).toNat, (w.im % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂
    · simp only [hval, true_and, ↓reduceIte]
      by_cases hlo : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm
      · by_cases hhi : w.norm ≤ ((2 * M₁ : ℕ) : ℤ)
        · have hsand := smoothKernel_sandwich hδ hδ4 hη hη4 hM₀ (M₁ := M₁) hD₀ hz₁_lo hz₂_lo h1_le hlo
          have hmul_eq : (if (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
                (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
              radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
            else 0) * (2 * (4 ^ k : ℝ) * (bt.1 : ℝ)) =
            if ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
                (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
                (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
              radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
            else 0 := by
            have hiff : (((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
                (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
                (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))) ↔
                ((1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
                 (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))) :=
              ⟨fun h => h.2.2, fun h => ⟨hlo, hhi, h⟩⟩
            simp only [hiff]
            split_ifs with hc
            · have him1R : ((w * z₁).im : ℝ) = (4 ^ k : ℝ) * (bt.1 : ℝ) ^ 2 := by
                rw [hwInt_im]; push_cast; rfl
              have hsq1 : Real.sqrt ((w * z₁).im : ℝ) = (2 ^ k : ℝ) * (bt.1 : ℝ) := by
                rw [him1R, Real.sqrt_mul (by positivity), Real.sqrt_sq hb_posR.le]
                have h42 : (4 ^ k : ℝ) = ((2 ^ k : ℝ)) ^ 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
                rw [h42, Real.sqrt_sq (by positivity)]
              have hsq12 : Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) =
                  (2 ^ k : ℝ) * (bt.1 : ℝ) * Real.sqrt ((w * z₂).im : ℝ) := by
                have h0 : (0 : ℝ) ≤ ((w * z₁).im : ℝ) := by exact_mod_cast (by linarith [hc.1.2.1] : (0 : ℤ) ≤ (w * z₁).im)
                rw [Real.sqrt_mul h0, hsq1]
              rw [hsq12]
              have h42 : (4 ^ k : ℝ) = (2 ^ k : ℝ) * (2 ^ k : ℝ) := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
              have hne : (2 ^ k : ℝ) * (bt.1 : ℝ) ≠ 0 := by positivity
              field_simp [hne]; rw [h42]; ring
            · ring
          rw [← hmul_eq]
          exact ⟨mul_le_mul_of_nonneg_right hsand.1 (by positivity),
                 mul_le_mul_of_nonneg_right hsand.2 (by positivity)⟩
        · have hgt : 2 * (M₁ : ℝ) < (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 := by
            have : ((2 * M₁ : ℕ) : ℤ) < w.norm := lt_of_not_ge hhi
            have hR : ((2 * M₁ : ℕ) : ℝ) < (w.norm : ℝ) := by exact_mod_cast this
            rw [gnorm_eq] at hR; push_cast at hR; linarith
          rw [smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hgt,
              smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hgt,
              ite_eq_right_iff.mpr (fun h => (hhi h.2.1).elim), zero_mul]
          exact ⟨le_rfl, le_rfl⟩
      · have hle : (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 ≤ (M₀ : ℝ) / 2 := by
          have hlt : w.norm < ((M₀ / 2 : ℕ) : ℤ) := lt_of_not_ge hlo
          have hR : (w.norm : ℝ) ≤ ((M₀ / 2 : ℕ) : ℝ) := by
              have h1 : (w.norm : ℝ) ≤ (((M₀ / 2 : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr hlt.le
              rwa [Int.cast_natCast] at h1
          have hdiv : ((M₀ / 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) / 2 := by
            have : 2 * (M₀ / 2) ≤ M₀ := Nat.mul_div_le M₀ 2
            have : 2 * ((M₀ / 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast this
            linarith
          rw [gnorm_eq] at hR; push_cast at hR; linarith
        have hrb0 : radBump (M₀ : ℝ) (M₁ : ℝ) ((w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2) = 0 :=
          radBump_eq_zero_of_le hle
        have hsk0 : ∀ isHi : Bool, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ ((w.re : ℝ), (w.im : ℝ)) = 0 :=
          fun isHi => by unfold smoothKernel; dsimp only; rw [hrb0]; simp
        rw [hsk0 false, hsk0 true, ite_eq_right_iff.mpr (fun h => (hlo h.1).elim), zero_mul]
        exact ⟨le_rfl, le_rfl⟩
    · simp only [hval, false_and, ↓reduceIte]; exact ⟨le_rfl, le_rfl⟩
  exact ⟨Finset.sum_le_sum (fun bt hbt => (hpt bt hbt).1),
         Finset.sum_le_sum (fun bt hbt => (hpt bt hbt).2)⟩

/-- Step 2a of `S₁`: Inner 1D Riemann sum error along the Bézout line in `t`. -/
private lemma subPairS1_t_err_le (isHi : Bool) {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt} {r₁ s₁ : ℤ} (hprim1 : IsPrimitive z₁)
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hdet : r₁ * z₁.im + s₁ * z₁.re = 1)
    (hQ_le_trad : (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤ Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)))
    (hQ_le_Bmax : (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤
      Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ))) :
    let Q := fullModS0 P₀ k S z₁ z₂
    let N := (z₁.norm : ℝ)
    let S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
    let B_max := Real.sqrt (S_max / (4 ^ k : ℝ))
    let t_rad := Real.sqrt (2 * (M₁ : ℝ) / N)
    let bSet := (Finset.Icc (0 : ℤ) ⌈B_max⌉).filter (fun b₁ => Odd b₁.toNat ∧ 1 ≤ b₁)
    let S_disc := ∑ b₁ ∈ bSet,
      ∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
      ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
        if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
          smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
            (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
        else 0
    let S_mid := ∑ b₁ ∈ bSet,
      (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) *
      ((1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ))
    |S_disc - S_mid| ≤ 16384000 * (Q : ℝ) / (η * δ_ang ^ 2) := by
  intro Q N S_max B_max t_rad bSet S_disc S_mid
  have hQ_pos : 1 ≤ Q := fullModS0_pos hS z₁ z₂
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hz₁_pos : (0 : ℤ) < z₁.norm := by omega
  have hz₂_pos : (0 : ℤ) < z₂.norm := by omega
  have hN_ge : (D₀ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hz₁_lo
  have hN_le : N ≤ 2 * (D₀ : ℝ) := by
    have h1 : N ≤ (D₁ : ℝ) := by dsimp only [N]; exact_mod_cast hz₁_hi
    have h2 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
    linarith
  have hN_pos : 0 < N := lt_of_lt_of_le hD₀p hN_ge
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  have hB_ge1 : 1 ≤ B_max := le_trans (by exact_mod_cast hQ_pos) hQ_le_Bmax
  have h4kB2 : (4 ^ k : ℝ) * B_max ^ 2 = S_max := by
    dsimp only [B_max]; rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  -- For each `b₁ ∈ bSet`, `b₁ ≤ ⌈B_max⌉ ≤ 2 * B_max` (since `1 ≤ B_max`)
  have hbSet_card : (bSet.card : ℝ) ≤ 2 * B_max := by
    have hsub : bSet ⊆ Finset.Icc (1 : ℤ) ⌈B_max⌉ := fun b₁ hb₁ => by
      rcases Finset.mem_filter.mp hb₁ with ⟨hI, _, h1⟩
      exact Finset.mem_Icc.mpr ⟨h1, (Finset.mem_Icc.mp hI).2⟩
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have hceil_lt : (⌈B_max⌉ : ℝ) < B_max + 1 := Int.ceil_lt_add_one B_max
    have h1 : (bSet.card : ℝ) ≤ (⌈B_max⌉ : ℝ) := by
      have hceil_ge1 : (1 : ℤ) ≤ ⌈B_max⌉ := by exact_mod_cast (hB_ge1.trans (Int.le_ceil B_max))
      have : (bSet.card : ℤ) ≤ ⌈B_max⌉ := by omega
      exact_mod_cast this
    linarith
  have hper_b : ∀ b₁ ∈ bSet,
      |(∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
          if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
            smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
              (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
          else 0) -
       (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) *
        ((1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ))| ≤
      (Q : ℝ) * (4 * (64000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (M₀ : ℝ))) * (4 * t_rad)) := by
    intro b₁ hb₁
    rcases Finset.mem_filter.mp hb₁ with ⟨hI, _, hb1_ge⟩
    have hb1_le : (b₁ : ℝ) ≤ 2 * B_max := by
      have : (b₁ : ℝ) ≤ (⌈B_max⌉ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hI).2
      linarith [Int.ceil_lt_add_one B_max]
    have hb1_pos : (0 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b₁)
    have hcount_le : (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) ≤
        (Q : ℝ) := by
      set b₀ : ℕ := (b₁ % (Q : ℤ)).toNat
      have hb₀_eq : (b₀ : ℤ) = b₁ % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
      have hfeq : (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)) =
          (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)) := by
        ext uv; simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        have h1 : (b₀ : ℤ) ≡ b₁ [ZMOD (Q : ℤ)] := by rw [hb₀_eq]; exact Int.mod_modEq _ _
        have h2 := (h1.pow 2).mul_left (4 ^ k : ℤ)
        change _ % (Q : ℤ) = _ % (Q : ℤ) at h2; rw [h2]
      rw [hfeq]
      exact_mod_cast countB1ModQ_le hS hprim1 b₀
    let ft : ℝ → ℝ := fun t =>
      smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) t) * (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
    have hft_cont : Continuous ft :=
      ((smoothKernel_continuous isHi hη hδ (by omega) hM₀₁ hz₁_pos hz₂_pos).comp
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.sub (continuous_id.mul continuous_const)))).mul continuous_const
    have hft_supp : ∀ t : ℝ, t < tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad ∨ tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad < t → ft t = 0 :=
      fun t ht => by dsimp only [ft]; rw [supp_t_smoothKernelS1 isHi hM₀ hM₀₁ hz₁_pos hdet (b₁ : ℝ) t ht, zero_mul]
    have hft_lip : ∀ x y : ℝ, |ft x - ft y| ≤
        (64000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (M₀ : ℝ))) * |x - y| := fun x y => by
      dsimp only [ft]
      rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))]
      have hlipK := smoothKernel_lipschitz isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2
        hz₁_lo hz₁_hi hz₂_lo hz₂_hi (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) x) (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) y)
      have hdw : |(wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) x).1 - (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) y).1| +
          |(wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) x).2 - (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) y).2| ≤ 4 * Real.sqrt (D₀ : ℝ) * |x - y| := by
        dsimp only [wParamS1]
        have h1 : (4 ^ k : ℝ) * (max 0 (b₁ : ℝ)) ^ 2 * (r₁ : ℝ) + x * (z₁.re : ℝ) -
            ((4 ^ k : ℝ) * (max 0 (b₁ : ℝ)) ^ 2 * (r₁ : ℝ) + y * (z₁.re : ℝ)) = (x - y) * (z₁.re : ℝ) := by ring
        have h2 : (4 ^ k : ℝ) * (max 0 (b₁ : ℝ)) ^ 2 * (s₁ : ℝ) - x * (z₁.im : ℝ) -
            ((4 ^ k : ℝ) * (max 0 (b₁ : ℝ)) ^ 2 * (s₁ : ℝ) - y * (z₁.im : ℝ)) = -(x - y) * (z₁.im : ℝ) := by ring
        rw [h1, h2, abs_mul, abs_mul, abs_neg]
        have hN_sq : Real.sqrt N ≤ 2 * Real.sqrt (D₀ : ℝ) := by
          have : N ≤ 4 * (D₀ : ℝ) := by linarith
          exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
        have hre : |(z₁.re : ℝ)| ≤ 2 * Real.sqrt (D₀ : ℝ) :=
          (show |(z₁.re : ℝ)| ≤ Real.sqrt N by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hN_eq]; linarith [sq_nonneg (z₁.im : ℝ)])).trans hN_sq
        have him : |(z₁.im : ℝ)| ≤ 2 * Real.sqrt (D₀ : ℝ) :=
          (show |(z₁.im : ℝ)| ≤ Real.sqrt N by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hN_eq]; linarith [sq_nonneg (z₁.re : ℝ)])).trans hN_sq
        calc |x - y| * |(z₁.re : ℝ)| + |x - y| * |(z₁.im : ℝ)|
            = |x - y| * (|(z₁.re : ℝ)| + |(z₁.im : ℝ)|) := by ring
          _ ≤ |x - y| * (4 * Real.sqrt (D₀ : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = 4 * Real.sqrt (D₀ : ℝ) * |x - y| := by ring
      have hmax_le : 2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ) ≤ 4 * (4 ^ k : ℝ) * B_max := by
        rw [max_eq_right hb1_pos.le]; nlinarith [show (0 : ℝ) ≤ 4 ^ k by positivity]
      calc _ ≤ ((4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * (4 * Real.sqrt (D₀ : ℝ) * |x - y|)) *
            (4 * (4 ^ k : ℝ) * B_max) :=
            mul_le_mul (hlipK.trans (mul_le_mul_of_nonneg_left hdw (by positivity))) hmax_le (by positivity) (by positivity)
        _ = (64000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (M₀ : ℝ))) * |x - y| := by
            field_simp [hη.ne', hδ.ne', hM₀p.ne', (Real.sqrt_pos.mpr hD₀p).ne']; ring
    have hconst : (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) *
        ((1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ)) =
        ∑ _uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        (1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_uv : ∀ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        |(∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
            if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then ft (t : ℝ) else 0) -
          (1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ)| ≤
        4 * (64000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (M₀ : ℝ))) * (4 * t_rad) := fun uv _ => by
      rw [← integral_t_smoothKernelS1_eq isHi hδ hη hM₀ hM₀₁ hQ_pos hz₁_pos hz₂_pos hdet (b₁ : ℝ)]
      have h1 := riemann_sum_1d_lipschitz_err hQ_pos ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)
        (by linarith [Real.sqrt_nonneg (2 * (M₁ : ℝ) / N)] : tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad ≤ tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad)
        (by positivity) ft hft_cont hft_supp hft_lip
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith [hQ_le_trad]
    refine (Finset.sum_le_sum hper_uv).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcount_le (by positivity)
  dsimp only [S_disc, S_mid]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hper_b).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hB2_trad : (4 ^ k : ℝ) * B_max ^ 2 * t_rad ≤ 4 * (M₀ : ℝ) := by
    rw [h4kB2]
    have hprod : S_max * t_rad = 2 * (M₁ : ℝ) := by
      dsimp only [S_max, t_rad]
      rw [← Real.sqrt_mul (by positivity), show 2 * (M₁ : ℝ) * N * (2 * (M₁ : ℝ) / N) = (2 * (M₁ : ℝ)) ^ 2 by
        field_simp [hN_pos.ne'], Real.sqrt_sq (by positivity)]
    have hM12R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
    linarith
  calc (bSet.card : ℝ) * ((Q : ℝ) * (4 * (64000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (M₀ : ℝ))) * (4 * t_rad)))
      ≤ (2 * B_max) * ((Q : ℝ) * (4 * (64000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (M₀ : ℝ))) * (4 * t_rad))) :=
        mul_le_mul_of_nonneg_right hbSet_card (by positivity)
    _ = ((4 ^ k : ℝ) * B_max ^ 2 * t_rad) * (2048000 * (Q : ℝ) / (η * δ_ang ^ 2 * (M₀ : ℝ))) := by ring
    _ ≤ (4 * (M₀ : ℝ)) * (2048000 * (Q : ℝ) / (η * δ_ang ^ 2 * (M₀ : ℝ))) :=
        mul_le_mul_of_nonneg_right hB2_trad (by positivity)
    _ = 8192000 * (Q : ℝ) / (η * δ_ang ^ 2) := by field_simp [hη.ne', hδ.ne', hM₀p.ne']; ring
    _ ≤ 16384000 * (Q : ℝ) / (η * δ_ang ^ 2) := by
        have hpos : 0 ≤ (Q : ℝ) / (η * δ_ang ^ 2) := by positivity
        linarith [show 8192000 * (Q : ℝ) / (η * δ_ang ^ 2) = 8192000 * ((Q : ℝ) / (η * δ_ang ^ 2)) by ring,
          show 16384000 * (Q : ℝ) / (η * δ_ang ^ 2) = 16384000 * ((Q : ℝ) / (η * δ_ang ^ 2)) by ring]

/-- Step 2b of `S₁`: Outer 1D Riemann sum error in `b₁` over odd residue classes mod `Q`. -/
private lemma subPairS1_b_err_le (isHi : Bool) {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt} (hprim1 : IsPrimitive z₁)
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hQ_le_Bmax : (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤
      Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ))) :
    let Q := fullModS0 P₀ k S z₁ z₂
    let N := (z₁.norm : ℝ)
    let S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
    let B_max := Real.sqrt (S_max / (4 ^ k : ℝ))
    let bSet := (Finset.Icc (0 : ℤ) ⌈B_max⌉).filter (fun b₁ => Odd b₁.toNat ∧ 1 ≤ b₁)
    let S_mid := ∑ b₁ ∈ bSet,
      (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) *
      ((1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ))
    let I_pol := radIntegral M₀ M₁ *
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₁)) *
        smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₂))) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))
    |S_mid - (((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2) * I_pol| ≤
      24000000 * (2 ^ k : ℝ) * (Q : ℝ) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
        (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
  intro Q N S_max B_max bSet S_mid I_pol
  set R := Real.sqrt (2 * (M₁ : ℝ))
  have hQ_pos : 1 ≤ Q := fullModS0_pos hS z₁ z₂
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hz₁_pos : (0 : ℤ) < z₁.norm := by omega
  have hz₂_pos : (0 : ℤ) < z₂.norm := by omega
  have hN_ge : (D₀ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hz₁_lo
  have hN_le : N ≤ 2 * (D₀ : ℝ) := by
    have h1 : N ≤ (D₁ : ℝ) := by dsimp only [N]; exact_mod_cast hz₁_hi
    have h2 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
    linarith
  have hN_pos : 0 < N := lt_of_lt_of_le hD₀p hN_ge
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  have hS_pos : 0 < S_max := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B_max := Real.sqrt_pos.mpr (by positivity)
  have h4kB2 : (4 ^ k : ℝ) * B_max ^ 2 = S_max := by
    dsimp only [B_max]; rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hSmid_eq : S_mid =
      ∑ b₀ ∈ (Finset.range Q).filter Odd,
        ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) *
        ∑ b₁ ∈ Finset.Icc (⌊(0 : ℝ)⌋ : ℤ) ⌈B_max⌉,
          if (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) then smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0 := by
    have h2Q : (2 : ℤ) ∣ (Q : ℤ) := by
      dsimp only [Q, fullModS0]; push_cast
      exact dvd_mul_of_dvd_left ⟨4 * (4 ^ k : ℤ), by ring⟩ _
    have hpart : ∀ b₁ ∈ Finset.Icc (0 : ℤ) ⌈B_max⌉,
        (if Odd b₁.toNat ∧ 1 ≤ b₁ then
          (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
            ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) *
          ((1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ))
        else 0) =
        ∑ b₀ ∈ (Finset.range Q).filter Odd,
          ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) *
            if (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) then smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0 := by
      intro b₁ hb₁
      have hb1_nn : (0 : ℤ) ≤ b₁ := (Finset.mem_Icc.mp hb₁).1
      set r₀ : ℕ := (b₁ % (Q : ℤ)).toNat
      have hr₀_eq : (r₀ : ℤ) = b₁ % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
      have hr₀_lt : r₀ < Q := by
        have : (r₀ : ℤ) < (Q : ℤ) := by rw [hr₀_eq]; exact Int.emod_lt_of_pos _ hQZ_pos
        exact_mod_cast this
      have hodd_iff : Odd b₁.toNat ↔ Odd r₀ := by
        rw [Nat.odd_iff, Nat.odd_iff]
        have h1 : ((b₁.toNat % 2 : ℕ) : ℤ) = b₁ % 2 := by
          rw [Int.natCast_emod, Int.toNat_of_nonneg hb1_nn]; rfl
        have h2 : ((r₀ % 2 : ℕ) : ℤ) = b₁ % 2 := by
          rw [Int.natCast_emod, hr₀_eq]; exact Int.emod_emod_of_dvd _ h2Q
        omega
      have hdvd_iff : ∀ b₀ ∈ (Finset.range Q).filter Odd, (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) ↔ b₀ = r₀ := by
        intro b₀ hb₀
        have hlt : b₀ < Q := Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1
        constructor
        · intro hd
          have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
          rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)] at he
          have : (b₀ : ℤ) = (r₀ : ℤ) := by rw [hr₀_eq, he]
          exact_mod_cast this
        · rintro rfl
          rw [hr₀_eq]
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod b₁ _).symm)
      have hrhs_col : (∑ b₀ ∈ (Finset.range Q).filter Odd,
          ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) *
            if (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) then smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0) =
          if r₀ ∈ (Finset.range Q).filter Odd then
            ((countB1ModQ P₀ k S z₁ z₂ r₀ : ℝ) / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ)
          else 0 := by
        have h1 : (∑ b₀ ∈ (Finset.range Q).filter Odd,
            ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) *
              if (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) then smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0) =
            ∑ b₀ ∈ (Finset.range Q).filter Odd,
              if b₀ = r₀ then ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0 :=
          Finset.sum_congr rfl (fun b₀ hb₀ => by simp only [hdvd_iff b₀ hb₀]; split_ifs <;> ring)
        rw [h1, Finset.sum_ite_eq']
      rw [hrhs_col]
      simp only [Finset.mem_filter, Finset.mem_range.mpr hr₀_lt, true_and, ← hodd_iff]
      by_cases hb0 : b₁ = 0
      · subst hb0; unfold smoothLineIntS1; simp
      · have hb1_ge : 1 ≤ b₁ := by omega
        simp only [hb1_ge, and_true]
        split_ifs
        · have hfeq : (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
              ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)) =
              (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
              ((4 ^ k : ℤ) * (r₀ : ℤ) ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)) := by
            ext uv; simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            have h1 : (r₀ : ℤ) ≡ b₁ [ZMOD (Q : ℤ)] := by rw [hr₀_eq]; exact Int.mod_modEq _ _
            have h2 := (h1.pow 2).mul_left (4 ^ k : ℤ)
            change _ % (Q : ℤ) = _ % (Q : ℤ) at h2; rw [h2]
          unfold countB1ModQ; rw [hfeq]; ring
        · rfl
    dsimp only [S_mid, bSet]
    rw [Finset.sum_filter, show (⌊(0 : ℝ)⌋ : ℤ) = 0 by norm_num]
    rw [Finset.sum_congr rfl hpart]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b₀ _ => (Finset.mul_sum _ _ _).symm)
  -- Apply `riemann_sum_1d_lipschitz_err` to `smoothLineIntS1` for each odd `b₀ < Q`!
  have hJ_int_eq : (∫ b₁ in ((0 : ℝ) - (Q : ℝ))..(B_max + (Q : ℝ)),
      smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) = I_pol := by
    have hJ_zero_le : ∀ b : ℝ, b ≤ 0 → smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b = 0 := fun b hb => by
      unfold smoothLineIntS1; rw [max_eq_left hb]; simp
    have hJ_zero_gt : ∀ b : ℝ, B_max < b → smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b = 0 := fun b hb => by
      unfold smoothLineIntS1
      have hb_pos : 0 < b := lt_trans hB_pos hb
      rw [max_eq_right hb_pos.le]
      have hzero : ∀ s : ℝ, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
          ((s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) / N,
           (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) / N) = 0 := fun s => by
        refine smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ ?_
        have hnum : (s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) ^ 2 +
            (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) ^ 2 =
            (s ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
        have hnum' : ((s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) / N) ^ 2 +
            ((-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) / N) ^ 2 =
            (s ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2) / N := by
          rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; field_simp [hN_pos.ne']
        rw [hnum', lt_div_iff₀ hN_pos]
        have hlt : S_max < (4 ^ k : ℝ) * b ^ 2 := by
          have h1 : B_max ^ 2 < b ^ 2 := pow_lt_pow_left₀ hb hB_pos.le (by norm_num)
          rw [← h4kB2]; exact mul_lt_mul_of_pos_left h1 (by positivity)
        have hlt2 : S_max ^ 2 < ((4 ^ k : ℝ) * b ^ 2) ^ 2 := pow_lt_pow_left₀ hlt hS_pos.le (by norm_num)
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ) * N)] at hlt2
        linarith [sq_nonneg s]
      dsimp only [N, S_max] at hzero ⊢
      simp_rw [hzero, zero_mul, intervalIntegral.integral_zero, mul_zero]
    have hJ_cont : Continuous (smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂) := by
      rw [Metric.continuous_iff]
      intro b ε hε
      set L_b := 1000000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))
      have hLb_pos : 0 < L_b := by positivity
      refine ⟨ε / L_b, div_pos hε hLb_pos, fun x hx => ?_⟩
      rw [Real.dist_eq] at hx ⊢
      calc |smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ x - smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b|
          ≤ L_b * |x - b| := smoothLineIntS1_lipschitz isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi x b
        _ < L_b * (ε / L_b) := mul_lt_mul_of_pos_left hx hLb_pos
        _ = ε := mul_div_cancel₀ _ hLb_pos.ne'
    have hleft : (∫ b₁ in ((0 : ℝ) - (Q : ℝ))..(0 : ℝ), smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) = 0 := by
      have h1 : (∫ b₁ in ((0 : ℝ) - (Q : ℝ))..(0 : ℝ), smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) =
          ∫ _b₁ in ((0 : ℝ) - (Q : ℝ))..(0 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr (fun b₁ hb₁ =>
          hJ_zero_le b₁ (Set.uIcc_of_le (by linarith : (0 : ℝ) - (Q : ℝ) ≤ 0) ▸ hb₁).2)
      rw [h1, intervalIntegral.integral_zero]
    have hright : (∫ b₁ in B_max..(B_max + (Q : ℝ)), smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun b₁ hb₁ => hJ_zero_gt b₁ hb₁.1)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) ((0 : ℝ) - (Q : ℝ)) 0)
      (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 B_max)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) ((0 : ℝ) - (Q : ℝ)) B_max)
      (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) B_max (B_max + (Q : ℝ)))
    have hmid_eq : (∫ b₁ in (0 : ℝ)..B_max, smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) = I_pol := by
      rw [integral_smoothLineIntS1_eq_2d isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hz₁_pos hz₂_pos]
      exact integral_smoothKernel_eq_polar isHi hδ hδ4 hη hη4 hM₀ hM₀₁ le_rfl hz₁_pos hz₂_pos
    linarith
  have hb_err : |S_mid -
      (((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2) * I_pol| ≤
      24000000 * (2 ^ k : ℝ) * (Q : ℝ) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
        (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
    have hJ_cont : Continuous (smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂) := by
      rw [Metric.continuous_iff]
      intro b ε hε
      set L_b := 1000000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))
      have hLb_pos : 0 < L_b := by positivity
      refine ⟨ε / L_b, div_pos hε hLb_pos, fun x hx => ?_⟩
      rw [Real.dist_eq] at hx ⊢
      calc _ ≤ L_b * |x - b| := smoothLineIntS1_lipschitz isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi x b
        _ < L_b * (ε / L_b) := mul_lt_mul_of_pos_left hx hLb_pos
        _ = ε := mul_div_cancel₀ _ hLb_pos.ne'
    have hJ_supp : ∀ b : ℝ, b < 0 ∨ B_max < b → smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b = 0 := fun b hb => by
      rcases hb with h | h
      · unfold smoothLineIntS1; rw [max_eq_left h.le]; simp
      · unfold smoothLineIntS1
        have hb_pos : 0 < b := lt_trans hB_pos h
        rw [max_eq_right hb_pos.le]
        have hzero : ∀ s : ℝ, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
            ((s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) / N,
             (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) / N) = 0 := fun s => by
          refine smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ ?_
          have hnum : (s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) ^ 2 +
              (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) ^ 2 =
              (s ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
          have hnum' : ((s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) / N) ^ 2 +
              ((-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) / N) ^ 2 =
              (s ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2) / N := by
            rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; field_simp [hN_pos.ne']
          rw [hnum', lt_div_iff₀ hN_pos]
          have hlt : S_max < (4 ^ k : ℝ) * b ^ 2 := by
            have h1 : B_max ^ 2 < b ^ 2 := pow_lt_pow_left₀ h hB_pos.le (by norm_num)
            rw [← h4kB2]; exact mul_lt_mul_of_pos_left h1 (by positivity)
          have hlt2 : S_max ^ 2 < ((4 ^ k : ℝ) * b ^ 2) ^ 2 := pow_lt_pow_left₀ hlt hS_pos.le (by norm_num)
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ) * N)] at hlt2
          linarith [sq_nonneg s]
        dsimp only [N, S_max] at hzero ⊢
        simp_rw [hzero, zero_mul, intervalIntegral.integral_zero, mul_zero]
    have hrhs_sum : (((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2) * I_pol =
        ∑ b₀ ∈ (Finset.range Q).filter Odd,
          ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) * ((1 / (Q : ℝ)) * I_pol) := by
      rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun b₀ _ => by ring)
    rw [hSmid_eq, hrhs_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_b0 : ∀ b₀ ∈ (Finset.range Q).filter Odd,
        |((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) *
            (∑ b₁ ∈ Finset.Icc (⌊(0 : ℝ)⌋ : ℤ) ⌈B_max⌉,
              if (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) then smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0) -
          ((countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ)) * ((1 / (Q : ℝ)) * I_pol)| ≤
        1 * (12000000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (D₀ : ℝ))) := fun b₀ _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ))]
      have hcnt1 : (countB1ModQ P₀ k S z₁ z₂ b₀ : ℝ) / (Q : ℝ) ≤ 1 :=
        (div_le_one hQR_pos).mpr (by exact_mod_cast countB1ModQ_le hS hprim1 b₀)
      have h1d := riemann_sum_1d_lipschitz_err hQ_pos (b₀ : ℤ) hB_pos.le (by positivity)
        (smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂) hJ_cont hJ_supp
        (smoothLineIntS1_lipschitz isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi)
      rw [hJ_int_eq] at h1d
      have h1d' : |(∑ b₁ ∈ Finset.Icc (⌊(0 : ℝ)⌋ : ℤ) ⌈B_max⌉,
            if (Q : ℤ) ∣ (b₁ - (b₀ : ℤ)) then smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ) else 0) -
          (1 / (Q : ℝ)) * I_pol| ≤ 12000000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
        refine h1d.trans ?_
        have hB3 : B_max - 0 + 2 * (Q : ℝ) ≤ 3 * B_max := by linarith [hQ_le_Bmax]
        calc _ ≤ 4 * (1000000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))) * (3 * B_max) :=
              mul_le_mul_of_nonneg_left hB3 (by positivity)
          _ = _ := by ring
      exact mul_le_mul hcnt1 h1d' (abs_nonneg _) zero_le_one
    refine (Finset.sum_le_sum hper_b0).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, one_mul]
    have hcard_odd : (((Finset.range Q).filter Odd).card : ℝ) ≤ (Q : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.range Q) Odd
      rw [Finset.card_range] at h1; exact_mod_cast h1
    have h4kB_le : (4 ^ k : ℝ) * B_max ≤ 2 * (2 ^ k : ℝ) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := by
      have h1 : (4 ^ k : ℝ) * B_max = (2 ^ k : ℝ) * Real.sqrt S_max := by
        dsimp only [B_max]
        rw [Real.sqrt_div (by positivity)]
        have h42 : Real.sqrt (4 ^ k : ℝ) = (2 ^ k : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
        have h4sq : (4 ^ k : ℝ) = (2 ^ k : ℝ) * (2 ^ k : ℝ) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        rw [h42, h4sq]; field_simp [(by positivity : (2 ^ k : ℝ) ≠ 0)]
      have h2 : S_max ≤ 4 * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) := by
        dsimp only [S_max]
        have : 2 * (M₁ : ℝ) * N ≤ 16 * ((M₁ : ℝ) * (D₀ : ℝ)) := by nlinarith
        exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by norm_num])
      have h3 : Real.sqrt S_max ≤ 2 * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) :=
        (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
      rw [h1]
      calc (2 ^ k : ℝ) * Real.sqrt S_max
          ≤ (2 ^ k : ℝ) * (2 * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    calc (((Finset.range Q).filter Odd).card : ℝ) * (12000000 * (4 ^ k : ℝ) * B_max / (η * δ_ang ^ 2 * (D₀ : ℝ)))
        ≤ (Q : ℝ) * (12000000 * (2 * (2 ^ k : ℝ) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) / (η * δ_ang ^ 2 * (D₀ : ℝ))) :=
          mul_le_mul hcard_odd (by
            rw [mul_assoc (12000000 : ℝ)]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4kB_le (by norm_num)) (by positivity))
            (by positivity) hQR_pos.le
      _ = 24000000 * (2 ^ k : ℝ) * (Q : ℝ) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
            (η * δ_ang ^ 2 * (D₀ : ℝ)) := by ring
  exact hb_err

/-- Single-subset `S₁` main-term error bound for `(S, z₁, z₂)`. -/
theorem abs_subPairS1_sub_subMainS0_le {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt} (hprim1 : IsPrimitive z₁) (hprim2 : IsPrimitive z₂)
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (h1_le : 1 ≤ δ_ang * Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ)))
    (hQ_le_trad : (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤ Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)))
    (hQ_le_Bmax : (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤
      Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ))) :
    |subPairS1 P₀ k δ_ang M₀ M₁ S z₁ z₂ - subMainS0 P₀ k δ_ang M₀ M₁ S z₁ z₂| ≤
      16384000 * (fullModS0 P₀ k S z₁ z₂ : ℝ) / (η * δ_ang ^ 2) +
      24000000 * (2 ^ k : ℝ) * (fullModS0 P₀ k S z₁ z₂ : ℝ) *
        Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) / (η * δ_ang ^ 2 * (D₀ : ℝ)) +
      256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
  set Q := fullModS0 P₀ k S z₁ z₂
  have hQ_pos : 1 ≤ Q := fullModS0_pos hS z₁ z₂
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hprim1 with ⟨s₁, r₁, hrs₁⟩
  have hdet : r₁ * z₁.im + s₁ * z₁.re = 1 := by linarith
  have hS1_sand := subPairS1_sandwich_bt (k := k) hS hδ hδ4 hη hη4 hM₀ hM₀₁ hD₀ hz₁_lo hz₂_lo hdet h1_le
  have hS1_approx : ∀ isHi : Bool,
      let N := (z₁.norm : ℝ)
      let S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
      let B_max := Real.sqrt (S_max / (4 ^ k : ℝ))
      let t_rad := Real.sqrt (2 * (M₁ : ℝ) / N)
      let bSet := (Finset.Icc (0 : ℤ) ⌈B_max⌉).filter (fun b₁ => Odd b₁.toNat ∧ 1 ≤ b₁)
      let S_disc := ∑ b₁ ∈ bSet,
        ∑ uv ∈ (validWModQ P₀ k S z₁ z₂).filter (fun uv =>
          ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ)),
        ∑ t ∈ Finset.Icc ⌊tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) - t_rad⌋ ⌈tCenterS1 k z₁ r₁ s₁ (b₁ : ℝ) + t_rad⌉,
          if (Q : ℤ) ∣ (t - ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁)) then
            smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (wParamS1 k z₁ r₁ s₁ (b₁ : ℝ) (t : ℝ)) *
              (2 * (4 ^ k : ℝ) * max 0 (b₁ : ℝ))
          else 0
      let I_pol := radIntegral M₀ M₁ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₁)) *
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₂))) /
        Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))
      |S_disc - (((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2) * I_pol| ≤
        16384000 * (Q : ℝ) / (η * δ_ang ^ 2) +
        24000000 * (2 ^ k : ℝ) * (Q : ℝ) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
          (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
    intro isHi N S_max B_max t_rad bSet S_disc I_pol
    have ht_err := subPairS1_t_err_le isHi hS hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2 hprim1
      hz₁_lo hz₁_hi hz₂_lo hz₂_hi hdet hQ_le_trad hQ_le_Bmax
    have hb_err := subPairS1_b_err_le isHi hS hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2 hprim1
      hz₁_lo hz₁_hi hz₂_lo hz₂_hi hQ_le_Bmax
    set S_mid := ∑ b₁ ∈ bSet,
      (((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
        ((4 ^ k : ℤ) * b₁ ^ 2) % (Q : ℤ) = ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card : ℝ) *
      ((1 / (Q : ℝ)) * smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ (b₁ : ℝ))
    calc _ = |(S_disc - S_mid) + (S_mid - (((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2) * I_pol)| := by ring_nf
      _ ≤ |S_disc - S_mid| + |S_mid - (((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2) * I_pol| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- Step 3: Combine `hS1_sand`, `hS1_approx`, `sum_countB1ModQ_odd_eq`, and `polar_sandwich_gap_le`!
  obtain ⟨hI_lo, hI_hi, hI_gap⟩ := polar_sandwich_gap_le hδ hδ4 hη hη4 hM₀ hM₀₁ hD₀ hz₁_lo hz₂_lo
  set C := ((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) / (Q : ℝ) ^ 2
  have hC_eq : C = (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
      oddLocalDensityS0 P₀ S z₁ z₂ := sum_countB1ModQ_odd_eq hS hprim1 hprim2
  have hmain_eq : subMainS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ = C * (radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂) := by
    unfold subMainS0 archMain; rw [hC_eq]; ring
  have hC_nn : 0 ≤ C := by positivity
  have hC_le : C ≤ 4 * (4 ^ k : ℝ) := by
    have hsum_le : (∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀) ≤ Q * Q := by
      calc _ ≤ ∑ _b₀ ∈ (Finset.range Q).filter Odd, Q := Finset.sum_le_sum (fun b₀ _ => countB1ModQ_le hS hprim1 b₀)
        _ = ((Finset.range Q).filter Odd).card * Q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.range Q).card * Q := Nat.mul_le_mul_right Q (Finset.card_filter_le _ _)
        _ = Q * Q := by rw [Finset.card_range]
    have hC_le1 : C ≤ 1 := by
      dsimp only [C]; rw [div_le_one (by positivity)]
      have hR : ((∑ b₀ ∈ (Finset.range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) ≤ ((Q * Q : ℕ) : ℝ) :=
        by exact_mod_cast hsum_le
      simpa [sq] using hR
    have h4k : (1 : ℝ) ≤ 4 * (4 ^ k : ℝ) := by
      have : (1 : ℝ) ≤ (4 ^ k : ℝ) := one_le_pow₀ (by norm_num); linarith
    linarith
  have hgap_C : C * ((radIntegral M₀ M₁ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
      smoothAngWeight true η δ_ang (φ + Complex.arg (gToComplex z₁)) *
      smoothAngWeight true η δ_ang (φ + Complex.arg (gToComplex z₂))) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) -
      (radIntegral M₀ M₁ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
      smoothAngWeight false η δ_ang (φ + Complex.arg (gToComplex z₁)) *
      smoothAngWeight false η δ_ang (φ + Complex.arg (gToComplex z₂))) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)))) ≤
      256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
    calc _ ≤ (4 * (4 ^ k : ℝ)) * (64 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
          mul_le_mul hC_le hI_gap (by linarith) (by positivity)
      _ = 256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by ring
  have hlo := abs_le.mp (hS1_approx false)
  have hhi := abs_le.mp (hS1_approx true)
  rw [hmain_eq, abs_le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hI_hi hC_nn
    linarith [hS1_sand.1, hlo.1, hgap_C]
  · have h1 := mul_le_mul_of_nonneg_left hI_lo hC_nn
    linarith [hS1_sand.2, hhi.2, hgap_C]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
