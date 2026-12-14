import Conjectures.Goldbach.Ogp12DiagonalWeighted.EnergySaving

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open scoped Classical
noncomputable section

def DiskAt (b : ℕ) (p j : ℕ) (Y : ℝ) :=
  ∀ M : Matrix (Fin 2) (Fin 2) ℤ, IsReduced 1 b M → IsPrimitiveForm M →
  ∀ lower upper : ℕ, (upper : ℝ) ≤ Y →
    diskSaving (Real.log Y ^ p) (Real.log Y ^ p / Real.sqrt Y) (Y / Real.log Y ^ j)
      (mobiusBandForm 1 b M true lower upper)

def DiskFamily (S : ℕ → Prop) : Prop := ∀ k p j : ℕ, ∀ᶠ Y : ℝ in atTop,
  ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log Y ^ k → S b → DiskAt b p j Y

theorem fixed_disk {b : ℕ} (hb : 1 ≤ b) (p j : ℕ) : ∀ᶠ Y : ℝ in atTop, DiskAt b p j Y := by
  have hh : ∀ᶠ Y : ℝ in atTop, ∀ M ∈ primReducedForms 1 b,
      ∀ lower upper : ℕ, (upper : ℝ) ≤ Y →
        diskSaving (Real.log Y ^ p) (Real.log Y ^ p / Real.sqrt Y) (Y / Real.log Y ^ j)
          (mobiusBandForm 1 b M true lower upper) := by
    rw [Filter.eventually_all_finset]
    intro M hm
    obtain ⟨hr, hp⟩ := mem_filter.mp hm
    have hM := (mem_reducedForms one_pos hb).mp hr
    filter_upwards [band_saving_form one_pos hb (Nat.coprime_one_left _) hM hp p j] with Y hy
    intro lower upper hupp den hd hden num₁ num₂ x₁ x₂ hx₁ hx₂
    refine le_trans (le_of_eq ?_) (hy true lower upper hupp den hd hden num₁ num₂ x₁ x₂ hx₁ hx₂)
    unfold Ogp12DiagonalWeighted_aux.fourier wave
    refine congrArg norm ?_
    refine tsum_congr fun z => ?_
    congr 2; push_cast; ring
  filter_upwards [hh] with Y hy
  exact fun M hr hp => hy M (mem_filter.mpr ⟨(mem_reducedForms one_pos hb).mpr hr, hp⟩)

theorem bounded_disks (B : ℕ) : DiskFamily (fun b => b ≤ B) := by
  intro k p j
  have hh : ∀ᶠ Y : ℝ in atTop, ∀ b ∈ Icc 1 B, DiskAt b p j Y := by
    rw [Filter.eventually_all_finset]
    exact fun b hb => fixed_disk (mem_Icc.mp hb).1 p j
  filter_upwards [hh] with Y hy
  exact fun b hb _ hbB => hy b (mem_Icc.mpr ⟨by omega, hbB⟩)

theorem disks_of_tail (ht : ∀ k p j : ℕ, ∃ B : ℕ, ∀ᶠ Y : ℝ in atTop,
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log Y ^ k → B ≤ b → DiskAt b p j Y) :
    DiskFamily (fun _ => True) := by
  intro k p j
  obtain ⟨B, hb⟩ := ht k p j
  filter_upwards [hb, bounded_disks B k p j] with Y hy hs
  intro b hb hby _
  exact (le_total b B).elim (hs b hb hby) (hy b hb hby)

private lemma raise_log {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hxy : x / 2 ≤ y)
    (hbig : (2 : ℝ) ^ (n + 1) ≤ x) : x ^ n ≤ y ^ (n + 1) := by
  have h₂ : (2 : ℝ) ^ n ≤ x / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rwa [pow_succ] at hbig
  calc
    x ^ n = (x / 2) ^ n * (2 : ℝ) ^ n := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    _ ≤ (x / 2) ^ n * (x / 2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (x / 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hxy _

lemma disk_scales {S : ℕ → Prop} (h : DiskFamily S) (E : ℝ) (m : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ Q : FormQuad,
    IsReduced 1 b Q.1 → IsPrimitiveForm Q.1 →
    ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
      let L := (Real.log X ^ m) ^ 28
      diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) (frozenBandQ 1 b Q X A) := by
  let k := ⌈E⌉₊
  let p := m * 28 * 320
  let j := m * 28 * 1000
  obtain ⟨Y₀, hY⟩ := eventually_atTop.mp (h (k+1) (p+1) (j+1))
  filter_upwards [eventually_gt_atTop 1, log_large 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually (eventually_ge_atTop Y₀),
    log_large (2 ^ (k+1)), log_large (2 ^ (p+1)), log_large (2 ^ (j+1))]
    with X hx hl hY₀ hk hp hj
  intro b hb hbx hS Q hM hprim A hA ha L
  have hx' := zero_lt_one.trans hx
  have hl' := Real.log_pos hx
  have hlog : Real.log X / 2 ≤ Real.log (A ^ 2) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hx' _) ha
    rw [Real.log_rpow hx'] at hh
    linarith only [hh]
  have hby : (b : ℝ) ≤ Real.log (A ^ 2) ^ (k+1) := by
    refine hbx.trans ((Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil E)).trans ?_)
    rw [Real.rpow_natCast]
    exact raise_log hl'.le hlog hk
  have hv : L ^ 320 ≤ Real.log (A ^ 2) ^ (p+1) := by
    simpa only [L, p, pow_mul] using raise_log hl'.le hlog hp
  have hu : L ^ 1000 ≤ Real.log (A ^ 2) ^ (j+1) := by
    simpa only [L, j, pow_mul] using raise_log hl'.le hlog hj
  have hd := hY (A ^ 2) (hY₀.trans ha) b hb hby hS Q.1 hM hprim (largeCut X) ⌊A ^ 2⌋₊
    (Nat.floor_le (sq_nonneg A))
  rw [frozenBandQ_eq_mobiusBandForm]
  intro den hdpos hden num₁ num₂ x₁ x₂ hx₁ hx₂
  have hwidth : L ^ 320 / A ≤ Real.log (A ^ 2) ^ (p+1) / Real.sqrt (A ^ 2) := by
    rw [Real.sqrt_sq hA.le]; exact div_le_div_of_nonneg_right hv hA.le
  exact (hd den hdpos (hden.trans hv) num₁ num₂ x₁ x₂ (hx₁.trans hwidth) (hx₂.trans hwidth)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by unfold L; positivity) hu)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
