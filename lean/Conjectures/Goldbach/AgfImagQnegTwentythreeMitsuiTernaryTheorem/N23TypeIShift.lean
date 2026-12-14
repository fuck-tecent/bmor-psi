import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMLogGeometry
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMTorus
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMCharShifts
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23VaughanBoxes

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold.NP

variable {K : Type} [Field K] [NumberField K]

private lemma typeI_shift_kernel (S : Finset (𝓞 K)) (x b : 𝓞 K) (t : Fr K)
    (f : 𝓞 K → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ y ∉ S, f y = 0) (hd : ∀ y, |f (y-b) - f y| ≤ B) :
    ‖∑ y ∈ S, (f y : ℂ) * wave t (x*y)‖ * ‖wave t (x*b)-1‖ ≤
      2 * (S.card : ℝ) * B := by
  let T := S.image (fun y => y+b)
  let U := T ∪ S
  have hcard : (U.card : ℝ) ≤ 2 * S.card := by
    have hc : U.card ≤ 2 * S.card := by
      have hT : T.card ≤ S.card := Finset.card_image_le
      have hU : U.card ≤ T.card + S.card := Finset.card_union_le _ _
      omega
    exact_mod_cast hc
  have hshift : (∑ y ∈ S, (f y : ℂ) * wave t (x*y)) * wave t (x*b) =
      ∑ y ∈ U, (f (y-b) : ℂ) * wave t (x*y) := by
    have hno : ∀ y ∈ U, y ∉ T → (f (y-b) : ℂ) * wave t (x*y) = 0 := by
      intro y _ hy
      have hn : y-b ∉ S := fun h => hy (Finset.mem_image.mpr ⟨y-b,h,sub_add_cancel _ _⟩)
      rw [hs _ hn,Complex.ofReal_zero,zero_mul]
    rw [←Finset.sum_subset (show T ⊆ U from Finset.subset_union_left) hno,
      Finset.sum_mul]
    unfold T
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    apply Finset.sum_congr rfl
    intro y _
    rw [add_sub_cancel_right,mul_add,wave_add,mul_assoc]
  have hbase : (∑ y ∈ S, (f y : ℂ) * wave t (x*y)) =
      ∑ y ∈ U, (f y : ℂ) * wave t (x*y) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro y _ hn
    rw [hs _ hn,Complex.ofReal_zero,zero_mul]
  rw [←norm_mul,mul_sub,mul_one,hshift,hbase,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _y ∈ U, B := by
      apply Finset.sum_le_sum
      intro y _
      rw [←sub_mul,norm_mul,norm_wave,mul_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
      exact hd y
    _ = U.card * B := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb

private lemma typeI_product_difference {a b p q L D u : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hu : 0 ≤ u) (hq : |q| ≤ 1)
    (hpq : |p-q| ≤ u) (ha : p ≠ 0 → |a| ≤ L) (hb : q ≠ 0 → |b| ≤ L)
    (hab : p ≠ 0 → q ≠ 0 → |a-b| ≤ D*u) :
    |a*p - b*q| ≤ (L+D)*u := by
  have hLu : L*u ≤ (L+D)*u :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hu
  by_cases hp0 : p = 0
  · rw [hp0,mul_zero,zero_sub,abs_neg,abs_mul]
    by_cases hq0 : q = 0
    · simp only [hq0,abs_zero,mul_zero]
      positivity
    rw [hp0,zero_sub,abs_neg] at hpq
    exact (mul_le_mul (hb hq0) hpq (abs_nonneg _) hL).trans hLu
  by_cases hq0 : q = 0
  · rw [hq0,mul_zero,sub_zero,abs_mul]
    rw [hq0,sub_zero] at hpq
    exact (mul_le_mul (ha hp0) hpq (abs_nonneg _) hL).trans hLu
  rw [show a*p - b*q = a*(p-q) + (a-b)*q by ring,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (ha hp0) hpq (abs_nonneg _) hL)
    ((mul_le_of_le_one_right (abs_nonneg _) hq).trans (hab hp0 hq0))

private lemma typeI_count {I : Ideal (𝓞 K)} {c : ℤ} {X : ℕ} (hX : 0 < X) :
    ((quotientBox c X I).card : ℝ) ≤ (3:ℝ)^deg K * (X : ℝ)^deg K := by
  have hcard : (quotientBox c X I).card ≤ (box K c X).card := Finset.card_filter_le _ _
  rw [card_box] at hcard
  rw [←mul_pow]
  exact_mod_cast hcard.trans (Nat.pow_le_pow_left (show 2*X+1 ≤ 3*X by omega) _)

private lemma typeI_inner_bound {c : ℤ} {X : ℕ} (hX : 0 < X)
    (I : Ideal (𝓞 K)) (t : Fr K) (i : Idx K) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (W : 𝓞 K → ℝ) (hW : ∀ y, y ∈ quotientBox c X I → |W y| ≤ L)
    (hDW : ∀ y z, y ∈ quotientBox c X I → z ∈ quotientBox c X I →
      |W y - W z| ≤ D * ht (y - z) / X) :
    ‖∑ y ∈ quotientBox c X I, (W y : ℂ) * (bump c X y : ℂ) * wave t y‖ *
      ‖wave t (Ideal.absNorm I • RingOfIntegers.basis K i) - 1‖ ≤
      2 * ((3:ℝ)^deg K * (X:ℝ)^deg K) * ((L+D) * ((Ideal.absNorm I:ℝ)/X)) := by
  let b := Ideal.absNorm I • RingOfIntegers.basis K i
  have hb : b ∈ I := by
    rw [show b = _ from nsmul_eq_mul (Ideal.absNorm I) (RingOfIntegers.basis K i)]
    exact I.mul_mem_right _ I.absNorm_mem
  let f (y : 𝓞 K) := if y ∈ I then W y * bump c X y else 0
  have hs : ∀ y ∉ quotientBox c X I, f y = 0 := by
    intro y hy
    by_cases h : y ∈ I
    · rw [show f y = _ from ite_eq_left h]
      exact mul_eq_zero_of_right _ (bump_eq_zero_of_notMem_box hX
        (fun hy' => hy (mem_quotientBox_iff.mpr ⟨hy', h⟩)))
    · exact ite_eq_right h
  have hm (y : 𝓞 K) (hy : y ∈ I) (hp : bump c X y ≠ 0) : y ∈ quotientBox c X I :=
    mem_quotientBox_iff.mpr ⟨of_not_not (mt (bump_eq_zero_of_notMem_box hX) hp), hy⟩
  have hd (y : 𝓞 K) : |f (y-b) - f y| ≤ (L+D) * ((Ideal.absNorm I:ℝ)/X) := by
    have hmem : y-b ∈ I ↔ y ∈ I := ⟨fun h => by simpa using I.add_mem h hb,
      fun h => I.sub_mem h hb⟩
    unfold f
    by_cases h : y ∈ I
    · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
      have hht : ht (y-b - y) = (Ideal.absNorm I:ℝ) := by
        rw [sub_sub_cancel_left,ht_neg]
        simpa [ht_basis, b] using ht_zsmul (Ideal.absNorm I) (RingOfIntegers.basis K i)
      have hbp := bump_lipschitz c X (y-b) y
      rw [hht] at hbp
      have hq : |bump c X y| ≤ 1 := by
        rw [abs_of_nonneg (bump_nonneg _ _ _)]; exact bump_le_one _ _ _
      refine typeI_product_difference hL hD (by positivity) hq hbp
        (fun hp => hW _ (hm _ (hmem.mpr h) hp)) (fun hp => hW _ (hm _ h hp)) ?_
      intro hp hq'
      have h' := hDW _ _ (hm _ (hmem.mpr h) hp) (hm _ h hq')
      rwa [hht,mul_div_assoc] at h'
    · rw [ite_eq_right (mt hmem.mp h), ite_eq_right h, sub_self, abs_zero]
      positivity
  have hsum := typeI_shift_kernel (quotientBox c X I) 1 b t f (by positivity) hs hd
  simp only [one_mul] at hsum
  have he : (∑ y ∈ quotientBox c X I, (f y : ℂ) * wave t y) =
      ∑ y ∈ quotientBox c X I, (W y : ℂ) * (bump c X y : ℂ) * wave t y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [f, ite_eq_left (mem_quotientBox_iff.mp hy).2, Complex.ofReal_mul]
  rw [he] at hsum
  apply hsum.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (typeI_count hX) (by norm_num)) (by positivity)

private lemma typeI_log_bound {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) {I : Ideal (𝓞 K)} {y : 𝓞 K} (hy : y ∈ quotientBox c X I) :
    |Real.log (Ideal.absNorm (idealDiv (spanI y) I) : ℝ)| ≤
      1 + (deg K : ℝ) * Real.log ((|(c:ℝ)| + geoConst K) * X) := by
  obtain ⟨hy', hd⟩ := mem_quotientBox.mp hy
  have hn : spanI y ≠ 0 := spanI_eq_zero.not.mpr (ne_zero_of_mem_box hc hX hy')
  have hle := absNorm_le_of_dvd hn (idealDiv_dvd hd)
  rw [absNorm_spanI] at hle
  have h := (Nat.cast_le.mpr hle).trans (nrm_box_bounds hc hy').2
  have hl := Real.log_le_log (Nat.cast_pos.mpr (absNorm_pos (idealDiv_ne_zero hn hd))) h
  rw [Real.log_pow] at hl
  rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact hl.trans (le_add_of_nonneg_left zero_le_one)

private lemma typeI_log_difference {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) {I : Ideal (𝓞 K)} {y z : 𝓞 K}
    (hy : y ∈ quotientBox c X I) (hz : z ∈ quotientBox c X I) :
    |Real.log (Ideal.absNorm (idealDiv (spanI y) I) : ℝ) -
      Real.log (Ideal.absNorm (idealDiv (spanI z) I) : ℝ)| ≤
      (deg K : ℝ) * geoConst K * ht (y-z) / X := by
  have hs (u : 𝓞 K) (hu : u ∈ quotientBox c X I) :
      Real.log (nrm u : ℝ) = Real.log (Ideal.absNorm I : ℝ) +
        Real.log (Ideal.absNorm (idealDiv (spanI u) I) : ℝ) := by
    obtain ⟨hu', hd⟩ := mem_quotientBox.mp hu
    have hn : spanI u ≠ 0 := spanI_eq_zero.not.mpr (ne_zero_of_mem_box hc hX hu')
    have hl := absNorm_pos (ne_zero_of_dvd_ne_zero hn hd)
    have hr := absNorm_pos (idealDiv_ne_zero hn hd)
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hr.ne'),
      ← Nat.cast_mul, ← map_mul, mul_idealDiv hd, absNorm_spanI]
  have h := log_nrm_box_sub hc hX (mem_quotientBox.mp hy).1 (mem_quotientBox.mp hz).1
  rwa [hs y hy, hs z hz, add_sub_add_left_eq_sub] at h

theorem typeI_shift (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (c : ℤ) (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ I : Ideal (𝓞 K),
      ∀ (t : Fr K) (i : Idx K),
        let E := C * Ideal.absNorm I * Real.log (X : ℝ) * (X : ℝ) ^ deg K / X
        let D := ‖wave t (Ideal.absNorm I • RingOfIntegers.basis K i) - 1‖
        (‖∑ y ∈ quotientBox c X I, (Real.log (Ideal.absNorm (idealDiv (spanI y) I) : ℝ) : ℂ) *
          (bump c X y : ℂ) * wave t y‖ * D ≤ E) ∧
        (‖∑ y ∈ quotientBox c X I, (bump c X y : ℂ) * wave t y‖ * D ≤ E) := by
  let M := |(c:ℝ)| + geoConst K
  have hM : 1 ≤ M := (one_le_geoConst K).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let D := (deg K : ℝ) * geoConst K
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (geoConst_pos K).le
  let A := 1 + (deg K : ℝ) * Real.log M + D
  have hA : 0 ≤ A := by
    unfold A
    have := Real.log_nonneg hM
    positivity
  let L := (deg K : ℝ) + A / Real.log 2
  let C := max 1 (2 * (3:ℝ)^deg K * L)
  refine ⟨C,le_max_left _ _,?_⟩
  intro X hX I t i
  have hX0 : 0 < X := by omega
  have hX1 : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hX2 : (1:ℝ) ≤ X := by linarith
  have hX3 : (0:ℝ) < X := Nat.cast_pos.mpr hX0
  have hln := Real.log_le_log (by norm_num : (0:ℝ) < 2) hX1
  have hlnX := Real.log_nonneg hX2
  have hln2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let B := 1 + (deg K : ℝ) * Real.log (M * X)
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hM hX2)))
  have hBL : B + D ≤ L * Real.log X := by
    have hA' : A ≤ A / Real.log 2 * Real.log X := by
      calc
        _ = A / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hln2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hln (div_nonneg hA hln2.le)
    unfold B L
    rw [Real.log_mul hM0.ne' hX3.ne']
    unfold A at *
    linarith only [hA']
  have hE : 2 * ((3:ℝ)^deg K * (X:ℝ)^deg K) * ((B+D) * ((Ideal.absNorm I:ℝ)/X)) ≤
      C * Ideal.absNorm I * Real.log (X:ℝ) * (X:ℝ)^deg K / X := by
    calc
      _ ≤ 2 * ((3:ℝ)^deg K * (X:ℝ)^deg K) * ((L * Real.log X) * ((Ideal.absNorm I:ℝ)/X)) := by
        gcongr
      _ = 2 * (3:ℝ)^deg K * L * Ideal.absNorm I * Real.log (X:ℝ) * (X:ℝ)^deg K / X := by ring
      _ ≤ _ := by
        have hc' : 2 * (3:ℝ)^deg K * L ≤ C := le_max_right _ _
        gcongr
  constructor
  · apply le_trans _ hE
    exact typeI_inner_bound (c := c) hX0 I t i (zero_le_one.trans hB) hD
      (fun y => Real.log (Ideal.absNorm (idealDiv (spanI y) I) : ℝ)) (fun _ hy => typeI_log_bound hc hX0 hy)
      (fun _ _ hy hz => typeI_log_difference hc hX0 hy hz)
  · apply le_trans _ hE
    have h := typeI_inner_bound (c := c) hX0 I t i (zero_le_one.trans hB) hD
      (fun _ => 1) (fun _ _ => by simpa only [abs_one] using hB)
      (fun y z _ _ => by
        rw [sub_self,abs_zero]
        exact div_nonneg (mul_nonneg hD (ht_nonneg _)) hX3.le)
    simpa only [Complex.ofReal_one,one_mul] using h

end CMGold.NP
end
