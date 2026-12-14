import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.MajorCircle

/-! Target reduction from arbitrary large totally-positive elements of `𝓞 K7` to a fixed
finite cover of shifted boxes `(a₁, a₃) ∈ F` via totally-positive square-unit normalization,
plus transport across `ringEquivO7` to the frozen `Polynomial ℤ ⧸ I` target statement. -/

open NumberField CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-! ### Totally-positive square-unit normalization -/

private lemma realVal_eq_embR' (x : 𝓞 K7) (v : InfinitePlace K7) :
    realVal x v = embR' x v := rfl

private lemma realVal_mul (x y : 𝓞 K7) (v : InfinitePlace K7) :
    realVal (x * y) v = realVal x v * realVal y v := by
  rw [realVal_eq_embR', realVal_eq_embR', realVal_eq_embR', embR'_mul, Pi.mul_apply]

private lemma realVal_one (v : InfinitePlace K7) : realVal (1 : 𝓞 K7) v = 1 := by
  rw [realVal_eq_embR', embR'_one]; rfl

private lemma realVal_inv_pos {u : (𝓞 K7)ˣ} (hu : ∀ v, 0 < realVal (u : 𝓞 K7) v)
    (v : InfinitePlace K7) : 0 < realVal ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) v := by
  have h1 : realVal (u : 𝓞 K7) v * realVal ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) v = 1 := by
    rw [← realVal_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, realVal_one]
  exact pos_of_mul_pos_right (by linarith : 0 < realVal (u : 𝓞 K7) v * realVal ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) v)
    (hu v).le

private lemma realVal_zpow_pos {u : (𝓞 K7)ˣ} (hu : ∀ v, 0 < realVal (u : 𝓞 K7) v)
    (m : ℤ) (v : InfinitePlace K7) : 0 < realVal ((u ^ m : (𝓞 K7)ˣ) : 𝓞 K7) v := by
  induction m using Int.induction_on with
  | zero => simp [realVal_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, realVal_mul]
    exact mul_pos ih (hu v)
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, realVal_mul]
    exact mul_pos ih (realVal_inv_pos hu v)

private lemma realVal_prod_units_pos {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K7)ˣ)
    (hf : ∀ i ∈ s, ∀ v, 0 < realVal (f i : 𝓞 K7) v) (v : InfinitePlace K7) :
    0 < realVal ((∏ i ∈ s, f i : (𝓞 K7)ˣ) : 𝓞 K7) v := by
  induction s using Finset.induction_on with
  | empty => simp [realVal_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul, realVal_mul]
    exact mul_pos (hf a (Finset.mem_insert_self a s) v)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma posLogCoord_unit_mul (u w : (𝓞 K7)ˣ) :
    posLogCoord (emb ((u * w : (𝓞 K7)ˣ) : 𝓞 K7)) =
      posLogCoord (emb (u : 𝓞 K7)) + posLogCoord (emb (w : 𝓞 K7)) := by
  rw [Units.val_mul, emb_mul]
  exact posLogCoord_mul (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero w)

private lemma posLogCoord_unit_one :
    posLogCoord (emb ((1 : (𝓞 K7)ˣ) : 𝓞 K7)) = 0 := by
  have h := posLogCoord_unit_mul (1 : (𝓞 K7)ˣ) 1
  rw [mul_one] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private lemma posLogCoord_unit_inv (u : (𝓞 K7)ˣ) :
    posLogCoord (emb ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7)) = -posLogCoord (emb (u : 𝓞 K7)) := by
  have h := posLogCoord_unit_mul u u⁻¹
  rw [mul_inv_cancel, posLogCoord_unit_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma posLogCoord_unit_zpow (u : (𝓞 K7)ˣ) (m : ℤ) :
    posLogCoord (emb ((u ^ m : (𝓞 K7)ˣ) : 𝓞 K7)) = (m : ℝ) • posLogCoord (emb (u : 𝓞 K7)) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, posLogCoord_unit_one, Int.cast_zero, zero_smul]
  | succ k ih =>
    rw [zpow_add, zpow_one, posLogCoord_unit_mul, ih, Int.cast_add, Int.cast_one, add_smul, one_smul]
  | pred k ih =>
    rw [zpow_sub, zpow_one, posLogCoord_unit_mul, posLogCoord_unit_inv, ih,
      Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg]

private lemma posLogCoord_unit_prod {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K7)ˣ) :
    posLogCoord (emb ((∏ i ∈ s, f i : (𝓞 K7)ˣ) : 𝓞 K7)) =
      ∑ i ∈ s, posLogCoord (emb (f i : 𝓞 K7)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, posLogCoord_unit_one, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, posLogCoord_unit_mul, ih, Finset.sum_insert ha]

private def normLogBound : ℝ :=
  ∑ j : Fin (NumberField.Units.rank K7), ∑ v : InfinitePlace K7,
    |Real.log ‖emb (posUnit j : 𝓞 K7) v‖|

private lemma normLogBound_nonneg : 0 ≤ normLogBound :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Every totally positive `z : 𝓞 K7` can be multiplied by a totally positive unit `u`
so that all three real embeddings of `u * z` lie in `[c_min * R, c_max * R]` (`R = (nrm z)^(1/3)`). -/
private lemma normalize_totallyPos (z : 𝓞 K7) (hz : ∀ v, 0 < realVal z v) :
    ∃ u : (𝓞 K7)ˣ, (∀ v, 0 < realVal (u : 𝓞 K7) v) ∧
      nrm ((u : 𝓞 K7) * z) = nrm z ∧
      ∀ v : InfinitePlace K7,
        Real.exp (-normLogBound) * (nrm z : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal ((u : 𝓞 K7) * z) v ∧
        realVal ((u : 𝓞 K7) * z) v ≤ Real.exp normLogBound * (nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
  let t : Fin (NumberField.Units.rank K7) → ℝ := posLogCoord (emb z)
  let n : Fin (NumberField.Units.rank K7) → ℤ := fun j => -⌊t j⌋
  let u : (𝓞 K7)ˣ := ∏ j : Fin (NumberField.Units.rank K7), posUnit j ^ (n j)
  have hu_tp : ∀ v, 0 < realVal (u : 𝓞 K7) v := fun v =>
    realVal_prod_units_pos Finset.univ (fun j => posUnit j ^ (n j))
      (fun j _ => realVal_zpow_pos (fun w => embR'_posUnit_pos j w) (n j)) v
  have hnrm : nrm ((u : 𝓞 K7) * z) = nrm z := by
    have hu1 : nrm (u : 𝓞 K7) = 1 := by
      have hmul : nrm (u : 𝓞 K7) * nrm ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) = 1 := by
        rw [← nrm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        simp [nrm]
      exact Nat.eq_one_of_mul_eq_one_right hmul
    rw [nrm_mul, hu1, one_mul]
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have := hz v0
    simp [realVal, emb] at this
  have huz_ne : (u : 𝓞 K7) * z ≠ 0 := mul_ne_zero u.ne_zero hz_ne
  have hpos_uz : ∀ v, 0 < realVal ((u : 𝓞 K7) * z) v := fun v => by
    rw [realVal_mul]; exact mul_pos (hu_tp v) (hz v)
  have hcoord : ∀ j : Fin (NumberField.Units.rank K7),
      0 ≤ posLogCoord (emb ((u : 𝓞 K7) * z)) j ∧ posLogCoord (emb ((u : 𝓞 K7) * z)) j ≤ 1 := by
    intro j
    rw [emb_mul, posLogCoord_mul (arch_emb_unit_ne_zero u) (arch_emb_ne_zero hz_ne)]
    have hu_c : posLogCoord (emb (u : 𝓞 K7)) j = (n j : ℝ) := by
      dsimp only [u]
      rw [posLogCoord_unit_prod, Finset.sum_apply]
      calc
        _ = ∑ i : Fin (NumberField.Units.rank K7), (n i : ℝ) * (if i = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [posLogCoord_unit_zpow, Pi.smul_apply, smul_eq_mul, posLogCoord_posUnit]
        _ = (n j : ℝ) := by simp
    rw [Pi.add_apply, hu_c]
    dsimp only [n, t]
    push_cast
    exact ⟨by linarith [Int.floor_le (posLogCoord (emb z) j)],
      by linarith [Int.lt_floor_add_one (posLogCoord (emb z) j)]⟩
  have hlin_abs : ∀ v, |posLogLin (posLogCoord (emb ((u : 𝓞 K7) * z))) v| ≤ normLogBound := by
    intro v
    unfold posLogLin normLogBound
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hcoord j).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hcoord j).2).trans ?_
    exact Finset.single_le_sum (f := fun w => |Real.log ‖emb (posUnit j : 𝓞 K7) w‖|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hexp_mean : Real.exp (meanLog (emb ((u : 𝓞 K7) * z))) = (nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
    have hrad : archRadius (emb ((u : 𝓞 K7) * z)) = Real.exp (meanLog (emb ((u : 𝓞 K7) * z))) := by
      rw [archRadius, ite_eq_left (arch_emb_ne_zero huz_ne)]
    rw [← hrad, archRadius_emb_real, hnrm, deg_K7]; norm_num
  refine ⟨u, hu_tp, hnrm, fun v => ?_⟩
  have hnorm_v : ‖emb ((u : 𝓞 K7) * z) v‖ = realVal ((u : 𝓞 K7) * z) v := by
    rw [emb_eq_realVal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos_uz v)]
  have hlog_eq : Real.log (realVal ((u : 𝓞 K7) * z) v) =
      posLogLin (posLogCoord (emb ((u : 𝓞 K7) * z))) v + meanLog (emb ((u : 𝓞 K7) * z)) := by
    have h := posLogLin_posLogCoord (emb ((u : 𝓞 K7) * z)) v
    rw [hnorm_v] at h
    linarith
  have hrv : realVal ((u : 𝓞 K7) * z) v =
      Real.exp (posLogLin (posLogCoord (emb ((u : 𝓞 K7) * z))) v) * (nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [← Real.exp_log (hpos_uz v), hlog_eq, Real.exp_add, hexp_mean]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hlin_abs v)
  rw [hrv]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlo) (by positivity),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hhi) (by positivity)⟩

/-! ### Finite box cover and ternary Goldbach for all large totally positive `z : 𝓞 K7` -/

private lemma exists_rounded_split (z' : 𝓞 K7) {X M : ℕ} (hX : 0 < X)
    (cmin cmax : ℝ) (hcmin : 0 < cmin) (hcmax : 0 < cmax)
    (hM : 7 * geoConst K7 + 6 ≤ cmin * (M : ℝ))
    (hz_lo : ∀ v, cmin * (M : ℝ) * (X : ℝ) ≤ realVal z' v)
    (hz_hi : ∀ v, realVal z' v ≤ 2 * cmax * (M : ℝ) * (X : ℝ)) :
    ∃ a₁ a₃ : 𝓞 K7,
      a₁ ∈ cube K7 ⌈2 * geoConst K7 * cmax * (M : ℝ) + 4⌉₊ ∧
      a₃ ∈ cube K7 ⌈2 * geoConst K7 * cmax * (M : ℝ) + 4⌉₊ ∧
      (∀ v, geoConst K7 + 2 ≤ realVal a₁ v) ∧
      (∀ v, geoConst K7 + 2 ≤ realVal a₃ v) ∧
      ht (z' - (2 * a₁ + a₃) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2 := by
  have hXp : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  let sCoord : Idx K7 → ℤ := fun i => ⌊(coord z' i : ℝ) / X + 1 / 2⌋
  let s : 𝓞 K7 := (RingOfIntegers.basis K7).equivFun.symm sCoord
  have hs_coord (i : Idx K7) : coord s i = sCoord i := by
    change (RingOfIntegers.basis K7).equivFun ((RingOfIntegers.basis K7).equivFun.symm sCoord) i = _
    rw [LinearEquiv.apply_symm_apply]
  let a1Coord : Idx K7 → ℤ := fun i => ⌊(sCoord i : ℝ) / 3 + 1 / 2⌋
  let a3Coord : Idx K7 → ℤ := fun i => sCoord i - 2 * a1Coord i
  let a₁ : 𝓞 K7 := (RingOfIntegers.basis K7).equivFun.symm a1Coord
  let a₃ : 𝓞 K7 := (RingOfIntegers.basis K7).equivFun.symm a3Coord
  have ha1_coord (i : Idx K7) : coord a₁ i = a1Coord i := by
    change (RingOfIntegers.basis K7).equivFun ((RingOfIntegers.basis K7).equivFun.symm a1Coord) i = _
    rw [LinearEquiv.apply_symm_apply]
  have ha3_coord (i : Idx K7) : coord a₃ i = a3Coord i := by
    change (RingOfIntegers.basis K7).equivFun ((RingOfIntegers.basis K7).equivFun.symm a3Coord) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hsplit : 2 * a₁ + a₃ = s := by
    apply coord_ext; intro i
    rw [coord_add, show (2 : 𝓞 K7) * a₁ = (2 : ℤ) • a₁ by simp [zsmul_eq_mul],
      coord_zsmul, ha1_coord, ha3_coord, hs_coord]
    dsimp only [a3Coord]; ring
  have hht_rem : ht (z' - s * (X : 𝓞 K7)) ≤ (X : ℝ) / 2 := by
    rw [ht_le_iff (by positivity)]
    intro i
    have hcx : coord (s * (X : 𝓞 K7)) i = sCoord i * (X : ℤ) := by
      rw [show s * (X : 𝓞 K7) = (X : ℤ) • s by rw [zsmul_eq_mul, Int.cast_natCast, mul_comm],
        coord_zsmul, hs_coord, mul_comm]
    rw [coord_sub, hcx, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hfl1 : (sCoord i : ℝ) ≤ (coord z' i : ℝ) / X + 1 / 2 := Int.floor_le _
    have hfl2 : (coord z' i : ℝ) / X + 1 / 2 < (sCoord i : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : |(coord z' i : ℝ) / X - (sCoord i : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(coord z' i : ℝ) / X - (sCoord i : ℝ)| * |(X : ℝ)| ≤ (1 / 2) * (X : ℝ) := by
      rw [abs_of_pos hXp]; exact mul_le_mul_of_nonneg_right h1 hXp.le
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hXp.ne'] at h2
    linarith
  have hht_3a1 : ht (3 * a₁ - s) ≤ 3 / 2 := by
    rw [ht_le_iff (by norm_num)]
    intro i
    rw [coord_sub, show (3 : 𝓞 K7) * a₁ = (3 : ℤ) • a₁ by simp [zsmul_eq_mul],
      coord_zsmul, ha1_coord, hs_coord, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have hfl1 : (a1Coord i : ℝ) ≤ (sCoord i : ℝ) / 3 + 1 / 2 := Int.floor_le _
    have hfl2 : (sCoord i : ℝ) / 3 + 1 / 2 < (a1Coord i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  have hht_3a3 : ht (3 * a₃ - s) ≤ 3 := by
    have heq : 3 * a₃ - s = (2 : ℤ) • (s - 3 * a₁) := by
      have : 2 * a₁ + a₃ = s := hsplit
      rw [zsmul_eq_mul, Int.cast_ofNat]
      linear_combination 3 * this
    rw [heq, ht_zsmul, Int.cast_ofNat, show |(2 : ℝ)| = 2 by norm_num,
      show s - 3 * a₁ = -(3 * a₁ - s) by abel, ht_neg]
    linarith [hht_3a1]
  have hs_lo : ∀ v, cmin * (M : ℝ) - geoConst K7 / 2 ≤ realVal s v := by
    intro v
    have hdiff := (norm_emb_apply_le (z' - s * (X : 𝓞 K7)) v).trans
      (mul_le_mul_of_nonneg_left hht_rem (geoConst_pos K7).le)
    rw [emb_sub, Pi.sub_apply, emb_eq_realVal, emb_eq_realVal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, realVal_mul,
      show realVal (X : 𝓞 K7) v = (X : ℝ) by
        rw [← one_mul (X : 𝓞 K7), ← centerA, realVal_centerA, realVal_one, one_mul],
      abs_le] at hdiff
    have h1 : (cmin * (M : ℝ) - geoConst K7 / 2) * (X : ℝ) ≤ realVal s v * (X : ℝ) := by
      linarith [hz_lo v, hdiff.2]
    exact le_of_mul_le_mul_right h1 hXp
  have ha1_lo : ∀ v, geoConst K7 + 2 ≤ realVal a₁ v := by
    intro v
    have hdiff := (norm_emb_apply_le (3 * a₁ - s) v).trans
      (mul_le_mul_of_nonneg_left hht_3a1 (geoConst_pos K7).le)
    rw [emb_sub, Pi.sub_apply, emb_eq_realVal, emb_eq_realVal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, realVal_mul,
      show realVal (3 : 𝓞 K7) v = 3 by
        have h3 : (3 : 𝓞 K7) = (1 : 𝓞 K7) + 1 + 1 := by ring
        rw [h3, realVal_eq_embR', embR'_add, embR'_add, Pi.add_apply, Pi.add_apply,
          ← realVal_eq_embR', realVal_one]; norm_num,
      abs_le] at hdiff
    linarith [hs_lo v, hdiff.1, hM, geoConst_pos K7]
  have ha3_lo : ∀ v, geoConst K7 + 2 ≤ realVal a₃ v := by
    intro v
    have hdiff := (norm_emb_apply_le (3 * a₃ - s) v).trans
      (mul_le_mul_of_nonneg_left hht_3a3 (geoConst_pos K7).le)
    rw [emb_sub, Pi.sub_apply, emb_eq_realVal, emb_eq_realVal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, realVal_mul,
      show realVal (3 : 𝓞 K7) v = 3 by
        have h3 : (3 : 𝓞 K7) = (1 : 𝓞 K7) + 1 + 1 := by ring
        rw [h3, realVal_eq_embR', embR'_add, embR'_add, Pi.add_apply, Pi.add_apply,
          ← realVal_eq_embR', realVal_one]; norm_num,
      abs_le] at hdiff
    linarith [hs_lo v, hdiff.1, hM, geoConst_pos K7]
  have hht_z' : ht z' ≤ 2 * geoConst K7 * cmax * (M : ℝ) * (X : ℝ) := by
    have hemb : ‖emb z'‖ ≤ 2 * cmax * (M : ℝ) * (X : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro v
      have hpos : 0 ≤ realVal z' v := le_trans (by positivity) (hz_lo v)
      rw [emb_eq_realVal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact hz_hi v
    exact (ht_le_norm_emb z').trans
      ((mul_le_mul_of_nonneg_left hemb (geoConst_pos K7).le).trans_eq (by ring))
  have hht_s : ht s ≤ 2 * geoConst K7 * cmax * (M : ℝ) + 1 / 2 := by
    have h1 : ht (s * (X : 𝓞 K7)) ≤ ht z' + (X : ℝ) / 2 := by
      have h := ht_add_le z' (-(z' - s * (X : 𝓞 K7)))
      rw [show z' + -(z' - s * (X : 𝓞 K7)) = s * (X : 𝓞 K7) by abel, ht_neg] at h
      linarith
    have h2 : (X : ℝ) * ht s = ht (s * (X : 𝓞 K7)) := (ht_centerA s X).symm
    apply le_of_mul_le_mul_left _ hXp
    linarith
  have hht_a1 : ht a₁ ≤ 2 * geoConst K7 * cmax * (M : ℝ) + 4 := by
    have h1 : ht (3 * a₁) ≤ ht s + 3 / 2 := by
      have h := ht_add_le (3 * a₁ - s) s
      rw [sub_add_cancel] at h
      linarith [hht_3a1]
    have h2 : ht (3 * a₁) = 3 * ht a₁ := by
      rw [show (3 : 𝓞 K7) * a₁ = (3 : ℤ) • a₁ by simp [zsmul_eq_mul], ht_zsmul]
      norm_num
    linarith [ht_nonneg a₁]
  have hht_a3 : ht a₃ ≤ 2 * geoConst K7 * cmax * (M : ℝ) + 4 := by
    have h1 : ht (3 * a₃) ≤ ht s + 3 := by
      have h := ht_add_le (3 * a₃ - s) s
      rw [sub_add_cancel] at h
      linarith [hht_3a3]
    have h2 : ht (3 * a₃) = 3 * ht a₃ := by
      rw [show (3 : 𝓞 K7) * a₃ = (3 : ℤ) • a₃ by simp [zsmul_eq_mul], ht_zsmul]
      norm_num
    linarith [ht_nonneg a₃]
  refine ⟨a₁, a₃, mem_cube.mpr (hht_a1.trans (Nat.le_ceil _)),
    mem_cube.mpr (hht_a3.trans (Nat.le_ceil _)), ha1_lo, ha3_lo, ?_⟩
  rwa [hsplit]

/-- Main ternary Goldbach theorem inside `𝓞 K7` for all sufficiently large totally positive elements. -/
theorem totallyPos_ternary_O7 :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ z : 𝓞 K7,
      (∀ v, 0 < realVal z v) → N₀ ≤ nrm z →
      ∃ p₁ p₂ p₃ : 𝓞 K7,
        (∀ v, 0 < realVal p₁ v) ∧ (∀ v, 0 < realVal p₂ v) ∧ (∀ v, 0 < realVal p₃ v) ∧
        Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ p₁ + p₂ + p₃ = z := by
  let cmin : ℝ := Real.exp (-normLogBound)
  let cmax : ℝ := Real.exp normLogBound
  have hcmin : 0 < cmin := Real.exp_pos _
  have hcmax : 0 < cmax := Real.exp_pos _
  let M : ℕ := ⌈(7 * geoConst K7 + 6) / cmin⌉₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 7 * geoConst K7 + 6 ≤ cmin * (M : ℝ) := by
    have h1 : (7 * geoConst K7 + 6) / cmin ≤ (M : ℝ) := by
      have h := Nat.le_ceil ((7 * geoConst K7 + 6) / cmin)
      dsimp only [M]; push_cast; linarith
    exact ((div_le_iff₀ hcmin).mp h1).trans_eq (mul_comm _ _)
  let H : ℕ := ⌈2 * geoConst K7 * cmax * (M : ℝ) + 4⌉₊
  let F : Finset (𝓞 K7 × 𝓞 K7) :=
    (cube K7 H ×ˢ cube K7 H).filter (fun p =>
      (∀ v, geoConst K7 + 2 ≤ realVal p.1 v) ∧ (∀ v, geoConst K7 + 2 ≤ realVal p.2 v))
  have hex_X0 : ∀ p : 𝓞 K7 × 𝓞 K7,
      ∃ X₀ : ℕ, (∀ v, geoConst K7 + 2 ≤ realVal p.1 v) →
        (∀ v, geoConst K7 + 2 ≤ realVal p.2 v) →
        ∀ X : ℕ, X₀ ≤ X → ∀ z' : 𝓞 K7,
          ht (z' - (2 * p.1 + p.2) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2 →
          ∃ p₁ p₂ p₃ : 𝓞 K7,
            (∀ v, 0 < realVal p₁ v) ∧ (∀ v, 0 < realVal p₂ v) ∧ (∀ v, 0 < realVal p₃ v) ∧
            Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ p₁ + p₂ + p₃ = z' := fun p => by
    by_cases hp : (∀ v, geoConst K7 + 2 ≤ realVal p.1 v) ∧ (∀ v, geoConst K7 + 2 ≤ realVal p.2 v)
    · obtain ⟨X₀, hX₀⟩ := pair_ternary p.1 p.2 hp.1 hp.2
      exact ⟨X₀, fun _ _ => hX₀⟩
    · exact ⟨0, fun h1 h2 => (hp ⟨h1, h2⟩).elim⟩
  choose X0 hX0 using hex_X0
  let Xmax : ℕ := max 1 (F.sup X0)
  let N₀ : ℕ := (M * (Xmax + 2)) ^ 3
  have hN₀ : 1 ≤ N₀ := by
    have h1 : 1 ≤ M * (Xmax + 2) := Nat.mul_pos hM_pos (by omega)
    exact Nat.one_le_pow 3 _ h1
  refine ⟨N₀, hN₀, fun z hz hnz => ?_⟩
  obtain ⟨u, hu_tp, hnrm_uz, huz_bd⟩ := normalize_totallyPos z hz
  let z' : 𝓞 K7 := (u : 𝓞 K7) * z
  let R : ℝ := (nrm z : ℝ) ^ (1 / (3 : ℝ))
  have hR_ge : (M : ℝ) * ((Xmax + 2 : ℕ) : ℝ) ≤ R := by
    have h1 : ((M * (Xmax + 2) : ℕ) : ℝ) ^ 3 ≤ (nrm z : ℝ) := by
      exact_mod_cast hnz
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [show (1 / (3 : ℝ)) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num : (3 : ℕ) ≠ 0)] at h2
    simpa [R, Nat.cast_mul] using h2
  let X : ℕ := ⌊R / M⌋₊
  have hX_ge : Xmax + 1 ≤ X := by
    have hdiv : ((Xmax + 2 : ℕ) : ℝ) ≤ R / M :=
      (le_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith)
    have hle : Xmax + 2 ≤ X := Nat.le_floor hdiv
    omega
  have hX_pos : 0 < X := by have : 1 ≤ Xmax := le_max_left _ _; omega
  have hR_lo : (M : ℝ) * (X : ℝ) ≤ R := by
    have hRnn : 0 ≤ R := by dsimp [R]; positivity
    have h := Nat.floor_le (div_nonneg hRnn (Nat.cast_nonneg M))
    exact (le_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mp (by simpa [X] using h) |> fun hh => by linarith
  have hR_hi : R ≤ 2 * (M : ℝ) * (X : ℝ) := by
    have h := Nat.lt_floor_add_one (R / M)
    have h1 : R < ((X : ℝ) + 1) * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mp h
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hz'_lo : ∀ v, cmin * (M : ℝ) * (X : ℝ) ≤ realVal z' v := fun v => by
    have h1 := (huz_bd v).1
    have h2 := mul_le_mul_of_nonneg_left hR_lo hcmin.le
    linarith
  have hz'_hi : ∀ v, realVal z' v ≤ 2 * cmax * (M : ℝ) * (X : ℝ) := fun v => by
    have h1 := (huz_bd v).2
    have h2 := mul_le_mul_of_nonneg_left hR_hi hcmax.le
    linarith
  obtain ⟨a₁, a₃, ha1H, ha3H, ha1_lo, ha3_lo, hrem⟩ :=
    exists_rounded_split z' hX_pos cmin cmax hcmin hcmax hM_ge hz'_lo hz'_hi
  have hmemF : (a₁, a₃) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1H, ha3H⟩, ha1_lo, ha3_lo⟩
  have hX_ge_pair : X0 (a₁, a₃) ≤ X :=
    (Finset.le_sup (f := X0) hmemF).trans ((le_max_right 1 (F.sup X0)).trans (by omega))
  obtain ⟨q₁, q₂, q₃, hq1_tp, hq2_tp, hq3_tp, hq1_p, hq2_p, hq3_p, hsum⟩ :=
    hX0 (a₁, a₃) ha1_lo ha3_lo X hX_ge_pair z' hrem
  let uinv : 𝓞 K7 := ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7)
  have huinv_tp : ∀ v, 0 < realVal uinv v := realVal_inv_pos hu_tp
  have hprime_mul : ∀ q : 𝓞 K7, Prime q → Prime (uinv * q) := fun q hq => by
    have hass : Associated q (uinv * q) := ⟨u⁻¹, mul_comm _ _⟩
    exact hass.prime hq
  refine ⟨uinv * q₁, uinv * q₂, uinv * q₃,
    fun v => by rw [realVal_mul]; exact mul_pos (huinv_tp v) (hq1_tp v),
    fun v => by rw [realVal_mul]; exact mul_pos (huinv_tp v) (hq2_tp v),
    fun v => by rw [realVal_mul]; exact mul_pos (huinv_tp v) (hq3_tp v),
    hprime_mul q₁ hq1_p, hprime_mul q₂ hq2_p, hprime_mul q₃ hq3_p, ?_⟩
  calc uinv * q₁ + uinv * q₂ + uinv * q₃ = uinv * (q₁ + q₂ + q₃) := by ring
    _ = uinv * ((u : 𝓞 K7) * z) := by rw [hsum]
    _ = ((u⁻¹ * u : (𝓞 K7)ˣ) : 𝓞 K7) * z := by rw [Units.val_mul, mul_assoc]
    _ = z := by rw [inv_mul_cancel, Units.val_one, one_mul]

/-- Transport `totallyPos_ternary_O7` across `ringEquivO7` to the exact frozen statement. -/
theorem shanks7_main_theorem :
    let I : Ideal (Polynomial ℤ) :=
      Ideal.span {Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1}
    let mk7 : ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c =>
      Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)
    let tr7' : ℤ → ℤ → ℤ → ℤ := fun a b c => 3 * a - b + 5 * c
    let s27' : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      3 * a ^ 2 - 2 * a * b + 10 * a * c - 2 * b ^ 2 - b * c + 6 * c ^ 2
    let nm7' : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c + 6 * a * c ^ 2 +
        b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3
    ∃ N₀ : ℕ, ∀ a b c : ℤ,
      0 < tr7' a b c → 0 < s27' a b c → (N₀ : ℤ) ≤ nm7' a b c →
      ∃ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℤ,
        0 < tr7' x₁ y₁ z₁ ∧ 0 < s27' x₁ y₁ z₁ ∧ 0 < nm7' x₁ y₁ z₁ ∧
        0 < tr7' x₂ y₂ z₂ ∧ 0 < s27' x₂ y₂ z₂ ∧ 0 < nm7' x₂ y₂ z₂ ∧
        0 < tr7' x₃ y₃ z₃ ∧ 0 < s27' x₃ y₃ z₃ ∧ 0 < nm7' x₃ y₃ z₃ ∧
        Prime (mk7 x₁ y₁ z₁) ∧ Prime (mk7 x₂ y₂ z₂) ∧ Prime (mk7 x₃ y₃ z₃) ∧
        x₁ + x₂ + x₃ = a ∧ y₁ + y₂ + y₃ = b ∧ z₁ + z₂ + z₃ = c := by
  dsimp only
  obtain ⟨N₀, hN₀, hmain⟩ := totallyPos_ternary_O7
  refine ⟨N₀, fun a b c htr hs2 hnm => ?_⟩
  have hnm_pos : (0 : ℤ) < nm7 a b c := by
    have : (1 : ℤ) ≤ (N₀ : ℤ) := by exact_mod_cast hN₀
    unfold nm7; linarith
  have htp : ∀ v, 0 < realVal (mkO7 a b c) v :=
    (totallyPos_iff_symm a b c).mp ⟨htr, hs2, hnm_pos⟩
  have hnrm_ge : N₀ ≤ nrm (mkO7 a b c) := by
    have hn : (nrm (mkO7 a b c) : ℤ) = nm7 a b c := by
      rw [nrm, ← norm_mkO7]
      exact Int.natAbs_of_nonneg (by rw [norm_mkO7]; exact hnm_pos.le)
    exact_mod_cast (show (N₀ : ℤ) ≤ (nrm (mkO7 a b c) : ℤ) by rw [hn]; exact hnm)
  obtain ⟨p₁, p₂, p₃, hp1_tp, hp2_tp, hp3_tp, hp1_p, hp2_p, hp3_p, hsum⟩ :=
    hmain (mkO7 a b c) htp hnrm_ge
  obtain ⟨x₁, y₁, z₁, rfl⟩ := discr_K7_and_basis.2 p₁
  obtain ⟨x₂, y₂, z₂, rfl⟩ := discr_K7_and_basis.2 p₂
  obtain ⟨x₃, y₃, z₃, rfl⟩ := discr_K7_and_basis.2 p₃
  obtain ⟨h1a, h1b, h1c⟩ := (totallyPos_iff_symm x₁ y₁ z₁).mpr hp1_tp
  obtain ⟨h2a, h2b, h2c⟩ := (totallyPos_iff_symm x₂ y₂ z₂).mpr hp2_tp
  obtain ⟨h3a, h3b, h3c⟩ := (totallyPos_iff_symm x₃ y₃ z₃).mpr hp3_tp
  have hprime_back : ∀ x y z : ℤ, Prime (mkO7 x y z) →
      Prime (Ideal.Quotient.mk shanksIdealZ
        (Polynomial.C x + Polynomial.C y * Polynomial.X + Polynomial.C z * Polynomial.X ^ 2)) := by
    intro x y z hp
    rw [← ringEquivO7_mk x y z] at hp
    exact (MulEquiv.prime_iff ringEquivO7.toMulEquiv).mp hp
  have hsum_mk : mkO7 (x₁ + x₂ + x₃) (y₁ + y₂ + y₃) (z₁ + z₂ + z₃) = mkO7 a b c := by
    rw [← hsum]; unfold mkO7; push_cast; ring
  obtain ⟨hx, hy, hz⟩ := mkO7_injective hsum_mk
  exact ⟨x₁, y₁, z₁, x₂, y₂, z₂, x₃, y₃, z₃,
    h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c,
    hprime_back x₁ y₁ z₁ hp1_p, hprime_back x₂ y₂ z₂ hp2_p, hprime_back x₃ y₃ z₃ hp3_p,
    hx, hy, hz⟩

end Shanks7
end
