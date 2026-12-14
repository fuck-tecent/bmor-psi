import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ResidualColors
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Parity
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RowIntegral
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RowSum

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

theorem rankMass_equal_on {k : ℕ} (R : ℝ) {F G : (Fin (k+1) → ℝ) → ℝ≥0∞}
    (h : ∀ v, (∀ i, 0 < v i) → ∑ i, v i = R → F v = G v) : rankMass R F = rankMass R G :=
  le_antisymm (rankMass_on _ (fun v hv hs ↦ (h v hv hs).le)) (rankMass_on _ (fun v hv hs ↦ (h v hv hs).ge))

theorem smallJump_at (k : ℕ) {c d z : ℝ} (hz : z ≤ d) (b : ℝ≥0∞) :
    listTerm k (smallJump c d b) z = listTerm k (floorWeight c b) z := by
  apply rankMass_equal_on
  intro v hv hs
  apply Finset.prod_congr rfl
  intro i _
  have hi := Finset.single_le_sum (f := v) (fun j _ ↦ (hv j).le) (Finset.mem_univ i)
  exact Set.indicator_of_mem (show v i ∈ Iic d from hi.trans (hs.le.trans hz)) _

theorem listTerm_same_except {b d : ℝ → ℝ≥0∞} (hb : Measurable b) (hd : Measurable d)
    (hb' : ∀ x, b x ≠ ⊤) (hd' : ∀ x, d x ≠ ⊤) (p : ℝ) (he : ∀ x, x ≠ p → b x = d x)
    (k : ℕ) {R : ℝ} (hR : 0 < R) : listTerm (k+1) b R = listTerm (k+1) d R := by
  induction k generalizing R with
  | zero =>
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top).mp
    rw [listTerm_recurrence 0 hb hb',listTerm_recurrence 0 hd hd']
    apply lintegral_congr_ae
    let μ := (volume : Measure ℝ).restrict (Ioo 0 R)
    filter_upwards [μ.ae_ne p,μ.ae_ne (R-p),ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := R))] with x hx hx' hxR
    have hn : R-x ≠ p := by intro h; exact hx' (by linarith)
    rw [listTerm_zero (sub_pos.mpr hxR.2),listTerm_zero (sub_pos.mpr hxR.2),he _ hx,he _ hn]
  | succ k ih =>
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top).mp
    rw [listTerm_recurrence (k+1) hb hb',listTerm_recurrence (k+1) hd hd']
    apply lintegral_congr_ae
    let μ := (volume : Measure ℝ).restrict (Ioo 0 R)
    filter_upwards [μ.ae_ne p,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := R))] with x hx hxR
    rw [ih (sub_pos.mpr hxR.2),he _ hx]

def openFloor (d : ℝ) (b : ℝ≥0∞) := (Ioi d).indicator (fun _ ↦ b)

theorem medium_many_floor (k : ℕ) {d a y : ℝ} (hd : 0 < d) (hy : 0 < y) (hcap : y < a+2*d)
    {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    listTerm (k+2) (mediumJump d a b) y = listTerm (k+2) (floorWeight d b) y := by
  have hmid : listTerm (k+2) (mediumJump d a b) y = listTerm (k+2) (openFloor d b) y := by
    apply rankMass_equal_on
    intro v _ hs
    by_cases h : ∀ i, d < v i
    · have hN : 3 ≤ (univ : Finset (Fin (k+2+1))).card := by simp
      have ha := short_total_caps hd.le (fun j _ ↦ (h j).le) hN (hs ▸ hcap)
      apply Finset.prod_congr rfl
      intro i hi
      exact (Set.indicator_of_mem (show v i ∈ Ioo d a from ⟨h i,ha i hi⟩) (fun _ ↦ b)).trans
        (Set.indicator_of_mem (show v i ∈ Ioi d from h i) (fun _ ↦ b)).symm
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hm : v i ∉ Ioo d a := fun hm ↦ (not_lt.mpr hi) hm.1
      have ho : v i ∉ Ioi d := not_lt.mpr hi
      rw [Finset.prod_eq_zero (mem_univ i) (show mediumJump d a b (v i) = 0 from Set.indicator_of_notMem hm _),
        Finset.prod_eq_zero (mem_univ i) (show openFloor d b (v i) = 0 from Set.indicator_of_notMem ho _)]
  apply hmid.trans
  apply listTerm_same_except (d := floorWeight d b) (b := openFloor d b)
    (measurable_const.indicator measurableSet_Ioi) (floorWeight_measurable _ _)
    _ (floorWeight_finite _ hb) d _ (k+1) hy
  · intro x
    by_cases hh : d < x <;> simp [openFloor,hh,hb]
  · intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [openFloor,floorWeight,h.not_ge,not_lt.mpr h.le]
    · simp [openFloor,floorWeight,h,h.le]

theorem scaled_many_one (k : ℕ) {d y : ℝ} (hd : 0 < d) (hy : d ≤ y) (b : ℝ) :
    scaledLayer (k+2) d b y = b/y*(b^(k+2)*accum (k+1) (y/d-1)) := by
  have hz := hd.trans_le hy
  have hr : 1 ≤ y/d := (one_le_div hd).mpr hy
  simp only [scaledLayer,layer,ite_eq_left hr,accum,pow_succ b (k+2)]
  field_simp [hd.ne',hz.ne']

theorem medium_many_sum {d a y b : ℝ} (hd : 0 < d) (ha : 0 ≤ b) (hy : 2*d ≤ y) (hcap : y < a+2*d) :
    (∑' k, listTerm (k+2) (mediumJump d a (ENNReal.ofReal b)) y) =
      ENNReal.ofReal (b/y*mediumTail b (y/d-1)) := by
  have hy' : 0 < y := by linarith
  have hy'' : d ≤ y := by linarith
  have ht : 1 ≤ y/d-1 := by
    have hh : 2 ≤ y/d := (le_div_iff₀ hd).mpr hy
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (y/d)
  have he (k : ℕ) : listTerm (k+2) (mediumJump d a (ENNReal.ofReal b)) y =
      ENNReal.ofReal (b/y*(b^(k+2)*accum (k+1) (y/d-1))) := by
    rw [medium_many_floor k hd hy' hcap ENNReal.ofReal_ne_top,listTerm_scaled _ hd ha hy',scaled_many_one k hd hy'']
  have hzero (k : ℕ) (hk : k ∉ range N) : listTerm (k+2) (mediumJump d a (ENNReal.ofReal b)) y = 0 := by
    have h : N ≤ k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
    have hs : y/d-1 < ((k+1+1 : ℕ):ℝ) := by push_cast; linarith [show (N:ℝ) ≤ k by exact_mod_cast h]
    rw [he,accum_vanish _ hs,mul_zero,mul_zero,ENNReal.ofReal_zero]
  rw [tsum_eq_sum hzero,mediumTail_finite b N ht (by push_cast; linarith),Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (div_nonneg ha hy'.le) (mul_nonneg (pow_nonneg ha _) (accum_nonneg _ _)))]
  exact Finset.sum_congr rfl (fun k _ ↦ he k)

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

theorem mediumJump_finite (d a : ℝ) {b : ℝ≥0∞} (hb : b ≠ ⊤) (x : ℝ) :
    mediumJump d a b x ≠ ⊤ := by
  by_cases hx : x ∈ Ioo d a
  · rw [mediumJump,Set.indicator_of_mem hx]
    exact hb
  · rw [mediumJump,Set.indicator_of_notMem hx]
    exact ENNReal.zero_ne_top

theorem medium_pair_domain {x d a y : ℝ} (hy : a+d ≤ y) :
    (x ∈ Ioo d a ∧ y-x ∈ Ioo d a) ↔ x ∈ Ioo (y-a) a := by
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨by linarith [hx'.2],hx.2⟩
  · intro hx
    refine ⟨⟨by linarith [hx.1],hx.2⟩,⟨by linarith [hx.2],by linarith [hx.1]⟩⟩

theorem medium_pair_measure {a d y b : ℝ} (hd : 0 < d) (_hda : d ≤ a) (ha : 0 ≤ b) (hy : a+d ≤ y) :
    ENNReal.ofReal y*listTerm 1 (mediumJump d a (ENNReal.ofReal b)) y =
      ∫⁻ x in Ioo (y-a) a, ENNReal.ofReal (b^2*(y-x)⁻¹) := by
  rw [listTerm_recurrence 0 (mediumJump_measurable _ _ _) (mediumJump_finite _ _ ENNReal.ofReal_ne_top)]
  let f := fun x : ℝ ↦ ENNReal.ofReal (b^2*(y-x)⁻¹)
  have hs : Ioo (y-a) a ⊆ Ioo 0 y := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  change _ = ∫⁻ x in Ioo (y-a) a, f x
  rw [← Set.inter_eq_left.mpr hs,← setLIntegral_indicator measurableSet_Ioo f]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hyx := sub_pos.mpr hx.2
  dsimp only
  rw [listTerm_zero hyx]
  by_cases he : x ∈ Ioo (y-a) a
  · obtain ⟨hx1,hx2⟩ := (medium_pair_domain hy).mpr he
    rw [Set.indicator_of_mem he]
    dsimp only [mediumJump]
    rw [Set.indicator_of_mem hx1,Set.indicator_of_mem hx2]
    change ENNReal.ofReal b*(ENNReal.ofReal (y-x)⁻¹*ENNReal.ofReal b) = ENNReal.ofReal (b^2*(y-x)⁻¹)
    rw [ENNReal.ofReal_mul (pow_nonneg ha 2),ENNReal.ofReal_pow ha]
    ring
  · rw [Set.indicator_of_notMem he]
    have hnot := (medium_pair_domain hy).not.mpr he
    by_cases ht : x ∈ Ioo d a
    · have hn : y-x ∉ Ioo d a := fun hh ↦ hnot ⟨ht,hh⟩
      simp only [mediumJump,Set.indicator_of_notMem hn,mul_zero]
    · simp only [mediumJump,Set.indicator_of_notMem ht,zero_mul]

theorem medium_pair_positive {a d y b : ℝ} (hd : 0 < d) (hda : d ≤ a) (ha : 0 ≤ b) (hy : a+d ≤ y) :
    ENNReal.ofReal y*listTerm 1 (mediumJump d a (ENNReal.ofReal b)) y =
      ENNReal.ofReal (b^2*Real.log (max 1 (a/(y-a)))) := by
  rw [medium_pair_measure hd hda ha hy]
  have ha' := hd.trans_le hda
  have hd' : 0 < y-a := by linarith
  by_cases hh : y-a ≤ a
  · have hmax := max_eq_right ((one_le_div hd').mpr hh)
    rw [hmax]
    have hi : (∫ x in y-a..a, (y-x)⁻¹) = Real.log (a/(y-a)) := by
      change (∫ x in y-a..a, (fun t : ℝ ↦ t⁻¹) (y-x)) = _
      rw [intervalIntegral.integral_comp_sub_left]
      have he : y-(y-a)=a := by ring
      rw [he,integral_inv_of_pos hd' ha']
    have H := ofReal_interval_positive hh (f := fun x : ℝ ↦ b^2*(y-x)⁻¹) (by
      apply continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ _)
      intro x hx
      exact (show 0 < y-x by linarith [hx.2]).ne') (fun x hx ↦
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by linarith [hx.2])))
    rw [← H,intervalIntegral.integral_const_mul,hi]
  · have hlt : a < y-a := lt_of_not_ge hh
    rw [Set.Ioo_eq_empty_of_le hlt.le,max_eq_left ((div_le_one hd').mpr hlt.le),Real.log_one,mul_zero,ENNReal.ofReal_zero]
    simp

theorem medium_pair_formula {a d y b : ℝ} (hd : 0 < d) (hda : d ≤ a) (ha : 0 ≤ b) (hy : a+d ≤ y) :
    listTerm 1 (mediumJump d a (ENNReal.ofReal b)) y = ENNReal.ofReal (b^2/y*Real.log (max 1 (a/(y-a)))) := by
  have hy' : 0 < y := by linarith
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hy') ENNReal.ofReal_ne_top).mp
  rw [medium_pair_positive hd hda ha hy,← ENNReal.ofReal_mul hy'.le]
  congr 1
  field_simp [hy'.ne']

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def rawMixture (s : ℕ) (c L U a z : ℝ) (b : ℝ≥0∞) :=
  ∑' i, listTerm i (smallJump c (U-a) b) z *
    ∑' j, listTerm j (mediumJump (U-a) a b) (1-a-z)*binaryGate s (L-a) ((z,i+1),j+1)

theorem rawMixture_mass (s : ℕ) {c L U a : ℝ} (b : ℝ≥0∞) (hc : c ≤ U-a) (hda : U-a < a) :
    (∫⁻ z, rawMixture s c L U a z b) ≤ shortResidual s c 1 L U b a := by
  unfold rawMixture
  rw [lintegral_tsum]
  · exact binary_below_short s hc hda
  · intro i
    apply Measurable.aemeasurable
    apply (listTerm_measurable _ (smallJump_measurable _ _ _)).mul
    apply Measurable.tsum
    intro j
    exact ((listTerm_measurable _ (mediumJump_measurable _ _ _)).comp (measurable_const.sub measurable_id)).mul
      ((binaryGate_measurable s (L-a)).comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))

theorem rearranged_gate (s : ℕ) {l z : ℝ} (hz : 0 < z) (hl : z < l) (A B : ℕ → ℝ≥0∞) :
    (∑' i, A i * ∑' j, B j * binaryGate s l ((z,i+1),j+1)) =
      ∑' j, B j*(∑' i, if Odd (i+1+(j+1+s)) then A i else 0) := by
  have h (i j : ℕ) : A i*(B j*binaryGate s l ((z,i+1),j+1)) =
      B j*(if Odd (i+1+(j+1+s)) then A i else 0) := by
    have he : i+1+(j+1+s) = i+1+(j+1)+s := by omega
    rw [he]
    by_cases hh : Odd (i+1+(j+1)+s)
    · simp only [binaryGate,ite_eq_left (And.intro (And.intro hz hl) hh),ite_eq_left hh,mul_one,mul_comm]
    · simp only [binaryGate,ite_eq_right (not_and_of_not_right _ hh),ite_eq_right hh,mul_zero]
  simp_rw [← ENNReal.tsum_mul_left] at *
  rw [tsum_comm]
  apply tsum_congr
  intro j
  exact tsum_congr (fun i ↦ h i j)

theorem mixture_kernel_lower (s : ℕ) {c a z : ℝ} (hc : 0 < c) (he : c ≤ 1/998) (h : inWindow a z) :
    ENNReal.ofReal (normalScale c/2*dust z) *
      (∑' j, listTerm j (mediumJump (vetoUpper-a) a (ENNReal.ofReal (4/3))) (1-a-z)) ≤
      rawMixture s c vetoLower vetoUpper a z (ENNReal.ofReal (4/3)) := by
  have hz := (by norm_num [rootLo] : (0:ℝ) < rootLo^3).trans_le h.1
  have hL : z < vetoLower-a := by linarith [h.2.2]
  have hd : z ≤ vetoUpper-a := by dsimp [vetoLower,vetoUpper] at hL ⊢; linarith
  have he' : 3/998 ≤ z := (by norm_num [rootLo] : (3/998:ℝ) ≤ rootLo^3).trans h.1
  have hp (j : ℕ) : ENNReal.ofReal (normalScale c/2*dust z) ≤
      ∑' i, if Odd (i+1+(j+1+s)) then listTerm i (smallJump c (vetoUpper-a) (ENNReal.ofReal (4/3))) z else 0 := by
    simp_rw [smallJump_at _ hd,parity_list _ hc (by norm_num : (0:ℝ) ≤ 4/3) hz]
    apply ENNReal.ofReal_le_ofReal
    linarith [parity_dust_lower (j+1+s) hc he he']
  rw [rawMixture,rearranged_gate s hz hL,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [mul_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (hp j) _

theorem all_medium_lower {d a y b : ℝ} (hd : 0 < d) (hda : d ≤ a) (hb : 0 ≤ b)
    (hy : a+d ≤ y) (hcap : y < a+2*d) :
    ENNReal.ofReal (b/y*(mediumTail b (y/d-1)+b*Real.log (max 1 (a/(y-a))))) ≤
      ∑' j, listTerm j (mediumJump d a (ENNReal.ofReal b)) y := by
  have hy2 : 2*d ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have htail := mediumTail_nonneg hb (show 1 ≤ y/d-1 by have := (le_div_iff₀ hd).mpr hy2; linarith)
  have hlog := Real.log_nonneg (le_max_left (1:ℝ) (a/(y-a)))
  have he : b/y*(mediumTail b (y/d-1)+b*Real.log (max 1 (a/(y-a)))) =
      b^2/y*Real.log (max 1 (a/(y-a))) + b/y*mediumTail b (y/d-1) := by ring
  rw [he,ENNReal.ofReal_add (mul_nonneg (div_nonneg (sq_nonneg b) hy0.le) hlog) (mul_nonneg (div_nonneg hb hy0.le) htail),
    ← medium_pair_formula hd hda hb hy,← medium_many_sum hd hb hy2 hcap]
  let M := fun j ↦ listTerm j (mediumJump d a (ENNReal.ofReal b)) y
  calc
    _ = ∑' j, M (j+1) := (tsum_eq_zero_add' (f := fun j ↦ M (j+1)) CompleteLattice.summable).symm
    _ ≤ ∑' j, M j := tsum_comp_le_tsum_of_injective Nat.succ_injective M

theorem inWindow_geometry {a z : ℝ} (h : inWindow a z) :
    0 < a ∧ 0 < vetoUpper-a ∧ vetoUpper-a ≤ a ∧ a+(vetoUpper-a) ≤ 1-a-z ∧
      1-a-z < a+2*(vetoUpper-a) ∧ 0 < 1-a-z := by
  have hz := (by norm_num [rootLo] : (0:ℝ) < rootLo^3).trans_le h.1
  have hl := h.2.2
  have hh := h.2.1
  dsimp [vetoLower,vetoUpper] at hl hh ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem marked_pointwise (s : ℕ) {c a z : ℝ} (hc : 0 < c) (he : c ≤ 1/998) :
    ENNReal.ofReal (normalScale c/2)*combinedField a z ≤
      ENNReal.ofReal a⁻¹*(ENNReal.ofReal (4/3)*rawMixture s c vetoLower vetoUpper a z (ENNReal.ofReal (4/3))) := by
  by_cases h : inWindow a z
  · obtain ⟨ha,hd,hda,hy,hcap,hy'⟩ := inWindow_geometry h
    have H := all_medium_lower hd hda (by norm_num : (0:ℝ) ≤ 4/3) hy hcap
    have h1 : (1-a-z)/(vetoUpper-a)-1 = (vetoLower-z)/(vetoUpper-a) := by
      dsimp [vetoLower]
      field_simp [hd.ne']
      ring
    have h2 : 1-a-z-a = 1-2*a-z := by ring
    rw [h1,h2] at H
    change ENNReal.ofReal ((4/3)/(1-a-z)*combinedTail a z) ≤ _ at H
    have hp := (mul_le_mul_right H (ENNReal.ofReal (normalScale c/2*dust z))).trans (mixture_kernel_lower s hc he h)
    apply le_trans _ (mul_le_mul_right (mul_le_mul_right hp (ENNReal.ofReal (4/3))) (ENNReal.ofReal a⁻¹))
    have hscale := normalScale_floor hc he
    have hH := mediumTail_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (mark_high_one h)
    have hlog := Real.log_nonneg (le_max_left (1:ℝ) (a/(1-2*a-z)))
    have htail : 0 ≤ combinedTail a z := by
      change 0 ≤ mediumTail (4/3) ((vetoLower-z)/(vetoUpper-a)) at hH
      dsimp [combinedTail]
      linarith
    have hz := dust_nonnegative_above h.1
    have hf : 0 ≤ normalScale c/2 := by linarith
    have hden : 1-z-a = 1-a-z := by ring
    simp only [combinedField,ite_eq_left h,rowWeight,hden,← ENNReal.ofReal_mul hz,
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : 0 ≤ (4/3:ℝ)^2) htail),← ENNReal.ofReal_mul hf,
      ← ENNReal.ofReal_mul (mul_nonneg hf hz),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp only [combinedField,ite_eq_right h,mul_zero,zero_le]

theorem combined_support_outer :
    Function.support (fun a ↦ ∫⁻ z, combinedField a z) ⊆ Ioo (vetoUpper/2) vetoLower := by
  intro a ha
  by_contra hn
  have hzero (z : ℝ) : combinedField a z = 0 := by
    have hh : ¬ inWindow a z := by
      intro h
      have hz := (by norm_num [rootLo] : (0:ℝ) < rootLo^3).trans_le h.1
      exact hn ⟨h.2.1,by linarith [h.2.2]⟩
    simp only [combinedField,ite_eq_right hh]
  exact ha (by simp only [hzero,lintegral_zero])

theorem marked_rejection (s : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/998) :
    ENNReal.ofReal (normalScale c/2*(8059206/100000000)) ≤
      ∫⁻ a in Ioo (vetoUpper/2) vetoLower, ENNReal.ofReal a⁻¹*
        (ENNReal.ofReal (4/3)*shortResidual s c 1 vetoLower vetoUpper (ENNReal.ofReal (4/3)) a) := by
  have hscale := normalScale_floor hc he
  have hs : 0 ≤ normalScale c/2 := by linarith
  rw [ENNReal.ofReal_mul hs]
  apply (mul_le_mul_right combined_numeric (ENNReal.ofReal (normalScale c/2))).trans
  rw [← setLIntegral_eq_of_support_subset combined_support_outer,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro a ha
  have hca : c ≤ vetoUpper-a := by
    have hv := ha.2
    dsimp [vetoLower,vetoUpper] at hv ⊢
    linarith
  have hda : vetoUpper-a < a := by linarith [ha.1]
  have hh := lintegral_mono (μ := (volume : Measure ℝ)) (fun z ↦ marked_pointwise s (a := a) (z := z) hc he)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  exact hh.trans (mul_le_mul_right (mul_le_mul_right (rawMixture_mass s _ hca hda) _) _)

end HardFloor
end AquilaSpline

end
end
