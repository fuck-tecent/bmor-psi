import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Conjectures.Erdos.Ms19SmallPoints.BadReduction

open scoped Matrix NumberField Classical

namespace Ms19SmallPointsProof

def det2 {K : Type} [Field K] (u v : Fin 2 → K) : K :=
  u 0 * v 1 - u 1 * v 0

lemma det2_ne_zero_iff {K : Type} [Field K] (x y : Option K) :
    det2 (liftK x) (liftK y) ≠ 0 ↔ x ≠ y := by
  cases x <;> cases y <;> simp [det2, liftK, sub_ne_zero]

lemma det2_comm {K : Type} [Field K] (u v : Fin 2 → K) :
    det2 u v = -det2 v u := by
  unfold det2; ring

def mobiusMat {K : Type} [Field K] (p0 p1 pinf : Option K) : Matrix (Fin 2) (Fin 2) K :=
  let v0 := liftK p0
  let v1 := liftK p1
  let vi := liftK pinf
  let c0 := det2 v1 vi
  let c1 := det2 v1 v0
  Matrix.of ![![c0 * v0 1, -(c0 * v0 0)], ![c1 * vi 1, -(c1 * vi 0)]]

lemma mobiusMat_mulVec_zero {K : Type} [Field K] (p0 p1 pinf : Option K) (v : Fin 2 → K) :
    (mobiusMat p0 p1 pinf *ᵥ v) 0 = det2 (liftK p1) (liftK pinf) * det2 v (liftK p0) := by
  simp only [mobiusMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, det2]
  ring

lemma mobiusMat_mulVec_one {K : Type} [Field K] (p0 p1 pinf : Option K) (v : Fin 2 → K) :
    (mobiusMat p0 p1 pinf *ᵥ v) 1 = det2 (liftK p1) (liftK p0) * det2 v (liftK pinf) := by
  simp only [mobiusMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, det2]
  ring

lemma mobiusMat_det {K : Type} [Field K] (p0 p1 pinf : Option K) :
    (mobiusMat p0 p1 pinf).det =
      det2 (liftK p1) (liftK pinf) * det2 (liftK p1) (liftK p0) * det2 (liftK p0) (liftK pinf) := by
  rw [Matrix.det_fin_two]
  simp only [mobiusMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, det2]
  ring

lemma mobiusMat_det_ne_zero {K : Type} [Field K] {p0 p1 pinf : Option K}
    (h01 : p0 ≠ p1) (h0i : p0 ≠ pinf) (h1i : p1 ≠ pinf) :
    (mobiusMat p0 p1 pinf).det ≠ 0 := by
  rw [mobiusMat_det]
  exact mul_ne_zero
    (mul_ne_zero ((det2_ne_zero_iff p1 pinf).mpr h1i) ((det2_ne_zero_iff p1 p0).mpr h01.symm))
    ((det2_ne_zero_iff p0 pinf).mpr h0i)

def crossRatio {K : Type} [Field K] (p0 p1 pinf x : Option K) : K :=
  (mobiusMat p0 p1 pinf *ᵥ liftK x) 0 / (mobiusMat p0 p1 pinf *ᵥ liftK x) 1

lemma projK_mobiusMat_eq_some {K : Type} [Field K] {p0 p1 pinf x : Option K}
    (h01 : p0 ≠ p1) (hxi : x ≠ pinf) :
    projK (mobiusMat p0 p1 pinf *ᵥ liftK x) = some (crossRatio p0 p1 pinf x) := by
  unfold projK crossRatio
  have hden : (mobiusMat p0 p1 pinf *ᵥ liftK x) 1 ≠ 0 := by
    rw [mobiusMat_mulVec_one]
    exact mul_ne_zero ((det2_ne_zero_iff p1 p0).mpr h01.symm) ((det2_ne_zero_iff x pinf).mpr hxi)
  simp [hden]

lemma crossRatio_eq_div {K : Type} [Field K] (p0 p1 pinf x : Option K) :
    crossRatio p0 p1 pinf x =
      (det2 (liftK p1) (liftK pinf) * det2 (liftK x) (liftK p0)) /
      (det2 (liftK p1) (liftK p0) * det2 (liftK x) (liftK pinf)) := by
  unfold crossRatio
  rw [mobiusMat_mulVec_zero, mobiusMat_mulVec_one]

lemma crossRatio_sub_one_eq_div {K : Type} [Field K] {p0 p1 pinf x : Option K}
    (h01 : p0 ≠ p1) (hxi : x ≠ pinf) :
    crossRatio p0 p1 pinf x - 1 =
      (det2 (liftK p0) (liftK pinf) * det2 (liftK x) (liftK p1)) /
      (det2 (liftK p1) (liftK p0) * det2 (liftK x) (liftK pinf)) := by
  rw [crossRatio_eq_div]
  have hd1 : det2 (liftK p1) (liftK p0) ≠ 0 := (det2_ne_zero_iff p1 p0).mpr h01.symm
  have hd2 : det2 (liftK x) (liftK pinf) ≠ 0 := (det2_ne_zero_iff x pinf).mpr hxi
  have hden : det2 (liftK p1) (liftK p0) * det2 (liftK x) (liftK pinf) ≠ 0 :=
    mul_ne_zero hd1 hd2
  rw [div_sub_one hden]
  congr 1
  unfold det2
  ring

lemma crossRatio_ne_zero_one {K : Type} [Field K] {p0 p1 pinf x : Option K}
    (h01 : p0 ≠ p1) (h0i : p0 ≠ pinf) (h1i : p1 ≠ pinf)
    (hx0 : x ≠ p0) (hx1 : x ≠ p1) (hxi : x ≠ pinf) :
    crossRatio p0 p1 pinf x ≠ 0 ∧ crossRatio p0 p1 pinf x ≠ 1 := by
  constructor
  · rw [crossRatio_eq_div]
    exact div_ne_zero
      (mul_ne_zero ((det2_ne_zero_iff p1 pinf).mpr h1i) ((det2_ne_zero_iff x p0).mpr hx0))
      (mul_ne_zero ((det2_ne_zero_iff p1 p0).mpr h01.symm) ((det2_ne_zero_iff x pinf).mpr hxi))
  · intro h1
    have hsub : crossRatio p0 p1 pinf x - 1 = 0 := sub_eq_zero.mpr h1
    rw [crossRatio_sub_one_eq_div h01 hxi] at hsub
    have hne : (det2 (liftK p0) (liftK pinf) * det2 (liftK x) (liftK p1)) /
        (det2 (liftK p1) (liftK p0) * det2 (liftK x) (liftK pinf)) ≠ 0 :=
      div_ne_zero
        (mul_ne_zero ((det2_ne_zero_iff p0 pinf).mpr h0i) ((det2_ne_zero_iff x p1).mpr hx1))
        (mul_ne_zero ((det2_ne_zero_iff p1 p0).mpr h01.symm) ((det2_ne_zero_iff x pinf).mpr hxi))
    exact hne hsub

section LocalEnergy
variable {K : Type} [Field K] [NumberField K]

lemma det2_finitePlace_le (w : NumberField.FinitePlace K) (u v : Fin 2 → K) :
    w (det2 u v) ≤ supFin w u * supFin w v := by
  unfold det2
  have h1 : w (u 0 * v 1) ≤ supFin w u * supFin w v := by
    rw [map_mul]
    exact mul_le_mul (le_supFin w u 0) (le_supFin w v 1) (w.1.nonneg _) (supFin_nonneg w u)
  have h2 : w (-(u 1 * v 0)) ≤ supFin w u * supFin w v := by
    rw [map_neg_eq_map, map_mul]
    exact mul_le_mul (le_supFin w u 1) (le_supFin w v 0) (w.1.nonneg _) (supFin_nonneg w u)
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans (max_le h1 h2)

noncomputable def projDist (w : NumberField.FinitePlace K) (x y : Option K) : ℝ :=
  w (det2 (liftK x) (liftK y)) / (supFin w (liftK x) * supFin w (liftK y))

lemma projDist_le_one (w : NumberField.FinitePlace K) (x y : Option K) :
    projDist w x y ≤ 1 := by
  unfold projDist
  have hpos : 0 < supFin w (liftK x) * supFin w (liftK y) :=
    mul_pos (supFin_pos w (liftK_ne_zero x)) (supFin_pos w (liftK_ne_zero y))
  exact (div_le_one hpos).mpr (det2_finitePlace_le w (liftK x) (liftK y))

lemma projDist_pos (w : NumberField.FinitePlace K) {x y : Option K} (hxy : x ≠ y) :
    0 < projDist w x y := by
  unfold projDist
  exact div_pos (NumberField.FinitePlace.pos_iff.mpr ((det2_ne_zero_iff x y).mpr hxy))
    (mul_pos (supFin_pos w (liftK_ne_zero x)) (supFin_pos w (liftK_ne_zero y)))

lemma projDist_symm (w : NumberField.FinitePlace K) (x y : Option K) :
    projDist w x y = projDist w y x := by
  unfold projDist
  rw [det2_comm, map_neg_eq_map, mul_comm (supFin w (liftK x))]

noncomputable def localE (w : NumberField.FinitePlace K) (x y : Option K) : ℝ :=
  if x = y then 0 else -Real.log (projDist w x y)

lemma localE_self (w : NumberField.FinitePlace K) (x : Option K) :
    localE w x x = 0 := by
  simp [localE]

lemma localE_symm (w : NumberField.FinitePlace K) (x y : Option K) :
    localE w x y = localE w y x := by
  unfold localE
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp only [h, h', ↓reduceIte, projDist_symm]

lemma localE_nonneg (w : NumberField.FinitePlace K) (x y : Option K) :
    0 ≤ localE w x y := by
  unfold localE
  split_ifs with h
  · exact le_rfl
  · have hpos := projDist_pos w h
    have hle := projDist_le_one w x y
    have := Real.log_nonpos hpos.le hle
    linarith

lemma localE_support_finite (x y : Option K) :
    {w : NumberField.FinitePlace K | localE w x y ≠ 0}.Finite := by
  by_cases hxy : x = y
  · subst hxy
    simp [localE]
  · have h1 := NumberField.FinitePlace.hasFiniteMulSupport ((det2_ne_zero_iff x y).mpr hxy)
    have h2 := hasFiniteMulSupport_supFin (liftK_ne_zero x)
    have h3 := hasFiniteMulSupport_supFin (liftK_ne_zero y)
    refine ((h1.union h2).union h3).subset ?_
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot
    have hpd : projDist w x y = 1 := by
      unfold projDist
      rw [hnot.1.1, hnot.1.2, hnot.2]
      norm_num
    apply hw
    simp [localE, hxy, hpd]

lemma localE_dominates_crossRatio (w : NumberField.FinitePlace K)
    {p0 p1 pinf x : Option K}
    (h01 : p0 ≠ p1) (h0i : p0 ≠ pinf) (h1i : p1 ≠ pinf)
    (hx0 : x ≠ p0) (hx1 : x ≠ p1) (hxi : x ≠ pinf)
    (hw : w (crossRatio p0 p1 pinf x) ≠ 1 ∨ w (crossRatio p0 p1 pinf x - 1) < 1) :
    Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
      localE w x p0 + localE w x p1 + localE w x pinf +
        localE w p0 p1 + localE w p0 pinf + localE w p1 pinf := by
  have ht_ne := crossRatio_ne_zero_one h01 h0i h1i hx0 hx1 hxi
  have hwt_eq : w (crossRatio p0 p1 pinf x) =
      (projDist w p1 pinf * projDist w x p0) / (projDist w p1 p0 * projDist w x pinf) := by
    rw [crossRatio_eq_div, map_div₀, map_mul, map_mul]
    unfold projDist
    have hp0 := (supFin_pos w (liftK_ne_zero p0)).ne'
    have hp1 := (supFin_pos w (liftK_ne_zero p1)).ne'
    have hpi := (supFin_pos w (liftK_ne_zero pinf)).ne'
    have hpx := (supFin_pos w (liftK_ne_zero x)).ne'
    field_simp
  have hwt1_eq : w (crossRatio p0 p1 pinf x - 1) =
      (projDist w p0 pinf * projDist w x p1) / (projDist w p1 p0 * projDist w x pinf) := by
    rw [crossRatio_sub_one_eq_div h01 hxi, map_div₀, map_mul, map_mul]
    unfold projDist
    have hp0 := (supFin_pos w (liftK_ne_zero p0)).ne'
    have hp1 := (supFin_pos w (liftK_ne_zero p1)).ne'
    have hpi := (supFin_pos w (liftK_ne_zero pinf)).ne'
    have hpx := (supFin_pos w (liftK_ne_zero x)).ne'
    field_simp
  have hlog_t : -Real.log (w (crossRatio p0 p1 pinf x)) =
      localE w p1 pinf + localE w x p0 - localE w p0 p1 - localE w x pinf := by
    rw [hwt_eq]
    have h1 := (projDist_pos w h1i).ne'
    have h2 := (projDist_pos w hx0).ne'
    have h3 := (projDist_pos w h01.symm).ne'
    have h4 := (projDist_pos w hxi).ne'
    rw [Real.log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
      Real.log_mul h1 h2, Real.log_mul h3 h4]
    have hsym := localE_symm w p1 p0
    simp only [localE, h1i, hx0, h01, hxi, ↓reduceIte] at hsym ⊢
    rw [projDist_symm w p1 p0]
    ring
  have hlog_t1 : -Real.log (w (crossRatio p0 p1 pinf x - 1)) =
      localE w p0 pinf + localE w x p1 - localE w p0 p1 - localE w x pinf := by
    rw [hwt1_eq]
    have h1 := (projDist_pos w h0i).ne'
    have h2 := (projDist_pos w hx1).ne'
    have h3 := (projDist_pos w h01.symm).ne'
    have h4 := (projDist_pos w hxi).ne'
    rw [Real.log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
      Real.log_mul h1 h2, Real.log_mul h3 h4]
    simp only [localE, h0i, hx1, h01, hxi, ↓reduceIte]
    rw [projDist_symm w p1 p0]
    ring
  have he1 := localE_nonneg w x p0
  have he2 := localE_nonneg w x p1
  have he3 := localE_nonneg w x pinf
  have he4 := localE_nonneg w p0 p1
  have he5 := localE_nonneg w p0 pinf
  have he6 := localE_nonneg w p1 pinf
  rcases hw with hne | hlt1
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := log_absNorm_le_neg_log_of_lt_one w ht_ne.1 hlt
      linarith
    · have hinv0 : (crossRatio p0 p1 pinf x)⁻¹ ≠ 0 := inv_ne_zero ht_ne.1
      have hinv_lt : w (crossRatio p0 p1 pinf x)⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
      have h := log_absNorm_le_neg_log_of_lt_one w hinv0 hinv_lt
      rw [map_inv₀, Real.log_inv, neg_neg] at h
      linarith
  · have h := log_absNorm_le_neg_log_of_lt_one w (sub_ne_zero.mpr ht_ne.2) hlt1
    linarith

noncomputable def goodE {d : ℕ} (F : Co K d) (hF : goodK F) (x y : Option K) : ℝ :=
  (∑ᶠ w : NumberField.FinitePlace K, if w ∈ badPlaces F hF then 0 else localE w x y) /
    (Module.finrank ℚ K : ℝ)

lemma goodE_eq_sum {d : ℕ} (F : Co K d) (hF : goodK F) (x y : Option K)
    (W : Finset (NumberField.FinitePlace K))
    (hW : ∀ w : NumberField.FinitePlace K, localE w x y ≠ 0 → w ∈ W) :
    goodE F hF x y =
      (∑ w ∈ W.filter (fun w => w ∉ badPlaces F hF), localE w x y) /
        (Module.finrank ℚ K : ℝ) := by
  unfold goodE
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := W)]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ badPlaces F hF <;> simp [hw]
  · intro w hw
    simp only [Function.mem_support] at hw
    by_cases hb : w ∈ badPlaces F hF
    · simp [hb] at hw
    · simp only [hb, ↓reduceIte] at hw
      exact hW w hw

lemma goodE_nonneg {d : ℕ} (F : Co K d) (hF : goodK F) (x y : Option K) :
    0 ≤ goodE F hF x y := by
  let W := (localE_support_finite x y).toFinset
  rw [goodE_eq_sum F hF x y W (fun w hw => (Set.Finite.mem_toFinset _).mpr hw)]
  exact div_nonneg (Finset.sum_nonneg fun w _ => localE_nonneg w x y) (Nat.cast_nonneg _)

lemma goodE_symm {d : ℕ} (F : Co K d) (hF : goodK F) (x y : Option K) :
    goodE F hF x y = goodE F hF y x := by
  unfold goodE
  congr 1
  refine finsum_congr fun w => ?_
  rw [localE_symm]

lemma goodE_self {d : ℕ} (F : Co K d) (hF : goodK F) (x : Option K) :
    goodE F hF x x = 0 := by
  unfold goodE
  simp [localE_self]

lemma place_sum_le_bad_plus_goodE {d m : ℕ} (F : Co K d) (hF : goodK F)
    {p0 p1 pinf : Option K}
    (h01 : p0 ≠ p1) (h0i : p0 ≠ pinf) (h1i : p1 ≠ pinf)
    (xs : Fin m → Option K)
    (hx0 : ∀ i, xs i ≠ p0) (hx1 : ∀ i, xs i ≠ p1) (hxi : ∀ i, xs i ≠ pinf)
    (S : Finset (NumberField.FinitePlace K))
    (hS : ∀ w ∈ S, ∃ i : Fin m,
      w (crossRatio p0 p1 pinf (xs i)) ≠ 1 ∨ w (crossRatio p0 p1 pinf (xs i) - 1) < 1) :
    (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ K : ℝ) ≤
      (∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ K : ℝ) +
      goodE F hF p0 p1 + goodE F hF p0 pinf + goodE F hF p1 pinf +
      ∑ i : Fin m, (goodE F hF (xs i) p0 + goodE F hF (xs i) p1 + goodE F hF (xs i) pinf) := by
  let Sbad := S.filter (fun w => w ∈ badPlaces F hF)
  let Sgood := S.filter (fun w => w ∉ badPlaces F hF)
  have hsplit : ∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) =
      (∑ w ∈ Sbad, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) +
      ∑ w ∈ Sgood, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun w => w ∈ badPlaces F hF) _).symm
  have hbad_le : ∑ w ∈ Sbad, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
      ∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => (Finset.mem_filter.mp hw).2) ?_
    intro w _ _
    have h1 : (1 : ℝ) ≤ (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
    exact Real.log_nonneg h1
  let W : Finset (NumberField.FinitePlace K) :=
    S ∪ (localE_support_finite p0 p1).toFinset ∪ (localE_support_finite p0 pinf).toFinset ∪
      (localE_support_finite p1 pinf).toFinset ∪
      Finset.univ.biUnion (fun i : Fin m =>
        (localE_support_finite (xs i) p0).toFinset ∪
        (localE_support_finite (xs i) p1).toFinset ∪
        (localE_support_finite (xs i) pinf).toFinset)
  let Wg := W.filter (fun w => w ∉ badPlaces F hF)
  have hSgood_sub : Sgood ⊆ Wg := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨?_, hw.2⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hw.1)))
  have hgood_pt : ∀ w ∈ Sgood,
      Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
        localE w p0 p1 + localE w p0 pinf + localE w p1 pinf +
        ∑ i : Fin m, (localE w (xs i) p0 + localE w (xs i) p1 + localE w (xs i) pinf) := by
    intro w hw
    obtain ⟨i0, hi0⟩ := hS w (Finset.mem_filter.mp hw).1
    have hdom := localE_dominates_crossRatio w h01 h0i h1i (hx0 i0) (hx1 i0) (hxi i0) hi0
    have hsingle :
        localE w (xs i0) p0 + localE w (xs i0) p1 + localE w (xs i0) pinf ≤
        ∑ i : Fin m, (localE w (xs i) p0 + localE w (xs i) p1 + localE w (xs i) pinf) := by
      refine Finset.single_le_sum (f := fun i =>
        localE w (xs i) p0 + localE w (xs i) p1 + localE w (xs i) pinf) ?_ (Finset.mem_univ i0)
      intro i _
      linarith [localE_nonneg w (xs i) p0, localE_nonneg w (xs i) p1, localE_nonneg w (xs i) pinf]
    linarith
  have hgood_sum : ∑ w ∈ Sgood, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
      (∑ w ∈ Wg, localE w p0 p1) + (∑ w ∈ Wg, localE w p0 pinf) + (∑ w ∈ Wg, localE w p1 pinf) +
      ∑ i : Fin m, ((∑ w ∈ Wg, localE w (xs i) p0) + (∑ w ∈ Wg, localE w (xs i) p1) +
        (∑ w ∈ Wg, localE w (xs i) pinf)) := by
    calc
      ∑ w ∈ Sgood, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)
        ≤ ∑ w ∈ Sgood, (localE w p0 p1 + localE w p0 pinf + localE w p1 pinf +
            ∑ i : Fin m, (localE w (xs i) p0 + localE w (xs i) p1 + localE w (xs i) pinf)) :=
          Finset.sum_le_sum hgood_pt
      _ ≤ ∑ w ∈ Wg, (localE w p0 p1 + localE w p0 pinf + localE w p1 pinf +
            ∑ i : Fin m, (localE w (xs i) p0 + localE w (xs i) p1 + localE w (xs i) pinf)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSgood_sub fun w _ _ => ?_
          have h1 := localE_nonneg w p0 p1
          have h2 := localE_nonneg w p0 pinf
          have h3 := localE_nonneg w p1 pinf
          have h4 : 0 ≤ ∑ i : Fin m, (localE w (xs i) p0 + localE w (xs i) p1 + localE w (xs i) pinf) :=
            Finset.sum_nonneg fun i _ => by
              linarith [localE_nonneg w (xs i) p0, localE_nonneg w (xs i) p1, localE_nonneg w (xs i) pinf]
          linarith
      _ = (∑ w ∈ Wg, localE w p0 p1) + (∑ w ∈ Wg, localE w p0 pinf) + (∑ w ∈ Wg, localE w p1 pinf) +
            ∑ i : Fin m, ((∑ w ∈ Wg, localE w (xs i) p0) + (∑ w ∈ Wg, localE w (xs i) p1) +
              (∑ w ∈ Wg, localE w (xs i) pinf)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_add_distrib]
  have hge_p0p1 : goodE F hF p0 p1 = (∑ w ∈ Wg, localE w p0 p1) / (Module.finrank ℚ K : ℝ) :=
    goodE_eq_sum F hF p0 p1 W fun w hw =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw))))
  have hge_p0pi : goodE F hF p0 pinf = (∑ w ∈ Wg, localE w p0 pinf) / (Module.finrank ℚ K : ℝ) :=
    goodE_eq_sum F hF p0 pinf W fun w hw =>
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw)))
  have hge_p1pi : goodE F hF p1 pinf = (∑ w ∈ Wg, localE w p1 pinf) / (Module.finrank ℚ K : ℝ) :=
    goodE_eq_sum F hF p1 pinf W fun w hw =>
      Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw))
  have hge_x0 : ∀ i : Fin m, goodE F hF (xs i) p0 = (∑ w ∈ Wg, localE w (xs i) p0) / (Module.finrank ℚ K : ℝ) :=
    fun i => goodE_eq_sum F hF (xs i) p0 W fun w hw =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hw))⟩)
  have hge_x1 : ∀ i : Fin m, goodE F hF (xs i) p1 = (∑ w ∈ Wg, localE w (xs i) p1) / (Module.finrank ℚ K : ℝ) :=
    fun i => goodE_eq_sum F hF (xs i) p1 W fun w hw =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw))⟩)
  have hge_xi : ∀ i : Fin m, goodE F hF (xs i) pinf = (∑ w ∈ Wg, localE w (xs i) pinf) / (Module.finrank ℚ K : ℝ) :=
    fun i => goodE_eq_sum F hF (xs i) pinf W fun w hw =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw)⟩)
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [hge_p0p1, hge_p0pi, hge_p1pi]
  simp_rw [hge_x0, hge_x1, hge_xi, ← add_div]
  rw [← Finset.sum_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hfin_pos.le

end LocalEnergy

section AvoidanceAndSelection

lemma exists_aeval_ne_zero {K : Type} [Field K] [CharZero K] :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℚ), P ≠ 0 →
    ∀ (U : Finset K), P.totalDegree < U.card →
    ∃ t : Fin m → K, (∀ i, t i ∈ U) ∧ MvPolynomial.aeval t P ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro P hP U _
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have hPeq : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      have hd : d = 0 := by ext i; exact i.elim0
      subst hd
      simp
    have hc : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hPeq, h0, map_zero]
    rw [hPeq, MvPolynomial.aeval_C]
    exact (map_ne_zero (algebraMap ℚ K)).mpr hc
  | succ m ih =>
    intro P hP U hU
    let Q : Polynomial (MvPolynomial (Fin m) ℚ) := MvPolynomial.finSuccEquiv ℚ m P
    have hQ : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv ℚ m).injective (by simpa [Q] using h0))
    let r := Q.natDegree
    let lc : MvPolynomial (Fin m) ℚ := Q.coeff r
    have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have htot := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P r hlc
    have hdeg_r : r ≤ P.totalDegree := by omega
    have hlc_deg : lc.totalDegree ≤ P.totalDegree := by dsimp [lc, Q]; omega
    obtain ⟨t', ht'U, ht'nz⟩ := ih lc hlc U (lt_of_le_of_lt hlc_deg hU)
    let q : Polynomial K := Q.map (MvPolynomial.aeval t').toRingHom
    have hqr : q.coeff r ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact ht'nz
    have hq0 : q ≠ 0 := fun h0 => hqr (by simp [h0])
    have hqdeg : q.natDegree ≤ r := Polynomial.natDegree_map_le
    have hroots_lt : q.roots.toFinset.card < U.card := by
      calc
        q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ r := hqdeg
        _ ≤ P.totalDegree := hdeg_r
        _ < U.card := hU
    have hex_z : ∃ z ∈ U, z ∉ q.roots.toFinset := by
      by_contra h
      push Not at h
      have hsub : U ⊆ q.roots.toFinset := fun z hz => h z hz
      have := Finset.card_le_card hsub
      omega
    obtain ⟨z, hzU, hznr⟩ := hex_z
    have hqz : q.eval z ≠ 0 := by
      intro h0
      apply hznr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
      exact h0
    refine ⟨Fin.cons z t', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hzU
      · intro j; exact ht'U j
    · have heval : MvPolynomial.aeval (Fin.cons z t') P = q.eval z := by
        have h2 : MvPolynomial.aeval (Fin.cons z t') P =
            Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom z Q := by
          have hcomp :
              (Polynomial.eval₂RingHom (MvPolynomial.aeval t').toRingHom z).comp
                (MvPolynomial.finSuccEquiv ℚ m).toRingHom =
              (MvPolynomial.aeval (Fin.cons z t')).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c
              simp [MvPolynomial.finSuccEquiv_apply]
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp [MvPolynomial.finSuccEquiv_X_zero]
              · intro j
                simp [MvPolynomial.finSuccEquiv_X_succ]
          exact (RingHom.congr_fun hcomp P).symm
        rw [h2, Polynomial.eval_map]
      rw [heval]
      exact hqz

lemma select_low_energy_triple {α : Type*} [DecidableEq α]
    (Q : Finset α) (hq : 4 ≤ Q.card)
    (e : α → α → ℝ) (he_nonneg : ∀ x y, 0 ≤ e x y)
    (_he_symm : ∀ x y, e x y = e y x) (he_self : ∀ x, e x x = 0) :
    let q : ℝ := (Q.card : ℝ)
    let avg : ℝ := (∑ x ∈ Q, ∑ y ∈ Q, e x y) / (q * (q - 1))
    ∃ p0 ∈ Q, ∃ p1 ∈ Q, ∃ pinf ∈ Q,
      p0 ≠ p1 ∧ p0 ≠ pinf ∧ p1 ≠ pinf ∧
      e p0 p1 + e p0 pinf + e p1 pinf ≤ 6 * avg ∧
      ∑ x ∈ Q, (e x p0 + e x p1 + e x pinf) ≤ 6 * q * avg := by
  intro q avg
  let E : ℝ := ∑ x ∈ Q, ∑ y ∈ Q, e x y
  let triples : Finset (α × α × α) :=
    (Q ×ˢ (Q ×ˢ Q)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hcard_triples : (triples.card : ℝ) = q * (q - 1) * (q - 2) := by
    have hnat : triples.card = Q.card * (Q.card - 1) * (Q.card - 2) := by
      have h1 : triples.card =
          ∑ a ∈ Q, ∑ b ∈ Q.erase a, (Q.erase a |>.erase b).card := by
        have hbi : triples = Q.biUnion (fun a =>
            (Q.erase a).biUnion (fun b =>
              ((Q.erase a).erase b).image (fun c => (a, b, c)))) := by
          ext ⟨a, b, c⟩
          simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
            exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, rfl, rfl, rfl⟩
          · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, rfl, rfl, rfl⟩
            exact ⟨⟨ha', hb', hc'⟩, hba'.symm, hca'.symm, hcb'.symm⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun b _ => Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)
          · intro b1 _ b2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [Finset.mem_image] at ht1 ht2
            rcases ht1 with ⟨_, _, rfl⟩
            rcases ht2 with ⟨_, _, h2⟩
            exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
        · intro a1 _ a2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
          rcases ht1 with ⟨_, _, _, _, rfl⟩
          rcases ht2 with ⟨_, _, _, _, h2⟩
          exact hne (Prod.mk.inj h2).1.symm
      rw [h1]
      have hinner : ∀ a ∈ Q, ∀ b ∈ Q.erase a, ((Q.erase a).erase b).card = Q.card - 2 := by
        intro a ha b hb
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        omega
      calc
        ∑ a ∈ Q, ∑ b ∈ Q.erase a, ((Q.erase a).erase b).card
          = ∑ a ∈ Q, ∑ _b ∈ Q.erase a, (Q.card - 2) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hinner a ha b hb
        _ = ∑ a ∈ Q, (Q.card - 1) * (Q.card - 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
        _ = Q.card * (Q.card - 1) * (Q.card - 2) := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    rw [hnat]
    have h1 : ((Q.card - 1 : ℕ) : ℝ) = q - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Q.card), Nat.cast_one]
    have h2 : ((Q.card - 2 : ℕ) : ℝ) = q - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ Q.card), Nat.cast_ofNat]
    push_cast
    rw [h1, h2]
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast (show 0 < Q.card by omega)
  have hq1_pos : 0 < q - 1 := by
    have : (4 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq
    linarith
  have hq2_pos : 0 < q - 2 := by
    have : (4 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq
    linarith
  have htriples_ne : triples.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (triples.card : ℝ) := by rw [hcard_triples]; positivity
    exact_mod_cast this
  let score : α × α × α → ℝ := fun t =>
    q * (e t.1 t.2.1 + e t.1 t.2.2 + e t.2.1 t.2.2) +
      ∑ x ∈ Q, (e x t.1 + e x t.2.1 + e x t.2.2)
  have hbi_sum : ∀ g : α × α × α → ℝ,
      ∑ t ∈ triples, g t =
        ∑ a ∈ Q, ∑ b ∈ Q.erase a, ∑ c ∈ (Q.erase a).erase b, g (a, b, c) := by
    intro g
    have hbi : triples = Q.biUnion (fun a =>
        (Q.erase a).biUnion (fun b =>
          ((Q.erase a).erase b).image (fun c => (a, b, c)))) := by
      ext ⟨a, b, c⟩
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
        exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, rfl, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, rfl, rfl, rfl⟩
        exact ⟨⟨ha', hb', hc'⟩, hba'.symm, hca'.symm, hcb'.symm⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
      · intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_image] at ht1 ht2
        rcases ht1 with ⟨_, _, rfl⟩
        rcases ht2 with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
    · intro a1 _ a2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
      rcases ht1 with ⟨_, _, _, _, rfl⟩
      rcases ht2 with ⟨_, _, _, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hsum_e12 : ∑ t ∈ triples, e t.1 t.2.1 = (q - 2) * E := by
    rw [hbi_sum]
    have h1 : ∀ a ∈ Q, ∀ b ∈ Q.erase a,
        ∑ _c ∈ (Q.erase a).erase b, e a b = (q - 2) * e a b := by
      intro a ha b hb
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      congr 1
      have : ((Q.card - 1 - 1 : ℕ) : ℝ) = q - 2 := by
        rw [show Q.card - 1 - 1 = Q.card - 2 by omega, Nat.cast_sub (by omega : 2 ≤ Q.card),
          Nat.cast_ofNat]
      exact this
    have h2 : ∀ a ∈ Q, ∑ b ∈ Q.erase a, e a b = ∑ b ∈ Q, e a b := by
      intro a ha
      rw [← Finset.add_sum_erase Q (fun b => e a b) ha, he_self, zero_add]
    calc
      ∑ a ∈ Q, ∑ b ∈ Q.erase a, ∑ _c ∈ (Q.erase a).erase b, e a b
        = ∑ a ∈ Q, ∑ b ∈ Q.erase a, (q - 2) * e a b :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb
      _ = (q - 2) * ∑ a ∈ Q, ∑ b ∈ Q.erase a, e a b := by
          simp_rw [← Finset.mul_sum]
      _ = (q - 2) * E := by
          congr 1
          exact Finset.sum_congr rfl h2
  have hsum_e13 : ∑ t ∈ triples, e t.1 t.2.2 = (q - 2) * E := by
    let sw : α × α × α ≃ α × α × α :=
      { toFun := fun t => (t.1, t.2.2, t.2.1)
        invFun := fun t => (t.1, t.2.2, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq : ∑ t ∈ triples, e t.1 t.2.2 = ∑ t ∈ triples, e t.1 t.2.1 := by
      refine Finset.sum_bij (fun t _ => sw t) ?_ ?_ ?_ ?_
      · intro ⟨a, b, c⟩ ht
        simp only [triples, Finset.mem_filter, Finset.mem_product, sw, Equiv.coe_fn_mk] at ht ⊢
        exact ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ht.2.2.1, ht.2.1, ht.2.2.2.symm⟩
      · intro _ _ _ _ h; exact sw.injective h
      · intro t ht
        refine ⟨sw t, ?_, sw.right_inv t⟩
        rcases t with ⟨a, b, c⟩
        simp only [triples, Finset.mem_filter, Finset.mem_product, sw, Equiv.coe_fn_mk] at ht ⊢
        exact ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ht.2.2.1, ht.2.1, ht.2.2.2.symm⟩
      · intro ⟨a, b, c⟩ _; rfl
    rw [heq, hsum_e12]
  have hsum_e23 : ∑ t ∈ triples, e t.2.1 t.2.2 = (q - 2) * E := by
    let rot : α × α × α ≃ α × α × α :=
      { toFun := fun t => (t.2.1, t.2.2, t.1)
        invFun := fun t => (t.2.2, t.1, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq : ∑ t ∈ triples, e t.2.1 t.2.2 = ∑ t ∈ triples, e t.1 t.2.1 := by
      refine Finset.sum_bij (fun t _ => rot t) ?_ ?_ ?_ ?_
      · intro ⟨a, b, c⟩ ht
        simp only [triples, Finset.mem_filter, Finset.mem_product, rot, Equiv.coe_fn_mk] at ht ⊢
        exact ⟨⟨ht.1.2.1, ht.1.2.2, ht.1.1⟩, ht.2.2.2, ht.2.1.symm, ht.2.2.1.symm⟩
      · intro _ _ _ _ h; exact rot.injective h
      · intro t ht
        refine ⟨rot.symm t, ?_, rot.right_inv t⟩
        rcases t with ⟨a, b, c⟩
        simp only [triples, Finset.mem_filter, Finset.mem_product, rot, Equiv.coe_fn_symm_mk] at ht ⊢
        exact ⟨⟨ht.1.2.2, ht.1.1, ht.1.2.1⟩, ht.2.2.1.symm, ht.2.2.2.symm, ht.2.1⟩
      · intro ⟨a, b, c⟩ _; rfl
    rw [heq, hsum_e12]
  have hsum_deg1 : ∑ t ∈ triples, (∑ x ∈ Q, e x t.1) = (q - 1) * (q - 2) * E := by
    rw [hbi_sum]
    have h1 : ∀ a ∈ Q,
        ∑ b ∈ Q.erase a, ∑ _c ∈ (Q.erase a).erase b, (∑ x ∈ Q, e x a) =
          (q - 1) * (q - 2) * (∑ x ∈ Q, e x a) := by
      intro a ha
      have hinner : ∀ b ∈ Q.erase a,
          ∑ _c ∈ (Q.erase a).erase b, (∑ x ∈ Q, e x a) = (q - 2) * (∑ x ∈ Q, e x a) := by
        intro b hb
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        congr 1
        rw [show Q.card - 1 - 1 = Q.card - 2 by omega, Nat.cast_sub (by omega : 2 ≤ Q.card),
          Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha,
        Nat.cast_sub (by omega : 1 ≤ Q.card), Nat.cast_one, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hsum_deg2 : ∑ t ∈ triples, (∑ x ∈ Q, e x t.2.1) = (q - 1) * (q - 2) * E := by
    let rot : α × α × α ≃ α × α × α :=
      { toFun := fun t => (t.2.1, t.2.2, t.1)
        invFun := fun t => (t.2.2, t.1, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq : ∑ t ∈ triples, (∑ x ∈ Q, e x t.2.1) = ∑ t ∈ triples, (∑ x ∈ Q, e x t.1) := by
      refine Finset.sum_bij (fun t _ => rot t) ?_ ?_ ?_ ?_
      · intro ⟨a, b, c⟩ ht
        simp only [triples, Finset.mem_filter, Finset.mem_product, rot, Equiv.coe_fn_mk] at ht ⊢
        exact ⟨⟨ht.1.2.1, ht.1.2.2, ht.1.1⟩, ht.2.2.2, ht.2.1.symm, ht.2.2.1.symm⟩
      · intro _ _ _ _ h; exact rot.injective h
      · intro t ht
        refine ⟨rot.symm t, ?_, rot.right_inv t⟩
        rcases t with ⟨a, b, c⟩
        simp only [triples, Finset.mem_filter, Finset.mem_product, rot, Equiv.coe_fn_symm_mk] at ht ⊢
        exact ⟨⟨ht.1.2.2, ht.1.1, ht.1.2.1⟩, ht.2.2.1.symm, ht.2.2.2.symm, ht.2.1⟩
      · intro ⟨a, b, c⟩ _; rfl
    rw [heq, hsum_deg1]
  have hsum_deg3 : ∑ t ∈ triples, (∑ x ∈ Q, e x t.2.2) = (q - 1) * (q - 2) * E := by
    let rot : α × α × α ≃ α × α × α :=
      { toFun := fun t => (t.2.2, t.1, t.2.1)
        invFun := fun t => (t.2.1, t.2.2, t.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq : ∑ t ∈ triples, (∑ x ∈ Q, e x t.2.2) = ∑ t ∈ triples, (∑ x ∈ Q, e x t.1) := by
      refine Finset.sum_bij (fun t _ => rot t) ?_ ?_ ?_ ?_
      · intro ⟨a, b, c⟩ ht
        simp only [triples, Finset.mem_filter, Finset.mem_product, rot, Equiv.coe_fn_mk] at ht ⊢
        exact ⟨⟨ht.1.2.2, ht.1.1, ht.1.2.1⟩, ht.2.2.1.symm, ht.2.2.2.symm, ht.2.1⟩
      · intro _ _ _ _ h; exact rot.injective h
      · intro t ht
        refine ⟨rot.symm t, ?_, rot.right_inv t⟩
        rcases t with ⟨a, b, c⟩
        simp only [triples, Finset.mem_filter, Finset.mem_product, rot, Equiv.coe_fn_symm_mk] at ht ⊢
        exact ⟨⟨ht.1.2.1, ht.1.2.2, ht.1.1⟩, ht.2.2.2, ht.2.1.symm, ht.2.2.1.symm⟩
      · intro ⟨a, b, c⟩ _; rfl
    rw [heq, hsum_deg1]
  have hE_nonneg : 0 ≤ E :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => he_nonneg x y
  have hsum_score : ∑ t ∈ triples, score t ≤ (triples.card : ℝ) * (6 * q * avg) := by
    have hexpand : ∑ t ∈ triples, score t =
        q * ((∑ t ∈ triples, e t.1 t.2.1) + (∑ t ∈ triples, e t.1 t.2.2) +
          (∑ t ∈ triples, e t.2.1 t.2.2)) +
        ((∑ t ∈ triples, ∑ x ∈ Q, e x t.1) + (∑ t ∈ triples, ∑ x ∈ Q, e x t.2.1) +
          (∑ t ∈ triples, ∑ x ∈ Q, e x t.2.2)) := by
      simp only [score, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand, hsum_e12, hsum_e13, hsum_e23, hsum_deg1, hsum_deg2, hsum_deg3, hcard_triples]
    have havg : q * (q - 1) * avg = E := by
      unfold avg E
      field_simp
    have hgoal :
        q * ((q - 2) * E + (q - 2) * E + (q - 2) * E) +
          ((q - 1) * (q - 2) * E + (q - 1) * (q - 2) * E + (q - 1) * (q - 2) * E) ≤
        q * (q - 1) * (q - 2) * (6 * q * avg) := by
      have hrhs : q * (q - 1) * (q - 2) * (6 * q * avg) = 6 * q * (q - 2) * E := by
        calc
          q * (q - 1) * (q - 2) * (6 * q * avg) = 6 * q * (q - 2) * (q * (q - 1) * avg) := by ring
          _ = 6 * q * (q - 2) * E := by rw [havg]
      rw [hrhs]
      have hdiff : 6 * q * (q - 2) * E -
          (q * ((q - 2) * E + (q - 2) * E + (q - 2) * E) +
            ((q - 1) * (q - 2) * E + (q - 1) * (q - 2) * E + (q - 1) * (q - 2) * E)) =
          3 * (q - 2) * E := by ring
      nlinarith
    exact hgoal
  have hex : ∃ t ∈ triples, score t ≤ 6 * q * avg := by
    by_contra h
    push Not at h
    have hlt : (triples.card : ℝ) * (6 * q * avg) < ∑ t ∈ triples, score t := by
      calc
        (triples.card : ℝ) * (6 * q * avg) = ∑ _t ∈ triples, (6 * q * avg) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ t ∈ triples, score t := Finset.sum_lt_sum_of_nonempty htriples_ne h
    linarith
  obtain ⟨⟨p0, p1, pinf⟩, hmem, hsc⟩ := hex
  simp only [triples, Finset.mem_filter, Finset.mem_product] at hmem
  refine ⟨p0, hmem.1.1, p1, hmem.1.2.1, pinf, hmem.1.2.2, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_, ?_⟩
  · have hdeg_nn : 0 ≤ ∑ x ∈ Q, (e x p0 + e x p1 + e x pinf) :=
      Finset.sum_nonneg fun x _ => by linarith [he_nonneg x p0, he_nonneg x p1, he_nonneg x pinf]
    have h1 : q * (e p0 p1 + e p0 pinf + e p1 pinf) ≤ q * (6 * avg) := by
      have : score (p0, p1, pinf) ≤ 6 * q * avg := hsc
      simp only [score] at this
      linarith
    exact le_of_mul_le_mul_left h1 hq_pos
  · have hp_nn : 0 ≤ q * (e p0 p1 + e p0 pinf + e p1 pinf) :=
      mul_nonneg hq_pos.le (by linarith [he_nonneg p0 p1, he_nonneg p0 pinf, he_nonneg p1 pinf])
    simp only [score] at hsc
    linarith

lemma markov_half_subset {α : Type*} [DecidableEq α]
    (U : Finset α) (w : α → ℝ) (hw : ∀ x ∈ U, 0 ≤ w x)
    (B : ℝ) (hB : 0 ≤ B) (hsum : ∑ x ∈ U, w x ≤ B) :
    let U' := U.filter (fun x => (U.card : ℝ) * w x ≤ 2 * B)
    U.card ≤ 2 * U'.card := by
  intro U'
  by_cases hU0 : U.card = 0
  · omega
  let bad := U.filter (fun x => ¬ ((U.card : ℝ) * w x ≤ 2 * B))
  have hpart : U'.card + bad.card = U.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      show U' ∪ bad = U by ext x; simp only [U', bad, Finset.mem_union, Finset.mem_filter]; tauto]
  by_cases hbad0 : bad.card = 0
  · omega
  have hlt : (bad.card : ℝ) * (2 * B) < (U.card : ℝ) * ∑ x ∈ bad, w x := by
    rw [Finset.mul_sum]
    calc
      (bad.card : ℝ) * (2 * B) = ∑ _x ∈ bad, (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ x ∈ bad, (U.card : ℝ) * w x := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)) ?_
          intro x hx
          exact lt_of_not_ge (Finset.mem_filter.mp hx).2
  have hsub : ∑ x ∈ bad, w x ≤ ∑ x ∈ U, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hw x hx)
  have hbound : (bad.card : ℝ) * (2 * B) < (U.card : ℝ) * B := by
    have : (U.card : ℝ) * ∑ x ∈ bad, w x ≤ (U.card : ℝ) * B :=
      mul_le_mul_of_nonneg_left (hsub.trans hsum) (Nat.cast_nonneg _)
    linarith
  have hBpos : 0 < B := by
    by_contra hle
    push Not at hle
    have hBeq : B = 0 := le_antisymm hle hB
    rw [hBeq] at hbound
    linarith
  have hbad_lt : 2 * (bad.card : ℝ) < (U.card : ℝ) := by nlinarith
  have hbad_nat : 2 * bad.card < U.card := by exact_mod_cast hbad_lt
  omega

end AvoidanceAndSelection

end Ms19SmallPointsProof
