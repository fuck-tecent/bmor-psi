import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Marking

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

def jumpWeight (b : ℝ → ℝ≥0∞) (x : ℝ) := ENNReal.ofReal x⁻¹ * b x

theorem jumpWeight_measurable {b : ℝ → ℝ≥0∞} (hb : Measurable b) :
    Measurable (jumpWeight b) := (ENNReal.measurable_ofReal.comp measurable_inv).mul hb

theorem jumpWeight_nonpos {x : ℝ} (hx : x ≤ 0) (b : ℝ → ℝ≥0∞) :
    jumpWeight b x = 0 := by
  simp [jumpWeight, ENNReal.ofReal_eq_zero.mpr (inv_nonpos.mpr hx)]

def rawFiber {ι : Type*} [Fintype ι] (w : ℝ → ℝ≥0∞) (R : ℝ) :=
  ∫⁻ x : ι → ℝ, (∏ i, w (x i)) * w (R - ∑ i, x i)

theorem divided_jumps {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (b : ℝ → ℝ≥0∞) (F : (Fin n → ℝ) → ℝ≥0∞) :
    divided (fun y ↦ (∏ i, b (y i)) * F y) x =
      ((n.factorial : ℝ≥0∞)⁻¹) * ((∏ i, jumpWeight b (x i)) * F x) := by
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have he : 1 / ((n.factorial : ℝ) * ∏ i, x i) =
      (n.factorial : ℝ)⁻¹ * ∏ i, (x i)⁻¹ := by simp [one_div, mul_comm]
  simp only [divided, he, ENNReal.ofReal_mul (inv_nonneg.mpr hfac.le),
    ENNReal.ofReal_inv_of_pos hfac, ENNReal.ofReal_natCast,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ inv_nonneg.mpr (hx i).le),
    jumpWeight, Finset.prod_mul_distrib]
  ac_rfl

theorem prod_jumps_outside {k : ℕ} {R : ℝ} {u : Fin k → ℝ}
    (hu : u ∉ simplex k R) (b : ℝ → ℝ≥0∞) :
    (∏ i, jumpWeight b (coord R u i)) = 0 := by
  have hb : ¬∀ i, 0 < coord R u i := by
    intro h
    apply hu
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa only [coord, Fin.snoc_castSucc] using h i.castSucc
    · simpa only [coord, Fin.snoc_last, sub_pos] using h (Fin.last k)
  obtain ⟨i, hi⟩ := not_forall.mp hb
  exact Finset.prod_eq_zero (Finset.mem_univ _) (jumpWeight_nonpos (le_of_not_gt hi) _)

theorem rankMass_as_free {k : ℕ} (b : ℝ → ℝ≥0∞)
    (F : (Fin (k+1) → ℝ) → ℝ≥0∞) (R : ℝ) :
    rankMass R (fun y ↦ (∏ i, b (y i)) * F y) =
      ((k+1).factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ u : Fin k → ℝ, (∏ i, jumpWeight b (coord R u i)) * F (coord R u) := by
  rw [rankMass, slice, ← lintegral_indicator (simplex_measurable _ _),
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ simplex k R
  · rw [Set.indicator_of_mem hu]
    exact divided_jumps (coord_pos hu) _ _
  · simp only [Set.indicator_of_notMem hu, prod_jumps_outside hu, zero_mul, mul_zero]

theorem listTerm_rawFiber (k : ℕ) (b : ℝ → ℝ≥0∞) (R : ℝ) :
    listTerm k b R = ((k+1).factorial : ℝ≥0∞)⁻¹ *
      rawFiber (ι := Fin k) (jumpWeight b) R := by
  have h := rankMass_as_free (k := k) b (fun _ ↦ 1) R
  simpa only [listTerm, rawFiber, mul_one, Fin.prod_univ_castSucc, coord,
    Fin.snoc_castSucc, Fin.snoc_last] using h

theorem rawFiber_measurable {ι : Type*} [Fintype ι] {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    Measurable (rawFiber (ι := ι) w) := by
  have hm : Measurable (fun p : ℝ × (ι → ℝ) ↦
      (∏ i, w (p.2 i)) * w (p.1 - ∑ i, p.2 i)) := by fun_prop
  exact hm.lintegral_prod_right'

theorem rawFiber_density (k : ℕ) {w H : ℝ → ℝ≥0∞} (hw : Measurable w) (hH : Measurable H) :
    (∫⁻ t, rawFiber (ι := Fin k) w t * H t) =
      ∫⁻ u : Fin (k+1) → ℝ, (∏ i, w (u i)) * H (∑ i, u i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  have hinv (p : ℝ × (Fin k → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    change (0 : Fin (k+1)).insertNth (α := fun _ ↦ ℝ) p.1 p.2 = _
    exact Fin.insertNth_zero _ _
  let F := fun u : Fin (k+1) → ℝ ↦ (∏ i, w (u i)) * H (∑ i, u i)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hinner (t : ℝ) : rawFiber (ι := Fin k) w t * H t =
      ∫⁻ u : Fin k → ℝ, ((∏ i, w (u i)) * w (t - ∑ i, u i)) * H t :=
    (lintegral_mul_const _ (by fun_prop : Measurable (fun u : Fin k → ℝ ↦
      (∏ i, w (u i)) * w (t - ∑ i, u i)))).symm
  calc
    _ = ∫⁻ t, ∫⁻ u : Fin k → ℝ, ((∏ i, w (u i)) * w (t - ∑ i, u i)) * H t := by
      simp only [hinner]
    _ = ∫⁻ u : Fin k → ℝ, ∫⁻ t, ((∏ i, w (u i)) * w (t - ∑ i, u i)) * H t := by
      rw [lintegral_lintegral_swap (f := fun t (u : Fin k → ℝ) ↦
        ((∏ i, w (u i)) * w (t - ∑ i, u i)) * H t) (by fun_prop)]
    _ = ∫⁻ u : Fin k → ℝ, ∫⁻ a, F (Fin.cons a u) := by
      apply lintegral_congr
      intro u
      let s := ∑ i, u i
      let G := fun t : ℝ ↦ ((∏ i, w (u i)) * w (t - s)) * H t
      have hG : Measurable G := by dsimp [G]; fun_prop
      have hp := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) G s
      change (∫⁻ t, G t) = _
      rw [← hp]
      apply lintegral_congr
      intro a
      simp [G, s, F, Fin.prod_univ_succ, Fin.sum_cons, mul_comm]
    _ = ∫⁻ p : ℝ × (Fin k → ℝ), F (e.symm p) := by
      rw [show (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume from rfl,
        lintegral_prod_symm (fun p : ℝ × (Fin k → ℝ) ↦ F (e.symm p))
          (hF.comp e.symm.measurable).aemeasurable]
      simp only [hinv]
    _ = _ := (he.symm e).lintegral_comp hF

end AquilaSpline

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace AquilaSpline

def sfMeasures (X : Type*) [MeasurableSpace X] : AddSubmonoid (Measure X) := by
  refine { carrier := {μ | SFinite μ}, zero_mem' := ?_, add_mem' := ?_ }
  · intro μ ν hμ hν
    change SFinite (μ+ν)
    have : SFinite μ := hμ
    have : SFinite ν := hν
    infer_instance
  · change SFinite (0 : Measure X)
    infer_instance

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]

instance (μ : sfMeasures X) : SFinite (μ : Measure X) := μ.property

instance : CommSemiring (sfMeasures X) where
  __ := (inferInstance : AddCommMonoid (sfMeasures X))
  one := ⟨Measure.dirac 0, inferInstanceAs (SFinite (Measure.dirac (0 : X)))⟩
  mul μ ν := ⟨Measure.conv μ.val ν.val, inferInstanceAs (SFinite (μ.val ∗ ν.val))⟩
  mul_assoc μ ν κ := Subtype.ext (Measure.conv_assoc μ.val ν.val κ.val)
  one_mul μ := Subtype.ext (Measure.dirac_zero_conv μ.val)
  mul_one μ := Subtype.ext (Measure.conv_dirac_zero μ.val)
  zero_mul μ := Subtype.ext (Measure.zero_conv μ.val)
  mul_zero μ := Subtype.ext (Measure.conv_zero μ.val)
  left_distrib μ ν κ := Subtype.ext (Measure.conv_add μ.val ν.val κ.val)
  right_distrib μ ν κ := Subtype.ext (Measure.add_conv μ.val ν.val κ.val)
  mul_comm μ ν := Subtype.ext (Measure.conv_comm μ.val ν.val)

def invFactorial (n : ℕ) : ℝ≥0∞ := (n.factorial : ℝ≥0∞)⁻¹

def convExp (μ : sfMeasures X) : sfMeasures X :=
  ⟨Measure.sum (fun n : ℕ ↦ invFactorial n • (↑(μ ^ n) : Measure X)),
    inferInstanceAs (SFinite (Measure.sum (fun n : ℕ ↦
      invFactorial n • (↑(μ^n) : Measure X))))⟩

theorem factorial_choose_cancel {n m : ℕ} (h : m ≤ n) :
    invFactorial n * (n.choose m : ℝ≥0∞) = invFactorial m * invFactorial (n-m) := by
  have hn : n.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hm : m.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hd : (n-m).factorial ≠ 0 := Nat.factorial_ne_zero _
  have ha : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n-m).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hr : ((n.factorial : ℝ)⁻¹ * (n.choose m : ℝ)) =
      (m.factorial : ℝ)⁻¹ * ((n-m).factorial : ℝ)⁻¹ := by
    field_simp
    linarith
  have hb := congrArg ENNReal.ofReal hr
  have ho (k : ℕ) : 0 < (k.factorial : ℝ) := by positivity
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (ho n).le),
    ENNReal.ofReal_mul (inv_nonneg.mpr (ho m).le), ENNReal.ofReal_inv_of_pos (ho n),
    ENNReal.ofReal_inv_of_pos (ho m), ENNReal.ofReal_inv_of_pos (ho (n-m))] at hb
  simpa only [invFactorial, ENNReal.ofReal_natCast] using hb

theorem sum_diagonals (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' n, ∑ m ∈ range (n+1), H m (n-m)) = ∑' p : ℕ × ℕ, H p.1 p.2 := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← e.tsum_eq (fun p : ℕ × ℕ ↦ H p.1 p.2), tsum_sigma']
  apply tsum_congr
  intro n
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ H, tsum_fintype]
  exact (Finset.sum_finset_coe _ _).symm

theorem convExp_add (μ ν : sfMeasures X) : convExp (μ+ν) = convExp μ * convExp ν := by
  let A := fun n : ℕ ↦ (↑(μ^n) : Measure X)
  let B := fun n : ℕ ↦ (↑(ν^n) : Measure X)
  have hR : (↑(convExp μ * convExp ν) : Measure X) = Measure.sum
      (fun p : ℕ × ℕ ↦ (invFactorial p.1 * invFactorial p.2) •
        (A p.1 ∗ B p.2)) := by
    change Measure.conv (Measure.sum _) (Measure.sum _) = _
    rw [Measure.conv, Measure.prod_sum, Measure.map_sum measurable_add.aemeasurable]
    congr 1
    funext p
    change Measure.conv (invFactorial p.1 • A p.1) (invFactorial p.2 • B p.2) = _
    rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul]
  apply Subtype.ext
  rw [hR]
  ext s hs
  rw [Measure.sum_apply _ hs]
  change (Measure.sum (fun n : ℕ ↦ invFactorial n • (↑((μ+ν)^n) : Measure X))) s = _
  rw [Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]
  rw [← sum_diagonals (fun i j ↦ (invFactorial i * invFactorial j) * (A i ∗ B j) s)]
  apply tsum_congr
  intro n
  rw [add_pow]
  have hsum (F : ℕ → sfMeasures X) : (↑(∑ m ∈ range (n+1), F m) : Measure X) =
      ∑ m ∈ range (n+1), (↑(F m) : Measure X) :=
    map_sum (sfMeasures X).subtype F _
  rw [hsum, sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
  rw [← nsmul_eq_mul']
  change invFactorial n * ((n.choose m) • (A m ∗ B (n-m))) s = _
  simp only [smul_apply, nsmul_eq_mul]
  rw [← mul_assoc, factorial_choose_cancel hm']

end AquilaSpline

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

theorem rank_mark_last {k : ℕ} (R : ℝ) {F : (Fin (k+1) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hs : symmetric F) :
    ENNReal.ofReal R * rankMass R F = ((k+1 : ℕ) : ℝ≥0∞) *
      rankMass R (fun x ↦ ENNReal.ofReal (x (Fin.last k)) * F x) := by
  cases k with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, one_mul, rankMass, slice]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro u
    simp only [divided, coord, Fin.snoc_last, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    ac_rfl
  | succ k =>
    rw [rankMass, slice_sum_mark _ (divided_measurable hF) (divided_symmetric hs),
      slice_mark _ (divided_measurable hF) (divided_symmetric hs) 0]
    congr 1
    change slice R _ = slice R _
    congr 1
    funext x
    dsimp only [divided]
    ac_rfl

theorem jumpWeight_mul_self {b : ℝ → ℝ≥0∞} (hb : ∀ x ≤ 0, b x = 0) (x : ℝ) :
    jumpWeight b x * ENNReal.ofReal x = b x := by
  by_cases hx : 0 < x
  · rw [jumpWeight, mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
      inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]
  · simp only [jumpWeight, hb x (le_of_not_gt hx), mul_zero, zero_mul]

theorem invFactorial_succ (k : ℕ) :
    (↑(k+1) : ℝ≥0∞) * invFactorial (k+1) = invFactorial k := by
  have h := factorial_choose_cancel (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega] at h
  rw [mul_comm]
  simpa only [invFactorial, Nat.factorial_one, Nat.cast_one, inv_one, mul_one] using h

theorem rankMass_mark_free {k : ℕ} (R : ℝ) {b : ℝ → ℝ≥0∞}
    (hb : Measurable b) (hb₀ : ∀ x ≤ 0, b x = 0)
    {F : (Fin (k+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) (hs : symmetric F) :
    ENNReal.ofReal R * rankMass R (fun y ↦ (∏ i, b (y i)) * F y) =
      invFactorial k * ∫⁻ u : Fin k → ℝ, (∏ i, jumpWeight b (u i)) *
        (b (R-∑ i, u i) * F (coord R u)) := by
  let G (y : Fin (k+1) → ℝ) := (∏ i, b (y i)) * F y
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hsym : symmetric G := by
    intro e x
    dsimp only [G, Function.comp_apply]
    rw [hs e x, Equiv.prod_comp e (fun i ↦ b (x i))]
  change ENNReal.ofReal R * rankMass R G = _
  rw [rank_mark_last R hG hsym]
  have hfun : (fun x ↦ ENNReal.ofReal (x (Fin.last k)) * G x) =
      (fun x ↦ (∏ i, b (x i)) * (ENNReal.ofReal (x (Fin.last k)) * F x)) := by
    funext x
    dsimp only [G]
    ac_rfl
  rw [hfun, rankMass_as_free]
  change _ * (invFactorial (k+1) * _) = _
  rw [← mul_assoc, invFactorial_succ]
  congr 1
  apply lintegral_congr
  intro u
  rw [Fin.prod_univ_castSucc]
  simp only [coord, Fin.snoc_castSucc, Fin.snoc_last]
  rw [mul_assoc, ← mul_assoc (jumpWeight b _) (ENNReal.ofReal _), jumpWeight_mul_self hb₀]

end AquilaSpline

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
variable {C : Type*} [Fintype C]

def jumpMeasure (w : ℝ → ℝ≥0∞) (θ : ℝ → X) : sfMeasures X :=
  ⟨(volume.withDensity w).map θ, inferInstanceAs (SFinite ((volume.withDensity w).map θ))⟩

def coloredMeasure (w : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) : sfMeasures X :=
  ∑ c, jumpMeasure (w c) (θ c)

omit [AddCommMonoid X] [MeasurableAdd₂ X] in
theorem coloredMeasure_lintegral (w : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (hw : ∀ c, Measurable (w c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z, H z ∂(coloredMeasure w θ).val) = ∑ c, ∫⁻ x, w c x * H (θ c x) := by
  have he : (coloredMeasure w θ).val = ∑ c, (jumpMeasure (w c) (θ c)).val :=
    map_sum (sfMeasures X).subtype _ _
  rw [he, lintegral_finsetSum_measure]
  apply sum_congr rfl
  intro c _
  rw [jumpMeasure, lintegral_map hH (hθ c)]
  exact lintegral_withDensity_eq_lintegral_mul volume (hw c)
    (g := fun a ↦ H (θ c a)) (hH.comp (hθ c))

theorem lintegral_fin_cons {k : ℕ} {F : (Fin (k+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u) = ∫⁻ a, ∫⁻ v, F (Fin.cons a v) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  have hinv (p : ℝ × (Fin k → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    change (0 : Fin (k+1)).insertNth (α := fun _ ↦ ℝ) p.1 p.2 = _
    exact Fin.insertNth_zero _ _
  calc
    _ = ∫⁻ p : ℝ × (Fin k → ℝ), F (e.symm p) := ((he.symm e).lintegral_comp hF).symm
    _ = _ := by
      rw [show (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume from rfl,
        lintegral_prod (fun p : ℝ × (Fin k → ℝ) ↦ F (e.symm p))
          (hF.comp e.symm.measurable).aemeasurable]
      simp only [hinv]

def freeWord {k : ℕ} (w : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (χ : Fin k → C) (H : X → ℝ≥0∞) :=
  ∫⁻ u : Fin k → ℝ, (∏ i, w (χ i) (u i)) * H (∑ i, θ (χ i) (u i))

omit [Fintype C] in
theorem freeWord_cons {k : ℕ} {w : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X} {H : X → ℝ≥0∞}
    (hw : ∀ c, Measurable (w c)) (hθ : ∀ c, Measurable (θ c)) (hH : Measurable H)
    (c : C) (χ : Fin k → C) :
    freeWord w θ (Fin.cons c χ) H =
      ∫⁻ a, w c a * freeWord w θ χ (fun z ↦ H (θ c a + z)) := by
  rw [freeWord, lintegral_fin_cons (by fun_prop)]
  apply lintegral_congr
  intro a
  rw [freeWord, ← lintegral_const_mul _ (by fun_prop : Measurable (fun u : Fin k → ℝ ↦
    (∏ i, w (χ i) (u i)) * H (θ c a + ∑ i, θ (χ i) (u i))))]
  apply lintegral_congr
  intro u
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

omit [Fintype C] in
theorem freeWord_shift_measurable {k : ℕ} {w : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X} {H : X → ℝ≥0∞}
    (hw : ∀ c, Measurable (w c)) (hθ : ∀ c, Measurable (θ c)) (hH : Measurable H)
    (c : C) (χ : Fin k → C) :
    Measurable (fun a ↦ w c a * freeWord w θ χ (fun z ↦ H (θ c a + z))) := by
  apply (hw c).mul
  have h : Measurable (fun p : ℝ × (Fin k → ℝ) ↦
      (∏ i, w (χ i) (p.2 i)) * H (θ c p.1 + ∑ i, θ (χ i) (p.2 i))) := by fun_prop
  exact h.lintegral_prod_right'

theorem coloredMeasure_power (n : ℕ) {w : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hw : ∀ c, Measurable (w c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z, H z ∂(↑(coloredMeasure w θ ^ n) : Measure X)) =
      ∑ χ : Fin n → C, freeWord w θ χ H := by
  classical
  induction n generalizing H with
  | zero =>
    have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    rw [pow_zero]
    change ∫⁻ z, H z ∂Measure.dirac 0 = _
    simp [lintegral_dirac' _ hH, freeWord, hv]
  | succ n ih =>
    let μ := coloredMeasure w θ
    have hG : Measurable (fun z : X ↦ ∫⁻ y, H (z+y) ∂(↑(μ^n) : Measure X)) := by
      have hr : Measurable (fun p : X × X ↦ H (p.1 + p.2)) := by fun_prop
      exact hr.lintegral_prod_right'
    rw [pow_succ']
    change (∫⁻ z, H z ∂μ.val ∗ (↑(μ^n) : Measure X)) = _
    rw [Measure.lintegral_conv hH, coloredMeasure_lintegral w θ hw hθ hG]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ C)).sum_comp (fun χ ↦ freeWord w θ χ H),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    calc
      _ = ∫⁻ a, ∑ χ : Fin n → C, w c a * freeWord w θ χ (fun z ↦ H (θ c a + z)) := by
        apply lintegral_congr
        intro a
        rw [ih (H := fun z ↦ H (θ c a + z)) (hH.comp (measurable_const.add measurable_id)),
          Finset.mul_sum]
      _ = _ := by
        rw [lintegral_finsetSum _ (fun χ _ ↦ freeWord_shift_measurable hw hθ hH c χ)]
        apply Finset.sum_congr rfl
        intro χ _
        exact (freeWord_cons hw hθ hH c χ).symm

end AquilaSpline

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
variable {C : Type*} [Fintype C] [DecidableEq C]

def wordValue {n : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (H : X → ℝ≥0∞)
    (χ : Fin n → C) (x : Fin n → ℝ) :=
  (∏ i, b (χ i) (x i)) * H (∑ i, θ (χ i) (x i))

def wordCount {n : ℕ} (c : C) (χ : Fin n → C) :=
  ∑ i, if χ i = c then 1 else (0 : ℕ)

def wordShare {n : ℕ} (c : C) (χ : Fin n → C) (i : Fin n) : ℝ≥0∞ :=
  if χ i = c then (wordCount c χ : ℝ≥0∞)⁻¹ else 0

omit [Fintype C] in
theorem wordShare_sum {n : ℕ} (c : C) (χ : Fin n → C) :
    (∑ i, wordShare c χ i) = if wordCount c χ = 0 then 0 else 1 := by
  have hi (i : Fin n) : wordShare c χ i =
      ((if χ i = c then 1 else (0 : ℕ) : ℕ) : ℝ≥0∞) *
        (wordCount c χ : ℝ≥0∞)⁻¹ := by
    by_cases h : χ i = c <;> simp only [wordShare, h, ite_true, ite_false, Nat.cast_zero,
      Nat.cast_one, zero_mul, one_mul]
  simp only [hi, ← Finset.sum_mul, ← Nat.cast_sum]
  change (wordCount c χ : ℝ≥0∞) * (wordCount c χ : ℝ≥0∞)⁻¹ = _
  by_cases h : wordCount c χ = 0
  · simp [h]
  · rw [ite_eq_right h, ENNReal.mul_inv_cancel (by exact_mod_cast h) (by finiteness)]

omit [Fintype C] in
theorem wordCount_comp {n : ℕ} (e : Equiv.Perm (Fin n)) (c : C) (χ : Fin n → C) :
    wordCount c (χ ∘ e) = wordCount c χ :=
  Equiv.sum_comp e fun i ↦ if χ i = c then 1 else (0 : ℕ)

omit [Fintype C] [DecidableEq C] [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem wordValue_comp {n : ℕ} (e : Equiv.Perm (Fin n)) (b : C → ℝ → ℝ≥0∞)
    (θ : C → ℝ → X) (H : X → ℝ≥0∞) (χ : Fin n → C) (x : Fin n → ℝ) :
    wordValue b θ H χ (x ∘ e) = wordValue b θ H (χ ∘ e.symm) x := by
  have hp := Equiv.prod_comp e (fun j ↦ b (χ (e.symm j)) (x j))
  have hs := Equiv.sum_comp e (fun j ↦ θ (χ (e.symm j)) (x j))
  simp only [Equiv.symm_apply_apply] at hp hs
  simp only [wordValue, Function.comp_apply, hp, hs]

omit [Fintype C] [DecidableEq C] in
theorem wordValue_measurable {n : ℕ} {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ c, Measurable (b c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (χ : Fin n → C) : Measurable (wordValue b θ H χ) := by
  unfold wordValue
  fun_prop

def markedWord {n : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (H : X → ℝ≥0∞)
    (c : C) (i : Fin n) (x : Fin n → ℝ) :=
  ∑ χ : Fin n → C, wordShare c χ i * wordValue b θ H χ x

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem markedWord_equivariant {n : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (H : X → ℝ≥0∞) (c : C) : equivariant (markedWord (n := n) b θ H c) := by
  intro e i x
  let d : (Fin n → C) ≃ (Fin n → C) := Equiv.arrowCongr e (Equiv.refl C)
  let G (χ : Fin n → C) := wordShare c χ (e i) * wordValue b θ H χ x
  change _ = ∑ χ, G χ
  rw [← d.sum_comp G]
  unfold markedWord
  apply Finset.sum_congr rfl
  intro χ _
  change wordShare c χ i * wordValue b θ H χ (x ∘ e) =
    wordShare c (χ ∘ e.symm) (e i) * wordValue b θ H (χ ∘ e.symm) x
  simp only [wordValue_comp, wordShare, wordCount_comp, Function.comp_apply, Equiv.symm_apply_apply]

theorem markedWord_measurable {n : ℕ} {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ c, Measurable (b c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (c : C) (i : Fin n) : Measurable (markedWord b θ H c i) :=
  Finset.measurable_sum _ (fun χ _ ↦ measurable_const.mul (wordValue_measurable hb hθ hH χ))

def withColor {n : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (H : X → ℝ≥0∞)
    (c : C) (x : Fin n → ℝ) :=
  ∑ χ : Fin n → C, if wordCount c χ = 0 then 0 else wordValue b θ H χ x

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem word_mark_total {n : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (H : X → ℝ≥0∞) (c : C) (x : Fin n → ℝ) :
    (∑ i, markedWord b θ H c i x) = withColor b θ H c x := by
  simp only [markedWord, withColor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← Finset.sum_mul, wordShare_sum]
  split <;> simp

theorem rank_mark_family {k : ℕ} (R : ℝ) {G : Fin (k+1) → (Fin (k+1) → ℝ) → ℝ≥0∞}
    (hG : ∀ i, Measurable (G i)) (hs : equivariant G) :
    rankMass R (fun x ↦ ∑ i, G i x) =
      (↑(k+1) : ℝ≥0∞) * rankMass R (G (Fin.last k)) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [rank_mark_sum _ hG hs]
    congr 1
    exact pivot_slice _ (fun i ↦ divided_measurable (hG i)) (divided_equivariant hs) 0

theorem rank_withColor {k : ℕ} (R : ℝ) {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ c, Measurable (b c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (c : C) :
    rankMass (k := k) R (withColor b θ H c) =
      (↑(k+1) : ℝ≥0∞) * rankMass R (markedWord b θ H c (Fin.last k)) := by
  have h := rank_mark_family R (markedWord_measurable hb hθ hH c)
    (markedWord_equivariant (n := k+1) b θ H c)
  simpa only [word_mark_total] using h

end AquilaSpline

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
variable {C : Type*} [Fintype C] [DecidableEq C]

instance productMeasurableAdd {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    [Add V] [Add W] [MeasurableAdd₂ V] [MeasurableAdd₂ W] : MeasurableAdd₂ (V × W) where
  measurable_add := ((measurable_fst.comp measurable_fst).add
    (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))

def pivotTag (c : C) (θ : C → ℝ → X) (d : C) (t : ℝ) : (X × ℝ) × ℕ :=
  ((θ d t,t), if d = c then 1 else 0)

def pivotTest (R : ℝ) (c : C) (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (H : X → ℝ≥0∞) (z : (X × ℝ) × ℕ) :=
  (↑(z.2+1) : ℝ≥0∞)⁻¹ * (jumpWeight (b c) (R-z.1.2) * H (z.1.1 + θ c (R-z.1.2)))

omit [Fintype C] [AddCommMonoid X] [MeasurableAdd₂ X] in
theorem pivotTag_measurable {θ : C → ℝ → X} (hθ : ∀ c, Measurable (θ c)) (c d : C) :
    Measurable (pivotTag c θ d) := by
  unfold pivotTag
  fun_prop

omit [Fintype C] [DecidableEq C] in
theorem pivotTest_measurable (R : ℝ) {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ c, Measurable (b c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (c : C) : Measurable (pivotTest R c b θ H) := by
  have hj := jumpWeight_measurable (hb c)
  unfold pivotTest
  fun_prop

omit [Fintype C] [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem pivotTag_sum {k : ℕ} (c : C) (θ : C → ℝ → X) (χ : Fin k → C)
    (u : Fin k → ℝ) :
    (∑ i, pivotTag c θ (χ i) (u i)) = ((∑ i, θ (χ i) (u i), ∑ i, u i), wordCount c χ) := by
  apply Prod.ext
  · apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, pivotTag]
  · simp [Prod.snd_sum, pivotTag, wordCount]

omit [Fintype C] in
theorem wordCount_snoc {k : ℕ} (c d : C) (χ : Fin k → C) :
    wordCount c (Fin.snoc χ d) = wordCount c χ + if d = c then 1 else 0 := by
  rw [wordCount, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, wordCount]

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem markedWord_last {k : ℕ} (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) (H : X → ℝ≥0∞)
    (c : C) (x : Fin (k+1) → ℝ) :
    markedWord b θ H c (Fin.last k) x = ∑ χ : Fin k → C,
      (↑(wordCount c χ + 1) : ℝ≥0∞)⁻¹ * wordValue b θ H (Fin.snoc χ c) x := by
  classical
  rw [markedWord, ← (Fin.snocEquiv (fun _ : Fin (k+1) ↦ C)).sum_comp
    (fun χ ↦ wordShare c χ (Fin.last k) * wordValue b θ H χ x), Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [Fin.snocEquiv_apply, wordShare, Fin.snoc_last, wordCount_snoc]
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

omit [Fintype C] [DecidableEq C] [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem rankMass_word {k : ℕ} (R : ℝ) (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (H : X → ℝ≥0∞) (χ : Fin (k+1) → C) :
    rankMass R (wordValue b θ H χ) = invFactorial (k+1) * ∫⁻ u : Fin k → ℝ,
      (∏ i, jumpWeight (b (χ i)) (coord R u i)) * H (∑ i, θ (χ i) (coord R u i)) := by
  have h := rankMass_as_free (k := k) (fun _ ↦ (1 : ℝ≥0∞)) (wordValue b θ H χ) R
  simp only [Finset.prod_const_one, one_mul] at h
  rw [h]
  congr 1
  apply lintegral_congr
  intro u
  simp only [wordValue, jumpWeight, mul_one, Finset.prod_mul_distrib, mul_assoc]

omit [Fintype C] [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem rankMass_mark_word {k : ℕ} (R : ℝ) (c : C) (b : C → ℝ → ℝ≥0∞)
    (θ : C → ℝ → X) (H : X → ℝ≥0∞) (χ : Fin k → C) :
    (↑(k+1) : ℝ≥0∞) * rankMass R (fun x ↦
        (↑(wordCount c χ + 1) : ℝ≥0∞)⁻¹ * wordValue b θ H (Fin.snoc χ c) x) =
      invFactorial k * freeWord (fun d ↦ jumpWeight (b d)) (pivotTag c θ) χ
        (pivotTest R c b θ H) := by
  let t : ℝ≥0∞ := (↑(wordCount c χ + 1) : ℝ≥0∞)⁻¹
  have ht : t ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  change _ * rankMass R (fun x ↦ t * _) = _
  rw [rankMass_const_mul _ _ ht, rankMass_word]
  rw [mul_left_comm t, ← mul_assoc, invFactorial_succ]
  congr 1
  rw [freeWord, ← lintegral_const_mul' _ _ ht]
  apply lintegral_congr
  intro u
  rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, coord, pivotTest, pivotTag_sum, t]
  ac_rfl

theorem rankMass_finset {k : ℕ} {ι : Type*} (s : Finset ι) (R : ℝ)
    {G : ι → (Fin (k+1) → ℝ) → ℝ≥0∞} (hG : ∀ i ∈ s, Measurable (G i)) :
    rankMass R (fun x ↦ ∑ i ∈ s, G i x) = ∑ i ∈ s, rankMass R (G i) := by
  unfold rankMass slice
  simp only [divided, Finset.mul_sum]
  exact lintegral_finsetSum s fun i hi ↦ (divided_measurable (hG i hi)).comp (coord_measurable R)

theorem rank_withColor_power {k : ℕ} (R : ℝ) {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ c, Measurable (b c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (c : C) :
    rankMass (k := k) R (withColor b θ H c) = invFactorial k *
      ∫⁻ z, pivotTest R c b θ H z ∂(↑(coloredMeasure (fun d ↦ jumpWeight (b d))
        (pivotTag c θ) ^ k) : Measure ((X × ℝ) × ℕ)) := by
  rw [rank_withColor R hb hθ hH c]
  simp_rw [show markedWord b θ H c (Fin.last k) =
    (fun x ↦ ∑ χ : Fin k → C, (↑(wordCount c χ + 1) : ℝ≥0∞)⁻¹ *
      wordValue b θ H (Fin.snoc χ c) x) from funext (markedWord_last b θ H c)]
  rw [rankMass_finset Finset.univ R
    (G := fun χ x ↦ (↑(wordCount c χ + 1) : ℝ≥0∞)⁻¹ * wordValue b θ H (Fin.snoc χ c) x)
    (fun χ _ ↦ measurable_const.mul (wordValue_measurable hb hθ hH (Fin.snoc χ c))), Finset.mul_sum]
  simp only [rankMass_mark_word, ← Finset.mul_sum]
  rw [coloredMeasure_power _ (fun d ↦ jumpWeight_measurable (hb d))
    (pivotTag_measurable hθ c) (pivotTest_measurable _ hb hθ hH c)]

theorem withColor_convExp (R : ℝ) {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ c, Measurable (b c)) (hθ : ∀ c, Measurable (θ c)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (c : C) :
    (∑' k, rankMass (k := k) R (withColor b θ H c)) =
      ∫⁻ z, pivotTest R c b θ H z ∂(convExp (coloredMeasure (fun d ↦ jumpWeight (b d))
        (pivotTag c θ))).val := by
  simp only [rank_withColor_power R hb hθ hH c, convExp, lintegral_sum_measure,
    lintegral_smul_measure, smul_eq_mul]

end AquilaSpline

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AquilaSpline

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]

theorem convExp_lintegral (μ : sfMeasures X) (H : X → ℝ≥0∞) :
    (∫⁻ z, H z ∂(convExp μ).val) =
      ∑' n, invFactorial n * ∫⁻ z, H z ∂(↑(μ ^ n) : Measure X) := by
  simp only [convExp, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]

theorem jumpMeasure_power (n : ℕ) {w : ℝ → ℝ≥0∞} {θ : ℝ → X}
    (hw : Measurable w) (hθ : Measurable θ) {H : X → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z, H z ∂(↑(jumpMeasure w θ ^ n) : Measure X)) =
      ∫⁻ u : Fin n → ℝ, (∏ i, w (u i)) * H (∑ i, θ (u i)) := by
  have h := coloredMeasure_power n (C := Unit) (w := fun _ ↦ w) (θ := fun _ ↦ θ)
    (fun _ ↦ hw) (fun _ ↦ hθ) hH
  simpa [coloredMeasure, freeWord] using h

theorem layer_lintegral (k : ℕ) {b G : ℝ → ℝ≥0∞} (hb : Measurable b) (hG : Measurable G) :
    invFactorial (k+1) * (∫⁻ u : Fin (k+1) → ℝ,
      (∏ i, jumpWeight b (u i)) * G (∑ i, u i)) = ∫⁻ s, listTerm k b s * G s := by
  rw [← rawFiber_density k (jumpWeight_measurable hb) hG, ← lintegral_const_mul' _ _ (by
    unfold invFactorial
    exact ENNReal.inv_ne_top.mpr (by positivity))]
  apply lintegral_congr
  intro s
  rw [listTerm_rawFiber, mul_assoc]
  rfl

theorem invFactorial_step (n : ℕ) :
    invFactorial n * (↑(n+1) : ℝ≥0∞)⁻¹ = invFactorial (n+1) := by
  rw [← invFactorial_succ n, mul_right_comm]
  rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

theorem jumpExp_affine {b : ℝ → ℝ≥0∞} (hb : Measurable b) (L : ℝ →+ X)
    (hL : Measurable L) (v : X) {H : X → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z, H z ∂(convExp (jumpMeasure (jumpWeight b) (fun t ↦ L t + v))).val) =
      H 0 + ∑' k, ∫⁻ s, listTerm k b s * H (L s + (k+1) • v) := by
  rw [convExp_lintegral, tsum_eq_zero_add' (f := fun n ↦ invFactorial n * _) CompleteLattice.summable]
  have hz : (↑(1 : sfMeasures X) : Measure X) = Measure.dirac 0 := rfl
  simp only [pow_zero, hz, lintegral_dirac' _ hH, invFactorial, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul]
  congr 1
  apply tsum_congr
  intro k
  rw [jumpMeasure_power (k+1) (θ := fun t ↦ L t + v) (jumpWeight_measurable hb) (hL.add measurable_const) hH]
  simp only [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact layer_lintegral k (G := fun s ↦ H (L s + (k+1) • v)) hb (by fun_prop)

theorem jumpExp_pivot {b : ℝ → ℝ≥0∞} (hb : Measurable b) (R : ℝ) (K : ℕ → ℝ≥0∞) :
    (∫⁻ z : ℝ × ℕ, (↑(z.2+1) : ℝ≥0∞)⁻¹ * (jumpWeight b (R-z.1) * K (z.2+1))
      ∂(convExp (jumpMeasure (jumpWeight b) (fun t : ℝ ↦ (t, (1 : ℕ))))).val) =
      ∑' k, listTerm k b R * K (k+1) := by
  have hK : Measurable K := Measurable.of_discrete
  have hj := jumpWeight_measurable hb
  have hm : Measurable (fun z : ℝ × ℕ ↦ (↑(z.2+1) : ℝ≥0∞)⁻¹ *
      (jumpWeight b (R-z.1) * K (z.2+1))) := by fun_prop
  rw [convExp_lintegral]
  apply tsum_congr
  intro k
  rw [jumpMeasure_power k (θ := fun t : ℝ ↦ (t,(1 : ℕ))) hj (measurable_id.prodMk measurable_const) hm]
  let c : ℝ≥0∞ := (↑(k+1) : ℝ≥0∞)⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have he (u : Fin k → ℝ) : (∑ i, (u i, (1 : ℕ))) = (∑ i, u i, k) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  simp only [he]
  have ha : Measurable (fun u : Fin k → ℝ ↦ (∏ i, jumpWeight b (u i)) *
      jumpWeight b (R-∑ i, u i)) := by fun_prop
  have hi : (∫⁻ u : Fin k → ℝ, (∏ i, jumpWeight b (u i)) *
      (c * (jumpWeight b (R-∑ i, u i) * K (k+1)))) =
      c * (rawFiber (ι := Fin k) (jumpWeight b) R * K (k+1)) := by
    rw [rawFiber, ← lintegral_mul_const _ ha, ← lintegral_const_mul' _ _ hc]
    apply lintegral_congr
    intro u
    ac_rfl
  rw [hi, ← mul_assoc, show invFactorial k * c = invFactorial (k+1) from invFactorial_step _,
    listTerm_rawFiber, mul_assoc]
  rfl

end AquilaSpline

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AquilaSpline

variable {X Y : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
  [MeasurableSpace Y] [AddCommMonoid Y] [MeasurableAdd₂ Y]

def sfMap (L : X →+ Y) (hL : Measurable L) : sfMeasures X →+* sfMeasures Y where
  toFun μ := ⟨μ.val.map L, inferInstanceAs (SFinite (μ.val.map L))⟩
  map_zero' := Subtype.ext (Measure.map_zero L)
  map_add' μ ν := Subtype.ext (Measure.map_add μ.val ν.val hL)
  map_one' := Subtype.ext (by
    change (Measure.dirac 0).map L = Measure.dirac 0
    rw [Measure.map_dirac' hL, map_zero])
  map_mul' μ ν := Subtype.ext (Measure.map_conv_addMonoidHom L hL)

theorem sfMap_convExp (L : X →+ Y) (hL : Measurable L) (μ : sfMeasures X) :
    sfMap L hL (convExp μ) = convExp (sfMap L hL μ) := by
  apply Subtype.ext
  change (Measure.sum (fun n : ℕ ↦ invFactorial n • (↑(μ^n) : Measure X))).map L = _
  rw [Measure.map_sum hL.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ hL.aemeasurable]
  change _ • (↑(sfMap L hL (μ^n)) : Measure Y) = _
  rw [map_pow]

theorem sfMap_jumpMeasure (L : X →+ Y) (hL : Measurable L) (w : ℝ → ℝ≥0∞)
    {θ : ℝ → X} (hθ : Measurable θ) :
    sfMap L hL (jumpMeasure w θ) = jumpMeasure w (L ∘ θ) :=
  Subtype.ext (Measure.map_map hL hθ)

def zeroCountLift (X : Type*) [AddCommMonoid X] : (X × ℝ) →+ ((X × ℝ) × ℕ) :=
  (AddMonoidHom.id (X × ℝ)).prod 0

omit [MeasurableAdd₂ X] in
theorem zeroCountLift_measurable : Measurable (zeroCountLift X) :=
  measurable_id.prodMk measurable_const

def addCountLift (L : ℝ →+ X) (v : X) : (ℝ × ℕ) →+ ((X × ℝ) × ℕ) where
  toFun z := ((L z.1 + z.2 • v,z.1),z.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, map_add, add_nsmul]
    congr 2
    ac_rfl

theorem addCountLift_measurable (L : ℝ →+ X) (hL : Measurable L) (v : X) :
    Measurable (addCountLift L v) := by
  have h : Measurable ((· • v) : ℕ → X) := Measurable.of_discrete
  exact (((hL.comp measurable_fst).add (h.comp measurable_snd)).prodMk measurable_fst).prodMk
    measurable_snd

variable {C : Type*} [Fintype C] [DecidableEq C]

def otherMeasure (c : C) (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X) : sfMeasures (X × ℝ) :=
  ∑ d ∈ Finset.univ.erase c, jumpMeasure (jumpWeight (b d)) (fun t ↦ (θ d t,t))

theorem taggedMeasure_split {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X} (c : C)
    (hθ : ∀ d, Measurable (θ d)) (L : ℝ →+ X) (hL : Measurable L) (v : X)
    (hc : ∀ t, θ c t = L t + v) :
    coloredMeasure (fun d ↦ jumpWeight (b d)) (pivotTag c θ) =
      sfMap (zeroCountLift X) zeroCountLift_measurable (otherMeasure c b θ) +
      sfMap (addCountLift L v) (addCountLift_measurable L hL v)
        (jumpMeasure (jumpWeight (b c)) (fun t : ℝ ↦ (t,(1 : ℕ)))) := by
  unfold coloredMeasure otherMeasure
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c), map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
    rw [sfMap_jumpMeasure _ _ _ (θ := fun t ↦ (θ d t,t)) ((hθ d).prodMk measurable_id)]
    congr 1
    funext t
    simp [pivotTag, zeroCountLift, hdc]
  · rw [sfMap_jumpMeasure _ _ _ (θ := fun t : ℝ ↦ (t,(1 : ℕ))) (measurable_id.prodMk measurable_const)]
    congr 1
    funext t
    simp [pivotTag, addCountLift, hc]

omit [MeasurableSpace X] [MeasurableAdd₂ X] [Fintype C] [DecidableEq C] in
theorem pin_lift (R : ℝ) (c : C) (b : C → ℝ → ℝ≥0∞) (θ : C → ℝ → X)
    (H : X → ℝ≥0∞) (L : ℝ →+ X) (v : X) (hc : ∀ t, θ c t = L t + v)
    (z : X × ℝ) (p : ℝ × ℕ) :
    pivotTest R c b θ H (zeroCountLift X z + addCountLift L v p) =
      (↑(p.2+1) : ℝ≥0∞)⁻¹ * (jumpWeight (b c) ((R-z.2)-p.1) *
        H (z.1 + L (R-z.2) + (p.2+1) • v)) := by
  change (↑(0+p.2+1) : ℝ≥0∞)⁻¹ * (jumpWeight (b c) (R-(z.2+p.1)) *
      H (z.1 + (L p.1 + p.2 • v) + θ c (R-(z.2+p.1)))) = _
  rw [zero_add, show R-(z.2+p.1) = (R-z.2)-p.1 by ring, hc, succ_nsmul]
  have he : L p.1 + L (R-z.2-p.1) = L (R-z.2) := by rw [← map_add]; congr 1; ring
  rw [← he]
  congr 3
  ac_rfl

theorem withColor_block (R : ℝ) {b : C → ℝ → ℝ≥0∞} {θ : C → ℝ → X}
    (hb : ∀ d, Measurable (b d)) (hθ : ∀ d, Measurable (θ d)) {H : X → ℝ≥0∞}
    (hH : Measurable H) (c : C) (L : ℝ →+ X) (hL : Measurable L) (v : X)
    (hc : ∀ t, θ c t = L t + v) :
    (∑' k, rankMass (k := k) R (withColor b θ H c)) =
      ∫⁻ z : X × ℝ, ∑' n, listTerm n (b c) (R-z.2) *
        H (z.1 + L (R-z.2) + (n+1) • v) ∂(convExp (otherMeasure c b θ)).val := by
  let μ := convExp (otherMeasure c b θ)
  let ν := convExp (jumpMeasure (jumpWeight (b c)) (fun t : ℝ ↦ (t,(1 : ℕ))))
  let l := zeroCountLift X
  let m := addCountLift L v
  have hl : Measurable l := zeroCountLift_measurable
  have hm : Measurable m := addCountLift_measurable _ hL _
  have hP := pivotTest_measurable R hb hθ hH c
  rw [withColor_convExp R hb hθ hH c, taggedMeasure_split c hθ L hL v hc, convExp_add,
    ← sfMap_convExp, ← sfMap_convExp]
  change (∫⁻ y, pivotTest R c b θ H y ∂(μ.val.map l) ∗ (ν.val.map m)) = _
  rw [Measure.lintegral_conv hP]
  have hinner : Measurable (fun y ↦ ∫⁻ q, pivotTest R c b θ H (y+q) ∂ν.val.map m) :=
    (hP.comp measurable_add).lintegral_prod_right'
  rw [lintegral_map hinner hl]
  apply lintegral_congr
  intro z
  rw [lintegral_map (f := fun p ↦ pivotTest R c b θ H (l z + p))
    (hP.comp (measurable_const.add measurable_id)) hm]
  simp only [l,m,pin_lift R c b θ H L v hc]
  exact jumpExp_pivot (hb c) (R-z.2) (fun n ↦ H (z.1 + L (R-z.2) + n • v))

end AquilaSpline

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

def splitWeight (b d : ℝ → ℝ≥0∞) (i : Bool) := if i then d else b

def splitState (i : Bool) (t : ℝ) : (ℝ × ℕ) × ℕ :=
  if i then ((0,0),1) else ((t,1),0)

def splitLine : ℝ →+ (((ℝ × ℕ) × ℕ) × ℝ) where
  toFun t := (((t,0),0),t)
  map_zero' := by rfl
  map_add' _ _ := by simp

theorem binaryFiber (R : ℝ) {b d : ℝ → ℝ≥0∞} (hb : Measurable b) (hd : Measurable d)
    {H : ((ℝ × ℕ) × ℕ) → ℝ≥0∞} (hH : Measurable H) :
    (∑' k, rankMass (k := k) R (withColor (splitWeight b d) splitState H true)) =
      (∑' j, listTerm j d R * H ((0,0),j+1)) +
      ∑' i, ∫⁻ s, listTerm i b s *
        ∑' j, listTerm j d (R-s) * H ((s,i+1),j+1) := by
  let V : (ℝ × ℕ) × ℕ := ((0,0),1)
  let W : ((ℝ × ℕ) × ℕ) × ℝ := (((0,1),0),0)
  have hθ (e : Bool) : Measurable (splitState e) := by cases e <;> unfold splitState <;> fun_prop
  have hw (e : Bool) : Measurable (splitWeight b d e) := by cases e <;> simp only [splitWeight] <;> assumption
  have hV (t : ℝ) : splitState true t = (0 : ℝ →+ ((ℝ × ℕ) × ℕ)) t + V := by simp [splitState,V]
  rw [withColor_block R hw hθ hH true 0 measurable_const V hV]
  have he : otherMeasure true (splitWeight b d) splitState =
      jumpMeasure (jumpWeight b) (fun t ↦ splitLine t + W) := by
    rw [otherMeasure, show univ.erase true = ({false} : Finset Bool) by decide, Finset.sum_singleton]
    congr 1
    funext t
    simp [splitState, splitLine, W]
  rw [he]
  let G := fun z : ((ℝ × ℕ) × ℕ) × ℝ ↦ ∑' j, listTerm j d (R-z.2) * H (z.1 + (j+1) • V)
  have hG : Measurable G := by
    apply Measurable.tsum
    intro j
    exact ((listTerm_measurable j hd).comp (measurable_const.sub measurable_snd)).mul
      (hH.comp (measurable_fst.add measurable_const))
  have hL : Measurable splitLine := by
    change Measurable (fun t : ℝ ↦ (((t,(0 : ℕ)),(0 : ℕ)),t))
    fun_prop
  change (∫⁻ z, (∑' j, listTerm j d (R-z.2) * H (z.1 + 0 + (j+1) • V))
    ∂(convExp (jumpMeasure (jumpWeight b) (fun t ↦ splitLine t + W))).val) = _
  simp only [add_zero]
  rw [show (fun z : ((ℝ × ℕ) × ℕ) × ℝ ↦ ∑' j, listTerm j d (R-z.2) *
    H (z.1 + (j+1) • V)) = G from rfl, jumpExp_affine hb splitLine hL W hG]
  simp [G,V,W,splitLine,Prod.smul_mk]

end AquilaSpline

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

def maskEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun m := univ.filter (fun i ↦ m i = true)
  invFun J i := decide (i ∈ J)
  left_inv m := by
    funext i
    cases hi : m i <;> simp [hi]
  right_inv J := by
    ext i
    simp

def colorSum {ι : Type*} [Fintype ι] (χ : ι → Bool × Bool) (x : ι → ℝ)
    (c : Bool × Bool) : ℝ := ∑ i, if χ i = c then x i else 0

def colorSign (c : Bool × Bool) : ℝ :=
  (if c.1 = true then -1 else 1) * (if c.2 = true then -1 else 1)

theorem diff_mask {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (x : ι → ℝ) :
    diff f x = ∑ m : ι → Bool, (∏ i, if m i = true then (-1 : ℝ) else 1) *
      f (∑ i, if m i = true then x i else 0) := by
  classical
  let F := fun J : Finset ι ↦ (-1 : ℝ)^J.card * f (∑ i ∈ J, x i)
  calc
    diff f x = ∑ J, F J := by simp [diff, F, Finset.powerset_univ]
    _ = ∑ m, F ((maskEquiv ι) m) := ((maskEquiv ι).sum_comp F).symm
    _ = _ := by
      apply sum_congr rfl
      intro m _
      dsimp [F, maskEquiv]
      rw [← Finset.prod_filter, ← Finset.sum_filter, Finset.prod_const]

theorem diff_mul_colors {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ℝ → ℝ) (x : ι → ℝ) :
    diff f x * diff g x =
      ∑ χ : ι → Bool × Bool, (∏ i, colorSign (χ i)) *
        (f (colorSum χ x (true,true) + colorSum χ x (true,false)) *
         g (colorSum χ x (true,true) + colorSum χ x (false,true))) := by
  classical
  let F (m : ι → Bool) (h : ℝ → ℝ) :=
    (∏ i, if m i = true then (-1 : ℝ) else 1) * h (∑ i, if m i = true then x i else 0)
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Bool) (fun _ ↦ Bool)
  have he (χ : ι → Bool × Bool) :
      F (e χ).1 f * F (e χ).2 g = (∏ i, colorSign (χ i)) *
        (f (colorSum χ x (true,true) + colorSum χ x (true,false)) *
         g (colorSum χ x (true,true) + colorSum χ x (false,true))) := by
    have h₁ : (∑ i, if (χ i).1 = true then x i else 0) =
        colorSum χ x (true,true) + colorSum χ x (true,false) := by
      rw [colorSum, colorSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hx : χ i with ⟨a,b⟩
      cases a <;> cases b <;> simp
    have h₂ : (∑ i, if (χ i).2 = true then x i else 0) =
        colorSum χ x (true,true) + colorSum χ x (false,true) := by
      rw [colorSum, colorSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hx : χ i with ⟨a,b⟩
      cases a <;> cases b <;> simp
    dsimp only [F, e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
    simp only [colorSign, Finset.prod_mul_distrib, h₁, h₂]
    ring
  calc
    _ = (∑ m, F m f) * ∑ m, F m g := by rw [diff_mask f x, diff_mask g x]
    _ = ∑ p : (ι → Bool) × (ι → Bool), F p.1 f * F p.2 g := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ χ : ι → Bool × Bool, F (e χ).1 f * F (e χ).2 g :=
      (e.sum_comp fun p ↦ F p.1 f * F p.2 g).symm
    _ = _ := Finset.sum_congr rfl fun χ _ ↦ he χ

end AquilaSpline
