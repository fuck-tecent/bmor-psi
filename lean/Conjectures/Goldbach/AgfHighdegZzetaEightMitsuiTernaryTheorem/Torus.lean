import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Boxes

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Torus (Apache-2.0). -/

/- Additive characters on the integral lattice. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem wave_add (t : Fr K) (x y : 𝓞 K) :
    wave t (x + y) = wave t x * wave t y := by
  rw [wave, map_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

theorem wave_add_left (t u : Fr K) (x : 𝓞 K) :
    wave (t + u) x = wave t x * wave u x := by
  rw [wave, AddMonoidHom.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

theorem wave_zero (t : Fr K) : wave t 0 = 1 := by simp [wave]

theorem wave_zero_left (x : 𝓞 K) : wave 0 x = 1 := by simp [wave]

theorem wave_neg (t : Fr K) (x : 𝓞 K) : wave t (-x) = star (wave t x) := by
  rw [wave, map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

theorem wave_neg_left (t : Fr K) (x : 𝓞 K) : wave (-t) x = star (wave t x) := by
  rw [wave, AddMonoidHom.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

theorem wave_sub (t : Fr K) (x y : 𝓞 K) :
    wave t (x - y) = wave t x * star (wave t y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

theorem wave_sub_left (t u : Fr K) (x : 𝓞 K) :
    wave (t - u) x = wave t x * star (wave u x) := by
  rw [sub_eq_add_neg, wave_add_left, wave_neg_left]

theorem wave_nsmul (t : Fr K) (n : ℕ) (x : 𝓞 K) :
    wave t (n • x) = wave t x ^ n := by
  simp only [wave, map_nsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem wave_nsmul_left (n : ℕ) (t : Fr K) (x : 𝓞 K) :
    wave (n • t) x = wave t x ^ n := by
  simp only [wave, AddMonoidHom.nsmul_apply, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem wave_zsmul (t : Fr K) (n : ℤ) (x : 𝓞 K) :
    wave t (n • x) = wave t x ^ n := by
  simp only [wave, map_zsmul, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem wave_zsmul_left (n : ℤ) (t : Fr K) (x : 𝓞 K) :
    wave (n • t) x = wave t x ^ n := by
  simp only [wave, AddMonoidHom.zsmul_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem norm_wave (t : Fr K) (x : 𝓞 K) : ‖wave t x‖ = 1 := Circle.norm_coe _

theorem wave_eq_one_iff (t : Fr K) (x : 𝓞 K) : wave t x = 1 ↔ t x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [wave] using h
  · intro h
    simp [wave, h]

/-- Pull a frequency back by multiplication on the lattice. -/
def mulFr (t : Fr K) (x : 𝓞 K) : Fr K where
  toFun y := t (x * y)
  map_zero' := by simp
  map_add' y z := by rw [mul_add, map_add]

theorem mulFr_apply (t : Fr K) (x y : 𝓞 K) : mulFr t x y = t (x * y) := rfl

theorem wave_mulFr (t : Fr K) (x y : 𝓞 K) : wave (mulFr t x) y = wave t (x * y) := rfl

theorem mulFr_add (t : Fr K) (x y : 𝓞 K) : mulFr t (x + y) = mulFr t x + mulFr t y := by
  ext z
  simp [mulFr_apply, add_mul]

theorem mulFr_sub (t : Fr K) (x y : 𝓞 K) : mulFr t (x - y) = mulFr t x - mulFr t y := by
  ext z
  simp [mulFr_apply, sub_mul]

theorem mulFr_mul (t : Fr K) (x y : 𝓞 K) : mulFr t (x * y) = mulFr (mulFr t x) y := by
  ext z
  simp [mulFr_apply, mul_assoc]

/-- A lattice character with prescribed values on the integral basis. -/
def frOfBasis (v : Idx K → AddCircle (1 : ℝ)) : Fr K :=
  ((RingOfIntegers.basis K).constr ℤ v).toAddMonoidHom

theorem frOfBasis_apply (v : Idx K → AddCircle (1 : ℝ)) (i : Idx K) :
    frOfBasis v (RingOfIntegers.basis K i) = v i :=
  (RingOfIntegers.basis K).constr_basis ℤ v i

theorem fr_eq_sum (t : Fr K) (x : 𝓞 K) :
    t x = ∑ i, coord x i • t (RingOfIntegers.basis K i) := by
  have h := congrArg t ((RingOfIntegers.basis K).sum_repr x)
  simpa only [map_sum, map_zsmul, coord] using h.symm

theorem fr_ext {t u : Fr K}
    (h : ∀ i, t (RingOfIntegers.basis K i) = u (RingOfIntegers.basis K i)) : t = u := by
  ext x
  rw [fr_eq_sum t, fr_eq_sum u]
  simp only [h]

theorem width_nonneg (t : Fr K) : 0 ≤ width t := norm_nonneg _

theorem width_zero : width (0 : Fr K) = 0 := by simp [width]

theorem width_neg (t : Fr K) : width (-t) = width t := by
  change ‖-(fun i => t (RingOfIntegers.basis K i))‖ = _
  exact norm_neg _

theorem width_add_le (t u : Fr K) : width (t + u) ≤ width t + width u :=
  norm_add_le (fun i => t (RingOfIntegers.basis K i)) (fun i => u (RingOfIntegers.basis K i))

theorem width_sub_le (t u : Fr K) : width (t - u) ≤ width t + width u :=
  norm_sub_le (fun i => t (RingOfIntegers.basis K i)) (fun i => u (RingOfIntegers.basis K i))

theorem width_sub_comm (t u : Fr K) : width (t - u) = width (u - t) := by
  rw [← width_neg, neg_sub]

theorem width_le_iff {t : Fr K} {r : ℝ} (hr : 0 ≤ r) :
    width t ≤ r ↔ ∀ i, ‖t (RingOfIntegers.basis K i)‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

theorem width_lt_iff {t : Fr K} {r : ℝ} (hr : 0 < r) :
    width t < r ↔ ∀ i, ‖t (RingOfIntegers.basis K i)‖ < r :=
  pi_norm_lt_iff hr

theorem norm_fr_basis_le_width (t : Fr K) (i : Idx K) :
    ‖t (RingOfIntegers.basis K i)‖ ≤ width t :=
  norm_le_pi_norm (fun j => t (RingOfIntegers.basis K j)) i

theorem width_eq_zero_iff {t : Fr K} : width t = 0 ↔ t = 0 := by
  refine ⟨fun h => fr_ext fun i => ?_, fun h => h ▸ width_zero⟩
  have hs := norm_fr_basis_le_width t i
  rw [h] at hs
  exact norm_le_zero_iff.mp hs

theorem width_le_half (t : Fr K) : width t ≤ 1 / 2 := by
  apply (width_le_iff (by norm_num)).mpr
  intro i
  simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ)
    (x := t (RingOfIntegers.basis K i)) one_ne_zero

theorem width_nsmul_le (n : ℕ) (t : Fr K) : width (n • t) ≤ (n : ℝ) * width t := by
  change ‖n • (fun i => t (RingOfIntegers.basis K i))‖ ≤ _
  exact norm_nsmul_le

theorem norm_fr_apply_le (t : Fr K) (x : 𝓞 K) :
    ‖t x‖ ≤ (deg K : ℝ) * ht x * width t := by
  have hht : 0 ≤ ht x := norm_nonneg _
  rw [fr_eq_sum]
  calc
    _ ≤ ∑ i, ‖coord x i • t (RingOfIntegers.basis K i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Idx K, ht x * width t := by
      refine Finset.sum_le_sum fun i _ => (norm_zsmul_le _ _).trans ?_
      have hi : ‖coord x i‖ ≤ ht x := by
        simpa only [ht, Int.norm_cast_real] using
          norm_le_pi_norm (fun j => (coord x j : ℝ)) i
      exact mul_le_mul hi (norm_fr_basis_le_width t i) (norm_nonneg _) hht
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

theorem order_mul_width {t : Fr K} (ht : t ≠ 0) {m : ℕ} (hm : 0 < m)
    (he : m • t = 0) : 1 ≤ (m : ℝ) * width t := by
  obtain ⟨i, hi⟩ : ∃ i, t (RingOfIntegers.basis K i) ≠ 0 := by
    by_contra! h
    exact ht (fr_ext h)
  have hmi : m • t (RingOfIntegers.basis K i) = 0 :=
    DFunLike.congr_fun he (RingOfIntegers.basis K i)
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmi
  have hf := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hm)
  have hl := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hi
  rw [nsmul_eq_mul] at hl
  exact hl.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hm hd))
    (norm_fr_basis_le_width t i) (norm_nonneg _) (Nat.cast_nonneg _))

/-- A representative of the shortest displacement on the unit circle. -/
theorem exists_lift_angle (u : AddCircle (1 : ℝ)) :
    ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = u ∧ |a| = ‖u‖ := by
  obtain ⟨x⟩ := u
  change ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) ∧
    |a| = ‖(x : AddCircle (1 : ℝ))‖
  refine ⟨x - (round x : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
  have hz : ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x, by simp⟩
  rw [AddCircle.coe_sub, hz, sub_zero]

def liftAngle (u : AddCircle (1 : ℝ)) : ℝ := (exists_lift_angle u).choose

theorem liftAngle_coe (u : AddCircle (1 : ℝ)) :
    (liftAngle u : AddCircle (1 : ℝ)) = u := (exists_lift_angle u).choose_spec.1

theorem abs_liftAngle (u : AddCircle (1 : ℝ)) : |liftAngle u| = ‖u‖ :=
  (exists_lift_angle u).choose_spec.2

def liftFr (t : Fr K) (i : Idx K) : ℝ := liftAngle (t (RingOfIntegers.basis K i))

theorem liftFr_coe (t : Fr K) (i : Idx K) :
    (liftFr t i : AddCircle (1 : ℝ)) = t (RingOfIntegers.basis K i) :=
  liftAngle_coe _

theorem abs_liftFr (t : Fr K) (i : Idx K) :
    |liftFr t i| = ‖t (RingOfIntegers.basis K i)‖ := abs_liftAngle _

theorem norm_liftFr (t : Fr K) : ‖liftFr t‖ = width t := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (width_nonneg t)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_liftFr]
    exact norm_fr_basis_le_width t i
  · apply (width_le_iff (norm_nonneg _)).mpr
    intro i
    rw [← abs_liftFr, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i

theorem fr_apply_eq_lift (t : Fr K) (x : 𝓞 K) :
    t x = ((∑ i, liftFr t i * (coord x i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [fr_eq_sum]
  change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (∑ i, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul]
  exact congrArg (fun u : AddCircle (1 : ℝ) => coord x i • u) (liftFr_coe t i).symm

theorem wave_eq_exp (t : Fr K) (x : 𝓞 K) :
    wave t x = Complex.exp (((2 * Real.pi * ∑ i, liftFr t i * (coord x i : ℝ) : ℝ) : ℂ) *
      Complex.I) := by
  rw [wave, fr_apply_eq_lift, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem norm_wave_sub_one_eq (t : Fr K) (x : 𝓞 K) :
    ‖wave t x - 1‖ = 2 * |Real.sin (Real.pi * liftAngle (t x))| := by
  let a := liftAngle (t x)
  have ha : wave t x = Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ)) := by
    unfold wave
    conv_lhs => rw [← liftAngle_coe (t x)]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm]
  rw [ha, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * a / 2 = Real.pi * a by ring]
  simp [a]

theorem norm_wave_sub_one_le (t : Fr K) (x : 𝓞 K) :
    ‖wave t x - 1‖ ≤ 2 * Real.pi * ‖t x‖ := by
  rw [norm_wave_sub_one_eq]
  have h := Real.abs_sin_le_abs (x := Real.pi * liftAngle (t x))
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle] at h
  linarith

theorem norm_wave_sub_one_ge (t : Fr K) (x : 𝓞 K) :
    4 * ‖t x‖ ≤ ‖wave t x - 1‖ := by
  rw [norm_wave_sub_one_eq]
  have hb : |Real.pi * liftAngle (t x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle]
    have h := AddCircle.norm_le_half_period 1 (x := t x) one_ne_zero
    rw [abs_one] at h
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle,
    ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith

theorem norm_wave_sub_le (t : Fr K) (x y : 𝓞 K) :
    ‖wave t x - wave t y‖ ≤ 2 * Real.pi * ‖t (x - y)‖ := by
  have h : wave t x - wave t y = (wave t (x - y) - 1) * wave t y := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  rw [h, norm_mul, norm_wave, mul_one]
  exact norm_wave_sub_one_le _ _

end CMGold
end
