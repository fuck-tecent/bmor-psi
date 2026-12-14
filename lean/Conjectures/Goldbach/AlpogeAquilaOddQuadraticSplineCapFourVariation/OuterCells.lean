import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Negative
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MeshCells

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

theorem shift_power_deriv {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1+t)^b) (b*(1+x)^(b-1)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ 1+t) 1 x := (hasDerivAt_id x).const_add 1
  simpa only [one_mul,mul_one] using h.rpow_const (p := b) (Or.inl (by linarith : (1+x:ℝ) ≠ 0))

theorem neg_power_lower {x k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) :
    1-k*x ≤ (1+x)^(-k) := by
  let F := fun t : ℝ ↦ (1+t)^(-k)+k*t
  let D := fun t : ℝ ↦ (-k)*(1+t)^(-k-1)+k
  have h (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (D t) t := by
    simpa only [D,F,mul_one,id_eq,Pi.add_def] using (shift_power_deriv ht (-k)).add ((hasDerivAt_id t).const_mul k)
  have hnn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ D t := by
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1+t by linarith) (show -k-1 ≤ 0 by linarith)
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_left h₁ hk]
  have hv := segment_mono hx (fun t ht ↦ (h t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ h t ht.1.le) (fun t ht ↦ hnn t ht.1.le)
  simp only [F,add_zero,mul_zero,Real.one_rpow] at hv
  linarith only [hv]

def decPoly (k t : ℝ) := 1-k*t+k*(k+1)*t^2/2

theorem neg_power_upper {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) : (1+t)^(-k) ≤ decPoly k t := by
  let F := fun u : ℝ ↦ decPoly k u - (1+u)^(-k)
  let D := fun u : ℝ ↦ -k+k*(k+1)*u+k*(1+u)^(-k-1)
  have h (u : ℝ) (hu : 0 ≤ u) : HasDerivAt F (D u) u := by
    let h₀ := hasDerivAt_id u
    have h₁ := (h₀.const_mul k).const_sub 1
    have h₂ := ((h₀.pow 2).const_mul (k*(k+1))).div_const 2
    have hh := (h₁.add h₂).sub (shift_power_deriv hu (-k))
    convert hh using 1
    · rfl
    · dsimp only [D,id_eq]; ring
  have hd (u : ℝ) (hu : 0 ≤ u) : 0 ≤ D u := by
    have he := neg_power_lower hu (show 0 ≤ k+1 by linarith)
    rw [show -(k+1) = -k-1 by ring] at he
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_left he hk]
  have hv := segment_mono ht (fun u hu ↦ (h u hu.1).continuousAt.continuousWithinAt)
    (fun u hu ↦ h u hu.1.le) (fun u hu ↦ hd u hu.1.le)
  change decPoly k 0-(1+0)^(-k) ≤ decPoly k t-(1+t)^(-k) at hv
  have h0 : decPoly k 0 = 1 := by simp [decPoly]
  rw [h0,add_zero,Real.one_rpow,sub_self] at hv
  exact sub_nonneg.mp hv

theorem cubic_unit (a b c d : ℝ) : (∫ x in (0:ℝ)..1, a+b*x+c*x^2+d*x^3) = a+b/2+c/3+d/4 := by
  have hx : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ ↦ x^2) volume 0 1 := (continuous_id.pow _).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun x : ℝ ↦ x^3) volume 0 1 := (continuous_id.pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((intervalIntegrable_const (c := a)).add (hx.const_mul b)).add (h₂.const_mul c))
    (h₃.const_mul d),intervalIntegral.integral_add ((intervalIntegrable_const (c := a)).add (hx.const_mul b))
    (h₂.const_mul c),intervalIntegral.integral_add intervalIntegrable_const (hx.const_mul b)]
  simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,integral_pow,smul_eq_mul]
  rw [show (∫ x in (0:ℝ)..1, b*x) = b*(∫ x in (0:ℝ)..1, x) from intervalIntegral.integral_const_mul b id,integral_id]
  norm_num
  ring

def outerLeft (k r : ℝ) := 1/2-k*r/6+k*(k+1)*r^2/24

def outerRight (k r : ℝ) := 1/2-k*r/3+k*(k+1)*r^2/8

theorem outer_moments (k r A B : ℝ) :
    (∫ v in (0:ℝ)..1, decPoly k (r*v)*((1-v)*A+v*B)) = outerLeft k r*A + outerRight k r*B := by
  let D := k*(k+1)*r^2/2
  let m := B-A
  have he (v : ℝ) : decPoly k (r*v)*((1-v)*A+v*B) =
      A+(m-k*r*A)*v+(D*A-k*r*m)*v^2+(D*m)*v^3 := by unfold decPoly; dsimp only [D,m]; ring
  simp_rw [he]
  rw [cubic_unit]
  dsimp only [D,m,outerLeft,outerRight]
  ring

theorem outer_unit {F : ℝ → ℝ} {k r A B : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ F v) (h : ∀ v ∈ Icc (0:ℝ) 1, F v ≤ (1-v)*A+v*B) :
    (∫ v in (0:ℝ)..1, (1+r*v)^(-k)*F v) ≤ outerLeft k r*A+outerRight k r*B := by
  rw [← outer_moments,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hi : IntegrableOn (fun v : ℝ ↦ decPoly k (r*v)*((1-v)*A+v*B)) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc
    unfold decPoly
    fun_prop
  refine integral_mono_of_nonneg ?_ hi ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have h₁ := mul_nonneg hr hv.1.le
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (hF v ⟨hv.1.le,hv.2⟩)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have h₁ := mul_nonneg hr hv.1.le
    have hp := Real.rpow_nonneg (show 0 ≤ 1+r*v by linarith) (-k)
    have h₂ := neg_power_upper h₁ hk
    exact mul_le_mul h₂ (h v ⟨hv.1.le,hv.2⟩) (hF v ⟨hv.1.le,hv.2⟩) (hp.trans h₂)

end Mesh
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

def outerField (H : ℝ → ℝ) (s : ℝ) := s^(-(17/12):ℝ)/s*H s

def outerAdjusted (l r : ℝ) (H : ℝ → ℝ) (v : ℝ) :=
  (1+r*v)^(-(3/4):ℝ)*H (l*(1+r*v))

theorem outer_scale_mul {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (r y : ℝ) :
    (l*r)*((l*u)^(-(17/12):ℝ)/(l*u)*y) =
      (l^(-(17/12):ℝ)*r)*(u^(-(5/3):ℝ)*(u^(-(3/4):ℝ)*y)) := by
  have he : u^(-(5/3):ℝ)*u^(-(3/4):ℝ) = u^(-(17/12):ℝ)/u := by
    rw [← Real.rpow_add hu,show -(5/3:ℝ)+ -(3/4)= -(17/12)-1 by norm_num,Real.rpow_sub_one hu.ne']
  rw [Real.mul_rpow hl.le hu.le,← mul_assoc (u^(-(5/3):ℝ)),he]
  field_simp

theorem outer_transform {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) (H : ℝ → ℝ) :
    (∫ s in Ioo l (l*(1+r)), outerField H s) =
      (l^(-(17/12):ℝ)*r)*(∫ v in (0:ℝ)..1, (1+r*v)^(-(5/3):ℝ)*outerAdjusted l r H v) := by
  have hlr : l ≤ l*(1+r) := by nlinarith only [mul_nonneg hl.le hr]
  have he := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) (outerField H) (l*r) l
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at he
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hlr,
    show l*(1+r) = l*r+l by ring,← he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  dsimp only [outerField,outerAdjusted]
  rw [show l*r*v+l = l*(1+r*v) by ring]
  exact outer_scale_mul hl (by nlinarith only [mul_nonneg hr hv.1]) _ _

theorem adjusted_le {l r v Y : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) {H : ℝ → ℝ}
    (h : H (l*(1+r*v)) ≤ (1+r*v)^(3/4:ℝ)*Y) : outerAdjusted l r H v ≤ Y := by
  have hp : 0 < 1+r*v := by nlinarith only [mul_nonneg hr hv]
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le (-(3/4):ℝ))).trans_eq
  rw [← mul_assoc,← Real.rpow_add hp,neg_add_cancel,Real.rpow_zero,one_mul]

theorem outer_cell {l r A B : ℝ} (hl : 0 < l) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {H : ℝ → ℝ} (hn : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ H (l*(1+r*v)))
    (h : ∀ v ∈ Icc (0:ℝ) 1, H (l*(1+r*v)) ≤ (1+r*v)^(3/4:ℝ)*((1-v)*A+v*B)) :
    (∫ s in Ioo l (l*(1+r)), outerField H s) ≤
      l^(-(17/12):ℝ)*r*(outerLeft (5/3) r*A+outerRight (5/3) r*B) := by
  rw [outer_transform hl hr]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg hl.le _) hr)
  apply outer_unit (by norm_num) hr hA hB
  · intro v hv
    exact mul_nonneg (Real.rpow_nonneg (by nlinarith only [mul_nonneg hr hv.1]) _) (hn _ hv)
  · intro v hv
    exact adjusted_le hr hv.1 (h _ hv)

theorem short_cell {l r A : ℝ} (hl : 0 < l) (hr : 0 ≤ r) (hA : 0 ≤ A) {H : ℝ → ℝ}
    (hn : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ H (l*(1+r*v)))
    (h : ∀ v ∈ Icc (0:ℝ) 1, H (l*(1+r*v)) ≤ (1+r*v)^(3/4:ℝ)*((l*(1+r*v))^2*A)) :
    (∫ s in Ioo l (l*(1+r)), outerField H s) ≤ l^(7/12:ℝ)*r*(1+r/3)*A := by
  rw [outer_transform hl hr]
  have hu : (∫ v in (0:ℝ)..1, (1+r*v)^(-(5/3):ℝ)*outerAdjusted l r H v) ≤ l^2*A*(1+r/3) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    calc
      _ ≤ ∫ _ : ℝ in Ioc 0 1, l^2*A*(1+r/3) := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
        · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
          have hp : 0 ≤ 1+r*v := by nlinarith only [mul_nonneg hr hv.1.le]
          exact mul_nonneg (Real.rpow_nonneg hp _) (mul_nonneg (Real.rpow_nonneg hp _) (hn _ ⟨hv.1.le,hv.2⟩))
        · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
          let u := 1+r*v
          have hp : 0 < u := by dsimp [u]; nlinarith only [mul_nonneg hr hv.1.le]
          have he := adjusted_le hr hv.1.le (h v ⟨hv.1.le,hv.2⟩)
          apply (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hp.le (-(5/3):ℝ))).trans
          change u^(-(5/3):ℝ)*((l*u)^2*A) ≤ l^2*A*(1+r/3)
          have hh : u^(-(5/3):ℝ)*u^2 = u^(1/3:ℝ) := by
            rw [← Real.rpow_natCast u 2,← Real.rpow_add hp]
            norm_num
          have hj := rpow_one_add_le_one_add_mul_self (s := r*v) (p := 1/3) (by linarith [mul_nonneg hr hv.1.le])
            (by norm_num) (by norm_num)
          calc
            _ = l^2*A*(u^(-(5/3):ℝ)*u^2) := by ring
            _ ≤ _ := by
              rw [hh]
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hA)
              apply hj.trans
              linarith only [mul_le_mul_of_nonneg_left hv.2 hr]
      _ = _ := by simp [smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.rpow_nonneg hl.le _) hr)).trans_eq
  have hh : l^(-(17/12):ℝ)*l^2 = l^(7/12:ℝ) := by
    rw [← Real.rpow_natCast l 2,← Real.rpow_add hl]
    norm_num
  rw [← hh]
  ring

theorem outer_tail {z A : ℝ} (hz : 0 < z) {H : ℝ → ℝ}
    (hn : ∀ x ∈ Ioo 0 z, 0 ≤ H x) (h : ∀ x ∈ Ioo 0 z, H x ≤ x^2*A) :
    (∫ s in Ioo 0 z, outerField H s) ≤ A*z^(7/12:ℝ)/(7/12) := by
  have hI : IntegrableOn (fun x : ℝ ↦ x^(-(5/12):ℝ)) (Ioo 0 z) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hz).mpr (by norm_num)
  calc
    _ ≤ ∫ x in Ioo 0 z, A*x^(-(5/12):ℝ) := by
      refine integral_mono_of_nonneg ?_ (hI.const_mul A) ?_
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg hx.1.le _) hx.1.le) (hn x hx)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        apply (mul_le_mul_of_nonneg_left (h x hx) (div_nonneg (Real.rpow_nonneg hx.1.le (-(17/12):ℝ)) hx.1.le)).trans_eq
        have he : x^(-(17/12):ℝ)*x = x^(-(5/12):ℝ) := by rw [← Real.rpow_add_one hx.1.ne']; norm_num
        change x^(-(17/12):ℝ)/x*(x^2*A)=A*x^(-(5/12):ℝ)
        rw [← he]
        field_simp
    _ = _ := by
      rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hz.le,
        integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(5/12))),show -(5/12:ℝ)+1=7/12 by norm_num,
        Real.zero_rpow (by norm_num : (7/12:ℝ) ≠ 0)]
      ring

end Mesh
end AquilaSpline

end
end
