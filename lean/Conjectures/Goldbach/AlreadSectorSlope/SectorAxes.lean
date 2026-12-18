import Conjectures.Goldbach.AlreadSectorSlope.SectorAffine
import Conjectures.Goldbach.AlreadSectorSlope.SectorShear
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# 像域扩充与坐标次数下界

换元未必满射到整格。把没有整数原像的点也纳入当前区域，可保留完整水平或竖直尾部。
子格覆盖保证这些新增点不影响用于单射性和非负性的子格。
按单项式展开后，某坐标次数至多一会在坐标射线上产生仿射值，故可逐轴排除。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Filter MvPolynomial

/-- 允许全部整数原像都属于旧区域的点，也允许没有整数原像的点。 -/
def region (f : Pt → Pt) (S : Set Pt) : Set Pt :=
  {z | ∀ w, f w = z → w ∈ S}

/-- 对充分高的每条水平线，有一个固定非零水平步长使其正向尾部落入区域。 -/
def Across (S : Set Pt) : Prop :=
  ∃ σ : ℤ, σ ≠ 0 ∧ ∀ᶠ v : ℤ in atTop, ∀ᶠ x : ℤ in atTop, (σ*x,v) ∈ S

variable {P Q : Poly} {S : Set Pt} {m : ℤ} {f : Pt → Pt}

/-- 原区域内点的像属于扩充后的像域。 -/
theorem Chart.maps (h : Chart f) (S : Set Pt) : Set.MapsTo f S (region f S) := by
  intro z hz w hw
  rwa [h.inj hw]

/-- 在扩充像域上换用合适的子格，非负性和单射性同时保留。 -/
theorem Packed.move (h : Packed P S m) (hf : Chart f) {A : ℕ} (ha : 0 < A)
    (he : ∀ z, value Q (f z) = (A : ℤ) * value P z) :
    ∃ d : ℤ, Packed Q (region f S) d := by
  obtain ⟨d,hd,hgrid⟩ := hf.grid m h.pos
  -- 只对新子格内的点取原像，子格覆盖确保原像存在。
  have lift (z : Pt) (hz : z ∈ region f S) (hg : Grid d z) :
      ∃ w ∈ S, Grid m w ∧ f w = z := by
    obtain ⟨w,hw,hwz⟩ := hgrid z hg
    exact ⟨w,hz w hwz,hw,hwz⟩
  have ha' : (0 : ℤ) < A := by exact_mod_cast ha
  refine ⟨d,hd,?_,?_⟩
  -- 正倍数保留非负性。
  · intro z hz hg
    obtain ⟨w,hw,hg',rfl⟩ := lift z hz hg
    rw [he]
    exact mul_nonneg ha'.le (h.nn w hw hg')
  -- 对两个同值点分别取原像，消去放大倍数后应用原单射性。
  · intro z hz hg w hw hg' eq
    obtain ⟨z₀,hz₀,hg₀,rfl⟩ := lift z hz hg
    obtain ⟨w₀,hw₀,hg₁,rfl⟩ := lift w hw hg'
    rw [he,he] at eq
    exact congrArg f (h.inj _ hz₀ hg₀ _ hw₀ hg₁ (mul_left_cancel₀ ha'.ne' eq))

/-- 二元整系数多项式的点值写为支撑上的单项式和。 -/
theorem value_sum (P : Poly) (x y : ℤ) :
    value P (x,y) = ∑ e ∈ P.support, P.coeff e * (x^(e 0)*y^(e 1)) := by
  unfold value
  conv_lhs => rw [MvPolynomial.as_sum P,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  rfl

/-- 纵向次数至多一时，沿任一纵向等差列取值均为仿射式。 -/
theorem affine_v (h : P.degreeOf 1 ≤ 1) (x y w t : ℤ) :
    value P (x,y+t*w) =
      value P (x,y) + t * (value P (x,y+w) - value P (x,y)) := by
  rw [value_sum,value_sum,value_sum,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hi := (monomial_le_degreeOf 1 he).trans h
  rcases (show e 1 = 0 ∨ e 1 = 1 by omega) with hi|hi <;> rw [hi] <;> ring

/-- 横向次数至多一时，沿任一横向等差列取值均为仿射式。 -/
theorem affine_u (h : P.degreeOf 0 ≤ 1) (x y w t : ℤ) :
    value P (x+t*w,y) =
      value P (x,y) + t * (value P (x+w,y) - value P (x,y)) := by
  rw [value_sum,value_sum,value_sum,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hi := (monomial_le_degreeOf 0 he).trans h
  rcases (show e 0 = 0 ∨ e 0 = 1 by omega) with hi|hi <;> rw [hi] <;> ring

/-- 给定正步长，可找到不低于任意整数下界的整倍数。 -/
theorem multiple_beyond (m : ℤ) (hm : 0 < m) (b : ℤ) : ∃ v : ℤ, m ∣ v ∧ b ≤ v := by
  refine ⟨m*|b|,dvd_mul_right _ _,?_⟩
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (abs_nonneg b)
  linarith [le_abs_self b]

/-- 每条正横坐标竖线最终在区域中时，纵向次数至少为二。 -/
theorem Packed.degree_v (h : Packed P S m) (up : Upward S) : 2 ≤ P.degreeOf 1 := by
  by_contra! bad
  -- 固定正横坐标为子格步长，再选足够大的纵坐标整倍数。
  obtain ⟨b,hb⟩ := eventually_atTop.mp (up m h.pos)
  obtain ⟨y,hy,hby⟩ := multiple_beyond m h.pos b
  refine h.no_affine up (m,y) (0,m) (by simp [h.pos.ne'])
    (value P (m,y+m) - value P (m,y)) ?_ ?_
  · intro t ht
    have hm : b ≤ y + t*m := hby.trans (le_add_of_nonneg_right (mul_nonneg ht h.pos.le))
    simp only [ray,mul_zero,add_zero]
    exact ⟨hb _ hm,dvd_refl m,dvd_add hy (dvd_mul_left m t)⟩
  · intro t _
    simp only [ray,mul_zero,add_zero]
    exact affine_v (by omega) _ _ _ _

/-- 若另有水平尾部，则横向次数也至少为二。 -/
theorem Packed.degree_u (h : Packed P S m) (up : Upward S) (ac : Across S) :
    2 ≤ P.degreeOf 0 := by
  by_contra! bad
  -- 先选有完整水平尾部的一行，再沿该行选取子格射线。
  obtain ⟨σ,hσ,hv⟩ := ac
  obtain ⟨b,hb⟩ := eventually_atTop.mp hv
  obtain ⟨y,hy,hby⟩ := multiple_beyond m h.pos b
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hb y hby)
  obtain ⟨x,hx,hrx⟩ := multiple_beyond m h.pos r
  have hσm := mul_ne_zero hσ h.pos.ne'
  -- 水平步长非零，故可用仿射值列的排除定理。
  refine h.no_affine up (σ*x,y) (σ*m,0) (by simp [hσm])
    (value P (σ*x+σ*m,y) - value P (σ*x,y)) ?_ ?_
  · intro t ht
    have hm : r ≤ x + t*m := hrx.trans (le_add_of_nonneg_right (mul_nonneg ht h.pos.le))
    simp only [ray,mul_zero,add_zero,show σ*x+t*(σ*m) = σ*(x+t*m) by ring]
    exact ⟨hr _ hm,dvd_mul_of_dvd_right (dvd_add hx (dvd_mul_left m t)) σ,hy⟩
  · intro t _
    simp only [ray,mul_zero,add_zero]
    exact affine_u (by omega) _ _ _ _

end Conjectures.Goldbach.SectorPacking.Newton
