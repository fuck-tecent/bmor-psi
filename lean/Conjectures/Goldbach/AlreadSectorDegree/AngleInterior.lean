import Conjectures.Goldbach.AlreadSectorDegree.AngleCone

/-!
# 在扇区内部选取一列整格基向量

两条开半平面之交含角平分线的单位向量。利用有理数对的稠密性选取有理点，
先清去两个坐标的分母，再除去两个整数坐标的最大公因数。
所得向量仍在内部，贝祖恒等式给出第二列，使行列式为一。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle

open Newton Real

/-- 两个整向量按列排列后的行列式。 -/
def area (w u : Pt) : ℤ := w.1*u.2 - w.2*u.1

/-- 严格半平面条件在实平面中确定一个开集，因而可同时逼近两坐标。 -/
theorem interior_rat {s t : ℝ} (hst : s < t) (hπ : t-s < π) :
    ∃ x y : ℚ, 0 < turn s x y ∧ turn t x y < 0 := by
  let V (θ : ℝ) (z : ℝ × ℝ) := turn θ z.1 z.2
  have hc (θ : ℝ) : Continuous (V θ) := by unfold V turn; fun_prop
  let U := {z : ℝ × ℝ | 0 < V s z} ∩ {z | V t z < 0}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (hc s)).inter (isOpen_lt (hc t) continuous_const)
  -- 对角平分线，两端的有向面积均可化为正角差的正弦或其相反数。
  let b := (s+t)/2
  have he (θ : ℝ) : V θ (cos b,sin b) = sin (b-θ) := by
    simp only [V,turn,sin_sub]
    ring
  have hn : U.Nonempty := by
    refine ⟨(cos b,sin b),?_,?_⟩
    · change 0 < V s (cos b,sin b)
      rw [he]
      exact sin_pos_of_pos_of_lt_pi (by unfold b; linarith) (by unfold b; linarith)
    · change V t (cos b,sin b) < 0
      rw [he,← neg_sub t b,sin_neg]
      exact neg_neg_of_pos
        (sin_pos_of_pos_of_lt_pi (by unfold b; linarith) (by unfold b; linarith))
  -- 两个有理坐标可在同一个开集中选取，无需区分垂直方向。
  have dense : DenseRange (fun x : ℚ => (x:ℝ)) := Rat.denseRange_cast
  obtain ⟨⟨x,y⟩,hx⟩ := (dense.prodMap dense).exists_mem_open ho hn
  exact ⟨x,y,hx⟩

/-- 同乘两个分母的乘积，得到严格位于两条边界之间的整数向量。 -/
theorem interior_int {s t : ℝ} (hst : s < t) (hπ : t-s < π) :
    ∃ z : Pt, 0 < cut s z ∧ cut t z < 0 := by
  obtain ⟨x,y,hx,hy⟩ := interior_rat hst hπ
  let z : Pt := (x.num*y.den,y.num*x.den)
  have px : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have py : (0:ℝ) < y.den := by exact_mod_cast y.den_pos
  have he (θ : ℝ) : cut θ z = (x.den:ℝ)*y.den*turn θ x y := by
    simp only [cut,turn,z,Int.cast_mul,Int.cast_natCast,Rat.cast_def]
    field_simp
  exact ⟨z,by rw [he]; exact mul_pos (mul_pos px py) hx,
    by rw [he]; exact mul_neg_of_pos_of_neg (mul_pos px py) hy⟩

/-- 向量除去公因子后仍严格位于内部，并能补为行列式一的整数基。 -/
theorem interior_basis {s t : ℝ} (hst : s < t) (hπ : t-s < π) :
    ∃ w u : Pt, 0 < cut s w ∧ cut t w < 0 ∧ area w u = 1 := by
  obtain ⟨z,hz,ht⟩ := interior_int hst hπ
  let g := z.1.gcd z.2
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro bad
    obtain ⟨e₁,e₂⟩ := Int.gcd_eq_zero_iff.mp bad
    simp [cut,turn,e₁,e₂] at hz
  obtain ⟨p,hp⟩ := Int.gcd_dvd_left z.1 z.2
  obtain ⟨r,hr⟩ := Int.gcd_dvd_right z.1 z.2
  let w : Pt := (p,r)
  -- 除去公因子只改变正比例尺度，不会改变两条有向面积的符号。
  have he (θ : ℝ) : cut θ z = (g:ℝ)*cut θ w := by
    have hp' : (z.1:ℝ) = g*p := by exact_mod_cast hp
    have hr' : (z.2:ℝ) = g*r := by exact_mod_cast hr
    simp only [cut,turn,w,hp',hr']
    ring
  rw [he] at hz ht
  have hg' : (0:ℝ) < g := by positivity
  let u : Pt := (-z.1.gcdB z.2,z.1.gcdA z.2)
  refine ⟨w,u,pos_of_mul_pos_right hz hg'.le,neg_of_mul_neg_right ht hg'.le,?_⟩
  -- 先把目标行列式乘回公因子，再代入贝祖等式。
  apply mul_left_cancel₀ (by positivity : (g:ℤ) ≠ 0)
  change (g:ℤ)*(p*z.1.gcdA z.2 - r*(-z.1.gcdB z.2)) = (g:ℤ)*1
  have hb : (g:ℤ) = z.1*z.1.gcdA z.2+z.2*z.1.gcdB z.2 := Int.gcd_eq_gcd_ab _ _
  change z.1 = (g:ℤ)*p at hp
  change z.2 = (g:ℤ)*r at hr
  linear_combination -z.1.gcdA z.2*hp - z.1.gcdB z.2*hr - hb

end Conjectures.Goldbach.SectorPacking.Angle
