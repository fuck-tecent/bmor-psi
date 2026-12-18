import Conjectures.Goldbach.AlreadFewValues.Newton
import Conjectures.Goldbach.AlreadFewValues.Bounds

/-!
# 一元合成、低坐标次数和二次式
换元后只在一个子格上知道非负性。利用整条直线上的双向增长判别
消去线性项，利用子格上的多项式恒等原理返回整格。
-/
namespace Conjectures.Goldbach.ValueCount
open Conjectures.Goldbach.SectorPacking.Newton
open Finset Polynomial

/-- 每个值任选一个一元参数，参数的整数倍落在长为平方根量级的区间内。 -/
theorem scalar_sparse {P : Poly} (h : Scalar P) : Sparse (Set.range (value P)) := by
  classical
  obtain ⟨Q,hq,D,hd,hs⟩ := h
  obtain ⟨B,hb,hg⟩ := poly_quadratic_growth Q hq
  let A := Real.sqrt (2*D^2*B)
  have ap : 0 ≤ A := Real.sqrt_nonneg _
  refine Sparse.root (2*A+1) (by positivity) ?_
  intro N hn T ht
  have np : 0 < N := by linarith
  have ex (t) (hh : t ∈ T) : ∃ x : ℝ, ∃ z : ℤ, D*x=z ∧ Q.eval x=(t:ℝ) := by
    obtain ⟨p,hp⟩ := (ht t hh).1
    rw [← hp]
    exact hs p
  choose! x z hz hx using ex
  let M := ⌊A*Real.sqrt N⌋
  have mp : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
  have hm : Set.MapsTo z T (Icc (-M) M : Finset ℤ) := by
    intro t hh
    have h₁ := hg (x t)
    rw [hx t hh] at h₁
    have h₂ : (z t:ℝ)^2 ≤ (A*Real.sqrt N)^2 := by
      rw [← hz t hh,mul_pow,mul_pow,Real.sq_sqrt np.le,show A^2 = 2*D^2*B from
        Real.sq_sqrt (by positivity)]
      have h₃ : 1+|(t:ℝ)| ≤ 2*N := by linarith [(ht t hh).2]
      nlinarith [mul_le_mul_of_nonneg_left
        (h₁.trans (mul_le_mul_of_nonneg_left h₃ hb.le)) (sq_nonneg D)]
    have h₄ : |z t| ≤ M := Int.le_floor.mpr (by
      rw [Int.cast_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))
    exact mem_Icc.mpr (abs_le.mp h₄)
  have hi : Set.InjOn z T := by
    intro i hi j hj he
    have he' := mul_left_cancel₀ hd.ne' (show D*x i = D*x j by rw [hz i hi,hz j hj,he])
    apply Int.cast_injective (α := ℝ)
    rw [← hx i hi,← hx j hj,he']
  have hc := card_le_card_of_injOn z hm hi
  rw [Int.card_Icc] at hc
  have hle : (T.card:ℝ) ≤ 2*(M:ℝ)+1 := by
    exact_mod_cast (show (T.card:ℤ) ≤ 2*M+1 by omega)
  linarith [Int.floor_le (A*Real.sqrt N),Real.one_le_sqrt.mpr (by linarith : 1 ≤ N)]

/-- 处处非负的整系数仿射函数必为常数。 -/
theorem linear_zero (a b : ℤ) (h : ∀ t : ℤ, 0 ≤ b+t*a) : a = 0 := by
  have := h (-(|b|+1))
  have := h (|b|+1)
  by_contra ne
  rcases lt_or_gt_of_ne ne with he|he
  · nlinarith [show a ≤ -1 by omega,abs_nonneg b,le_abs_self b]
  · nlinarith [show 1 ≤ a by omega,abs_nonneg b,le_abs_self b]

/-- 沿一条坐标轴取值已覆盖全值域时，区分高次一元式和仿射式。 -/
theorem on_line {P : Poly} (m : ℤ) (hm : 0 < m) (q : ℤ[X])
    (hn : ∀ t : ℤ, 0 ≤ q.eval (m*t))
    (he : ∀ z, ∃ t : ℤ, q.eval t = value P z) : Sparse (Set.range (value P)) := by
  by_cases hd : 2 ≤ q.natDegree
  · apply scalar_sparse
    refine ⟨q.map (Int.castRingHom ℝ),by rwa [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective)],1,one_pos,fun z => ?_⟩
    obtain ⟨t,ht⟩ := he z
    exact ⟨t,t,one_mul _,by rw [← ht]; exact eval_intCast_map _ _ _⟩
  · have eq := eq_X_add_C_of_natDegree_le_one (p := q) (by omega)
    have ev (t : ℤ) : q.eval t = q.coeff 1*t + q.coeff 0 := by
      conv_lhs => rw [eq]
      simp
    have hz : q.coeff 1*m = 0 := linear_zero _ (q.coeff 0) (fun t => by
      have h := hn t
      rw [ev] at h
      linarith)
    have hq := (mul_eq_zero.mp hz).resolve_right hm.ne'
    apply (Sparse.single (q.coeff 0)).mono
    rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht⟩ := he z
    simpa [ev,hq] using ht.symm

/-- 子格上的坐标投影恒等式延拓到整格。 -/
theorem project {P : Poly} {m : ℤ} (hm : 0 < m) (u v : ℤ) (p q : Poly)
    (he : ∀ z : Pt, value p z = u*z.1 ∧ value q z = v*z.2)
    (h : ∀ z : Pt, Grid m z → value P z = value P (u*z.1,v*z.2)) :
    ∀ z : Pt, value P z = value P (u*z.1,v*z.2) := by
  let R := P - MvPolynomial.aeval ![p,q] P
  have ev (z : Pt) : value R z = value P z - value P (u*z.1,v*z.2) := by
    rw [show value R z = value P z - value (MvPolynomial.aeval ![p,q] P) z from map_sub _ _ _,
      value_comp,(he z).1,(he z).2]
  have hr := grid_zero hm (P := R) (fun z h₁ => by rw [ev,h z h₁,sub_self])
  intro z
  apply sub_eq_zero.mp
  rw [← ev,hr]
  simp [value]

/-- 横坐标方向至多一次时，非负性消去它，留下纵轴上的一元式。 -/
theorem drop_first {P : Poly} (h : GridPositive P)
    (aff : ∀ x y t : ℤ, value P (t*x,y) = value P (0,y)+t*(value P (x,y)-value P (0,y))) :
    Sparse (Set.range (value P)) := by
  obtain ⟨m,hm,hn⟩ := h
  have eq : ∀ z : Pt, value P z = value P (0,z.2) := by
    suffices ∀ z : Pt, value P z = value P (0*z.1,1*z.2) by simpa
    apply project hm 0 1 0 (MvPolynomial.X 1) (by simp [value])
    intro z hg
    simp only [zero_mul,one_mul]
    exact sub_eq_zero.mp (linear_zero _ (value P (0,z.2)) fun t => by
      rw [← aff]
      exact hn _ ⟨dvd_mul_of_dvd_right hg.1 _,hg.2⟩)
  let q : ℤ[X] := MvPolynomial.aeval ![(0:ℤ[X]),X] P
  have ev (t : ℤ) : q.eval t = value P (0,t) := by
    unfold q value
    clear q aff hn eq
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,eval_add,hp,hq]
    | mul_X p i hp => fin_cases i <;> simp [hp]
  exact on_line m hm q (fun t => by rw [ev]; exact hn _ ⟨dvd_zero _,dvd_mul_right _ _⟩)
    (fun z => ⟨z.2,(ev _).trans (eq z).symm⟩)

/-- 交换坐标后同样可消去纵向一次项。 -/
theorem axis_sparse {P : Poly} (h : GridPositive P) (i : Fin 2) (hi : P.degreeOf i ≤ 1) :
    Sparse (Set.range (value P)) := by
  fin_cases i
  · exact drop_first h (fun x y t => by simpa using affine_u hi 0 y x t)
  · have sw (z : Pt) : value (swapP P) z = value P z.swap := by simpa using swap_value P z.swap
    have hg : GridPositive (swapP P) := by
      obtain ⟨m,hm,hn⟩ := h
      exact ⟨m,hm,fun z hz => by rw [sw]; exact hn _ ⟨hz.2,hz.1⟩⟩
    apply (drop_first hg (by
      intro x y t
      simp only [sw,Prod.swap_prod_mk]
      simpa using affine_v hi y 0 x t)).mono
    rintro _ ⟨z,rfl⟩
    exact ⟨z.swap,swap_value _ _⟩

/-- 比较正负两个大整数处的函数值，二次系数不可能为负。 -/
theorem quad_sign (a b c : ℤ) (h : ∀ t : ℤ, 0 ≤ a*t^2+b*t+c) : 0 ≤ a := by
  by_contra! ha
  have hc : 0 ≤ c := by simpa using h 0
  have ha' : a ≤ -1 := by omega
  have hi := mul_le_mul_of_nonneg_right ha' (sq_nonneg (c+1))
  nlinarith [h (c+1),h (-(c+1))]

/-- 平方本身也可视为范数的特例。 -/
theorem squares : Sparse {n : ℤ | ∃ x : ℤ, x^2=n} := by
  apply (norm_sparse 1 one_pos).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨x,0,by ring⟩

set_option maxHeartbeats 600000 in
/-- 沿方向 (−b,2a) 测试非负性。判别式为零时一次项一起消失，
否则依次配两个平方，得到整数仿射变换后的范数。 -/
theorem quadratic_sparse {P : Poly} (hg : GridPositive P) (hl : P.totalDegree ≤ 2) :
    Sparse (Set.range (value P)) := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := quadratic_shape hl
  by_cases ha : a = 0
  · apply drop_first hg
    intro x y t
    rw [eq,eq,eq,ha]
    ring
  obtain ⟨m,hm,hn⟩ := hg
  have hnn (x y : ℤ) : 0 ≤ a*(m*x)^2+b*(m*x)*(m*y)+c*(m*y)^2+d*(m*x)+e*(m*y)+f := by
    rw [← eq]
    exact hn _ ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have ap : 0 < a := by
    have h := quad_sign (a*m^2) (d*m) f (fun t => by
      convert hnn t 0 using 1
      ring)
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h (by positivity)) (Ne.symm ha)
  let D := 4*a*c-b^2
  let L := 2*a*e-b*d
  have test (t : ℤ) : 0 ≤ (m^2*a*D)*t^2+(m*L)*t+f := by
    convert hnn (-b*t) (2*a*t) using 1
    unfold D L
    ring
  have dn : 0 ≤ D := nonneg_of_mul_nonneg_right (quad_sign _ _ _ test) (by positivity)
  rcases dn.eq_or_lt with he|hp
  · have hz : m*L = 0 := linear_zero _ f fun t => by
      simpa [← he,add_comm,mul_comm] using test t
    have hL := (mul_eq_zero.mp hz).resolve_left hm.ne'
    apply squares.affine (4*a) (d^2-4*a*f) (by positivity)
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨2*a*x+b*y+d,?_⟩
    rw [eq]
    unfold D at he
    unfold L at hL
    linear_combination y^2*he - 2*y*hL
  · apply (norm_sparse D.toNat (by omega)).affine (4*a*D)
      (D*(d^2-4*a*f)+L^2) (by positivity)
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨D*y+L,2*a*x+b*y+d,?_⟩
    rw [Int.toNat_of_nonneg dn,eq]
    unfold D L
    ring

/-- 假定值集不满足所求上界，则所有合法换元同时满足牛顿归纳的条件。 -/
theorem persistent_of_failure {P : Poly} (hn : ∀ z, 0 ≤ value P z)
    (bad : ¬ Sparse (Set.range (value P))) : Persistent P := by
  intro Q f A hf ha eq
  have fail : ¬ Sparse (Set.range (value Q)) := by
    intro hs
    apply bad
    apply hs.affine A 0 (by positivity)
    rintro _ ⟨z,rfl⟩
    exact ⟨f z,by rw [eq,add_zero]⟩
  have hg : GridPositive Q := by
    obtain ⟨m,hm,g⟩ := hf.grid 1 one_pos
    refine ⟨m,hm,fun z hz => ?_⟩
    obtain ⟨w,_,rfl⟩ := g z hz
    rw [eq]
    exact mul_nonneg (by positivity) (hn w)
  exact ⟨hg,by by_contra! h; exact fail (quadratic_sparse hg (by omega)),
    fun i => by by_contra! h; exact fail (axis_sparse hg i (by omega)),
    fun h => fail (scalar_sparse h)⟩

end Conjectures.Goldbach.ValueCount
