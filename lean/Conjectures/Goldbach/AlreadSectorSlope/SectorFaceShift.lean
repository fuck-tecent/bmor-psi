import Conjectures.Goldbach.AlreadSectorSlope.SectorFace

/-!
# 换元前后的面多项式

把同一缩放参数 t 代入换元恒等式。逐次比较 t 的系数，可知各权重层通过仿射代换对应。
转入实系数后，平移后的最低非零次数就是原面在指定有理方向的根重数。
最高非空层的权重在这个对应下不变。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

/-- 指定权重层非空，并且支撑中没有更高权重的指数。 -/
def TopLayer (P : Poly) (n k M : ℕ) : Prop :=
  (layer P n k M).Nonempty ∧ ∀ e ∈ P.support, weight n k e ≤ M

/-- 两个一元多项式在仿射代换 σ(dx−c) 后相差整数倍 A 的逐点恒等式。 -/
def Shift (p q : ℤ[X]) (d A : ℕ) (c σ : ℤ) : Prop :=
  ∀ x : ℤ, q.eval (σ*((d:ℤ)*x-c)) = (A:ℤ) * p.eval x

variable {P Q : Poly} {n k M d A : ℕ} {c σ : ℤ} {p q : ℤ[X]}

/-- 存在最高权重层等价于该层的面多项式非零且更高各层均为零。 -/
theorem top_iff (hn : 0 < n) (hk : 0 < k) (i : Fin 2) :
    TopLayer P n k M ↔ face P n k M i ≠ 0 ∧ ∀ R, M < R → face P n k R i = 0 := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨(face_nonzero hn hk i).mpr hne,fun R hR => ?_⟩
    by_contra nz
    obtain ⟨e,he⟩ := (face_nonzero hn hk i).mp nz
    obtain ⟨hs,rfl⟩ := layer_mem.mp he
    exact (not_lt_of_ge (h e hs)) hR
  · rintro ⟨hne,h⟩
    refine ⟨(face_nonzero hn hk i).mp hne,fun e he => ?_⟩
    by_contra! bad
    exact (face_nonzero hn hk i).mpr ⟨e,layer_mem.mpr ⟨he,rfl⟩⟩ (h _ bad)

/-- 最高层上的每个指数都达到最大权重。 -/
theorem TopLayer.active (h : TopLayer P n k M) {e : Exponent}
    (he : e ∈ layer P n k M) : Active P n k e := by
  obtain ⟨hs,rfl⟩ := layer_mem.mp he
  exact ⟨hs,h.2⟩

/-- 非退化仿射代换及非零倍数保持多项式是否恒零。 -/
theorem Shift.zero_iff (h : Shift p q d A c σ) (hd : 0 < d) (ha : 0 < A) (hs : σ ≠ 0) :
    q = 0 ↔ p = 0 := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have ha' : (0:ℤ) < A := by exact_mod_cast ha
  constructor
  -- 变换后若恒为零，消去非零倍数即得原多项式处处为零。
  · intro z
    apply Polynomial.funext
    intro x
    have hx := h x
    rw [z,eval_zero] at hx
    rw [eval_zero]
    exact (mul_eq_zero.mp hx.symm).resolve_left ha'.ne'
  · intro z
    -- 反向利用仿射映射的像无限，足以确定一元多项式。
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun x : ℤ => σ*((d:ℤ)*x-c)) := by
      intro x y he
      exact mul_left_cancel₀ hd'.ne' (sub_left_inj.mp (mul_left_cancel₀ hs he))
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨x,rfl⟩
    change eval _ q = eval _ (0 : ℤ[X])
    rw [h x,z,eval_zero,eval_zero,mul_zero]

/-- 逐点仿射恒等式给出一元多项式环中的复合恒等式。 -/
theorem Shift.comp_eq (h : Shift p q d A c σ) :
    q.comp (C (σ*(d:ℤ))*X+C (-(σ*c))) = C (A:ℤ)*p := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_C,eval_mul,eval_C]
  rw [show σ*(d:ℤ)*x + -(σ*c) = σ*((d:ℤ)*x-c) by ring,h]

/-- 把一元整系数多项式的系数嵌入实数域。 -/
noncomputable def asReal (p : ℤ[X]) : ℝ[X] := p.map (Int.castRingHom ℝ)

/-- 系数嵌入不会把非零多项式变为零。 -/
theorem asReal_ne (hp : p ≠ 0) : asReal p ≠ 0 :=
  (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective)).mpr hp

/-- 嵌入实数域后，最低非零次数不变。 -/
theorem asReal_trailing (p : ℤ[X]) : (asReal p).natTrailingDegree = p.natTrailingDegree := by
  have h := Polynomial.eq_rootMultiplicity_map (p := p) (f := Int.castRingHom ℝ)
    (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective) 0
  simpa [asReal,rootMultiplicity_eq_natTrailingDegree'] using h.symm

/-- 平移后在零处的重数等于平移前在 c/d 处的重数。 -/
theorem Shift.multiplicity (h : Shift p q d A c σ)
    (hd : 0 < d) (ha : 0 < A) (hs : σ ≠ 0) :
    q.natTrailingDegree = (asReal p).rootMultiplicity ((c:ℝ)/d) := by
  -- 把复合恒等式映入实数域，以便讨论有理方向 c/d。
  have he := congrArg (Polynomial.map (Int.castRingHom ℝ)) h.comp_eq
  simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,
    Int.cast_natCast,Int.cast_mul,Int.cast_neg] at he
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hs' : (σ : ℝ) ≠ 0 := by exact_mod_cast hs
  -- 对两边取 c/d 处的根重数，仿射代换的斜率非零。
  have hr := congrArg (rootMultiplicity ((c:ℝ)/d)) he
  rw [rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.mpr
    (mul_ne_zero hs' hd'.ne')),rootMultiplicity_C_mul ha'.ne'] at hr
  -- 该方向在新变量中恰为零，重数可改写为最低非零次数。
  have z : (σ:ℝ)*d*((c:ℝ)/d) + -((σ:ℝ)*c) = 0 := by
    rw [mul_assoc,mul_div_cancel₀ _ hd'.ne',add_neg_cancel]
  rw [z,rootMultiplicity_eq_natTrailingDegree'] at hr
  rw [← asReal_trailing q]
  exact hr

/-- 整数幂次平移使各层的横向面多项式满足仿射复合恒等式。 -/
theorem integral_shift (he : ∀ z, value Q (shear d c σ n z) = (A:ℤ)*value P z) (M : ℕ) :
    Shift (face P n 1 M 0) (face Q n 1 M 0) d A c σ := by
  intro x
  -- 沿 (xt^n,t) 代入时，差值 σ(dx−c) 和 t^n 分离。
  have e : scaled Q n 1 (σ*((d:ℤ)*x-c)) 1 = C (A:ℤ) * scaled P n 1 x 1 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_C,scaled_eval,scaled_eval,pow_one,one_mul]
    rw [← he]
    congr 1
    apply Prod.ext
    · dsimp [shear]
      ring
    · rfl
  -- 提取相同的 M 次系数。
  rw [face_eval₀,face_eval₀,e,coeff_C_mul]

/-- 倒数幂次变换把旧纵向面多项式与新横向面多项式联系起来。 -/
theorem reciprocal_shift
    (he : ∀ z : Pt, value Q (shear d c σ k z.swap) = (A:ℤ)*value P z) (M : ℕ) :
    Shift (face P 1 k M 1) (face Q k 1 M 0) d A c σ := by
  intro x
  -- 改用 (t,xt^k) 代入，原来的纵变量成为变换后的横变量。
  have e : scaled Q k 1 (σ*((d:ℤ)*x-c)) 1 = C (A:ℤ) * scaled P 1 k 1 x := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_C,scaled_eval,scaled_eval,pow_one,one_mul]
    rw [← he]
    congr 1
    apply Prod.ext
    · dsimp [shear]
      ring
    · rfl
  -- 比较 M 次系数，此时原面取纵向指数。
  rw [face_eval₀,face_eval₁,e,coeff_C_mul]

/-- 若各层都由同一非退化仿射变换对应，则最高层权重保持不变。 -/
theorem shift_top {a b : ℕ} {i : Fin 2}
    (hn : 0 < n) (hk : 0 < k) (ht : TopLayer P n k M)
    (hd : 0 < d) (ha : 0 < A) (hs : σ ≠ 0) (ha' : 0 < a) (hb : 0 < b)
    (sh : ∀ R, Shift (face P n k R i) (face Q a b R 0) d A c σ) :
    TopLayer Q a b M := by
  have h := (top_iff hn hk i).mp ht
  exact (top_iff ha' hb 0).mpr
    ⟨mt ((sh M).zero_iff hd ha hs).mp h.1,
     fun R hR => ((sh R).zero_iff hd ha hs).mpr (h.2 R hR)⟩

end Conjectures.Goldbach.SectorPacking.Newton
