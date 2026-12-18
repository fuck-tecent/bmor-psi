import Conjectures.Goldbach.AlreadSectorDegree.AngleBasic

/-!
# 任意非空角扇区上的整数模型

这里允许扇区穿过坐标轴，也允许它在标准扇区分解中有多个互相重叠的块。
只需取其中一块，选定一个严格内部的整数方向。任意整数点沿此方向平移后都
最终进入该块。由此得到两条与角度大小无关的结论。

* 在每条平移射线上作一元有理插值，可以把函数值的有理性从扇区推到整个整格。
  再对过原点射线的系数插值，就得到各齐次切片的有理性。
* 整系数仿射函数有非零的整数平移周期。把原点和一个周期向量同时平移进扇区，
  就得到两个相异的同值点，从而排除一次及常数函数。

下文复用已核验斜率命题的射线、齐次切片及整数缩放引理。本题只要求多项式
在扇区的并集上双射，不要求限制到任一单块后仍为满射。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle

open Newton MvPolynomial Filter

variable {S : Set Pt} {f : MvPolynomial (Fin 2) ℝ}

/-- 从任意格点 z 出发，沿方向 w 平移 n 个整数步。 -/
def along (z w : Pt) (n : ℕ) : Pt :=
  (z.1+n*w.1,z.2+n*w.2)

/-- 整线性变换同时作用于起点和方向，不改变射线的整数步数。 -/
theorem Frame.along (A : Frame) (z w : Pt) (n : ℕ) :
    A.act (along z w n)=along (A.act z) (A.act w) n := by
  apply Prod.ext <;> simp only [Angle.along,act] <;> ring

/-- 同一个格方向可使任意指定的起点最终进入给定点集。进入时间可依赖起点。 -/
theorem Covered.direction (hs : Covered S) :
    ∃ w : Pt, ∀ z : Pt, ∀ᶠ n : ℕ in atTop, along z w n ∈ S := by
  refine hs (fun T => ∃ w : Pt, ∀ z : Pt, ∀ᶠ n : ℕ in atTop, along z w n ∈ T) ?_ ?_
  · intro A a hA ha
    -- 先在标准扇区中选严格内部方向，再把它送回原坐标。
    obtain ⟨k,hk⟩ := Conjectures.Goldbach.SectorPacking.direction ha
    refine ⟨A.act (k,1),?_⟩
    intro z
    -- 对任意起点取逆像，两个坐标仍是整数，故可用标准扇区的平移引理。
    filter_upwards [shifted hk (A.inv.act z).1 (A.inv.act z).2] with n hn
    refine ⟨along (A.inv.act z) (k,1) n,hn.inside,?_⟩
    rw [Frame.along,A.right hA]
  · intro U V hu _
    -- 因为只要求最终落在并集中，任选左侧一块的方向就足够。
    obtain ⟨w,hw⟩ := hu
    exact ⟨w,fun z => (hw z).mono (fun _ hn => Or.inl hn)⟩

/-- 扇区中最终取自然数值的一条整数射线，在其任意整数起点处取有理数值。 -/
theorem ray_origin_rational (hf : RealBij f S) (z w : Pt)
    (h : ∀ᶠ n : ℕ in atTop, along z w n ∈ S) :
    ∃ q : ℚ, (q:ℝ)=eval ![(z.1:ℝ),(z.2:ℝ)] f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let R := ray f z.1 z.2 w.1 w.2
  let Q := Polynomial.taylor (N:ℝ) R
  -- 从进入扇区的第一批节点中选取足够多的样本，对平移后的参数插值。
  obtain ⟨q,hq⟩ := CoefficientGrid.interpolate Q 1 (by decide) (by
    intro j _
    obtain ⟨t,ht⟩ := hf.mapsTo (x := along z w (j+N)) (hN _ (Nat.le_add_left _ _))
    change (t:ℝ)=eval ![((along z w (j+N)).1:ℝ),((along z w (j+N)).2:ℝ)] f at ht
    refine ⟨t,?_⟩
    unfold Q R
    rw [Polynomial.taylor_eval,eval_ray]
    simpa [along] using ht)
  -- 在参数 −N 处回代，恰好回到最初的整数点。
  refine ⟨q.eval (-(N:ℚ)),?_⟩
  have he := congrArg (fun p : Polynomial ℝ => p.eval (algebraMap ℚ ℝ (-(N:ℚ)))) hq
  rw [Polynomial.eval_map_apply] at he
  simpa [Q,R,Polynomial.taylor_eval,eval_ray] using he

/-- 在有公共内部方向的点集上双射，保证整张格点网的函数值有理。 -/
theorem Covered.rational_values (hs : Covered S) (hf : RealBij f S) (z : Pt) :
    ∃ q : ℚ, (q:ℝ)=eval ![(z.1:ℝ),(z.2:ℝ)] f := by
  obtain ⟨w,hw⟩ := hs.direction
  exact ray_origin_rational hf z w (hw z)

/-- 在标准斜率 j 的方向上插值，再从射线多项式中提取齐次切片的值。 -/
theorem Covered.slice_rational (hs : Covered S) (hf : RealBij f S) (i : ℕ) :
    ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℝ)=slicePoly f i := by
  -- 整格上的值都已知有理，故取斜率为整数即可，不必再限制射线是否落在原扇区内。
  apply CoefficientGrid.interpolate _ 1 (by decide)
  intro j _
  obtain ⟨q,hq⟩ := CoefficientGrid.interpolate (ray f 0 0 1 j) 1 (by decide) (by
    intro n _
    obtain ⟨r,hr⟩ := hs.rational_values hf (n,(n:ℤ)*j)
    refine ⟨r,?_⟩
    rw [eval_ray]
    simpa using hr)
  -- 横坐标方向取一，因此射线多项式的 i 次系数无需额外缩放。
  refine ⟨q.coeff i,?_⟩
  have h := congrArg (fun Q : Polynomial ℝ => Q.coeff i) hq
  simpa [Polynomial.coeff_map,CoefficientGrid.ray_coefficient f 1 j (by norm_num)] using h

/-- 在对应总次数的齐次切片中读出指定的有理系数。 -/
theorem Covered.coefficient (hs : Covered S) (hf : RealBij f S) (m : Fin 2 →₀ ℕ) :
    ∃ c : ℚ, (c:ℝ) = f.coeff m := by
  classical
  -- 支撑集内的单项式可从总次数对应的齐次切片中恢复，支撑集外的系数为零。
  by_cases hm : m ∈ f.support
  · obtain ⟨q,hq⟩ := hs.slice_rational hf m.degree
    refine ⟨q.coeff (m 1),?_⟩
    have h := congrArg (fun Q : Polynomial ℝ => Q.coeff (m 1)) hq
    simp only [Polynomial.coeff_map] at h
    change (q.coeff (m 1):ℝ) = _ at h
    -- 取第二指数对应的系数，证明支撑集求和中只有指定项会贡献该系数。
    rw [h,slicePoly,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro d _ hdm
      by_cases hd : d.degree = m.degree
      · -- 两个单项式若总次数相同、第二指数也相同，则第一指数相同。
        have hne : d 1 ≠ m 1 := by
          intro he
          apply hdm
          rw [degree_fin2,degree_fin2] at hd
          ext j
          fin_cases j
          · change d 0 = m 0
            omega
          exact he
        rw [ite_eq_left hd,Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hne]
      · simp [hd]
  · exact ⟨0,by simpa using (not_ne_iff.mp (mt mem_support_iff.mpr hm)).symm⟩

/-- 在所有非零系数的有理分母上取乘积，得到同一个正整数 K 和整系数模型。 -/
theorem Covered.model (hs : Covered S) (hf : RealBij f S) :
    ∃ (K : ℕ) (F : MvPolynomial (Fin 2) ℤ), 0 < K ∧
      F.map (Int.castRingHom ℝ) = C (K:ℝ)*f := by
  classical
  -- 只需清除有限支撑集中的分母，故可直接取这些正整数的乘积。
  choose c hc using hs.coefficient hf
  let K := ∏ m ∈ f.support, (c m).den
  have hK : 0 < K := Finset.prod_pos fun m _ => Nat.pos_of_ne_zero (c m).den_ne_zero
  -- 逐个系数写出放大后的整数值，支撑集外任选零。
  have h (m : Fin 2 →₀ ℕ) : ∃ z : ℤ, m ∈ f.support → (z:ℝ) = (K:ℝ)*f.coeff m := by
    by_cases hm : m ∈ f.support
    · obtain ⟨b,hb⟩ : (c m).den ∣ K := Finset.dvd_prod_of_mem (fun j => (c j).den) hm
      refine ⟨b*(c m).num,fun _ => ?_⟩
      have he : ((c m).den:ℝ)*(c m:ℝ) = ((c m).num:ℝ) := by
        exact_mod_cast (c m).den_mul_eq_num
      rw [← hc m,hb]
      push_cast
      rw [← he]
      ring
    · exact ⟨0,fun h' => (hm h').elim⟩
  choose a ha using h
  refine ⟨K,∑ m ∈ f.support, monomial m (a m),hK,?_⟩
  -- 只在右边展开 f。逐项使用上面的整系数等式。
  conv_rhs => rw [as_sum f]
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_monomial,C_mul_monomial]
  exact congrArg (monomial m) (ha m hm)

/-- 非零整数缩放精确地把原值域换成非负整数倍组成的等差数列。 -/
theorem RealBij.scale (hf : RealBij f S) (F : Poly) (K : ℕ) (hK : 0 < K)
    (h : F.map (Int.castRingHom ℝ) = C (K:ℝ)*f) : Bij F S K := by
  have hv (z : Pt) : (value F z:ℝ) = (K:ℝ)*eval ![(z.1:ℝ),(z.2:ℝ)] f :=
    integral_value f F K h _ _
  refine ⟨?_,?_,?_⟩
  · -- 自然数取值 n 变为整数取值 Kn。
    intro z hz
    obtain ⟨n,hn⟩ := hf.mapsTo hz
    change (n:ℝ)=eval ![(z.1:ℝ),(z.2:ℝ)] f at hn
    refine ⟨n,?_⟩
    change (K:ℤ)*n=value F z
    have he := hv z
    rw [←hn] at he
    exact_mod_cast he.symm
  · -- 在实数中消去正因子 K，就可直接调用原来的单射性。
    intro z hz w hw he
    apply hf.injOn hz hw
    apply mul_left_cancel₀ (show (K:ℝ) ≠ 0 by positivity)
    rw [←hv,←hv,he]
  · -- 目标值 Kn 可以沿用原来对应 n 的格点。
    rintro _ ⟨n,rfl⟩
    obtain ⟨z,hz,hn⟩ := hf.surjOn (Set.mem_range_self n)
    change eval ![(z.1:ℝ),(z.2:ℝ)] f=(n:ℝ) at hn
    refine ⟨z,hz,?_⟩
    change value F z=(K:ℤ)*n
    have he := hv z
    rw [hn] at he
    exact_mod_cast he

/-- 次数不超过一时，由原点和两个单位向量处的值恢复整个整仿射函数。 -/
theorem affine_value (F : Poly) (hd : F.totalDegree ≤ 1) (x y : ℤ) :
    value F (x,y) = value F (0,0)+(value F (1,0)-value F (0,0))*x+
      (value F (0,1)-value F (0,0))*y := by
  -- 展开同一支撑集上的各个求值，将等式化为单个单项式上的恒等式。
  simp only [value_sum,←Finset.sum_sub_distrib,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e he
  have h := (le_totalDegree he).trans hd
  change e.degree ≤ 1 at h
  rw [degree_fin2] at h
  -- 只剩常数、第一坐标、第二坐标三种单项式。
  have h₁ : e 0=0 ∧ e 1=0 ∨ e 0=1 ∧ e 1=0 ∨ e 0=0 ∧ e 1=1 := by omega
  rcases h₁ with ⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩ <;> simp [h₂,h₃]

/-- 每个整数仿射函数都有一个非零整数周期，两起点同向平移时仍然同值。 -/
theorem affine_period (F : Poly) (hd : F.totalDegree ≤ 1) :
    ∃ z : Pt, z ≠ (0,0) ∧ ∀ (w : Pt) (n : ℕ),
      value F (along z w n) = value F (along (0,0) w n) := by
  let a := value F (1,0)-value F (0,0)
  let b := value F (0,1)-value F (0,0)
  -- 横向系数为零时用横轴单位向量，否则把梯度旋转直角。
  have h : ∃ z : Pt, z ≠ (0,0) ∧ a*z.1+b*z.2=0 := by
    by_cases ha : a=0
    · exact ⟨(1,0),by simp,by simp [ha]⟩
    · exact ⟨(b,-a),by simp [ha],by dsimp;ring⟩
  obtain ⟨z,hz,hz'⟩ := h
  refine ⟨z,hz,?_⟩
  intro w n
  -- 从同向平移后的函数值之差中消去公共部分，剩下的正是梯度与周期的内积。
  unfold along
  rw [affine_value F hd (z.1+n*w.1) (z.2+n*w.2),
    affine_value F hd (0+n*w.1) (0+n*w.2)]
  unfold a b at hz'
  linarith

/-- 若整数多项式在给定点集上单射，则其总次数至少为二。 -/
theorem Covered.degree_lower (hs : Covered S) (F : Poly) (hi : Set.InjOn (value F) S) :
    2 ≤ F.totalDegree := by
  by_contra! hd
  obtain ⟨z,hz,he⟩ := affine_period F (by omega)
  obtain ⟨w,hw⟩ := hs.direction
  -- 两条射线在同一时刻进入给定集合，因而单射性强迫两条射线的起点相等。
  obtain ⟨n,h₁,h₂⟩ := ((hw z).and (hw (0,0))).exists
  have h := hi h₁ h₂ (he w n)
  apply hz
  simpa [along,Prod.ext_iff] using h

/-- 将扇区整数格点上的实系数双射化为同次数的整数模型，同时排除次数小于二。 -/
theorem integral {S : Set Pt} {f : MvPolynomial (Fin 2) ℝ}
    (hs : Covered S) (hf : RealBij f S) :
    2 ≤ f.totalDegree ∧ ∃ (F : Poly) (K : ℕ), 0 < K ∧ Bij F S K ∧ F.totalDegree = f.totalDegree := by
  obtain ⟨K,F,hK,h⟩ := hs.model hf
  have hb := hf.scale F K hK h
  -- 清分母不改变支撑集，故可以在整数模型上证明次数的下界。
  have he := integral_degree f F K hK h
  exact ⟨(hs.degree_lower F hb.injOn).trans he.le,F,K,hK,hb,he⟩

end Conjectures.Goldbach.SectorPacking.Angle
