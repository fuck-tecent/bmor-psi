import Conjectures.Goldbach.AlreadSectorSlope.SectorFoundation

/-!
# 扇区上的整数多项式模型

通过原点的射线插值已经给出各齐次切片系数的有理性。
单项式由总次数及第二个变量的指数唯一确定，故可从切片中逐个读回原多项式的系数。
在有限支撑集上统一清除分母后，得到整系数多项式 F 和正整数 K。
此时支撑集及总次数都不变，值域则恰好放大成所有 K 的非负倍数。
-/

namespace Conjectures.Goldbach.SectorPacking

open MvPolynomial

/-- 在对应总次数的齐次切片中读出指定的有理系数。 -/
theorem coefficient_rational (s : ℝ) (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Valid s (fun x y => eval ![x,y] p)) (m : Fin 2 →₀ ℕ) :
    ∃ c : ℚ, (c:ℝ) = p.coeff m := by
  classical
  -- 支撑集内的单项式可从总次数对应的齐次切片中恢复，支撑集外的系数为零。
  by_cases hm : m ∈ p.support
  · obtain ⟨q,hq⟩ := slice_rational p hs hf m.degree
    refine ⟨q.coeff (m 1),?_⟩
    have h := congrArg (fun f : Polynomial ℝ => f.coeff (m 1)) hq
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
theorem integral_model (s : ℝ) (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Valid s (fun x y => eval ![x,y] p)) :
    ∃ (K : ℕ) (F : MvPolynomial (Fin 2) ℤ), 0 < K ∧
      F.map (Int.castRingHom ℝ) = C (K:ℝ)*p := by
  classical
  -- 只需清除有限支撑集中的分母，故可直接取这些正整数的乘积。
  choose c hc using coefficient_rational s p hs hf
  let K := ∏ m ∈ p.support, (c m).den
  have hK : 0 < K := Finset.prod_pos fun m _ => Nat.pos_of_ne_zero (c m).den_ne_zero
  -- 逐个系数写出放大后的整数值，支撑集外任选零。
  have h (m : Fin 2 →₀ ℕ) : ∃ z : ℤ, m ∈ p.support → (z:ℝ) = (K:ℝ)*p.coeff m := by
    by_cases hm : m ∈ p.support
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
  refine ⟨K,∑ m ∈ p.support, monomial m (a m),hK,?_⟩
  -- 只在右边展开 p。逐项使用上面的整系数等式。
  conv_rhs => rw [as_sum p]
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_monomial,C_mul_monomial]
  exact congrArg (monomial m) (ha m hm)

/-- 整数嵌入与非零常数缩放都保持支撑集，故保持总次数。 -/
theorem integral_degree (p : MvPolynomial (Fin 2) ℝ) (F : MvPolynomial (Fin 2) ℤ)
    (K : ℕ) (hK : 0 < K) (h : F.map (Int.castRingHom ℝ) = C (K:ℝ)*p) :
    F.totalDegree = p.totalDegree := by
  have hsupp : F.support = p.support := by
    rw [← support_map_of_injective F (f := Int.castRingHom ℝ) Int.cast_injective,h]
    ext m
    rw [mem_support_iff,mem_support_iff,coeff_C_mul]
    simp [show (K:ℝ) ≠ 0 by exact_mod_cast hK.ne']
  rw [totalDegree,totalDegree,hsupp]

/-- 将两边在同一对整数上求值，得到实数中的精确放缩等式。 -/
theorem integral_value (p : MvPolynomial (Fin 2) ℝ) (F : MvPolynomial (Fin 2) ℤ)
    (K : ℕ) (h : F.map (Int.castRingHom ℝ) = C (K:ℝ)*p) (x y : ℤ) :
    (eval ![x,y] F : ℝ) = (K:ℝ)*eval ![(x:ℝ),(y:ℝ)] p := by
  have he : (Int.castRingHom ℝ) ∘ ![x,y] = ![(x:ℝ),(y:ℝ)] := by
    funext i
    fin_cases i <;> rfl
  change (Int.castRingHom ℝ) (eval ![x,y] F) = _
  rw [map_eval,he,h,map_mul,eval_C]

/-- 把扇区自然数双射换成整数点上的整系数双射，同时保持总次数。 -/
theorem integral_scale (s : ℝ) (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Valid s (fun x y => eval ![x,y] p)) :
    ∃ (K : ℕ) (F : MvPolynomial (Fin 2) ℤ), 0 < K ∧ F.totalDegree = p.totalDegree ∧
      Set.BijOn (fun z : ℤ × ℤ => eval ![z.1,z.2] F) {z | Inside s z.1 z.2}
        (Set.range (fun n : ℕ => (K:ℤ)*n)) := by
  -- 先在实系数多项式环中取得放缩等式，随后把它用于整数格点上的求值。
  obtain ⟨K,F,hK,h⟩ := integral_model s p hs hf
  have hv := integer_valid hs hf
  have he := integral_value p F K h
  have hk : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨K,F,hK,integral_degree p F K hK h,?_,?_,?_⟩
  · -- 每个像点都是 K 的非负整数倍。
    rintro ⟨x,y⟩ hxy
    obtain ⟨n,hn⟩ := hv.mapsTo (x := (x,y)) ((int_sector hs x y).mpr hxy)
    change (n:ℝ) = eval ![(x:ℝ),(y:ℝ)] p at hn
    refine ⟨n,?_⟩
    change (K:ℤ)*n = eval ![x,y] F
    have e := he x y
    rw [← hn] at e
    exact_mod_cast e.symm
  · -- 像相等时在实数中消去非零的 K，应用原双射的单射性。
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv hEq
    change eval ![x,y] F = eval ![u,v] F at hEq
    have e := he x y
    rw [hEq,he] at e
    have he' : eval ![(x:ℝ),(y:ℝ)] p = eval ![(u:ℝ),(v:ℝ)] p := mul_left_cancel₀ hk e.symm
    apply hv.injOn (x₁ := (x,y)) (x₂ := (u,v))
      ((int_sector hs x y).mpr hxy) ((int_sector hs u v).mpr huv)
    exact he'
  · -- 原值 n 的任一整数原像同时给出 K·n 的原像。
    rintro _ ⟨n,rfl⟩
    obtain ⟨⟨x,y⟩,hxy,hn⟩ := hv.surjOn (Set.mem_range_self n)
    change eval ![(x:ℝ),(y:ℝ)] p = (n:ℝ) at hn
    refine ⟨(x,y),(int_sector hs x y).mp hxy,?_⟩
    change eval ![x,y] F = (K:ℤ)*n
    have e := he x y
    rw [hn] at e
    exact_mod_cast e

end Conjectures.Goldbach.SectorPacking
