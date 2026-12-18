import Conjectures.Goldbach.AlreadSectorSlope.SectorBranchGrid

/-!
# 由反复命中的有理支构造最终恒等的反演

先将两坐标和扇区边界各自改写为实多项式的符号条件，再把一次已知的
整数原像沿着公共模数推广。这一论证只使用积分点上的单射性。
-/

namespace Conjectures.Goldbach.SectorPacking.Curve
open Polynomial Filter

/-- 把参数的自然数编号换成对应的有理函数值。 -/
def indexValue (K n : ℕ) : ℚ := (K:ℚ)*n

/-- 正的比例因子保持编号互异。 -/
theorem index_injective (K : ℕ) (hK : 0 < K) : Function.Injective (indexValue K) := by
  intro a b e
  -- 先在有理数域消去非零的比例因子，再利用自然数嵌入的单射性。
  have h := mul_left_cancel₀ (by positivity : (K:ℚ) ≠ 0)
    (show (K:ℚ)*a = (K:ℚ)*b from e)
  exact_mod_cast h

/-- 频繁进入扇区的有理多项式支，最终只要坐标为整数就位于扇区内。 -/
theorem branch_inside (s : ℝ) (K : ℕ) (hK : 0 < K) (p q : ℚ[X])
    (hits : ∃ᶠ n : ℕ in atTop, ∃ x y : ℤ,
      Inside s x y ∧ p.eval (indexValue K n) = x ∧ q.eval (indexValue K n) = y) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ,
      p.eval (indexValue K n) = x → q.eval (indexValue K n) = y → Inside s x y := by
  -- 将参数嵌入实数域。正整数比例因子至少为一，所以参数随编号趋于无穷。
  let T : ℕ → ℝ := fun n => algebraMap ℚ ℝ (indexValue K n)
  have ht : Tendsto T atTop atTop := by
    have h (n : ℕ) : (n:ℝ) ≤ T n := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
      simpa [T,indexValue] using mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
    exact tendsto_atTop_mono h tendsto_natCast_atTop_atTop
  let P := p.map (algebraMap ℚ ℝ)
  let Q := q.map (algebraMap ℚ ℝ)
  -- 有理支嵌入实数域后仍在原参数处取得同一整数值。
  have lift (f : ℚ[X]) (x : ℤ) (n : ℕ) (he : f.eval (indexValue K n) = x) :
      (f.map (algebraMap ℚ ℝ)).eval (T n) = (x:ℝ) := by
    dsimp only [T]
    rw [eval_map_apply,he]
    simp
  -- 把两个坐标非负和斜边约束写成三个实多项式同时非负。
  have hf : ∃ᶠ n in atTop, 0 ≤ P.eval (T n) ∧ 0 ≤ Q.eval (T n) ∧
      0 ≤ (C s * P - Q).eval (T n) := by
    refine hits.mono ?_
    rintro n ⟨x,y,⟨hx,hy,hxy⟩,hp,hq⟩
    simp only [P,Q,eval_sub,eval_mul,eval_C,lift p x n hp,lift q y n hq]
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy,sub_nonneg.mpr hxy⟩
  -- 分别把三个反复成立的符号条件推广到整个尾部，再取共同起点。
  have hp := ht.eventually (branch_sign P ht (hf.mono fun _ h => h.1))
  have hq := ht.eventually (branch_sign Q ht (hf.mono fun _ h => h.2.1))
  have hs := ht.eventually (branch_sign (C s*P-Q) ht (hf.mono fun _ h => h.2.2))
  filter_upwards [hp,hq,hs] with n hx hy hxy
  intro x y h₁ h₂
  simp only [P,Q,eval_sub,eval_mul,eval_C,lift p x n h₁,lift q y n h₂] at hx hy hxy
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hy,sub_nonneg.mp hxy⟩

/-- 同余类内的充分大输入全部由同一多项式支反演。 -/
theorem branch_right_inverse (s : ℝ) (F : MvPolynomial (Fin 2) ℤ)
    (K : ℕ) (hK : 0 < K) (p q : ℚ[X])
    (hits : ∃ᶠ n : ℕ in atTop, ∃ x y : ℤ, Inside s x y ∧
      MvPolynomial.eval ![x,y] F = (K:ℤ)*n ∧
      p.eval (indexValue K n) = x ∧ q.eval (indexValue K n) = y) :
    ∃ a b d : ℤ, Inside s a b ∧ 0 < d ∧
      ∀ᶠ n : ℕ in atTop, d ∣ (K:ℤ)*n - MvPolynomial.eval ![a,b] F →
      ∃ x y : ℤ, Inside s x y ∧ MvPolynomial.eval ![x,y] F = (K:ℤ)*n ∧
        q.eval (indexValue K n) = y := by
  -- 将两支代入原多项式，复合结果在无穷多个不同参数处等于参数本身。
  have heq : branch_composition p q F = X := by
    refine branch_frequent_eq _ _ _ (index_injective K hK) (hits.mono ?_)
    rintro n ⟨x,y,_,he,hp,hq⟩
    rw [branch_specialize p q F _ x y hp hq,he,eval_X]
    simp [indexValue]
  -- 先保证充分大参数处的整数支点都在扇区内，整性则由下方的同余条件保证。
  have hi := branch_inside s K hK p q (hits.mono (by
    rintro n ⟨x,y,hxy,_,hp,hq⟩
    exact ⟨x,y,hxy,hp,hq⟩))
  -- 固定一次实际命中，以两个坐标所需模数的乘积构造共同同余类。
  obtain ⟨m,a,b,hab,he,ha,hb⟩ := hits.exists
  obtain ⟨d,hd,hp⟩ := branch_modulus p
  obtain ⟨e,he',hq⟩ := branch_modulus q
  refine ⟨a,b,d*e,hab,mul_pos hd he',?_⟩
  filter_upwards [hi] with n hn
  rw [he]
  intro h
  have hval (n : ℕ) : (((K:ℤ)*n:ℤ):ℚ) = indexValue K n := by simp [indexValue]
  -- 共同模数的整除关系分别传给两支，从同一基点恢复两个整数坐标。
  obtain ⟨x,hx⟩ := hp ((K:ℤ)*m) ((K:ℤ)*n) a ((dvd_mul_right d e).trans h) (by rwa [hval])
  obtain ⟨y,hy⟩ := hq ((K:ℤ)*m) ((K:ℤ)*n) b ((dvd_mul_left e d).trans h) (by rwa [hval])
  rw [hval] at hx hy
  refine ⟨x,y,hn x y hx hy,?_,hy⟩
  -- 将多项式右逆恒等式特化到新坐标，得到所需的原像等式。
  have ht := branch_specialize p q F _ x y hx hy
  rw [heq,eval_X,← hval] at ht
  exact_mod_cast ht.symm

end Conjectures.Goldbach.SectorPacking.Curve
