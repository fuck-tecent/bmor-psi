import Conjectures.Goldbach.AlreadSectorSlope.SectorBranchInverse

/-!
# 用两条格点行排除多项式反演支

在一条扇区内的整数水平射线上，沿给定同余类向右走。映射的单射性保证
输出值不重，因此反演支的第二坐标等于行高无穷次。改变行高但保留同余类产生矛盾。
-/

namespace Conjectures.Goldbach.SectorPacking.Curve
open Polynomial Filter

/-- 取同余网格内的一条水平半直线，由反演的唯一性确定第二坐标的多项式。 -/
theorem branch_const_row (s : ℝ) (hs : 0 < s) (F : MvPolynomial (Fin 2) ℤ)
    (K : ℕ) (hK : 0 < K)
    (hf : Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![z.1,z.2] F)
      {z | Inside s z.1 z.2} (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (q : ℚ[X]) (a b d : ℤ) (hd : 0 < d)
    (hi : ∀ᶠ n : ℕ in atTop, d ∣ (K:ℤ)*n - MvPolynomial.eval ![a,b] F →
      ∃ x y : ℤ, Inside s x y ∧ MvPolynomial.eval ![x,y] F = (K:ℤ)*n ∧
        q.eval (indexValue K n) = y)
    (u v : ℤ) (huv : Inside s u v) (hu : d ∣ u-a) (hv : d ∣ v-b) :
    q = C (v:ℚ) := by
  -- 固定行高并按模数向右平移，横坐标只增不减，因此整条射线仍在扇区内。
  let X₀ (i : ℕ) := u + d*i
  have hIn (i : ℕ) : Inside s (X₀ i) v := by
    have hx : u ≤ X₀ i := le_add_of_nonneg_right (mul_nonneg hd.le (by positivity))
    exact ⟨huv.1.trans hx,huv.2.1,huv.2.2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hs.le)⟩
  have hval (i : ℕ) : ∃ n : ℕ, (K:ℤ)*n = MvPolynomial.eval ![X₀ i,v] F :=
    hf.mapsTo (x := (X₀ i,v)) (hIn i)
  choose f e using hval
  -- 不同横坐标不能对应同一编号，否则扇区内的单射性会迫使两个格点相同。
  have hinj : Function.Injective f := by
    intro i j h
    have he : (X₀ i,v) = (X₀ j,v) := hf.injOn (x₁ := (X₀ i,v)) (x₂ := (X₀ j,v))
      (hIn i) (hIn j) (by
        change MvPolynomial.eval ![X₀ i,v] F = MvPolynomial.eval ![X₀ j,v] F
        rw [← e i, h, e j])
    have h₁ : u + d*i = u + d*j := congrArg Prod.fst he
    exact Nat.cast_injective (mul_left_cancel₀ hd.ne' (add_left_cancel h₁))
  -- 编号无需单调。单射保证每个有界编号集合只有有限多个原像，故编号趋于无穷。
  have ht := hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  refine branch_frequent_eq q _ (indexValue K ∘ f) ((index_injective K hK).comp hinj)
    (Eventually.frequently ?_)
  filter_upwards [ht.eventually hi] with i hit
  -- 网格上的两坐标仍与基点同余，所以函数值满足调用反演支的同余条件。
  have hx : d ∣ X₀ i - a := by
    rw [show X₀ i - a = (u-a) + d*i by dsimp [X₀]; ring]
    exact dvd_add hu (dvd_mul_right _ _)
  obtain ⟨x,y,hxy,he,hy⟩ := hit (by
    rw [e i]
    exact grid_congruence F _ _ _ _ _ hx hv)
  -- 反演所得格点与这行上的既定格点有相同函数值，单射性迫使第二坐标等于行高。
  have heq : (x,y) = (X₀ i,v) := hf.injOn (x₁ := (x,y)) (x₂ := (X₀ i,v))
    hxy (hIn i) (he.trans (e i))
  have h' : y = v := congrArg Prod.snd heq
  rw [Function.comp_apply,hy,h',eval_C]

/-- 任意两条有理多项式给出的原像在充分大的编号后都不会出现。
适用于任意给定的例外曲线，实际排除过程无需其几何性质。 -/
theorem branch_escape (s : ℝ) (hs : 0 < s) (F H : MvPolynomial (Fin 2) ℤ) (_hH : H ≠ 0)
    (K : ℕ) (hK : 0 < K)
    (hf : Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![z.1,z.2] F)
      {z | Inside s z.1 z.2} (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (p q : ℚ[X]) : ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ, Inside s x y →
      MvPolynomial.eval ![x,y] F = (K:ℤ)*n → MvPolynomial.eval ![x,y] H = 0 →
      p.eval ((K:ℚ)*n) = x → q.eval ((K:ℚ)*n) = y → False := by
  by_contra! h
  -- 若这对支反复命中，即使去掉曲线条件，仍能在同一剩余类上构造最终右逆。
  obtain ⟨a,b,d,hin,hd,hi⟩ := branch_right_inverse s F K hK p q (h.mono (by
    rintro n ⟨x,y,hxy,he,_,hp,hq,_⟩
    exact ⟨x,y,hxy,he,hp,hq⟩))
  have row := branch_const_row s hs F K hK hf q a b d hd hi
  have r₁ := row a b hin (by simp) (by simp)
  -- 向上移一个模数，同时向右移足够多个模数，使新起点兼顾扇区限制与同余条件。
  obtain ⟨k,hk⟩ := exists_nat_gt (1/s)
  have hs' : 1 ≤ s*(k:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hs).mp hk).le
  have hin' : Inside s (a+d*k) (b+d) := by
    refine ⟨add_nonneg hin.1 (mul_nonneg hd.le (by positivity)),add_nonneg hin.2.1 hd.le,?_⟩
    push_cast
    nlinarith [hin.2.2,mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ d by exact_mod_cast hd.le)]
  -- 两条水平射线迫使同一支分别恒等于两个相差正模数的行高。
  have r₂ := row (a+d*k) (b+d) hin' (by simp) (by simp)
  have he : b = b+d := by exact_mod_cast C_injective (r₁.symm.trans r₂)
  omega

end Conjectures.Goldbach.SectorPacking.Curve
