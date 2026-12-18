import Conjectures.Goldbach.AlreadSectorDegree.AngleBasic

/-!
# 在整格扇区的子块上排除有理多项式反演支

斜率题中的反演论证也适用于较弱的值域条件。这里只假设每个格点的值
都是 K 的非负整数倍，并且不同点的值不同。单个子块不必覆盖全部这些倍数。

假设一对有理多项式支在任意大的编号处给出原像。由已有的右逆定理，
某个同余类里的所有充分大编号都能由同一对支反演。取模数相同、行高不同的
两条水平格点射线，单射性将迫使第二支恒等于两个不同的常数。

下文的支、模数和参数约定沿用已核验的斜率题。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle.Lower

open Newton Polynomial Filter

/-- 任一固定的多项式支对，最终都不再给出指定集合中的原像。
允许不同支对使用不同的起始编号。 -/
def Escape (F : Poly) (K : ℕ) (S : Set Pt) : Prop :=
  ∀ p q : ℚ[X], ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, value F z = (K:ℤ)*n →
    p.eval ((K:ℚ)*n) = z.1 → q.eval ((K:ℚ)*n) = z.2 → False

/-- 只用函数值的归属与单射性，证明第二支在一条水平射线上必恒等于该行行高。
射线格点的编号可能不单调，但它们互异，所以仍趋于正无穷。 -/
theorem row {s : ℝ} {F : Poly} {K : ℕ} (hs : 0 < s) (hk : 0 < K)
    (hm : Set.MapsTo (value F) {z | Inside s z.1 z.2} (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (hi : Set.InjOn (value F) {z | Inside s z.1 z.2})
    (q : ℚ[X]) (a b d : ℤ) (hd : 0 < d)
    (right : ∀ᶠ n : ℕ in atTop, d ∣ (K:ℤ)*n-value F (a,b) →
      ∃ x y : ℤ, Inside s x y ∧ value F (x,y) = (K:ℤ)*n ∧
        q.eval (Curve.indexValue K n) = y)
    (u v : ℤ) (huv : Inside s u v) (hu : d ∣ u-a) (hv : d ∣ v-b) :
    q = C (v:ℚ) := by
  -- 每次把横坐标增大 d，既不改变剩余类，也不会越过正斜率的上边界。
  let x (i : ℕ) := u + d*i
  have hrow (i : ℕ) : Inside s (x i) v := by
    have hx : u ≤ x i := le_add_of_nonneg_right (mul_nonneg hd.le (by positivity))
    exact ⟨huv.1.trans hx,huv.2.1,huv.2.2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hs.le)⟩
  -- 逐点从值域包含关系提取编号。两点编号相同就有相同的函数值。
  have hval (i : ℕ) : ∃ n : ℕ, (K:ℤ)*n = value F (x i,v) :=
    hm (x := (x i,v)) (hrow i)
  choose f hf using hval
  have hinj : Function.Injective f := by
    intro i j h
    have he : (x i,v) = (x j,v) := hi (x₁ := (x i,v)) (x₂ := (x j,v)) (hrow i) (hrow j)
      (by rw [← hf i,h,hf j])
    have he' : u + d*i = u + d*j := congrArg Prod.fst he
    exact Nat.cast_injective (mul_left_cancel₀ hd.ne' (add_left_cancel he'))
  -- 单射的自然数序列最终避开每个有限集，因此可以调用尾部的反演结论。
  have ht := hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  refine Curve.branch_frequent_eq q _ (Curve.indexValue K ∘ f) ((Curve.index_injective K hk).comp hinj)
    (Eventually.frequently ?_)
  filter_upwards [ht.eventually right] with i hr
  have hx : d ∣ x i-a := by
    rw [show x i-a = (u-a)+d*i by unfold x; ring]
    exact dvd_add hu (dvd_mul_right _ _)
  -- 整系数求值保持网格同余。得到的反演点在同一扇区内，故只能是原先选取的射线格点。
  obtain ⟨y,z,hyz,he,hz⟩ := hr (by
    rw [hf]
    exact Curve.grid_congruence F _ _ _ _ _ hx hv)
  have hpt : (y,z) = (x i,v) :=
    hi (x₁ := (y,z)) (x₂ := (x i,v)) hyz (hrow i) (he.trans (hf i))
  have hv' : z = v := congrArg Prod.snd hpt
  rw [Function.comp_apply,hz,hv',eval_C]

/-- 两条相差 d 的水平射线给出互斥的行高，故标准扇区内不可能有反复命中的支对。 -/
theorem standard {s : ℝ} {F : Poly} {K : ℕ} (hs : 0 < s) (hk : 0 < K)
    (hm : Set.MapsTo (value F) {z | Inside s z.1 z.2} (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (hi : Set.InjOn (value F) {z | Inside s z.1 z.2}) :
    Escape F K {z | Inside s z.1 z.2} := by
  intro p q
  -- 把反复命中的支对提升为某个同余类上的最终右逆。
  by_contra! h
  obtain ⟨a,b,d,hab,hd,hr⟩ := Curve.branch_right_inverse s F K hk p q (h.mono (by
    rintro n ⟨z,hz,he,hp,hq,_⟩
    exact ⟨z.1,z.2,hz,he,hp,hq⟩))
  have rows := row hs hk hm hi q a b d hd hr
  have h₁ := rows a b hab (by simp) (by simp)
  -- 向上移 d 的同时向右移 d·k，选择 sk≥1 就不会离开扇区。
  obtain ⟨k,hk'⟩ := exists_nat_gt (1/s)
  have hsk : 1 ≤ s*(k:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hs).mp hk').le
  have h₂ : Inside s (a+d*k) (b+d) := by
    refine ⟨add_nonneg hab.1 (mul_nonneg hd.le (by positivity)),add_nonneg hab.2.1 hd.le,?_⟩
    push_cast
    nlinarith [hab.2.2,mul_le_mul_of_nonneg_left hsk (show (0:ℝ) ≤ d by exact_mod_cast hd.le)]
  -- 这两行共享剩余类，但行高相异，无法同时等于第二支。
  have h₃ := rows (a+d*k) (b+d) h₂ (by simp) (by simp)
  have he : b = b+d := by exact_mod_cast C_injective (h₁.symm.trans h₃)
  omega

end Conjectures.Goldbach.SectorPacking.Angle.Lower
