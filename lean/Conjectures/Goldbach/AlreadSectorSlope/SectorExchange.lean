import Conjectures.Goldbach.AlreadSectorSlope.SectorCover
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# 交换两轴与斜率归一化

当 n > k 时交换两个坐标，把斜率 n/k 改为 k/n。
正方向 a 对应的新方向为 (1/a)^(k/n)。面上的加权齐次性表明，根和非负性随之传递。
高处的带域比较另用连续性完成，较低的有限行已由坐标直线估计处理。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

/-- 交换二元多项式的两个变量。 -/
noncomputable def swapP (P : Poly) : Poly :=
  MvPolynomial.aeval ![MvPolynomial.X 1,MvPolynomial.X 0] P

/-- 横向面多项式在每个正实数上取非负值。 -/
def PositiveFace (P : Poly) (n k M : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 ≤ (asReal (face P n k M 0)).eval x

variable {P : Poly} {n k M : ℕ} {a : ℝ}

/-- 交换变量和坐标后，多项式点值保持不变。 -/
theorem swap_value (P : Poly) (z : Pt) : value (swapP P) z.swap = value P z := by
  rw [swapP,value_comp]
  simp [value]

/-- 交换两轴保持整格值域中存在完整整倍数列的性质。 -/
theorem Rich.swap (h : Rich P) : Rich (swapP P) := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,fun n => ?_⟩
  obtain ⟨z,hz⟩ := h n
  exact ⟨z.swap,(swap_value P z).trans hz⟩

/-- 交换两轴后的横向面多项式等于原来的纵向面多项式。 -/
theorem face_swap (P : Poly) (n k M : ℕ) :
    face (swapP P) k n M 0 = face P n k M 1 := by
  apply Polynomial.funext
  intro x
  have he : scaled (swapP P) k n x 1 = scaled P n k 1 x := by
    apply Polynomial.funext
    -- 缩放多项式的参数随变量一起交换，再比较相同权重的系数。
    intro t
    rw [scaled_eval,scaled_eval]
    exact swap_value P (1*t^n,x*t^k)
  rw [face_eval₀,face_eval₁,he]

/-- 交换轴和两个权重时，最高层权重不变。 -/
theorem TopLayer.swap (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k) :
    TopLayer (swapP P) k n M := by
  rw [top_iff hk hn 0]
  simp only [face_swap]
  exact (top_iff hn hk 1).mp h

/-- 极限面在 (R^n x,R^k y) 处的值是原值乘 R^M。 -/
theorem TopLayer.dilate (h : TopLayer P n k M) (x y R : ℝ) :
    rescale P n k M 0 0 0 (R^n*x) (R^k*y) = R^M * rescale P n k M 0 0 0 x y := by
  rw [h.limit,h.limit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  -- 每个最高层支撑项都恰好提供同一个因子 R^M。
  intro e he
  have eq : n*e 0+k*e 1 = M := (layer_mem.mp he).2
  rw [← eq,pow_add,pow_mul,pow_mul]
  simp only [Nat.sub_zero,mul_pow]
  ring

/-- 选择合适的正缩放因子，将原方向的面值变为交换后方向的面值。 -/
theorem TopLayer.exchange (h : TopLayer P n k M) (hn : 0 < n)
    (ha : 0 < a) :
    (asReal (face (swapP P) k n M 0)).eval ((1/a)^((k:ℝ)/n)) =
      ((1/a)^(1/(n:ℝ)))^M * (asReal (face P n k M 0)).eval a := by
  -- 以 R = (1/a)^(1/n) 缩放，把原横向参数化为一。
  have hR (d : ℕ) : ((1/a)^(1/(n:ℝ)))^d = (1/a)^((d:ℝ)/n) := by
    rw [← Real.rpow_mul_natCast (by positivity),one_div_mul_eq_div]
  have eq := h.dilate a 1 ((1/a)^(1/(n:ℝ)))
  rw [hR n,hR k,div_self (by positivity : (n:ℝ) ≠ 0),Real.rpow_one,
    one_div,inv_mul_cancel₀ ha.ne',mul_one,h.vertical,h.horizontal] at eq
  rw [face_swap,one_div]
  exact eq

/-- 对正方向先后作两次互为倒数的幂次变换，可恢复原方向。 -/
theorem invert_twice (hn : 0 < n) (hk : 0 < k) (ha : 0 < a) :
    (1/((1/a)^((n:ℝ)/k)))^((k:ℝ)/n) = a := by
  rw [one_div,one_div,Real.inv_rpow ha.le,inv_inv,← Real.rpow_mul ha.le,
    div_mul_div_cancel₀ (by positivity : (k:ℝ) ≠ 0),div_self (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_one]

/-- 正半轴上的面非负性在交换两轴后仍然成立。 -/
theorem PositiveFace.swap (pos : PositiveFace P n k M)
    (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k) : PositiveFace (swapP P) k n M := by
  intro b hb
  have ha : 0 < (1/b)^((n:ℝ)/k) := by positivity
  have eq := h.exchange hn ha
  rw [invert_twice hn hk hb] at eq
  rw [eq]
  exact mul_nonneg (by positivity) (pos _ ha)

/-- 原方向为根时，交换后的对应方向仍为根。 -/
theorem TopLayer.swap_root (h : TopLayer P n k M) (hn : 0 < n)
    (ha : 0 < a) (hr : (asReal (face P n k M 0)).IsRoot a) :
    (asReal (face (swapP P) k n M 0)).IsRoot ((1/a)^((k:ℝ)/n)) := by
  rw [Polynomial.IsRoot.def] at hr ⊢
  rw [h.exchange hn ha,hr,mul_zero]

/-- 在正象限上，交换两轴得到的归一化比值可写成原比值的倒数幂。 -/
theorem invert_ratio (hn : 0 < n) (hk : 0 < k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1/(x/y^((n:ℝ)/k)))^((k:ℝ)/n) = y/x^((k:ℝ)/n) := by
  rw [one_div,inv_div,Real.div_rpow (by positivity) hx.le,← Real.rpow_mul hy.le,
    div_mul_div_cancel₀ (by positivity : (k:ℝ) ≠ 0),div_self (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_one]

/-- 交换坐标后的带域估计可由整数单射拉回，得到原正方向上的局部估计。 -/
theorem Near.exchange (hn : 0 < n) (hk : 0 < k) (ha : 0 < a)
    (h : Near (swapP P) Set.univ ((k:ℝ)/n) ((1/a)^((k:ℝ)/n))) :
    Near P Set.univ ((n:ℝ)/k) a := by
  -- 先去掉交换后带域的纵向高度要求，低行由有限条直线处理。
  have pos := h.mono (Set.subset_univ {z : Pt | 0 < z.2})
  obtain ⟨δ,hd,hs⟩ := pos.local (fun _ hz => hz)
  -- 倒数幂函数在正方向连续，故可在原方向选择统一的小半径。
  let g : ℝ → ℝ := fun x => (1/x)^((k:ℝ)/n)
  have hg : ContinuousAt g a := by unfold g; fun_prop (disch := positivity)
  obtain ⟨ε,he,hg'⟩ := Metric.continuousAt_iff.mp hg δ hd
  -- 交换坐标保持基数和函数值，剩余工作只需逐点验证比值条件。
  refine ⟨ε,1,he,le_rfl,swap_chart.transfer ?_ (A := 1) one_pos
    (fun z => by simp [swap_value]) hs⟩
  intro z hz
  obtain ⟨_,hx,hy,ht⟩ := hz
  have hy' : (0:ℝ) < z.2 := by linarith
  have hx' : (0:ℝ) < z.1 := by exact_mod_cast hx
  have eq := hg' (x := (z.1:ℝ)/(z.2:ℝ)^((n:ℝ)/k)) (by rwa [Real.dist_eq])
  unfold g at eq
  rw [Real.dist_eq,invert_ratio hn hk hx' hy'] at eq
  exact ⟨hx,eq,show 0 < z.2 by exact_mod_cast hy'⟩

end Conjectures.Goldbach.SectorPacking.Newton
