import Conjectures.Goldbach.AlreadSectorSlope.SectorTubes

/-!
# 宽扇带排除二次及以下次数

若区域包含所有固定斜率的远端，还包含一个方向的水平尾部，则次数不能降到二。
横向二次项为零时存在仿射射线。二次型退化时沿整系数零方向又得到仿射射线。
非退化时选取移动的中点和固定的对称位移，构造两个同值且不同的子格点。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Filter

variable {P : Poly} {S : Set Pt} {m : ℤ} {M : ℕ}

/-- 只要纵向步长为正，任一固定整数起点的等差射线最终都在区域中。 -/
theorem AllSlopes.tail (h : AllSlopes S) (x y a b : ℤ) (hy : 0 < y) :
    ∀ᶠ t : ℤ in atTop, (a+t*x,b+t*y) ∈ S := by
  -- 选定与起点及横向步长有关的斜率常数。
  let c := |a|+|x|+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨V,hV⟩ := eventually_atTop.mp (h (2*c) (by positivity))
  filter_upwards [eventually_ge_atTop (1:ℤ),eventually_ge_atTop (V-b),
    eventually_ge_atTop (-2*b)] with t ht ht' ht''
  have ht₀ : 0 ≤ t := by omega
  have hty : t ≤ t*y := by nlinarith
  -- 充分大的 t 满足纵坐标至少为 t/2，足以控制横坐标。
  apply hV (b+t*y) (by omega)
  calc
    |a+t*x| ≤ |a| + |t*x| := abs_add_le _ _
    _ ≤ c*t := by
      rw [abs_mul,abs_of_nonneg ht₀]
      unfold c
      nlinarith [abs_nonneg a]
    _ ≤ 2*c*(b+t*y) := by
      have he : t ≤ 2*(b+t*y) := by omega
      linarith [mul_le_mul_of_nonneg_left he hc.le]

/-- 单位权重给出的总次数不超过多项式的总次数。 -/
theorem weight_one_le {e : Exponent} (h : e ∈ P.support) : weight 1 1 e ≤ P.totalDegree := by
  have he := MvPolynomial.le_totalDegree h
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at he
  simpa [weight] using he

/-- 两轴权重均为一时，最高层权重恰等于总次数。 -/
theorem TopLayer.total (h : TopLayer P 1 1 M) : P.totalDegree = M := by
  apply le_antisymm
  · unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
    simpa [weight] using h.2 e he
  · obtain ⟨e,he⟩ := h.1
    obtain ⟨hp,hw⟩ := layer_mem.mp he
    exact hw ▸ weight_one_le hp

/-- 把指定横纵次数的系数从支撑中取出，没有该项时取零。 -/
private noncomputable def qcoeff (P : Poly) (i j : ℕ) :=
  ∑ e ∈ P.support, if e 0 = i ∧ e 1 = j then P.coeff e else 0

/-- 次数至多二的二元多项式可写成六项显式二次表达式。 -/
theorem quadratic_shape (hd : P.totalDegree ≤ 2) :
    ∃ a b c d e f : ℤ, ∀ x y : ℤ,
      value P (x,y) = a*x^2 + b*x*y + c*y^2 + d*x + e*y + f := by
  refine ⟨qcoeff P 2 0,qcoeff P 1 1,qcoeff P 0 2,qcoeff P 1 0,qcoeff P 0 1,qcoeff P 0 0,?_⟩
  intro x y
  rw [value_sum]
  simp only [qcoeff,Finset.sum_mul,← Finset.sum_add_distrib]
  -- 总次数限制使每个支撑指数仅有六种可能。
  apply Finset.sum_congr rfl
  intro e he
  have bound := (weight_one_le he).trans hd
  simp only [weight,one_mul] at bound
  rcases (show (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) ∨
    (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 0) by omega) with
    ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩ <;> simp [h0,h1,mul_assoc]

/-- 缺少横向平方项时，在一个水平子格尾部上取值必为仿射，产生矛盾。 -/
private theorem Packed.horizontal (h : Packed P S m) (up : Upward S) (ac : Across S)
    (b c d e f : ℤ)
    (shape : ∀ x y : ℤ, value P (x,y) = b*x*y + c*y^2 + d*x + e*y + f) : False := by
  -- 先选含水平尾部的一行，再在该行取子格起点。
  obtain ⟨σ,hσ,hv⟩ := ac
  obtain ⟨b₀,hb⟩ := eventually_atTop.mp hv
  obtain ⟨y,hy,hby⟩ := multiple_beyond m h.pos b₀
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hb y hby)
  obtain ⟨x,hx,hrx⟩ := multiple_beyond m h.pos r
  have hσm := mul_ne_zero hσ h.pos.ne'
  -- 横向步长取 σm，仿射公差能由显式表达式直接读出。
  refine h.no_affine up (σ*x,y) (σ*m,0) (by simp [hσm])
    ((b*y+d)*σ*m) ?_ ?_
  · intro t ht
    have hm : r ≤ x + t*m := hrx.trans (le_add_of_nonneg_right (mul_nonneg ht h.pos.le))
    simp only [ray,mul_zero,add_zero,show σ*x+t*(σ*m) = σ*(x+t*m) by ring]
    exact ⟨hr _ hm,dvd_mul_of_dvd_right (dvd_add hx (dvd_mul_left m t)) σ,hy⟩
  · intro t _
    simp only [ray,mul_zero,add_zero,shape]
    ring

/-- 二次型退化且横向平方项非零时，构造纵步长为正的整数零方向。 -/
private theorem Packed.radical (h : Packed P S m) (up : Upward S) (wide : AllSlopes S)
    (a b c d e f : ℤ)
    (shape : ∀ x y : ℤ, value P (x,y) = a*x^2 + b*x*y + c*y^2 + d*x + e*y + f)
    (ha : a ≠ 0) (hd : 4*a*c-b^2 = 0) : False := by
  -- 取整数方向 (−abm,2a²m)，纵向分量严格为正。
  let x := (-a*b)*m
  let y := (2*a^2)*m
  have hm := h.pos
  have hy : 0 < y := by unfold y; positivity
  -- 二次型在此方向的值是判别式因子的倍数。
  have hq : a*x^2+b*x*y+c*y^2 = 0 := by
    unfold x y
    linear_combination a^3*m^2*hd
  -- 从完整落入区域的第一段尾部开始，整条射线只剩线性增长。
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (wide.tail x y 0 0 hy)
  refine h.no_affine up (t₀*x,t₀*y) (x,y) (by simp [hy.ne']) (d*x+e*y) ?_ ?_
  · intro t ht'
    have hs := ht (t₀+t) (by omega)
    simp only [zero_add,add_mul] at hs
    refine ⟨hs,?_,?_⟩
    · change m ∣ t₀*x+t*x
      rw [← add_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · change m ∣ t₀*y+t*y
      rw [← add_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro t _
    simp only [ray,shape]
    linear_combination ((t₀+t)^2-t₀^2)*hq

/-- 当位移与中点处的梯度正交时，二次多项式在两个对称点上取值相等。 -/
private theorem polar_equal (a b c d e f U V T g h z t : ℤ)
    (hU : 2*a*U+b*V = z*(b*T+d)) (hV : b*U+2*c*V = z*(2*c*T+e))
    (hgh : h*(b*T+d) = g*(2*c*T+e)) :
    a*(h+t*U)^2 + b*(h+t*U)*(T-g+t*V) + c*(T-g+t*V)^2 + d*(h+t*U) + e*(T-g+t*V) + f =
    a*(-h+t*U)^2 + b*(-h+t*U)*(T+g+t*V) + c*(T+g+t*V)^2 + d*(-h+t*U) + e*(T+g+t*V) + f := by
  linear_combination 2*t*h*hU - 2*t*g*hV + 2*(1+t*z)*hgh

/-- 二次型非退化时，构造两条平行的子格射线，使它们在同一参数处取相同值。 -/
private theorem Packed.polar (h : Packed P S m) (wide : AllSlopes S)
    (a b c d e f : ℤ)
    (shape : ∀ x y : ℤ, value P (x,y) = a*x^2 + b*x*y + c*y^2 + d*x + e*y + f)
    (hd : 4*a*c-b^2 ≠ 0) : False := by
  -- 以 D 表示二次型矩阵行列式的四倍，所有坐标都按子格步长清分母。
  let D := 4*a*c-b^2
  let X := 2*c*d-b*e
  let Y := 2*a*e-b*d
  let T := m*(|D*Y|+1)
  let g := m*(b*T+d)
  let w := m*(2*c*T+e)
  let U := m*(D*X)
  let V := m*(D*(D*T+Y))
  have hm := h.pos
  -- 把起始高度 T 选得足够大，使纵向步长 V 严格为正。
  have hg : 0 < D*(D*T+Y) := by
    have hd' : 1 ≤ D^2 := by
      have : 0 < D^2 := sq_pos_of_ne_zero hd
      omega
    have ht : |D*Y|+1 ≤ T := by
      unfold T
      nlinarith [abs_nonneg (D*Y)]
    have ht' : 0 ≤ T := by linarith [abs_nonneg (D*Y)]
    nlinarith [mul_le_mul_of_nonneg_right hd' ht',neg_le_abs (D*Y)]
  have hv : 0 < V := mul_pos hm hg
  -- 中点为 (tU,T+tV)，其梯度方向不随 t 改变，故可用固定位移 (w,−g)。
  have hU : 2*a*U+b*V = m*D^2*(b*T+d) := by unfold U V X Y D; ring
  have hV : b*U+2*c*V = m*D^2*(2*c*T+e) := by unfold U V X Y D; ring
  have hgw : w*(b*T+d) = g*(2*c*T+e) := by unfold w g; ring
  -- 两条射线同时取充分大的同一参数，再检查各坐标的整除性。
  obtain ⟨t,ht₁,ht₂⟩ := ((wide.tail U V w (T-g) hv).and (wide.tail U V (-w) (T+g) hv)).exists
  have gm : m ∣ g := dvd_mul_right _ _
  have wm : m ∣ w := dvd_mul_right _ _
  have tm : m ∣ T := dvd_mul_right _ _
  have um : m ∣ t*U := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have vm : m ∣ t*V := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  -- 极化恒等式给出两点同值，单射性迫使位移为零。
  have eq := h.inj _ ht₁ ⟨dvd_add wm um,dvd_add (dvd_sub tm gm) vm⟩
    _ ht₂ ⟨dvd_add (dvd_neg.mpr wm) um,dvd_add (dvd_add tm gm) vm⟩
    (by rw [shape,shape]; exact polar_equal a b c d e f U V T g w _ t hU hV hgw)
  simp only [Prod.mk.injEq] at eq
  have eg : g = 0 := by omega
  have ew : w = 0 := by omega
  -- 零位移又会给出 V = 0，与构造矛盾。
  have ev : V = D*(2*a*w-b*g) := by unfold V w g Y D; ring
  rw [ew,eg] at ev
  simp only [mul_zero,sub_zero] at ev
  exact hv.ne' ev

/-- 非负、单射和足够宽的区域共同迫使总次数至少为三。 -/
theorem Packed.broad_degree (h : Packed P S m) (up : Upward S) (side : Side S)
    (wide : AllSlopes S) : 3 ≤ P.totalDegree := by
  by_contra! hlow
  obtain ⟨a,b,c,d,e,f,shape⟩ := quadratic_shape (show P.totalDegree ≤ 2 by omega)
  by_cases ha : a = 0
  · simp only [ha,zero_mul,zero_add] at shape
    exact h.horizontal up side.across b c d e f shape
  by_cases hd : 4*a*c-b^2 = 0
  · exact h.radical up wide a b c d e f shape ha hd
  · exact h.polar wide a b c d e f shape hd

end Conjectures.Goldbach.SectorPacking.Newton
