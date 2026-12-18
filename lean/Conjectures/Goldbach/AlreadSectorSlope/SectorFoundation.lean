import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange

/-!
# 扇区双射的低次基础

用两条整方向的有限差分把二次式化成整系数模型。单射性强迫二次部分退化，
而非负值域使它在每条非零格点射线上为正。比较同一三角形的格点数与
自然数像的个数，可以精确求出二次主项，进而推出斜率有理。

本模块保留整数扇区的表示和射线限制，供高次情形的整系数化与曲线计数使用。
-/

namespace Conjectures.Goldbach.SectorPacking

open Filter

/-- 用不等式刻画第一象限内含边界的整数扇区。 -/
def Inside (s : ℝ) (x y : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ (y : ℝ) ≤ s * x

/-- 用严格不等式刻画扇区内部的整数方向。 -/
def Strict (s : ℝ) (x y : ℤ) : Prop :=
  0 < (x : ℝ) ∧ 0 < (y : ℝ) ∧ (y : ℝ) < s * x

/-- 内部整数点当然属于含边界的整数扇区。 -/
theorem Strict.inside {s : ℝ} {x y : ℤ} (h : Strict s x y) : Inside s x y :=
  ⟨by exact_mod_cast h.1.le, by exact_mod_cast h.2.1.le, h.2.2.le⟩

/-- 在原点中心作非负整数倍伸缩时，整数点仍在扇区中。 -/
theorem Inside.scale {s : ℝ} {x y : ℤ} (h : Inside s x y) (n : ℤ) (hn : 0 ≤ n) :
    Inside s (n*x) (n*y) := by
  refine ⟨mul_nonneg hn h.1, mul_nonneg hn h.2.1, ?_⟩
  push_cast
  have h' := mul_le_mul_of_nonneg_left h.2.2 (Int.cast_nonneg hn)
  linarith

/-- 自然数嵌入实数后最终大于任何固定的实数。 -/
theorem bigReal (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)

/-- 给任意整数起点加上足够大的内部方向倍数，所得点必在扇区内部。 -/
theorem shifted {s : ℝ} {u v : ℤ} (h : Strict s u v) (x y : ℤ) :
    ∀ᶠ n : ℕ in atTop, Strict s (x+n*u) (y+n*v) := by
  filter_upwards [bigReal (-x / (u : ℝ)), bigReal (-y / (v : ℝ)),
    bigReal (((y : ℝ)-s*x)/(s*u-v))] with n hx hy hz
  have h1 := (div_lt_iff₀ h.1).mp hx
  have h2 := (div_lt_iff₀ h.2.1).mp hy
  have h3 := (div_lt_iff₀ (sub_pos.mpr h.2.2)).mp hz
  unfold Strict
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 当斜率为正时，总能找到形如 (k,1) 的严格内部方向。 -/
theorem direction {s : ℝ} (hs : 0 < s) : ∃ k : ℕ, Strict s k 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / s)
  have hpos : 0 < (k : ℝ) := lt_trans (by positivity : 0 < 1 / s) hk
  have h1 := (div_lt_iff₀ hs).mp hk
  refine ⟨k, ?_⟩
  unfold Strict
  push_cast
  exact ⟨hpos, by norm_num, by linarith⟩

/-- 去掉常数项的二元二次多项式，允许在实数和整数上使用同一表达式。 -/
def form {R : Type} [CommRing R] (a b c d e x y : R) : R :=
  a*x^2 + b*x*y + c*y^2 + d*x + e*y

/-- 整系数二次式在整数扇区内不把两个不同点映到同一个值。 -/
def IntInj (s : ℝ) (a b c d e : ℤ) : Prop :=
  ∀ x y z w : ℤ, Inside s x y → Inside s z w →
    form a b c d e x y = form a b c d e z w → x = z ∧ y = w

/-- 整系数二次式在整数扇区上有统一下界 −g。 -/
def Lower (s : ℝ) (a b c d e g : ℤ) : Prop :=
  ∀ x y : ℤ, Inside s x y → -g ≤ form a b c d e x y

variable {s : ℝ} {a b c d e g : ℤ}

/-- 若二次式在整数扇区上单射，则其 Hessian 矩阵的行列式为零。 -/
theorem singular (hs : 0 < s) (hi : IntInj s a b c d e) :
    4*a*c = b^2 := by
  by_contra bad
  -- 假设 Hessian 行列式 Δ 非零，先把内部方向放大 Δ² 倍。
  let Δ := 4*a*c - b^2
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr bad
  obtain ⟨k, hk⟩ := direction hs
  have hdir : Strict s (Δ^2 * k) (Δ^2 * 1) := by
    have hpos : 0 < (Δ : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hΔ)
    unfold Strict at *
    rw [Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_pow]
    refine ⟨mul_pos hpos hk.1, mul_pos hpos hk.2.1, ?_⟩
    linarith [mul_lt_mul_of_pos_left hk.2.2 hpos]
  obtain ⟨n, hn⟩ := (shifted hdir (2*c*d-b*e) (2*a*e-b*d)).exists
  -- 在整点 (x,y) 处取梯度 (u,v)，再用 Hessian 的伴随矩阵构造方向 (i,j)。
  let x := (n:ℤ) * Δ * k
  let y := (n:ℤ) * Δ
  let u := 2*a*x + b*y + d
  let v := b*x + 2*c*y + e
  let i := 2*c*u-b*v
  let j := 2*a*v-b*u
  have hij : Strict s i j := by
    have h1 : i = 2*c*d-b*e + n*(Δ^2 * k) := by
      dsimp [i,u,v,x,y,Δ]
      ring
    have h2 : j = 2*a*e-b*d + n*(Δ^2 * 1) := by
      dsimp [j,u,v,x,y,Δ]
      ring
    rwa [h1,h2]
  -- 从同一中心向两侧分别偏移 (v,−u)，沿 (i,j) 平移到扇区内部。
  obtain ⟨t, h₁, h₂⟩ := ((shifted hij (x+v) (y-u)).and (shifted hij (x-v) (y+u))).exists
  have eq : form a b c d e (x+v+t*i) (y-u+t*j) = form a b c d e (x-v+t*i) (y+u+t*j) := by
    dsimp [form,i,j,u,v]
    ring
  -- 两点函数值相同，单射性迫使梯度为零，与新方向在扇区内部矛盾。
  obtain ⟨h3,h4⟩ := hi _ _ _ _ h₁.inside h₂.inside eq
  have hu : u = 0 := by omega
  have hv : v = 0 := by omega
  have hz : i = 0 := by rw [show i = 2*c*u-b*v from rfl, hu, hv]; ring
  have hpos := hij.1
  simp [hz] at hpos

/-- 将整点的伸缩参数提出，分离二次项与一次项。 -/
private theorem qscale (a b c d e x y t : ℤ) :
    form a b c d e (t*x) (t*y) =
      t * (t*(a*x^2+b*x*y+c*y^2)+(d*x+e*y)) := by
  unfold form
  ring

/-- 单射且下有界的二次式，其二次齐次部分在每条非零扇区格点射线上严格为正。 -/
theorem positive_ray (hs : 0 < s) (hi : IntInj s a b c d e)
    (hg : 0 ≤ g) (hl : Lower s a b c d e g)
    (u v : ℤ) (h : Inside s u v) (hu : 0 < u) :
    0 < a*u^2+b*u*v+c*v^2 := by
  let A := a*u^2+b*u*v+c*v^2
  let D := d*u+e*v
  have scale (t : ℤ) (ht : 0 ≤ t) : -g ≤ t*(t*A+D) := by
    have hh := hl _ _ (h.scale t ht)
    rw [qscale] at hh
    exact hh
  -- 若齐次二次项为负，大倍数处的取值会低于固定下界。
  have nonneg : 0 ≤ A := by
    by_contra! hneg
    have habs := abs_nonneg D
    have hle := le_abs_self D
    let t := g + |D| + 1
    have ht : g < t := by dsimp [t]; omega
    have htD : D < t := by dsimp [t]; omega
    have hA : A ≤ -1 := by omega
    have hh : t*A+D ≤ -1 := by nlinarith [mul_le_mul_of_nonneg_left hA (by omega : 0 ≤ t)]
    have hb := scale t (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hh (by omega : 0 ≤ t)]
  change 0 < A
  by_contra! ha
  have ha0 : A = 0 := by omega
  -- 若二次项为零，则一次项必须为正，否则取值无下界或与原点碰撞。
  have hD : 0 < D := by
    by_contra! hD
    have h1 := scale (g+1) (by omega)
    rw [ha0] at h1
    have hz : D = 0 := by
      by_contra bad
      have hneg : D ≤ -1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ g+1)]
    have he : form a b c d e u v = form a b c d e 0 0 := by
      change a*u^2+b*u*v+c*v^2 = 0 at ha0
      change d*u+e*v = 0 at hz
      unfold form
      linarith
    have heq := hi u v 0 0 h (by simp [Inside]) he
    omega
  -- 将任意格点放大 D 的倍数，其函数值恰落入原射线给出的等差数列。
  let N := (g+1)*D
  have hN : g < N := by dsimp [N]; nlinarith
  have hNp : 0 < N := by omega
  have dep (x y : ℤ) (hxy : Inside s x y) : u*y = v*x := by
    let Z := N*(a*x^2+b*x*y+c*y^2)+(d*x+e*y)
    have hZ : 0 ≤ Z := by
      have h1 := hl _ _ (hxy.scale N hNp.le)
      rw [qscale] at h1
      change -g ≤ N*Z at h1
      by_contra! hbad
      have h2 : Z ≤ -1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h2 hNp.le]
    let t := (g+1)*Z
    have ht : 0 ≤ t := mul_nonneg (by omega) hZ
    have he : form a b c d e (t*u) (t*v) = form a b c d e (N*x) (N*y) := by
      rw [qscale, qscale]
      change t*(t*A + D) = N*Z
      rw [ha0]
      dsimp [t,N]
      ring
    obtain ⟨ex,ey⟩ := hi _ _ _ _ (h.scale t ht) (hxy.scale N hNp.le) he
    apply mul_left_cancel₀ hNp.ne'
    calc
      N * (u*y) = u*(N*y) := by ring
      _ = v*(N*x) := by rw [← ey, ← ex]; ring
      _ = N*(v*x) := by ring
  -- 单射性会迫使横轴和严格内部方向均与原方向共线。
  have h0 := dep 1 0 (by simp [Inside,hs.le])
  obtain ⟨k,hk⟩ := direction hs
  have h1 := dep k 1 hk.inside
  have hv : v = 0 := by linarith
  simp [hv] at h1
  omega

/-- 结合横轴和潜在零方向，得到 a 正、判别式为零，且 2a+sb 为正。 -/
theorem axis (hs : 0 < s) (hi : IntInj s a b c d e)
    (hg : 0 ≤ g) (hl : Lower s a b c d e g) :
    0 < a ∧ 4*a*c = b^2 ∧ 0 < 2*(a : ℝ)+s*b := by
  have hA : 0 < a := by
    simpa using positive_ray hs hi hg hl 1 0 (by simp [Inside,hs.le]) (by norm_num)
  have hsing := singular hs hi
  refine ⟨hA, hsing, ?_⟩
  by_contra! bad
  have hpos : 0 < (a : ℝ) := by exact_mod_cast hA
  have hb : b < 0 := by
    by_contra! hn
    have hb' : 0 ≤ (b : ℝ) := Int.cast_nonneg hn
    linarith [mul_nonneg hs.le hb']
  -- 若 2a+sb 非正，退化二次型的零方向 (−b,2a) 就在扇区里。
  have hc : Inside s (-b) (2*a) := by
    refine ⟨by omega, by omega, ?_⟩
    push_cast
    linarith
  have he := positive_ray hs hi hg hl (-b) (2*a) hc (by omega)
  linarith [congrArg (fun z : ℤ => a*z) hsing]

end Conjectures.Goldbach.SectorPacking

namespace Conjectures.Goldbach.SectorPacking

open MvPolynomial

/-- 函数可写成总次数至多二的二元多项式，常数项单独保留。 -/
def IsQuad (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d e g : ℝ, ∀ x y : ℝ, F x y = form a b c d e x y + g

/-- 原始双射假设的函数形式，定义域为给定斜率下方的自然数点。 -/
def Valid (s : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  Set.BijOn (fun z : ℕ × ℕ => F z.1 z.2)
    {z | (z.2 : ℝ) ≤ s * z.1} (Set.range (Nat.cast : ℕ → ℝ))

/-- 总次数至多二时，将多元多项式逐单项式归入六个可能的项。 -/
theorem evaluated_quad (p : MvPolynomial (Fin 2) ℝ) (hd : p.totalDegree ≤ 2) :
    IsQuad (fun x y => eval ![x,y] p) := by
  classical
  have base (m : Fin 2 →₀ ℕ) (hm : m ∈ p.support) :
      IsQuad (fun x y => eval ![x,y] (monomial m (p.coeff m))) := by
    have h := (le_totalDegree hm).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
    change m 0 + m 1 ≤ 2 at h
    have em (x y : ℝ) :
        eval ![x,y] (monomial m (p.coeff m)) = p.coeff m * (x^(m 0) * y^(m 1)) := by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      rfl
    simp_rw [em]
    -- 列出总次数不超过二的全部指数对。
    have six : m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 ∨
        m 0 = 2 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 1 ∨ m 0 = 0 ∧ m 1 = 2 := by omega
    rcases six with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · refine ⟨0,0,0,0,0,p.coeff m,?_⟩
      simp [form,h₁,h₂]
    · refine ⟨0,0,0,p.coeff m,0,0,?_⟩
      simp [form,h₁,h₂]
    · refine ⟨0,0,0,0,p.coeff m,0,?_⟩
      simp [form,h₁,h₂]
    · refine ⟨p.coeff m,0,0,0,0,0,?_⟩
      simp [form,h₁,h₂]
    · refine ⟨0,p.coeff m,0,0,0,0,?_⟩
      simp [form,h₁,h₂,mul_assoc]
    · refine ⟨0,0,p.coeff m,0,0,0,?_⟩
      simp [form,h₁,h₂]
  -- 对有限支撑集归纳，逐项累加六个实系数。
  have add (T : Finset (Fin 2 →₀ ℕ)) (ht : T ⊆ p.support) :
      IsQuad (fun x y => ∑ m ∈ T, eval ![x,y] (monomial m (p.coeff m))) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨0,0,0,0,0,0,by simp [form]⟩
    | @insert m T hm ih =>
      obtain ⟨a,b,c,d,e,g,h⟩ := base m (ht (Finset.mem_insert_self m T))
      obtain ⟨a',b',c',d',e',g',h'⟩ := ih (fun i hi => ht (Finset.mem_insert_of_mem hi))
      refine ⟨a+a',b+b',c+c',d+d',e+e',g+g',fun x y => ?_⟩
      dsimp only at h h' ⊢
      rw [Finset.sum_insert hm, h, h']
      unfold form
      ring
  rw [as_sum p]
  simpa only [map_sum] using add p.support (Finset.Subset.refl _)

variable {s : ℝ} {F : ℝ → ℝ → ℝ}

/-- 合法自然数输入的输出等于某个自然数在实数中的像。 -/
theorem Valid.number (hf : Valid s F) (x y : ℕ) (h : (y : ℝ) ≤ s*x) :
    ∃ n : ℕ, F x y = n := by
  obtain ⟨n,hn⟩ := hf.1 (show (x,y) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ s*z.1} from h)
  exact ⟨n,hn.symm⟩

/-- 在行列式为一的整数基底上取六个样本，得到去常数并倍增后的整数系数。 -/
theorem interpolate (hs : 0 < s) (hf : Valid s F) (hq : IsQuad F) :
    ∃ a b c d e : ℤ, ∀ x y : ℝ, 2*(F x y - F 0 0) =
      form (a : ℝ) b c d e x y := by
  obtain ⟨k,hk⟩ := direction hs
  have hk' : 1 ≤ s*(k:ℝ) := by exact_mod_cast hk.2.2.le
  -- 在由 (1,0)、(k,1) 张成的整数基底上读取六个函数值。
  obtain ⟨z₀,h₀⟩ := hf.number 0 0 (by simp)
  obtain ⟨z₁,h₁⟩ := hf.number 1 0 (by simp [hs.le])
  obtain ⟨z₂,h₂⟩ := hf.number 2 0 (by push_cast; positivity)
  obtain ⟨z₃,h₃⟩ := hf.number k 1 (by simpa using hk')
  obtain ⟨z₄,h₄⟩ := hf.number (k+1) 1 (by push_cast; linarith)
  obtain ⟨z₅,h₅⟩ := hf.number (k*2) 2 (by push_cast; linarith)
  push_cast at h₀ h₁ h₂ h₃ h₄ h₅
  -- 沿基向量的二阶差分确定纯二次项，混合差分确定交叉项。
  let A : ℤ := z₂ - 2*(z₁:ℤ) + z₀
  let B : ℤ := 2*((z₄:ℤ)-z₁-z₃+z₀)
  let C : ℤ := z₅ - 2*(z₃:ℤ) + z₀
  let D : ℤ := 2*((z₁:ℤ)-z₀)-A
  let E : ℤ := 2*((z₃:ℤ)-z₀)-C
  obtain ⟨a,b,c,d,e,g,hf'⟩ := hq
  have localForm (x y : ℝ) : 2*(F (x+k*y) y - F 0 0) =
      form (A : ℝ) B C D E x y := by
    dsimp [A,B,C,D,E]
    push_cast
    rw [← h₅, ← h₄, ← h₃, ← h₂, ← h₁, ← h₀]
    simp only [hf', form]
    ring
  -- 把新基底换回标准坐标，整数系数性质保留。
  refine ⟨A,B-2*A*k,C+A*(k:ℤ)^2-B*k,D,E-D*k,fun x y => ?_⟩
  have hh := localForm (x-k*y) y
  rw [sub_add_cancel] at hh
  rw [hh]
  unfold form
  push_cast
  ring

/-- 把双射条件传给整系数二次式，汇总正性、退化关系和取值公式。 -/
theorem integral_data (hs : 0 < s) (hf : Valid s F) (hq : IsQuad F) :
    ∃ a b c d e : ℤ, 0 < a ∧ 4*a*c = b^2 ∧ 0 < 2*(a : ℝ)+s*b ∧
      ∀ x y : ℝ, 2*(F x y - F 0 0) = form (a : ℝ) b c d e x y := by
  obtain ⟨a,b,c,d,e,h⟩ := interpolate hs hf hq
  obtain ⟨n₀,h₀⟩ := hf.number 0 0 (by simp)
  push_cast at h₀
  have val (x y : ℤ) :
      ((form a b c d e x y : ℤ) : ℝ) = 2*(F x y - n₀) := by
    rw [← h₀, h]
    unfold form
    push_cast
    rfl
  -- 扇区坐标非负，所以取自然数后再嵌入实数不改变原值。
  have compat (x y : ℤ) (hx : Inside s x y) :
      (y.toNat : ℝ) ≤ s*x.toNat ∧ (x.toNat : ℝ) = x ∧ (y.toNat : ℝ) = y := by
    have h1 : (x.toNat : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx.1
    have h2 : (y.toNat : ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg hx.2.1
    exact ⟨by rw [h1,h2]; exact hx.2.2,h1,h2⟩
  -- 用给定双射的单射性排除整数模型中的碰撞。
  have hi : IntInj s a b c d e := by
    intro x y z w hxy hzw he
    obtain ⟨p,px,py⟩ := compat x y hxy
    obtain ⟨q,qz,qw⟩ := compat z w hzw
    have eq : F x.toNat y.toNat = F z.toNat w.toNat := by
      rw [px,py,qz,qw]
      have h₁ := val x y
      rw [he, val z w] at h₁
      linarith
    have h₁ : (x.toNat,y.toNat) = (z.toNat,w.toNat) :=
      @hf.2.1 (x.toNat,y.toNat) p (z.toNat,w.toNat) q eq
    rw [Prod.mk.injEq] at h₁
    obtain ⟨h₂,h₃⟩ := h₁
    obtain ⟨h₄,h₅,_⟩ := hxy
    obtain ⟨h₆,h₇,_⟩ := hzw
    omega
  -- 原函数值非负，去常数倍增后仍有显式下界。
  have hl : Lower s a b c d e (2*n₀) := by
    intro x y hxy
    obtain ⟨p,px,py⟩ := compat x y hxy
    obtain ⟨n,hn⟩ := hf.number _ _ p
    rw [px,py] at hn
    have hm : -((2 : ℝ)*n₀) ≤ ((form a b c d e x y : ℤ) : ℝ) := by
      rw [val,hn]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hm
  obtain ⟨h₁,h₂,h₃⟩ := axis hs hi (by omega) hl
  exact ⟨a,b,c,d,e,h₁,h₂,h₃,h⟩

open Finset

/-- 三角形在纵坐标 j 处对应的整数横坐标区间。 -/
noncomputable def row (s β γ : ℝ) (n j : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(j:ℝ)/s⌉₊ ⌊γ*n-β*j⌋₊

/-- 用按行的依赖对枚举截断三角形中的全部格点，第一分量为纵坐标。 -/
noncomputable def triangle (s β γ : ℝ) (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (n+1)).sigma (row s β γ n)

variable {s β γ : ℝ}

/-- 当 γ=1/s+β 时，每行实区间的长度等于 γ(n−j)。 -/
theorem width_eq (he : γ = 1/s+β) (n j : ℕ) :
    γ*n-β*j-j/s = γ*((n:ℝ)-j) := by
  rw [he]
  ring

/-- 对 0≤j≤n，行区间的左端不超过右端。 -/
theorem width_le (he : γ = 1/s+β) (hg : 0 < γ) (n j : ℕ) (hj : j ≤ n) :
    j/s ≤ γ*n-β*j := by
  have h := sub_nonneg.mpr (Nat.cast_le.mpr hj : (j:ℝ) ≤ n)
  exact sub_nonneg.mp (by rw [width_eq he]; exact mul_nonneg hg.le h)

/-- 扇区条件推出 γy≤x+βy，可用线性坐标控制纵坐标。 -/
theorem gamma_le (hs : 0 < s) (he : γ = 1/s+β) {x y : ℝ} (hx : y ≤ s*x) :
    γ*y ≤ x+β*y := by
  have h := (div_le_iff₀ hs).mpr (show y ≤ x*s by rwa [mul_comm x s])
  rw [he, add_mul, one_div, ← div_eq_inv_mul]
  gcongr

/-- 三角形中的点恰为满足扇区条件及 x+βy≤γn 的自然数点。 -/
theorem mem_triangle (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ)
    (n : ℕ) (z : Σ _ : ℕ, ℕ) :
    z ∈ triangle s β γ n ↔ (z.1:ℝ) ≤ s*z.2 ∧ (z.2:ℝ)+β*z.1 ≤ γ*n := by
  rw [triangle, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, row, Finset.mem_Icc,
    Nat.ceil_le, div_le_iff₀ hs, mul_comm _ s]
  constructor
  · rintro ⟨hj,h₁,h₂⟩
    have hu := (show 0 ≤ (z.1:ℝ)/s by positivity).trans (width_le he hg n _ hj)
    exact ⟨h₁, le_sub_iff_add_le.mp ((Nat.cast_le.mpr h₂).trans (Nat.floor_le hu))⟩
  · rintro ⟨h₁,h₂⟩
    have hj := le_of_mul_le_mul_left ((gamma_le hs he h₁).trans h₂) hg
    exact ⟨Nat.cast_le.mp hj,h₁,Nat.le_floor (le_sub_iff_add_le.mpr h₂)⟩

/-- 单行的整数点数与实区间长度之差至多一。 -/
theorem row_card (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ) (n j : ℕ) (hj : j ≤ n) :
    γ*((n:ℝ)-j)-1 ≤ (row s β γ n j).card ∧
      ((row s β γ n j).card:ℝ) ≤ γ*((n:ℝ)-j)+1 := by
  have hl : 0 ≤ (j:ℝ)/s := by positivity
  have hw := width_le he hg n j hj
  have hu := hl.trans hw
  -- 先控制取整造成的行端点偏移，保证自然数减法可以准确转为实数减法。
  have hround : ⌈(j:ℝ)/s⌉₊ ≤ ⌊γ*n-β*j⌋₊+1 := by
    rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    exact hw.trans (Nat.lt_floor_add_one _).le
  rw [row, Nat.card_Icc, Nat.cast_sub hround, Nat.cast_add, Nat.cast_one,
    ← width_eq he]
  constructor <;> linarith [Nat.floor_le hu, Nat.lt_floor_add_one (γ*n-β*j),
    Nat.le_ceil ((j:ℝ)/s), Nat.ceil_lt_add_one hl]

/-- 将各行误差求和，得到三角形格点数的二次主项与线性误差。 -/
theorem triangle_card (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ) (n : ℕ) :
    γ*n*(n+1)/2-((n:ℝ)+1) ≤ (triangle s β γ n).card ∧
      ((triangle s β γ n).card:ℝ) ≤ γ*n*(n+1)/2+((n:ℝ)+1) := by
  have hid := Finset.sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at hid
  have hid' : (∑ j ∈ range (n+1), (j:ℝ))*2 = (n+1 : ℝ)*n := by
    have hreal := congrArg (Nat.cast : ℕ → ℝ) hid
    push_cast at hreal
    exact hreal
  -- 将行长 γ(n−j) 求和，提取二次主项。
  have hmain : (∑ j ∈ range (n+1), γ*((n:ℝ)-j)) = γ*n*(n+1)/2 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith [congrArg (fun r : ℝ => γ*r) hid']
  -- 对每一行使用误差至多一的估计。
  have hr (j : ℕ) (hj : j ∈ range (n+1)) :=
    row_card hs he hg n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h₁ := Finset.sum_le_sum (fun j hj => (hr j hj).1)
  have h₂ := Finset.sum_le_sum (fun j hj => (hr j hj).2)
  rw [Finset.sum_sub_distrib, hmain, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h₁
  rw [Finset.sum_add_distrib, hmain, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h₂
  rw [triangle, Finset.card_sigma, Nat.cast_sum]
  exact ⟨h₁,h₂⟩

open Filter Finset

/-- 用向下取整把实数函数值作为自然数索引。 -/
noncomputable def index (F : ℝ → ℝ → ℝ) (z : Σ _ : ℕ, ℕ) : ℕ :=
  ⌊F z.2 z.1⌋₊

/-- 对扇区中的合法输入，整数索引转回实数后恰为原函数值。 -/
theorem index_eq (hf : Valid s F) (z : Σ _ : ℕ, ℕ) (hz : (z.1:ℝ) ≤ s*z.2) :
    (index F z:ℝ) = F z.2 z.1 := by
  obtain ⟨n,hn⟩ := hf.number _ _ hz
  rw [index, hn, Nat.floor_natCast]

/-- 单射性保证三角形中的不同格点有不同索引。 -/
theorem index_card (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ)
    (hf : Valid s F) (n : ℕ) :
    ((triangle s β γ n).image (index F)).card = (triangle s β γ n).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨j,x⟩ hx ⟨k,y⟩ hy hc
  have h₁ := ((mem_triangle hs he hg n _).mp hx).1
  have h₂ := ((mem_triangle hs he hg n _).mp hy).1
  have hxy : F x j = F y k := by
    exact (index_eq hf _ h₁).symm.trans ((congrArg Nat.cast hc).trans (index_eq hf _ h₂))
  have hp := @hf.2.1 (x,j) h₁ (y,k) h₂ hxy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rfl

/-- 利用像的下包围与上包围，从截断线两侧的函数值估计格点数。 -/
theorem values_count (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ)
    (hf : Valid s F) (n : ℕ) (L U : ℝ) (hu : 0 ≤ U)
    (hlo : ∀ x y : ℕ, (y:ℝ) ≤ s*x → γ*n ≤ (x:ℝ)+β*y → L ≤ F x y)
    (hhi : ∀ x y : ℕ, (y:ℝ) ≤ s*x → (x:ℝ)+β*y ≤ γ*n → F x y ≤ U) :
    L ≤ (triangle s β γ n).card ∧ ((triangle s β γ n).card:ℝ) ≤ U+1 := by
  let T := triangle s β γ n
  -- 每个小于 L 的自然数由满射性取得，外部下界强迫其原像位于三角形中。
  have h₁ : range ⌈L⌉₊ ⊆ T.image (index F) := by
    intro m hm
    have hm' := Nat.lt_ceil.mp (Finset.mem_range.mp hm)
    obtain ⟨⟨x,y⟩,hx,hv⟩ := hf.2.2 (show (m:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ)
      from ⟨m,rfl⟩)
    change F x y = m at hv
    change (y:ℝ) ≤ s*x at hx
    refine Finset.mem_image.mpr ⟨⟨y,x⟩, (mem_triangle hs he hg _ _).mpr ⟨hx,?_⟩,?_⟩
    · by_contra! h
      exact (not_le.mpr hm') (hv ▸ hlo x y hx h.le)
    · change ⌊F x y⌋₊ = m
      rw [hv,Nat.floor_natCast]
  -- 内部上界把整个像限制在不超过 U 的自然数中。
  have h₂ : T.image (index F) ⊆ range (⌊U⌋₊+1) := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hp,hq⟩ := (mem_triangle hs he hg n z).mp hz
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono (hhi z.2 z.1 hp hq)))
  -- 用索引的单射性把像的基数还原成格点数。
  have hc := Finset.card_le_card h₁
  have hd := Finset.card_le_card h₂
  dsimp only [T] at hc hd
  rw [Finset.card_range,index_card hs he hg hf] at hc hd
  constructor
  · exact (Nat.le_ceil L).trans (Nat.cast_le.mpr hc)
  · have h₃ : ((triangle s β γ n).card:ℝ) ≤ ↑(⌊U⌋₊+1) := Nat.cast_le.mpr hd
    push_cast at h₃
    linarith [Nat.floor_le hu]

/-- 将一次项和常数项的绝对值控制在线性坐标 x+βy 的一次函数以内。 -/
theorem linear_bound (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ)
    (d e g : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y : ℝ, 0 ≤ y → y ≤ s*x → |d*x+e*y+g| ≤ C*((x+β*y)+1) := by
  refine ⟨|d|+|e-d*β|/γ+|g|, by positivity, ?_⟩
  intro x y hy hx
  -- 改用 r=x+βy 作纵向规模，余下的 y 可由 r/γ 控制。
  let r := x+β*y
  have h : γ*y ≤ r := gamma_le hs he hx
  have hr : 0 ≤ r := le_trans (mul_nonneg hg.le hy) h
  have hk : |e-d*β| * y ≤ |e-d*β|/γ*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (e-d*β))]
  rw [show d*x+e*y = d*r+(e-d*β)*y by dsimp [r]; ring]
  refine le_trans (abs_add_le _ _) ?_
  have ha := abs_add_le (d*r) ((e-d*β)*y)
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hy] at ha
  change |d*r+(e-d*β)*y|+|g| ≤ (|d|+|e-d*β|/γ+|g|)*(r+1)
  linarith [abs_nonneg d, div_nonneg (abs_nonneg (e-d*β)) hg.le,
    mul_nonneg (abs_nonneg g) hr]

/-- 当主项为 u(x+βy)² 时，从函数值域得到三角形格点数的另一组二次界。 -/
theorem count_bound (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ)
    (hf : Valid s F) (u d e g : ℝ) (hu : 0 < u)
    (h : ∀ x y, F x y = u*(x+β*y)^2 + (d*x+e*y+g)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      u*(γ*n)^2-C*(γ*n+1) ≤ (triangle s β γ n).card ∧
        ((triangle s β γ n).card:ℝ) ≤ u*(γ*n)^2+C*(γ*n+1)+1 := by
  obtain ⟨C,hc,hl⟩ := linear_bound hs he hg d e g
  refine ⟨C,?_⟩
  filter_upwards [bigReal (C/(u*γ))] with n hn
  have hlarge : C ≤ u*(γ*n) := by
    linarith [(div_lt_iff₀ (mul_pos hu hg)).mp hn]
  -- 截断线外用二次项增长压过一次误差，截断线内直接取上界。
  apply values_count hs he hg hf n _ _ (by positivity)
  · intro x y hxy hr
    let r : ℝ := x+β*y
    have hr₀ : 0 ≤ r := le_trans (by positivity : 0 ≤ γ*n) hr
    have hlin := (abs_le.mp (hl x y (Nat.cast_nonneg _) hxy)).1
    have haux := mul_nonneg (sub_nonneg.mpr hr)
      (by linarith [mul_nonneg hu.le hr₀] : 0 ≤ u*(r+γ*n)-C)
    dsimp [r] at haux
    rw [h]
    linarith
  · intro x y hxy hr
    have hr₀ : 0 ≤ (x:ℝ)+β*y :=
      le_trans (mul_nonneg hg.le (Nat.cast_nonneg _)) (gamma_le hs he hxy)
    have hlin := (abs_le.mp (hl x y (Nat.cast_nonneg _) hxy)).2
    have hquad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hr 2) hu.le
    rw [h]
    linarith [mul_le_mul_of_nonneg_left hr hc]

/-- 若一个二次单项式最终被一次函数控制，则其系数不为正。 -/
theorem lead_nonpos (A B C : ℝ) (h : ∀ᶠ n : ℕ in atTop, A*n^2 ≤ B*n+C) :
    A ≤ 0 := by
  by_contra! ha
  obtain ⟨n,hn,h₁,h₂⟩ := (h.and ((bigReal 1).and (bigReal ((B+|C|)/A)))).exists
  have hh := (div_lt_iff₀ ha).mp h₂
  linarith [mul_lt_mul_of_pos_right hh (by linarith : 0 < (n:ℝ)),
    le_abs_self C, mul_le_mul_of_nonneg_left h₁.le (abs_nonneg C)]

/-- 比较几何计数与值域计数的首项，得到精确等式 2uγ=1。 -/
theorem leading_coefficient (hs : 0 < s) (he : γ = 1/s+β) (hg : 0 < γ)
    (hf : Valid s F) (u d e g : ℝ) (hu : 0 < u)
    (h : ∀ x y, F x y = u*(x+β*y)^2 + (d*x+e*y+g)) :
    2*u*γ = 1 := by
  obtain ⟨C,hc⟩ := count_bound hs he hg hf u d e g hu h
  -- 将函数值下界与几何上界比较，得到一个方向的首项不等式。
  have h₁ : u*γ^2-γ/2 ≤ 0 := by
    apply lead_nonpos _ (C*γ+γ/2+1) (C+1)
    filter_upwards [hc] with n hn
    linarith [hn.1, (triangle_card hs he hg n).2]
  -- 反过来比较函数值上界和几何下界。
  have h₂ : γ/2-u*γ^2 ≤ 0 := by
    apply lead_nonpos _ (C*γ-γ/2+1) (C+2)
    filter_upwards [hc] with n hn
    linarith [hn.2, (triangle_card hs he hg n).1]
  apply mul_right_cancel₀ hg.ne'
  linarith

end Conjectures.Goldbach.SectorPacking

namespace Conjectures.Goldbach.SectorPacking

open MvPolynomial

variable {s : ℝ} {F : ℝ → ℝ → ℝ}

/-- 把首项系数等式改写成有正整数 a 的关系 2a=(2−b)s。 -/
theorem quad_slope_equation (hs : 0 < s) (hf : Valid s F) (hq : IsQuad F) :
    ∃ a b : ℤ, 0 < a ∧ 2*(a:ℝ) = (2-b)*s := by
  obtain ⟨a,b,c,d,e,ha,hsq,hpos,hf'⟩ := integral_data hs hf hq
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have h₁ : 4*(a:ℝ)*c = (b:ℝ)^2 := by exact_mod_cast hsq
  -- 由 4ac=b² 把二次齐次项写成平方，选择与该平方相配的截断直线。
  let β : ℝ := b/(2*(a:ℝ))
  let γ : ℝ := 1/s+β
  have hb : β*(2*a) = (b:ℝ) := div_mul_cancel₀ _ (by positivity)
  have hc : β^2*a = (c:ℝ) := by
    dsimp only [β]
    field_simp
    linarith
  have hγ : γ*(2*a*s) = 2*(a:ℝ)+s*b := by
    dsimp only [γ]
    rw [add_mul, show (1/s)*(2*a*s) = 2*(a:ℝ) by field_simp]
    linarith [congrArg (fun r : ℝ => s*r) hb]
  have hg : 0 < γ := pos_of_mul_pos_left
    (show 0 < γ*(2*a*s) by rw [hγ]; exact hpos) (by positivity)
  -- 将整数模型除以二，恢复原函数并应用首项等式。
  have hform (x y : ℝ) : F x y = ((a:ℝ)/2)*(x+β*y)^2 +
      (((d:ℝ)/2)*x+((e:ℝ)/2)*y+F 0 0) := by
    have he := hf' x y
    unfold form at he
    linear_combination he/2 - (x*y/2)*hb - (y^2/2)*hc
  have hlead := leading_coefficient hs (show γ = 1/s+β from rfl) hg hf
    _ _ _ _ (by positivity) hform
  refine ⟨a,b,ha,?_⟩
  linarith [congrArg (fun r : ℝ => s*r) hlead]

/-- 由上述整数关系排除斜率无理的可能。 -/
theorem quad_slope (hs : 0 < s) (hf : Valid s F) (hq : IsQuad F) :
    ¬ Irrational s := by
  obtain ⟨a,b,ha,he⟩ := quad_slope_equation hs hf hq
  have hpos : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn : 2-(b:ℝ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    linarith
  intro hir
  apply hir
  refine ⟨(2*(a:ℚ))/(2-b),?_⟩
  push_cast
  rw [div_eq_iff hn]
  linarith

/-- 将二次函数的斜率结论用于总次数不超过二的多元多项式。 -/
theorem polynomial_slope (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] p)
      {z | (z.2 : ℝ) ≤ s*z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : p.totalDegree ≤ 2) : ¬ Irrational s :=
  quad_slope (F := fun x y => eval ![x,y] p) hs hf (evaluated_quad p hd)

open Real

/-- 用非负半径和闭角区间表示一个实平面扇区。 -/
def sector (u v : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ u ≤ θ ∧ θ ≤ v ∧ z = (r * Real.cos θ, r * Real.sin θ)}

/-- 当 s>0 时，角区间 [0,arctan s] 与第一象限内 y≤sx 的区域相同。 -/
theorem sector_iff {x y : ℝ} (hs : 0 < s) :
    (x,y) ∈ sector 0 (arctan s) ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ s*x := by
  constructor
  · rintro ⟨r,θ,hr,hθ,ht,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hπ := Real.pi_pos
    have ha := Real.arctan_lt_pi_div_two s
    refine ⟨mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩),
      mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi hθ (by linarith)),?_⟩
    -- 角差的正弦非负，展开后即为斜边不等式。
    have hd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht) (by linarith)
    rw [Real.sin_sub, Real.sin_arctan, Real.cos_arctan] at hd
    have hroot : 0 < √(1+s^2) := by positivity
    field_simp at hd
    rw [zero_mul] at hd
    linarith [mul_nonneg hr hd]
  · rintro ⟨hx,hy,hle⟩
    -- 原点单独处理，正横坐标时用 arctan(y/x) 构造角参数。
    rcases hx.eq_or_lt with h | h
    · subst x
      have hy' : y = 0 := by linarith
      exact ⟨0,0,le_rfl,le_rfl,(arctan_pos.mpr hs).le,by simp [hy']⟩
    · refine ⟨x * √(1+(y/x)^2), arctan (y/x), by positivity,
        arctan_nonneg.mpr (by positivity), arctan_mono ((div_le_iff₀ h).mpr hle),?_⟩
      rw [Real.cos_arctan,Real.sin_arctan,Prod.mk.injEq]
      have hroot : 0 < √(1+(y/x)^2) := by positivity
      constructor <;> field_simp

/-- 把连续平面中的扇区条件限制到整数格点。 -/
theorem int_sector (hs : 0 < s) (x y : ℤ) :
    ((x:ℝ),(y:ℝ)) ∈ sector 0 (arctan s) ↔ Inside s x y := by
  rw [sector_iff hs]
  simp [Inside]

/-- 在第一象限内自然数点和非负整数点逐坐标对应，因此保留原双射。 -/
theorem integer_valid (hs : 0 < s) (hf : Valid s F) :
    Set.BijOn (fun z : ℤ × ℤ => F z.1 z.2)
      {z | ((z.1:ℝ),(z.2:ℝ)) ∈ sector 0 (arctan s)} (Set.range (Nat.cast : ℕ → ℝ)) := by
  -- 准备从整数格点到自然数格点的逐坐标转换。
  have compat (x y : ℤ) (h : ((x:ℝ),(y:ℝ)) ∈ sector 0 (arctan s)) :
      (y.toNat:ℝ) ≤ s*x.toNat ∧ F x.toNat y.toNat = F x y := by
    obtain ⟨hx,hy,hxy⟩ := (int_sector hs _ _).mp h
    have h₁ : (x.toNat:ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx
    have h₂ : (y.toNat:ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg hy
    rw [h₁,h₂]
    exact ⟨hxy,rfl⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hp,hq⟩ := compat x y h
    obtain ⟨n,hn⟩ := hf.number _ _ hp
    exact ⟨n,hn.symm.trans hq⟩
  · rintro ⟨x,y⟩ h ⟨z,w⟩ h' he
    obtain ⟨hp,hq⟩ := compat x y h
    obtain ⟨hp',hq'⟩ := compat z w h'
    -- 在自然数上先用单射性，再借非负性还原原整数坐标。
    have hswap : (x.toNat,y.toNat) = (z.toNat,w.toNat) :=
      @hf.2.1 (x.toNat,y.toNat) hp (z.toNat,w.toNat) hp' (hq.trans (he.trans hq'.symm))
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hswap
    obtain ⟨hx,hy,_⟩ := (int_sector hs x y).mp h
    obtain ⟨hz,hw,_⟩ := (int_sector hs z w).mp h'
    rw [Prod.mk.injEq]
    omega
  · intro r hr
    -- 原双射给出的自然数原像可直接视为整数原像。
    obtain ⟨⟨x,y⟩,hp,hq⟩ := hf.2.2 hr
    change (y:ℝ) ≤ s*x at hp
    change F x y = r at hq
    refine ⟨(x,y),(int_sector hs _ _).mpr ⟨by positivity,by positivity,?_⟩,?_⟩
    · simpa only [Int.cast_natCast] using hp
    · simpa only [Int.cast_natCast] using hq

/-- 封装原题的正斜率扇区断言，供计数等价式直接引用。 -/
def SectorSlope : Prop :=
  ∀ (s : ℝ) (p : MvPolynomial (Fin 2) ℝ), 0 < s →
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] p)
      {z | (z.2 : ℝ) ≤ s*z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
      p.totalDegree = 2 ∧ ¬ Irrational s

end Conjectures.Goldbach.SectorPacking

namespace Conjectures.Goldbach.SectorPacking

open MvPolynomial Filter Topology

variable {s : ℝ} {F : ℝ → ℝ → ℝ}

/-- 总次数至多一时，横轴上连续三个整数点的二阶差分为零。 -/
theorem low_axis (p : MvPolynomial (Fin 2) ℝ) (hd : p.totalDegree ≤ 1) :
    eval ![(2:ℝ),0] p - 2 * eval ![(1:ℝ),0] p + eval ![(0:ℝ),0] p = 0 := by
  classical
  rw [as_sum p]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m hm
  have h := (le_totalDegree hm).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  change m 0 + m 1 ≤ 1 at h
  have em (x : ℝ) :
      eval ![x,0] (monomial m (p.coeff m)) = p.coeff m * (x^(m 0) * (0:ℝ)^(m 1)) := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    rfl
  -- 常数项和两个一次项在横轴上的二阶差分均为零。
  have three : m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 := by omega
  rcases three with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rw [em,em,em,h₁,h₂] <;> ring

/-- 若多项式次数至多一，横轴二阶差分与整数模型中的正首项相矛盾。 -/
theorem degree_ge_two (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] p)
      {z | (z.2 : ℝ) ≤ s*z.1} (Set.range (Nat.cast : ℕ → ℝ))) :
    2 ≤ p.totalDegree := by
  by_contra! hlt
  have he := low_axis p (by omega)
  obtain ⟨a,b,c,d,e,ha,_,_,hq⟩ := integral_data (F := fun x y => eval ![x,y] p)
    hs hf (evaluated_quad p hlt.le)
  -- 整数模型给横轴二阶差分一个正值，和低次假设矛盾。
  have h₁ := hq 1 0
  have h₂ := hq 2 0
  dsimp only [form] at h₁ h₂
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  linarith

/-- 当总次数至多二时，双射强迫次数正好为二且扇区斜率有理。 -/
theorem slope_le_two (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] p)
      {z | (z.2 : ℝ) ≤ s*z.1} (Set.range (Nat.cast : ℕ → ℝ)))
    (hd : p.totalDegree ≤ 2) : p.totalDegree = 2 ∧ ¬ Irrational s :=
  ⟨le_antisymm hd (degree_ge_two p hs hf), polynomial_slope p hs hf hd⟩

/-- 两个变量的单项式总次数等于两个坐标指数之和。 -/
theorem degree_fin2 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  change m.sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]

end Conjectures.Goldbach.SectorPacking

namespace Conjectures.Goldbach.SectorPacking

open Filter Topology Polynomial

/-- 将多元多项式限制到起点为 (x,y)、方向为 (u,v) 的参数直线。 -/
noncomputable def ray (p : MvPolynomial (Fin 2) ℝ) (x y u v : ℝ) : ℝ[X] :=
  ∑ m ∈ p.support,
    C (p.coeff m) * (C x + X*C u)^(m 0) * (C y + X*C v)^(m 1)

/-- 射线限制的一元求值等于在原二元多项式上代入相应坐标。 -/
theorem eval_ray (p : MvPolynomial (Fin 2) ℝ) (x y u v t : ℝ) :
    (ray p x y u v).eval t = MvPolynomial.eval ![x+t*u, y+t*v] p := by
  classical
  rw [ray, eval_finsetSum]
  conv_rhs => rw [MvPolynomial.as_sum p,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [mul_assoc,mul_comm t]

end Conjectures.Goldbach.SectorPacking

/-!
# 提取齐次切片

把总次数为 d 的项单独收集，并将第一坐标固定为一。
所得一元多项式可在不同斜率上插值，恢复原始系数。
-/

namespace Conjectures.Goldbach.SectorPacking

open MvPolynomial

/-- 收集二元多项式中总次数为 d 的项，以第二坐标的指数作为一元幂次。 -/
noncomputable def slicePoly (p : MvPolynomial (Fin 2) ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ m ∈ p.support, if m.degree = d then Polynomial.C (p.coeff m) * Polynomial.X^(m 1) else 0

/-- 把齐次切片在 t 处的取值展开成带总次数筛选的有限和。 -/
theorem eval_slice (p : MvPolynomial (Fin 2) ℝ) (d : ℕ) (t : ℝ) :
    (slicePoly p d).eval t =
      ∑ m ∈ p.support, if m.degree = d then p.coeff m*t^(m 1) else 0 := by
  classical
  rw [slicePoly,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : m.degree = d <;> simp [h]

end Conjectures.Goldbach.SectorPacking

/-!
# 齐次切片的次数界

每项的第二坐标指数都不超过总次数，因此 d 次切片用 d+1 个节点即可确定。
-/

namespace Conjectures.Goldbach.SectorPacking

open MvPolynomial

/-- 任何 d 次齐次切片的一元次数都不超过 d。 -/
theorem slice_degree (p : MvPolynomial (Fin 2) ℝ) (d : ℕ) :
    (slicePoly p d).natDegree ≤ d := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m _
  by_cases h : m.degree = d
  · rw [ite_eq_left h]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by rw [←h,degree_fin2];omega)
  · simp [h]

end Conjectures.Goldbach.SectorPacking

/-!
# 由整数扇区射线恢复有理系数

先沿固定整数方向对射线参数作插值，得到一元多项式的有理性。
再在多个有理斜率上对齐次切片插值，从而恢复每个齐次部分的有理系数。
-/

namespace Conjectures.Goldbach.SectorPacking

open Polynomial

namespace CoefficientGrid

/-- 实多项式若在足够多的等距有理节点取有理值，就来自有理系数多项式。 -/
theorem interpolate (P : ℝ[X]) (k : ℕ) (hk : 0 < k)
    (h : ∀ j : ℕ, j ≤ P.natDegree → ∃ a : ℚ, (a:ℝ) = P.eval ((j:ℝ)/k)) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ ℝ) = P := by
  classical
  -- 取次数加一的节点数，逐点选择给定的有理函数值。
  let I := Finset.range (P.natDegree+1)
  let u := fun j : ℕ => (j:ℚ) / k
  have h₁ (j : ℕ) : ∃ a : ℚ, j ∈ I → (a:ℝ) = P.eval (algebraMap ℚ ℝ (u j)) := by
    by_cases hj : j ∈ I
    · obtain ⟨a,ha⟩ := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact ⟨a,fun _ => by simpa [u] using ha⟩
    exact ⟨0,fun h' => (hj h').elim⟩
  choose v hv using h₁
  -- 正分母保证有理节点互异，嵌入实数后仍互异。
  have iu : Set.InjOn u I := by
    intro i _ j _ e
    have h' : (i:ℚ) = j := (div_left_inj₀ (by positivity : (k:ℚ) ≠ 0)).mp e
    exact_mod_cast h'
  have ir : Set.InjOn (fun j => algebraMap ℚ ℝ (u j)) I := by
    intro i hi j hj e
    exact iu hi hj ((algebraMap ℚ ℝ).injective e)
  -- 在有理数域插值，再由次数界和实节点上的一致性得到多项式相等。
  refine ⟨Lagrange.interpolate I u v,Polynomial.eq_of_degrees_lt_of_eval_index_eq I ir
    (degree_map_le.trans_lt (Lagrange.degree_interpolate_lt _ iu)) ?_ ?_⟩
  · refine degree_le_natDegree.trans_lt ?_
    rw [show I.card = P.natDegree+1 by simp [I]]
    exact_mod_cast Nat.lt_succ_self _
  · intro j hj
    rw [eval_map_apply,Lagrange.eval_interpolate_at_node v iu hj]
    simpa using hv j hj

/-- 射线限制的 i 次系数等于 xⁱ 乘以 i 次切片在斜率 y/x 处的值。 -/
theorem ray_coefficient (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) (hx : 0 < x) (i : ℕ) :
    (ray p 0 0 x y).coeff i = x^i * (slicePoly p i).eval (y/x) := by
  classical
  rw [ray,finsetSum_coeff,eval_slice,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  -- 每项在射线上贡献 t 的总次数次幂，系数仅含方向坐标。
  have he : C (p.coeff m) * (C 0 + X*C x)^(m 0) * (C 0 + X*C y)^(m 1) =
      C (p.coeff m * x^(m 0) * y^(m 1)) * X^m.degree := by
    rw [degree_fin2]
    simp only [map_zero,zero_add,mul_pow,map_mul,map_pow,pow_add]
    ring
  rw [he,coeff_C_mul_X_pow]
  by_cases h : m.degree = i
  · rw [ite_eq_left h,ite_eq_left h.symm,← h,degree_fin2,div_pow,pow_add]
    field_simp
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero]

end CoefficientGrid

variable {s : ℝ}

/-- 对扇区内一组射线作两次有理插值，证明任意次数的齐次切片来自有理系数多项式。 -/
theorem slice_rational (p : MvPolynomial (Fin 2) ℝ) (hs : 0 < s)
    (hf : Valid s (fun x y => MvPolynomial.eval ![x,y] p)) (i : ℕ) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ ℝ) = slicePoly p i := by
  -- 选足够大的整数横坐标 k，使所有需要的斜率 j/k 都落在扇区内。
  obtain ⟨k,hk⟩ := exists_nat_gt ((i:ℝ)/s)
  have hk' : 0 < k := by exact_mod_cast (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ i/s) hk)
  apply CoefficientGrid.interpolate _ k hk'
  intro j hj
  have bound : (j:ℝ) ≤ s*k := by
    have hi : (j:ℝ) ≤ i := by exact_mod_cast hj.trans (slice_degree p i)
    linarith [(div_lt_iff₀ hs).mp hk]
  -- 先沿整数射线对伸缩参数插值，得到有理系数射线限制。
  obtain ⟨q,hq⟩ := CoefficientGrid.interpolate (ray p 0 0 k j) 1 (by decide) (by
    intro n _
    have h : ((n*j:ℕ):ℝ) ≤ s*((n*k:ℕ):ℝ) := by
      push_cast
      linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) n)]
    obtain ⟨a,ha⟩ := hf.number (n*k) (n*j) h
    refine ⟨a,?_⟩
    rw [eval_ray]
    simpa using ha.symm)
  -- 抽出第 i 次系数并除以 kⁱ，就得到切片在节点 j/k 的有理值。
  refine ⟨q.coeff i / (k:ℚ)^i,?_⟩
  have hc := congrArg (fun P : ℝ[X] => P.coeff i) hq
  simp only [coeff_map, CoefficientGrid.ray_coefficient p k j (by positivity)] at hc
  have h' : (q.coeff i:ℝ) = (k:ℝ)^i * (slicePoly p i).eval ((j:ℝ)/k) := by simpa using hc
  push_cast
  rw [h',mul_div_cancel_left₀ _ (by positivity : (k:ℝ)^i ≠ 0)]

end Conjectures.Goldbach.SectorPacking
