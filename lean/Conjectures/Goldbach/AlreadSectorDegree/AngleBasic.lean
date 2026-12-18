import Conjectures.Goldbach.AlreadSectorSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 角扇区、整格坐标与有限并

把实平面上的极坐标条件直接写在整数坐标的像上。标准模型包含正横轴，
上边界为过原点的正斜率直线。两条边界及原点均保留，分块时允许相交。
引用同项目已核验的斜率题，沿用其中的格点、代入和计数定义。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle
open Newton MvPolynomial

/-- 原始闭角区间所覆盖的所有格点。半径为零时给出原点。 -/
def slice (s t : ℝ) : Set Pt :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧
    ((z.1 : ℝ), (z.2 : ℝ)) = (r * Real.cos θ, r * Real.sin θ)}

/-- 按行记录一个二阶整数矩阵，两列给出新的格向量。 -/
structure Frame where
  /-- 第一列横坐标。 -/
  p : ℤ
  /-- 第二列横坐标。 -/
  q : ℤ
  /-- 第一列纵坐标。 -/
  r : ℤ
  /-- 第二列纵坐标。 -/
  s : ℤ

/-- 矩阵作用在列向量上。 -/
def Frame.act (A : Frame) (z : Pt) : Pt :=
  (A.p*z.1 + A.q*z.2, A.r*z.1 + A.s*z.2)

/-- 行列式给出有向面积的倍数。 -/
def Frame.det (A : Frame) : ℤ := A.p*A.s - A.q*A.r

/-- 两列构成整格的基，允许正向或反向。 -/
def Frame.unit (A : Frame) : Prop := A.det = 1 ∨ A.det = -1

/-- 行列式等于正负一时，伴随矩阵乘行列式就是逆矩阵。 -/
def Frame.inv (A : Frame) : Frame :=
  ⟨A.det*A.s, -(A.det*A.q), -(A.det*A.r), A.det*A.p⟩

/-- 从标准有界斜率扇区变换所得的整数点集。 -/
def piece (A : Frame) (a : ℝ) : Set Pt :=
  A.act '' {z | Inside a z.1 z.2}

/-- 所有标准块经过非空有限并得到的集合，用有限归纳原理表达。 -/
def Covered (S : Set Pt) : Prop :=
  ∀ P : Set Pt → Prop, (∀ (A : Frame) (a : ℝ), A.unit → 0 < a → P (piece A a)) →
    (∀ U V, P U → P V → P (U ∪ V)) → P S

/-- 整数模型的目标值域为公差 K 的单边等差数列。 -/
def Bij (F : Poly) (S : Set Pt) (K : ℕ) : Prop :=
  Set.BijOn (value F) S (Set.range (fun n : ℕ => (K:ℤ)*n))

/-- 实系数版本保留原题中先将格点坐标转为实数的约定。 -/
def RealBij (f : MvPolynomial (Fin 2) ℝ) (S : Set Pt) : Prop :=
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) S
    (Set.range (Nat.cast : ℕ → ℝ))

/-- 整系数多项式沿整矩阵的拉回。 -/
noncomputable def Frame.pull (A : Frame) (F : Poly) : Poly :=
  aeval ![C A.p * X 0 + C A.q * X 1, C A.r * X 0 + C A.s * X 1] F

/-- 拉回多项式在格点处的值等于原多项式在变换后格点处的值。 -/
theorem Frame.pull_value (A : Frame) (F : Poly) (z : Pt) :
    value (A.pull F) z = value F (A.act z) := by
  rw [pull,value_comp]
  simp [value,act]

/-- 逆矩阵作用在左边，两项非对角系数相消。 -/
theorem Frame.left (A : Frame) (hu : A.unit) (z : Pt) : A.inv.act (A.act z) = z := by
  have he : A.inv.act (A.act z) = (A.det^2*z.1, A.det^2*z.2) := by
    simp only [act,inv,det]
    apply Prod.ext <;> dsimp <;> ring
  rw [he]
  rcases hu with h | h <;> simp [h]

/-- 逆矩阵作用在右边，说明所有整数格点都可以反解。 -/
theorem Frame.right (A : Frame) (hu : A.unit) (z : Pt) : A.act (A.inv.act z) = z := by
  have he : A.act (A.inv.act z) = (A.det^2*z.1, A.det^2*z.2) := by
    simp only [act,inv,det]
    apply Prod.ext <;> dsimp <;> ring
  rw [he]
  rcases hu with h | h <;> simp [h]

/-- 行列式为单位时坐标变换不混同两个点。 -/
theorem Frame.injective (A : Frame) (hu : A.unit) : Function.Injective A.act :=
  Function.LeftInverse.injective (f := A.act) (g := A.inv.act) (A.left hu)

end Conjectures.Goldbach.SectorPacking.Angle
