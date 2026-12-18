import Conjectures.Goldbach.AlreadSectorSlope.SectorChart
import Mathlib.Tactic.LinearCombination

/-!
# 有理方向的整数坐标变换

沿 u ≈ (c/d)·v^n 的方向，以有符号差 σ·(du−cv^n) 作为新横坐标。
σ 取正负一，分别处理该方向两侧。交换两轴再作同一变换，便能处理倒数幂次。
证明只用 d > 0 和 n > 0，故端点 c = 0 也适用。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 将方向曲线平移到新纵轴上，保留旧纵坐标。 -/
def shear (d : ℕ) (c σ : ℤ) (n : ℕ) (z : Pt) : Pt :=
  (σ * ((d : ℤ) * z.1 - c * z.2 ^ n), z.2)

/-- 交换两轴是整格上的自逆坐标变换。 -/
theorem swap_chart : Chart (Prod.swap : Pt → Pt) where
  inj := Prod.swap_injective
  pull H := ⟨aeval ![X 1,X 0] H,fun z => by
    rw [value_comp]
    simp [value]⟩
  grid m hm := ⟨m,hm,fun z hz => ⟨z.swap,⟨hz.2,hz.1⟩,rfl⟩⟩
  lift P := ⟨aeval ![X 1,X 0] P,1,one_pos,fun z => by
    rw [value_comp]
    simp [value]⟩

variable {n d : ℕ} {σ : ℤ}

/-- 有符号多项式平移满足整格换元的全部条件。 -/
theorem shear_chart (hd : 0 < d) (c : ℤ) (hσ : σ ^ 2 = 1) (hn : 0 < n) :
    Chart (shear d c σ n) := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hσ' : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  constructor
  -- 由第二坐标先确定 v，再用 σ 和 d 非零确定 u。
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [shear,Prod.mk.injEq] at h
    rcases h with ⟨h,rfl⟩
    have hx := mul_left_cancel₀ hd'.ne' (sub_left_inj.mp (mul_left_cancel₀ hσ' h))
    exact Prod.ext hx rfl
  -- 目标变量分别代入新的横坐标多项式和旧纵坐标。
  · intro H
    refine ⟨aeval ![C σ * (C (d : ℤ) * X 0 - C c * X 1 ^ n),X 1] H,fun z => ?_⟩
    rw [value_comp]
    simp [value,shear]
  -- 取目标子格步长 dm。由于 n 为正，v^n 仍携带所需的整除因子。
  · intro m hm
    refine ⟨(d : ℤ)*m,mul_pos hd' hm,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change (d : ℤ)*m ∣ x at hx
    change (d : ℤ)*m ∣ y at hy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    -- 写出原像 (mw,v)，把 v^n 中的一个 v 单独提出。
    let v : ℤ := (d : ℤ) * m * b
    let w : ℤ := σ * a + c * b * v^k
    refine ⟨(m*w,v),⟨dvd_mul_right m w,?_⟩,?_⟩
    · change m ∣ (d : ℤ) * m * b
      exact dvd_mul_of_dvd_left (dvd_mul_left m d) b
    · apply Prod.ext
      · change σ * ((d : ℤ) * (m*w) - c * v^(k+1)) = (d : ℤ) * m * a
        dsimp [w,v]
        rw [pow_succ]
        linear_combination (d:ℤ) * m * a * hσ
      · rfl
  -- 逆向坐标乘 d 后分别为 σU+cV^n 和 dV。
  · exact clear_inverse _ (C σ * X 0 + C c * X 1 ^ n) (C (d : ℤ) * X 1) d hd
      (by
        intro z
        simp [value,shear]
        linear_combination ((d:ℤ) * z.1 - c * z.2^n) * hσ)
      (by
        intro z
        simp [value,shear])

/-- 先交换横纵轴再作多项式平移，所得换元同样满足子格与清分母条件。 -/
theorem reciprocal_chart (hd : 0 < d) (c : ℤ) (hσ : σ ^ 2 = 1) (hn : 0 < n) :
    Chart (fun z : Pt => shear d c σ n z.swap) :=
  (shear_chart hd c hσ hn).comp swap_chart

end Conjectures.Goldbach.SectorPacking.Newton
