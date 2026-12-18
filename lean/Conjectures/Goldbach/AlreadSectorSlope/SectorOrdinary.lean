import Conjectures.Goldbach.AlreadSectorSlope.SectorNewtonBand
import Conjectures.Goldbach.AlreadSectorSlope.SectorStrictBand

/-!
# 牛顿多边形的普通根方向

面多项式在正根 a 处的重数 m 给出带区内的竖直 m 阶导数界。
将整数权 n,k,M 归一化后应用严格阈值定理。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

variable {P : Poly} {n k M m : ℕ} {a : ℝ}

/-- 对满足严格阈值的任一正根，在其固定邻域里已经有幂次节省。 -/
theorem TopLayer.strict_sparse (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k)
    (hle : n ≤ k) (ha : 0 < a) (hm : m = (asReal (face P n k M 0)).rootMultiplicity a)
    (hpos : 0 < m) (hwt : n + (n+k)*m < M) :
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band ((n:ℝ)/k) a δ V) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hl : (n:ℝ)/k ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hle)
  have hl' : 0 < (n:ℝ)/k := by positivity
  have ht : (n:ℝ)/k + m*(1+(n:ℝ)/k) < (M:ℝ)/k := by
    have h' : (n:ℝ) + (n+k)*m < M := by exact_mod_cast hwt
    field_simp
    nlinarith
  have hd : 0 ≤ (M:ℝ)/k-m := by
    have h0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg hl'.le h0]
  obtain ⟨δ,V,B,c,hδ,hv,hb,hc,hbnd⟩ := h.band_v hn hk ha hm hd
  refine ⟨δ,V,hδ,hv,strict_band P _ m _ _ B c hpos hl' hl ht hb hc ?_ hbnd⟩
  intro z hz
  have h₁ : (0:ℝ) < z.2 := zero_lt_one.trans_le (hv.trans hz.2.1)
  exact_mod_cast h₁

end Conjectures.Goldbach.SectorPacking.Newton
