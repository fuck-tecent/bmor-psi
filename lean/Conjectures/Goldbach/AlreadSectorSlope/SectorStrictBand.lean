import Conjectures.Goldbach.AlreadSectorSlope.SectorStripBox
import Conjectures.Goldbach.AlreadSectorSlope.SectorBoxHeight

/-!
# 严格超过一般阈值的根邻域

假定根的重数为 m，横坐标尺度为 Y^L，最高权项为 Y^M。纵向偏导的
下界同时用于雅可比估计和一元差商估计。在 M>L+m(1+L) 时两种估计
足以用分尺度求和法证明次线性上界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 根方向的竖直线段上具有统一的导数下界时，严格阈值即可保证稀疏。 -/
theorem strict_band (P : Poly) (S : Set Pt) (m : ℕ) (L M B c : ℝ)
    (hm : 0 < m) (hL : 0 < L) (hle : L ≤ 1) (hM : L + m*(1+L) < M)
    (hb : 0 < B) (hc : 0 < c) (pos : ∀ z ∈ S, 0 < z.2)
    (tube : ∀ Y : ℝ, 1 ≤ Y → ∀ z ∈ S, Y ≤ (z.2:ℝ) → (z.2:ℝ) < 2*Y →
        (0 < z.1 ∧ (z.1:ℝ) ≤ B*Y^L) ∧
        ∀ w ∈ S, z.1 = w.1 → ∀ v ∈ Set.Icc (z.2:ℝ) (w.2:ℝ),
          c*Y^(M-m) ≤ |aeval ![(z.1:ℝ),v] ((pderiv 1)^[m] P)|) :
    OffSparse P S := by
  obtain ⟨ε,η,b,he,hη,hb',h₁,h₂,ha⟩ := select_exponents L M m hL hm hM
  obtain ⟨H,D,hH,hD,hh⟩ := derivative_height P m L M B c ε hle hb hc he
  obtain ⟨C,hC,hs⟩ := strip_count m hm
  let E := B*C*(1+(c⁻¹)^(1/(m:ℝ)))
  let K := max (B*2) (max D E)
  have hk : 0 < K := (by positivity : 0 < B*2).trans_le (le_max_left _ _)
  have hk₁ : B*2 ≤ K := le_max_left _ _
  have hk₂ : D ≤ K := (le_max_left _ E).trans (le_max_right _ _)
  have hk₃ : E ≤ K := (le_max_right D _).trans (le_max_right _ _)
  refine general_sparse P H S hH (fun z hz _ => pos z hz) (L+1) L _ b η K
    (by positivity) ha hb' hη hk ?_
  intro N hn Y hy T ht hh'
  have hp : 0 < Y := zero_lt_one.trans_le hy
  have hw (z : Pt) (hz : z ∈ T) :=
    tube Y hy z (hh' z hz).1 (hh' z hz).2.2.2.1 (hh' z hz).2.2.2.2
  refine ⟨?_,?_,?_⟩
  · -- 盒内点集包含在宽 B Y^L、高 2Y 的矩形内。
    refine (rectangle_count T (B*Y^L) (2*Y) (by positivity) (by positivity) ?_).trans ?_
    · intro z hz
      obtain ⟨hx,hv⟩ := (hw z hz).1
      exact ⟨hx,hv,pos z (hh' z hz).1,(hh' z hz).2.2.2.2.le⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₁ (by positivity))
      rw [Real.rpow_add hp,Real.rpow_one]
      exact le_of_eq (by ring)
  · -- 从非空盒任取一点，结合两种导数界限制其高度。
    obtain ⟨z,hz⟩ := ht
    obtain ⟨hS,hz',hv,hy₁,hy₂⟩ := hh' z hz
    obtain ⟨⟨hx,hv'⟩,hd⟩ := hw z hz
    have low := hd z hS rfl (z.2:ℝ) ⟨le_rfl,le_rfl⟩
    rw [← h₁]
    exact (hh z N Y hz' hv hy hx hv' hy₁ hy₂ low).trans
      (mul_le_mul_of_nonneg_right hk₂ (Nat.cast_nonneg _))
  · -- 沿每条竖直线使用实多项式差商上界。
    have hcount := hs P T (B*Y^L) (c*Y^(M-m)) N (by positivity)
      (by positivity) (by positivity)
      (fun z hz => ⟨(hw z hz).1.1,(hw z hz).1.2,(hh' z hz).2.2.1⟩)
      (fun z hz w hw' => (hw z hz).2 w (hh' w hw').1)
    have est := strip_coefficient Y N c B C L M _ m hp (Nat.cast_nonneg _) hc hb hC hm hcount
    rw [h₂] at est
    exact est.trans (mul_le_mul_of_nonneg_right hk₃ (by positivity))

end Conjectures.Goldbach.SectorPacking.Newton
