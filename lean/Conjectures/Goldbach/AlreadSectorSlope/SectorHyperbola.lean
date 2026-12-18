import Conjectures.Goldbach.AlreadSectorSlope.SectorChart
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.NormNum

/-!
# 用两个收敛的幂级数控制坐标乘积

对每个正格点使用权重 (uv)^(-11/10)。权重的总和有界，而在
(uv)^6 ≤ B N^5 内单个点的权重至少是固定常数乘 N^(-11/12)。
由此直接得到严格小于一次的上界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 每点所分配的非负权重。 -/
noncomputable def hyperWeight (z : Pt) : ℝ :=
  |(z.1:ℝ)| ^ (-(11/10:ℝ)) * |(z.2:ℝ)| ^ (-(11/10:ℝ))

set_option maxHeartbeats 1200000 in
/-- 任意实指数大于一时，两个一元收敛级数的积仍可求和。 -/
theorem product_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun z : ℤ × ℤ => |(z.1:ℝ)| ^ (-t) * |(z.2:ℝ)| ^ (-t)) := by
  have hn (z : ℤ) : 0 ≤ |(z:ℝ)| ^ (-t) := Real.rpow_nonneg (abs_nonneg _) _
  have h := Real.summable_abs_int_rpow ht
  let f : ℤ → ℝ := fun z => |(z:ℝ)| ^ (-t)
  have hn' : 0 ≤ f := fun z => hn z
  have hs : Summable f := h
  have r := Summable.mul_of_nonneg hs hs hn' hn'
  exact r

/-- 先分别对两个整数坐标求和，故二元权重的总和有限。 -/
theorem hyper_summable : Summable hyperWeight := by
  exact product_summable _ (show (1:ℝ) < 11/10 by norm_num)

/-- 把坐标乘积上界换成逐点的加权计数。 -/
theorem hyper_point (z : Pt) (hu : 0 < z.1) (hv : 0 < z.2)
    (B N : ℝ) (hb : 0 < B) (hn : 0 < N)
    (h : ((z.1:ℝ)*z.2)^6 ≤ B*N^5) :
    1 ≤ B ^ (11/60:ℝ) * N ^ (1-1/12:ℝ) * hyperWeight z := by
  have hx : 0 < (z.1:ℝ) := by exact_mod_cast hu
  have hy : 0 < (z.2:ℝ) := by exact_mod_cast hv
  have hp := mul_pos hx hy
  have he : hyperWeight z = (((z.1:ℝ)*z.2)^(11/10:ℝ))⁻¹ := by
    rw [hyperWeight,abs_of_pos hx,abs_of_pos hy,← Real.mul_rpow hx.le hy.le,Real.rpow_neg hp.le]
  rw [he,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos hp _)]
  have hpow := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 11/60 by norm_num)
  rw [Real.mul_rpow hb.le (pow_nonneg hn.le _),← Real.rpow_natCast_mul hp.le,
    ← Real.rpow_natCast_mul hn.le,show ((6:ℕ):ℝ)*(11/60) = 11/10 by norm_num,
    show ((5:ℕ):ℝ)*(11/60) = 1-1/12 by norm_num] at hpow
  exact hpow

/-- 由坐标乘积控制得到曲线外的次线性格点计数；此处不需要额外删除曲线。 -/
theorem hyper_sparse (P : Poly) (S : Set Pt)
    (bound : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ S, 0 < z.1 ∧ 0 < z.2 ∧
      ((z.1:ℝ)*z.2)^6 ≤ B*|(value P z:ℝ)|^5) : OffSparse P S := by
  obtain ⟨B,hb,h⟩ := bound
  have hnn (z : Pt) : 0 ≤ hyperWeight z := by unfold hyperWeight; positivity
  let A := ∑' z, hyperWeight z
  have ha : 0 ≤ A := tsum_nonneg hnn
  refine ⟨1,1/12,B^(11/60:ℝ)*(A+1),one_ne_zero,by norm_num,by positivity,?_⟩
  intro N hn T ht
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let K := B^(11/60:ℝ) * (N:ℝ)^(1-1/12:ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  have hs : (∑ z ∈ T, hyperWeight z) ≤ A := hyper_summable.sum_le_tsum T (fun z _ => hnn z)
  calc
    (T.card:ℝ) = ∑ _z ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ T, K*hyperWeight z := by
      refine Finset.sum_le_sum ?_
      intro z hz
      obtain ⟨hS,_,hz'⟩ := ht z hz
      obtain ⟨hu,hv,hP⟩ := h z hS
      exact hyper_point z hu hv B N hb hn' (hP.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hz' 5) hb.le))
    _ = K * ∑ z ∈ T, hyperWeight z := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (A+1) := mul_le_mul_of_nonneg_left
      (hs.trans (le_add_of_nonneg_right zero_le_one)) hk
    _ = _ := by unfold K; ring

end Conjectures.Goldbach.SectorPacking.Newton
