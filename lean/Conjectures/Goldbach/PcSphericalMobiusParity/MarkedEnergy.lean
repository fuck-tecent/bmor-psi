import Conjectures.Goldbach.PcSphericalMobiusParity.Masked

open Finset Real
noncomputable section
namespace SpherePC

variable {h : ℕ} {a : Cfg h} {C M : ℝ} {W : ℕ → ℝ}

namespace Blocks
variable (L : Blocks a)

def total (σ W r w) := ∑ u ∈ L.marks, a.masked σ W (trial r u) w

theorem row (σ) (hp : 0 < h) (hw : Supply a.b h C W) (hm : Moment a.b a.d h M)
    {r} (hr : r ∈ grid a.mdl.plans) {u} (hu : u ∈ L.marks) :
    ∑ v ∈ L.marks, ∑ w ∈ grid (a.mdl.pairs r),
      a.masked σ W (trial r u) w * a.masked σ W (trial r v) w ≤
      ((L.marks.card:ℝ)*M + (scale a.b*h)^2) * (C^2 * (grid (a.mdl.pairs r)).card) := by
  refine (sum_le_sum (fun v hv => Cfg.masked_cross L σ hp hw hr hu hv)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_ite_eq',ite_eq_left hu]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (L.moment hm σ hr hu) _) (by positivity)

theorem total_sq (σ) (hp : 0 < h) (hw : Supply a.b h C W) (hM : 0 < M)
    (hm : Moment a.b a.d h M) :
    a.mdl.joint (fun r w => (L.total σ W r w)^2) ≤
      (M + scale a.b^2) * C^2 * (h:ℝ)^4 := by
  apply a.mdl.joint_bound
  intro r hr
  rw [mean,inv_mul_le_iff₀ (Nat.cast_pos.mpr (a.mdl.pairs_ne hr).card_pos)]
  simp only [total,sq,sum_mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := grid (a.mdl.pairs r)) (t := L.marks)]
  refine (sum_le_sum (fun u hu => L.row σ hp hw hm hr hu)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (h:ℝ)^2 * (((h:ℝ)^2*M + (scale a.b*h)^2) * (C^2 * (grid (a.mdl.pairs r)).card)) := by
      gcongr <;> exact L.mark_count
    _ = _ := by ring

end Blocks

theorem young {x y q : ℝ} (hq : 0 < q) : x * y ≤ q * x ^ 2 + q⁻¹ * y ^ 2 := by
  apply le_of_mul_le_mul_left _ hq
  rw [mul_add,mul_inv_cancel_left₀ hq.ne']
  nlinarith only [sq_nonneg (q*x-y),sq_nonneg (q*x),sq_nonneg y]

theorem marked_integral (L : Blocks a) (σ) (hp : 0 < h) (hw : Supply a.b h C W) (hM : 0 < M)
    (hm : Moment a.b a.d h M) {H : Plan (Fin h) → Pair (Fin h) → ℝ}
    {q B : ℝ} (hq : 0 < q) (hH : a.mdl.joint (fun r w => H r w ^ 2) ≤ B*q^2) :
    (8*a.p)^2 * a.mdl.joint (fun r w => L.total σ W r w * H r w) ≤
      ((8*(a.p*h))^4 * ((M + scale a.b^2)*C^2) + B)*q := by
  rw [← a.mdl.joint_scale]
  calc
    _ ≤ a.mdl.joint (fun r w => q * (((8*a.p)^2)^2 * L.total σ W r w^2) +
        q⁻¹ * (H r w)^2) := by
      apply a.mdl.joint_le
      intro r _ w _
      rw [← mul_assoc,← mul_pow]
      exact young hq
    _ ≤ q * (((8*a.p)^2)^2 * ((M+scale a.b^2)*C^2*(h:ℝ)^4)) + q⁻¹ * (B*q^2) := by
      rw [a.mdl.joint_plus,a.mdl.joint_scale,a.mdl.joint_scale,a.mdl.joint_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (L.total_sq σ hp hw hM hm) (sq_nonneg _)) hq.le)
        (mul_le_mul_of_nonneg_left hH (by positivity))
    _ = _ := by field_simp

end SpherePC
