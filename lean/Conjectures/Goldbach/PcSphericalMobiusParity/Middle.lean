import Conjectures.Goldbach.PcSphericalMobiusParity.Success

open Finset Real CarryGap
noncomputable section
namespace SpherePC

def tiny (b : ℕ) := 1 / (4 * (b:ℝ)^3)

theorem tiny_pos {b} (hb : 100 ≤ b) : 0 < tiny b := by
  have : 0 < b := by omega
  unfold tiny
  positivity

theorem exp_neg_one_le : exp (-1) ≤ 1 / 2 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])

namespace Cfg
variable {h : ℕ} (a : Cfg h)

def mid : Pt := (a.b/2,a.b/2)

theorem mid_ok (i : Fin h) {r} (hr : r ≤ a.K) : (a.mdl.s i).ok r a.mid := by
  have hs := a.short i
  have hb := a.hb
  have hi := Nat.mul_le_mul_left a.d (Nat.add_le_add_left hr (a.l i))
  change a.b/2 < a.b-a.d*(a.l i+r) ∧ a.b/2 < a.b-a.d*(a.l i+r)
  omega

theorem mid_in (i) : a.mid ∈ a.mdl.states i :=
  ((a.mdl.s i).mem_sqr _ _).mpr (a.mid_ok i (Nat.zero_le _))

theorem mid_other (i : Fin h) {r} (_hr : r ≤ a.K) :
    (a.mdl.s i).flip r a.mid ∈ (a.mdl.s i).sqr (a.o i) := by
  have hs := a.short i
  have hb := a.hb
  have hi := Nat.mul_le_mul_left a.d (Nat.add_le_add_left (a.bound i) (a.l i))
  rw [Params.mem_sqr,Params.ok]
  change a.b-a.d*(a.l i+r)-1-a.b/2 < a.b-a.d*(a.l i+a.o i) ∧
    a.b-a.d*(a.l i+r)-1-a.b/2 < a.b-a.d*(a.l i+a.o i)
  omega

theorem mid_lower {i} (hi : i ∈ a.J) : tiny a.b ≤ a.mdl.mu i a.mid := by
  have h1 := a.mdl.edge_nn i
  have hb : (1:ℝ) ≤ a.b := by exact_mod_cast (show 1 ≤ a.b by have := a.hb; omega)
  refine le_trans ?_ ((single_le_sum (f := fun r => a.mdl.edge i r a.mid)
    (fun _ _ => h1 ..) (a.mdl.center_mem i)))
  rw [Model.edge,ite_eq_left (a.mid_ok i (show (a.mdl.s i).r₀ ≤ a.K from a.bound i)),Model.prob,ite_eq_left (show i ∈ a.mdl.J from hi),Params.prob,
    ite_eq_left rfl]
  change tiny a.b ≤ (1-a.p)/((a.mdl.s i).m (a.o i):ℝ)^2
  have hp : 0 < (a.b:ℝ) := by linarith
  calc
    _ ≤ (1/2:ℝ) / (a.b:ℝ)^2 := by
      unfold tiny; field_simp; linarith
    _ ≤ _ := div_le_div₀ (by linarith [a.hq]) (by linarith [a.hq])
      (sq_pos_of_pos ((a.mdl.s i).m_pos (a.bound i)))
      (by gcongr;exact (a.mdl.s i).m_le _)

theorem mid_gain {i} (hi : i ∈ a.J) :
    tiny a.b * a.p ≤ a.mdl.edge i (alt (a.o i)) a.mid := by
  have h := alt_le (a.bound i) a.hk
  rw [Model.edge,ite_eq_left (a.mid_ok i h),Model.prob,ite_eq_left (show i ∈ a.mdl.J from hi)]
  refine le_trans ?_ ((a.mdl.s i).w_floor _ h)
  have hk : 0 < (a.K:ℝ) := Nat.cast_pos.mpr a.hk
  have hb : 0 < (a.b:ℝ) := Nat.cast_pos.mpr (by have := a.hb; omega)
  change tiny a.b * a.p ≤ a.p / (4*a.K*(a.b:ℝ)^2)
  rw [tiny,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_left a.hp.le (by positivity)
  rw [pow_succ' (a.b:ℝ) 2,← mul_assoc]
  gcongr
  exact a.kb

end Cfg
end SpherePC
